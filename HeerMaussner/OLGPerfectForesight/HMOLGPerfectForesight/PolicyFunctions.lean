/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.Field.Basic
import HMFunctionApproximation.Chebyshev

/-!
# Computation of the policy functions

Heer and Maußner (HM), §10.2.4, pp. 556–560.

* p. 557: for the utility (10.2) the labour condition (10.7a) and the budget (10.3) can be solved
  in closed form for `(c, l)` given `(k^s, k^{s+1})`: `c = (Rk + W − k′)/(1 + γ)` and
  `l = (W − γ(Rk − k′))/((1 + γ)W)` (`policy_closed_form`).
* p. 557 (value function iteration with a finite horizon): starting from the known last-period
  value `v^T`, one backward sweep `v^s(k) = max_{k′}[u_s(k, k′) + βv^{s+1}(k′)]` gives the exact
  maximal lifetime value on a finite grid, with no initial guess for the value function: the
  backward-induction value bounds the value of every feasible path (`backward_induction_upper`) and
  is attained by a path (`backward_induction_attained`).
* p. 559: the map `ξ^{−1}(k) = (2k − k_min − k_max)/(k_max − k_min)` is (13.28b) and maps
  `[k_min, k_max]` onto `[−1, 1]` (`policy_xi_inv`, from `HM.FunctionApproximation.eq_13_28`).

Departures (numerical slips, exact arithmetic on the printed inputs): the storage count on p. 558,
`2·T·n_k + T^W·n_k` with `T = 60`, `T^W = 40`, `n_k = 50`, is `8000`, not `800`
(`policy_storage_count`); the projection method (5 s) is `6.2` and `14` times faster than value
function iteration (31 s, 70 s, Table 10.1), not "60 times" (p. 560, `policy_speed_ratio`).
-/

namespace HM.OLGPerfectForesight

/-- HM, p. 557: given `(k^s, k^{s+1}) = (k, k′)`, (10.7a) `γc/(1 − l) = W` and (10.3)
`c = Rk + Wl − k′` (`W = (1 − τ)w > 0`, `R = 1 + r`) hold iff `c = (Rk + W − k′)/(1 + γ)` and
`l = (W − γ(Rk − k′))/((1 + γ)W)`, provided `l ≠ 1`. -/
theorem policy_closed_form {γ W R k k' c l : ℝ} (hγ : 0 < γ) (hW : 0 < W) (hl : l ≠ 1) :
    (γ * c / (1 - l) = W ∧ c = R * k + W * l - k') ↔
      (c = (R * k + W - k') / (1 + γ) ∧ l = (W - γ * (R * k - k')) / ((1 + γ) * W)) := by
  have hx : (1 - l) ≠ 0 := sub_ne_zero.2 (Ne.symm hl)
  have h1 : (1 + γ) ≠ 0 := by positivity
  constructor
  · rintro ⟨hf, hb⟩
    have hf' : γ * c = W * (1 - l) := by field_simp at hf; linarith
    refine ⟨?_, ?_⟩
    · field_simp
      nlinarith
    · field_simp
      nlinarith
  · rintro ⟨hc, hl'⟩
    have hWl : W * l = (W - γ * (R * k - k')) / (1 + γ) := by
      rw [hl']; field_simp
    refine ⟨?_, ?_⟩
    · rw [div_eq_iff hx, hc]
      have : W * (1 - l) = W - W * l := by ring
      rw [this, hWl]
      field_simp
      ring
    · rw [hWl, hc]
      field_simp
      ring

/-- HM, p. 556: backward-induction values on a finite grid `X`. `bwdValue u uT β T n x` is the
value with `n` periods of life left at state `x`: `v^T = uT` and
`v^s(x) = max_{x′} [u_s(x, x′) + βv^{s+1}(x′)]`, `s = T − n`. -/
noncomputable def bwdValue {X : Type*} [Fintype X] [Nonempty X] (u : ℕ → X → X → ℝ)
    (uT : X → ℝ) (β : ℝ) (T : ℕ) : ℕ → X → ℝ
  | 0 => uT
  | n + 1 => fun x => Finset.univ.sup' Finset.univ_nonempty
      (fun x' => u (T - (n + 1)) x x' + β * bwdValue u uT β T n x')

/-- The lifetime value of a path `p` (`p 0` is next period's state) with `n` periods left. -/
noncomputable def pathValue {X : Type*} (u : ℕ → X → X → ℝ) (uT : X → ℝ) (β : ℝ) (T : ℕ) :
    ℕ → X → (ℕ → X) → ℝ
  | 0 => fun x _ => uT x
  | n + 1 => fun x p =>
      u (T - (n + 1)) x (p 0) + β * pathValue u uT β T n (p 0) (fun i => p (i + 1))

/-- HM, p. 557: the backward-induction value is an upper bound for the lifetime value of every
path (`β ≥ 0`). -/
theorem backward_induction_upper {X : Type*} [Fintype X] [Nonempty X] (u : ℕ → X → X → ℝ)
    (uT : X → ℝ) {β : ℝ} (hβ : 0 ≤ β) (T n : ℕ) (x : X) (p : ℕ → X) :
    pathValue u uT β T n x p ≤ bwdValue u uT β T n x := by
  induction n generalizing x p with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [pathValue, bwdValue]
    calc u (T - (n + 1)) x (p 0) + β * pathValue u uT β T n (p 0) (fun i => p (i + 1))
        ≤ u (T - (n + 1)) x (p 0) + β * bwdValue u uT β T n (p 0) := by
          gcongr
          exact ih _ _
      _ ≤ _ := Finset.le_sup' (fun x' => u (T - (n + 1)) x x' + β * bwdValue u uT β T n x')
          (Finset.mem_univ (p 0))

/-- HM, p. 557: the backward-induction value is attained by a path; together with
`backward_induction_upper`, one backward sweep from the known `v^T` gives the exact maximal
lifetime value (no initial guess, no iteration to convergence). -/
theorem backward_induction_attained {X : Type*} [Fintype X] [Nonempty X] (u : ℕ → X → X → ℝ)
    (uT : X → ℝ) (β : ℝ) (T n : ℕ) (x : X) :
    ∃ p : ℕ → X, pathValue u uT β T n x p = bwdValue u uT β T n x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x, rfl⟩
  | succ n ih =>
    obtain ⟨x', -, hx'⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := X))
      (fun x' => u (T - (n + 1)) x x' + β * bwdValue u uT β T n x')
    obtain ⟨q, hq⟩ := ih x'
    refine ⟨fun i => Nat.casesOn i x' q, ?_⟩
    simp only [pathValue, bwdValue]
    rw [hx']
    exact congrArg (fun z => u (T - (n + 1)) x x' + β * z) hq

/-- HM, p. 559: the book's `ξ^{−1}(k) = (2k − k_min − k_max)/(k_max − k_min)` is (13.28b) and
maps `[k_min, k_max]` into `[−1, 1]`. -/
theorem policy_xi_inv {kmin kmax : ℝ} (h : kmin < kmax) :
    (∀ k, (2 * k - kmin - kmax) / (kmax - kmin) = HM.FunctionApproximation.chebXiInv kmin kmax k) ∧
      Set.MapsTo (fun k => (2 * k - kmin - kmax) / (kmax - kmin)) (Set.Icc kmin kmax)
        (Set.Icc (-1) 1) := by
  have heq : ∀ k, (2 * k - kmin - kmax) / (kmax - kmin)
      = HM.FunctionApproximation.chebXiInv kmin kmax k := by
    intro k
    have : kmax - kmin ≠ 0 := (sub_pos.2 h).ne'
    unfold HM.FunctionApproximation.chebXiInv
    field_simp
    ring
  refine ⟨heq, ?_⟩
  intro k hk
  beta_reduce
  rw [heq]
  exact (HM.FunctionApproximation.eq_13_28 h).2.1 hk

/-- HM, p. 558 (corrected): the storage `2·T·n_k + T^W·n_k` for `T = 60`, `T^W = 40`, `n_k = 50` is
`8000` numbers, not the printed `800`. -/
theorem policy_storage_count : 2 * 60 * 50 + 40 * 50 = 8000 ∧ 2 * 60 * 50 + 40 * 50 ≠ 800 := by
  norm_num

/-- HM, p. 560 (corrected): with the runtimes of Table 10.1 (5 s for projection, 31 s and 70 s for
value function iteration) the projection method is `6.2` and `14` times faster, not 60 times. -/
theorem policy_speed_ratio : (31 : ℝ) / 5 = 6.2 ∧ (70 : ℝ) / 5 = 14 ∧ (70 : ℝ) / 5 < 60 := by
  norm_num

end HM.OLGPerfectForesight
