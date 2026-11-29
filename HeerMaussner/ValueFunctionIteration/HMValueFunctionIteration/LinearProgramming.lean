/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMValueFunctionIteration.Stochastic

/-!
# Value function iteration and linear programming (HM, §7.3.7, pp. 391–392)

Trick and Zin observe that the discrete value function satisfies the linear constraints
`v_{ij} ≥ u(Z_j, Kᵢ, K_l) + β(p_{j1}v_{l1} + ⋯ + p_{jm}v_{lm})` and that "the smallest `nm`
elements that meet these conditions" minimise `∑ᵢ∑ⱼ v_{ij}`: the linear programme (7.14).

For any finite Markov decision process we prove the LP characterisation (not in the
Sargent–Stachurski library): `v` satisfies all constraints iff `Tv ≤ v`; then `v ≥ v*`; `v*`
satisfies them; hence `v*` is the least feasible vector and the unique minimiser of `∑ cₓvₓ`
for any positive weights `c` (`lp_vstar_unique_min`). For the book's programme (7.14) we prove
that the printed matrix `A` gives `(Av)_{r(i,j,l)} = v_{ij} − β∑ₛ p_{js}v_{ls}` (`eq_7_14_A`), so
`u ≤ Av` are exactly the constraints, that `r(i, j, l) = (i − 1)nm + (j − 1)n + l` enumerates
the `n²m` rows bijectively, and that the solution of (7.14) is the value function of the
discrete problem (`eq_7_14_solution`).

For the spline-reduced programme of Trick and Zin (1997): it has `2pm` variables
(`40 × 9 = 360` for `p = 20`, `m = 9`); the printed continuity conditions
`a_{l,j} = a_{l+1,j}`, `b_{l,j}K_{l,l+1} = b_{l+1,j}K_{l,l+1}` force neighbouring pieces to
coincide (`lp_spline_printed_forces_equal`), whereas continuity at the joint is
`a_{l,j} + b_{l,j}K_{l,l+1} = a_{l+1,j} + b_{l+1,j}K_{l,l+1}` (`lp_spline_continuity_iff`,
`lp_spline_printed_counterexample`).
-/

namespace HM.ValueFunctionIteration

open Finset Matrix
open SargentStachurski.MarkovDecisionProcesses

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] (M : MDP X A)

/-- The linear constraints of Trick and Zin: `v_x ≥ r(x, a) + β∑ v_{x′}P(x, a, x′)` for every
state `x` and every feasible action `a`. -/
def IsLPFeasible (v : X → ℝ) : Prop := ∀ x, ∀ a ∈ M.Γ x, M.B v x a ≤ v x

omit [DecidableEq X] [DecidableEq A] in
/-- The constraints say `Tv ≤ v`. -/
theorem lp_feasible_iff (v : X → ℝ) : IsLPFeasible M v ↔ M.T v ≤ v := by
  constructor
  · intro h x
    exact Finset.sup'_le _ _ fun a ha => h x a ha
  · intro h x a ha
    exact (M.B_le_T v ha).trans (h x)

/-- HM, p. 391: the value function `v*` satisfies the constraints. -/
theorem lp_vstar_feasible : IsLPFeasible M M.vstar :=
  (lp_feasible_iff M _).2 (le_of_eq M.isFixedPt_T_vstar.eq)

/-- HM, p. 391: every vector satisfying the constraints lies above `v*` (monotonicity of `T`
and convergence of `Tᵏv` to `v*`): `v*` is the smallest feasible vector. -/
theorem lp_feasible_ge_vstar {v : X → ℝ} (hv : IsLPFeasible M v) : M.vstar ≤ v := by
  have hTv : M.T v ≤ v := (lp_feasible_iff M v).1 hv
  have hk : ∀ k : ℕ, M.T^[k] v ≤ v := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (M.T_monotone ih).trans hTv
  intro x
  exact le_of_tendsto' (tendsto_pi_nhds.1 (M.tendsto_iterate_T v) x) fun k => hk k x

/-- **Trick–Zin LP characterisation** (HM, §7.3.7, p. 391): for any positive weights `c`
(the book uses `c = 1`), `v*` minimises `∑ₓ cₓvₓ` subject to the constraints, and it is the
only minimiser. -/
theorem lp_vstar_unique_min {c : X → ℝ} (hc : ∀ x, 0 < c x) :
    IsLPFeasible M M.vstar ∧
      (∀ v, IsLPFeasible M v → ∑ x, c x * M.vstar x ≤ ∑ x, c x * v x) ∧
      ∀ v, IsLPFeasible M v → ∑ x, c x * v x = ∑ x, c x * M.vstar x → v = M.vstar := by
  refine ⟨lp_vstar_feasible M, fun v hv => ?_, fun v hv heq => ?_⟩
  · exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (lp_feasible_ge_vstar M hv x) (hc x).le
  · have hge := lp_feasible_ge_vstar M hv
    have hzero : ∑ x, c x * (v x - M.vstar x) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, heq, sub_self]
    have hnn : ∀ x ∈ univ, 0 ≤ c x * (v x - M.vstar x) := fun x _ =>
      mul_nonneg (hc x).le (by linarith [hge x])
    funext x
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero x (mem_univ x)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hc x).ne'
    · linarith

/-! ### The linear programme (7.14) -/

variable {n m : ℕ}

/-- HM, (7.14), p. 391: the `n²m × nm` constraint matrix `A`. Rows are `r(i, j, l)`; columns
`(s − 1)n + l` are the pairs `(s, l)` and carry `v_{ls}` (`v = vec V`, stacking columns). -/
def lpA (β : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n × Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun r c =>
    (if c = (r.2.1, r.1) then 1 else 0) - β * P r.2.1 c.1 * (if c.2 = r.2.2 then 1 else 0)

/-- HM, p. 392: the entries of `A` as printed: `a(r(i,j,l), (j − 1)n + i) = 1` if `l ≠ i`;
`a(r(i,j,l), (s − 1)n + l) = 1 − βp_{js}` if `l = i` and `s = j`, and `−βp_{js}` otherwise;
all other entries are zero. -/
theorem lp_A_entries (β : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (i l : Fin n) (j s : Fin m) :
    (l ≠ i → lpA β P (i, j, l) (j, i) = 1) ∧
    (lpA β P (i, j, i) (j, i) = 1 - β * P j j) ∧
    (¬ (l = i ∧ s = j) → lpA β P (i, j, l) (s, l) = -(β * P j s)) ∧
    (∀ c : Fin m × Fin n, c ≠ (j, i) → c.2 ≠ l → lpA β P (i, j, l) c = 0) := by
  refine ⟨fun h => ?_, ?_, fun h => ?_, fun c h1 h2 => ?_⟩
  · have h' : i ≠ l := fun e => h e.symm
    simp [lpA, h']
  · simp [lpA]
  · have : (s, l) ≠ (j, i) := by
      intro e
      simp only [Prod.mk.injEq] at e
      exact h ⟨e.2, e.1⟩
    simp [lpA, this]
  · simp [lpA, h1, h2]

/-- Column stacking: `vec V (s, l) = V_{ls}`. -/
def vecCM (V : Matrix (Fin n) (Fin m) ℝ) : Fin m × Fin n → ℝ := fun c => V c.2 c.1

/-- HM, (7.14), p. 392: `(A vec V)_{r(i,j,l)} = v_{ij} − β∑ₛ p_{js} v_{ls}`. -/
theorem eq_7_14_A (β : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin m) ℝ)
    (i l : Fin n) (j : Fin m) :
    (lpA β P *ᵥ vecCM V) (i, j, l) = V i j - β * ∑ s, P j s * V l s := by
  simp only [mulVec, dotProduct, lpA, of_apply, sub_mul, Finset.sum_sub_distrib, vecCM]
  congr 1
  · rw [Finset.sum_eq_single (j, i)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single l]
    · simp; ring
    · intro b _ hb; simp [hb]
    · simp

/-- HM, (7.14), p. 391: `u ≤ A vec V` is exactly the set of constraints
`v_{ij} ≥ u(Z_j, Kᵢ, K_l) + β∑ₛ p_{js}v_{ls}` over all `(i, j, l)`. -/
theorem eq_7_14_feasible_iff (β : ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin n × Fin m × Fin n → ℝ) (V : Matrix (Fin n) (Fin m) ℝ) :
    u ≤ lpA β P *ᵥ vecCM V ↔ ∀ i j l, u (i, j, l) + β * ∑ s, P j s * V l s ≤ V i j := by
  constructor
  · intro h i j l
    have := h (i, j, l)
    rw [eq_7_14_A] at this
    linarith
  · intro h r
    obtain ⟨i, j, l⟩ := r
    rw [eq_7_14_A]
    linarith [h i j l]

/-- HM, p. 391: the row index `r(i, j, l) = (i − 1)nm + (j − 1)n + l` enumerates the `n²m`
constraints bijectively (0-based: `r = i·nm + j·n + l`). -/
theorem lp_row_index :
    ∃ e : Fin n × Fin m × Fin n ≃ Fin (n * (m * n)),
      ∀ i j l, ((e (i, j, l) : Fin (n * (m * n))) : ℕ) = i * (m * n) + j * n + l := by
  refine ⟨(Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv,
    fun i j l => ?_⟩
  simp [finProdFinEquiv]
  ring

/-- **HM, (7.14)**, p. 391: the solution of the linear programme is the value function of the
discrete problem (7.7) when every grid point is a feasible choice: with
`v*` the value function of `stochMDP` with `Γ = univ`, the matrix `V*` satisfies `u ≤ A vec V*`,
minimises `∑ᵢ∑ⱼ v_{ij}` over all feasible `V`, and is the only minimiser. -/
theorem eq_7_14_solution (hn : 0 < n) (R : Fin n × Fin m → Fin n → ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (hP : IsMarkov P) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let M := stochMDP (fun _ => univ) (fun _ => univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) R P hP β hβ0 hβ1
    let Vs : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => M.vstar (i, j)
    let u : Fin n × Fin m × Fin n → ℝ := fun r => R (r.1, r.2.1) r.2.2
    u ≤ lpA β P *ᵥ vecCM Vs ∧
      (∀ V : Matrix (Fin n) (Fin m) ℝ, u ≤ lpA β P *ᵥ vecCM V →
        ∑ i, ∑ j, Vs i j ≤ ∑ i, ∑ j, V i j) ∧
      ∀ V : Matrix (Fin n) (Fin m) ℝ, u ≤ lpA β P *ᵥ vecCM V →
        ∑ i, ∑ j, V i j = ∑ i, ∑ j, Vs i j → V = Vs := by
  intro M Vs u
  -- feasibility for the LP is feasibility for the MDP
  have hfeas : ∀ V : Matrix (Fin n) (Fin m) ℝ,
      u ≤ lpA β P *ᵥ vecCM V ↔ IsLPFeasible M (fun s => V s.1 s.2) := by
    intro V
    rw [eq_7_14_feasible_iff]
    constructor
    · intro h s k _
      obtain ⟨i, j⟩ := s
      rw [stoch_B_apply]
      exact h i j k
    · intro h i j l
      have := h (i, j) l (mem_univ _)
      rw [stoch_B_apply] at this
      exact this
  have hVs : (fun s : Fin n × Fin m => Vs s.1 s.2) = M.vstar := by
    funext s; rfl
  have hmin := lp_vstar_unique_min M (c := fun _ => 1) (fun _ => one_pos)
  have hsum : ∀ V : Matrix (Fin n) (Fin m) ℝ,
      ∑ s : Fin n × Fin m, (fun _ => (1 : ℝ)) s * V s.1 s.2 = ∑ i, ∑ j, V i j := by
    intro V
    simp [Fintype.sum_prod_type]
  refine ⟨(hfeas Vs).2 (by rw [hVs]; exact hmin.1), fun V hV => ?_, fun V hV heq => ?_⟩
  · have := hmin.2.1 _ ((hfeas V).1 hV)
    rw [← hVs, hsum, hsum] at this
    exact this
  · have h := hmin.2.2 _ ((hfeas V).1 hV) (by rw [← hVs, hsum, hsum]; exact heq)
    ext i j
    have := congrFun h (i, j)
    rw [← hVs] at this
    exact this

/-! ### The spline-reduced programme (p. 392) -/

/-- HM, p. 392: the spline-reduced programme has `2pm` variables `(a_{l,j}, b_{l,j})`; for
`n = 1000`, `m = 9`, `p = 20` this reduces `nm = 9000` variables to `40 × 9 = 360`. -/
theorem lp_spline_variables (p m : ℕ) :
    Fintype.card (Fin p × Fin m × Fin 2) = 2 * p * m ∧
      1000 * 9 = 9000 ∧ 2 * 20 * 9 = 360 ∧ 40 * 9 = 360 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- HM, p. 392, corrected: two linear pieces `a + bK` and `a′ + b′K` join continuously at the
joint `K_{l,l+1}` iff `a + bK_{l,l+1} = a′ + b′K_{l,l+1}`. -/
theorem lp_spline_continuity_iff (a b a' b' Kj : ℝ) :
    (fun x => a + b * x) Kj = (fun x => a' + b' * x) Kj ↔ a + b * Kj = a' + b' * Kj :=
  Iff.rfl

/-- HM, p. 392, the printed continuity conditions `a_{l,j} = a_{l+1,j}` and
`b_{l,j}K_{l,l+1} = b_{l+1,j}K_{l,l+1}` (with `K_{l,l+1} ≠ 0`) force the two pieces to be the
same line, so the reduced programme collapses to a single linear function. -/
theorem lp_spline_printed_forces_equal {a b a' b' Kj : ℝ} (hK : Kj ≠ 0) (ha : a = a')
    (hb : b * Kj = b' * Kj) : ∀ x, a + b * x = a' + b' * x := by
  have : b = b' := mul_right_cancel₀ hK hb
  intro x
  rw [ha, this]

/-- HM, p. 392: a continuous piecewise linear function violating the printed conditions: the
pieces `K` and `2K − 1` join continuously at `K_{1,2} = 1`, but `0 ≠ −1`. -/
theorem lp_spline_printed_counterexample :
    (0 : ℝ) + 1 * 1 = -1 + 2 * 1 ∧ ¬ ((0 : ℝ) = -1 ∧ (1 : ℝ) * 1 = 2 * 1) := by
  norm_num

end HM.ValueFunctionIteration
