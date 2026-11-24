/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MarkovDecisionProcesses.Bellman
import PolicyIterationNewton.FiniteActions
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Policy function iteration and modified policy iteration (HM, §7.2, pp. 376–377)

Policy function iteration evaluates a grid policy `h` by solving `v = u + βQv` (7.3), where `Q`
has a one in row `i`, column `hᵢ` and zeros elsewhere, so `v = [I − βQ]⁻¹u`. We prove:

* `Q` is a stochastic matrix, `I − βQ` is invertible for `0 ≤ β < 1`, and (7.3) holds iff
  `v = [I − βQ]⁻¹u` (`eq_7_3`); the line "we set `v¹ = [Iₙ − βQ¹]u¹`" (p. 377) omits the
  inverse and is false as printed (`pi_printed_v1_counterexample`);
* `I − βQ` has `2n − #{i : hᵢ = i}` nonzero entries, at most `2n`, with equality when `Q` has a
  zero diagonal (`pi_nonzeros`, `pi_nonzeros_le`, `pi_nonzeros_eq`), and the memory figures of
  p. 377 (`pi_memory_figures`);
* for any finite MDP (Sargent–Stachurski): the improvement step, the stopping rule of policy
  iteration and the Newton form of the step (Puterman–Brumelle), all from the
  `MarkovDecisionProcesses` library, and finite termination from `PolicyIterationNewton`
  (`pi_terminates`), after identifying the two libraries' value functions
  (`pi_vstar_eq`);
* modified policy iteration (7.4) computes `v¹ = T_{h¹}ᵏ v⁰`; once `h¹` is optimal the error
  contracts by `βᵏ` (`mpi_rate_settled`), and a one-state example has ratio exactly `βᵏ`, so the
  printed rate `β^{k+1}` (p. 377) does not hold with the indexing of (7.4)
  (`mpi_rate_counterexample`).
-/

namespace HM.ValueFunctionIteration

open Finset Matrix
open SargentStachurski.MarkovDecisionProcesses

/-! ### The matrix `Q` of a grid policy (7.3) -/

/-- HM, p. 376: the matrix `Q` of the grid policy `h`: a one in row `i`, column `hᵢ`. -/
def policyQ {n : ℕ} (h : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j = h i then 1 else 0

/-- HM, p. 376: `Q` is a stochastic matrix (one `1` in every row). -/
theorem pi_policyQ_isMarkov {n : ℕ} (h : Fin n → Fin n) : IsMarkov (policyQ h) where
  nonneg i j := by simp only [policyQ, of_apply]; split_ifs <;> norm_num
  rowsum i := by simp [policyQ]

/-- `(Qv)ᵢ = v_{hᵢ}`. -/
theorem pi_policyQ_mulVec {n : ℕ} (h : Fin n → Fin n) (v : Fin n → ℝ) (i : Fin n) :
    (policyQ h *ᵥ v) i = v (h i) := by
  simp [policyQ, mulVec, dotProduct]

/-- For a stochastic `Q` and `0 ≤ β < 1`, `I − βQ` is invertible. -/
theorem pi_isUnit {X : Type*} [Fintype X] [DecidableEq X] {Q : Matrix X X ℝ} (hQ : IsMarkov Q)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : IsUnit (1 - β • Q) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro w w' hww'
  have h0 : (1 - β • Q) *ᵥ (w - w') = 0 := by rw [mulVec_sub, hww', sub_self]
  have h1 : w - w' = β • (Q *ᵥ (w - w')) := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at h0
    exact h0
  have h2 : ‖w - w'‖ ≤ β * ‖w - w'‖ := by
    calc ‖w - w'‖ = ‖β • (Q *ᵥ (w - w'))‖ := by rw [← h1]
      _ = β * ‖Q *ᵥ (w - w')‖ := by rw [norm_smul, Real.norm_of_nonneg hβ0]
      _ ≤ β * ‖w - w'‖ := mul_le_mul_of_nonneg_left (hQ.norm_mulVec_le _) hβ0
  have h3 : ‖w - w'‖ = 0 := by nlinarith [norm_nonneg (w - w')]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- **HM, (7.3)**, p. 376: for a stochastic `Q` (in particular the matrix of a grid policy) and
`0 ≤ β < 1`, `v = u + βQv` holds iff `v = [I − βQ]⁻¹u`. -/
theorem eq_7_3 {X : Type*} [Fintype X] [DecidableEq X] {Q : Matrix X X ℝ} (hQ : IsMarkov Q)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u v : X → ℝ) :
    v = u + β • (Q *ᵥ v) ↔ v = (1 - β • Q)⁻¹ *ᵥ u := by
  have hU := pi_isUnit hQ hβ0 hβ1
  have hdet : IsUnit (1 - β • Q).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have key : v = u + β • (Q *ᵥ v) ↔ (1 - β • Q) *ᵥ v = u := by
    rw [sub_mulVec, one_mulVec, smul_mulVec]
    constructor
    · intro h; rw [sub_eq_iff_eq_add]; exact h
    · intro h; rw [sub_eq_iff_eq_add] at h; exact h
  rw [key]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

/-- HM, p. 377: "we set `v¹ = [Iₙ − βQ¹]u¹`" is false as printed (the inverse is missing): with
`n = 1`, `h = id`, `u = 1`, `β = 1/2`, the vector `[I − βQ]u = 1/2` does not solve (7.3), whose
solution is `[I − βQ]⁻¹u = 2`. -/
theorem pi_printed_v1_counterexample :
    let Q := policyQ (id : Fin 1 → Fin 1)
    let u : Fin 1 → ℝ := fun _ => 1
    let v := (1 - (1 / 2 : ℝ) • Q) *ᵥ u
    v ≠ u + (1 / 2 : ℝ) • (Q *ᵥ v) ∧ (1 - (1 / 2 : ℝ) • Q)⁻¹ *ᵥ u = fun _ => 2 := by
  intro Q u v
  have hQ : Q = 1 := by
    ext i j
    simp [Q, policyQ, Matrix.one_apply, Fin.fin_one_eq_zero]
  have hv : v = fun _ => 1 / 2 := by
    funext i
    simp only [v, hQ, u]
    simp [mulVec, dotProduct, Fin.fin_one_eq_zero]
    norm_num
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun h 0
    rw [hv, hQ] at this
    simp at this
    norm_num at this
  · have hsol := (eq_7_3 (pi_policyQ_isMarkov (id : Fin 1 → Fin 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) u (fun _ => 2)).1 (by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
        rw [pi_policyQ_mulVec]
        norm_num)
    exact hsol.symm

/-! ### Sparsity of `I − βQ` (p. 377) -/

/-- The nonzero columns of row `i` of `I − βQ` are `{i, hᵢ}`. -/
theorem pi_row_nonzero {n : ℕ} (h : Fin n → Fin n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (i : Fin n) : univ.filter (fun j => (1 - β • policyQ h) i j ≠ 0) = {i, h i} := by
  have e : ∀ j, (1 - β • policyQ h) i j =
      (if i = j then 1 else 0) - β * (if j = h i then 1 else 0) := by
    intro j
    simp [policyQ, Matrix.one_apply]
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, e]
  constructor
  · intro hne
    by_contra hc
    push Not at hc
    apply hne
    have h1 : ¬ i = j := fun h' => hc.1 h'.symm
    simp [h1, hc.2]
  · rintro (rfl | rfl)
    · simp only [↓reduceIte]
      split_ifs <;> intro hc <;> linarith
    · simp only [↓reduceIte]
      split_ifs <;> intro hc <;> linarith

/-- HM, p. 377: the number of nonzero entries of `I − βQ` is `∑ᵢ #{i, hᵢ}`. -/
theorem pi_nonzeros {n : ℕ} (h : Fin n → Fin n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (univ.filter (fun p : Fin n × Fin n => (1 - β • policyQ h) p.1 p.2 ≠ 0)).card =
      ∑ i, ({i, h i} : Finset (Fin n)).card := by
  rw [← Finset.sum_congr rfl fun i _ => congrArg Finset.card (pi_row_nonzero h hβ0 hβ1 i)]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

/-- HM, p. 377: "`(Iₙ − βQ)` is a sparse matrix: it has `2n` nonzero elements at most". -/
theorem pi_nonzeros_le {n : ℕ} (h : Fin n → Fin n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (univ.filter (fun p : Fin n × Fin n => (1 - β • policyQ h) p.1 p.2 ≠ 0)).card ≤ 2 * n := by
  rw [pi_nonzeros h hβ0 hβ1]
  calc ∑ i, ({i, h i} : Finset (Fin n)).card ≤ ∑ _i : Fin n, 2 :=
        Finset.sum_le_sum fun i _ => Finset.card_le_two
    _ = 2 * n := by simp [mul_comm]

/-- HM, p. 377: the bound `2n` is attained exactly "where all elements on the main diagonal of
`Q` are equal to zero", i.e. `hᵢ ≠ i` for all `i`. -/
theorem pi_nonzeros_eq {n : ℕ} (h : Fin n → Fin n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hdiag : ∀ i, h i ≠ i) :
    (univ.filter (fun p : Fin n × Fin n => (1 - β • policyQ h) p.1 p.2 ≠ 0)).card = 2 * n := by
  rw [pi_nonzeros h hβ0 hβ1]
  rw [Finset.sum_congr rfl fun i _ => Finset.card_pair (hdiag i).symm]
  simp [mul_comm]

/-- HM, p. 377: the memory figures: a `10,000 × 10,000` matrix has `10⁸` elements, i.e.
`8 · 10⁸` bytes (`0.8` gigabytes) in double precision, while the sparse `2n × 3` storage needs
`480,000` bytes (`480` kilobytes). -/
theorem pi_memory_figures :
    (10000 : ℕ) * 10000 = 10 ^ 8 ∧ (10 ^ 8 : ℕ) * 8 = 8 * 10 ^ 8 ∧
      2 * 10000 * 3 * 8 = (480000 : ℕ) := by
  norm_num

/-! ### Howard improvement, termination and the Newton step (p. 376) -/

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] (M : MDP X A)

omit [DecidableEq X] [DecidableEq A] in
/-- HM, p. 376: the improvement step of policy function iteration: the policy greedy for the
value `v_h` of a feasible policy `h` does at least as well, `v_h ≤ v_{h′}`. -/
theorem pi_improvement {σ σ' : X → A} (hσ : M.IsFeasible σ) (hσ' : M.IsGreedy (M.vσ σ) σ') :
    M.vσ σ ≤ M.vσ σ' :=
  M.vσ_le_vσ_of_isGreedy hσ hσ'

/-- HM, p. 376: when policy iteration stops improving (`v_{h′} = v_h`) the policy is optimal. -/
theorem pi_stops_optimal {σ σ' : X → A} (hσ' : M.IsGreedy (M.vσ σ) σ')
    (heq : M.vσ σ' = M.vσ σ) : M.IsOptimal σ' :=
  M.isOptimal_of_hpi_fixed hσ' heq

omit [DecidableEq A] in
/-- HM, p. 376 (Puterman and Brumelle 1979): policy iteration is Newton's method for
`Tv − v = 0`: the next value `v_h = [I − βQ_h]⁻¹u_h` equals the Newton step
`v − [I − βQ_h]⁻¹(v − Tv)` with the derivative `I − βQ_h` of `v ↦ v − Tv` along the greedy
policy. -/
theorem pi_newton {v : X → ℝ} {σ : X → A} (hσ : M.IsGreedy v σ) :
    (1 - M.β • M.Pσ σ)⁻¹ *ᵥ (M.T v - M.β • (M.Pσ σ *ᵥ v)) = M.vσ σ :=
  M.newton_step_eq_vσ hσ

/-- The MDP as a `FiniteMDP` of the `PolicyIterationNewton` library. -/
noncomputable def toFiniteMDP : DPExtensions.PolicyIterationNewton.FiniteMDP X A where
  Γ := M.Γ
  Γ_nonempty := M.Γ_nonempty
  r := M.r
  β := M.β
  β_nonneg := M.β_pos.le
  β_lt_one := M.β_lt_one
  P := M.P
  P_nonneg := M.P_nonneg
  P_sum := M.P_rowsum

/-- The value function of `PolicyIterationNewton` is the value function `v*` of the
`MarkovDecisionProcesses` library. -/
theorem pi_vstar_eq : (toFiniteMDP M).toPolicyModel.vstar = M.vstar := by
  set F := toFiniteMDP M
  apply M.eq_vstar_of_isFixedPt
  have hQB : ∀ v x a, F.Q v x a = M.B v x a := by
    intro v x a
    simp only [DPExtensions.PolicyIterationNewton.FiniteMDP.Q, MDP.B, F, toFiniteMDP, mul_comm]
  have hT : ∀ v, F.toPolicyModel.T v = M.T v := by
    intro v
    funext x
    change F.Q v x (F.greedyAct v x) = (M.Γ x).sup' (M.Γ_nonempty x) (M.B v x)
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun a ha => ?_)
    · rw [hQB]; exact Finset.le_sup' _ (F.greedyAct_mem v x)
    · rw [← hQB]; exact F.greedyAct_max v x ha
  rw [Function.IsFixedPt, ← hT]
  exact F.toPolicyModel.T_vstar

/-- HM, p. 376: policy function iteration terminates: from any feasible policy it reaches the
value function `v*` after finitely many steps (`PolicyIterationNewton.exists_pi_terminates`). -/
theorem pi_terminates (σ₀ : (toFiniteMDP M).Pol) :
    ∃ K, ∀ k, K ≤ k → (toFiniteMDP M).toPolicyModel.piValue σ₀ k = M.vstar := by
  obtain ⟨K, hK⟩ := (toFiniteMDP M).exists_pi_terminates_finite σ₀
  exact ⟨K, fun k hk => (hK k hk).trans (pi_vstar_eq M)⟩

/-! ### Modified policy iteration (7.4), p. 377 -/

/-- HM, (7.4), p. 377: the iterates `w¹ = v⁰`, `w^{s+1} = u + βQ¹wˢ`; `v¹ = w^{k+1}`. -/
def mpiInner (σ : X → A) (v₀ : X → ℝ) : ℕ → X → ℝ
  | 0 => v₀
  | s + 1 => M.Tσ σ (mpiInner σ v₀ s)

omit [DecidableEq X] [DecidableEq A] in
/-- HM, (7.4), p. 377: `w^{s+1} = u + βQ¹wˢ` is the policy operator `T_{h¹}`, so
`v¹ = w^{k+1} = T_{h¹}ᵏ v⁰` (`k` applications). -/
theorem eq_7_4 (σ : X → A) (v₀ : X → ℝ) (k : ℕ) :
    mpiInner M σ v₀ k = (M.Tσ σ)^[k] v₀ ∧
      ∀ s, mpiInner M σ v₀ (s + 1) = M.rσ σ + M.β • (M.Pσ σ *ᵥ mpiInner M σ v₀ s) := by
  refine ⟨?_, fun s => M.Tσ_eq σ _⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- HM, p. 377, the rate of modified policy iteration in precise form: once the policy `h¹` is
optimal, `‖v¹ − v*‖ ≤ βᵏ‖v⁰ − v*‖` for `v¹ = T_{h¹}ᵏ v⁰`. -/
theorem mpi_rate_settled {σ : X → A} (hσ : M.IsOptimal σ) (v₀ : X → ℝ) (k : ℕ) :
    ‖(M.Tσ σ)^[k] v₀ - M.vstar‖ ≤ M.β ^ k * ‖v₀ - M.vstar‖ := by
  rw [← hσ.2]
  exact (M.isContractionOn_Tσ σ).norm_iterate_sub_fixedPt_le (Set.mem_univ _) (Set.mem_univ _)
    (M.isFixedPt_vσ σ) k

/-- The one-state, one-action MDP with zero reward and discount factor `β`. -/
noncomputable def mpiExample (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) : MDP (Fin 1) (Fin 1) where
  Γ _ := univ
  Γ_nonempty _ := univ_nonempty
  β := β
  β_pos := hβ0
  β_lt_one := hβ1
  r _ _ := 0
  P _ _ _ := 1
  P_nonneg _ _ _ := zero_le_one
  P_rowsum _ _ := by simp

/-- HM, p. 377, "this algorithm achieves linear convergence at rate `β^{k+1}`": with the
indexing of (7.4) (`v¹ = T_{h¹}ᵏ v⁰`) the rate is `βᵏ`, not `β^{k+1}`. In the one-state example
the policy is optimal and `‖v¹ − v*‖ = βᵏ‖v⁰ − v*‖ > β^{k+1}‖v⁰ − v*‖` for `v⁰ = 1`. -/
theorem mpi_rate_counterexample (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (k : ℕ) :
    let M := mpiExample β hβ0 hβ1
    M.IsOptimal (fun _ => 0) ∧
      ‖(M.Tσ (fun _ => 0))^[k] (fun _ => 1) - M.vstar‖ = β ^ k * ‖(fun _ => (1 : ℝ)) - M.vstar‖ ∧
      β ^ (k + 1) * ‖(fun _ => (1 : ℝ)) - M.vstar‖ <
        ‖(M.Tσ (fun _ => 0))^[k] (fun _ => 1) - M.vstar‖ := by
  intro M
  have hT : ∀ v : Fin 1 → ℝ, M.Tσ (fun _ => 0) v = β • v := by
    intro v
    funext x
    simp [MDP.Tσ, MDP.B, M, mpiExample, Fin.fin_one_eq_zero x]
  have hit : ∀ j, (M.Tσ (fun _ => 0))^[j] (fun _ => 1) = fun _ => β ^ j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, hT]
      funext x
      simp [pow_succ, mul_comm]
  have hstar : M.vstar = 0 := by
    symm
    apply M.eq_vstar_of_isFixedPt
    funext x
    change (M.Γ x).sup' (M.Γ_nonempty x) (M.B 0 x) = 0
    simp [MDP.B, M, mpiExample]
  have hopt : M.IsOptimal (fun _ => 0) :=
    ⟨fun _ => mem_univ _, by
      rw [hstar]
      symm
      apply M.eq_vσ_of_isFixedPt
      rw [Function.IsFixedPt, hT, smul_zero]⟩
  have hn : ∀ c : ℝ, ‖(fun _ => c : Fin 1 → ℝ)‖ = |c| := by
    intro c
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun _ => le_of_eq ?_) ?_
    · rw [Real.norm_eq_abs]
    · have := norm_le_pi_norm (fun _ => c : Fin 1 → ℝ) 0
      rwa [Real.norm_eq_abs] at this
  have e1 : (M.Tσ (fun _ => 0))^[k] (fun _ => 1) - M.vstar = fun _ => β ^ k := by
    rw [hit, hstar, sub_zero]
  have e2 : (fun _ => (1 : ℝ)) - M.vstar = fun _ => 1 := by
    rw [hstar, sub_zero]
  refine ⟨hopt, ?_, ?_⟩
  · rw [e1, e2, hn, hn, abs_one, mul_one, abs_of_pos (pow_pos hβ0 k)]
  · rw [e1, e2, hn, hn, abs_one, mul_one, abs_of_pos (pow_pos hβ0 k), pow_succ]
    have := pow_pos hβ0 k
    nlinarith

end HM.ValueFunctionIteration
