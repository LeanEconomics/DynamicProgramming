import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Markov matrices, contractions and Blackwell's condition: the shared vocabulary

Sargent and Stachurski, *Dynamic Programming*, Volume 1, Chapter 5 builds on
Markov matrices (§2.3.1.3), the contraction machinery of §1.2.2, Blackwell's
condition (Lemma 2.2.4), the comparison of fixed points of ordered operators
(Proposition 2.2.7) and the estimate `|max f − max g| ≤ max |f − g|`
(Lemma 2.2.2). Each chapter project is self-contained, so these are restated
here with short Mathlib proofs.
-/

open Finset Matrix Filter Topology Function

namespace SargentStachurski.MarkovDecisionProcesses

variable {X : Type*} [Fintype X]

/-- A stochastic (Markov) matrix on the finite state space `X` (Vol. 1, p. 71): nonnegative with
unit row sums. -/
structure IsMarkov (P : Matrix X X ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ P x x'
  rowsum : ∀ x, ∑ x', P x x' = 1

/-- A distribution on `X` (Vol. 1, p. 31): nonnegative and summing to one. -/
structure IsDistribution (ψ : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ψ x
  sum_eq_one : ∑ x, ψ x = 1

/-- `(Ph)(x) = ∑ h(x')P(x, x')`, Vol. 1 (3.12). -/
theorem mulVec_apply_eq (P : Matrix X X ℝ) (h : X → ℝ) (x : X) :
    (P *ᵥ h) x = ∑ x', h x' * P x x' := by
  simp only [mulVec, dotProduct, mul_comm]

theorem IsMarkov.mul {P Q : Matrix X X ℝ} (hP : IsMarkov P) (hQ : IsMarkov Q) :
    IsMarkov (P * Q) where
  nonneg x x' := by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (hP.nonneg x z) (hQ.nonneg z x')
  rowsum x := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, hQ.rowsum, mul_one, hP.rowsum]

/-- `Pᵏ` is Markov. -/
theorem IsMarkov.pow [DecidableEq X] {P : Matrix X X ℝ} (hP : IsMarkov P) (k : ℕ) :
    IsMarkov (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun x x' => ?_, fun x => ?_⟩
    · simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · simp [pow_zero, Matrix.one_apply]
  | succ k ih => rw [pow_succ]; exact ih.mul hP

/-- A Markov matrix preserves `≤` on functions. -/
theorem IsMarkov.mulVec_le_mulVec {P : Matrix X X ℝ} (hP : IsMarkov P) {f g : X → ℝ} (hfg : f ≤ g) :
    P *ᵥ f ≤ P *ᵥ g := fun x =>
  sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hfg x') (hP.nonneg x x')

/-- `P𝟙 = 𝟙`: constants are fixed by a Markov matrix. -/
theorem IsMarkov.mulVec_const {P : Matrix X X ℝ} (hP : IsMarkov P) (c : ℝ) :
    P *ᵥ (fun _ => c) = fun _ => c := by
  funext x
  simp only [mulVec, dotProduct, ← sum_mul, hP.rowsum, one_mul]

/-- `|Ph(x)| ≤ ‖h‖_∞` (Vol. 1, Ex 3.2.1). -/
theorem IsMarkov.abs_mulVec_le {P : Matrix X X ℝ} (hP : IsMarkov P) (h : X → ℝ) (x : X) :
    |(P *ᵥ h) x| ≤ ‖h‖ := by
  have hb : ∀ x', |h x'| ≤ ‖h‖ := fun x' => by
    have := norm_le_pi_norm h x'
    rwa [Real.norm_eq_abs] at this
  calc |(P *ᵥ h) x| = |∑ x', P x x' * h x'| := rfl
    _ ≤ ∑ x', |P x x' * h x'| := abs_sum_le_sum_abs _ _
    _ = ∑ x', P x x' * |h x'| := sum_congr rfl fun x' _ => by
        rw [abs_mul, abs_of_nonneg (hP.nonneg x x')]
    _ ≤ ∑ x', P x x' * ‖h‖ :=
        sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hb x') (hP.nonneg x x')
    _ = ‖h‖ := by rw [← sum_mul, hP.rowsum, one_mul]

/-- `‖Ph‖_∞ ≤ ‖h‖_∞`. -/
theorem IsMarkov.norm_mulVec_le {P : Matrix X X ℝ} (hP : IsMarkov P) (h : X → ℝ) :
    ‖P *ᵥ h‖ ≤ ‖h‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro x
  rw [Real.norm_eq_abs]
  exact hP.abs_mulVec_le h x

/-- `|(Pf)(x) − (Pg)(x)| ≤ ‖f − g‖_∞`. -/
theorem IsMarkov.abs_mulVec_sub_le {P : Matrix X X ℝ} (hP : IsMarkov P) (f g : X → ℝ) (x : X) :
    |(P *ᵥ f) x - (P *ᵥ g) x| ≤ ‖f - g‖ := by
  have := hP.abs_mulVec_le (f - g) x
  rwa [mulVec_sub, Pi.sub_apply] at this

/-- Global stability (Vol. 1, p. 22). -/
def GloballyStable {U : Type*} [TopologicalSpace U] (T : U → U) : Prop :=
  ∃ u' : U, IsFixedPt T u' ∧ (∀ v, IsFixedPt T v → v = u') ∧
    ∀ u, Tendsto (fun k : ℕ => T^[k] u) atTop (𝓝 u')

variable {E : Type*} [NormedAddCommGroup E]

/-- A contraction of modulus `L` on `U` (Vol. 1, (1.17)). -/
structure IsContractionOn (T : E → E) (U : Set E) (L : ℝ) : Prop where
  mapsTo : Set.MapsTo T U U
  nonneg : 0 ≤ L
  lt_one : L < 1
  norm_sub_le : ∀ u ∈ U, ∀ v ∈ U, ‖T u - T v‖ ≤ L * ‖u - v‖

namespace IsContractionOn

variable {T : E → E} {U : Set E} {L : ℝ}

theorem fixedPt_unique (h : IsContractionOn T U L) {u v : E} (hu : u ∈ U) (hv : v ∈ U)
    (hfu : IsFixedPt T u) (hfv : IsFixedPt T v) : u = v := by
  have hb := h.norm_sub_le u hu v hv
  rw [hfu.eq, hfv.eq] at hb
  have hnn : 0 ≤ ‖u - v‖ := norm_nonneg _
  have hpos : 0 < 1 - L := by linarith [h.lt_one]
  have : ‖u - v‖ ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this hnn))

theorem iterate_mem (h : IsContractionOn T U L) {u : E} (hu : u ∈ U) (k : ℕ) : T^[k] u ∈ U := by
  induction k with
  | zero => simpa using hu
  | succ k ih => rw [iterate_succ_apply']; exact h.mapsTo ih

theorem norm_iterate_sub_fixedPt_le (h : IsContractionOn T U L) {u u' : E} (hu : u ∈ U)
    (hu' : u' ∈ U) (hfix : IsFixedPt T u') (k : ℕ) :
    ‖T^[k] u - u'‖ ≤ L ^ k * ‖u - u'‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    calc ‖T (T^[k] u) - u'‖ = ‖T (T^[k] u) - T u'‖ := by rw [hfix.eq]
      _ ≤ L * ‖T^[k] u - u'‖ := h.norm_sub_le _ (h.iterate_mem hu k) _ hu'
      _ ≤ L * (L ^ k * ‖u - u'‖) := mul_le_mul_of_nonneg_left ih h.nonneg
      _ = L ^ (k + 1) * ‖u - u'‖ := by ring

theorem tendsto_iterate_fixedPt (h : IsContractionOn T U L) {u u' : E} (hu : u ∈ U) (hu' : u' ∈ U)
    (hfix : IsFixedPt T u') : Tendsto (fun k : ℕ => T^[k] u) atTop (𝓝 u') := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  refine squeeze_zero (fun _ => norm_nonneg _) (h.norm_iterate_sub_fixedPt_le hu hu' hfix) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.lt_one).mul_const ‖u - u'‖

/-- Banach's theorem (Vol. 1, Theorem 1.2.3), existence, from Mathlib's `ContractingWith`. -/
theorem exists_fixedPt [CompleteSpace E] (h : IsContractionOn T U L) (hU : IsClosed U)
    (hne : U.Nonempty) : ∃ u' ∈ U, IsFixedPt T u' := by
  have : CompleteSpace U := hU.completeSpace_coe
  have : Nonempty U := hne.to_subtype
  let T' : U → U := h.mapsTo.restrict T U U
  have hT' : ContractingWith ⟨L, h.nonneg⟩ T' := by
    refine ⟨by exact_mod_cast h.lt_one, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [T', Set.MapsTo.val_restrict_apply, Subtype.dist_eq, dist_eq_norm]
    exact h.norm_sub_le x x.2 y y.2
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : U, IsFixedPt T' u₀ := ⟨_, hT'.fixedPoint_isFixedPt⟩
  exact ⟨u₀.1, u₀.2, congrArg Subtype.val hu₀⟩

/-- A contraction on the whole of a complete space is globally stable (Vol. 1, Theorem 1.2.3). -/
theorem globallyStable_univ [CompleteSpace E] (h : IsContractionOn T Set.univ L) :
    GloballyStable T := by
  obtain ⟨u', -, hu'⟩ := h.exists_fixedPt isClosed_univ ⟨0, Set.mem_univ 0⟩
  exact ⟨u', hu', fun v hv => h.fixedPt_unique (Set.mem_univ v) (Set.mem_univ u') hv hu',
    fun u => h.tendsto_iterate_fixedPt (Set.mem_univ u) (Set.mem_univ u') hu'⟩

end IsContractionOn

omit [Fintype X] in
/-- Vol. 1, Proposition 2.2.7, in the form used here: if `S ≤ T` pointwise, `T` is order
preserving and its iterates from any point converge to `u_T`, then every fixed point of `S` lies
below `u_T`. The ambient space is `ℝ^X` with the pointwise order. -/
theorem fixedPt_le_of_le {S T : (X → ℝ) → (X → ℝ)} (hST : ∀ v, S v ≤ T v) (hT : Monotone T)
    {uS uT : X → ℝ} (huS : IsFixedPt S uS) (hlim : Tendsto (fun k : ℕ => T^[k] uS) atTop (𝓝 uT)) :
    uS ≤ uT := by
  have hle : ∀ k : ℕ, uS ≤ T^[k] uS := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      calc uS = S uS := huS.eq.symm
        _ ≤ T uS := hST uS
        _ ≤ T (T^[k] uS) := hT ih
  intro x
  exact ge_of_tendsto' (tendsto_pi_nhds.1 hlim x) fun k => hle k x

omit [Fintype X] in
/-- If `u ≤ Tu`, `T` is order preserving and `Tᵏu → u*`, then `u ≤ u*`: the monotone-improvement
step behind Howard policy iteration. -/
theorem le_fixedPt_of_le_apply {T : (X → ℝ) → (X → ℝ)} (hT : Monotone T) {u u' : X → ℝ}
    (hu : u ≤ T u) (hlim : Tendsto (fun k : ℕ => T^[k] u) atTop (𝓝 u')) : u ≤ u' := by
  have hle : ∀ k : ℕ, u ≤ T^[k] u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      exact hu.trans (hT ih)
  intro x
  exact ge_of_tendsto' (tendsto_pi_nhds.1 hlim x) fun k => hle k x

/-- Blackwell's condition (Vol. 1, Lemma 2.2.4) on all of `ℝ^X`: an order-preserving `T` with
`T(u + c) ≤ Tu + βc` for `c ≥ 0` is a contraction of modulus `β` in the supremum norm. -/
theorem isContractionOn_of_blackwell {T : (X → ℝ) → (X → ℝ)} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hmono : Monotone T)
    (hdisc : ∀ u : X → ℝ, ∀ c : ℝ, 0 ≤ c → T (u + fun _ : X => c) ≤ T u + fun _ : X => β * c) :
    IsContractionOn T Set.univ β := by
  refine ⟨Set.mapsTo_univ _ _, hβ0, hβ1, fun u _ v _ => ?_⟩
  have key : ∀ u v : X → ℝ, ∀ x : X, T u x - T v x ≤ β * ‖u - v‖ := by
    intro u v x
    have hle : u ≤ v + fun _ : X => ‖u - v‖ := fun y => by
      have := norm_le_pi_norm (u - v) y
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      simp only [Pi.add_apply]
      linarith [le_abs_self (u y - v y)]
    have h1 := hmono hle x
    have h2 := hdisc v ‖u - v‖ (norm_nonneg _) x
    simp only [Pi.add_apply] at h1 h2
    linarith
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hβ0 (norm_nonneg _))]
  intro x
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  refine ⟨key u v x, ?_⟩
  have := key v u x
  rwa [norm_sub_rev] at this

omit [Fintype X] in
/-- Vol. 1, Lemma 2.2.2: for a nonempty finite `D`, `|max f − max g| ≤ max |f − g|`. -/
theorem abs_sup'_sub_sup'_le {D : Type*} {s : Finset D} (hs : s.Nonempty) (f g : D → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs fun z => |f z - g z| := by
  have key : ∀ f g : D → ℝ, s.sup' hs f - s.sup' hs g ≤ s.sup' hs fun z => |f z - g z| := by
    intro f g
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le hs f fun z hz => ?_
    calc f z = (f z - g z) + g z := by ring
      _ ≤ |f z - g z| + g z := add_le_add (le_abs_self _) le_rfl
      _ ≤ (s.sup' hs fun z => |f z - g z|) + s.sup' hs g :=
          add_le_add (Finset.le_sup' (fun z => |f z - g z|) hz) (Finset.le_sup' g hz)
  rw [abs_sub_le_iff]
  refine ⟨key f g, ?_⟩
  have := key g f
  simpa [abs_sub_comm] using this

end SargentStachurski.MarkovDecisionProcesses

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Markov decision processes, policies and lifetime values

Sargent and Stachurski, *Dynamic Programming*, Volume 1, §5.1.1 and §5.1.3.1
(pp. 128–136).

An MDP is `M = (Γ, β, r, P)`: a nonempty feasible correspondence `Γ`, a
discount factor `β ∈ (0, 1)`, a reward `r` and a stochastic kernel `P` from the
feasible state–action pairs `G` to `X`. Here `r` and `P` are given on all of
`X × A`, with `P(x, a, ·)` a distribution for every `a`; off `G` their values
never enter, since maximisation is over `Γ(x)` and policies are feasible.

A feasible policy `σ` induces the Markov matrix `P_σ(x, x') = P(x, σ(x), x')`
and reward `r_σ(x) = r(x, σ(x))`; its lifetime value is
`v_σ = ∑ βᵗP_σᵗ r_σ = (I − βP_σ)⁻¹ r_σ`, (5.18), the unique fixed point of the
policy operator `T_σ v = r_σ + βP_σ v`, (5.19)–(5.20), which is an
order-preserving contraction of modulus `β` (Exercise 5.1.7). Exercise 5.1.6
bounds `v_σ`, Exercises 5.1.8–5.1.9 identify the iterates `T_σᵏ v` with
truncated discounted sums.
-/

open Finset Matrix Filter Topology Function

namespace SargentStachurski.MarkovDecisionProcesses

/-- A Markov decision process `M = (Γ, β, r, P)` on the finite state space `X` and action space
`A` (p. 129). -/
structure MDP (X A : Type*) [Fintype X] [Fintype A] where
  Γ : X → Finset A
  Γ_nonempty : ∀ x, (Γ x).Nonempty
  β : ℝ
  β_pos : 0 < β
  β_lt_one : β < 1
  r : X → A → ℝ
  P : X → A → X → ℝ
  P_nonneg : ∀ x a x', 0 ≤ P x a x'
  P_rowsum : ∀ x a, ∑ x', P x a x' = 1

namespace MDP

variable {X A : Type*} [Fintype X] [Fintype A] (M : MDP X A)

/-- The feasible state–action pairs `G = {(x, a) : a ∈ Γ(x)}` (p. 129). -/
def Feasible (x : X) (a : A) : Prop := a ∈ M.Γ x

/-- A feasible policy (5.16): `σ(x) ∈ Γ(x)` for all `x`. -/
abbrev IsFeasible (σ : X → A) : Prop := ∀ x, σ x ∈ M.Γ x

/-- The set `Σ` of feasible policies (5.16), as a subtype. -/
abbrev Policy := {σ : X → A // M.IsFeasible σ}

/-- A feasible policy exists: choose any feasible action in each state. -/
noncomputable def defaultPolicy : M.Policy :=
  ⟨fun x => (M.Γ_nonempty x).choose, fun x => (M.Γ_nonempty x).choose_spec⟩

theorem policy_nonempty : Nonempty M.Policy := ⟨M.defaultPolicy⟩

/-- The row `P(x, a, ·)` is a distribution. -/
theorem isDistribution_P (x : X) (a : A) : IsDistribution (M.P x a) :=
  ⟨M.P_nonneg x a, M.P_rowsum x a⟩

/-- The closed-loop transition matrix `P_σ(x, x') = P(x, σ(x), x')` (p. 134). -/
def Pσ (σ : X → A) : Matrix X X ℝ := Matrix.of fun x x' => M.P x (σ x) x'

theorem Pσ_apply (σ : X → A) (x x' : X) : M.Pσ σ x x' = M.P x (σ x) x' := rfl

/-- `P_σ ∈ M(ℝ^X)` (p. 134). -/
theorem isMarkov_Pσ (σ : X → A) : IsMarkov (M.Pσ σ) :=
  ⟨fun x x' => M.P_nonneg x (σ x) x', fun x => M.P_rowsum x (σ x)⟩

/-- The reward under `σ`: `r_σ(x) = r(x, σ(x))` (p. 134). -/
def rσ (σ : X → A) : X → ℝ := fun x => M.r x (σ x)

/-- The action value `B(x, a, v) = r(x, a) + β ∑ v(x')P(x, a, x')`, the expression maximised in
the Bellman equation (5.2). -/
def B (v : X → ℝ) (x : X) (a : A) : ℝ := M.r x a + M.β * ∑ x', v x' * M.P x a x'

/-- The policy operator (5.19): `(T_σ v)(x) = r(x, σ(x)) + β ∑ v(x')P(x, σ(x), x')`. -/
def Tσ (σ : X → A) (v : X → ℝ) : X → ℝ := fun x => M.B v x (σ x)

theorem Tσ_apply (σ : X → A) (v : X → ℝ) (x : X) :
    M.Tσ σ v x = M.r x (σ x) + M.β * ∑ x', v x' * M.P x (σ x) x' := rfl

/-- (5.20): `T_σ v = r_σ + βP_σ v`. -/
theorem Tσ_eq (σ : X → A) (v : X → ℝ) : M.Tσ σ v = M.rσ σ + M.β • (M.Pσ σ *ᵥ v) := by
  funext x
  simp only [Tσ, B, rσ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_apply_eq, Pσ_apply]

/-- Exercise 5.1.7 (i), p. 135: `T_σ` is an order-preserving self-map on `ℝ^X`. -/
theorem Tσ_monotone (σ : X → A) : Monotone (M.Tσ σ) := by
  intro v v' hvv' x
  simp only [Tσ_apply]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun x' _ => ?_) M.β_pos.le)
  exact mul_le_mul_of_nonneg_right (hvv' x') (M.P_nonneg x (σ x) x')

/-- `|(T_σ v)(x) − (T_σ v')(x)| ≤ β‖v − v'‖`. -/
theorem abs_Tσ_sub_le (σ : X → A) (v v' : X → ℝ) (x : X) :
    |M.Tσ σ v x - M.Tσ σ v' x| ≤ M.β * ‖v - v'‖ := by
  simp only [Tσ_apply]
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg M.β_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ M.β_pos.le
  have := (M.isMarkov_Pσ σ).abs_mulVec_sub_le v v' x
  simp only [mulVec_apply_eq, Pσ_apply] at this
  exact this

/-- Exercise 5.1.7 (ii), p. 135: `T_σ` is a contraction of modulus `β` on `ℝ^X` under the supremum
norm. -/
theorem isContractionOn_Tσ (σ : X → A) : IsContractionOn (M.Tσ σ) Set.univ M.β where
  mapsTo := Set.mapsTo_univ _ _
  nonneg := M.β_pos.le
  lt_one := M.β_lt_one
  norm_sub_le v _ v' _ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.β_pos.le (norm_nonneg _))]
    intro x
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact M.abs_Tσ_sub_le σ v v' x

/-- The `σ`-value function `v_σ` (5.17)–(5.18), p. 134: the unique fixed point of `T_σ`. -/
noncomputable def vσ (σ : X → A) : X → ℝ :=
  Classical.choose ((M.isContractionOn_Tσ σ).exists_fixedPt isClosed_univ ⟨0, Set.mem_univ 0⟩)

/-- Exercise 5.1.7 (iii), p. 135: `v_σ` is a fixed point of `T_σ`. -/
theorem isFixedPt_vσ (σ : X → A) : IsFixedPt (M.Tσ σ) (M.vσ σ) :=
  (Classical.choose_spec
    ((M.isContractionOn_Tσ σ).exists_fixedPt isClosed_univ ⟨0, Set.mem_univ 0⟩)).2

/-- Exercise 5.1.7 (iii), p. 135: `v_σ` is the only fixed point of `T_σ` in `ℝ^X`. -/
theorem eq_vσ_of_isFixedPt (σ : X → A) {v : X → ℝ} (hv : IsFixedPt (M.Tσ σ) v) : v = M.vσ σ :=
  (M.isContractionOn_Tσ σ).fixedPt_unique (Set.mem_univ v) (Set.mem_univ _) hv (M.isFixedPt_vσ σ)

/-- Exercise 5.1.7 (iv), p. 135: `T_σᵏ v → v_σ` for every `v ∈ ℝ^X`. -/
theorem tendsto_iterate_Tσ (σ : X → A) (v : X → ℝ) :
    Tendsto (fun k : ℕ => (M.Tσ σ)^[k] v) atTop (𝓝 (M.vσ σ)) :=
  (M.isContractionOn_Tσ σ).tendsto_iterate_fixedPt (Set.mem_univ v) (Set.mem_univ _)
    (M.isFixedPt_vσ σ)

/-- `v_σ = r_σ + βP_σ v_σ`. -/
theorem vσ_eq (σ : X → A) : M.vσ σ = M.rσ σ + M.β • (M.Pσ σ *ᵥ M.vσ σ) := by
  rw [← Tσ_eq]
  exact (M.isFixedPt_vσ σ).eq.symm

/-- `‖βP_σ u‖ ≤ β‖u‖`. -/
theorem norm_smul_Pσ_mulVec_le (σ : X → A) (u : X → ℝ) :
    ‖M.β • (M.Pσ σ *ᵥ u)‖ ≤ M.β * ‖u‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg M.β_pos.le]
  exact mul_le_mul_of_nonneg_left ((M.isMarkov_Pσ σ).norm_mulVec_le u) M.β_pos.le

/-- `I − βP_σ` is invertible: `u = βP_σ u` forces `‖u‖ ≤ β‖u‖`. -/
theorem isUnit_one_sub_smul_Pσ [DecidableEq X] (σ : X → A) : IsUnit (1 - M.β • M.Pσ σ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hd : (1 - M.β • M.Pσ σ) *ᵥ (u - v) = 0 := by
    rw [mulVec_sub]
    exact sub_eq_zero.2 huv
  rw [sub_mulVec, one_mulVec, sub_eq_zero, smul_mulVec] at hd
  have hnorm : ‖u - v‖ ≤ M.β * ‖u - v‖ := by
    calc ‖u - v‖ = ‖M.β • (M.Pσ σ *ᵥ (u - v))‖ := by rw [← hd]
      _ ≤ M.β * ‖u - v‖ := M.norm_smul_Pσ_mulVec_le σ _
  have : ‖u - v‖ ≤ 0 := by nlinarith [norm_nonneg (u - v), M.β_lt_one]
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this (norm_nonneg _)))

/-- (5.18), p. 135: `v_σ = (I − βP_σ)⁻¹ r_σ`, by Lemma 3.2.1. -/
theorem vσ_eq_inv [DecidableEq X] (σ : X → A) : M.vσ σ = (1 - M.β • M.Pσ σ)⁻¹ *ᵥ M.rσ σ := by
  have hunit := M.isUnit_one_sub_smul_Pσ σ
  have h1 : (1 - M.β • M.Pσ σ) *ᵥ M.vσ σ = M.rσ σ := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_iff_eq_add]
    exact M.vσ_eq σ
  calc M.vσ σ = (1 - M.β • M.Pσ σ)⁻¹ *ᵥ ((1 - M.β • M.Pσ σ) *ᵥ M.vσ σ) := by
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
          one_mulVec]
    _ = (1 - M.β • M.Pσ σ)⁻¹ *ᵥ M.rσ σ := by rw [h1]

/-- `‖βᵗP_σᵗ u‖ ≤ βᵗ‖u‖`. -/
theorem norm_pow_smul_mulVec_le [DecidableEq X] (σ : X → A) (u : X → ℝ) (t : ℕ) :
    ‖M.β ^ t • (M.Pσ σ ^ t *ᵥ u)‖ ≤ M.β ^ t * ‖u‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg M.β_pos.le t)]
  exact mul_le_mul_of_nonneg_left (((M.isMarkov_Pσ σ).pow t).norm_mulVec_le u)
    (pow_nonneg M.β_pos.le t)

/-- (5.18): the series `∑ₜ βᵗP_σᵗ r_σ` converges. -/
theorem summable_pow_smul_mulVec [DecidableEq X] (σ : X → A) :
    Summable fun t : ℕ => M.β ^ t • (M.Pσ σ ^ t *ᵥ M.rσ σ) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one M.β_pos.le M.β_lt_one).mul_right
    ‖M.rσ σ‖) (M.norm_pow_smul_mulVec_le σ _)

/-- Exercise 5.1.9 (p. 136) in matrix form: `T_σᵏ v = ∑_{t<k} βᵗP_σᵗ r_σ + βᵏP_σᵏ v`, the payoff
from following `σ` for `k` periods with terminal payoff `v`, the expectations being the entries
of `P_σᵗ`. -/
theorem iterate_Tσ_eq [DecidableEq X] (σ : X → A) (v : X → ℝ) (k : ℕ) :
    (M.Tσ σ)^[k] v =
      (∑ t ∈ range k, M.β ^ t • (M.Pσ σ ^ t *ᵥ M.rσ σ)) +
        M.β ^ k • (M.Pσ σ ^ k *ᵥ v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, Tσ_eq, sum_range_succ', pow_zero, one_smul, pow_zero, one_mulVec]
    have h1 : ∀ (w : X → ℝ) (t : ℕ),
        M.β • (M.Pσ σ *ᵥ (M.β ^ t • (M.Pσ σ ^ t *ᵥ w))) =
          M.β ^ (t + 1) • (M.Pσ σ ^ (t + 1) *ᵥ w) := by
      intro w t
      rw [mulVec_smul, mulVec_mulVec, smul_smul, ← pow_succ', ← pow_succ']
    rw [mulVec_add, smul_add, mulVec_sum, smul_sum]
    simp only [h1]
    abel

/-- Exercise 5.1.8 (p. 135): starting from `v ≡ 0`, `T_σᵏ 0 = ∑_{t<k} βᵗP_σᵗ r_σ`. -/
theorem iterate_Tσ_zero [DecidableEq X] (σ : X → A) (k : ℕ) :
    (M.Tσ σ)^[k] 0 = ∑ t ∈ range k, M.β ^ t • (M.Pσ σ ^ t *ᵥ M.rσ σ) := by
  rw [iterate_Tσ_eq]
  simp

/-- (5.18) as a series: `v_σ = ∑ₜ βᵗP_σᵗ r_σ`. -/
theorem vσ_eq_tsum [DecidableEq X] (σ : X → A) :
    M.vσ σ = ∑' t : ℕ, M.β ^ t • (M.Pσ σ ^ t *ᵥ M.rσ σ) := by
  have hs := M.summable_pow_smul_mulVec σ
  have hlim := hs.hasSum.tendsto_sum_nat
  have hiter : (fun k : ℕ => ∑ t ∈ range k, M.β ^ t • (M.Pσ σ ^ t *ᵥ M.rσ σ)) =
      fun k => (M.Tσ σ)^[k] 0 := funext fun k => (M.iterate_Tσ_zero σ k).symm
  rw [hiter] at hlim
  exact tendsto_nhds_unique (M.tendsto_iterate_Tσ σ 0) hlim

/-- Exercise 5.1.6 (p. 135): if `|r| ≤ R` on the feasible pairs used by `σ`, then
`−R/(1 − β) ≤ v_σ ≤ R/(1 − β)`. -/
theorem abs_vσ_le (σ : X → A) {R : ℝ} (hR : ∀ x, |M.r x (σ x)| ≤ R) (x : X) :
    |M.vσ σ x| ≤ R / (1 - M.β) := by
  have hβ : 0 < 1 - M.β := by linarith [M.β_lt_one]
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR x)
  set C : ℝ := R / (1 - M.β) with hC
  have hCeq : R + M.β * C = C := by
    rw [hC]
    field_simp
    ring
  set S : Set (X → ℝ) := {v | ∀ y, |v y| ≤ C} with hS
  have hclosed : IsClosed S := by
    have : S = ⋂ y, {v : X → ℝ | |v y| ≤ C} := by ext; simp [hS]
    rw [this]
    exact isClosed_iInter fun y => isClosed_le (continuous_abs.comp (continuous_apply y))
      continuous_const
  have hmaps : ∀ v ∈ S, M.Tσ σ v ∈ S := by
    intro v hv y
    rw [Tσ_apply]
    calc |M.r y (σ y) + M.β * ∑ x', v x' * M.P y (σ y) x'|
        ≤ |M.r y (σ y)| + M.β * |∑ x', v x' * M.P y (σ y) x'| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg M.β_pos.le]
      _ ≤ R + M.β * C := by
          refine add_le_add (hR y) (mul_le_mul_of_nonneg_left ?_ M.β_pos.le)
          calc |∑ x', v x' * M.P y (σ y) x'| ≤ ∑ x', |v x'| * M.P y (σ y) x' := by
                refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x' _ => ?_)
                rw [abs_mul, abs_of_nonneg (M.P_nonneg y (σ y) x')]
            _ ≤ ∑ x', C * M.P y (σ y) x' := sum_le_sum fun x' _ =>
                mul_le_mul_of_nonneg_right (hv x') (M.P_nonneg y (σ y) x')
            _ = C := by rw [← mul_sum, M.P_rowsum, mul_one]
      _ = C := hCeq
  have hiter : ∀ k : ℕ, (M.Tσ σ)^[k] 0 ∈ S := by
    intro k
    induction k with
    | zero => intro y; simp only [iterate_zero, id, Pi.zero_apply, abs_zero]; positivity
    | succ k ih => rw [iterate_succ_apply']; exact hmaps _ ih
  exact hclosed.mem_of_tendsto (M.tendsto_iterate_Tσ σ 0) (Eventually.of_forall hiter) x

end MDP

end SargentStachurski.MarkovDecisionProcesses

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Optimality: the Bellman operator, greedy policies and the algorithms

Sargent and Stachurski, *Dynamic Programming*, Volume 1, §5.1.3.2–§5.1.4
(pp. 136–145).

The value function is `v* = ⋁_σ v_σ` over the finitely many feasible policies,
(5.21); `σ` is optimal if `v_σ = v*`. The Bellman operator (5.24) maximises the
action value over `Γ(x)`; a `v`-greedy policy attains that maximum, (5.22).
Exercises 5.1.10–5.1.12: the family `{T_σ v}` has least and greatest elements,
greedy policies exist and are exactly those with `T_σ v = Tv`, `T = ⋁_σ T_σ`,
and `T` is a contraction of modulus `β`. Proposition 5.1.1: `v*` is the unique
solution of the Bellman equation, `Tᵏv → v*`, Bellman's principle of
optimality holds, and an optimal policy exists (Exercise 5.1.13).

For the algorithms: Lemma 5.1.2 (`βP_σ` is a subgradient of `T` at `v` for a
`v`-greedy `σ`), the identity that makes Howard policy iteration a Newton step,
the monotone improvement step of HPI with its termination criterion, and the
observations that optimistic policy iteration with `m = 1` is VFI and that its
inner iterates converge to `v_σ` as `m → ∞`.
-/

open Finset Matrix Filter Topology Function

namespace SargentStachurski.MarkovDecisionProcesses

namespace MDP

variable {X A : Type*} [Fintype X] [Fintype A] (M : MDP X A)

/-- The Bellman operator (5.24): `(Tv)(x) = max_{a ∈ Γ(x)} {r(x, a) + β ∑ v(x')P(x, a, x')}`. -/
noncomputable def T (v : X → ℝ) : X → ℝ := fun x => (M.Γ x).sup' (M.Γ_nonempty x) (M.B v x)

theorem T_apply (v : X → ℝ) (x : X) :
    M.T v x = (M.Γ x).sup' (M.Γ_nonempty x) fun a => M.r x a + M.β * ∑ x', v x' * M.P x a x' := rfl

/-- `B(x, a, v) ≤ (Tv)(x)` for every feasible `a`. -/
theorem B_le_T (v : X → ℝ) {x : X} {a : A} (ha : a ∈ M.Γ x) : M.B v x a ≤ M.T v x :=
  Finset.le_sup' (M.B v x) ha

/-- `T_σ v ≤ Tv` for every feasible policy. -/
theorem Tσ_le_T (σ : M.Policy) (v : X → ℝ) : M.Tσ σ.1 v ≤ M.T v := fun x =>
  M.B_le_T v (σ.2 x)

/-- The action value is order preserving in `v`. -/
theorem B_mono {v v' : X → ℝ} (hvv' : v ≤ v') (x : X) (a : A) : M.B v x a ≤ M.B v' x a := by
  unfold B
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun x' _ => ?_) M.β_pos.le)
  exact mul_le_mul_of_nonneg_right (hvv' x') (M.P_nonneg x a x')

/-- `T` is an order-preserving self-map on `ℝ^X`. -/
theorem T_monotone : Monotone M.T := by
  intro v v' hvv' x
  exact Finset.sup'_mono_fun fun a _ => M.B_mono hvv' x a

/-- `|B(x, a, v) − B(x, a, v')| ≤ β‖v − v'‖`. -/
theorem abs_B_sub_le (v v' : X → ℝ) (x : X) (a : A) : |M.B v x a - M.B v' x a| ≤ M.β * ‖v - v'‖ :=
  M.abs_Tσ_sub_le (fun _ => a) v v' x

/-- Exercise 5.1.12 (p. 137): `T` is a contraction of modulus `β` on `ℝ^X` under the supremum
norm. -/
theorem isContractionOn_T : IsContractionOn M.T Set.univ M.β where
  mapsTo := Set.mapsTo_univ _ _
  nonneg := M.β_pos.le
  lt_one := M.β_lt_one
  norm_sub_le v _ v' _ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.β_pos.le (norm_nonneg _))]
    intro x
    rw [Pi.sub_apply, Real.norm_eq_abs, T_apply, T_apply]
    refine (abs_sup'_sub_sup'_le _ _ _).trans (Finset.sup'_le _ _ fun a _ => ?_)
    exact M.abs_B_sub_le v v' x a

/-! ### Greedy policies (5.22) -/

/-- A `v`-greedy policy (5.22), p. 136: feasible, and `σ(x)` maximises the action value over
`Γ(x)`. -/
def IsGreedy (v : X → ℝ) (σ : X → A) : Prop :=
  M.IsFeasible σ ∧ ∀ x, ∀ a ∈ M.Γ x, M.B v x a ≤ M.B v x (σ x)

/-- A `v`-greedy policy, chosen by maximising the action value in each state. -/
noncomputable def greedy (v : X → ℝ) : X → A := fun x =>
  ((M.Γ x).exists_max_image (M.B v x) (M.Γ_nonempty x)).choose

theorem greedy_mem (v : X → ℝ) (x : X) : M.greedy v x ∈ M.Γ x :=
  ((M.Γ x).exists_max_image (M.B v x) (M.Γ_nonempty x)).choose_spec.1

/-- Exercise 5.1.11 (i), p. 137: a `v`-greedy policy exists. -/
theorem isGreedy_greedy (v : X → ℝ) : M.IsGreedy v (M.greedy v) :=
  ⟨M.greedy_mem v, fun x a ha =>
    ((M.Γ x).exists_max_image (M.B v x) (M.Γ_nonempty x)).choose_spec.2 a ha⟩

/-- The greedy policy as an element of `Σ`. -/
noncomputable def greedyPolicy (v : X → ℝ) : M.Policy := ⟨M.greedy v, M.greedy_mem v⟩

/-- Exercise 5.1.11 (ii), p. 137: a feasible `σ` is `v`-greedy iff `T_σ v = Tv`. -/
theorem isGreedy_iff_Tσ_eq_T (v : X → ℝ) (σ : M.Policy) :
    M.IsGreedy v σ.1 ↔ M.Tσ σ.1 v = M.T v := by
  constructor
  · rintro ⟨-, h⟩
    funext x
    exact le_antisymm (M.B_le_T v (σ.2 x)) (Finset.sup'_le _ _ fun a ha => h x a ha)
  · intro h
    refine ⟨σ.2, fun x a ha => ?_⟩
    have := congrFun h x
    rw [Tσ] at this
    rw [this]
    exact M.B_le_T v ha

/-- For a `v`-greedy `σ`, `T_σ v = Tv`. -/
theorem Tσ_eq_T_of_isGreedy {v : X → ℝ} {σ : X → A} (hσ : M.IsGreedy v σ) : M.Tσ σ v = M.T v :=
  (M.isGreedy_iff_Tσ_eq_T v ⟨σ, hσ.1⟩).1 hσ

/-- Exercise 5.1.11 (iii), p. 137: `(Tv)(x) = max_σ (T_σ v)(x)`, i.e. `T = ⋁_σ T_σ`. -/
theorem T_apply_eq_sup' [DecidableEq X] [DecidableEq A] (v : X → ℝ) (x : X) :
    M.T v x =
      univ.sup' (univ_nonempty_iff.2 M.policy_nonempty) fun σ : M.Policy => M.Tσ σ.1 v x := by
  apply le_antisymm
  · have h := congrFun (M.Tσ_eq_T_of_isGreedy (M.isGreedy_greedy v)) x
    rw [← h]
    exact Finset.le_sup' (fun σ : M.Policy => M.Tσ σ.1 v x) (mem_univ (M.greedyPolicy v))
  · exact Finset.sup'_le _ _ fun σ _ => M.Tσ_le_T σ v x

/-- Exercise 5.1.10 (p. 136), greatest element: `Tv` is the greatest element of `{T_σ v}_σ`. -/
theorem isGreatest_T (v : X → ℝ) : IsGreatest (Set.range fun σ : M.Policy => M.Tσ σ.1 v) (M.T v) :=
  ⟨⟨M.greedyPolicy v, M.Tσ_eq_T_of_isGreedy (M.isGreedy_greedy v)⟩, by
    rintro _ ⟨σ, rfl⟩
    exact M.Tσ_le_T σ v⟩

/-- The policy that minimises the action value in each state. -/
noncomputable def antiGreedy (v : X → ℝ) : X → A := fun x =>
  ((M.Γ x).exists_min_image (M.B v x) (M.Γ_nonempty x)).choose

theorem antiGreedy_mem (v : X → ℝ) (x : X) : M.antiGreedy v x ∈ M.Γ x :=
  ((M.Γ x).exists_min_image (M.B v x) (M.Γ_nonempty x)).choose_spec.1

/-- Exercise 5.1.10 (p. 136), least element: `{T_σ v}_σ` has a least element, the value of the
policy that minimises the action value in each state. -/
theorem isLeast_Tσ_antiGreedy (v : X → ℝ) :
    IsLeast (Set.range fun σ : M.Policy => M.Tσ σ.1 v) (M.Tσ (M.antiGreedy v) v) :=
  ⟨⟨⟨M.antiGreedy v, M.antiGreedy_mem v⟩, rfl⟩, by
    rintro _ ⟨σ, rfl⟩ x
    exact ((M.Γ x).exists_min_image (M.B v x) (M.Γ_nonempty x)).choose_spec.2 _ (σ.2 x)⟩

/-! ### The value function and Proposition 5.1.1 -/

variable [DecidableEq X] [DecidableEq A]

/-- The value function (5.21), p. 136: `v*(x) = max_{σ ∈ Σ} v_σ(x)`. -/
noncomputable def vstar : X → ℝ := fun x =>
  univ.sup' (univ_nonempty_iff.2 M.policy_nonempty) fun σ : M.Policy => M.vσ σ.1 x

/-- `v_σ ≤ v*` for every feasible policy. -/
theorem vσ_le_vstar (σ : M.Policy) : M.vσ σ.1 ≤ M.vstar := fun x =>
  Finset.le_sup' (fun σ : M.Policy => M.vσ σ.1 x) (mem_univ σ)

/-- An optimal policy (p. 136): a feasible `σ` with `v_σ = v*`. -/
def IsOptimal (σ : X → A) : Prop := M.IsFeasible σ ∧ M.vσ σ = M.vstar

/-- **Proposition 5.1.1 (i)**, existence half (pp. 137–138): `v*` is a fixed point of `T`. -/
theorem isFixedPt_T_vstar : IsFixedPt M.T M.vstar := by
  obtain ⟨vbar, -, hvbar⟩ := M.isContractionOn_T.exists_fixedPt isClosed_univ ⟨0, Set.mem_univ 0⟩
  -- `v̄ ≤ v*`: `v̄` is the value of its own greedy policy
  have h1 : vbar ≤ M.vstar := by
    have hfix : IsFixedPt (M.Tσ (M.greedy vbar)) vbar := by
      rw [IsFixedPt, M.Tσ_eq_T_of_isGreedy (M.isGreedy_greedy vbar)]
      exact hvbar
    rw [M.eq_vσ_of_isFixedPt _ hfix]
    exact M.vσ_le_vstar (M.greedyPolicy vbar)
  -- `v* ≤ v̄`: each `v_σ ≤ v̄` by Proposition 2.2.7, since `T_σ ≤ T`
  have h2 : M.vstar ≤ vbar := by
    intro x
    refine Finset.sup'_le _ _ fun σ _ => ?_
    exact fixedPt_le_of_le (M.Tσ_le_T σ) M.T_monotone (M.isFixedPt_vσ σ.1)
      (M.isContractionOn_T.tendsto_iterate_fixedPt (Set.mem_univ _) (Set.mem_univ _) hvbar) x
  have : M.vstar = vbar := le_antisymm h2 h1
  rw [this]
  exact hvbar

/-- Proposition 5.1.1 (i), uniqueness half: `v*` is the only fixed point of `T` in `ℝ^X`. -/
theorem eq_vstar_of_isFixedPt {v : X → ℝ} (hv : IsFixedPt M.T v) : v = M.vstar :=
  M.isContractionOn_T.fixedPt_unique (Set.mem_univ v) (Set.mem_univ _) hv M.isFixedPt_T_vstar

/-- The Bellman equation (5.2): `v*(x) = max_{a ∈ Γ(x)} {r(x, a) + β ∑ v*(x')P(x, a, x')}`,
with `v*` its unique solution (Proposition 5.1.1 (i)). -/
theorem bellman_equation (x : X) :
    M.vstar x = (M.Γ x).sup' (M.Γ_nonempty x) fun a =>
      M.r x a + M.β * ∑ x', M.vstar x' * M.P x a x' :=
  (congrFun M.isFixedPt_T_vstar.eq x).symm

/-- Proposition 5.1.1 (ii): `Tᵏv → v*` for all `v ∈ ℝ^X` (value function iteration, §5.1.4.1). -/
theorem tendsto_iterate_T (v : X → ℝ) : Tendsto (fun k : ℕ => M.T^[k] v) atTop (𝓝 M.vstar) :=
  M.isContractionOn_T.tendsto_iterate_fixedPt (Set.mem_univ v) (Set.mem_univ _) M.isFixedPt_T_vstar

theorem norm_iterate_T_sub_vstar_le (v : X → ℝ) (k : ℕ) :
    ‖M.T^[k] v - M.vstar‖ ≤ M.β ^ k * ‖v - M.vstar‖ :=
  M.isContractionOn_T.norm_iterate_sub_fixedPt_le (Set.mem_univ v) (Set.mem_univ _)
    M.isFixedPt_T_vstar k

omit [DecidableEq X] [DecidableEq A] in
/-- `T` is globally stable on `ℝ^X` (p. 137). -/
theorem globallyStable_T : GloballyStable M.T := M.isContractionOn_T.globallyStable_univ

/-- Optimality is `v_σ = v*` pointwise: `σ` is optimal iff it is feasible and `v_σ'(x) ≤ v_σ(x)` for
all feasible `σ'` and all `x`. -/
theorem isOptimal_iff (σ : X → A) :
    M.IsOptimal σ ↔
      M.IsFeasible σ ∧ ∀ (σ' : M.Policy) (x : X), M.vσ σ'.1 x ≤ M.vσ σ x := by
  constructor
  · rintro ⟨hσ, h⟩
    refine ⟨hσ, fun σ' x => ?_⟩
    rw [h]
    exact M.vσ_le_vstar σ' x
  · rintro ⟨hσ, h⟩
    refine ⟨hσ, funext fun x => le_antisymm (M.vσ_le_vstar ⟨σ, hσ⟩ x) ?_⟩
    exact Finset.sup'_le _ _ fun σ' _ => h σ' x

/-- **Proposition 5.1.1 (iii)**, Bellman's principle of optimality (p. 137), via (5.25):
`σ` is optimal iff it is `v*`-greedy. -/
theorem isOptimal_iff_isGreedy (σ : X → A) : M.IsOptimal σ ↔ M.IsGreedy M.vstar σ := by
  constructor
  · rintro ⟨hσ, h⟩
    rw [M.isGreedy_iff_Tσ_eq_T M.vstar ⟨σ, hσ⟩]
    -- `T_σ v* = T_σ v_σ = v_σ = v* = Tv*`
    rw [← h, (M.isFixedPt_vσ σ).eq, h, M.isFixedPt_T_vstar.eq]
  · intro h
    refine ⟨h.1, ?_⟩
    have hfix : IsFixedPt (M.Tσ σ) M.vstar := by
      rw [IsFixedPt, M.Tσ_eq_T_of_isGreedy h]
      exact M.isFixedPt_T_vstar
    exact (M.eq_vσ_of_isFixedPt σ hfix).symm

/-- Proposition 5.1.1 (iv), Exercise 5.1.13 (p. 139): an optimal policy exists, namely any
`v*`-greedy policy. -/
theorem isOptimal_greedy_vstar : M.IsOptimal (M.greedy M.vstar) :=
  (M.isOptimal_iff_isGreedy _).2 (M.isGreedy_greedy _)

theorem exists_isOptimal : ∃ σ : X → A, M.IsOptimal σ := ⟨_, M.isOptimal_greedy_vstar⟩

/-! ### Algorithms (§5.1.4) -/

omit [DecidableEq X] [DecidableEq A] in
/-- **Lemma 5.1.2** (p. 144): if `σ` is `v`-greedy then `βP_σ` is a subgradient of `T` at `v`:
`Tu ≥ Tv + βP_σ(u − v)` for all `u`. -/
theorem subgradient_of_isGreedy {v : X → ℝ} {σ : X → A} (hσ : M.IsGreedy v σ) (u : X → ℝ) :
    M.T v + M.β • (M.Pσ σ *ᵥ (u - v)) ≤ M.T u := by
  have h1 := M.Tσ_le_T ⟨σ, hσ.1⟩ u
  have h2 := M.Tσ_eq_T_of_isGreedy hσ
  rw [Tσ_eq] at h1 h2
  rw [← h2, mulVec_sub, smul_sub]
  intro x
  have := h1 x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith

omit [DecidableEq A] in
/-- HPI as Newton's method (p. 144): for a `v`-greedy `σ`, the Newton step
`Qv = (I − βP_σ)⁻¹(Tv − βP_σ v)` equals `(I − βP_σ)⁻¹ r_σ = v_σ`, the next value in HPI. -/
theorem newton_step_eq_vσ {v : X → ℝ} {σ : X → A} (hσ : M.IsGreedy v σ) :
    (1 - M.β • M.Pσ σ)⁻¹ *ᵥ (M.T v - M.β • (M.Pσ σ *ᵥ v)) = M.vσ σ := by
  rw [← M.Tσ_eq_T_of_isGreedy hσ, Tσ_eq, add_sub_cancel_right, M.vσ_eq_inv]

omit [DecidableEq X] [DecidableEq A] in
/-- Howard policy iteration (Algorithm 5.3), the improvement step: if `σ'` is `v_σ`-greedy then
`v_σ ≤ v_σ'`, since `v_σ = T_σ v_σ ≤ Tv_σ = T_σ' v_σ` and `T_σ'ᵏ v_σ → v_σ'`. -/
theorem vσ_le_vσ_of_isGreedy {σ : X → A} (hσ : M.IsFeasible σ) {σ' : X → A}
    (hσ' : M.IsGreedy (M.vσ σ) σ') : M.vσ σ ≤ M.vσ σ' := by
  have h : M.vσ σ ≤ M.Tσ σ' (M.vσ σ) := by
    rw [M.Tσ_eq_T_of_isGreedy hσ']
    calc M.vσ σ = M.Tσ σ (M.vσ σ) := (M.isFixedPt_vσ σ).eq.symm
      _ ≤ M.T (M.vσ σ) := M.Tσ_le_T ⟨σ, hσ⟩ _
  exact le_fixedPt_of_le_apply (M.Tσ_monotone σ') h (M.tendsto_iterate_Tσ σ' _)

/-- HPI, the termination criterion (Algorithm 5.3, line 6): if `σ'` is `v_σ`-greedy and
`v_σ' = v_σ`, then `σ'` is optimal. -/
theorem isOptimal_of_hpi_fixed {σ σ' : X → A} (hσ' : M.IsGreedy (M.vσ σ) σ')
    (heq : M.vσ σ' = M.vσ σ) : M.IsOptimal σ' := by
  have hfix : IsFixedPt M.T (M.vσ σ) := by
    rw [IsFixedPt, ← M.Tσ_eq_T_of_isGreedy hσ', ← heq]
    exact (M.isFixedPt_vσ σ').eq
  refine ⟨hσ'.1, ?_⟩
  rw [heq]
  exact M.eq_vstar_of_isFixedPt hfix

omit [DecidableEq X] [DecidableEq A] in
/-- Optimistic policy iteration (Algorithm 5.4) with `m = 1` is value function iteration: for a
`v`-greedy `σ`, `T_σ v = Tv` (p. 145). -/
theorem opi_one_step_eq_vfi {v : X → ℝ} {σ : X → A} (hσ : M.IsGreedy v σ) :
    (M.Tσ σ)^[1] v = M.T v := by
  rw [iterate_one]
  exact M.Tσ_eq_T_of_isGreedy hσ

omit [DecidableEq X] [DecidableEq A] in
/-- OPI approximates HPI as `m → ∞`: `T_σᵐ v → v_σ` (p. 145). -/
theorem tendsto_opi_inner (σ : X → A) (v : X → ℝ) :
    Tendsto (fun m : ℕ => (M.Tσ σ)^[m] v) atTop (𝓝 (M.vσ σ)) :=
  M.tendsto_iterate_Tσ σ v

end MDP

end SargentStachurski.MarkovDecisionProcesses

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Replacing the discount factor

`withDiscount` is the same decision process with a new discount in `(0, 1)`. Feasibility does not
mention `β`, so policies are unchanged.
-/

namespace SargentStachurski.MarkovDecisionProcesses.MDP

variable {X A : Type*} [Fintype X] [Fintype A]

/-- The same rewards, transitions and feasible sets, with discount `β`. -/
def withDiscount (M : MDP X A) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) : MDP X A where
  Γ := M.Γ
  Γ_nonempty := M.Γ_nonempty
  β := β
  β_pos := hβ
  β_lt_one := hβ1
  r := M.r
  P := M.P
  P_nonneg := M.P_nonneg
  P_rowsum := M.P_rowsum

variable (M : MDP X A) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)

theorem IsFeasible_withDiscount : (M.withDiscount β hβ hβ1).IsFeasible = M.IsFeasible := rfl

theorem Policy_withDiscount : (M.withDiscount β hβ hβ1).Policy = M.Policy := rfl

/-- `v_σ` depends on the discount only through its value: the positivity proofs are irrelevant. -/
theorem vσ_withDiscount_indep {β : ℝ} (h0 h0' : 0 < β) (h1 h1' : β < 1) (σ : X → A) :
    (M.withDiscount β h0 h1).vσ σ = (M.withDiscount β h0' h1').vσ σ :=
  (M.withDiscount β h0 h1).eq_vσ_of_isFixedPt σ ((M.withDiscount β h0' h1').isFixedPt_vσ σ)

end SargentStachurski.MarkovDecisionProcesses.MDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Policy values are rational in the discount factor

For a stationary policy `σ`, Cramer's rule on `A_σ(β) = I − β P_σ` gives
`v_σ(β) = N_σ(β) / D_σ(β)`, with `D_σ = det A_σ` and `N_σ = adj(A_σ) r_σ` polynomial in `β`.
-/

open Finset Matrix Polynomial

namespace SargentStachurski.MarkovDecisionProcesses.MDP

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] (M : MDP X A)

/-- `A_σ = I − X P_σ` as a matrix of polynomials. -/
noncomputable def Aσ (σ : X → A) : Matrix X X ℝ[X] :=
  1 - (Polynomial.X : ℝ[X]) • (M.Pσ σ).map (Polynomial.C : ℝ → ℝ[X])

/-- `D_σ = det A_σ`. -/
noncomputable def Dσ (σ : X → A) : ℝ[X] := (M.Aσ σ).det

/-- `N_σ = adj(A_σ) r_σ`, via Cramer's rule. -/
noncomputable def Nσ (σ : X → A) : X → ℝ[X] :=
  (M.Aσ σ).cramer fun x => (Polynomial.C : ℝ → ℝ[X]) (M.rσ σ x)

theorem Aσ_eval (σ : X → A) (β : ℝ) :
    (M.Aσ σ).map (Polynomial.eval β) = 1 - (β : ℝ) • M.Pσ σ := by
  ext i j
  simp only [Aσ, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, eval_sub, eval_mul, eval_C, eval_X]
  split_ifs <;> simp [eval_one, eval_zero]

theorem Dσ_eval (σ : X → A) (β : ℝ) :
    (M.Dσ σ).eval β = (1 - β • M.Pσ σ).det := by
  rw [Dσ, ← coe_evalRingHom β, RingHom.map_det, RingHom.mapMatrix_apply]
  simp only [coe_evalRingHom, Aσ_eval]

theorem Nσ_eval (σ : X → A) (β : ℝ) (i : X) :
    (M.Nσ σ i).eval β = ((1 - β • M.Pσ σ).cramer (M.rσ σ)) i := by
  rw [Nσ, cramer_apply, cramer_apply, ← coe_evalRingHom β, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]
  simp only [coe_evalRingHom, Aσ_eval]
  congr 1
  ext j
  simp [Function.comp_def, eval_C]

/-- `I − γ P` is invertible for a Markov matrix and `γ ∈ [0, 1)`. -/
theorem isUnit_one_sub_smul_markov {P : Matrix X X ℝ} (hP : IsMarkov P) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : IsUnit (1 - γ • P) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hd : (1 - γ • P) *ᵥ (u - v) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 huv
  rw [sub_mulVec, one_mulVec, sub_eq_zero, smul_mulVec] at hd
  have hnorm : ‖u - v‖ ≤ γ * ‖u - v‖ := by
    calc
      ‖u - v‖ = ‖γ • (P *ᵥ (u - v))‖ := by rw [← hd]
      _ = γ * ‖P *ᵥ (u - v)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
      _ ≤ γ * ‖u - v‖ := mul_le_mul_of_nonneg_left (hP.norm_mulVec_le _) hγ0
  have : ‖u - v‖ ≤ 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this (norm_nonneg _)))

theorem Dσ_eval_pos (σ : X → A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    0 < (M.Dσ σ).eval γ := by
  have hne : ∀ t, 0 ≤ t → t < 1 → (M.Dσ σ).eval t ≠ 0 := by
    intro t ht0 ht1
    rw [Dσ_eval]
    exact IsUnit.ne_zero ((isUnit_iff_isUnit_det _).1
      (isUnit_one_sub_smul_markov (M.isMarkov_Pσ σ) ht0 ht1))
  have h0 : (M.Dσ σ).eval 0 = 1 := by rw [Dσ_eval]; simp
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact hne γ hγ0 hγ1 heq
  · have hmem : (0 : ℝ) ∈ Set.Ioo ((M.Dσ σ).eval γ) ((M.Dσ σ).eval 0) := by
      rw [h0]; exact ⟨hlt, zero_lt_one⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo' hγ0 (M.Dσ σ).continuousOn hmem
    exact hne t ht.1.le (ht.2.trans hγ1) ht0

theorem cramer_eq_det_smul_vσ (σ : X → A) :
    (1 - M.β • M.Pσ σ).cramer (M.rσ σ) = (1 - M.β • M.Pσ σ).det • M.vσ σ := by
  set A := 1 - M.β • M.Pσ σ
  have hAv : A *ᵥ M.vσ σ = M.rσ σ := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_iff_eq_add]
    exact M.vσ_eq σ
  calc
    A.cramer (M.rσ σ) = A.adjugate *ᵥ M.rσ σ := cramer_eq_adjugate_mulVec _ _
    _ = A.adjugate *ᵥ (A *ᵥ M.vσ σ) := by rw [hAv]
    _ = (A.adjugate * A) *ᵥ M.vσ σ := by rw [mulVec_mulVec]
    _ = (A.det • (1 : Matrix X X ℝ)) *ᵥ M.vσ σ := by rw [adjugate_mul]
    _ = A.det • M.vσ σ := by rw [smul_mulVec, one_mulVec]

/-- `v_σ(x) = N_σ(β)(x) / D_σ(β)`. -/
theorem vσ_eq_div (σ : X → A) (x : X) :
    M.vσ σ x = (M.Nσ σ x).eval M.β / (M.Dσ σ).eval M.β := by
  have hdet : (M.Dσ σ).eval M.β ≠ 0 := (M.Dσ_eval_pos σ M.β_pos.le M.β_lt_one).ne'
  rw [eq_div_iff hdet, Nσ_eval, Dσ_eval]
  have h := congrFun (M.cramer_eq_det_smul_vσ σ) x
  rw [mul_comm]
  simpa [Pi.smul_apply, smul_eq_mul] using h.symm

theorem vσ_withDiscount {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (σ : X → A) (x : X) :
    (M.withDiscount β h0 h1).vσ σ x = (M.Nσ σ x).eval β / (M.Dσ σ).eval β :=
  (M.withDiscount β h0 h1).vσ_eq_div σ x

end SargentStachurski.MarkovDecisionProcesses.MDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The ordering of stationary policies is eventually constant

`v_σ(β, x) − v_τ(β, x)` is rational in `β`. On `(0, 1)` the denominator does not change sign, so
the sign is the sign of a polynomial. That polynomial has a last root `β̄ < 1` in `(0, 1)`, and
past the maximum of those roots over policy pairs and states the sign no longer changes.
-/

open Finset Matrix Polynomial SignType

namespace SargentStachurski.MarkovDecisionProcesses.MDP

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] (M : MDP X A)

/-- Numerator of `v_σ(β, x) − v_τ(β, x)`. -/
noncomputable def Rnum (σ τ : X → A) (x : X) : ℝ[X] :=
  M.Nσ σ x * M.Dσ τ - M.Nσ τ x * M.Dσ σ

theorem diff_eq {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (σ τ : X → A) (x : X) :
    (M.withDiscount β h0 h1).vσ σ x - (M.withDiscount β h0 h1).vσ τ x =
      (M.Rnum σ τ x).eval β / ((M.Dσ σ).eval β * (M.Dσ τ).eval β) := by
  rw [vσ_withDiscount, vσ_withDiscount, Rnum, eval_sub, eval_mul, eval_mul]
  have hσ : (M.Dσ σ).eval β ≠ 0 := (M.Dσ_eval_pos σ h0.le h1).ne'
  have hτ : (M.Dσ τ).eval β ≠ 0 := (M.Dσ_eval_pos τ h0.le h1).ne'
  field_simp [hσ, hτ]

/-- On `(0, 1)` the sign of `v_σ − v_τ` is the sign of `Rnum`. -/
theorem sign_eq {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (σ τ : X → A) (x : X) :
    sign ((M.withDiscount β h0 h1).vσ σ x - (M.withDiscount β h0 h1).vσ τ x) =
      sign ((M.Rnum σ τ x).eval β) := by
  rw [M.diff_eq h0 h1 σ τ x]
  set a := (M.Rnum σ τ x).eval β
  set b := (M.Dσ σ).eval β * (M.Dσ τ).eval β
  have hb : 0 < b := mul_pos (M.Dσ_eval_pos σ h0.le h1) (M.Dσ_eval_pos τ h0.le h1)
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [sign_neg (div_neg_of_neg_of_pos ha hb), sign_neg ha]
  · simp [ha, zero_div, sign_zero]
  · rw [sign_pos (div_pos ha hb), sign_pos ha]

/-- Roots of `p` that lie in `(0, 1)`. -/
noncomputable def unitRoots (p : ℝ[X]) : Finset ℝ :=
  open Classical in
  p.roots.toFinset.filter fun t => 0 < t ∧ t < 1

/-- The greatest root of `p` in `(0, 1)`, or `0` when there is none. -/
noncomputable def lastRoot (p : ℝ[X]) : ℝ :=
  open Classical in
  if h : (unitRoots p).Nonempty then (unitRoots p).max' h else 0

theorem mem_unitRoots {p : ℝ[X]} {t : ℝ} :
    t ∈ unitRoots p ↔ p ≠ 0 ∧ p.IsRoot t ∧ 0 < t ∧ t < 1 := by
  classical
  simp only [unitRoots, mem_filter, Multiset.mem_toFinset, mem_roots', and_assoc]

theorem lastRoot_lt_one (p : ℝ[X]) : lastRoot p < 1 := by
  classical
  unfold lastRoot
  split_ifs with h
  · have hm := (unitRoots p).max'_mem h
    rw [mem_unitRoots] at hm
    exact hm.2.2.2
  · exact zero_lt_one

theorem lastRoot_nonneg (p : ℝ[X]) : 0 ≤ lastRoot p := by
  classical
  unfold lastRoot
  split_ifs with h
  · have hm := (unitRoots p).max'_mem h
    rw [mem_unitRoots] at hm
    exact hm.2.2.1.le
  · exact le_rfl

theorem le_lastRoot_of_isRoot {p : ℝ[X]} (hp : p ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hroot : p.IsRoot t) : t ≤ lastRoot p := by
  classical
  have ht : t ∈ unitRoots p := by rw [mem_unitRoots]; exact ⟨hp, hroot, ht0, ht1⟩
  have hne : (unitRoots p).Nonempty := ⟨t, ht⟩
  rw [lastRoot, dite_eq_left hne]
  exact le_max' _ t ht

theorem eval_sign_const (p : ℝ[X]) {s t : ℝ} (hs : lastRoot p < s) (hs1 : s < 1)
    (ht : lastRoot p < t) (ht1 : t < 1) : sign (p.eval s) = sign (p.eval t) := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hspos : 0 < s := lt_of_le_of_lt (lastRoot_nonneg p) hs
  have htpos : 0 < t := lt_of_le_of_lt (lastRoot_nonneg p) ht
  have hsne : p.eval s ≠ 0 := fun hz =>
    (not_le_of_gt hs) (le_lastRoot_of_isRoot hp hspos hs1 hz)
  have htne : p.eval t ≠ 0 := fun hz =>
    (not_le_of_gt ht) (le_lastRoot_of_isRoot hp htpos ht1 hz)
  have hmul : 0 ≤ p.eval s * p.eval t := by
    by_contra hlt
    push Not at hlt
    rcases le_or_gt s t with hst | hts
    · have hltst : s < t := lt_of_le_of_ne hst (by
        intro heq
        rw [heq] at hlt
        exact not_lt.mpr (mul_self_nonneg (p.eval t)) hlt)
      rcases mul_neg_iff.mp hlt with ⟨hsp, htn⟩ | ⟨hsn, htp⟩
      · have himg := intermediate_value_Ioo' hltst.le p.continuousOn ⟨htn, hsp⟩
        rw [Set.mem_image] at himg
        obtain ⟨z, hz, hz0⟩ := himg
        exact (not_le_of_gt (hs.trans hz.1))
          (le_lastRoot_of_isRoot hp (hspos.trans hz.1) (hz.2.trans ht1) hz0)
      · have himg := intermediate_value_Ioo hltst.le p.continuousOn ⟨hsn, htp⟩
        rw [Set.mem_image] at himg
        obtain ⟨z, hz, hz0⟩ := himg
        exact (not_le_of_gt (hs.trans hz.1))
          (le_lastRoot_of_isRoot hp (hspos.trans hz.1) (hz.2.trans ht1) hz0)
    · rcases mul_neg_iff.mp hlt with ⟨hsp, htn⟩ | ⟨hsn, htp⟩
      · have himg := intermediate_value_Ioo hts.le p.continuousOn ⟨htn, hsp⟩
        rw [Set.mem_image] at himg
        obtain ⟨z, hz, hz0⟩ := himg
        exact (not_le_of_gt (ht.trans hz.1))
          (le_lastRoot_of_isRoot hp (htpos.trans hz.1) (hz.2.trans hs1) hz0)
      · have himg := intermediate_value_Ioo' hts.le p.continuousOn ⟨hsn, htp⟩
        rw [Set.mem_image] at himg
        obtain ⟨z, hz, hz0⟩ := himg
        exact (not_le_of_gt (ht.trans hz.1))
          (le_lastRoot_of_isRoot hp (htpos.trans hz.1) (hz.2.trans hs1) hz0)
  rcases lt_trichotomy (p.eval s) 0 with hs0 | hs0 | hs0
  · rw [sign_neg hs0, sign_neg (lt_of_le_of_ne (by nlinarith [hmul, hs0]) htne)]
  · exact absurd hs0 hsne
  · rw [sign_pos hs0, sign_pos (lt_of_le_of_ne (by nlinarith [hmul, hs0]) (Ne.symm htne))]

/-- Feasible policy pairs, with a state. -/
noncomputable def feasibleTriples : Finset ((X → A) × (X → A) × X) :=
  open Classical in
  Finset.univ.filter fun q => M.IsFeasible q.1 ∧ M.IsFeasible q.2.1

/-- The index of `Finset.sup'` is nonempty when a state exists.

The two policies are `M.defaultPolicy`. That policy exists because `Γ_nonempty` gives every
state a feasible action, which is `M.policy_nonempty`. A state is a separate fact: each triple
contains one, so `Nonempty X` cannot be removed. If `X` is empty, `βbar` is defined to be `0`
and this lemma is not used. -/
theorem feasibleTriples_nonempty (hX : Nonempty X) : M.feasibleTriples.Nonempty := by
  classical
  refine ⟨(M.defaultPolicy.1, M.defaultPolicy.1, Classical.choice hX), ?_⟩
  unfold feasibleTriples
  rw [mem_filter]
  exact ⟨mem_univ _, M.defaultPolicy.2, M.defaultPolicy.2⟩

/-- `β̄`, the supremum of the last roots over stationary feasible policies and states.

`ℝ` has no bottom element, so the value is `Finset.sup'` rather than `Finset.sup`. When a state
exists, nonemptiness is `feasibleTriples_nonempty`, from `M.defaultPolicy` and that state. If
`X` is empty the set of triples is empty and `β̄` is `0`. -/
noncomputable def βbar : ℝ :=
  open Classical in
  if hX : Nonempty X then
    M.feasibleTriples.sup' (M.feasibleTriples_nonempty hX)
      fun q => lastRoot (M.Rnum q.1 q.2.1 q.2.2)
  else 0

theorem βbar_lt_one : M.βbar < 1 := by
  classical
  by_cases hX : Nonempty X
  · rw [βbar, dite_eq_left hX, sup'_lt_iff]
    intro _ _
    exact lastRoot_lt_one _
  · rw [βbar, dite_eq_right hX]
    exact zero_lt_one

theorem βbar_nonneg : 0 ≤ M.βbar := by
  classical
  by_cases hX : Nonempty X
  · rw [βbar, dite_eq_left hX, le_sup'_iff]
    refine ⟨(M.defaultPolicy.1, M.defaultPolicy.1, Classical.choice hX), ?_, lastRoot_nonneg _⟩
    unfold feasibleTriples
    rw [mem_filter]
    exact ⟨mem_univ _, M.defaultPolicy.2, M.defaultPolicy.2⟩
  · rw [βbar, dite_eq_right hX]

theorem lastRoot_le_βbar {σ τ : X → A} {x : X} (hσ : M.IsFeasible σ) (hτ : M.IsFeasible τ) :
    lastRoot (M.Rnum σ τ x) ≤ M.βbar := by
  classical
  have hX : Nonempty X := ⟨x⟩
  rw [βbar, dite_eq_left hX, le_sup'_iff]
  refine ⟨(σ, τ, x), ?_, le_rfl⟩
  unfold feasibleTriples
  rw [mem_filter]
  exact ⟨mem_univ _, hσ, hτ⟩

/-- On `(β̄, 1)` the sign of `v_σ(·, x) − v_τ(·, x)` does not depend on the discount. -/
theorem sign_const (σ τ : X → A) (hσ : M.IsFeasible σ) (hτ : M.IsFeasible τ) (x : X)
    {β₁ β₂ : ℝ} (h1 : M.βbar < β₁) (h1u : β₁ < 1) (h2 : M.βbar < β₂) (h2u : β₂ < 1) :
    sign ((M.withDiscount β₁ (lt_of_le_of_lt M.βbar_nonneg h1) h1u).vσ σ x -
        (M.withDiscount β₁ (lt_of_le_of_lt M.βbar_nonneg h1) h1u).vσ τ x) =
      sign ((M.withDiscount β₂ (lt_of_le_of_lt M.βbar_nonneg h2) h2u).vσ σ x -
        (M.withDiscount β₂ (lt_of_le_of_lt M.βbar_nonneg h2) h2u).vσ τ x) := by
  rw [M.sign_eq (lt_of_le_of_lt M.βbar_nonneg h1) h1u σ τ x,
    M.sign_eq (lt_of_le_of_lt M.βbar_nonneg h2) h2u σ τ x]
  exact eval_sign_const (M.Rnum σ τ x)
    (lt_of_le_of_lt (M.lastRoot_le_βbar hσ hτ) h1) h1u
    (lt_of_le_of_lt (M.lastRoot_le_βbar hσ hτ) h2) h2u

end SargentStachurski.MarkovDecisionProcesses.MDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Blackwell optimality for stationary policies

Blackwell's printed Theorem 5 compares a policy with every policy, including nonstationary ones.
This formalisation is **Partial**: both the candidate and the comparator range only over
stationary deterministic feasible policies (`M.Policy`).
-/

open SignType

namespace SargentStachurski.MarkovDecisionProcesses.MDP

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] (M : MDP X A)

/-- `σ` is Blackwell optimal against stationary deterministic feasible policies when its value
dominates every such policy for all discounts sufficiently close to 1.

Blackwell's printed Theorem 5 quantifies over all policies, including nonstationary ones. This
definition is Partial: `σ` and `τ` are stationary deterministic feasible policies (`M.Policy`)
only. -/
def IsBlackwellOptimal (σ : M.Policy) : Prop :=
  ∃ β0 : ℝ, β0 < 1 ∧ ∀ β : ℝ, β0 < β → ∀ hβ1 : β < 1, ∀ hβ : 0 < β,
    ∀ τ : M.Policy, ∀ x : X,
      (M.withDiscount β hβ hβ1).vσ τ x ≤ (M.withDiscount β hβ hβ1).vσ σ x

/-- Part (ii): one threshold `β̄ < 1` works for every stationary policy. A policy that is optimal
against every stationary feasible policy at a single discount in `(β̄, 1)` stays optimal on the
whole interval. -/
theorem blackwell_uniform_threshold :
    M.βbar < 1 ∧ ∀ σ : X → A, M.IsFeasible σ →
      ∀ (βStar : ℝ) (hStar : M.βbar < βStar) (hStar1 : βStar < 1),
        (∀ τ : X → A, M.IsFeasible τ → ∀ x : X,
          (M.withDiscount βStar (lt_of_le_of_lt M.βbar_nonneg hStar) hStar1).vσ τ x ≤
            (M.withDiscount βStar (lt_of_le_of_lt M.βbar_nonneg hStar) hStar1).vσ σ x) →
        ∀ (β : ℝ) (hβ : M.βbar < β) (hβ1 : β < 1) (τ : X → A), M.IsFeasible τ → ∀ x : X,
          (M.withDiscount β (lt_of_le_of_lt M.βbar_nonneg hβ) hβ1).vσ τ x ≤
            (M.withDiscount β (lt_of_le_of_lt M.βbar_nonneg hβ) hβ1).vσ σ x := by
  refine ⟨M.βbar_lt_one, ?_⟩
  intro σ hσ βStar hStar hStar1 hopt β hβ hβ1 τ hτ x
  let h0s : 0 < βStar := lt_of_le_of_lt M.βbar_nonneg hStar
  let h0 : 0 < β := lt_of_le_of_lt M.βbar_nonneg hβ
  have hsign := M.sign_const σ τ hσ hτ x hβ hβ1 hStar hStar1
  have hge : 0 ≤ (M.withDiscount βStar h0s hStar1).vσ σ x -
      (M.withDiscount βStar h0s hStar1).vσ τ x := sub_nonneg.mpr (hopt τ hτ x)
  have hsign_ge : sign ((M.withDiscount βStar h0s hStar1).vσ σ x -
      (M.withDiscount βStar h0s hStar1).vσ τ x) ≠ -1 := by
    intro hs
    exact (sign_eq_neg_one_iff.mp hs).not_ge hge
  rw [← hsign] at hsign_ge
  have hnot : ¬ (M.withDiscount β h0 hβ1).vσ σ x - (M.withDiscount β h0 hβ1).vσ τ x < 0 := by
    intro hlt
    exact hsign_ge (sign_eq_neg_one_iff.mpr hlt)
  exact sub_nonneg.mp (not_lt.mp hnot)

omit [DecidableEq X] in
/-- Part (i): some stationary deterministic feasible policy is Blackwell optimal.

Blackwell's printed Theorem 5 asserts existence among all policies, including nonstationary
ones. This statement is Partial: the witness and every comparator are stationary deterministic
feasible policies (`M.Policy`). -/
theorem exists_isBlackwellOptimal : ∃ σ : M.Policy, M.IsBlackwellOptimal σ := by
  let _ : DecidableEq X := Classical.typeDecidableEq X
  let _ : DecidableEq A := Classical.typeDecidableEq A
  let β : ℝ := (M.βbar + 1) / 2
  have hbar : M.βbar < β := by
    have hβ : β = (M.βbar + 1) / 2 := rfl
    linarith [M.βbar_lt_one, hβ]
  have h1 : β < 1 := by
    have hβ : β = (M.βbar + 1) / 2 := rfl
    linarith [M.βbar_lt_one, hβ]
  have h0 : 0 < β := lt_of_le_of_lt M.βbar_nonneg hbar
  obtain ⟨σ, hopt⟩ := (M.withDiscount β h0 h1).exists_isOptimal
  have hσ : M.IsFeasible σ := hopt.1
  refine ⟨⟨σ, hσ⟩, M.βbar, M.βbar_lt_one, ?_⟩
  intro β' hβ' hβ'1 hβ'0 τ x
  have hopt' : ∀ τ' : X → A, M.IsFeasible τ' → ∀ x' : X,
      (M.withDiscount β h0 h1).vσ τ' x' ≤ (M.withDiscount β h0 h1).vσ σ x' := by
    intro τ' hτ' x'
    exact (((M.withDiscount β h0 h1).isOptimal_iff σ).mp hopt).2 ⟨τ', hτ'⟩ x'
  have hineq := (M.blackwell_uniform_threshold).2 σ hσ β hbar h1 hopt' β' hβ' hβ'1 τ.1 τ.2 x
  rw [M.vσ_withDiscount_indep hβ'0 (lt_of_le_of_lt M.βbar_nonneg hβ') hβ'1 hβ'1,
    M.vσ_withDiscount_indep hβ'0 (lt_of_le_of_lt M.βbar_nonneg hβ') hβ'1 hβ'1]
  exact hineq

end SargentStachurski.MarkovDecisionProcesses.MDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A two-state threshold

Constructed for this file (illustration). A concrete stationary problem in which the optimal
policy changes with the discount and one policy is Blackwell optimal.

Two states, `true` (good) and `false`. In the good state, `true` (patient) pays 2 and stays;
`false` (impatient) pays 3 and moves to the bad state. The bad state pays 0 and returns to the
good state. The patient and impatient values cross at discount `1 / 2`.
-/

open Finset Function

namespace SargentStachurski.MarkovDecisionProcesses.MDP

def exR : Bool → Bool → ℝ
  | true, true => 2
  | true, false => 3
  | false, _ => 0

def exP : Bool → Bool → Bool → ℝ
  | true, true, true => 1
  | true, true, false => 0
  | true, false, true => 0
  | true, false, false => 1
  | false, _, true => 1
  | false, _, false => 0

noncomputable def ex : MDP Bool Bool where
  Γ _ := univ
  Γ_nonempty _ := univ_nonempty
  β := 1 / 2
  β_pos := by norm_num
  β_lt_one := by norm_num
  r := exR
  P := exP
  P_nonneg := by intro x a y; cases x <;> cases a <;> cases y <;> norm_num [exP]
  P_rowsum := by
    intro x a
    cases x <;> cases a <;> simp [exP]

theorem ex_feasible (σ : Bool → Bool) : ex.IsFeasible σ := fun _ => mem_univ _

/-- Patient in the good state: reward 2 and stay. -/
def patient : Bool → Bool := fun _ => true

/-- Impatient in the good state: reward 3, then a period of 0. -/
def impatient : Bool → Bool := fun _ => false

noncomputable def patientVal (β : ℝ) : Bool → ℝ
  | true => 2 / (1 - β)
  | false => 2 * β / (1 - β)

noncomputable def impatientVal (β : ℝ) : Bool → ℝ
  | true => 3 / (1 - β ^ 2)
  | false => 3 * β / (1 - β ^ 2)

theorem vσ_patient {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (σ : Bool → Bool) (hσ : σ true = true) :
    (ex.withDiscount β h0 h1).vσ σ = patientVal β := by
  symm
  apply (ex.withDiscount β h0 h1).eq_vσ_of_isFixedPt σ
  rw [IsFixedPt]
  ext x
  rw [Tσ_apply]
  have hne : 1 - β ≠ 0 := by linarith
  cases x <;>
    simp only [withDiscount, ex, exR, exP, patientVal, hσ, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring

theorem vσ_impatient {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (σ : Bool → Bool) (hσ : σ true = false) :
    (ex.withDiscount β h0 h1).vσ σ = impatientVal β := by
  symm
  apply (ex.withDiscount β h0 h1).eq_vσ_of_isFixedPt σ
  rw [IsFixedPt]
  ext x
  rw [Tσ_apply]
  have hne : 1 - β ^ 2 ≠ 0 := by nlinarith
  cases x <;>
    simp only [withDiscount, ex, exR, exP, impatientVal, hσ, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring

theorem patientVal_ge (β : ℝ) (hβ : 1 / 2 ≤ β) (h1 : β < 1) (x : Bool) :
    impatientVal β x ≤ patientVal β x := by
  have hden1 : 0 < 1 - β := by linarith
  have hden2 : 0 < 1 - β ^ 2 := by nlinarith
  cases x
  · change 3 * β / (1 - β ^ 2) ≤ 2 * β / (1 - β)
    refine (div_le_div_iff₀ hden2 hden1).2 ?_
    have h3 : 3 ≤ 2 * (1 + β) := by linarith
    have hnn : 0 ≤ β * (1 - β) := by nlinarith
    calc
      3 * β * (1 - β) = 3 * (β * (1 - β)) := by ring
      _ ≤ (2 * (1 + β)) * (β * (1 - β)) := mul_le_mul_of_nonneg_right h3 hnn
      _ = 2 * β * (1 - β ^ 2) := by ring
  · change 3 / (1 - β ^ 2) ≤ 2 / (1 - β)
    refine (div_le_div_iff₀ hden2 hden1).2 ?_
    have h3 : 3 ≤ 2 * (1 + β) := by linarith
    have hnn : 0 ≤ 1 - β := by linarith
    calc
      3 * (1 - β) ≤ (2 * (1 + β)) * (1 - β) := mul_le_mul_of_nonneg_right h3 hnn
      _ = 2 * (1 - β ^ 2) := by ring

theorem impatient_better_below (β : ℝ) (h0 : 0 < β) (hβ : β < 1 / 2) :
    patientVal β true < impatientVal β true := by
  have hden1 : 0 < 1 - β := by linarith
  have hden2 : 0 < 1 - β ^ 2 := by nlinarith
  change 2 / (1 - β) < 3 / (1 - β ^ 2)
  refine (div_lt_div_iff₀ hden1 hden2).2 ?_
  have h2 : 2 * (1 + β) < 3 := by linarith
  calc
    2 * (1 - β ^ 2) = (2 * (1 + β)) * (1 - β) := by ring
    _ < 3 * (1 - β) := mul_lt_mul_of_pos_right h2 hden1

/-- The patient policy is Blackwell optimal, with threshold `1 / 2`. -/
theorem patient_isBlackwellOptimal :
    ex.IsBlackwellOptimal ⟨patient, ex_feasible patient⟩ := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro β hβ hβ1 hβ0 τ x
  rcases Bool.eq_false_or_eq_true (τ.1 true) with ht | ht
  · rw [vσ_patient hβ0 hβ1 τ.1 ht, vσ_patient hβ0 hβ1 patient rfl]
  · rw [vσ_impatient hβ0 hβ1 τ.1 ht, vσ_patient hβ0 hβ1 patient rfl]
    exact patientVal_ge β (le_of_lt hβ) hβ1 x

end SargentStachurski.MarkovDecisionProcesses.MDP

set_option linter.style.longLine false
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov.mk
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov.nonneg
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov.rowsum
#print axioms SargentStachurski.MarkovDecisionProcesses.IsDistribution
#print axioms SargentStachurski.MarkovDecisionProcesses.IsDistribution.mk
#print axioms SargentStachurski.MarkovDecisionProcesses.IsDistribution.nonneg
#print axioms SargentStachurski.MarkovDecisionProcesses.IsDistribution.sum_eq_one
#print axioms SargentStachurski.MarkovDecisionProcesses.mulVec_apply_eq
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov.mul
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov.pow
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov.mulVec_le_mulVec
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov.mulVec_const
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov.abs_mulVec_le
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov.norm_mulVec_le
#print axioms SargentStachurski.MarkovDecisionProcesses.IsMarkov.abs_mulVec_sub_le
#print axioms SargentStachurski.MarkovDecisionProcesses.GloballyStable
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.mk
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.mapsTo
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.nonneg
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.lt_one
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.norm_sub_le
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.fixedPt_unique
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.iterate_mem
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.norm_iterate_sub_fixedPt_le
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.tendsto_iterate_fixedPt
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.exists_fixedPt
#print axioms SargentStachurski.MarkovDecisionProcesses.IsContractionOn.globallyStable_univ
#print axioms SargentStachurski.MarkovDecisionProcesses.fixedPt_le_of_le
#print axioms SargentStachurski.MarkovDecisionProcesses.le_fixedPt_of_le_apply
#print axioms SargentStachurski.MarkovDecisionProcesses.isContractionOn_of_blackwell
#print axioms SargentStachurski.MarkovDecisionProcesses.abs_sup'_sub_sup'_le
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.mk
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Γ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Γ_nonempty
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.β
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.β_pos
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.β_lt_one
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.r
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.P
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.P_nonneg
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.P_rowsum
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Feasible
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.IsFeasible
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Policy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.defaultPolicy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.policy_nonempty
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isDistribution_P
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Pσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Pσ_apply
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isMarkov_Pσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.rσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.B
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Tσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Tσ_apply
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Tσ_eq
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Tσ_monotone
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.abs_Tσ_sub_le
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isContractionOn_Tσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isFixedPt_vσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.eq_vσ_of_isFixedPt
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.tendsto_iterate_Tσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ_eq
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.norm_smul_Pσ_mulVec_le
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isUnit_one_sub_smul_Pσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ_eq_inv
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.norm_pow_smul_mulVec_le
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.summable_pow_smul_mulVec
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.iterate_Tσ_eq
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.iterate_Tσ_zero
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ_eq_tsum
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.abs_vσ_le
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.T
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.T_apply
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.B_le_T
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Tσ_le_T
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.B_mono
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.T_monotone
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.abs_B_sub_le
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isContractionOn_T
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.IsGreedy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.greedy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.greedy_mem
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isGreedy_greedy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.greedyPolicy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isGreedy_iff_Tσ_eq_T
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Tσ_eq_T_of_isGreedy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.T_apply_eq_sup'
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isGreatest_T
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.antiGreedy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.antiGreedy_mem
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isLeast_Tσ_antiGreedy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vstar
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ_le_vstar
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.IsOptimal
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isFixedPt_T_vstar
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.eq_vstar_of_isFixedPt
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.bellman_equation
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.tendsto_iterate_T
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.norm_iterate_T_sub_vstar_le
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.globallyStable_T
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isOptimal_iff
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isOptimal_iff_isGreedy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isOptimal_greedy_vstar
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.exists_isOptimal
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.subgradient_of_isGreedy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.newton_step_eq_vσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ_le_vσ_of_isGreedy
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isOptimal_of_hpi_fixed
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.opi_one_step_eq_vfi
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.tendsto_opi_inner
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.withDiscount
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.IsFeasible_withDiscount
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Policy_withDiscount
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ_withDiscount_indep
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Aσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Dσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Nσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Aσ_eval
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Dσ_eval
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Nσ_eval
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.isUnit_one_sub_smul_markov
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Dσ_eval_pos
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.cramer_eq_det_smul_vσ
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ_eq_div
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ_withDiscount
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.Rnum
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.diff_eq
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.sign_eq
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.unitRoots
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.lastRoot
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.mem_unitRoots
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.lastRoot_lt_one
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.lastRoot_nonneg
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.le_lastRoot_of_isRoot
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.eval_sign_const
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.feasibleTriples
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.feasibleTriples_nonempty
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.βbar
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.βbar_lt_one
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.βbar_nonneg
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.lastRoot_le_βbar
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.sign_const
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.IsBlackwellOptimal
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.blackwell_uniform_threshold
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.exists_isBlackwellOptimal
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.exR
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.exP
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.ex
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.ex_feasible
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.patient
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.impatient
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.patientVal
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.impatientVal
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ_patient
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.vσ_impatient
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.patientVal_ge
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.impatient_better_below
#print axioms SargentStachurski.MarkovDecisionProcesses.MDP.patient_isBlackwellOptimal
