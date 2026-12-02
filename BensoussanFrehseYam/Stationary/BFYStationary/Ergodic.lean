/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYStationary.Setup
import ContinuousTime.Irreducible

/-!
# The ergodic interpretation: the limit `α → 0` (BFY §7.1, p. 59)

Bensoussan, Frehse and Yam (2013), Section 7.1, p. 59, contrast their discounted stationary
problem with the ergodic problem of Lasry and Lions ("To obtain stationary problems, Lasry and
Lions consider ergodic situations"). In the finite-state setting the two are linked by an Abelian
limit, proved here at level (a):

* **Abelian limit of the occupation law** (`st_resolventLaw_tendsto`): if the generator `L` has a
  unique invariant probability vector `π`, the discounted occupation law
  `p_α = α m₀ (αI − L)⁻¹` of (7.8) converges to `π` as `α → 0⁺`, for every initial law `m₀`.
  Proof: `p_α` lies in the compact simplex, `p_α L = α(p_α − m₀) → 0`, so every cluster point is
  invariant, hence equal to `π`.
* **The ergodic cost** (`st_ergodic_cost`): `α J_α = α ⟨m₀, u_α⟩ → ⟨π, c⟩`.
* **Irreducible generators** (`st_unique_invariant_of_irreducible`): if `L + cI` is irreducible
  for some `c > 0`, the invariant law is unique (Sargent–Stachurski's Exercise 2.3.2 (iv) applied
  to the uniformised chain `I + L/c`), so the Abelian limit holds
  (`st_resolventLaw_tendsto_of_irreducible`).
* **Instance** (`st_twoState_tendsto`): the symmetric two-state chain, `p_α → (1/2, 1/2)`.

The existence of an invariant law for every intensity matrix (Brouwer) is
`BFY.FiniteStateMFG.fsm_exists_invariant`, imported.
-/

namespace BFY.Stationary

open Set Filter Topology Matrix
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `p_α L = α (p_α − m₀)`: the occupation law is invariant up to `O(α)`. -/
theorem st_resolventLaw_vecMul [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) (m₀ : X → ℝ) :
    fsm_resolventLaw L α m₀ ᵥ* L = α • (fsm_resolventLaw L α m₀ - m₀) := by
  have h := fsm_resolventLaw_spec hL hα m₀
  rw [vecMul_sub, vecMul_smul, vecMul_one] at h
  rw [smul_sub, ← h]
  abel

/-- BFY, Section 7.1, p. 59 [level (a)]: the ergodic interpretation, finite-state form (Abelian
limit). If `L` has a unique invariant probability vector `π`, the `α`-discounted occupation law
converges to `π` as `α → 0⁺`, for every initial probability vector `m₀`. -/
theorem st_resolventLaw_tendsto [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L)
    {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) {π₀ : X → ℝ}
    (huniq : ∀ p ∈ fsm_simplex, p ᵥ* L = 0 → p = π₀) :
    Tendsto (fun α => fsm_resolventLaw L α m₀) (𝓝[>] 0) (𝓝 π₀) := by
  have hmem : ∀ᶠ α in 𝓝[>] (0 : ℝ), fsm_resolventLaw L α m₀ ∈ fsm_simplex :=
    eventually_nhdsWithin_of_forall fun α hα => fsm_resolventLaw_isDistribution hL hα hm₀
  -- `p_α L → 0`
  have hlim : Tendsto (fun α => fsm_resolventLaw L α m₀ ᵥ* L) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun y => ?_
    have hbd : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        |(fsm_resolventLaw L α m₀ ᵥ* L) y| ≤ α * (1 + |m₀ y|) :=
      eventually_nhdsWithin_of_forall fun α hα => by
        have hα' : (0 : ℝ) < α := hα
        have hd := fsm_resolventLaw_isDistribution hL hα' hm₀
        rw [st_resolventLaw_vecMul hL hα' m₀]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos hα']
        refine mul_le_mul_of_nonneg_left ?_ hα'.le
        refine (abs_sub _ _).trans (add_le_add_left ?_ _)
        rw [abs_of_nonneg (hd.nonneg y)]
        exact fsm_le_one_of_mem_simplex hd y
    have hα0 : Tendsto (fun α : ℝ => α * (1 + |m₀ y|)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun α : ℝ => α * (1 + |m₀ y|)) (𝓝 0) (𝓝 (0 * (1 + |m₀ y|))) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hbd) hα0
  refine fsm_isCompact_simplex.tendsto_nhds_of_unique_mapClusterPt hmem fun q hq hcl => ?_
  refine huniq q hq ?_
  have hcont : ContinuousAt (fun p : X → ℝ => p ᵥ* L) q :=
    (Continuous.matrix_vecMul continuous_id continuous_const).continuousAt
  have hcl' := hcl.continuousAt_comp hcont
  have hne : NeBot (𝓝 (q ᵥ* L) ⊓ 𝓝 0) :=
    NeBot.mono hcl' (inf_le_inf_left _ hlim)
  exact eq_of_nhds_neBot hne

/-- BFY, Section 7.1, p. 59 [level (a)]: the ergodic cost: with a unique invariant law `π`,
`α J_α = α ⟨m₀, (αI − L)⁻¹ c⟩ → ⟨π, c⟩` as `α → 0⁺` (the constant of the ergodic problem). -/
theorem st_ergodic_cost [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) {π₀ : X → ℝ} (huniq : ∀ p ∈ fsm_simplex, p ᵥ* L = 0 → p = π₀)
    (c : X → ℝ) :
    Tendsto (fun α => α * (m₀ ⬝ᵥ fsm_statValue L α c)) (𝓝[>] 0) (𝓝 (π₀ ⬝ᵥ c)) := by
  simp only [eq_7_13]
  exact ((continuous_id.dotProduct continuous_const).tendsto π₀).comp
    (st_resolventLaw_tendsto hL hm₀ huniq)

/-- An irreducible `L + cI` (`c > 0`) gives a unique invariant probability vector of `L`, and it
is everywhere positive. -/
theorem st_unique_invariant_of_irreducible [Nonempty X] {L : Matrix X X ℝ}
    (hL : IsIntensity L) {c : ℝ} (hc : 0 < c)
    (hirr : SargentStachurski.ContinuousTime.Irreducible (L + c • 1)) :
    ∃ π₀ ∈ fsm_simplex, π₀ ᵥ* L = 0 ∧ (∀ x, 0 < π₀ x) ∧
      ∀ p ∈ fsm_simplex, p ᵥ* L = 0 → p = π₀ := by
  set P : Matrix X X ℝ := c⁻¹ • (L + c • 1) with hP
  have hPeq : P = 1 + c⁻¹ • L := by
    rw [hP, smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, add_comm]
  have hmarkov : IsMarkov P := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [hP, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hc.le) (hirr.1 x y)
    · simp only [hPeq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hL.2 x, mul_zero, add_zero, Matrix.one_apply, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
  have hPirr : SargentStachurski.ContinuousTime.Irreducible P := by
    refine ⟨hmarkov.nonneg, fun x y => ?_⟩
    obtain ⟨k, hk, hpos⟩ := hirr.2 x y
    refine ⟨k, hk, ?_⟩
    rw [hP, smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (pow_pos (inv_pos.2 hc) k) hpos
  have hiff : ∀ p : X → ℝ, p ᵥ* P = p ↔ p ᵥ* L = 0 := fun p => by
    rw [hPeq, vecMul_add, vecMul_one, vecMul_smul]
    constructor
    · intro h
      have h2 : c⁻¹ • (p ᵥ* L) = 0 := by
        have := congrArg (fun w => w - p) h
        simpa using this
      exact (smul_eq_zero.1 h2).resolve_left (inv_ne_zero hc.ne')
    · intro h
      rw [h, smul_zero, add_zero]
  obtain ⟨ψ, hψ, hψP, hψpos, huniq⟩ := hmarkov.exists_unique_stationary_of_irreducible hPirr
  exact ⟨ψ, hψ, (hiff ψ).1 hψP, hψpos, fun p hp hpL => huniq p hp ((hiff p).2 hpL)⟩

/-- BFY, Section 7.1, p. 59 [level (a)]: the Abelian limit for an irreducible generator: if
`L + cI` is irreducible (`c > 0`), the occupation law converges, as `α → 0⁺`, to the unique
invariant law, which is everywhere positive. -/
theorem st_resolventLaw_tendsto_of_irreducible [Nonempty X] {L : Matrix X X ℝ}
    (hL : IsIntensity L) {c : ℝ} (hc : 0 < c)
    (hirr : SargentStachurski.ContinuousTime.Irreducible (L + c • 1)) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) :
    ∃ π₀ ∈ fsm_simplex, π₀ ᵥ* L = 0 ∧ (∀ x, 0 < π₀ x) ∧
      Tendsto (fun α => fsm_resolventLaw L α m₀) (𝓝[>] 0) (𝓝 π₀) := by
  obtain ⟨π₀, hπ, hπL, hpos, huniq⟩ := st_unique_invariant_of_irreducible hL hc hirr
  exact ⟨π₀, hπ, hπL, hpos, st_resolventLaw_tendsto hL hm₀ huniq⟩

/-- The symmetric two-state generator (switching at rate one). -/
def st_twoStateGen : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

/-- The symmetric two-state generator is an intensity matrix. -/
theorem st_twoStateGen_isIntensity : IsIntensity st_twoStateGen := by
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · fin_cases x <;> fin_cases y <;> simp_all [st_twoStateGen]
  · fin_cases x <;> simp [st_twoStateGen, Fin.sum_univ_two]

/-- **Instance** of the Abelian limit: for the symmetric two-state chain and any initial law,
the occupation law tends to `(1/2, 1/2)` as `α → 0⁺`. -/
theorem st_twoState_tendsto {m₀ : Fin 2 → ℝ} (hm₀ : IsDistribution m₀) :
    Tendsto (fun α => fsm_resolventLaw st_twoStateGen α m₀) (𝓝[>] 0)
      (𝓝 fun _ => 1 / 2) := by
  have hirr : SargentStachurski.ContinuousTime.Irreducible (st_twoStateGen + (2 : ℝ) • 1) := by
    refine irreducible_of_pos fun x y => ?_
    fin_cases x <;> fin_cases y <;> norm_num [st_twoStateGen]
  obtain ⟨π₀, hπ, hπL, -, hlim⟩ :=
    st_resolventLaw_tendsto_of_irreducible st_twoStateGen_isIntensity two_pos hirr hm₀
  have hhalf : π₀ = fun _ => 1 / 2 := by
    have h0 := congrFun hπL 0
    have hs := hπ.sum_eq_one
    simp only [vecMul, dotProduct, Fin.sum_univ_two, st_twoStateGen] at h0 hs
    norm_num at h0
    funext x
    fin_cases x <;> simp <;> linarith
  rwa [hhalf] at hlim

end BFY.Stationary
