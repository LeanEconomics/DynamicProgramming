/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYStationary.Duality
import BFYNashApproximation.Rate
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The approximate `N`-player Nash equilibrium (BFY §7.4, pp. 64–66)

Bensoussan, Frehse and Yam (2013), Section 7.4, (7.32)–(7.40), pp. 64–66, at level (a) in the
finite-state setting with a finite action set. Each player `i` controls an independent chain with
generator `L_{vⁱ}` (local feedbacks, dynamics not depending on the others), and pays
`f(xⁱ, vⁱ) + f₀(xⁱ, μ)`, where `μ = (N − 1)⁻¹ ∑_{j ≠ i} α ∫₀^∞ e^{−αs} δ_{xʲ(s)} ds` is the average
of the others' discounted occupation measures (7.34): a random probability vector that does not
depend on player `i`'s control.

* **(7.32)–(7.34)**: the reduction of player `i`'s cost. If `xⁱ(t)` has law `m₀ e^{tL_v}` and is
  independent of `μ`, then `E f₀(xⁱ(t), μ) = ∑_x P(xⁱ(t) = x) E f₀(x, μ)` (`st_indep_expect`),
  so player `i`'s cost is the single-agent discounted cost with coupling `F(x) = E f₀(x, μ)`
  (`st_nCost`, `eq_7_34`).
* **(7.35)–(7.37)**: if `u_N` solves `αu_N = H(x, u_N) + E f₀(x, μ_N)` (7.36), the copies of
  `v̂_N` form a Nash equilibrium with value `J^{N,i}(v̂_N) = ⟨m₀, u_N⟩` (`eq_7_37`).
* **(7.38)–(7.39)**: `m_N = α ∫₀^∞ e^{−αt} p̂_N(t) dt` solves (7.39) (`eq_7_39`), and it is the
  mean of each player's discounted occupation measure (`st_occupation_mean`, by Fubini).
* **The law of large numbers step (p. 66)**: for the average of `N − 1` pairwise independent
  occupation measures with mean `m_N`, `E|⟨φ, μ_N⟩ − ⟨φ, m_N⟩| ≤ ‖φ‖_∞ / √(N − 1)`
  (`st_lln_rate`, from `BFY.NashApproximation.na_integral_abs_sum_sub_le`); for an aggregate
  coupling `f₀(x, m) = Ψ(x, ⟨K_x, m⟩)` with `Ψ` Lipschitz,
  `|E f₀(x, μ_N) − f₀(x, m_N)| ≤ Lip ‖K_x‖_∞ / √(N − 1)` (`st_coupling_rate`), and
  `E f₀(x, μ_N) → f₀(x, m)` when `m_N → m` (`st_coupling_tendsto`). The book invokes the strong law
  for a family that changes with `N` (a triangular array: the `x̂ʲ` depend on `u_N`); the bound
  here holds for each `N` uniformly in the family, which is what the limit needs.
* **(7.40)** (`eq_7_40`): if `m_N → m` and `E f₀(x, μ_N) → f₀(x, m)`, then `u_N → u` and, along a
  subsequence on which `v̂_N = v̄` (finitely many feedbacks), `(u, m)` solves the stationary system
  (7.40) with feedback `v̄`, a stationary MFG equilibrium. The book's diffusion version (Sobolev
  estimates, weak* compactness) is level (c).
-/

namespace BFY.Stationary

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- BFY, (7.34), p. 64 [level (a)]: the independence step. If the `X`-valued `ξ` (player `i`'s
state) is independent of `μ` (the others' occupation measure), then
`E g(ξ, μ) = ∑_x P(ξ = x) E g(x, μ)`. -/
theorem st_indep_expect [IsProbabilityMeasure P] [MeasurableSpace X]
    [MeasurableSingletonClass X] {E : Type*} [MeasurableSpace E] {ξ : Ω → X} {μ : Ω → E}
    (hξ : Measurable ξ) (hind : IndepFun ξ μ P) (g : X → E → ℝ) (hg : ∀ x, Measurable (g x))
    (hgi : ∀ x, Integrable (fun ω => g x (μ ω)) P) (hμ : Measurable μ) :
    ∫ ω, g (ξ ω) (μ ω) ∂P = ∑ x, P.real (ξ ⁻¹' {x}) * ∫ ω, g x (μ ω) ∂P := by
  classical
  have hpt : ∀ ω, g (ξ ω) (μ ω) =
      ∑ x, (ξ ⁻¹' {x}).indicator (1 : Ω → ℝ) ω * g x (μ ω) := fun ω => by
    rw [Finset.sum_eq_single (ξ ω)]
    · simp [Set.indicator]
    · intro x _ hx
      simp [Set.indicator, Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hpt]
  have hmeas : ∀ x, MeasurableSet (ξ ⁻¹' {x}) := fun x => hξ (measurableSet_singleton x)
  rw [integral_finsetSum _ fun x _ => ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hind' : IndepFun ((ξ ⁻¹' {x}).indicator (1 : Ω → ℝ)) (fun ω => g x (μ ω)) P := by
      have h1 : (ξ ⁻¹' {x}).indicator (1 : Ω → ℝ) =
          (({x} : Set X).indicator (1 : X → ℝ)) ∘ ξ := by
        funext ω
        simp [Set.indicator, Pi.single_apply]
      rw [h1]
      exact hind.comp (measurable_of_finite _) (hg x)
    have := hind'.integral_mul_eq_mul_integral
      ((measurable_one.indicator (hmeas x)).aestronglyMeasurable)
      (((hg x).comp hμ).aestronglyMeasurable)
    simp only [Pi.mul_def] at this
    rw [this, integral_indicator_one (hmeas x)]
  · refine ((hgi x).indicator (hmeas x)).congr (ae_of_all _ fun ω => ?_)
    by_cases h : ξ ω = x <;> simp [Set.indicator, h]

/-- BFY, (7.34), p. 64 [level (a)]: finite-state form: the cost of player `i` using the
feedback `v` when the others' occupation measure is the random vector `μ`:
`⟨m₀, (αI − L_v)⁻¹ (f(·, v) + E f₀(·, μ))⟩`. -/
noncomputable def st_nCost [DecidableEq X] (M : st_Model X V) (f₀ : X → (X → ℝ) → ℝ)
    (P : Measure Ω) (μ : Ω → X → ℝ) (α : ℝ) (m₀ : X → ℝ) (v : X → V) : ℝ :=
  m₀ ⬝ᵥ fsm_statValue (st_gen M v) α (fun x => M.f x (v x) + ∫ ω, f₀ x (μ ω) ∂P)

/-- BFY, (7.32)–(7.34), p. 64 [level (a)]: finite-state form: if player `i`'s state `ξ(t)` has the
law `m₀ e^{tL_v}` of (7.33) and is independent of the others' occupation measure `μ` (the
trajectories (7.32) are independent), then player `i`'s cost (7.34),
`∫₀^∞ e^{−αt} E[f(ξ(t), v(ξ(t))) + f₀(ξ(t), μ)] dt`, is `st_nCost`, the single-agent discounted
cost with coupling `E f₀(x, μ)`. -/
theorem eq_7_34 [DecidableEq X] [Nonempty X] [IsProbabilityMeasure P] [MeasurableSpace X]
    [MeasurableSingletonClass X] (M : st_Model X V) {f₀ : X → (X → ℝ) → ℝ}
    (hf₀ : ∀ x, Measurable (f₀ x)) {B : ℝ} (hB : ∀ x m, |f₀ x m| ≤ B) {α : ℝ} (hα : 0 < α)
    (m₀ : X → ℝ) (v : X → V) {μ : Ω → X → ℝ} (hμ : Measurable μ) {ξ : ℝ → Ω → X}
    (hξ : ∀ t, Measurable (ξ t)) (hind : ∀ t, IndepFun (ξ t) μ P)
    (hlaw : ∀ t, 0 < t → ∀ x, P.real (ξ t ⁻¹' {x}) = (m₀ ᵥ* NormedSpace.exp (t • st_gen M v)) x) :
    st_nCost M f₀ P μ α m₀ v = ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) *
      ∫ ω, (M.f (ξ t ω) (v (ξ t ω)) + f₀ (ξ t ω) (μ ω)) ∂P := by
  rw [st_nCost, eq_7_6 (st_gen_isIntensity M v) hα]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  congr 1
  have hfi : ∀ x, Integrable (fun ω => f₀ x (μ ω)) P := fun x =>
    Integrable.of_bound ((hf₀ x).comp hμ).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB x (μ ω))
  have hgi : ∀ x, Integrable (fun ω => M.f x (v x) + f₀ x (μ ω)) P := fun x =>
    (integrable_const _).add (hfi x)
  rw [st_indep_expect (hξ t) (hind t) (fun x e => M.f x (v x) + f₀ x e)
    (fun x => measurable_const.add (hf₀ x)) hgi hμ]
  simp only [dotProduct, hlaw t ht]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_add (integrable_const _) (hfi x), integral_const]
  simp

variable [DecidableEq X]

/-- **Instance** of the hypotheses of `eq_7_34`: with the jump-free model `st_ceModel`, the
initial law `δ₀`, the probability space `(Fin 2, δ₀)`, the state process `ξ(t) = id` and a
deterministic occupation measure `μ`, the state is measurable, independent of `μ`, and has the
law `m₀ e^{tL_v}` of (7.33). -/
theorem st_eq_7_34_instance (v : Fin 2 → ℝ) (μ₀ : Fin 2 → ℝ) :
    (∀ _t : ℝ, Measurable fun ω : Fin 2 => ω) ∧
      (∀ _t : ℝ, IndepFun (fun ω : Fin 2 => ω) (fun _ => μ₀) (Measure.dirac 0)) ∧
      ∀ t : ℝ, 0 < t → ∀ x, (Measure.dirac (0 : Fin 2)).real ((fun ω => ω) ⁻¹' {x}) =
        (Pi.single 0 1 ᵥ* NormedSpace.exp (t • st_gen st_ceModel v)) x := by
  have hgen : st_gen st_ceModel v = 0 := by
    ext x y
    simp [st_gen, st_ceModel]
  refine ⟨fun _ => measurable_id, fun _ => indepFun_const_right _ _, fun t _ x => ?_⟩
  rw [hgen, smul_zero, NormedSpace.exp_zero, vecMul_one]
  fin_cases x <;> simp [Measure.real]

/-- BFY, (7.35)–(7.37), pp. 64–65 [level (a)]: finite-state form. If `u_N` solves (7.36),
`αu_N = min_v [f(x, v) + Q u_N] + E f₀(x, μ_N)`, with minimising feedback `v̂_N`, where `μ_N` is
the occupation measure of the other players (who use `v̂_N`), then
`J^{N,i}(v̂_N) = ⟨m₀, u_N⟩` (7.37) and no player gains by deviating to any feedback `v`:
the copies of `v̂_N` form a Nash equilibrium (for `m₀ ≥ 0`). -/
theorem eq_7_37 [Nonempty X] (M : st_Model X V) (f₀ : X → (X → ℝ) → ℝ) (μ : Ω → X → ℝ)
    {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ} (hm₀ : ∀ x, 0 ≤ m₀ x) {uN : X → ℝ} {vN : X → V}
    (huN : st_IsHJB M α (fun x => ∫ ω, f₀ x (μ ω) ∂P) uN vN) :
    st_nCost M f₀ P μ α m₀ vN = m₀ ⬝ᵥ uN ∧
      ∀ v, st_nCost M f₀ P μ α m₀ vN ≤ st_nCost M f₀ P μ α m₀ v := by
  obtain ⟨heq, -, hle⟩ := fsm_stat_verification _ hα (huN.toFsm 0).1 (huN.toFsm 0).2
  refine ⟨?_, fun v => hle hm₀ v⟩
  rw [heq]
  rfl

/-- BFY, (7.38)–(7.39), p. 65 [level (a)]: finite-state form: `m_N = α ∫₀^∞ e^{−αt} p̂_N(t) dt`,
with `p̂_N(t) = m₀ e^{tL_{v̂_N}}` the law (7.38) of each `x̂ⁱ(t)`, solves (7.39),
`m_N (αI − L_{v̂_N}) = α m₀`, and is a probability vector. -/
theorem eq_7_39 [Nonempty X] (M : st_Model X V) {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) (vN : X → V) :
    (∀ y, st_law M α m₀ vN y = α * ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) *
      (m₀ ᵥ* NormedSpace.exp (t • st_gen M vN)) y) ∧
      st_law M α m₀ vN ᵥ* (α • (1 : Matrix X X ℝ) - st_gen M vN) = α • m₀ ∧
      IsDistribution (st_law M α m₀ vN) :=
  ⟨fun y => eq_7_8 (st_gen_isIntensity M vN) hα m₀ y, eq_7_15 M hα hm₀ vN⟩

/-- BFY, p. 66 [level (a)]: finite-state form: the mean of a player's discounted occupation
measure `α ∫₀^∞ e^{−αs} δ_{ξ(s)} ds` is the occupation law `m = α ∫₀^∞ e^{−αs} p(s) ds`, when `ξ(s)`
has law `p(s) = m₀ e^{sL}` (Fubini). -/
theorem st_occupation_mean [Nonempty X] [IsProbabilityMeasure P] [MeasurableSpace X]
    [MeasurableSingletonClass X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ} (hα : 0 < α)
    (m₀ : X → ℝ) {ξ : ℝ → Ω → X} (hξ : Measurable (Function.uncurry ξ))
    (hlaw : ∀ t, 0 < t → ∀ x, P.real (ξ t ⁻¹' {x}) = (m₀ ᵥ* NormedSpace.exp (t • L)) x)
    (y : X) :
    ∫ ω, (α * ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) * (({y} : Set X).indicator 1 (ξ t ω)))
      ∂P = fsm_resolventLaw L α m₀ y := by
  rw [eq_7_8 hL hα, integral_const_mul]
  congr 1
  set h : Ω → ℝ → ℝ := fun ω t => Real.exp (-(t * α)) * (({y} : Set X).indicator 1 (ξ t ω))
    with hh
  have hexp : Integrable (fun t : ℝ => Real.exp (-(t * α))) (volume.restrict (Ioi 0)) := by
    have := exp_neg_integrableOn_Ioi 0 hα
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only
    ring_nf
  have hmeas : Measurable (Function.uncurry h) := by
    have h1 : Measurable fun q : Ω × ℝ => ξ q.2 q.1 := hξ.comp measurable_swap
    exact ((Real.continuous_exp.measurable.comp ((measurable_snd.mul_const α).neg)).mul
      ((measurable_of_finite (({y} : Set X).indicator (1 : X → ℝ))).comp h1))
  have hint : Integrable (Function.uncurry h) (P.prod (volume.restrict (Ioi 0))) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hexp).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry, hh, one_mul, norm_mul, Real.norm_eq_abs, Real.abs_exp]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    by_cases hq : ξ q.2 q.1 = y <;> simp [Set.indicator, hq]
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [hh]
  rw [integral_const_mul, ← hlaw t ht y]
  congr 1
  have : (fun ω => ({y} : Set X).indicator (1 : X → ℝ) (ξ t ω)) =
      (ξ t ⁻¹' {y}).indicator 1 := by
    funext ω
    simp [Set.indicator]
  rw [this, integral_indicator_one]
  exact (hξ.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton y)

omit [DecidableEq X] in
/-- BFY, p. 66 [level (a)]: the law of large numbers step, with rate, finite-state form. For
`n ≥ 1` pairwise independent random occupation measures `Oⱼ` (probability vectors) with common
mean `m_N`, the average `μ_N = n⁻¹ ∑ⱼ Oⱼ` satisfies `E|⟨μ_N, φ⟩ − ⟨m_N, φ⟩| ≤ B / √n` whenever
`|φ| ≤ B`. The bound holds for each family, so it applies to the `N`-dependent families of §7.4. -/
theorem st_lln_rate [Nonempty X] [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) (O : ℕ → Ω → X → ℝ)
    (hO : ∀ j, Measurable (O j)) (hsimp : ∀ j ω, O j ω ∈ fsm_simplex)
    (hind : Pairwise fun j k => IndepFun (O j) (O k) P) {mN : X → ℝ}
    (hmean : ∀ j y, ∫ ω, O j ω y ∂P = mN y) (φ : X → ℝ) {B : ℝ} (hB : ∀ y, |φ y| ≤ B) :
    ∫ ω, |((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, O j ω) ⬝ᵥ φ - mN ⬝ᵥ φ| ∂P ≤ B / √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary X))
  set Y : ℕ → Ω → ℝ := fun j ω => O j ω ⬝ᵥ φ with hY
  have hYm : ∀ j, Measurable (Y j) := fun j => by
    simp only [hY, dotProduct]
    exact Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp (hO j)).mul_const _
  have hYb : ∀ j ω, |Y j ω| ≤ B := fun j ω => by
    have hd := hsimp j ω
    simp only [hY, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ y, |O j ω y * φ y| ≤ ∑ y, O j ω y * B := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hd.nonneg y)]
          exact mul_le_mul_of_nonneg_left (hB y) (hd.nonneg y)
      _ = B := by rw [← Finset.sum_mul, hd.sum_eq_one, one_mul]
  have hYi : ∀ j, ∫ ω, Y j ω ∂P = mN ⬝ᵥ φ := fun j => by
    simp only [hY, dotProduct]
    rw [integral_finsetSum _ fun y _ => ?_]
    · exact Finset.sum_congr rfl fun y _ => by rw [integral_mul_const, hmean j y]
    · refine Integrable.of_bound (((measurable_pi_apply y).comp (hO j)).mul_const _
        ).aestronglyMeasurable (|φ y|) (ae_of_all _ fun ω => ?_)
      have hd := hsimp j ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd.nonneg y)]
      exact mul_le_of_le_one_left (abs_nonneg _) (fsm_le_one_of_mem_simplex hd y)
  have hYind : Set.Pairwise ↑(Finset.range n) fun j k => IndepFun (Y j) (Y k) P :=
    fun j _ k _ hjk => by
      have hc : Measurable fun m : X → ℝ => m ⬝ᵥ φ := by
        simp only [dotProduct]
        exact Finset.measurable_sum _ fun y _ => (measurable_pi_apply y).mul_const _
      exact (hind hjk).comp hc hc
  have hrate := BFY.NashApproximation.na_integral_abs_sum_sub_le Y (Finset.range n)
    (fun j _ => hYm j) B hB0 (fun j _ ω => hYb j ω) hYind
  simp only [hYi, Finset.card_range] at hrate
  have hpt : ∀ ω, |((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, O j ω) ⬝ᵥ φ - mN ⬝ᵥ φ| =
      (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, (Y j ω - mN ⬝ᵥ φ)| := fun ω => by
    rw [smul_dotProduct, sum_dotProduct, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, smul_eq_mul, ← abs_of_pos (inv_pos.2 hn0), ← abs_mul,
      abs_of_pos (inv_pos.2 hn0), mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
  simp only [hpt]
  rw [integral_const_mul]
  calc (n : ℝ)⁻¹ * ∫ ω, |∑ j ∈ Finset.range n, (Y j ω - mN ⬝ᵥ φ)| ∂P
      ≤ (n : ℝ)⁻¹ * (B * √(n : ℝ)) := mul_le_mul_of_nonneg_left hrate (inv_nonneg.2 hn0.le)
    _ = B / √(n : ℝ) := by
      have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hn0
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring

omit [DecidableEq X] in
/-- BFY, p. 66 [level (a)]: the coupling converges at rate `1/√(N − 1)` for an aggregate
interaction `f₀(x, m) = Ψ(⟨m, K⟩)` with `Ψ` Lipschitz and `|K| ≤ B`:
`|E f₀(x, μ_N) − f₀(x, m_N)| ≤ Lip · B / √n`, `μ_N` the average of `n` pairwise independent
occupation measures with mean `m_N`. -/
theorem st_coupling_rate [Nonempty X] [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (O : ℕ → Ω → X → ℝ)
    (hO : ∀ j, Measurable (O j)) (hsimp : ∀ j ω, O j ω ∈ fsm_simplex)
    (hind : Pairwise fun j k => IndepFun (O j) (O k) P) {mN : X → ℝ}
    (hmean : ∀ j y, ∫ ω, O j ω y ∂P = mN y) (K : X → ℝ) {B : ℝ} (hB : ∀ y, |K y| ≤ B)
    (Ψ : ℝ → ℝ) {Lip : ℝ} (hLip : 0 ≤ Lip) (hΨ : ∀ a b, |Ψ a - Ψ b| ≤ Lip * |a - b|) :
    |∫ ω, Ψ (((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, O j ω) ⬝ᵥ K) ∂P - Ψ (mN ⬝ᵥ K)| ≤
      Lip * (B / √(n : ℝ)) := by
  have hc : Continuous fun m : X → ℝ => m ⬝ᵥ K := continuous_id.dotProduct continuous_const
  have hΨc : Continuous Ψ := by
    refine Metric.continuous_iff.2 fun a ε hε => ⟨ε / (Lip + 1), by positivity, fun b hb => ?_⟩
    rw [Real.dist_eq] at hb ⊢
    calc |Ψ b - Ψ a| ≤ Lip * |b - a| := hΨ b a
      _ ≤ (Lip + 1) * |b - a| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (Lip + 1) * (ε / (Lip + 1)) := mul_lt_mul_of_pos_left hb (by linarith)
      _ = ε := by field_simp
  set A : Ω → X → ℝ := fun ω => (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, O j ω with hA
  have hAm : Measurable A := by
    simp only [hA]
    exact Measurable.const_smul (Finset.measurable_sum (Finset.range n) fun j _ => hO j)
      ((n : ℝ)⁻¹)
  have hAs : ∀ ω, A ω ∈ fsm_simplex := fun ω => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun y => ?_, ?_⟩
    · simp only [hA, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hn0.le)
        (Finset.sum_nonneg fun j _ => (hsimp j ω).nonneg y)
    · simp only [hA, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [(hsimp _ ω).sum_eq_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      exact inv_mul_cancel₀ hn0.ne'
  have hint : Integrable (fun ω => Ψ (A ω ⬝ᵥ K)) P := by
    refine Integrable.of_bound ((hΨc.comp hc).measurable.comp hAm).aestronglyMeasurable
      (|Ψ 0| + Lip * B) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hbd : |A ω ⬝ᵥ K| ≤ B := by
      have hd := hAs ω
      simp only [dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ y, |A ω y * K y| ≤ ∑ y, A ω y * B := Finset.sum_le_sum fun y _ => by
            rw [abs_mul, abs_of_nonneg (hd.nonneg y)]
            exact mul_le_mul_of_nonneg_left (hB y) (hd.nonneg y)
        _ = B := by rw [← Finset.sum_mul, hd.sum_eq_one, one_mul]
    have := hΨ (A ω ⬝ᵥ K) 0
    rw [sub_zero] at this
    calc |Ψ (A ω ⬝ᵥ K)| ≤ |Ψ (A ω ⬝ᵥ K) - Ψ 0| + |Ψ 0| := by
          have := abs_sub_abs_le_abs_sub (Ψ (A ω ⬝ᵥ K)) (Ψ 0)
          linarith
      _ ≤ |Ψ 0| + Lip * B := by nlinarith
  have hlln := st_lln_rate hn O hO hsimp hind hmean K hB
  have hc0 : ∫ _ω, Ψ (mN ⬝ᵥ K) ∂P = Ψ (mN ⬝ᵥ K) := by simp
  rw [← hc0, ← integral_sub hint (integrable_const _)]
  calc |∫ ω, (Ψ (A ω ⬝ᵥ K) - Ψ (mN ⬝ᵥ K)) ∂P|
      ≤ ∫ ω, |Ψ (A ω ⬝ᵥ K) - Ψ (mN ⬝ᵥ K)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, Lip * |A ω ⬝ᵥ K - mN ⬝ᵥ K| ∂P := by
        refine integral_mono (hint.sub (integrable_const _)).abs ?_ fun ω => hΨ _ _
        refine Integrable.const_mul ?_ Lip
        refine Integrable.of_bound ((hc.measurable.comp hAm).sub_const _).abs.aestronglyMeasurable
          (2 * B + 2 * |mN ⬝ᵥ K|) (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_abs]
        have hd := hAs ω
        have hbd : |A ω ⬝ᵥ K| ≤ B := by
          simp only [dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ y, |A ω y * K y| ≤ ∑ y, A ω y * B := Finset.sum_le_sum fun y _ => by
                rw [abs_mul, abs_of_nonneg (hd.nonneg y)]
                exact mul_le_mul_of_nonneg_left (hB y) (hd.nonneg y)
            _ = B := by rw [← Finset.sum_mul, hd.sum_eq_one, one_mul]
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary X))
        calc |A ω ⬝ᵥ K - mN ⬝ᵥ K| ≤ |A ω ⬝ᵥ K| + |mN ⬝ᵥ K| := abs_sub _ _
          _ ≤ 2 * B + 2 * |mN ⬝ᵥ K| := by linarith [abs_nonneg (mN ⬝ᵥ K)]
    _ = Lip * ∫ ω, |A ω ⬝ᵥ K - mN ⬝ᵥ K| ∂P := integral_const_mul _ _
    _ ≤ Lip * (B / √(n : ℝ)) := mul_le_mul_of_nonneg_left hlln hLip

omit [Fintype X] [DecidableEq X] in
/-- BFY, p. 66 [level (a)]: "if `f₀(x, m)` is continuous in `m` … we will get
`E f₀(x, μ_N) → f₀(x, m)`": if `|E f₀(x, μ_N) − f₀(x, m_N)| → 0` (e.g. by `st_coupling_rate`),
`m_N → m` and `f₀(x, ·)` is continuous at `m`, then `E f₀(x, μ_N) → f₀(x, m)`. -/
theorem st_coupling_tendsto {F : ℕ → ℝ} {f₀ : (X → ℝ) → ℝ} {mN : ℕ → X → ℝ} {m : X → ℝ}
    (hgap : Tendsto (fun N => |F N - f₀ (mN N)|) atTop (𝓝 0))
    (hm : Tendsto mN atTop (𝓝 m)) (hf₀ : ContinuousAt f₀ m) :
    Tendsto F atTop (𝓝 (f₀ m)) := by
  have h1 : Tendsto (fun N => f₀ (mN N)) atTop (𝓝 (f₀ m)) := hf₀.tendsto.comp hm
  have h2 : Tendsto (fun N => F N - f₀ (mN N)) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 hgap
  simpa using h2.add h1

/-- BFY, (7.40), p. 66 [level (a)]: finite-state form of the limit `N → ∞`. Let `u_N` solve (7.36)
with coupling `F_N(x) = E f₀(x, μ_N)` and minimising feedback `v̂_N`, and `m_N` be the occupation
law of `v̂_N` (7.39). If `m_N → m` and `F_N(x) → f₀(x, m)` for every `x`, then `u_N → u` for a
solution `u` of `αu = H(x, u) + f₀(x, m)`, and there is a feedback `v̄` (equal to `v̂_N` for
infinitely many `N`) such that `(u, m)` solves the stationary system (7.40),
`m = p_{v̄,α}`, and `(v̄, m)` is a stationary MFG equilibrium. -/
theorem eq_7_40 [Nonempty X] [Finite V] [Nonempty V] (M : st_Model X V)
    (f₀ : X → (X → ℝ) → ℝ) {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ} (hm₀ : IsDistribution m₀)
    {F : ℕ → X → ℝ} {uN : ℕ → X → ℝ} {vN : ℕ → X → V}
    (huN : ∀ N, st_IsHJB M α (F N) (uN N) (vN N)) {m : X → ℝ}
    (hm : Tendsto (fun N => st_law M α m₀ (vN N)) atTop (𝓝 m))
    (hF : ∀ x, Tendsto (fun N => F N x) atTop (𝓝 (f₀ x m))) :
    ∃ (u : X → ℝ) (vbar : X → V), Tendsto uN atTop (𝓝 u) ∧
      st_IsHJB M α (fun x => f₀ x m) u vbar ∧ m = st_law M α m₀ vbar ∧
      (∃ᶠ N in atTop, vN N = vbar) ∧ fsm_IsStatMFG (st_toFsm M f₀) α m₀ vbar m := by
  obtain ⟨u, vstar, hu⟩ := st_hjb_exists M hα fun x => f₀ x m
  -- `u_N → u` by stability
  have huconv : Tendsto uN atTop (𝓝 u) := by
    refine tendsto_pi_nhds.2 fun x => ?_
    have hbd : ∀ N, |uN N x - u x| ≤ (∑ y, |F N y - f₀ y m|) / α := fun N => by
      have h1 := (huN N).toFsm m
      have h2 := hu.toFsm m
      refine st_hjb_stability M hα (F₁ := fun x _ => F N x) (F₂ := fun x _ => f₀ x m)
        h1.1 h1.2 h2.1 h2.2 (fun y => ?_) x
      exact Finset.single_le_sum (f := fun y => |F N y - f₀ y m|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ y)
    have hlim : Tendsto (fun N => (∑ y, |F N y - f₀ y m|) / α) atTop (𝓝 0) := by
      have : Tendsto (fun N => (∑ y, |F N y - f₀ y m|) / α) atTop
          (𝓝 ((∑ y : X, |f₀ y m - f₀ y m|) / α)) :=
        (tendsto_finsetSum _ fun y _ => ((hF y).sub_const _).abs).div_const α
      simpa using this
    have := squeeze_zero_norm (fun N => by rw [Real.norm_eq_abs]; exact hbd N) hlim
    simpa using this.add_const (u x)
  -- a feedback used infinitely often
  obtain ⟨vbar, hinf⟩ := Finite.exists_infinite_fiber vN
  have hfreq : ∃ᶠ N in atTop, vN N = vbar := by
    rw [Nat.frequently_atTop_iff_infinite]
    exact Set.infinite_coe_iff.1 hinf
  obtain ⟨φ, hφ, hφv⟩ := extraction_of_frequently_atTop hfreq
  have hφt := hφ.tendsto_atTop
  have hmbar : m = st_law M α m₀ vbar := by
    have h := hm.comp hφt
    have hc : (fun N => st_law M α m₀ (vN N)) ∘ φ = fun _ => st_law M α m₀ vbar := by
      funext n
      simp [hφv n]
    rw [hc] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hlagc : ∀ x w, Continuous fun q : X → ℝ => st_lag M x w q := fun x w =>
    continuous_const.add (continuous_finsetSum _ fun y _ => continuous_const.mul
      (continuous_apply y))
  have hus : Tendsto (fun n => uN (φ n)) atTop (𝓝 u) := huconv.comp hφt
  have hHJB : st_IsHJB M α (fun x => f₀ x m) u vbar := by
    refine ⟨fun x => ?_, fun x w => ?_⟩
    · have hl : Tendsto (fun n => α * uN (φ n) x) atTop (𝓝 (α * u x)) :=
        ((continuous_apply x).tendsto u |>.comp hus).const_mul α
      have hr : Tendsto (fun n => st_lag M x (vbar x) (uN (φ n)) + F (φ n) x) atTop
          (𝓝 (st_lag M x (vbar x) u + f₀ x m)) :=
        ((hlagc x (vbar x)).tendsto u |>.comp hus).add ((hF x).comp hφt)
      refine tendsto_nhds_unique hl (hr.congr fun n => ?_)
      have := (huN (φ n)).1 x
      rw [hφv n] at this
      exact this.symm
    · refine le_of_tendsto_of_tendsto' ((hlagc x (vbar x)).tendsto u |>.comp hus)
        ((hlagc x w).tendsto u |>.comp hus) fun n => ?_
      have := (huN (φ n)).2 x w
      rw [hφv n] at this
      exact this
  have hfp : m ᵥ* (α • (1 : Matrix X X ℝ) - fsm_gen (st_toFsm M f₀) m vbar) = α • m₀ := by
    rw [st_gen_toFsm, hmbar]
    exact (eq_7_15 M hα hm₀ vbar).1
  have hjb' : ∀ x, α * u x = fsm_lag (st_toFsm M f₀) x m (vbar x) u := fun x => by
    rw [st_lag_toFsm, hHJB.1 x]
  have hmin' : ∀ x w, fsm_lag (st_toFsm M f₀) x m (vbar x) u ≤
      fsm_lag (st_toFsm M f₀) x m w u := fun x w => by
    rw [st_lag_toFsm, st_lag_toFsm]
    linarith [hHJB.2 x w]
  exact ⟨u, vbar, huconv, hHJB, hmbar, hfreq,
    (eq_7_1 (st_toFsm M f₀) hα (fun x => hm₀.nonneg x) hjb' hmin' hfp).1⟩

end BFY.Stationary
