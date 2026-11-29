import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import RecursiveUtility.PAGaussianShocks
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.OrderClosed
import RecursiveUtility.PALogNormal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RecursiveUtility.AAVariational
import Mathlib.Probability.StrongLaw
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import LSTimeSeries.Jovanovic
import Mathlib.Probability.Moments.ComplexMGF
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Lognormal calculus

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Chapter 14: the lognormal
tools used throughout the chapter (pp. 553, 563, 571, 574, 581, 592).

* The Property of p. 563: if `log X ∼ N(µ, v)` then `E X = exp(µ + v/2)`
  (`lognormal_integral_exp`, and for `a + bε` with `ε ∼ N(0, 1)`:
  `lognormal_integral_exp_affine`, `lognormal_hasLaw_affine`) and
  `std X = E X · (exp v − 1)^{1/2}` (`lognormal_variance`, `lognormal_std`).
* The approximation `(exp x² − 1)^{1/2} ≈ |x|` for small `x` (p. 563, (14.8.10), (14.11.6)),
  made precise as a limit: `lognormal_sqrt_approx`.
* Independent standard normal shock vectors indexed by any finite type: the moment generating
  function `E exp(c + a·ξ) = exp(c + |a|²/2)` (`lognormal_integral_exp_shocks`) and
  `Cov(a·ξ, b·ξ) = a·b` (`lognormal_cov_shocks`), both reindexed from Miao's `Fin n` versions
  (`Miao.RecursiveUtility.pa_integral_exp_shocks`, `pa_cov_shocks`).
* The twisted density of p. 574: multiplying the `N(0, 1)` density by the likelihood ratio
  `exp(wε − w²/2)` gives the `N(w, 1)` density (`lognormal_twist`), and expectations under the
  twisted law are `g`-weighted expectations (`lognormal_integral_twist`).
* The Cauchy–Schwarz inequality for covariances (fn. 6, p. 556):
  `cov(X, Y)² ≤ var X · var Y` (`lognormal_sq_cov_le`) and `cov(X, Y) ≥ −σ(X)σ(Y)`
  (`lognormal_cov_ge_neg_sd`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Property, p. 563 (mean part): if `Y ∼ N(µ, v)` then `E e^Y = exp(µ + v/2)`. -/
theorem lognormal_integral_exp {Y : Ω → ℝ} {μ : ℝ} {v : NNReal}
    (hY : HasLaw Y (gaussianReal μ v) P) :
    ∫ ω, Real.exp (Y ω) ∂P = Real.exp (μ + v / 2) := by
  have h := mgf_gaussianReal hY 1
  simpa [mgf] using h

/-- LS, p. 553: for `ε ∼ N(0, 1)`, `E exp(a + bε) = exp(a + b²/2)`. -/
theorem lognormal_integral_exp_affine {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    (a b : ℝ) : ∫ ω, Real.exp (a + b * ε ω) ∂P = Real.exp (a + b ^ 2 / 2) := by
  have h := mgf_gaussianReal hε b
  simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  simp only [Real.exp_add, integral_const_mul]
  rw [h]

/-- For `ε ∼ N(0, 1)`, `a + bε ∼ N(a, b²)`. -/
theorem lognormal_hasLaw_affine {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (a b : ℝ) :
    HasLaw (fun ω => a + b * ε ω) (gaussianReal a (b ^ 2).toNNReal) P := by
  have hmap : HasLaw (fun x : ℝ => a + b * x) (gaussianReal a (b ^ 2).toNNReal)
      (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    have e : (fun x : ℝ => a + b * x) = (fun x => x + a) ∘ (fun x => b * x) := by
      funext x
      simp only [Function.comp_apply]
      ring
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · ring
    · ext
      simp [Real.coe_toNNReal _ (sq_nonneg b)]
  exact hmap.comp hε

/-- The lognormal variable `e^Y`, `Y ∼ N(µ, v)`, is square integrable. -/
theorem lognormal_memLp_exp {Y : Ω → ℝ} {μ : ℝ} {v : NNReal}
    (hY : HasLaw Y (gaussianReal μ v) P) : MemLp (fun ω => Real.exp (Y ω)) 2 P := by
  have hm : AEStronglyMeasurable (fun ω => Real.exp (Y ω)) P :=
    (Real.measurable_exp.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 (Integrable.of_integral_ne_zero ?_)
  have h := mgf_gaussianReal hY 2
  simp only [mgf] at h
  have e : (fun ω => Real.exp (Y ω) ^ 2) = fun ω => Real.exp (2 * Y ω) := by
    funext ω
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e, h]
  exact (Real.exp_pos _).ne'

/-- LS, Property, p. 563 (variance part): if `Y ∼ N(µ, v)` then
`Var e^Y = (E e^Y)² (exp v − 1)`. -/
theorem lognormal_variance [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ : ℝ} {v : NNReal}
    (hY : HasLaw Y (gaussianReal μ v) P) :
    Var[fun ω => Real.exp (Y ω); P] =
      (∫ ω, Real.exp (Y ω) ∂P) ^ 2 * (Real.exp v - 1) := by
  rw [variance_eq_sub (lognormal_memLp_exp hY), lognormal_integral_exp hY]
  have h := mgf_gaussianReal hY 2
  simp only [mgf] at h
  have e : (fun ω => Real.exp (Y ω)) ^ 2 = fun ω => Real.exp (2 * Y ω) := by
    funext ω
    simp only [Pi.pow_apply]
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e, h, ← Real.exp_nat_mul, mul_sub, mul_one, ← Real.exp_add]
  norm_num
  ring_nf

/-- LS, Property, p. 563: if `log X ∼ N(µ, v)` then `std(X) = E(X) (exp v − 1)^{1/2}`. -/
theorem lognormal_std [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ : ℝ} {v : NNReal}
    (hY : HasLaw Y (gaussianReal μ v) P) :
    Real.sqrt Var[fun ω => Real.exp (Y ω); P] =
      (∫ ω, Real.exp (Y ω) ∂P) * Real.sqrt (Real.exp v - 1) := by
  rw [lognormal_variance hY, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq]
  rw [lognormal_integral_exp hY]
  exact (Real.exp_pos _).le

/-- LS, p. 563 (and (14.8.10), (14.11.6)): "for small `x²`, `(exp x² − 1)^{1/2} ≈ |x|`",
made precise: `(exp x² − 1)^{1/2}/|x| → 1` as `x → 0`. -/
theorem lognormal_sqrt_approx :
    Tendsto (fun x : ℝ => Real.sqrt (Real.exp (x ^ 2) - 1) / |x|) (𝓝[≠] 0) (𝓝 1) := by
  have hslope : Tendsto (slope Real.exp 0) (𝓝[≠] 0) (𝓝 (Real.exp 0)) :=
    (hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_exp 0))
  have hsq : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) :=
        (continuous_pow 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_ne_zero 2 hx
  have h := ((hslope.comp hsq).sqrt)
  rw [Real.exp_zero, Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply, slope_def_field, sub_zero, Real.exp_zero]
  rw [div_eq_mul_inv, Real.sqrt_mul' _ (inv_nonneg.2 (sq_nonneg x)), Real.sqrt_inv,
    Real.sqrt_sq_eq_abs, div_eq_mul_inv]

/-- Independent standard normal shocks indexed by a finite type `ι`:
`E exp(c + ∑ a_i ξ_i) = exp(c + ½ ∑ a_i²)` (reindexing Miao's `pa_integral_exp_shocks`). -/
theorem lognormal_integral_exp_shocks {ι : Type*} [Fintype ι] {ξ : ι → Ω → ℝ}
    (hind : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (c : ℝ)
    (a : ι → ℝ) :
    ∫ ω, Real.exp (c + ∑ i, a i * ξ i ω) ∂P = Real.exp (c + (∑ i, a i ^ 2) / 2) := by
  let e := Fintype.equivFin ι
  have hind' : iIndepFun (fun k => ξ (e.symm k)) P := hind.precomp e.symm.injective
  have h := Miao.RecursiveUtility.pa_integral_exp_shocks hind' (fun k => hlaw (e.symm k)) c
    (fun k => a (e.symm k))
  have h1 : ∀ ω, ∑ k, a (e.symm k) * ξ (e.symm k) ω = ∑ i, a i * ξ i ω :=
    fun ω => e.symm.sum_comp (fun i => a i * ξ i ω)
  have h2 : ∑ k, a (e.symm k) ^ 2 = ∑ i, a i ^ 2 := e.symm.sum_comp (fun i => a i ^ 2)
  simp only [h1, h2] at h
  exact h

/-- Independent standard normal shocks indexed by a finite type `ι`:
`Cov(∑ a_i ξ_i, ∑ b_i ξ_i) = ∑ a_i b_i` (reindexing Miao's `pa_cov_shocks`). -/
theorem lognormal_cov_shocks [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {ξ : ι → Ω → ℝ} (hind : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (a b : ι → ℝ) :
    cov[fun ω => ∑ i, a i * ξ i ω, fun ω => ∑ i, b i * ξ i ω; P] = ∑ i, a i * b i := by
  let e := Fintype.equivFin ι
  have hind' : iIndepFun (fun k => ξ (e.symm k)) P := hind.precomp e.symm.injective
  have h := Miao.RecursiveUtility.pa_cov_shocks hind' (fun k => hlaw (e.symm k))
    (fun k => a (e.symm k)) (fun k => b (e.symm k))
  have h1 : ∀ (c : ι → ℝ) ω, ∑ k, c (e.symm k) * ξ (e.symm k) ω = ∑ i, c i * ξ i ω :=
    fun c ω => e.symm.sum_comp (fun i => c i * ξ i ω)
  have h2 : ∑ k, a (e.symm k) * b (e.symm k) = ∑ i, a i * b i :=
    e.symm.sum_comp (fun i => a i * b i)
  simp only [h1, h2] at h
  exact h

/-- The likelihood ratio `g(ε) = exp(wε − w²/2)` of (14.7.14). -/
noncomputable def lognormal_lr (w x : ℝ) : ℝ := Real.exp (w * x - w ^ 2 / 2)

/-- LS, p. 574: multiplying the `N(0, 1)` density by the likelihood ratio `exp(wε − w²/2)` gives
the twisted density `N(w, 1)`. -/
theorem lognormal_twist (w : ℝ) :
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (lognormal_lr w x)) =
      gaussianReal w 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1)
      (by unfold lognormal_lr; fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF, lognormal_lr]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- LS, (14.7.25), p. 574: expectations under the twisted law `N(w, 1)` are expectations of
`g · f` under `N(0, 1)`. -/
theorem lognormal_integral_twist (w : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(gaussianReal w 1) = ∫ x, lognormal_lr w x * f x ∂(gaussianReal 0 1) := by
  rw [← lognormal_twist w, integral_withDensity_eq_integral_toReal_smul
    (by unfold lognormal_lr; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (by unfold lognormal_lr; exact (Real.exp_pos _).le), smul_eq_mul]

/-- LS, fn. 6, p. 556: the Cauchy–Schwarz inequality `cov(X, Y)² ≤ var X · var Y`. -/
theorem lognormal_sq_cov_le [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) : cov[X, Y; P] ^ 2 ≤ Var[X; P] * Var[Y; P] := by
  have key : ∀ t : ℝ, 0 ≤ Var[X; P] * (t * t) + (2 * cov[X, Y; P]) * t + Var[Y; P] := by
    intro t
    have h := variance_add (hX.const_mul t) hY
    rw [variance_const_mul, covariance_const_mul_left] at h
    have := variance_nonneg ((fun ω => t * X ω) + Y) P
    nlinarith [h]
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

/-- LS, fn. 6, p. 556: the branch `cov(X, Y) ≥ −σ(X)σ(Y)` of the Cauchy–Schwarz inequality. -/
theorem lognormal_cov_ge_neg_sd [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) :
    -(Real.sqrt Var[X; P] * Real.sqrt Var[Y; P]) ≤ cov[X, Y; P] := by
  have h := Real.abs_le_sqrt (lognormal_sq_cov_le hX hY)
  rw [Real.sqrt_mul (variance_nonneg X P)] at h
  linarith [neg_abs_le (cov[X, Y; P])]

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Interpretation of the risk-aversion parameter: Pratt's premium

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.1–§14.2, pp. 549–552.

* The CRRA utility `u(C) = C^{1−γ}/(1−γ)` (`pratt_crra`) has `u' = C^{−γ}`, `u'' = −γC^{−γ−1}`
  and relative risk aversion `−Cu''/u' = γ` (`pratt_crra_hasDerivAt`, `pratt_crra_hasDerivAt₂`,
  `pratt_crra_rra`); the form `(1 − γ)C^{1−γ}` printed on p. 560 is a positive multiple of it
  and gives the same discount factor (`pratt_p560_printed_utility`).
* The premium `∆_C(y, C)` of (14.2.1): for CRRA it exists and is unique, given in closed form by
  `pratt_premium` (`eq_14_2_1`, `pratt_premium_unique`).
* The Taylor expansions (14.2.2)–(14.2.4) in exact (mean-value) form: `eq_14_2_2`, `eq_14_2_4`
  (`½u(C+y) + ½u(C−y) = u(C) + ½y²u''(ξ)` for some `ξ ∈ (C−y, C+y)`).
* Pratt's approximation `∆_C(y, C) ≈ ½y²(−u''(C)/u'(C))` (p. 551), made precise as the limit
  `∆_C(y, C)/y² → −u''(C)/(2u'(C))` as `y → 0` for any `C²`-type utility with `u' > 0`
  (`pratt_premium_tendsto`), and for CRRA the form (14.2.5),
  `(∆_C/y)/(y/C) → γ/2` (`eq_14_2_5`).
* Table 14.2.1 (`C = 50,000`): for `γ = 2` the premium is exactly `y²/C`
  (`pratt_premium_gamma_two`), so the `γ = 2` row is `.002, .2, 20, 500`
  (`table_14_2_1_gamma_two`); the `γ = 5` and `γ = 10` entries at `y = 10` and the `γ = 5`
  entry at `y = 100` lie in `(.0049, .0051)`, `(.0099, .0101)`, `(.49, .51)`
  (`table_14_2_1_g5_y10`, `table_14_2_1_g10_y10`, `table_14_2_1_g5_y100`).

Departure (printed error): Table 14.2.1 prints `.02, .05, .1` in the `y = 10` column and `5` for
`(γ, y) = (5, 100)`; each is ten times the solution of (14.2.1).
-/

namespace LS.AssetPricingEmpirics

open Filter Topology

/-- LS, p. 550: the CRRA utility `u(C) = C^{1−γ}/(1−γ)`. -/
noncomputable def pratt_crra (γ C : ℝ) : ℝ := C ^ (1 - γ) / (1 - γ)

/-- LS, p. 550: `u'(C) = C^{−γ}` for the CRRA utility. -/
theorem pratt_crra_hasDerivAt {γ C : ℝ} (hγ : γ ≠ 1) (hC : 0 < C) :
    HasDerivAt (pratt_crra γ) (C ^ (-γ)) C := by
  have h : HasDerivAt (pratt_crra γ) ((1 - γ) * C ^ (1 - γ - 1) / (1 - γ)) C :=
    (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hC.ne')).div_const (1 - γ)
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  convert h using 1
  rw [show 1 - γ - 1 = -γ by ring]
  field_simp

/-- LS, p. 550: `u''(C) = −γC^{−γ−1}` for the CRRA utility. -/
theorem pratt_crra_hasDerivAt₂ {γ C : ℝ} (hC : 0 < C) :
    HasDerivAt (fun x : ℝ => x ^ (-γ)) (-γ * C ^ (-γ - 1)) C :=
  Real.hasDerivAt_rpow_const (Or.inl hC.ne')

/-- LS, p. 550: the CRRA coefficient of relative risk aversion is `−Cu''(C)/u'(C) = γ`. -/
theorem pratt_crra_rra {γ C : ℝ} (hC : 0 < C) :
    -C * (-γ * C ^ (-γ - 1)) / C ^ (-γ) = γ := by
  have hp : 0 < C ^ (-γ) := Real.rpow_pos_of_pos hC _
  rw [Real.rpow_sub_one hC.ne']
  field_simp

/-- LS, p. 560 (printed form `U(C) = (1 − γ)C^{1−γ}`): the printed function is
`(1 − γ)²` times the CRRA utility, with derivative `(1 − γ)²C^{−γ}`, so the discount factor
`βU'(C')/U'(C) = β(C'/C)^{−γ}` is unchanged. -/
theorem pratt_p560_printed_utility {γ C C' β : ℝ} (hγ : γ ≠ 1) (hC : 0 < C) (hC' : 0 < C') :
    (1 - γ) * C ^ (1 - γ) = (1 - γ) ^ 2 * pratt_crra γ C ∧
      HasDerivAt (fun x : ℝ => (1 - γ) * x ^ (1 - γ)) ((1 - γ) ^ 2 * C ^ (-γ)) C ∧
      β * ((1 - γ) ^ 2 * C' ^ (-γ)) / ((1 - γ) ^ 2 * C ^ (-γ)) = β * (C' / C) ^ (-γ) := by
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  refine ⟨?_, ?_, ?_⟩
  · unfold pratt_crra
    field_simp
  · have h := (pratt_crra_hasDerivAt hγ hC).const_mul ((1 - γ) ^ 2)
    have e : (fun x : ℝ => (1 - γ) * x ^ (1 - γ)) = fun x => (1 - γ) ^ 2 * pratt_crra γ x := by
      funext x
      unfold pratt_crra
      field_simp
    rw [e]
    exact h
  · rw [Real.div_rpow hC'.le hC.le]
    have := Real.rpow_pos_of_pos hC (-γ)
    field_simp

/-- LS, (14.2.2), p. 550, exact (mean-value) form: `u(C − ∆) = u(C) − ∆u'(η)` for some `η`
between `C − ∆` and `C`. -/
theorem eq_14_2_2 {u u' : ℝ → ℝ} {I : Set ℝ} {C Δ : ℝ} (hΔ : 0 < Δ)
    (hI : Set.Icc (C - Δ) C ⊆ I) (hu : ∀ x ∈ I, HasDerivAt u (u' x) x) :
    ∃ η ∈ Set.Ioo (C - Δ) C, u (C - Δ) = u C - Δ * u' η := by
  obtain ⟨η, hη, h⟩ := exists_hasDerivAt_eq_slope u u' (by linarith : C - Δ < C)
    (fun x hx => (hu x (hI hx)).continuousAt.continuousWithinAt)
    (fun x hx => hu x (hI (Set.Ioo_subset_Icc_self hx)))
  refine ⟨η, hη, ?_⟩
  have e : Δ * ((u C - u (C - Δ)) / (C - (C - Δ))) = u C - u (C - Δ) := by
    rw [show C - (C - Δ) = Δ by ring]
    field_simp
  rw [h, e]
  ring

/-- LS, (14.2.3)–(14.2.4), pp. 550–551, exact form: for the fair lottery `C ± y`,
`½u(C + y) + ½u(C − y) = u(C) + ½y²u''(ξ)` for some `ξ ∈ (C − y, C + y)`. -/
theorem eq_14_2_4 {u u' u'' : ℝ → ℝ} {I : Set ℝ} {C y : ℝ} (hy : 0 < y)
    (hI : Set.Icc (C - y) (C + y) ⊆ I) (hu : ∀ x ∈ I, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ I, HasDerivAt u' (u'' x) x) :
    ∃ ξ ∈ Set.Ioo (C - y) (C + y), u (C + y) / 2 + u (C - y) / 2 = u C + y ^ 2 / 2 * u'' ξ := by
  have hmem : ∀ t ∈ Set.Icc 0 y, C + t ∈ I ∧ C - t ∈ I := fun t ht =>
    ⟨hI ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
      hI ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  have hf : ∀ t ∈ Set.Icc 0 y,
      HasDerivAt (fun s => u (C + s) + u (C - s)) (u' (C + t) - u' (C - t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => u (C + s)) (u' (C + t)) t :=
      (hu _ (hmem t ht).1).comp_const_add C t
    have h2 : HasDerivAt (fun s => u (C - s)) (-u' (C - t)) t :=
      (hu _ (hmem t ht).2).comp_const_sub C t
    exact (h1.add h2).congr_deriv (by ring)
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨c, hc, hcm⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun s => u (C + s) + u (C - s)) (fun t => u' (C + t) - u' (C - t)) hy
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Set.Ioo_subset_Icc_self ht))
    (fun s => s ^ 2) (fun t => 2 * t) (continuous_pow 2).continuousOn (fun t _ => hg t)
  have hcI : Set.Icc (C - c) (C + c) ⊆ I := fun x hx =>
    hI ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.2]⟩
  obtain ⟨ξ, hξ, hξm⟩ := exists_hasDerivAt_eq_slope u' u'' (by linarith [hc.1] : C - c < C + c)
    (fun x hx => (hu' x (hcI hx)).continuousAt.continuousWithinAt)
    (fun x hx => hu' x (hcI (Set.Ioo_subset_Icc_self hx)))
  refine ⟨ξ, ⟨by linarith [hξ.1, hc.2], by linarith [hξ.2, hc.2]⟩, ?_⟩
  have hc0 : (2 * c) ≠ 0 := by linarith [hc.1]
  have hd : u' (C + c) - u' (C - c) = 2 * c * u'' ξ := by
    have hc' : c ≠ 0 := by linarith [hc.1]
    rw [hξm, show C + c - (C - c) = 2 * c by ring]
    field_simp
  simp only [add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hcm
  rw [hd] at hcm
  have key : (u (C + y) + u (C - y) - 2 * u C - y ^ 2 * u'' ξ) * (2 * c) = 0 := by
    linear_combination -hcm
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · exact absurd h hc0

/-- LS, p. 551: Pratt's local argument made precise. If `u` is twice differentiable on an open
interval-like set `I ∋ C` with `u' > 0` and `u''` continuous at `C`, and `∆(y)` solves (14.2.1)
for small `y ≠ 0`, then `∆(y)/y² → −u''(C)/(2u'(C))`, i.e. `∆_C(y, C) ≈ ½y²(−u''(C)/u'(C))`. -/
theorem pratt_premium_tendsto {u u' u'' : ℝ → ℝ} {I : Set ℝ} {C : ℝ} (hIo : IsOpen I)
    (hIc : Convex ℝ I) (hC : C ∈ I) (hu : ∀ x ∈ I, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ I, HasDerivAt u' (u'' x) x) (hpos : ∀ x ∈ I, 0 < u' x)
    (hcont : ContinuousAt u'' C) {Δ : ℝ → ℝ}
    (hΔ : ∀ᶠ y in 𝓝[≠] 0, C - Δ y ∈ I ∧ u (C - Δ y) = u (C + y) / 2 + u (C - y) / 2) :
    Tendsto (fun y => Δ y / y ^ 2) (𝓝[≠] 0) (𝓝 (-u'' C / (2 * u' C))) := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hIo C hC
  have hmono : StrictMonoOn u I := strictMonoOn_of_deriv_pos hIc
    (fun x hx => (hu x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [hIo.interior_eq] at hx
      rw [(hu x hx).deriv]
      exact hpos x hx)
  have hmemb : ∀ x, C - r < x → x < C + r → x ∈ I := fun x h1 h2 =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hucont : ContinuousAt u C := (hu C hC).continuousAt
  have hf : Tendsto (fun y => u (C + y) / 2 + u (C - y) / 2) (𝓝[≠] 0) (𝓝 (u C)) := by
    have h1 : Tendsto (fun y : ℝ => u (C + y)) (𝓝 0) (𝓝 (u C)) :=
      hucont.tendsto.comp ((continuous_const.add continuous_id).tendsto' 0 C (by simp))
    have h2 : Tendsto (fun y : ℝ => u (C - y)) (𝓝 0) (𝓝 (u C)) :=
      hucont.tendsto.comp ((continuous_const.sub continuous_id).tendsto' 0 C (by simp))
    have := (h1.div_const 2).add (h2.div_const 2)
    rw [add_halves] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- the certainty equivalent `C − ∆(y)` tends to `C`
  have hD : Tendsto (fun y => C - Δ y) (𝓝[≠] 0) (𝓝 C) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      have ha'I : max a (C - r / 2) ∈ I :=
        hmemb _ (lt_max_of_lt_right (by linarith)) (max_lt (by linarith) (by linarith))
      have hua : u (max a (C - r / 2)) < u C :=
        hmono ha'I hC (max_lt ha (by linarith))
      filter_upwards [hΔ, hf.eventually (lt_mem_nhds hua)] with y hy hfy
      have h : u (max a (C - r / 2)) < u (C - Δ y) := by rw [hy.2]; exact hfy
      exact lt_of_le_of_lt (le_max_left _ _) ((hmono.lt_iff_lt ha'I hy.1).1 h)
    · intro b hb
      have hb'I : min b (C + r / 2) ∈ I :=
        hmemb _ (lt_min (by linarith) (by linarith)) (min_lt_of_right_lt (by linarith))
      have hub : u C < u (min b (C + r / 2)) :=
        hmono hC hb'I (lt_min hb (by linarith))
      filter_upwards [hΔ, hf.eventually (gt_mem_nhds hub)] with y hy hfy
      have h : u (C - Δ y) < u (min b (C + r / 2)) := by rw [hy.2]; exact hfy
      exact lt_of_lt_of_le ((hmono.lt_iff_lt hy.1 hb'I).1 h) (min_le_left _ _)
  -- the second-order expansion at each small `y ≠ 0`
  have hex : ∀ y : ℝ, ∃ ξ : ℝ, (y ≠ 0 ∧ |y| < r) →
      (|ξ - C| < |y| ∧ u (C + y) / 2 + u (C - y) / 2 = u C + y ^ 2 / 2 * u'' ξ) := by
    intro y
    by_cases hy : y ≠ 0 ∧ |y| < r
    · have hay : 0 < |y| := abs_pos.2 hy.1
      obtain ⟨ξ, hξ, h⟩ := eq_14_2_4 (u := u) (u' := u') (u'' := u'') (C := C) hay
        (fun x hx => hmemb x (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.2])) hu hu'
      refine ⟨ξ, fun _ => ⟨?_, ?_⟩⟩
      · rw [abs_lt]
        constructor <;> linarith [hξ.1, hξ.2]
      · rcases le_or_gt 0 y with h0 | h0
        · rwa [abs_of_nonneg h0] at h
        · rw [abs_of_neg h0, show C + -y = C - y by ring, show C - -y = C + y by ring,
            neg_sq] at h
          linarith [h]
    · exact ⟨C, fun h => absurd h hy⟩
  choose ξ hξ using hex
  have hnear : ∀ᶠ y in 𝓝[≠] (0 : ℝ), y ≠ 0 ∧ |y| < r := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)] with y hy hyr
    refine ⟨hy, ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hyr
  have hξlim : Tendsto ξ (𝓝[≠] 0) (𝓝 C) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have habs : Tendsto (fun y : ℝ => |y|) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ habs
    filter_upwards [hnear] with y hy
    rw [Real.dist_eq]
    exact (hξ y hy).1.le
  have hu''lim : Tendsto (fun y => u'' (ξ y)) (𝓝[≠] 0) (𝓝 (u'' C)) :=
    hcont.tendsto.comp hξlim
  -- the slope `(u(C) − u(C − ∆))/∆`, extended by `u'(C)` at `∆ = 0`
  set F := Function.update (slope u C) C (u' C) with hFdef
  have hFcont : ContinuousAt F C :=
    continuousAt_update_same.2 (hasDerivAt_iff_tendsto_slope.1 (hu C hC))
  have hFC : F C = u' C := Function.update_self _ _ _
  have hS : Tendsto (fun y => F (C - Δ y)) (𝓝[≠] 0) (𝓝 (u' C)) := by
    have := hFcont.tendsto.comp hD
    rwa [hFC] at this
  have hid : ∀ y, Δ y * F (C - Δ y) = u C - u (C - Δ y) := by
    intro y
    by_cases h : Δ y = 0
    · simp [h]
    · have hne : C - Δ y ≠ C := by intro h'; apply h; linarith
      rw [hFdef, Function.update_of_ne hne, slope_def_field]
      field_simp
      ring
  have hu'C : 0 < u' C := hpos C hC
  have hFpos : ∀ᶠ y in 𝓝[≠] (0 : ℝ), 0 < F (C - Δ y) := hS.eventually (lt_mem_nhds hu'C)
  have hlim : Tendsto (fun y => -u'' (ξ y) / (2 * F (C - Δ y))) (𝓝[≠] 0)
      (𝓝 (-u'' C / (2 * u' C))) :=
    hu''lim.neg.div (hS.const_mul 2) (by positivity)
  refine hlim.congr' ?_
  filter_upwards [hnear, hFpos, hΔ] with y hy hFp hΔy
  have h1 := hid y
  rw [hΔy.2, (hξ y hy).2] at h1
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.1
  rw [div_eq_div_iff (by positivity) hy2]
  linear_combination -2 * h1

/-- LS, (14.2.1), p. 550: the CRRA premium in closed form,
`∆_C(y, C) = C − (½(C+y)^{1−γ} + ½(C−y)^{1−γ})^{1/(1−γ)}`. -/
noncomputable def pratt_premium (γ C y : ℝ) : ℝ :=
  C - ((C + y) ^ (1 - γ) / 2 + (C - y) ^ (1 - γ) / 2) ^ (1 - γ)⁻¹

/-- LS, (14.2.1), p. 550: for CRRA utility and `|y| < C`, `pratt_premium` solves
`u(C − ∆_C) = ½u(C + y) + ½u(C − y)` with `C − ∆_C > 0`. -/
theorem eq_14_2_1 {γ C y : ℝ} (hγ : γ ≠ 1) (hy : |y| < C) :
    0 < C - pratt_premium γ C y ∧
      pratt_crra γ (C - pratt_premium γ C y) =
        pratt_crra γ (C + y) / 2 + pratt_crra γ (C - y) / 2 := by
  have h1 : 0 < C + y := by linarith [neg_abs_le y]
  have h2 : 0 < C - y := by linarith [le_abs_self y]
  have hA : 0 < (C + y) ^ (1 - γ) / 2 + (C - y) ^ (1 - γ) / 2 := by
    have := Real.rpow_pos_of_pos h1 (1 - γ)
    have := Real.rpow_pos_of_pos h2 (1 - γ)
    positivity
  have hg : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  unfold pratt_premium
  rw [sub_sub_cancel]
  refine ⟨Real.rpow_pos_of_pos hA _, ?_⟩
  unfold pratt_crra
  rw [Real.rpow_inv_rpow hA.le hg]
  ring

/-- CRRA utility is strictly increasing on `(0, ∞)`. -/
theorem pratt_crra_strictMonoOn {γ : ℝ} (hγ : γ ≠ 1) : StrictMonoOn (pratt_crra γ) (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (pratt_crra_hasDerivAt hγ hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ioi] at hx
      rw [(pratt_crra_hasDerivAt hγ hx).deriv]
      exact Real.rpow_pos_of_pos hx _)

/-- LS, (14.2.1), p. 550: the CRRA premium is unique: any `∆` with `C − ∆ > 0` solving (14.2.1)
equals `pratt_premium`. -/
theorem pratt_premium_unique {γ C y Δ : ℝ} (hγ : γ ≠ 1) (hy : |y| < C) (hΔ : 0 < C - Δ)
    (h : pratt_crra γ (C - Δ) = pratt_crra γ (C + y) / 2 + pratt_crra γ (C - y) / 2) :
    Δ = pratt_premium γ C y := by
  have hs := eq_14_2_1 hγ hy
  have := (pratt_crra_strictMonoOn hγ).injOn hΔ hs.1 (h.trans hs.2.symm)
  linarith

/-- LS, (14.2.5), p. 551: for CRRA utility the premium satisfies
`∆_C/y ≈ ½γ(y/C)`, precisely `(∆_C(y, C)/y)/(y/C) → γ/2` as `y → 0`. -/
theorem eq_14_2_5 {γ C : ℝ} (hγ : γ ≠ 1) (hC : 0 < C) :
    Tendsto (fun y => (pratt_premium γ C y / y) / (y / C)) (𝓝[≠] 0) (𝓝 (γ / 2)) := by
  have hcont : ContinuousAt (fun x : ℝ => -γ * x ^ (-γ - 1)) C :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hC.ne'))
  have hΔ : ∀ᶠ y in 𝓝[≠] (0 : ℝ), C - pratt_premium γ C y ∈ Set.Ioi 0 ∧
      pratt_crra γ (C - pratt_premium γ C y) =
        pratt_crra γ (C + y) / 2 + pratt_crra γ (C - y) / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hC)] with y hy
    have hy' : |y| < C := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    exact eq_14_2_1 hγ hy'
  have h := pratt_premium_tendsto isOpen_Ioi (convex_Ioi 0) hC
    (fun x hx => pratt_crra_hasDerivAt hγ hx) (fun x hx => pratt_crra_hasDerivAt₂ hx)
    (fun x hx => Real.rpow_pos_of_pos hx _) hcont hΔ
  have hval : C * (-(-γ * C ^ (-γ - 1)) / (2 * C ^ (-γ))) = γ / 2 := by
    have hp : 0 < C ^ (-γ) := Real.rpow_pos_of_pos hC _
    rw [Real.rpow_sub_one hC.ne']
    field_simp
  rw [← hval]
  refine (h.const_mul C).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y ≠ 0 := hy
  field_simp

/-- LS, Table 14.2.1, p. 552 (`γ = 2`): the CRRA premium is exactly `∆_C(y, C) = y²/C`. -/
theorem pratt_premium_gamma_two {C y : ℝ} (hy : |y| < C) : pratt_premium 2 C y = y ^ 2 / C := by
  have hC : 0 < C := lt_of_le_of_lt (abs_nonneg y) hy
  have h1 : 0 < C + y := by linarith [neg_abs_le y]
  have h2 : 0 < C - y := by linarith [le_abs_self y]
  have hyC : y ^ 2 < C ^ 2 := by
    exact sq_lt_sq' (by linarith [neg_abs_le y, le_abs_self y])
      (lt_of_le_of_lt (le_abs_self y) hy)
  have hpos : 0 < C - y ^ 2 / C := by
    rw [sub_pos, div_lt_iff₀ hC]
    nlinarith
  refine (pratt_premium_unique (by norm_num) hy hpos ?_).symm
  unfold pratt_crra
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one]
  have hne : C ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- LS, Table 14.2.1, p. 552, row `γ = 2` (`C = 50,000`): the premia for `y = 10, 100, 1000,
5000` are `.002, .2, 20, 500`; the printed `.02` for `y = 10` is wrong. -/
theorem table_14_2_1_gamma_two :
    pratt_premium 2 50000 10 = 0.002 ∧ pratt_premium 2 50000 100 = 0.2 ∧
      pratt_premium 2 50000 1000 = 20 ∧ pratt_premium 2 50000 5000 = 500 ∧
      pratt_premium 2 50000 10 ≠ 0.02 := by
  have e : ∀ y : ℝ, 0 ≤ y → y < 50000 → pratt_premium 2 50000 y = y ^ 2 / 50000 := fun y h0 h1 =>
    pratt_premium_gamma_two (by rw [abs_of_nonneg h0]; exact h1)
  rw [e 10 (by norm_num) (by norm_num), e 100 (by norm_num) (by norm_num),
    e 1000 (by norm_num) (by norm_num), e 5000 (by norm_num) (by norm_num)]
  norm_num

/-- For `γ = n + 1`, `n ≥ 1`, the CRRA utility is `u(x) = −x^{−n}/n` on `x > 0`. -/
theorem pratt_crra_nat {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    pratt_crra ((n : ℝ) + 1) x = -(x ^ n)⁻¹ / n := by
  unfold pratt_crra
  rw [show (1 : ℝ) - (n + 1) = -(n : ℝ) by ring, Real.rpow_neg hx.le, Real.rpow_natCast]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp

/-- The integer-`γ` premium equation: for `γ = n + 1`, (14.2.1) at `C − ∆ > 0`, `|y| < C` is
`(C − ∆)^{−n} = ½(C+y)^{−n} + ½(C−y)^{−n}`. -/
theorem pratt_premium_nat_eq {n : ℕ} (hn : n ≠ 0) {C y : ℝ} (hy : |y| < C) :
    ((C - pratt_premium ((n : ℝ) + 1) C y) ^ n)⁻¹ =
      ((C + y) ^ n)⁻¹ / 2 + ((C - y) ^ n)⁻¹ / 2 := by
  have h1 : 0 < C + y := by linarith [neg_abs_le y]
  have h2 : 0 < C - y := by linarith [le_abs_self y]
  have hγ : (n : ℝ) + 1 ≠ 1 := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    intro h; apply this; linarith
  obtain ⟨hpos, h⟩ := eq_14_2_1 hγ hy
  rw [pratt_crra_nat hn hpos, pratt_crra_nat hn h1, pratt_crra_nat hn h2] at h
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp at h ⊢
  linarith

/-- Bracketing the integer-`γ` premium: if the premium equation's right side `H` lies strictly
between `(C − lo)^{−n}` and `(C − hi)^{−n}` then `lo < ∆ < hi`. -/
theorem pratt_premium_bracket {n : ℕ} (hn : n ≠ 0) {C y lo hi : ℝ} (hy : |y| < C)
    (hlo : 0 < C - lo)
    (h1 : ((C + y) ^ n)⁻¹ / 2 + ((C - y) ^ n)⁻¹ / 2 < ((C - hi) ^ n)⁻¹)
    (h2 : ((C - lo) ^ n)⁻¹ < ((C + y) ^ n)⁻¹ / 2 + ((C - y) ^ n)⁻¹ / 2) :
    lo < pratt_premium ((n : ℝ) + 1) C y ∧ pratt_premium ((n : ℝ) + 1) C y < hi := by
  have hγ : (n : ℝ) + 1 ≠ 1 := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    intro h; apply this; linarith
  have hM := (eq_14_2_1 hγ hy).1
  have he := pratt_premium_nat_eq hn hy
  constructor
  · by_contra hc
    replace hc := not_lt.1 hc
    have hle : (C - lo) ^ n ≤ (C - pratt_premium ((n : ℝ) + 1) C y) ^ n :=
      pow_le_pow_left₀ hlo.le (by linarith) n
    have := inv_anti₀ (pow_pos hlo n) hle
    linarith
  · by_contra hc
    replace hc := not_lt.1 hc
    have hle : (C - pratt_premium ((n : ℝ) + 1) C y) ^ n ≤ (C - hi) ^ n :=
      pow_le_pow_left₀ hM.le (by linarith) n
    have := inv_anti₀ (pow_pos hM n) hle
    linarith

/-- LS, Table 14.2.1, p. 552, entry `(γ, y) = (5, 10)`: the premium lies in `(.0049, .0051)`
(it is `≈ .005`), so the printed `.05` is ten times too large. -/
theorem table_14_2_1_g5_y10 :
    0.0049 < pratt_premium 5 50000 10 ∧ pratt_premium 5 50000 10 < 0.0051 ∧
      pratt_premium 5 50000 10 ≠ 0.05 := by
  have h := pratt_premium_bracket (n := 4) (C := 50000) (y := 10) (lo := 0.0049) (hi := 0.0051)
    (by norm_num) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num] at h
  exact ⟨h.1, h.2, ne_of_lt (h.2.trans (by norm_num))⟩

/-- LS, Table 14.2.1, p. 552, entry `(γ, y) = (10, 10)`: the premium lies in `(.0099, .0101)`
(it is `≈ .01`), so the printed `.1` is ten times too large. -/
theorem table_14_2_1_g10_y10 :
    0.0099 < pratt_premium 10 50000 10 ∧ pratt_premium 10 50000 10 < 0.0101 ∧
      pratt_premium 10 50000 10 ≠ 0.1 := by
  have h := pratt_premium_bracket (n := 9) (C := 50000) (y := 10) (lo := 0.0099) (hi := 0.0101)
    (by norm_num) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show ((9 : ℕ) : ℝ) + 1 = 10 by norm_num] at h
  exact ⟨h.1, h.2, ne_of_lt (h.2.trans (by norm_num))⟩

/-- LS, Table 14.2.1, p. 552, entry `(γ, y) = (5, 100)`: the premium lies in `(.49, .51)`
(it is `≈ .5`), so the printed `5` is ten times too large. -/
theorem table_14_2_1_g5_y100 :
    0.49 < pratt_premium 5 50000 100 ∧ pratt_premium 5 50000 100 < 0.51 ∧
      pratt_premium 5 50000 100 ≠ 5 := by
  have h := pratt_premium_bracket (n := 4) (C := 50000) (y := 100) (lo := 0.49) (hi := 0.51)
    (by norm_num) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num] at h
  exact ⟨h.1, h.2, ne_of_lt (h.2.trans (by norm_num))⟩

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The equity premium puzzle

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.3, pp. 552–555.

The Hansen–Singleton lognormal setting: under the time-`t` conditional probability `P`, the
shocks `X 0 = ε_i` (return on asset `i`) and `X 1 = ε_c` (consumption growth) are jointly
Gaussian with mean zero and covariance matrix `V` (Miao's `pa_JointGaussian`, with the concrete
instance `Miao.RecursiveUtility.pa_jointGaussian_rank_one`); `σ_i² = V 0 0`, `σ_c² = V 1 1`,
`cov(ε_i, ε_c) = V 0 1 = V 1 0`. Consumption growth is `C'/C = c̄ exp(ε_c − σ_c²/2)` (14.3.2)
and the return `1 + r = (1 + r̄) exp(ε_i − σ_i²/2)` (14.3.3).

* p. 553: the means of `C'/C` and `1 + r` are `c̄` and `1 + r̄` (`equity_mean_growth`).
* (14.3.4): `βE[(1 + r)(C'/C)^{−γ}] = β(1 + r̄)c̄^{−γ}exp((1+γ)γσ_c²/2 − γ cov(ε_i, ε_c))`
  (`eq_14_3_4`).
* (14.3.5): the Euler equation in logs (`eq_14_3_5`); its readings on p. 554: risk neutrality
  gives `1 + r̄ = β⁻¹` (`equity_risk_neutral`), and with `cov(ε_b, ε_c) = 0`, `σ_c² > 0` the
  safe rate is eventually decreasing in `γ` (fn. 3: `equity_fn3_eventually_decreasing`).
* (14.3.6)–(14.3.7): the premium `log(1 + r̄_s) − log(1 + r̄_b) = γ[cov(ε_s, ε_c) −
  cov(ε_b, ε_c)]` (`eq_14_3_6`, `eq_14_3_7`), and with Table 14.3.1's `cov = 0.00219` a premium
  of `0.06` needs `γ ∈ (27, 28)` (`equity_gamma_27`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Miao.RecursiveUtility

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The quadratic form of `V` on `(a₀, a₁)`. -/
theorem equity_quad_two {V : Fin 2 → Fin 2 → ℝ} (hV : V 1 0 = V 0 1) (a : Fin 2 → ℝ) :
    pa_quad V a = a 0 ^ 2 * V 0 0 + 2 * a 0 * a 1 * V 0 1 + a 1 ^ 2 * V 1 1 := by
  simp only [pa_quad, Fin.sum_univ_two, hV]
  ring

/-- LS, p. 553: `E exp(c + a₀ε_i + a₁ε_c) = exp(c + ½(a₀²σ_i² + 2a₀a₁cov + a₁²σ_c²))`. -/
theorem equity_integral_exp {X : Fin 2 → Ω → ℝ} {V : Fin 2 → Fin 2 → ℝ}
    (hG : pa_JointGaussian P X 0 V) (hpsd : ∀ a, 0 ≤ pa_quad V a) (hV : V 1 0 = V 0 1)
    (c a0 a1 : ℝ) :
    ∫ ω, Real.exp (c + a0 * X 0 ω + a1 * X 1 ω) ∂P =
      Real.exp (c + (a0 ^ 2 * V 0 0 + 2 * a0 * a1 * V 0 1 + a1 ^ 2 * V 1 1) / 2) := by
  have h := pa_integral_exp_lin hG hpsd c ![a0, a1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [equity_quad_two hV] at h
  simp only [pa_lin, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h]
  congr 1
  funext ω
  ring_nf

/-- LS, p. 553: under (14.3.2)–(14.3.3) the means of consumption growth and of the return are
`c̄` and `1 + r̄`: `E exp(ε − σ²/2) = 1` for each of the two shocks. -/
theorem equity_mean_growth {X : Fin 2 → Ω → ℝ} {V : Fin 2 → Fin 2 → ℝ}
    (hG : pa_JointGaussian P X 0 V) (hpsd : ∀ a, 0 ≤ pa_quad V a) (hV : V 1 0 = V 0 1)
    (cbar R : ℝ) :
    ∫ ω, cbar * Real.exp (X 1 ω - V 1 1 / 2) ∂P = cbar ∧
      ∫ ω, R * Real.exp (X 0 ω - V 0 0 / 2) ∂P = R := by
  have h1 := equity_integral_exp hG hpsd hV (-(V 1 1) / 2) 0 1
  have h0 := equity_integral_exp hG hpsd hV (-(V 0 0) / 2) 1 0
  constructor
  · rw [integral_const_mul]
    have e : (fun ω => Real.exp (X 1 ω - V 1 1 / 2)) =
        fun ω => Real.exp (-(V 1 1) / 2 + 0 * X 0 ω + 1 * X 1 ω) := by
      funext ω; congr 1; ring
    rw [e, h1]
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, mul_zero,
      one_pow, one_mul, zero_add]
    rw [show -V 1 1 / 2 + V 1 1 / 2 = (0 : ℝ) by ring, Real.exp_zero, mul_one]
  · rw [integral_const_mul]
    have e : (fun ω => Real.exp (X 0 ω - V 0 0 / 2)) =
        fun ω => Real.exp (-(V 0 0) / 2 + 1 * X 0 ω + 0 * X 1 ω) := by
      funext ω; congr 1; ring
    rw [e, h0]
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, mul_zero,
      one_pow, one_mul, add_zero]
    rw [show -V 0 0 / 2 + V 0 0 / 2 = (0 : ℝ) by ring, Real.exp_zero, mul_one]

/-- LS, (14.3.4), p. 553: with `C'/C = c̄ exp(ε_c − σ_c²/2)` and
`1 + r = (1 + r̄) exp(ε_i − σ_i²/2)`,
`βE[(1 + r)(C'/C)^{−γ}] = β(1 + r̄)c̄^{−γ} exp((1 + γ)γσ_c²/2 − γ cov(ε_i, ε_c))`. -/
theorem eq_14_3_4 {X : Fin 2 → Ω → ℝ} {V : Fin 2 → Fin 2 → ℝ}
    (hG : pa_JointGaussian P X 0 V) (hpsd : ∀ a, 0 ≤ pa_quad V a) (hV : V 1 0 = V 0 1)
    (β Rbar cbar γ : ℝ) (hc : 0 < cbar) :
    β * ∫ ω, Rbar * Real.exp (X 0 ω - V 0 0 / 2) *
        (cbar * Real.exp (X 1 ω - V 1 1 / 2)) ^ (-γ) ∂P =
      β * Rbar * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * V 1 1 / 2 - γ * V 0 1) := by
  have h := equity_integral_exp hG hpsd hV (-(V 0 0) / 2 + γ * V 1 1 / 2) 1 (-γ)
  have e : ∀ ω, Rbar * Real.exp (X 0 ω - V 0 0 / 2) *
      (cbar * Real.exp (X 1 ω - V 1 1 / 2)) ^ (-γ) =
      Rbar * cbar ^ (-γ) *
        Real.exp (-(V 0 0) / 2 + γ * V 1 1 / 2 + 1 * X 0 ω + -γ * X 1 ω) := by
    intro ω
    rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul]
    have : Real.exp (X 0 ω - V 0 0 / 2) * Real.exp ((X 1 ω - V 1 1 / 2) * -γ) =
        Real.exp (-(V 0 0) / 2 + γ * V 1 1 / 2 + 1 * X 0 ω + -γ * X 1 ω) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← this]
    ring
  simp only [e]
  rw [integral_const_mul, h]
  have : -(V 0 0) / 2 + γ * V 1 1 / 2 +
      (1 ^ 2 * V 0 0 + 2 * 1 * -γ * V 0 1 + (-γ) ^ 2 * V 1 1) / 2 =
      (1 + γ) * γ * V 1 1 / 2 - γ * V 0 1 := by ring
  rw [this]
  ring

/-- LS, (14.3.5), p. 554: if the Euler equation `1 = β(1 + r̄)c̄^{−γ}exp((1+γ)γσ_c²/2 −
γ cov)` holds (with `β, 1 + r̄, c̄ > 0`), then
`log(1 + r̄) = −log β + γ log c̄ − (1 + γ)γσ_c²/2 + γ cov`. -/
theorem eq_14_3_5 {β R cbar γ σc2 cv : ℝ} (hβ : 0 < β) (hR : 0 < R) (hc : 0 < cbar)
    (h : 1 = β * R * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * σc2 / 2 - γ * cv)) :
    Real.log R = -Real.log β + γ * Real.log cbar - (1 + γ) * γ * σc2 / 2 + γ * cv := by
  have hl := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hc _).ne',
    Real.log_mul hβ.ne' hR.ne', Real.log_rpow hc, Real.log_exp] at hl
  linarith

/-- LS, p. 554: with risk-neutral agents (`γ = 0`) the interest rate is `β⁻¹`, whatever the
uncertainty. -/
theorem equity_risk_neutral {β R cbar σc2 cv : ℝ} (hβ : 0 < β) (hR : 0 < R) (hc : 0 < cbar)
    (h : 1 = β * R * cbar ^ (-(0 : ℝ)) * Real.exp ((1 + 0) * 0 * σc2 / 2 - 0 * cv)) :
    R = β⁻¹ := by
  have := eq_14_3_5 hβ hR hc h
  simp only [zero_mul, add_zero, mul_zero] at this
  rw [← Real.exp_log hR, this, zero_div, sub_zero, Real.exp_neg, Real.exp_log hβ]

/-- LS, fn. 3, p. 554: with `cov(ε_b, ε_c) = 0` and `σ_c² > 0`, the safe rate
`log(1 + r̄_b) = −log β + γ log c̄ − (1 + γ)γσ_c²/2` is strictly decreasing in `γ` for
`γ ≥ log c̄/σ_c²` ("eventually a decreasing function of `γ`"). -/
theorem equity_fn3_eventually_decreasing {β cbar σc2 : ℝ} (hσ : 0 < σc2) :
    StrictAntiOn (fun γ => -Real.log β + γ * Real.log cbar - (1 + γ) * γ * σc2 / 2)
      (Set.Ici (Real.log cbar / σc2)) := by
  intro γ1 h1 γ2 h2 hlt
  simp only [Set.mem_Ici] at h1 h2
  rw [div_le_iff₀ hσ] at h1 h2
  have hd : 0 < γ2 - γ1 := sub_pos.2 hlt
  nlinarith [mul_pos hd hσ]

/-- LS, (14.3.6), p. 554: the premium of stocks over bonds,
`log(1 + r̄_s) − log(1 + r̄_b) = γ[cov(ε_s, ε_c) − cov(ε_b, ε_c)]`, from (14.3.5) for both. -/
theorem eq_14_3_6 {β Rs Rb cbar γ σc2 cs cb : ℝ} (hβ : 0 < β) (hs : 0 < Rs) (hb : 0 < Rb)
    (hc : 0 < cbar)
    (h_s : 1 = β * Rs * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * σc2 / 2 - γ * cs))
    (h_b : 1 = β * Rb * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * σc2 / 2 - γ * cb)) :
    Real.log Rs - Real.log Rb = γ * (cs - cb) := by
  rw [eq_14_3_5 hβ hs hc h_s, eq_14_3_5 hβ hb hc h_b]
  ring

/-- LS, (14.3.7), p. 554: with `cov(ε_b, ε_c) = 0`, the premium is `γ cov(ε_s, ε_c)`. -/
theorem eq_14_3_7 {β Rs Rb cbar γ σc2 cs : ℝ} (hβ : 0 < β) (hs : 0 < Rs) (hb : 0 < Rb)
    (hc : 0 < cbar)
    (h_s : 1 = β * Rs * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * σc2 / 2 - γ * cs))
    (h_b : 1 = β * Rb * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * σc2 / 2 - γ * 0)) :
    Real.log Rs - Real.log Rb = γ * cs := by
  rw [eq_14_3_6 hβ hs hb hc h_s h_b, sub_zero]

/-- LS, p. 554: with Table 14.3.1's covariance `0.00219`, an equity premium of `0.06` in
(14.3.7) requires `γ = 0.06/0.00219 ∈ (27, 28)` ("a `γ` of 27"). -/
theorem equity_gamma_27 {γ : ℝ} (h : γ * 0.00219 = 0.06) : 27 < γ ∧ γ < 28 := by
  constructor <;> nlinarith

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Market price of risk

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.4, pp. 555–556.

The time-`t` conditional distribution is a probability measure `P`; `m` is the stochastic
discount factor and `p` a square-integrable payoff; `σ(·) = (Var ·)^{1/2}`.

* (14.4.1) and the covariance form `q = E m E p + cov(m, p)` (`eq_14_4_1`).
* (14.4.2): `q/E m ≥ E p − (σ(m)/E m) σ(p)` by the Cauchy–Schwarz branch of fn. 6
  (`eq_14_4_2`).
* (14.4.3): for a return (`q = 1`), `E R ≤ R_f + (σ(m)/E m) σ(R)` with `R_f = 1/E m`
  (`eq_14_4_3`); equivalently the Sharpe ratio is at most the market price of risk (fn. 7,
  `mpr_sharpe_le`).
* fn. 7: the bound is attained by returns perfectly negatively correlated with `m`
  (`R = a − bm`, `b > 0`): `mpr_bound_attained`.

The same bound in Miao's finite-state setting is `Miao.CompleteMarkets.bp_hansen_jagannathan`;
here it is proved for an arbitrary probability space.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- LS, (14.4.1), p. 555: by the definition of a covariance, the Euler equation
`q = E(mp)` reads `q = E m E p + cov(m, p)`. -/
theorem eq_14_4_1 {m p : Ω → ℝ} (hm : MemLp m 2 P) (hp : MemLp p 2 P) :
    ∫ ω, m ω * p ω ∂P = (∫ ω, m ω ∂P) * (∫ ω, p ω ∂P) + cov[m, p; P] := by
  rw [covariance_eq_sub hm hp]
  simp only [Pi.mul_apply]
  ring

/-- LS, (14.4.2), p. 556: if `q = E(mp)` and `E m > 0` then
`q/E m ≥ E p − (σ(m)/E m) σ(p)`. -/
theorem eq_14_4_2 {m p : Ω → ℝ} (hm : MemLp m 2 P) (hp : MemLp p 2 P)
    (hEm : 0 < ∫ ω, m ω ∂P) :
    (∫ ω, p ω ∂P) - Real.sqrt Var[m; P] / (∫ ω, m ω ∂P) * Real.sqrt Var[p; P] ≤
      (∫ ω, m ω * p ω ∂P) / ∫ ω, m ω ∂P := by
  rw [eq_14_4_1 hm hp, div_mul_eq_mul_div, le_div_iff₀ hEm]
  have hc := lognormal_cov_ge_neg_sd hm hp
  have e : ((∫ ω, p ω ∂P) - Real.sqrt Var[m; P] * Real.sqrt Var[p; P] / ∫ ω, m ω ∂P) *
      ∫ ω, m ω ∂P =
      (∫ ω, p ω ∂P) * ∫ ω, m ω ∂P - Real.sqrt Var[m; P] * Real.sqrt Var[p; P] := by
    field_simp
  rw [e]
  linarith

/-- LS, (14.4.3), p. 556: for a return `R` (`E(mR) = 1`) and `E m > 0`,
`E R ≤ R_f + (σ(m)/E m) σ(R)` where `R_f = 1/E m` is the risk-free rate. -/
theorem eq_14_4_3 {m R : Ω → ℝ} (hm : MemLp m 2 P) (hR : MemLp R 2 P)
    (hEm : 0 < ∫ ω, m ω ∂P) (hE : ∫ ω, m ω * R ω ∂P = 1) :
    ∫ ω, R ω ∂P ≤ 1 / (∫ ω, m ω ∂P) + Real.sqrt Var[m; P] / (∫ ω, m ω ∂P) * Real.sqrt Var[R; P] :=
  by
  have h := eq_14_4_2 hm hR hEm
  rw [hE] at h
  linarith

/-- LS, fn. 7, p. 556: the Sharpe ratio `(E R − R_f)/σ(R)` is at most the market price of
risk `σ(m)/E m`. -/
theorem mpr_sharpe_le {m R : Ω → ℝ} (hm : MemLp m 2 P) (hR : MemLp R 2 P)
    (hEm : 0 < ∫ ω, m ω ∂P) (hE : ∫ ω, m ω * R ω ∂P = 1) (hσ : 0 < Real.sqrt Var[R; P]) :
    ((∫ ω, R ω ∂P) - 1 / ∫ ω, m ω ∂P) / Real.sqrt Var[R; P] ≤
      Real.sqrt Var[m; P] / ∫ ω, m ω ∂P := by
  rw [div_le_iff₀ hσ]
  have := eq_14_4_3 hm hR hEm hE
  linarith

/-- LS, fn. 7, p. 556: a return perfectly negatively correlated with the discount factor,
`R = a − bm` with `b > 0`, attains (14.4.3) with equality: it is on the efficient
mean–standard deviation frontier. -/
theorem mpr_bound_attained {m : Ω → ℝ} (hm : MemLp m 2 P) (hEm : 0 < ∫ ω, m ω ∂P) {a b : ℝ}
    (hb : 0 < b) (hE : ∫ ω, m ω * (a - b * m ω) ∂P = 1) :
    ∫ ω, (a - b * m ω) ∂P = 1 / (∫ ω, m ω ∂P) +
      Real.sqrt Var[m; P] / (∫ ω, m ω ∂P) * Real.sqrt Var[fun ω => a - b * m ω; P] := by
  have hR : MemLp (fun ω => a - b * m ω) 2 P := (memLp_const a).sub (hm.const_mul b)
  have h1 := eq_14_4_1 hm hR
  rw [hE] at h1
  have hcov : cov[m, fun ω => a - b * m ω; P] = -(b * Var[m; P]) := by
    rw [covariance_const_sub_right ((hm.const_mul b).integrable one_le_two),
      covariance_const_mul_right, covariance_self hm.aemeasurable]
  have hvar : Var[fun ω => a - b * m ω; P] = b ^ 2 * Var[m; P] := by
    rw [variance_const_sub (hm.const_mul b).aestronglyMeasurable, variance_const_mul]
  rw [hvar, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  rw [hcov] at h1
  have hs : Real.sqrt Var[m; P] * Real.sqrt Var[m; P] = Var[m; P] :=
    Real.mul_self_sqrt (variance_nonneg m P)
  field_simp
  nlinarith [hs]

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hansen–Jagannathan bounds

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.5, pp. 557–562.

There are finitely many primitive securities `j ∈ ι` with square-integrable payoffs `x j` and
prices `q j`. A portfolio `c` has payoff `c · x` (`hj_payoff`); `P` is the set of such payoffs.

* §14.5.1, the law of one price: a price functional with `φ(c · x) = c · q` exists iff two
  portfolios with the same payoff cost the same (`hj_loop_iff`); it is then linear on the payoff
  space, (14.5.1) (`eq_14_5_1`); for returns `φ(c · x) = c · 1` (`hj_returns_price`).
* §14.5.2, stochastic discount factors `y` with `q = E(yx)` (14.5.3) (`hj_IsSDF`): the candidate
  `y* = x′(Exx′)^{−1}q` of fn. 10 is one (`hj_ystar_isSDF`) and prices every portfolio as in
  (14.5.2) (`eq_14_5_2`); `y* + e` with `e ⊥ x` is one, the difference of two is orthogonal to `x`
  (`hj_sdf_add_orth`, `hj_sdf_sub_orth`); `y*` is the only one in the payoff space
  (`hj_sdf_unique_in_payoffs`); `φ(p) = E y E p + cov(y, p)` and `φ(1) = E y` (p. 559:
  `hj_price_cov`, `hj_price_one`).
* §14.5.3, the bound: the population regression (14.5.5) with
  `b = cov(x, x)^{−1}[q − E(y)E(x)]` (14.5.6) has residual `e` with mean zero and orthogonal to
  `x` (`eq_14_5_5`, `eq_14_5_6`); the variance decomposition and the bound (14.5.7) and (14.5.9)
  (`hj_variance_decomposition`, `eq_14_5_7`, `eq_14_5_9`); the bound is a parabola in `E y`
  (`hj_bound_parabola`); for returns (14.5.8) (`eq_14_5_8`); with a risk-free return `z`,
  `E y = 1/z` (fn. 13, `hj_fn13`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- LS, p. 558: the payoff `c · x = ∑ c_j x_j` of the portfolio `c`. -/
def hj_payoff (x : ι → Ω → ℝ) (c : ι → ℝ) : Ω → ℝ := fun ω => ∑ j, c j * x j ω

omit [MeasurableSpace Ω] in
/-- LS, (14.5.1), p. 558: the law of one price. A price functional on payoffs with
`φ(c · x) = c · q` exists iff portfolios with the same payoff have the same cost. -/
theorem hj_loop_iff (x : ι → Ω → ℝ) (q : ι → ℝ) :
    (∃ φ : (Ω → ℝ) → ℝ, ∀ c, φ (hj_payoff x c) = c ⬝ᵥ q) ↔
      ∀ c c', hj_payoff x c = hj_payoff x c' → c ⬝ᵥ q = c' ⬝ᵥ q := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩ c c' h
    rw [← hφ c, ← hφ c', h]
  · intro h
    refine ⟨fun p => if hp : ∃ c, hj_payoff x c = p then hp.choose ⬝ᵥ q else 0, fun c => ?_⟩
    have hp : ∃ c', hj_payoff x c' = hj_payoff x c := ⟨c, rfl⟩
    simp only [hp, dite_true]
    exact h _ _ hp.choose_spec

omit [MeasurableSpace Ω] in
/-- LS, (14.5.1), p. 558: a price functional obeying the law of one price is linear on the
payoff space `P`. -/
theorem eq_14_5_1 {x : ι → Ω → ℝ} {q : ι → ℝ} {φ : (Ω → ℝ) → ℝ}
    (hφ : ∀ c, φ (hj_payoff x c) = c ⬝ᵥ q) (c₁ c₂ : ι → ℝ) (a b : ℝ) :
    φ (fun ω => a * hj_payoff x c₁ ω + b * hj_payoff x c₂ ω) =
      a * φ (hj_payoff x c₁) + b * φ (hj_payoff x c₂) := by
  have e : (fun ω => a * hj_payoff x c₁ ω + b * hj_payoff x c₂ ω) =
      hj_payoff x (a • c₁ + b • c₂) := by
    funext ω
    simp only [hj_payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hφ, hφ, hφ, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

omit [MeasurableSpace Ω] in
/-- LS, p. 558: if the `x`'s are returns (`q = 1`), `φ(c · x) = c · 1`. -/
theorem hj_returns_price {x : ι → Ω → ℝ} {φ : (Ω → ℝ) → ℝ}
    (hφ : ∀ c, φ (hj_payoff x c) = c ⬝ᵥ fun _ => 1) (c : ι → ℝ) :
    φ (hj_payoff x c) = ∑ j, c j := by
  rw [hφ]
  simp [dotProduct]

/-- LS, (14.5.3), p. 559: `y` is a stochastic discount factor for the payoffs `x` and prices
`q` if `E(y x_j) = q_j` for every `j`. -/
def hj_IsSDF (P : Measure Ω) (x : ι → Ω → ℝ) (q : ι → ℝ) (y : Ω → ℝ) : Prop :=
  ∀ j, ∫ ω, y ω * x j ω ∂P = q j

/-- The second-moment matrix `E xx′`. -/
noncomputable def hj_gram (P : Measure Ω) (x : ι → Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ ω, x i ω * x j ω ∂P

/-- LS, fn. 10, p. 560: the candidate discount factor `y* = x′(Exx′)^{−1}q`. -/
noncomputable def hj_ystar [DecidableEq ι] (P : Measure Ω) (x : ι → Ω → ℝ) (q : ι → ℝ) :
    Ω → ℝ :=
  hj_payoff x ((hj_gram P x)⁻¹ *ᵥ q)

/-- `E[(c · x) y] = ∑_j c_j E[x_j y]`. -/
theorem hj_integral_payoff_mul {x : ι → Ω → ℝ} {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P)
    (hy : MemLp y 2 P) (c : ι → ℝ) :
    ∫ ω, hj_payoff x c ω * y ω ∂P = ∑ j, c j * ∫ ω, x j ω * y ω ∂P := by
  simp only [hj_payoff, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => ?_]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [← integral_const_mul]
      congr 1
      funext ω
      ring
  · have := ((hx j).integrable_mul hy).const_mul (c j)
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    ring

/-- LS, fn. 10, p. 560: `y* = x′(Exx′)^{−1}q` is a stochastic discount factor:
`E(y* x) = E[xx′](Exx′)^{−1}q = q`. -/
theorem hj_ystar_isSDF [DecidableEq ι] {x : ι → Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (q : ι → ℝ)
    (hG : IsUnit (hj_gram P x).det) : hj_IsSDF P x q (hj_ystar P x q) := by
  intro j
  rw [hj_ystar, hj_integral_payoff_mul hx (hx j)]
  have h := congrFun (mulVec_mulVec q (hj_gram P x) (hj_gram P x)⁻¹) j
  rw [mul_nonsing_inv _ hG, one_mulVec] at h
  rw [← h]
  simp only [mulVec, dotProduct, hj_gram]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 1
  congr 1
  funext ω
  ring

/-- LS, (14.5.2), p. 559: a stochastic discount factor prices every portfolio:
`φ(c · x) = E(y · (c · x)) = c · q`. -/
theorem eq_14_5_2 {x : ι → Ω → ℝ} {q : ι → ℝ} {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P)
    (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y) (c : ι → ℝ) :
    ∫ ω, y ω * hj_payoff x c ω ∂P = c ⬝ᵥ q := by
  have e : (fun ω => y ω * hj_payoff x c ω) = fun ω => hj_payoff x c ω * y ω := by
    funext ω; ring
  rw [e, hj_integral_payoff_mul hx hy]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hsdf j]
  congr 2
  funext ω
  ring

omit [Fintype ι] in
/-- LS, fn. 10, p. 560: if `y` is a stochastic discount factor and `e` is orthogonal to `x`
(`E(e x_j) = 0`), then `y + e` is a stochastic discount factor. -/
theorem hj_sdf_add_orth {x : ι → Ω → ℝ} {q : ι → ℝ} {y e : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P)
    (hy : MemLp y 2 P) (he : MemLp e 2 P) (hsdf : hj_IsSDF P x q y)
    (horth : ∀ j, ∫ ω, e ω * x j ω ∂P = 0) : hj_IsSDF P x q (fun ω => y ω + e ω) := by
  intro j
  simp only [add_mul]
  rw [integral_add (f := fun ω => y ω * x j ω) (g := fun ω => e ω * x j ω)
    (hy.integrable_mul (hx j)) (he.integrable_mul (hx j)), hsdf j, horth j, add_zero]

omit [Fintype ι] in
/-- LS, fn. 10, p. 560: the difference of two stochastic discount factors is orthogonal to `x`. -/
theorem hj_sdf_sub_orth {x : ι → Ω → ℝ} {q : ι → ℝ} {y₁ y₂ : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P)
    (h₁ : MemLp y₁ 2 P) (h₂ : MemLp y₂ 2 P) (hs₁ : hj_IsSDF P x q y₁)
    (hs₂ : hj_IsSDF P x q y₂) (j : ι) : ∫ ω, (y₁ ω - y₂ ω) * x j ω ∂P = 0 := by
  simp only [sub_mul]
  rw [integral_sub (f := fun ω => y₁ ω * x j ω) (g := fun ω => y₂ ω * x j ω)
    (h₁.integrable_mul (hx j)) (h₂.integrable_mul (hx j)), hs₁ j, hs₂ j, sub_self]

/-- LS, fn. 10, p. 560: `y*` is the only stochastic discount factor in the payoff space: if
`c · x` is one, then `c = (Exx′)^{−1}q`. -/
theorem hj_sdf_unique_in_payoffs [DecidableEq ι] {x : ι → Ω → ℝ} {q : ι → ℝ}
    (hx : ∀ j, MemLp (x j) 2 P) (hG : IsUnit (hj_gram P x).det) {c : ι → ℝ}
    (hsdf : hj_IsSDF P x q (hj_payoff x c)) : c = (hj_gram P x)⁻¹ *ᵥ q := by
  have hGc : hj_gram P x *ᵥ c = q := by
    funext j
    rw [← hsdf j, hj_integral_payoff_mul hx (hx j)]
    simp only [mulVec, dotProduct, hj_gram]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    congr 1
    funext ω
    ring
  rw [← hGc, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]

/-- LS, p. 559: `φ(p) = E(yp) = E(y)E(p) + cov(y, p)`. -/
theorem hj_price_cov [IsProbabilityMeasure P] {y p : Ω → ℝ} (hy : MemLp y 2 P)
    (hp : MemLp p 2 P) :
    ∫ ω, y ω * p ω ∂P = (∫ ω, y ω ∂P) * (∫ ω, p ω ∂P) + cov[y, p; P] := by
  rw [covariance_eq_sub hy hp]
  simp only [Pi.mul_apply]
  ring

/-- LS, p. 559: `φ(1) = E(y)`: the mean discount factor is the price of a sure unit payoff. -/
theorem hj_price_one {y : Ω → ℝ} : ∫ ω, y ω * 1 ∂P = ∫ ω, y ω ∂P := by
  simp

/-- LS, (14.5.5)–(14.5.6), p. 561: the covariance matrix `cov(x, x)`. -/
noncomputable def hj_cov (P : Measure Ω) (x : ι → Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j => cov[x i, x j; P]

/-- LS, (14.5.6), p. 561: the regression slope `b = cov(x, x)^{−1}[q − E(y)E(x)]`. -/
noncomputable def hj_b [DecidableEq ι] (P : Measure Ω) (x : ι → Ω → ℝ) (q : ι → ℝ) (Ey : ℝ) :
    ι → ℝ :=
  (hj_cov P x)⁻¹ *ᵥ (q - Ey • fun j => ∫ ω, x j ω ∂P)

omit [Fintype ι] in
/-- LS, p. 561: for a stochastic discount factor, `cov(x_j, y) = q_j − E(y)E(x_j)`. -/
theorem hj_cov_xy [IsProbabilityMeasure P] {x : ι → Ω → ℝ} {q : ι → ℝ} {y : Ω → ℝ}
    (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y) (j : ι) :
    cov[x j, y; P] = q j - (∫ ω, y ω ∂P) * ∫ ω, x j ω ∂P := by
  rw [covariance_eq_sub (hx j) hy, ← hsdf j]
  simp only [Pi.mul_apply]
  rw [show (fun ω => x j ω * y ω) = fun ω => y ω * x j ω from funext fun ω => mul_comm _ _]
  ring

/-- `cov(c · x, z) = ∑ c_j cov(x_j, z)`. -/
theorem hj_cov_payoff_left [IsProbabilityMeasure P] {x : ι → Ω → ℝ} {z : Ω → ℝ}
    (hx : ∀ j, MemLp (x j) 2 P) (hz : MemLp z 2 P) (c : ι → ℝ) :
    cov[hj_payoff x c, z; P] = ∑ j, c j * cov[x j, z; P] := by
  unfold hj_payoff
  rw [covariance_fun_sum_left (fun j => (hx j).const_mul (c j)) hz]
  exact Finset.sum_congr rfl fun j _ => covariance_const_mul_left _

/-- The payoff `c · x` of square-integrable payoffs is square integrable. -/
theorem hj_payoff_memLp {x : ι → Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (c : ι → ℝ) :
    MemLp (hj_payoff x c) 2 P := by
  unfold hj_payoff
  have := memLp_finsetSum' (Finset.univ : Finset ι) (fun j _ => (hx j).const_mul (c j))
  refine this.congr_norm ?_ ?_
  · exact (memLp_finsetSum' Finset.univ fun j _ =>
      (hx j).const_mul (c j)).aestronglyMeasurable.congr (Filter.Eventually.of_forall
      fun ω => by simp [Finset.sum_apply])
  · exact Filter.Eventually.of_forall fun ω => by simp [Finset.sum_apply]

/-- LS, (14.5.5)–(14.5.6), p. 561: with `b` from (14.5.6) and `a = E y − E(x)′b`, the residual
`e = y − a − x′b` of the regression `y = a + x′b + e` has mean zero and is uncorrelated with
(hence, with mean zero, orthogonal to) every `x_j`. -/
theorem eq_14_5_5 [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ} {q : ι → ℝ}
    {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y)
    (hSig : IsUnit (hj_cov P x).det) :
    let b := hj_b P x q (∫ ω, y ω ∂P)
    let a := (∫ ω, y ω ∂P) - (fun j => ∫ ω, x j ω ∂P) ⬝ᵥ b
    let e := fun ω => y ω - a - hj_payoff x b ω
    ∫ ω, e ω ∂P = 0 ∧ ∀ j, cov[x j, e; P] = 0 := by
  intro b a e
  have hpb := hj_payoff_memLp hx b
  constructor
  · simp only [e]
    rw [integral_sub (f := fun ω => y ω - a) (g := hj_payoff x b)
      ((hy.integrable one_le_two).sub (integrable_const a)) (hpb.integrable one_le_two),
      integral_sub (f := y) (g := fun _ => a) (hy.integrable one_le_two) (integrable_const a)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, a]
    have : ∫ ω, hj_payoff x b ω ∂P = (fun j => ∫ ω, x j ω ∂P) ⬝ᵥ b := by
      have h := hj_integral_payoff_mul hx (memLp_const (1 : ℝ)) b
      simp only [mul_one] at h
      rw [h, dotProduct]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this]
    ring
  · intro j
    simp only [e]
    rw [covariance_fun_sub_right (Y := fun ω => y ω - a) (Z := hj_payoff x b) (hx j)
      (hy.sub (memLp_const a)) hpb,
      covariance_sub_const_right (hy.integrable one_le_two),
      covariance_comm (X := x j) (Y := hj_payoff x b), hj_cov_payoff_left hx (hx j)]
    rw [hj_cov_xy hx hy hsdf j]
    have hS : hj_cov P x *ᵥ b = q - (∫ ω, y ω ∂P) • fun j => ∫ ω, x j ω ∂P := by
      simp only [b, hj_b, mulVec_mulVec, mul_nonsing_inv _ hSig, one_mulVec]
    have hj := congrFun hS j
    simp only [mulVec, dotProduct, hj_cov, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [← hj]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [covariance_comm, mul_comm]

/-- LS, (14.5.6), p. 561: the slope of the population regression of `y` on `x` is
`cov(x, x)^{−1}cov(x, y)`, which equals `cov(x, x)^{−1}[q − E(y)E(x)]` for a stochastic
discount factor. -/
theorem eq_14_5_6 [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ} {q : ι → ℝ}
    {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y) :
    (hj_cov P x)⁻¹ *ᵥ (fun j => cov[x j, y; P]) = hj_b P x q (∫ ω, y ω ∂P) := by
  unfold hj_b
  congr 1
  funext j
  rw [hj_cov_xy hx hy hsdf j]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- LS, p. 561: the variance decomposition `var(y) = var(x′b) + var(e)` for the regression of
`eq_14_5_5`. -/
theorem hj_variance_decomposition [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ}
    {q : ι → ℝ} {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P)
    (hsdf : hj_IsSDF P x q y) (hSig : IsUnit (hj_cov P x).det) :
    Var[y; P] = Var[hj_payoff x (hj_b P x q (∫ ω, y ω ∂P)); P] +
      Var[fun ω => y ω - ((∫ ω, y ω ∂P) - (fun j => ∫ ω, x j ω ∂P) ⬝ᵥ
        hj_b P x q (∫ ω, y ω ∂P)) - hj_payoff x (hj_b P x q (∫ ω, y ω ∂P)) ω; P] := by
  set b := hj_b P x q (∫ ω, y ω ∂P)
  set a := (∫ ω, y ω ∂P) - (fun j => ∫ ω, x j ω ∂P) ⬝ᵥ b
  have hpb := hj_payoff_memLp hx b
  have he : MemLp (fun ω => y ω - a - hj_payoff x b ω) 2 P := (hy.sub (memLp_const a)).sub hpb
  have horth := (eq_14_5_5 hx hy hsdf hSig).2
  have hc : cov[hj_payoff x b, fun ω => y ω - a - hj_payoff x b ω; P] = 0 := by
    rw [hj_cov_payoff_left hx he]
    exact Finset.sum_eq_zero fun j _ => by rw [horth j, mul_zero]
  have hsum : y = fun ω => (hj_payoff x b ω + (y ω - a - hj_payoff x b ω)) + a := by
    funext ω; ring
  have h := variance_add hpb he
  rw [hc, mul_zero, add_zero] at h
  conv_lhs => rw [hsum]
  exact (variance_add_const (hpb.add he).aestronglyMeasurable a).trans h

/-- LS, (14.5.7), p. 561: the Hansen–Jagannathan bound `[var(x′b)]^{1/2} ≤ σ(y)` for every
stochastic discount factor with the mean `E y` used in (14.5.6). -/
theorem eq_14_5_7 [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ} {q : ι → ℝ}
    {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y)
    (hSig : IsUnit (hj_cov P x).det) :
    Real.sqrt Var[hj_payoff x (hj_b P x q (∫ ω, y ω ∂P)); P] ≤ Real.sqrt Var[y; P] := by
  apply Real.sqrt_le_sqrt
  rw [hj_variance_decomposition hx hy hsdf hSig]
  exact le_add_of_nonneg_right (variance_nonneg _ _)

/-- LS, (14.5.9), p. 562: `var(x′b) = b′cov(x, x)b`. -/
theorem hj_var_payoff [IsProbabilityMeasure P] {x : ι → Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P)
    (b : ι → ℝ) : Var[hj_payoff x b; P] = b ⬝ᵥ (hj_cov P x *ᵥ b) := by
  rw [← covariance_self (hj_payoff_memLp hx b).aemeasurable, hj_cov_payoff_left hx
    (hj_payoff_memLp hx b)]
  simp only [dotProduct, mulVec, hj_cov]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_comm, hj_cov_payoff_left hx (hx j)]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [covariance_comm]; ring

/-- LS, (14.5.9), p. 562: the bound `(b′cov(x, x)b)^{1/2} ≤ σ(y)`. -/
theorem eq_14_5_9 [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ} {q : ι → ℝ}
    {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y)
    (hSig : IsUnit (hj_cov P x).det) :
    Real.sqrt (hj_b P x q (∫ ω, y ω ∂P) ⬝ᵥ (hj_cov P x *ᵥ hj_b P x q (∫ ω, y ω ∂P))) ≤
      Real.sqrt Var[y; P] := by
  rw [← hj_var_payoff hx]
  exact eq_14_5_7 hx hy hsdf hSig

/-- LS, (14.5.8), p. 561: for returns (`q = 1`), `b = cov(x, x)^{−1}[1 − E(y)E(x)]`, and the
bound (14.5.9) holds for every stochastic discount factor of the returns. -/
theorem eq_14_5_8 [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ} {y : Ω → ℝ}
    (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x (fun _ => 1) y)
    (hSig : IsUnit (hj_cov P x).det) :
    hj_b P x (fun _ => 1) (∫ ω, y ω ∂P) =
        (hj_cov P x)⁻¹ *ᵥ (fun j => 1 - (∫ ω, y ω ∂P) * ∫ ω, x j ω ∂P) ∧
      Real.sqrt (hj_b P x (fun _ => 1) (∫ ω, y ω ∂P) ⬝ᵥ
        (hj_cov P x *ᵥ hj_b P x (fun _ => 1) (∫ ω, y ω ∂P))) ≤ Real.sqrt Var[y; P] :=
  ⟨by unfold hj_b; congr 1, eq_14_5_9 hx hy hsdf hSig⟩

/-- LS, p. 562: "the bound is a parabola as a function of `E(y)`": with `S = cov(x, x)`
symmetric and invertible and `d(v) = q − v E(x)`, `b(v)′S b(v) = d′S^{−1}d`
`= q′S^{−1}q − 2v q′S^{−1}E(x) + v² E(x)′S^{−1}E(x)`. -/
theorem hj_bound_parabola [DecidableEq ι] (S : Matrix ι ι ℝ) (hS : Sᵀ = S) (hdet : IsUnit S.det)
    (q Ex : ι → ℝ) (v : ℝ) :
    (S⁻¹ *ᵥ (q - v • Ex)) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ (q - v • Ex))) =
      q ⬝ᵥ (S⁻¹ *ᵥ q) - 2 * v * (q ⬝ᵥ (S⁻¹ *ᵥ Ex)) + v ^ 2 * (Ex ⬝ᵥ (S⁻¹ *ᵥ Ex)) := by
  have hinvT : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS]
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hsym : ∀ u w : ι → ℝ, (S⁻¹ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (S⁻¹ *ᵥ w) := by
    intro u w
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hinvT, dotProduct_comm]
  rw [hsym, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hqx : Ex ⬝ᵥ (S⁻¹ *ᵥ q) = q ⬝ᵥ (S⁻¹ *ᵥ Ex) := by rw [← hsym, dotProduct_comm]
  rw [hqx]
  ring

/-- LS, fn. 13, p. 562: if a risk-free return `z` (a constant) is among the returns priced by
`y`, then `E(y) = 1/z`: only one point of the frontier is of interest. -/
theorem hj_fn13 {y : Ω → ℝ} {z : ℝ} (hz : z ≠ 0) (h : ∫ ω, y ω * z ∂P = 1) :
    ∫ ω, y ω ∂P = 1 / z := by
  rw [integral_mul_const] at h
  field_simp
  linarith

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Failure of CRRA to attain the Hansen–Jagannathan bound

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.6, pp. 562–566.

Log consumption is a random walk with drift, `c_{t+1} − c_t = µ + σ_c ε_{t+1}` with
`ε_{t+1} ∼ N(0, 1)` under the time-`t` conditional probability `P` (14.6.3).

* (14.6.1)–(14.6.5): `m = β(C'/C)^{−γ} = β exp(−γµ − γσ_cε)` (`eq_14_6_4`) and
  `log m ∼ N(log β − γµ, γ²σ_c²)` (`eq_14_6_5`).
* (14.6.6)–(14.6.7): `E m = β exp(−γµ + σ_c²γ²/2)` (`eq_14_6_6`) and
  `σ(m) = E(m)(exp(σ_c²γ²) − 1)^{1/2}` (`eq_14_6_7`); the market price of risk
  `σ(m)/E(m) = (exp(σ_c²γ²) − 1)^{1/2}` (`crra_market_price`), `≈ σ_cγ` by
  `lognormal_sqrt_approx`.
* fn. 14: `E m = β·mgf(−γ)` and the derivatives of the moment generating function at `0` are the
  moments ("never a dull moment"), with the Gaussian instance (`crra_fn14`,
  `crra_gaussian_integrableExpSet`).
* (14.6.8)–(14.6.9): with `β = e^{−ρ}`, `m = exp(−r − ½σ_c²γ² − γσ_cε)`,
  `r = ρ + γµ − ½σ_c²γ²`, and `E m = e^{−r}` (`eq_14_6_8`, `crra_short_rate`).
* p. 565: `σ(m)/E(m)` rises with `γ` (`crra_market_price_strictMono`); `E m` is the product of
  the intertemporal-substitution term `exp(−γµ)`, decreasing in `γ`, and the precautionary term
  `exp(σ_c²γ²/2)`, increasing in `γ` (`crra_Em_terms`); `E m` falls with `γ` up to `µ/σ_c²` and
  rises beyond (`crra_Em_strictAnti`, `crra_Em_strictMono`); with Table 14.6.1,
  `µ/σ_c² ∈ (194, 195)` (`crra_table_14_6_1`).
* fn. 15: any `E(m) > 0` is attained by adjusting `β` (`crra_fn15`).

Departure: p. 565 attributes the fall of `E(m)` with `γ` to "its precautionary-savings effect on
the term `exp(−γµ)`"; by the text's own item 2, `exp(−γµ)` is the intertemporal-substitution
term and the precautionary term `exp(σ_c²γ²/2)` raises `E(m)` (`crra_Em_terms`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, (14.6.1)–(14.6.4), pp. 562–563: with `C' = C exp(µ + σ_cε)`, the CRRA discount factor
`β(C'/C)^{−γ} = β exp(−γ(c' − c))` (14.6.2) `= β exp(−γµ − γσ_cε)`. -/
theorem eq_14_6_4 {β γ μ σ C e : ℝ} (hC : 0 < C) :
    β * (C * Real.exp (μ + σ * e) / C) ^ (-γ) =
        β * Real.exp (-γ * (Real.log (C * Real.exp (μ + σ * e)) - Real.log C)) ∧
      β * (C * Real.exp (μ + σ * e) / C) ^ (-γ) = β * Real.exp (-γ * μ - γ * σ * e) := by
  have h1 : C * Real.exp (μ + σ * e) / C = Real.exp (μ + σ * e) := by field_simp
  have h2 : Real.log (C * Real.exp (μ + σ * e)) - Real.log C = μ + σ * e := by
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [h1, h2, ← Real.exp_mul]
  constructor
  · congr 2; ring
  · congr 2; ring

/-- LS, (14.6.5), p. 563: `log m = log β − γµ − γσ_cε` is normal with mean `log β − γµ` and
variance `γ²σ_c²`. -/
theorem eq_14_6_5 {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β γ μ σ : ℝ}
    (hβ : 0 < β) :
    (∀ ω, Real.log (β * Real.exp (-γ * μ - γ * σ * ε ω)) =
      Real.log β - γ * μ - γ * σ * ε ω) ∧
    HasLaw (fun ω => Real.log β - γ * μ + (-γ * σ) * ε ω)
      (gaussianReal (Real.log β - γ * μ) ((-γ * σ) ^ 2).toNNReal) P := by
  refine ⟨fun ω => ?_, lognormal_hasLaw_affine hε _ _⟩
  rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- LS, (14.6.6), p. 563: `E m = β exp(−γµ + σ_c²γ²/2)`. -/
theorem eq_14_6_6 {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (β γ μ σ : ℝ) :
    ∫ ω, β * Real.exp (-γ * μ - γ * σ * ε ω) ∂P = β * Real.exp (-γ * μ + σ ^ 2 * γ ^ 2 / 2) := by
  rw [integral_const_mul]
  have h := lognormal_integral_exp_affine hε (-γ * μ) (-γ * σ)
  rw [show (fun ω => Real.exp (-γ * μ - γ * σ * ε ω)) =
    fun ω => Real.exp (-γ * μ + -γ * σ * ε ω) from funext fun ω => by ring_nf, h]
  congr 2
  ring

/-- LS, (14.6.7), p. 563: `σ(m) = E(m)(exp(σ_c²γ²) − 1)^{1/2}`. -/
theorem eq_14_6_7 [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    {β : ℝ} (hβ : 0 < β) (γ μ σ : ℝ) :
    Real.sqrt Var[fun ω => β * Real.exp (-γ * μ - γ * σ * ε ω); P] =
      (∫ ω, β * Real.exp (-γ * μ - γ * σ * ε ω) ∂P) *
        Real.sqrt (Real.exp (σ ^ 2 * γ ^ 2) - 1) := by
  have hY := lognormal_hasLaw_affine hε (Real.log β - γ * μ) (-γ * σ)
  have e : (fun ω => β * Real.exp (-γ * μ - γ * σ * ε ω)) =
      fun ω => Real.exp (Real.log β - γ * μ + -γ * σ * ε ω) := by
    funext ω
    rw [show Real.log β - γ * μ + -γ * σ * ε ω = Real.log β + (-γ * μ - γ * σ * ε ω) by ring,
      Real.exp_add, Real.exp_log hβ]
  rw [e, lognormal_std hY]
  congr 1
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  exact congrArg (fun z => Real.sqrt (Real.exp z - 1))
    (show ((-γ * σ) ^ 2 : ℝ) = σ ^ 2 * γ ^ 2 by ring)

/-- LS, p. 563: the CRRA market price of risk is `σ(m)/E(m) = (exp(σ_c²γ²) − 1)^{1/2}`
(which is `≈ σ_cγ` for small `σ_cγ`: `lognormal_sqrt_approx`). -/
theorem crra_market_price [IsProbabilityMeasure P] {ε : Ω → ℝ}
    (hε : HasLaw ε (gaussianReal 0 1) P) {β : ℝ} (hβ : 0 < β) (γ μ σ : ℝ) :
    Real.sqrt Var[fun ω => β * Real.exp (-γ * μ - γ * σ * ε ω); P] /
        (∫ ω, β * Real.exp (-γ * μ - γ * σ * ε ω) ∂P) =
      Real.sqrt (Real.exp (σ ^ 2 * γ ^ 2) - 1) := by
  rw [eq_14_6_7 hε hβ, eq_14_6_6 hε]
  have : 0 < β * Real.exp (-γ * μ + σ ^ 2 * γ ^ 2 / 2) := mul_pos hβ (Real.exp_pos _)
  field_simp

/-- A Gaussian random variable has an everywhere finite moment generating function. -/
theorem crra_gaussian_integrableExpSet {g : Ω → ℝ} {μ : ℝ} {v : NNReal}
    (hg : HasLaw g (gaussianReal μ v) P) : integrableExpSet g P = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine Integrable.of_integral_ne_zero ?_
  have h := mgf_gaussianReal hg t
  rw [mgf] at h
  rw [h]
  exact (Real.exp_pos _).ne'

/-- LS, fn. 14, p. 563: `E m = βE exp(−γg)` is `β` times the moment generating function of log
consumption growth `g` at `−γ`, whose derivatives at `0` are the moments `ζ_j = E g^j`: so
`E(m)` depends on the moments of every order. (For Gaussian `g` the hypothesis holds:
`crra_gaussian_integrableExpSet`.) -/
theorem crra_fn14 {g : Ω → ℝ} (h : 0 ∈ interior (integrableExpSet g P)) (β γ : ℝ) :
    β * ∫ ω, Real.exp (-γ * g ω) ∂P = β * mgf g P (-γ) ∧
      ∀ n : ℕ, iteratedDeriv n (mgf g P) 0 = P[g ^ n] :=
  ⟨rfl, fun n => iteratedDeriv_mgf_zero h n⟩

/-- LS, (14.6.8)–(14.6.9), p. 563: with `β = e^{−ρ}`,
`β exp(−γµ − γσ_cε) = exp(−r − ½σ_c²γ² − γσ_cε)` where `r = ρ + γµ − ½σ_c²γ²`. -/
theorem eq_14_6_8 (ρ γ μ σ e : ℝ) :
    Real.exp (-ρ) * Real.exp (-γ * μ - γ * σ * e) =
      Real.exp (-(ρ + γ * μ - σ ^ 2 * γ ^ 2 / 2) - σ ^ 2 * γ ^ 2 / 2 - γ * σ * e) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- LS, p. 564: `E m = e^{−r}` with `r = ρ + γµ − ½σ_c²γ²` the short rate (14.6.9). -/
theorem crra_short_rate {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (ρ γ μ σ : ℝ) :
    ∫ ω, Real.exp (-ρ) * Real.exp (-γ * μ - γ * σ * ε ω) ∂P =
      Real.exp (-(ρ + γ * μ - σ ^ 2 * γ ^ 2 / 2)) := by
  rw [eq_14_6_6 hε, ← Real.exp_add]
  congr 1
  ring

/-- LS, p. 565, item 1: the market price of risk `(exp(σ_c²γ²) − 1)^{1/2}` is strictly increasing
in `γ ≥ 0` (for `σ_c ≠ 0`). -/
theorem crra_market_price_strictMono {σ : ℝ} (hσ : σ ≠ 0) :
    StrictMonoOn (fun γ : ℝ => Real.sqrt (Real.exp (σ ^ 2 * γ ^ 2) - 1)) (Set.Ici 0) := by
  intro γ1 h1 γ2 _ hlt
  simp only [Set.mem_Ici] at h1
  have hs : 0 < σ ^ 2 := by positivity
  have hsq : γ1 ^ 2 < γ2 ^ 2 := by nlinarith
  have hexp : Real.exp (σ ^ 2 * γ1 ^ 2) < Real.exp (σ ^ 2 * γ2 ^ 2) :=
    Real.exp_lt_exp.2 (by nlinarith)
  have h0 : 0 ≤ Real.exp (σ ^ 2 * γ1 ^ 2) - 1 := by
    have := Real.add_one_le_exp (σ ^ 2 * γ1 ^ 2)
    nlinarith [sq_nonneg γ1]
  exact Real.sqrt_lt_sqrt h0 (by linarith)

/-- LS, p. 565, item 2 (corrected labels): `E m = β · exp(−γµ) · exp(σ_c²γ²/2)`; the
intertemporal-substitution term `exp(−γµ)` is strictly decreasing in `γ` (for `µ > 0`) and the
precautionary-savings term `exp(σ_c²γ²/2)` is strictly increasing in `γ ≥ 0` (for `σ_c ≠ 0`),
so it is the former, not the precautionary term, that pushes `E m` down. -/
theorem crra_Em_terms {β μ σ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) :
    (∀ γ, β * Real.exp (-γ * μ + σ ^ 2 * γ ^ 2 / 2) =
      β * Real.exp (-γ * μ) * Real.exp (σ ^ 2 * γ ^ 2 / 2)) ∧
    StrictAnti (fun γ : ℝ => Real.exp (-γ * μ)) ∧
    StrictMonoOn (fun γ : ℝ => Real.exp (σ ^ 2 * γ ^ 2 / 2)) (Set.Ici 0) := by
  refine ⟨fun γ => by rw [Real.exp_add, mul_assoc], fun a b hab => ?_, fun a ha b _ hab => ?_⟩
  · exact Real.exp_lt_exp.2 (by nlinarith)
  · simp only [Set.mem_Ici] at ha
    have hs : 0 < σ ^ 2 := by positivity
    have hsq : a ^ 2 < b ^ 2 := by nlinarith
    exact Real.exp_lt_exp.2 (by nlinarith)

/-- LS, p. 565: `E m = β exp(−γµ + σ_c²γ²/2)` is strictly decreasing in `γ` up to `µ/σ_c²`. -/
theorem crra_Em_strictAnti {β μ σ : ℝ} (hβ : 0 < β) (hσ : σ ≠ 0) :
    StrictAntiOn (fun γ : ℝ => β * Real.exp (-γ * μ + σ ^ 2 * γ ^ 2 / 2))
      (Set.Iic (μ / σ ^ 2)) := by
  intro a ha b hb hab
  simp only [Set.mem_Iic] at ha hb
  have hs : 0 < σ ^ 2 := by positivity
  rw [le_div_iff₀ hs] at ha hb
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
  nlinarith [mul_pos (sub_pos.2 hab) hs]

/-- LS, p. 565: `E m` is strictly increasing in `γ` beyond `µ/σ_c²` (only "extraordinarily
large" `γ`). -/
theorem crra_Em_strictMono {β μ σ : ℝ} (hβ : 0 < β) (hσ : σ ≠ 0) :
    StrictMonoOn (fun γ : ℝ => β * Real.exp (-γ * μ + σ ^ 2 * γ ^ 2 / 2))
      (Set.Ici (μ / σ ^ 2)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have hs : 0 < σ ^ 2 := by positivity
  rw [div_le_iff₀ hs] at ha hb
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
  nlinarith [mul_pos (sub_pos.2 hab) hs]

/-- LS, Table 14.6.1, p. 566: with `µ = 0.004952`, `σ_c = 0.005050`, the turning point
`µ/σ_c²` lies in `(194, 195)`, so `E m` falls with `γ` for all `γ < 194`. -/
theorem crra_table_14_6_1 :
    (194 : ℝ) < 0.004952 / 0.005050 ^ 2 ∧ (0.004952 : ℝ) / 0.005050 ^ 2 < 195 := by
  norm_num

/-- LS, fn. 15, p. 565 (Kocherlakota): for any `γ` and target `E > 0`, the discount factor
`β = E exp(γµ − σ_c²γ²/2)` gives `E m = β exp(−γµ + σ_c²γ²/2) = E`. -/
theorem crra_fn15 (E γ μ σ : ℝ) :
    E * Real.exp (γ * μ - σ ^ 2 * γ ^ 2 / 2) * Real.exp (-γ * μ + σ ^ 2 * γ ^ 2 / 2) = E := by
  rw [mul_assoc, ← Real.exp_add]
  rw [show γ * μ - σ ^ 2 * γ ^ 2 / 2 + (-γ * μ + σ ^ 2 * γ ^ 2 / 2) = 0 by ring, Real.exp_zero,
    mul_one]

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Non-expected utility: Tallarini's risk-sensitive recursion

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.7, pp. 566–574.

* (14.7.1)–(14.7.3): the Epstein–Zin aggregator `W` (`tallarini_W`) and the certainty
  equivalent `ξ(V) = f^{−1}(E f(V))`, `f(z) = z^{1−γ}` (`tallarini_ce`); with `γ = η` the
  recursion is additive power utility (`tallarini_ez_additive`). The certainty equivalent is
  unchanged when `f` is replaced by the concave `z^{1−γ}/(1−γ)` (`tallarini_ce_rescale`); the
  printed `f(z) = z^{1−γ}` is concave for `0 < γ < 1` (`tallarini_f_concave_small`) but not for
  `γ > 1` (`tallarini_f_not_concave`, at `γ = 2`, where `z^{1−γ}/(1−γ) = −1/z` is concave:
  `tallarini_f_scaled_concave_two`).
* (14.7.4)–(14.7.6): Tallarini's recursion `V = C^{1−β}(E V'^{1−γ})^{β/(1−γ)}`, its log form
  (`eq_14_7_4`) and, with `U = log V/(1 − β)` and `θ = −1/((1−β)(1−γ))` (14.7.5), the
  risk-sensitive recursion `U = c − βθ log E exp(−U'/θ)` (`eq_14_7_6`).
* For conditionally Gaussian `U'`, `−θ log E exp(−U'/θ) = E U' − var U'/(2θ)`
  (`tallarini_rs_gaussian`); as `θ → ∞` this tends to `E U'`, the expected-utility recursion
  (`tallarini_rs_tendsto`; the finite-state version is Miao's
  `Miao.RecursiveUtility.aa_riskSensitive_tendsto`).
* (14.7.7)–(14.7.9): the linear value function `U = k₀ + k₁c` solves (14.7.8) for random-walk
  consumption iff `k₁ = 1/(1 − β)` and `k₀ = β/(1−β)²(µ − σ_c²/(2θ(1−β)))` (`eq_14_7_9`,
  `tallarini_linear_unique`).
* (14.7.10)–(14.7.11): the variance form of the recursion (`eq_14_7_10`, `eq_14_7_11`).
* (14.7.12)–(14.7.20): the likelihood ratio `g = exp(wε − w²/2)` with `w = σ_c(1−γ)
  = −σ_c/(θ(1−β))` (`eq_14_7_13`, `eq_14_7_14`, `eq_14_7_16`), the discount factor
  (`eq_14_7_17`), `log m ∼ N(log β − µ − σ_c²(1−γ)²/2, γ²σ_c²)` (`eq_14_7_18`), `E m`
  (`eq_14_7_19`) and `σ(m)/E(m)` (`eq_14_7_20`).
* (14.7.21)–(14.7.23): the short-rate form (`eq_14_7_21`, `eq_14_7_22`, `eq_14_7_23`); `r`
  has slope `−σ_c²` in `γ` (`tallarini_rate_slope`).
* §14.7.3: the twisted model (14.7.24) (`eq_14_7_24`) and the twisted Euler equation (14.7.25)
  (`eq_14_7_25`).

Departure: (14.7.2) calls `f(z) = z^{1−γ}` concave; it is convex for `γ > 1`. The certainty
equivalent is the same with the concave `z^{1−γ}/(1−γ)`.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, (14.7.3), p. 567: the CES aggregator `W(C, ξ) = ((1−β)C^{1−η} + βξ^{1−η})^{1/(1−η)}`. -/
noncomputable def tallarini_W (β η C ξ : ℝ) : ℝ :=
  ((1 - β) * C ^ (1 - η) + β * ξ ^ (1 - η)) ^ (1 - η)⁻¹

/-- LS, p. 566–567: the certainty equivalent `ξ(V) = f^{−1}(E f(V))` with `f(z) = z^{1−γ}`. -/
noncomputable def tallarini_ce (P : Measure Ω) (γ : ℝ) (V : Ω → ℝ) : ℝ :=
  (∫ ω, V ω ^ (1 - γ) ∂P) ^ (1 - γ)⁻¹

/-- LS, p. 567: "Setting `γ = η` gives the special case of additive power utility":
`W(C, ξ(V))^{1−η} = (1−β)C^{1−η} + βE V^{1−η}`. -/
theorem tallarini_ez_additive {β η C : ℝ} (hη : η ≠ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hC : 0 < C) {V : Ω → ℝ} (hEV : 0 < ∫ ω, V ω ^ (1 - η) ∂P) :
    tallarini_W β η C (tallarini_ce P η V) ^ (1 - η) =
      (1 - β) * C ^ (1 - η) + β * ∫ ω, V ω ^ (1 - η) ∂P := by
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  unfold tallarini_W tallarini_ce
  rw [Real.rpow_inv_rpow hEV.le hη']
  have : 0 ≤ (1 - β) * C ^ (1 - η) + β * ∫ ω, V ω ^ (1 - η) ∂P := by
    have := Real.rpow_pos_of_pos hC (1 - η)
    have : 0 ≤ 1 - β := by linarith
    positivity
  rw [Real.rpow_inv_rpow this hη']

/-- LS, (14.7.2), p. 567: the certainty equivalent is unchanged when `f(z) = z^{1−γ}` is replaced
by `z^{1−γ}/(1−γ)`, the form that is concave for every `γ > 0`. -/
theorem tallarini_ce_rescale {γ : ℝ} (hγ : γ ≠ 1) (V : Ω → ℝ) :
    ((1 - γ) * ∫ ω, V ω ^ (1 - γ) / (1 - γ) ∂P) ^ (1 - γ)⁻¹ = tallarini_ce P γ V := by
  have hγ' : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  unfold tallarini_ce
  rw [integral_div, mul_div_cancel₀ _ hγ']

/-- LS, (14.7.2), p. 567: for `0 < γ < 1`, `f(z) = z^{1−γ}` is concave on `z ≥ 0`. -/
theorem tallarini_f_concave_small {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    ConcaveOn ℝ (Set.Ici 0) fun z : ℝ => z ^ (1 - γ) :=
  Real.concaveOn_rpow (by linarith) (by linarith)

/-- LS, (14.7.2), p. 567 (printed error): `f(z) = z^{1−γ}` is not concave for `γ > 1`; at
`γ = 2`, `f(z) = 1/z` violates concavity between `z = 1` and `z = 3`. -/
theorem tallarini_f_not_concave :
    ¬ ConcaveOn ℝ (Set.Ioi 0) fun z : ℝ => z ^ (1 - (2 : ℝ)) := by
  intro h
  have := h.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  norm_num [Real.rpow_neg_one] at this

/-- LS, (14.7.2), p. 567 (corrected form): at `γ = 2`, `z^{1−γ}/(1−γ) = −1/z` is concave on
`z > 0`. -/
theorem tallarini_f_scaled_concave_two :
    ConcaveOn ℝ (Set.Ioi 0) fun z : ℝ => z ^ (1 - (2 : ℝ)) / (1 - 2) := by
  have h : (fun z : ℝ => z ^ (1 - (2 : ℝ)) / (1 - 2)) = fun z => -z⁻¹ := by
    funext z
    norm_num [Real.rpow_neg_one, div_neg]
  rw [h]
  have hc := convexOn_zpow (𝕜 := ℝ) (-1)
  simp only [zpow_neg, zpow_one] at hc
  exact hc.neg

/-- LS, (14.7.5), p. 567: Tallarini's `θ = −1/((1 − β)(1 − γ))`. -/
noncomputable def tallarini_theta (β γ : ℝ) : ℝ := -1 / ((1 - β) * (1 - γ))

/-- `−1/θ = (1 − β)(1 − γ)`. -/
theorem tallarini_inv_theta {β γ : ℝ} (hβ : β ≠ 1) (hγ : γ ≠ 1) :
    -1 / tallarini_theta β γ = (1 - β) * (1 - γ) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h2 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  unfold tallarini_theta
  field_simp

/-- LS, p. 567: taking logs of Tallarini's recursion `V = C^{1−β}(E V'^{1−γ})^{β/(1−γ)}` gives
`log V = (1−β)c + β/(1−γ) log E V'^{1−γ}` and (14.7.4)
`log V/(1−β) = c + β/((1−γ)(1−β)) log E V'^{1−γ}`. -/
theorem eq_14_7_4 {β γ C V₀ : ℝ} (hβ : β ≠ 1) (hC : 0 < C) {V' : Ω → ℝ}
    (hI : 0 < ∫ ω, V' ω ^ (1 - γ) ∂P)
    (h : V₀ = C ^ (1 - β) * (∫ ω, V' ω ^ (1 - γ) ∂P) ^ (β / (1 - γ))) :
    Real.log V₀ = (1 - β) * Real.log C + β / (1 - γ) * Real.log (∫ ω, V' ω ^ (1 - γ) ∂P) ∧
      Real.log V₀ / (1 - β) =
        Real.log C + β / ((1 - γ) * (1 - β)) * Real.log (∫ ω, V' ω ^ (1 - γ) ∂P) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have hl : Real.log V₀ =
      (1 - β) * Real.log C + β / (1 - γ) * Real.log (∫ ω, V' ω ^ (1 - γ) ∂P) := by
    rw [h, Real.log_mul (Real.rpow_pos_of_pos hC _).ne' (Real.rpow_pos_of_pos hI _).ne',
      Real.log_rpow hC, Real.log_rpow hI]
  refine ⟨hl, ?_⟩
  rw [hl]
  field_simp

/-- LS, (14.7.6), p. 568: with `U = log V/(1−β)`, `U' = log V'/(1−β)` and `θ` from (14.7.5),
Tallarini's recursion is equivalent to the risk-sensitive recursion
`U = c − βθ log E exp(−U'/θ)`. -/
theorem eq_14_7_6 {β γ C V₀ : ℝ} (hβ : β ≠ 1) (hγ : γ ≠ 1) (hC : 0 < C) (hV : 0 < V₀)
    {V' : Ω → ℝ} (hV' : ∀ ω, 0 < V' ω) (hI : 0 < ∫ ω, V' ω ^ (1 - γ) ∂P) :
    V₀ = C ^ (1 - β) * (∫ ω, V' ω ^ (1 - γ) ∂P) ^ (β / (1 - γ)) ↔
      Real.log V₀ / (1 - β) = Real.log C - β * tallarini_theta β γ *
        Real.log (∫ ω, Real.exp (-(Real.log (V' ω) / (1 - β)) / tallarini_theta β γ) ∂P) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h2 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have hint : (fun ω => Real.exp (-(Real.log (V' ω) / (1 - β)) / tallarini_theta β γ)) =
      fun ω => V' ω ^ (1 - γ) := by
    funext ω
    rw [Real.rpow_def_of_pos (hV' ω)]
    congr 1
    unfold tallarini_theta
    field_simp
  rw [hint]
  have hθ : β * tallarini_theta β γ = -(β / ((1 - γ) * (1 - β))) := by
    unfold tallarini_theta
    field_simp
  have hR : 0 < C ^ (1 - β) * (∫ ω, V' ω ^ (1 - γ) ∂P) ^ (β / (1 - γ)) :=
    mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos hI _)
  constructor
  · intro h
    rw [(eq_14_7_4 hβ hC hI h).2, hθ]
    ring
  · intro h
    rw [hθ] at h
    have h' := congrArg (· * (1 - β)) h
    simp only [div_mul_cancel₀ _ h1] at h'
    have hlog : Real.log V₀ =
        Real.log (C ^ (1 - β) * (∫ ω, V' ω ^ (1 - γ) ∂P) ^ (β / (1 - γ))) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hC _).ne' (Real.rpow_pos_of_pos hI _).ne',
        Real.log_rpow hC, Real.log_rpow hI, h']
      field_simp
      ring
    exact Real.log_injOn_pos hV hR hlog

/-- The risk-sensitive operator `T(U') = −θ log E exp(−U'/θ)` of (14.7.6) and (14.8.7). -/
noncomputable def tallarini_rs (P : Measure Ω) (θ : ℝ) (U : Ω → ℝ) : ℝ :=
  -θ * Real.log (∫ ω, Real.exp (-U ω / θ) ∂P)

/-- LS, p. 569: for Gaussian continuation utility `U' = a + bε`, `ε ∼ N(0, 1)`,
`−θ log E exp(−U'/θ) = a − b²/(2θ) = E U' − var U'/(2θ)`. -/
theorem tallarini_rs_gaussian {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {θ : ℝ}
    (hθ : θ ≠ 0) (a b : ℝ) :
    tallarini_rs P θ (fun ω => a + b * ε ω) = a - b ^ 2 / (2 * θ) := by
  unfold tallarini_rs
  have e : (fun ω => Real.exp (-(a + b * ε ω) / θ)) =
      fun ω => Real.exp (-a / θ + (-b / θ) * ε ω) := by
    funext ω; congr 1; ring
  rw [e, lognormal_integral_exp_affine hε, Real.log_exp]
  field_simp
  ring

/-- LS, p. 568: "when `θ = +∞` … (14.7.6) becomes a discounted expected utility recursion":
for Gaussian `U' = a + bε`, `−θ log E exp(−U'/θ) → a = E U'` as `θ → ∞`. -/
theorem tallarini_rs_tendsto {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (a b : ℝ) :
    Tendsto (fun θ => tallarini_rs P θ (fun ω => a + b * ε ω)) atTop (𝓝 a) := by
  have h : Tendsto (fun θ : ℝ => a - b ^ 2 / (2 * θ)) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with θ hθ
  exact (tallarini_rs_gaussian hε hθ.ne' a b).symm

/-- LS, (14.7.7)–(14.7.9), pp. 568: for random-walk consumption `c' = µ + c + σ_cε`, the linear
value function `U = k₀ + k₁c` with `k₁ = 1/(1−β)` and `k₀ = β/(1−β)²(µ − σ_c²/(2θ(1−β)))`
solves the Bellman equation (14.7.8) for every `c`. -/
theorem eq_14_7_9 {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β θ : ℝ} (hβ : β ≠ 1)
    (hθ : θ ≠ 0) (μ σ c : ℝ) :
    let k₀ := β / (1 - β) ^ 2 * (μ - σ ^ 2 / (2 * θ * (1 - β)))
    let k₁ := 1 / (1 - β)
    k₀ + k₁ * c = c - β * θ * Real.log (∫ ω, Real.exp (-(k₀ + k₁ * (μ + c + σ * ε ω)) / θ) ∂P)
    := by
  intro k₀ k₁
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h := tallarini_rs_gaussian hε hθ (k₀ + k₁ * (μ + c)) (k₁ * σ)
  unfold tallarini_rs at h
  have e : (fun ω => Real.exp (-(k₀ + k₁ * (μ + c + σ * ε ω)) / θ)) =
      fun ω => Real.exp (-(k₀ + k₁ * (μ + c) + k₁ * σ * ε ω) / θ) := by
    funext ω; congr 2; ring
  rw [e]
  have h' : θ * Real.log (∫ ω, Real.exp (-(k₀ + k₁ * (μ + c) + k₁ * σ * ε ω) / θ) ∂P) =
      -(k₀ + k₁ * (μ + c) - (k₁ * σ) ^ 2 / (2 * θ)) := by linarith
  rw [mul_assoc, h']
  simp only [k₀, k₁]
  field_simp
  ring

/-- LS, (14.7.8), p. 568: the linear solution is unique: if `U = k₀ + k₁c` solves (14.7.8) for
every `c`, then `k₁ = 1/(1−β)` and `k₀ = β/(1−β)²(µ − σ_c²/(2θ(1−β)))`. -/
theorem tallarini_linear_unique {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β θ : ℝ}
    (hβ : β ≠ 1) (hθ : θ ≠ 0) (μ σ k₀ k₁ : ℝ)
    (h : ∀ c, k₀ + k₁ * c =
      c - β * θ * Real.log (∫ ω, Real.exp (-(k₀ + k₁ * (μ + c + σ * ε ω)) / θ) ∂P)) :
    k₁ = 1 / (1 - β) ∧ k₀ = β / (1 - β) ^ 2 * (μ - σ ^ 2 / (2 * θ * (1 - β))) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have key : ∀ c, k₀ + k₁ * c = c + β * (k₀ + k₁ * (μ + c) - (k₁ * σ) ^ 2 / (2 * θ)) := by
    intro c
    have hg := tallarini_rs_gaussian hε hθ (k₀ + k₁ * (μ + c)) (k₁ * σ)
    unfold tallarini_rs at hg
    have e : (fun ω => Real.exp (-(k₀ + k₁ * (μ + c + σ * ε ω)) / θ)) =
        fun ω => Real.exp (-(k₀ + k₁ * (μ + c) + k₁ * σ * ε ω) / θ) := by
      funext ω; congr 2; ring
    beta_reduce at hg
    have hb := congrArg (fun z => β * z) hg
    rw [h c, e]
    linarith
  have hk₁ : k₁ = 1 / (1 - β) := by
    have := key 1
    have := key 0
    field_simp
    linarith
  refine ⟨hk₁, ?_⟩
  have := key 0
  rw [hk₁] at this
  field_simp at this ⊢
  linear_combination this

/-- LS, (14.7.10), p. 569: for conditionally Gaussian `U' = a + bε`, the risk-sensitive
recursion is `U = c + βE U' − (β/(2θ)) var U'`. -/
theorem eq_14_7_10 [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    {θ : ℝ} (hθ : θ ≠ 0) (β c a b : ℝ) :
    c + β * tallarini_rs P θ (fun ω => a + b * ε ω) =
      c + β * (∫ ω, a + b * ε ω ∂P) - β / (2 * θ) * Var[fun ω => a + b * ε ω; P] := by
  have hY := lognormal_hasLaw_affine hε a b
  rw [tallarini_rs_gaussian hε hθ, hY.integral_eq, integral_id_gaussianReal, hY.variance_eq,
    variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
  ring

/-- LS, (14.7.11), p. 569: eliminating `θ` by (14.7.5), `−β/(2θ) = β(1−γ)(1−β)/2`. -/
theorem eq_14_7_11 {β γ : ℝ} (hβ : β ≠ 1) (hγ : γ ≠ 1) :
    -(β / (2 * tallarini_theta β γ)) = β * (1 - γ) * (1 - β) / 2 := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h2 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  unfold tallarini_theta
  field_simp

/-- LS, (14.7.12)–(14.7.13), pp. 570–571: `exp(−θ^{−1}U) = exp((1−β)(1−γ)U)` with `θ` from
(14.7.5), so the two forms of the discount factor agree. -/
theorem eq_14_7_13 {β γ : ℝ} (hβ : β ≠ 1) (hγ : γ ≠ 1) (U : ℝ) :
    Real.exp (-(tallarini_theta β γ)⁻¹ * U) = Real.exp ((1 - β) * (1 - γ) * U) := by
  rw [← tallarini_inv_theta hβ hγ]
  congr 1
  ring

/-- LS, (14.7.14), p. 571: with `U' = k₀ + k₁(µ + c + σ_cε)`, `k₁ = 1/(1−β)`, the likelihood
ratio `exp((1−β)(1−γ)U')/E exp((1−β)(1−γ)U')` is `exp(wε − w²/2)` with `w = σ_c(1−γ)`. -/
theorem eq_14_7_14 {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β : ℝ} (hβ : β ≠ 1)
    (γ μ σ c k₀ : ℝ) (x : ℝ) :
    Real.exp ((1 - β) * (1 - γ) * (k₀ + 1 / (1 - β) * (μ + c + σ * x))) /
        ∫ ω, Real.exp ((1 - β) * (1 - γ) * (k₀ + 1 / (1 - β) * (μ + c + σ * ε ω))) ∂P =
      lognormal_lr (σ * (1 - γ)) x := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  set A := (1 - β) * (1 - γ) * k₀ + (1 - γ) * (μ + c)
  have e : ∀ y, (1 - β) * (1 - γ) * (k₀ + 1 / (1 - β) * (μ + c + σ * y)) =
      A + σ * (1 - γ) * y := by
    intro y; simp only [A]; field_simp; ring
  simp only [e]
  rw [lognormal_integral_exp_affine hε, ← Real.exp_sub, lognormal_lr]
  congr 1
  ring

/-- LS, (14.7.15)–(14.7.16), p. 571: `w = −σ_c/(θ(1−β)) = σ_c(1−γ)`. -/
theorem eq_14_7_16 {β γ : ℝ} (hβ : β ≠ 1) (hγ : γ ≠ 1) (σ : ℝ) :
    -σ / (tallarini_theta β γ * (1 - β)) = σ * (1 - γ) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h2 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  unfold tallarini_theta
  field_simp

/-- LS, (14.7.17)–(14.7.18), p. 571: the discount factor
`m = β exp(−(c' − c)) g(ε) = β exp(−(µ + σ_cε) + σ_c(1−γ)ε − σ_c²(1−γ)²/2)`
`= β exp(−µ − γσ_cε − σ_c²(1−γ)²/2)`. -/
theorem eq_14_7_17 (β γ μ σ e : ℝ) :
    β * Real.exp (-(μ + σ * e)) * lognormal_lr (σ * (1 - γ)) e =
        β * Real.exp (-(μ + σ * e - σ * (1 - γ) * e + σ ^ 2 * (1 - γ) ^ 2 / 2)) ∧
      β * Real.exp (-(μ + σ * e)) * lognormal_lr (σ * (1 - γ)) e =
        β * Real.exp (-μ - γ * σ * e - σ ^ 2 * (1 - γ) ^ 2 / 2) := by
  unfold lognormal_lr
  rw [mul_assoc, ← Real.exp_add]
  constructor <;> (congr 2; ring)

/-- LS, (14.7.18), p. 571: `log m ∼ N(log β − µ − σ_c²(1−γ)²/2, γ²σ_c²)`. -/
theorem eq_14_7_18 {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β : ℝ} (hβ : 0 < β)
    (γ μ σ : ℝ) :
    (∀ ω, Real.log (β * Real.exp (-μ - γ * σ * ε ω - σ ^ 2 * (1 - γ) ^ 2 / 2)) =
      (Real.log β - μ - σ ^ 2 * (1 - γ) ^ 2 / 2) + (-γ * σ) * ε ω) ∧
    HasLaw (fun ω => (Real.log β - μ - σ ^ 2 * (1 - γ) ^ 2 / 2) + (-γ * σ) * ε ω)
      (gaussianReal (Real.log β - μ - σ ^ 2 * (1 - γ) ^ 2 / 2)
        ((-γ * σ) ^ 2).toNNReal) P :=
  ⟨fun ω => by rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]; ring,
    lognormal_hasLaw_affine hε _ _⟩

/-- LS, (14.7.19), p. 571: `E m = β exp(−µ + σ_c²(2γ − 1)/2)`. -/
theorem eq_14_7_19 {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (β γ μ σ : ℝ) :
    ∫ ω, β * Real.exp (-μ - γ * σ * ε ω - σ ^ 2 * (1 - γ) ^ 2 / 2) ∂P =
      β * Real.exp (-μ + σ ^ 2 * (2 * γ - 1) / 2) := by
  rw [integral_const_mul]
  have e : (fun ω => Real.exp (-μ - γ * σ * ε ω - σ ^ 2 * (1 - γ) ^ 2 / 2)) =
      fun ω => Real.exp ((-μ - σ ^ 2 * (1 - γ) ^ 2 / 2) + (-γ * σ) * ε ω) := by
    funext ω; congr 1; ring
  rw [e, lognormal_integral_exp_affine hε]
  congr 2
  ring

/-- LS, (14.7.20), p. 571: `σ(m)/E(m) = (exp(σ_c²γ²) − 1)^{1/2}`. -/
theorem eq_14_7_20 [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    {β : ℝ} (hβ : 0 < β) (γ μ σ : ℝ) :
    Real.sqrt Var[fun ω => β * Real.exp (-μ - γ * σ * ε ω - σ ^ 2 * (1 - γ) ^ 2 / 2); P] /
        ∫ ω, β * Real.exp (-μ - γ * σ * ε ω - σ ^ 2 * (1 - γ) ^ 2 / 2) ∂P =
      Real.sqrt (Real.exp (σ ^ 2 * γ ^ 2) - 1) := by
  have hY := (eq_14_7_18 hε hβ γ μ σ).2
  have e : (fun ω => β * Real.exp (-μ - γ * σ * ε ω - σ ^ 2 * (1 - γ) ^ 2 / 2)) =
      fun ω => Real.exp ((Real.log β - μ - σ ^ 2 * (1 - γ) ^ 2 / 2) + (-γ * σ) * ε ω) := by
    funext ω
    rw [show (Real.log β - μ - σ ^ 2 * (1 - γ) ^ 2 / 2) + (-γ * σ) * ε ω =
      Real.log β + (-μ - γ * σ * ε ω - σ ^ 2 * (1 - γ) ^ 2 / 2) by ring, Real.exp_add,
      Real.exp_log hβ]
  rw [e, lognormal_std hY]
  have hpos : 0 < ∫ ω, Real.exp ((Real.log β - μ - σ ^ 2 * (1 - γ) ^ 2 / 2) +
      (-γ * σ) * ε ω) ∂P := by
    rw [lognormal_integral_exp_affine hε]; exact Real.exp_pos _
  have hc : ∀ a s : ℝ, a ≠ 0 → a * s / a = s := fun a s ha => by field_simp
  rw [hc _ _ hpos.ne']
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  exact congrArg (fun z => Real.sqrt (Real.exp z - 1))
    (show ((-γ * σ) ^ 2 : ℝ) = σ ^ 2 * γ ^ 2 by ring)

/-- LS, (14.7.21)–(14.7.22), p. 573: with `β = e^{−ρ}`,
`β exp(−µ − γσ_cε − σ_c²(1−γ)²/2) = exp(−r − ½σ_c²γ² − σ_cγε)` where
`r = ρ + µ − ½σ_c²(2γ − 1)`. -/
theorem eq_14_7_21 (ρ γ μ σ e : ℝ) :
    Real.exp (-ρ) * Real.exp (-μ - γ * σ * e - σ ^ 2 * (1 - γ) ^ 2 / 2) =
      Real.exp (-(ρ + μ - σ ^ 2 * (2 * γ - 1) / 2) - σ ^ 2 * γ ^ 2 / 2 - σ * γ * e) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- LS, (14.7.22), p. 573: `r` is the risk-free rate: `E m = exp(−r)`. -/
theorem eq_14_7_22 {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (ρ γ μ σ : ℝ) :
    ∫ ω, Real.exp (-ρ) * Real.exp (-μ - γ * σ * ε ω - σ ^ 2 * (1 - γ) ^ 2 / 2) ∂P =
      Real.exp (-(ρ + μ - σ ^ 2 * (2 * γ - 1) / 2)) := by
  rw [eq_14_7_19 hε, ← Real.exp_add]
  congr 1
  ring

/-- LS, (14.7.23), fn. 22, p. 573: with `w = σ_c(1−γ)`,
`m = exp(−r − ½σ_c²γ² − σ_cε + wε)`, and `σ_c − w = σ_cγ`. -/
theorem eq_14_7_23 (r γ σ e : ℝ) :
    Real.exp (-r - σ ^ 2 * γ ^ 2 / 2 - σ * γ * e) =
        Real.exp (-r - σ ^ 2 * γ ^ 2 / 2 - σ * e + σ * (1 - γ) * e) ∧
      σ - σ * (1 - γ) = σ * γ :=
  ⟨by congr 1; ring, by ring⟩

/-- LS, p. 573: "variations in `γ` have a very small effect on `r_t`": Tallarini's short rate
`r = ρ + µ − ½σ_c²(2γ − 1)` moves by `−σ_c²` per unit of `γ`, against `µ − σ_c²γ` per unit for
the CRRA rate (14.6.9) at `γ`. -/
theorem tallarini_rate_slope (ρ μ σ γ₁ γ₂ : ℝ) :
    (ρ + μ - σ ^ 2 * (2 * γ₂ - 1) / 2) - (ρ + μ - σ ^ 2 * (2 * γ₁ - 1) / 2) =
        -σ ^ 2 * (γ₂ - γ₁) ∧
      HasDerivAt (fun γ => ρ + γ * μ - σ ^ 2 * γ ^ 2 / 2) (μ - σ ^ 2 * γ₁) γ₁ := by
  refine ⟨by ring, ?_⟩
  have h1 : HasDerivAt (fun γ : ℝ => γ * μ) μ γ₁ := by
    simpa using (hasDerivAt_id γ₁).mul_const μ
  have h2 : HasDerivAt (fun γ : ℝ => σ ^ 2 * γ ^ 2 / 2) (σ ^ 2 * γ₁) γ₁ := by
    have := ((hasDerivAt_pow 2 γ₁).const_mul (σ ^ 2)).div_const 2
    convert this using 1
    norm_num
    ring
  exact (h1.const_add ρ).sub h2

/-- LS, (14.7.24), p. 574: under the twisted density `N(w, 1)`, `c' − c = µ + σ_cε̂` has law
`N(µ + σ_cw, σ_c²)`: the twisted model is `c' − c = (µ + σ_cw) + σ_cε̂`, `ε̂ ∼ N(0, 1)`. -/
theorem eq_14_7_24 (w μ σ : ℝ) :
    HasLaw (fun x : ℝ => μ + σ * x) (gaussianReal (μ + σ * w) (σ ^ 2).toNNReal)
      ((gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (lognormal_lr w x)) := by
  rw [lognormal_twist]
  have hε : HasLaw (fun x : ℝ => x - w) (gaussianReal 0 1) (gaussianReal w 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_sub_const, sub_self]
  have := lognormal_hasLaw_affine hε (μ + σ * w) σ
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- LS, (14.7.25), p. 574: the twisted Euler equation: the expectation under the twisted
density `N(w, 1)` of `β(C/C')R` equals the expectation under `N(0, 1)` of `mR` with Tallarini's
`m = β(C/C')g`. -/
theorem eq_14_7_25 (β μ σ w : ℝ) (R : ℝ → ℝ) :
    ∫ x, β * Real.exp (-(μ + σ * x)) * R x ∂(gaussianReal w 1) =
      ∫ x, β * Real.exp (-(μ + σ * x)) * lognormal_lr w x * R x ∂(gaussianReal 0 1) := by
  rw [lognormal_integral_twist]
  congr 1
  funext x
  ring

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Timing and persistence of risk: Figures 14.7.1 and 14.7.2

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.7.1, pp. 569–570.

The risk-sensitive recursion (14.7.6), `U_t = c_t − βθ log E_t exp(−U_{t+1}/θ)`, evaluated on
the four three-period plans of Figures 14.7.1–14.7.2 (payoffs `c` above the nodes, every branch
with probability `.5` except the two certain branches of plan D). With `κ = 1/θ`, the operator on
a fair two-point lottery is `trees_T κ x y = −κ⁻¹ log((e^{−κx} + e^{−κy})/2)`; with `θ = +∞` it
is the expectation `(x + y)/2` (`trees_E`).

* `trees_T` is translation invariant and fixes sure outcomes (`trees_T_add`, `trees_T_const`).
* Figure 14.7.1: for `0 < θ < ∞` the consumer strictly prefers early resolution (plan A) to late
  resolution (plan B) (`fig_14_7_1`); with `θ = ∞` he is indifferent (`fig_14_7_1_eu`).
* Figure 14.7.2: for `0 < θ < ∞` he strictly prefers i.i.d. risk (plan C) to persistent risk
  (plan D) (`fig_14_7_2`); with `θ = ∞` he is indifferent (`fig_14_7_2_eu`).
-/

namespace LS.AssetPricingEmpirics

/-- The risk-sensitive operator `−θ log E exp(−U/θ)` (with `κ = 1/θ`) on a fair lottery over
`x` and `y`. -/
noncomputable def trees_T (κ x y : ℝ) : ℝ :=
  -(1 / κ) * Real.log ((Real.exp (-κ * x) + Real.exp (-κ * y)) / 2)

/-- The expected-utility operator (`θ = +∞`) on a fair lottery over `x` and `y`. -/
noncomputable def trees_E (x y : ℝ) : ℝ := (x + y) / 2

/-- A sure outcome is its own risk-sensitive value. -/
theorem trees_T_const {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) : trees_T κ x x = x := by
  unfold trees_T
  rw [add_self_div_two, Real.log_exp]
  field_simp

/-- The risk-sensitive operator is translation invariant: `T(a + x, a + y) = a + T(x, y)`. -/
theorem trees_T_add {κ : ℝ} (hκ : κ ≠ 0) (a x y : ℝ) :
    trees_T κ (a + x) (a + y) = a + trees_T κ x y := by
  unfold trees_T
  have e : (Real.exp (-κ * (a + x)) + Real.exp (-κ * (a + y))) / 2 =
      Real.exp (-κ * a) * ((Real.exp (-κ * x) + Real.exp (-κ * y)) / 2) := by
    rw [mul_add (-κ) a x, mul_add (-κ) a y, Real.exp_add, Real.exp_add]
    ring
  have hpos : 0 < (Real.exp (-κ * x) + Real.exp (-κ * y)) / 2 := by positivity
  rw [e, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  field_simp
  ring

/-- LS, Figure 14.7.1, p. 570: plan A (early resolution) — payoff `1` at `t = 0` and `t = 1`;
at `t = 1` the consumer learns whether `t = 2` pays `2` or `0`. -/
noncomputable def trees_planA (κ β : ℝ) : ℝ :=
  1 + β * trees_T κ (1 + β * trees_T κ 2 2) (1 + β * trees_T κ 0 0)

/-- LS, Figure 14.7.1, p. 570: plan B (late resolution) — the same payoffs, but the coin that
decides between `2` and `0` at `t = 2` is tossed only at `t = 2`. -/
noncomputable def trees_planB (κ β : ℝ) : ℝ :=
  1 + β * trees_T κ (1 + β * trees_T κ 2 0) (1 + β * trees_T κ 2 0)

/-- LS, p. 569 and Figure 14.7.1: when `0 < θ < +∞` (`κ = 1/θ > 0`), the consumer prefers early
resolution of risk: plan A is strictly better than plan B. -/
theorem fig_14_7_1 {κ β : ℝ} (hκ : 0 < κ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    trees_planB κ β < trees_planA κ β := by
  unfold trees_planA trees_planB
  rw [trees_T_const hκ.ne', trees_T_const hκ.ne', trees_T_const hκ.ne']
  have e1 : 1 + β * 2 = 1 + (2 * β) := by ring
  have e2 : (1 : ℝ) + β * 0 = 1 + 0 := by ring
  rw [e1, e2, trees_T_add hκ.ne']
  refine (add_lt_add_iff_left 1).2 (mul_lt_mul_of_pos_left ?_ hβ0)
  refine (add_lt_add_iff_left 1).2 ?_
  -- `T(2β, 0) > β T(2, 0)` by strict concavity of `t ↦ t^β`
  set a := Real.exp (-κ * 2)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≠ 1 := by
    intro h
    have : -κ * 2 = 0 := by rw [← Real.exp_eq_one_iff]; exact h
    linarith
  have hab : Real.exp (-κ * (2 * β)) = a ^ β := by
    rw [Real.rpow_def_of_pos ha0, Real.log_exp]; congr 1; ring
  have hconc := (Real.strictConcaveOn_rpow hβ0 hβ1).2 (Set.mem_Ici.2 ha0.le)
    (Set.mem_Ici.2 zero_le_one) ha1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconc
  unfold trees_T
  rw [hab, mul_zero, Real.exp_zero]
  have hq : 0 < (a + 1) / 2 := by positivity
  have hlt : (a ^ β + 1) / 2 < ((a + 1) / 2) ^ β := by
    have : 1 / 2 * a + 1 / 2 * 1 = (a + 1) / 2 := by ring
    rw [this] at hconc
    linarith
  have hlog : Real.log ((a ^ β + 1) / 2) < β * Real.log ((a + 1) / 2) := by
    rw [← Real.log_rpow hq]
    exact Real.log_lt_log (by positivity) hlt
  have hk : 0 < 1 / κ := by positivity
  nlinarith

/-- LS, p. 569: with `θ = +∞` (expected utility), plans A and B have the same value: the
consumer is indifferent to the timing of the resolution of risk. -/
theorem fig_14_7_1_eu (β : ℝ) :
    1 + β * trees_E (1 + β * trees_E 2 2) (1 + β * trees_E 0 0) =
      1 + β * trees_E (1 + β * trees_E 2 0) (1 + β * trees_E 2 0) := by
  unfold trees_E
  ring

/-- LS, Figure 14.7.2, p. 570: plan C (i.i.d. risk) — at `t = 1` and again at `t = 2` the
payoff is `2` or `1` with independent fair coins. -/
noncomputable def trees_planC (κ β : ℝ) : ℝ :=
  1 + β * trees_T κ (2 + β * trees_T κ 2 1) (1 + β * trees_T κ 2 1)

/-- LS, Figure 14.7.2, p. 570: plan D (persistent risk) — the `t = 1` payoff (`2` or `1`) is
repeated with certainty at `t = 2`. -/
noncomputable def trees_planD (κ β : ℝ) : ℝ :=
  1 + β * trees_T κ (2 + β * trees_T κ 2 2) (1 + β * trees_T κ 1 1)

/-- LS, p. 569 and Figure 14.7.2: when `0 < θ < +∞`, the consumer dislikes persistence of risk:
plan C is strictly better than plan D. -/
theorem fig_14_7_2 {κ β : ℝ} (hκ : 0 < κ) (hβ0 : 0 < β) :
    trees_planD κ β < trees_planC κ β := by
  unfold trees_planC trees_planD
  rw [trees_T_const hκ.ne', trees_T_const hκ.ne']
  have e : ∀ x : ℝ, x + β * trees_T κ 2 1 = β * trees_T κ 2 1 + x := fun x => by ring
  rw [e 2, e 1, trees_T_add hκ.ne']
  refine (add_lt_add_iff_left 1).2 (mul_lt_mul_of_pos_left ?_ hβ0)
  -- `T((1+β)2, (1+β)1) < (1+β) T(2, 1)` by strict convexity of `t ↦ t^{1+β}`
  set s := 1 + β with hs
  have hs1 : 1 < s := by linarith
  have e2 : (2 : ℝ) + β * 2 = s * 2 := by rw [hs]; ring
  have e1 : (1 : ℝ) + β * 1 = s * 1 := by rw [hs]; ring
  rw [e2, e1]
  have hgoal : β * trees_T κ 2 1 + trees_T κ 2 1 = s * trees_T κ 2 1 := by rw [hs]; ring
  rw [hgoal]
  set b := Real.exp (-κ * 2)
  set c := Real.exp (-κ * 1)
  have hb : 0 < b := Real.exp_pos _
  have hc : 0 < c := Real.exp_pos _
  have hbc : b ≠ c := by
    intro h
    have := Real.exp_injective h
    linarith
  have hbs : Real.exp (-κ * (s * 2)) = b ^ s := by
    rw [Real.rpow_def_of_pos hb, Real.log_exp]; congr 1; ring
  have hcs : Real.exp (-κ * (s * 1)) = c ^ s := by
    rw [Real.rpow_def_of_pos hc, Real.log_exp]; congr 1; ring
  have hconv := (strictConvexOn_rpow hs1).2 (Set.mem_Ici.2 hb.le) (Set.mem_Ici.2 hc.le) hbc
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  unfold trees_T
  rw [hbs, hcs]
  have hq : 0 < (b + c) / 2 := by positivity
  have hlt : ((b + c) / 2) ^ s < (b ^ s + c ^ s) / 2 := by
    have : 1 / 2 * b + 1 / 2 * c = (b + c) / 2 := by ring
    rw [this] at hconv
    linarith
  have hlog : s * Real.log ((b + c) / 2) < Real.log ((b ^ s + c ^ s) / 2) := by
    rw [← Real.log_rpow hq]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hq _) hlt
  have hk : 0 < 1 / κ := by positivity
  nlinarith

/-- LS, p. 569: with `θ = +∞`, plans C and D have the same value: the expected-utility consumer
is indifferent to the persistence of risk. -/
theorem fig_14_7_2_eu (β : ℝ) :
    1 + β * trees_E (2 + β * trees_E 2 1) (1 + β * trees_E 2 1) =
      1 + β * trees_E (2 + β * trees_E 2 2) (1 + β * trees_E 1 1) := by
  unfold trees_E
  ring

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Reinterpretation of the utility recursion: robustness

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.8, pp. 575–584.

* §14.8.2, on a finite-state event tree (histories `s^t` are lists, newest first): the joint
  densities `F_{t+1} = f_{t+1}F_t` (14.8.1) (`robust_F`), the likelihood ratio
  `G_{t+1} = g_{t+1}G_t` (14.8.3) (`robust_F`, with `g = f̃/f`), `F̃ = GF` (14.8.2)
  (`eq_14_8_2`), `E[g | s^t] = 1` (`robust_lr_mean_one`), and `G` is a martingale under `F`
  (`eq_14_8_3`).
* §14.8.3, entropy (14.8.4): `ent(g) = ∑ log g · g f` is the Kullback–Leibler divergence of `f̃`
  from `f` (`robust_ent_eq_klDiv`), nonnegative and zero at `g = 1` (`robust_ent_nonneg`,
  `robust_ent_one`); for Gaussian twists `ent(exp(wε − w²/2)) = w²/2`
  (`robust_ent_gaussian`).
* §14.8.4: the minimisation (14.8.5) over likelihood ratios has value
  `T(Z) = −θ log E exp(−Z/θ)` (14.8.7) (`eq_14_8_7`, from Miao's
  `Miao.RecursiveUtility.aa_multiplier_isLeast`), attained at (14.8.6) (`eq_14_8_6`); the bound of
  fn. 27 (`robust_fn27`); as `θ → ∞`, `T(Z) → E Z` (`robust_theta_infinity`); for Gaussian
  `Z = a + bε` the minimiser is the twist with `w = −b/θ` and the value is `a − b²/(2θ)`
  (`robust_gaussian_minimiser`, `robust_gaussian_value`).
* §14.8.5: the multiplier recursion `W = c + βT(W')` is (14.8.8), identical with (14.7.6)
  (`eq_14_8_8`); `γ = 1 + θ^{−1}/(1−β)` (p. 580, `robust_gamma_of_theta`).
* §14.8.6: `E_t g = 1` and `std_t(g) = (exp(w²) − 1)^{1/2}` (14.8.10) (`eq_14_8_10`), which is
  `(exp((γ−1)²σ_c²) − 1)^{1/2}` for `w = (1−γ)σ_c` (fn. 30, `robust_fn30`).
* §14.8.7: the worst-case model (14.8.11) is the twisted model, consumption growth `N(µ + σ_cw,
  σ_c²)` (`eq_14_8_11`); at `γ = 1` (`w = 0`) it is the approximating model, so the two models
  coincide (`robust_w_zero`).

The general (measure-theoretic) minimisation (14.8.5) is formalised for finite state spaces;
the Gaussian case is proved directly.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Filter Topology Miao.RecursiveUtility

variable {S : Type*} [Fintype S]

/-- LS, (14.8.1)/(14.8.3), p. 576: the product `F_t(s^t) = ∏ f_{k}(s_k | s^{k−1})` along a
history (a list, newest first); with `f` a conditional density it is the joint density, with
`f = g` a ratio of conditional densities it is the likelihood ratio `G_t`. -/
def robust_F (f : List S → S → ℝ) : List S → ℝ
  | [] => 1
  | s :: h => f h s * robust_F f h

omit [Fintype S] in
/-- LS, (14.8.2), p. 576: with `g = f̃/f` (and `f > 0`), the likelihood ratio `G_t` of the joint
densities satisfies `F̃_t = G_t F_t`. -/
theorem eq_14_8_2 {f ft : List S → S → ℝ} (hf : ∀ h s, f h s ≠ 0) (h : List S) :
    robust_F ft h = robust_F (fun h s => ft h s / f h s) h * robust_F f h := by
  induction h with
  | nil => simp [robust_F]
  | cons s h ih =>
    simp only [robust_F]
    rw [ih]
    field_simp [hf h s]

/-- LS, p. 576: because `g = f̃/f` is a likelihood ratio, its conditional expectation under `f`
is one: `∑_s g(s | s^t) f(s | s^t) = 1`. -/
theorem robust_lr_mean_one {f ft : List S → S → ℝ} (hf : ∀ h s, f h s ≠ 0)
    (hft : ∀ h, ∑ s, ft h s = 1) (h : List S) :
    ∑ s, ft h s / f h s * f h s = 1 := by
  rw [← hft h]
  exact Finset.sum_congr rfl fun s _ => div_mul_cancel₀ _ (hf h s)

/-- LS, (14.8.3), p. 576: under `F`, the likelihood ratio is a martingale:
`E[G_{t+1} | s^t] = ∑_s f(s | s^t) G_{t+1}(s :: s^t) = G_t(s^t)`. -/
theorem eq_14_8_3 {f ft : List S → S → ℝ} (hf : ∀ h s, f h s ≠ 0)
    (hft : ∀ h, ∑ s, ft h s = 1) (h : List S) :
    ∑ s, f h s * robust_F (fun h s => ft h s / f h s) (s :: h) =
      robust_F (fun h s => ft h s / f h s) h := by
  simp only [robust_F]
  have e : ∀ s, f h s * (ft h s / f h s * robust_F (fun h s => ft h s / f h s) h) =
      (ft h s / f h s * f h s) * robust_F (fun h s => ft h s / f h s) h := fun s => by ring
  simp only [e]
  rw [← Finset.sum_mul, robust_lr_mean_one hf hft h, one_mul]

/-- LS, (14.8.4), p. 577: the relative entropy `ent(g) = ∑ log g · g f`. -/
noncomputable def robust_ent (p g : S → ℝ) : ℝ := ∑ s, Real.log (g s) * g s * p s

/-- LS, (14.8.4), p. 577: `ent(g)` is the Kullback–Leibler divergence of `f̃ = gf` from `f`. -/
theorem robust_ent_eq_klDiv {p : S → ℝ} (hp : ∀ s, 0 < p s) (g : S → ℝ) :
    robust_ent p g = SS.klDiv (fun s => g s * p s) p := by
  unfold robust_ent SS.klDiv
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_div_cancel_right₀ _ (hp s).ne']
  ring

/-- LS, p. 577: entropy is nonnegative. -/
theorem robust_ent_nonneg {p g : S → ℝ} (hp : SS.IsDistribution p) (hpos : ∀ s, 0 < p s)
    (hg : ∀ s, 0 ≤ g s) (hgp : ∑ s, g s * p s = 1) : 0 ≤ robust_ent p g := by
  have hq : SS.IsDistribution (fun s => g s * p s) :=
    ⟨fun s => mul_nonneg (hg s) (hp.nonneg s), hgp⟩
  have h := SS.sum_mul_sub_klDiv_le hp hq (fun s hs => by simp [hs]) (fun _ => 0)
  simp only [zero_mul, Finset.sum_const_zero, zero_sub, Real.exp_zero, one_mul,
    hp.sum_eq_one, Real.log_one] at h
  rw [robust_ent_eq_klDiv hpos]
  linarith

/-- LS, p. 577: entropy is zero at `g = 1` (`f̃ = f`). -/
theorem robust_ent_one (p : S → ℝ) : robust_ent p (fun _ => 1) = 0 := by
  simp [robust_ent]

/-- LS, (14.8.5) and (14.8.7), p. 578: for `θ > 0` and a full-support distribution `p`,
`T(Z) = min_{g ≥ 0, E g = 1} ∑ (Z + θ log g) g p = −θ log E exp(−Z/θ)`, the minimum attained. -/
theorem eq_14_8_7 {θ : ℝ} (hθ : 0 < θ) {p : S → ℝ} (hp : SS.IsDistribution p)
    (hpos : ∀ s, 0 < p s) (Z : S → ℝ) :
    IsLeast {v | ∃ g : S → ℝ, (∀ s, 0 ≤ g s) ∧ ∑ s, g s * p s = 1 ∧
        v = ∑ s, (Z s + θ * Real.log (g s)) * g s * p s}
      (-θ * Real.log (∑ s, p s * Real.exp (-Z s / θ))) := by
  have key := aa_multiplier_isLeast hθ hp Z
  have hset : {v | ∃ g : S → ℝ, (∀ s, 0 ≤ g s) ∧ ∑ s, g s * p s = 1 ∧
        v = ∑ s, (Z s + θ * Real.log (g s)) * g s * p s} =
      {y | ∃ q, SS.IsDistribution q ∧ SS.AbsCont q p ∧ y = aa_E q Z + θ * SS.klDiv q p} := by
    ext v
    constructor
    · rintro ⟨g, hg, hgp, rfl⟩
      refine ⟨fun s => g s * p s, ⟨fun s => mul_nonneg (hg s) (hp.nonneg s), hgp⟩,
        fun s hs => by simp [hs], ?_⟩
      rw [← robust_ent_eq_klDiv hpos]
      simp only [aa_E, robust_ent, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    · rintro ⟨q, hq, -, rfl⟩
      refine ⟨fun s => q s / p s, fun s => div_nonneg (hq.nonneg s) (hpos s).le, ?_, ?_⟩
      · rw [← hq.sum_eq_one]
        exact Finset.sum_congr rfl fun s _ => div_mul_cancel₀ _ (hpos s).ne'
      · have hk : (fun s => q s / p s * p s) = q :=
          funext fun s => div_mul_cancel₀ _ (hpos s).ne'
        rw [← hk, ← robust_ent_eq_klDiv hpos]
        simp only [aa_E, robust_ent, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by
          have hps := (hpos s).ne'
          field_simp
  rw [hset]
  exact key

/-- LS, (14.8.6), p. 578: the minimiser `ĝ = exp(−Z/θ)/E exp(−Z/θ)` is a likelihood ratio and
attains the value (14.8.7). -/
theorem eq_14_8_6 {θ : ℝ} (hθ : 0 < θ) {p : S → ℝ} (hp : SS.IsDistribution p)
    (hpos : ∀ s, 0 < p s) (Z : S → ℝ) :
    let D := ∑ s, p s * Real.exp (-Z s / θ)
    let ĝ := fun s => Real.exp (-Z s / θ) / D
    (∀ s, 0 ≤ ĝ s) ∧ ∑ s, ĝ s * p s = 1 ∧
      ∑ s, (Z s + θ * Real.log (ĝ s)) * ĝ s * p s = -θ * Real.log D := by
  intro D ĝ
  have hD : 0 < D := by
    obtain ⟨s⟩ : Nonempty S := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := hp.sum_eq_one
      simp at this
    exact lt_of_lt_of_le (mul_pos (hpos s) (Real.exp_pos _))
      (Finset.single_le_sum (f := fun s => p s * Real.exp (-Z s / θ))
        (fun t _ => mul_nonneg (hpos t).le (Real.exp_pos _).le) (Finset.mem_univ s))
  have hsum : ∑ s, ĝ s * p s = 1 := by
    simp only [ĝ]
    rw [show (∑ s, Real.exp (-Z s / θ) / D * p s) = (∑ s, p s * Real.exp (-Z s / θ)) / D by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring]
    exact div_self hD.ne'
  refine ⟨fun s => div_nonneg (Real.exp_pos _).le hD.le, hsum, ?_⟩
  have e : ∀ s, (Z s + θ * Real.log (ĝ s)) * ĝ s * p s = (-θ * Real.log D) * (ĝ s * p s) := by
    intro s
    simp only [ĝ]
    rw [Real.log_div (Real.exp_pos _).ne' hD.ne', Real.log_exp]
    field_simp
    ring
  simp only [e]
  rw [← Finset.mul_sum, hsum, mul_one]

/-- LS, fn. 27, p. 578: for every likelihood ratio `g`, `∑ Z g p ≥ T(Z) − θ ent(g)`. -/
theorem robust_fn27 {θ : ℝ} (hθ : 0 < θ) {p : S → ℝ} (hp : SS.IsDistribution p)
    (hpos : ∀ s, 0 < p s) (Z g : S → ℝ) (hg : ∀ s, 0 ≤ g s) (hgp : ∑ s, g s * p s = 1) :
    -θ * Real.log (∑ s, p s * Real.exp (-Z s / θ)) - θ * robust_ent p g ≤
      ∑ s, Z s * g s * p s := by
  have h := (eq_14_8_7 hθ hp hpos Z).2 ⟨g, hg, hgp, rfl⟩
  have e : ∑ s, (Z s + θ * Real.log (g s)) * g s * p s =
      ∑ s, Z s * g s * p s + θ * robust_ent p g := by
    simp only [robust_ent, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e] at h
  linarith

/-- LS, p. 579: "when `θ = +∞`, `T(Z) = ∫ Zφ`": `T(Z) → E Z` as `θ → ∞` (Miao's
`aa_riskSensitive_tendsto`). -/
theorem robust_theta_infinity {p : S → ℝ} (hp : SS.IsDistribution p) (Z : S → ℝ) :
    Tendsto (fun θ => -θ * Real.log (∑ s, p s * Real.exp (-Z s / θ))) atTop
      (𝓝 (∑ s, p s * Z s)) :=
  aa_riskSensitive_tendsto hp Z

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, (14.8.6), p. 578, Gaussian case: for `Z = a + bε`, `ε ∼ N(0, 1)`, the minimising
likelihood ratio is the twist `exp(wε − w²/2)` with `w = −b/θ`. -/
theorem robust_gaussian_minimiser {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {θ : ℝ}
    (hθ : θ ≠ 0) (a b x : ℝ) :
    Real.exp (-(a + b * x) / θ) / ∫ ω, Real.exp (-(a + b * ε ω) / θ) ∂P =
      lognormal_lr (-b / θ) x := by
  have e : (fun ω => Real.exp (-(a + b * ε ω) / θ)) =
      fun ω => Real.exp (-a / θ + (-b / θ) * ε ω) := by
    funext ω; congr 1; ring
  rw [e, lognormal_integral_exp_affine hε, ← Real.exp_sub, lognormal_lr]
  congr 1
  field_simp
  ring

/-- `∫ (c + d x) dN(w, 1) = c + d w`. -/
theorem robust_integral_affine_gaussian (w c d : ℝ) :
    ∫ x, (c + d * x) ∂(gaussianReal w 1) = c + d * w := by
  have hint : Integrable (fun x : ℝ => d * x) (gaussianReal w 1) :=
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal' (μ := w) (v := 1) 1
      ENNReal.one_ne_top)).const_mul d
  rw [integral_add (integrable_const _) hint, integral_const_mul, integral_const,
    integral_id_gaussianReal]
  simp

/-- LS, (14.8.4), p. 577, Gaussian case: `ent(exp(wε − w²/2)) = w²/2`. -/
theorem robust_ent_gaussian (w : ℝ) :
    ∫ x, Real.log (lognormal_lr w x) * lognormal_lr w x ∂(gaussianReal 0 1) = w ^ 2 / 2 := by
  have e : (fun x => Real.log (lognormal_lr w x) * lognormal_lr w x) =
      fun x => lognormal_lr w x * (-(w ^ 2 / 2) + w * x) := by
    funext x
    rw [lognormal_lr, Real.log_exp, mul_comm]
    ring
  rw [e, ← lognormal_integral_twist w (fun x => -(w ^ 2 / 2) + w * x),
    robust_integral_affine_gaussian]
  ring

/-- LS, (14.8.5)–(14.8.7), p. 578, Gaussian case: for `Z = a + bε`, the minimiser
`ĝ = exp(wε − w²/2)`, `w = −b/θ`, attains `E[Zĝ] + θ ent(ĝ) = a − b²/(2θ) = T(Z)`. -/
theorem robust_gaussian_value {θ : ℝ} (hθ : θ ≠ 0) (a b : ℝ) :
    ∫ x, (a + b * x) * lognormal_lr (-b / θ) x ∂(gaussianReal 0 1) +
        θ * ∫ x, Real.log (lognormal_lr (-b / θ) x) * lognormal_lr (-b / θ) x
          ∂(gaussianReal 0 1) = a - b ^ 2 / (2 * θ) ∧
      tallarini_rs (gaussianReal 0 1) θ (fun x => a + b * x) = a - b ^ 2 / (2 * θ) := by
  refine ⟨?_, tallarini_rs_gaussian HasLaw.id hθ a b⟩
  have e : (fun x => (a + b * x) * lognormal_lr (-b / θ) x) =
      fun x => lognormal_lr (-b / θ) x * (a + b * x) := by
    funext x; ring
  rw [robust_ent_gaussian, e, ← lognormal_integral_twist (-b / θ) (fun x => a + b * x),
    robust_integral_affine_gaussian]
  field_simp
  ring

/-- LS, (14.8.8), p. 579: the multiplier recursion `W = c + βT(W')` is the risk-sensitive
recursion `W = c − βθ log E exp(−W'/θ)` (14.7.6). -/
theorem eq_14_8_8 (P : Measure Ω) (c β θ : ℝ) (W : Ω → ℝ) :
    c + β * tallarini_rs P θ W = c - β * θ * Real.log (∫ ω, Real.exp (-W ω / θ) ∂P) := by
  unfold tallarini_rs
  ring

/-- LS, p. 580: with `θ = −1/((1−β)(1−γ))` (14.7.5), `γ = 1 + θ^{−1}/(1−β)`, and conversely. -/
theorem robust_gamma_of_theta {β γ θ : ℝ} (hβ : β ≠ 1) (hθ : θ ≠ 0) :
    θ = tallarini_theta β γ ↔ γ = 1 + θ⁻¹ / (1 - β) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  unfold tallarini_theta
  constructor
  · intro h
    have hγ : (1 - γ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, div_zero] at h
      exact hθ h
    rw [h]
    field_simp
    ring
  · intro h
    rw [h]
    field_simp
    ring

/-- LS, (14.8.10), p. 581: the likelihood ratio `g = exp(wε − w²/2)` has `E_t g = 1` and
`std_t(g) = (exp(w²) − 1)^{1/2}` (`≈ |w|`, `lognormal_sqrt_approx`). -/
theorem eq_14_8_10 [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    (w : ℝ) :
    ∫ ω, lognormal_lr w (ε ω) ∂P = 1 ∧
      Real.sqrt Var[fun ω => lognormal_lr w (ε ω); P] = Real.sqrt (Real.exp (w ^ 2) - 1) := by
  have e : (fun ω => lognormal_lr w (ε ω)) = fun ω => Real.exp (-(w ^ 2 / 2) + w * ε ω) := by
    funext ω; rw [lognormal_lr]; congr 1; ring
  have hmean : ∫ ω, Real.exp (-(w ^ 2 / 2) + w * ε ω) ∂P = 1 := by
    rw [lognormal_integral_exp_affine hε]
    simp
  refine ⟨by rw [e, hmean], ?_⟩
  rw [e, lognormal_std (lognormal_hasLaw_affine hε _ _), hmean, one_mul,
    Real.coe_toNNReal _ (sq_nonneg _)]

/-- LS, fn. 30, p. 581: with `w = (1 − γ)σ_c`, `std(g) = (exp((γ − 1)²σ_c²) − 1)^{1/2}`. -/
theorem robust_fn30 [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    (γ σ : ℝ) :
    Real.sqrt Var[fun ω => lognormal_lr ((1 - γ) * σ) (ε ω); P] =
      Real.sqrt (Real.exp ((γ - 1) ^ 2 * σ ^ 2) - 1) := by
  rw [(eq_14_8_10 hε _).2]
  congr 3
  ring

/-- LS, (14.8.11), p. 582: the worst-case model is the twisted model: under the minimising
likelihood ratio with `w = σ_c(1 − γ)`, consumption growth `µ + σ_cε` is `N(µ + σ_cw, σ_c²)`. -/
theorem eq_14_8_11 (γ μ σ : ℝ) :
    HasLaw (fun x : ℝ => μ + σ * x) (gaussianReal (μ + σ * (σ * (1 - γ))) (σ ^ 2).toNNReal)
      ((gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (lognormal_lr (σ * (1 - γ)) x)) :=
  eq_14_7_24 _ μ σ

/-- LS, pp. 582–583: at `γ = 1` (`θ = +∞`), `w = 0` and the worst-case model is the
approximating model: the twisted law is `N(0, 1)` itself, so the two models cannot be
distinguished. -/
theorem robust_w_zero (σ : ℝ) :
    σ * (1 - 1) = 0 ∧
      (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (lognormal_lr 0 x)) =
        gaussianReal 0 1 :=
  ⟨by ring, lognormal_twist 0⟩

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Costs of aggregate fluctuations

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.9, pp. 584–587.

* (14.9.1): `E exp(µ + σ_cε) = exp(µ + σ_c²/2)`, so the deterministic process growing at
  `µ + σ_c²/2` has the same expected growth (`eq_14_9_1`).
* (14.9.2): with `θ^{−1} = −(1−γ)(1−β)` the risk-sensitive value (14.7.9) is
  `U = β/(1−β)²(µ + σ_c²(1−γ)/2) + c/(1−β)` (`eq_14_9_2`); for the deterministic process it is
  `β/(1−β)²(µ + σ_c²/2) + c^d/(1−β)` (`fluct_deterministic_value`).
* (14.9.3): equating the two values, `c₀ − c₀^d = β/(1−β) · γσ_c²/2`, proportional to `γ`
  (`eq_14_9_3`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, (14.9.1), p. 585: `E exp(µ + σ_cε) = exp(µ + σ_c²/2)`. -/
theorem eq_14_9_1 {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (μ σ : ℝ) :
    ∫ ω, Real.exp (μ + σ * ε ω) ∂P = Real.exp (μ + σ ^ 2 / 2) :=
  lognormal_integral_exp_affine hε μ σ

/-- LS, (14.9.2), p. 585: with `θ` from (14.7.5) the constant of (14.7.9) is
`β/(1−β)²(µ + σ_c²(1−γ)/2)`. -/
theorem eq_14_9_2 {β γ : ℝ} (hβ : β ≠ 1) (hγ : γ ≠ 1) (μ σ : ℝ) :
    β / (1 - β) ^ 2 * (μ - σ ^ 2 / (2 * tallarini_theta β γ * (1 - β))) =
      β / (1 - β) ^ 2 * (μ + σ ^ 2 * (1 - γ) / 2) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h2 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  unfold tallarini_theta
  field_simp
  ring

/-- LS, p. 585: for the deterministic process `c^d_{t+1} = c^d_t + µ + σ_c²/2`, the linear value
`U^d = β/(1−β)²(µ + σ_c²/2) + c^d/(1−β)` solves the risk-sensitive recursion (any `θ ≠ 0`). -/
theorem fluct_deterministic_value {β θ : ℝ} (hβ : β ≠ 1) (hθ : θ ≠ 0) (μ σ c : ℝ) :
    β / (1 - β) ^ 2 * (μ + σ ^ 2 / 2) + 1 / (1 - β) * c =
      c - β * θ * Real.log (Real.exp
        (-(β / (1 - β) ^ 2 * (μ + σ ^ 2 / 2) + 1 / (1 - β) * (μ + σ ^ 2 / 2 + c)) / θ)) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [Real.log_exp]
  field_simp
  ring

/-- LS, (14.9.3), p. 585: equating the time-0 values of the deterministic and the random-walk
processes, `c₀ − c₀^d = β/(1−β) · γσ_c²/2`: the cost of fluctuations is proportional to `γ`. -/
theorem eq_14_9_3 {β γ μ σ c₀ c₀d : ℝ} (hβ : β ≠ 1)
    (h : β / (1 - β) ^ 2 * (μ + σ ^ 2 / 2) + 1 / (1 - β) * c₀d =
      β / (1 - β) ^ 2 * (μ + σ ^ 2 * (1 - γ) / 2) + 1 / (1 - β) * c₀) :
    c₀ - c₀d = β / (1 - β) * (γ * σ ^ 2 / 2) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  field_simp at h ⊢
  linear_combination -h

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Reverse-engineered consumption heterogeneity (Constantinides–Duffie)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.10, pp. 587–591.

Aggregate consumption growth is `G = C'/C > 0`; consumer `i`'s share evolves as
`δ' = exp(ηy − y²/2)δ` (14.10.4) with `η ∼ N(0, 1)` independent across consumers, so
`C^{i\prime}/C^i = exp(ηy − y²/2)G`.

* (14.10.3): the factorisation of `mR` (`eq_14_10_3`).
* (14.10.4): `E[δ'/δ | y] = 1` (`cd_share_mean`); p. 589: `E exp(−γ(ηy − y²/2)) =
  exp(γ(γ+1)y²/2)` (`cd_gaussian_identity`).
* (14.10.6)–(14.10.7): choosing `y² = 2/(γ(γ+1)) (log m − log β + γ log G)` makes (14.10.6) hold
  (`eq_14_10_7`); such a `y` exists iff `log m − log β + γ log G ≥ 0` (fn. 39, `cd_fn39`).
* (14.10.5): then every consumer's own discount factor `β(C^{i\prime}/C^i)^{−γ}` prices every
  return priced by `m`: the cross-sectional expectation of `β(C^{i\prime}/C^i)^{−γ}` is `m`
  in every aggregate state (`cd_cross_section_mean`), hence (`eq_14_10_5`).
* (14.10.8)–(14.10.10): with `y² = a + b log G`, `E_η β(C^{i\prime}/C^i)^{−γ} = β̂G^{−γ̂}` with
  `log β̂ = log β + γ(γ+1)a/2`, `γ̂ = γ − γ(γ+1)b/2` (`eq_14_10_10`), so the aggregate Euler
  equation (14.10.9) holds (`eq_14_10_9`); if `b < 0` then `γ̂ > γ` (`cd_gamma_hat_gt`).
* fn. 40: with constant volatility `y ≠ 0` and i.i.d. `η_t`, the share `δ_t → 0` almost
  surely (`cd_fn40`).

The cross-sectional average is the expectation over `η ∼ N(0, 1)`, taken inside the expectation
over the aggregate state (an iterated integral).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Filter Topology

/-- LS, (14.10.3), p. 588: with `C^i = δC`, the Euler equation's integrand factors as
`mR = [m/(β(C'/C)^{−γ}(δ'/δ)^{−γ})] · β(C^{i\prime}/C^i)^{−γ} R`. -/
theorem eq_14_10_3 {m R β γ G d : ℝ} (hβ : 0 < β) (hG : 0 < G) (hd : 0 < d) :
    m * R = m / (β * G ^ (-γ) * d ^ (-γ)) * (β * (d * G) ^ (-γ)) * R := by
  rw [Real.mul_rpow hd.le hG.le]
  have h1 := Real.rpow_pos_of_pos hG (-γ)
  have h2 := Real.rpow_pos_of_pos hd (-γ)
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, (14.10.4), p. 589: `E[δ'/δ | y] = E exp(ηy − y²/2) = 1`: the share is a geometric random
walk with mean one. -/
theorem cd_share_mean {η : Ω → ℝ} (hη : HasLaw η (gaussianReal 0 1) P) (y : ℝ) :
    ∫ ω, Real.exp (η ω * y - y ^ 2 / 2) ∂P = 1 := by
  have e : (fun ω => Real.exp (η ω * y - y ^ 2 / 2)) =
      fun ω => Real.exp (-(y ^ 2 / 2) + y * η ω) := by
    funext ω; congr 1; ring
  rw [e, lognormal_integral_exp_affine hη]
  simp

/-- LS, p. 589: `E exp(−γ(ηy − y²/2)) = exp(γ(γ+1)y²/2)`. -/
theorem cd_gaussian_identity {η : Ω → ℝ} (hη : HasLaw η (gaussianReal 0 1) P) (γ y : ℝ) :
    ∫ ω, Real.exp (-γ * (η ω * y - y ^ 2 / 2)) ∂P = Real.exp (γ * (γ + 1) / 2 * y ^ 2) := by
  have e : (fun ω => Real.exp (-γ * (η ω * y - y ^ 2 / 2))) =
      fun ω => Real.exp (γ * y ^ 2 / 2 + (-γ * y) * η ω) := by
    funext ω; congr 1; ring
  rw [e, lognormal_integral_exp_affine hη]
  congr 1
  ring

/-- LS, (14.10.6)–(14.10.7), pp. 589–590: if
`y² = 2/(γ(γ+1)) (log m − log β + γ log G)` then `exp(γ(γ+1)y²/2) = (m/β)G^γ`. -/
theorem eq_14_10_7 {m β γ G y : ℝ} (hm : 0 < m) (hβ : 0 < β) (hγ : 0 < γ) (hG : 0 < G)
    (hy : y ^ 2 = 2 / (γ * (γ + 1)) * (Real.log m - Real.log β + γ * Real.log G)) :
    Real.exp (γ * (γ + 1) / 2 * y ^ 2) = m / β * G ^ γ := by
  have hγ1 : γ * (γ + 1) ≠ 0 := by positivity
  have e : γ * (γ + 1) / 2 * y ^ 2 = Real.log (m / β * G ^ γ) := by
    rw [hy, Real.log_mul (div_pos hm hβ).ne' (Real.rpow_pos_of_pos hG _).ne',
      Real.log_div hm.ne' hβ.ne', Real.log_rpow hG]
    field_simp
  rw [e, Real.exp_log (mul_pos (div_pos hm hβ) (Real.rpow_pos_of_pos hG _))]

/-- LS, fn. 39, p. 588: a volatility `y` solving (14.10.6) exists iff
`log m − log β + γ log G ≥ 0` (Constantinides and Duffie's assumption). -/
theorem cd_fn39 {m β γ G : ℝ} (hm : 0 < m) (hβ : 0 < β) (hγ : 0 < γ) (hG : 0 < G) :
    (∃ y : ℝ, Real.exp (γ * (γ + 1) / 2 * y ^ 2) = m / β * G ^ γ) ↔
      0 ≤ Real.log m - Real.log β + γ * Real.log G := by
  have hγ1 : 0 < γ * (γ + 1) := by positivity
  constructor
  · rintro ⟨y, hy⟩
    have hl := congrArg Real.log hy
    rw [Real.log_exp, Real.log_mul (div_pos hm hβ).ne' (Real.rpow_pos_of_pos hG _).ne',
      Real.log_div hm.ne' hβ.ne', Real.log_rpow hG] at hl
    rw [← hl]
    positivity
  · intro h
    refine ⟨Real.sqrt (2 / (γ * (γ + 1)) * (Real.log m - Real.log β + γ * Real.log G)), ?_⟩
    exact eq_14_10_7 hm hβ hγ hG (Real.sq_sqrt (by positivity))

/-- LS, (14.10.5)–(14.10.6), p. 589: with `y` from (14.10.7), the cross-sectional mean of
consumer `i`'s discount factor `β(C^{i\prime}/C^i)^{−γ} = β(exp(ηy − y²/2)G)^{−γ}` is `m`. -/
theorem cd_cross_section_mean {η : Ω → ℝ} (hη : HasLaw η (gaussianReal 0 1) P)
    {m β γ G y : ℝ} (hm : 0 < m) (hβ : 0 < β) (hγ : 0 < γ) (hG : 0 < G)
    (hy : y ^ 2 = 2 / (γ * (γ + 1)) * (Real.log m - Real.log β + γ * Real.log G)) :
    ∫ ω, β * (Real.exp (η ω * y - y ^ 2 / 2) * G) ^ (-γ) ∂P = m := by
  have e : (fun ω => β * (Real.exp (η ω * y - y ^ 2 / 2) * G) ^ (-γ)) =
      fun ω => β * G ^ (-γ) * Real.exp (-γ * (η ω * y - y ^ 2 / 2)) := by
    funext ω
    rw [Real.mul_rpow (Real.exp_pos _).le hG.le, ← Real.exp_mul]
    rw [show (η ω * y - y ^ 2 / 2) * -γ = -γ * (η ω * y - y ^ 2 / 2) by ring]
    ring
  rw [e, integral_const_mul, cd_gaussian_identity hη, eq_14_10_7 hm hβ hγ hG hy,
    Real.rpow_neg hG.le]
  have := Real.rpow_pos_of_pos hG γ
  field_simp

/-- LS, (14.10.5), p. 589: if `E(mR) = 1` and the volatility `y(ω)` follows (14.10.7) in every
aggregate state `ω`, then every consumer's Euler equation holds:
`E_ω E_η[β(C^{i\prime}/C^i)^{−γ} R] = 1`. -/
theorem eq_14_10_5 {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {η : Ξ → ℝ}
    (hη : HasLaw η (gaussianReal 0 1) Q) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {m G R y : Ω → ℝ} (hm : ∀ ω, 0 < m ω) (hG : ∀ ω, 0 < G ω)
    (hy : ∀ ω, y ω ^ 2 = 2 / (γ * (γ + 1)) *
      (Real.log (m ω) - Real.log β + γ * Real.log (G ω)))
    (hE : ∫ ω, m ω * R ω ∂P = 1) :
    ∫ ω, (∫ ξ, β * (Real.exp (η ξ * y ω - y ω ^ 2 / 2) * G ω) ^ (-γ) ∂Q) * R ω ∂P = 1 := by
  rw [← hE]
  congr 1
  funext ω
  rw [cd_cross_section_mean hη (hm ω) hβ hγ (hG ω) (hy ω)]

/-- LS, (14.10.8)–(14.10.10), p. 591: with `y² = a + b log G`, the cross-sectional mean of
consumer `i`'s discount factor is `β̂G^{−γ̂}` with `log β̂ = log β + γ(γ+1)a/2` (14.10.10a) and
`γ̂ = γ − γ(γ+1)b/2` (14.10.10b). -/
theorem eq_14_10_10 {η : Ω → ℝ} (hη : HasLaw η (gaussianReal 0 1) P) {β γ G a b y : ℝ}
    (hG : 0 < G) (hy : y ^ 2 = a + b * Real.log G) :
    ∫ ω, β * (Real.exp (η ω * y - y ^ 2 / 2) * G) ^ (-γ) ∂P =
      (β * Real.exp (γ * (γ + 1) / 2 * a)) * G ^ (-(γ - γ * (γ + 1) / 2 * b)) := by
  have e : (fun ω => β * (Real.exp (η ω * y - y ^ 2 / 2) * G) ^ (-γ)) =
      fun ω => β * G ^ (-γ) * Real.exp (-γ * (η ω * y - y ^ 2 / 2)) := by
    funext ω
    rw [Real.mul_rpow (Real.exp_pos _).le hG.le, ← Real.exp_mul]
    rw [show (η ω * y - y ^ 2 / 2) * -γ = -γ * (η ω * y - y ^ 2 / 2) by ring]
    ring
  rw [e, integral_const_mul, cd_gaussian_identity hη, hy]
  rw [Real.rpow_def_of_pos hG, Real.rpow_def_of_pos hG]
  rw [show γ * (γ + 1) / 2 * (a + b * Real.log G) =
    γ * (γ + 1) / 2 * a + Real.log G * (γ * (γ + 1) / 2 * b) by ring, Real.exp_add]
  have e2 : Real.exp (Real.log G * -(γ - γ * (γ + 1) / 2 * b)) =
      Real.exp (Real.log G * -γ) * Real.exp (Real.log G * (γ * (γ + 1) / 2 * b)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2]
  ring

/-- LS, (14.10.9), p. 591: if every consumer's Euler equation holds (the iterated expectation is
one), then the aggregate Euler equation `E[R β̂ (C'/C)^{−γ̂}] = 1` holds with (14.10.10). -/
theorem eq_14_10_9 {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {η : Ξ → ℝ}
    (hη : HasLaw η (gaussianReal 0 1) Q) {β γ a b : ℝ} {G R y : Ω → ℝ} (hG : ∀ ω, 0 < G ω)
    (hy : ∀ ω, y ω ^ 2 = a + b * Real.log (G ω))
    (hE : ∫ ω, (∫ ξ, β * (Real.exp (η ξ * y ω - y ω ^ 2 / 2) * G ω) ^ (-γ) ∂Q) * R ω ∂P = 1) :
    ∫ ω, R ω * ((β * Real.exp (γ * (γ + 1) / 2 * a)) * G ω ^ (-(γ - γ * (γ + 1) / 2 * b))) ∂P
      = 1 := by
  refine Eq.trans ?_ hE
  congr 1
  funext ω
  rw [eq_14_10_10 hη (hG ω) (hy ω), mul_comm]

/-- LS, p. 591: if cross-section dispersion rises in downturns (`b < 0`), then `γ̂ > γ`:
estimates of `γ` from aggregate data are biased upwards. -/
theorem cd_gamma_hat_gt {γ b : ℝ} (hγ : 0 < γ) (hb : b < 0) :
    γ < γ - γ * (γ + 1) / 2 * b := by
  have : 0 < γ * (γ + 1) / 2 := by positivity
  nlinarith

/-- LS, fn. 40, p. 589: with constant cross-section volatility `y ≠ 0` and i.i.d. `η_t ∼ N(0, 1)`,
the share `δ_t = δ₀ ∏_{s<t} exp(η_s y − y²/2)` converges to zero almost surely
(by the strong law of large numbers). -/
theorem cd_fn40 [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ}
    (hlaw : HasLaw (η 0) (gaussianReal 0 1) P)
    (hindep : Pairwise fun i j => IndepFun (η i) (η j) P)
    (hident : ∀ i, IdentDistrib (η i) (η 0) P P) {y : ℝ} (hy : y ≠ 0) (δ₀ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => δ₀ * Real.exp (∑ i ∈ Finset.range n,
      (η i ω * y - y ^ 2 / 2))) atTop (𝓝 0) := by
  set X : ℕ → Ω → ℝ := fun i ω => η i ω * y - y ^ 2 / 2 with hX
  have hf : Measurable fun x : ℝ => x * y - y ^ 2 / 2 := by fun_prop
  have hint : Integrable (X 0) P := by
    have : Integrable (η 0) P :=
      hlaw.integrable_comp (memLp_one_iff_integrable.1
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top))
    exact (this.mul_const y).sub (integrable_const _)
  have hind : Pairwise fun i j => IndepFun (X i) (X j) P :=
    fun i j hij => (hindep hij).comp hf hf
  have hid : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => (hident i).comp hf
  have hmean : ∫ ω, X 0 ω ∂P = -(y ^ 2 / 2) := by
    simp only [hX]
    rw [integral_sub (by
      exact (hlaw.integrable_comp (memLp_one_iff_integrable.1
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top))).mul_const y)
      (integrable_const _), integral_mul_const, hlaw.integral_eq, integral_id_gaussianReal]
    simp
  have hslln := strong_law_ae X hint hind hid
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  have hneg : -(y ^ 2 / 2) < 0 := by
    have : 0 < y ^ 2 := by positivity
    linarith
  have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, X i ω) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 := h1.atTop_mul_neg hneg hω
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [smul_eq_mul]
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have := (Real.tendsto_exp_atBot.comp hsum).const_mul δ₀
  rw [mul_zero] at this
  exact this

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Affine risk prices and the affine term structure

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.11, pp. 591–595.

The state `z ∈ ℝ^ι` follows `z' = µ + φz + Cε'` (14.11.1) with `ε'` a vector of independent
`N(0, 1)` shocks (`ε k`, `k ∈ ι`, under the time-`t` conditional probability `P`); the short rate
is `r = δ₀ + δ₁·z` (14.11.2), the risk prices `λ = λ₀ + λ_z z` (14.11.3), and
`log m' = −r − ½λ·λ − λ·ε'` (14.11.4) (`affine_logm`).

* (14.11.5)–(14.11.6): `E m' = exp(−r)` (`eq_14_11_5`) and
  `std m' = E m' (exp(λ·λ) − 1)^{1/2}` (`eq_14_11_6`).
* (14.11.7)–(14.11.10): a return `R' = exp(ν − ½α·α + α·ε')` has `E R' = exp ν`
  (`eq_14_11_8`) and satisfies `E(m'R') = 1` iff `ν = r + α·λ` (`eq_14_11_10`).
* (14.11.11)–(14.11.17): `p_t(n+1) = E_t(m'p_{t+1}(n))` (`eq_14_11_11`); with
  `(Ā_n, B̄_n)` from (14.11.14)–(14.11.15) (`affine_Abar`, `affine_Bbar`, starting from
  `Ā₀ = 0`, `B̄₀ = 0`, which gives `Ā₁ = −δ₀`, `B̄₁ = −δ₁`: `eq_14_11_12`), one step of the
  pricing recursion maps `exp(Ā_n + B̄_n·z')` to `exp(Ā_{n+1} + B̄_{n+1}·z)`
  (`affine_price_step`), so bond prices are exponential affine (14.11.13) (`eq_14_11_13`) and
  yields are affine, `y(n) = A_n + B_n·z` (14.11.16)–(14.11.17) (`eq_14_11_17`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- LS, (14.11.4), p. 592: `log m' = −r − ½λ·λ − λ·ε'` with `r = δ₀ + δ₁·z`,
`λ = λ₀ + λ_z z`. -/
noncomputable def affine_logm (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ) (lamz : Matrix ι ι ℝ) (z e : ι → ℝ) : ℝ :=
  -(δ₀ + δ₁ ⬝ᵥ z) - (lam₀ + lamz *ᵥ z) ⬝ᵥ (lam₀ + lamz *ᵥ z) / 2 - (lam₀ + lamz *ᵥ z) ⬝ᵥ e

/-- The exponential of an affine form in independent standard normal shocks:
`E exp(c + a·ε') = exp(c + ½a·a)`. -/
theorem affine_integral_exp {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (c : ℝ) (a : ι → ℝ) :
    ∫ ω, Real.exp (c + a ⬝ᵥ fun k => ε k ω) ∂P = Real.exp (c + a ⬝ᵥ a / 2) := by
  have h := lognormal_integral_exp_shocks hind hlaw c a
  simp only [dotProduct, ← sq]
  exact h

/-- LS, (14.11.5), p. 592: `E_t m' = exp(−(δ₀ + δ₁·z)) = exp(−r)`. -/
theorem eq_14_11_5 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ)
    (lamz : Matrix ι ι ℝ) (z : ι → ℝ) :
    ∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) ∂P =
      Real.exp (-(δ₀ + δ₁ ⬝ᵥ z)) := by
  set l := lam₀ + lamz *ᵥ z
  have e : ∀ ω, affine_logm δ₀ δ₁ lam₀ lamz z (fun k => ε k ω) =
      (-(δ₀ + δ₁ ⬝ᵥ z) - l ⬝ᵥ l / 2) + (-l) ⬝ᵥ fun k => ε k ω := by
    intro ω; simp only [affine_logm, neg_dotProduct, l]; ring
  simp only [e]
  rw [affine_integral_exp hind hlaw, neg_dotProduct, dotProduct_neg, neg_neg]
  congr 1
  ring

/-- LS, (14.11.6), p. 592: `std_t m' = E_t m' (exp(λ·λ) − 1)^{1/2}`. -/
theorem eq_14_11_6 [IsProbabilityMeasure P] {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ)
    (lamz : Matrix ι ι ℝ) (z : ι → ℝ) :
    Real.sqrt Var[fun ω => Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω); P] =
      (∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) ∂P) *
        Real.sqrt (Real.exp ((lam₀ + lamz *ᵥ z) ⬝ᵥ (lam₀ + lamz *ᵥ z)) - 1) := by
  set l := lam₀ + lamz *ᵥ z
  set c := -(δ₀ + δ₁ ⬝ᵥ z) - l ⬝ᵥ l / 2
  have e : ∀ ω, affine_logm δ₀ δ₁ lam₀ lamz z (fun k => ε k ω) = c + (-l) ⬝ᵥ fun k => ε k ω := by
    intro ω; simp only [affine_logm, neg_dotProduct, l, c]; ring
  simp only [e]
  have hm1 := affine_integral_exp hind hlaw c (-l)
  have hm2 := affine_integral_exp hind hlaw (2 * c) ((2 : ℝ) • -l)
  have hdot : ∀ v : ι → ℝ, ((2 : ℝ) • -l) ⬝ᵥ v = 2 * ((-l) ⬝ᵥ v) := fun v => by
    rw [smul_dotProduct, smul_eq_mul]
  have hsq : (fun ω => Real.exp (c + (-l) ⬝ᵥ fun k => ε k ω)) ^ 2 =
      fun ω => Real.exp (2 * c + ((2 : ℝ) • -l) ⬝ᵥ fun k => ε k ω) := by
    funext ω
    simp only [Pi.pow_apply]
    rw [hdot, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (c + (-l) ⬝ᵥ fun k => ε k ω)) P := by
    have : AEMeasurable (fun ω => (-l) ⬝ᵥ fun k => ε k ω) P := by
      simp only [dotProduct]
      exact Finset.aemeasurable_fun_sum _ fun k _ => (hlaw k).aemeasurable.const_mul _
    exact (Real.measurable_exp.comp_aemeasurable (this.const_add c)).aestronglyMeasurable
  have hL : MemLp (fun ω => Real.exp (c + (-l) ⬝ᵥ fun k => ε k ω)) 2 P := by
    refine (memLp_two_iff_integrable_sq hmeas).2 (Integrable.of_integral_ne_zero ?_)
    rw [show (fun ω => Real.exp (c + (-l) ⬝ᵥ fun k => ε k ω) ^ 2) =
      (fun ω => Real.exp (c + (-l) ⬝ᵥ fun k => ε k ω)) ^ 2 from rfl, hsq, hm2]
    exact (Real.exp_pos _).ne'
  have hv : ((2 : ℝ) • -l) ⬝ᵥ ((2 : ℝ) • -l) / 2 = 2 * (l ⬝ᵥ l) := by
    rw [hdot, dotProduct_smul, smul_eq_mul, neg_dotProduct, dotProduct_neg, neg_neg]
    ring
  have hv1 : (-l) ⬝ᵥ (-l) = l ⬝ᵥ l := by rw [neg_dotProduct, dotProduct_neg, neg_neg]
  rw [variance_eq_sub hL, hsq, hm2, hm1, hv, hv1]
  have e2 : ∀ c L : ℝ, Real.exp (2 * c + 2 * L) - Real.exp (c + L / 2) ^ 2 =
      Real.exp (c + L / 2) ^ 2 * (Real.exp L - 1) := by
    intro c L
    rw [← Real.exp_nat_mul, mul_sub, mul_one, ← Real.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- LS, p. 593: the return `R' = exp(ν − ½α·α + α·ε')` (14.11.8) has `E_t R' = exp ν`. -/
theorem eq_14_11_8 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (ν : ℝ) (α : ι → ℝ) :
    ∫ ω, Real.exp (ν - α ⬝ᵥ α / 2 + α ⬝ᵥ fun k => ε k ω) ∂P = Real.exp ν := by
  rw [affine_integral_exp hind hlaw]
  congr 1
  ring

/-- LS, (14.11.10), p. 593: the pricing equation `E_t(m'R') = 1` (14.11.7) holds iff
`ν = r + α·λ`: the expected return is the short rate plus the risk prices times the
exposures. -/
theorem eq_14_11_10 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ)
    (lamz : Matrix ι ι ℝ) (z : ι → ℝ) (ν : ℝ) (α : ι → ℝ) :
    ∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) *
        Real.exp (ν - α ⬝ᵥ α / 2 + α ⬝ᵥ fun k => ε k ω) ∂P = 1 ↔
      ν = (δ₀ + δ₁ ⬝ᵥ z) + α ⬝ᵥ (lam₀ + lamz *ᵥ z) := by
  set l := lam₀ + lamz *ᵥ z
  have e : ∀ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) *
      Real.exp (ν - α ⬝ᵥ α / 2 + α ⬝ᵥ fun k => ε k ω) =
      Real.exp ((-(δ₀ + δ₁ ⬝ᵥ z) - l ⬝ᵥ l / 2 + ν - α ⬝ᵥ α / 2) +
        (α - l) ⬝ᵥ fun k => ε k ω) := by
    intro ω
    rw [← Real.exp_add]
    simp only [affine_logm, sub_dotProduct, l]
    ring_nf
  simp only [e]
  rw [affine_integral_exp hind hlaw, Real.exp_eq_one_iff]
  have hq : (α - l) ⬝ᵥ (α - l) = α ⬝ᵥ α - 2 * (α ⬝ᵥ l) + l ⬝ᵥ l := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm l α]
    ring
  rw [hq]
  constructor <;> intro h <;> linarith

/-- LS, (14.11.11), p. 594: for `p_t(n+1) > 0`, the one-period return
`R' = p_{t+1}(n)/p_t(n+1)` satisfies `E_t(m'R') = 1` iff `p_t(n+1) = E_t(m'p_{t+1}(n))`. -/
theorem eq_14_11_11 {m X : Ω → ℝ} {p : ℝ} (hp : p ≠ 0) :
    ∫ ω, m ω * (X ω / p) ∂P = 1 ↔ p = ∫ ω, m ω * X ω ∂P := by
  have e : (fun ω => m ω * (X ω / p)) = fun ω => (m ω * X ω) / p := by
    funext ω; ring
  rw [e, integral_div, div_eq_one_iff_eq hp, eq_comm]

/-- LS, (14.11.14), p. 594: the constants `Ā_n`, with `Ā₀ = 0`:
`Ā_{n+1} = Ā_n + B̄_n·(µ − Cλ₀) + ½B̄_n·CC′B̄_n − δ₀`. -/
noncomputable def affine_Abar (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ) (φ C lamz : Matrix ι ι ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => affine_Abar δ₀ δ₁ lam₀ μ φ C lamz n +
      affine_Bbar n ⬝ᵥ (μ - C *ᵥ lam₀) +
      affine_Bbar n ⬝ᵥ ((C * Cᵀ) *ᵥ affine_Bbar n) / 2 - δ₀
where
  /-- LS, (14.11.15), p. 594: the loadings `B̄_n`, with `B̄₀ = 0`:
  `B̄_{n+1}′ = B̄_n′(φ − Cλ_z) − δ₁′`. -/
  affine_Bbar : ℕ → ι → ℝ
    | 0 => 0
    | n + 1 => (φ - C * lamz)ᵀ *ᵥ affine_Bbar n - δ₁

/-- LS, (14.11.12) and the initial conditions of (14.11.14)–(14.11.15), p. 594: starting from
`Ā₀ = 0`, `B̄₀ = 0` (the unit payoff `p_t(0) = 1`), the recursion gives `Ā₁ = −δ₀`,
`B̄₁ = −δ₁`. -/
theorem eq_14_11_12 (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ) (φ C lamz : Matrix ι ι ℝ) :
    affine_Abar δ₀ δ₁ lam₀ μ φ C lamz 1 = -δ₀ ∧
      affine_Abar.affine_Bbar δ₁ φ C lamz 1 = -δ₁ := by
  simp [affine_Abar, affine_Abar.affine_Bbar]

/-- The state transition `z' = µ + φz + Cε'` of (14.11.1). -/
def affine_next (μ : ι → ℝ) (φ C : Matrix ι ι ℝ) (z e : ι → ℝ) : ι → ℝ := μ + φ *ᵥ z + C *ᵥ e

/-- LS, (14.11.13)–(14.11.15), p. 594, one step: if `p_{t+1}(n) = exp(Ā_n + B̄_n·z')` then
`E_t(m' p_{t+1}(n)) = exp(Ā_{n+1} + B̄_{n+1}·z)`. -/
theorem affine_price_step {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ)
    (φ C lamz : Matrix ι ι ℝ) (n : ℕ) (z : ι → ℝ) :
    ∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) *
        Real.exp (affine_Abar δ₀ δ₁ lam₀ μ φ C lamz n + affine_Abar.affine_Bbar δ₁ φ C lamz n ⬝ᵥ
          affine_next μ φ C z (fun k => ε k ω)) ∂P =
      Real.exp (affine_Abar δ₀ δ₁ lam₀ μ φ C lamz (n + 1) +
        affine_Abar.affine_Bbar δ₁ φ C lamz (n + 1) ⬝ᵥ z) := by
  set A := affine_Abar δ₀ δ₁ lam₀ μ φ C lamz n
  set B := affine_Abar.affine_Bbar δ₁ φ C lamz n
  set l := lam₀ + lamz *ᵥ z
  have e : ∀ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) *
      Real.exp (A + B ⬝ᵥ affine_next μ φ C z (fun k => ε k ω)) =
      Real.exp ((-(δ₀ + δ₁ ⬝ᵥ z) - l ⬝ᵥ l / 2 + A + B ⬝ᵥ (μ + φ *ᵥ z)) +
        (Cᵀ *ᵥ B - l) ⬝ᵥ fun k => ε k ω) := by
    intro ω
    rw [← Real.exp_add]
    congr 1
    simp only [affine_logm, affine_next, dotProduct_add, sub_dotProduct, l]
    rw [mulVec_transpose, ← dotProduct_mulVec]
    ring
  simp only [e]
  rw [affine_integral_exp hind hlaw]
  congr 1
  have hq : (Cᵀ *ᵥ B - l) ⬝ᵥ (Cᵀ *ᵥ B - l) =
      B ⬝ᵥ ((C * Cᵀ) *ᵥ B) - 2 * (B ⬝ᵥ (C *ᵥ l)) + l ⬝ᵥ l := by
    simp only [sub_dotProduct, dotProduct_sub]
    have h1 : (Cᵀ *ᵥ B) ⬝ᵥ (Cᵀ *ᵥ B) = B ⬝ᵥ ((C * Cᵀ) *ᵥ B) := by
      rw [← mulVec_mulVec, dotProduct_mulVec B C (Cᵀ *ᵥ B), ← mulVec_transpose]
    have h2 : (Cᵀ *ᵥ B) ⬝ᵥ l = B ⬝ᵥ (C *ᵥ l) := by
      rw [mulVec_transpose, ← dotProduct_mulVec]
    rw [h1, h2, dotProduct_comm l (Cᵀ *ᵥ B), h2]
    ring
  rw [hq]
  simp only [affine_Abar, affine_Abar.affine_Bbar, A, B, l]
  rw [sub_dotProduct, mulVec_transpose, ← dotProduct_mulVec]
  simp only [sub_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, ← mulVec_mulVec]
  ring

/-- LS, (14.11.11)–(14.11.12): the price `p_t(n)` of a claim to one unit at `t + n` as a
function of the state, defined by `p(0) = 1`, `p(n+1)(z) = E[m'(z) p(n)(z')]`. -/
noncomputable def affine_price (P : Measure Ω) (ε : ι → Ω → ℝ) (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ)
    (φ C lamz : Matrix ι ι ℝ) : ℕ → (ι → ℝ) → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun z => ∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) *
      affine_price P ε δ₀ δ₁ lam₀ μ φ C lamz n (affine_next μ φ C z fun k => ε k ω) ∂P

/-- LS, (14.11.13), p. 594: bond prices are exponential affine,
`p_t(n) = exp(Ā_n + B̄_n·z_t)` with `(Ā_n, B̄_n)` from (14.11.14)–(14.11.15). -/
theorem eq_14_11_13 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ)
    (φ C lamz : Matrix ι ι ℝ) (n : ℕ) (z : ι → ℝ) :
    affine_price P ε δ₀ δ₁ lam₀ μ φ C lamz n z = Real.exp (affine_Abar δ₀ δ₁ lam₀ μ φ C lamz n +
      affine_Abar.affine_Bbar δ₁ φ C lamz n ⬝ᵥ z) := by
  induction n generalizing z with
  | zero => simp [affine_price, affine_Abar, affine_Abar.affine_Bbar]
  | succ n ih =>
    simp only [affine_price, ih]
    exact affine_price_step hind hlaw δ₀ δ₁ lam₀ μ φ C lamz n z

/-- LS, (14.11.16)–(14.11.17), p. 594: the yield `y_t(n) = −log p_t(n)/n` is affine,
`y_t(n) = A_n + B_n·z_t` with `A_n = −Ā_n/n`, `B_n = −B̄_n/n`. -/
theorem eq_14_11_17 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ)
    (φ C lamz : Matrix ι ι ℝ) (n : ℕ) (z : ι → ℝ) :
    -Real.log (affine_price P ε δ₀ δ₁ lam₀ μ φ C lamz n z) / n =
      -affine_Abar δ₀ δ₁ lam₀ μ φ C lamz n / n +
        (-(1 / (n : ℝ)) • affine_Abar.affine_Bbar δ₁ φ C lamz n) ⬝ᵥ z := by
  rw [eq_14_11_13 hind hlaw, Real.log_exp, smul_dotProduct, smul_eq_mul]
  ring

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Risk-neutral probabilities and distorted beliefs

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.12–§14.13, pp. 595–598.

The setting of §14.11: `z' = µ + φz + Cε'` with independent `N(0, 1)` shocks. For a vector `κ`,
`ξ(κ) = exp(−½κ·κ − κ·ε')` (`rn_lr`) is a lognormal likelihood ratio with mean one
(`eq_14_12_1`). A multivariate normal law is identified here by its moment generating function:
`N(a, V)` has `E exp(b·z') = exp(b·a + ½b·Vb)`.

* Under the physical measure `z' ∼ N(µ + φz, CC′)` (`rn_physical_mgf`); twisting by `ξ(κ)` shifts
  the mean to `µ + φz − Cκ` (`rn_twist_mgf`). With `κ = λ = λ₀ + λ_z z` this is the risk-neutral
  law `N(µ − Cλ₀ + (φ − Cλ_z)z, CC′)` (14.12.2) (`eq_14_12_2`).
* §14.12.1: `m' = ξ(λ) e^{−r}` (`rn_sdf_factor`), so `E^P(m'R') = 1` iff `E^Q R' = e^r` with
  `E^Q R' = E^P[ξ(λ)R']` (`rn_nutshell`).
* §14.13: the subjective law with `κ = κ₀ + κ_z z` is `N(µ − Cκ₀ + (φ − Cκ_z)z, CC′)`
  (`eq_14_13_2`); the subjective pricing kernel times the belief distortion is an exponential
  quadratic kernel with risk prices `λ* + κ` and short rate `r = r* − λ*·κ` (14.13.4)
  (`eq_14_13_4`), so the rational-expectations econometrician's `λ` is `λ* + κ`
  (`rn_econometrician`); the product of two likelihood ratios has mean `exp(λ*·κ)` and is a
  likelihood ratio iff `λ*·κ = 0` (fn. 47, `rn_fn47`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- LS, (14.12.1), p. 595: the likelihood ratio `ξ' / ξ = exp(−½κ·κ − κ·ε')`. -/
noncomputable def rn_lr (κ e : ι → ℝ) : ℝ := Real.exp (-(κ ⬝ᵥ κ) / 2 - κ ⬝ᵥ e)

/-- LS, (14.12.1), p. 595, and fn. 46, p. 597: `ξ(κ)` is lognormal with mean one. -/
theorem eq_14_12_1 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (κ : ι → ℝ) :
    ∫ ω, rn_lr κ (fun k => ε k ω) ∂P = 1 := by
  have e : ∀ ω, rn_lr κ (fun k => ε k ω) = Real.exp (-(κ ⬝ᵥ κ) / 2 + (-κ) ⬝ᵥ fun k => ε k ω) :=
    fun ω => by rw [rn_lr, neg_dotProduct]; ring_nf
  simp only [e]
  rw [affine_integral_exp hind hlaw, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [show -(κ ⬝ᵥ κ) / 2 + κ ⬝ᵥ κ / 2 = 0 by ring, Real.exp_zero]

/-- LS, (14.12.1)–(14.12.2), p. 595: twisting by `ξ(κ)` gives
`E[ξ(κ) exp(b·z')] = exp(b·(µ + φz − Cκ) + ½b·CC′b)`: under the twisted measure
`z' ∼ N(µ + φz − Cκ, CC′)`. -/
theorem rn_twist_mgf {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ : ι → ℝ) (φ C : Matrix ι ι ℝ)
    (z κ b : ι → ℝ) :
    ∫ ω, rn_lr κ (fun k => ε k ω) * Real.exp (b ⬝ᵥ affine_next μ φ C z fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ + φ *ᵥ z - C *ᵥ κ) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) := by
  have e : ∀ ω, rn_lr κ (fun k => ε k ω) *
      Real.exp (b ⬝ᵥ affine_next μ φ C z fun k => ε k ω) =
      Real.exp ((-(κ ⬝ᵥ κ) / 2 + b ⬝ᵥ (μ + φ *ᵥ z)) + (Cᵀ *ᵥ b - κ) ⬝ᵥ fun k => ε k ω) := by
    intro ω
    rw [rn_lr, ← Real.exp_add]
    congr 1
    simp only [affine_next, dotProduct_add, sub_dotProduct]
    rw [mulVec_transpose, ← dotProduct_mulVec]
    ring
  simp only [e]
  rw [affine_integral_exp hind hlaw]
  congr 1
  have h1 : (Cᵀ *ᵥ b) ⬝ᵥ (Cᵀ *ᵥ b) = b ⬝ᵥ ((C * Cᵀ) *ᵥ b) := by
    rw [← mulVec_mulVec, dotProduct_mulVec b C (Cᵀ *ᵥ b), ← mulVec_transpose]
  have h2 : (Cᵀ *ᵥ b) ⬝ᵥ κ = b ⬝ᵥ (C *ᵥ κ) := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  simp only [sub_dotProduct, dotProduct_sub]
  rw [h1, h2, dotProduct_comm κ (Cᵀ *ᵥ b), h2]
  ring

/-- LS, p. 595: under the physical measure, `z' ∼ N(µ + φz, CC′)`:
`E exp(b·z') = exp(b·(µ + φz) + ½b·CC′b)`. -/
theorem rn_physical_mgf {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ : ι → ℝ) (φ C : Matrix ι ι ℝ)
    (z b : ι → ℝ) :
    ∫ ω, Real.exp (b ⬝ᵥ affine_next μ φ C z fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ + φ *ᵥ z) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) := by
  have h := rn_twist_mgf hind hlaw μ φ C z 0 b
  simp only [rn_lr, dotProduct_zero, neg_zero, zero_div, sub_zero, mulVec_zero] at h
  simpa using h

/-- `µ + φz − C(κ₀ + κ_z z) = µ − Cκ₀ + (φ − Cκ_z)z`. -/
theorem rn_mean_shift (μ κ₀ z : ι → ℝ) (φ C κz : Matrix ι ι ℝ) :
    μ + φ *ᵥ z - C *ᵥ (κ₀ + κz *ᵥ z) = μ - C *ᵥ κ₀ + (φ - C * κz) *ᵥ z := by
  rw [mulVec_add, sub_mulVec, mulVec_mulVec]
  abel

/-- LS, (14.12.2), p. 595: the risk-neutral conditional law is
`z' ∼ N(µ − Cλ₀ + (φ − Cλ_z)z, CC′)`. -/
theorem eq_14_12_2 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ lam₀ : ι → ℝ) (φ C lamz : Matrix ι ι ℝ)
    (z b : ι → ℝ) :
    ∫ ω, rn_lr (lam₀ + lamz *ᵥ z) (fun k => ε k ω) *
        Real.exp (b ⬝ᵥ affine_next μ φ C z fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ - C *ᵥ lam₀ + (φ - C * lamz) *ᵥ z) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) := by
  rw [rn_twist_mgf hind hlaw, rn_mean_shift]

/-- LS, §14.12.1, p. 596: the exponential quadratic discount factor (14.11.4) is
`m' = (ξ'/ξ) exp(−r)`. -/
theorem rn_sdf_factor (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ) (lamz : Matrix ι ι ℝ) (z e : ι → ℝ) :
    Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z e) =
      rn_lr (lam₀ + lamz *ᵥ z) e * Real.exp (-(δ₀ + δ₁ ⬝ᵥ z)) := by
  rw [rn_lr, ← Real.exp_add, affine_logm]
  congr 1
  ring

/-- LS, §14.12.1, p. 596: asset pricing in a nutshell: `E^P(m'R') = 1` iff
`E^Q R' = exp(r)`, where `E^Q R' = E^P[(ξ'/ξ)R']` is the risk-neutral expectation. -/
theorem rn_nutshell (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ) (lamz : Matrix ι ι ℝ) (z : ι → ℝ)
    (ε : ι → Ω → ℝ) (R : Ω → ℝ) :
    ∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) * R ω ∂P = 1 ↔
      ∫ ω, rn_lr (lam₀ + lamz *ᵥ z) (fun k => ε k ω) * R ω ∂P = Real.exp (δ₀ + δ₁ ⬝ᵥ z) := by
  have e : (fun ω => Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) * R ω) =
      fun ω => (rn_lr (lam₀ + lamz *ᵥ z) (fun k => ε k ω) * R ω) *
        Real.exp (-(δ₀ + δ₁ ⬝ᵥ z)) := by
    funext ω
    rw [rn_sdf_factor]
    ring
  rw [e, integral_mul_const, Real.exp_neg, ← div_eq_mul_inv,
    div_eq_one_iff_eq (Real.exp_pos _).ne']

/-- LS, (14.13.2), p. 597: the experts' subjective conditional law, obtained by twisting with
`ξ^S = exp(−½κ·κ − κ·ε')`, `κ = κ₀ + κ_z z`, is `N(µ − Cκ₀ + (φ − Cκ_z)z, CC′)`. -/
theorem eq_14_13_2 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ κ₀ : ι → ℝ) (φ C κz : Matrix ι ι ℝ)
    (z b : ι → ℝ) :
    ∫ ω, rn_lr (κ₀ + κz *ᵥ z) (fun k => ε k ω) * Real.exp (b ⬝ᵥ affine_next μ φ C z
        fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ - C *ᵥ κ₀ + (φ - C * κz) *ᵥ z) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) :=
  eq_14_12_2 hind hlaw μ κ₀ φ C κz z b

/-- LS, (14.13.4), p. 598: the subjective kernel `exp(−r*)exp(−λ*·ε' − ½λ*·λ*)` times the belief
distortion `exp(−κ·ε' − ½κ·κ)` is `exp(−r)exp(−(λ* + κ)·ε' − ½(λ* + κ)·(λ* + κ))` with
`r = r* − λ*·κ`. -/
theorem eq_14_13_4 (rs : ℝ) (ls κ e : ι → ℝ) :
    Real.exp (-rs) * rn_lr ls e * rn_lr κ e =
      Real.exp (-(rs - ls ⬝ᵥ κ)) * rn_lr (ls + κ) e := by
  simp only [rn_lr, ← Real.exp_add]
  congr 1
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm κ ls]
  ring

/-- LS, p. 598: the subjective pricing equation `E^S(m*R') = 1` (14.13.3), written under the
physical measure, is the rational-expectations equation with risk prices `λ = λ* + κ` and short
rate `r = r* − λ*·κ`: what the econometrician estimates as `λ` is `λ* + κ`. -/
theorem rn_econometrician (rs : ℝ) (ls κ : ι → ℝ) (ε : ι → Ω → ℝ) (R : Ω → ℝ) :
    ∫ ω, rn_lr κ (fun k => ε k ω) * (Real.exp (-rs) * rn_lr ls (fun k => ε k ω)) * R ω ∂P =
      ∫ ω, Real.exp (-(rs - ls ⬝ᵥ κ)) * rn_lr (ls + κ) (fun k => ε k ω) * R ω ∂P := by
  congr 1
  funext ω
  rw [← eq_14_13_4]
  ring

/-- LS, fn. 47, p. 598: the product of the two likelihood ratios has mean `exp(λ*·κ)`; it is a
likelihood ratio iff `λ*·κ = 0`. -/
theorem rn_fn47 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (ls κ : ι → ℝ) :
    ∫ ω, rn_lr ls (fun k => ε k ω) * rn_lr κ (fun k => ε k ω) ∂P = Real.exp (ls ⬝ᵥ κ) ∧
      (∫ ω, rn_lr ls (fun k => ε k ω) * rn_lr κ (fun k => ε k ω) ∂P = 1 ↔ ls ⬝ᵥ κ = 0) := by
  have h : ∫ ω, rn_lr ls (fun k => ε k ω) * rn_lr κ (fun k => ε k ω) ∂P =
      Real.exp (ls ⬝ᵥ κ) := by
    have e : ∀ ω, rn_lr ls (fun k => ε k ω) * rn_lr κ (fun k => ε k ω) =
        Real.exp (ls ⬝ᵥ κ) * rn_lr (ls + κ) (fun k => ε k ω) := by
      intro ω
      have := eq_14_13_4 0 ls κ (fun k => ε k ω)
      simp only [neg_zero, Real.exp_zero, one_mul, zero_sub, neg_neg] at this
      exact this
    simp only [e]
    rw [integral_const_mul, eq_14_12_1 hind hlaw, mul_one]
  exact ⟨h, by rw [h, Real.exp_eq_one_iff]⟩

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Riesz representation theorem

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Appendix A of Chapter 14,
pp. 599–601.

`X` is a real Hilbert space (for the book, a space of random variables with `⟨x₁, x₂⟩ = E(x₁x₂)`)
and `φ` a continuous linear functional with null space `N = N(φ)`.

* **Theorem 14.A.1**: there is a unique `y ∈ X` with `φ(x) = ⟨x, y⟩` for all `x` (`theorem_14_A_1`,
  via Mathlib's `InnerProductSpace.toDual`); for `X = L²(P)` this is `φ(x) = E(yx)` (14.A.1)
  (`theorem_14_A_1_L2`).
* The book's proof: `N` is closed (`riesz_ker_closed`); if `φ ≠ 0` there is a nonzero
  `x₁ ∈ N⊥` (`riesz_exists_x1`); `N⊥` is spanned by `x₁` (`riesz_orth_one_dim`); the candidate
  `y = φ(x₁)/⟨x₁, x₁⟩ · x₁` (14.A.2) is in `N⊥`, with `φ(y) = ⟨y, y⟩ = φ(x₁)²/⟨x₁, x₁⟩`
  (`eq_14_A_2`); the regression residual `x − ay`, `a = ⟨x, y⟩/⟨y, y⟩` (14.A.3)–(14.A.4), is in
  `N` (`eq_14_A_3`), so `φ(x) = aφ(y) = ⟨x, y⟩` (`riesz_book_proof`).
* Remark (p. 600): on a closed subspace `M`, the representers of `φ` are exactly `y + ε`,
  `ε ∈ M⊥` (`riesz_remark`), and there are many when `M ≠ X` (`riesz_remark_many`).

Departure (printed error, p. 600): the proof states `φ(y) = ⟨x, y⟩/⟨x₁, x₁⟩`; the correct value
is `φ(y) = φ(x₁)²/⟨x₁, x₁⟩` (`eq_14_A_2`), and the printed formula fails for `X = ℝ`, `φ = id`,
`x₁ = 1`, `x = 2` (`riesz_printed_counterexample`). The text also says "projection of `x₁` on
`y`" where the projection of `x` on `y` is meant.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 14.A.1** (Riesz representation, LS, p. 599): for a continuous linear functional
`φ` on a real Hilbert space there is a unique `y` with `φ(x) = ⟨x, y⟩` for all `x`. -/
theorem theorem_14_A_1 [CompleteSpace E] (φ : E →L[ℝ] ℝ) :
    ∃! y : E, ∀ x, φ x = inner ℝ x y := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm φ, fun x => ?_, fun y hy => ?_⟩
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  · refine ext_inner_left ℝ fun v => ?_
    have h1 : inner ℝ v y = φ v := by rw [hy v]
    have h2 : inner ℝ v ((InnerProductSpace.toDual ℝ E).symm φ) = φ v := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rw [h1, h2]

/-- LS, (14.A.1), p. 599: in `L²(P)`, every continuous linear functional is `φ(x) = E(yx)` for a
unique `y`. -/
theorem theorem_14_A_1_L2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : Lp ℝ 2 P →L[ℝ] ℝ) : ∃! y : Lp ℝ 2 P, ∀ x, φ x = ∫ ω, y ω * x ω ∂P := by
  obtain ⟨y, hy, huniq⟩ := theorem_14_A_1 φ
  have e : ∀ x y : Lp ℝ 2 P, inner ℝ x y = ∫ ω, y ω * x ω ∂P := fun x y => by
    rw [L2.inner_def]
    congr 1
  refine ⟨y, fun x => by rw [hy x, e], fun y' hy' => huniq y' fun x => by rw [hy' x, e]⟩

/-- LS, p. 599: the null space `N(φ)` is a closed linear subspace. -/
theorem riesz_ker_closed (φ : E →L[ℝ] ℝ) : IsClosed (LinearMap.ker (φ : E →ₗ[ℝ] ℝ) : Set E) :=
  φ.isClosed_ker

/-- LS, p. 599: if `N(φ) ≠ X` (`φ ≠ 0`) there is a nonzero `x₁ ∈ N⊥`. -/
theorem riesz_exists_x1 [CompleteSpace E] (φ : E →L[ℝ] ℝ) (hφ : φ ≠ 0) :
    ∃ x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ, x₁ ≠ 0 := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm φ, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact hu
  · intro h
    apply hφ
    ext x
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x), h, inner_zero_left]
    rfl

/-- `φ(x₁) ≠ 0` for a nonzero `x₁ ∈ N⊥`. -/
theorem riesz_phi_x1_ne (φ : E →L[ℝ] ℝ) {x₁ : E}
    (hx₁ : x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) (h0 : x₁ ≠ 0) : φ x₁ ≠ 0 := by
  intro h
  have hmem : x₁ ∈ LinearMap.ker (φ : E →ₗ[ℝ] ℝ) := h
  have := Submodule.inner_right_of_mem_orthogonal hmem hx₁
  exact h0 (inner_self_eq_zero.1 this)

/-- LS, pp. 599–600: `N⊥` consists of the scalar multiples of `x₁`: every `v ∈ N⊥` satisfies
`φ(x₁)v = φ(v)x₁` (two vectors of `N⊥` are linearly dependent). -/
theorem riesz_orth_one_dim (φ : E →L[ℝ] ℝ) {x₁ v : E}
    (hx₁ : x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) (hv : v ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) :
    φ x₁ • v = φ v • x₁ := by
  set w := φ x₁ • v - φ v • x₁
  have hN : w ∈ LinearMap.ker (φ : E →ₗ[ℝ] ℝ) := by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, w, map_sub, map_smul,
      smul_eq_mul]
    ring
  have hO : w ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hx₁)
  have := Submodule.inner_right_of_mem_orthogonal hN hO
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- LS, (14.A.2), p. 600: the candidate `y = φ(x₁)/⟨x₁, x₁⟩ · x₁` lies in `N⊥` and (corrected)
`φ(y) = φ(x₁)²/⟨x₁, x₁⟩ = ⟨y, y⟩`. -/
theorem eq_14_A_2 (φ : E →L[ℝ] ℝ) {x₁ : E}
    (hx₁ : x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) :
    (φ x₁ / inner ℝ x₁ x₁) • x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ ∧
      φ ((φ x₁ / inner ℝ x₁ x₁) • x₁) = φ x₁ ^ 2 / inner ℝ x₁ x₁ ∧
      inner ℝ ((φ x₁ / inner ℝ x₁ x₁) • x₁) ((φ x₁ / inner ℝ x₁ x₁) • x₁) =
        φ x₁ ^ 2 / inner ℝ x₁ x₁ := by
  refine ⟨Submodule.smul_mem _ _ hx₁, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul]
    ring
  · rw [real_inner_smul_left, real_inner_smul_right]
    rcases eq_or_ne x₁ 0 with h | h
    · simp [h]
    · have : inner ℝ x₁ x₁ ≠ 0 := fun h' => h (inner_self_eq_zero.1 h')
      field_simp

/-- LS, (14.A.3)–(14.A.4), p. 600: every vector orthogonal to `y` (in particular the regression
residual `x − ay`, `a = ⟨x, y⟩/⟨y, y⟩`) lies in `N`. -/
theorem eq_14_A_3 (φ : E →L[ℝ] ℝ) {x₁ : E}
    (hx₁ : x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) (h0 : x₁ ≠ 0) (x : E) :
    let y := (φ x₁ / inner ℝ x₁ x₁) • x₁
    inner ℝ (x - (inner ℝ x y / inner ℝ y y) • y) y = 0 ∧
      x - (inner ℝ x y / inner ℝ y y) • y ∈ LinearMap.ker (φ : E →ₗ[ℝ] ℝ) := by
  intro y
  have hφ := riesz_phi_x1_ne φ hx₁ h0
  have hxx : inner ℝ x₁ x₁ ≠ 0 := fun h => h0 (inner_self_eq_zero.1 h)
  have hyy : inner ℝ y y ≠ 0 := by
    rw [(eq_14_A_2 φ hx₁).2.2]
    exact div_ne_zero (pow_ne_zero 2 hφ) hxx
  have horth : inner ℝ (x - (inner ℝ x y / inner ℝ y y) • y) y = 0 := by
    rw [inner_sub_left, real_inner_smul_left]
    field_simp
    ring
  refine ⟨horth, ?_⟩
  -- a vector `v ⊥ y` has `φ v = 0`: write `v = (φv/φx₁)x₁ + n` with `n ∈ N`
  set v := x - (inner ℝ x y / inner ℝ y y) • y
  set n := v - (φ v / φ x₁) • x₁
  have hn : n ∈ LinearMap.ker (φ : E →ₗ[ℝ] ℝ) := by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, n, map_sub, map_smul,
      smul_eq_mul]
    field_simp
    ring
  have hny : inner ℝ n y = 0 :=
    Submodule.inner_right_of_mem_orthogonal hn (eq_14_A_2 φ hx₁).1
  have hx1y : inner ℝ x₁ y = φ x₁ := by
    simp only [y]
    rw [real_inner_smul_right]
    field_simp
  have hv : v = (φ v / φ x₁) • x₁ + n := by simp only [n]; abel
  have : inner ℝ v y = φ v := by
    rw [hv, inner_add_left, real_inner_smul_left, hx1y, hny, add_zero]
    have hvn : φ ((φ v / φ x₁) • x₁ + n) = φ v := by rw [← hv]
    field_simp
    rw [hvn]
  rw [horth] at this
  exact this.symm

/-- LS, Theorem 14.A.1, the book's proof (pp. 599–600): with `x₁ ≠ 0` in `N⊥` and
`y = φ(x₁)/⟨x₁, x₁⟩ · x₁`, `φ(x) = aφ(y) = ⟨x, y⟩` for every `x`. -/
theorem riesz_book_proof (φ : E →L[ℝ] ℝ) {x₁ : E}
    (hx₁ : x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) (h0 : x₁ ≠ 0) (x : E) :
    φ x = inner ℝ x ((φ x₁ / inner ℝ x₁ x₁) • x₁) := by
  set y := (φ x₁ / inner ℝ x₁ x₁) • x₁
  have hφ := riesz_phi_x1_ne φ hx₁ h0
  have hxx : inner ℝ x₁ x₁ ≠ 0 := fun h => h0 (inner_self_eq_zero.1 h)
  have h2 := eq_14_A_2 φ hx₁
  have hyy : inner ℝ y y ≠ 0 := by
    rw [h2.2.2]
    exact div_ne_zero (pow_ne_zero 2 hφ) hxx
  have hres := (eq_14_A_3 φ hx₁ h0 x).2
  have hker : φ (x - (inner ℝ x y / inner ℝ y y) • y) = 0 := hres
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hker
  rw [hker, h2.2.1, ← h2.2.2]
  field_simp
  rfl

/-- LS, p. 600 (printed error): the printed `φ(y) = ⟨x, y⟩/⟨x₁, x₁⟩` is false: with `X = ℝ`,
`φ = id`, `x₁ = 1` (so `y = 1`) and `x = 2`, `φ(y) = 1` while `⟨x, y⟩/⟨x₁, x₁⟩ = 2`. -/
theorem riesz_printed_counterexample :
    let φ := ContinuousLinearMap.id ℝ ℝ
    let y : ℝ := (φ 1 / inner ℝ (1 : ℝ) 1) • (1 : ℝ)
    φ y ≠ inner ℝ (2 : ℝ) y / inner ℝ (1 : ℝ) 1 := by
  intro φ y
  simp only [φ, y, ContinuousLinearMap.id_apply]
  simp

/-- LS, Remark, pp. 600–601: on a closed subspace `M`, if `y ∈ M` represents `φ` on `M`, then
`yt` represents `φ` on `M` iff `yt = y + ε` with `ε ∈ M⊥`. -/
theorem riesz_remark (M : Submodule ℝ E) (φ : M →L[ℝ] ℝ) {y : E}
    (hy : ∀ x : M, φ x = inner ℝ (x : E) y) (yt : E) :
    (∀ x : M, φ x = inner ℝ (x : E) yt) ↔ yt - y ∈ Mᗮ := by
  constructor
  · intro h
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [inner_sub_right, ← h ⟨u, hu⟩, ← hy ⟨u, hu⟩, sub_self]
  · intro h x
    have := Submodule.inner_right_of_mem_orthogonal x.2 h
    rw [inner_sub_right, sub_eq_zero] at this
    rw [hy x, this]

/-- LS, Remark, p. 600: if `M` is a complete proper subspace, a functional on `M` has more than
one representer in `X`: besides `y ∈ M`, `y + ε` for a nonzero `ε ∈ M⊥`. -/
theorem riesz_remark_many [CompleteSpace E] (M : Submodule ℝ E) [CompleteSpace M] (hM : M ≠ ⊤)
    (φ : M →L[ℝ] ℝ) :
    ∃ y₁ y₂ : E, y₁ ≠ y₂ ∧ (∀ x : M, φ x = inner ℝ (x : E) y₁) ∧
      ∀ x : M, φ x = inner ℝ (x : E) y₂ := by
  obtain ⟨y, hy, -⟩ := theorem_14_A_1 φ
  have hne : Mᗮ ≠ ⊥ := fun h => hM (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨ε, hε, hε0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hy' : ∀ x : M, φ x = inner ℝ (x : E) (y : E) := fun x => by
    rw [hy x, Submodule.coe_inner]
  refine ⟨y, y + ε, fun h => hε0 (by simpa using h.symm), hy', ?_⟩
  exact (riesz_remark M φ hy' (y + ε)).2 (by simpa using hε)

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Computing stochastic discount factors

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Appendix B of Chapter 14,
pp. 601–602.

Consumption is a function of a Markov state; from state `i` next period's state is `j` with
probability `P_ij`. Next period's consumptions are `c' : X → ℝ` and the continuation values
are `U(x_j) = log c'_j + R_j`, `R_j` not depending on `c'`.

* Time-separable log utility `U_t = log C_t + β∑_j P_ij U(x_j)`: `∂U_t/∂C_t = 1/C_t` and
  `∂U_t/∂C_{t+1,j} = βP_ij/C_{t+1,j}` (`appB_ts_deriv_now`, `appB_ts_deriv_next`); the marginal
  rate of substitution divided by `P_ij` is `m_{t+1,j} = β C_t/C_{t+1,j}` (`appB_ts_sdf`).
* Risk-sensitive `U_t = log C_t − βθ log ∑_j P_ij exp(−θ^{−1}U(x_j))`:
  `∂U_t/∂C_{t+1,j} = β exp(−θ^{−1}U(x_j)) P_ij /(∑_k exp(−θ^{−1}U(x_k))P_ik · C_{t+1,j})`
  (`appB_rs_deriv_next`) and `m_{t+1,j} = β(C_t/C_{t+1,j}) exp(−θ^{−1}U(x_j))/E_t exp(−θ^{−1}U)`
  (`appB_rs_sdf`), which is (14.7.12).
-/

namespace LS.AssetPricingEmpirics

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- LS, App. B, p. 601: `∂U_t/∂C_t = 1/C_t` for `U_t = log C_t + β∑_j P_ij U(x_j)`. -/
theorem appB_ts_deriv_now {C₀ : ℝ} (hC : 0 < C₀) (β : ℝ) (p R c' : X → ℝ) :
    HasDerivAt (fun x => Real.log x + β * ∑ k, p k * (Real.log (c' k) + R k)) (1 / C₀) C₀ := by
  have := (Real.hasDerivAt_log hC.ne').add_const (β * ∑ k, p k * (Real.log (c' k) + R k))
  simpa [one_div] using this

/-- LS, App. B, p. 601: `∂U_t/∂C_{t+1,j} = βP_ij/C_{t+1,j}`. -/
theorem appB_ts_deriv_next {c' : X → ℝ} (j : X) (hc : 0 < c' j) (C₀ β : ℝ) (p R : X → ℝ) :
    HasDerivAt (fun x => Real.log C₀ + β * ∑ k, p k * (Real.log (Function.update c' j x k) + R k))
      (β * (p j / c' j)) (c' j) := by
  have hsum : HasDerivAt (fun x => ∑ k, p k * (Real.log (Function.update c' j x k) + R k))
      (∑ k, if k = j then p j / c' j else 0) (c' j) := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, ↓reduceIte]
      have := ((Real.hasDerivAt_log hc.ne').add_const (R k)).const_mul (p k)
      simpa [div_eq_mul_inv] using this
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
      exact hasDerivAt_const _ _
  rw [Finset.sum_ite_eq' Finset.univ j] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  exact (hsum.const_mul β).const_add _

/-- LS, App. B, p. 601: dividing the marginal rate of substitution `(∂U_t/∂C_{t+1,j})/(∂U_t/∂C_t)`
by `P_ij` gives `m_{t+1,j} = βC_t/C_{t+1,j}`. -/
theorem appB_ts_sdf {C₀ c β p : ℝ} (hC : 0 < C₀) (hc : 0 < c) (hp : 0 < p) :
    β * (p / c) / (1 / C₀) / p = β * (C₀ / c) := by
  field_simp

/-- LS, App. B, pp. 601–602: for the risk-sensitive recursion
`U_t = log C_t − βθ log ∑_k P_ik exp(−θ^{−1}(log C_{t+1,k} + R_k))`,
`∂U_t/∂C_{t+1,j} = β exp(−θ^{−1}U(x_j)) P_ij /((∑_k P_ik exp(−θ^{−1}U(x_k))) C_{t+1,j})`. -/
theorem appB_rs_deriv_next {c' : X → ℝ} (j : X) (hc : 0 < c' j) {θ : ℝ} (hθ : θ ≠ 0)
    (C₀ β : ℝ) {p : X → ℝ} (hp : ∀ k, 0 ≤ p k) (hpj : 0 < p j) (R : X → ℝ) :
    HasDerivAt (fun x => Real.log C₀ - β * θ * Real.log (∑ k, p k *
        Real.exp (-(Real.log (Function.update c' j x k) + R k) / θ)))
      (β * (Real.exp (-(Real.log (c' j) + R j) / θ) * p j /
        ((∑ k, p k * Real.exp (-(Real.log (c' k) + R k) / θ)) * c' j))) (c' j) := by
  set S := ∑ k, p k * Real.exp (-(Real.log (c' k) + R k) / θ)
  have hS : 0 < S := by
    refine lt_of_lt_of_le (mul_pos hpj (Real.exp_pos (-(Real.log (c' j) + R j) / θ))) ?_
    exact Finset.single_le_sum (f := fun k => p k * Real.exp (-(Real.log (c' k) + R k) / θ))
      (fun k _ => mul_nonneg (hp k) (Real.exp_pos _).le) (Finset.mem_univ j)
  have hval : (∑ k, p k * Real.exp (-(Real.log (Function.update c' j (c' j) k) + R k) / θ)) = S :=
    by simp [S]
  have hsum : HasDerivAt (fun x => ∑ k, p k *
      Real.exp (-(Real.log (Function.update c' j x k) + R k) / θ))
      (∑ k, if k = j then p j * (Real.exp (-(Real.log (c' j) + R j) / θ) *
        (-(1 / c' j) / θ)) else 0) (c' j) := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, ↓reduceIte]
      have h1 : HasDerivAt (fun x => -(Real.log x + R k) / θ) (-(1 / c' k) / θ) (c' k) := by
        have := (((Real.hasDerivAt_log hc.ne').add_const (R k)).neg).div_const θ
        simpa [one_div] using this
      exact (h1.exp).const_mul (p k)
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
      exact hasDerivAt_const _ _
  rw [Finset.sum_ite_eq' Finset.univ j] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  have hlog := hsum.log (by rw [hval]; exact hS.ne')
  rw [hval] at hlog
  have := (hlog.const_mul (β * θ)).const_sub (Real.log C₀)
  convert this using 1
  field_simp

/-- LS, App. B, p. 602: dividing the marginal rate of substitution by `P_ij` gives the
risk-sensitive discount factor
`m_{t+1,j} = β(C_t/C_{t+1,j}) exp(−θ^{−1}U(x_j))/∑_k P_ik exp(−θ^{−1}U(x_k))`, i.e. (14.7.12). -/
theorem appB_rs_sdf {C₀ c e S β p : ℝ} (hC : 0 < C₀) (hc : 0 < c) (hS : 0 < S) (hp : 0 < p) :
    β * (e * p / (S * c)) / (1 / C₀) / p = β * (C₀ / c) * (e / S) := by
  field_simp

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A lognormal bond pricing model (Backus–Zin)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Appendix C of Chapter 14,
pp. 602–610.

`log m_{t+1} = −δ − e_z z_{t+1}`, `z_{t+1} = A_z z_t + C_z w_{t+1}` (14.C.1), with `w` vectors of
independent `N(0, 1)` shocks.

* (14.C.2): `log E_t m_{t+1} = −δ − e_zA_z z_t + e_zC_zC_z′e_z′/2` (`eq_14_C_2`).
* The mapping into §14.11.2 (p. 603): with `µ = 0`, `φ = A_z`, `C = C_z`, `λ₀′ = e_zC_z`,
  `λ_z = 0`, `δ₁′ = e_zA_z` and `δ₀ + λ₀′λ₀/2 = δ`, the exponential quadratic discount factor
  (14.11.4) is (14.C.1) (`bz_mapping`).
* (14.C.3): the pathwise sum `−∑_{j=1}^n log m_{t+j} = nδ + e_z(A_z + ⋯ + A_z^n)z_t +
  ∑_i e_z(I + ⋯ + A_z^{n−1−i})C_z w_{t+1+i}` (`bz_path_eq`, `eq_14_C_3`).
* (14.C.4)–(14.C.5): `σ_n²` (`bz_sigma2`) with (14.C.4b)–(14.C.4c) (`eq_14_C_4b`, `eq_14_C_4c`),
  `log E_t[m_{t+1}⋯m_{t+n}] = µ_{nt} + σ_n²/2` (`eq_14_C_4`) and the yields
  `y_t(n) = δ − σ_n²/(2n) + n^{−1}e_z(A_z + ⋯ + A_z^n)z_t` (`eq_14_C_5`).
* (14.C.6): the expectations-theory yield is the average of `E_t(−log m_{t+j}) = δ + e_zA_z^jz_t`,
  `j = 1, …, n` (`bz_expected_logm`, `eq_14_C_6`); the expected future one-period *yield* is
  `δ − σ₁²/2 + e_zA_z^{j+1}z_t` (`bz_expected_short_yield`).
* §14.C.1: with `E z = 0` the mean term structure is `δ − σ_n²/(2n)` (`bz_mean_yield`), rising
  from `j` to `j + 1` iff `σ_{j+1}²/(j+1) < σ_j²/j` (`bz_slope`); (14.C.8) and
  `σ₁² > σ₂²/2 ⇒ cov_t(log m_{t+1}, log m_{t+2}) < 0` (`eq_14_C_8`, `bz_cov_logm`,
  `bz_upward_slope_neg_cov`).
* (14.C.7): the state-space form with `X = [1; z]`, `A_o = diag(1, A_z)` (`bz_Ao`,
  `eq_14_C_7`); `A_o` always has the eigenvalue `1` (`bz_Ao_eigenvalue_one`).
* §14.C.2: the Backus–Zin matrix `A_z` (`bz_Az`) has characteristic polynomial
  `(λ² − φ₁λ − φ₂)λ³` (`bz_charpoly`), so its eigenvalues do not depend on `θ(L)`; for the
  estimated `φ(L)` its real eigenvalues lie in `(−1, 1)` (`bz_eigenvalues_lt_one`), and the zeros
  of `φ` and the real zeros of `θ` exceed one in modulus (`bz_phi_zeros`, `bz_theta_real_zeros`).
  The state must be `x_t = −log m_t − δ`, not `log m_t` (`bz_state_label_printed`,
  `bz_arma_state`).

Departures: the printed mapping lists five values for six slots; the printed claim that the
zeros of `φ(L)` and `θ(L)` make all eigenvalues of `A_o` less than one is false (`A_o` has the
eigenvalue `1`, and `θ` does not affect the eigenvalues of `A_z`); the state's first component
is `−log m_t − δ`; `E_t y_{1,t+j}` is `δ − σ₁²/2 + e_zA_z^{j+1}z_t`, not `δ + e_zA_z^jz_t`.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `e·(C_z w) = (C_z′e)·w`. -/
theorem bz_dot_mulVec (e : ι → ℝ) (Cz : Matrix ι κ ℝ) (w : κ → ℝ) :
    e ⬝ᵥ (Cz *ᵥ w) = (Czᵀ *ᵥ e) ⬝ᵥ w := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- `|C_z′e|² = e C_zC_z′ e′`. -/
theorem bz_norm_sq (e : ι → ℝ) (Cz : Matrix ι κ ℝ) :
    (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) = e ⬝ᵥ ((Cz * Czᵀ) *ᵥ e) := by
  rw [← mulVec_mulVec, bz_dot_mulVec e Cz (Czᵀ *ᵥ e)]

/-- LS, (14.C.2), p. 603: `log E_t m_{t+1} = −δ − e_zA_z z_t + e_zC_zC_z′e_z′/2`. -/
theorem eq_14_C_2 {w : κ → Ω → ℝ} (hind : iIndepFun w P)
    (hlaw : ∀ k, HasLaw (w k) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) :
    Real.log (∫ ω, Real.exp (-δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => w k ω)) ∂P) =
      -δ - e ⬝ᵥ (Az *ᵥ z) + e ⬝ᵥ ((Cz * Czᵀ) *ᵥ e) / 2 := by
  have h : ∀ ω, -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => w k ω) =
      (-δ - e ⬝ᵥ (Az *ᵥ z)) + (-(Czᵀ *ᵥ e)) ⬝ᵥ fun k => w k ω := by
    intro ω
    rw [dotProduct_add, bz_dot_mulVec e Cz, neg_dotProduct]
    ring
  simp only [h]
  rw [affine_integral_exp hind hlaw, Real.log_exp, neg_dotProduct, dotProduct_neg, neg_neg,
    bz_norm_sq]

/-- LS, p. 603, the mapping into the §14.11.2 model (corrected): with `δ₁ = A_z′e_z′`,
`λ₀ = C_z′e_z′`, `λ_z = 0` and `δ₀ = δ − λ₀′λ₀/2`, the exponential quadratic discount factor
`−(δ₀ + δ₁′z) − λ₀′λ₀/2 − λ₀′w′` equals `−δ − e_z(A_z z + C_z w′)`. -/
theorem bz_mapping (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (w : κ → ℝ) :
    -((δ - (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) / 2) + (Azᵀ *ᵥ e) ⬝ᵥ z) -
        (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) / 2 - (Czᵀ *ᵥ e) ⬝ᵥ w =
      -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ w) := by
  rw [dotProduct_add, bz_dot_mulVec e Cz w, bz_dot_mulVec e Az z]
  ring

variable [DecidableEq ι]

/-- `S_j = I + A_z + ⋯ + A_z^{j−1}`. -/
def bz_S (Az : Matrix ι ι ℝ) (j : ℕ) : Matrix ι ι ℝ := ∑ l ∈ Finset.range j, Az ^ l

/-- The state path `z_{t+j}` driven by the shocks `W i = w_{t+1+i}`: `z_{t+j+1} = A_z z_{t+j} +
C_z W j` (14.C.1b). -/
def bz_path (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (z : ι → ℝ) (W : ℕ → κ → ℝ) : ℕ → ι → ℝ
  | 0 => z
  | j + 1 => Az *ᵥ bz_path Az Cz z W j + Cz *ᵥ W j

/-- LS, p. 603: iterating (14.C.1b), `z_{t+j} = A_z^jz_t + ∑_{i<j} A_z^{j−1−i}C_z w_{t+1+i}`. -/
theorem bz_path_eq (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (z : ι → ℝ) (W : ℕ → κ → ℝ)
    (j : ℕ) :
    bz_path Az Cz z W j = Az ^ j *ᵥ z + ∑ i ∈ Finset.range j, (Az ^ (j - 1 - i) * Cz) *ᵥ W i := by
  induction j with
  | zero => simp [bz_path]
  | succ j ih =>
    rw [bz_path, ih, mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_sum, Finset.sum_range_succ,
      add_assoc]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      congr 3
      omega
    · simp

/-- LS, (14.C.3), p. 603: `∑_{j=1}^n e_z z_{t+j} = e_z(A_z + ⋯ + A_z^n)z_t +
∑_{i<n} e_z S_{n−i} C_z w_{t+1+i}` with `S_k = I + ⋯ + A_z^{k−1}`; hence
`−∑_{j=1}^n log m_{t+j} = nδ + ∑_{j=1}^n e_z z_{t+j}`. -/
theorem eq_14_C_3 (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e z : ι → ℝ) (W : ℕ → κ → ℝ)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, e ⬝ᵥ bz_path Az Cz z W (j + 1) =
      e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z) +
        ∑ i ∈ Finset.range n, e ⬝ᵥ ((bz_S Az (n - i) * Cz) *ᵥ W i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, bz_path_eq, Finset.sum_range_succ (fun j => Az ^ (j + 1)),
      add_mulVec, dotProduct_add, dotProduct_add, dotProduct_sum]
    have hsplit : ∀ i ∈ Finset.range (n + 1), e ⬝ᵥ ((bz_S Az (n + 1 - i) * Cz) *ᵥ W i) =
        e ⬝ᵥ ((bz_S Az (n - i) * Cz) *ᵥ W i) + e ⬝ᵥ ((Az ^ (n + 1 - 1 - i) * Cz) *ᵥ W i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [show n + 1 - i = (n - i) + 1 by omega, bz_S, Finset.sum_range_succ, ← bz_S,
        Matrix.add_mul,
        add_mulVec, dotProduct_add, show n + 1 - 1 - i = n - i by omega]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ
      (fun i => e ⬝ᵥ ((bz_S Az (n - i) * Cz) *ᵥ W i))]
    simp only [Nat.sub_self, bz_S, Finset.range_zero, Finset.sum_empty, Matrix.zero_mul,
      zero_mulVec, dotProduct_zero, add_zero]
    ring

/-- LS, (14.C.4), p. 603: `u_j = C_z′S_j′e_z′`, so that `e_zS_jC_zC_z′S_j′e_z′ = u_j·u_j`. -/
def bz_u (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) (j : ℕ) : κ → ℝ :=
  Czᵀ *ᵥ ((bz_S Az j)ᵀ *ᵥ e)

/-- LS, (14.C.4b)–(14.C.4c), p. 603: `σ_n² = ∑_{j=1}^n e_zS_jC_zC_z′S_j′e_z′`. -/
def bz_sigma2 (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, bz_u Az Cz e (j + 1) ⬝ᵥ bz_u Az Cz e (j + 1)

/-- `u_j·u_j = e_z S_jC_zC_z′S_j′ e_z′`. -/
theorem bz_u_sq (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) (j : ℕ) :
    bz_u Az Cz e j ⬝ᵥ bz_u Az Cz e j =
      e ⬝ᵥ ((bz_S Az j * Cz * Czᵀ * (bz_S Az j)ᵀ) *ᵥ e) := by
  unfold bz_u
  rw [bz_norm_sq, ← bz_dot_mulVec e (bz_S Az j) ((Cz * Czᵀ) *ᵥ ((bz_S Az j)ᵀ *ᵥ e)),
    mulVec_mulVec, mulVec_mulVec]
  simp only [Matrix.mul_assoc]

/-- LS, (14.C.4b), p. 603: `σ₁² = e_zC_zC_z′e_z′`. -/
theorem eq_14_C_4b (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) :
    bz_sigma2 Az Cz e 1 = e ⬝ᵥ ((Cz * Czᵀ) *ᵥ e) := by
  simp [bz_sigma2, bz_u, bz_S, bz_norm_sq]

/-- LS, (14.C.4c), p. 603: `σ_{n+1}² = σ_n² + e_z(I + ⋯ + A_z^n)C_zC_z′(I + ⋯ + A_z^n)′e_z′`. -/
theorem eq_14_C_4c (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) (n : ℕ) :
    bz_sigma2 Az Cz e (n + 1) = bz_sigma2 Az Cz e n +
      e ⬝ᵥ ((bz_S Az (n + 1) * Cz * Czᵀ * (bz_S Az (n + 1))ᵀ) *ᵥ e) := by
  rw [bz_sigma2, Finset.sum_range_succ, ← bz_sigma2, bz_u_sq]

/-- The shocks of periods `t+1, …, t+n` as a sequence (zero beyond `n`). -/
noncomputable def bz_W {n : ℕ} (w : Fin n × κ → Ω → ℝ) (ω : Ω) : ℕ → κ → ℝ :=
  fun i k => if h : i < n then w (⟨i, h⟩, k) ω else 0

/-- LS, (14.C.3)–(14.C.4), p. 603: the conditional distribution of `log m_{t+1} + ⋯ +
log m_{t+n}` is `N(µ_{nt}, σ_n²)`; in particular
`log E_t[m_{t+1}⋯m_{t+n}] = µ_{nt} + σ_n²/2` with
`µ_{nt} = −[nδ + e_z(A_z + ⋯ + A_z^n)z_t]`. -/
theorem eq_14_C_4 {n : ℕ} {w : Fin n × κ → Ω → ℝ} (hind : iIndepFun w P)
    (hlaw : ∀ p, HasLaw (w p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) :
    Real.log (∫ ω, Real.exp (∑ j ∈ Finset.range n,
        (-δ - e ⬝ᵥ bz_path Az Cz z (bz_W w ω) (j + 1))) ∂P) =
      -(n * δ + e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z)) +
        bz_sigma2 Az Cz e n / 2 := by
  set a : Fin n × κ → ℝ := fun p => bz_u Az Cz e (n - p.1) p.2
  have hshock : ∀ ω, ∑ i ∈ Finset.range n, e ⬝ᵥ ((bz_S Az (n - i) * Cz) *ᵥ bz_W w ω i) =
      ∑ p, a p * w p ω := by
    intro ω
    rw [← Fin.sum_univ_eq_sum_range (fun i => e ⬝ᵥ ((bz_S Az (n - i) * Cz) *ᵥ bz_W w ω i)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, bz_dot_mulVec e (bz_S Az (n - i)) (Cz *ᵥ bz_W w ω i),
      bz_dot_mulVec ((bz_S Az (n - i))ᵀ *ᵥ e) Cz (bz_W w ω i)]
    simp only [dotProduct, bz_W, i.isLt, ↓reduceDIte, Fin.eta, a, bz_u]
  have hexp : ∀ ω, ∑ j ∈ Finset.range n, (-δ - e ⬝ᵥ bz_path Az Cz z (bz_W w ω) (j + 1)) =
      -(n * δ + e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z)) + ∑ p, (-a p) * w p ω := by
    intro ω
    rw [Finset.sum_sub_distrib, eq_14_C_3, hshock]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, neg_mul,
      Finset.sum_neg_distrib]
    ring
  simp only [hexp]
  rw [lognormal_integral_exp_shocks hind hlaw, Real.log_exp]
  congr 2
  rw [Fintype.sum_prod_type]
  simp only [neg_sq, a]
  rw [bz_sigma2, ← Finset.sum_range_reflect]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ k, bz_u Az Cz e (n - i) k ^ 2) n]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show n - 1 - j + 1 = n - j by omega]
  simp only [dotProduct, sq]

/-- LS, (14.C.5), p. 604: the yield `y_t(n) = −n^{−1}log E_t[m_{t+1}⋯m_{t+n}]` is
`δ − σ_n²/(2n) + n^{−1}e_z(A_z + ⋯ + A_z^n)z_t`. -/
theorem eq_14_C_5 {n : ℕ} (hn : n ≠ 0) {w : Fin n × κ → Ω → ℝ} (hind : iIndepFun w P)
    (hlaw : ∀ p, HasLaw (w p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) :
    -Real.log (∫ ω, Real.exp (∑ j ∈ Finset.range n,
        (-δ - e ⬝ᵥ bz_path Az Cz z (bz_W w ω) (j + 1))) ∂P) / n =
      δ - bz_sigma2 Az Cz e n / (2 * n) +
        e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z) / n := by
  rw [eq_14_C_4 hind hlaw]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp
  ring

omit [Fintype κ] in
/-- A coordinate of the shock sequence is integrable with mean zero. -/
theorem bz_W_mean [IsProbabilityMeasure P] {n : ℕ} {w : Fin n × κ → Ω → ℝ}
    (hlaw : ∀ p, HasLaw (w p) (gaussianReal 0 1) P) (i : ℕ) (k : κ) :
    Integrable (fun ω => bz_W w ω i k) P ∧ ∫ ω, bz_W w ω i k ∂P = 0 := by
  by_cases h : i < n
  · simp only [bz_W, h, ↓reduceDIte]
    have hl := hlaw (⟨i, h⟩, k)
    refine ⟨hl.integrable_comp (memLp_one_iff_integrable.1
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top)), ?_⟩
    rw [hl.integral_eq, integral_id_gaussianReal]
  · simp [bz_W, h]

/-- LS, p. 604: `E_t(−log m_{t+j}) = δ + e_zA_z^jz_t` (the shocks have mean zero). -/
theorem bz_expected_logm [IsProbabilityMeasure P] {n : ℕ} {w : Fin n × κ → Ω → ℝ}
    (hlaw : ∀ p, HasLaw (w p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) (j : ℕ) :
    ∫ ω, -(-δ - e ⬝ᵥ bz_path Az Cz z (bz_W w ω) j) ∂P = δ + e ⬝ᵥ (Az ^ j *ᵥ z) := by
  have e1 : ∀ ω, -(-δ - e ⬝ᵥ bz_path Az Cz z (bz_W w ω) j) =
      (δ + e ⬝ᵥ (Az ^ j *ᵥ z)) + ∑ i ∈ Finset.range j, ∑ k,
        ((Az ^ (j - 1 - i) * Cz)ᵀ *ᵥ e) k * bz_W w ω i k := by
    intro ω
    rw [bz_path_eq, dotProduct_add, dotProduct_sum, Finset.sum_congr rfl fun i _ =>
      bz_dot_mulVec e (Az ^ (j - 1 - i) * Cz) (bz_W w ω i)]
    simp only [dotProduct]
    ring
  simp only [e1]
  have hint : ∀ i k, Integrable (fun ω => ((Az ^ (j - 1 - i) * Cz)ᵀ *ᵥ e) k *
      bz_W w ω i k) P := fun i k => (bz_W_mean hlaw i k).1.const_mul _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun k _ => hint i k), integral_const, integral_finsetSum _
    fun i _ => integrable_finsetSum _ fun k _ => hint i k]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [Finset.sum_eq_zero fun i _ => by
    rw [integral_finsetSum _ fun k _ => hint i k]
    exact Finset.sum_eq_zero fun k _ => by
      rw [integral_const_mul, (bz_W_mean hlaw i k).2, mul_zero], add_zero]

/-- LS, p. 604 (corrected index): the one-period yield at `t + j`,
`y_{t+j}(1) = δ − σ₁²/2 + e_zA_z z_{t+j}` (14.C.5), has
`E_t y_{t+j}(1) = δ − σ₁²/2 + e_zA_z^{j+1}z_t`. -/
theorem bz_expected_short_yield [IsProbabilityMeasure P] {n : ℕ} {w : Fin n × κ → Ω → ℝ}
    (hlaw : ∀ p, HasLaw (w p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) (j : ℕ) :
    ∫ ω, (δ - bz_sigma2 Az Cz e 1 / 2 + e ⬝ᵥ (Az *ᵥ bz_path Az Cz z (bz_W w ω) j)) ∂P =
      δ - bz_sigma2 Az Cz e 1 / 2 + e ⬝ᵥ (Az ^ (j + 1) *ᵥ z) := by
  have h := bz_expected_logm hlaw (δ - bz_sigma2 Az Cz e 1 / 2) (Azᵀ *ᵥ e) z Az Cz j
  have e1 : ∀ ω, e ⬝ᵥ (Az *ᵥ bz_path Az Cz z (bz_W w ω) j) =
      (Azᵀ *ᵥ e) ⬝ᵥ bz_path Az Cz z (bz_W w ω) j := fun ω => bz_dot_mulVec e Az _
  simp only [e1]
  have e2 : (Azᵀ *ᵥ e) ⬝ᵥ (Az ^ j *ᵥ z) = e ⬝ᵥ (Az ^ (j + 1) *ᵥ z) := by
    rw [← bz_dot_mulVec, mulVec_mulVec, ← pow_succ']
  rw [← e2, ← h]
  congr 1
  funext ω
  ring

/-- LS, (14.C.6), p. 604: the expectations-theory yield is the average over `j = 1, …, n` of
`δ + e_zA_z^jz_t = E_t(−log m_{t+j})`, and it differs from (14.C.5) by the variance term
`σ_n²/(2n)`. -/
theorem eq_14_C_6 {n : ℕ} (hn : n ≠ 0) (δ σ2 : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ) :
    (∑ j ∈ Finset.range n, (δ + e ⬝ᵥ (Az ^ (j + 1) *ᵥ z))) / n =
        δ + e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z) / n ∧
      (δ - σ2 / (2 * n) + e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z) / n) -
        (δ + e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z) / n) = -(σ2 / (2 * n)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨?_, by ring⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_mulVec,
    dotProduct_sum]
  field_simp

/-- LS, (14.C.6), p. 604 (printed form): `E_t y_{1,t+j} = δ + e_zA_z^jz_t` is off by one period
and drops `−σ₁²/2`: with one state, `A_z = 0`, `C_z = 1`, `e_z = 1`, `z_t = 0`, `j = 0`, the
expected one-period yield is `δ − 1/2`, not `δ`. -/
theorem bz_short_yield_printed_counterexample (δ : ℝ) :
    let Az : Matrix Unit Unit ℝ := 0
    let Cz : Matrix Unit Unit ℝ := 1
    let e : Unit → ℝ := fun _ => 1
    δ - bz_sigma2 Az Cz e 1 / 2 + e ⬝ᵥ (Az ^ (0 + 1) *ᵥ fun _ => 0) ≠
      δ + e ⬝ᵥ (Az ^ 0 *ᵥ fun _ => 0) := by
  intro Az Cz e
  rw [eq_14_C_4b]
  simp [Az, Cz, e, dotProduct]

omit [DecidableEq ι] in
/-- LS, §14.C.1, p. 605: if the state has mean zero, the mean yield is `E y_t(n) = δ −
σ_n²/(2n)`. -/
theorem bz_mean_yield [IsProbabilityMeasure P] {Z : Ω → ι → ℝ}
    (hZ : ∀ i, Integrable (fun ω => Z ω i) P) (hZ0 : ∀ i, ∫ ω, Z ω i ∂P = 0) (δ c : ℝ)
    (g : ι → ℝ) (M : Matrix ι ι ℝ) :
    ∫ ω, (δ - c + g ⬝ᵥ (M *ᵥ Z ω)) ∂P = δ - c := by
  have e1 : ∀ ω, δ - c + g ⬝ᵥ (M *ᵥ Z ω) = (δ - c) + ∑ i, (Mᵀ *ᵥ g) i * Z ω i := by
    intro ω
    rw [bz_dot_mulVec]
    rfl
  simp only [e1]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => (hZ i).const_mul _),
    integral_const, integral_finsetSum _ fun i _ => (hZ i).const_mul _]
  simp [integral_const_mul, hZ0]

/-- LS, §14.C.1, p. 605: the mean term structure rises from `j` to `j + 1` iff
`σ_{j+1}²/(j+1) < σ_j²/j`. -/
theorem bz_slope (δ s₁ s₂ : ℝ) (j : ℕ) :
    δ - s₁ / (2 * j) < δ - s₂ / (2 * (j + 1)) ↔ s₂ / (j + 1) < s₁ / j := by
  constructor <;> intro h
  · have : s₂ / (2 * (j + 1)) < s₁ / (2 * j) := by linarith
    rw [mul_comm 2, mul_comm 2, ← div_div, ← div_div] at this
    linarith
  · have : s₂ / (j + 1) / 2 < s₁ / j / 2 := by linarith
    rw [div_div, div_div, mul_comm _ (2 : ℝ), mul_comm _ (2 : ℝ)] at this
    linarith

/-- LS, (14.C.4) at `n = 2`: `σ₂² = u·u + (u + v)·(u + v)` with `u = C_z′e_z′`,
`v = C_z′A_z′e_z′`. -/
theorem bz_sigma2_two (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) :
    bz_sigma2 Az Cz e 2 = (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) +
      (Czᵀ *ᵥ e + Czᵀ *ᵥ (Azᵀ *ᵥ e)) ⬝ᵥ (Czᵀ *ᵥ e + Czᵀ *ᵥ (Azᵀ *ᵥ e)) := by
  have h1 : bz_u Az Cz e 1 = Czᵀ *ᵥ e := by simp [bz_u, bz_S]
  have h2 : bz_u Az Cz e 2 = Czᵀ *ᵥ e + Czᵀ *ᵥ (Azᵀ *ᵥ e) := by
    simp only [bz_u, bz_S, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one, transpose_add, transpose_one, add_mulVec, one_mulVec, mulVec_add]
  simp only [bz_sigma2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    h1, h2]

/-- `cov(c₁ + a·ξ, c₂ + b·ξ) = a·b` for independent standard normal shocks. -/
theorem bz_cov_affine [IsProbabilityMeasure P] {ν : Type*} [Fintype ν] {ξ : ν → Ω → ℝ}
    (hind : iIndepFun ξ P) (hlaw : ∀ p, HasLaw (ξ p) (gaussianReal 0 1) P) (c₁ c₂ : ℝ)
    (a b : ν → ℝ) :
    cov[fun ω => c₁ + ∑ p, a p * ξ p ω, fun ω => c₂ + ∑ p, b p * ξ p ω; P] = ∑ p, a p * b p := by
  have hL : ∀ p, MemLp (ξ p) 2 P := fun p => (hlaw p).memLp (memLp_id_gaussianReal 2)
  have hI : ∀ c : ν → ℝ, Integrable (fun ω => ∑ p, c p * ξ p ω) P := fun c =>
    integrable_finsetSum _ fun p _ => ((hL p).integrable one_le_two).const_mul (c p)
  rw [covariance_const_add_left (hI a), covariance_const_add_right (hI b),
    lognormal_cov_shocks hind hlaw]

omit [DecidableEq ι] in
/-- The two log discount factors `log m_{t+1}`, `log m_{t+2}` written on the shocks
`ξ (0, ·) = w_{t+1}`, `ξ (1, ·) = w_{t+2}`. -/
theorem bz_logm_two (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ)
    (ξ : Fin 2 × κ → ℝ) :
    -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k)) =
        (-δ - e ⬝ᵥ (Az *ᵥ z)) +
          ∑ p, (if p.1 = 0 then -(Czᵀ *ᵥ e) p.2 else 0) * ξ p ∧
      -δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k)) + Cz *ᵥ fun k => ξ (1, k)) =
        (-δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z))) +
          ∑ p, (if p.1 = 0 then -(Czᵀ *ᵥ (Azᵀ *ᵥ e)) p.2 else -(Czᵀ *ᵥ e) p.2) * ξ p := by
  have h10 : ¬((1 : Fin 2) = 0) := by decide
  constructor
  · rw [dotProduct_add, bz_dot_mulVec e Cz, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [dotProduct, ↓reduceIte, h10, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
      Finset.sum_neg_distrib]
    ring
  · rw [mulVec_add, dotProduct_add, dotProduct_add, bz_dot_mulVec e Cz,
      bz_dot_mulVec e Az (Cz *ᵥ _), bz_dot_mulVec (Azᵀ *ᵥ e) Cz, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    simp only [dotProduct, ↓reduceIte, h10, neg_mul, Finset.sum_neg_distrib]
    ring

omit [DecidableEq ι] in
/-- LS, p. 605: for the two-period shocks, `var_t log m_{t+1} = u·u`,
`var_t log m_{t+2} = u·u + v·v` and `cov_t(log m_{t+1}, log m_{t+2}) = u·v`
(`u = C_z′e_z′`, `v = C_z′A_z′e_z′`). -/
theorem bz_cov_logm [IsProbabilityMeasure P] {ξ : Fin 2 × κ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ p, HasLaw (ξ p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) :
    let m1 := fun ω => -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω)
    let m2 := fun ω => -δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω) +
      Cz *ᵥ fun k => ξ (1, k) ω)
    cov[m1, m1; P] = (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) ∧
      cov[m2, m2; P] = (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) +
        (Czᵀ *ᵥ (Azᵀ *ᵥ e)) ⬝ᵥ (Czᵀ *ᵥ (Azᵀ *ᵥ e)) ∧
      cov[m1, m2; P] = (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ (Azᵀ *ᵥ e)) := by
  intro m1 m2
  have h1 : m1 = fun ω => (-δ - e ⬝ᵥ (Az *ᵥ z)) +
      ∑ p, (if p.1 = 0 then -(Czᵀ *ᵥ e) p.2 else 0) * ξ p ω :=
    funext fun ω => (bz_logm_two δ e z Az Cz fun p => ξ p ω).1
  have h2 : m2 = fun ω => (-δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z))) +
      ∑ p, (if p.1 = 0 then -(Czᵀ *ᵥ (Azᵀ *ᵥ e)) p.2 else -(Czᵀ *ᵥ e) p.2) * ξ p ω :=
    funext fun ω => (bz_logm_two δ e z Az Cz fun p => ξ p ω).2
  rw [h1, h2, bz_cov_affine hind hlaw, bz_cov_affine hind hlaw, bz_cov_affine hind hlaw]
  have h10 : ¬((1 : Fin 2) = 0) := by decide
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, h10, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, dotProduct, neg_mul_neg]
  refine ⟨trivial, ?_, trivial⟩
  ring

/-- LS, (14.C.8), p. 605: `var_t(log m_{t+1} + log m_{t+2}) = var_t log m_{t+1} +
var_t log m_{t+2} + 2cov_t(log m_{t+1}, log m_{t+2})`, and this is `σ₂²` of (14.C.4). -/
theorem eq_14_C_8 [IsProbabilityMeasure P] {ξ : Fin 2 × κ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ p, HasLaw (ξ p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) :
    let m1 := fun ω => -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω)
    let m2 := fun ω => -δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω) +
      Cz *ᵥ fun k => ξ (1, k) ω)
    cov[m1, m1; P] + cov[m2, m2; P] + 2 * cov[m1, m2; P] = bz_sigma2 Az Cz e 2 := by
  intro m1 m2
  obtain ⟨h1, h2, h3⟩ := bz_cov_logm hind hlaw δ e z Az Cz
  rw [h1, h2, h3, bz_sigma2_two]
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm (Czᵀ *ᵥ (Azᵀ *ᵥ e)) (Czᵀ *ᵥ e)]
  ring

/-- LS, p. 605: a mean term structure rising from one to two periods (`σ₁² > σ₂²/2`) can occur
only if `cov_t(log m_{t+1}, log m_{t+2}) < 0`: the log discount factor is negatively serially
correlated. -/
theorem bz_upward_slope_neg_cov [IsProbabilityMeasure P] {ξ : Fin 2 × κ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hlaw : ∀ p, HasLaw (ξ p) (gaussianReal 0 1) P) (δ : ℝ)
    (e z : ι → ℝ) (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ)
    (h : bz_sigma2 Az Cz e 2 / 2 < bz_sigma2 Az Cz e 1) :
    cov[fun ω => -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω),
      fun ω => -δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω) +
        Cz *ᵥ fun k => ξ (1, k) ω); P] < 0 := by
  obtain ⟨-, -, h3⟩ := bz_cov_logm hind hlaw δ e z Az Cz
  rw [h3]
  rw [bz_sigma2_two, eq_14_C_4b, ← bz_norm_sq] at h
  have hv : 0 ≤ (Czᵀ *ᵥ (Azᵀ *ᵥ e)) ⬝ᵥ (Czᵀ *ᵥ (Azᵀ *ᵥ e)) :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm (Czᵀ *ᵥ (Azᵀ *ᵥ e)) (Czᵀ *ᵥ e)]
    at h
  linarith

/-- LS, (14.C.7), p. 604: `A_o = diag(1, A_z)` on the augmented state `X = [1; z]`. -/
def bz_Ao (Az : Matrix ι ι ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := fromBlocks 1 0 0 Az

/-- LS, (14.C.7), p. 604: the augmented state `X_t = [1; z_t]`. -/
def bz_X (z : ι → ℝ) : Unit ⊕ ι → ℝ := Sum.elim (fun _ => 1) z

/-- LS, (14.C.7), p. 604: `C = [0; C_z]`. -/
def bz_C (Cz : Matrix ι κ ℝ) : Matrix (Unit ⊕ ι) κ ℝ := fromRows 0 Cz

omit [DecidableEq ι] in
/-- LS, (14.C.7), p. 604: the state-space form `X_{t+1} = A_oX_t + Cw_{t+1}` reproduces
(14.C.1b), and each yield (and `log m_t`) is a linear function `G_n X_t` of the augmented state. -/
theorem eq_14_C_7 (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (z : ι → ℝ) (w : κ → ℝ) :
    bz_Ao Az *ᵥ bz_X z + bz_C Cz *ᵥ w = bz_X (Az *ᵥ z + Cz *ᵥ w) ∧
      ∀ (a : ℝ) (g : ι → ℝ), Sum.elim (fun _ => a) g ⬝ᵥ bz_X z = a + g ⬝ᵥ z := by
  refine ⟨?_, fun a g => ?_⟩
  · funext x
    rcases x with u | i
    · simp [bz_Ao, bz_X, bz_C, fromBlocks_mulVec, fromRows_mulVec]
    · simp [bz_Ao, bz_X, bz_C, fromBlocks_mulVec, fromRows_mulVec]
  · simp [bz_X, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq ι] in
/-- LS, p. 606 (printed error): `A_o` always has the eigenvalue `1` (eigenvector `[1; 0]`, the
constant state), so its eigenvalues are never all less than one in modulus. -/
theorem bz_Ao_eigenvalue_one (Az : Matrix ι ι ℝ) :
    bz_Ao Az *ᵥ bz_X 0 = bz_X 0 ∧ bz_X (0 : ι → ℝ) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · have := (eq_14_C_7 Az (0 : Matrix ι Unit ℝ) 0 0).1
    simpa [bz_C] using this
  · have := congrFun h (Sum.inl ())
    simp [bz_X] at this

/-- LS, §14.C.2, p. 606: Backus and Zin's `A_z` for the state
`[x_t, x_{t−1}, w_t, w_{t−1}, w_{t−2}]` (blocks `Fin 2 ⊕ Fin 3`). -/
def bz_Az (φ₁ φ₂ θ₁ θ₂ θ₃ σ : ℝ) : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ :=
  fromBlocks !![φ₁, φ₂; 1, 0] !![θ₁ * σ, θ₂ * σ, θ₃ * σ; 0, 0, 0] 0
    !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- LS, §14.C.2, p. 606: the characteristic polynomial of Backus and Zin's `A_z` is
`(λ² − φ₁λ − φ₂)λ³`: its eigenvalues are `0` and the reciprocals of the zeros of `φ`, and do not
depend on `θ(L)`. -/
theorem bz_charpoly (φ₁ φ₂ θ₁ θ₂ θ₃ σ l : ℝ) :
    (l • (1 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ) - bz_Az φ₁ φ₂ θ₁ θ₂ θ₃ σ).det =
      (l ^ 2 - φ₁ * l - φ₂) * l ^ 3 := by
  have h : l • (1 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ) - bz_Az φ₁ φ₂ θ₁ θ₂ θ₃ σ =
      fromBlocks (l • 1 - !![φ₁, φ₂; 1, 0]) (-!![θ₁ * σ, θ₂ * σ, θ₃ * σ; 0, 0, 0]) 0
        (l • 1 - !![0, 0, 0; 1, 0, 0; 0, 1, 0]) := by
    rw [← fromBlocks_one, fromBlocks_smul, bz_Az, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [h, det_fromBlocks_zero₂₁, det_fin_two, det_fin_three]
  simp
  ring

/-- LS, §14.C.2, p. 606: with Backus and Zin's `φ(L) = 1 − 1.031253L + .073191L²`
(`φ₁ = 1.031253`, `φ₂ = −.073191`), every real eigenvalue of `A_z` lies in `(−1, 1)`, whatever
`θ(L)` and `σ`. -/
theorem bz_eigenvalues_lt_one (θ₁ θ₂ θ₃ σ l : ℝ)
    (h : (l • (1 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ) -
      bz_Az 1.031253 (-0.073191) θ₁ θ₂ θ₃ σ).det = 0) : |l| < 1 := by
  rw [bz_charpoly] at h
  rcases mul_eq_zero.1 h with h | h
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (l - 0.5)]
  · have : l = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h
    rw [this, abs_zero]
    norm_num

/-- LS, §14.C.3, p. 606: the zeros of Backus and Zin's `φ(z) = 1 − 1.031253z + .073191z²` are
real (positive discriminant) and exceed one in modulus. -/
theorem bz_phi_zeros :
    0 < (1.031253 : ℝ) ^ 2 - 4 * 0.073191 ∧
      ∀ x : ℝ, 1 - 1.031253 * x + 0.073191 * x ^ 2 = 0 → 1 < |x| := by
  refine ⟨by norm_num, fun x hx => ?_⟩
  by_contra hc
  rw [not_lt, abs_le] at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc.2) (by linarith : (0 : ℝ) ≤ x + 1)]

/-- LS, §14.C.3, p. 606: the real zeros of Backus and Zin's
`θ(z) = 1 − 1.031448z + .073011z² + .000322z³` exceed one in modulus. -/
theorem bz_theta_real_zeros (x : ℝ)
    (hx : 1 - 1.031448 * x + 0.073011 * x ^ 2 + 0.000322 * x ^ 3 = 0) : 1 < |x| := by
  by_contra hc
  rw [not_lt, abs_le] at hc
  have h1 : 0 ≤ 1 - x := by linarith [hc.2]
  have h2 : 0 ≤ x + 1 := by linarith [hc.1]
  nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) h2, mul_nonneg h1 (sq_nonneg x)]

/-- LS, §14.C.2, p. 606 (printed error): with the first state labelled `log m_t` and
`e_z = [1 0 0 0 0]`, (14.C.1a) `log m_t = −δ − e_z z_t` forces `log m_t = −δ/2`, a constant: the
first state must be `x_t = −log m_t − δ`. -/
theorem bz_state_label_printed {δ lm s : ℝ} (hs : s = lm) (h : lm = -δ - s) : lm = -δ / 2 := by
  subst hs
  linarith

/-- LS, §14.C.2, pp. 605–606: with `x_t = −log m_t − δ`, the ARMA
`−φ(L)log m_{t+1} = φ(1)δ + θ(L)σw_{t+1}` is the first row of `z_{t+1} = A_zz_t + C_zw_{t+1}`:
`x_{t+1} = φ₁x_t + φ₂x_{t−1} + σw_{t+1} + θ₁σw_t + θ₂σw_{t−1} + θ₃σw_{t−2}`. -/
theorem bz_arma_state (δ φ₁ φ₂ θ₁ θ₂ θ₃ σ m₁ m₀ mm1 w₁ w₀ wm1 wm2 : ℝ) :
    -(m₁ - φ₁ * m₀ - φ₂ * mm1) = (1 - φ₁ - φ₂) * δ +
        σ * (w₁ + θ₁ * w₀ + θ₂ * wm1 + θ₃ * wm2) ↔
      (-m₁ - δ) = φ₁ * (-m₀ - δ) + φ₂ * (-mm1 - δ) + σ * w₁ + θ₁ * σ * w₀ + θ₂ * σ * wm1 +
        θ₃ * σ * wm2 := by
  constructor <;> intro h <;> linarith

/-- LS, §14.C.2, p. 606: the rows of `z' = A_zz + C_zw'` with `C_z = [σ 0 1 0 0]′`: the first
row is the ARMA recursion of `bz_arma_state`, the others shift the lags. -/
theorem bz_Az_rows (φ₁ φ₂ θ₁ θ₂ θ₃ σ w' : ℝ) (z : Fin 2 ⊕ Fin 3 → ℝ) :
    let z' := bz_Az φ₁ φ₂ θ₁ θ₂ θ₃ σ *ᵥ z + Sum.elim ![σ * w', 0] ![w', 0, 0]
    z' (Sum.inl 0) = φ₁ * z (Sum.inl 0) + φ₂ * z (Sum.inl 1) + θ₁ * σ * z (Sum.inr 0) +
        θ₂ * σ * z (Sum.inr 1) + θ₃ * σ * z (Sum.inr 2) + σ * w' ∧
      z' (Sum.inl 1) = z (Sum.inl 0) ∧ z' (Sum.inr 0) = w' ∧
      z' (Sum.inr 1) = z (Sum.inr 0) ∧ z' (Sum.inr 2) = z (Sum.inr 1) := by
  intro z'
  simp only [z', bz_Az, fromBlocks_mulVec, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, mulVec,
    dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Function.comp_apply]
  simp
  ring

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 14.2–14.3: regime switching and growth slowdowns

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.2–14.3,
pp. 611–613.

* Exercise 14.2: consumption grows by `exp(α₀ − α₁s + ε')`, `ε' ∼ N(µ, τ²)` independent of the
  two-state chain `s ∈ {0, 1}`. The one-period bond price is
  `q₁(s) = β exp(−γ(α₀ − α₁s) − γµ + γ²τ²/2)` (`exercise_14_2_a`), the two-period price is
  `q₂(s) = q₁(s) ∑_{s'} P(s, s') q₁(s')` (`exercise_14_2_b`), with the explicit two-state form
  (`ex142_q2_zero`, `ex142_q2_one`). Short rates are procyclical: `q₁(0) < q₁(1)`
  (`exercise_14_2_d`); so are long rates, for every transition matrix:
  `q₂(1) − q₂(0) = (q₁(1) − q₁(0))(π₁q₁(1) + π₀q₁(0)) > 0` (`exercise_14_2_e`). The long rate's
  cyclical swing (per period) never exceeds the short rate's (`exercise_14_2_e_amplitude`) and
  exceeds half of it iff `π₀ + π₁ > 1`, i.e. iff regimes are persistent
  (`exercise_14_2_e_permanence`).
* Exercise 14.3 (the dividend growth factor, printed both as `γ` and as `ν`, is written `ν`;
  `γ` is risk aversion): once growth stops the price is `βd/(1 − β)`
  (`exercise_14_3_stopped`, `exercise_14_3_stopped_sum`); while growing it is `kd` with
  `k = β(πν^{1−γ} + (1 − π)/(1 − β))/(1 − βπν^{1−γ})` (`exercise_14_3_b`, unique among linear
  pricing functions: `exercise_14_3_b_unique`). The price is not a function of the dividend alone
  unless `γ = 1` (`exercise_14_3_b_not_markov`). At the first stop the price falls,
  `p_{T−1} > p_T`, iff `γ < 1` (`exercise_14_3_c`), and rises iff `γ > 1`
  (`exercise_14_3_c_rise`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

/-- `∫ exp(a + tx) dN(µ, v) = exp(a + µt + vt²/2)`. -/
theorem ex142_integral_exp (μ : ℝ) (v : NNReal) (a t : ℝ) :
    ∫ x, Real.exp (a + t * x) ∂(gaussianReal μ v) = Real.exp (a + μ * t + v * t ^ 2 / 2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := v)) t
  simp only [mgf] at h
  simp only [Real.exp_add, integral_const_mul]
  rw [h, Real.exp_add, mul_assoc]

/-- LS, Exercise 14.2(a): the one-period bond price
`q₁(s) = β exp(−γ(α₀ − α₁s) − γµ + γ²τ²/2)`. -/
noncomputable def ex142_q1 (β γ α₀ α₁ μ τ s : ℝ) : ℝ :=
  β * Real.exp (-γ * (α₀ - α₁ * s) - γ * μ + γ ^ 2 * τ ^ 2 / 2)

/-- LS, Exercise 14.2(a), p. 611: with `ε' ∼ N(µ, τ²)`,
`E[β(C'/C)^{−γ}] = β E exp(−γ(α₀ − α₁s + ε')) = q₁(s)`, and the short rate is `1/q₁(s)` with
`log(1/q₁(s)) = −log β + γ(α₀ − α₁s) + γµ − γ²τ²/2`. -/
theorem exercise_14_2_a {β : ℝ} (hβ : 0 < β) (γ α₀ α₁ μ τ s : ℝ) :
    ∫ x, β * Real.exp (-γ * (α₀ - α₁ * s + x)) ∂(gaussianReal μ (τ ^ 2).toNNReal) =
      ex142_q1 β γ α₀ α₁ μ τ s ∧
    Real.log (1 / ex142_q1 β γ α₀ α₁ μ τ s) =
      -Real.log β + γ * (α₀ - α₁ * s) + γ * μ - γ ^ 2 * τ ^ 2 / 2 := by
  constructor
  · have e : (fun x => β * Real.exp (-γ * (α₀ - α₁ * s + x))) =
        fun x => β * Real.exp (-γ * (α₀ - α₁ * s) + (-γ) * x) := by
      funext x; congr 2; ring
    rw [e, integral_const_mul, ex142_integral_exp, Real.coe_toNNReal _ (sq_nonneg τ), ex142_q1]
    congr 2
    ring
  · rw [ex142_q1, one_div, Real.log_inv, Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- The two-state transition matrix `P = [[π₀, 1 − π₀], [1 − π₁, π₁]]` of Exercise 14.2(iii). -/
def ex142_P (π₀ π₁ : ℝ) : Fin 2 → Fin 2 → ℝ := ![![π₀, 1 - π₀], ![1 - π₁, π₁]]

/-- LS, Exercise 14.2(b): the two-period bond price
`q₂(s) = ∑_{s'} P(s, s') E[m'm'' | s, s']`, the expectation over the independent pair
`(ε', ε'') ∼ N(µ, τ²) ⊗ N(µ, τ²)`. -/
noncomputable def ex142_q2 (β γ α₀ α₁ μ τ π₀ π₁ : ℝ) (i : Fin 2) : ℝ :=
  ∑ j, ex142_P π₀ π₁ i j * ∫ p : ℝ × ℝ, β * Real.exp (-γ * (α₀ - α₁ * (i : ℕ) + p.1)) *
    (β * Real.exp (-γ * (α₀ - α₁ * (j : ℕ) + p.2)))
    ∂((gaussianReal μ (τ ^ 2).toNNReal).prod (gaussianReal μ (τ ^ 2).toNNReal))

/-- LS, Exercise 14.2(b), p. 611: `q₂(s) = q₁(s) ∑_{s'} P(s, s') q₁(s')`; the two-period gross
rate in one-period units is `q₂(s)^{−1/2}`. -/
theorem exercise_14_2_b {β : ℝ} (hβ : 0 < β) (γ α₀ α₁ μ τ π₀ π₁ : ℝ) (i : Fin 2) :
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ i = ex142_q1 β γ α₀ α₁ μ τ (i : ℕ) *
      ∑ j, ex142_P π₀ π₁ i j * ex142_q1 β γ α₀ α₁ μ τ (j : ℕ) := by
  rw [ex142_q2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_prod_mul (fun x => β * Real.exp (-γ * (α₀ - α₁ * (i : ℕ) + x)))
    (fun y => β * Real.exp (-γ * (α₀ - α₁ * (j : ℕ) + y))),
    (exercise_14_2_a hβ γ α₀ α₁ μ τ _).1, (exercise_14_2_a hβ γ α₀ α₁ μ τ _).1]
  ring

/-- LS, Exercise 14.2(b): in good times, `q₂(0) = q₁(0)(π₀q₁(0) + (1 − π₀)q₁(1))`. -/
theorem ex142_q2_zero {β : ℝ} (hβ : 0 < β) (γ α₀ α₁ μ τ π₀ π₁ : ℝ) :
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 = ex142_q1 β γ α₀ α₁ μ τ 0 *
      (π₀ * ex142_q1 β γ α₀ α₁ μ τ 0 + (1 - π₀) * ex142_q1 β γ α₀ α₁ μ τ 1) := by
  rw [exercise_14_2_b hβ, Fin.sum_univ_two]
  simp [ex142_P]

/-- LS, Exercise 14.2(b): in bad times, `q₂(1) = q₁(1)((1 − π₁)q₁(0) + π₁q₁(1))`. -/
theorem ex142_q2_one {β : ℝ} (hβ : 0 < β) (γ α₀ α₁ μ τ π₀ π₁ : ℝ) :
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 = ex142_q1 β γ α₀ α₁ μ τ 1 *
      ((1 - π₁) * ex142_q1 β γ α₀ α₁ μ τ 0 + π₁ * ex142_q1 β γ α₀ α₁ μ τ 1) := by
  rw [exercise_14_2_b hβ, Fin.sum_univ_two]
  simp [ex142_P]

/-- LS, Exercise 14.2(d), p. 612: short rates are procyclical: the bond price is lower (the rate
higher) in good times, `q₁(0) < q₁(1)`; the log short rate is `γα₁` higher at the peak. -/
theorem exercise_14_2_d {β γ α₁ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : 0 < α₁) (α₀ μ τ : ℝ) :
    ex142_q1 β γ α₀ α₁ μ τ 0 < ex142_q1 β γ α₀ α₁ μ τ 1 ∧
      Real.log (1 / ex142_q1 β γ α₀ α₁ μ τ 0) - Real.log (1 / ex142_q1 β γ α₀ α₁ μ τ 1) =
        γ * α₁ := by
  refine ⟨?_, ?_⟩
  · unfold ex142_q1
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
    nlinarith
  · rw [(exercise_14_2_a hβ γ α₀ α₁ μ τ 0).2, (exercise_14_2_a hβ γ α₀ α₁ μ τ 1).2]
    ring

/-- LS, Exercise 14.2(e), p. 612: long rates are procyclical for every transition matrix:
`q₂(1) − q₂(0) = (q₁(1) − q₁(0))(π₁q₁(1) + π₀q₁(0)) > 0`. -/
theorem exercise_14_2_e {β γ α₁ π₀ π₁ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : 0 < α₁)
    (h₀ : 0 < π₀) (h₁ : 0 < π₁) (α₀ μ τ : ℝ) :
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 - ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 =
      (ex142_q1 β γ α₀ α₁ μ τ 1 - ex142_q1 β γ α₀ α₁ μ τ 0) *
        (π₁ * ex142_q1 β γ α₀ α₁ μ τ 1 + π₀ * ex142_q1 β γ α₀ α₁ μ τ 0) ∧
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 < ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 := by
  have hd := (exercise_14_2_d hβ hγ hα α₀ μ τ).1
  have ha : 0 < ex142_q1 β γ α₀ α₁ μ τ 0 := mul_pos hβ (Real.exp_pos _)
  have key : ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 - ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 =
      (ex142_q1 β γ α₀ α₁ μ τ 1 - ex142_q1 β γ α₀ α₁ μ τ 0) *
        (π₁ * ex142_q1 β γ α₀ α₁ μ τ 1 + π₀ * ex142_q1 β γ α₀ α₁ μ τ 0) := by
    rw [ex142_q2_zero hβ, ex142_q2_one hβ]
    ring
  refine ⟨key, ?_⟩
  have : 0 < (ex142_q1 β γ α₀ α₁ μ τ 1 - ex142_q1 β γ α₀ α₁ μ τ 0) *
      (π₁ * ex142_q1 β γ α₀ α₁ μ τ 1 + π₀ * ex142_q1 β γ α₀ α₁ μ τ 0) := by
    apply mul_pos (by linarith)
    have := mul_pos h₁ (ha.trans hd)
    have := mul_pos h₀ ha
    linarith
  linarith

/-- LS, Exercise 14.2(e), p. 612: the per-period cyclical swing of the long rate,
`½ log(q₂(1)/q₂(0))`, never exceeds that of the short rate, `log(q₁(1)/q₁(0))`, and is strictly
smaller when `π₀, π₁ < 1`: `q₂(1)/q₂(0) < (q₁(1)/q₁(0))²`. -/
theorem exercise_14_2_e_amplitude {β γ α₁ π₀ π₁ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : 0 < α₁)
    (h₀' : π₀ < 1) (h₁' : π₁ < 1) (α₀ μ τ : ℝ) :
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 / ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 <
      (ex142_q1 β γ α₀ α₁ μ τ 1 / ex142_q1 β γ α₀ α₁ μ τ 0) ^ 2 := by
  have hd := (exercise_14_2_d hβ hγ hα α₀ μ τ).1
  set a := ex142_q1 β γ α₀ α₁ μ τ 0
  set b := ex142_q1 β γ α₀ α₁ μ τ 1
  have ha : 0 < a := mul_pos hβ (Real.exp_pos _)
  have hb : 0 < b := ha.trans hd
  rw [ex142_q2_zero hβ, ex142_q2_one hβ]
  have hden : 0 < a * (π₀ * a + (1 - π₀) * b) := by
    apply mul_pos ha; nlinarith
  rw [div_lt_iff₀ hden, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  have h1 : (1 - π₁) * a + π₁ * b < b := by nlinarith
  have h2 : a < π₀ * a + (1 - π₀) * b := by nlinarith
  have h3 : b * ((1 - π₁) * a + π₁ * b) * a ^ 2 < b * b * a ^ 2 := by
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_left h1 hb
  have h4 : b * b * a ^ 2 < b ^ 2 * (a * (π₀ * a + (1 - π₀) * b)) := by
    have : b ^ 2 * (a * a) < b ^ 2 * (a * (π₀ * a + (1 - π₀) * b)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2 ha) (by positivity)
    nlinarith
  linarith

/-- LS, Exercise 14.2(e), p. 612, "permanence": the per-period swing of the long rate exceeds
half the swing of the short rate, `q₂(1)/q₂(0) > q₁(1)/q₁(0)`, iff `π₀ + π₁ > 1` (the regime
`s` is positively autocorrelated). -/
theorem exercise_14_2_e_permanence {β γ α₁ π₀ π₁ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : 0 < α₁)
    (h₀ : 0 < π₀) (h₀' : π₀ < 1) (α₀ μ τ : ℝ) :
    ex142_q1 β γ α₀ α₁ μ τ 1 / ex142_q1 β γ α₀ α₁ μ τ 0 <
        ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 / ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 ↔ 1 < π₀ + π₁ := by
  have hd := (exercise_14_2_d hβ hγ hα α₀ μ τ).1
  set a := ex142_q1 β γ α₀ α₁ μ τ 0
  set b := ex142_q1 β γ α₀ α₁ μ τ 1
  have ha : 0 < a := mul_pos hβ (Real.exp_pos _)
  have hb : 0 < b := ha.trans hd
  rw [ex142_q2_zero hβ, ex142_q2_one hβ]
  have hX : 0 < π₀ * a + (1 - π₀) * b := by nlinarith
  rw [div_lt_div_iff₀ ha (mul_pos ha hX)]
  have e : b * (a * (π₀ * a + (1 - π₀) * b)) < b * ((1 - π₁) * a + π₁ * b) * a ↔
      π₀ * a + (1 - π₀) * b < (1 - π₁) * a + π₁ * b := by
    constructor
    · intro h
      have := lt_of_mul_lt_mul_left (by nlinarith : (a * b) * (π₀ * a + (1 - π₀) * b) <
        (a * b) * ((1 - π₁) * a + π₁ * b)) (mul_pos ha hb).le
      exact this
    · intro h
      nlinarith [mul_pos ha hb]
  rw [e]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- LS, Exercise 14.3(b), p. 613: once growth has stopped, dividends are constant and the price
`p = βd/(1 − β)` solves the Euler equation `p = β(d/d)^{−γ}(p + d)`. -/
theorem exercise_14_3_stopped {β : ℝ} (hβ : β ≠ 1) {d : ℝ} (hd : 0 < d) (γ : ℝ) :
    β * d / (1 - β) = β * (d / d) ^ (-γ) * (β * d / (1 - β) + d) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [div_self hd.ne', Real.one_rpow]
  field_simp
  ring

/-- LS, Exercise 14.3(b): the stopped-state price is the present value of the constant
dividend, `∑_{j ≥ 1} β^j d = βd/(1 − β)`. -/
theorem exercise_14_3_stopped_sum {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (d : ℝ) :
    ∑' j : ℕ, β ^ (j + 1) * d = β * d / (1 - β) := by
  have h := tsum_geometric_of_lt_one h0 h1
  simp only [pow_succ]
  rw [show (fun j : ℕ => β ^ j * β * d) = fun j => β ^ j * (β * d) by funext j; ring,
    tsum_mul_right, h]
  field_simp

/-- LS, Exercise 14.3(b): the price–dividend ratio while dividends are still growing,
`k = β(πν^{1−γ} + (1 − π)/(1 − β))/(1 − βπν^{1−γ})`. -/
noncomputable def ex143_k (β γ ν π : ℝ) : ℝ :=
  β * (π * ν ^ (1 - γ) + (1 - π) / (1 - β)) / (1 - β * π * ν ^ (1 - γ))

/-- `ν^{−γ} · ν = ν^{1−γ}`. -/
theorem ex143_rpow {ν : ℝ} (hν : 0 < ν) (γ : ℝ) : ν ^ (-γ) * ν = ν ^ (1 - γ) := by
  rw [show (1 - γ) = -γ + 1 by ring, Real.rpow_add hν, Real.rpow_one]

/-- LS, Exercise 14.3(b), p. 613: while dividends grow, `p_g(d) = kd` solves the Euler equation
`p_g(d) = β[π(νd/d)^{−γ}(p_g(νd) + νd) + (1 − π)(d/d)^{−γ}(βd/(1 − β) + d)]`: with probability
`π` growth continues, otherwise it stops forever. -/
theorem exercise_14_3_b {β γ ν π d : ℝ} (hβ : β ≠ 1) (hν : 0 < ν) (hd : 0 < d)
    (hk : 1 - β * π * ν ^ (1 - γ) ≠ 0) :
    ex143_k β γ ν π * d = β * (π * (ν * d / d) ^ (-γ) * (ex143_k β γ ν π * (ν * d) + ν * d) +
      (1 - π) * (d / d) ^ (-γ) * (β * d / (1 - β) + d)) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [mul_div_assoc, div_self hd.ne', mul_one, Real.one_rpow]
  have e : π * ν ^ (-γ) * (ex143_k β γ ν π * (ν * d) + ν * d) =
      π * (ν ^ (-γ) * ν) * (ex143_k β γ ν π + 1) * d := by ring
  rw [e, ex143_rpow hν, ex143_k]
  field_simp
  ring

/-- LS, Exercise 14.3(b): the growing-state price–dividend ratio is unique: if `p_g(d) = κd`
solves the Euler equation then `κ = k`. -/
theorem exercise_14_3_b_unique {β γ ν π d κ : ℝ} (hβ : β ≠ 1) (hν : 0 < ν) (hd : 0 < d)
    (hk : 1 - β * π * ν ^ (1 - γ) ≠ 0)
    (h : κ * d = β * (π * (ν * d / d) ^ (-γ) * (κ * (ν * d) + ν * d) +
      (1 - π) * (d / d) ^ (-γ) * (β * d / (1 - β) + d))) :
    κ = ex143_k β γ ν π := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [mul_div_assoc, div_self hd.ne', mul_one, Real.one_rpow] at h
  have e : π * ν ^ (-γ) * (κ * (ν * d) + ν * d) = π * (ν ^ (-γ) * ν) * (κ + 1) * d := by ring
  rw [e, ex143_rpow hν] at h
  have h' : κ * (1 - β * π * ν ^ (1 - γ)) = β * (π * ν ^ (1 - γ) + (1 - π) / (1 - β)) := by
    have := mul_right_cancel₀ hd.ne' (show κ * d = (β * (π * ν ^ (1 - γ) * (κ + 1) +
      (1 - π) * (β / (1 - β) + 1))) * d by rw [h]; field_simp)
    field_simp at this ⊢
    linear_combination this
  rw [ex143_k, eq_div_iff hk, h']

/-- `k − β/(1 − β) = βπ(ν^{1−γ} − 1)/((1 − β)(1 − βπν^{1−γ}))`. -/
theorem ex143_k_sub {β γ ν π : ℝ} (hβ : β ≠ 1) (hk : 1 - β * π * ν ^ (1 - γ) ≠ 0) :
    ex143_k β γ ν π - β / (1 - β) =
      β * π * (ν ^ (1 - γ) - 1) / ((1 - β) * (1 - β * π * ν ^ (1 - γ))) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [ex143_k]
  field_simp
  ring

/-- LS, Exercise 14.3(b), p. 613: the price is not Markov in the dividend alone: at the same
dividend `d` the growing and stopped prices differ, `kd ≠ βd/(1 − β)`, unless `γ = 1`. -/
theorem exercise_14_3_b_not_markov {β γ ν π d : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hν : 1 < ν)
    (hπ : 0 < π) (hk : β * π * ν ^ (1 - γ) < 1) (hd : 0 < d) :
    ex143_k β γ ν π * d = β * d / (1 - β) ↔ γ = 1 := by
  have hk' : 1 - β * π * ν ^ (1 - γ) ≠ 0 := by linarith
  have hs := ex143_k_sub hβ1.ne hk'
  have hpos : 0 < (1 - β) * (1 - β * π * ν ^ (1 - γ)) := mul_pos (by linarith) (by linarith)
  constructor
  · intro h
    have h0 : ex143_k β γ ν π - β / (1 - β) = 0 := by
      have := mul_right_cancel₀ hd.ne' (show ex143_k β γ ν π * d = β / (1 - β) * d by
        rw [h]; ring)
      linarith
    rw [hs, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · have h2 : ν ^ (1 - γ) = 1 := by
        rcases mul_eq_zero.1 h0 with h3 | h3
        · exact absurd h3 (mul_pos hβ0 hπ).ne'
        · linarith
      rcases lt_trichotomy γ 1 with h4 | h4 | h4
      · have := Real.one_lt_rpow hν (by linarith : (0 : ℝ) < 1 - γ)
        linarith
      · exact h4
      · have := Real.rpow_lt_one_of_one_lt_of_neg hν (by linarith : 1 - γ < 0)
        linarith
    · exact absurd h0 hpos.ne'
  · intro h
    subst h
    have : ex143_k β 1 ν π - β / (1 - β) = 0 := by
      rw [hs]; simp
    have e : ex143_k β 1 ν π = β / (1 - β) := by linarith
    rw [e]; ring

/-- LS, Exercise 14.3(c), p. 613: at the first time `T` with `d_{T−1} = d_T = ν^{T−1}`, the price
falls, `p_{T−1} = kν^{T−1} > p_T = βν^{T−1}/(1 − β)`, iff `γ < 1`: with `γ < 1` the end of growth
is a crash. -/
theorem exercise_14_3_c {β γ ν π : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hν : 1 < ν) (hπ : 0 < π)
    (hk : β * π * ν ^ (1 - γ) < 1) (T : ℕ) :
    β * ν ^ (T - 1 : ℕ) / (1 - β) < ex143_k β γ ν π * ν ^ (T - 1 : ℕ) ↔ γ < 1 := by
  have hk' : 1 - β * π * ν ^ (1 - γ) ≠ 0 := by linarith
  have hs := ex143_k_sub hβ1.ne hk'
  have hpos : 0 < (1 - β) * (1 - β * π * ν ^ (1 - γ)) := mul_pos (by linarith) (by linarith)
  have hνT : 0 < ν ^ (T - 1 : ℕ) := pow_pos (by linarith) _
  rw [mul_div_right_comm, mul_lt_mul_iff_left₀ hνT]
  rw [← sub_pos, hs, div_pos_iff_of_pos_right hpos, mul_pos_iff_of_pos_left (mul_pos hβ0 hπ),
    sub_pos]
  constructor
  · intro h
    by_contra hγ
    have : ν ^ (1 - γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hν.le (by linarith)
    linarith
  · intro h
    exact Real.one_lt_rpow hν (by linarith)

/-- LS, Exercise 14.3(c): with `γ > 1` the price rises when growth stops,
`p_{T−1} < p_T`: lower expected growth lowers the interest rate by more than it lowers expected
dividends. -/
theorem exercise_14_3_c_rise {β γ ν π : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hν : 1 < ν) (hπ : 0 < π)
    (hk : β * π * ν ^ (1 - γ) < 1) (hγ : 1 < γ) (T : ℕ) :
    ex143_k β γ ν π * ν ^ (T - 1 : ℕ) < β * ν ^ (T - 1 : ℕ) / (1 - β) := by
  have hk' : 1 - β * π * ν ^ (1 - γ) ≠ 0 := by linarith
  have hs := ex143_k_sub hβ1.ne hk'
  have hpos : 0 < (1 - β) * (1 - β * π * ν ^ (1 - γ)) := mul_pos (by linarith) (by linarith)
  have hνT : 0 < ν ^ (T - 1 : ℕ) := pow_pos (by linarith) _
  rw [mul_div_right_comm, mul_lt_mul_iff_left₀ hνT, ← sub_neg, hs,
    div_neg_iff]
  right
  refine ⟨?_, hpos⟩
  have : ν ^ (1 - γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hν (by linarith)
  have := mul_pos hβ0 hπ
  nlinarith

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 14.4–14.5: the term structure under AR(1) consumption; multiplier preferences

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.4–14.5,
pp. 613–615.

* Exercise 14.4: `C' = C*C^ϕε'` with `ε'` lognormal with mean `1` and variance `σ²`, i.e.
  `log ε' = −v/2 + v^{1/2}ξ'`, `ξ' ∼ N(0, 1)`, `v = log(1 + σ²)` (`ex144_shock_mean`,
  `ex144_shock_variance`). In logs `c_{t+1} = c* + ϕc_t + log ε_{t+1}`, solved by
  `ex144_path_closed`. The `j`-period bond price
  `β^j E_t(C_{t+j}/C_t)^{−γ}` is exponential affine in `c_t` (`exercise_14_4_b`), so the yield is
  `R̃_j = −log β + b_jc_t + a_j` with `b_j = γ(ϕ^j − 1)/j` (`exercise_14_4_b_yield`).
  `b_j < 0`: rates are low exactly when consumption is high (`exercise_14_4_e`); `|b_j|` falls
  strictly with maturity (`ex144_b_sq_strictAnti`), so short rates are the more responsive
  (`exercise_14_4_d`) and the more variable (`exercise_14_4_c`), contrary to Economist A; as
  `ϕ → 1`, `b_j → 0` (`exercise_14_4_f`).
* Exercise 14.5: (a) the guess `U = k₀ + k₁c` solves (14.7.6) iff
  `k₁ = 1/(1 − β)`, `k₀ = β/(1 − β)²(µ − σ_c²/(2θ(1 − β)))` (`exercise_14_5_a`, from `eq_14_7_9`
  and `tallarini_linear_unique`); (b) the variance form (3) (`exercise_14_5_b`, from
  `eq_14_7_10`); (c) `∂U_t/∂C_t = k₁/C_t` (`exercise_14_5_c_now`) and, on a finite state space,
  `∂U_t/∂C_{t+1,j} = βP_j exp(−U_{t+1,j}/θ)/(E_t exp(−U_{t+1}/θ)) · k₁/C_{t+1,j}`
  (`exercise_14_5_c_next`; the printed formula is this derivative per unit of probability,
  `exercise_14_5_c_density`); (d) the likelihood ratio is `exp(wε − w²/2)` with
  `w = −σ_c/(θ(1 − β)) = σ_c(1 − γ)` (`exercise_14_5_d`, from `eq_14_7_14`, `eq_14_7_16`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.4, p. 613: `ε'` lognormal with mean one: `E exp(−v/2 + v^{1/2}ξ') = 1`. -/
theorem ex144_shock_mean {ξ : Ω → ℝ} (hξ : HasLaw ξ (gaussianReal 0 1) P) {v : ℝ} (hv : 0 ≤ v) :
    ∫ ω, Real.exp (-v / 2 + Real.sqrt v * ξ ω) ∂P = 1 := by
  rw [lognormal_integral_exp_affine hξ, Real.sq_sqrt hv, show -v / 2 + v / 2 = 0 by ring,
    Real.exp_zero]

/-- LS, Exercise 14.4, p. 613: with `v = log(1 + σ²)`, `ε' = exp(−v/2 + v^{1/2}ξ')` has variance
`σ²`. -/
theorem ex144_shock_variance [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : HasLaw ξ (gaussianReal 0 1) P) (σ : ℝ) :
    Var[fun ω => Real.exp (-Real.log (1 + σ ^ 2) / 2 + Real.sqrt (Real.log (1 + σ ^ 2)) * ξ ω);
      P] = σ ^ 2 := by
  have hv : 0 ≤ Real.log (1 + σ ^ 2) := Real.log_nonneg (by nlinarith)
  have hY := lognormal_hasLaw_affine hξ (-Real.log (1 + σ ^ 2) / 2)
    (Real.sqrt (Real.log (1 + σ ^ 2)))
  rw [lognormal_variance hY, ex144_shock_mean hξ hv, Real.coe_toNNReal _ (sq_nonneg _),
    Real.sq_sqrt hv, Real.exp_log (by positivity)]
  ring

/-- LS, Exercise 14.4: log consumption `c_{t+1} = c* + ϕc_t + log ε_{t+1}` with
`log ε_{t+1} = −v/2 + v^{1/2}x_t`, from `c₀ = c`. -/
noncomputable def ex144_path (cs φ v c : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => c
  | n + 1 => cs + φ * ex144_path cs φ v c x n + (-v / 2 + Real.sqrt v * x n)

/-- LS, Exercise 14.4: `c_n = ϕ^nc + ∑_{i<n} ϕ^{n−1−i}(c* − v/2 + v^{1/2}x_i)`. -/
theorem ex144_path_closed (cs φ v c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ex144_path cs φ v c x n = φ ^ n * c +
      ∑ i ∈ Finset.range n, φ ^ (n - 1 - i) * (cs - v / 2 + Real.sqrt v * x i) := by
  induction n with
  | zero => simp [ex144_path]
  | succ n ih =>
    rw [ex144_path, ih, Finset.sum_range_succ]
    have e : ∀ i ∈ Finset.range n, φ ^ (n + 1 - 1 - i) * (cs - v / 2 + Real.sqrt v * x i) =
        φ * (φ ^ (n - 1 - i) * (cs - v / 2 + Real.sqrt v * x i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, show n + 1 - 1 - n = 0 by omega]
    ring

/-- LS, Exercise 14.4(b), p. 613: the `j`-period bond price
`β^jE_t(C_{t+j}/C_t)^{−γ} = β^j exp(−γ(ϕ^j − 1)c − γ(c* − v/2)S₁ + γ²vS₂/2)` with
`S₁ = ∑_{i<j}ϕ^{j−1−i}`, `S₂ = ∑_{i<j}ϕ^{2(j−1−i)}`. -/
theorem exercise_14_4_b {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) {v : ℝ} (hv : 0 ≤ v) (β γ cs φ c : ℝ)
    (j : ℕ) :
    β ^ j * ∫ ω, Real.exp (-γ * (ex144_path cs φ v c (fun i => ξ i ω) j - c)) ∂P =
      β ^ j * Real.exp (-γ * (φ ^ j - 1) * c -
        γ * (cs - v / 2) * ∑ i ∈ Finset.range j, φ ^ (j - 1 - i) +
        γ ^ 2 * v * (∑ i ∈ Finset.range j, (φ ^ (j - 1 - i)) ^ 2) / 2) := by
  congr 1
  have hind' : iIndepFun (fun i : Fin j => ξ i) P := hind.precomp Fin.val_injective
  have h := lognormal_integral_exp_shocks hind' (fun i => hlaw i)
    (-γ * (φ ^ j - 1) * c - γ * (cs - v / 2) * ∑ i ∈ Finset.range j, φ ^ (j - 1 - i))
    (fun i : Fin j => -γ * Real.sqrt v * φ ^ (j - 1 - (i : ℕ)))
  have e : ∀ ω, -γ * (ex144_path cs φ v c (fun i => ξ i ω) j - c) =
      (-γ * (φ ^ j - 1) * c - γ * (cs - v / 2) * ∑ i ∈ Finset.range j, φ ^ (j - 1 - i)) +
        ∑ i : Fin j, -γ * Real.sqrt v * φ ^ (j - 1 - (i : ℕ)) * ξ i ω := by
    intro ω
    rw [ex144_path_closed, ← Fin.sum_univ_eq_sum_range (fun i => φ ^ (j - 1 - i) *
      (cs - v / 2 + Real.sqrt v * ξ i ω)), ← Fin.sum_univ_eq_sum_range (fun i => φ ^ (j - 1 - i))]
    have h1 : ∑ i : Fin j, φ ^ (j - 1 - (i : ℕ)) * (cs - v / 2 + Real.sqrt v * ξ i ω) =
        (cs - v / 2) * ∑ i : Fin j, φ ^ (j - 1 - (i : ℕ)) +
          ∑ i : Fin j, φ ^ (j - 1 - (i : ℕ)) * Real.sqrt v * ξ i ω := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin j, -γ * Real.sqrt v * φ ^ (j - 1 - (i : ℕ)) * ξ i ω =
        -γ * ∑ i : Fin j, φ ^ (j - 1 - (i : ℕ)) * Real.sqrt v * ξ i ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]
    ring
  simp only [e]
  rw [h]
  congr 1
  have e2 : ∑ i : Fin j, (-γ * Real.sqrt v * φ ^ (j - 1 - (i : ℕ))) ^ 2 =
      γ ^ 2 * v * ∑ i ∈ Finset.range j, (φ ^ (j - 1 - i)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (φ ^ (j - 1 - i)) ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hv]
    ring
  rw [e2]

/-- LS, Exercise 14.4: the yield loading on log consumption, `b_j = γ(ϕ^j − 1)/j`. -/
noncomputable def ex144_b (γ φ : ℝ) (j : ℕ) : ℝ := γ * (φ ^ j - 1) / j

/-- LS, Exercise 14.4(b): the yield `R̃_j = −(1/j) log p_j` is affine in `c_t`:
`R̃_j = −log β + b_jc_t + (γ(c* − v/2)S₁ − γ²vS₂/2)/j`. -/
theorem exercise_14_4_b_yield {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) {v β : ℝ} (hv : 0 ≤ v) (hβ : 0 < β)
    (γ cs φ c : ℝ) {j : ℕ} (hj : 0 < j) :
    -Real.log (β ^ j * ∫ ω, Real.exp (-γ * (ex144_path cs φ v c (fun i => ξ i ω) j - c)) ∂P)
        / j =
      -Real.log β + ex144_b γ φ j * c +
        (γ * (cs - v / 2) * ∑ i ∈ Finset.range j, φ ^ (j - 1 - i) -
          γ ^ 2 * v * (∑ i ∈ Finset.range j, (φ ^ (j - 1 - i)) ^ 2) / 2) / j := by
  rw [exercise_14_4_b hind hlaw hv, Real.log_mul (pow_pos hβ j).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp, ex144_b]
  have : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  field_simp
  ring

/-- `b_j = −γ(1 − ϕ) · (1/j)∑_{i<j}ϕ^i`. -/
theorem ex144_b_eq (γ φ : ℝ) (j : ℕ) :
    ex144_b γ φ j = -γ * (1 - φ) * ((∑ i ∈ Finset.range j, φ ^ i) / j) := by
  rw [ex144_b, ← geom_sum_mul]
  ring

/-- The average `(1/j)∑_{i<j}ϕ^i` falls strictly with `j ≥ 1` for `0 < ϕ < 1`. -/
theorem ex144_avg_strictAnti {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) {j : ℕ} (hj : 0 < j) :
    (∑ i ∈ Finset.range (j + 1), φ ^ i) / (j + 1 : ℕ) < (∑ i ∈ Finset.range j, φ ^ i) / j := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hlt : (j : ℝ) * φ ^ j < ∑ i ∈ Finset.range j, φ ^ i := by
    have : ∑ _i ∈ Finset.range j, φ ^ j < ∑ i ∈ Finset.range j, φ ^ i := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hj.ne') fun i hi => ?_
      exact pow_lt_pow_right_of_lt_one₀ h0 h1 (Finset.mem_range.1 hi)
    simpa using this
  rw [Finset.sum_range_succ, div_lt_div_iff₀ (by positivity) hjr]
  push_cast
  nlinarith

/-- LS, Exercise 14.4(c)–(d): `b_j²` falls strictly with maturity `j ≥ 1` (`γ ≠ 0`,
`0 < ϕ < 1`). -/
theorem ex144_b_sq_strictAnti {γ φ : ℝ} (hγ : γ ≠ 0) (h0 : 0 < φ) (h1 : φ < 1) {j : ℕ}
    (hj : 0 < j) : ex144_b γ φ (j + 1) ^ 2 < ex144_b γ φ j ^ 2 := by
  rw [ex144_b_eq, ex144_b_eq]
  have ha := ex144_avg_strictAnti h0 h1 hj
  have hpos : 0 < (∑ i ∈ Finset.range (j + 1), φ ^ i) / (j + 1 : ℕ) := by
    apply div_pos _ (by positivity)
    exact Finset.sum_pos (fun i _ => pow_pos h0 i) (Finset.nonempty_range_iff.2 (by omega))
  have hc : 0 < (γ * (1 - φ)) ^ 2 := by
    have : γ * (1 - φ) ≠ 0 := mul_ne_zero hγ (by linarith)
    positivity
  have := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha hpos.le two_ne_zero) hc
  calc (-γ * (1 - φ) * ((∑ i ∈ Finset.range (j + 1), φ ^ i) / (j + 1 : ℕ))) ^ 2
      = (γ * (1 - φ)) ^ 2 * ((∑ i ∈ Finset.range (j + 1), φ ^ i) / (j + 1 : ℕ)) ^ 2 := by ring
    _ < (γ * (1 - φ)) ^ 2 * ((∑ i ∈ Finset.range j, φ ^ i) / j) ^ 2 := this
    _ = _ := by ring

/-- LS, Exercise 14.4(c), p. 613: Economist A is wrong. For any random state `c_t` (with the same
distribution at all maturities), `Var(R̃_j) = b_j² Var(c_t)`, so the short yield is at least as
variable as every longer one, strictly when `Var c_t > 0`. -/
theorem exercise_14_4_c [IsProbabilityMeasure P] {γ φ : ℝ} (hγ : γ ≠ 0) (h0 : 0 < φ) (h1 : φ < 1)
    {c : Ω → ℝ} (hc : AEStronglyMeasurable c P) (hvar : 0 < Var[c; P]) (A : ℕ → ℝ) {j : ℕ}
    (hj : 1 < j) :
    Var[fun ω => A j + ex144_b γ φ j * c ω; P] = ex144_b γ φ j ^ 2 * Var[c; P] ∧
      Var[fun ω => A j + ex144_b γ φ j * c ω; P] < Var[fun ω => A 1 + ex144_b γ φ 1 * c ω; P] := by
  have hV : ∀ k, Var[fun ω => A k + ex144_b γ φ k * c ω; P] = ex144_b γ φ k ^ 2 * Var[c; P] :=
    fun k => by
      rw [variance_const_add (hc.const_mul _), variance_const_mul]
  refine ⟨hV j, ?_⟩
  rw [hV, hV]
  refine mul_lt_mul_of_pos_right ?_ hvar
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge 1 n with h | h
    · exact (ex144_b_sq_strictAnti hγ h0 h1 (by omega)).trans (ih h)
    · have hn : n = 1 := by omega
      subst hn
      exact ex144_b_sq_strictAnti hγ h0 h1 one_pos

/-- LS, Exercise 14.4(d), p. 613: Economist B is right: the short yield responds more to `C_t`
than any longer yield, `|b_j| < |b_1|` for `j > 1`. -/
theorem exercise_14_4_d {γ φ : ℝ} (hγ : γ ≠ 0) (h0 : 0 < φ) (h1 : φ < 1) {j : ℕ} (hj : 1 < j) :
    |ex144_b γ φ j| < |ex144_b γ φ 1| := by
  rw [← sq_lt_sq]
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge 1 n with h | h
    · exact (ex144_b_sq_strictAnti hγ h0 h1 (by omega)).trans (ih h)
    · have hn : n = 1 := by omega
      subst hn
      exact ex144_b_sq_strictAnti hγ h0 h1 one_pos

/-- LS, Exercise 14.4(e), p. 614: yields fall with consumption, `b_j < 0` (`γ > 0`,
`0 < ϕ < 1`, `j ≥ 1`): low rates and high consumption go together, because high `C_t` means low
expected growth; the correlation is no ground for a policy of lowering rates. -/
theorem exercise_14_4_e {γ φ : ℝ} (hγ : 0 < γ) (h0 : 0 < φ) (h1 : φ < 1) {j : ℕ} (hj : 0 < j) :
    ex144_b γ φ j < 0 := by
  rw [ex144_b]
  apply div_neg_of_neg_of_pos _ (by exact_mod_cast hj)
  exact mul_neg_of_pos_of_neg hγ (by linarith [pow_lt_one₀ h0.le h1 hj.ne'])

/-- LS, Exercise 14.4(f), p. 614: Economist D is right in the limit: as `ϕ → 1` the loading of
every yield on consumption vanishes, `b_j → 0`. -/
theorem exercise_14_4_f (γ : ℝ) (j : ℕ) : Tendsto (fun φ => ex144_b γ φ j) (𝓝 1) (𝓝 0) := by
  have hc : Continuous (fun φ : ℝ => ex144_b γ φ j) := by
    unfold ex144_b; fun_prop
  simpa [ex144_b] using hc.tendsto 1

/-- LS, Exercise 14.5(a), p. 614: the guess `U = k₀ + k₁c` verifies recursion (1) for every `c`
iff `k₁ = 1/(1 − β)` and `k₀ = β/(1 − β)²(µ − σ_c²/(2θ(1 − β)))`. -/
theorem exercise_14_5_a {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β θ : ℝ} (hβ : β ≠ 1)
    (hθ : θ ≠ 0) (μ σ k₀ k₁ : ℝ) :
    (∀ c, k₀ + k₁ * c =
      c - β * θ * Real.log (∫ ω, Real.exp (-(k₀ + k₁ * (μ + c + σ * ε ω)) / θ) ∂P)) ↔
      k₁ = 1 / (1 - β) ∧ k₀ = β / (1 - β) ^ 2 * (μ - σ ^ 2 / (2 * θ * (1 - β))) := by
  constructor
  · exact tallarini_linear_unique hε hβ hθ μ σ k₀ k₁
  · rintro ⟨rfl, rfl⟩ c
    exact eq_14_7_9 hε hβ hθ μ σ c

/-- LS, Exercise 14.5(b), p. 614: at the solution of (a), recursion (1) is
`U_t = c_t + βE_tU_{t+1} − (β/(2θ))var_t(U_{t+1})` (3). -/
theorem exercise_14_5_b [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    {β θ : ℝ} (hβ : β ≠ 1) (hθ : θ ≠ 0) (μ σ c : ℝ) :
    let k₀ := β / (1 - β) ^ 2 * (μ - σ ^ 2 / (2 * θ * (1 - β)))
    let k₁ := 1 / (1 - β)
    k₀ + k₁ * c = c + β * (∫ ω, k₀ + k₁ * (μ + c) + k₁ * σ * ε ω ∂P) -
      β / (2 * θ) * Var[fun ω => k₀ + k₁ * (μ + c) + k₁ * σ * ε ω; P] := by
  intro k₀ k₁
  rw [← eq_14_7_10 hε hθ]
  have h : k₀ + k₁ * c =
      c - β * θ * Real.log (∫ ω, Real.exp (-(k₀ + k₁ * (μ + c + σ * ε ω)) / θ) ∂P) :=
    eq_14_7_9 hε hβ hθ μ σ c
  have e : (fun ω => Real.exp (-(k₀ + k₁ * (μ + c + σ * ε ω)) / θ)) =
      fun ω => Real.exp (-(k₀ + k₁ * (μ + c) + k₁ * σ * ε ω) / θ) := by
    funext ω; congr 2; ring
  rw [h, tallarini_rs, e]
  ring

/-- LS, Exercise 14.5(c), p. 614: `∂U_t/∂C_t = k₁/C_t` for `U_t = k₀ + k₁ log C_t`. -/
theorem exercise_14_5_c_now {C : ℝ} (hC : 0 < C) (k₀ k₁ : ℝ) :
    HasDerivAt (fun x => k₀ + k₁ * Real.log x) (k₁ / C) C := by
  have := ((Real.hasDerivAt_log hC.ne').const_mul k₁).const_add k₀
  simpa [div_eq_mul_inv] using this

/-- LS, Exercise 14.5(c), p. 614, on a finite state space with probabilities `P_k`: for
`U_t = log C_t − βθ log ∑_k P_k exp(−U_{t+1,k}/θ)` with `U_{t+1,k} = k₀ + k₁ log C_{t+1,k}`,
`∂U_t/∂C_{t+1,j} = β(exp(−U_{t+1,j}/θ)P_j/∑_kP_k exp(−U_{t+1,k}/θ)) · k₁/C_{t+1,j}`. -/
theorem exercise_14_5_c_next {X : Type*} [Fintype X] [DecidableEq X] {c' : X → ℝ} (j : X)
    (hc : 0 < c' j) {θ : ℝ} (hθ : θ ≠ 0) (C₀ β k₀ k₁ : ℝ) {p : X → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hpj : 0 < p j) :
    HasDerivAt (fun x => Real.log C₀ - β * θ * Real.log (∑ k, p k *
        Real.exp (-(k₀ + k₁ * Real.log (Function.update c' j x k)) / θ)))
      (β * (Real.exp (-(k₀ + k₁ * Real.log (c' j)) / θ) * p j /
        (∑ k, p k * Real.exp (-(k₀ + k₁ * Real.log (c' k)) / θ))) * (k₁ / c' j)) (c' j) := by
  set S := ∑ k, p k * Real.exp (-(k₀ + k₁ * Real.log (c' k)) / θ)
  have hS : 0 < S := by
    refine lt_of_lt_of_le (mul_pos hpj (Real.exp_pos (-(k₀ + k₁ * Real.log (c' j)) / θ))) ?_
    exact Finset.single_le_sum (f := fun k => p k * Real.exp (-(k₀ + k₁ * Real.log (c' k)) / θ))
      (fun k _ => mul_nonneg (hp k) (Real.exp_pos _).le) (Finset.mem_univ j)
  have hval : (∑ k, p k * Real.exp (-(k₀ + k₁ * Real.log (Function.update c' j (c' j) k)) / θ))
      = S := by simp [S]
  have hsum : HasDerivAt (fun x => ∑ k, p k *
      Real.exp (-(k₀ + k₁ * Real.log (Function.update c' j x k)) / θ))
      (∑ k, if k = j then p j * (Real.exp (-(k₀ + k₁ * Real.log (c' j)) / θ) *
        (-(k₁ * (1 / c' j)) / θ)) else 0) (c' j) := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, ↓reduceIte]
      have h1 : HasDerivAt (fun x => -(k₀ + k₁ * Real.log x) / θ) (-(k₁ * (1 / c' k)) / θ)
          (c' k) := by
        have := ((((Real.hasDerivAt_log hc.ne').const_mul k₁).const_add k₀).neg).div_const θ
        simpa [one_div] using this
      exact (h1.exp).const_mul (p k)
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
      exact hasDerivAt_const _ _
  rw [Finset.sum_ite_eq' Finset.univ j] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  have hlog := hsum.log (by rw [hval]; exact hS.ne')
  rw [hval] at hlog
  have := (hlog.const_mul (β * θ)).const_sub (Real.log C₀)
  convert this using 1
  field_simp

/-- LS, Exercise 14.5(c): dividing the derivative of `exercise_14_5_c_next` by the probability
`P_j` gives the printed density form
`β(exp(−θ^{−1}U_{t+1})/E_t exp(−θ^{−1}U_{t+1})) · k₁/C_{t+1}`. -/
theorem exercise_14_5_c_density {β e S p k₁ c : ℝ} (hp : 0 < p) :
    β * (e * p / S) * (k₁ / c) / p = β * (e / S) * (k₁ / c) := by
  field_simp

/-- LS, Exercise 14.5(d), p. 615: with `k₁ = 1/(1 − β)` and `θ` tied to `γ` by (14.7.5), the
likelihood ratio `g(ε) = exp((1 − β)(1 − γ)U_{t+1})/E_t exp((1 − β)(1 − γ)U_{t+1})` is
`exp(wε − w²/2)` with `w = −σ_c/(θ(1 − β))`. -/
theorem exercise_14_5_d {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β γ : ℝ} (hβ : β ≠ 1)
    (hγ : γ ≠ 1) (μ σ c k₀ x : ℝ) :
    Real.exp ((1 - β) * (1 - γ) * (k₀ + 1 / (1 - β) * (μ + c + σ * x))) /
        ∫ ω, Real.exp ((1 - β) * (1 - γ) * (k₀ + 1 / (1 - β) * (μ + c + σ * ε ω))) ∂P =
      lognormal_lr (-σ / (tallarini_theta β γ * (1 - β))) x := by
  rw [eq_14_7_16 hβ hγ]
  exact eq_14_7_14 hε hβ γ μ σ c k₀ x

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 14.6, 14.7 and 14.14: exponential affine SDFs, CRRA values, affine bond prices

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.6, 14.7 and
14.14, pp. 615–616, 621.

* Exercise 14.6: for `R' = exp(ν − ½α·α + α·ε')`, `α = α₀ + α_z z`, (a) `E_tR' = exp ν`
  (`exercise_14_6_a`) and (b) `E_t(m'R') = 1` iff `ν = r + α·Λ` (`exercise_14_6_b`, from
  `eq_14_11_8`, `eq_14_11_10`); (d) if log consumption growth is `g₀ + g₁·z + b·ε'` then the CRRA
  discount factor `β(C'/C)^{−γ}` is exponential affine with `Λ = γb`, `Λ_z = 0`,
  `r = −log β + γ(g₀ + g₁·z) − γ²b·b/2` (`exercise_14_6_d`).
* Exercise 14.7: for `c_{t+1} = c_t + µ + σ_cε_{t+1}` (`ex147_path`, `ex147_path_closed`),
  `E_0 C_t^{1−γ} = C_0^{1−γ}A^t` with `A = exp((1 − γ)µ + (1 − γ)²σ_c²/2)`
  (`ex147_moment`); the series (1) converges iff `βA < 1` (`exercise_14_7_a_summable_iff`), and
  then `U₀ = C₀^{1−γ}/((1 − γ)(1 − βA))` (`exercise_14_7_a`), which solves the recursion
  `U_t = C_t^{1−γ}/(1 − γ) + βE_tU_{t+1}` (`exercise_14_7_b`). (`γ = 1` is the log case,
  excluded as in the formula.)
* Exercise 14.14: the recursion for `(Ā_n, B̄_n)` with `Ā₁ = −δ₀`, `B̄₁ = −δ₁` gives
  `p_t(n) = exp(Ā_n + B̄_n·z_t)` (`exercise_14_14`, from `eq_14_11_12`, `affine_price_step`,
  `eq_14_11_13`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- LS, Exercise 14.6(a), p. 615: `E_tR_{j,t+1} = exp(ν_t(j))` for
`R_{j,t+1} = exp(ν − ½α·α + α·ε')`, `α_t(j) = α₀(j) + α_z(j)z_t`. -/
theorem exercise_14_6_a {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (ν : ℝ) (α₀ z : ι → ℝ)
    (αz : Matrix ι ι ℝ) :
    ∫ ω, Real.exp (ν - (α₀ + αz *ᵥ z) ⬝ᵥ (α₀ + αz *ᵥ z) / 2 +
      (α₀ + αz *ᵥ z) ⬝ᵥ fun k => ε k ω) ∂P = Real.exp ν :=
  eq_14_11_8 hind hlaw ν (α₀ + αz *ᵥ z)

/-- LS, Exercise 14.6(b)–(c), p. 616: `E_t(m_{t+1}R_{j,t+1}) = 1` iff
`ν_t(j) = r_t + α_t(j)·Λ_t` (2): the expected log return exceeds the short rate by the
exposures `α_t(j)` times the risk prices `Λ_t`. -/
theorem exercise_14_6_b {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ Λ₀ α₀ z : ι → ℝ)
    (Λz αz : Matrix ι ι ℝ) (ν : ℝ) :
    ∫ ω, Real.exp (affine_logm δ₀ δ₁ Λ₀ Λz z fun k => ε k ω) *
        Real.exp (ν - (α₀ + αz *ᵥ z) ⬝ᵥ (α₀ + αz *ᵥ z) / 2 +
          (α₀ + αz *ᵥ z) ⬝ᵥ fun k => ε k ω) ∂P = 1 ↔
      ν = (δ₀ + δ₁ ⬝ᵥ z) + (α₀ + αz *ᵥ z) ⬝ᵥ (Λ₀ + Λz *ᵥ z) :=
  eq_14_11_10 hind hlaw δ₀ δ₁ Λ₀ Λz z ν (α₀ + αz *ᵥ z)

/-- LS, Exercise 14.6(d), p. 616: if log consumption growth is `g₀ + g₁·z + b·ε'` then
`β(C'/C)^{−γ} = exp(−r − ½Λ·Λ − Λ·ε')` with `Λ = γb` (`Λ_z = 0`) and
`r = δ₀ + δ₁·z`, `δ₀ = −log β + γg₀ − γ²b·b/2`, `δ₁ = γg₁`. -/
theorem exercise_14_6_d {β : ℝ} (hβ : 0 < β) (γ g₀ : ℝ) (g₁ b z e : ι → ℝ) :
    Real.exp (affine_logm (-Real.log β + γ * g₀ - γ ^ 2 * (b ⬝ᵥ b) / 2) (γ • g₁) (γ • b) 0 z e) =
      β * Real.exp (-γ * (g₀ + g₁ ⬝ᵥ z + b ⬝ᵥ e)) := by
  rw [affine_logm, zero_mulVec, add_zero]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← Real.exp_log hβ, ← Real.exp_add, Real.exp_log hβ]
  congr 1
  ring

/-- LS, Exercise 14.7: log consumption `c_{t+1} = c_t + µ + σ_cx_t` from `c₀`. -/
def ex147_path (c₀ μ σ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => c₀
  | n + 1 => ex147_path c₀ μ σ x n + μ + σ * x n

/-- LS, Exercise 14.7: `c_t = c₀ + tµ + σ_c∑_{i<t}x_i`. -/
theorem ex147_path_closed (c₀ μ σ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    ex147_path c₀ μ σ x t = c₀ + t * μ + σ * ∑ i ∈ Finset.range t, x i := by
  induction t with
  | zero => simp [ex147_path]
  | succ n ih =>
    rw [ex147_path, ih, Finset.sum_range_succ]
    push_cast
    ring

/-- LS, Exercise 14.7(a): `E_0 C_t^{1−γ} = E_0 exp((1 − γ)c_t) = exp((1 − γ)c₀)A^t` with
`A = exp((1 − γ)µ + (1 − γ)²σ_c²/2)`. -/
theorem ex147_moment {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (γ c₀ μ σ : ℝ) (t : ℕ) :
    ∫ ω, Real.exp ((1 - γ) * ex147_path c₀ μ σ (fun i => ξ i ω) t) ∂P =
      Real.exp ((1 - γ) * c₀) * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) ^ t := by
  have hind' : iIndepFun (fun i : Fin t => ξ i) P := hind.precomp Fin.val_injective
  have h := lognormal_integral_exp_shocks hind' (fun i => hlaw i) ((1 - γ) * (c₀ + t * μ))
    (fun _ : Fin t => (1 - γ) * σ)
  have e : ∀ ω, (1 - γ) * ex147_path c₀ μ σ (fun i => ξ i ω) t =
      (1 - γ) * (c₀ + t * μ) + ∑ i : Fin t, (1 - γ) * σ * ξ i ω := by
    intro ω
    rw [ex147_path_closed, ← Fin.sum_univ_eq_sum_range (fun i => ξ i ω), Finset.mul_sum]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [h, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- LS, Exercise 14.7(a), p. 616: the series `∑β^tE_0C_t^{1−γ}` converges iff
`β exp((1 − γ)µ + (1 − γ)²σ_c²/2) < 1` (`β ≥ 0`). -/
theorem exercise_14_7_a_summable_iff {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) {β : ℝ} (hβ : 0 ≤ β) (γ c₀ μ σ : ℝ) :
    Summable (fun t : ℕ => β ^ t *
        ∫ ω, Real.exp ((1 - γ) * ex147_path c₀ μ σ (fun i => ξ i ω) t) ∂P) ↔
      β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) < 1 := by
  simp only [ex147_moment hind hlaw]
  have e : (fun t : ℕ => β ^ t * (Real.exp ((1 - γ) * c₀) *
      Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) ^ t)) =
      fun t => Real.exp ((1 - γ) * c₀) *
        (β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2)) ^ t := by
    funext t; rw [mul_pow]; ring
  rw [e, summable_mul_left_iff (Real.exp_pos _).ne', summable_geometric_iff_norm_lt_one,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hβ (Real.exp_pos _).le)]

/-- LS, Exercise 14.7(a), p. 616: if `0 ≤ β` and `βA < 1`, then
`U₀ = E_0∑β^tC_t^{1−γ}/(1 − γ) = C₀^{1−γ}/((1 − γ)(1 − βA))`, `A = exp((1 − γ)µ + (1 − γ)²σ_c²/2)`.
-/
theorem exercise_14_7_a {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : γ ≠ 1)
    (c₀ μ σ : ℝ) (hA : β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) < 1) :
    ∑' t : ℕ, β ^ t *
        ((∫ ω, Real.exp ((1 - γ) * ex147_path c₀ μ σ (fun i => ξ i ω) t) ∂P) / (1 - γ)) =
      Real.exp ((1 - γ) * c₀) /
        ((1 - γ) * (1 - β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2))) := by
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have h2 : (1 - β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2)) ≠ 0 := by linarith
  simp only [ex147_moment hind hlaw]
  have e : (fun t : ℕ => β ^ t * (Real.exp ((1 - γ) * c₀) *
      Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) ^ t / (1 - γ))) =
      fun t => Real.exp ((1 - γ) * c₀) / (1 - γ) *
        (β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2)) ^ t := by
    funext t; rw [mul_pow]; ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hβ (Real.exp_pos _).le) hA]
  field_simp

/-- LS, Exercise 14.7(b), p. 616: `U(c) = exp((1 − γ)c)/((1 − γ)(1 − βA))` solves the recursion
`U_t = C_t^{1−γ}/(1 − γ) + βE_tU_{t+1}`, `c_{t+1} = c_t + µ + σ_cε_{t+1}`. -/
theorem exercise_14_7_b {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β γ : ℝ} (hγ : γ ≠ 1)
    (μ σ c : ℝ) (hA : β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) ≠ 1) :
    let K := 1 / ((1 - γ) * (1 - β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2)))
    K * Real.exp ((1 - γ) * c) =
      Real.exp ((1 - γ) * c) / (1 - γ) + β * ∫ ω, K * Real.exp ((1 - γ) * (c + μ + σ * ε ω)) ∂P
    := by
  intro K
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have h2 : (1 - β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2)) ≠ 0 :=
    sub_ne_zero.2 (Ne.symm hA)
  have e : (fun ω => K * Real.exp ((1 - γ) * (c + μ + σ * ε ω))) =
      fun ω => K * Real.exp ((1 - γ) * (c + μ) + (1 - γ) * σ * ε ω) := by
    funext ω; congr 2; ring
  rw [e, integral_const_mul, lognormal_integral_exp_affine hε]
  have e2 : Real.exp ((1 - γ) * (c + μ) + ((1 - γ) * σ) ^ 2 / 2) =
      Real.exp ((1 - γ) * c) * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2]
  simp only [K]
  generalize Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) = A at h2 ⊢
  field_simp
  ring

/-- LS, Exercise 14.14, p. 621: the recursion
`Ā_{n+1} = Ā_n + B̄_n′(µ − CΛ₀) + ½B̄_n′CC′B̄_n − δ₀`, `B̄_{n+1}′ = B̄_n′(φ − CΛ_z) − δ₁′` with
`Ā₁ = −δ₀`, `B̄₁ = −δ₁` computes the bond prices `p_t(n) = exp(Ā_n + B̄_n·z_t)` of §14.11.2. -/
theorem exercise_14_14 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ Λ₀ μ : ι → ℝ)
    (φ C Λz : Matrix ι ι ℝ) :
    (affine_Abar δ₀ δ₁ Λ₀ μ φ C Λz 1 = -δ₀ ∧ affine_Abar.affine_Bbar δ₁ φ C Λz 1 = -δ₁) ∧
    (∀ n, affine_Abar δ₀ δ₁ Λ₀ μ φ C Λz (n + 1) = affine_Abar δ₀ δ₁ Λ₀ μ φ C Λz n +
        affine_Abar.affine_Bbar δ₁ φ C Λz n ⬝ᵥ (μ - C *ᵥ Λ₀) +
        affine_Abar.affine_Bbar δ₁ φ C Λz n ⬝ᵥ ((C * Cᵀ) *ᵥ affine_Abar.affine_Bbar δ₁ φ C Λz n)
          / 2 - δ₀) ∧
    (∀ n, affine_Abar.affine_Bbar δ₁ φ C Λz (n + 1) =
        (φ - C * Λz)ᵀ *ᵥ affine_Abar.affine_Bbar δ₁ φ C Λz n - δ₁) ∧
    ∀ n z, affine_price P ε δ₀ δ₁ Λ₀ μ φ C Λz n z =
      Real.exp (affine_Abar δ₀ δ₁ Λ₀ μ φ C Λz n + affine_Abar.affine_Bbar δ₁ φ C Λz n ⬝ᵥ z) :=
  ⟨eq_14_11_12 δ₀ δ₁ Λ₀ μ φ C Λz, fun _ => rfl, fun _ => rfl,
    fun n z => eq_14_11_13 hind hlaw δ₀ δ₁ Λ₀ μ φ C Λz n z⟩

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 14.8: a two-state Lucas tree and Modigliani–Miller

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercise 14.8,
pp. 616–617.

Log utility, `C_t = y_t`, a Markov chain `P` on a finite state space (two states in the book).

* (a) the discount factor `m(s, s') = βu′(y_{s'})/u′(y_s) = βy_s/y_{s'}` (`exercise_14_8_a`)
  and the risk-free gross return `1/∑_{s'}P(s, s')m(s, s')` (`exercise_14_8_a_riskfree`).
* (b) the tree price `p(s) = βy_s/(1 − β)` solves the Euler equation (`exercise_14_8_b`) and is
  its only solution (`exercise_14_8_b_unique`, from the contraction argument
  `ex148_homog_zero`).
* (c) the gross return on the tree is `y_{s'}/(βy_s)` (`exercise_14_8_c`).
* (d) with two states, the perpetual bond paying `η` has value `B(s) = y_sx_s`, `x` the explicit
  solution of a `2 × 2` linear system with determinant `(1 − β)(1 + β(1 − π_L − π_H)) > 0`
  (`ex148_det_pos`, `exercise_14_8_d`), unique (`exercise_14_8_d_unique`).
* (e)–(f) the equity paying `y − η` is worth `p − B`, its unique value (`exercise_14_8_e`), so
  bonds plus equity are worth the tree (Modigliani–Miller, `exercise_14_8_f`).
-/

namespace LS.AssetPricingEmpirics

variable {S : Type*} [Fintype S]

/-- LS, Exercise 14.8(a): the log-utility discount factor `m(s, s') = βy_s/y_{s'}`. -/
noncomputable def ex148_m (β : ℝ) (y : S → ℝ) (s s' : S) : ℝ := β * y s / y s'

omit [Fintype S] in
/-- LS, Exercise 14.8(a), p. 617: with `u = log`, `m(s, s') = βu′(y_{s'})/u′(y_s)`. -/
theorem exercise_14_8_a (β : ℝ) {y : S → ℝ} (hy : ∀ s, 0 < y s) (s s' : S) :
    β * (1 / y s') / (1 / y s) = ex148_m β y s s' := by
  have := (hy s).ne'
  have := (hy s').ne'
  rw [ex148_m]
  field_simp

/-- LS, Exercise 14.8(a), p. 617: the one-period risk-free bond costs `∑_{s'}P(s, s')m(s, s')`,
which is positive, so the risk-free gross return is its reciprocal. -/
theorem exercise_14_8_a_riskfree {β : ℝ} (hβ : 0 < β) {y : S → ℝ} (hy : ∀ s, 0 < y s)
    {P : S → S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1) (s : S) :
    0 < ∑ s', P s s' * ex148_m β y s s' ∧
      (1 / ∑ s', P s s' * ex148_m β y s s') * ∑ s', P s s' * ex148_m β y s s' = 1 := by
  have hpos : 0 < ∑ s', P s s' * ex148_m β y s s' := by
    obtain ⟨s', hs'⟩ : ∃ s', 0 < P s s' := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have : ∑ s', P s s' = 0 := Finset.sum_eq_zero fun s' _ => le_antisymm (h s') (hP0 s s')
      rw [hP1] at this
      exact one_ne_zero this
    refine lt_of_lt_of_le (mul_pos hs' (div_pos (mul_pos hβ (hy s)) (hy s'))) ?_
    exact Finset.single_le_sum (f := fun k => P s k * ex148_m β y s k)
      (fun k _ => mul_nonneg (hP0 s k) (div_pos (mul_pos hβ (hy s)) (hy k)).le)
      (Finset.mem_univ s')
  exact ⟨hpos, by field_simp⟩

/-- LS, Exercise 14.8(b), p. 617: `p(s) = βy_s/(1 − β)` solves
`p(s) = ∑_{s'}P(s, s')m(s, s')(p(s') + y_{s'})`. -/
theorem exercise_14_8_b {β : ℝ} (hβ : β ≠ 1) {y : S → ℝ} (hy : ∀ s, 0 < y s)
    {P : S → S → ℝ} (hP1 : ∀ s, ∑ s', P s s' = 1) (s : S) :
    β * y s / (1 - β) = ∑ s', P s s' * ex148_m β y s s' * (β * y s' / (1 - β) + y s') := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have e : ∀ s', P s s' * ex148_m β y s s' * (β * y s' / (1 - β) + y s') =
      β * y s / (1 - β) * P s s' := by
    intro s'
    have := (hy s').ne'
    rw [ex148_m]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun s' _ => e s', ← Finset.mul_sum, hP1, mul_one]

/-- A function with `g(s) = β∑_{s'}P(s, s')g(s')`, `0 ≤ β < 1`, `P` stochastic, is zero. -/
theorem ex148_homog_zero {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {P : S → S → ℝ}
    (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1) {g : S → ℝ}
    (h : ∀ s, g s = β * ∑ s', P s s' * g s') : g = 0 := by
  rcases isEmpty_or_nonempty S with hS | hS
  · funext s; exact isEmptyElim s
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s => |g s|) Finset.univ_nonempty
  have hle : |g s₀| ≤ β * |g s₀| := by
    calc |g s₀| = β * |∑ s', P s₀ s' * g s'| := by rw [h s₀, abs_mul, abs_of_nonneg hβ0]
      _ ≤ β * ∑ s', P s₀ s' * |g s'| := by
          refine mul_le_mul_of_nonneg_left ?_ hβ0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun s' _ => by rw [abs_mul, abs_of_nonneg (hP0 s₀ s')]
      _ ≤ β * ∑ s', P s₀ s' * |g s₀| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ => ?_) hβ0
          exact mul_le_mul_of_nonneg_left (hs₀ s' (Finset.mem_univ _)) (hP0 s₀ s')
      _ = β * |g s₀| := by rw [← Finset.sum_mul, hP1, one_mul]
  have h0 : |g s₀| = 0 := by
    have := abs_nonneg (g s₀)
    nlinarith
  funext s
  have := hs₀ s (Finset.mem_univ _)
  rw [h0] at this
  exact abs_nonpos_iff.1 this

/-- Two solutions of a pricing equation `f(s) = ∑_{s'}P(s, s')m(s, s')(d(s') + f(s'))` with the
log-utility `m` coincide. -/
theorem ex148_pricing_unique {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : S → ℝ}
    (hy : ∀ s, 0 < y s) {P : S → S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    (d f₁ f₂ : S → ℝ) (h₁ : ∀ s, f₁ s = ∑ s', P s s' * ex148_m β y s s' * (d s' + f₁ s'))
    (h₂ : ∀ s, f₂ s = ∑ s', P s s' * ex148_m β y s s' * (d s' + f₂ s')) : f₁ = f₂ := by
  have hg := ex148_homog_zero hβ0 hβ1 hP0 hP1 (g := fun s => (f₁ s - f₂ s) / y s) (fun s => by
    have := (hy s).ne'
    rw [h₁ s, h₂ s, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have := (hy s').ne'
    rw [ex148_m]
    field_simp
    ring)
  funext s
  have := congrFun hg s
  simp only [Pi.zero_apply, div_eq_zero_iff] at this
  rcases this with h | h
  · linarith
  · exact absurd h (hy s).ne'

/-- LS, Exercise 14.8(b), p. 617: `βy_s/(1 − β)` is the only solution of the Euler equation. -/
theorem exercise_14_8_b_unique {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : S → ℝ}
    (hy : ∀ s, 0 < y s) {P : S → S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    {p : S → ℝ} (hp : ∀ s, p s = ∑ s', P s s' * ex148_m β y s s' * (p s' + y s')) (s : S) :
    p s = β * y s / (1 - β) := by
  have := ex148_pricing_unique hβ0 hβ1 hy hP0 hP1 y p (fun s => β * y s / (1 - β))
    (fun s => by rw [hp s]; exact Finset.sum_congr rfl fun s' _ => by ring)
    (fun s => by
      rw [exercise_14_8_b hβ1.ne hy hP1 s]
      exact Finset.sum_congr rfl fun s' _ => by ring)
  exact congrFun this s

omit [Fintype S] in
/-- LS, Exercise 14.8(c), p. 617: the gross return on the tree from `s` to `s'` is
`(p(s') + y_{s'})/p(s) = y_{s'}/(βy_s)`. -/
theorem exercise_14_8_c {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : S → ℝ} (hy : ∀ s, 0 < y s)
    (s s' : S) :
    (β * y s' / (1 - β) + y s') / (β * y s / (1 - β)) = y s' / (β * y s) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have := (hy s).ne'
  have := hβ0.ne'
  field_simp
  ring

/-- The determinant `(1 − β)(1 + β(1 − π_L − π_H))` of the two-state bond system. -/
noncomputable def ex148_D (β πL πH : ℝ) : ℝ := (1 - β) * (1 + β * (1 - πL - πH))

/-- The determinant is positive for `0 ≤ β < 1` and `π_L, π_H < 1`. -/
theorem ex148_det_pos {β πL πH : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hL : πL < 1) (hH : πH < 1) :
    0 < ex148_D β πL πH := by
  unfold ex148_D
  apply mul_pos (by linarith)
  nlinarith

/-- LS, Exercise 14.8(d): the bond value per unit of dividend in state `L`,
`x_L = (r_L(1 − βπ_H) + β(1 − π_L)r_H)/D`, `r_L = β(π_Lη/y_L + (1 − π_L)η/y_H)`,
`r_H = β((1 − π_H)η/y_L + π_Hη/y_H)`. -/
noncomputable def ex148_xL (β πL πH η yL yH : ℝ) : ℝ :=
  (β * (πL * (η / yL) + (1 - πL) * (η / yH)) * (1 - β * πH) +
    β * (1 - πL) * (β * ((1 - πH) * (η / yL) + πH * (η / yH)))) / ex148_D β πL πH

/-- LS, Exercise 14.8(d): `x_H = ((1 − βπ_L)r_H + β(1 − π_H)r_L)/D`. -/
noncomputable def ex148_xH (β πL πH η yL yH : ℝ) : ℝ :=
  ((1 - β * πL) * (β * ((1 - πH) * (η / yL) + πH * (η / yH))) +
    β * (1 - πH) * (β * (πL * (η / yL) + (1 - πL) * (η / yH)))) / ex148_D β πL πH

/-- LS, Exercise 14.8(d): the bond value `B(s) = y_sx_s`. -/
noncomputable def ex148_B (β πL πH η yL yH : ℝ) : Fin 2 → ℝ :=
  ![yL * ex148_xL β πL πH η yL yH, yH * ex148_xH β πL πH η yL yH]

/-- LS, Exercise 14.8(d), p. 617: the perpetual risk-free bond paying `η` from `t̄ + 1` on is worth
`B(s) = y_sx_s`, which solves `B(s) = ∑_{s'}P(s, s')m(s, s')(η + B(s'))`. -/
theorem exercise_14_8_d {β πL πH yL yH : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hL : πL < 1)
    (hH : πH < 1) (hyL : 0 < yL) (hyH : 0 < yH) (η : ℝ) (s : Fin 2) :
    ex148_B β πL πH η yL yH s = ∑ s', ex142_P πL πH s s' * ex148_m β ![yL, yH] s s' *
      (η + ex148_B β πL πH η yL yH s') := by
  have hD := (ex148_det_pos hβ0 hβ1 hL hH).ne'
  have := hyL.ne'
  have := hyH.ne'
  rw [Fin.sum_univ_two]
  fin_cases s <;>
  · simp only [ex148_B, ex142_P, ex148_m, ex148_xL, ex148_xH]
    simp
    field_simp
    unfold ex148_D
    ring

/-- LS, Exercise 14.8(d): the bond value is the unique solution of its pricing equation. -/
theorem exercise_14_8_d_unique {β πL πH yL yH : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hL0 : 0 ≤ πL)
    (hL : πL < 1) (hH0 : 0 ≤ πH) (hH : πH < 1) (hyL : 0 < yL) (hyH : 0 < yH) (η : ℝ)
    {B : Fin 2 → ℝ}
    (hB : ∀ s, B s = ∑ s', ex142_P πL πH s s' * ex148_m β ![yL, yH] s s' * (η + B s')) :
    B = ex148_B β πL πH η yL yH := by
  have hy : ∀ s, 0 < (![yL, yH] : Fin 2 → ℝ) s := fun s => by fin_cases s <;> simp [hyL, hyH]
  have hP0 : ∀ s s', 0 ≤ ex142_P πL πH s s' := fun s s' => by
    fin_cases s <;> fin_cases s' <;> simp [ex142_P] <;> linarith
  have hP1 : ∀ s, ∑ s', ex142_P πL πH s s' = 1 := fun s => by
    fin_cases s <;> simp [ex142_P, Fin.sum_univ_two]
  exact ex148_pricing_unique hβ0 hβ1 hy hP0 hP1 (fun _ => η) B _ hB
    (exercise_14_8_d hβ0 hβ1 hL hH hyL hyH η)

/-- LS, Exercise 14.8(e), p. 617: equity paying `y_s − η` is worth `E(s) = p(s) − B(s)`: this
solves `E(s) = ∑_{s'}P(s, s')m(s, s')(y_{s'} − η + E(s'))`, and any solution equals it. -/
theorem exercise_14_8_e {β πL πH yL yH : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hL0 : 0 ≤ πL)
    (hL : πL < 1) (hH0 : 0 ≤ πH) (hH : πH < 1) (hyL : 0 < yL) (hyH : 0 < yH) (η : ℝ) :
    let p : Fin 2 → ℝ := fun s => β * (![yL, yH] : Fin 2 → ℝ) s / (1 - β)
    (∀ s, p s - ex148_B β πL πH η yL yH s = ∑ s', ex142_P πL πH s s' *
      ex148_m β ![yL, yH] s s' * ((![yL, yH] : Fin 2 → ℝ) s' - η +
        (p s' - ex148_B β πL πH η yL yH s'))) ∧
    ∀ E : Fin 2 → ℝ, (∀ s, E s = ∑ s', ex142_P πL πH s s' * ex148_m β ![yL, yH] s s' *
      ((![yL, yH] : Fin 2 → ℝ) s' - η + E s')) → ∀ s, E s = p s - ex148_B β πL πH η yL yH s := by
  intro p
  have hy : ∀ s, 0 < (![yL, yH] : Fin 2 → ℝ) s := fun s => by fin_cases s <;> simp [hyL, hyH]
  have hP0 : ∀ s s', 0 ≤ ex142_P πL πH s s' := fun s s' => by
    fin_cases s <;> fin_cases s' <;> simp [ex142_P] <;> linarith
  have hP1 : ∀ s, ∑ s', ex142_P πL πH s s' = 1 := fun s => by
    fin_cases s <;> simp [ex142_P, Fin.sum_univ_two]
  have hE : ∀ s, p s - ex148_B β πL πH η yL yH s = ∑ s', ex142_P πL πH s s' *
      ex148_m β ![yL, yH] s s' * ((![yL, yH] : Fin 2 → ℝ) s' - η +
        (p s' - ex148_B β πL πH η yL yH s')) := by
    intro s
    have h1 := exercise_14_8_b hβ1.ne hy hP1 s
    have h2 := exercise_14_8_d hβ0 hβ1 hL hH hyL hyH η s
    simp only [p]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ => by ring
  refine ⟨hE, fun E hE' s => ?_⟩
  exact congrFun (ex148_pricing_unique hβ0 hβ1 hy hP0 hP1 (fun s => (![yL, yH] : Fin 2 → ℝ) s - η)
    E (fun s => p s - ex148_B β πL πH η yL yH s) hE' hE) s

/-- LS, Exercise 14.8(f), p. 617: Modigliani–Miller: whatever the coupon `η`, the values of the
bonds and of the equity add up to the value of the tree, `B(s) + E(s) = βy_s/(1 − β)`. -/
theorem exercise_14_8_f {β πL πH yL yH : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hL0 : 0 ≤ πL)
    (hL : πL < 1) (hH0 : 0 ≤ πH) (hH : πH < 1) (hyL : 0 < yL) (hyH : 0 < yH) (η : ℝ)
    {E : Fin 2 → ℝ} (hE : ∀ s, E s = ∑ s', ex142_P πL πH s s' * ex148_m β ![yL, yH] s s' *
      ((![yL, yH] : Fin 2 → ℝ) s' - η + E s')) (s : Fin 2) :
    ex148_B β πL πH η yL yH s + E s = β * (![yL, yH] : Fin 2 → ℝ) s / (1 - β) := by
  rw [(exercise_14_8_e hβ0 hβ1 hL0 hL hH0 hH hyL hyH η).2 E hE s]
  ring

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 14.9–14.10: long-run risk

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.9–14.10,
pp. 618–619. Consumption `c_{t+1} = µ + z_t + c_t + σ_cε_{t+1}`, `z_{t+1} = ρz_t + σ_zε_{t+1}`.

* Exercise 14.9 (CRRA): (a) `m' = β(C'/C)^{−γ} = β exp(−γ(µ + z + σ_cε'))` (`exercise_14_9_a`);
  (b) `E_tm' = β exp(−γ(µ + z_t) + γ²σ_c²/2)` (`exercise_14_9_b`); (c)
  `E_t(m'm'') = β² exp(−γ(2µ + (1 + ρ)z_t) + γ²((σ_c + σ_z)² + σ_c²)/2)` (`exercise_14_9_c`);
  (d) both yields rise with `z_t`, the two-period yield by `γ(1 + ρ)/2 < γ` per unit
  (`exercise_14_9_d`); (e) the closed forms of `z_t` and `c_t` (`ex149_z_closed`,
  `ex149_c_closed`), the moments `E_0 exp((1 − γ)c_t)` (`ex149_moment`), and the sufficient
  condition `β exp((1 − γ)µ + (1 − γ)²(σ_c + σ_z/(1 − ρ))²/2) < 1` for the series (1) to converge
  (`exercise_14_9_e`).
* Exercise 14.10 (risk-sensitive recursion (14.7.6)): (a) `U = k₀ + k₁c + k₂z` solves the
  recursion with `k₁ = 1/(1 − β)`, `k₂ = β/((1 − β)(1 − βρ))`,
  `k₀ = β/(1 − β)(k₁µ − (k₁σ_c + k₂σ_z)²/(2θ))` (`exercise_14_10_a`), and these are the only
  such coefficients (`exercise_14_10_a_unique`); (b) the discount factor is
  `β exp(−(c' − c)) exp(wε' − w²/2)` with `w = −(k₁σ_c + k₂σ_z)/θ` (`exercise_14_10_b`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.9(a), p. 618: `β(C'/C)^{−γ} = β exp(−γ(c' − c))`, and with
`c' − c = µ + z + σ_cε'` this is `β exp(−γ(µ + z + σ_cε'))`. -/
theorem exercise_14_9_a (β γ μ z σ c e : ℝ) :
    β * (Real.exp (μ + z + c + σ * e) / Real.exp c) ^ (-γ) =
      β * Real.exp (-γ * (μ + z + σ * e)) := by
  rw [← Real.exp_sub, ← Real.exp_mul]
  congr 2
  ring

/-- LS, Exercise 14.9(b), p. 618: `E_tm' = β exp(−γ(µ + z_t) + γ²σ_c²/2)`; the short rate rises
with the predictable growth component `z_t`. -/
theorem exercise_14_9_b {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (β γ μ z σ : ℝ) :
    ∫ ω, β * Real.exp (-γ * (μ + z + σ * ε ω)) ∂P =
      β * Real.exp (-γ * (μ + z) + γ ^ 2 * σ ^ 2 / 2) := by
  have e : (fun ω => β * Real.exp (-γ * (μ + z + σ * ε ω))) =
      fun ω => β * Real.exp (-γ * (μ + z) + (-γ * σ) * ε ω) := by
    funext ω; congr 2; ring
  rw [e, integral_const_mul, lognormal_integral_exp_affine hε]
  congr 2
  ring

/-- LS, Exercise 14.9(c), p. 618: with `ε_{t+1} = ξ₀`, `ε_{t+2} = ξ₁` independent `N(0, 1)`,
`E_t(m_{t+1}m_{t+2}) = β² exp(−γ(2µ + (1 + ρ)z_t) + γ²((σ_c + σ_z)² + σ_c²)/2)`. -/
theorem exercise_14_9_c {ξ : Fin 2 → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (β γ μ ρ z σc σz : ℝ) :
    ∫ ω, β * Real.exp (-γ * (μ + z + σc * ξ 0 ω)) *
        (β * Real.exp (-γ * (μ + (ρ * z + σz * ξ 0 ω) + σc * ξ 1 ω))) ∂P =
      β ^ 2 * Real.exp (-γ * (2 * μ + (1 + ρ) * z) +
        γ ^ 2 * ((σc + σz) ^ 2 + σc ^ 2) / 2) := by
  have h := lognormal_integral_exp_shocks hind hlaw (-γ * (2 * μ + (1 + ρ) * z))
    ![-γ * (σc + σz), -γ * σc]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e : (fun ω => β * Real.exp (-γ * (μ + z + σc * ξ 0 ω)) *
      (β * Real.exp (-γ * (μ + (ρ * z + σz * ξ 0 ω) + σc * ξ 1 ω)))) =
      fun ω => β ^ 2 * Real.exp (-γ * (2 * μ + (1 + ρ) * z) +
        (-γ * (σc + σz) * ξ 0 ω + -γ * σc * ξ 1 ω)) := by
    funext ω
    rw [show β * Real.exp (-γ * (μ + z + σc * ξ 0 ω)) *
      (β * Real.exp (-γ * (μ + (ρ * z + σz * ξ 0 ω) + σc * ξ 1 ω))) =
      β ^ 2 * (Real.exp (-γ * (μ + z + σc * ξ 0 ω)) *
        Real.exp (-γ * (μ + (ρ * z + σz * ξ 0 ω) + σc * ξ 1 ω))) by ring, ← Real.exp_add]
    congr 2
    ring
  rw [e, integral_const_mul, h]
  congr 2
  ring

/-- LS, Exercise 14.9(d), p. 618: the one-period yield `−log E_tm'` and the two-period yield
`−½ log E_t(m'm'')` both rise with `z_t`, by `γ` and by `γ(1 + ρ)/2 < γ` per unit: long yields
move with the slowly moving `z_t` but less than short yields. -/
theorem exercise_14_9_d {β γ ρ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hρ : ρ < 1) (μ σc σz z : ℝ) :
    -Real.log (β * Real.exp (-γ * (μ + z) + γ ^ 2 * σc ^ 2 / 2)) =
        -Real.log β + γ * μ - γ ^ 2 * σc ^ 2 / 2 + γ * z ∧
      -Real.log (β ^ 2 * Real.exp (-γ * (2 * μ + (1 + ρ) * z) +
          γ ^ 2 * ((σc + σz) ^ 2 + σc ^ 2) / 2)) / 2 =
        -Real.log β + γ * μ - γ ^ 2 * ((σc + σz) ^ 2 + σc ^ 2) / 4 + γ * (1 + ρ) / 2 * z ∧
      γ * (1 + ρ) / 2 < γ := by
  refine ⟨?_, ?_, by nlinarith⟩
  · rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  · rw [Real.log_mul (pow_pos hβ 2).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    push_cast
    ring

/-- LS, Exercise 14.9: the state `z_{t+1} = ρz_t + σ_zx_t` from `z₀`. -/
def ex149_z (ρ σz z₀ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => z₀
  | n + 1 => ρ * ex149_z ρ σz z₀ x n + σz * x n

/-- LS, Exercise 14.9: log consumption `c_{t+1} = c_t + µ + z_t + σ_cx_t` from `c₀`. -/
def ex149_c (μ ρ σc σz c₀ z₀ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => c₀
  | n + 1 => ex149_c μ ρ σc σz c₀ z₀ x n + μ + ex149_z ρ σz z₀ x n + σc * x n

/-- `z_t = ρ^tz₀ + σ_z∑_{i<t}ρ^{t−1−i}x_i`. -/
theorem ex149_z_closed (ρ σz z₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    ex149_z ρ σz z₀ x t = ρ ^ t * z₀ + σz * ∑ i ∈ Finset.range t, ρ ^ (t - 1 - i) * x i := by
  induction t with
  | zero => simp [ex149_z]
  | succ n ih =>
    rw [ex149_z, ih, Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega]
    have e : ∀ i ∈ Finset.range n, ρ ^ (n + 1 - 1 - i) * x i = ρ * (ρ ^ (n - 1 - i) * x i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    ring

/-- `c_t = c₀ + tµ + z₀G_t + ∑_{i<t}(σ_c + σ_zG_{t−1−i})x_i` with `G_n = ∑_{k<n}ρ^k`. -/
theorem ex149_c_closed (μ ρ σc σz c₀ z₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    ex149_c μ ρ σc σz c₀ z₀ x t = c₀ + t * μ + z₀ * ∑ k ∈ Finset.range t, ρ ^ k +
      ∑ i ∈ Finset.range t, (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) * x i := by
  induction t with
  | zero => simp [ex149_c]
  | succ n ih =>
    rw [ex149_c, ih, ex149_z_closed, Finset.sum_range_succ, Finset.sum_range_succ (fun i =>
      (σc + σz * ∑ k ∈ Finset.range (n + 1 - 1 - i), ρ ^ k) * x i),
      show n + 1 - 1 - n = 0 by omega]
    have e : ∀ i ∈ Finset.range n, (σc + σz * ∑ k ∈ Finset.range (n + 1 - 1 - i), ρ ^ k) * x i =
        (σc + σz * ∑ k ∈ Finset.range (n - 1 - i), ρ ^ k) * x i +
          σz * (ρ ^ (n - 1 - i) * x i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, Finset.sum_range_succ]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.range_zero, Finset.sum_empty]
    push_cast
    ring

/-- LS, Exercise 14.9(e): `E_0 exp((1 − γ)c_t) = exp((1 − γ)(c₀ + tµ + z₀G_t) + (1 − γ)²∑_{i<t}
a_{t,i}²/2)`, `a_{t,i} = σ_c + σ_zG_{t−1−i}`. -/
theorem ex149_moment {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (γ μ ρ σc σz c₀ z₀ : ℝ) (t : ℕ) :
    ∫ ω, Real.exp ((1 - γ) * ex149_c μ ρ σc σz c₀ z₀ (fun i => ξ i ω) t) ∂P =
      Real.exp ((1 - γ) * (c₀ + t * μ + z₀ * ∑ k ∈ Finset.range t, ρ ^ k) +
        (1 - γ) ^ 2 * (∑ i ∈ Finset.range t,
          (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) ^ 2) / 2) := by
  have hind' : iIndepFun (fun i : Fin t => ξ i) P := hind.precomp Fin.val_injective
  have h := lognormal_integral_exp_shocks hind' (fun i => hlaw i)
    ((1 - γ) * (c₀ + t * μ + z₀ * ∑ k ∈ Finset.range t, ρ ^ k))
    (fun i : Fin t => (1 - γ) * (σc + σz * ∑ k ∈ Finset.range (t - 1 - (i : ℕ)), ρ ^ k))
  have e : ∀ ω, (1 - γ) * ex149_c μ ρ σc σz c₀ z₀ (fun i => ξ i ω) t =
      (1 - γ) * (c₀ + t * μ + z₀ * ∑ k ∈ Finset.range t, ρ ^ k) +
        ∑ i : Fin t, (1 - γ) * (σc + σz * ∑ k ∈ Finset.range (t - 1 - (i : ℕ)), ρ ^ k) * ξ i ω := by
    intro ω
    rw [ex149_c_closed, ← Fin.sum_univ_eq_sum_range (fun i =>
      (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) * ξ i ω), mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [h]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) ^ 2), Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `0 ≤ G_n ≤ 1/(1 − ρ)` for `0 ≤ ρ < 1`. -/
theorem ex149_geom_bound {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, ρ ^ k ∧ ∑ k ∈ Finset.range n, ρ ^ k ≤ 1 / (1 - ρ) := by
  refine ⟨Finset.sum_nonneg fun k _ => pow_nonneg h0 k, ?_⟩
  rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun k _ => pow_nonneg h0 k

/-- LS, Exercise 14.9(e), p. 618: with `σ_c, σ_z ≥ 0` and `0 ≤ ρ < 1`, the series
`∑β^tE_0C_t^{1−γ}` converges, so `U₀` in (1) exists, if
`β exp((1 − γ)µ + (1 − γ)²(σ_c + σ_z/(1 − ρ))²/2) < 1` (`0 ≤ β`). -/
theorem exercise_14_9_e {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) {β ρ σc σz : ℝ} (hβ : 0 ≤ β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hσc : 0 ≤ σc) (hσz : 0 ≤ σz) (γ μ c₀ z₀ : ℝ)
    (hA : β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * (σc + σz / (1 - ρ)) ^ 2 / 2) < 1) :
    Summable (fun t : ℕ => β ^ t *
      ∫ ω, Real.exp ((1 - γ) * ex149_c μ ρ σc σz c₀ z₀ (fun i => ξ i ω) t) ∂P) := by
  set r := β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * (σc + σz / (1 - ρ)) ^ 2 / 2)
  set K := Real.exp ((1 - γ) * c₀ + |1 - γ| * |z₀| * (1 / (1 - ρ)))
  have hr0 : 0 ≤ r := mul_nonneg hβ (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hβ t)
    (integral_nonneg fun _ => (Real.exp_pos _).le)) (fun t => ?_)
    ((summable_geometric_of_lt_one hr0 hA).mul_left K)
  rw [ex149_moment hind hlaw, show K * r ^ t = β ^ t * (K *
    Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * (σc + σz / (1 - ρ)) ^ 2 / 2) ^ t) by
      simp only [r]; rw [mul_pow]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ t)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hG := ex149_geom_bound hρ0 hρ1 t
  have hz : (1 - γ) * (z₀ * ∑ k ∈ Finset.range t, ρ ^ k) ≤ |1 - γ| * |z₀| * (1 / (1 - ρ)) := by
    calc (1 - γ) * (z₀ * ∑ k ∈ Finset.range t, ρ ^ k)
        ≤ |(1 - γ) * (z₀ * ∑ k ∈ Finset.range t, ρ ^ k)| := le_abs_self _
      _ = |1 - γ| * |z₀| * ∑ k ∈ Finset.range t, ρ ^ k := by
          rw [abs_mul, abs_mul, abs_of_nonneg hG.1, mul_assoc]
      _ ≤ |1 - γ| * |z₀| * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hG.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsq : ∑ i ∈ Finset.range t, (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) ^ 2 ≤
      t * (σc + σz / (1 - ρ)) ^ 2 := by
    have : ∀ i ∈ Finset.range t, (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) ^ 2 ≤
        (σc + σz / (1 - ρ)) ^ 2 := by
      intro i _
      have hG' := ex149_geom_bound hρ0 hρ1 (t - 1 - i)
      have h1 : 0 ≤ σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k :=
        add_nonneg hσc (mul_nonneg hσz hG'.1)
      have h2 : σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k ≤ σc + σz / (1 - ρ) := by
        have := mul_le_mul_of_nonneg_left hG'.2 hσz
        rw [mul_one_div] at this
        linarith
      exact pow_le_pow_left₀ h1 h2 2
    have := Finset.sum_le_sum this
    simpa using this
  have hsq' := mul_le_mul_of_nonneg_left hsq (sq_nonneg (1 - γ))
  nlinarith

/-- LS, Exercise 14.10(a), p. 619: with `U' = k₀ + k₁(µ + c + z + σ_cε) + k₂(ρz + σ_zε)`,
the guess `U = k₀ + k₁c + k₂z` solves `U = c − βθ log E exp(−U'/θ)` for all `(c, z)` when
`k₁ = 1/(1 − β)`, `k₂ = β/((1 − β)(1 − βρ))`, `k₀ = β/(1 − β)(k₁µ − (k₁σ_c + k₂σ_z)²/(2θ))`. -/
theorem exercise_14_10_a {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β θ ρ : ℝ}
    (hβ : β ≠ 1) (hβρ : β * ρ ≠ 1) (hθ : θ ≠ 0) (μ σc σz c z : ℝ) :
    let k₁ := 1 / (1 - β)
    let k₂ := β / ((1 - β) * (1 - β * ρ))
    let k₀ := β / (1 - β) * (k₁ * μ - (k₁ * σc + k₂ * σz) ^ 2 / (2 * θ))
    k₀ + k₁ * c + k₂ * z = c - β * θ * Real.log (∫ ω, Real.exp
      (-(k₀ + k₁ * (μ + c + z + σc * ε ω) + k₂ * (ρ * z + σz * ε ω)) / θ) ∂P) := by
  intro k₁ k₂ k₀
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h2 : (1 - β * ρ) ≠ 0 := sub_ne_zero.2 (Ne.symm hβρ)
  have h := tallarini_rs_gaussian hε hθ (k₀ + k₁ * (μ + c + z) + k₂ * ρ * z) (k₁ * σc + k₂ * σz)
  unfold tallarini_rs at h
  have e : (fun ω => Real.exp (-(k₀ + k₁ * (μ + c + z + σc * ε ω) + k₂ * (ρ * z + σz * ε ω)) / θ))
      = fun ω => Real.exp (-(k₀ + k₁ * (μ + c + z) + k₂ * ρ * z + (k₁ * σc + k₂ * σz) * ε ω) / θ)
      := by funext ω; congr 2; ring
  rw [e]
  have h' : θ * Real.log (∫ ω, Real.exp
      (-(k₀ + k₁ * (μ + c + z) + k₂ * ρ * z + (k₁ * σc + k₂ * σz) * ε ω) / θ) ∂P) =
      -(k₀ + k₁ * (μ + c + z) + k₂ * ρ * z - (k₁ * σc + k₂ * σz) ^ 2 / (2 * θ)) := by linarith
  rw [mul_assoc, h']
  simp only [k₀, k₁, k₂]
  field_simp
  ring

/-- LS, Exercise 14.10(a): the coefficients are unique: if `U = k₀ + k₁c + k₂z` solves the
recursion for all `(c, z)`, then `(k₀, k₁, k₂)` are those of `exercise_14_10_a`. -/
theorem exercise_14_10_a_unique {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β θ ρ : ℝ}
    (hβ : β ≠ 1) (hβρ : β * ρ ≠ 1) (hθ : θ ≠ 0) (μ σc σz k₀ k₁ k₂ : ℝ)
    (h : ∀ c z, k₀ + k₁ * c + k₂ * z = c - β * θ * Real.log (∫ ω, Real.exp
      (-(k₀ + k₁ * (μ + c + z + σc * ε ω) + k₂ * (ρ * z + σz * ε ω)) / θ) ∂P)) :
    k₁ = 1 / (1 - β) ∧ k₂ = β / ((1 - β) * (1 - β * ρ)) ∧
      k₀ = β / (1 - β) * (k₁ * μ - (k₁ * σc + k₂ * σz) ^ 2 / (2 * θ)) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h2 : (1 - β * ρ) ≠ 0 := sub_ne_zero.2 (Ne.symm hβρ)
  have key : ∀ c z, k₀ + k₁ * c + k₂ * z = c + β * (k₀ + k₁ * (μ + c + z) + k₂ * ρ * z -
      (k₁ * σc + k₂ * σz) ^ 2 / (2 * θ)) := by
    intro c z
    have hg := tallarini_rs_gaussian hε hθ (k₀ + k₁ * (μ + c + z) + k₂ * ρ * z)
      (k₁ * σc + k₂ * σz)
    unfold tallarini_rs at hg
    have e : (fun ω => Real.exp (-(k₀ + k₁ * (μ + c + z + σc * ε ω) +
        k₂ * (ρ * z + σz * ε ω)) / θ)) = fun ω => Real.exp (-(k₀ + k₁ * (μ + c + z) +
          k₂ * ρ * z + (k₁ * σc + k₂ * σz) * ε ω) / θ) := by
      funext ω; congr 2; ring
    have hb := congrArg (fun w => β * w) hg
    simp only at hb
    rw [h c z, e]
    linarith
  have hk₁ : k₁ = 1 / (1 - β) := by
    have := key 1 0
    have := key 0 0
    field_simp
    linarith
  have hk₂ : k₂ = β / ((1 - β) * (1 - β * ρ)) := by
    have e1 := key 0 1
    have e0 := key 0 0
    have : k₂ * (1 - β * ρ) = β * k₁ := by linarith
    rw [hk₁] at this
    have h3 : k₂ * ((1 - β) * (1 - β * ρ)) = β := by
      rw [← mul_assoc, mul_comm k₂, mul_assoc, this]; field_simp
    rw [eq_div_iff (mul_ne_zero h1 h2)]
    exact h3
  refine ⟨hk₁, hk₂, ?_⟩
  have := key 0 0
  rw [div_mul_eq_mul_div, eq_div_iff h1]
  linear_combination this

/-- LS, Exercise 14.10(b), p. 619: the likelihood ratio in the discount factor
`m' = β exp(−(c' − c)) exp(−U'/θ)/E exp(−U'/θ)` is `exp(wε' − w²/2)` with
`w = −(k₁σ_c + k₂σ_z)/θ`, for any `U' = a + (k₁σ_c + k₂σ_z)ε'`. -/
theorem exercise_14_10_b {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (θ : ℝ)
    (a k₁ k₂ σc σz x : ℝ) :
    Real.exp (-(a + (k₁ * σc + k₂ * σz) * x) / θ) /
        ∫ ω, Real.exp (-(a + (k₁ * σc + k₂ * σz) * ε ω) / θ) ∂P =
      lognormal_lr (-(k₁ * σc + k₂ * σz) / θ) x := by
  have e : ∀ y, -(a + (k₁ * σc + k₂ * σz) * y) / θ =
      -a / θ + (-(k₁ * σc + k₂ * σz) / θ) * y := fun y => by ring
  simp only [e]
  rw [lognormal_integral_exp_affine hε, ← Real.exp_sub, lognormal_lr]
  congr 1
  ring

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 14.11: stochastic volatility

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercise 14.11,
pp. 619–620. Consumption `c_{t+1} = µ + c_t + σ_c(s_t)ε_{t+1}`, `s_t` a two-state chain with
`σ_c(0) = σ_L < σ_H = σ_c(1)`, transition matrix `[[π₀, 1 − π₀], [1 − π₁, π₁]]`.

* (a)–(b) `m' = β(C'/C)^{−γ} = β exp(−γ(µ + σ_c(s)ε'))` (`exercise_14_11_b`).
* (c) `E_tm' = q₁(s) = β exp(−γµ + γ²σ_c(s)²/2)` (`exercise_14_11_c`); the bond is dearer, the
  short rate lower, in the volatile state: a precautionary effect (`exercise_14_11_c_vol`).
* (d) `E_t(m'm'') = q₁(s)∑_{s'}P(s, s')q₁(s')` (`exercise_14_11_d`).
* (e) the two-period bond is dearer in the volatile state too:
  `q₂(1) − q₂(0) = (q₁(1) − q₁(0))(π₁q₁(1) + π₀q₁(0)) > 0` (`exercise_14_11_e`).
* (f) with `s_t` hidden, the price is the belief-weighted `∑_sπ̃_t(s)q₁(s)`
  (`exercise_14_11_f_price`), and the belief is updated by Bayes' law on the observed growth and
  then propagated by `P` (the Hamilton filter), which yields a probability vector
  (`exercise_14_11_f_filter`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.11(c): the one-period bond price `q₁(σ) = β exp(−γµ + γ²σ²/2)` in a state
with volatility `σ`. -/
noncomputable def ex1411_q1 (β γ μ σ : ℝ) : ℝ := β * Real.exp (-γ * μ + γ ^ 2 * σ ^ 2 / 2)

/-- LS, Exercise 14.11(a)–(b), p. 619: `m' = β(C'/C)^{−γ} = β exp(−γ(µ + σ_c(s)ε'))`. -/
theorem exercise_14_11_b (β γ μ σ c e : ℝ) :
    β * (Real.exp (μ + c + σ * e) / Real.exp c) ^ (-γ) = β * Real.exp (-γ * (μ + σ * e)) := by
  have h := exercise_14_9_a β γ μ 0 σ c e
  simp only [add_zero] at h
  exact h

/-- LS, Exercise 14.11(c), p. 619: `E_tm' = β exp(−γµ + γ²σ_c(s_t)²/2)`. -/
theorem exercise_14_11_c {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (β γ μ σ : ℝ) :
    ∫ ω, β * Real.exp (-γ * (μ + σ * ε ω)) ∂P = ex1411_q1 β γ μ σ := by
  have h := exercise_14_9_b hε β γ μ 0 σ
  simp only [add_zero] at h
  exact h

/-- LS, Exercise 14.11(c): with `γ ≠ 0`, `β > 0` and `0 ≤ σ_L < σ_H`, `q₁(σ_L) < q₁(σ_H)`:
the risk-free rate is lower in the high-volatility state. -/
theorem exercise_14_11_c_vol {β γ σL σH : ℝ} (hβ : 0 < β) (hγ : γ ≠ 0) (hL : 0 ≤ σL)
    (hLH : σL < σH) (μ : ℝ) : ex1411_q1 β γ μ σL < ex1411_q1 β γ μ σH := by
  unfold ex1411_q1
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
  have h1 : σL ^ 2 < σH ^ 2 := pow_lt_pow_left₀ hLH hL two_ne_zero
  have h2 : 0 < γ ^ 2 := by positivity
  nlinarith

/-- LS, Exercise 14.11(d): the two-period price
`q₂(s) = ∑_{s'}P(s, s')E[m'm'' | s, s']`, `(ε', ε'') ∼ N(0, 1) ⊗ N(0, 1)`. -/
noncomputable def ex1411_q2 (β γ μ π₀ π₁ : ℝ) (σ : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  ∑ j, ex142_P π₀ π₁ i j * ∫ p : ℝ × ℝ, β * Real.exp (-γ * (μ + σ i * p.1)) *
    (β * Real.exp (-γ * (μ + σ j * p.2))) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- LS, Exercise 14.11(d), p. 620: `E_t(m_{t+1}m_{t+2}) = q₁(s_t)∑_{s'}P(s_t, s')q₁(s')`. -/
theorem exercise_14_11_d (β γ μ π₀ π₁ : ℝ) (σ : Fin 2 → ℝ) (i : Fin 2) :
    ex1411_q2 β γ μ π₀ π₁ σ i =
      ex1411_q1 β γ μ (σ i) * ∑ j, ex142_P π₀ π₁ i j * ex1411_q1 β γ μ (σ j) := by
  rw [ex1411_q2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq : ∀ s : ℝ, ∫ x, β * Real.exp (-γ * (μ + s * x)) ∂(gaussianReal 0 1) =
      ex1411_q1 β γ μ s := by
    intro s
    have e : (fun x => β * Real.exp (-γ * (μ + s * x))) =
        fun x => β * Real.exp (-γ * μ + (-γ * s) * x) := by
      funext x; congr 2; ring
    rw [e, integral_const_mul, ex142_integral_exp, ex1411_q1]
    congr 2
    push_cast
    ring
  rw [integral_prod_mul (fun x => β * Real.exp (-γ * (μ + σ i * x)))
    (fun y => β * Real.exp (-γ * (μ + σ j * y))), hq, hq]
  ring

/-- LS, Exercise 14.11(e), p. 620: two-period bonds are also dearer (long rates lower) in the
volatile state: `q₂(1) − q₂(0) = (q₁(1) − q₁(0))(π₁q₁(1) + π₀q₁(0)) > 0`. -/
theorem exercise_14_11_e {β γ σL σH π₀ π₁ : ℝ} (hβ : 0 < β) (hγ : γ ≠ 0) (hL : 0 ≤ σL)
    (hLH : σL < σH) (h₀ : 0 < π₀) (h₁ : 0 < π₁) (μ : ℝ) :
    ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 1 - ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 0 =
      (ex1411_q1 β γ μ σH - ex1411_q1 β γ μ σL) *
        (π₁ * ex1411_q1 β γ μ σH + π₀ * ex1411_q1 β γ μ σL) ∧
    ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 0 < ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 1 := by
  have hd := exercise_14_11_c_vol hβ hγ hL hLH μ
  have ha : 0 < ex1411_q1 β γ μ σL := mul_pos hβ (Real.exp_pos _)
  have key : ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 1 - ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 0 =
      (ex1411_q1 β γ μ σH - ex1411_q1 β γ μ σL) *
        (π₁ * ex1411_q1 β γ μ σH + π₀ * ex1411_q1 β γ μ σL) := by
    rw [exercise_14_11_d, exercise_14_11_d, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ex142_P]
    ring
  refine ⟨key, ?_⟩
  have : 0 < (ex1411_q1 β γ μ σH - ex1411_q1 β γ μ σL) *
      (π₁ * ex1411_q1 β γ μ σH + π₀ * ex1411_q1 β γ μ σL) := by
    apply mul_pos (by linarith)
    have := mul_pos h₁ (ha.trans hd)
    have := mul_pos h₀ ha
    linarith
  linarith

/-- LS, Exercise 14.11(f), p. 620: if the consumer holds belief `π̃(s)` about the hidden state,
the expectation of `m'` is the belief-weighted mixture of the full-information expectations:
`∑_sπ̃(s)E[m' | s] = ∑_sπ̃(s)q₁(σ_c(s))`. -/
theorem exercise_14_11_f_price (β γ μ : ℝ) (σ πt : Fin 2 → ℝ) :
    ∑ s, πt s * ∫ x, β * Real.exp (-γ * (μ + σ s * x)) ∂(gaussianReal 0 1) =
      ∑ s, πt s * ex1411_q1 β γ μ (σ s) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have e : (fun x => β * Real.exp (-γ * (μ + σ s * x))) =
      fun x => β * Real.exp (-γ * μ + (-γ * σ s) * x) := by
    funext x; congr 2; ring
  rw [e, integral_const_mul, ex142_integral_exp, ex1411_q1]
  congr 2
  push_cast
  ring

/-- LS, Exercise 14.11(f): one step of the Hamilton filter: after observing growth `g`,
`π̃'(s') = ∑_sπ̃(s)f_s(g)P(s, s')/∑_sπ̃(s)f_s(g)`, `f_s` the `N(µ, σ_c(s)²)` density. -/
noncomputable def ex1411_filter (π₀ π₁ μ : ℝ) (σ πt : Fin 2 → ℝ) (g : ℝ) (s' : Fin 2) : ℝ :=
  (∑ s, πt s * gaussianPDFReal μ (σ s ^ 2).toNNReal g * ex142_P π₀ π₁ s s') /
    ∑ s, πt s * gaussianPDFReal μ (σ s ^ 2).toNNReal g

/-- LS, Exercise 14.11(f): the filtered belief is a probability vector (for a prior belief that is
one, with `σ_c(s) ≠ 0` and `π₀, π₁ ∈ [0, 1]`). -/
theorem exercise_14_11_f_filter {π₀ π₁ : ℝ} (h₀ : 0 ≤ π₀) (h₀' : π₀ ≤ 1) (h₁ : 0 ≤ π₁)
    (h₁' : π₁ ≤ 1) (μ : ℝ) {σ πt : Fin 2 → ℝ} (hσ : ∀ s, σ s ≠ 0) (hπ : ∀ s, 0 ≤ πt s)
    (hπ1 : ∑ s, πt s = 1) (g : ℝ) :
    (∀ s', 0 ≤ ex1411_filter π₀ π₁ μ σ πt g s') ∧ ∑ s', ex1411_filter π₀ π₁ μ σ πt g s' = 1 := by
  have hf : ∀ s, 0 < gaussianPDFReal μ (σ s ^ 2).toNNReal g := fun s =>
    gaussianPDFReal_pos _ _ _ (by
      intro h
      rw [Real.toNNReal_eq_zero] at h
      have := hσ s
      have : 0 < σ s ^ 2 := by positivity
      linarith)
  have hP : ∀ s s', 0 ≤ ex142_P π₀ π₁ s s' := fun s s' => by
    fin_cases s <;> fin_cases s' <;> simp [ex142_P] <;> linarith
  have hD : 0 < ∑ s, πt s * gaussianPDFReal μ (σ s ^ 2).toNNReal g := by
    obtain ⟨s, hs⟩ : ∃ s, 0 < πt s := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have : ∑ s, πt s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (h s) (hπ s)
      rw [hπ1] at this
      exact one_ne_zero this
    refine lt_of_lt_of_le (mul_pos hs (hf s)) ?_
    exact Finset.single_le_sum (f := fun k => πt k * gaussianPDFReal μ (σ k ^ 2).toNNReal g)
      (fun k _ => mul_nonneg (hπ k) (hf k).le) (Finset.mem_univ s)
  refine ⟨fun s' => div_nonneg (Finset.sum_nonneg fun s _ =>
    mul_nonneg (mul_nonneg (hπ s) (hf s).le) (hP s s')) hD.le, ?_⟩
  simp only [ex1411_filter]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hrow : ∀ s, ∑ s', πt s * gaussianPDFReal μ (σ s ^ 2).toNNReal g * ex142_P π₀ π₁ s s' =
      πt s * gaussianPDFReal μ (σ s ^ 2).toNNReal g := by
    intro s
    rw [← Finset.mul_sum, Fin.sum_univ_two]
    fin_cases s <;> simp [ex142_P]
  rw [Finset.sum_congr rfl fun s _ => hrow s, div_self hD.ne']

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 14.12–14.13: learning about growth

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.12–14.13,
pp. 620–621. Log utility, so `m_{t+1} = βC_t/C_{t+1} = β exp(−(c_{t+1} − c_t))` whatever the
consumer believes (`exercise_14_12_a`); learning enters through the conditional law of growth.

* Exercise 14.12 (`c_{t+1} − c_t = µ + σ_cε_{t+1}`; the printed `z_t` belongs to 14.13): Gaussian
  conjugate updating, as an identity of densities, prior × likelihood = predictive × posterior
  (`exercise_14_12_conjugate`); the posterior variances are LSTimeSeries' Jovanovic recursion
  `Σ_{t+1} = Σ_tσ_c²/(Σ_t + σ_c²)` (`LS.TimeSeries.jov_Sigma`), with
  `Σ_t = σ_µ²σ_c²/(σ_c² + tσ_µ²)` (`LS.TimeSeries.jov_closed`), strictly decreasing
  (`ex1412_Sigma_strictAnti`) to zero (`LS.TimeSeries.jov_tendsto_zero`). Under the predictive law
  `N(µ̂_t, σ_c² + Σ_t)`, `E_tm' = β exp(−µ̂_t + (σ_c² + Σ_t)/2)` (`exercise_14_12_a`), so the gross
  risk-free rate is `β^{−1}exp(µ̂_t − (σ_c² + Σ_t)/2)` (`exercise_14_12_b`). The posterior mean is
  a martingale under the consumer's predictive law (`exercise_14_12_b_martingale`), so the log
  rate is expected to rise, by `(Σ_t − Σ_{t+1})/2 > 0` (`exercise_14_12_b_drift`).
* Exercise 14.13 (hidden `z_t`, unknown `µ`, the same shock in both equations): the Kalman step
  for the state `(µ, z)` with correlated noise; with prior error covariance `Σ`, the innovation
  `e = y' − µ̂ − ẑ` has variance `Ω = Σ₁₁ + 2Σ₁₂ + Σ₂₂ + σ_c²`; the gain
  `K = ((Σ₁₁ + Σ₁₂)/Ω, (ρ(Σ₁₂ + Σ₂₂) + σ_zσ_c)/Ω)` makes the updated errors orthogonal to the
  innovation (`exercise_14_13_orth`), and their covariance is
  `AΣA′ + CC′ − KΩK′` (`exercise_14_13_riccati`). Under the predictive law `N(µ̂ + ẑ, Ω)`,
  `E_tm' = β exp(−(µ̂_t + ẑ_t) + Ω_t/2)` (`exercise_14_13_a`). Part (b) is a simulation and is not
  formalised.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Filter Topology

/-- LS, Exercise 14.12, p. 620, conjugate updating: for prior `µ ∼ N(m, v)` and observation
`y = µ + σ_cε`, `σ_c² = s`, the joint density factors as
`N(m, v)(µ) N(µ, s)(y) = N(m, v + s)(y) N((sm + vy)/(v + s), vs/(v + s))(µ)`: the predictive law of
`y` is `N(m, v + s)` and the posterior of `µ` is `N((sm + vy)/(v + s), vs/(v + s))`. -/
theorem exercise_14_12_conjugate {v s : NNReal} (hv : 0 < v) (hs : 0 < s) (m μ y : ℝ) :
    gaussianPDFReal m v μ * gaussianPDFReal μ s y =
      gaussianPDFReal m (v + s) y *
        gaussianPDFReal ((s * m + v * y) / (v + s)) (v * s / (v + s)) μ := by
  have hv' : (0 : ℝ) < v := hv
  have hs' : (0 : ℝ) < s := hs
  have hvs : (0 : ℝ) < v + s := by positivity
  simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div]
  have hc : (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * s))⁻¹ =
      (Real.sqrt (2 * Real.pi * (v + s)))⁻¹ *
        (Real.sqrt (2 * Real.pi * (v * s / (v + s))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(μ - m) ^ 2 / (2 * v)) *
        ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * s)))
      = ((Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * s))⁻¹) *
          Real.exp (-(μ - m) ^ 2 / (2 * v) + -(y - μ) ^ 2 / (2 * s)) := by
        rw [Real.exp_add]; ring
    _ = ((Real.sqrt (2 * Real.pi * (v + s)))⁻¹ *
          (Real.sqrt (2 * Real.pi * (v * s / (v + s))))⁻¹) *
          Real.exp (-(y - m) ^ 2 / (2 * (v + s)) +
            -(μ - (s * m + v * y) / (v + s)) ^ 2 / (2 * (v * s / (v + s)))) := by
        rw [hc]
        congr 2
        field_simp
        ring
    _ = _ := by rw [Real.exp_add]; ring

/-- LS, Exercise 14.12(a)–(b): the posterior mean after observing growth `y`,
`µ̂' = µ̂ + Σ/(Σ + σ_c²)(y − µ̂)`, the conjugate posterior mean `(σ_c²µ̂ + Σy)/(Σ + σ_c²)`. -/
noncomputable def ex1412_mean (R S m y : ℝ) : ℝ := m + S / (S + R) * (y - m)

/-- The Kalman form of the posterior mean is the conjugate one. -/
theorem ex1412_mean_eq {R S : ℝ} (h : S + R ≠ 0) (m y : ℝ) :
    ex1412_mean R S m y = (R * m + S * y) / (S + R) := by
  rw [ex1412_mean]
  field_simp
  ring

/-- LS, Exercise 14.12: the posterior variances `Σ_t` fall strictly with `t`
(`σ_c² > 0`, `σ_µ² > 0`). -/
theorem ex1412_Sigma_strictAnti {R S0 : ℝ} (hR : 0 < R) (hS0 : 0 < S0) (t : ℕ) :
    LS.TimeSeries.jov_Sigma R S0 (t + 1) < LS.TimeSeries.jov_Sigma R S0 t := by
  rw [LS.TimeSeries.jov_closed hR hS0.le, LS.TimeSeries.jov_closed hR hS0.le]
  apply div_lt_div_of_pos_left (mul_pos hS0 hR) (by positivity)
  push_cast
  linarith

/-- LS, Exercise 14.12(a), p. 620: with log utility `m' = βC/C' = β exp(−(c' − c))`, and under the
predictive law `c' − c ∼ N(µ̂_t, σ_c² + Σ_t)`, `E_tm' = β exp(−µ̂_t + (σ_c² + Σ_t)/2)`. -/
theorem exercise_14_12_a (β c c' : ℝ) (mh : ℝ) (V : NNReal) :
    β * Real.exp c / Real.exp c' = β * Real.exp (-(c' - c)) ∧
      ∫ y, β * Real.exp (-y) ∂(gaussianReal mh V) = β * Real.exp (-mh + V / 2) := by
  refine ⟨by rw [neg_sub, Real.exp_sub]; ring, ?_⟩
  have e : (fun y => β * Real.exp (-y)) = fun y => β * Real.exp (0 + (-1) * y) := by
    funext y; congr 2; ring
  rw [e, integral_const_mul, ex142_integral_exp]
  congr 2
  ring

/-- LS, Exercise 14.12(b), p. 620: the gross risk-free return
`R_t = 1/E_tm' = β^{−1}exp(µ̂_t − (σ_c² + Σ_t)/2)`; its log is
`−log β + µ̂_t − (σ_c² + Σ_t)/2`. -/
theorem exercise_14_12_b {β : ℝ} (hβ : 0 < β) (mh R S : ℝ) :
    1 / (β * Real.exp (-mh + (R + S) / 2)) = β⁻¹ * Real.exp (mh - (R + S) / 2) ∧
      Real.log (1 / (β * Real.exp (-mh + (R + S) / 2))) = -Real.log β + mh - (R + S) / 2 := by
  constructor
  · rw [one_div, mul_inv, ← Real.exp_neg]; ring_nf
  · rw [one_div, Real.log_inv, Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- `∫ (a + by) dN(m, v) = a + bm`. -/
theorem ex1412_integral_affine (m : ℝ) (v : NNReal) (a b : ℝ) :
    ∫ y, a + b * y ∂(gaussianReal m v) = a + b * m := by
  have hint : Integrable (fun y : ℝ => y) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (integrable_const a) (hint.const_mul b), integral_const_mul,
    integral_id_gaussianReal]
  simp

/-- LS, Exercise 14.12(b): the posterior mean is a martingale under the consumer's predictive
law `y ∼ N(µ̂, σ_c² + Σ)`: `E µ̂' = µ̂`. -/
theorem exercise_14_12_b_martingale (R S mh : ℝ) (V : NNReal) :
    ∫ y, ex1412_mean R S mh y ∂(gaussianReal mh V) = mh := by
  have e : (fun y => ex1412_mean R S mh y) =
      fun y => (mh - S / (S + R) * mh) + S / (S + R) * y := by
    funext y; rw [ex1412_mean]; ring
  rw [e, ex1412_integral_affine]
  ring

/-- LS, Exercise 14.12(b): the expected change of the log risk-free rate,
`E_t log R_{t+1} − log R_t = (Σ_t − Σ_{t+1})/2`, is positive: the rate is expected to rise as the
consumer learns `µ` and the precautionary term `Σ_t` vanishes. -/
theorem exercise_14_12_b_drift {R S0 β : ℝ} (hR : 0 < R) (hS0 : 0 < S0) (mh : ℝ) (t : ℕ) :
    let S := LS.TimeSeries.jov_Sigma R S0 t
    let S' := LS.TimeSeries.jov_Sigma R S0 (t + 1)
    ∫ y, (-Real.log β + ex1412_mean R S mh y - (R + S') / 2)
        ∂(gaussianReal mh (R + S).toNNReal) - (-Real.log β + mh - (R + S) / 2) =
      (S - S') / 2 ∧ 0 < (S - S') / 2 := by
  intro S S'
  have e : (fun y => -Real.log β + ex1412_mean R S mh y - (R + S') / 2) =
      fun y => (-Real.log β - (R + S') / 2 + mh - S / (S + R) * mh) + S / (S + R) * y := by
    funext y; rw [ex1412_mean]; ring
  constructor
  · rw [e, ex1412_integral_affine]
    ring
  · have := ex1412_Sigma_strictAnti hR hS0 t
    simp only [S, S']
    linarith

/-- LS, Exercise 14.13: the innovation variance `Ω = Σ₁₁ + 2Σ₁₂ + Σ₂₂ + σ_c²` of
`y' = µ + z + σ_cε'` given the prior error covariance `Σ` of `(µ, z)`. -/
noncomputable def ex1413_Omega (S11 S12 S22 σc : ℝ) : ℝ := S11 + 2 * S12 + S22 + σc ^ 2

/-- The covariance `a′Mb` of two linear combinations `a·(u₁, u₂, ε)`, `b·(u₁, u₂, ε)` of the
prior errors `u = (µ − µ̂, z − ẑ)` (covariance `Σ`) and the shock `ε ∼ (0, 1)` uncorrelated with
them. -/
def ex1413_cov (S11 S12 S22 : ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * b 0 * S11 + (a 0 * b 1 + a 1 * b 0) * S12 + a 1 * b 1 * S22 + a 2 * b 2

/-- LS, Exercise 14.13: the Kalman gains `K₁ = (Σ₁₁ + Σ₁₂)/Ω` (for `µ`) and
`K₂ = (ρ(Σ₁₂ + Σ₂₂) + σ_zσ_c)/Ω` (for `z'`). -/
noncomputable def ex1413_K (S11 S12 S22 ρ σc σz : ℝ) : Fin 2 → ℝ :=
  ![(S11 + S12) / ex1413_Omega S11 S12 S22 σc,
    (ρ * (S12 + S22) + σz * σc) / ex1413_Omega S11 S12 S22 σc]

/-- The coefficients on `(u₁, u₂, ε)` of the innovation `e = u₁ + u₂ + σ_cε` and of the updated
errors `µ − µ̂ − K₁e` and `z' − ρẑ − K₂e = ρu₂ + σ_zε − K₂e`. -/
noncomputable def ex1413_err (S11 S12 S22 ρ σc σz : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1, σc],
    ![1 - ex1413_K S11 S12 S22 ρ σc σz 0, -ex1413_K S11 S12 S22 ρ σc σz 0,
      -(ex1413_K S11 S12 S22 ρ σc σz 0 * σc)],
    ![-ex1413_K S11 S12 S22 ρ σc σz 1, ρ - ex1413_K S11 S12 S22 ρ σc σz 1,
      σz - ex1413_K S11 S12 S22 ρ σc σz 1 * σc]]

/-- LS, Exercise 14.13(a): the innovation has variance `Ω`, and the gains make both updated
errors uncorrelated with the innovation (for jointly Gaussian variables, the updated estimates are
then the conditional means). -/
theorem exercise_14_13_orth {S11 S12 S22 σc : ℝ} (hΩ : ex1413_Omega S11 S12 S22 σc ≠ 0)
    (ρ σz : ℝ) :
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 0) (ex1413_err S11 S12 S22 ρ σc σz 0) =
      ex1413_Omega S11 S12 S22 σc ∧
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 1) (ex1413_err S11 S12 S22 ρ σc σz 0) =
      0 ∧
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 2) (ex1413_err S11 S12 S22 ρ σc σz 0) =
      0 := by
  simp only [ex1413_cov, ex1413_err, ex1413_K]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', mul_one, one_mul, Matrix.cons_val, neg_mul]
  refine ⟨by unfold ex1413_Omega; ring, ?_, ?_⟩
  · field_simp
    unfold ex1413_Omega
    ring
  · field_simp
    unfold ex1413_Omega
    ring

/-- LS, Exercise 14.13(a): the covariances of the updated errors are the Riccati form
`AΣA′ + CC′ − KΩK′`, `A = diag(1, ρ)`, `C = (0, σ_z)′`. -/
theorem exercise_14_13_riccati {S11 S12 S22 σc : ℝ} (hΩ : ex1413_Omega S11 S12 S22 σc ≠ 0)
    (ρ σz : ℝ) :
    let K := ex1413_K S11 S12 S22 ρ σc σz
    let Om := ex1413_Omega S11 S12 S22 σc
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 1)
        (ex1413_err S11 S12 S22 ρ σc σz 1) = S11 - K 0 * Om * K 0 ∧
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 1)
        (ex1413_err S11 S12 S22 ρ σc σz 2) = ρ * S12 - K 0 * Om * K 1 ∧
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 2)
        (ex1413_err S11 S12 S22 ρ σc σz 2) = ρ ^ 2 * S22 + σz ^ 2 - K 1 * Om * K 1 := by
  intro K Om
  simp only [K, Om, ex1413_cov, ex1413_err, ex1413_K]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', mul_neg, neg_mul, neg_neg, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩ <;>
  · field_simp
    unfold ex1413_Omega
    ring

/-- LS, Exercise 14.13(a), p. 621: with `m' = β exp(−(c' − c))` and the predictive law
`c' − c ∼ N(µ̂_t + ẑ_t, Ω_t)`, `E_tm' = β exp(−(µ̂_t + ẑ_t) + Ω_t/2)`. -/
theorem exercise_14_13_a (β mh zh : ℝ) {S11 S12 S22 σc : ℝ}
    (hΩ : 0 ≤ ex1413_Omega S11 S12 S22 σc) :
    ∫ y, β * Real.exp (-y) ∂(gaussianReal (mh + zh) (ex1413_Omega S11 S12 S22 σc).toNNReal) =
      β * Real.exp (-(mh + zh) + ex1413_Omega S11 S12 S22 σc / 2) := by
  rw [(exercise_14_12_a β 0 0 (mh + zh) _).2, Real.coe_toNNReal _ hΩ]

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 14.15–14.18: reverse engineering; incomplete markets with personal SDFs

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.15–14.18,
pp. 621–624.

* Exercise 14.15: with `c' − c = µ + σ_cε'`, `log m' = −δ − (c' − c) + wε' − w²/2`,
  `w = σ_c(1 − γ)`, and `log R_j' = η_j + α_jε' + σ_ju_j' − (α_j² + σ_j²)/2`, `u_j' ⊥ ε'`:
  (a) `E(m'R_j') = 1` iff `η_j = δ + µ − σ_c²(2γ − 1)/2 + γσ_cα_j` (`exercise_14_15_a`);
  (b) `η₁` (`α₁ = 0`) is the log risk-free rate (`exercise_14_15_b`); (c)
  `η_j − η₁ = (γσ_c)α_j`: the risk price of `ε` is `γσ_c`, the `u_j` risk is unpriced
  (`exercise_14_15_c`); (d) `m'` is Tallarini's discount factor (14.7.17) with `β = e^{−δ}` and
  `θ` from (14.7.5) (`exercise_14_15_d`); (e) at `γ = 1`, `w = 0` and `m' = β(C/C')`, time-separable
  log utility (`exercise_14_15_e`).
* Exercises 14.16–14.18: `log Y^i' = log Y^i + g + sε^i'`, CRRA `γ`, `β = e^{−ρ}`. The personal
  discount factor at no trade is `m^i' = β exp(−γ(g + sε^i'))` (`exercise_14_16_a`); it differs
  across consumers exactly when their shocks differ (`exercise_14_16_a_differ`); both price the
  bond at `R = exp(r)`, `r = ρ + γg − s²γ²/2` (`ex1416_Em`, `exercise_14_16_b`), and the
  no-trade allocation clears the bond market. Many discount factors, one price of the payoff `1`
  (`exercise_14_16_c`). With `g = µ + x_t`, `r_t = ρ + γ(µ + x_t) − ½σ²γ²` rises with expected
  growth (`exercise_14_17_a`, `exercise_14_17_b`); with `s = σ_t`, `r_t = ρ + γµ − ½σ_t²γ²` is low
  in volatile periods (`exercise_14_18_a`, `exercise_14_18_b`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.15(a), p. 622: with independent `ε' = ξ₀`, `u_j' = ξ₁`, the Euler equation
(2) `E(m'R_j') = 1` holds iff `η_j = δ + µ − σ_c²(2γ − 1)/2 + γσ_cα_j`. -/
theorem exercise_14_15_a {ξ : Fin 2 → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (δ μ σc γ η α σj : ℝ) :
    ∫ ω, Real.exp (-δ - (μ + σc * ξ 0 ω) + σc * (1 - γ) * ξ 0 ω - (σc * (1 - γ)) ^ 2 / 2) *
        Real.exp (η + α * ξ 0 ω + σj * ξ 1 ω - (α ^ 2 + σj ^ 2) / 2) ∂P = 1 ↔
      η = δ + μ - σc ^ 2 * (2 * γ - 1) / 2 + γ * σc * α := by
  have h := lognormal_integral_exp_shocks hind hlaw
    (-δ - μ - (σc * (1 - γ)) ^ 2 / 2 + η - (α ^ 2 + σj ^ 2) / 2) ![-γ * σc + α, σj]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e : ∀ ω, Real.exp (-δ - (μ + σc * ξ 0 ω) + σc * (1 - γ) * ξ 0 ω - (σc * (1 - γ)) ^ 2 / 2) *
      Real.exp (η + α * ξ 0 ω + σj * ξ 1 ω - (α ^ 2 + σj ^ 2) / 2) =
      Real.exp ((-δ - μ - (σc * (1 - γ)) ^ 2 / 2 + η - (α ^ 2 + σj ^ 2) / 2) +
        ((-γ * σc + α) * ξ 0 ω + σj * ξ 1 ω)) := by
    intro ω; rw [← Real.exp_add]; congr 1; ring
  simp only [e]
  rw [h, Real.exp_eq_one_iff]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 14.15(b), p. 622: `η₁` (`α₁ = 0`) is the log risk-free rate:
`E m' = exp(−η₁)` with `η₁ = δ + µ − σ_c²(2γ − 1)/2`. -/
theorem exercise_14_15_b {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (δ μ σc γ : ℝ) :
    ∫ ω, Real.exp (-δ - (μ + σc * ε ω) + σc * (1 - γ) * ε ω - (σc * (1 - γ)) ^ 2 / 2) ∂P =
      Real.exp (-(δ + μ - σc ^ 2 * (2 * γ - 1) / 2)) := by
  have e : ∀ ω, -δ - (μ + σc * ε ω) + σc * (1 - γ) * ε ω - (σc * (1 - γ)) ^ 2 / 2 =
      (-δ - μ - (σc * (1 - γ)) ^ 2 / 2) + (-γ * σc) * ε ω := fun ω => by ring
  simp only [e]
  rw [lognormal_integral_exp_affine hε]
  congr 1
  ring

/-- LS, Exercise 14.15(c), p. 622: `η_j = η₁ + (γσ_c)α_j`: the excess expected log return is the
exposure `α_j` times the risk price `γσ_c`; the exposure `σ_j` to `u_j` earns nothing. -/
theorem exercise_14_15_c (δ μ σc γ α : ℝ) :
    (δ + μ - σc ^ 2 * (2 * γ - 1) / 2 + γ * σc * α) -
        (δ + μ - σc ^ 2 * (2 * γ - 1) / 2 + γ * σc * 0) = (γ * σc) * α := by
  ring

/-- LS, Exercise 14.15(d), p. 622: the discount factor (1) is Tallarini's
`m' = β exp(−(c' − c)) exp(wε' − w²/2)` with `β = e^{−δ}` and
`w = σ_c(1 − γ) = −σ_c/(θ(1 − β))`, `θ = −1/((1 − β)(1 − γ))` (14.7.5): the preferences of a
representative consumer with the risk-sensitive recursion (14.7.6). -/
theorem exercise_14_15_d {δ γ : ℝ} (hδ : δ ≠ 0) (hγ : γ ≠ 1) (μ σc e : ℝ) :
    Real.exp (-δ - (μ + σc * e) + σc * (1 - γ) * e - (σc * (1 - γ)) ^ 2 / 2) =
      Real.exp (-δ) * Real.exp (-(μ + σc * e)) *
        lognormal_lr (-σc / (tallarini_theta (Real.exp (-δ)) γ * (1 - Real.exp (-δ)))) e := by
  have hβ : Real.exp (-δ) ≠ 1 := by
    intro h
    rw [Real.exp_eq_one_iff, neg_eq_zero] at h
    exact hδ h
  rw [eq_14_7_16 hβ hγ, lognormal_lr, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- LS, Exercise 14.15(e), p. 622: at `γ = 1`, `w = 0`, the likelihood ratio is one and
`m' = e^{−δ}C/C'`: time-separable log utility. -/
theorem exercise_14_15_e (δ μ σc e : ℝ) :
    Real.exp (-δ - (μ + σc * e) + σc * (1 - 1) * e - (σc * (1 - 1)) ^ 2 / 2) =
      Real.exp (-δ) * Real.exp (-(μ + σc * e)) ∧ lognormal_lr 0 e = 1 := by
  refine ⟨?_, by simp [lognormal_lr]⟩
  rw [← Real.exp_add]
  congr 1
  ring

/-- LS, Exercise 14.16(a), p. 623: at the no-trade allocation `C^i = Y^i` the personal discount
factor of consumer `i` is `β(Y^i'/Y^i)^{−γ} = β exp(−γ(g + sε^i'))`. -/
theorem exercise_14_16_a (β γ g s y e : ℝ) :
    β * (Real.exp (y + g + s * e) / Real.exp y) ^ (-γ) = β * Real.exp (-γ * (g + s * e)) := by
  rw [← Real.exp_sub, ← Real.exp_mul]
  congr 2
  ring

/-- LS, Exercise 14.16(a): the personal discount factors of the two consumers agree in a state iff
their endowment shocks agree there (`β > 0`, `γs ≠ 0`). -/
theorem exercise_14_16_a_differ {β γ s : ℝ} (hβ : 0 < β) (hγs : γ * s ≠ 0) (g e₁ e₂ : ℝ) :
    β * Real.exp (-γ * (g + s * e₁)) = β * Real.exp (-γ * (g + s * e₂)) ↔ e₁ = e₂ := by
  constructor
  · intro h
    have h' := Real.exp_injective (mul_left_cancel₀ hβ.ne' h)
    have : γ * s * (e₁ - e₂) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hγs
    · linarith
  · rintro rfl; rfl

/-- LS, Exercises 14.16–14.18: for `ε' ∼ N(0, 1)`, `E[e^{−ρ}exp(−γ(g + sε'))] = exp(−r)` with
`r = ρ + γg − s²γ²/2`. -/
theorem ex1416_Em {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (ρ γ g s : ℝ) :
    ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (g + s * ε ω)) ∂P =
      Real.exp (-(ρ + γ * g - s ^ 2 * γ ^ 2 / 2)) := by
  have e : ∀ ω, Real.exp (-ρ) * Real.exp (-γ * (g + s * ε ω)) =
      Real.exp ((-ρ - γ * g) + (-γ * s) * ε ω) := fun ω => by
    rw [← Real.exp_add]; congr 1; ring
  simp only [e]
  rw [lognormal_integral_exp_affine hε]
  congr 1
  ring

/-- LS, Exercise 14.16(b), p. 623: with `β = e^{−ρ}` and `r = ρ + γµ − ½σ²γ²`, each consumer's
Euler equation for the bond, `R_tE_t m^i' = 1`, holds at `C^i = Y^i`, `b^i = 0` (at which the
budget constraints hold with equality and the bond market clears). -/
theorem exercise_14_16_b {ε₁ ε₂ : Ω → ℝ} (h₁ : HasLaw ε₁ (gaussianReal 0 1) P)
    (h₂ : HasLaw ε₂ (gaussianReal 0 1) P) (ρ γ μ σ : ℝ) :
    Real.exp (ρ + γ * μ - σ ^ 2 * γ ^ 2 / 2) *
        ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (μ + σ * ε₁ ω)) ∂P = 1 ∧
      Real.exp (ρ + γ * μ - σ ^ 2 * γ ^ 2 / 2) *
        ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (μ + σ * ε₂ ω)) ∂P = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [ex1416_Em (by assumption), ← Real.exp_add]
    simp

/-- LS, Exercise 14.16(c), p. 623: the economy has many stochastic discount factors (one per
consumer, different whenever the shocks differ) but they all assign the same price
`exp(−r)` to the one traded payoff, the bond. -/
theorem exercise_14_16_c {ε₁ ε₂ : Ω → ℝ} (h₁ : HasLaw ε₁ (gaussianReal 0 1) P)
    (h₂ : HasLaw ε₂ (gaussianReal 0 1) P) (ρ γ μ σ : ℝ) :
    ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (μ + σ * ε₁ ω)) ∂P =
      ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (μ + σ * ε₂ ω)) ∂P := by
  rw [ex1416_Em h₁, ex1416_Em h₂]

/-- LS, Exercise 14.17(a), p. 623: with `log Y^i' = log Y^i + µ + x_t + σε^i'`, the no-trade
allocation is supported by `r_t = ρ + γ(µ + x_t) − ½σ²γ²`: `exp(r_t)E_tm^i' = 1`. -/
theorem exercise_14_17_a {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (ρ γ μ σ x : ℝ) :
    Real.exp (ρ + γ * (μ + x) - σ ^ 2 * γ ^ 2 / 2) *
      ∫ ω, Real.exp (-ρ) * Real.exp (-γ * ((μ + x) + σ * ε ω)) ∂P = 1 := by
  rw [ex1416_Em hε, ← Real.exp_add]
  simp

/-- LS, Exercise 14.17(b), p. 624: the risk-free rate moves with the predictable component of
endowment growth: `r_t` is strictly increasing in `x_t` (`γ > 0`): the intertemporal-substitution
motive. -/
theorem exercise_14_17_b {γ : ℝ} (hγ : 0 < γ) (ρ μ σ : ℝ) :
    StrictMono fun x => ρ + γ * (μ + x) - σ ^ 2 * γ ^ 2 / 2 := by
  intro x y hxy
  simp only
  nlinarith

/-- LS, Exercise 14.18(a), p. 624: with `log Y^i' = log Y^i + µ + σ_tε^i'`, the no-trade allocation
is supported by `r_t = ρ + γµ − ½σ_t²γ²` (the law of `log σ_t²` does not enter the one-period
rate). -/
theorem exercise_14_18_a {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (ρ γ μ σt : ℝ) :
    Real.exp (ρ + γ * μ - σt ^ 2 * γ ^ 2 / 2) *
      ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (μ + σt * ε ω)) ∂P = 1 := by
  rw [ex1416_Em hε, ← Real.exp_add]
  simp

/-- LS, Exercise 14.18(b), p. 624: risk-free rates are low when volatility is high: `r_t` is
strictly decreasing in `σ_t²` (`γ ≠ 0`), the precautionary-saving motive. -/
theorem exercise_14_18_b {γ : ℝ} (hγ : γ ≠ 0) (ρ μ : ℝ) :
    StrictAnti fun v => ρ + γ * μ - v * γ ^ 2 / 2 := by
  intro x y hxy
  have : 0 < γ ^ 2 := by positivity
  simp only
  nlinarith

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 14.19: relative entropy of a Gaussian likelihood ratio

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercise 14.19,
pp. 624–625. The shock `ε' ∼ N(0, I)` is a finite family of independent `N(0, 1)` variables.

* (a) `x' = µ + φx + Cε'` has the moment generating function of `N(µ + φx, CC′)`
  (`exercise_14_19_a`, from `rn_physical_mgf`); a real variable whose moment generating function
  is that of `N(m, v)` has law `N(m, v)` (`ex1419_hasLaw_of_mgf`, by Mathlib's uniqueness of the
  complex moment generating function).
* (b) `l(ε'; λ) = exp(−λ·λ/2 − λ·ε')`, `λ = λ₀ + λ₁′x`, is positive, lognormal and has mean one
  (`exercise_14_19_b`); (c) it is therefore the density of a probability measure, the twisted
  law, with respect to the physical one (`exercise_14_19_c`).
* (d) under the twisted law `x' ∼ N(µ + φx − Cλ, CC′)` (`exercise_14_19_d`, from
  `rn_twist_mgf`); (e) under it `ε' ∼ N(−λ, I)` (`exercise_14_19_e_twist`), and the relative
  entropy is `E[l log l] = λ·λ/2` (`exercise_14_19_e`), from `E[Y e^{−Y}] = −v e^{v/2}` for
  `Y = λ·ε'`, `v = λ·λ`, the derivative of the moment generating function
  (`ex1419_integral_mul_exp`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- A real random variable whose moment generating function is `t ↦ exp(mt + vt²/2)` for all
`t` has law `N(m, v)`. -/
theorem ex1419_hasLaw_of_mgf [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    {m : ℝ} {v : NNReal} (h : ∀ t, ∫ ω, Real.exp (t * Y ω) ∂P = Real.exp (m * t + v * t ^ 2 / 2)) :
    HasLaw Y (gaussianReal m v) P := by
  have hmgf : mgf Y P = mgf id (gaussianReal m v) := by
    rw [mgf_id_gaussianReal]
    funext t
    simp only [mgf]
    exact h t
  have hset : integrableExpSet Y P = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    exact Integrable.of_integral_ne_zero (by rw [h t]; exact (Real.exp_pos _).ne')
  have hc := eqOn_complexMGF_of_mgf hmgf
  rw [hset, interior_univ] at hc
  have hc' : complexMGF Y P = complexMGF id (gaussianReal m v) := funext fun z => hc trivial
  have := Measure.ext_of_complexMGF_eq hY aemeasurable_id hc'
  exact ⟨hY, by rw [this, Measure.map_id]⟩

/-- LS, Exercise 14.19(a), p. 624: `x' = µ + φx + Cε'`, `ε' ∼ N(0, I)`, has the conditional
moment generating function of `N(µ + φx, CC′)`: `E exp(b·x') = exp(b·(µ + φx) + ½b·CC′b)`. -/
theorem exercise_14_19_a {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ : ι → ℝ) (φ C : Matrix ι ι ℝ)
    (x b : ι → ℝ) :
    ∫ ω, Real.exp (b ⬝ᵥ affine_next μ φ C x fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ + φ *ᵥ x) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) :=
  rn_physical_mgf hind hlaw μ φ C x b

/-- LS, Exercise 14.19(b), p. 624: `l(ε'; λ_t) = exp(−λ_t·λ_t/2 − λ_t·ε')`,
`λ_t = λ₀ + λ₁′x_t`, is positive, its log is affine in `ε'` (so it is lognormal), and
`E_t l = 1`. -/
theorem exercise_14_19_b {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam₀ x : ι → ℝ) (lam₁ : Matrix ι ι ℝ) :
    ∫ ω, rn_lr (lam₀ + lam₁ᵀ *ᵥ x) (fun k => ε k ω) ∂P = 1 ∧
      ∀ e, 0 < rn_lr (lam₀ + lam₁ᵀ *ᵥ x) e ∧ Real.log (rn_lr (lam₀ + lam₁ᵀ *ᵥ x) e) =
        -((lam₀ + lam₁ᵀ *ᵥ x) ⬝ᵥ (lam₀ + lam₁ᵀ *ᵥ x)) / 2 - (lam₀ + lam₁ᵀ *ᵥ x) ⬝ᵥ e :=
  ⟨eq_14_12_1 hind hlaw _, fun _ => ⟨Real.exp_pos _, by rw [rn_lr, Real.log_exp]⟩⟩

/-- LS, Exercise 14.19(c), p. 624: `l` is a likelihood ratio: the measure with density `l` with
respect to the physical conditional law (the denominator) is a probability measure, the twisted
law (the numerator). -/
theorem exercise_14_19_c {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam : ι → ℝ) :
    P.withDensity (fun ω => ENNReal.ofReal (rn_lr lam fun k => ε k ω)) Set.univ = 1 := by
  have h1 := eq_14_12_1 hind hlaw lam
  have hint : Integrable (fun ω => rn_lr lam fun k => ε k ω) P :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), h1, ENNReal.ofReal_one]

/-- LS, Exercise 14.19(d), p. 625: multiplying the physical density by `l` gives
`x' ∼ N(µ + φx − Cλ, CC′)` (in moment-generating-function form). -/
theorem exercise_14_19_d {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ : ι → ℝ) (φ C : Matrix ι ι ℝ)
    (x lam b : ι → ℝ) :
    ∫ ω, rn_lr lam (fun k => ε k ω) * Real.exp (b ⬝ᵥ affine_next μ φ C x fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ + φ *ᵥ x - C *ᵥ lam) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) :=
  rn_twist_mgf hind hlaw μ φ C x lam b

/-- LS, Exercise 14.19(e), p. 625: under the twisted law `lφ`, `ε' ∼ N(−λ, I)`:
`E[l exp(b·ε')] = exp(−b·λ + b·b/2)`. -/
theorem exercise_14_19_e_twist {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam b : ι → ℝ) :
    ∫ ω, rn_lr lam (fun k => ε k ω) * Real.exp (b ⬝ᵥ fun k => ε k ω) ∂P =
      Real.exp (-(b ⬝ᵥ lam) + b ⬝ᵥ b / 2) := by
  have e : ∀ ω, rn_lr lam (fun k => ε k ω) * Real.exp (b ⬝ᵥ fun k => ε k ω) =
      Real.exp (-(lam ⬝ᵥ lam) / 2 + (b - lam) ⬝ᵥ fun k => ε k ω) := by
    intro ω
    rw [rn_lr, ← Real.exp_add, sub_dotProduct]
    ring_nf
  simp only [e]
  rw [affine_integral_exp hind hlaw]
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm lam b]
  ring

/-- For `Y = λ·ε'`, `E exp(tY) = exp(t²λ·λ/2)` for every `t`. -/
theorem ex1419_mgf {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam : ι → ℝ) (t : ℝ) :
    ∫ ω, Real.exp (t * (lam ⬝ᵥ fun k => ε k ω)) ∂P = Real.exp (t ^ 2 * (lam ⬝ᵥ lam) / 2) := by
  have h := affine_integral_exp hind hlaw 0 (t • lam)
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, zero_add] at h
  rw [h]
  congr 1
  ring

/-- For `Y = λ·ε'` and `v = λ·λ`: `E[Y e^{−Y}] = −v e^{v/2}` (the derivative at `−1` of the
moment generating function `t ↦ exp(t²v/2)`), and `Y e^{−Y}` is integrable. -/
theorem ex1419_integral_mul_exp {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam : ι → ℝ) :
    Integrable (fun ω => (lam ⬝ᵥ fun k => ε k ω) * Real.exp (-1 * (lam ⬝ᵥ fun k => ε k ω))) P ∧
      ∫ ω, (lam ⬝ᵥ fun k => ε k ω) * Real.exp (-1 * (lam ⬝ᵥ fun k => ε k ω)) ∂P =
        -(lam ⬝ᵥ lam) * Real.exp ((lam ⬝ᵥ lam) / 2) := by
  set Y : Ω → ℝ := fun ω => lam ⬝ᵥ fun k => ε k ω
  have hm := ex1419_mgf hind hlaw lam
  have hset : integrableExpSet Y P = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    exact Integrable.of_integral_ne_zero (by rw [hm t]; exact (Real.exp_pos _).ne')
  have hint : (-1 : ℝ) ∈ interior (integrableExpSet Y P) := by
    rw [hset, interior_univ]; trivial
  refine ⟨?_, ?_⟩
  · have := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hint 1
    simpa using this
  · have hd := hasDerivAt_mgf hint
    have hmgf : mgf Y P = fun t => Real.exp (t ^ 2 * (lam ⬝ᵥ lam) / 2) := by
      funext t; simp only [mgf]; exact hm t
    rw [hmgf] at hd
    have hd' : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 * (lam ⬝ᵥ lam) / 2))
        (Real.exp ((-1) ^ 2 * (lam ⬝ᵥ lam) / 2) * (2 * (-1) ^ 1 * (lam ⬝ᵥ lam) / 2)) (-1) := by
      have := (((hasDerivAt_pow 2 (-1 : ℝ)).mul_const (lam ⬝ᵥ lam)).div_const 2).exp
      simpa using this
    have := hd.unique hd'
    rw [this]
    ring_nf

/-- LS, Exercise 14.19(e), p. 625: the entropy of the twisted density relative to the physical
one is `E[l log l] = λ·λ/2`. -/
theorem exercise_14_19_e {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam : ι → ℝ) :
    ∫ ω, rn_lr lam (fun k => ε k ω) * Real.log (rn_lr lam fun k => ε k ω) ∂P =
      (lam ⬝ᵥ lam) / 2 := by
  set v := lam ⬝ᵥ lam
  obtain ⟨hI, hE⟩ := ex1419_integral_mul_exp hind hlaw lam
  have hm := ex1419_mgf hind hlaw lam (-1)
  have hI0 : Integrable (fun ω => Real.exp (-1 * (lam ⬝ᵥ fun k => ε k ω))) P :=
    Integrable.of_integral_ne_zero (by rw [hm]; exact (Real.exp_pos _).ne')
  have e : (fun ω => rn_lr lam (fun k => ε k ω) * Real.log (rn_lr lam fun k => ε k ω)) =
      fun ω => (Real.exp (-v / 2) * (-v / 2)) * Real.exp (-1 * (lam ⬝ᵥ fun k => ε k ω)) +
        (-Real.exp (-v / 2)) *
          ((lam ⬝ᵥ fun k => ε k ω) * Real.exp (-1 * (lam ⬝ᵥ fun k => ε k ω))) := by
    funext ω
    rw [rn_lr, Real.log_exp, show -(lam ⬝ᵥ lam) / 2 - (lam ⬝ᵥ fun k => ε k ω) =
      -v / 2 + -1 * (lam ⬝ᵥ fun k => ε k ω) by simp only [v]; ring, Real.exp_add]
    ring
  rw [e, integral_add (hI0.const_mul _) (hI.const_mul _), integral_const_mul, integral_const_mul,
    hm, hE]
  have h1 : Real.exp (-v / 2) * Real.exp ((-1) ^ 2 * v / 2) = 1 := by
    rw [← Real.exp_add]; simp only [v]; ring_nf; exact Real.exp_zero
  have h2 : Real.exp (-v / 2) * Real.exp (v / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination (-v / 2) * h1 + v * h2

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 14.20: the likelihood ratio process

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercise 14.20,
pp. 625–626. Shocks `ε_{s+1} = (ε s k)_{k ∈ ι}`, all independent `N(0, 1)` (indexed by
`ℕ × ι`); `ξ_{t+1} = ξ_t exp(−λ·ε_{t+1} − λ·λ/2)`, `ξ₀ = 1` (`ex1420_xi`); `v = λ·λ`.

* (a) `ξ_t = exp(−λ·(ε_1 + ⋯ + ε_t) − tv/2)` (`exercise_14_20_a`); `log ξ_t ∼ N(−tv/2, tv)`
  (`ex1420_mgf`, `exercise_14_20_a_law`); `Eξ_t = 1` (`exercise_14_20_a_mean`).
* (b) the martingale property: if `ξ_t = Ξ(X)` for information `X` independent of `ε_{t+1}`, then
  `E[ξ_{t+1}g(X)] = E[ξ_tg(X)]` for every measurable `g` (`exercise_14_20_b`).
* (c) `ξ_t` is lognormal with mean `1`, variance `e^{tv} − 1`, standard deviation
  `(e^{tv} − 1)^{1/2}` (`exercise_14_20_c_variance`), median `e^{−tv/2}`
  (`exercise_14_20_c_median`, from `ex1420_gaussian_median`), mode `e^{−3tv/2}` (the mode
  `e^{m−s}` of the lognormal density, `ex1420_lognormal_mode`) and skewness
  `(e^{tv} + 2)(e^{tv} − 1)^{1/2}` (`exercise_14_20_c_skewness`).
* (d) for `λ ≠ 0`, `ξ_t → 0` in probability (hence in distribution), although `Eξ_t = 1` for all
  `t`: `P(ξ_t ≥ δ) ≤ e^{−tv/8}/√δ` by Markov's inequality applied to `√ξ_t`
  (`exercise_14_20_d`). The CDF program is numerical and not formalised.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- LS, Exercise 14.20: the likelihood ratio process `ξ₀ = 1`,
`ξ_{t+1} = ξ_t exp(−λ·x_t − λ·λ/2)`. -/
noncomputable def ex1420_xi (lam : ι → ℝ) (x : ℕ → ι → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => ex1420_xi lam x t * rn_lr lam (x t)

/-- LS, Exercise 14.20(a), p. 625: `ξ_t = exp(−λ·(x₀ + ⋯ + x_{t−1}) − tλ·λ/2)`. -/
theorem exercise_14_20_a (lam : ι → ℝ) (x : ℕ → ι → ℝ) (t : ℕ) :
    ex1420_xi lam x t =
      Real.exp (-∑ s ∈ Finset.range t, lam ⬝ᵥ x s - t * (lam ⬝ᵥ lam) / 2) := by
  induction t with
  | zero => simp [ex1420_xi]
  | succ n ih =>
    rw [ex1420_xi, ih, rn_lr, ← Real.exp_add, Finset.sum_range_succ]
    push_cast
    congr 1
    ring

/-- LS, Exercise 14.20(a): the moment generating function of
`log ξ_t = −λ·(ε_1 + ⋯ + ε_t) − tv/2` is that of `N(−tv/2, tv)`. -/
theorem ex1420_mgf {ε : ℕ → ι → Ω → ℝ} (hind : iIndepFun (fun p : ℕ × ι => ε p.1 p.2) P)
    (hlaw : ∀ s k, HasLaw (ε s k) (gaussianReal 0 1) P) (lam : ι → ℝ) (t : ℕ) (u : ℝ) :
    ∫ ω, Real.exp (u * (-∑ s ∈ Finset.range t, lam ⬝ᵥ (fun k => ε s k ω) -
        t * (lam ⬝ᵥ lam) / 2)) ∂P =
      Real.exp ((-(t * (lam ⬝ᵥ lam) / 2)) * u + (t * (lam ⬝ᵥ lam)) * u ^ 2 / 2) := by
  have hinj : Function.Injective (fun p : Fin t × ι => ((p.1 : ℕ), p.2)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2
  have hind' : iIndepFun (fun p : Fin t × ι => ε p.1 p.2) P := hind.precomp hinj
  have h := lognormal_integral_exp_shocks hind' (fun p => hlaw p.1 p.2)
    (-(t * (lam ⬝ᵥ lam) / 2) * u) (fun p : Fin t × ι => -u * lam p.2)
  have e : ∀ ω, u * (-∑ s ∈ Finset.range t, lam ⬝ᵥ (fun k => ε s k ω) - t * (lam ⬝ᵥ lam) / 2) =
      -(t * (lam ⬝ᵥ lam) / 2) * u + ∑ p : Fin t × ι, -u * lam p.2 * ε p.1 p.2 ω := by
    intro ω
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun s => lam ⬝ᵥ fun k => ε s k ω)]
    simp only [dotProduct, Finset.mul_sum]
    have : ∑ x : Fin t, ∑ y, -u * lam y * ε (↑x) y ω =
        -(u * ∑ x : Fin t, ∑ y, lam y * ε x y ω) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    ring
  simp only [e]
  rw [h]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [mul_pow, neg_pow_two, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, dotProduct, ← sq]
  ring

/-- `log ξ_t` is a measurable function of the shocks. -/
theorem ex1420_aemeasurable {ε : ℕ → ι → Ω → ℝ}
    (hlaw : ∀ s k, HasLaw (ε s k) (gaussianReal 0 1) P) (lam : ι → ℝ) (t : ℕ) :
    AEMeasurable (fun ω => -∑ s ∈ Finset.range t, lam ⬝ᵥ (fun k => ε s k ω) -
      t * (lam ⬝ᵥ lam) / 2) P := by
  refine (AEMeasurable.neg ?_).sub_const _
  exact Finset.aemeasurable_fun_sum _ fun s _ =>
    Finset.aemeasurable_fun_sum _ fun k _ => (hlaw s k).aemeasurable.const_mul _

/-- LS, Exercise 14.20(a), p. 625: `log ξ_t ∼ N(−tλ·λ/2, tλ·λ)`. -/
theorem exercise_14_20_a_law [IsProbabilityMeasure P] {ε : ℕ → ι → Ω → ℝ}
    (hind : iIndepFun (fun p : ℕ × ι => ε p.1 p.2) P)
    (hlaw : ∀ s k, HasLaw (ε s k) (gaussianReal 0 1) P) (lam : ι → ℝ) (t : ℕ) :
    HasLaw (fun ω => Real.log (ex1420_xi lam (fun s k => ε s k ω) t))
      (gaussianReal (-(t * (lam ⬝ᵥ lam) / 2)) (t * (lam ⬝ᵥ lam)).toNNReal) P := by
  have hv : 0 ≤ (t : ℝ) * (lam ⬝ᵥ lam) :=
    mul_nonneg (Nat.cast_nonneg t) (by simp only [dotProduct, ← sq]; positivity)
  simp only [exercise_14_20_a, Real.log_exp]
  refine ex1419_hasLaw_of_mgf (ex1420_aemeasurable hlaw lam t) fun u => ?_
  rw [ex1420_mgf hind hlaw, Real.coe_toNNReal _ hv]

/-- LS, Exercise 14.20(a), p. 625: `Eξ_t = 1` for all `t`. -/
theorem exercise_14_20_a_mean {ε : ℕ → ι → Ω → ℝ}
    (hind : iIndepFun (fun p : ℕ × ι => ε p.1 p.2) P)
    (hlaw : ∀ s k, HasLaw (ε s k) (gaussianReal 0 1) P) (lam : ι → ℝ) (t : ℕ) :
    ∫ ω, ex1420_xi lam (fun s k => ε s k ω) t ∂P = 1 := by
  have h := ex1420_mgf hind hlaw lam t 1
  simp only [one_mul, one_pow, mul_one] at h
  simp only [exercise_14_20_a]
  rw [h, show -(t * (lam ⬝ᵥ lam) / 2) + t * (lam ⬝ᵥ lam) / 2 = 0 by ring, Real.exp_zero]

/-- LS, Exercise 14.20(b), p. 625: the martingale property. If `ξ_t = Ξ(X)` is a measurable
function of information `X` (e.g. the past shocks) independent of the new shock vector `ε_{t+1}`,
then `E[ξ_{t+1}g(X)] = E[ξ_tg(X)]` for every measurable `g`, i.e. `E[ξ_{t+1} | X] = ξ_t`. -/
theorem exercise_14_20_b {E : Type*} [MeasurableSpace E] {X : Ω → E} {e : ι → Ω → ℝ}
    (hX : Measurable X) (hindep : IndepFun X (fun ω k => e k ω) P) (hind : iIndepFun e P)
    (hlaw : ∀ k, HasLaw (e k) (gaussianReal 0 1) P) (lam : ι → ℝ) {Ξ g : E → ℝ}
    (hΞ : Measurable Ξ) (hg : Measurable g) :
    ∫ ω, (Ξ (X ω) * rn_lr lam (fun k => e k ω)) * g (X ω) ∂P = ∫ ω, Ξ (X ω) * g (X ω) ∂P := by
  have hrn : Measurable (fun y : ι → ℝ => rn_lr lam y) := by
    unfold rn_lr dotProduct
    fun_prop
  have hvec : AEMeasurable (fun ω k => e k ω) P :=
    AEMeasurable.of_eval fun k => (hlaw k).aemeasurable
  have hI : IndepFun (fun ω => Ξ (X ω) * g (X ω)) (fun ω => rn_lr lam fun k => e k ω) P :=
    hindep.comp (φ := fun x => Ξ x * g x) (ψ := fun y => rn_lr lam y) (hΞ.mul hg) hrn
  have e1 : (fun ω => (Ξ (X ω) * rn_lr lam (fun k => e k ω)) * g (X ω)) =
      fun ω => (Ξ (X ω) * g (X ω)) * rn_lr lam (fun k => e k ω) := by
    funext ω; ring
  rw [e1, hI.integral_fun_mul_eq_mul_integral ((hΞ.mul hg).comp hX).aestronglyMeasurable
    (hrn.comp_aemeasurable hvec).aestronglyMeasurable, eq_14_12_1 hind hlaw, mul_one]

/-- LS, Exercise 14.20(c), p. 625: `Var ξ_t = e^{tv} − 1`, `std ξ_t = (e^{tv} − 1)^{1/2}`. -/
theorem exercise_14_20_c_variance [IsProbabilityMeasure P] {ε : ℕ → ι → Ω → ℝ}
    (hind : iIndepFun (fun p : ℕ × ι => ε p.1 p.2) P)
    (hlaw : ∀ s k, HasLaw (ε s k) (gaussianReal 0 1) P) (lam : ι → ℝ) (t : ℕ) :
    Var[fun ω => ex1420_xi lam (fun s k => ε s k ω) t; P] = Real.exp (t * (lam ⬝ᵥ lam)) - 1 ∧
      Real.sqrt Var[fun ω => ex1420_xi lam (fun s k => ε s k ω) t; P] =
        Real.sqrt (Real.exp (t * (lam ⬝ᵥ lam)) - 1) := by
  have hv : 0 ≤ (t : ℝ) * (lam ⬝ᵥ lam) :=
    mul_nonneg (Nat.cast_nonneg t) (by simp only [dotProduct, ← sq]; positivity)
  have hL := exercise_14_20_a_law hind hlaw lam t
  have hpos : ∀ ω, 0 < ex1420_xi lam (fun s k => ε s k ω) t := fun ω => by
    rw [exercise_14_20_a]; exact Real.exp_pos _
  have e : (fun ω => ex1420_xi lam (fun s k => ε s k ω) t) =
      fun ω => Real.exp (Real.log (ex1420_xi lam (fun s k => ε s k ω) t)) := by
    funext ω; rw [Real.exp_log (hpos ω)]
  have hvar : Var[fun ω => ex1420_xi lam (fun s k => ε s k ω) t; P] =
      Real.exp (t * (lam ⬝ᵥ lam)) - 1 := by
    rw [e, lognormal_variance hL, ← e, exercise_14_20_a_mean hind hlaw, Real.coe_toNNReal _ hv]
    ring
  exact ⟨hvar, by rw [hvar]⟩

/-- The median of `N(m, v)`, `v ≠ 0`, is `m`: `N(m, v)((−∞, m]) = 1/2`. -/
theorem ex1420_gaussian_median (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    (gaussianReal m v (Set.Iic m)).toReal = 1 / 2 := by
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  set μ := gaussianReal m v
  have hR : μ.map (fun x => 2 * m - x) = μ := by
    have e : (fun x : ℝ => 2 * m - x) = (fun x => x + 2 * m) ∘ (fun x => -x) := by
      funext x; simp only [Function.comp_apply]; ring
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_neg,
      gaussianReal_map_add_const]
    congr 1
    ring
  have hsym : μ (Set.Ici m) = μ (Set.Iic m) := by
    have hpre : (fun x : ℝ => 2 * m - x) ⁻¹' Set.Iic m = Set.Ici m := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]; constructor <;>
        intro h <;> linarith
    conv_rhs => rw [← hR]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hpre]
  have hu := measure_union_add_inter (μ := μ) (Set.Iic m) (t := Set.Ici m) measurableSet_Ici
  rw [Set.Iic_union_Ici, Set.Iic_inter_Ici, Set.Icc_self, measure_singleton, add_zero,
    measure_univ, hsym] at hu
  have hfin : μ (Set.Iic m) ≠ ⊤ := measure_ne_top _ _
  have := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at this
  linarith

/-- LS, Exercise 14.20(c), p. 625: for `λ ≠ 0` and `t ≥ 1`, the median of `ξ_t` is
`exp(−tλ·λ/2)`: `P(ξ_t ≤ exp(−tλ·λ/2)) = 1/2`. -/
theorem exercise_14_20_c_median [IsProbabilityMeasure P] {ε : ℕ → ι → Ω → ℝ}
    (hind : iIndepFun (fun p : ℕ × ι => ε p.1 p.2) P)
    (hlaw : ∀ s k, HasLaw (ε s k) (gaussianReal 0 1) P) {lam : ι → ℝ} (hlam : lam ≠ 0) {t : ℕ}
    (ht : 0 < t) :
    (P {ω | ex1420_xi lam (fun s k => ε s k ω) t ≤ Real.exp (-(t * (lam ⬝ᵥ lam) / 2))}).toReal =
      1 / 2 := by
  have hpos : 0 < lam ⬝ᵥ lam := by
    simp only [dotProduct, ← sq]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hlam
    have hk' : lam k ≠ 0 := by simpa using hk
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk')))
      (Finset.single_le_sum (f := fun k => lam k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ k))
  have hv : (t * (lam ⬝ᵥ lam)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact mul_pos (by exact_mod_cast ht) hpos
  have hL := exercise_14_20_a_law hind hlaw lam t
  have hset : {ω | ex1420_xi lam (fun s k => ε s k ω) t ≤ Real.exp (-(t * (lam ⬝ᵥ lam) / 2))} =
      (fun ω => Real.log (ex1420_xi lam (fun s k => ε s k ω) t)) ⁻¹'
        Set.Iic (-(t * (lam ⬝ᵥ lam) / 2)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, exercise_14_20_a,
      Real.log_exp, Real.exp_le_exp]
  rw [hset, ← Measure.map_apply_of_aemeasurable hL.aemeasurable measurableSet_Iic, hL.map_eq,
    ex1420_gaussian_median _ hv]

/-- The lognormal density `x ↦ φ(log x; m, s)/x` (`s > 0`) is maximised at its mode `e^{m−s}`;
for `ξ_t`, `m = −tv/2`, `s = tv`, the mode is `e^{−3tv/2}`. -/
theorem ex1420_lognormal_mode {s : NNReal} (hs : 0 < s) (m : ℝ) {x : ℝ} (hx : 0 < x) :
    gaussianPDFReal m s (Real.log x) / x ≤
      gaussianPDFReal m s (Real.log (Real.exp (m - s))) / Real.exp (m - s) := by
  have hs' : (0 : ℝ) < s := hs
  have hform : ∀ z, 0 < z → gaussianPDFReal m s (Real.log z) / z =
      (Real.sqrt (2 * Real.pi * s))⁻¹ *
        Real.exp (-(Real.log z - m) ^ 2 / (2 * s) - Real.log z) := by
    intro z hz
    rw [gaussianPDFReal, Real.exp_sub, Real.exp_log hz]
    ring
  rw [hform x hx, hform _ (Real.exp_pos _), Real.log_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have key : -(m - s - m) ^ 2 / (2 * s) - (m - s) - (-(Real.log x - m) ^ 2 / (2 * s) -
      Real.log x) = (Real.log x - m + s) ^ 2 / (2 * s) := by
    field_simp; ring
  have : 0 ≤ (Real.log x - m + s) ^ 2 / (2 * s) := by positivity
  linarith

/-- LS, Exercise 14.20(c), p. 625: the skewness of `ξ_t` is
`E(ξ_t − 1)³/(Var ξ_t)^{3/2} = (e^{tv} + 2)(e^{tv} − 1)^{1/2}` (`tv > 0`). -/
theorem exercise_14_20_c_skewness [IsProbabilityMeasure P] {ε : ℕ → ι → Ω → ℝ}
    (hind : iIndepFun (fun p : ℕ × ι => ε p.1 p.2) P)
    (hlaw : ∀ s k, HasLaw (ε s k) (gaussianReal 0 1) P) (lam : ι → ℝ) (t : ℕ)
    (hv : 0 < (t : ℝ) * (lam ⬝ᵥ lam)) :
    (∫ ω, (ex1420_xi lam (fun s k => ε s k ω) t - 1) ^ 3 ∂P) /
        Real.sqrt Var[fun ω => ex1420_xi lam (fun s k => ε s k ω) t; P] ^ 3 =
      (Real.exp (t * (lam ⬝ᵥ lam)) + 2) * Real.sqrt (Real.exp (t * (lam ⬝ᵥ lam)) - 1) := by
  set v := (t : ℝ) * (lam ⬝ᵥ lam)
  set Y := fun ω => -∑ s ∈ Finset.range t, lam ⬝ᵥ (fun k => ε s k ω) - t * (lam ⬝ᵥ lam) / 2
  have hmom : ∀ n : ℕ, ∫ ω, Real.exp (Y ω) ^ n ∂P = Real.exp (n * (n - 1) * v / 2) := by
    intro n
    have h := ex1420_mgf hind hlaw lam t n
    have e : (fun ω => Real.exp (Y ω) ^ n) = fun ω => Real.exp (n * Y ω) := by
      funext ω; rw [← Real.exp_nat_mul]
    rw [e]
    simp only [Y]
    rw [h]
    congr 1
    simp only [v]
    ring
  have hint : ∀ n : ℕ, Integrable (fun ω => Real.exp (Y ω) ^ n) P := fun n =>
    Integrable.of_integral_ne_zero (by rw [hmom n]; exact (Real.exp_pos _).ne')
  have hxi : ∀ ω, ex1420_xi lam (fun s k => ε s k ω) t = Real.exp (Y ω) := fun ω => by
    rw [exercise_14_20_a]
  have hcube : ∫ ω, (ex1420_xi lam (fun s k => ε s k ω) t - 1) ^ 3 ∂P =
      (Real.exp v - 1) ^ 2 * (Real.exp v + 2) := by
    have e : (fun ω => (ex1420_xi lam (fun s k => ε s k ω) t - 1) ^ 3) =
        fun ω => (Real.exp (Y ω) ^ 3 - 3 * Real.exp (Y ω) ^ 2) +
          (3 * Real.exp (Y ω) ^ 1 - 1) := by
      funext ω; rw [hxi]; ring
    have i3 : Integrable (fun ω => Real.exp (Y ω) ^ 3 - 3 * Real.exp (Y ω) ^ 2) P :=
      (hint 3).sub ((hint 2).const_mul 3)
    have i1 : Integrable (fun ω => 3 * Real.exp (Y ω) ^ 1 - 1) P :=
      ((hint 1).const_mul 3).sub (integrable_const 1)
    have i2' : Integrable (fun ω => 3 * Real.exp (Y ω) ^ 2) P := (hint 2).const_mul 3
    have i1' : Integrable (fun ω => 3 * Real.exp (Y ω) ^ 1) P := (hint 1).const_mul 3
    rw [e, integral_add i3 i1, integral_sub (hint 3) i2', integral_sub i1' (integrable_const 1),
      integral_const_mul, integral_const_mul, hmom, hmom, hmom]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    push_cast
    have h3 : Real.exp (3 * (3 - 1) * v / 2) = Real.exp v ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : Real.exp (2 * (2 - 1) * v / 2) = Real.exp v := by congr 1; ring
    have h1 : Real.exp (1 * (1 - 1) * v / 2) = 1 := by simp
    rw [h3, h2, h1]
    ring
  rw [hcube, (exercise_14_20_c_variance hind hlaw lam t).2]
  change _ / Real.sqrt (Real.exp v - 1) ^ 3 = (Real.exp v + 2) * Real.sqrt (Real.exp v - 1)
  have hE : 0 < Real.exp v - 1 := by
    have := Real.add_one_lt_exp hv.ne'
    linarith
  have hsq := Real.sq_sqrt hE.le
  have hsp := Real.sqrt_pos.2 hE
  rw [div_eq_iff (pow_ne_zero 3 hsp.ne')]
  have h4 : Real.sqrt (Real.exp v - 1) ^ 4 = (Real.exp v - 1) ^ 2 := by
    rw [show Real.sqrt (Real.exp v - 1) ^ 4 = (Real.sqrt (Real.exp v - 1) ^ 2) ^ 2 by ring, hsq]
  linear_combination (-(Real.exp v + 2)) * h4

/-- LS, Exercise 14.20(d), p. 626: for `λ ≠ 0`, `ξ_t → 0` in probability (and so in
distribution): `P(ξ_t ≥ δ) → 0` for every `δ > 0`, although `Eξ_t = 1` for every `t`; by
Markov's inequality `P(ξ_t ≥ δ) ≤ E√ξ_t/√δ = e^{−tλ·λ/8}/√δ`. -/
theorem exercise_14_20_d [IsProbabilityMeasure P] {ε : ℕ → ι → Ω → ℝ}
    (hind : iIndepFun (fun p : ℕ × ι => ε p.1 p.2) P)
    (hlaw : ∀ s k, HasLaw (ε s k) (gaussianReal 0 1) P) {lam : ι → ℝ} (hlam : lam ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℕ => (P {ω | δ ≤ ex1420_xi lam (fun s k => ε s k ω) t}).toReal) atTop
      (𝓝 0) ∧ ∀ t, ∫ ω, ex1420_xi lam (fun s k => ε s k ω) t ∂P = 1 := by
  refine ⟨?_, exercise_14_20_a_mean hind hlaw lam⟩
  have hpos : 0 < lam ⬝ᵥ lam := by
    simp only [dotProduct, ← sq]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hlam
    have hk' : lam k ≠ 0 := by simpa using hk
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk')))
      (Finset.single_le_sum (f := fun k => lam k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ k))
  set Y : ℕ → Ω → ℝ := fun t ω =>
    -∑ s ∈ Finset.range t, lam ⬝ᵥ (fun k => ε s k ω) - t * (lam ⬝ᵥ lam) / 2
  have hbound : ∀ t : ℕ, (P {ω | δ ≤ ex1420_xi lam (fun s k => ε s k ω) t}).toReal ≤
      Real.exp (-(t * (lam ⬝ᵥ lam)) / 8) / Real.sqrt δ := by
    intro t
    have hm := ex1420_mgf hind hlaw lam t (1 / 2)
    have hint : Integrable (fun ω => Real.exp (1 / 2 * Y t ω)) P :=
      Integrable.of_integral_ne_zero (by simp only [Y]; rw [hm]; exact (Real.exp_pos _).ne')
    have hM := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω =>
      (Real.exp_pos (1 / 2 * Y t ω)).le) hint (Real.sqrt δ)
    have hset : {ω | δ ≤ ex1420_xi lam (fun s k => ε s k ω) t} =
        {ω | Real.sqrt δ ≤ Real.exp (1 / 2 * Y t ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, exercise_14_20_a]
      have e : Real.exp (1 / 2 * Y t ω) = Real.sqrt (Real.exp (Y t ω)) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
      rw [e, Real.sqrt_le_sqrt_iff (Real.exp_pos _).le]
    rw [hset]
    have hI : ∫ ω, Real.exp (1 / 2 * Y t ω) ∂P = Real.exp (-(t * (lam ⬝ᵥ lam)) / 8) := by
      simp only [Y]; rw [hm]; congr 1; ring
    rw [hI, measureReal_def] at hM
    rw [le_div_iff₀ (Real.sqrt_pos.2 hδ)]
    linarith
  have hlim : Tendsto (fun t : ℕ => Real.exp (-(t * (lam ⬝ᵥ lam)) / 8) / Real.sqrt δ) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ => -((t : ℝ) * (lam ⬝ᵥ lam)) / 8) atTop atBot := by
      have : Tendsto (fun t : ℕ => (t : ℝ) * (lam ⬝ᵥ lam)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hpos
      exact (tendsto_neg_atTop_atBot.comp this).atBot_div_const (by norm_num)
    have := (Real.tendsto_exp_atBot.comp h1).div_const (Real.sqrt δ)
    simpa using this
  exact squeeze_zero (fun t => ENNReal.toReal_nonneg) hbound hlim

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 14.21–14.22: distorted beliefs; costs of fluctuations under two beliefs

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.21–14.22,
pp. 626–628. Physical law `c' − c = µ + σ_cε'`, `ε' ∼ N(0, 1)`; subjective law `ε' ∼ N(w, 1)`.

* Exercise 14.21 (the printed "specification (2)" is the subjective Euler equation (3) with
  `m* = e^{−ρ}C/C'`; part (c)'s "part a" is part (b)): (b) the rational-expectations
  econometrician's discount factor is `m = m*·exp(wε' − w²/2)` (`exercise_14_21_b`, from
  `eq_14_7_25`); (c) it is Tallarini's (14.7.17) with `β = e^{−ρ}` and `γ = 1 − w/σ_c`, so
  pessimism `w < 0` is risk aversion `γ > 1` (`exercise_14_21_c`, `exercise_14_21_c_pessimism`);
  (a) `E m = e^{−ρ}exp(−µ + σ_c²(2γ − 1)/2)` and the market price of risk is
  `(exp((σ_c − w)²) − 1)^{1/2}`: `w` sets the volatility of `m`, `ρ` its mean
  (`exercise_14_21_a`).
* Exercise 14.22: (a) `E_tC_{t+j} = C_t exp(j(µ + σ_c²/2))`,
  `std_tC_{t+j} = E_tC_{t+j}(exp(jσ_c²) − 1)^{1/2}` (`exercise_14_22_a`, via
  `ex1422_hasLaw`); (b) `U^P = c/(1 − β) + βµ/(1 − β)²` (`exercise_14_22_b`); (c)
  `U^S = c/(1 − β) + β(µ + σ_cw)/(1 − β)²` (`exercise_14_22_c`); (d)–(e) the certainty-equivalent
  growth rates `g^P = µ + σ_c²/2`, `g^S = µ + σ_cw + σ_c²/2` (`exercise_14_22_d`,
  `exercise_14_22_e`) and their comparative statics (`exercise_14_22_de_mono`); a deterministic
  path growing at `g` is worth `c̃/(1 − β) + βg/(1 − β)²` (`ex1422_det_value`); (f)–(g) both types
  are indifferent at `C̃₀ = C₀ exp(−βσ_c²/(2(1 − β)))` (`exercise_14_22_f`, `exercise_14_22_g`);
  (h) type `S` would give up `C₀(1 − exp(βσ_cw/(1 − β)))`, positive iff `σ_cw < 0`, to become
  type `P` (`exercise_14_22_h`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.21(b), p. 626: if `E^S(m*R) = 1` for `m* = e^{−ρ}exp(−(c' − c))`, the
physical-measure discount factor that prices the same returns is `m = m*exp(wε' − w²/2)`:
`E^S[m*R] = E^P[mR]` for every return `R(ε')`. -/
theorem exercise_14_21_b (ρ μ σ w : ℝ) (R : ℝ → ℝ) :
    ∫ x, Real.exp (-ρ) * Real.exp (-(μ + σ * x)) * R x ∂(gaussianReal w 1) =
      ∫ x, Real.exp (-ρ) * Real.exp (-(μ + σ * x)) * lognormal_lr w x * R x ∂(gaussianReal 0 1) :=
  eq_14_7_25 (Real.exp (-ρ)) μ σ w R

/-- LS, Exercise 14.21(c), p. 627: with `γ = 1 − w/σ_c`, the econometrician's `m` is Tallarini's
discount factor (14.7.17), `e^{−ρ}exp(−µ − γσ_cε' − σ_c²(1 − γ)²/2)`, and `w = σ_c(1 − γ)`. -/
theorem exercise_14_21_c {σ : ℝ} (hσ : σ ≠ 0) (ρ μ w x : ℝ) :
    w = σ * (1 - (1 - w / σ)) ∧
    Real.exp (-ρ) * Real.exp (-(μ + σ * x)) * lognormal_lr w x =
      Real.exp (-ρ) * Real.exp (-μ - (1 - w / σ) * σ * x - σ ^ 2 * (1 - (1 - w / σ)) ^ 2 / 2) := by
  have hw : w = σ * (1 - (1 - w / σ)) := by field_simp; ring
  refine ⟨hw, ?_⟩
  conv_lhs => rw [hw]
  exact (eq_14_7_17 _ _ μ σ x).2

/-- LS, Exercise 14.21(c): for `σ_c > 0`, the agent's pessimism `w < 0` is exactly Tallarini's
risk aversion `γ = 1 − w/σ_c > 1`. -/
theorem exercise_14_21_c_pessimism {σ : ℝ} (hσ : 0 < σ) (w : ℝ) : w < 0 ↔ 1 < 1 - w / σ := by
  constructor
  · intro h; have := div_neg_of_neg_of_pos h hσ; linarith
  · intro h
    have : w / σ < 0 := by linarith
    exact (div_neg_iff.1 this).elim (fun h' => absurd h'.2 (not_lt.2 hσ.le)) (fun h' => h'.1)

/-- LS, Exercise 14.21(a), p. 626: under the physical law, `E m = e^{−ρ}exp(−µ + σ_c²(2γ − 1)/2)`
and `σ(m)/E(m) = (exp((σ_c − w)²) − 1)^{1/2}` (`γ = 1 − w/σ_c`): the distortion `w` controls the
market price of risk, so a pessimistic `w < 0` lets `m` reach the Hansen–Jagannathan bounds
while `ρ` sets the mean `E m` separately. -/
theorem exercise_14_21_a [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    {σ : ℝ} (hσ : σ ≠ 0) (ρ μ w : ℝ) :
    ∫ ω, Real.exp (-ρ) * Real.exp (-(μ + σ * ε ω)) * lognormal_lr w (ε ω) ∂P =
        Real.exp (-ρ) * Real.exp (-μ + σ ^ 2 * (2 * (1 - w / σ) - 1) / 2) ∧
      Real.sqrt Var[fun ω => Real.exp (-ρ) * Real.exp (-(μ + σ * ε ω)) * lognormal_lr w (ε ω); P]
          / ∫ ω, Real.exp (-ρ) * Real.exp (-(μ + σ * ε ω)) * lognormal_lr w (ε ω) ∂P =
        Real.sqrt (Real.exp ((σ - w) ^ 2) - 1) := by
  have e : (fun ω => Real.exp (-ρ) * Real.exp (-(μ + σ * ε ω)) * lognormal_lr w (ε ω)) =
      fun ω => Real.exp (-ρ) * Real.exp (-μ - (1 - w / σ) * σ * ε ω -
        σ ^ 2 * (1 - (1 - w / σ)) ^ 2 / 2) := by
    funext ω; exact (exercise_14_21_c hσ ρ μ w (ε ω)).2
  rw [e]
  refine ⟨eq_14_7_19 hε _ _ μ σ, ?_⟩
  rw [eq_14_7_20 hε (Real.exp_pos _)]
  congr 3
  field_simp

/-- LS, Exercise 14.22(a): log consumption `c_{t+j} = c_t + jµ + σ_c(ε_{t+1} + ⋯ + ε_{t+j})` is
`N(c_t + jµ, jσ_c²)`. -/
theorem ex1422_hasLaw [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (c μ σ : ℝ) (j : ℕ) :
    HasLaw (fun ω => ex147_path c μ σ (fun i => ξ i ω) j)
      (gaussianReal (c + j * μ) (j * σ ^ 2).toNNReal) P := by
  have hm : AEMeasurable (fun ω => ex147_path c μ σ (fun i => ξ i ω) j) P := by
    have : (fun ω => ex147_path c μ σ (fun i => ξ i ω) j) =
        fun ω => c + j * μ + σ * ∑ i ∈ Finset.range j, ξ i ω := by
      funext ω; exact ex147_path_closed c μ σ _ j
    rw [this]
    exact ((Finset.aemeasurable_fun_sum _ fun i _ => (hlaw i).aemeasurable).const_mul σ).const_add _
  refine ex1419_hasLaw_of_mgf hm fun u => ?_
  have h := ex147_moment hind hlaw (1 - u) c μ σ j
  simp only [sub_sub_cancel] at h
  rw [h, Real.coe_toNNReal _ (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- LS, Exercise 14.22(a), p. 627: `E_tC_{t+j} = C_t exp(j(µ + σ_c²/2))` and
`std_tC_{t+j} = E_tC_{t+j}(exp(jσ_c²) − 1)^{1/2}`. -/
theorem exercise_14_22_a [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (c μ σ : ℝ) (j : ℕ) :
    ∫ ω, Real.exp (ex147_path c μ σ (fun i => ξ i ω) j) ∂P =
        Real.exp c * Real.exp (j * (μ + σ ^ 2 / 2)) ∧
      Real.sqrt Var[fun ω => Real.exp (ex147_path c μ σ (fun i => ξ i ω) j); P] =
        Real.exp c * Real.exp (j * (μ + σ ^ 2 / 2)) * Real.sqrt (Real.exp (j * σ ^ 2) - 1) := by
  have hL := ex1422_hasLaw hind hlaw c μ σ j
  have hmean : ∫ ω, Real.exp (ex147_path c μ σ (fun i => ξ i ω) j) ∂P =
      Real.exp c * Real.exp (j * (μ + σ ^ 2 / 2)) := by
    rw [lognormal_integral_exp hL, Real.coe_toNNReal _ (by positivity), ← Real.exp_add]
    congr 1
    ring
  refine ⟨hmean, ?_⟩
  rw [lognormal_std hL, hmean, Real.coe_toNNReal _ (by positivity)]

/-- LS, Exercise 14.22(b), p. 627: `U^P(c) = c/(1 − β) + βµ/(1 − β)²` solves
`U^P_t = log C_t + βE^P_tU^P_{t+1}`. -/
theorem exercise_14_22_b {β : ℝ} (hβ : β ≠ 1) (μ σ c : ℝ) :
    c / (1 - β) + β * μ / (1 - β) ^ 2 =
      c + β * ∫ x, ((c + μ + σ * x) / (1 - β) + β * μ / (1 - β) ^ 2) ∂(gaussianReal 0 1) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have e : (fun x => (c + μ + σ * x) / (1 - β) + β * μ / (1 - β) ^ 2) =
      fun x => ((c + μ) / (1 - β) + β * μ / (1 - β) ^ 2) + σ / (1 - β) * x := by
    funext x; ring
  rw [e, ex1412_integral_affine]
  field_simp
  ring

/-- LS, Exercise 14.22(c), p. 627: under the subjective law `ε' ∼ N(w, 1)`,
`U^S(c) = c/(1 − β) + β(µ + σ_cw)/(1 − β)²` solves `U^S_t = log C_t + βE^S_tU^S_{t+1}`. -/
theorem exercise_14_22_c {β : ℝ} (hβ : β ≠ 1) (μ σ w c : ℝ) :
    c / (1 - β) + β * (μ + σ * w) / (1 - β) ^ 2 =
      c + β * ∫ x, ((c + μ + σ * x) / (1 - β) + β * (μ + σ * w) / (1 - β) ^ 2)
        ∂(gaussianReal w 1) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have e : (fun x => (c + μ + σ * x) / (1 - β) + β * (μ + σ * w) / (1 - β) ^ 2) =
      fun x => ((c + μ) / (1 - β) + β * (μ + σ * w) / (1 - β) ^ 2) + σ / (1 - β) * x := by
    funext x; ring
  rw [e, ex1412_integral_affine]
  field_simp
  ring

/-- LS, Exercise 14.22(d), p. 628: the deterministic process with the same expected growth under
`P` grows at `g^P = µ + σ_c²/2`: `E^P exp(µ + σ_cε') = exp(g^P)`. -/
theorem exercise_14_22_d (μ σ : ℝ) :
    ∫ x, Real.exp (μ + σ * x) ∂(gaussianReal 0 1) = Real.exp (μ + σ ^ 2 / 2) := by
  rw [ex142_integral_exp]
  congr 1
  push_cast
  ring

/-- LS, Exercise 14.22(e), p. 628: under `S`, `g^S = µ + σ_cw + σ_c²/2`. -/
theorem exercise_14_22_e (μ σ w : ℝ) :
    ∫ x, Real.exp (μ + σ * x) ∂(gaussianReal w 1) = Real.exp (μ + σ * w + σ ^ 2 / 2) := by
  rw [ex142_integral_exp]
  congr 1
  push_cast
  ring

/-- LS, Exercise 14.22(d)–(e): `g^P = µ + σ_c²/2` rises with `µ` and with `σ_c²`;
`g^S = µ + σ_cw + σ_c²/2` rises with `µ`, and with `w` iff `σ_c > 0`. -/
theorem exercise_14_22_de_mono (μ σ w : ℝ) :
    StrictMono (fun μ : ℝ => μ + σ ^ 2 / 2) ∧ StrictMono (fun v : ℝ => μ + v / 2) ∧
      StrictMono (fun μ : ℝ => μ + σ * w + σ ^ 2 / 2) ∧
      (0 < σ → StrictMono (fun w : ℝ => μ + σ * w + σ ^ 2 / 2)) := by
  refine ⟨fun a b h => by simp only; linarith, fun a b h => by simp only; linarith,
    fun a b h => by simp only; linarith, fun hσ a b h => by simp only; nlinarith⟩

/-- LS, Exercise 14.22(f)–(g): a deterministic log path `c̃_{t+1} = c̃_t + g` has value
`U(c̃) = c̃/(1 − β) + βg/(1 − β)²`, the solution of `U(c̃) = c̃ + βU(c̃ + g)`. -/
theorem ex1422_det_value {β : ℝ} (hβ : β ≠ 1) (g c : ℝ) :
    c / (1 - β) + β * g / (1 - β) ^ 2 = c + β * ((c + g) / (1 - β) + β * g / (1 - β) ^ 2) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  field_simp
  ring

/-- LS, Exercise 14.22(f), p. 628: type `P` is indifferent between the random plan from `c₀` and
the deterministic one growing at `g^P` from `c̃₀` iff `c̃₀ = c₀ − βσ_c²/(2(1 − β))`, i.e.
`C̃₀^P = C₀ exp(−βσ_c²/(2(1 − β)))`. -/
theorem exercise_14_22_f {β : ℝ} (hβ : β ≠ 1) (μ σ c₀ c₀' : ℝ) :
    c₀' / (1 - β) + β * (μ + σ ^ 2 / 2) / (1 - β) ^ 2 = c₀ / (1 - β) + β * μ / (1 - β) ^ 2 ↔
      c₀' = c₀ - β * σ ^ 2 / (2 * (1 - β)) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  constructor
  · intro h; field_simp at h ⊢; linear_combination h
  · rintro rfl; field_simp; ring

/-- LS, Exercise 14.22(g), p. 628: type `S` compares with the deterministic plan growing at `g^S`;
the indifference point is again `c̃₀ = c₀ − βσ_c²/(2(1 − β))`. -/
theorem exercise_14_22_g {β : ℝ} (hβ : β ≠ 1) (μ σ w c₀ c₀' : ℝ) :
    c₀' / (1 - β) + β * (μ + σ * w + σ ^ 2 / 2) / (1 - β) ^ 2 =
        c₀ / (1 - β) + β * (μ + σ * w) / (1 - β) ^ 2 ↔
      c₀' = c₀ - β * σ ^ 2 / (2 * (1 - β)) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  constructor
  · intro h; field_simp at h ⊢; linear_combination h
  · rintro rfl; field_simp; ring

/-- LS, Exercise 14.22(h), p. 628: `U₀^S(c₀) = U₀^P(c₀ + βσ_cw/(1 − β))`: a type-`S` consumer
values the plan as a type-`P` consumer would with initial consumption scaled by
`exp(βσ_cw/(1 − β))`, so he would pay the fraction `1 − exp(βσ_cw/(1 − β))` of `C₀` to become
type `P`, a positive amount iff `σ_cw < 0` (pessimism: ambiguity on top of risk). -/
theorem exercise_14_22_h {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (μ σ w c₀ : ℝ) :
    c₀ / (1 - β) + β * (μ + σ * w) / (1 - β) ^ 2 =
        (c₀ + β * σ * w / (1 - β)) / (1 - β) + β * μ / (1 - β) ^ 2 ∧
      (0 < 1 - Real.exp (β * σ * w / (1 - β)) ↔ σ * w < 0) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  refine ⟨by field_simp; ring, ?_⟩
  rw [sub_pos, Real.exp_lt_one_iff, div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · rw [mul_assoc] at h
      exact neg_of_mul_neg_right h hβ0.le
  · intro h
    right
    exact ⟨by rw [mul_assoc]; exact mul_neg_of_pos_of_neg hβ0 h, by linarith⟩

end LS.AssetPricingEmpirics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 14.23–14.24: reverse engineering an Arrow kernel; unpriced risk

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.23–14.24,
pp. 628–630.

* Exercise 14.23. As printed, the kernel (1) has `+(x' − x − µ)²/(2σ_x²)` in the exponent and
  is not integrable for any parameters (`exercise_14_23_printed_not_integrable`); with the sign
  corrected and read as a density in `x' = log X'`,
  `Q(x, x') = exp(−ρ − γ(x' − x))φ(x'; x + µ, σ_x²)` (`ex1423_Q`). (a) It is the Arrow kernel of a
  representative consumer with CRRA `γ`, `β = e^{−ρ}`, endowment `X` with `log X` a random walk with
  drift `µ` and innovations `N(0, σ_x²)` (`exercise_14_23_a`). (c) The one-period risk-free
  claim costs `exp(−r)`, `r = ρ + γµ − γ²σ_x²/2` (`exercise_14_23_c`). (d) Given that physical
  law, the discount factor is `m = Q/φ = exp(−ρ − γ(x' − x))` (`exercise_14_23_d`), but `Q` alone
  does not identify the pair: it is also `exp(−r)` times the risk-neutral density
  `φ(x'; x + µ − γσ_x², σ_x²)` (`exercise_14_23_d_not_unique`). (e) The market price of risk is
  `(exp(γ²σ_x²) − 1)^{1/2}` (`exercise_14_23_e`), increasing in `γ ≥ 0`
  (`crra_market_price_strictMono`).
* Exercise 14.24 (with the printed `α_z(j)` in `η_t(j)` read as `η_z(j)` and `u_{t+j}` as
  `u_{t+1}`): the shocks are `ε' = ξ(inl ·)` and `u' = ξ(inr ·)`, all independent `N(0, 1)`.
  (a) `E_tR_j' = exp(ν_t(j))` (`exercise_14_24_a`); (b) `E_t(m'R_j') = 1` iff
  `ν_t(j) = r_t + α_t(j)·λ_t` (`exercise_14_24_b`); (c)–(d) the exposure `α_t(j)` to the priced
  shocks earns `α_t(j)·λ_t`, while the exposure `η_t(j)` to `u'`, orthogonal to `m'`, earns
  nothing: the pricing condition does not depend on `η_t(j)` (`exercise_14_24_d`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.23(1), corrected: `Q(x, x') = exp(−ρ − γ(x' − x))φ(x'; x + µ, σ_x²)`, a
density in `x' = log X'`. -/
noncomputable def ex1423_Q (ρ γ μ σ x x' : ℝ) : ℝ :=
  Real.exp (-ρ - γ * (x' - x)) * gaussianPDFReal (x + μ) (σ ^ 2).toNNReal x'

/-- LS, Exercise 14.23, p. 628, printed: with `+(x' − x − µ)²/(2σ_x²)` in the exponent the
kernel is not integrable over `x'`, so no claim has a finite price. -/
theorem exercise_14_23_printed_not_integrable {σ : ℝ} (hσ : σ ≠ 0) (ρ γ μ x : ℝ) :
    ¬ Integrable (fun x' : ℝ => (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp (-ρ - γ * (x' - x) + (x' - x - μ) ^ 2 / (2 * σ ^ 2))) := by
  intro h
  have hσ2 : 0 < σ ^ 2 := by positivity
  set c := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-ρ - γ * μ - γ ^ 2 * σ ^ 2 / 2)
  have hc : 0 < c := by positivity
  have hlow : ∀ x' : ℝ, c ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp (-ρ - γ * (x' - x) + (x' - x - μ) ^ 2 / (2 * σ ^ 2)) := by
    intro x'
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have key : -ρ - γ * (x' - x) + (x' - x - μ) ^ 2 / (2 * σ ^ 2) -
        (-ρ - γ * μ - γ ^ 2 * σ ^ 2 / 2) = (x' - x - μ - γ * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by
      field_simp; ring
    have : 0 ≤ (x' - x - μ - γ * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by positivity
    linarith
  have hconst : Integrable (fun _ : ℝ => c) :=
    h.mono' aestronglyMeasurable_const (Filter.Eventually.of_forall fun x' => by
      rw [Real.norm_eq_abs, abs_of_pos hc]; exact hlow x')
  rcases integrable_const_iff.1 hconst with h0 | hfin
  · exact hc.ne' h0
  · have := hfin.measure_univ_lt_top
    rw [Real.volume_univ] at this
    exact lt_irrefl _ this

/-- LS, Exercise 14.23(a), p. 629: `Q(x, x') = e^{−ρ}(X'/X)^{−γ}φ(x'; x + µ, σ_x²)`: the Arrow
kernel of a representative consumer with CRRA `γ` and `β = e^{−ρ}` who consumes the endowment
`X`, `log X' = log X + µ + σ_xε'`, `ε' ∼ N(0, 1)`. -/
theorem exercise_14_23_a (ρ γ μ σ x x' : ℝ) :
    ex1423_Q ρ γ μ σ x x' = Real.exp (-ρ) * (Real.exp x' / Real.exp x) ^ (-γ) *
      gaussianPDFReal (x + μ) (σ ^ 2).toNNReal x' := by
  rw [ex1423_Q, ← Real.exp_sub, ← Real.exp_mul, ← Real.exp_add]
  congr 2
  ring

/-- LS, Exercise 14.23(c), p. 629: the one-period risk-free claim costs
`∫Q(x, x')dx' = exp(−r)`, so its yield is `r = ρ + γµ − γ²σ_x²/2`. -/
theorem exercise_14_23_c {σ : ℝ} (hσ : σ ≠ 0) (ρ γ μ x : ℝ) :
    ∫ x', ex1423_Q ρ γ μ σ x x' = Real.exp (-(ρ + γ * μ - γ ^ 2 * σ ^ 2 / 2)) ∧
      -Real.log (∫ x', ex1423_Q ρ γ μ σ x x') = ρ + γ * μ - γ ^ 2 * σ ^ 2 / 2 := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have h : ∫ x', ex1423_Q ρ γ μ σ x x' = Real.exp (-(ρ + γ * μ - γ ^ 2 * σ ^ 2 / 2)) := by
    have e : (fun x' => ex1423_Q ρ γ μ σ x x') = fun x' =>
        gaussianPDFReal (x + μ) (σ ^ 2).toNNReal x' • Real.exp ((-ρ + γ * x) + (-γ) * x') := by
      funext x'
      rw [ex1423_Q, smul_eq_mul, mul_comm]
      congr 2
      ring
    rw [e, ← integral_gaussianReal_eq_integral_smul hv, ex142_integral_exp,
      Real.coe_toNNReal _ (sq_nonneg σ)]
    congr 1
    ring
  exact ⟨h, by rw [h, Real.log_exp, neg_neg]⟩

/-- LS, Exercise 14.23(d), p. 629: given the physical density `φ(x'; x + µ, σ_x²)`, the
stochastic discount factor is `m(x, x') = Q(x, x')/φ(x'; x + µ, σ_x²) = exp(−ρ − γ(x' − x))`. -/
theorem exercise_14_23_d {σ : ℝ} (hσ : σ ≠ 0) (ρ γ μ x x' : ℝ) :
    ex1423_Q ρ γ μ σ x x' / gaussianPDFReal (x + μ) (σ ^ 2).toNNReal x' =
      Real.exp (-ρ - γ * (x' - x)) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  rw [ex1423_Q, mul_div_assoc, div_self (gaussianPDFReal_pos _ _ _ hv).ne', mul_one]

/-- LS, Exercise 14.23(d): the kernel alone does not pin down the pair (discount factor,
physical law): `Q(x, x') = exp(−r)φ(x'; x + µ − γσ_x², σ_x²)` with the constant discount factor
`exp(−r)` and the risk-neutral density. -/
theorem exercise_14_23_d_not_unique (ρ γ μ σ x x' : ℝ) :
    ex1423_Q ρ γ μ σ x x' = Real.exp (-(ρ + γ * μ - γ ^ 2 * σ ^ 2 / 2)) *
      gaussianPDFReal (x + μ - γ * σ ^ 2) (σ ^ 2).toNNReal x' := by
  rw [ex1423_Q]
  simp only [gaussianPDFReal]
  rw [Real.coe_toNNReal _ (sq_nonneg σ)]
  rcases eq_or_ne σ 0 with h | h
  · subst h; simp
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 h
  rw [mul_left_comm, mul_left_comm (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- LS, Exercise 14.23(e), p. 629: for `m = e^{−ρ}exp(−γµ − γσ_xε')`, `σ(m) = E(m)(exp(σ_x²γ²) −
1)^{1/2}`: the market price of risk `(exp(σ_x²γ²) − 1)^{1/2} ≈ γσ_x`, which reaches the
Hansen–Jagannathan bounds only for large `γσ_x`. -/
theorem exercise_14_23_e [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    (ρ γ μ σ : ℝ) :
    Real.sqrt Var[fun ω => Real.exp (-ρ) * Real.exp (-γ * μ - γ * σ * ε ω); P] /
        ∫ ω, Real.exp (-ρ) * Real.exp (-γ * μ - γ * σ * ε ω) ∂P =
      Real.sqrt (Real.exp (σ ^ 2 * γ ^ 2) - 1) := by
  rw [eq_14_6_7 hε (Real.exp_pos _), eq_14_6_6 hε]
  have : 0 < Real.exp (-ρ) * Real.exp (-γ * μ + σ ^ 2 * γ ^ 2 / 2) := by positivity
  field_simp

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `a·ξ` for `a = (α, η)` on `ι ⊕ κ` splits as `α·ε + η·u`. -/
theorem ex1424_dot (α : ι → ℝ) (η : κ → ℝ) (ξ : ι ⊕ κ → ℝ) :
    Sum.elim α η ⬝ᵥ ξ = α ⬝ᵥ (fun k => ξ (Sum.inl k)) + η ⬝ᵥ (fun j => ξ (Sum.inr j)) := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- LS, Exercise 14.24(a), p. 630: `E_tR_j' = exp(ν)` for
`R_j' = exp(ν − ½α·α − ½η·η + α·ε' + η·u')`. -/
theorem exercise_14_24_a {ξ : ι ⊕ κ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P) (ν : ℝ) (α : ι → ℝ) (η : κ → ℝ) :
    ∫ ω, Real.exp (ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
      η ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) ∂P = Real.exp ν := by
  have h := affine_integral_exp hind hlaw (ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2) (Sum.elim α η)
  simp only [ex1424_dot, Sum.elim_inl, Sum.elim_inr] at h
  have e : ∀ ω, ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
      η ⬝ᵥ (fun j => ξ (Sum.inr j) ω) = ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 +
        (α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) + η ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) := fun ω => by ring
  simp only [e]
  rw [h]
  congr 1
  ring

/-- LS, Exercise 14.24(b), p. 630: with `m' = exp(−r − ½λ·λ − λ·ε')`, `E_t(m'R_j') = 1` iff
`ν = r + α·λ`. -/
theorem exercise_14_24_b {ξ : ι ⊕ κ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P) (r ν : ℝ) (lam α : ι → ℝ) (η : κ → ℝ) :
    ∫ ω, Real.exp (-r - lam ⬝ᵥ lam / 2 - lam ⬝ᵥ (fun k => ξ (Sum.inl k) ω)) *
        Real.exp (ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
          η ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) ∂P = 1 ↔ ν = r + α ⬝ᵥ lam := by
  have h := affine_integral_exp hind hlaw (-r - lam ⬝ᵥ lam / 2 + ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2)
    (Sum.elim (α - lam) η)
  simp only [ex1424_dot, Sum.elim_inl, Sum.elim_inr] at h
  have e : ∀ ω, Real.exp (-r - lam ⬝ᵥ lam / 2 - lam ⬝ᵥ (fun k => ξ (Sum.inl k) ω)) *
      Real.exp (ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
        η ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) =
      Real.exp ((-r - lam ⬝ᵥ lam / 2 + ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2) +
        ((α - lam) ⬝ᵥ (fun k => ξ (Sum.inl k) ω) + η ⬝ᵥ (fun j => ξ (Sum.inr j) ω))) := by
    intro ω
    rw [← Real.exp_add, sub_dotProduct]
    congr 1
    ring
  simp only [e]
  rw [h, Real.exp_eq_one_iff]
  have hq : (α - lam) ⬝ᵥ (α - lam) = α ⬝ᵥ α - 2 * (α ⬝ᵥ lam) + lam ⬝ᵥ lam := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm lam α]
    ring
  rw [hq]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 14.24(c)–(d), p. 630: `ν` depends on `α` through the priced exposure `α·λ` and
not at all on `η`: the pricing condition holds for one loading `η` on the unpriced shock iff it
holds for any other `η'`. -/
theorem exercise_14_24_d {ξ : ι ⊕ κ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P) (r ν : ℝ) (lam α : ι → ℝ) (η η' : κ → ℝ) :
    (∫ ω, Real.exp (-r - lam ⬝ᵥ lam / 2 - lam ⬝ᵥ (fun k => ξ (Sum.inl k) ω)) *
        Real.exp (ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
          η ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) ∂P = 1) ↔
      (∫ ω, Real.exp (-r - lam ⬝ᵥ lam / 2 - lam ⬝ᵥ (fun k => ξ (Sum.inl k) ω)) *
        Real.exp (ν - α ⬝ᵥ α / 2 - η' ⬝ᵥ η' / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
          η' ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) ∂P = 1) := by
  rw [exercise_14_24_b hind hlaw, exercise_14_24_b hind hlaw]

end LS.AssetPricingEmpirics

set_option linter.style.longLine false
#print axioms LS.AssetPricingEmpirics.lognormal_integral_exp
#print axioms LS.AssetPricingEmpirics.lognormal_integral_exp_affine
#print axioms LS.AssetPricingEmpirics.lognormal_hasLaw_affine
#print axioms LS.AssetPricingEmpirics.lognormal_memLp_exp
#print axioms LS.AssetPricingEmpirics.lognormal_variance
#print axioms LS.AssetPricingEmpirics.lognormal_std
#print axioms LS.AssetPricingEmpirics.lognormal_sqrt_approx
#print axioms LS.AssetPricingEmpirics.lognormal_integral_exp_shocks
#print axioms LS.AssetPricingEmpirics.lognormal_cov_shocks
#print axioms LS.AssetPricingEmpirics.lognormal_lr
#print axioms LS.AssetPricingEmpirics.lognormal_twist
#print axioms LS.AssetPricingEmpirics.lognormal_integral_twist
#print axioms LS.AssetPricingEmpirics.lognormal_sq_cov_le
#print axioms LS.AssetPricingEmpirics.lognormal_cov_ge_neg_sd
#print axioms LS.AssetPricingEmpirics.pratt_crra
#print axioms LS.AssetPricingEmpirics.pratt_crra_hasDerivAt
#print axioms LS.AssetPricingEmpirics.pratt_crra_hasDerivAt₂
#print axioms LS.AssetPricingEmpirics.pratt_crra_rra
#print axioms LS.AssetPricingEmpirics.pratt_p560_printed_utility
#print axioms LS.AssetPricingEmpirics.eq_14_2_2
#print axioms LS.AssetPricingEmpirics.eq_14_2_4
#print axioms LS.AssetPricingEmpirics.pratt_premium_tendsto
#print axioms LS.AssetPricingEmpirics.pratt_premium
#print axioms LS.AssetPricingEmpirics.eq_14_2_1
#print axioms LS.AssetPricingEmpirics.pratt_crra_strictMonoOn
#print axioms LS.AssetPricingEmpirics.pratt_premium_unique
#print axioms LS.AssetPricingEmpirics.eq_14_2_5
#print axioms LS.AssetPricingEmpirics.pratt_premium_gamma_two
#print axioms LS.AssetPricingEmpirics.table_14_2_1_gamma_two
#print axioms LS.AssetPricingEmpirics.pratt_crra_nat
#print axioms LS.AssetPricingEmpirics.pratt_premium_nat_eq
#print axioms LS.AssetPricingEmpirics.pratt_premium_bracket
#print axioms LS.AssetPricingEmpirics.table_14_2_1_g5_y10
#print axioms LS.AssetPricingEmpirics.table_14_2_1_g10_y10
#print axioms LS.AssetPricingEmpirics.table_14_2_1_g5_y100
#print axioms LS.AssetPricingEmpirics.equity_quad_two
#print axioms LS.AssetPricingEmpirics.equity_integral_exp
#print axioms LS.AssetPricingEmpirics.equity_mean_growth
#print axioms LS.AssetPricingEmpirics.eq_14_3_4
#print axioms LS.AssetPricingEmpirics.eq_14_3_5
#print axioms LS.AssetPricingEmpirics.equity_risk_neutral
#print axioms LS.AssetPricingEmpirics.equity_fn3_eventually_decreasing
#print axioms LS.AssetPricingEmpirics.eq_14_3_6
#print axioms LS.AssetPricingEmpirics.eq_14_3_7
#print axioms LS.AssetPricingEmpirics.equity_gamma_27
#print axioms LS.AssetPricingEmpirics.eq_14_4_1
#print axioms LS.AssetPricingEmpirics.eq_14_4_2
#print axioms LS.AssetPricingEmpirics.eq_14_4_3
#print axioms LS.AssetPricingEmpirics.mpr_sharpe_le
#print axioms LS.AssetPricingEmpirics.mpr_bound_attained
#print axioms LS.AssetPricingEmpirics.hj_payoff
#print axioms LS.AssetPricingEmpirics.hj_loop_iff
#print axioms LS.AssetPricingEmpirics.eq_14_5_1
#print axioms LS.AssetPricingEmpirics.hj_returns_price
#print axioms LS.AssetPricingEmpirics.hj_IsSDF
#print axioms LS.AssetPricingEmpirics.hj_gram
#print axioms LS.AssetPricingEmpirics.hj_ystar
#print axioms LS.AssetPricingEmpirics.hj_integral_payoff_mul
#print axioms LS.AssetPricingEmpirics.hj_ystar_isSDF
#print axioms LS.AssetPricingEmpirics.eq_14_5_2
#print axioms LS.AssetPricingEmpirics.hj_sdf_add_orth
#print axioms LS.AssetPricingEmpirics.hj_sdf_sub_orth
#print axioms LS.AssetPricingEmpirics.hj_sdf_unique_in_payoffs
#print axioms LS.AssetPricingEmpirics.hj_price_cov
#print axioms LS.AssetPricingEmpirics.hj_price_one
#print axioms LS.AssetPricingEmpirics.hj_cov
#print axioms LS.AssetPricingEmpirics.hj_b
#print axioms LS.AssetPricingEmpirics.hj_cov_xy
#print axioms LS.AssetPricingEmpirics.hj_cov_payoff_left
#print axioms LS.AssetPricingEmpirics.hj_payoff_memLp
#print axioms LS.AssetPricingEmpirics.eq_14_5_5
#print axioms LS.AssetPricingEmpirics.eq_14_5_6
#print axioms LS.AssetPricingEmpirics.hj_variance_decomposition
#print axioms LS.AssetPricingEmpirics.eq_14_5_7
#print axioms LS.AssetPricingEmpirics.hj_var_payoff
#print axioms LS.AssetPricingEmpirics.eq_14_5_9
#print axioms LS.AssetPricingEmpirics.eq_14_5_8
#print axioms LS.AssetPricingEmpirics.hj_bound_parabola
#print axioms LS.AssetPricingEmpirics.hj_fn13
#print axioms LS.AssetPricingEmpirics.eq_14_6_4
#print axioms LS.AssetPricingEmpirics.eq_14_6_5
#print axioms LS.AssetPricingEmpirics.eq_14_6_6
#print axioms LS.AssetPricingEmpirics.eq_14_6_7
#print axioms LS.AssetPricingEmpirics.crra_market_price
#print axioms LS.AssetPricingEmpirics.crra_gaussian_integrableExpSet
#print axioms LS.AssetPricingEmpirics.crra_fn14
#print axioms LS.AssetPricingEmpirics.eq_14_6_8
#print axioms LS.AssetPricingEmpirics.crra_short_rate
#print axioms LS.AssetPricingEmpirics.crra_market_price_strictMono
#print axioms LS.AssetPricingEmpirics.crra_Em_terms
#print axioms LS.AssetPricingEmpirics.crra_Em_strictAnti
#print axioms LS.AssetPricingEmpirics.crra_Em_strictMono
#print axioms LS.AssetPricingEmpirics.crra_table_14_6_1
#print axioms LS.AssetPricingEmpirics.crra_fn15
#print axioms LS.AssetPricingEmpirics.tallarini_W
#print axioms LS.AssetPricingEmpirics.tallarini_ce
#print axioms LS.AssetPricingEmpirics.tallarini_ez_additive
#print axioms LS.AssetPricingEmpirics.tallarini_ce_rescale
#print axioms LS.AssetPricingEmpirics.tallarini_f_concave_small
#print axioms LS.AssetPricingEmpirics.tallarini_f_not_concave
#print axioms LS.AssetPricingEmpirics.tallarini_f_scaled_concave_two
#print axioms LS.AssetPricingEmpirics.tallarini_theta
#print axioms LS.AssetPricingEmpirics.tallarini_inv_theta
#print axioms LS.AssetPricingEmpirics.eq_14_7_4
#print axioms LS.AssetPricingEmpirics.eq_14_7_6
#print axioms LS.AssetPricingEmpirics.tallarini_rs
#print axioms LS.AssetPricingEmpirics.tallarini_rs_gaussian
#print axioms LS.AssetPricingEmpirics.tallarini_rs_tendsto
#print axioms LS.AssetPricingEmpirics.eq_14_7_9
#print axioms LS.AssetPricingEmpirics.tallarini_linear_unique
#print axioms LS.AssetPricingEmpirics.eq_14_7_10
#print axioms LS.AssetPricingEmpirics.eq_14_7_11
#print axioms LS.AssetPricingEmpirics.eq_14_7_13
#print axioms LS.AssetPricingEmpirics.eq_14_7_14
#print axioms LS.AssetPricingEmpirics.eq_14_7_16
#print axioms LS.AssetPricingEmpirics.eq_14_7_17
#print axioms LS.AssetPricingEmpirics.eq_14_7_18
#print axioms LS.AssetPricingEmpirics.eq_14_7_19
#print axioms LS.AssetPricingEmpirics.eq_14_7_20
#print axioms LS.AssetPricingEmpirics.eq_14_7_21
#print axioms LS.AssetPricingEmpirics.eq_14_7_22
#print axioms LS.AssetPricingEmpirics.eq_14_7_23
#print axioms LS.AssetPricingEmpirics.tallarini_rate_slope
#print axioms LS.AssetPricingEmpirics.eq_14_7_24
#print axioms LS.AssetPricingEmpirics.eq_14_7_25
#print axioms LS.AssetPricingEmpirics.trees_T
#print axioms LS.AssetPricingEmpirics.trees_E
#print axioms LS.AssetPricingEmpirics.trees_T_const
#print axioms LS.AssetPricingEmpirics.trees_T_add
#print axioms LS.AssetPricingEmpirics.trees_planA
#print axioms LS.AssetPricingEmpirics.trees_planB
#print axioms LS.AssetPricingEmpirics.fig_14_7_1
#print axioms LS.AssetPricingEmpirics.fig_14_7_1_eu
#print axioms LS.AssetPricingEmpirics.trees_planC
#print axioms LS.AssetPricingEmpirics.trees_planD
#print axioms LS.AssetPricingEmpirics.fig_14_7_2
#print axioms LS.AssetPricingEmpirics.fig_14_7_2_eu
#print axioms LS.AssetPricingEmpirics.robust_F
#print axioms LS.AssetPricingEmpirics.eq_14_8_2
#print axioms LS.AssetPricingEmpirics.robust_lr_mean_one
#print axioms LS.AssetPricingEmpirics.eq_14_8_3
#print axioms LS.AssetPricingEmpirics.robust_ent
#print axioms LS.AssetPricingEmpirics.robust_ent_eq_klDiv
#print axioms LS.AssetPricingEmpirics.robust_ent_nonneg
#print axioms LS.AssetPricingEmpirics.robust_ent_one
#print axioms LS.AssetPricingEmpirics.eq_14_8_7
#print axioms LS.AssetPricingEmpirics.eq_14_8_6
#print axioms LS.AssetPricingEmpirics.robust_fn27
#print axioms LS.AssetPricingEmpirics.robust_theta_infinity
#print axioms LS.AssetPricingEmpirics.robust_gaussian_minimiser
#print axioms LS.AssetPricingEmpirics.robust_integral_affine_gaussian
#print axioms LS.AssetPricingEmpirics.robust_ent_gaussian
#print axioms LS.AssetPricingEmpirics.robust_gaussian_value
#print axioms LS.AssetPricingEmpirics.eq_14_8_8
#print axioms LS.AssetPricingEmpirics.robust_gamma_of_theta
#print axioms LS.AssetPricingEmpirics.eq_14_8_10
#print axioms LS.AssetPricingEmpirics.robust_fn30
#print axioms LS.AssetPricingEmpirics.eq_14_8_11
#print axioms LS.AssetPricingEmpirics.robust_w_zero
#print axioms LS.AssetPricingEmpirics.eq_14_9_1
#print axioms LS.AssetPricingEmpirics.eq_14_9_2
#print axioms LS.AssetPricingEmpirics.fluct_deterministic_value
#print axioms LS.AssetPricingEmpirics.eq_14_9_3
#print axioms LS.AssetPricingEmpirics.eq_14_10_3
#print axioms LS.AssetPricingEmpirics.cd_share_mean
#print axioms LS.AssetPricingEmpirics.cd_gaussian_identity
#print axioms LS.AssetPricingEmpirics.eq_14_10_7
#print axioms LS.AssetPricingEmpirics.cd_fn39
#print axioms LS.AssetPricingEmpirics.cd_cross_section_mean
#print axioms LS.AssetPricingEmpirics.eq_14_10_5
#print axioms LS.AssetPricingEmpirics.eq_14_10_10
#print axioms LS.AssetPricingEmpirics.eq_14_10_9
#print axioms LS.AssetPricingEmpirics.cd_gamma_hat_gt
#print axioms LS.AssetPricingEmpirics.cd_fn40
#print axioms LS.AssetPricingEmpirics.affine_logm
#print axioms LS.AssetPricingEmpirics.affine_integral_exp
#print axioms LS.AssetPricingEmpirics.eq_14_11_5
#print axioms LS.AssetPricingEmpirics.eq_14_11_6
#print axioms LS.AssetPricingEmpirics.eq_14_11_8
#print axioms LS.AssetPricingEmpirics.eq_14_11_10
#print axioms LS.AssetPricingEmpirics.eq_14_11_11
#print axioms LS.AssetPricingEmpirics.affine_Abar
#print axioms LS.AssetPricingEmpirics.eq_14_11_12
#print axioms LS.AssetPricingEmpirics.affine_next
#print axioms LS.AssetPricingEmpirics.affine_price_step
#print axioms LS.AssetPricingEmpirics.affine_price
#print axioms LS.AssetPricingEmpirics.eq_14_11_13
#print axioms LS.AssetPricingEmpirics.eq_14_11_17
#print axioms LS.AssetPricingEmpirics.rn_lr
#print axioms LS.AssetPricingEmpirics.eq_14_12_1
#print axioms LS.AssetPricingEmpirics.rn_twist_mgf
#print axioms LS.AssetPricingEmpirics.rn_physical_mgf
#print axioms LS.AssetPricingEmpirics.rn_mean_shift
#print axioms LS.AssetPricingEmpirics.eq_14_12_2
#print axioms LS.AssetPricingEmpirics.rn_sdf_factor
#print axioms LS.AssetPricingEmpirics.rn_nutshell
#print axioms LS.AssetPricingEmpirics.eq_14_13_2
#print axioms LS.AssetPricingEmpirics.eq_14_13_4
#print axioms LS.AssetPricingEmpirics.rn_econometrician
#print axioms LS.AssetPricingEmpirics.rn_fn47
#print axioms LS.AssetPricingEmpirics.theorem_14_A_1
#print axioms LS.AssetPricingEmpirics.theorem_14_A_1_L2
#print axioms LS.AssetPricingEmpirics.riesz_ker_closed
#print axioms LS.AssetPricingEmpirics.riesz_exists_x1
#print axioms LS.AssetPricingEmpirics.riesz_phi_x1_ne
#print axioms LS.AssetPricingEmpirics.riesz_orth_one_dim
#print axioms LS.AssetPricingEmpirics.eq_14_A_2
#print axioms LS.AssetPricingEmpirics.eq_14_A_3
#print axioms LS.AssetPricingEmpirics.riesz_book_proof
#print axioms LS.AssetPricingEmpirics.riesz_printed_counterexample
#print axioms LS.AssetPricingEmpirics.riesz_remark
#print axioms LS.AssetPricingEmpirics.riesz_remark_many
#print axioms LS.AssetPricingEmpirics.appB_ts_deriv_now
#print axioms LS.AssetPricingEmpirics.appB_ts_deriv_next
#print axioms LS.AssetPricingEmpirics.appB_ts_sdf
#print axioms LS.AssetPricingEmpirics.appB_rs_deriv_next
#print axioms LS.AssetPricingEmpirics.appB_rs_sdf
#print axioms LS.AssetPricingEmpirics.bz_dot_mulVec
#print axioms LS.AssetPricingEmpirics.bz_norm_sq
#print axioms LS.AssetPricingEmpirics.eq_14_C_2
#print axioms LS.AssetPricingEmpirics.bz_mapping
#print axioms LS.AssetPricingEmpirics.bz_S
#print axioms LS.AssetPricingEmpirics.bz_path
#print axioms LS.AssetPricingEmpirics.bz_path_eq
#print axioms LS.AssetPricingEmpirics.eq_14_C_3
#print axioms LS.AssetPricingEmpirics.bz_u
#print axioms LS.AssetPricingEmpirics.bz_sigma2
#print axioms LS.AssetPricingEmpirics.bz_u_sq
#print axioms LS.AssetPricingEmpirics.eq_14_C_4b
#print axioms LS.AssetPricingEmpirics.eq_14_C_4c
#print axioms LS.AssetPricingEmpirics.bz_W
#print axioms LS.AssetPricingEmpirics.eq_14_C_4
#print axioms LS.AssetPricingEmpirics.eq_14_C_5
#print axioms LS.AssetPricingEmpirics.bz_W_mean
#print axioms LS.AssetPricingEmpirics.bz_expected_logm
#print axioms LS.AssetPricingEmpirics.bz_expected_short_yield
#print axioms LS.AssetPricingEmpirics.eq_14_C_6
#print axioms LS.AssetPricingEmpirics.bz_short_yield_printed_counterexample
#print axioms LS.AssetPricingEmpirics.bz_mean_yield
#print axioms LS.AssetPricingEmpirics.bz_slope
#print axioms LS.AssetPricingEmpirics.bz_sigma2_two
#print axioms LS.AssetPricingEmpirics.bz_cov_affine
#print axioms LS.AssetPricingEmpirics.bz_logm_two
#print axioms LS.AssetPricingEmpirics.bz_cov_logm
#print axioms LS.AssetPricingEmpirics.eq_14_C_8
#print axioms LS.AssetPricingEmpirics.bz_upward_slope_neg_cov
#print axioms LS.AssetPricingEmpirics.bz_Ao
#print axioms LS.AssetPricingEmpirics.bz_X
#print axioms LS.AssetPricingEmpirics.bz_C
#print axioms LS.AssetPricingEmpirics.eq_14_C_7
#print axioms LS.AssetPricingEmpirics.bz_Ao_eigenvalue_one
#print axioms LS.AssetPricingEmpirics.bz_Az
#print axioms LS.AssetPricingEmpirics.bz_charpoly
#print axioms LS.AssetPricingEmpirics.bz_eigenvalues_lt_one
#print axioms LS.AssetPricingEmpirics.bz_phi_zeros
#print axioms LS.AssetPricingEmpirics.bz_theta_real_zeros
#print axioms LS.AssetPricingEmpirics.bz_state_label_printed
#print axioms LS.AssetPricingEmpirics.bz_arma_state
#print axioms LS.AssetPricingEmpirics.bz_Az_rows
#print axioms LS.AssetPricingEmpirics.ex142_integral_exp
#print axioms LS.AssetPricingEmpirics.ex142_q1
#print axioms LS.AssetPricingEmpirics.exercise_14_2_a
#print axioms LS.AssetPricingEmpirics.ex142_P
#print axioms LS.AssetPricingEmpirics.ex142_q2
#print axioms LS.AssetPricingEmpirics.exercise_14_2_b
#print axioms LS.AssetPricingEmpirics.ex142_q2_zero
#print axioms LS.AssetPricingEmpirics.ex142_q2_one
#print axioms LS.AssetPricingEmpirics.exercise_14_2_d
#print axioms LS.AssetPricingEmpirics.exercise_14_2_e
#print axioms LS.AssetPricingEmpirics.exercise_14_2_e_amplitude
#print axioms LS.AssetPricingEmpirics.exercise_14_2_e_permanence
#print axioms LS.AssetPricingEmpirics.exercise_14_3_stopped
#print axioms LS.AssetPricingEmpirics.exercise_14_3_stopped_sum
#print axioms LS.AssetPricingEmpirics.ex143_k
#print axioms LS.AssetPricingEmpirics.ex143_rpow
#print axioms LS.AssetPricingEmpirics.exercise_14_3_b
#print axioms LS.AssetPricingEmpirics.exercise_14_3_b_unique
#print axioms LS.AssetPricingEmpirics.ex143_k_sub
#print axioms LS.AssetPricingEmpirics.exercise_14_3_b_not_markov
#print axioms LS.AssetPricingEmpirics.exercise_14_3_c
#print axioms LS.AssetPricingEmpirics.exercise_14_3_c_rise
#print axioms LS.AssetPricingEmpirics.ex144_shock_mean
#print axioms LS.AssetPricingEmpirics.ex144_shock_variance
#print axioms LS.AssetPricingEmpirics.ex144_path
#print axioms LS.AssetPricingEmpirics.ex144_path_closed
#print axioms LS.AssetPricingEmpirics.exercise_14_4_b
#print axioms LS.AssetPricingEmpirics.ex144_b
#print axioms LS.AssetPricingEmpirics.exercise_14_4_b_yield
#print axioms LS.AssetPricingEmpirics.ex144_b_eq
#print axioms LS.AssetPricingEmpirics.ex144_avg_strictAnti
#print axioms LS.AssetPricingEmpirics.ex144_b_sq_strictAnti
#print axioms LS.AssetPricingEmpirics.exercise_14_4_c
#print axioms LS.AssetPricingEmpirics.exercise_14_4_d
#print axioms LS.AssetPricingEmpirics.exercise_14_4_e
#print axioms LS.AssetPricingEmpirics.exercise_14_4_f
#print axioms LS.AssetPricingEmpirics.exercise_14_5_a
#print axioms LS.AssetPricingEmpirics.exercise_14_5_b
#print axioms LS.AssetPricingEmpirics.exercise_14_5_c_now
#print axioms LS.AssetPricingEmpirics.exercise_14_5_c_next
#print axioms LS.AssetPricingEmpirics.exercise_14_5_c_density
#print axioms LS.AssetPricingEmpirics.exercise_14_5_d
#print axioms LS.AssetPricingEmpirics.exercise_14_6_a
#print axioms LS.AssetPricingEmpirics.exercise_14_6_b
#print axioms LS.AssetPricingEmpirics.exercise_14_6_d
#print axioms LS.AssetPricingEmpirics.ex147_path
#print axioms LS.AssetPricingEmpirics.ex147_path_closed
#print axioms LS.AssetPricingEmpirics.ex147_moment
#print axioms LS.AssetPricingEmpirics.exercise_14_7_a_summable_iff
#print axioms LS.AssetPricingEmpirics.exercise_14_7_a
#print axioms LS.AssetPricingEmpirics.exercise_14_7_b
#print axioms LS.AssetPricingEmpirics.exercise_14_14
#print axioms LS.AssetPricingEmpirics.ex148_m
#print axioms LS.AssetPricingEmpirics.exercise_14_8_a
#print axioms LS.AssetPricingEmpirics.exercise_14_8_a_riskfree
#print axioms LS.AssetPricingEmpirics.exercise_14_8_b
#print axioms LS.AssetPricingEmpirics.ex148_homog_zero
#print axioms LS.AssetPricingEmpirics.ex148_pricing_unique
#print axioms LS.AssetPricingEmpirics.exercise_14_8_b_unique
#print axioms LS.AssetPricingEmpirics.exercise_14_8_c
#print axioms LS.AssetPricingEmpirics.ex148_D
#print axioms LS.AssetPricingEmpirics.ex148_det_pos
#print axioms LS.AssetPricingEmpirics.ex148_xL
#print axioms LS.AssetPricingEmpirics.ex148_xH
#print axioms LS.AssetPricingEmpirics.ex148_B
#print axioms LS.AssetPricingEmpirics.exercise_14_8_d
#print axioms LS.AssetPricingEmpirics.exercise_14_8_d_unique
#print axioms LS.AssetPricingEmpirics.exercise_14_8_e
#print axioms LS.AssetPricingEmpirics.exercise_14_8_f
#print axioms LS.AssetPricingEmpirics.exercise_14_9_a
#print axioms LS.AssetPricingEmpirics.exercise_14_9_b
#print axioms LS.AssetPricingEmpirics.exercise_14_9_c
#print axioms LS.AssetPricingEmpirics.exercise_14_9_d
#print axioms LS.AssetPricingEmpirics.ex149_z
#print axioms LS.AssetPricingEmpirics.ex149_c
#print axioms LS.AssetPricingEmpirics.ex149_z_closed
#print axioms LS.AssetPricingEmpirics.ex149_c_closed
#print axioms LS.AssetPricingEmpirics.ex149_moment
#print axioms LS.AssetPricingEmpirics.ex149_geom_bound
#print axioms LS.AssetPricingEmpirics.exercise_14_9_e
#print axioms LS.AssetPricingEmpirics.exercise_14_10_a
#print axioms LS.AssetPricingEmpirics.exercise_14_10_a_unique
#print axioms LS.AssetPricingEmpirics.exercise_14_10_b
#print axioms LS.AssetPricingEmpirics.ex1411_q1
#print axioms LS.AssetPricingEmpirics.exercise_14_11_b
#print axioms LS.AssetPricingEmpirics.exercise_14_11_c
#print axioms LS.AssetPricingEmpirics.exercise_14_11_c_vol
#print axioms LS.AssetPricingEmpirics.ex1411_q2
#print axioms LS.AssetPricingEmpirics.exercise_14_11_d
#print axioms LS.AssetPricingEmpirics.exercise_14_11_e
#print axioms LS.AssetPricingEmpirics.exercise_14_11_f_price
#print axioms LS.AssetPricingEmpirics.ex1411_filter
#print axioms LS.AssetPricingEmpirics.exercise_14_11_f_filter
#print axioms LS.AssetPricingEmpirics.exercise_14_12_conjugate
#print axioms LS.AssetPricingEmpirics.ex1412_mean
#print axioms LS.AssetPricingEmpirics.ex1412_mean_eq
#print axioms LS.AssetPricingEmpirics.ex1412_Sigma_strictAnti
#print axioms LS.AssetPricingEmpirics.exercise_14_12_a
#print axioms LS.AssetPricingEmpirics.exercise_14_12_b
#print axioms LS.AssetPricingEmpirics.ex1412_integral_affine
#print axioms LS.AssetPricingEmpirics.exercise_14_12_b_martingale
#print axioms LS.AssetPricingEmpirics.exercise_14_12_b_drift
#print axioms LS.AssetPricingEmpirics.ex1413_Omega
#print axioms LS.AssetPricingEmpirics.ex1413_cov
#print axioms LS.AssetPricingEmpirics.ex1413_K
#print axioms LS.AssetPricingEmpirics.ex1413_err
#print axioms LS.AssetPricingEmpirics.exercise_14_13_orth
#print axioms LS.AssetPricingEmpirics.exercise_14_13_riccati
#print axioms LS.AssetPricingEmpirics.exercise_14_13_a
#print axioms LS.AssetPricingEmpirics.exercise_14_15_a
#print axioms LS.AssetPricingEmpirics.exercise_14_15_b
#print axioms LS.AssetPricingEmpirics.exercise_14_15_c
#print axioms LS.AssetPricingEmpirics.exercise_14_15_d
#print axioms LS.AssetPricingEmpirics.exercise_14_15_e
#print axioms LS.AssetPricingEmpirics.exercise_14_16_a
#print axioms LS.AssetPricingEmpirics.exercise_14_16_a_differ
#print axioms LS.AssetPricingEmpirics.ex1416_Em
#print axioms LS.AssetPricingEmpirics.exercise_14_16_b
#print axioms LS.AssetPricingEmpirics.exercise_14_16_c
#print axioms LS.AssetPricingEmpirics.exercise_14_17_a
#print axioms LS.AssetPricingEmpirics.exercise_14_17_b
#print axioms LS.AssetPricingEmpirics.exercise_14_18_a
#print axioms LS.AssetPricingEmpirics.exercise_14_18_b
#print axioms LS.AssetPricingEmpirics.ex1419_hasLaw_of_mgf
#print axioms LS.AssetPricingEmpirics.exercise_14_19_a
#print axioms LS.AssetPricingEmpirics.exercise_14_19_b
#print axioms LS.AssetPricingEmpirics.exercise_14_19_c
#print axioms LS.AssetPricingEmpirics.exercise_14_19_d
#print axioms LS.AssetPricingEmpirics.exercise_14_19_e_twist
#print axioms LS.AssetPricingEmpirics.ex1419_mgf
#print axioms LS.AssetPricingEmpirics.ex1419_integral_mul_exp
#print axioms LS.AssetPricingEmpirics.exercise_14_19_e
#print axioms LS.AssetPricingEmpirics.ex1420_xi
#print axioms LS.AssetPricingEmpirics.exercise_14_20_a
#print axioms LS.AssetPricingEmpirics.ex1420_mgf
#print axioms LS.AssetPricingEmpirics.ex1420_aemeasurable
#print axioms LS.AssetPricingEmpirics.exercise_14_20_a_law
#print axioms LS.AssetPricingEmpirics.exercise_14_20_a_mean
#print axioms LS.AssetPricingEmpirics.exercise_14_20_b
#print axioms LS.AssetPricingEmpirics.exercise_14_20_c_variance
#print axioms LS.AssetPricingEmpirics.ex1420_gaussian_median
#print axioms LS.AssetPricingEmpirics.exercise_14_20_c_median
#print axioms LS.AssetPricingEmpirics.ex1420_lognormal_mode
#print axioms LS.AssetPricingEmpirics.exercise_14_20_c_skewness
#print axioms LS.AssetPricingEmpirics.exercise_14_20_d
#print axioms LS.AssetPricingEmpirics.exercise_14_21_b
#print axioms LS.AssetPricingEmpirics.exercise_14_21_c
#print axioms LS.AssetPricingEmpirics.exercise_14_21_c_pessimism
#print axioms LS.AssetPricingEmpirics.exercise_14_21_a
#print axioms LS.AssetPricingEmpirics.ex1422_hasLaw
#print axioms LS.AssetPricingEmpirics.exercise_14_22_a
#print axioms LS.AssetPricingEmpirics.exercise_14_22_b
#print axioms LS.AssetPricingEmpirics.exercise_14_22_c
#print axioms LS.AssetPricingEmpirics.exercise_14_22_d
#print axioms LS.AssetPricingEmpirics.exercise_14_22_e
#print axioms LS.AssetPricingEmpirics.exercise_14_22_de_mono
#print axioms LS.AssetPricingEmpirics.ex1422_det_value
#print axioms LS.AssetPricingEmpirics.exercise_14_22_f
#print axioms LS.AssetPricingEmpirics.exercise_14_22_g
#print axioms LS.AssetPricingEmpirics.exercise_14_22_h
#print axioms LS.AssetPricingEmpirics.ex1423_Q
#print axioms LS.AssetPricingEmpirics.exercise_14_23_printed_not_integrable
#print axioms LS.AssetPricingEmpirics.exercise_14_23_a
#print axioms LS.AssetPricingEmpirics.exercise_14_23_c
#print axioms LS.AssetPricingEmpirics.exercise_14_23_d
#print axioms LS.AssetPricingEmpirics.exercise_14_23_d_not_unique
#print axioms LS.AssetPricingEmpirics.exercise_14_23_e
#print axioms LS.AssetPricingEmpirics.ex1424_dot
#print axioms LS.AssetPricingEmpirics.exercise_14_24_a
#print axioms LS.AssetPricingEmpirics.exercise_14_24_b
#print axioms LS.AssetPricingEmpirics.exercise_14_24_d
