/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import RecursiveUtility.PAGaussianShocks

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
