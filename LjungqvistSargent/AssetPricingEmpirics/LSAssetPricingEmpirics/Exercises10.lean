/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Exercises9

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
