/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Tallarini
import RecursiveUtility.AAVariational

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
