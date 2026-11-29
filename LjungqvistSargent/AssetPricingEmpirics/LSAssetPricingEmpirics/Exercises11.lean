/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Exercises3
import LSAssetPricingEmpirics.Exercises7
import LSAssetPricingEmpirics.Exercises9
import LSAssetPricingEmpirics.Tallarini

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
