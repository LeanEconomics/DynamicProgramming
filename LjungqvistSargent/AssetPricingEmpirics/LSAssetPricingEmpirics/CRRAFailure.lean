/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Lognormal
import Mathlib.Probability.Moments.MGFAnalytic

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
