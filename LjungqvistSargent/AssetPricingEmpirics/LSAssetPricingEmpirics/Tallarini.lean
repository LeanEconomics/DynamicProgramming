/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Lognormal
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Mul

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
