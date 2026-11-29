/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.Exercises1

/-!
# Exercises 2.16–2.30

Ljungqvist and Sargent (LS), Chapter 2 exercises, pp. 93–104: the analytic parts.

* 2.16: `EI_{it} = πᵢ` (`exercise_2_16_a`) and the LLN for indicators (`exercise_2_16_b`).
* 2.17 (lake model): the unique stationary distribution (`exercise_2_17_a`), ergodic
  (`exercise_2_17_a_ergodic`); `u = 5/6` (`exercise_2_17_b`); the joint distribution `g_{ij}`
  (`exercise_2_17_c`); the method-of-moments identities (`exercise_2_17_e`); the maximum
  likelihood estimator (`exercise_2_17_f`), which coincides with method of moments
  (`exercise_2_17_g`).
* 2.18 (absorbing random walk): stationary distributions (`exercise_2_18_a`), ergodic iff
  degenerate (`exercise_2_18_b`), invariant functions (`exercise_2_18_b_invariant`),
  `E[y_{t+1}|x_t] = y_t` (`exercise_2_18_c`), absorption at 1 or 4 with probabilities
  `(4 − Ey₀)/3`, `(Ey₀ − 1)/3` (`exercise_2_18_e`).
* 2.19: `Σ_t = 100/(t + 1)`, `IQ_t` is the average of `100, y₀, …, y_{t−1}` (`exercise_2_19_a`,
  `exercise_2_19_a_IQ`), `Σ_t → 0` (`exercise_2_19_c`).
* 2.20: the steady state `Σ = (1 + √3)/2`, gain `(√3 − 1)/2` (`exercise_2_20_a`); `A − KG = 2 − √3`
  is stable (`exercise_2_20_b`); the infinite-order VAR (`exercise_2_20_c`, via `ex_lag_unique`).
* 2.21: impulse responses `I, GK, GAK, …` (`exercise_2_21`).
* 2.22: (a) uncorrelated and correlated examples (`exercise_2_22_a`); (b) the error recursion
  (`exercise_2_22_b_error`), the gain by completing the square (`exercise_2_22_b`) and the
  Riccati form (`exercise_2_22_b_riccati`).
* 2.23: `Q_t = E_{t−1}a/(2b)` (`exercise_2_23_a`), `E_{t−1}p_t = m_t/2` and the belief variance
  `Σ_t → 0` (`exercise_2_23_d`).
* 2.24: the stationary `(ẑ₀, Σ₀) = (0, 100/19)` (`exercise_2_24_d`) and the steady-state filter
  (`exercise_2_24_f`).
* 2.25: (a) is `eq_2_12_21`, `eq_2_12_23`, `eq_2_12_24`; the gains `K = (√5 − 1)/2` and
  `K = 2√2 − 2` for (b), (c) (`exercise_2_25_b`, `exercise_2_25_c`).
* 2.26: the information-form update (`exercise_2_26_a`), the precision after `2k` tests
  (`exercise_2_26_a_precision`) and its divergence in every direction (`exercise_2_26_c`).
* 2.27: the rules (`exercise_2_27_a`), cointegration (`exercise_2_27_b`), the closed loans
  economy (`exercise_2_27_d`), the corrected discount factors (`exercise_2_27_e`,
  `exercise_2_27_e_printed_false`), `E_tm = β` (`exercise_2_27_f`).
* 2.28: the state space (`exercise_2_28_b`), matching autocovariances with `var a = 4`
  (`exercise_2_28_c`), the AR(∞) (`exercise_2_28_d`), `ε_t` from future `y` (`exercise_2_28_f`).
* 2.29: (a), (b) `µ_t = Px_t` with `P = R + A'PA` (`exercise_2_29_a`, `exercise_2_29_b`), the
  forward iteration (`exercise_2_29_forward`), the printed (2) is false
  (`exercise_2_29_printed_false`), (d) (`exercise_2_29_d`).
* 2.30: (b) (`exercise_2_30_b`), (c) (`exercise_2_30_c`), (d)–(e) (`ex30_IsMPE`,
  `exercise_2_30_mpe_instance`), (g) (`exercise_2_30_g`), (f), (j): with `δ = 1` an MPE solves
  the Riccati equation of the time-0 optimum (`exercise_2_30_j`).

**Departures.** 2.17(d) (frequency limits of pairs) and (h) (asymptotic covariance), 2.18(e) in
its almost-sure form (proved for the distributions), 2.20's printed decimal, 2.23(b), (e),
2.24(a), (b), (e), 2.26(c) in the form `Σ_t → 0` (proved as divergence of the posterior
precision in every direction), 2.28(a), (e), 2.29(e), 2.30(h)–(i) are not formalised; see the
source map.
-/

namespace LS.TimeSeries

open Matrix Filter Topology MeasureTheory
open SargentStachurski.MarkovDynamics

/-! ### Bounded solutions of first-order equations (used in 2.20 and 2.28) -/

/-- For `|λ| < 1`, the bounded solution of `x_t = λx_{t−1} + u_t` is the distributed lag. -/
theorem ex_lag_unique {lam B Bx : ℝ} (hl : |lam| < 1) (hl0 : lam ≠ 0) {u x : ℤ → ℝ}
    (hu : ∀ t, |u t| ≤ B) (hx : ∀ t, |x t| ≤ Bx) (h : ∀ t, x t = lam * x (t - 1) + u t) :
    x = de_lag lam u := by
  have hd := de_bounded_unique (lam := lam) (d := fun t => x t - de_lag lam u t)
    (by intro h1; rw [h1] at hl; exact lt_irrefl _ hl) (B := Bx + B * (1 - |lam|)⁻¹)
    (fun t => by
      have e := eq_2_A_2 hl hl0 hu 0 t
      simp only [zero_mul, add_zero] at e
      rw [h t]; linarith)
    (fun t => (abs_sub _ _).trans (add_le_add (hx t) (de_lag_bound hl hu t)))
  funext t
  have := congrFun hd t
  simp only [Pi.zero_apply] at this
  linarith

/-- For `|λ| > 1`, the bounded solution of `x_t = λx_{t−1} + u_t` is the distributed lead. -/
theorem ex_lead_unique {lam B Bx : ℝ} (hl : 1 < |lam|) {u x : ℤ → ℝ}
    (hu : ∀ t, |u t| ≤ B) (hx : ∀ t, |x t| ≤ Bx) (h : ∀ t, x t = lam * x (t - 1) + u t) :
    x = de_lead lam u := by
  have hl0 : lam ≠ 0 := by intro h0; rw [h0, abs_zero] at hl; linarith
  have hi : |lam⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl
  have hlb : ∀ t, |de_lead lam u t| ≤ B * (1 - |lam⁻¹|)⁻¹ * |lam⁻¹| := by
    intro t
    have hg := ((hasSum_geometric_of_lt_one (abs_nonneg _) hi).mul_left B).mul_right |lam⁻¹|
    rw [de_lead, abs_neg, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hg fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ]
    have := hu (t + j + 1)
    have h0 : 0 ≤ |lam⁻¹| ^ j := by positivity
    nlinarith [abs_nonneg lam⁻¹, mul_nonneg h0 (abs_nonneg lam⁻¹)]
  have hd := de_bounded_unique (lam := lam) (d := fun t => x t - de_lead lam u t)
    (by intro h1; rw [h1] at hl; exact lt_irrefl _ hl)
    (B := Bx + B * (1 - |lam⁻¹|)⁻¹ * |lam⁻¹|)
    (fun t => by
      have e := eq_2_A_5 hl hu 0 t
      simp only [zero_mul, add_zero] at e
      rw [h t]; linarith)
    (fun t => (abs_sub _ _).trans (add_le_add (hx t) (hlb t)))
  funext t
  have := congrFun hd t
  simp only [Pi.zero_apply] at this
  linarith

/-! ### Exercise 2.16 -/

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, Exercise 2.16(a), p. 93: started from the stationary `π`, `EI_{it} = πᵢ` for all `t`. -/
theorem exercise_2_16_a {P : Matrix S S ℝ} {π : S → ℝ} (hπ : chain_IsStationary P π)
    (i : S) (t : ℕ) : chain_dist P π t i = π i := by
  have : chain_dist P π t = π := by
    induction t with
    | zero => simp [chain_dist]
    | succ t ih =>
      simp only [chain_dist] at ih ⊢
      rw [pow_succ, ← vecMul_vecMul, ih, hπ.2]
  rw [this]

/-- LS, Exercise 2.16(b), p. 94: for an ergodic stationary `π`, `T⁻¹Σ_t I_{it} → πᵢ` almost
surely (`theorem_2_2_5` with `y = eᵢ`). -/
theorem exercise_2_16_b [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ}
    (hP : IsMarkov P) [ProbabilityTheory.IsMarkovKernel (lln_kernel P)]
    {ψ : S → ℝ} (hψ : chain_IsStationary P ψ) (herg : erg_IsErgodic P ψ) (i j : S)
    (hj : 0 < ψ j) :
    ∀ᵐ ω ∂Miao.ErgodicTheory.pathKernel (lln_kernel P) j,
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (Pi.single i 1 : S → ℝ) (ω (t + 1)))
        atTop (𝓝 (ψ i)) := by
  have h := theorem_2_2_5 hP hψ herg (Pi.single i 1) j hj
  have e : ∑ l, ψ l * (Pi.single i 1 : S → ℝ) l = ψ i := by
    simp [Pi.single_apply]
  rw [e] at h
  exact h

/-! ### Exercise 2.17: the lake model -/

/-- The lake-model chain: state 0 unemployed, state 1 employed. -/
noncomputable def ex17_P (lam δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - lam, lam; δ, 1 - δ]

/-- LS, Exercise 2.17(a), p. 94: for `λ, δ ∈ (0, 1)` the unique stationary distribution is
`(δ/(λ + δ), λ/(λ + δ))`. -/
theorem exercise_2_17_a {lam δ : ℝ} (hl : 0 < lam) (hd : 0 < δ) (ψ : Fin 2 → ℝ) :
    chain_IsStationary (ex17_P lam δ) ψ ↔ ψ = ![δ / (lam + δ), lam / (lam + δ)] := by
  have hs : lam + δ ≠ 0 := by linarith
  constructor
  · rintro ⟨hdist, he⟩
    have h0 := congrFun he 0
    have h1 := hdist.sum_eq_one
    simp [ex17_P, vecMul, dotProduct, Fin.sum_univ_two] at h0
    simp only [Fin.sum_univ_two] at h1
    funext j
    fin_cases j <;> simp <;> field_simp <;> nlinarith
  · rintro rfl
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, cons_val_zero,
        cons_val_one] <;> positivity
    · simp [Fin.sum_univ_two]; field_simp; ring
    · funext j
      fin_cases j <;> simp [ex17_P, vecMul, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- LS, Exercise 2.17(a), p. 94: the chain is ergodic under its stationary distribution. -/
theorem exercise_2_17_a_ergodic {lam δ : ℝ} (hl : 0 < lam) (hd : 0 < δ) :
    erg_IsErgodic (ex17_P lam δ) ![δ / (lam + δ), lam / (lam + δ)] := by
  intro y hy i j _ _
  have h01 : y 1 = y 0 := hy 0 1 (by simp only [cons_val_zero]; positivity) (by simp [ex17_P, hl])
  fin_cases i <;> fin_cases j <;> simp [h01]

/-- LS, Exercise 2.17(b), p. 94: for `λ = .05`, `δ = .25` the stationary distribution is
`(5/6, 1/6)`: an infinitely lived worker spends a fraction `5/6` of his life unemployed. -/
theorem exercise_2_17_b :
    (![1 / 4 / (1 / 20 + 1 / 4), 1 / 20 / (1 / 20 + 1 / 4)] : Fin 2 → ℝ) = ![5 / 6, 1 / 6] := by
  funext j; fin_cases j <;> norm_num

/-- LS, Exercise 2.17(c), p. 94: `g_{ij} = Prob(x_t = eᵢ, x_{t−1} = eⱼ) = πⱼP_{ji}`. -/
noncomputable def ex17_g (lam δ : ℝ) (i j : Fin 2) : ℝ :=
  ![δ / (lam + δ), lam / (lam + δ)] j * ex17_P lam δ j i

/-- LS, Exercise 2.17(c), p. 94: the joint distribution `g` sums to one and has the stationary
distribution as both marginals. -/
theorem exercise_2_17_c {lam δ : ℝ} (hl : 0 < lam) (hd : 0 < δ) :
    ∑ i, ∑ j, ex17_g lam δ i j = 1 ∧
    ∀ i, ∑ j, ex17_g lam δ i j = ![δ / (lam + δ), lam / (lam + δ)] i := by
  have hs : lam + δ ≠ 0 := by linarith
  have hst := ((exercise_2_17_a hl hd _).2 rfl).2
  refine ⟨?_, fun i => ?_⟩
  · simp [ex17_g, ex17_P, Fin.sum_univ_two]; field_simp; ring
  · have := congrFun hst i
    simp only [vecMul, dotProduct] at this
    rw [← this]; rfl

/-- LS, Exercise 2.17(e), p. 94: method of moments: `λ = g₁₀/(g₀₀ + g₁₀)` and
`δ = g₀₁/(g₀₁ + g₁₁)`. -/
theorem exercise_2_17_e {lam δ : ℝ} (hl : 0 < lam) (hd : 0 < δ) :
    ex17_g lam δ 1 0 / (ex17_g lam δ 0 0 + ex17_g lam δ 1 0) = lam ∧
    ex17_g lam δ 0 1 / (ex17_g lam δ 0 1 + ex17_g lam δ 1 1) = δ := by
  have hs : lam + δ ≠ 0 := by linarith
  refine ⟨?_, ?_⟩ <;> simp [ex17_g, ex17_P] <;> field_simp <;> ring

/-- LS, Exercise 2.17(f), p. 95: with `a` stays in unemployment and `b` exits, the likelihood
`(1 − λ)ᵃλᵇ` (by `chain_lik_multinomial`) is maximised at `λ̂ = b/(a + b)`; likewise `δ̂`. -/
theorem exercise_2_17_f {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hl0 : 0 < lam) (hl1 : lam < 1) :
    a * Real.log (1 - lam) + b * Real.log lam ≤
      a * Real.log (1 - b / (a + b)) + b * Real.log (b / (a + b)) := by
  have hab : 0 < a + b := by linarith
  have h1 : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
  rw [h1]
  have e1 := Real.log_le_sub_one_of_pos (x := (1 - lam) / (a / (a + b)))
    (div_pos (by linarith) (div_pos ha hab))
  have e2 := Real.log_le_sub_one_of_pos (x := lam / (b / (a + b))) (div_pos hl0 (div_pos hb hab))
  rw [Real.log_div (by linarith) (by positivity)] at e1
  rw [Real.log_div (by linarith) (by positivity)] at e2
  have k1 : a * ((1 - lam) / (a / (a + b)) - 1) + b * (lam / (b / (a + b)) - 1) = 0 := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left e1 ha.le, mul_le_mul_of_nonneg_left e2 hb.le]

/-- LS, Exercise 2.17(g), p. 95: the ML estimator `b/(a + b)` is the method-of-moments
estimator `ĝ₁₀/(ĝ₀₀ + ĝ₁₀)` evaluated at the sample frequencies `ĝ = counts/T`. -/
theorem exercise_2_17_g {a b T : ℝ} (hT : 0 < T) (hab : 0 < a + b) :
    (b / T) / (a / T + b / T) = b / (a + b) := by
  field_simp

/-! ### Exercise 2.18: an absorbing random walk -/

/-- The chain of Exercise 2.18. -/
noncomputable def ex18_P : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 1 / 2, 0, 1 / 2, 0; 0, 1 / 2, 0, 1 / 2; 0, 0, 0, 1]

theorem ex18_isMarkov : IsMarkov ex18_P := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ex18_P]
  · fin_cases i <;> norm_num [ex18_P, Fin.sum_univ_four]

theorem ex18_step (ψ : Fin 4 → ℝ) :
    ψ ᵥ* ex18_P = ![ψ 0 + ψ 1 / 2, ψ 2 / 2, ψ 1 / 2, ψ 2 / 2 + ψ 3] := by
  funext j
  fin_cases j <;> simp [ex18_P, vecMul, dotProduct, Fin.sum_univ_four] <;> ring

/-- LS, Exercise 2.18(a), p. 95: the stationary distributions are `[α, 0, 0, 1 − α]`. -/
theorem exercise_2_18_a (ψ : Fin 4 → ℝ) :
    chain_IsStationary ex18_P ψ ↔ ∃ α ∈ Set.Icc (0 : ℝ) 1, ψ = ![α, 0, 0, 1 - α] := by
  constructor
  · rintro ⟨hd, he⟩
    rw [ex18_step] at he
    have h1 := congrFun he 1
    have h2 := congrFun he 2
    have hs := hd.sum_eq_one
    have hn0 := hd.nonneg 0
    have hn3 := hd.nonneg 3
    simp at h1 h2
    simp only [Fin.sum_univ_four] at hs
    refine ⟨ψ 0, ⟨hn0, by linarith⟩, ?_⟩
    funext j
    fin_cases j <;> simp <;> linarith
  · rintro ⟨α, ⟨h0, h1⟩, rfl⟩
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
    · rw [ex18_step]; funext j; fin_cases j <;> simp

/-- LS, Exercise 2.18(b), p. 95: the chain is ergodic under `[α, 0, 0, 1 − α]` iff `α ∈ {0, 1}`. -/
theorem exercise_2_18_b {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    erg_IsErgodic ex18_P ![α, 0, 0, 1 - α] ↔ α = 0 ∨ α = 1 := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    have hpos : 0 < α := lt_of_le_of_ne h0 (Ne.symm hc.1)
    have hlt : α < 1 := lt_of_le_of_ne h1 hc.2
    have hinv : erg_IsInvariantFn ex18_P ![α, 0, 0, 1 - α] ![0, 0, 0, 1] := by
      intro i j hi hP
      fin_cases i <;> fin_cases j <;> simp [ex18_P] at hP hi ⊢
    have := h _ hinv 0 3 (by simp; linarith) (by simp; linarith)
    simp at this
  · rintro (rfl | rfl)
    · intro y _ i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
    · intro y _ i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢

/-- LS, Exercise 2.18(b), p. 95: the invariant functions `Py = y` are the vectors with
`y₂ = (2y₁ + y₄)/3`, `y₃ = (y₁ + 2y₄)/3`: the span of `(1, 1, 1, 1)` and `(1, 2, 3, 4)`. -/
theorem exercise_2_18_b_invariant (y : Fin 4 → ℝ) :
    ex18_P *ᵥ y = y ↔ y 1 = (2 * y 0 + y 3) / 3 ∧ y 2 = (y 0 + 2 * y 3) / 3 := by
  constructor
  · intro h
    have a1 := congrFun h 1
    have a2 := congrFun h 2
    simp [ex18_P, mulVec, dotProduct, Fin.sum_univ_four] at a1 a2
    constructor <;> linarith
  · rintro ⟨a1, a2⟩
    funext i
    fin_cases i <;> simp [ex18_P, mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

/-- LS, Exercise 2.18(c)–(d), p. 95: `E[y_{t+1}|x_t] = Py = y`: `y = (1, 2, 3, 4)` satisfies
(2.2.12), so it is a (nonconstant) invariant function; Theorem 2.2.4 is not contradicted, since
every stationary distribution lives on the absorbing states, where `y` is constant. -/
theorem exercise_2_18_c : ex18_P *ᵥ ![1, 2, 3, 4] = ![1, 2, 3, 4] :=
  (exercise_2_18_b_invariant _).2 ⟨by norm_num, by norm_num⟩

/-- LS, Exercise 2.18(e), p. 95: from any initial distribution, the mass on the interior
states halves every period while `Ey_t = Ey₀`; hence `y_t` is absorbed at `4` with probability
`(Ey₀ − 1)/3` and at `1` with probability `(4 − Ey₀)/3`. -/
theorem exercise_2_18_e {ψ0 : Fin 4 → ℝ} (hψ : IsDistribution ψ0) :
    (∀ t, chain_dist ex18_P ψ0 t 1 + chain_dist ex18_P ψ0 t 2 = (1 / 2) ^ t * (ψ0 1 + ψ0 2)) ∧
    Tendsto (fun t => chain_dist ex18_P ψ0 t 3) atTop
      (𝓝 ((ψ0 ⬝ᵥ ![1, 2, 3, 4] - 1) / 3)) ∧
    Tendsto (fun t => chain_dist ex18_P ψ0 t 0) atTop
      (𝓝 ((4 - ψ0 ⬝ᵥ ![1, 2, 3, 4]) / 3)) := by
  set d := chain_dist ex18_P ψ0 with hd
  have hrec : ∀ t, d (t + 1) = d t ᵥ* ex18_P := fun t => by
    simp only [hd, chain_dist, pow_succ, vecMul_vecMul]
  have hdist : ∀ t, IsDistribution (d t) := chain_dist_isDistribution ⟨ex18_isMarkov, hψ⟩
  have hint : ∀ t, d t 1 + d t 2 = (1 / 2) ^ t * (ψ0 1 + ψ0 2) := by
    intro t
    induction t with
    | zero => simp [hd, chain_dist]
    | succ t ih =>
      rw [hrec, ex18_step, show (1 / 2 : ℝ) ^ (t + 1) * (ψ0 1 + ψ0 2) =
        1 / 2 * ((1 / 2) ^ t * (ψ0 1 + ψ0 2)) by ring, ← ih]
      simp
      ring
  have hmean : ∀ t, d t 1 + 2 * d t 2 + 3 * d t 3 + 1 = ψ0 ⬝ᵥ ![1, 2, 3, 4] := by
    intro t
    have hs := (hdist t).sum_eq_one
    simp only [Fin.sum_univ_four] at hs
    induction t with
    | zero =>
      simp [hd, chain_dist, dotProduct, Fin.sum_univ_four] at hs ⊢; linarith
    | succ t ih =>
      have hs' := (hdist t).sum_eq_one
      simp only [Fin.sum_univ_four] at hs'
      rw [← ih hs', hrec, ex18_step]; simp; linarith
  have hgeo : Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t * (ψ0 1 + ψ0 2)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (ψ0 1 + ψ0 2)
    rwa [zero_mul] at this
  have h1 : Tendsto (fun t => d t 1) atTop (𝓝 0) :=
    squeeze_zero (fun t => (hdist t).nonneg 1)
      (fun t => by rw [← hint t]; linarith [(hdist t).nonneg 2]) hgeo
  have h2 : Tendsto (fun t => d t 2) atTop (𝓝 0) :=
    squeeze_zero (fun t => (hdist t).nonneg 2)
      (fun t => by rw [← hint t]; linarith [(hdist t).nonneg 1]) hgeo
  have e3 : ∀ t, d t 3 = (ψ0 ⬝ᵥ ![1, 2, 3, 4] - 1 - d t 1 - 2 * d t 2) / 3 := fun t => by
    rw [← hmean t]; ring
  have h3 : Tendsto (fun t => d t 3) atTop (𝓝 ((ψ0 ⬝ᵥ ![1, 2, 3, 4] - 1) / 3)) := by
    have := (((tendsto_const_nhds (x := ψ0 ⬝ᵥ ![1, 2, 3, 4] - 1)).sub h1).sub
      (h2.const_mul 2)).div_const 3
    simp only [sub_zero, mul_zero] at this
    exact this.congr fun t => (e3 t).symm
  refine ⟨hint, h3, ?_⟩
  have e0 : ∀ t, d t 0 = 1 - d t 1 - d t 2 - d t 3 := fun t => by
    have hs := (hdist t).sum_eq_one
    simp only [Fin.sum_univ_four] at hs
    linarith
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1 |>.sub h2).sub h3
  refine (this.congr fun t => (e0 t).symm).trans (le_of_eq ?_)
  congr 1; ring

/-! ### Exercises 2.19 and 2.20 -/

/-- LS, Exercise 2.19(a), p. 95: with prior variance `100` and noise variance `100`,
`E(IQ_t − θ)² = Σ_t = 100/(t + 1)` and the Kalman gain is `Σ_t/(Σ_t + 100) = 1/(t + 2)`. -/
theorem exercise_2_19_a (t : ℕ) :
    jov_Sigma 100 100 t = 100 / (t + 1) ∧
    jov_Sigma 100 100 t / (jov_Sigma 100 100 t + 100) = 1 / (t + 2) := by
  have h : jov_Sigma 100 100 t = 100 / (t + 1) := by
    rw [jov_closed (by norm_num) (by norm_num)]; field_simp; ring
  refine ⟨h, ?_⟩
  rw [h]; field_simp; ring

/-- LS, Exercise 2.19(a), p. 95: the recursion `IQ_{t+1} = IQ_t + (y_t − IQ_t)/(t + 2)`. -/
noncomputable def ex19_IQ (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 100
  | t + 1 => ex19_IQ y t + 1 / (t + 2) * (y t - ex19_IQ y t)

/-- LS, Exercise 2.19(a), p. 95: `IQ_t = (100 + Σ_{s<t} y_s)/(t + 1)`, the average of the prior
mean and the scores. -/
theorem exercise_2_19_a_IQ (y : ℕ → ℝ) (t : ℕ) :
    ex19_IQ y t = (100 + ∑ s ∈ Finset.range t, y s) / (t + 1) := by
  induction t with
  | zero => simp [ex19_IQ]
  | succ t ih =>
    rw [ex19_IQ, ih, Finset.sum_range_succ]
    push_cast
    field_simp
    ring

/-- LS, Exercise 2.19(c), p. 96: `E(IQ_t − θ)² → 0`. -/
theorem exercise_2_19_c : Tendsto (jov_Sigma 100 100) atTop (𝓝 0) :=
  (jov_tendsto_zero (by norm_num) (by norm_num)).2

/-- LS, Exercise 2.20(a), p. 96: for `x_{t+1} = x_t + w_{t+1}`, `y_t = (1, 1)'x_t + v_t`, `R = I`,
the Riccati map is `Σ ↦ Σ + 1 − 2Σ²/(2Σ + 1) = (3Σ + 1)/(2Σ + 1)`; its positive fixed point is
`Σ = (1 + √3)/2` (`≈ 1.36602540378444`); the gain is `K = k(1, 1)` with `k(2Σ + 1) = Σ`,
`k = (√3 − 1)/2`, and `E[x_t|y^{t−1}] = x̂_t` with
`x̂_{t+1} = x̂_t + k(y_{1t} + y_{2t} − 2x̂_t)`. -/
theorem exercise_2_20_a :
    let s := (1 + Real.sqrt 3) / 2
    (∀ x : ℝ, 0 ≤ x → x + 1 - 2 * x ^ 2 / (2 * x + 1) = (3 * x + 1) / (2 * x + 1)) ∧
    0 < s ∧ (3 * s + 1) / (2 * s + 1) = s ∧
    (Real.sqrt 3 - 1) / 2 * (2 * s + 1) = s := by
  intro s
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : 0 < s := by positivity
  refine ⟨fun x hx => ?_, hs, ?_, ?_⟩
  · have : 2 * x + 1 ≠ 0 := by linarith
    field_simp; ring
  · have : 2 * s + 1 ≠ 0 := by linarith
    rw [div_eq_iff this]
    simp only [s]; nlinarith [h3]
  · simp only [s]; nlinarith [h3]

/-- LS, Exercise 2.20(b), p. 96: `A − KG = 1 − 2k = 2 − √3 ∈ (0, 1)`: the closed loop is stable
(proved, not checked numerically). -/
theorem exercise_2_20_b :
    1 - 2 * ((Real.sqrt 3 - 1) / 2) = 2 - Real.sqrt 3 ∧ 0 < 2 - Real.sqrt 3 ∧
      2 - Real.sqrt 3 < 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨by ring, by nlinarith, by nlinarith⟩

/-- LS, Exercise 2.20(c), p. 96: the bounded `x̂` with
`x̂_{t+1} = (2 − √3)x̂_t + k(y_{1t} + y_{2t})`
is `x̂_{t+1} = Σⱼ(2 − √3)ʲk(y_{1,t−j} + y_{2,t−j})`, so `y_t = (1, 1)'x̂_t + a_t` is the
infinite-order VAR `y_t = Σⱼ (1, 1)'(2 − √3)ʲk(1, 1)y_{t−1−j} + a_t`. -/
theorem exercise_2_20_c {B Bx : ℝ} {u xh : ℤ → ℝ} (hu : ∀ t, |u t| ≤ B)
    (hx : ∀ t, |xh t| ≤ Bx) (h : ∀ t, xh (t + 1) = (2 - Real.sqrt 3) * xh t + u t) (t : ℤ) :
    xh (t + 1) = de_lag (2 - Real.sqrt 3) u t := by
  obtain ⟨-, hp, hl⟩ := exercise_2_20_b
  have hlam : |2 - Real.sqrt 3| < 1 := by rw [abs_of_pos hp]; exact hl
  have := ex_lag_unique hlam hp.ne' hu (x := fun t => xh (t + 1)) (fun t => hx _)
    (fun t => by simp only [sub_add_cancel]; exact h t)
  exact congrFun this t

/-! ### Exercises 2.21 and 2.22 -/

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- LS, Exercise 2.21, p. 96: impulse responses of (2.9.1) `x̂_{t+1} = Ax̂_t + Ka_t`,
`y_t = Gx̂_t + a_t`: to a one-time innovation `a₀ = e` (from `x̂₀ = 0`), `y₀ = e` and
`y_{j+1} = GAʲKe`. -/
theorem exercise_2_21 (A : Matrix n n ℝ) (K : Matrix n m ℝ) (G : Matrix m n ℝ) (e : m → ℝ)
    {xh : ℕ → n → ℝ} {a : ℕ → m → ℝ} (hx0 : xh 0 = 0) (ha0 : a 0 = e)
    (ha : ∀ s, a (s + 1) = 0) (hx : ∀ s, xh (s + 1) = A *ᵥ xh s + K *ᵥ a s) (j : ℕ) :
    G *ᵥ xh 0 + a 0 = e ∧ G *ᵥ xh (j + 1) + a (j + 1) = G *ᵥ (A ^ j *ᵥ (K *ᵥ e)) := by
  have hxj : ∀ j, xh (j + 1) = A ^ j *ᵥ (K *ᵥ e) := by
    intro j
    induction j with
    | zero => rw [hx, hx0, ha0]; simp
    | succ j ih => rw [hx, ih, ha, mulVec_zero, add_zero, mulVec_mulVec, ← pow_succ']
  refine ⟨by rw [hx0, ha0]; simp, ?_⟩
  rw [hxj, ha, add_zero]

/-- LS, Exercise 2.22(a), p. 97: with `w = (w₁, w₂)`, `C = (1, 0)` and `D = (0, 1)`,
`CD' = 0` (uncorrelated); with `C = D = 1`, `CD' = 1` (correlated). -/
theorem exercise_2_22_a :
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ = 0 ∧
    (!![1] : Matrix (Fin 1) (Fin 1) ℝ) * (!![1] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply] at this

omit [DecidableEq n] [DecidableEq m] in
/-- LS, Exercise 2.22(b), p. 97: with `x̂_{t+1} = Ax̂_t + Ka_{t+1}` and
`a_{t+1} = y_{t+1} − Gx̂_t = G(x_t − x̂_t) + Dw_{t+1}`, the error is
`x_{t+1} − x̂_{t+1} = (A − KG)(x_t − x̂_t) + (C − KD)w_{t+1}`. -/
theorem exercise_2_22_b_error {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) (D : Matrix m p ℝ) (K : Matrix n m ℝ) (x xh : n → ℝ) (w : p → ℝ) :
    (A *ᵥ x + C *ᵥ w) - (A *ᵥ xh + K *ᵥ (G *ᵥ (x - xh) + D *ᵥ w)) =
      (A - K * G) *ᵥ (x - xh) + (C - K * D) *ᵥ w := by
  simp only [sub_mulVec, mulVec_add, mulVec_sub, ← mulVec_mulVec]
  abel

/-- LS, Exercise 2.22(b), p. 97: `(A − KG)Σ(A − KG)' + (C − KD)(C − KD)'`. -/
def ex22_joseph {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    (D : Matrix m p ℝ) (S : Matrix n n ℝ) (K : Matrix n m ℝ) : Matrix n n ℝ :=
  (A - K * G) * S * (A - K * G)ᵀ + (C - K * D) * (C - K * D)ᵀ

omit [DecidableEq n] in
/-- LS, Exercise 2.22(b), p. 97: with `Ω = DD' + GΣG'` (the innovation covariance `Ea a'`) and
`V = CD' + AΣG'`, for every gain `K`,
`(A − KG)Σ(A − KG)' + (C − KD)(C − KD)' = AΣA' + CC' − VΩ⁻¹V' + (K − VΩ⁻¹)Ω(K − VΩ⁻¹)'`:
the error covariance is minimised by `K_t = (CD' + AΣG')(DD' + GΣG')⁻¹`. -/
theorem exercise_2_22_b {p : Type*} [Fintype p] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m p ℝ} {S : Matrix n n ℝ} (hS : Sᵀ = S)
    (hOm : IsUnit (D * Dᵀ + G * S * Gᵀ).det) (K : Matrix n m ℝ) :
    ex22_joseph A C G D S K = A * S * Aᵀ + C * Cᵀ -
      (C * Dᵀ + A * S * Gᵀ) * (D * Dᵀ + G * S * Gᵀ)⁻¹ * (C * Dᵀ + A * S * Gᵀ)ᵀ +
      (K - (C * Dᵀ + A * S * Gᵀ) * (D * Dᵀ + G * S * Gᵀ)⁻¹) * (D * Dᵀ + G * S * Gᵀ) *
        (K - (C * Dᵀ + A * S * Gᵀ) * (D * Dᵀ + G * S * Gᵀ)⁻¹)ᵀ := by
  set Om := D * Dᵀ + G * S * Gᵀ with hOmdef
  set V := C * Dᵀ + A * S * Gᵀ with hV
  have hOms : Omᵀ = Om := by
    simp only [hOmdef, transpose_add, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]
  have hK0 : V * Om⁻¹ * Om = V := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hOm, Matrix.mul_one]
  have hK0T : Om * (V * Om⁻¹)ᵀ = Vᵀ := by
    have := congrArg Matrix.transpose hK0
    rw [transpose_mul, hOms] at this
    exact this
  have e1 : (K - V * Om⁻¹) * Om * (K - V * Om⁻¹)ᵀ =
      K * Om * Kᵀ - K * Vᵀ - V * Kᵀ + V * Om⁻¹ * Vᵀ := by
    have e2 : (K - V * Om⁻¹) * Om * (K - V * Om⁻¹)ᵀ =
        K * Om * Kᵀ - K * (Om * (V * Om⁻¹)ᵀ) - V * Om⁻¹ * Om * Kᵀ +
          V * Om⁻¹ * (Om * (V * Om⁻¹)ᵀ) := by
      simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [e2, hK0T, hK0]
  rw [e1]
  simp only [ex22_joseph, hOmdef, hV, transpose_sub, transpose_mul, transpose_add,
    transpose_transpose, hS, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]
  abel

omit [DecidableEq n] in
/-- LS, Exercise 2.22(b), p. 97: at `K_t`,
`Σ_{t+1} = AΣ_tA' + CC' − (CD' + AΣ_tG')(DD' + GΣ_tG')⁻¹(CD' + AΣ_tG')'`. -/
theorem exercise_2_22_b_riccati {p : Type*} [Fintype p] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m p ℝ} {S : Matrix n n ℝ} (hS : Sᵀ = S)
    (hOm : IsUnit (D * Dᵀ + G * S * Gᵀ).det) :
    ex22_joseph A C G D S ((C * Dᵀ + A * S * Gᵀ) * (D * Dᵀ + G * S * Gᵀ)⁻¹) =
      A * S * Aᵀ + C * Cᵀ -
        (C * Dᵀ + A * S * Gᵀ) * (D * Dᵀ + G * S * Gᵀ)⁻¹ * (C * Dᵀ + A * S * Gᵀ)ᵀ := by
  rw [exercise_2_22_b hS hOm]
  simp

/-! ### Exercises 2.23–2.25 -/

/-- LS, Exercise 2.23(a), p. 98: with `E_{t−1}a = m` and `b > 0`, `E_{t−1}p_tQ_t = (m − bQ)Q` is
maximised at `Q_t = m/(2b)`. -/
theorem exercise_2_23_a {b mm : ℝ} (hb : 0 < b) (Q : ℝ) :
    (mm - b * Q) * Q ≤ (mm - b * (mm / (2 * b))) * (mm / (2 * b)) := by
  have e : (mm - b * (mm / (2 * b))) * (mm / (2 * b)) - (mm - b * Q) * Q =
      b * (Q - mm / (2 * b)) ^ 2 := by
    field_simp; ring
  nlinarith [mul_nonneg hb.le (sq_nonneg (Q - mm / (2 * b)))]

/-- LS, Exercise 2.23(c)–(d), p. 98: at the optimum `E_{t−1}p_t = m_t − bQ_t = m_t/2`; the
signal `p_t + bQ_t = a + σ_pε_t` makes the belief state `(m_t, Σ_t)` the Kalman (Jovanovic)
filter with `R = σ_p²`, so the belief variance `Σ_t = E(a − m_t)² → 0` and `E_{t−1}p_t`
converges (in mean square) to `a/2`. -/
theorem exercise_2_23_d {b mm σp σa : ℝ} (hb : 0 < b) (hp : 0 < σp) (ha : 0 < σa) :
    mm - b * (mm / (2 * b)) = mm / 2 ∧ Tendsto (jov_Sigma (σp ^ 2) (σa ^ 2)) atTop (𝓝 0) := by
  refine ⟨by field_simp; ring, (jov_tendsto_zero (by positivity) (by positivity)).2⟩

/-- LS, Exercise 2.24(d), p. 99: `z_{t+1} = .9z_t + w_{t+1}` is covariance stationary iff
`ẑ₀ = .9ẑ₀` and `Σ₀ = .81Σ₀ + 1`, i.e. `(ẑ₀, Σ₀) = (0, 100/19)`. -/
theorem exercise_2_24_d (z S : ℝ) :
    (z = 9 / 10 * z ∧ S = 81 / 100 * S + 1) ↔ (z = 0 ∧ S = 100 / 19) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- LS, Exercise 2.24(f), p. 99: the steady-state filter for `y_t = z_t + v_t`:
`Σ = .81Σ/(Σ + 1) + 1` has the positive root `Σ* = (81 + √46561)/200`; then
`E[y_t|y^{t−1}] = ẑ_t` with `Ω = Σ* + 1` and `A − KG = .9/(Σ* + 1) ∈ (0, .9)`, so `E[y_t|y^{t−1}]`
loads on the whole history (`y` is not Markov). -/
theorem exercise_2_24_f :
    let s := (81 + Real.sqrt 46561) / 200
    0 < s ∧ s = 81 / 100 * s / (s + 1) + 1 ∧ 0 < 9 / 10 / (s + 1) ∧ 9 / 10 / (s + 1) < 9 / 10 := by
  intro s
  have h : Real.sqrt 46561 ^ 2 = 46561 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 46561 := Real.sqrt_pos.2 (by norm_num)
  have hs : 0 < s := by positivity
  refine ⟨hs, ?_, by positivity, ?_⟩
  · have : s + 1 ≠ 0 := by linarith
    field_simp
    simp only [s]; nlinarith [h]
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- LS, Exercise 2.25(b), p. 99: for `σ₁ = σ₂ = 1` the Kalman gain of §2.10.1 is
`K = (√5 − 1)/2`, so (2.12.23) reads `Δc = [1 − .95(1 − K)]a`. -/
theorem exercise_2_25_b : muth_K 1 1 = (Real.sqrt 5 - 1) / 2 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [muth_K, muth_Sstar]
  norm_num
  rw [div_eq_iff (by positivity)]
  nlinarith [h]

/-- LS, Exercise 2.25(c), p. 99: for `σ₁ = 2`, `σ₂ = 1` the gain is `K = 2√2 − 2`. -/
theorem exercise_2_25_c : muth_K 4 1 = 2 * Real.sqrt 2 - 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h32 : Real.sqrt 32 = 4 * Real.sqrt 2 := by
    rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  simp only [muth_K, muth_Sstar]
  norm_num
  rw [h32, div_eq_iff (by positivity)]
  nlinarith [h]

/-! ### Exercise 2.26 -/

/-- LS, Exercise 2.26(a), p. 99: the precision (information) form of the Kalman update of the
constant state `θ` after a test `y = Gθ + v`, `var v = R`:
`(Σ − ΣG'(GΣG' + R)⁻¹GΣ)(Σ⁻¹ + G'G/R) = I`, i.e. `Σ_{t+1}⁻¹ = Σ_t⁻¹ + G_t'G_t/R`. -/
theorem exercise_2_26_a {Sg : Matrix n n ℝ} (hS : Sgᵀ = Sg) (hinv : IsUnit Sg.det) (g : n → ℝ)
    {R : ℝ} (hR : R ≠ 0) (hs : g ⬝ᵥ (Sg *ᵥ g) + R ≠ 0) :
    (Sg - (g ⬝ᵥ (Sg *ᵥ g) + R)⁻¹ • vecMulVec (Sg *ᵥ g) (Sg *ᵥ g)) *
      (Sg⁻¹ + R⁻¹ • vecMulVec g g) = 1 := by
  have h1 : Sg * Sg⁻¹ = 1 := Matrix.mul_nonsing_inv _ hinv
  have h2 : (Sg *ᵥ g) ᵥ* Sg⁻¹ = g := by
    rw [← Matrix.mulVec_transpose, transpose_nonsing_inv, hS, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hinv, one_mulVec]
  have h3 : vecMulVec (Sg *ᵥ g) (Sg *ᵥ g) * vecMulVec g g =
      (g ⬝ᵥ (Sg *ᵥ g)) • vecMulVec (Sg *ᵥ g) g := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h4 : Sg * vecMulVec g g = vecMulVec (Sg *ᵥ g) g := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h5 : vecMulVec (Sg *ᵥ g) (Sg *ᵥ g) * Sg⁻¹ = vecMulVec (Sg *ᵥ g) g := by
    rw [vecMulVec_mul, h2]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h1, h4, h5, h3,
    smul_smul]
  have hc : R⁻¹ - (g ⬝ᵥ (Sg *ᵥ g) + R)⁻¹ - (g ⬝ᵥ (Sg *ᵥ g) + R)⁻¹ * R⁻¹ * (g ⬝ᵥ (Sg *ᵥ g)) = 0 := by
    field_simp; ring
  calc _ = (1 : Matrix n n ℝ) + (R⁻¹ - (g ⬝ᵥ (Sg *ᵥ g) + R)⁻¹ -
        (g ⬝ᵥ (Sg *ᵥ g) + R)⁻¹ * R⁻¹ * (g ⬝ᵥ (Sg *ᵥ g))) • vecMulVec (Sg *ᵥ g) g := by module
    _ = 1 := by rw [hc, zero_smul, add_zero]

/-- The precision after `2k` tests: `Λ₀ + k(G_e'G_e + G_o'G_o)/50`, where
`G_e = (.9, .1)`, `G_o = (.01, .99)`. -/
noncomputable def ex26_Lam (Lam0 : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Lam0 + ((k : ℝ) / 50) • (vecMulVec ![9 / 10, 1 / 10] ![9 / 10, 1 / 10] +
    vecMulVec ![1 / 100, 99 / 100] ![1 / 100, 99 / 100])

/-- LS, Exercise 2.26(a), p. 99: iterating `Λ_{t+1} = Λ_t + G_t'G_t/50` over two tests adds
`(G_e'G_e + G_o'G_o)/50`. -/
theorem exercise_2_26_a_precision (Lam0 : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    ex26_Lam Lam0 (k + 1) = ex26_Lam Lam0 k + (1 / 50 : ℝ) • vecMulVec ![9 / 10, 1 / 10]
      ![9 / 10, 1 / 10] + (1 / 50 : ℝ) • vecMulVec ![1 / 100, 99 / 100] ![1 / 100, 99 / 100] := by
  simp only [ex26_Lam]
  push_cast
  rw [add_div, add_smul, smul_add, smul_add]
  abel

/-- LS, Exercise 2.26(c), p. 100: since `G_e` and `G_o` are linearly independent, for every
direction `v ≠ 0` the posterior precision `v'Λ_{2k}v = v'Λ₀v + k((G_e·v)² + (G_o·v)²)/50`
diverges: every linear combination of `(θ₁, θ₂)` is learned (`E(IQ_t − θ)(IQ_t − θ)' → 0`). -/
theorem exercise_2_26_c (Lam0 : Matrix (Fin 2) (Fin 2) ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    Tendsto (fun k : ℕ => v ⬝ᵥ (ex26_Lam Lam0 k *ᵥ v)) atTop atTop := by
  have hq : ∀ k : ℕ, v ⬝ᵥ (ex26_Lam Lam0 k *ᵥ v) = v ⬝ᵥ (Lam0 *ᵥ v) +
      k * (((9 / 10 * v 0 + 1 / 10 * v 1) ^ 2 + (1 / 100 * v 0 + 99 / 100 * v 1) ^ 2) / 50) := by
    intro k
    simp [ex26_Lam, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have hpos : 0 < ((9 / 10 * v 0 + 1 / 10 * v 1) ^ 2 + (1 / 100 * v 0 + 99 / 100 * v 1) ^ 2) / 50
      := by
    by_contra hc
    have hle : ((9 / 10 * v 0 + 1 / 10 * v 1) ^ 2 + (1 / 100 * v 0 + 99 / 100 * v 1) ^ 2) ≤ 0 := by
      linarith [not_lt.1 hc]
    have s1 := sq_nonneg (9 / 10 * v 0 + 1 / 10 * v 1)
    have s2 := sq_nonneg (1 / 100 * v 0 + 99 / 100 * v 1)
    have a1 : 9 / 10 * v 0 + 1 / 10 * v 1 = 0 := by nlinarith
    have a2 : 1 / 100 * v 0 + 99 / 100 * v 1 = 0 := by nlinarith
    apply hv
    funext i
    fin_cases i <;> simp <;> linarith
  simp_rw [hq]
  exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)

/-! ### Exercise 2.27: two permanent-income consumers -/

/-- LS, Exercise 2.27(a), p. 101: with i.i.d. income of mean `.75`, `E_tΣβʲy_{t+j} =
y_t + .75β/(1 − β)`, so (2.12.9) gives `c_t = (1 − β)(y_t − b_t) + .75β`. -/
noncomputable def ex27_c (β y b : ℝ) : ℝ := (1 - β) * (y - b) + 3 / 4 * β

/-- LS, Exercise 2.27(a), p. 101: the budget constraint `c + b = βb' + y` holds with
`b' = b − y + .75`; for consumer 1 (`y = 1 − .5s`) `b' = b ∓ .25` as `s = 0, 1`, and for
consumer 2 (`y = .5 + .5s`) `b' = b ± .25`; and `c_{t+1} − c_t = (1 − β)(y_{t+1} − .75)` has
conditional mean zero (the Euler equation). -/
theorem exercise_2_27_a (β y b y' : ℝ) :
    ex27_c β y b + b = β * (b - y + 3 / 4) + y ∧
    (b - (1 - 1 / 2 * 0) + 3 / 4 = b - 1 / 4 ∧ b - (1 - 1 / 2 * 1) + 3 / 4 = b + 1 / 4) ∧
    (b - (1 / 2 + 1 / 2 * 0) + 3 / 4 = b + 1 / 4 ∧ b - (1 / 2 + 1 / 2 * 1) + 3 / 4 = b - 1 / 4) ∧
    ex27_c β y' (b - y + 3 / 4) - ex27_c β y b = (1 - β) * (y' - 3 / 4) ∧
    1 / 2 * ((1 - β) * ((1 - 1 / 2 * 0) - 3 / 4)) + 1 / 2 * ((1 - β) * ((1 - 1 / 2 * 1) - 3 / 4))
      = 0 := by
  refine ⟨by unfold ex27_c; ring, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩,
    by unfold ex27_c; ring, by ring⟩

/-- LS, Exercise 2.27(b), p. 101: `c_t` and `b_t` are cointegrated:
`(1 − β)b_t + c_t = (1 − β)y_t + .75β` is stationary. -/
theorem exercise_2_27_b (β y b : ℝ) : (1 - β) * b + ex27_c β y b = (1 - β) * y + 3 / 4 * β := by
  unfold ex27_c; ring

/-- LS, Exercise 2.27(c)–(d), p. 101: `b_{t+1} = b_t − y_t + .75` is known at `t` (risk free);
with `b¹₀ = b²₀ = 0` and `y¹ + y² = 1.5`, `b¹_t + b²_t = 0` and `c¹_t + c²_t = 1.5` for all `t`: a
closed consumption-loans economy. -/
theorem exercise_2_27_d (β : ℝ) (s : ℕ → ℝ) (b1 b2 : ℕ → ℝ) (h10 : b1 0 = 0) (h20 : b2 0 = 0)
    (h1 : ∀ t, b1 (t + 1) = b1 t - (1 - 1 / 2 * s t) + 3 / 4)
    (h2 : ∀ t, b2 (t + 1) = b2 t - (1 / 2 + 1 / 2 * s t) + 3 / 4) (t : ℕ) :
    b1 t + b2 t = 0 ∧
    ex27_c β (1 - 1 / 2 * s t) (b1 t) + ex27_c β (1 / 2 + 1 / 2 * s t) (b2 t) = 3 / 2 := by
  have hb : ∀ t, b1 t + b2 t = 0 := by
    intro t
    induction t with
    | zero => rw [h10, h20, add_zero]
    | succ t ih => rw [h1, h2]; linarith
  refine ⟨hb t, ?_⟩
  unfold ex27_c
  have := hb t
  linear_combination (-(1 - β)) * this

/-- LS, Exercise 2.27(e), p. 101 (corrected): `m¹_{t+1} = βu'(c¹_{t+1})/u'(c¹_t) =
β(γ − c¹_{t+1})/(γ − c¹_t)` equals `β − .25β(1 − β)/(γ − c¹_t)` if `s_{t+1} = 0` (income `1`)
and `β + .25β(1 − β)/(γ − c¹_t)` if `s_{t+1} = 1`; for consumer 2 the signs are reversed. -/
theorem exercise_2_27_e {β γ c : ℝ} (hc : γ - c ≠ 0) :
    β * (γ - (c + (1 - β) * ((1 - 1 / 2 * 0) - 3 / 4))) / (γ - c) =
      β - 1 / 4 * β * (1 - β) / (γ - c) ∧
    β * (γ - (c + (1 - β) * ((1 - 1 / 2 * 1) - 3 / 4))) / (γ - c) =
      β + 1 / 4 * β * (1 - β) / (γ - c) ∧
    β * (γ - (c + (1 - β) * ((1 / 2 + 1 / 2 * 0) - 3 / 4))) / (γ - c) =
      β + 1 / 4 * β * (1 - β) / (γ - c) ∧
    β * (γ - (c + (1 - β) * ((1 / 2 + 1 / 2 * 1) - 3 / 4))) / (γ - c) =
      β - 1 / 4 * β * (1 - β) / (γ - c) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- LS, Exercise 2.27(e), p. 101: the printed `m¹_{t+1}(s_{t+1} = 0) = β + .25β(1 − β)/(γ − c¹_t)`
is false whenever `β ∈ (0, 1)` (the signs are swapped); and the two consumers' discount factors
differ when both are below bliss. -/
theorem exercise_2_27_e_printed_false {β γ c c2 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < γ - c) (hc2 : 0 < γ - c2) :
    β * (γ - (c + (1 - β) * ((1 - 1 / 2 * 0) - 3 / 4))) / (γ - c) ≠
      β + 1 / 4 * β * (1 - β) / (γ - c) ∧
    β - 1 / 4 * β * (1 - β) / (γ - c) < β + 1 / 4 * β * (1 - β) / (γ - c2) := by
  have hx : 0 < 1 / 4 * β * (1 - β) / (γ - c) := by
    apply div_pos _ hc; nlinarith
  have hx2 : 0 < 1 / 4 * β * (1 - β) / (γ - c2) := by
    apply div_pos _ hc2; nlinarith
  refine ⟨?_, by linarith⟩
  rw [(exercise_2_27_e hc.ne').1]
  intro h; linarith

/-- LS, Exercise 2.27(f), p. 102: `E_tm¹_{t+1} = E_tm²_{t+1} = β`. -/
theorem exercise_2_27_f (β x : ℝ) : 1 / 2 * (β - x) + 1 / 2 * (β + x) = β := by ring

/-! ### Exercise 2.28: a non-invertible moving average -/

/-- LS, Exercise 2.28(b), p. 102: with `x_t = (ε_t, ε_{t−1})`, `A = [[0, 0], [1, 0]]`,
`C = (1, 0)'`, `G = (1, −2)`: `x_{t+1} = Ax_t + Cε_{t+1}` and `y_t = Gx_t = ε_t − 2ε_{t−1}`. -/
theorem exercise_2_28_b (e0 e1 e2 : ℝ) :
    !![0, 0; 1, 0] *ᵥ ![e1, e0] + e2 • ![1, 0] = ![e2, e1] ∧
    ![1, -2] ⬝ᵥ ![e1, e0] = e1 - 2 * e0 := by
  refine ⟨?_, by simp [dotProduct, Fin.sum_univ_two]; ring⟩
  funext i; fin_cases i <;> simp

/-- LS, Exercise 2.28(c), p. 102: `y = ε − 2ε_{−1}` (`var ε = 1`) and `y = a − .5a_{−1}` with
`var a = 4` have the same autocovariances `γ₀ = 5`, `γ₁ = −2` (and `γ_k = 0`, `k ≥ 2`); the
innovation variance `4` exceeds `var ε = 1`. -/
theorem exercise_2_28_c :
    (1 + (-2) ^ 2 : ℝ) = 4 * (1 + (-(1 / 2)) ^ 2) ∧ (1 * (-2) : ℝ) = 4 * (1 * (-(1 / 2))) ∧
    (1 : ℝ) < 4 := by norm_num

/-- LS, Exercise 2.28(d), p. 102: a bounded innovation sequence with `y_t = a_t − .5a_{t−1}` is
`a_t = Σⱼ .5ʲy_{t−j}`, so `y_t = −Σ_{j≥1} .5ʲy_{t−j} + a_t` (an AR(∞) with `A_j = −.5ʲ`). -/
theorem exercise_2_28_d {B Ba : ℝ} {y a : ℤ → ℝ} (hy : ∀ t, |y t| ≤ B) (ha : ∀ t, |a t| ≤ Ba)
    (h : ∀ t, y t = a t - 1 / 2 * a (t - 1)) (t : ℤ) :
    a t = de_lag (1 / 2) y t ∧ y t = a t - 1 / 2 * de_lag (1 / 2) y (t - 1) := by
  have hlag := ex_lag_unique (lam := 1 / 2) (by norm_num) (by norm_num) hy ha
    (fun t => by rw [h t]; ring)
  refine ⟨congrFun hlag t, ?_⟩
  rw [h t, ← congrFun hlag (t - 1)]

/-- LS, Exercise 2.28(f), p. 102: a bounded `ε` with `y_t = ε_t − 2ε_{t−1}` is
`ε_t = −Σⱼ (1/2)^{j+1}y_{t+j+1}`: `ε_t` is a square-summable combination of future `y`. -/
theorem exercise_2_28_f {B Be : ℝ} {y ε : ℤ → ℝ} (hy : ∀ t, |y t| ≤ B) (he : ∀ t, |ε t| ≤ Be)
    (h : ∀ t, y t = ε t - 2 * ε (t - 1)) : ε = de_lead 2 y :=
  ex_lead_unique (lam := 2) (by norm_num) hy he (fun t => by rw [h t]; ring)

/-! ### Exercise 2.29: pure prediction -/

omit [DecidableEq n] in
/-- LS, Exercise 2.29(a)–(b), p. 103: if `P = R + A'PA`, then `µ_t = Px_t` (with
`x_{t+1} = Ax_t`) solves `µ_t = Rx_t + A'µ_{t+1}`. -/
theorem exercise_2_29_a {A R P : Matrix n n ℝ} (hP : P = R + Aᵀ * P * A) (x : n → ℝ) :
    P *ᵥ x = R *ᵥ x + Aᵀ *ᵥ (P *ᵥ (A *ᵥ x)) := by
  conv_lhs => rw [hP]
  rw [add_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- LS, Exercise 2.29(b), p. 103: if `A'` is stable (equivalently `A`), `P = R + A'PA` has exactly
one solution. -/
theorem exercise_2_29_b {A R : Matrix n n ℝ} (hA : lss_IsStable Aᵀ) :
    ∃! P : Matrix n n ℝ, P = R + Aᵀ * P * A := by
  have h := qs_nu_unique (Y := R) (β := 1) zero_le_one (by rwa [Real.sqrt_one, one_smul])
  simpa only [one_smul] using h

omit [DecidableEq n] in
/-- LS, Exercise 2.29(a), p. 103 (corrected (2)): every solution of (1) satisfies
`µ_t = Σ_{j<N} A'ʲRx_{t+j} + A'ᴺµ_{t+N}`; the forward solution is `µ_t = Σⱼ A'ʲRx_{t+j}`. -/
theorem exercise_2_29_forward [DecidableEq n] {A R : Matrix n n ℝ} {x μ : ℕ → n → ℝ}
    (hμ : ∀ t, μ t = R *ᵥ x t + Aᵀ *ᵥ μ (t + 1)) (t N : ℕ) :
    μ t = ∑ j ∈ Finset.range N, (Aᵀ) ^ j *ᵥ (R *ᵥ x (t + j)) + (Aᵀ) ^ N *ᵥ μ (t + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, hμ (t + N), mulVec_add, show t + (N + 1) = t + N + 1 by ring,
      pow_succ, ← mulVec_mulVec]
    abel

/-- LS, Exercise 2.29(a), p. 103: the printed `µ_t = RΣⱼA'ʲx_{t+j}` does not solve (1):
with `A = [[0, 1], [0, 0]]` (stable), `R = diag(1, 2)` and `x_t = (0, 1)` (so `x_{t+1} = (1, 0)`,
`x_{t+2} = 0`), the printed `µ_t = (0, 4)`, `µ_{t+1} = (1, 0)` but `Rx_t + A'µ_{t+1} = (0, 3)`;
the corrected `Σⱼ A'ʲRx_{t+j}` gives `(0, 3)`. -/
theorem exercise_2_29_printed_false :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    R *ᵥ (![0, 1] + Aᵀ *ᵥ ![1, 0]) ≠ R *ᵥ ![0, 1] + Aᵀ *ᵥ (R *ᵥ ![1, 0]) ∧
    R *ᵥ ![0, 1] + Aᵀ *ᵥ (R *ᵥ ![1, 0]) = R *ᵥ ![0, 1] + Aᵀ *ᵥ (R *ᵥ ![1, 0] + Aᵀ *ᵥ 0) := by
  intro A R
  refine ⟨fun h => ?_, by simp⟩
  have := congrFun h 1
  simp [A, R, mulVec, dotProduct, Fin.sum_univ_two] at this
  norm_num at this

omit [DecidableEq n] [DecidableEq m] in
/-- LS, Exercise 2.29(d), p. 103: (2.4.25) `P = R + F'QF + β(A − BF)'P(A − BF)` is (3) with
`R ↦ R + F'QF` and `A ↦ √β(A − BF)`. -/
theorem exercise_2_29_d {A R P : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ}
    {F : Matrix m n ℝ} {β : ℝ} (hβ : 0 ≤ β) :
    (P = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F))) ↔
      P = (R + Fᵀ * Q * F) + (Real.sqrt β • (A - B * F))ᵀ * P * (Real.sqrt β • (A - B * F)) := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq,
    Real.sq_sqrt hβ]

/-! ### Exercise 2.30: Phelps and Pollak meet Howard -/

omit [DecidableEq n] [DecidableEq m] in
/-- LS, Exercise 2.30(a)–(b), p. 103: with the guess `V(x) = −x'Px`, the Bellman equation (1)
`V(x) = r(x, −Fx) + βV((A − BF)x)` holds for all `x` when
`P = R + F'QF + β(A − BF)'P(A − BF)` (a Lyapunov equation, solved by iteration or
`qs_nu_unique`): `V` is the value of following `u = −Fx` forever. -/
theorem exercise_2_30_b {A R P : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ}
    {F : Matrix m n ℝ} {β : ℝ} (hP : P = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F)))
    (x : n → ℝ) :
    -(x ⬝ᵥ (P *ᵥ x)) = -(x ⬝ᵥ (R *ᵥ x) + (-(F *ᵥ x)) ⬝ᵥ (Q *ᵥ (-(F *ᵥ x)))) +
      β * (-(((A - B * F) *ᵥ x) ⬝ᵥ (P *ᵥ ((A - B * F) *ᵥ x)))) := by
  have key : x ⬝ᵥ (((A - B * F)ᵀ * P * (A - B * F)) *ᵥ x) =
      ((A - B * F) *ᵥ x) ⬝ᵥ (P *ᵥ ((A - B * F) *ᵥ x)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [(eq_2_4_23 A B F R Q x).2]
  conv_lhs => rw [hP]
  rw [add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, key]
  ring

omit [DecidableEq n] in
/-- LS, Exercise 2.30(c), p. 104: `U(x) = max_u{r(x, u) + δβV(Ax + Bu)}` with `V = −x'Px` is
attained at `u = −Gx`, `G = δβ(Q + δβB'PB)⁻¹B'PA` (eq. (2.4.28) at discount `δβ`). -/
theorem exercise_2_30_c {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ} {δ β : ℝ}
    (hP0 : Pᵀ = P) (hQ : Qᵀ = Q) (hM : (Q + (δ * β) • (Bᵀ * P * B)).PosDef) (x0 : n → ℝ)
    (v : m → ℝ) :
    (-(qs_howard_step A B Q (δ * β) P *ᵥ x0)) ⬝ᵥ (Q *ᵥ (-(qs_howard_step A B Q (δ * β) P *ᵥ x0))) +
        (δ * β) * ((A *ᵥ x0 + B *ᵥ (-(qs_howard_step A B Q (δ * β) P *ᵥ x0))) ⬝ᵥ
          (P *ᵥ (A *ᵥ x0 + B *ᵥ (-(qs_howard_step A B Q (δ * β) P *ᵥ x0))))) ≤
      v ⬝ᵥ (Q *ᵥ v) + (δ * β) * ((A *ᵥ x0 + B *ᵥ v) ⬝ᵥ (P *ᵥ (A *ᵥ x0 + B *ᵥ v))) :=
  eq_2_4_28 hP0 hQ hM x0 v

/-- LS, Exercise 2.30(d)–(e), p. 104: a (stationary linear) Markov perfect equilibrium is a rule
`F` with value matrix `P` such that `P` solves the Lyapunov equation (1) for `F` and each
decision maker's best response (2) to future `F` is `F` itself: `F = δβ(Q + δβB'PB)⁻¹B'PA`. It
is computed by iterating the two steps, as in Howard's algorithm but with `δβ` in the
improvement step. -/
def ex30_IsMPE (A R : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ) (δ β : ℝ)
    (F : Matrix m n ℝ) (P : Matrix n n ℝ) : Prop :=
  P = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F)) ∧
    F = qs_howard_step A B Q (δ * β) P

omit [DecidableEq n] in
/-- LS, Exercise 2.30(e), p. 104: an instance: with `A = 0`, `F = 0`, `P = R` is a Markov perfect
equilibrium for every `δ`. -/
theorem exercise_2_30_mpe_instance (R : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ)
    (δ β : ℝ) : ex30_IsMPE 0 R B Q δ β 0 R := by
  refine ⟨by simp, ?_⟩
  simp [qs_howard_step]

omit [DecidableEq n] in
/-- LS, Exercise 2.30(g), p. 104: the MPE is stationary, so its continuation from any date is
the same pair `(F, P)`: a continuation of an MPE is an MPE (trivially, by time invariance). -/
theorem exercise_2_30_g {A R : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ} {δ β : ℝ}
    {F : Matrix m n ℝ} {P : Matrix n n ℝ} (h : ex30_IsMPE A R B Q δ β F P) :
    ∀ t : ℕ, ex30_IsMPE A R B Q δ β ((fun _ : ℕ => F) t) ((fun _ : ℕ => P) t) := fun _ => h

omit [DecidableEq n] in
/-- LS, Exercise 2.30(f), (j), p. 104: with `δ = 1` the MPE conditions are those of a fixed point
of Howard's algorithm, so `P` solves the algebraic Riccati equation of the time-0 dictator's
(optimal) problem: `δ = 1` makes the MPE outcome equal the dictator's plan. -/
theorem exercise_2_30_j {A R : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ} {β : ℝ}
    {F : Matrix m n ℝ} {P : Matrix n n ℝ} (hinv : IsUnit (Q + β • (Bᵀ * P * B)).det)
    (h : ex30_IsMPE A R B Q 1 β F P) :
    P = R + β • (Aᵀ * P * A) -
      β ^ 2 • (Aᵀ * P * B * (Q + β • (Bᵀ * P * B))⁻¹ * Bᵀ * P * A) := by
  obtain ⟨hP, hF⟩ := h
  rw [one_mul] at hF
  exact qs_howard_fixed_riccati hinv hF hP

end LS.TimeSeries
