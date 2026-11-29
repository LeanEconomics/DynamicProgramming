/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.InnovationsVAR
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Muth's reverse engineering of adaptive expectations

Ljungqvist and Sargent (LS), §2.10.1, pp. 64–67.

Muth's model (2.10.2) has `A = 1`, `CC' = Q`, `G = 1`, `Ev² = R`, with `Q, R > 0`.

* (2.10.3)–(2.10.4) (`eq_2_10_3`, `eq_2_10_4`): `K_t = Σ_t/(Σ_t + R)` and
  `Σ_{t+1} = Σ_t + Q − Σ_t²/(Σ_t + R) = f(Σ_t)`, `f(Σ) = (Σ(R + Q) + QR)/(Σ + R)`.
* The map `f` (Figure 2.10.1): `f(0) = Q` (`muth_f_zero`); `f` is increasing
  (`muth_f_strictMonoOn`); its unique nonnegative fixed point is
  `Σ* = (Q + √(Q² + 4QR))/2` (`muth_fixed_iff`, `muth_fixed_pos`); the slope there is
  `R²/(Σ* + R)² < 1` (`muth_slope_lt_one`); iterations converge from every `Σ₀ ≥ 0`
  (`muth_converge`), geometrically (`muth_contract`). For `Q = R = 1`, `Σ* = (1 + √5)/2`
  (`muth_fig_2_10_1`).
* The steady-state gain `K = Σ*/(Σ* + R) ∈ (0, 1)` (`muth_K_mem`) depends only on `Q/R`
  (`muth_K_eq`) and is increasing in it (`muth_K_strictMono`).
* (2.10.5) (`eq_2_10_5`); the geometric distributed lag (`muth_distributed_lag`); (2.10.1a) and
  (2.10.1b) agree on bounded two-sided paths (`eq_2_10_1`); the forecast is the same at every
  horizon (2.10.6) (`eq_2_10_6`); and the first difference of `y` is the MA(1) (2.10.7)
  (`eq_2_10_7`).
-/

namespace LS.TimeSeries

open Filter Topology

/-- LS, (2.10.4), p. 65: the Riccati map `f(Σ) = (Σ(R + Q) + QR)/(Σ + R)` of Muth's model. -/
noncomputable def muth_f (Q R S : ℝ) : ℝ := (S * (R + Q) + Q * R) / (S + R)

/-- LS, (2.10.3), p. 65: with `A = 1`, `CC' = Q`, `G = 1`, the Kalman gain is `Σ/(Σ + R)` and the
Riccati equation (2.7.15) is `Σ_{t+1} = Σ_t + Q − Σ_t²/(Σ_t + R)`. -/
theorem eq_2_10_3 (Q R S : ℝ) :
    1 * S * 1 * (1 * S * 1 + R)⁻¹ = S / (S + R) ∧
      1 * S * 1 + Q - 1 * S * 1 * (1 * S * 1 + R)⁻¹ * 1 * S * 1 = S + Q - S ^ 2 / (S + R) := by
  constructor
  · simp [div_eq_mul_inv]
  · simp only [one_mul, mul_one]; ring

/-- LS, (2.10.4), p. 65: `Σ + Q − Σ²/(Σ + R) = (Σ(R + Q) + QR)/(Σ + R)`. -/
theorem eq_2_10_4 {R S : ℝ} (Q : ℝ) (h : S + R ≠ 0) : S + Q - S ^ 2 / (S + R) = muth_f Q R S := by
  unfold muth_f
  field_simp
  ring

/-- LS, p. 66: `f(0) = Q`. -/
theorem muth_f_zero (Q : ℝ) {R : ℝ} (hR : 0 < R) : muth_f Q R 0 = Q := by
  unfold muth_f
  field_simp
  ring

/-- `f(a) − f(b) = R²(a − b)/((a + R)(b + R))`. -/
theorem muth_f_sub (Q : ℝ) {R a b : ℝ} (ha : a + R ≠ 0) (hb : b + R ≠ 0) :
    muth_f Q R a - muth_f Q R b = R ^ 2 * (a - b) / ((a + R) * (b + R)) := by
  unfold muth_f
  field_simp
  ring

/-- LS, Figure 2.10.1: `f` is strictly increasing on `Σ ≥ 0`. -/
theorem muth_f_strictMonoOn (Q : ℝ) {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (muth_f Q R) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 < a + R := by have := Set.mem_Ici.1 ha; linarith
  have hb' : 0 < b + R := by have := Set.mem_Ici.1 hb; linarith
  have := muth_f_sub Q ha'.ne' hb'.ne'
  have hpos : 0 < R ^ 2 * (b - a) / ((b + R) * (a + R)) :=
    div_pos (mul_pos (by positivity) (by linarith)) (mul_pos hb' ha')
  have h2 := muth_f_sub Q hb'.ne' ha'.ne'
  linarith

/-- The fixed point `Σ* = (Q + √(Q² + 4QR))/2`. -/
noncomputable def muth_Sstar (Q R : ℝ) : ℝ := (Q + Real.sqrt (Q ^ 2 + 4 * Q * R)) / 2

/-- `Σ* > 0` when `Q > 0`. -/
theorem muth_Sstar_pos {Q : ℝ} (R : ℝ) (hQ : 0 < Q) : 0 < muth_Sstar Q R := by
  unfold muth_Sstar
  have := Real.sqrt_nonneg (Q ^ 2 + 4 * Q * R)
  linarith

/-- `Σ*² = QΣ* + QR`. -/
theorem muth_Sstar_sq {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    muth_Sstar Q R ^ 2 = Q * muth_Sstar Q R + Q * R := by
  unfold muth_Sstar
  have h := Real.sq_sqrt (show 0 ≤ Q ^ 2 + 4 * Q * R by positivity)
  nlinarith [h]

/-- LS, p. 65 (Figure 2.10.1): for `Σ ≥ 0`, `f(Σ) = Σ` iff `Σ = Σ* = (Q + √(Q² + 4QR))/2`. -/
theorem muth_fixed_iff {Q R S : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hS : 0 ≤ S) :
    muth_f Q R S = S ↔ S = muth_Sstar Q R := by
  have hSR : S + R ≠ 0 := by linarith
  have hq : muth_f Q R S = S ↔ S ^ 2 = Q * S + Q * R := by
    unfold muth_f
    rw [div_eq_iff hSR]
    constructor <;> intro h <;> nlinarith
  rw [hq]
  have hs := muth_Sstar_sq hQ hR
  have hpos := muth_Sstar_pos R hQ
  constructor
  · intro h
    have hfac : (S - muth_Sstar Q R) * (S + muth_Sstar Q R - Q) = 0 := by nlinarith
    rcases mul_eq_zero.1 hfac with h1 | h1
    · linarith
    · -- `S = Q − Σ*` is negative, contradicting `S ≥ 0`, unless it equals `Σ*`
      have hlt : Q - muth_Sstar Q R < 0 := by
        have : Q * R > 0 := mul_pos hQ hR
        nlinarith
      linarith
  · rintro rfl; exact hs

/-- The fixed point is a fixed point. -/
theorem muth_fixed_pos {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    muth_f Q R (muth_Sstar Q R) = muth_Sstar Q R :=
  (muth_fixed_iff hQ hR (muth_Sstar_pos R hQ).le).2 rfl

/-- The derivative of `f`: `f'(Σ) = R²/(Σ + R)²`. -/
theorem muth_hasDerivAt (Q : ℝ) {R S : ℝ} (h : S + R ≠ 0) :
    HasDerivAt (muth_f Q R) (R ^ 2 / (S + R) ^ 2) S := by
  have h1 : HasDerivAt (fun S => S * (R + Q) + Q * R) (R + Q) S := by
    simpa using ((hasDerivAt_id S).mul_const (R + Q)).add_const (Q * R)
  have h2 : HasDerivAt (fun S => S + R) 1 S := by simpa using (hasDerivAt_id S).add_const R
  have h3 : HasDerivAt (muth_f Q R)
      (((R + Q) * (S + R) - (S * (R + Q) + Q * R) * 1) / (S + R) ^ 2) S := h1.div h2 h
  convert h3 using 1
  field_simp
  ring

/-- LS, p. 66: the slope of `f` at the fixed point is `R²/(Σ* + R)² < 1`, so the iterations
converge. -/
theorem muth_slope_lt_one {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    HasDerivAt (muth_f Q R) (R ^ 2 / (muth_Sstar Q R + R) ^ 2) (muth_Sstar Q R) ∧
      R ^ 2 / (muth_Sstar Q R + R) ^ 2 < 1 := by
  have hp := muth_Sstar_pos R hQ
  refine ⟨muth_hasDerivAt Q (by linarith), ?_⟩
  rw [div_lt_one (by positivity)]
  nlinarith

/-- The contraction towards `Σ*`: for `Σ ≥ 0`, `|f(Σ) − Σ*| ≤ (R/(Σ* + R))|Σ − Σ*|`. -/
theorem muth_contract {Q R S : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hS : 0 ≤ S) :
    |muth_f Q R S - muth_Sstar Q R| ≤ R / (muth_Sstar Q R + R) * |S - muth_Sstar Q R| := by
  have hp := muth_Sstar_pos R hQ
  have h1 : S + R ≠ 0 := by linarith
  have h2 : muth_Sstar Q R + R ≠ 0 := by linarith
  conv_lhs => rw [← muth_fixed_pos hQ hR]
  rw [muth_f_sub Q h1 h2, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2),
    abs_of_pos (by positivity : 0 < (S + R) * (muth_Sstar Q R + R))]
  rw [div_le_iff₀ (by positivity)]
  have hk : R / (muth_Sstar Q R + R) * |S - muth_Sstar Q R| * ((S + R) * (muth_Sstar Q R + R)) =
      R * (S + R) * |S - muth_Sstar Q R| := by field_simp
  rw [hk]
  have h3 : R ^ 2 ≤ R * (S + R) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (S - muth_Sstar Q R))]

/-- LS, p. 66: iterating `Σ_{t+1} = f(Σ_t)` from any `Σ₀ ≥ 0` converges to `Σ*`. -/
theorem muth_converge {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) {S0 : ℝ} (hS0 : 0 ≤ S0) :
    Tendsto (fun t => (muth_f Q R)^[t] S0) atTop (𝓝 (muth_Sstar Q R)) := by
  have hp := muth_Sstar_pos R hQ
  set c := R / (muth_Sstar Q R + R) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by rw [hc, div_lt_one (by linarith)]; linarith
  have hnn : ∀ t, 0 ≤ (muth_f Q R)^[t] S0 := by
    intro t
    induction t with
    | zero => exact hS0
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      unfold muth_f
      have : 0 < (muth_f Q R)^[t] S0 + R := by linarith
      positivity
  have hbound : ∀ t, |(muth_f Q R)^[t] S0 - muth_Sstar Q R| ≤ c ^ t * |S0 - muth_Sstar Q R| := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc |muth_f Q R ((muth_f Q R)^[t] S0) - muth_Sstar Q R| ≤
            c * |(muth_f Q R)^[t] S0 - muth_Sstar Q R| := muth_contract hQ hR (hnn t)
        _ ≤ c * (c ^ t * |S0 - muth_Sstar Q R|) := mul_le_mul_of_nonneg_left ih hc0
        _ = c ^ t * c * |S0 - muth_Sstar Q R| := by ring
  have hlim : Tendsto (fun t : ℕ => c ^ t * |S0 - muth_Sstar Q R|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const _
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun t => dist_nonneg) (fun t => by rw [Real.dist_eq]; exact hbound t) hlim

/-- LS, Figure 2.10.1 (`Q = R = 1`): the fixed point is `(1 + √5)/2`. -/
theorem muth_fig_2_10_1 : muth_Sstar 1 1 = (1 + Real.sqrt 5) / 2 := by
  unfold muth_Sstar; norm_num

/-- The steady-state gain `K = Σ*/(Σ* + R)`. -/
noncomputable def muth_K (Q R : ℝ) : ℝ := muth_Sstar Q R / (muth_Sstar Q R + R)

/-- LS, p. 66: `K = Σ*/(Σ* + R) ∈ (0, 1)`. -/
theorem muth_K_mem {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : 0 < muth_K Q R ∧ muth_K Q R < 1 := by
  have hp := muth_Sstar_pos R hQ
  unfold muth_K
  exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩

/-- The gain as a function of the signal-to-noise ratio `r = Q/R`. -/
noncomputable def muth_kappa (r : ℝ) : ℝ :=
  ((r + Real.sqrt (r ^ 2 + 4 * r)) / 2) / ((r + Real.sqrt (r ^ 2 + 4 * r)) / 2 + 1)

/-- LS, p. 66: `K` depends on `Q` and `R` only through `Q/R`: `K = κ(Q/R)`. -/
theorem muth_K_eq {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : muth_K Q R = muth_kappa (Q / R) := by
  have hsq : Real.sqrt (Q ^ 2 + 4 * Q * R) = R * Real.sqrt ((Q / R) ^ 2 + 4 * (Q / R)) := by
    rw [show (Q / R) ^ 2 + 4 * (Q / R) = (Q ^ 2 + 4 * Q * R) / R ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg R), Real.sqrt_sq hR.le]
    field_simp
  unfold muth_K muth_Sstar muth_kappa
  rw [hsq]
  have hp : 0 < Q / R + Real.sqrt ((Q / R) ^ 2 + 4 * (Q / R)) := by
    have := Real.sqrt_nonneg ((Q / R) ^ 2 + 4 * (Q / R)); have := div_pos hQ hR; linarith
  field_simp

/-- LS, p. 66: "`K ∈ [0, 1]` is an increasing function of `Q/R`". -/
theorem muth_K_strictMono : StrictMonoOn muth_kappa (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  set sa := (a + Real.sqrt (a ^ 2 + 4 * a)) / 2
  set sb := (b + Real.sqrt (b ^ 2 + 4 * b)) / 2
  have hsq : Real.sqrt (a ^ 2 + 4 * a) < Real.sqrt (b ^ 2 + 4 * b) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hs : sa < sb := by simp only [sa, sb]; linarith
  have hsa : 0 < sa := by
    simp only [sa]; have := Real.sqrt_nonneg (a ^ 2 + 4 * a); linarith
  have hsb : 0 < sb := by linarith
  change sa / (sa + 1) < sb / (sb + 1)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### The adaptive-expectations formula -/

/-- LS, (2.10.5), p. 66: `x̂_{t+1} = x̂_t + Ka_t`, `a_t = y_t − x̂_t`, is
`x̂_{t+1} = (1 − K)x̂_t + Ky_t`. -/
theorem eq_2_10_5 (K xh y : ℝ) : xh + K * (y - xh) = (1 - K) * xh + K * y := by ring

/-- LS, p. 66 (the distributed lag of Cagan and Friedman): iterating (2.10.5),
`x̂_{t+1} = KΣ_{j≤t}(1 − K)ʲy_{t−j} + (1 − K)^{t+1}x̂₀`. -/
theorem muth_distributed_lag (K : ℝ) {xh y : ℕ → ℝ}
    (h : ∀ t, xh (t + 1) = (1 - K) * xh t + K * y t) (t : ℕ) :
    xh (t + 1) = K * ∑ j ∈ Finset.range (t + 1), (1 - K) ^ j * y (t - j) +
      (1 - K) ^ (t + 1) * xh 0 := by
  induction t with
  | zero => rw [h 0]; simp; ring
  | succ t ih =>
    rw [h (t + 1), ih]
    have hs : ∑ j ∈ Finset.range (t + 1 + 1), (1 - K) ^ j * y (t + 1 - j) =
        (1 - K) * (∑ j ∈ Finset.range (t + 1), (1 - K) ^ j * y (t - j)) + y (t + 1) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show t + 1 - (j + 1) = t - j by omega]; ring
      · simp
    rw [hs]
    ring

/-- LS, (2.10.1), p. 64: for a bounded two-sided path `y` and `K ∈ (0, 1)`, the geometric
distributed lag `y*_{t+1} = KΣⱼ(1 − K)ʲy_{t−j}` (2.10.1a) satisfies the recursion
`y*_{t+1} = (1 − K)y*_t + Ky_t` (2.10.1b). -/
theorem eq_2_10_1 {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) {y : ℤ → ℝ} {B : ℝ}
    (hB : ∀ t, |y t| ≤ B) (t : ℤ) :
    K * ∑' j : ℕ, (1 - K) ^ j * y (t - j) =
      (1 - K) * (K * ∑' j : ℕ, (1 - K) ^ j * y (t - 1 - j)) + K * y t := by
  have hs : ∀ s : ℤ, Summable fun j : ℕ => (1 - K) ^ j * y (s - j) := fun s =>
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (r := 1 - K) (by linarith) (by linarith)).mul_right B)
      fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) j)]
        exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg (by linarith) j)
  rw [(hs t).tsum_eq_zero_add]
  have : ∀ j : ℕ, (1 - K) ^ (j + 1) * y (t - ↑(j + 1)) = (1 - K) * ((1 - K) ^ j * y (t - 1 - j)) :=
    fun j => by rw [show t - ↑(j + 1) = t - 1 - j by push_cast; ring]; ring
  simp only [this, tsum_mul_left]
  simp
  ring

/-- LS, (2.10.6), p. 66: in Muth's model `A = G = 1`, so `E[y_{t+j} | y^{t−1}] = GAʲx̂_t = x̂_t` for
every horizon `j`: the adaptive forecast is optimal at all horizons. -/
theorem eq_2_10_6 (xh : ℝ) (j : ℕ) : 1 * 1 ^ j * xh = xh := by simp

/-- LS, (2.10.7), p. 67: from the innovations representation `x̂_{t+1} = x̂_t + Ka_t`,
`y_t = x̂_t + a_t`, the first difference is the MA(1) `y_{t+1} − y_t = a_{t+1} + (K − 1)a_t`. -/
theorem eq_2_10_7 {K : ℝ} {xh y a : ℕ → ℝ} (h1 : ∀ t, xh (t + 1) = xh t + K * a t)
    (h2 : ∀ t, y t = xh t + a t) (t : ℕ) : y (t + 1) - y t = a (t + 1) + (K - 1) * a t := by
  rw [h2, h2, h1]; ring

end LS.TimeSeries
