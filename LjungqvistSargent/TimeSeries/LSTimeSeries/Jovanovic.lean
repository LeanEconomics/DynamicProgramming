/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.Muth

/-!
# Jovanovic's signal extraction problem

Ljungqvist and Sargent (LS), §2.10.2, pp. 67–68.

`A = 1`, `C = 0`, `G = 1`, `R > 0`: the hidden state is a constant match parameter `θ`, observed
with noise. `m_t = E[θ | y^t]`, `Σ_{t+1} = E(θ − m_t)²`.

* (2.10.8) (`eq_2_10_8`): `K_t = Σ_t/(Σ_t + R)`, `Σ_{t+1} = Σ_tR/(Σ_t + R)`, from the Kalman
  formulas with `Q = 0`; and `m_t = (1 − K_t)m_{t−1} + K_ty_t`.
* (2.10.9) (`eq_2_10_9`): the precision is additive, `1/Σ_{t+1} = 1/Σ_t + 1/R`; hence
  `Σ_t = Σ₀R/(R + tΣ₀)` (`jov_closed`), the precision grows without bound and `Σ_t → 0`
  (`jov_tendsto_zero`): "the value of the match parameter is eventually learned". With `Q = 0`,
  `Σ = 0` is the only fixed point of `f` (`jov_fixed_zero`).
* Footnote 24: with zero initial precision, `Σ_t = R/t` and `K_t = 1/(t + 1)` (`jov_fn24`), and
  `m_t` is the sample mean (`jov_sample_mean`).
* p. 68: `E(m_{t+1} − m_t)² = K²_{t+1}(Σ_{t+1} + R) = Σ²_{t+1}/(Σ_{t+1} + R)`
  (`jov_increment_var`), and `g_{t+1}u_{t+1} = K_{t+1}a_{t+1}` with `g = (Σ²/(Σ + R))^{1/2}` and
  `u = a/(Σ + R)^{1/2}` (`jov_g`).

**Departures.** Footnote 24 prints "`Σ₁ = t/R`" for the solution of (2.10.9); it is the precision
`1/Σ_t = t/R`, i.e. `Σ_t = R/t`, as the footnote's own conclusion states. The text takes the
innovation variance `σ²_{a,t+1} = Σ_{t+1} + R` "from equation (5.6.5)"; it is (2.7.14)/(2.8.1)
of this chapter (`kal_innov_cov`).
-/

namespace LS.TimeSeries

open Filter Topology

/-- LS, (2.10.8), p. 67: with `A = 1`, `CC' = 0`, `G = 1`, the gain is `Σ_t/(Σ_t + R)`, the
Riccati equation is `Σ_{t+1} = Σ_tR/(Σ_t + R)` (Muth's map with `Q = 0`), and the update
`m_t = m_{t−1} + K_t(y_t − m_{t−1})` is `(1 − K_t)m_{t−1} + K_ty_t`. -/
theorem eq_2_10_8 {R S : ℝ} (h : S + R ≠ 0) (m y : ℝ) :
    S + 0 - S ^ 2 / (S + R) = S * R / (S + R) ∧ muth_f 0 R S = S * R / (S + R) ∧
      m + S / (S + R) * (y - m) = (1 - S / (S + R)) * m + S / (S + R) * y := by
  refine ⟨?_, ?_, by ring⟩
  · field_simp; ring
  · unfold muth_f; congr 1; ring

/-- LS, (2.10.9), p. 67: `1/Σ_{t+1} = 1/Σ_t + 1/R` for `Σ_t > 0`. -/
theorem eq_2_10_9 {R S : ℝ} (hR : 0 < R) (hS : 0 < S) : 1 / (S * R / (S + R)) = 1 / S + 1 / R := by
  field_simp
  ring

/-- The variances `Σ_t` of Jovanovic's filter: `Σ_{t+1} = Σ_tR/(Σ_t + R)`. -/
noncomputable def jov_Sigma (R S0 : ℝ) : ℕ → ℝ
  | 0 => S0
  | t + 1 => jov_Sigma R S0 t * R / (jov_Sigma R S0 t + R)

/-- LS, (2.10.9), p. 67, solved: `Σ_t = Σ₀R/(R + tΣ₀)`. -/
theorem jov_closed {R S0 : ℝ} (hR : 0 < R) (hS0 : 0 ≤ S0) (t : ℕ) :
    jov_Sigma R S0 t = S0 * R / (R + t * S0) := by
  induction t with
  | zero => simp [jov_Sigma]; field_simp
  | succ t ih =>
    rw [jov_Sigma, ih]
    have h1 : 0 < R + t * S0 := by positivity
    have h2 : 0 < R + (t + 1 : ℕ) * S0 := by positivity
    push_cast at h2 ⊢
    field_simp
    ring

/-- LS, p. 67: the precision `1/Σ_t = 1/Σ₀ + t/R` increases without bound and `Σ_t → 0`. -/
theorem jov_tendsto_zero {R S0 : ℝ} (hR : 0 < R) (hS0 : 0 < S0) :
    (∀ t : ℕ, 1 / jov_Sigma R S0 t = 1 / S0 + t / R) ∧
      Tendsto (jov_Sigma R S0) atTop (𝓝 0) := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [jov_closed hR hS0.le]
    field_simp
  · have h : jov_Sigma R S0 = fun t : ℕ => S0 * R / (R + t * S0) :=
      funext fun t => jov_closed hR hS0.le t
    rw [h]
    have hden : Tendsto (fun t : ℕ => R + (t : ℝ) * S0) atTop atTop :=
      tendsto_atTop_add_const_left _ R
        (tendsto_natCast_atTop_atTop.atTop_mul_const hS0)
    simpa [div_eq_mul_inv] using hden.inv_tendsto_atTop.const_mul (S0 * R)

/-- LS, p. 67 (Figure 2.10.1 with `Q = 0`): for `Σ ≥ 0`, `f(Σ) = Σ` iff `Σ = 0`. -/
theorem jov_fixed_zero {R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S) : muth_f 0 R S = S ↔ S = 0 := by
  unfold muth_f
  have h : S + R ≠ 0 := by linarith
  rw [div_eq_iff h]
  constructor
  · intro hh; nlinarith
  · rintro rfl; ring

/-- LS, footnote 24, p. 67–68: with zero initial precision, `1/Σ_t = t/R`, i.e. `Σ_t = R/t` for
`t ≥ 1`, and then `K_t = Σ_t/(Σ_t + R) = 1/(t + 1)`. -/
theorem jov_fn24 {R : ℝ} (hR : 0 < R) (t : ℕ) (ht : 1 ≤ t) :
    (R / t) * R / (R / t + R) = R / (t + 1 : ℕ) ∧ (R / t) / (R / t + R) = 1 / (t + 1 : ℕ) := by
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  push_cast
  constructor <;> field_simp <;> ring

/-- LS, footnote 24, p. 68: with `K_t = 1/(t + 1)` and `m₀ = y₀`, the recursion (2.10.8a)
`m_t = [1 − (t + 1)⁻¹]m_{t−1} + (t + 1)⁻¹y_t` gives the sample mean
`m_t = (t + 1)⁻¹Σ_{s≤t} y_s`. -/
theorem jov_sample_mean {m y : ℕ → ℝ} (h0 : m 0 = y 0)
    (h : ∀ t, m (t + 1) = (1 - 1 / ((t + 1 : ℕ) + 1 : ℝ)) * m t + 1 / ((t + 1 : ℕ) + 1 : ℝ) *
      y (t + 1)) (t : ℕ) :
    m t = (1 / ((t : ℝ) + 1)) * ∑ s ∈ Finset.range (t + 1), y s := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    rw [h t, ih, Finset.sum_range_succ _ (t + 1)]
    push_cast
    field_simp
    ring

/-- LS, p. 68: `E(m_{t+1} − m_t)² = K²_{t+1}σ²_{a,t+1}` with `σ²_{a,t+1} = Σ_{t+1} + R` equals
`Σ²_{t+1}/(Σ_{t+1} + R)`. -/
theorem jov_increment_var {R S : ℝ} (h : S + R ≠ 0) :
    (S / (S + R)) ^ 2 * (S + R) = S ^ 2 / (S + R) := by
  field_simp

/-- LS, p. 68: with `g = (Σ²/(Σ + R))^{1/2}` and the standardised innovation
`u = a/(Σ + R)^{1/2}`, `gu = Ka` (`Σ ≥ 0`, `R > 0`). -/
theorem jov_g {R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S) (a : ℝ) :
    Real.sqrt (S ^ 2 / (S + R)) * (a / Real.sqrt (S + R)) = S / (S + R) * a := by
  have hSR : 0 < S + R := by linarith
  rw [Real.sqrt_div' _ hSR.le, Real.sqrt_sq hS]
  have hs : 0 < Real.sqrt (S + R) := Real.sqrt_pos.2 hSR
  field_simp
  rw [Real.sq_sqrt hSR.le]

end LS.TimeSeries
