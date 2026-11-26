/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.Equilibrium
import LSFiscalPoliciesGrowth.Firm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Growth (LS §11.11, pp. 426–429)

Labour-augmenting technical change `Y_t = F(K_t, A_t n_t)`, `A_{t+1} = µ_{t+1}A_t`, with inelastic
labour `n_t = 1` and variables per effective unit of labour (`k_t = K_t/A_t`, …).

* (11.11.3)–(11.11.4): detrended technology `y = f(k)` and feasibility
  `k_{t+1} = µ_{t+1}⁻¹[f(k_t) + (1 − δ)k_t − g_t − c_t]` (`eq_11_11_3`, `eq_11_11_4`);
* (11.11.6): with `u'(c) = c^{−γ}`, (11.11.5) is `(c_{t+1}/c_t)^γ = βµ_{t+1}^{−γ}R̄_{t+1}`
  (`eq_11_11_6`);
* (11.11.7)–(11.11.9): the steady state `1 = µ^{−γ}β[(1 − τ_k)(f'(k) − δ) + 1]`, equivalently
  `f'(k) = δ + ((1 + ρ)µ^γ − 1)/(1 − τ_k)`, and `R̄ = (1 + ρ)µ^γ` (`eq_11_11_7`, `eq_11_11_8`,
  `eq_11_11_9`);
* comparative statics (pp. 427–428): `R̄` rises and the steady-state capital per effective worker
  falls with `µ` (`growth_Rbar_strictMono`, `growth_k_strictAnti`).
-/

namespace LS.FiscalPoliciesGrowth

/-- **(11.11.3)** (LS, p. 426): with `F` linearly homogeneous and `A_t n_t > 0`,
`Y_t/(A_t n_t) = f(K_t/(A_t n_t))` with `f(k) = F(k, 1)`. -/
theorem eq_11_11_3 {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {K A n : ℝ} (hAn : 0 < A * n) :
    F (K, A * n) / (A * n) = F (K / (A * n), 1) := by
  rw [firm_intensive_form hF hAn, mul_div_cancel_left₀ _ hAn.ne']

/-- **(11.11.4)** (LS, p. 426): aggregate feasibility
`G_t + C_t + K_{t+1} = F(K_t, A_t) + (1 − δ)K_t` with `n_t = 1`, `A_{t+1} = µA_t`, `A_t, µ > 0`
becomes `k_{t+1} = µ⁻¹[f(k_t) + (1 − δ)k_t − g_t − c_t]` per effective worker. -/
theorem eq_11_11_4 {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {δ μ Kt Kt1 At Gt Ct : ℝ}
    (hA : 0 < At) (hμ : 0 < μ) (hfeas : Gt + Ct + Kt1 = F (Kt, At) + (1 - δ) * Kt) :
    Kt1 / (μ * At) = μ⁻¹ * (F (Kt / At, 1) + (1 - δ) * (Kt / At) - Gt / At - Ct / At) := by
  have h := firm_intensive_form hF (k := Kt) hA
  have hfe : Kt1 = At * F (Kt / At, 1) + (1 - δ) * Kt - Gt - Ct := by rw [← h]; linarith
  rw [hfe]
  field_simp

/-- **(11.11.6)** (LS, p. 427): with `u'(c) = c^{−γ}`, `A_{t+1} = µA_t` and positive
quantities, (11.11.5) `(c_tA_t)^{−γ} = β(c_{t+1}A_{t+1})^{−γ}R̄_{t+1}` is equivalent to
`(c_{t+1}/c_t)^γ = βµ^{−γ}R̄_{t+1}`. -/
theorem eq_11_11_6 {β γ μ ct ct1 At Rb : ℝ} (hc : 0 < ct) (hc1 : 0 < ct1) (hA : 0 < At)
    (hμ : 0 < μ) :
    (ct * At) ^ (-γ) = β * (ct1 * (μ * At)) ^ (-γ) * Rb ↔
      (ct1 / ct) ^ γ = β * μ ^ (-γ) * Rb := by
  rw [Real.mul_rpow hc.le hA.le, Real.mul_rpow hc1.le (by positivity),
    Real.mul_rpow hμ.le hA.le, Real.div_rpow hc1.le hc.le]
  have hAp : 0 < At ^ (-γ) := Real.rpow_pos_of_pos hA _
  have hcp : 0 < ct ^ γ := Real.rpow_pos_of_pos hc _
  have hc1p : 0 < ct1 ^ γ := Real.rpow_pos_of_pos hc1 _
  rw [Real.rpow_neg hc.le, Real.rpow_neg hc1.le]
  constructor
  · intro h
    have h' : (ct ^ γ)⁻¹ = β * (ct1 ^ γ)⁻¹ * μ ^ (-γ) * Rb := by
      have := mul_right_cancel₀ hAp.ne' (show (ct ^ γ)⁻¹ * At ^ (-γ) =
        (β * (ct1 ^ γ)⁻¹ * μ ^ (-γ) * Rb) * At ^ (-γ) by rw [h]; ring)
      exact this
    field_simp at h' ⊢
    linarith
  · intro h
    field_simp at h ⊢
    rw [← h]

/-- **(11.11.7)** (LS, p. 427): in a steady state `c_{t+1} = c_t`, (11.11.6) with constant taxes
reads `1 = µ^{−γ}β[(1 − τ_k)(f'(k) − δ) + 1]`. -/
theorem eq_11_11_7 {β γ μ δ τc τk k c : ℝ} {f' : ℝ → ℝ} (hc : 0 < c) (hτ : 1 + τc ≠ 0)
    (h : (c / c) ^ γ = β * μ ^ (-γ) * eqRbar f' δ τc τc τk k) :
    1 = μ ^ (-γ) * β * eqGrossCap f' δ τk k := by
  rw [div_self hc.ne', Real.one_rpow] at h
  unfold eqRbar at h
  rw [div_self hτ, one_mul] at h
  linarith

/-- **(11.11.8)** (LS, p. 427): with `β = 1/(1 + ρ)`, `ρ > −1`, `µ > 0`, `τ_k ≠ 1`, (11.11.7)
is `f'(k) = δ + ((1 + ρ)µ^γ − 1)/(1 − τ_k)`. -/
theorem eq_11_11_8 {ρ γ μ δ τk k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hμ : 0 < μ) (hτ : τk ≠ 1) :
    1 = μ ^ (-γ) * (1 / (1 + ρ)) * eqGrossCap f' δ τk k ↔
      f' k = δ + ((1 + ρ) * μ ^ γ - 1) / (1 - τk) := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have h2 : 1 - τk ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  have hp : 0 < μ ^ γ := Real.rpow_pos_of_pos hμ γ
  rw [Real.rpow_neg hμ.le]
  unfold eqGrossCap
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- **(11.11.9)** (LS, p. 427): at the steady state `R̄ = (1 + ρ)µ^γ`, so a rise in the growth
rate `µ` raises `R̄` (for `γ > 0`). -/
theorem eq_11_11_9 {ρ γ μ δ τc τk k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hμ : 0 < μ)
    (hτc : 1 + τc ≠ 0) (hss : 1 = μ ^ (-γ) * (1 / (1 + ρ)) * eqGrossCap f' δ τk k) :
    eqRbar f' δ τc τc τk k = (1 + ρ) * μ ^ γ := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have hp : 0 < μ ^ γ := Real.rpow_pos_of_pos hμ γ
  unfold eqRbar
  rw [div_self hτc, one_mul]
  rw [Real.rpow_neg hμ.le] at hss
  field_simp at hss
  linarith

/-- LS, p. 427: `R̄ = (1 + ρ)µ^γ` is strictly increasing in `µ > 0` when `γ > 0`, `ρ > −1`. -/
theorem growth_Rbar_strictMono {ρ γ : ℝ} (hρ : -1 < ρ) (hγ : 0 < γ) :
    StrictMonoOn (fun μ : ℝ => (1 + ρ) * μ ^ γ) (Set.Ioi 0) := by
  intro a ha b _ hab
  have h1 : 0 < 1 + ρ := by linarith
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt ha) hab hγ) h1

/-- LS, p. 428: for strictly decreasing `f'`, `γ > 0`, `ρ > −1` and `τ_k < 1`, a higher growth
rate lowers the steady-state capital per effective worker. -/
theorem growth_k_strictAnti {ρ γ δ τk μ μ' k k' : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f')
    (hρ : -1 < ρ) (hγ : 0 < γ) (hτ : τk < 1) (hμ : 0 < μ) (hμμ : μ < μ')
    (hk : f' k = δ + ((1 + ρ) * μ ^ γ - 1) / (1 - τk))
    (hk' : f' k' = δ + ((1 + ρ) * μ' ^ γ - 1) / (1 - τk)) : k' < k := by
  have h1 : 0 < 1 - τk := by linarith
  have hlt : (1 + ρ) * μ ^ γ < (1 + ρ) * μ' ^ γ :=
    growth_Rbar_strictMono hρ hγ hμ (lt_trans hμ hμμ) hμμ
  have : f' k < f' k' := by
    rw [hk, hk']
    have := div_lt_div_of_pos_right (show (1 + ρ) * μ ^ γ - 1 < (1 + ρ) * μ' ^ γ - 1 by
      linarith) h1
    linarith
  exact (StrictAnti.lt_iff_gt hf).mp this

end LS.FiscalPoliciesGrowth
