/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import AKMMFiscalPolicy

/-!
# Computing equilibria with inelastic labour (LS §11.6, pp. 403–408)

With `U(c, 1 − n) = u(c)`, `n = 1` and `f(k) = F(k, 1)`:

* the equilibrium Euler equation (11.6.2)/(11.6.3) follows from (11.5.2), (11.5.6b), (11.5.7)
  and feasibility (11.6.1), and conversely (11.6.3) gives back the no-arbitrage condition
  (`eq_11_6_2`, `eq_11_6_3`, `eq_11_6_3_converse`);
* the price and return formulas (11.6.8b)–(11.6.8h) (`eq_11_6_8e`, `eq_11_6_8f`, `eq_11_6_8g`,
  `eq_11_6_8h`, `eq_11_6_8h_inv`) and the CRRA consumption-growth formula (11.6.9) for every
  `γ > 0` (`eq_11_6_9`);
* the steady state: `H(k, k, k, z, z) = 0` iff `δ + ρ/(1 − τ_k) = f'(k)` (11.6.6)–(11.6.7)
  (`eq_11_6_6_iff`, `eq_11_6_7`), independent of `g` and `τ_c`; uniqueness for strictly
  decreasing `f'` (`eq_ss_unique`); the augmented golden rule (`eq_golden_rule`); the steady
  state `R̄ = 1 + ρ` (11.6.10) (`eq_11_6_10`);
* for `f(k) = k^α` the steady state exists, is `k̄ = (α(1 − τ_k)/(ρ + δ(1 − τ_k)))^{1/(1−α)}`
  (AKMM's `lrRatio`) and is strictly decreasing in `τ_k` (`eq_cd_steady_state`,
  `eq_cd_steady_unique`, `eq_cd_steady_antitone`).

The book states (11.6.9) for `γ ≥ 1`; it holds for every `γ > 0`.
-/

namespace LS.FiscalPoliciesGrowth

/-- Consumption from feasibility (11.6.1)/(11.6.8a) (LS, pp. 404 and 407):
`c_t = f(k_t) + (1 − δ)k_t − g_t − k_{t+1}`. -/
def eqCons (f : ℝ → ℝ) (δ kt gt kt1 : ℝ) : ℝ := f kt + (1 - δ) * kt - gt - kt1

/-- The after-tax gross return on capital, `(1 − τ_k)(f'(k) − δ) + 1` (LS, (11.6.2), p. 404). -/
def eqGrossCap (f' : ℝ → ℝ) (δ τk k : ℝ) : ℝ := (1 - τk) * (f' k - δ) + 1

/-- `R̄_{t+1} = (1 + τ_{ct})/(1 + τ_{c,t+1})·[(1 − τ_{k,t+1})(f'(k_{t+1}) − δ) + 1]`
(LS, (11.6.8e), p. 407). -/
noncomputable def eqRbar (f' : ℝ → ℝ) (δ τct τct1 τkt1 kt1 : ℝ) : ℝ :=
  (1 + τct) / (1 + τct1) * eqGrossCap f' δ τkt1 kt1

/-- The function `H(k_t, k_{t+1}, k_{t+2}; z_t, z_{t+1})` of (11.6.4) (LS, p. 405), the left
side of (11.6.2), with `z = (g, τ_k, τ_c)`. -/
noncomputable def eqH (β δ : ℝ) (f f' du : ℝ → ℝ) (kt kt1 kt2 gt τct gt1 τkt1 τct1 : ℝ) : ℝ :=
  du (eqCons f δ kt gt kt1) / (1 + τct)
    - β * (du (eqCons f δ kt1 gt1 kt2) / (1 + τct1)) * eqGrossCap f' δ τkt1 kt1

/-- **(11.6.2)** (LS, p. 404): substituting (11.5.6b) `q_t = βᵗu'(c_t)/(1 + τ_{ct})`, (11.5.7)
`η_t = f'(k_t)` and (11.6.1) into the no-arbitrage condition (11.5.2) gives
`H(k_t, k_{t+1}, k_{t+2}; z_t, z_{t+1}) = 0`. -/
theorem eq_11_6_2 {β δ : ℝ} {f f' du : ℝ → ℝ} {q k g τc τk η : ℕ → ℝ} (hβ : 0 < β)
    (hq : ∀ t, q t = β ^ t * du (eqCons f δ (k t) (g t) (k (t + 1))) / (1 + τc t))
    (hη : ∀ t, η t = f' (k t))
    (hna : ∀ t, q t = ((1 - τk (t + 1)) * (η (t + 1) - δ) + 1) * q (t + 1)) (t : ℕ) :
    eqH β δ f f' du (k t) (k (t + 1)) (k (t + 2)) (g t) (τc t) (g (t + 1)) (τk (t + 1))
      (τc (t + 1)) = 0 := by
  have h := hna t
  rw [hq t, hq (t + 1), hη (t + 1)] at h
  unfold eqH eqGrossCap
  have hb : β ^ t ≠ 0 := pow_ne_zero t hβ.ne'
  rw [pow_succ] at h
  have : β ^ t * (du (eqCons f δ (k t) (g t) (k (t + 1))) / (1 + τc t)
      - β * (du (eqCons f δ (k (t + 1)) (g (t + 1)) (k (t + 2))) / (1 + τc (t + 1)))
        * ((1 - τk (t + 1)) * (f' (k (t + 1)) - δ) + 1)) = 0 := by
    rw [mul_sub, mul_div_assoc', h]
    ring
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hb
  · exact h0

/-- **(11.6.3)** (LS, p. 404): with `1 + τ_{c,t+1} ≠ 0`, (11.6.2) is
`u'(c_t) = βu'(c_{t+1})(1 + τ_{ct})/(1 + τ_{c,t+1})[(1 − τ_{k,t+1})(f'(k_{t+1}) − δ) + 1]`,
i.e. `u'(c_t) = βu'(c_{t+1})R̄_{t+1}`. -/
theorem eq_11_6_3 {β δ : ℝ} {f f' du : ℝ → ℝ} {kt kt1 kt2 gt τct gt1 τkt1 τct1 : ℝ}
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0) :
    eqH β δ f f' du kt kt1 kt2 gt τct gt1 τkt1 τct1 = 0 ↔
      du (eqCons f δ kt gt kt1) =
        β * du (eqCons f δ kt1 gt1 kt2) * eqRbar f' δ τct τct1 τkt1 kt1 := by
  unfold eqH eqRbar
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- LS, p. 404 (converse direction): if prices are (11.5.6b) and (11.6.3) holds, then the
no-arbitrage condition (11.5.2) holds with `η = f'(k)`. -/
theorem eq_11_6_3_converse {β δ : ℝ} {f f' du : ℝ → ℝ} {q k g τc τk : ℕ → ℝ}
    (hq : ∀ t, q t = β ^ t * du (eqCons f δ (k t) (g t) (k (t + 1))) / (1 + τc t))
    (hτ : ∀ t, 1 + τc t ≠ 0)
    (heu : ∀ t, du (eqCons f δ (k t) (g t) (k (t + 1))) =
      β * du (eqCons f δ (k (t + 1)) (g (t + 1)) (k (t + 2))) *
        eqRbar f' δ (τc t) (τc (t + 1)) (τk (t + 1)) (k (t + 1))) (t : ℕ) :
    q t = ((1 - τk (t + 1)) * (f' (k (t + 1)) - δ) + 1) * q (t + 1) := by
  rw [hq t, hq (t + 1), heu t]
  unfold eqRbar eqGrossCap
  have h0 := hτ t
  have h1 := hτ (t + 1)
  field_simp
  ring

/-- **(11.6.8e)** (LS, p. 407): under no-arbitrage,
`R̄_{t+1} = (1 + τ_{ct})/(1 + τ_{c,t+1})·R_{t,t+1}`
with `R_{t,t+1} = q_t/q_{t+1}`. -/
theorem eq_11_6_8e {δ qt qt1 τct τct1 τkt1 kt1 : ℝ} {f' : ℝ → ℝ} (hq : 0 < qt1)
    (hna : qt = eqGrossCap f' δ τkt1 kt1 * qt1) :
    eqRbar f' δ τct τct1 τkt1 kt1 = (1 + τct) / (1 + τct1) * (qt / qt1) := by
  unfold eqRbar
  rw [hna, mul_div_cancel_right₀ _ hq.ne']

/-- **(11.6.8f)** (LS, p. 407):
`R_{t,t+1}⁻¹ = m_{t,t+1} = βu'(c_{t+1})/u'(c_t)·(1 + τ_{ct})/(1 + τ_{c,t+1})`
when `q_t = βᵗu'(c_t)/(1 + τ_{ct})`. -/
theorem eq_11_6_8f {β dut dut1 τct τct1 : ℝ} (t : ℕ) (hβ : 0 < β) (hdu : dut ≠ 0)
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0) :
    (β ^ (t + 1) * dut1 / (1 + τct1)) / (β ^ t * dut / (1 + τct)) =
      β * dut1 / dut * ((1 + τct) / (1 + τct1)) := by
  have hb : β ^ t ≠ 0 := pow_ne_zero t hβ.ne'
  rw [pow_succ]
  field_simp

/-- **(11.6.8g)** (LS, p. 407): `r_{t,t+1} ≡ R_{t,t+1} − 1 = (1 − τ_{k,t+1})(f'(k_{t+1}) − δ)`. -/
theorem eq_11_6_8g {δ qt qt1 τkt1 kt1 : ℝ} {f' : ℝ → ℝ} (hq : 0 < qt1)
    (hna : qt = eqGrossCap f' δ τkt1 kt1 * qt1) : qt / qt1 - 1 = (1 - τkt1) * (f' kt1 - δ) := by
  rw [hna, mul_div_cancel_right₀ _ hq.ne']
  unfold eqGrossCap
  ring

/-- **(11.6.8h)** (LS, p. 407): `u'(c_t) = βu'(c_{t+1})R̄_{t+1}` is (11.6.3). -/
theorem eq_11_6_8h {β δ : ℝ} {f f' du : ℝ → ℝ} {kt kt1 kt2 gt τct gt1 τkt1 τct1 : ℝ}
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0)
    (hH : eqH β δ f f' du kt kt1 kt2 gt τct gt1 τkt1 τct1 = 0) :
    du (eqCons f δ kt gt kt1) =
      β * du (eqCons f δ kt1 gt1 kt2) * eqRbar f' δ τct τct1 τkt1 kt1 :=
  (eq_11_6_3 hτ0 hτ1).mp hH

/-- LS, p. 407: equivalently `R̄_{t+1}⁻¹ = βu'(c_{t+1})/u'(c_t)` (when
`u'(c_t) ≠ 0`). -/
theorem eq_11_6_8h_inv {β dut dut1 Rb : ℝ} (hdu : dut ≠ 0)
    (h : dut = β * dut1 * Rb) : Rb⁻¹ = β * dut1 / dut := by
  have hb : β * dut1 ≠ 0 := by
    intro h0
    apply hdu
    rw [h, h0, zero_mul]
  rw [h, div_mul_eq_div_div, div_self hb, one_div]

/-- **(11.6.9)** (LS, p. 407): with CRRA marginal utility `u'(c) = c^{−γ}`, `γ > 0`, positive
consumption and `R̄_{t+1} > 0`, (11.6.8h) gives
`log(c_{t+1}/c_t) = γ⁻¹ log β + γ⁻¹ log R̄_{t+1}`. -/
theorem eq_11_6_9 {β γ ct ct1 Rb : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < ct) (hc1 : 0 < ct1)
    (hR : 0 < Rb) (h : ct ^ (-γ) = β * ct1 ^ (-γ) * Rb) :
    Real.log (ct1 / ct) = γ⁻¹ * Real.log β + γ⁻¹ * Real.log Rb := by
  have hl := congrArg Real.log h
  rw [Real.log_rpow hc, Real.log_mul (by positivity) hR.ne', Real.log_mul hβ.ne'
    (by positivity), Real.log_rpow hc1] at hl
  rw [Real.log_div hc1.ne' hc.ne']
  field_simp
  linarith

/-- **(11.6.6)–(11.6.7)** (LS, p. 405): at a steady state with constant policy `z = (g, τ_k, τ_c)`,
`u'(c̄) ≠ 0` and `1 + τ_c ≠ 0`, `H(k, k, k, z, z) = 0` iff `1 = β[(1 − τ_k)(f'(k) − δ) + 1]`.
Neither `g` nor `τ_c` enters the right side. -/
theorem eq_11_6_6_iff {β δ k g τc τk : ℝ} {f f' du : ℝ → ℝ}
    (hdu : du (eqCons f δ k g k) ≠ 0) (hτ : 1 + τc ≠ 0) :
    eqH β δ f f' du k k k g τc g τk τc = 0 ↔ 1 = β * eqGrossCap f' δ τk k := by
  unfold eqH
  constructor
  · intro h
    have : du (eqCons f δ k g k) / (1 + τc) * (1 - β * eqGrossCap f' δ τk k) = 0 := by
      rw [← h]
      ring
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (div_ne_zero hdu hτ)
    · linarith
  · intro h
    rw [mul_comm β, mul_assoc, ← h, mul_one, sub_self]

/-- **(11.6.7)** (LS, p. 405): with `β = 1/(1 + ρ)`, `ρ > −1` and `τ_k ≠ 1`, the steady-state
condition `1 = β[(1 − τ_k)(f'(k) − δ) + 1]` is `δ + ρ/(1 − τ_k) = f'(k)`. -/
theorem eq_11_6_7 {ρ δ τk k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hτ : τk ≠ 1) :
    1 = 1 / (1 + ρ) * eqGrossCap f' δ τk k ↔ δ + ρ / (1 - τk) = f' k := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have h2 : 1 - τk ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  unfold eqGrossCap
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [← h]
    field_simp
    ring

/-- LS, p. 405: `H(k, k, k, z, z)` does not depend on `g` or `τ_c` once `u'(c̄) ≠ 0`: a steady
state for one `(g, τ_c)` is a steady state for every other (with the same `τ_k`). -/
theorem eq_ss_indep_g_tauc {β δ k g g' τc τc' τk : ℝ} {f f' du : ℝ → ℝ}
    (hdu : du (eqCons f δ k g k) ≠ 0) (hdu' : du (eqCons f δ k g' k) ≠ 0) (hτ : 1 + τc ≠ 0)
    (hτ' : 1 + τc' ≠ 0) :
    eqH β δ f f' du k k k g τc g τk τc = 0 ↔ eqH β δ f f' du k k k g' τc' g' τk τc' = 0 := by
  rw [eq_11_6_6_iff hdu hτ, eq_11_6_6_iff hdu' hτ']

/-- LS, p. 405: when `f'` is strictly decreasing and `β(1 − τ_k) ≠ 0`, there is at most one
steady state. -/
theorem eq_ss_unique {β δ τk k k' : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f') (hβ : β ≠ 0)
    (hτ : τk ≠ 1) (h : 1 = β * eqGrossCap f' δ τk k) (h' : 1 = β * eqGrossCap f' δ τk k') :
    k = k' := by
  have h2 : 1 - τk ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  have : f' k = f' k' := by
    unfold eqGrossCap at h h'
    have : β * (1 - τk) * (f' k - f' k') = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 hβ
      · exact absurd h1 h2
    · linarith
  exact hf.injective this

/-- LS, p. 405: with `τ_k = 0` the steady state is the "augmented golden rule" `ρ + δ = f'(k)`,
the asymptotic capital stock of the planner with `g_t` deducted from output. -/
theorem eq_golden_rule {ρ δ k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) :
    1 = 1 / (1 + ρ) * eqGrossCap f' δ 0 k ↔ ρ + δ = f' k := by
  rw [eq_11_6_7 hρ zero_ne_one, sub_zero, div_one, add_comm]

/-- **(11.6.10)** (LS, p. 408): at a steady state with constant taxes, `R̄ = 1 + ρ`. -/
theorem eq_11_6_10 {ρ δ τc τk k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hτc : 1 + τc ≠ 0)
    (hss : 1 = 1 / (1 + ρ) * eqGrossCap f' δ τk k) : eqRbar f' δ τc τc τk k = 1 + ρ := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  unfold eqRbar
  rw [div_self hτc, one_mul]
  field_simp at hss
  linarith

/-- LS, p. 405, with `f(k) = k^α` (`f'(k) = αk^{α−1}`) as in §11.9: the steady state exists and
is AKMM's `lrRatio`, `k̄ = (α(1 − τ_k)/(ρ + δ(1 − τ_k)))^{1/(1−α)}` with `ρ = (1 − β)/β`. -/
theorem eq_cd_steady_state {α β δ τk : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τk < 1) :
    0 < AKMM.FiscalPolicy.lrRatio α β δ τk ∧
      1 = β * eqGrossCap (fun x => α * x ^ (α - 1)) δ τk (AKMM.FiscalPolicy.lrRatio α β δ τk) := by
  have hρ : 0 < AKMM.FiscalPolicy.lrRho β := div_pos (by linarith) hβ0
  have h1 : 0 < 1 - τk := by linarith
  have hs : 0 < AKMM.FiscalPolicy.lrS α β δ τk := by
    unfold AKMM.FiscalPolicy.lrS
    positivity
  have hpos : 0 < AKMM.FiscalPolicy.lrRatio α β δ τk := by
    unfold AKMM.FiscalPolicy.lrRatio
    positivity
  refine ⟨hpos, ?_⟩
  have hpow : AKMM.FiscalPolicy.lrRatio α β δ τk ^ (α - 1) =
      (AKMM.FiscalPolicy.lrS α β δ τk)⁻¹ := by
    unfold AKMM.FiscalPolicy.lrRatio
    have hα : (1 : ℝ) - α ≠ 0 := (by linarith : (0 : ℝ) < 1 - α).ne'
    rw [← Real.rpow_mul hs.le, show 1 / (1 - α) * (α - 1) = -1 by field_simp; ring,
      Real.rpow_neg_one]
  unfold eqGrossCap
  beta_reduce
  rw [hpow]
  unfold AKMM.FiscalPolicy.lrS AKMM.FiscalPolicy.lrRho
  field_simp
  ring

/-- LS, p. 405, `f(k) = k^α`: every positive steady state is `lrRatio` (AKMM's (15.11)). -/
theorem eq_cd_steady_unique {α β δ τk k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hτ : τk < 1) (hk : 0 < k) (h : 1 = β * eqGrossCap (fun x => α * x ^ (α - 1)) δ τk k) :
    k = AKMM.FiscalPolicy.lrRatio α β δ τk := by
  refine AKMM.FiscalPolicy.eq_15_11 hα0 hα1 hβ hτ hk ?_
  unfold eqGrossCap at h
  beta_reduce at h
  linarith

/-- LS, p. 410 (§11.8, item 4) and p. 405: with `f(k) = k^α` the steady-state capital stock is
strictly decreasing in `τ_k < 1`, so a constant capital tax distorts. -/
theorem eq_cd_steady_antitone {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    StrictAntiOn (AKMM.FiscalPolicy.lrRatio α β δ) (Set.Iio 1) :=
  AKMM.FiscalPolicy.lr_ratio_strictAntiOn hα0 hα1 hβ0 hβ1 hδ

end LS.FiscalPoliciesGrowth
