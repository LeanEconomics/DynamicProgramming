/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The sequential government budget constraint (LS §11.4, pp. 395–399)

Given positive time-0 prices `q_t`, tax collections `T_t` and purchases `g_t` with a summable
present value of surpluses, we define government debt
`B_t = ∑_{s>t} (q_s/q_t)(T_s − g_s)` (11.4.3) and prove:

* the time-0 deficit equals the present value of future surpluses under (11.4.1)
  (`eq_11_4_1_deficit`), and (11.4.2) holds at `t = 0` with `B_{−1} = 0` (`footnote_5`);
* the period-by-period budget constraints (11.4.2) and (11.4.4) (`eq_11_4_2`, `eq_11_4_4`);
* the finite-horizon representation
  `B_t = ∑_{s=t+1}^{t+n} (q_s/q_t)(T_s − g_s) + (q_{t+n}/q_t)B_{t+n}`
  (`gd_finite_horizon`) and the no-Ponzi condition `q_T B_T → 0`, with `q_T B_{T+1} → 0` when gross
  interest rates are bounded (`gd_no_ponzi`, `gd_no_ponzi_shift`);
* irrelevance of the maturity structure (§11.4.1): one-period debt and consols both satisfy
  (11.4.6) (`gd_one_period_value`, `gd_consol_value`), and for every payment stream with value
  `B_t` the one-period holding return is `R_{t,t+1}B_t`, so net returns `r_{t,t+1}B_t` do not
  depend on the maturity structure (`gd_holding_return`, `gd_net_return_independent`).

Departure: the book's no-Ponzi limit is `q_T B_{T+1} → 0`; it follows from `q_T B_T → 0` only
when the gross rates `q_T/q_{T+1}` are bounded, which we assume for that version.
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- The present value at `t`, in time-`t` goods, of payments `x_s` for `s > t`:
`(q_t)⁻¹ ∑_{s ≥ t+1} q_s x_s` (LS, (11.4.3) and (11.4.5), pp. 396 and 398). -/
noncomputable def gdValue (q x : ℕ → ℝ) (t : ℕ) : ℝ :=
  (q t)⁻¹ * ∑' s, q (s + (t + 1)) * x (s + (t + 1))

/-- Government debt `B_t = ∑_{s>t} (q_s/q_t)(T_s − g_s)` (LS, (11.4.3), p. 396). -/
noncomputable def govDebt (q T g : ℕ → ℝ) (t : ℕ) : ℝ := gdValue q (fun s => T s - g s) t

/-- The one-step recursion behind (11.4.2): `q_t V_t = q_{t+1} x_{t+1} + q_{t+1} V_{t+1}`. -/
theorem gd_value_step {q x : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hs : Summable fun s => q s * x s)
    (t : ℕ) : q t * gdValue q x t = q (t + 1) * x (t + 1) + q (t + 1) * gdValue q x (t + 1) := by
  unfold gdValue
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hq t).ne', mul_inv_cancel₀ (hq (t + 1)).ne',
    one_mul, one_mul]
  have h1 : Summable fun s => q (s + (t + 1)) * x (s + (t + 1)) :=
    (summable_nat_add_iff (t + 1)).mpr hs
  rw [h1.tsum_eq_zero_add]
  simp only [zero_add]
  congr 1
  refine tsum_congr fun s => ?_
  rw [show s + 1 + (t + 1) = s + (t + 1 + 1) by ring]

/-- LS, p. 396: under (11.4.1), `∑ q_t(g_t − T_t) = 0`, the time-0 deficit `g₀ − T₀` equals the
present value `B₀` of future surpluses. -/
theorem eq_11_4_1_deficit {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hs : Summable fun s => q s * (T s - g s)) (h411 : ∑' s, q s * (g s - T s) = 0) :
    g 0 - T 0 = govDebt q T g 0 := by
  have h0 : ∑' s, q s * (T s - g s) = 0 := by
    have : (fun s => q s * (T s - g s)) = fun s => -(q s * (g s - T s)) := by
      funext s
      ring
    rw [this, tsum_neg, h411, neg_zero]
  rw [hs.tsum_eq_zero_add] at h0
  unfold govDebt gdValue
  simp only [zero_add] at h0 ⊢
  have hq0 := (hq 0).ne'
  field_simp
  linarith

/-- LS, p. 396, footnote 5: with `B_{−1} = 0`, (11.4.2) also holds at `t = 0`:
`g₀ = T₀ + B₀`. -/
theorem footnote_5 {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hs : Summable fun s => q s * (T s - g s)) (h411 : ∑' s, q s * (g s - T s) = 0) :
    g 0 + 0 = T 0 + govDebt q T g 0 := by
  have := eq_11_4_1_deficit hq hs h411
  linarith

/-- **(11.4.2)** (LS, p. 396): `g_{t+1} + R_{t,t+1}B_t = T_{t+1} + B_{t+1}`, where
`R_{t,t+1} = q_t/q_{t+1}`. -/
theorem eq_11_4_2 {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hs : Summable fun s => q s * (T s - g s)) (t : ℕ) :
    g (t + 1) + q t / q (t + 1) * govDebt q T g t = T (t + 1) + govDebt q T g (t + 1) := by
  have h := gd_value_step hq hs t
  unfold govDebt at h ⊢
  have hq1 := (hq (t + 1)).ne'
  rw [div_mul_eq_mul_div, h]
  field_simp
  ring

/-- **(11.4.4)** (LS, p. 397): `B_{t+1} − B_t = g_{t+1} − T_{t+1} + r_{t,t+1}B_t`, where
`r_{t,t+1} = R_{t,t+1} − 1`: the change in debt is the gross-of-interest deficit. -/
theorem eq_11_4_4 {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hs : Summable fun s => q s * (T s - g s)) (t : ℕ) :
    govDebt q T g (t + 1) - govDebt q T g t =
      g (t + 1) - T (t + 1) + (q t / q (t + 1) - 1) * govDebt q T g t := by
  have := eq_11_4_2 hq hs t
  linarith

/-- LS, p. 397: `B_t = ∑_{i<n} (q_{t+1+i}/q_t)(T_{t+1+i} − g_{t+1+i}) + (q_{t+n}/q_t)B_{t+n}`. -/
theorem gd_finite_horizon {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hs : Summable fun s => q s * (T s - g s)) (t n : ℕ) :
    govDebt q T g t = ∑ i ∈ range n, q (t + 1 + i) / q t * (T (t + 1 + i) - g (t + 1 + i))
      + q (t + n) / q t * govDebt q T g (t + n) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, add_zero]
    rw [div_self (hq t).ne', one_mul]
  | succ n ih =>
    have h := gd_value_step hq hs (t + n)
    unfold govDebt at h ih ⊢
    rw [ih, sum_range_succ, show t + (n + 1) = t + n + 1 by ring,
      show t + 1 + n = t + n + 1 by ring]
    have hqt := (hq t).ne'
    have key : q (t + n) / q t * gdValue q (fun s => T s - g s) (t + n) =
        q (t + n + 1) / q t * (T (t + n + 1) - g (t + n + 1)) +
          q (t + n + 1) / q t * gdValue q (fun s => T s - g s) (t + n + 1) := by
      rw [div_mul_eq_mul_div, h]
      field_simp
    rw [key]
    ring

/-- LS, p. 397: `q_T B_T` is the tail `∑_{s>T} q_s(T_s − g_s)`. -/
theorem gd_qB_tail {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t) (t : ℕ) :
    q t * govDebt q T g t = ∑' s, q (s + (t + 1)) * (T (s + (t + 1)) - g (s + (t + 1))) := by
  unfold govDebt gdValue
  rw [← mul_assoc, mul_inv_cancel₀ (hq t).ne', one_mul]

/-- LS, p. 397: the Arrow–Debreu budget enforces the no-Ponzi condition `q_T B_T → 0`. -/
theorem gd_no_ponzi {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t) :
    Tendsto (fun t => q t * govDebt q T g t) atTop (𝓝 0) := by
  simp only [gd_qB_tail hq]
  have h := tendsto_sum_nat_add fun s => q s * (T s - g s)
  exact (h.comp (tendsto_add_atTop_nat 1)).congr fun t => rfl

/-- LS, p. 397: `lim_T q_T B_{T+1} = 0`, when the gross rates `q_T/q_{T+1}` are bounded. -/
theorem gd_no_ponzi_shift {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t) {M : ℝ}
    (hM : ∀ t, q t / q (t + 1) ≤ M) :
    Tendsto (fun t => q t * govDebt q T g (t + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun t => q (t + 1) * govDebt q T g (t + 1)) atTop (𝓝 0) :=
    (gd_no_ponzi (T := T) (g := g) hq).comp (tendsto_add_atTop_nat 1)
  have hb : ∀ t, |q t * govDebt q T g (t + 1)| ≤ M * |q (t + 1) * govDebt q T g (t + 1)| := by
    intro t
    have he : q t * govDebt q T g (t + 1) =
        q t / q (t + 1) * (q (t + 1) * govDebt q T g (t + 1)) := by
      field_simp [(hq (t + 1)).ne']
    rw [he, abs_mul, abs_of_pos (div_pos (hq t) (hq (t + 1)))]
    exact mul_le_mul_of_nonneg_right (hM t) (abs_nonneg _)
  have h2 : Tendsto (fun t => M * |q (t + 1) * govDebt q T g (t + 1)|) atTop (𝓝 0) := by
    simpa using h.abs.const_mul M
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero (fun t => abs_nonneg _) hb h2)

/-- One-period debt (LS, §11.4.1, item 1, p. 398): the stream paying
`ξ̄ᵗ = (q_t/q_{t+1})B_t` at `t + 1` and nothing later. -/
noncomputable def gdOnePeriod (q : ℕ → ℝ) (B : ℝ) (t : ℕ) (s : ℕ) : ℝ :=
  if s = t + 1 then q t / q (t + 1) * B else 0

/-- LS, p. 398: one-period debt satisfies (11.4.6): its value at `t` is `B`. -/
theorem gd_one_period_value {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) (B : ℝ) (t : ℕ) :
    gdValue q (gdOnePeriod q B t) t = B := by
  unfold gdValue gdOnePeriod
  rw [tsum_eq_single 0]
  · simp only [zero_add, ↓reduceIte]
    field_simp [(hq t).ne', (hq (t + 1)).ne']
  · intro s hs
    have : s + (t + 1) ≠ t + 1 := by omega
    simp only [this, ↓reduceIte, mul_zero]

/-- A consol (LS, §11.4.1, item 2, p. 398): a constant coupon `ξ̂ᵗ` at every `s > t` with
`ξ̂ᵗ ∑_{s>t} q_s/q_t = B`. -/
noncomputable def gdConsol (q : ℕ → ℝ) (B : ℝ) (t : ℕ) (_s : ℕ) : ℝ :=
  B / gdValue q (fun _ => 1) t

/-- LS, p. 398: consols satisfy (11.4.6), provided the annuity value `∑_{s>t} q_s/q_t` is
finite and positive. -/
theorem gd_consol_value {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) (B : ℝ) (t : ℕ)
    (ha : Summable q) : gdValue q (gdConsol q B t) t = B := by
  have hpos : 0 < gdValue q (fun _ => 1) t := by
    unfold gdValue
    simp only [mul_one]
    have hsum : Summable fun s => q (s + (t + 1)) := (summable_nat_add_iff (t + 1)).mpr ha
    exact mul_pos (inv_pos.mpr (hq t)) (hsum.tsum_pos (fun s => (hq _).le) 0 (hq _))
  have : gdValue q (gdConsol q B t) t = B / gdValue q (fun _ => 1) t *
      gdValue q (fun _ => 1) t := by
    unfold gdConsol gdValue
    simp only [mul_one]
    rw [tsum_mul_right]
    ring
  rw [this, div_mul_cancel₀ _ hpos.ne']

/-- LS, p. 399: for any payment stream `ξ` of finite value with `V_t(ξ) = B_t`, the one-period
holding return — the payment at `t + 1` plus the value of the rest — is `R_{t,t+1}B_t`. -/
theorem gd_holding_return {q ξ : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hs : Summable fun s => q s * ξ s)
    {B : ℝ} (t : ℕ) (hB : gdValue q ξ t = B) :
    ξ (t + 1) + gdValue q ξ (t + 1) = q t / q (t + 1) * B := by
  have h := gd_value_step hq hs t
  rw [hB] at h
  have hq1 := (hq (t + 1)).ne'
  field_simp
  linarith

/-- LS, p. 399: the net return `r_{t,t+1}B_t` on government debt is the same for every maturity
structure `ξ` satisfying (11.4.6). -/
theorem gd_net_return_independent {q ξ ζ : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hξ : Summable fun s => q s * ξ s) (hζ : Summable fun s => q s * ζ s) (t : ℕ)
    (h : gdValue q ξ t = gdValue q ζ t) :
    ξ (t + 1) + gdValue q ξ (t + 1) - gdValue q ξ t =
      ζ (t + 1) + gdValue q ζ (t + 1) - gdValue q ζ t := by
  rw [gd_holding_return hq hξ t rfl, gd_holding_return hq hζ t rfl, h]

end LS.FiscalPoliciesGrowth
