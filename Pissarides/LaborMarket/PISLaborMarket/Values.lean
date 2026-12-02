/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISLaborMarket.Matching

/-!
# §§1.2–1.3: job creation and workers

Pissarides, §1.2, pp. 10–12, and §1.3, pp. 13–15. In the steady state the asset-value equations
are stationary relations between constants, so each is solved by algebra (decision 4).

* `eq_1_6`, `eq_1_7`: the vacancy value `rV = −pc + q(θ)(J − V)` (1.6); with free entry `V = 0`
  it gives `J = pc/q(θ)` (1.7).
* `eq_1_8`, `values_J_presentValue`: `rJ = p − w − λJ` (1.8) gives `J = (p − w)/(r + λ)`, the
  present value `∫_0^∞ e^{−(r+λ)t}(p − w) dt` of the flow profit of a job that ends at rate `λ`.
* `eq_1_9`, `values_jobCreation_anti`: (1.7) and (1.8) give the job creation condition
  `p − w − (r + λ)pc/q(θ) = 0` (1.9), a downward-sloping curve in `(θ, w)` space.
* `eq_1_12_13`: (1.10)–(1.11) solve to (1.12)–(1.13), with `W − U = (w − z)/(r + λ + θq(θ))`;
  `values_W_ge_U_iff`: `W ≥ U` iff `w ≥ z` (p. 14); `values_rW_gt_rU`: with discounting the
  employed have higher permanent income, `rW − rU = r(w − z)/(r + λ + θq(θ))`;
  `values_no_discounting`: without discounting the two permanent incomes coincide, both equal
  to the time-average income `u*z + (1 − u*)w`, `u* = λ/(λ + θq(θ))` (pp. 14–15).

Throughout `f` stands for the job-finding rate `θq(θ)` and `qθ` for the job-filling rate `q(θ)`.
-/

namespace Pissarides.LaborMarket

open Filter Topology

/-- Pissarides, (1.6), p. 11: the stationary value of a vacancy: `rV = −pc + q(θ)(J − V)` iff
`V = (q(θ)J − pc)/(r + q(θ))` (for `r + q(θ) ≠ 0`). -/
theorem eq_1_6 {r qθ p c J V : ℝ} (h : r + qθ ≠ 0) :
    r * V = -(p * c) + qθ * (J - V) ↔ V = (qθ * J - p * c) / (r + qθ) := by
  rw [eq_div_iff h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (1.7), p. 11: with free entry, `V = 0`, the vacancy equation (1.6) holds iff
`J = pc/q(θ)`: the expected profit from a new job equals the expected cost of hiring. -/
theorem eq_1_7 {r qθ p c J : ℝ} (hq : 0 < qθ) :
    r * 0 = -(p * c) + qθ * (J - 0) ↔ J = p * c / qθ := by
  rw [eq_div_iff hq.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, (1.8), p. 12: the stationary value of a filled job: `rJ = p − w − λJ` iff
`J = (p − w)/(r + λ)` (for `r + λ ≠ 0`). -/
theorem eq_1_8 {r lam p w J : ℝ} (h : r + lam ≠ 0) :
    r * J = p - w - lam * J ↔ J = (p - w) / (r + lam) := by
  rw [eq_div_iff h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (1.8), p. 12 ("a perfect capital market, an infinite horizon"): the solution
`J = (p − w)/(r + λ)` of (1.8) is the present value at rate `r` of the flow `p − w` received
until the job is destroyed at Poisson rate `λ`, `∫_0^∞ e^{−(r+λ)t}(p − w) dt`. -/
theorem values_J_presentValue {r lam p w : ℝ} (h : 0 < r + lam) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r + lam) * t) * (p - w) = (p - w) / (r + lam) := by
  have h1 := (AKMM.ContinuousTime.poisson_expected_duration h).2
  rw [MeasureTheory.integral_mul_const] at h1
  rw [MeasureTheory.integral_mul_const]
  have e : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r + lam) * t) = 1 / (r + lam) := by
    rw [eq_div_iff h.ne']; exact h1
  rw [e]; ring

/-- Pissarides, (1.9), p. 12: substituting `J` from (1.8) into (1.7) gives the job creation
condition `p − w − (r + λ)pc/q(θ) = 0`; conversely (1.9) and `J = pc/q(θ)` give (1.8). -/
theorem eq_1_9 {r lam qθ p c w J : ℝ} (h7 : J = p * c / qθ) :
    r * J = p - w - lam * J ↔ p - w - (r + lam) * (p * c) / qθ = 0 := by
  rw [h7]
  constructor
  · intro h
    have e : (r + lam) * (p * c) / qθ = r * (p * c / qθ) + lam * (p * c / qθ) := by ring
    rw [e]; linarith
  · intro h
    have e : (r + lam) * (p * c) / qθ = r * (p * c / qθ) + lam * (p * c / qθ) := by ring
    rw [e] at h; linarith

/-- Pissarides, p. 12: "(1.9) can be represented by a downward-sloping curve in `θ, w` space":
for `p, c > 0`, `r + λ > 0` and `q` positive and strictly decreasing, the job creation wage
`w(θ) = p − (r + λ)pc/q(θ)` is strictly decreasing in `θ`. -/
theorem values_jobCreation_anti {q : ℝ → ℝ} {r lam p c : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) :
    StrictAntiOn (fun θ => p - (r + lam) * (p * c) / q θ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hqx := hq x hx
  have hqy := hq y hy
  have hlt := hanti hx hy hxy
  have hK : 0 < (r + lam) * (p * c) := by positivity
  simp only
  have : (r + lam) * (p * c) / q x < (r + lam) * (p * c) / q y :=
    div_lt_div_of_pos_left hK hqy hlt
  linarith

/-- Pissarides, (1.12)–(1.13), p. 14: the worker's asset equations `rU = z + f(W − U)` (1.10) and
`rW = w + λ(U − W)` (1.11), `f = θq(θ)`, give `W − U = (w − z)/(r + λ + f)`,
`rU = ((r + λ)z + fw)/(r + λ + f)` and `rW = (λz + (r + f)w)/(r + λ + f)`. -/
theorem eq_1_12_13 {r lam f z w U W : ℝ} (hs : 0 < r + lam + f)
    (h10 : r * U = z + f * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    W - U = (w - z) / (r + lam + f) ∧
      r * U = ((r + lam) * z + f * w) / (r + lam + f) ∧
      r * W = (lam * z + (r + f) * w) / (r + lam + f) := by
  have hd : W - U = (w - z) / (r + lam + f) := by
    rw [eq_div_iff hs.ne']; linarith
  refine ⟨hd, ?_, ?_⟩
  · rw [h10, hd]; field_simp; ring
  · rw [h11, show U - W = -(W - U) by ring, hd]; field_simp; ring

/-- Pissarides, p. 14: "workers stay in their jobs for as long as `W ≥ U`. The necessary and
sufficient condition for this to hold is `w ≥ z`." -/
theorem values_W_ge_U_iff {r lam f z w U W : ℝ} (hs : 0 < r + lam + f)
    (h10 : r * U = z + f * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    U ≤ W ↔ z ≤ w := by
  have hd := (eq_1_12_13 hs h10 h11).1
  constructor
  · intro h
    have : 0 ≤ (w - z) / (r + lam + f) := by rw [← hd]; linarith
    have := (div_nonneg_iff.mp this)
    rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
    · linarith
    · linarith
  · intro h
    have : 0 ≤ (w - z) / (r + lam + f) := div_nonneg (by linarith) hs.le
    linarith

/-- Pissarides, p. 14: "with discounting, employed workers have higher permanent incomes than
unemployed workers": `rW − rU = r(w − z)/(r + λ + f)`, positive when `r > 0` and `w > z`. -/
theorem values_rW_gt_rU {r lam f z w U W : ℝ} (hs : 0 < r + lam + f)
    (h10 : r * U = z + f * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    r * W - r * U = r * (w - z) / (r + lam + f) ∧ (0 < r → z < w → r * U < r * W) := by
  have hd := (eq_1_12_13 hs h10 h11).1
  have e : r * W - r * U = r * (w - z) / (r + lam + f) := by
    rw [← mul_sub, hd]; ring
  refine ⟨e, fun hr hzw => ?_⟩
  have : 0 < r * (w - z) / (r + lam + f) := div_pos (mul_pos hr (by linarith)) hs
  linarith

/-- Pissarides, pp. 14–15: "without discounting, unemployed workers are not worse off than
employed workers in permanent-income terms": at `r = 0` the right-hand sides of (1.12) and (1.13)
coincide, both equal to `u*z + (1 − u*)w` with `u* = λ/(λ + f)`, the time average of income over
spells of unemployment and employment. -/
theorem values_no_discounting {lam f z w : ℝ} (hs : 0 < lam + f) :
    ((0 + lam) * z + f * w) / (0 + lam + f) = (lam * z + (0 + f) * w) / (0 + lam + f) ∧
      (lam * z + (0 + f) * w) / (0 + lam + f) =
        lam / (lam + f) * z + (1 - lam / (lam + f)) * w := by
  simp only [zero_add]
  refine ⟨trivial, ?_⟩
  field_simp
  ring

end Pissarides.LaborMarket
