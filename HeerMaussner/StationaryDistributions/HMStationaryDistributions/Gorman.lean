/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Gorman preferences

Heer and Maußner (HM), §8.2.2, pp. 425–429 (following Chatterjee 1994). Household `i` has
budget (8.18) `aᵢₜ₊₁ = yᵢₜ + (1 + rₜ)aᵢₜ − cᵢₜ`. Proved here:

* the present-value form of the iterated budget, `pₜaₜ₊₁ = a₀ + Σ_{τ≤t} p_τ(y_τ − c_τ)` with
  `pₜ = 1/Π_{j≤t}(1 + r_j)` (`eq_8_18_pv`), and the intertemporal budget (8.19) under the
  transversality condition (`eq_8_19`);
* sufficiency of the first-order conditions for any utility with the tangent-line (concavity)
  inequality: if `βᵗu′(c*ₜ) = λpₜ`, `λ ≥ 0`, then `c*` maximises `Σβᵗu(cₜ)` among positive plans
  that cost no more (`gorman_foc_sufficient`);
* logarithmic utility (8.21): the first-order condition (8.23) and the multiplier (8.24) give
  `cₜ = βᵗ(1 − β)W/pₜ` (8.25) with `W = a₀ + Σp_τy_τ` (`eq_8_24`, `eq_8_25_budget`), and this plan
  is optimal (`eq_8_25_optimal`);
* CRRA utility `c^{1−η}/(1 − η)` (`η > 0`, `η ≠ 1`): the tangent inequality (`crra_tangent`),
  the plan `cₜ = (βᵗ/pₜ)^{1/η}W/S`, `S = Σpₜ(βᵗ/pₜ)^{1/η}`, satisfies the first-order condition
  and the budget (`gorman_crra_foc`, `gorman_crra_budget`) and is optimal
  (`gorman_crra_optimal`) — the book's "one can easily show" (p. 428);
* Gorman aggregation (8.26): consumption is linear in wealth with a slope common to all
  households, so mean consumption depends only on mean wealth `A₀ + Σpₜȳₜ`
  (`eq_8_26`, `gorman_mean_wealth`).

**Departures.** The book takes the limit in (8.19) without summability hypotheses; here the
present values of income and consumption are summable and the objective sums are assumed to
exist. With `pₜ = 1/Π_{j=0}^{t}(1 + r_j)`, `p₀ = 1/(1 + r₀)` (`gormanPrice_zero`), so `pₜ` is the
price of period-`t` consumption in units of beginning-of-period-0 wealth, not "of the good at
time 0" (p. 426); the formulas (8.24)–(8.26) are unaffected.
-/

namespace HM.StationaryDistributions

open Finset Filter Topology

/-! ### The intertemporal budget -/

/-- HM, p. 426: the price `pₜ = 1/Π_{j=0}^{t}(1 + r_j)`. -/
noncomputable def gormanPrice (r : ℕ → ℝ) (t : ℕ) : ℝ := 1 / ∏ j ∈ range (t + 1), (1 + r j)

/-- HM, p. 426: `p₀ = 1/(1 + r₀)`, so `p₀ ≠ 1` unless `r₀ = 0`. -/
theorem gormanPrice_zero (r : ℕ → ℝ) : gormanPrice r 0 = 1 / (1 + r 0) := by
  simp [gormanPrice]

/-- `p_{t+1}(1 + r_{t+1}) = pₜ`. -/
theorem gormanPrice_succ {r : ℕ → ℝ} (hr : ∀ t, 1 + r t ≠ 0) (t : ℕ) :
    gormanPrice r (t + 1) * (1 + r (t + 1)) = gormanPrice r t := by
  have hp : ∏ j ∈ range (t + 1), (1 + r j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => hr j
  simp only [gormanPrice, prod_range_succ _ (t + 1)]
  field_simp [hr (t + 1)]

/-- HM, p. 426: iterating the budget (8.18), `aₜ₊₁ = yₜ + (1 + rₜ)aₜ − cₜ`, and dividing by
`Π_{j≤t}(1 + r_j)` gives `pₜaₜ₊₁ = a₀ + Σ_{τ≤t} p_τ(y_τ − c_τ)`. -/
theorem eq_8_18_pv {r a y c : ℕ → ℝ} (hr : ∀ t, 1 + r t ≠ 0)
    (h18 : ∀ t, a (t + 1) = y t + (1 + r t) * a t - c t) (t : ℕ) :
    gormanPrice r t * a (t + 1) =
      a 0 + ∑ τ ∈ range (t + 1), gormanPrice r τ * (y τ - c τ) := by
  induction t with
  | zero =>
    rw [h18 0, gormanPrice_zero]
    simp only [zero_add, range_one, sum_singleton, gormanPrice_zero]
    field_simp [hr 0]
    ring
  | succ t ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, h18 (t + 1), ← gormanPrice_succ hr t]
    ring

/-- HM, (8.19), p. 427: with the transversality condition `pₜaₜ₊₁ → 0` and summable present
values, `a₀ + Σpₜyₜ = Σpₜcₜ`. -/
theorem eq_8_19 {r a y c : ℕ → ℝ} (hr : ∀ t, 1 + r t ≠ 0)
    (h18 : ∀ t, a (t + 1) = y t + (1 + r t) * a t - c t)
    (htvc : Tendsto (fun t => gormanPrice r t * a (t + 1)) atTop (𝓝 0))
    (hy : Summable fun t => gormanPrice r t * y t) (hc : Summable fun t => gormanPrice r t * c t) :
    a 0 + ∑' t, gormanPrice r t * y t = ∑' t, gormanPrice r t * c t := by
  have hs : HasSum (fun t => gormanPrice r t * (y t - c t))
      (∑' t, gormanPrice r t * y t - ∑' t, gormanPrice r t * c t) := by
    simp only [mul_sub]
    exact hy.hasSum.sub hc.hasSum
  have h1 := (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_add (a 0)
  have h2 : Tendsto (fun t => gormanPrice r t * a (t + 1)) atTop
      (𝓝 (a 0 + (∑' t, gormanPrice r t * y t - ∑' t, gormanPrice r t * c t))) := by
    refine h1.congr fun t => ?_
    simp only [Function.comp]
    rw [eq_8_18_pv hr h18 t]
  have := tendsto_nhds_unique htvc h2
  linarith

/-! ### Sufficiency of the first-order conditions -/

/-- HM, (8.22)–(8.23), p. 427: if `u` lies below its tangent lines on `(0, ∞)`
(`u(x) ≤ u(d) + u′(d)(x − d)`), `c*` is positive and satisfies `βᵗu′(c*ₜ) = λpₜ` with
`λ ≥ 0`, then every positive plan `c` with `Σpₜcₜ ≤ Σpₜc*ₜ` has `Σβᵗu(cₜ) ≤ Σβᵗu(c*ₜ)`. -/
theorem gorman_foc_sufficient {u u' : ℝ → ℝ} {β lam : ℝ} {p c cs : ℕ → ℝ} (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) (htan : ∀ x, 0 < x → ∀ d, 0 < d → u x ≤ u d + u' d * (x - d))
    (hc : ∀ t, 0 < c t) (hcs : ∀ t, 0 < cs t) (hfoc : ∀ t, β ^ t * u' (cs t) = lam * p t)
    (hpc : Summable fun t => p t * c t) (hpcs : Summable fun t => p t * cs t)
    (hbud : ∑' t, p t * c t ≤ ∑' t, p t * cs t)
    (hU : Summable fun t => β ^ t * u (c t)) (hUs : Summable fun t => β ^ t * u (cs t)) :
    ∑' t, β ^ t * u (c t) ≤ ∑' t, β ^ t * u (cs t) := by
  have hpt : ∀ t, β ^ t * u (c t) ≤
      β ^ t * u (cs t) + lam * (p t * c t - p t * cs t) := fun t => by
    have h := mul_le_mul_of_nonneg_left (htan (c t) (hc t) (cs t) (hcs t)) (pow_nonneg hβ t)
    have e : β ^ t * (u (cs t) + u' (cs t) * (c t - cs t)) =
        β ^ t * u (cs t) + (β ^ t * u' (cs t)) * (c t - cs t) := by ring
    rw [e, hfoc t] at h
    linarith
  have hR : Summable fun t => β ^ t * u (cs t) + lam * (p t * c t - p t * cs t) :=
    hUs.add ((hpc.sub hpcs).mul_left lam)
  calc ∑' t, β ^ t * u (c t) ≤ ∑' t, (β ^ t * u (cs t) + lam * (p t * c t - p t * cs t)) :=
        hU.tsum_le_tsum hpt hR
    _ = ∑' t, β ^ t * u (cs t) + lam * (∑' t, p t * c t - ∑' t, p t * cs t) := by
        rw [hUs.tsum_add ((hpc.sub hpcs).mul_left lam), tsum_mul_left, hpc.tsum_sub hpcs]
    _ ≤ ∑' t, β ^ t * u (cs t) := by
        have : lam * (∑' t, p t * c t - ∑' t, p t * cs t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)
        linarith

/-! ### Logarithmic utility -/

/-- HM, (8.25), p. 427: the log-utility consumption plan `cₜ = βᵗ(1 − β)W/pₜ`. -/
noncomputable def gormanLogPlan (β W : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ := β ^ t * (1 - β) * W / p t

/-- HM, (8.23)–(8.24), p. 427: the plan (8.25) satisfies the first-order condition
`βᵗ/cₜ = λpₜ` with the multiplier `λ = 1/(1 − β) · 1/W` of (8.24). -/
theorem eq_8_24 {β W : ℝ} {p : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hW : 0 < W)
    (hp : ∀ t, 0 < p t) (t : ℕ) :
    β ^ t / gormanLogPlan β W p t = 1 / (1 - β) * (1 / W) * p t := by
  have h1 : 0 < 1 - β := by linarith
  have := hp t
  have : 0 < β ^ t := pow_pos hβ0 t
  rw [gormanLogPlan]
  field_simp

/-- HM, (8.25), p. 427: the plan exhausts the lifetime budget, `Σpₜcₜ = W`. -/
theorem eq_8_25_budget {β W : ℝ} {p : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp : ∀ t, 0 < p t) :
    HasSum (fun t => p t * gormanLogPlan β W p t) W := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : (fun t => p t * gormanLogPlan β W p t) = fun t => ((1 - β) * W) * β ^ t := by
    funext t
    have := (hp t).ne'
    rw [gormanLogPlan]
    field_simp
  rw [e]
  have := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_left ((1 - β) * W)
  convert this using 1
  field_simp

/-- The tangent-line inequality for `log`: `log x ≤ log d + (x − d)/d`. -/
theorem log_tangent {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    Real.log x ≤ Real.log d + 1 / d * (x - d) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hd)
  rw [Real.log_div hx.ne' hd.ne'] at h
  have e : x / d - 1 = 1 / d * (x - d) := by field_simp
  linarith

/-- HM, (8.25), p. 427: with log utility (8.21) the plan `cₜ = βᵗ(1 − β)W/pₜ` maximises
`Σβᵗ log cₜ` subject to (8.19), `Σpₜcₜ ≤ W`, among positive plans (with summable objectives). -/
theorem eq_8_25_optimal {β W : ℝ} {p c : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hW : 0 < W)
    (hp : ∀ t, 0 < p t) (hc : ∀ t, 0 < c t) (hpc : Summable fun t => p t * c t)
    (hbud : ∑' t, p t * c t ≤ W) (hU : Summable fun t => β ^ t * Real.log (c t))
    (hUs : Summable fun t => β ^ t * Real.log (gormanLogPlan β W p t)) :
    ∑' t, β ^ t * Real.log (c t) ≤ ∑' t, β ^ t * Real.log (gormanLogPlan β W p t) := by
  have h1 : 0 < 1 - β := by linarith
  have hB := eq_8_25_budget (W := W) hβ0.le hβ1 hp
  have hpos : ∀ t, 0 < gormanLogPlan β W p t := fun t => by
    have := hp t; have := pow_pos hβ0 t; rw [gormanLogPlan]; positivity
  refine gorman_foc_sufficient (u' := fun d => 1 / d) (lam := 1 / (1 - β) * (1 / W)) hβ0.le
    (by positivity) (fun x hx d hd => log_tangent hx hd) hc hpos (fun t => ?_) hpc
    hB.summable (by rw [hB.tsum_eq]; exact hbud) hU hUs
  rw [← eq_8_24 hβ0 hβ1 hW hp t]
  ring

/-! ### CRRA utility -/

/-- Bernoulli-type bound `(x^q − 1)/q ≤ x − 1` for `x > 0`, `q < 1`, `q ≠ 0`. -/
theorem crra_bernoulli {x q : ℝ} (hx : 0 < x) (hq1 : q < 1) (hq0 : q ≠ 0) :
    (x ^ q - 1) / q ≤ x - 1 := by
  rcases lt_or_gt_of_ne hq0 with hq | hq
  · -- q < 0: show `x^q ≥ 1 + q(x − 1)`
    set p := -q with hpdef
    have hp : 0 < p := by linarith
    have key : 1 + q * (x - 1) ≤ x ^ q := by
      rcases le_or_gt 1 p with hp1 | hp1
      · have hb := one_add_mul_self_le_rpow_one_add (s := 1 / x - 1)
          (by have : 0 < 1 / x := by positivity
              linarith) hp1
        rw [show 1 + (1 / x - 1) = x⁻¹ by field_simp; ring, Real.inv_rpow hx.le,
          ← Real.rpow_neg hx.le, show -p = q by linarith] at hb
        have hamgm : 1 - x ≤ 1 / x - 1 := by
          rw [show 1 / x - 1 = (1 - x) + (x - 1) ^ 2 / x by field_simp; ring]
          have : 0 ≤ (x - 1) ^ 2 / x := by positivity
          linarith
        have : q * (x - 1) ≤ p * (1 / x - 1) := by
          rw [hpdef]; nlinarith
        linarith
      · have hb := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hp.le hp1.le
        rw [show 1 + (x - 1) = x by ring] at hb
        set D := 1 + p * (x - 1) with hD
        have hDpos : 0 < D := by
          have : 0 < x ^ p := Real.rpow_pos_of_pos hx _
          linarith
        have hxq : x ^ q = 1 / x ^ p := by
          rw [show q = -p by linarith, Real.rpow_neg hx.le, one_div]
        have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx _
        rw [hxq, show 1 + q * (x - 1) = 2 - D by rw [hD]; linarith]
        calc 2 - D ≤ 1 / D := by
              rw [le_div_iff₀ hDpos]; nlinarith [sq_nonneg (D - 1)]
          _ ≤ 1 / x ^ p := one_div_le_one_div_of_le hxp hb
    rw [div_le_iff_of_neg hq]
    nlinarith
  · have hb := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hq.le hq1.le
    rw [show 1 + (x - 1) = x by ring] at hb
    rw [div_le_iff₀ hq]
    nlinarith

/-- HM, (8.28), p. 428: the CRRA utility `u(c) = c^{1−η}/(1 − η)` lies below its tangent lines:
`u(x) ≤ u(d) + d^{−η}(x − d)` for `x, d > 0`, `η > 0`, `η ≠ 1`. -/
theorem crra_tangent {η x d : ℝ} (hη : 0 < η) (hη1 : η ≠ 1) (hx : 0 < x) (hd : 0 < d) :
    x ^ (1 - η) / (1 - η) ≤ d ^ (1 - η) / (1 - η) + d ^ (-η) * (x - d) := by
  have hq0 : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη1)
  have hb := crra_bernoulli (div_pos hx hd) (by linarith : 1 - η < 1) hq0
  have hdq : 0 < d ^ (1 - η) := Real.rpow_pos_of_pos hd _
  have e1 : (x / d) ^ (1 - η) = x ^ (1 - η) / d ^ (1 - η) := Real.div_rpow hx.le hd.le _
  have e2 : d ^ (-η) = d ^ (1 - η) / d := by
    rw [show -η = (1 - η) - 1 by ring, Real.rpow_sub hd, Real.rpow_one]
  rw [e1] at hb
  have hm := mul_le_mul_of_nonneg_left hb hdq.le
  have l1 : d ^ (1 - η) * ((x ^ (1 - η) / d ^ (1 - η) - 1) / (1 - η)) =
      x ^ (1 - η) / (1 - η) - d ^ (1 - η) / (1 - η) := by field_simp
  have l2 : d ^ (1 - η) * (x / d - 1) = d ^ (-η) * (x - d) := by rw [e2]; field_simp
  rw [l1, l2] at hm
  linarith

/-- HM, p. 428: the CRRA Gorman plan `cₜ = (βᵗ/pₜ)^{1/η}W/S` with
`S = Σ_τ p_τ(β^τ/p_τ)^{1/η}` (the book's `β^{t/η}pₜ^{−1/η}W/Σβ^{τ/η}p_τ^{1−1/η}`). -/
noncomputable def gormanCrraPlan (β η W S : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ :=
  (β ^ t / p t) ^ (1 / η) * W / S

/-- HM, p. 428: the CRRA plan satisfies the first-order condition `βᵗcₜ^{−η} = λpₜ` with the
common multiplier `λ = (W/S)^{−η}`. -/
theorem gorman_crra_foc {β η W S : ℝ} {p : ℕ → ℝ} (hβ : 0 < β) (hη : 0 < η) (hW : 0 < W)
    (hS : 0 < S) (hp : ∀ t, 0 < p t) (t : ℕ) :
    β ^ t * gormanCrraPlan β η W S p t ^ (-η) = (W / S) ^ (-η) * p t := by
  have hb : 0 < β ^ t / p t := div_pos (pow_pos hβ t) (hp t)
  have hWS : 0 < W / S := div_pos hW hS
  rw [gormanCrraPlan, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hb.le _) hWS.le,
    ← Real.rpow_mul hb.le, show 1 / η * -η = (-1 : ℝ) by field_simp, Real.rpow_neg_one]
  have := hp t
  have := pow_pos hβ t
  field_simp

/-- HM, p. 428: the CRRA plan exhausts the budget: `Σpₜcₜ = W` when
`S = Σpₜ(βᵗ/pₜ)^{1/η} > 0`. -/
theorem gorman_crra_budget {β η W S : ℝ} {p : ℕ → ℝ}
    (hS : HasSum (fun t => p t * (β ^ t / p t) ^ (1 / η)) S) (hS0 : S ≠ 0) :
    HasSum (fun t => p t * gormanCrraPlan β η W S p t) W := by
  have e : (fun t => p t * gormanCrraPlan β η W S p t) =
      fun t => (W / S) * (p t * (β ^ t / p t) ^ (1 / η)) := by
    funext t; rw [gormanCrraPlan]; ring
  rw [e]
  convert hS.mul_left (W / S) using 1
  field_simp

/-- HM, p. 428: the CRRA plan is optimal: it maximises `Σβᵗcₜ^{1−η}/(1 − η)` among positive
plans with `Σpₜcₜ ≤ W` (summable objectives). -/
theorem gorman_crra_optimal {β η W S : ℝ} {p c : ℕ → ℝ} (hβ : 0 < β) (hη : 0 < η) (hη1 : η ≠ 1)
    (hW : 0 < W) (hp : ∀ t, 0 < p t)
    (hS : HasSum (fun t => p t * (β ^ t / p t) ^ (1 / η)) S) (hS0 : 0 < S)
    (hc : ∀ t, 0 < c t) (hpc : Summable fun t => p t * c t) (hbud : ∑' t, p t * c t ≤ W)
    (hU : Summable fun t => β ^ t * (c t ^ (1 - η) / (1 - η)))
    (hUs : Summable fun t => β ^ t * (gormanCrraPlan β η W S p t ^ (1 - η) / (1 - η))) :
    ∑' t, β ^ t * (c t ^ (1 - η) / (1 - η)) ≤
      ∑' t, β ^ t * (gormanCrraPlan β η W S p t ^ (1 - η) / (1 - η)) := by
  have hB := gorman_crra_budget (W := W) hS hS0.ne'
  have hpos : ∀ t, 0 < gormanCrraPlan β η W S p t := fun t => by
    have := pow_pos hβ t
    have := hp t
    rw [gormanCrraPlan]
    have : 0 < (β ^ t / p t) ^ (1 / η) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  exact gorman_foc_sufficient (u := fun x => x ^ (1 - η) / (1 - η)) (u' := fun d => d ^ (-η))
    (lam := (W / S) ^ (-η)) hβ.le (Real.rpow_nonneg (div_pos hW hS0).le _)
    (fun x hx d hd => crra_tangent hη hη1 hx hd) hc hpos
    (fun t => gorman_crra_foc hβ hη hW hS0 hp t) hpc hB.summable
    (by rw [hB.tsum_eq]; exact hbud) hU hUs

/-! ### Aggregation (8.26) -/

/-- HM, (8.26), p. 428: if every household consumes `cᵢₜ = κₜWᵢ` with a slope `κₜ` common to
all households (log: `κₜ = βᵗ(1 − β)/pₜ`; CRRA: `κₜ = (βᵗ/pₜ)^{1/η}/S`), mean consumption is
`κₜ` times mean wealth: the distribution of wealth does not matter. -/
theorem eq_8_26 {N : ℕ} (κ : ℝ) (W c : Fin N → ℝ) (hc : ∀ i, c i = κ * W i) :
    (1 / N) * ∑ i, c i = κ * ((1 / N) * ∑ i, W i) := by
  simp only [hc, ← mul_sum]
  ring

/-- HM, (8.25)–(8.26), p. 428: the log plan is linear in wealth with the common slope
`βᵗ(1 − β)/pₜ`. -/
theorem gormanLogPlan_linear (β W : ℝ) (p : ℕ → ℝ) (t : ℕ) :
    gormanLogPlan β W p t = β ^ t * (1 - β) / p t * W := by
  rw [gormanLogPlan]; ring

/-- HM, p. 428: the CRRA plan is linear in wealth with the common slope `(βᵗ/pₜ)^{1/η}/S`
(`S` does not depend on the household). -/
theorem gormanCrraPlan_linear (β η W S : ℝ) (p : ℕ → ℝ) (t : ℕ) :
    gormanCrraPlan β η W S p t = (β ^ t / p t) ^ (1 / η) / S * W := by
  rw [gormanCrraPlan]; ring

/-- HM, (8.26), p. 428: mean wealth is `A₀ + Σpₜȳₜ` with `A₀ = (1/N)Σaᵢ₀` and
`ȳₜ = (1/N)Σyᵢₜ`, when each `Σpₜyᵢₜ` is summable. -/
theorem gorman_mean_wealth {N : ℕ} (a0 : Fin N → ℝ) (y : Fin N → ℕ → ℝ) (p : ℕ → ℝ)
    (hy : ∀ i, Summable fun t => p t * y i t) :
    (1 / N) * ∑ i, (a0 i + ∑' t, p t * y i t) =
      (1 / N) * ∑ i, a0 i + ∑' t, p t * ((1 / N) * ∑ i, y i t) := by
  have e : ∀ t, p t * ((1 / N) * ∑ i, y i t) = (1 / N) * ∑ i, p t * y i t := fun t => by
    rw [mul_sum, mul_sum, mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [e]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun i _ => hy i, sum_add_distrib]
  ring

end HM.StationaryDistributions
