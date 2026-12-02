/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISOnTheJobSearch.Turnover

/-!
# §4.2: search on the job

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.2, pp. 103–109. Employed and
unemployed workers search in a common pool; jobs arrive to every searcher at rate `θq(θ)`
(written `f`), where `θ = v/(u + e)`. On-the-job search costs `σ ≥ 0`. For each productivity `x`
the worker's values when searching and not searching are `Wˢ(x)` and `Wⁿˢ(x)`, the firm's are
`Jˢ(x)` and `Jⁿˢ(x)`, and the wages are `wˢ(x)` and `wⁿˢ(x)`. The value equations (4.20), (4.21),
(4.24), (4.25), with `max(Wⁿˢ, Wˢ)` and `max(Jˢ, Jⁿˢ)` inside the integrals over `(R, 1]`, the
sharing rules (4.23) and free entry `Jⁿˢ(1) = pc/q(θ)` are the hypotheses; everything else is
derived from them.

* `eq_4_22`: search is optimal at `x` iff `θq(θ)[Wⁿˢ(1) − Wˢ(x)] ≥ wⁿˢ(x) − wˢ(x) + σ`.
* `search_firm_agrees`: if the worker gains from search, so does the firm (p. 106).
* `search_int_W`: the sharing rules pass through the maximum inside the integral.
* `eq_4_26`, `eq_4_27`, `eq_4_28`, `eq_4_29`: `rU = z + βpcθ/(1 − β)`, the two wage equations
  and the wage gap; `search_wage_gap_pos`: the gap is nonnegative, and positive, whenever some
  active job (`Jˢ(x) ≥ 0`, resp. `> 0`) has search.
* `eq_4_30`, `eq_4_31`, `eq_4_32`, `eq_4_33`: the chain of equivalent search criteria;
  `search_reservation`: search satisfies the reservation property (p. 108); `eq_4_18`: there is
  no search at `x = 1`.
* `eq_4_34_35`, `search_too_little`: the joint-surplus criterion (4.34) is (4.35), the private
  search set is contained in the joint one, and strictly so when `β < 1` (p. 109).

Departure (p. 107): the book calls the wage gap (4.29) "unambiguously positive"; its argument
gives `≥ 0`, with equality possible when the only searching job is the marginal one
(`Jˢ(x) = 0`); strict positivity holds when a job with `Jˢ(x) > 0` searches
(`search_wage_gap_pos`).
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (4.22), p. 105: "Search on the job at productivity `x` takes place when
`Wˢ(x) ≥ Wⁿˢ(x)`, which, from (4.20) and (4.21), requires
`θq(θ)[Wⁿˢ(1) − Wˢ(x)] ≥ wⁿˢ(x) − wˢ(x) + σ`" (for `r + λ > 0`). Here `IW` is the common
integral `∫_R^1 max(Wⁿˢ, Wˢ)dG` and `f = θq(θ)`. -/
theorem eq_4_22 {Ws Wns ws wns : ℝ → ℝ} {r lam σ f GR U IW x : ℝ} (hrl : 0 < r + lam)
    (h20 : r * Ws x = ws x - σ + lam * IW + lam * GR * U - lam * Ws x + f * (Wns 1 - Ws x))
    (h21 : r * Wns x = wns x + lam * IW + lam * GR * U - lam * Wns x) :
    Wns x ≤ Ws x ↔ wns x - ws x + σ ≤ f * (Wns 1 - Ws x) := by
  have e : (r + lam) * (Ws x - Wns x) = ws x - wns x - σ + f * (Wns 1 - Ws x) := by
    linear_combination h20 - h21
  constructor
  · intro h
    have : 0 ≤ (r + lam) * (Ws x - Wns x) := mul_nonneg hrl.le (by linarith)
    linarith
  · intro h
    by_contra hc
    have := mul_neg_of_pos_of_neg hrl (by linarith : Ws x - Wns x < 0)
    linarith

/-- Pissarides, (4.23), p. 106: "Because `β` is a constant between 0 and 1, it follows that if it
is optimal for the worker employed at productivity `x` to search on the job, then the firm is also
made better off by the worker's search, namely `Jˢ(x) ≥ Jⁿˢ(x)`" (and conversely). -/
theorem search_firm_agrees {β U Js Jns Ws Wns : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (h23s : Ws - U = β / (1 - β) * Js) (h23ns : Wns - U = β / (1 - β) * Jns) :
    Wns ≤ Ws ↔ Jns ≤ Js := by
  have hk : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  constructor
  · intro h
    have : β / (1 - β) * Jns ≤ β / (1 - β) * Js := by linarith
    exact le_of_mul_le_mul_left this hk
  · intro h
    have := mul_le_mul_of_nonneg_left h hk.le
    linarith

/-- Pissarides, (4.20)–(4.25), pp. 105–106: the sharing rules (4.23) pass through the maximum:
`(1 − β)∫_R^1 max(Wⁿˢ, Wˢ)dG = (1 − β)Uμ(R, 1] + β∫_R^1 max(Jˢ, Jⁿˢ)dG` (for `0 ≤ β < 1`). -/
theorem search_int_W {μ : Measure ℝ} [IsProbabilityMeasure μ] {Js Jns Ws Wns : ℝ → ℝ}
    {β R U : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hJ : IntegrableOn (fun s => max (Js s) (Jns s)) (Set.Ioi R) μ)
    (h23s : ∀ s, Ws s - U = β / (1 - β) * Js s) (h23ns : ∀ s, Wns s - U = β / (1 - β) * Jns s) :
    (1 - β) * ∫ s in Set.Ioi R, max (Wns s) (Ws s) ∂μ =
      (1 - β) * U * μ.real (Set.Ioi R) + β * ∫ s in Set.Ioi R, max (Js s) (Jns s) ∂μ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hk : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  refine Pissarides.JobDestruction.values_int_W hJ fun s => ?_
  have e : max (Wns s) (Ws s) = U + β / (1 - β) * max (Js s) (Jns s) := by
    rw [mul_max_of_nonneg _ _ hk, add_max, ← h23s, ← h23ns, max_comm]
    ring_nf
  rw [e]
  field_simp
  ring

/-- Pissarides, (4.26), p. 106: "The expected returns from unemployment still satisfy (4.9), with
`d = 0`. Therefore, given the Nash sharing rule applied to new jobs, `rU = z + βpcθ/(1 − β)`"
(the new job is filled at `x = 1`, where there is no search). -/
theorem eq_4_26 {r β p c z θ qθ U Jns1 Wns1 : ℝ} (hβ1 : β < 1) (hq : qθ ≠ 0)
    (h9 : r * U = z + θ * qθ * (Wns1 - U)) (h23 : Wns1 - U = β / (1 - β) * Jns1)
    (h6 : Jns1 = p * c / qθ) : r * U = z + β / (1 - β) * p * c * θ := by
  have h := turnover_rU (r := r) (d := 0) (β := β) (p := p) (c := c) (z := z) (θ := θ)
    (qθ := qθ) (U := U) (J₁ := Jns1) (W₁ := Wns1) hβ1 hq (by rw [h9]; ring) h23 h6
  linarith

/-- Pissarides, (4.27), p. 106: "For jobs where there is no search on the job, the wage equation
is the same as before, `wⁿˢ(x) = (1 − β)z + βp(x + cθ)`": from (4.21), (4.25), the sharing rules
(4.23) and (4.26). -/
theorem eq_4_27 {μ : Measure ℝ} [IsProbabilityMeasure μ] {Js Jns Ws Wns wns : ℝ → ℝ}
    {r lam β p c z θ R U x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hJ : IntegrableOn (fun s => max (Js s) (Jns s)) (Set.Ioi R) μ)
    (h21 : r * Wns x = wns x + lam * ∫ s in Set.Ioi R, max (Wns s) (Ws s) ∂μ +
      lam * jd_G μ R * U - lam * Wns x)
    (h25 : r * Jns x = p * x - wns x + lam * ∫ s in Set.Ioi R, max (Js s) (Jns s) ∂μ -
      lam * Jns x)
    (h23s : ∀ s, Ws s - U = β / (1 - β) * Js s) (h23ns : ∀ s, Wns s - U = β / (1 - β) * Jns s)
    (h26 : r * U = z + β / (1 - β) * p * c * θ) :
    wns x = (1 - β) * z + β * p * (x + c * θ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hIW := search_int_W hβ0 hβ1 hJ h23s h23ns
  have hG := Pissarides.JobDestruction.distribution_G_add μ R
  have hs : (1 - β) * (Wns x - U) = β * Jns x := by rw [h23ns x]; field_simp
  have hU : (1 - β) * (r * U) = (1 - β) * z + β * p * c * θ := by rw [h26]; field_simp
  linear_combination (-(1 - β)) * h21 + β * h25 + (r + lam) * hs - lam * hIW -
    lam * (1 - β) * U * hG + hU

/-- Pissarides, (4.28), p. 107: "For jobs where it is optimal to search, the derived wage equation
implies that the wage rate increases by a fraction `(1 − β)` of the direct cost of search, `σ`,
but falls by the same fraction of the expected return from search, `βpcθ/(1 − β)`:
`wˢ(x) = (1 − β)(z + σ) + βpx`": from (4.20), (4.24), (4.23), free entry and (4.26). -/
theorem eq_4_28 {μ : Measure ℝ} [IsProbabilityMeasure μ] {Js Jns Ws Wns ws : ℝ → ℝ}
    {r lam σ β p c z θ qθ R U x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hq : qθ ≠ 0)
    (hJ : IntegrableOn (fun s => max (Js s) (Jns s)) (Set.Ioi R) μ)
    (h20 : r * Ws x = ws x - σ + lam * ∫ s in Set.Ioi R, max (Wns s) (Ws s) ∂μ +
      lam * jd_G μ R * U - lam * Ws x + θ * qθ * (Wns 1 - Ws x))
    (h24 : r * Js x = p * x - ws x + lam * ∫ s in Set.Ioi R, max (Js s) (Jns s) ∂μ -
      (lam + θ * qθ) * Js x)
    (h23s : ∀ s, Ws s - U = β / (1 - β) * Js s) (h23ns : ∀ s, Wns s - U = β / (1 - β) * Jns s)
    (h6 : Jns 1 = p * c / qθ) (h26 : r * U = z + β / (1 - β) * p * c * θ) :
    ws x = (1 - β) * (z + σ) + β * p * x := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hIW := search_int_W hβ0 hβ1 hJ h23s h23ns
  have hG := Pissarides.JobDestruction.distribution_G_add μ R
  have hs : (1 - β) * (Ws x - U) = β * Js x := by rw [h23s x]; field_simp
  have hns : (1 - β) * (Wns 1 - U) = β * (p * c / qθ) := by rw [h23ns 1, h6]; field_simp
  have hf : θ * qθ * (p * c / qθ) = p * c * θ := by field_simp
  have hU : (1 - β) * (r * U) = (1 - β) * z + β * p * c * θ := by rw [h26]; field_simp
  linear_combination (-(1 - β)) * h20 + β * h24 + (r + lam + θ * qθ) * hs - lam * hIW -
    lam * (1 - β) * U * hG + hU - θ * qθ * hns - β * hf

/-- Pissarides, (4.29), p. 107: "The difference between the two wages at given `x` is
`wⁿˢ(x) − wˢ(x) = (1 − β)(βpcθ/(1 − β) − σ)`." -/
theorem eq_4_29 {β p c z θ σ x wns ws : ℝ} (hβ1 : β < 1)
    (h27 : wns = (1 - β) * z + β * p * (x + c * θ)) (h28 : ws = (1 - β) * (z + σ) + β * p * x) :
    wns - ws = (1 - β) * (β / (1 - β) * p * c * θ - σ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [h27, h28]
  field_simp
  ring

/-- Pissarides, (4.30), p. 107: "Substitution of the two wage equations into the condition for
the optimality of search, (4.22), gives the result that search on the job takes place at
productivity `x` when `Wⁿˢ(1) − Wˢ(x) ≥ βpc/q(θ) + βσ/(θq(θ))`" (for `θq(θ) > 0`). -/
theorem eq_4_30 {Ws Wns ws wns : ℝ → ℝ} {r lam σ β p c z θ qθ GR U IW x : ℝ}
    (hrl : 0 < r + lam) (hθ : 0 < θ) (hq : 0 < qθ)
    (h20 : r * Ws x = ws x - σ + lam * IW + lam * GR * U - lam * Ws x +
      θ * qθ * (Wns 1 - Ws x))
    (h21 : r * Wns x = wns x + lam * IW + lam * GR * U - lam * Wns x)
    (h27 : wns x = (1 - β) * z + β * p * (x + c * θ)) (h28 : ws x = (1 - β) * (z + σ) + β * p * x) :
    Wns x ≤ Ws x ↔ β * (p * c / qθ) + β * (σ / (θ * qθ)) ≤ Wns 1 - Ws x := by
  rw [eq_4_22 hrl h20 h21, h27, h28]
  have hf : 0 < θ * qθ := mul_pos hθ hq
  have e : β * (p * c / qθ) + β * (σ / (θ * qθ)) =
      ((1 - β) * z + β * p * (x + c * θ) - ((1 - β) * (z + σ) + β * p * x) + σ) / (θ * qθ) := by
    field_simp
    ring
  rw [e, div_le_iff₀ hf]
  constructor <;> intro h <;> linarith

/-- Pissarides, (4.31), p. 107: "Rearrangement of (4.30) gives
`Wⁿˢ(1) − U − βpc/q(θ) ≥ βσ/(θq(θ)) + Wˢ(x) − U`." -/
theorem eq_4_31 {β p c σ θ qθ U Ws1 Wsx : ℝ} :
    β * (p * c / qθ) + β * (σ / (θ * qθ)) ≤ Ws1 - Wsx ↔
      β * (σ / (θ * qθ)) + (Wsx - U) ≤ Ws1 - U - β * (p * c / qθ) := by
  constructor <;> intro h <;> linarith

/-- Pissarides, (4.32), p. 107: "application of the sharing rules (4.23) and zero-profit condition
(4.6) gives `βpcθ/(1 − β) ≥ σ + θq(θ)Jˢ(x)/(1 − β)`" (for `0 < β < 1`, `θq(θ) > 0`). -/
theorem eq_4_32 {β p c σ θ qθ U Jsx Wsx Wns1 Jns1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hθ : 0 < θ) (hq : 0 < qθ) (h23s : Wsx - U = β / (1 - β) * Jsx)
    (h23ns : Wns1 - U = β / (1 - β) * Jns1) (h6 : Jns1 = p * c / qθ) :
    β * (σ / (θ * qθ)) + (Wsx - U) ≤ Wns1 - U - β * (p * c / qθ) ↔
      σ + θ * qθ / (1 - β) * Jsx ≤ β / (1 - β) * p * c * θ := by
  have h1 : 0 < 1 - β := by linarith
  have hf : 0 < θ * qθ := mul_pos hθ hq
  rw [h23s, h23ns, h6]
  have hk : 0 < θ * qθ / β := div_pos hf hβ0
  rw [← mul_le_mul_iff_of_pos_left hk]
  have e1 : θ * qθ / β * (β * (σ / (θ * qθ)) + β / (1 - β) * Jsx) =
      σ + θ * qθ / (1 - β) * Jsx := by
    field_simp
  have e2 : θ * qθ / β * (β / (1 - β) * (p * c / qθ) - β * (p * c / qθ)) =
      β / (1 - β) * p * c * θ := by
    field_simp
    ring
  rw [e1, e2]

/-- Pissarides, (4.33), p. 108: "we use the Nash sharing rules and the zero-profit condition for
vacancies in (4.30) to re-write it in the more convenient form:
`Jˢ(x) ≤ βJⁿˢ(1) − (1 − β)σ/(θq(θ))`" (for `β < 1`, `θq(θ) > 0`). -/
theorem eq_4_33 {β p c σ θ qθ Jsx Jns1 : ℝ} (hβ1 : β < 1) (hθ : 0 < θ) (hq : 0 < qθ)
    (h6 : Jns1 = p * c / qθ) :
    σ + θ * qθ / (1 - β) * Jsx ≤ β / (1 - β) * p * c * θ ↔
      Jsx ≤ β * Jns1 - (1 - β) * (σ / (θ * qθ)) := by
  have h1 : 0 < 1 - β := by linarith
  have hf : 0 < θ * qθ := mul_pos hθ hq
  rw [h6]
  have e1 : σ + θ * qθ / (1 - β) * Jsx = θ * qθ / (1 - β) * (Jsx + (1 - β) * (σ / (θ * qθ))) := by
    field_simp
    ring
  have e2 : β / (1 - β) * p * c * θ = θ * qθ / (1 - β) * (β * (p * c / qθ)) := by
    field_simp
  rw [e1, e2, mul_le_mul_iff_of_pos_left (div_pos hf h1)]
  constructor <;> intro h <;> linarith

/-- Pissarides, pp. 107–108: "Since for all active jobs, `Jˢ(x) ≥ 0`, (4.32) gives the required
result, `βpcθ/(1 − β) ≥ σ`. Thus the wage rate received by job seekers is a lower fraction of
their productivity": if search is optimal at some `x` with `Jˢ(x) ≥ 0` then `wⁿˢ(x′) ≥ wˢ(x′)` at
every `x′`; if `Jˢ(x) > 0` the gap is strictly positive. -/
theorem search_wage_gap_pos {β p c σ θ qθ Jsx : ℝ} (hβ1 : β < 1) (hθ : 0 < θ) (hq : 0 < qθ)
    (h32 : σ + θ * qθ / (1 - β) * Jsx ≤ β / (1 - β) * p * c * θ) :
    (0 ≤ Jsx → 0 ≤ (1 - β) * (β / (1 - β) * p * c * θ - σ)) ∧
      (0 < Jsx → 0 < (1 - β) * (β / (1 - β) * p * c * θ - σ)) := by
  have h1 : 0 < 1 - β := by linarith
  have hk : 0 < θ * qθ / (1 - β) := div_pos (mul_pos hθ hq) h1
  refine ⟨fun h => mul_nonneg h1.le ?_, fun h => mul_pos h1 ?_⟩
  · have := mul_nonneg hk.le h; linarith
  · have := mul_pos hk h; linarith

/-- Pissarides, p. 108: "search on the job satisfies the reservation property. With the wage
equation given by (4.28), it trivially follows that `Wˢ′(x) ≥ 0`. The left-hand side of (4.30)
decreases monotonically in `x`, whereas the right-hand side is independent of it": if `Wˢ` is
monotone and search is optimal at `y`, it is optimal at every `x ≤ y`. -/
theorem search_reservation {Ws : ℝ → ℝ} {A Wns1 x y : ℝ} (hW : Monotone Ws) (hxy : x ≤ y)
    (hy : A ≤ Wns1 - Ws y) : A ≤ Wns1 - Ws x := by
  have := hW hxy
  linarith

/-- Pissarides, (4.18), p. 104: "Trivially, at maximum productivity, search on the job is not
optimal, `Wˢ(1) ≤ Wⁿˢ(1)`": by (4.30) search at `x = 1` would need
`0 ≥ βpc/q(θ) + βσ/(θq(θ))`, which fails for `β, p, c > 0`, `σ ≥ 0`; in fact `Wˢ(1) < Wⁿˢ(1)`. -/
theorem eq_4_18 {Ws Wns ws wns : ℝ → ℝ} {r lam σ β p c z θ qθ GR U IW : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hp : 0 < p) (hc : 0 < c) (hσ : 0 ≤ σ)
    (hθ : 0 < θ) (hq : 0 < qθ)
    (h20 : r * Ws 1 = ws 1 - σ + lam * IW + lam * GR * U - lam * Ws 1 +
      θ * qθ * (Wns 1 - Ws 1))
    (h21 : r * Wns 1 = wns 1 + lam * IW + lam * GR * U - lam * Wns 1)
    (h27 : wns 1 = (1 - β) * z + β * p * (1 + c * θ)) (h28 : ws 1 = (1 - β) * (z + σ) + β * p * 1) :
    Ws 1 < Wns 1 := by
  by_contra h
  have h' := (eq_4_30 hrl hθ hq h20 h21 h27 h28).mp (not_lt.mp h)
  have : 0 < β * (p * c / qθ) := mul_pos hβ0 (div_pos (mul_pos hp hc) hq)
  have : 0 ≤ β * (σ / (θ * qθ)) := mul_nonneg hβ0.le (div_nonneg hσ (mul_pos hθ hq).le)
  linarith

/-- Pissarides, (4.34)–(4.35), p. 109: "Social optimality requires that search on the job should
take place at all `x` that satisfy `Wˢ(x) + Jˢ(x) ≤ Wⁿˢ(1) + Jⁿˢ(1) − σ/(θq(θ))`. By the Nash
sharing rules, (4.34) implies that `Jˢ(x) ≤ Jⁿˢ(1) − (1 − β)σ/(θq(θ))`" (an equivalence). -/
theorem eq_4_34_35 {β σ θ qθ U Jsx Wsx Jns1 Wns1 : ℝ} (hβ1 : β < 1)
    (h23s : Wsx - U = β / (1 - β) * Jsx) (h23ns : Wns1 - U = β / (1 - β) * Jns1) :
    Wsx + Jsx ≤ Wns1 + Jns1 - σ / (θ * qθ) ↔ Jsx ≤ Jns1 - (1 - β) * (σ / (θ * qθ)) := by
  have h1 : 0 < 1 - β := by linarith
  have e1 : Wsx + Jsx = U + Jsx / (1 - β) := by
    rw [show Wsx = U + β / (1 - β) * Jsx by linarith]; field_simp; ring
  have e2 : Wns1 + Jns1 = U + Jns1 / (1 - β) := by
    rw [show Wns1 = U + β / (1 - β) * Jns1 by linarith]; field_simp; ring
  rw [e1, e2]
  constructor <;> intro h
  · have : Jsx / (1 - β) ≤ (Jns1 - (1 - β) * (σ / (θ * qθ))) / (1 - β) := by
      rw [sub_div, mul_div_cancel_left₀ _ h1.ne']; linarith
    exact (div_le_div_iff_of_pos_right h1).mp this
  · have : Jsx / (1 - β) ≤ (Jns1 - (1 - β) * (σ / (θ * qθ))) / (1 - β) :=
      div_le_div_of_nonneg_right h h1.le
    rw [sub_div, mul_div_cancel_left₀ _ h1.ne'] at this
    linarith

/-- Pissarides, p. 109: "Comparison with (4.33) shows that there is too little search": with
`Jⁿˢ(1) ≥ 0` and `0 ≤ β ≤ 1`, every `x` where the worker searches ((4.33)) satisfies the joint
criterion (4.35); and if `Jˢ(x) = m(x − R)` is increasing (`m > 0`), `β < 1` and `Jⁿˢ(1) > 0`, the
private cutoff `R + (βJⁿˢ(1) − κ)/m` lies strictly below the joint cutoff `R + (Jⁿˢ(1) − κ)/m`
(`κ = (1 − β)σ/(θq(θ))`), and the jobs strictly between them search only in the joint optimum. -/
theorem search_too_little {β κ Jns1 m R : ℝ} (hβ1 : β < 1) (hJ : 0 < Jns1) (hm : 0 < m) :
    (∀ j : ℝ, j ≤ β * Jns1 - κ → j ≤ Jns1 - κ) ∧
      R + (β * Jns1 - κ) / m < R + (Jns1 - κ) / m ∧
      ∀ x, R + (β * Jns1 - κ) / m < x → x ≤ R + (Jns1 - κ) / m →
        ¬ m * (x - R) ≤ β * Jns1 - κ ∧ m * (x - R) ≤ Jns1 - κ := by
  have hb : β * Jns1 < Jns1 := by nlinarith
  refine ⟨fun j hj => by linarith, ?_, fun x h1 h2 => ⟨fun h => ?_, ?_⟩⟩
  · have := div_lt_div_of_pos_right (by linarith : β * Jns1 - κ < Jns1 - κ) hm
    linarith
  · have : (β * Jns1 - κ) / m < x - R := by linarith
    rw [div_lt_iff₀ hm] at this
    linarith
  · have : x - R ≤ (Jns1 - κ) / m := by linarith
    rw [le_div_iff₀ hm] at this
    linarith

end Pissarides.OnTheJobSearch
