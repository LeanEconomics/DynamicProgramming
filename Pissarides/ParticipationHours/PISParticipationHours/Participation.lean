/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISLaborMarket.Statics
import Mathlib.Probability.CDF

/-!
# §7.1: labor force participation

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §7.1, pp. 167–170. The Chapter 1
model with `z = 0`, exogenous `λ` and fixed search intensity. A person of working age either
stays out of the labor force, enjoying the flow `l₀` (distributed across people with cdf `H`),
or enters and gets the value `U` of an unemployed searcher.

* (7.1)–(7.3) (`eq_7_1_3`): the Chapter 1 asset equations with `z = 0` give
  `U = θq(θ)w/(r(r + λ + θq(θ)))`; with `U₀ = l₀/r` a person participates iff
  `rU = θq(θ)w/(r + λ + θq(θ)) ≥ l₀`. The flow `rU` is `participation_rU r λ f w` with `f = θq(θ)`
  the job-finding rate.
* p. 169, partial statics (`participation_rU_statics`, `participation_partial`): `rU`, and hence
  the participation rate `H(rU)`, rises with `w` and `θ` and falls with `r` and `λ`;
  `participation_cdf` shows that for a probability law `μ` of `l₀` the participating fraction is
  `μ{l₀ ≤ rU}` = `cdf μ (rU)` and is monotone.
* (7.4) (`eq_7_4`): with the job creation condition (1.22) and the wage equation (1.23) at
  `z = 0`, `rU = β/(1 − β)·pcθ`, so a person participates iff `β/(1 − β)·pcθ ≥ l₀`.
* (7.5) (`eq_7_5`, `participation_rate_mono`): the participation rate `L/P = H(β/(1 − β)·pcθ)`
  rises (weakly, `H` being a cdf) with `β`, `p`, `c` and `θ`. `participation_p` (p. 170): with
  `z = 0` equilibrium tightness does not depend on `p` (Chapter 1, `statics_p_z0`), yet the
  participation rate rises with `p`, strictly if `H` is strictly increasing.

Throughout, `H` is any monotone function (a cdf); `participation_cdf` ties it to Mathlib's
`ProbabilityTheory.cdf`.
-/

namespace Pissarides.ParticipationHours

open Set ProbabilityTheory MeasureTheory

/-- Pissarides, (7.3), p. 168: the flow value `rU = fw/(r + λ + f)` of participation with
`z = 0`, as a function of the job-finding rate `f = θq(θ)` and the wage `w`. -/
noncomputable def participation_rU (r lam f w : ℝ) : ℝ := f * w / (r + lam + f)

/-- Pissarides, (7.1)–(7.3), p. 168: with `z = 0` the asset equations (1.10)–(1.11) give (7.1)
`U = θq(θ)w/(r(r + λ + θq(θ)))`; with (7.2) `rU₀ = l₀`, the participation rule `U ≥ U₀` is
(7.3) `θq(θ)w/(r + λ + θq(θ)) ≥ l₀`. Here `f = θq(θ)`. -/
theorem eq_7_1_3 {r lam f w U W U₀ l₀ : ℝ} (hr : 0 < r) (hs : 0 < r + lam + f)
    (h10 : r * U = 0 + f * (W - U)) (h11 : r * W = w + lam * (U - W)) (h2 : r * U₀ = l₀) :
    U = f * w / (r * (r + lam + f)) ∧ r * U = participation_rU r lam f w ∧
      (U₀ ≤ U ↔ l₀ ≤ participation_rU r lam f w) := by
  have h := (LaborMarket.eq_1_12_13 hs h10 h11).2.1
  have hrU : r * U = participation_rU r lam f w := by
    rw [h, participation_rU]; ring
  refine ⟨?_, hrU, ?_⟩
  · rw [eq_div_iff (mul_pos hr hs).ne']
    have := hrU
    rw [participation_rU, eq_div_iff hs.ne'] at this
    linarith
  · rw [← hrU, ← h2]
    constructor
    · intro h; exact mul_le_mul_of_nonneg_left h hr.le
    · intro h; exact le_of_mul_le_mul_left h hr

/-- Pissarides, p. 169: "in partial equilibrium more people participate when wages are higher,
labor-market tightness is higher, and the rates of interest and job loss are lower": the flow
`rU = fw/(r + λ + f)` is strictly increasing in `w` and in the job-finding rate `f`, and strictly
decreasing in `r` and in `λ` (for `f, w > 0`, `r + λ > 0`). -/
theorem participation_rU_statics {r lam f w : ℝ} (hrl : 0 < r + lam) (hf : 0 < f) (hw : 0 < w) :
    StrictMonoOn (fun w' => participation_rU r lam f w') (Ioi 0) ∧
      StrictMonoOn (fun f' => participation_rU r lam f' w) (Ioi 0) ∧
      StrictAntiOn (fun r' => participation_rU r' lam f w) (Ioi (-lam)) ∧
      StrictAntiOn (fun l' => participation_rU r l' f w) (Ioi (-r)) := by
  have hs : 0 < r + lam + f := by linarith
  refine ⟨fun a _ b _ hab => ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_,
    fun a ha b hb hab => ?_⟩
  · simp only [participation_rU]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hf) hs
  · simp only [participation_rU]
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hrl hw]
  · simp only [participation_rU]
    have ha' : -lam < a := ha
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hf hw]
  · simp only [participation_rU]
    have ha' : -r < a := ha
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hf hw]

/-- Pissarides, p. 169: "The fraction of the population that participates is `H(rU)`. Thus in
partial equilibrium more people participate when wages are higher, labor-market tightness is
higher, and the rates of interest and job loss are lower." For a monotone `H` and a job-finding
rate `θ ↦ θq(θ)` strictly increasing on `θ > 0`: `H(rU)` is weakly higher at a higher wage, a
higher `θ`, a lower `r` and a lower `λ` (the dependence on `θ` is the discouraged-worker
effect). -/
theorem participation_partial {H q : ℝ → ℝ} {r lam w : ℝ} (hH : Monotone H) (hrl : 0 < r + lam)
    (hw : 0 < w) (hmono : StrictMonoOn (fun θ => θ * q θ) (Ioi 0)) (hq : ∀ θ > 0, 0 < q θ)
    {θ₁ θ₂ w₂ r₂ lam₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) (hw₂ : w ≤ w₂) (hr₂ : r₂ ≤ r)
    (hl₂ : lam₂ ≤ lam) (hrl₂ : 0 < r₂ + lam₂) :
    H (participation_rU r lam (θ₁ * q θ₁) w) ≤ H (participation_rU r lam (θ₁ * q θ₁) w₂) ∧
      H (participation_rU r lam (θ₁ * q θ₁) w) ≤ H (participation_rU r lam (θ₂ * q θ₂) w) ∧
      H (participation_rU r lam (θ₁ * q θ₁) w) ≤ H (participation_rU r₂ lam (θ₁ * q θ₁) w) ∧
      H (participation_rU r lam (θ₁ * q θ₁) w) ≤ H (participation_rU r lam₂ (θ₁ * q θ₁) w) := by
  have hf : 0 < θ₁ * q θ₁ := mul_pos hθ₁ (hq θ₁ hθ₁)
  obtain ⟨hW, hF, hR, hL⟩ := participation_rU_statics hrl hf hw
  refine ⟨hH ?_, hH ?_, hH ?_, hH ?_⟩
  · rcases hw₂.lt_or_eq with h | h
    · exact (hW (mem_Ioi.mpr hw) (mem_Ioi.mpr (by linarith)) h).le
    · rw [h]
  · have hθ₂ : (0 : ℝ) < θ₂ := by linarith
    have h12 := hmono (mem_Ioi.mpr hθ₁) (mem_Ioi.mpr hθ₂) hθ₁₂
    exact (hF (mem_Ioi.mpr hf) (mem_Ioi.mpr (by linarith)) h12).le
  · rcases hr₂.lt_or_eq with h | h
    · exact (hR (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) h).le
    · rw [h]
  · rcases hl₂.lt_or_eq with h | h
    · exact (hL (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) h).le
    · rw [h]

/-- Pissarides, p. 168: `l₀` "is a drawing from a distribution with cumulative density `H(l₀)`".
For a probability law `μ` of `l₀`, the fraction participating, `μ{l₀ ≤ rU}`, equals
`cdf μ (rU)`, and `cdf μ` is monotone, so `participation_partial` applies with `H = cdf μ`. -/
theorem participation_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (r lam f w : ℝ) :
    cdf μ (participation_rU r lam f w) = μ.real {l₀ | l₀ ≤ participation_rU r lam f w} ∧
      Monotone (cdf μ) :=
  ⟨cdf_eq_real μ _, monotone_cdf μ⟩

/-- Pissarides, (7.4), p. 169: "If we substitute `w` and `r + λ` out of (7.3) by using (1.22)
and (1.23), and impose also `z = 0`": with the job creation condition (1.22)
`p − w − (r + λ)pc/q(θ) = 0` and the wage equation (1.23) `w = βp(1 + cθ)`, the flow value of
participation is `rU = β/(1 − β)·pcθ`, so the participation condition (7.3) becomes
`β/(1 − β)·pcθ ≥ l₀`. -/
theorem eq_7_4 {r lam β p c θ qθ w l₀ : ℝ} (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c)
    (hθ : 0 < θ) (hq : 0 < qθ) (h22 : p - w - (r + lam) * (p * c) / qθ = 0)
    (h23 : w = β * p * (1 + c * θ)) :
    participation_rU r lam (θ * qθ) w = β / (1 - β) * p * c * θ ∧
      (l₀ ≤ participation_rU r lam (θ * qθ) w ↔ l₀ ≤ β / (1 - β) * p * c * θ) := by
  have h1β : 0 < 1 - β := by linarith
  have hrl : (r + lam) * (p * c) = qθ * (p - w) := by
    field_simp at h22; linarith
  have hsum : (r + lam + θ * qθ) * (p * c) = qθ * ((1 - β) * p * (1 + c * θ)) := by
    rw [add_mul, hrl, h23]; ring
  have hs : 0 < r + lam + θ * qθ := by
    have : 0 < qθ * ((1 - β) * p * (1 + c * θ)) := by positivity
    rw [← hsum] at this
    exact pos_of_mul_pos_left this (by positivity)
  have key : participation_rU r lam (θ * qθ) w = β / (1 - β) * p * c * θ := by
    rw [participation_rU, div_eq_iff hs.ne']
    have hpc : p * c ≠ 0 := by positivity
    apply mul_right_cancel₀ hpc
    rw [mul_assoc (β / (1 - β) * p * c * θ), hsum, h23]
    field_simp
  exact ⟨key, by rw [key]⟩

/-- Pissarides, (7.5), p. 170: with a population `P > 0` of working age of whom the fraction
`H(rU)` participates, the labour force `L = P·H(rU)` is, by (7.4), `L = P·H(β/(1 − β)·pcθ)`,
and the participation rate is `L/P = H(β/(1 − β)·pcθ)`. -/
theorem eq_7_5 {H : ℝ → ℝ} {r lam β p c θ qθ w P L : ℝ} (hβ1 : β < 1) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θ) (hq : 0 < qθ) (h22 : p - w - (r + lam) * (p * c) / qθ = 0)
    (h23 : w = β * p * (1 + c * θ)) (hP : 0 < P)
    (hL : L = P * H (participation_rU r lam (θ * qθ) w)) :
    L = P * H (β / (1 - β) * p * c * θ) ∧ L / P = H (β / (1 - β) * p * c * θ) := by
  rw [(eq_7_4 (l₀ := 0) hβ1 hp hc hθ hq h22 h23).1] at hL
  refine ⟨hL, ?_⟩
  rw [hL]; field_simp

/-- Pissarides, (7.5), p. 170: "In equilibrium the participation rate depends on the share of
labor in the wage bargain, labor-market tightness, and the cost of hiring": for monotone `H`,
the rate `H(β/(1 − β)·pcθ)` is weakly increasing in each of `β ∈ [0, 1)`, `p`, `c` and `θ` (the
others nonnegative). -/
theorem participation_rate_mono {H : ℝ → ℝ} (hH : Monotone H) {β β' p p' c c' θ θ' : ℝ}
    (hβ0 : 0 ≤ β) (hββ : β ≤ β') (hβ1 : β' < 1) (hp0 : 0 ≤ p) (hpp : p ≤ p') (hc0 : 0 ≤ c)
    (hcc : c ≤ c') (hθ0 : 0 ≤ θ) (hθθ : θ ≤ θ') :
    H (β / (1 - β) * p * c * θ) ≤ H (β' / (1 - β') * p' * c' * θ') := by
  apply hH
  have h1 : 0 < 1 - β' := by linarith
  have hb : β / (1 - β) ≤ β' / (1 - β') := by
    rw [div_le_div_iff₀ (by linarith) h1]; nlinarith
  have hb0 : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have hp' : 0 ≤ p' := by linarith
  have hc' : 0 ≤ c' := by linarith
  have e1 : β / (1 - β) * p ≤ β' / (1 - β') * p' :=
    mul_le_mul hb hpp hp0 (by linarith)
  have hb' : 0 ≤ β' / (1 - β') * p' := mul_nonneg (by linarith) hp'
  have e2 : β / (1 - β) * p * c ≤ β' / (1 - β') * p' * c' :=
    mul_le_mul e1 hcc hc0 hb'
  exact mul_le_mul e2 hθθ hθ0 (mul_nonneg hb' hc')

/-- Pissarides, p. 170: "Because the cost of hiring depends on general productivity, the latter
also influences the participation rate even if market tightness is independent of it." With
`z = 0` the solutions `θ₁`, `θ₂` of (1.24) at productivities `p₁ < p₂` coincide (Chapter 1,
`statics_p_z0`), and the participation rate (7.5) is weakly higher at `p₂`, strictly higher if
`H` is strictly increasing. -/
theorem participation_p {H q : ℝ → ℝ} {r lam β c p₁ p₂ θ₁ θ₂ : ℝ} (hH : Monotone H)
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp₁ : 0 < p₁)
    (hp12 : p₁ < p₂) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Ioi 0)) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : LaborMarket.equilibrium_gap q r lam β p₁ 0 (p₁ * c) θ₁ = 0)
    (h₂ : LaborMarket.equilibrium_gap q r lam β p₂ 0 (p₂ * c) θ₂ = 0) :
    θ₁ = θ₂ ∧ H (β / (1 - β) * p₁ * c * θ₁) ≤ H (β / (1 - β) * p₂ * c * θ₂) ∧
      (StrictMono H → H (β / (1 - β) * p₁ * c * θ₁) < H (β / (1 - β) * p₂ * c * θ₂)) := by
  have he := LaborMarket.statics_p_z0 hrl hβ0.le hc hp₁ (by linarith) hq hanti hθ₁ hθ₂ h₁ h₂
  have hlt : β / (1 - β) * p₁ * c * θ₁ < β / (1 - β) * p₂ * c * θ₂ := by
    rw [← he]
    have hk : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
    have : 0 < β / (1 - β) * c * θ₁ := by positivity
    nlinarith
  exact ⟨he, hH hlt.le, fun hs => hs hlt⟩

end Pissarides.ParticipationHours
