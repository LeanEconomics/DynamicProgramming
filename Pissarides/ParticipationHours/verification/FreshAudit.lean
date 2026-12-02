import PISLaborMarket.Statics
import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import PISLaborMarket.Equilibrium
import SearchAndMatching.DMBellman
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.LocalExtr
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §7.2: the discouraged- and added-worker effects (household reservation levels)

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §7.2, pp. 170–175. A household member
values nonparticipation at `l₀ = l·r·(wealth)`, with wealth `A` (no member in the labor force),
`A + W` (one employed member) or `A + U` (one unemployed member), (7.6)–(7.8). With `z = 0` and
job-finding rate `f = θq(θ)`, the asset equations give `U = fw/(r(r + λ + f))` (`workers_U`) and
`W = (r + f)w/(r(r + λ + f))` (`workers_W`); `workers_values`.

* (7.6)–(7.10) (`eq_7_9_10`): a member participates iff `l ≤ l_r`, with reservation utility
  levels `U/A`, `U/(A + W)` (7.9) and `U/(A + U)` (7.10).
* Added-worker effect (p. 171, `workers_addedWorker`): since `W ≥ U` (Chapter 1,
  `values_W_ge_U_iff`), `U/(A + W) ≤ U/(A + U)`, strictly if `w > 0`.
* Discouraged-worker effect (p. 172): `workers_lr_strictMono` — all three levels are strictly
  increasing in `(f, w)` jointly when `A > 0`; `workers_discouraged` — hence strictly increasing in
  `θ` both at a fixed wage and at the equilibrium wage `βp(1 + cθ)` of (1.23). The printed claim
  covers `A = 0` too, where it fails for `U/(A + U) ≡ 1` and `U/A` is undefined
  (`workers_A0`; corrections).
* (7.11) (`eq_7_11`): with `A = 0`, `U/W = θq(θ)/(r + θq(θ)) < 1`, strictly increasing in `θ`
  (`workers_UW_strictMono`). The text says "`U/W` rises as `θ` falls"; it falls
  (`workers_UW_counter`; corrections).
* p. 174, productivity (`workers_productivity`): with `z = 0`, a rise in `p` leaves `θ` unchanged,
  raises `U` and `W` in proportion and strictly raises every reservation level when `A > 0`;
  `workers_lr_homogeneous`: scaling `A` and `w` together leaves the levels unchanged (the long-run
  return of the participation rate, p. 175).
-/

namespace Pissarides.ParticipationHours

open Set

/-- Pissarides, (7.1), p. 168: the value of unemployment with `z = 0`,
`U = fw/(r(r + λ + f))`, `f = θq(θ)`. -/
noncomputable def workers_U (r lam f w : ℝ) : ℝ := f * w / (r * (r + lam + f))

/-- Pissarides, (1.13) with `z = 0`, p. 171: the value of employment
`W = (r + f)w/(r(r + λ + f))`. -/
noncomputable def workers_W (r lam f w : ℝ) : ℝ := (r + f) * w / (r * (r + lam + f))

/-- Pissarides, pp. 170–171: with `z = 0` the asset equations (1.10)–(1.11) have the solutions
`U = workers_U`, `W = workers_W` (Chapter 1, `eq_1_12_13`). -/
theorem workers_values {r lam f w U W : ℝ} (hr : 0 < r) (hs : 0 < r + lam + f)
    (h10 : r * U = 0 + f * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    U = workers_U r lam f w ∧ W = workers_W r lam f w := by
  obtain ⟨-, hU, hW⟩ := LaborMarket.eq_1_12_13 hs h10 h11
  have hrs : r * (r + lam + f) ≠ 0 := (mul_pos hr hs).ne'
  refine ⟨?_, ?_⟩
  · rw [workers_U, eq_div_iff hrs]
    rw [eq_div_iff hs.ne'] at hU
    linarith
  · rw [workers_W, eq_div_iff hrs]
    rw [eq_div_iff hs.ne'] at hW
    linarith

/-- Pissarides, (7.6)–(7.10), p. 171: with `l₀ = l·r·X` for household wealth `X = A`, `A + W`,
`A + U` ((7.6)–(7.8)), the participation rule `l₀ ≤ rU` is `l ≤ l_r` with `l_r = U/A`,
(7.9) `l_r = U/(A + W)` and (7.10) `l_r = U/(A + U)` (wealth positive, `r > 0`). -/
theorem eq_7_9_10 {r A U W l : ℝ} (hr : 0 < r) (hA : 0 < A) (hAW : 0 < A + W)
    (hAU : 0 < A + U) :
    (l * r * A ≤ r * U ↔ l ≤ U / A) ∧ (l * r * (A + W) ≤ r * U ↔ l ≤ U / (A + W)) ∧
      (l * r * (A + U) ≤ r * U ↔ l ≤ U / (A + U)) := by
  have key : ∀ X : ℝ, 0 < X → (l * r * X ≤ r * U ↔ l ≤ U / X) := fun X hX => by
    rw [le_div_iff₀ hX]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  exact ⟨key A hA, key _ hAW, key _ hAU⟩

/-- Pissarides, p. 171, the added-worker effect: "Because `W ≥ U`, it is always the case that
given initial wealth, individuals in households with an employed member have lower reservation
utility than similar individuals in households with an unemployed member." With `z = 0`,
`w ≥ 0`, `A ≥ 0` and `U > 0`: `U/(A + W) ≤ U/(A + U)`, strictly if `w > 0`. -/
theorem workers_addedWorker {r lam f w U W A : ℝ} (hs : 0 < r + lam + f)
    (h10 : r * U = 0 + f * (W - U)) (h11 : r * W = w + lam * (U - W)) (hw : 0 ≤ w)
    (hA : 0 ≤ A) (hU : 0 < U) :
    U ≤ W ∧ U / (A + W) ≤ U / (A + U) ∧ (0 < w → U / (A + W) < U / (A + U)) := by
  have hUW : U ≤ W := (LaborMarket.values_W_ge_U_iff hs h10 h11).2 hw
  refine ⟨hUW, div_le_div_of_nonneg_left hU.le (by linarith) (by linarith), fun hw' => ?_⟩
  have hd := (LaborMarket.eq_1_12_13 hs h10 h11).1
  have hlt : U < W := by
    have : 0 < (w - 0) / (r + lam + f) := div_pos (by linarith) hs
    linarith
  exact div_lt_div_of_pos_left hU (by linarith) (by linarith)

/-- Pissarides, p. 172, the discouraged-worker effect: with `A > 0`, the three reservation
levels `U/A`, `U/(A + W)` and `U/(A + U)` (`U = workers_U`, `W = workers_W`) are strictly
increasing in the job-finding rate and the wage jointly: `0 < f₁ ≤ f₂`, `0 < w₁ ≤ w₂`, one of
them strict. -/
theorem workers_lr_strictMono {r lam A f₁ f₂ w₁ w₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hA : 0 < A) (hf₁ : 0 < f₁) (hf : f₁ ≤ f₂) (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂)
    (hstrict : f₁ < f₂ ∨ w₁ < w₂) :
    workers_U r lam f₁ w₁ / A < workers_U r lam f₂ w₂ / A ∧
      workers_U r lam f₁ w₁ / (A + workers_W r lam f₁ w₁) <
        workers_U r lam f₂ w₂ / (A + workers_W r lam f₂ w₂) ∧
      workers_U r lam f₁ w₁ / (A + workers_U r lam f₁ w₁) <
        workers_U r lam f₂ w₂ / (A + workers_U r lam f₂ w₂) := by
  have hf₂ : 0 < f₂ := by linarith
  have hw₂ : 0 < w₂ := by linarith
  have hs₁ : 0 < r + lam + f₁ := by linarith
  have hs₂ : 0 < r + lam + f₂ := by linarith
  -- `f₁w₁(r + λ + f₂) < f₂w₂(r + λ + f₁)`
  have hcross : f₁ * w₁ * (r + lam + f₂) < f₂ * w₂ * (r + lam + f₁) := by
    have e : f₂ * w₂ * (r + lam + f₁) - f₁ * w₁ * (r + lam + f₂) =
        (r + lam) * (f₂ * w₂ - f₁ * w₁) + f₁ * f₂ * (w₂ - w₁) := by ring
    have h1 : f₁ * w₁ < f₂ * w₂ := by
      rcases hstrict with h | h
      · calc f₁ * w₁ < f₂ * w₁ := mul_lt_mul_of_pos_right h hw₁
          _ ≤ f₂ * w₂ := mul_le_mul_of_nonneg_left hw hf₂.le
      · calc f₁ * w₁ ≤ f₂ * w₁ := mul_le_mul_of_nonneg_right hf hw₁.le
          _ < f₂ * w₂ := mul_lt_mul_of_pos_left h hf₂
    have h2 : 0 ≤ f₁ * f₂ * (w₂ - w₁) := mul_nonneg (by positivity) (by linarith)
    nlinarith [mul_lt_mul_of_pos_left (sub_pos.mpr h1) (show 0 < r + lam by linarith)]
  have hU : workers_U r lam f₁ w₁ < workers_U r lam f₂ w₂ := by
    simp only [workers_U]
    rw [div_lt_div_iff₀ (mul_pos hr hs₁) (mul_pos hr hs₂)]
    nlinarith [mul_lt_mul_of_pos_left hcross hr]
  have hU₁ : 0 < workers_U r lam f₁ w₁ := by simp only [workers_U]; positivity
  refine ⟨div_lt_div_of_pos_right hU hA, ?_, ?_⟩
  · -- `U/(A + W) = fw/(rA(r + λ + f) + (r + f)w)`
    have form : ∀ f w : ℝ, 0 < r + lam + f →
        workers_U r lam f w / (A + workers_W r lam f w) =
          f * w / (r * A * (r + lam + f) + (r + f) * w) := by
      intro f w hs
      simp only [workers_U, workers_W]
      have : r * (r + lam + f) ≠ 0 := (mul_pos hr hs).ne'
      field_simp
    rw [form f₁ w₁ hs₁, form f₂ w₂ hs₂]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have e : f₂ * w₂ * (r * A * (r + lam + f₁) + (r + f₁) * w₁) -
        f₁ * w₁ * (r * A * (r + lam + f₂) + (r + f₂) * w₂) =
        r * A * (f₂ * w₂ * (r + lam + f₁) - f₁ * w₁ * (r + lam + f₂)) +
          r * w₁ * w₂ * (f₂ - f₁) := by ring
    have h3 : 0 ≤ r * w₁ * w₂ * (f₂ - f₁) := mul_nonneg (by positivity) (by linarith)
    nlinarith [mul_lt_mul_of_pos_left (sub_pos.mpr hcross) (mul_pos hr hA)]
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_lt_mul_of_pos_left hU hA]

/-- Pissarides, p. 172: "when `θ` is lower, all three expressions we derived for `l_r`, `U/A`,
`U/(A + W)`, and `U/(A + U)` are also lower, both when wages are held constant and when they are
allowed to vary according to the equilibrium wage equation (1.23)". For `A > 0`, a job-finding
rate `θ ↦ θq(θ)` strictly increasing on `θ > 0` and a positive wage schedule `w(θ)` monotone on
`θ > 0` (a constant wage, or `w(θ) = βp(1 + cθ)`, `workers_discouraged_eqmWage`): each level is
strictly increasing in `θ`. -/
theorem workers_discouraged {q w : ℝ → ℝ} {r lam A θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hA : 0 < A) (hq : ∀ θ > 0, 0 < q θ) (hmono : StrictMonoOn (fun θ => θ * q θ) (Ioi 0))
    (hw : MonotoneOn w (Ioi 0)) (hwpos : ∀ θ > 0, 0 < w θ) (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) :
    workers_U r lam (θ₁ * q θ₁) (w θ₁) / A < workers_U r lam (θ₂ * q θ₂) (w θ₂) / A ∧
      workers_U r lam (θ₁ * q θ₁) (w θ₁) / (A + workers_W r lam (θ₁ * q θ₁) (w θ₁)) <
        workers_U r lam (θ₂ * q θ₂) (w θ₂) / (A + workers_W r lam (θ₂ * q θ₂) (w θ₂)) ∧
      workers_U r lam (θ₁ * q θ₁) (w θ₁) / (A + workers_U r lam (θ₁ * q θ₁) (w θ₁)) <
        workers_U r lam (θ₂ * q θ₂) (w θ₂) / (A + workers_U r lam (θ₂ * q θ₂) (w θ₂)) := by
  have hθ₂ : 0 < θ₂ := by linarith
  have hf := hmono (mem_Ioi.mpr hθ₁) (mem_Ioi.mpr hθ₂) hθ
  exact workers_lr_strictMono hr hlam hA (mul_pos hθ₁ (hq θ₁ hθ₁)) hf.le (hwpos θ₁ hθ₁)
    (hw (mem_Ioi.mpr hθ₁) (mem_Ioi.mpr hθ₂) hθ.le) (Or.inl hf)

/-- Pissarides, p. 172: the equilibrium wage (1.23) with `z = 0`, `w(θ) = βp(1 + cθ)`, is a
positive wage schedule monotone in `θ > 0`, so `workers_discouraged` applies to it (as it does
to a constant wage). -/
theorem workers_discouraged_eqmWage {β p c : ℝ} (hβ : 0 < β) (hp : 0 < p) (hc : 0 ≤ c) :
    MonotoneOn (fun θ => β * p * (1 + c * θ)) (Ioi 0) ∧
      ∀ θ > 0, 0 < β * p * (1 + c * θ) := by
  refine ⟨fun a _ b _ hab => ?_, fun θ hθ => by positivity⟩
  have : 0 ≤ β * p * c := by positivity
  simp only
  nlinarith

/-- Pissarides, p. 173: with `A = 0` the reservation level of a member of a household with an
unemployed participant is `U/(A + U) = 1` whatever `θ`, so these secondary workers "are not
discouraged"; the claim of p. 172 that `U/(A + U)` is lower when `θ` is lower therefore needs
`A > 0`. -/
theorem workers_A0 {U : ℝ} (hU : 0 < U) : U / (0 + U) = 1 := by
  rw [zero_add, div_self hU.ne']

/-- Pissarides, (7.11), p. 173: in a household with `A = 0` and an employed primary member,
`l_r = U/W`, and in equilibrium `U/W = θq(θ)/(r + θq(θ)) < 1` (only (1.10) with `z = 0`,
`rU = θq(θ)(W − U)`, is used; `f = θq(θ)`). -/
theorem eq_7_11 {r f U W : ℝ} (hr : 0 < r) (hf : 0 < f) (hW : 0 < W)
    (h10 : r * U = 0 + f * (W - U)) :
    U / (0 + W) = f / (r + f) ∧ f / (r + f) < 1 := by
  refine ⟨?_, (div_lt_one (by linarith)).mpr (by linarith)⟩
  rw [zero_add, div_eq_div_iff hW.ne' (by linarith)]
  linarith

/-- Pissarides, p. 173: "the rest of the secondary workers are discouraged by higher
unemployment": `θ ↦ θq(θ)/(r + θq(θ))`, the value of `U/W` in (7.11), is strictly increasing in
`θ > 0` when `θq(θ)` is, so `U/W` FALLS as `θ` falls. -/
theorem workers_UW_strictMono {q : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hq : ∀ θ > 0, 0 < q θ)
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Ioi 0)) :
    StrictMonoOn (fun θ => θ * q θ / (r + θ * q θ)) (Ioi 0) := by
  intro a ha b hb hab
  have hfa : 0 < a * q a := mul_pos ha (hq a ha)
  have hfb : 0 < b * q b := mul_pos hb (hq b hb)
  have h := hmono ha hb hab
  simp only at h ⊢
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, p. 173, printed claim "`U/W` rises as `θ` falls" refuted: for any `q` with
`θq(θ)` strictly increasing on `θ > 0` and any `r > 0`, it is false that `U/W = θq/(r + θq)`
is higher at the lower of two tightness levels (here `θ = 1` against `θ = 2`). -/
theorem workers_UW_counter {q : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hq : ∀ θ > 0, 0 < q θ)
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Ioi 0)) :
    ¬ ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ →
      θ₂ * q θ₂ / (r + θ₂ * q θ₂) < θ₁ * q θ₁ / (r + θ₁ * q θ₁) := by
  intro h
  have h1 := h 1 2 one_pos one_lt_two
  have h2 := workers_UW_strictMono hr hq hmono (mem_Ioi.mpr one_pos)
    (mem_Ioi.mpr two_pos) one_lt_two
  simp only at h2
  linarith

/-- Pissarides, p. 174: "If now the general level of productivities improves, through an
increase in `p`, both forward-looking human wealth variables, `U` and `W`, increase by the same
proportion ... Therefore the reservation utility level `l_r` increases for all household types."
With `z = 0`, equilibrium tightness is the same at `p₁ < p₂` (Chapter 1, `statics_p_z0`), the
wage `βp(1 + cθ)` and hence `U`, `W` scale by `p₂/p₁`, and with `A > 0` every reservation level
is strictly higher at `p₂`. -/
theorem workers_productivity {q : ℝ → ℝ} {r lam β c A p₁ p₂ θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hc : 0 < c) (hA : 0 < A) (hp₁ : 0 < p₁)
    (hp12 : p₁ < p₂) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Ioi 0)) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : LaborMarket.equilibrium_gap q r lam β p₁ 0 (p₁ * c) θ₁ = 0)
    (h₂ : LaborMarket.equilibrium_gap q r lam β p₂ 0 (p₂ * c) θ₂ = 0) :
    θ₁ = θ₂ ∧
      workers_U r lam (θ₂ * q θ₂) (β * p₂ * (1 + c * θ₂)) =
        p₂ / p₁ * workers_U r lam (θ₁ * q θ₁) (β * p₁ * (1 + c * θ₁)) ∧
      workers_W r lam (θ₂ * q θ₂) (β * p₂ * (1 + c * θ₂)) =
        p₂ / p₁ * workers_W r lam (θ₁ * q θ₁) (β * p₁ * (1 + c * θ₁)) ∧
      workers_U r lam (θ₁ * q θ₁) (β * p₁ * (1 + c * θ₁)) / A <
        workers_U r lam (θ₂ * q θ₂) (β * p₂ * (1 + c * θ₂)) / A ∧
      workers_U r lam (θ₁ * q θ₁) (β * p₁ * (1 + c * θ₁)) /
          (A + workers_W r lam (θ₁ * q θ₁) (β * p₁ * (1 + c * θ₁))) <
        workers_U r lam (θ₂ * q θ₂) (β * p₂ * (1 + c * θ₂)) /
          (A + workers_W r lam (θ₂ * q θ₂) (β * p₂ * (1 + c * θ₂))) ∧
      workers_U r lam (θ₁ * q θ₁) (β * p₁ * (1 + c * θ₁)) /
          (A + workers_U r lam (θ₁ * q θ₁) (β * p₁ * (1 + c * θ₁))) <
        workers_U r lam (θ₂ * q θ₂) (β * p₂ * (1 + c * θ₂)) /
          (A + workers_U r lam (θ₂ * q θ₂) (β * p₂ * (1 + c * θ₂))) := by
  have hrl : 0 < r + lam := by linarith
  have he := LaborMarket.statics_p_z0 hrl hβ0.le hc hp₁ (by linarith) hq hanti hθ₁ hθ₂ h₁ h₂
  subst he
  have hf : 0 < θ₁ * q θ₁ := mul_pos hθ₁ (hq θ₁ hθ₁)
  have hs : 0 < r + lam + θ₁ * q θ₁ := by linarith
  have hw₁ : 0 < β * p₁ * (1 + c * θ₁) := by positivity
  have hwlt : β * p₁ * (1 + c * θ₁) < β * p₂ * (1 + c * θ₁) := by
    have : 0 < β * (1 + c * θ₁) := by positivity
    nlinarith
  obtain ⟨h1, h2, h3⟩ := workers_lr_strictMono hr hlam hA hf le_rfl hw₁ hwlt.le (Or.inr hwlt)
  refine ⟨rfl, ?_, ?_, h1, h2, h3⟩
  · simp only [workers_U]; field_simp
  · simp only [workers_W]; field_simp

/-- Pissarides, pp. 174–175: "if the returns from participation remain high, nonhuman wealth
also increases ... the participation rate returns to its original value": the reservation level
`U/(A + W)` is homogeneous of degree zero in nonhuman wealth and the wage, so scaling `A` and `w`
by the same `k > 0` leaves it unchanged (likewise `U/A` and `U/(A + U)`). -/
theorem workers_lr_homogeneous {r lam f w A k : ℝ} (hk : 0 < k) :
    workers_U r lam f (k * w) / (k * A + workers_W r lam f (k * w)) =
        workers_U r lam f w / (A + workers_W r lam f w) ∧
      workers_U r lam f (k * w) / (k * A) = workers_U r lam f w / A ∧
      workers_U r lam f (k * w) / (k * A + workers_U r lam f (k * w)) =
        workers_U r lam f w / (A + workers_U r lam f w) := by
  have hU : workers_U r lam f (k * w) = k * workers_U r lam f w := by
    simp only [workers_U]; ring
  have hW : workers_W r lam f (k * w) = k * workers_W r lam f w := by
    simp only [workers_W]; ring
  rw [hU, hW, ← mul_add, ← mul_add, mul_div_mul_left _ _ hk.ne', mul_div_mul_left _ _ hk.ne',
    mul_div_mul_left _ _ hk.ne']
  exact ⟨rfl, rfl, rfl⟩

end Pissarides.ParticipationHours

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §7.2: participation of secondary workers, (7.12)–(7.16)

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §7.2, pp. 172–174. Households with
`A = 0` whose primary worker always participates: a secondary worker with an unemployed primary
member has `l_r = 1`, one with an employed primary member has `l_r = U/W = θq/(r + θq)` (7.11).
With unemployment `u = λ/(λ + θq(θ))` (Chapter 1, `matching_ssUnemp`) the secondary participation
rate is (7.12) `P₀ = uH(1) + (1 − u)H(U/W)` (`secondary_P0`, `eq_7_12`). `q` is differentiable at
`θ` with `θq′(θ) = −ηq(θ)` (`η` the elasticity of (1.2)).

* `secondary_f_hasDerivAt`: `(θq(θ))′ = q(θ)(1 − η)`; (7.15) (`eq_7_15`): `∂u/∂θ`;
  `secondary_UW_hasDerivAt`: `∂(U/W)/∂θ = rq(1 − η)/(r + θq)²`.
* (7.13) (`eq_7_13`): the exact derivative of `P₀`; `secondary_signs`: the added-worker term is
  `≤ 0` and the discouraged-worker term `≥ 0`.
* (7.14) is printed with `=` but is a first-order approximation. Proved instead: the first-order
  statement (`secondary_eq_7_14_firstOrder`, the Taylor remainder is `o(1 − U/W)`), the exact
  mean-value form `H(1) − H(U/W) = H′(ξ)(1 − U/W)` (`secondary_eq_7_14_mvt`), and that (7.14) is
  exact when `H` is affine on `[U/W, 1]`, e.g. a uniform distribution (`secondary_eq_7_14_affine`).
* (7.16): `eq_7_16_exact` — the exact derivative, with `H′(ξ)` in the added-worker term;
  `eq_7_16` — the printed formula, valid whenever (7.14) holds exactly.
* The bracket `−λ/(λ + θq) + θq/(r + θq)` (`secondary_bracket`): positive iff `(θq)² > λr`,
  equal to `1 − 2u` when `r = λ`; the second term falls to `u` iff `r = (θq)²/λ = λ((1 − u)/u)²`,
  which exceeds `λ` iff `u < 1/2`. `secondary_addedWorker_dominates`: under exact (7.14), `P₀`
  falls with `θ` iff `r > (θq)²/λ` (sharp; the text says only that `r` "needs to be much higher
  than `λ`"); `secondary_sign_exact`: without (7.14), the sign conclusions survive one-sidedly
  when the density `H′` is monotone on `[U/W, 1]`.
-/

namespace Pissarides.ParticipationHours

open Set Filter Topology Asymptotics

/-- Pissarides, (7.12), p. 173: the participation rate of secondary workers
`P₀(θ) = uH(1) + (1 − u)H(U/W)` with `u = λ/(λ + θq(θ))` and `U/W = θq(θ)/(r + θq(θ))`. -/
noncomputable def secondary_P0 (H q : ℝ → ℝ) (r lam θ : ℝ) : ℝ :=
  LaborMarket.matching_ssUnemp q lam θ * H 1 +
    (1 - LaborMarket.matching_ssUnemp q lam θ) * H (θ * q θ / (r + θ * q θ))

/-- Pissarides, (7.12), p. 173: in households with `A = 0`, a fraction `u` of primary workers is
unemployed, with `l_r = U/(0 + U) = 1`, and a fraction `1 − u` employed, with
`l_r = U/(0 + W) = θq/(r + θq)` (7.11); so the participation rate of secondary workers is
`uH(U/(0 + U)) + (1 − u)H(U/(0 + W)) = P₀`. -/
theorem eq_7_12 {H q : ℝ → ℝ} {r lam θ U W : ℝ} (hr : 0 < r) (hf : 0 < θ * q θ) (hU : 0 < U)
    (hW : 0 < W) (h10 : r * U = 0 + θ * q θ * (W - U)) :
    LaborMarket.matching_ssUnemp q lam θ * H (U / (0 + U)) +
        (1 - LaborMarket.matching_ssUnemp q lam θ) * H (U / (0 + W)) =
      secondary_P0 H q r lam θ := by
  rw [workers_A0 hU, (eq_7_11 hr hf hW h10).1, secondary_P0]

/-- Pissarides, p. 173: with `θq′(θ) = −ηq(θ)`, the job-finding rate has derivative
`(θq(θ))′ = q(θ)(1 − η)`. -/
theorem secondary_f_hasDerivAt {q : ℝ → ℝ} {θ dq η : ℝ} (hqd : HasDerivAt q dq θ)
    (hη : θ * dq = -η * q θ) : HasDerivAt (fun t => t * q t) (q θ * (1 - η)) θ :=
  ((hasDerivAt_id' θ).mul hqd).congr_deriv (by linarith)

/-- Pissarides, (7.15), p. 174: `∂u/∂θ = −λq(θ)(1 − η)/(λ + θq(θ))²
= −(1 − u)λ(1 − η)/(θ(λ + θq(θ)))` for `u = λ/(λ + θq(θ))`. -/
theorem eq_7_15 {q : ℝ → ℝ} {lam θ dq η : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hq : 0 < q θ)
    (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ) :
    HasDerivAt (LaborMarket.matching_ssUnemp q lam)
        (-(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2) θ ∧
      -(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2 =
        -(1 - LaborMarket.matching_ssUnemp q lam θ) *
          (lam * (1 - η) / (θ * (lam + θ * q θ))) := by
  have hs : 0 < lam + θ * q θ := by positivity
  have hf := (secondary_f_hasDerivAt hqd hη).const_add lam
  refine ⟨((hasDerivAt_const θ lam).div hf hs.ne').congr_deriv ?_, ?_⟩
  · field_simp
    ring
  · simp only [LaborMarket.matching_ssUnemp]
    field_simp
    ring

/-- Pissarides, (7.13), p. 173: `U/W = θq/(r + θq)` has derivative
`rq(θ)(1 − η)/(r + θq(θ))²` in `θ`. -/
theorem secondary_UW_hasDerivAt {q : ℝ → ℝ} {r θ dq η : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hq : 0 < q θ) (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ) :
    HasDerivAt (fun t => t * q t / (r + t * q t)) (r * q θ * (1 - η) / (r + θ * q θ) ^ 2) θ := by
  have hs : 0 < r + θ * q θ := by positivity
  have hf := secondary_f_hasDerivAt hqd hη
  refine (hf.div (hf.const_add r) hs.ne').congr_deriv ?_
  field_simp
  ring

/-- Pissarides, (7.13), p. 173: if `H` is differentiable at `U/W` with derivative `H′`, then
`∂P₀/∂θ = [H(1) − H(U/W)]∂u/∂θ + (1 − u)H′(U/W)·rq(θ)(1 − η)/(r + θq(θ))²`. -/
theorem eq_7_13 {H q : ℝ → ℝ} {r lam θ dq η dH : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hθ : 0 < θ)
    (hq : 0 < q θ) (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ)
    (hH : HasDerivAt H dH (θ * q θ / (r + θ * q θ))) :
    HasDerivAt (secondary_P0 H q r lam)
      ((H 1 - H (θ * q θ / (r + θ * q θ))) * (-(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2) +
        (1 - LaborMarket.matching_ssUnemp q lam θ) * dH *
          (r * q θ * (1 - η) / (r + θ * q θ) ^ 2)) θ := by
  have hu := (eq_7_15 hlam hθ hq hqd hη).1
  have hg := secondary_UW_hasDerivAt hr hθ hq hqd hη
  have hHg : HasDerivAt (fun t => H (t * q t / (r + t * q t)))
      (dH * (r * q θ * (1 - η) / (r + θ * q θ) ^ 2)) θ := hH.comp θ hg
  have hP := (hu.mul_const (H 1)).add ((hu.const_sub 1).mul hHg)
  refine hP.congr_deriv ?_
  ring

/-- Pissarides, p. 173: "The first term on the right-hand side of (7.13) shows the added-worker
effect of the change in `θ`, and it is negative because `∂u/∂θ < 0`. The second term shows the
discouraged-worker effect, and it is positive." For monotone `H` with `H′ ≥ 0`, `η < 1`: the first
term is `≤ 0` (strictly negative if `H(U/W) < H(1)`), the second `≥ 0`, and `∂u/∂θ < 0`. -/
theorem secondary_signs {H q : ℝ → ℝ} {r lam θ η dH : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hθ : 0 < θ) (hq : 0 < q θ) (hη1 : η < 1) (hH : Monotone H) (hdH : 0 ≤ dH) :
    -(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2 < 0 ∧
      (H 1 - H (θ * q θ / (r + θ * q θ))) * (-(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2) ≤ 0 ∧
      (H (θ * q θ / (r + θ * q θ)) < H 1 →
        (H 1 - H (θ * q θ / (r + θ * q θ))) *
          (-(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2) < 0) ∧
      0 ≤ (1 - LaborMarket.matching_ssUnemp q lam θ) * dH *
          (r * q θ * (1 - η) / (r + θ * q θ) ^ 2) := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have h1η : 0 < 1 - η := by linarith
  have hdu : -(lam * q θ * (1 - η)) / (lam + θ * q θ) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by have := mul_pos (mul_pos hlam hq) h1η; linarith) (by positivity)
  have hx : θ * q θ / (r + θ * q θ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hH1 : 0 ≤ H 1 - H (θ * q θ / (r + θ * q θ)) := sub_nonneg.mpr (hH hx)
  have hu1 : 0 ≤ 1 - LaborMarket.matching_ssUnemp q lam θ := by
    simp only [LaborMarket.matching_ssUnemp]
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  refine ⟨hdu, mul_nonpos_of_nonneg_of_nonpos hH1 hdu.le,
    fun h => mul_neg_of_pos_of_neg (by linarith) hdu, ?_⟩
  have : 0 ≤ r * q θ * (1 - η) / (r + θ * q θ) ^ 2 := by positivity
  exact mul_nonneg (mul_nonneg hu1 hdH) this

/-- Pissarides, (7.14), p. 173, as a first-order statement: if `H` is differentiable at `x` with
derivative `H′(x)`, then `H(y) − H(x) = H′(x)(y − x) + o(y − x)` as `y → x`; (7.14) is this
expansion at `x = U/W`, evaluated at `y = 1`, with the remainder dropped. -/
theorem secondary_eq_7_14_firstOrder {H : ℝ → ℝ} {x dH : ℝ} (hH : HasDerivAt H dH x) :
    (fun y => H y - H x - dH * (y - x)) =o[𝓝 x] fun y => y - x := by
  have := hasDerivAt_iff_isLittleO.mp hH
  simp only [smul_eq_mul] at this
  refine this.congr_left fun y => ?_
  ring

/-- Pissarides, (7.14), p. 173, made exact: if `H` is differentiable on `[x, 1]` (`x < 1`), then
by the mean value theorem `H(1) − H(x) = H′(ξ)(1 − x)` for some `ξ ∈ (x, 1)`; (7.14) replaces
`H′(ξ)` by `H′(x)`. -/
theorem secondary_eq_7_14_mvt {H dH : ℝ → ℝ} {x : ℝ} (hx : x < 1)
    (hH : ∀ y ∈ Icc x 1, HasDerivAt H (dH y) y) :
    ∃ ξ ∈ Ioo x 1, H 1 - H x = dH ξ * (1 - x) := by
  have hc : ContinuousOn H (Icc x 1) := fun y hy => (hH y hy).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope H dH hx hc
    (fun y hy => hH y (Ioo_subset_Icc_self hy))
  refine ⟨ξ, hξ, ?_⟩
  rw [h]
  field_simp [(sub_pos.mpr hx).ne']

/-- Pissarides, (7.14), p. 173: the approximation is exact when `H` is affine on `[x, 1]`, as
for a uniform distribution of `l` (density `b`): `H(1) − H(x) = H′(x)(1 − x)` with `H′ = b`. -/
theorem secondary_eq_7_14_affine {a b x : ℝ} :
    HasDerivAt (fun y => a + b * y) b x ∧
      (a + b * 1) - (a + b * x) = b * (1 - x) := by
  refine ⟨?_, by ring⟩
  simpa using ((hasDerivAt_id' x).const_mul b).const_add a

/-- Pissarides, (7.16), p. 174, exact form: if `H` is differentiable on `[U/W, 1]`, there is
`ξ ∈ (U/W, 1)` with
`∂P₀/∂θ = (1 − u)·r(1 − η)/(θ(r + θq))·[−H′(ξ)λ/(λ + θq) + H′(U/W)θq/(r + θq)]`. -/
theorem eq_7_16_exact {H dH q : ℝ → ℝ} {r lam θ dq η : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hθ : 0 < θ) (hq : 0 < q θ) (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ)
    (hH : ∀ y ∈ Icc (θ * q θ / (r + θ * q θ)) 1, HasDerivAt H (dH y) y) :
    ∃ ξ ∈ Ioo (θ * q θ / (r + θ * q θ)) 1,
      HasDerivAt (secondary_P0 H q r lam)
        ((1 - LaborMarket.matching_ssUnemp q lam θ) * (r * (1 - η) / (θ * (r + θ * q θ))) *
          (-(dH ξ) * (lam / (lam + θ * q θ)) +
            dH (θ * q θ / (r + θ * q θ)) * (θ * q θ / (r + θ * q θ)))) θ := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have hx : θ * q θ / (r + θ * q θ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨ξ, hξ, h14⟩ := secondary_eq_7_14_mvt hx hH
  refine ⟨ξ, hξ, ?_⟩
  have h13 := eq_7_13 hr hlam hθ hq hqd hη (hH _ ⟨le_rfl, hx.le⟩)
  refine h13.congr_deriv ?_
  rw [h14]
  simp only [LaborMarket.matching_ssUnemp]
  field_simp
  ring

/-- Pissarides, (7.16), p. 174: whenever the approximation (7.14) holds exactly,
`H(1) − H(U/W) = H′(U/W)(1 − U/W)` (e.g. `secondary_eq_7_14_affine`),
`∂P₀/∂θ = (1 − u)H′(U/W)·r(1 − η)/(θ(r + θq))·[−λ/(λ + θq) + θq/(r + θq)]`. -/
theorem eq_7_16 {H q : ℝ → ℝ} {r lam θ dq η dH : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hθ : 0 < θ)
    (hq : 0 < q θ) (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ)
    (hH : HasDerivAt H dH (θ * q θ / (r + θ * q θ)))
    (h14 : H 1 - H (θ * q θ / (r + θ * q θ)) = dH * (1 - θ * q θ / (r + θ * q θ))) :
    HasDerivAt (secondary_P0 H q r lam)
      ((1 - LaborMarket.matching_ssUnemp q lam θ) * dH * (r * (1 - η) / (θ * (r + θ * q θ))) *
        (-(lam / (lam + θ * q θ)) + θ * q θ / (r + θ * q θ))) θ := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  refine (eq_7_13 hr hlam hθ hq hqd hη hH).congr_deriv ?_
  rw [h14]
  simp only [LaborMarket.matching_ssUnemp]
  field_simp
  ring

/-- Pissarides, p. 174, the bracket of (7.16), `B = −λ/(λ + f) + f/(r + f)` with `f = θq(θ)`
and `u = λ/(λ + f)`: `B > 0` iff `f² > λr` and `B < 0` iff `f² < λr` (so the added-worker effect
dominates iff `r > f²/λ`); for `r = λ` the second term is the employment rate `1 − u` and
`B = 1 − 2u`; the second term falls to the level `u` of unemployment iff `r = f²/λ`, and
`f²/λ = λ((1 − u)/u)²`, which exceeds `λ` iff `u < 1/2`: "`r` needs to be much higher than `λ`". -/
theorem secondary_bracket {r lam f : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hf : 0 < f) :
    (0 < -(lam / (lam + f)) + f / (r + f) ↔ lam * r < f ^ 2) ∧
      (-(lam / (lam + f)) + f / (r + f) < 0 ↔ f ^ 2 < lam * r) ∧
      f / (lam + f) = 1 - lam / (lam + f) ∧
      -(lam / (lam + f)) + f / (lam + f) = 1 - 2 * (lam / (lam + f)) ∧
      (f / (r + f) = lam / (lam + f) ↔ r = f ^ 2 / lam) ∧
      f ^ 2 / lam = lam * ((1 - lam / (lam + f)) / (lam / (lam + f))) ^ 2 ∧
      (lam < f ^ 2 / lam ↔ lam / (lam + f) < 1 / 2) := by
  have hs : 0 < lam + f := by linarith
  have hrf : 0 < r + f := by linarith
  have e : -(lam / (lam + f)) + f / (r + f) = (f ^ 2 - lam * r) / ((lam + f) * (r + f)) := by
    field_simp; ring
  have hd : 0 < (lam + f) * (r + f) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e, div_pos_iff_of_pos_right hd, sub_pos]
  · rw [e, div_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · linarith
    · intro h; exact Or.inr ⟨by linarith, hd⟩
  · field_simp; ring
  · field_simp; ring
  · rw [div_eq_div_iff hrf.ne' hs.ne', eq_div_iff hlam.ne']
    constructor <;> intro h <;> linarith
  · field_simp; ring
  · rw [lt_div_iff₀ hlam, div_lt_iff₀ hs]
    constructor <;> intro h <;> nlinarith

/-- Pissarides, p. 174: "`r` needs to be much higher than `λ` in (7.16) for the added-worker
effect to dominate the discouraged-worker effect", made sharp. When (7.14) holds exactly and
`H′(U/W) > 0`, `η < 1`: the participation rate of secondary workers falls with `θ` (the
added-worker effect dominates) iff `r > (θq)²/λ`, and rises iff `r < (θq)²/λ`. -/
theorem secondary_addedWorker_dominates {H q : ℝ → ℝ} {r lam θ dq η dH : ℝ} (hr : 0 < r)
    (hlam : 0 < lam) (hθ : 0 < θ) (hq : 0 < q θ) (hqd : HasDerivAt q dq θ)
    (hη : θ * dq = -η * q θ) (hη1 : η < 1) (hdH : 0 < dH)
    (hH : HasDerivAt H dH (θ * q θ / (r + θ * q θ)))
    (h14 : H 1 - H (θ * q θ / (r + θ * q θ)) = dH * (1 - θ * q θ / (r + θ * q θ))) :
    (deriv (secondary_P0 H q r lam) θ < 0 ↔ (θ * q θ) ^ 2 / lam < r) ∧
      (0 < deriv (secondary_P0 H q r lam) θ ↔ r < (θ * q θ) ^ 2 / lam) := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  rw [(eq_7_16 hr hlam hθ hq hqd hη hH h14).deriv]
  have hu : 0 < 1 - LaborMarket.matching_ssUnemp q lam θ := by
    simp only [LaborMarket.matching_ssUnemp]
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hK : 0 < (1 - LaborMarket.matching_ssUnemp q lam θ) * dH *
      (r * (1 - η) / (θ * (r + θ * q θ))) := by
    have : 0 < r * (1 - η) / (θ * (r + θ * q θ)) :=
      div_pos (mul_pos hr (by linarith)) (by positivity)
    positivity
  obtain ⟨hpos, hneg, -⟩ := secondary_bracket hr hlam hf
  constructor
  · rw [mul_neg_iff, div_lt_iff₀ hlam]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith [hneg.mp h]
      · linarith
    · intro h; exact Or.inl ⟨hK, hneg.mpr (by linarith)⟩
  · rw [mul_pos_iff_of_pos_left hK, lt_div_iff₀ hlam, hpos]
    constructor <;> intro h <;> linarith

/-- Pissarides, (7.16), p. 174, without the approximation (7.14): from `eq_7_16_exact`, if the
density `H′` is nonincreasing on `[U/W, 1]` (`H′ ≤ H′(U/W)` there), `H′(U/W) > 0` and `η < 1`,
then `(θq)² > λr` still implies that `P₀` rises with `θ`; if `H′` is nondecreasing there
(`H′ ≥ H′(U/W)`), `(θq)² < λr` still implies that `P₀` falls. -/
theorem secondary_sign_exact {H dH q : ℝ → ℝ} {r lam θ dq η : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hθ : 0 < θ) (hq : 0 < q θ) (hqd : HasDerivAt q dq θ) (hη : θ * dq = -η * q θ)
    (hη1 : η < 1) (hdH : 0 < dH (θ * q θ / (r + θ * q θ)))
    (hH : ∀ y ∈ Icc (θ * q θ / (r + θ * q θ)) 1, HasDerivAt H (dH y) y) :
    ((∀ y ∈ Icc (θ * q θ / (r + θ * q θ)) 1, dH y ≤ dH (θ * q θ / (r + θ * q θ))) →
        lam * r < (θ * q θ) ^ 2 → 0 < deriv (secondary_P0 H q r lam) θ) ∧
      ((∀ y ∈ Icc (θ * q θ / (r + θ * q θ)) 1, dH (θ * q θ / (r + θ * q θ)) ≤ dH y) →
        (θ * q θ) ^ 2 < lam * r → deriv (secondary_P0 H q r lam) θ < 0) := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  obtain ⟨ξ, hξ, hD⟩ := eq_7_16_exact hr hlam hθ hq hqd hη hH
  rw [hD.deriv]
  set x := θ * q θ / (r + θ * q θ) with hxdef
  have hξI : ξ ∈ Icc x 1 := Ioo_subset_Icc_self hξ
  have hu : 0 < 1 - LaborMarket.matching_ssUnemp q lam θ := by
    simp only [LaborMarket.matching_ssUnemp]
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hK : 0 < (1 - LaborMarket.matching_ssUnemp q lam θ) *
      (r * (1 - η) / (θ * (r + θ * q θ))) :=
    mul_pos hu (div_pos (mul_pos hr (by linarith)) (by positivity))
  have hl : 0 < lam / (lam + θ * q θ) := by positivity
  obtain ⟨hpos, hneg, -⟩ := secondary_bracket hr hlam hf
  refine ⟨fun hmon h => mul_pos hK ?_, fun hmon h => mul_neg_of_pos_of_neg hK ?_⟩
  · have hB := hpos.mpr h
    have h1 : -(dH ξ) * (lam / (lam + θ * q θ)) ≥ -(dH x) * (lam / (lam + θ * q θ)) := by
      have := hmon ξ hξI
      nlinarith
    have h2 : 0 < dH x * (-(lam / (lam + θ * q θ)) + θ * q θ / (r + θ * q θ)) := mul_pos hdH hB
    rw [hxdef] at h2 ⊢
    nlinarith
  · have hB := hneg.mpr h
    have h1 : -(dH ξ) * (lam / (lam + θ * q θ)) ≤ -(dH x) * (lam / (lam + θ * q θ)) := by
      have := hmon ξ hξI
      nlinarith
    have h2 : dH x * (-(lam / (lam + θ * q θ)) + θ * q θ / (r + θ * q θ)) < 0 :=
      mul_neg_of_pos_of_neg hdH hB
    rw [hxdef] at h2 ⊢
    nlinarith

end Pissarides.ParticipationHours

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §7.3: hours of work chosen by the worker

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §7.3, pp. 175–176 and 178. Instantaneous
utility in employment is (7.17) `w·h·φ(1 − h)`, `0 ≤ h ≤ 1`, with `φ′ > 0`, `φ″ ≤ 0`. Throughout,
`φ` has derivative `dφ` everywhere, `φ > 0` on `(0, 1]`, `dφ > 0` on `[0, 1]` and `dφ` is
nonincreasing on `[0, 1]` (the book's `φ″ ≤ 0`); `hours_example_linear` shows `φ(x) = x`
satisfies all of this.

* `hours_elast`: the elasticity `φ′(1 − h)h/φ(1 − h)`; `hours_ratio_strictMono` and
  `hours_elast_strictMono` (p. 178, "by the concavity of `φ(1 − h)`, the elasticity expression in
  (7.31) increases in `h`"): `φ′(1 − h)/φ(1 − h)` and the elasticity are strictly increasing on
  `[0, 1)`.
* (7.18)–(7.19) (`hours_value`): the worker's value `W(h) = (w·hφ(1 − h) + λU)/(r + λ)`.
* (7.20): `eq_7_20` — an interior local maximum of `W` has elasticity `1`; `hours_worker_optimum`
  — conversely elasticity `1` at an interior `h₀` makes `h₀` the unique maximiser of `W` on
  `[0, 1]`; `hours_worker_independent` — the hours chosen do not depend on `w`, `U`, `r`, `λ` or
  `θ` (p. 176).
-/

namespace Pissarides.ParticipationHours

open Set

/-- Pissarides, (7.20), p. 176: the elasticity `φ′(1 − h)h/φ(1 − h)` of the utility of leisure
with respect to hours of work. -/
noncomputable def hours_elast (φ dφ : ℝ → ℝ) (h : ℝ) : ℝ := dφ (1 - h) / φ (1 - h) * h

/-- Pissarides, (7.17), p. 175: with `φ′ > 0` on `[0, 1]`, `φ` is strictly increasing on
`[0, 1]`. -/
theorem hours_phi_strictMono {φ dφ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x) : StrictMonoOn φ (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun x _ => (hφ x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hφ x).deriv]
  exact hd x (Ioo_subset_Icc_self hx)

/-- Pissarides, p. 178: `h ↦ φ′(1 − h)/φ(1 − h)` is strictly increasing on `[0, 1)`
(`φ′(1 − h)` rises with `h` as `φ″ ≤ 0`, and `φ(1 − h) > 0` falls). -/
theorem hours_ratio_strictMono {φ dφ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x)
    (hconc : AntitoneOn dφ (Icc 0 1)) :
    StrictMonoOn (fun h => dφ (1 - h) / φ (1 - h)) (Ico 0 1) := by
  intro a ha b hb hab
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have hmem : ∀ x ∈ Ico (0 : ℝ) 1, 1 - x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hφa : 0 < φ (1 - a) := hpos _ ⟨by linarith, by linarith⟩
  have hφb : 0 < φ (1 - b) := hpos _ ⟨by linarith, by linarith⟩
  have hφab : φ (1 - b) < φ (1 - a) :=
    hours_phi_strictMono hφ hd (hmem b ⟨hb0, hb1⟩) (hmem a ⟨ha0, ha1⟩) (by linarith)
  have hdab : dφ (1 - a) ≤ dφ (1 - b) :=
    hconc (hmem b ⟨hb0, hb1⟩) (hmem a ⟨ha0, ha1⟩) (by linarith)
  have hdb : 0 < dφ (1 - b) := hd _ (hmem b ⟨hb0, hb1⟩)
  simp only
  calc dφ (1 - a) / φ (1 - a) ≤ dφ (1 - b) / φ (1 - a) :=
        div_le_div_of_nonneg_right hdab hφa.le
    _ < dφ (1 - b) / φ (1 - b) := div_lt_div_of_pos_left hdb hφb hφab

/-- Pissarides, p. 178: "By the concavity of `φ(1 − h)`, the elasticity expression in (7.31)
increases in `h`": `hours_elast` is strictly increasing on `[0, 1)`. -/
theorem hours_elast_strictMono {φ dφ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x)
    (hconc : AntitoneOn dφ (Icc 0 1)) : StrictMonoOn (hours_elast φ dφ) (Ico 0 1) := by
  intro a ha b hb hab
  have hG := hours_ratio_strictMono hφ hpos hd hconc ha hb hab
  simp only at hG
  have hGb : 0 < dφ (1 - b) / φ (1 - b) :=
    div_pos (hd _ ⟨by linarith [hb.2], by linarith [hb.1]⟩)
      (hpos _ ⟨by linarith [hb.2], by linarith [hb.1]⟩)
  simp only [hours_elast]
  calc dφ (1 - a) / φ (1 - a) * a ≤ dφ (1 - b) / φ (1 - b) * a :=
        mul_le_mul_of_nonneg_right hG.le ha.1
    _ < dφ (1 - b) / φ (1 - b) * b := mul_lt_mul_of_pos_left hab hGb

/-- Pissarides, (7.17), p. 175: `h ↦ hφ(1 − h)` has derivative `φ(1 − h) − hφ′(1 − h)`. -/
theorem hours_g_hasDerivAt {φ dφ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x) (h : ℝ) :
    HasDerivAt (fun t => t * φ (1 - t)) (φ (1 - h) - h * dφ (1 - h)) h := by
  have h1 : HasDerivAt (fun t => φ (1 - t)) (dφ (1 - h) * (-1)) h :=
    (hφ (1 - h)).comp h ((hasDerivAt_id' h).const_sub 1)
  refine ((hasDerivAt_id' h).mul h1).congr_deriv ?_
  ring

/-- Pissarides, (7.18)–(7.19), p. 176: given `U`, the asset equation
`rW = w·hφ(1 − h) + λ(U − W)` (`r + λ > 0`) has the solution
`W(h) = (w·hφ(1 − h) + λU)/(r + λ)`. -/
theorem hours_value {r lam w h φh U W : ℝ} (hrl : 0 < r + lam)
    (h19 : r * W = w * (h * φh) + lam * (U - W)) :
    W = (w * (h * φh) + lam * U) / (r + lam) := by
  rw [eq_div_iff hrl.ne']; linarith

/-- Pissarides, (7.20), p. 176: "If hours of work are chosen by workers, `h` maximizes `W` for
given `w` and `U`. Hence optimum hours satisfy `φ′(1 − h)h/φ(1 − h) = 1`": at an interior local
maximum `h₀ ∈ (0, 1)` of `W(h) = (w·hφ(1 − h) + λU)/(r + λ)` (`w > 0`, `r + λ > 0`), the
elasticity is `1`. -/
theorem eq_7_20 {φ dφ : ℝ → ℝ} {r lam w U h₀ : ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hrl : 0 < r + lam) (hw : 0 < w)
    (hh : h₀ ∈ Ioo (0 : ℝ) 1)
    (hmax : IsLocalMax (fun h => (w * (h * φ (1 - h)) + lam * U) / (r + lam)) h₀) :
    hours_elast φ dφ h₀ = 1 := by
  have hD : HasDerivAt (fun h => (w * (h * φ (1 - h)) + lam * U) / (r + lam))
      (w * (φ (1 - h₀) - h₀ * dφ (1 - h₀)) / (r + lam)) h₀ :=
    (((hours_g_hasDerivAt hφ h₀).const_mul w).add_const (lam * U)).div_const (r + lam)
  have h0 := hmax.hasDerivAt_eq_zero hD
  have hφ0 : 0 < φ (1 - h₀) := hpos _ ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hz : φ (1 - h₀) - h₀ * dφ (1 - h₀) = 0 := by
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hrl.ne') with h | h
    · exact absurd h hw.ne'
    · exact h
  rw [hours_elast, div_mul_eq_mul_div, div_eq_one_iff_eq hφ0.ne']
  linarith

/-- Pissarides, (7.20), p. 176, sufficiency and uniqueness: if `h₀ ∈ (0, 1)` has elasticity `1`,
then `h₀` is the unique maximiser on `[0, 1]` of `W(h) = (w·hφ(1 − h) + λU)/(r + λ)` for every
`w > 0`, `r + λ > 0` and `U` (the derivative `wφ(1 − h)(1 − elasticity)/(r + λ)` is positive
below `h₀` and negative above, by `hours_elast_strictMono`). -/
theorem hours_worker_optimum {φ dφ : ℝ → ℝ} {r lam w U h₀ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x) (hconc : AntitoneOn dφ (Icc 0 1))
    (hrl : 0 < r + lam) (hw : 0 < w) (hh : h₀ ∈ Ioo (0 : ℝ) 1)
    (he : hours_elast φ dφ h₀ = 1) :
    ∀ h ∈ Icc (0 : ℝ) 1, h ≠ h₀ →
      (w * (h * φ (1 - h)) + lam * U) / (r + lam) <
        (w * (h₀ * φ (1 - h₀)) + lam * U) / (r + lam) := by
  have hE := hours_elast_strictMono hφ hpos hd hconc
  set g : ℝ → ℝ := fun t => t * φ (1 - t) with hg
  have hgd : ∀ x, φ (1 - x) ≠ 0 → deriv g x = φ (1 - x) * (1 - hours_elast φ dφ x) :=
    fun x h0 => by
      rw [(hours_g_hasDerivAt hφ x).deriv, hours_elast]
      field_simp
  have hcont : Continuous g :=
    continuous_id.mul ((continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt).comp
      (continuous_const.sub continuous_id))
  have hup : StrictMonoOn g (Icc 0 h₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 h₀) hcont.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    have hx1 : x < 1 := by linarith [hx.2, hh.2]
    have hφx : 0 < φ (1 - x) := hpos _ ⟨by linarith, by linarith [hx.1]⟩
    rw [hgd x hφx.ne']
    have hlt : hours_elast φ dφ x < hours_elast φ dφ h₀ :=
      hE ⟨hx.1.le, hx1⟩ ⟨hh.1.le, hh.2⟩ hx.2
    exact mul_pos hφx (by linarith)
  have hdown : StrictAntiOn g (Icc h₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc h₀ 1) hcont.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    have hφx : 0 < φ (1 - x) := hpos _ ⟨by linarith [hx.2], by linarith [hx.1, hh.1]⟩
    rw [hgd x hφx.ne']
    have hlt : hours_elast φ dφ h₀ < hours_elast φ dφ x :=
      hE ⟨hh.1.le, hh.2⟩ ⟨by linarith [hx.1, hh.1], hx.2⟩ hx.1
    exact mul_neg_of_pos_of_neg hφx (by linarith)
  intro h hmem hne
  have hlt : g h < g h₀ := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hup ⟨hmem.1, hl.le⟩ ⟨hh.1.le, le_rfl⟩ hl
    · exact hdown ⟨le_rfl, hh.2.le⟩ ⟨hl.le, hmem.2⟩ hl
  simp only [hg] at hlt
  exact div_lt_div_of_pos_right (by nlinarith) hrl

/-- Pissarides, p. 176: "The wage rate does not affect hours ... Labor-market tightness does not
affect hours": if `h₀ ∈ (0, 1)` is a local maximum of the worker's value for one
`(w₁, U₁, r₁, λ₁)` (with `U₁` depending on `θ`), it maximises the worker's value on `[0, 1]` for
every other `(w₂, U₂, r₂, λ₂)` with `w₂ > 0`, `r₂ + λ₂ > 0`. -/
theorem hours_worker_independent {φ dφ : ℝ → ℝ} {r₁ lam₁ w₁ U₁ r₂ lam₂ w₂ U₂ h₀ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x) (hconc : AntitoneOn dφ (Icc 0 1))
    (hrl₁ : 0 < r₁ + lam₁) (hw₁ : 0 < w₁) (hrl₂ : 0 < r₂ + lam₂) (hw₂ : 0 < w₂)
    (hh : h₀ ∈ Ioo (0 : ℝ) 1)
    (hmax : IsLocalMax (fun h => (w₁ * (h * φ (1 - h)) + lam₁ * U₁) / (r₁ + lam₁)) h₀) :
    ∀ h ∈ Icc (0 : ℝ) 1, (w₂ * (h * φ (1 - h)) + lam₂ * U₂) / (r₂ + lam₂) ≤
      (w₂ * (h₀ * φ (1 - h₀)) + lam₂ * U₂) / (r₂ + lam₂) := by
  have he := eq_7_20 hφ hpos hrl₁ hw₁ hh hmax
  intro h hmem
  rcases eq_or_ne h h₀ with rfl | hne
  · exact le_rfl
  · exact (hours_worker_optimum hφ hpos hd hconc hrl₂ hw₂ hh he h hmem hne).le

/-- Pissarides, (7.17) and (7.20), pp. 175–176: the hypotheses on `φ` are satisfiable:
`φ(x) = x` has derivative `1 > 0`, is positive on `(0, 1]` and `φ′` is (constant, hence)
nonincreasing; its elasticity is `h/(1 − h)` and the worker chooses `h = 1/2`. -/
theorem hours_example_linear :
    (∀ x : ℝ, HasDerivAt (fun y : ℝ => y) ((fun _ : ℝ => (1 : ℝ)) x) x) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, 0 < (fun y : ℝ => y) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < (fun _ : ℝ => (1 : ℝ)) x) ∧
      AntitoneOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) ∧
      (∀ h, h ≠ 1 → hours_elast (fun y => y) (fun _ => 1) h = h / (1 - h)) ∧
      hours_elast (fun y => y) (fun _ => 1) (1 / 2) = 1 := by
  refine ⟨fun x => hasDerivAt_id' x, fun x hx => hx.1, fun _ _ => one_pos,
    fun _ _ _ _ _ => le_rfl, fun h hh => ?_, ?_⟩
  · simp only [hours_elast]
    field_simp
  · simp only [hours_elast]
    norm_num

end Pissarides.ParticipationHours

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §7.3: wages and hours set by a Nash bargain

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §7.3, pp. 176–179. Wages `w` (hourly)
and hours `h` in a job maximise the Nash product (7.23) `(W − U)^β (J − V)^{1−β}`, with `U` and `V`
taken as given. By (7.19) and (7.22), `W − U = (w·hφ(1 − h) − rU)/(r + λ)` and
`J − V = h(p − w)/(r + λ) − V` (`eq_7_19_22`). Hypotheses on `φ` as in `WorkerHours`.

* `hours_nash_foc`: at an interior local maximum of `a(t)^β b(t)^{1−β}` with `a, b > 0`,
  `βa′b + (1 − β)ab′ = 0`. (7.24)–(7.25) (`eq_7_24_25`): the first-order conditions at a local
  maximum of the Nash product in `(w, h)` jointly (via one-dimensional restrictions).
* `eq_7_24_global`: for fixed hours, (7.24) characterises the GLOBAL maximiser of the Nash product
  over wages with both surpluses nonnegative (Miao's `dm_nash_solution`).
* (7.26)–(7.29) (`eq_7_26`, `eq_7_27`, `eq_7_28`, `eq_7_29`): free entry, the job creation
  condition, the worker's surplus and the hourly wage `w = βp(1 + cθ/h)`;
  `nash_jobCreation`: (7.27) with (7.29) is the Chapter 1 condition (1.24) with `z = 0` and hiring
  cost `c/h` per hour (Chapter 1, `eq_1_24`).
* (7.30)–(7.31) (`eq_7_30`, `eq_7_31`): the elasticity equals `p/w > 1`;
  `nash_hours_exceed`: bargained hours exceed the worker's choice (7.20); `nash_hours_eq_iff`:
  they coincide iff `w = p`.
* (7.32) (`eq_7_32`): `φ′(1 − h)h/φ(1 − h) = 1/(β(1 + cθ/h))`, equivalently
  `φ′(1 − h)/φ(1 − h) = 1/(β(h + cθ))`; `nash_eq_7_32_unique`: at most one solution;
  `nash_eq_7_32_statics`: hours fall strictly with `θ` and with `β`; `nash_example_linear`: for
  `φ(x) = x` the solution is `h = (1 − βcθ)/(1 + β)`.
-/

namespace Pissarides.ParticipationHours

open Set

/-- Pissarides, (7.19) and (7.22), p. 176: given `U`, the asset equations
`rW = w·hφ(1 − h) + λ(U − W)` and `rJ = hp − hw − λJ` give
`W − U = (w·hφ(1 − h) − rU)/(r + λ)` and `J = h(p − w)/(r + λ)`. -/
theorem eq_7_19_22 {r lam w h φh p U W J : ℝ} (hrl : 0 < r + lam)
    (h19 : r * W = w * (h * φh) + lam * (U - W)) (h22 : r * J = h * p - h * w - lam * J) :
    W - U = (w * (h * φh) - r * U) / (r + lam) ∧ J = h * (p - w) / (r + lam) := by
  refine ⟨?_, ?_⟩ <;> rw [eq_div_iff hrl.ne'] <;> linarith

/-- Pissarides, (7.24)–(7.25), p. 177, the one-dimensional first-order condition of a Nash
product: if `a`, `b` are differentiable at `t` with `a(t), b(t) > 0` and `t` is a local maximum
of `a^β b^{1−β}`, then `βa′(t)b(t) + (1 − β)a(t)b′(t) = 0`. -/
theorem hours_nash_foc {a b : ℝ → ℝ} {a' b' β t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (ha0 : 0 < a t) (hb0 : 0 < b t)
    (hmax : IsLocalMax (fun s => a s ^ β * b s ^ (1 - β)) t) :
    β * a' * b t + (1 - β) * a t * b' = 0 := by
  have hA := ha.rpow_const (p := β) (Or.inl ha0.ne')
  have hB := hb.rpow_const (p := 1 - β) (Or.inl hb0.ne')
  have hz := hmax.hasDerivAt_eq_zero (hA.mul hB)
  rw [Real.rpow_sub_one ha0.ne', Real.rpow_sub_one hb0.ne'] at hz
  have hApos : 0 < a t ^ β := Real.rpow_pos_of_pos ha0 β
  have hBpos : 0 < b t ^ (1 - β) := Real.rpow_pos_of_pos hb0 (1 - β)
  have e : a' * β * (a t ^ β / a t) * b t ^ (1 - β) +
      a t ^ β * (b' * (1 - β) * (b t ^ (1 - β) / b t)) =
      a t ^ β * b t ^ (1 - β) / (a t * b t) * (β * a' * b t + (1 - β) * a t * b') := by
    field_simp
  rw [e] at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact absurd h (by positivity)
  · exact h

/-- Pissarides, (7.24)–(7.25), p. 177: let `(w₀, h₀)`, `h₀ ∈ (0, 1)`, be a local maximum (in
`ℝ²`) of the Nash product (7.23) `(W − U)^β (J − V)^{1−β}` with
`W − U = (w·hφ(1 − h) − rU)/(r + λ) > 0` and `J − V = h(p − w)/(r + λ) − V > 0` at `(w₀, h₀)`.
Then (7.24) `β(J − V)φ(1 − h) − (1 − β)(W − U) = 0` and
(7.25) `β(J − V)wφ(1 − h)(1 − φ′(1 − h)h/φ(1 − h)) + (1 − β)(W − U)(p − w) = 0`. -/
theorem eq_7_24_25 {φ dφ : ℝ → ℝ} {r lam β p U V w₀ h₀ : ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hrl : 0 < r + lam) (hh : h₀ ∈ Ioo (0 : ℝ) 1)
    (hW : 0 < (w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam))
    (hJ : 0 < h₀ * (p - w₀) / (r + lam) - V)
    (hmax : IsLocalMax (fun x : ℝ × ℝ => ((x.1 * (x.2 * φ (1 - x.2)) - r * U) / (r + lam)) ^ β *
      (x.2 * (p - x.1) / (r + lam) - V) ^ (1 - β)) (w₀, h₀)) :
    β * (h₀ * (p - w₀) / (r + lam) - V) * φ (1 - h₀) -
        (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) = 0 ∧
      β * (h₀ * (p - w₀) / (r + lam) - V) * w₀ * φ (1 - h₀) * (1 - hours_elast φ dφ h₀) +
        (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) * (p - w₀) = 0 := by
  have hφ0 : 0 < φ (1 - h₀) := hpos _ ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hh0 : 0 < h₀ := hh.1
  refine ⟨?_, ?_⟩
  · -- the wage direction
    have hmw : IsLocalMax (fun w => ((w * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) ^ β *
        (h₀ * (p - w) / (r + lam) - V) ^ (1 - β)) w₀ :=
      hmax.comp_continuous (g := fun w : ℝ => (w, h₀))
        (continuous_id.prodMk continuous_const).continuousAt
    have ha : HasDerivAt (fun w => (w * (h₀ * φ (1 - h₀)) - r * U) / (r + lam))
        (1 * (h₀ * φ (1 - h₀)) / (r + lam)) w₀ :=
      (((hasDerivAt_id' w₀).mul_const (h₀ * φ (1 - h₀))).sub_const (r * U)).div_const _
    have hb : HasDerivAt (fun w => h₀ * (p - w) / (r + lam) - V) (h₀ * (-1) / (r + lam)) w₀ :=
      ((((hasDerivAt_id' w₀).const_sub p).const_mul h₀).div_const _).sub_const V
    have hF := hours_nash_foc ha hb hW hJ hmw
    have e : β * (1 * (h₀ * φ (1 - h₀)) / (r + lam)) * (h₀ * (p - w₀) / (r + lam) - V) +
        (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) * (h₀ * (-1) / (r + lam)) =
        h₀ / (r + lam) * (β * (h₀ * (p - w₀) / (r + lam) - V) * φ (1 - h₀) -
          (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam))) := by ring
    rw [e] at hF
    rcases mul_eq_zero.mp hF with h | h
    · exact absurd h (div_pos hh0 hrl).ne'
    · exact h
  · -- the hours direction
    have hmh : IsLocalMax (fun h => ((w₀ * (h * φ (1 - h)) - r * U) / (r + lam)) ^ β *
        (h * (p - w₀) / (r + lam) - V) ^ (1 - β)) h₀ :=
      hmax.comp_continuous (g := fun h : ℝ => (w₀, h))
        (continuous_const.prodMk continuous_id).continuousAt
    have ha : HasDerivAt (fun h => (w₀ * (h * φ (1 - h)) - r * U) / (r + lam))
        (w₀ * (φ (1 - h₀) - h₀ * dφ (1 - h₀)) / (r + lam)) h₀ :=
      (((hours_g_hasDerivAt hφ h₀).const_mul w₀).sub_const (r * U)).div_const _
    have hb : HasDerivAt (fun h => h * (p - w₀) / (r + lam) - V) (1 * (p - w₀) / (r + lam)) h₀ :=
      (((hasDerivAt_id' h₀).mul_const (p - w₀)).div_const _).sub_const V
    have hF := hours_nash_foc ha hb hW hJ hmh
    have e : β * (w₀ * (φ (1 - h₀) - h₀ * dφ (1 - h₀)) / (r + lam)) *
          (h₀ * (p - w₀) / (r + lam) - V) +
        (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) * (1 * (p - w₀) / (r + lam)) =
        1 / (r + lam) * (β * (h₀ * (p - w₀) / (r + lam) - V) * w₀ * φ (1 - h₀) *
          (1 - hours_elast φ dφ h₀) +
            (1 - β) * ((w₀ * (h₀ * φ (1 - h₀)) - r * U) / (r + lam)) * (p - w₀)) := by
      simp only [hours_elast]
      field_simp
    rw [e] at hF
    rcases mul_eq_zero.mp hF with h | h
    · exact absurd h (div_pos one_pos hrl).ne'
    · exact h

/-- Pissarides, (7.24), p. 177, globally: fix hours `h > 0` with `φ(1 − h) = φh > 0`, and suppose
the match has positive joint surplus (`0 < −rU/(hφh) + p − (r + λ)V/h`). Then `w` maximises the
Nash product `(W − U)^β (J − V)^{1−β}` over the wages with both surpluses nonnegative (and is
itself such a wage) iff (7.24) `β(J − V)φh − (1 − β)(W − U) = 0`. Reduces to Miao's
`dm_nash_solution` by rescaling. -/
theorem eq_7_24_global {r lam β p U V h φh w : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hh : 0 < h) (hφh : 0 < φh)
    (hS : 0 < -(r * U) / (h * φh) + (p - (r + lam) * V / h)) :
    (0 ≤ (w * (h * φh) - r * U) / (r + lam) ∧ 0 ≤ h * (p - w) / (r + lam) - V ∧
      IsMaxOn (fun w' => ((w' * (h * φh) - r * U) / (r + lam)) ^ β *
          (h * (p - w') / (r + lam) - V) ^ (1 - β))
        {w' | 0 ≤ (w' * (h * φh) - r * U) / (r + lam) ∧ 0 ≤ h * (p - w') / (r + lam) - V} w) ↔
      β * (h * (p - w) / (r + lam) - V) * φh -
        (1 - β) * ((w * (h * φh) - r * U) / (r + lam)) = 0 := by
  set x₀ : ℝ := -(r * U) / (h * φh) with hx₀
  set y₀ : ℝ := p - (r + lam) * V / h with hy₀
  set kW : ℝ := h * φh / (r + lam) with hkW
  set kJ : ℝ := h / (r + lam) with hkJ
  have hkW0 : 0 < kW := by positivity
  have hkJ0 : 0 < kJ := by positivity
  have eW : ∀ w', (w' * (h * φh) - r * U) / (r + lam) = kW * (x₀ + w') := fun w' => by
    rw [hkW, hx₀]; field_simp; ring
  have eJ : ∀ w', h * (p - w') / (r + lam) - V = kJ * (y₀ - w') := fun w' => by
    rw [hkJ, hy₀]; field_simp; ring
  simp only [eW, eJ]
  have hset : {w' | 0 ≤ kW * (x₀ + w') ∧ 0 ≤ kJ * (y₀ - w')} =
      {w' | 0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w'} := by
    ext w'
    change (0 ≤ kW * (x₀ + w') ∧ 0 ≤ kJ * (y₀ - w')) ↔ (0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w')
    rw [mul_nonneg_iff_of_pos_left hkW0, mul_nonneg_iff_of_pos_left hkJ0]
  rw [hset, mul_nonneg_iff_of_pos_left hkW0, mul_nonneg_iff_of_pos_left hkJ0]
  set C : ℝ := kW ^ β * kJ ^ (1 - β) with hC
  have hC0 : 0 < C := by positivity
  have eN : ∀ w' ∈ {w' : ℝ | 0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w'},
      (kW * (x₀ + w')) ^ β * (kJ * (y₀ - w')) ^ (1 - β) =
        C * ((x₀ + w') ^ β * (y₀ - w') ^ (1 - β)) := fun w' hw' => by
    rw [Real.mul_rpow hkW0.le hw'.1, Real.mul_rpow hkJ0.le hw'.2, hC]; ring
  have hiff : ∀ w ∈ {w' : ℝ | 0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w'},
      (IsMaxOn (fun w' => (kW * (x₀ + w')) ^ β * (kJ * (y₀ - w')) ^ (1 - β))
        {w' | 0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w'} w ↔
      IsMaxOn (fun w' => (x₀ + w') ^ β * (y₀ - w') ^ (1 - β))
        {w' | 0 ≤ x₀ + w' ∧ 0 ≤ y₀ - w'} w) := fun w hw => by
    simp only [isMaxOn_iff]
    constructor
    · intro H w' hw'
      have := H w' hw'
      rw [eN w' hw', eN w hw] at this
      exact le_of_mul_le_mul_left this hC0
    · intro H w' hw'
      rw [eN w' hw', eN w hw]
      exact mul_le_mul_of_nonneg_left (H w' hw') hC0.le
  have hM := Miao.SearchAndMatching.dm_nash_solution (w := w) hβ0 hβ1 hS
  have efoc : β * (kJ * (y₀ - w)) * φh - (1 - β) * (kW * (x₀ + w)) =
      kW * (β * (y₀ - w) - (1 - β) * (x₀ + w)) := by
    rw [hkW, hkJ]; field_simp
  rw [efoc, mul_eq_zero, or_iff_right hkW0.ne', sub_eq_zero, ← hM]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (hiff w ⟨h1, h2⟩).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (hiff w ⟨h1, h2⟩).mpr h3⟩

/-- Pissarides, (7.26), p. 177: "in equilibrium `V = 0`, so from (7.21) `J = pc/q(θ)`"
(Chapter 1, `eq_1_7`). -/
theorem eq_7_26 {r qθ p c J : ℝ} (hq : 0 < qθ) (h21 : r * 0 = -(p * c) + qθ * (J - 0)) :
    J = p * c / qθ :=
  (LaborMarket.eq_1_7 hq).1 h21

/-- Pissarides, (7.27), p. 177: substituting (7.26) into (7.22),
`h(p − w) − (r + λ)pc/q(θ) = 0`. -/
theorem eq_7_27 {r lam qθ p c h w J : ℝ} (hq : 0 < qθ)
    (h21 : r * 0 = -(p * c) + qθ * (J - 0)) (h22 : r * J = h * p - h * w - lam * J) :
    h * (p - w) - (r + lam) / qθ * (p * c) = 0 := by
  have h26 := eq_7_26 hq h21
  rw [h26] at h22
  field_simp at h22 ⊢
  linarith

/-- Pissarides, (7.28), p. 177: from (7.18) `rU = θq(θ)(W − U)` and (7.19)
`rW = w·hφ(1 − h) + λ(U − W)`, `W − U = w·hφ(1 − h)/(r + λ + θq(θ))` (Chapter 1, `eq_1_12_13`
with `z = 0` and flow income `w·hφ(1 − h)`). -/
theorem eq_7_28 {r lam θ qθ w h φh U W : ℝ} (hs : 0 < r + lam + θ * qθ)
    (h18 : r * U = θ * qθ * (W - U)) (h19 : r * W = w * (h * φh) + lam * (U - W)) :
    W - U = w * (h * φh) / (r + lam + θ * qθ) := by
  have h10 : r * U = 0 + θ * qθ * (W - U) := by rw [zero_add]; exact h18
  have := (LaborMarket.eq_1_12_13 hs h10 h19).1
  rw [this, sub_zero]

/-- Pissarides, (7.29), p. 177: substituting `V = 0`, (7.26), (7.28) and `r + λ` from (7.27)
into (7.24) gives the hourly wage `w = βp(1 + cθ/h)` (`h, φ(1 − h) > 0`). -/
theorem eq_7_29 {r lam β θ qθ p c h w φh J W U : ℝ} (hq : 0 < qθ) (hh : 0 < h) (hφh : 0 < φh)
    (hs : 0 < r + lam + θ * qθ) (h24 : β * (J - 0) * φh - (1 - β) * (W - U) = 0)
    (h26 : J = p * c / qθ) (h27 : h * (p - w) - (r + lam) / qθ * (p * c) = 0)
    (h28 : W - U = w * (h * φh) / (r + lam + θ * qθ)) :
    w = β * p * (1 + c / h * θ) := by
  rw [h26, h28, sub_zero] at h24
  have E1 : β * (p * c) * (r + lam + θ * qθ) = (1 - β) * w * h * qθ := by
    have hD : (r + lam + θ * qθ) ≠ 0 := hs.ne'
    have k1 : β * (p * c / qθ) * φh * (qθ * (r + lam + θ * qθ)) =
        φh * (β * (p * c) * (r + lam + θ * qθ)) := by field_simp
    have k2 : (1 - β) * (w * (h * φh) / (r + lam + θ * qθ)) * (qθ * (r + lam + θ * qθ)) =
        φh * ((1 - β) * w * h * qθ) := by field_simp
    have : φh * (β * (p * c) * (r + lam + θ * qθ)) = φh * ((1 - β) * w * h * qθ) := by
      rw [← k1, ← k2, sub_eq_zero.mp h24]
    exact mul_left_cancel₀ hφh.ne' this
  have E2 : (r + lam) * (p * c) = qθ * h * (p - w) := by
    field_simp at h27; linarith
  have E3 : qθ * (β * h * p + β * p * c * θ - w * h) = 0 := by
    linear_combination E1 - β * E2
  have E4 : β * h * p + β * p * c * θ - w * h = 0 :=
    (mul_eq_zero.mp E3).resolve_left hq.ne'
  field_simp
  linarith

/-- Pissarides, p. 179: "the Beveridge curve and the job creation curve ... are given by the same
equations as before": the job creation condition (7.27) together with the wage equation (7.29)
holds iff (7.29) holds and `θ` solves the Chapter 1 equilibrium condition (1.24) with `z = 0` and
the hourly hiring cost `c/h` (Chapter 1, `eq_1_24`). -/
theorem nash_jobCreation {q : ℝ → ℝ} {r lam β p c h θ w : ℝ} (hh : 0 < h) (hq : q θ ≠ 0) :
    (h * (p - w) - (r + lam) / q θ * (p * c) = 0 ∧ w = β * p * (1 + c / h * θ)) ↔
      (w = β * p * (1 + c / h * θ) ∧
        LaborMarket.equilibrium_gap q r lam β p 0 (p * (c / h)) θ = 0) := by
  have key := LaborMarket.eq_1_24 (q := q) (r := r) (lam := lam) (β := β) (p := p) (z := 0)
    (c := c / h) (θ := θ) (w := w) hq
  simp only [mul_zero, zero_add] at key
  have e : h * (p - w) - (r + lam) / q θ * (p * c) =
      h * (p - w - (r + lam) * (p * (c / h)) / q θ) := by
    field_simp
  rw [e, mul_eq_zero, or_iff_right hh.ne']
  exact key

/-- Pissarides, (7.30), p. 177: "after substitution of `W − U` from (7.24) into (7.25)", with
`β(J − V)φ(1 − h) ≠ 0` and `w ≠ 0`, the elasticity equals the ratio of the marginal product of
labour to the wage: `φ′(1 − h)h/φ(1 − h) = p/w`. -/
theorem eq_7_30 {φ dφ : ℝ → ℝ} {β p w h S T : ℝ} (hβ : β ≠ 0) (hT : T ≠ 0) (hφ : φ (1 - h) ≠ 0)
    (hw : w ≠ 0) (h24 : β * T * φ (1 - h) - (1 - β) * S = 0)
    (h25 : β * T * w * φ (1 - h) * (1 - hours_elast φ dφ h) + (1 - β) * S * (p - w) = 0) :
    hours_elast φ dφ h = p / w := by
  have e : β * T * φ (1 - h) * (p - w * hours_elast φ dφ h) = 0 := by
    have hS : (1 - β) * S = β * T * φ (1 - h) := by linarith
    have : β * T * w * φ (1 - h) * (1 - hours_elast φ dφ h) + (1 - β) * S * (p - w) =
        β * T * φ (1 - h) * (p - w * hours_elast φ dφ h) := by
      rw [mul_assoc (1 - β) S, ← mul_assoc, hS]; ring
    rw [← this, h25]
  have hne : β * T * φ (1 - h) ≠ 0 := mul_ne_zero (mul_ne_zero hβ hT) hφ
  have := (mul_eq_zero.mp e).resolve_left hne
  rw [eq_div_iff hw]
  linarith

/-- Pissarides, (7.31), p. 178: "in equilibrium the marginal product of labor must be strictly
greater than the wage rate, as (7.27) implies": with `h, c, p, q(θ) > 0`, `r + λ > 0`, (7.27)
gives `p > w`, and with `w > 0` (7.30) gives `φ′(1 − h)h/φ(1 − h) = p/w > 1`. -/
theorem eq_7_31 {φ dφ : ℝ → ℝ} {r lam qθ p c h w : ℝ} (hrl : 0 < r + lam) (hq : 0 < qθ)
    (hp : 0 < p) (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (h27 : h * (p - w) - (r + lam) / qθ * (p * c) = 0) (h30 : hours_elast φ dφ h = p / w) :
    w < p ∧ 1 < hours_elast φ dφ h := by
  have hpos : 0 < (r + lam) / qθ * (p * c) := by positivity
  have hpw : w < p := by
    have : 0 < h * (p - w) := by linarith
    have := (pos_iff_pos_of_mul_pos this).mp hh
    linarith
  exact ⟨hpw, by rw [h30, one_lt_div hw]; exact hpw⟩

/-- Pissarides, p. 178: "hours are now higher than implied by the worker's choice rule, (7.20)":
if `h_W ∈ [0, 1)` satisfies (7.20) (elasticity `1`) and `h_N ∈ [0, 1)` has elasticity `> 1`
(7.31), then `h_W < h_N`. -/
theorem nash_hours_exceed {φ dφ : ℝ → ℝ} {hW hN : ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x)
    (hconc : AntitoneOn dφ (Icc 0 1)) (hWm : hW ∈ Ico (0 : ℝ) 1) (hNm : hN ∈ Ico (0 : ℝ) 1)
    (h20 : hours_elast φ dφ hW = 1) (h31 : 1 < hours_elast φ dφ hN) : hW < hN := by
  have hE := hours_elast_strictMono hφ hpos hd hconc
  rw [← h20] at h31
  exact (hE.lt_iff_lt hWm hNm).mp h31

/-- Pissarides, p. 178: "the two methods of determining hours give the same result only when the
wage rate is equal to the marginal product of labor": with `h_W` satisfying (7.20) and `h_N`
satisfying (7.30), `h_N = h_W` iff `w = p` (`w > 0`). -/
theorem nash_hours_eq_iff {φ dφ : ℝ → ℝ} {p w hW hN : ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x)
    (hconc : AntitoneOn dφ (Icc 0 1)) (hWm : hW ∈ Ico (0 : ℝ) 1) (hNm : hN ∈ Ico (0 : ℝ) 1)
    (hw : 0 < w) (h20 : hours_elast φ dφ hW = 1) (h30 : hours_elast φ dφ hN = p / w) :
    hN = hW ↔ w = p := by
  have hE := hours_elast_strictMono hφ hpos hd hconc
  constructor
  · intro h
    rw [h, h20, eq_comm, div_eq_one_iff_eq hw.ne'] at h30
    exact h30.symm
  · intro h
    rw [h, div_self (by linarith : p ≠ 0), ← h20] at h30
    exact hE.injOn hNm hWm h30

/-- Pissarides, (7.32), p. 178: substituting (7.29) `w = βp(1 + cθ/h)` into (7.30) gives
`φ′(1 − h)h/φ(1 − h) = 1/(β(1 + cθ/h))`, equivalently `φ′(1 − h)/φ(1 − h) = 1/(β(h + cθ))`
(`β, p, h > 0`, `cθ ≥ 0`, `φ(1 − h) ≠ 0`). -/
theorem eq_7_32 {φ dφ : ℝ → ℝ} {β p c θ h w : ℝ} (hβ : 0 < β) (hp : 0 < p) (hh : 0 < h)
    (hcθ : 0 ≤ c * θ) (hφ : φ (1 - h) ≠ 0) (h29 : w = β * p * (1 + c / h * θ))
    (h30 : hours_elast φ dφ h = p / w) :
    hours_elast φ dφ h = 1 / (β * (1 + c * θ / h)) ∧
      dφ (1 - h) / φ (1 - h) = 1 / (β * (h + c * θ)) := by
  have hpos : 0 < 1 + c * θ / h := by positivity
  have hpos2 : 0 < h + c * θ := by positivity
  have e1 : hours_elast φ dφ h = 1 / (β * (1 + c * θ / h)) := by
    rw [h30, h29]
    field_simp
  refine ⟨e1, ?_⟩
  have : dφ (1 - h) / φ (1 - h) = hours_elast φ dφ h / h := by
    rw [hours_elast]; field_simp
  rw [this, e1]
  field_simp

/-- Pissarides, (7.32), p. 178: (7.32) has at most one solution in `(0, 1)`: its left-hand side
`φ′(1 − h)/φ(1 − h)` is strictly increasing and its right-hand side `1/(β(h + cθ))` strictly
decreasing (`β > 0`, `cθ ≥ 0`). -/
theorem nash_eq_7_32_unique {φ dφ : ℝ → ℝ} {β c θ h₁ h₂ : ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x)
    (hconc : AntitoneOn dφ (Icc 0 1)) (hβ : 0 < β) (hcθ : 0 ≤ c * θ)
    (hh₁ : h₁ ∈ Ioo (0 : ℝ) 1) (hh₂ : h₂ ∈ Ioo (0 : ℝ) 1)
    (e₁ : dφ (1 - h₁) / φ (1 - h₁) = 1 / (β * (h₁ + c * θ)))
    (e₂ : dφ (1 - h₂) / φ (1 - h₂) = 1 / (β * (h₂ + c * θ))) : h₁ = h₂ := by
  have hG := hours_ratio_strictMono hφ hpos hd hconc
  have key : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a < b →
      dφ (1 - a) / φ (1 - a) = 1 / (β * (a + c * θ)) →
      dφ (1 - b) / φ (1 - b) = 1 / (β * (b + c * θ)) → False := by
    intro a b ha hb hab ea eb
    have h1 := hG (Ioo_subset_Ico_self ha) (Ioo_subset_Ico_self hb) hab
    simp only at h1
    rw [ea, eb] at h1
    have hA : 0 < β * (a + c * θ) := mul_pos hβ (by linarith [ha.1])
    have hlt : β * (a + c * θ) < β * (b + c * θ) := by nlinarith
    have := one_div_lt_one_div_of_lt hA hlt
    linarith
  rcases lt_trichotomy h₁ h₂ with h | h | h
  · exact (key h₁ h₂ hh₁ hh₂ h e₁ e₂).elim
  · exact h
  · exact (key h₂ h₁ hh₂ hh₁ h e₂ e₁).elim

/-- Pissarides, p. 178: "Higher tightness or share of labor reduce the wedge, so they also
reduce hours toward the level chosen by the utility-maximizing worker" and p. 179: "Any parameter
that increases equilibrium tightness reduces equilibrium hours". If `h₁` solves (7.32) at
`(β₁, θ₁)` and `h₂` at `(β₂, θ₂)` with `0 < β₁ ≤ β₂`, `0 ≤ θ₁ ≤ θ₂`, `c ≥ 0`, and
`β₁ < β₂` or `cθ₁ < cθ₂`, then `h₂ < h₁`. -/
theorem nash_eq_7_32_statics {φ dφ : ℝ → ℝ} {β₁ β₂ c θ₁ θ₂ h₁ h₂ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x) (hconc : AntitoneOn dφ (Icc 0 1)) (hβ₁ : 0 < β₁)
    (hβ : β₁ ≤ β₂) (hc : 0 ≤ c) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂)
    (hstrict : β₁ < β₂ ∨ c * θ₁ < c * θ₂) (hh₁ : h₁ ∈ Ioo (0 : ℝ) 1) (hh₂ : h₂ ∈ Ioo (0 : ℝ) 1)
    (e₁ : dφ (1 - h₁) / φ (1 - h₁) = 1 / (β₁ * (h₁ + c * θ₁)))
    (e₂ : dφ (1 - h₂) / φ (1 - h₂) = 1 / (β₂ * (h₂ + c * θ₂))) : h₂ < h₁ := by
  by_contra hcon'
  have hcon := not_lt.mp hcon'
  have hG := (hours_ratio_strictMono hφ hpos hd hconc).monotoneOn
    (Ioo_subset_Ico_self hh₁) (Ioo_subset_Ico_self hh₂) hcon
  rw [e₁, e₂] at hG
  have hcθ : c * θ₁ ≤ c * θ₂ := mul_le_mul_of_nonneg_left hθ hc
  have hcθ₁ : 0 ≤ c * θ₁ := mul_nonneg hc hθ₁
  have hA : 0 < β₁ * (h₁ + c * θ₁) := mul_pos hβ₁ (by linarith [hh₁.1])
  have hs : h₁ + c * θ₁ ≤ h₂ + c * θ₂ := by linarith
  have hlt : β₁ * (h₁ + c * θ₁) < β₂ * (h₂ + c * θ₂) := by
    rcases hstrict with h | h
    · calc β₁ * (h₁ + c * θ₁) < β₂ * (h₁ + c * θ₁) :=
            mul_lt_mul_of_pos_right h (by linarith [hh₁.1])
        _ ≤ β₂ * (h₂ + c * θ₂) := mul_le_mul_of_nonneg_left hs (by linarith)
    · calc β₁ * (h₁ + c * θ₁) < β₁ * (h₂ + c * θ₂) :=
            mul_lt_mul_of_pos_left (by linarith) hβ₁
        _ ≤ β₂ * (h₂ + c * θ₂) := mul_le_mul_of_nonneg_right hβ (by linarith [hh₂.1])
  have := one_div_lt_one_div_of_lt hA hlt
  linarith

/-- Pissarides, (7.32), p. 178, an instance: for `φ(x) = x` (`hours_example_linear`), with
`β > 0`, `cθ ≥ 0` and `βcθ < 1`, `h = (1 − βcθ)/(1 + β)` lies in `(0, 1)` and solves (7.32),
`φ′(1 − h)/φ(1 − h) = 1/(β(h + cθ))`. -/
theorem nash_example_linear {β c θ : ℝ} (hβ : 0 < β) (hcθ : 0 ≤ c * θ) (h1 : β * (c * θ) < 1) :
    (1 - β * (c * θ)) / (1 + β) ∈ Ioo (0 : ℝ) 1 ∧
      (fun _ : ℝ => (1 : ℝ)) (1 - (1 - β * (c * θ)) / (1 + β)) /
          (1 - (1 - β * (c * θ)) / (1 + β)) =
        1 / (β * ((1 - β * (c * θ)) / (1 + β) + c * θ)) := by
  have hb : 0 < 1 + β := by linarith
  refine ⟨⟨div_pos (by linarith) hb, (div_lt_one hb).mpr (by nlinarith)⟩, ?_⟩
  have hne : 1 - (1 - β * (c * θ)) / (1 + β) = β * ((1 - β * (c * θ)) / (1 + β) + c * θ) := by
    field_simp; ring
  rw [hne]

end Pissarides.ParticipationHours

set_option linter.style.longLine false
#print axioms Pissarides.ParticipationHours.participation_rU
#print axioms Pissarides.ParticipationHours.eq_7_1_3
#print axioms Pissarides.ParticipationHours.participation_rU_statics
#print axioms Pissarides.ParticipationHours.participation_partial
#print axioms Pissarides.ParticipationHours.participation_cdf
#print axioms Pissarides.ParticipationHours.eq_7_4
#print axioms Pissarides.ParticipationHours.eq_7_5
#print axioms Pissarides.ParticipationHours.participation_rate_mono
#print axioms Pissarides.ParticipationHours.participation_p
#print axioms Pissarides.ParticipationHours.workers_U
#print axioms Pissarides.ParticipationHours.workers_W
#print axioms Pissarides.ParticipationHours.workers_values
#print axioms Pissarides.ParticipationHours.eq_7_9_10
#print axioms Pissarides.ParticipationHours.workers_addedWorker
#print axioms Pissarides.ParticipationHours.workers_lr_strictMono
#print axioms Pissarides.ParticipationHours.workers_discouraged
#print axioms Pissarides.ParticipationHours.workers_discouraged_eqmWage
#print axioms Pissarides.ParticipationHours.workers_A0
#print axioms Pissarides.ParticipationHours.eq_7_11
#print axioms Pissarides.ParticipationHours.workers_UW_strictMono
#print axioms Pissarides.ParticipationHours.workers_UW_counter
#print axioms Pissarides.ParticipationHours.workers_productivity
#print axioms Pissarides.ParticipationHours.workers_lr_homogeneous
#print axioms Pissarides.ParticipationHours.secondary_P0
#print axioms Pissarides.ParticipationHours.eq_7_12
#print axioms Pissarides.ParticipationHours.secondary_f_hasDerivAt
#print axioms Pissarides.ParticipationHours.eq_7_15
#print axioms Pissarides.ParticipationHours.secondary_UW_hasDerivAt
#print axioms Pissarides.ParticipationHours.eq_7_13
#print axioms Pissarides.ParticipationHours.secondary_signs
#print axioms Pissarides.ParticipationHours.secondary_eq_7_14_firstOrder
#print axioms Pissarides.ParticipationHours.secondary_eq_7_14_mvt
#print axioms Pissarides.ParticipationHours.secondary_eq_7_14_affine
#print axioms Pissarides.ParticipationHours.eq_7_16_exact
#print axioms Pissarides.ParticipationHours.eq_7_16
#print axioms Pissarides.ParticipationHours.secondary_bracket
#print axioms Pissarides.ParticipationHours.secondary_addedWorker_dominates
#print axioms Pissarides.ParticipationHours.secondary_sign_exact
#print axioms Pissarides.ParticipationHours.hours_elast
#print axioms Pissarides.ParticipationHours.hours_phi_strictMono
#print axioms Pissarides.ParticipationHours.hours_ratio_strictMono
#print axioms Pissarides.ParticipationHours.hours_elast_strictMono
#print axioms Pissarides.ParticipationHours.hours_g_hasDerivAt
#print axioms Pissarides.ParticipationHours.hours_value
#print axioms Pissarides.ParticipationHours.eq_7_20
#print axioms Pissarides.ParticipationHours.hours_worker_optimum
#print axioms Pissarides.ParticipationHours.hours_worker_independent
#print axioms Pissarides.ParticipationHours.hours_example_linear
#print axioms Pissarides.ParticipationHours.eq_7_19_22
#print axioms Pissarides.ParticipationHours.hours_nash_foc
#print axioms Pissarides.ParticipationHours.eq_7_24_25
#print axioms Pissarides.ParticipationHours.eq_7_24_global
#print axioms Pissarides.ParticipationHours.eq_7_26
#print axioms Pissarides.ParticipationHours.eq_7_27
#print axioms Pissarides.ParticipationHours.eq_7_28
#print axioms Pissarides.ParticipationHours.eq_7_29
#print axioms Pissarides.ParticipationHours.nash_jobCreation
#print axioms Pissarides.ParticipationHours.eq_7_30
#print axioms Pissarides.ParticipationHours.eq_7_31
#print axioms Pissarides.ParticipationHours.nash_hours_exceed
#print axioms Pissarides.ParticipationHours.nash_hours_eq_iff
#print axioms Pissarides.ParticipationHours.eq_7_32
#print axioms Pissarides.ParticipationHours.nash_eq_7_32_unique
#print axioms Pissarides.ParticipationHours.nash_eq_7_32_statics
#print axioms Pissarides.ParticipationHours.nash_example_linear
