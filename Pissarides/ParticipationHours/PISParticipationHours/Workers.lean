/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISParticipationHours.Participation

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
