/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISOnTheJobSearch.OptionValue

/-!
# §4.3: equilibrium with on-the-job search

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.3, pp. 109–114, (4.36)–(4.47) and
(4.55). Throughout `f = θq(θ)`, `K = βcθ/(1 − β) − σ/p` (`eqm_K`), and `S` is the search
reservation productivity of (4.44) (`eqm_S`). The block that determines `(R, θ)` is the job
creation condition (4.47) (`eqm_JC`) and the job destruction condition (4.55) (`eqm_JD`), whose
option value is `option_Lam`; given `(R, θ)`, (4.44) gives `S`.

* `eq_4_36_converges`, `eq_4_37`, `eq_4_38`, `eq_4_39`: the dynamics and steady state of the
  stock `e` of employed job seekers, unemployment, and vacancies `v = θ(u + e)`.
* `eq_4_40`, `eq_4_41`, `eqm_values_increasing`, `eq_4_42`, `eq_4_43`, `eq_4_44`, `eq_4_45`,
  `eq_4_46`, `eq_4_47`, `eq_4_49`, `eq_4_55`: the derivation of the block from the value system.
* `eqm_S_sub_R`, `eqm_h44`, `eqm_S_lt_one`, `eqm_zero_cost_joint`: `S − R = (r + λ + f)K/f`, the
  identity linking (4.44) to the option value, `S < 1` at every `σ ≥ 0` (p. 108), and at zero
  search cost the joint criterion (4.35) holds at every `x ≤ 1` (p. 109).
* `eqm_solution_exists`: conversely, every solution of (4.47) and (4.55) with `K ≥ 0` gives a
  solution of the full value system (4.20)–(4.26), with the `max` inside the integrals, in which
  workers search exactly at `x ≤ S` (a verification theorem for the book's guess-and-verify).
* `eqm_JC_tilde`, `eqm_compare`, `eqm_unique`, `eqm_compare_strict`: in terms of `R − σ/p` the job
  creation condition does not involve `σ`, and the system depends on `z/p` and `σ/p` only. If
  `z/p` and `σ/p` are both weakly higher, equilibrium `θ` is weakly lower and `R − σ/p` weakly
  higher; hence `(R, θ)` is unique (p. 114). `eqm_exists_sigma_zero`,
  `eqm_existsUnique_sigma_zero`: at `σ = 0` an equilibrium exists (and is unique) under explicit
  boundary conditions.
* `eqm_Lam_le`, `eqm_JC_left`: the option value is lower than without on-the-job search, and at
  given `R` the job creation curve lies to the left of (4.14) (p. 113).

Departures: the value equations are taken as hypotheses (as in Chapter 2) and their solution is
exhibited (`eqm_solution_exists`) rather than obtained as a fixed point; uniqueness of `(R, θ)`
is proved by comparing equilibria, not read off a diagram. `θq(θ)` is assumed nondecreasing
(the book's `η < 1`). Existence is proved at `σ = 0` only: for `σ > 0` the book's standing
assumption `S > R` (`K ≥ 0`) restricts `θ` to `θ ≥ (1 − β)σ/(βpc)`, and the boundary behaviour of
the block there is not discussed in the book.
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- The normalised net gain from search `K = βcθ/(1 − β) − σ/p` (the bracket of (4.49)/`p`). -/
noncomputable def eqm_K (β c p σ θ : ℝ) : ℝ := β * c * θ / (1 - β) - σ / p

/-- Pissarides, (4.44), p. 111: the search reservation productivity
`S = R + (r + λ + θq(θ))(βc/((1 − β)q(θ)) − (σ/p)/(θq(θ)))`. -/
noncomputable def eqm_S (q : ℝ → ℝ) (r lam β c p σ R θ : ℝ) : ℝ :=
  R + (r + lam + θ * q θ) * (β / (1 - β) * c / q θ - σ / p / (θ * q θ))

/-- Pissarides, (4.47), p. 111: the job creation condition
`(1 − β)(1 − R)/(r + λ) = c/q(θ) + (βcθ − (1 − β)σ/p)/(r + λ)`. -/
def eqm_JC (q : ℝ → ℝ) (r lam β c p σ R θ : ℝ) : Prop :=
  (1 - β) * (1 - R) / (r + lam) = c / q θ + (β * c * θ - (1 - β) * (σ / p)) / (r + lam)

/-- Pissarides, (4.55), p. 113: the job destruction condition `R + λΛ(R, θ, σ) = (z + σ)/p`. -/
def eqm_JD (μ : Measure ℝ) (q : ℝ → ℝ) (r lam β c p z σ R θ : ℝ) : Prop :=
  R + lam * option_Lam μ r lam (θ * q θ) (eqm_K β c p σ θ) R = (z + σ) / p

/-- Pissarides, (4.36)–(4.37), pp. 109–110: with `u`, `R`, `S`, `θ` constant, every solution of
`ė = λ(1 − u)[G(S) − G(R)] − λe − θq(θ)e` converges to the steady state
`e = λ[G(S) − G(R)](1 − u)/(λ + θq(θ))`, monotonically in distance (for a positive inflow
`s = λ(1 − u)[G(S) − G(R)] < λ + θq(θ)`). -/
theorem eq_4_36_converges {lam f s : ℝ} {e : ℝ → ℝ} (hs : 0 < s) (hsf : s < lam + f)
    (he : ∀ t, 0 ≤ t → HasDerivAt e (s - lam * e t - f * e t) t) :
    Tendsto e atTop (𝓝 (s / (lam + f))) ∧
      AntitoneOn (fun t => |e t - s / (lam + f)|) (Set.Ici 0) := by
  have he' : ∀ t, 0 ≤ t → HasDerivAt e (s * (1 - e t) - (lam + f - s) * e t) t :=
    fun t ht => (he t ht).congr_deriv (by ring)
  have h := Pissarides.LaborMarket.eq_1_3_converges hs (by linarith) he'
  rw [show s + (lam + f - s) = lam + f by ring] at h
  exact h

/-- Pissarides, (4.37), p. 110: "In the steady state `e = λ[G(S) − G(R)](1 − u)/(λ + θq(θ))`". -/
theorem eq_4_37 {lam f u GR GS e : ℝ} (hlf : 0 < lam + f) :
    lam * (1 - u) * (GS - GR) - lam * e - f * e = 0 ↔
      e = lam * (GS - GR) / (lam + f) * (1 - u) := by
  rw [div_mul_eq_mul_div, eq_div_iff hlf.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, (4.38), p. 110: "The evolution of unemployment is given as before by
`u̇ = λG(R)(1 − u) − θq(θ)u`", so (with `R`, `θ` constant) unemployment converges to
`λG(R)/(λG(R) + θq(θ))` whatever the stock of employed job seekers (Chapter 2's (2.2)). -/
theorem eq_4_38 {lam GR f : ℝ} {u : ℝ → ℝ} (hlG : 0 < lam * GR) (hf : 0 < f)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * GR * (1 - u t) - f * u t) t) :
    Tendsto u atTop (𝓝 (lam * GR / (lam * GR + f))) :=
  (Pissarides.LaborMarket.eq_1_3_converges hlG hf hu).1

/-- Pissarides, (4.39), p. 110: with `θ = v/(u + e)` (vacancies per job seeker) and `u + e > 0`,
`v = θ(u + e)`. -/
theorem eq_4_39 {u e v : ℝ} (hue : 0 < u + e) : v = v / (u + e) * (u + e) := by
  field_simp

/-- Pissarides, (4.40), p. 110: substituting the wage (4.27) into (4.25),
`(r + λ)Jⁿˢ(x) = (1 − β)(px − z) − βpcθ + λ∫_R^1 max(Jⁿˢ, Jˢ)dG`. -/
theorem eq_4_40 {Jns wns : ℝ → ℝ} {r lam β p c z θ IJ x : ℝ}
    (h25 : r * Jns x = p * x - wns x + lam * IJ - lam * Jns x)
    (h27 : wns x = (1 - β) * z + β * p * (x + c * θ)) :
    (r + lam) * Jns x = (1 - β) * (p * x - z) - β * p * c * θ + lam * IJ := by
  rw [h27] at h25
  linear_combination h25

/-- Pissarides, (4.41), p. 110: substituting the wage (4.28) into (4.24),
`(r + λ + θq(θ))Jˢ(x) = (1 − β)(px − z − σ) + λ∫_R^1 max(Jⁿˢ, Jˢ)dG`. -/
theorem eq_4_41 {Js ws : ℝ → ℝ} {r lam σ β p z f IJ x : ℝ}
    (h24 : r * Js x = p * x - ws x + lam * IJ - (lam + f) * Js x)
    (h28 : ws x = (1 - β) * (z + σ) + β * p * x) :
    (r + lam + f) * Js x = (1 - β) * (p * x - z - σ) + lam * IJ := by
  rw [h28] at h24
  linear_combination h24

/-- Pissarides, p. 110: "It follows trivially from these expressions that both `Jⁿˢ(x)` and
`Jˢ(x)` are increasing in `x`, confirming the fact that the reservation properties hold for both
`S` and `R`": both are affine with slopes `(1 − β)p/(r + λ)` and `(1 − β)p/(r + λ + θq(θ))`. -/
theorem eqm_values_increasing {Js Jns : ℝ → ℝ} {r lam σ β p c z θ f IJ : ℝ} (hp : 0 < p)
    (hβ1 : β < 1) (hrl : 0 < r + lam) (hf : 0 ≤ f)
    (h40 : ∀ x, (r + lam) * Jns x = (1 - β) * (p * x - z) - β * p * c * θ + lam * IJ)
    (h41 : ∀ x, (r + lam + f) * Js x = (1 - β) * (p * x - z - σ) + lam * IJ) :
    StrictMono Jns ∧ StrictMono Js := by
  have hk : 0 < (1 - β) * p := mul_pos (by linarith) hp
  constructor
  · intro x y hxy
    have e : (r + lam) * (Jns y - Jns x) = (1 - β) * p * (y - x) := by
      linear_combination h40 y - h40 x
    have : 0 < (r + lam) * (Jns y - Jns x) := by rw [e]; exact mul_pos hk (by linarith)
    have := pos_of_mul_pos_right this hrl.le
    linarith
  · intro x y hxy
    have e : (r + lam + f) * (Js y - Js x) = (1 - β) * p * (y - x) := by
      linear_combination h41 y - h41 x
    have : 0 < (r + lam + f) * (Js y - Js x) := by rw [e]; exact mul_pos hk (by linarith)
    have := pos_of_mul_pos_right this (by linarith)
    linarith

/-- Pissarides, (4.42), p. 111: "The expected profit from the job with the reservation
productivity `S` has the property that `Jⁿˢ(S) = Jˢ(S) ≡ J(S)`. Hence (4.40) and (4.41) imply ...
`J(S) = βpc/q(θ) − (1 − β)σ/(θq(θ))`" (for `θ, q(θ) ≠ 0`). -/
theorem eq_4_42 {r lam σ β p c z θ qθ IJ S JS : ℝ} (hθ : θ ≠ 0) (hq : qθ ≠ 0)
    (h40 : (r + lam) * JS = (1 - β) * (p * S - z) - β * p * c * θ + lam * IJ)
    (h41 : (r + lam + θ * qθ) * JS = (1 - β) * (p * S - z - σ) + lam * IJ) :
    JS = β * (p * c / qθ) - (1 - β) * (σ / (θ * qθ)) := by
  have e : θ * qθ * JS = β * p * c * θ - (1 - β) * σ := by linear_combination h41 - h40
  field_simp
  linear_combination e

/-- Pissarides, (4.43), p. 111: "as before, `Jˢ(R) = 0`, so (4.41) implies that for all `x` in the
range `[R, S]`, `Jˢ(x) = (1 − β)p(x − R)/(r + λ + θq(θ))`". -/
theorem eq_4_43 {Js : ℝ → ℝ} {r lam σ β p z f IJ R : ℝ} (hrf : 0 < r + lam + f)
    (h41 : ∀ x, (r + lam + f) * Js x = (1 - β) * (p * x - z - σ) + lam * IJ) (hR : Js R = 0)
    (x : ℝ) : Js x = (1 - β) * p * (x - R) / (r + lam + f) := by
  rw [eq_div_iff hrf.ne']
  have := h41 R
  rw [hR] at this
  linear_combination h41 x - this

/-- Pissarides, (4.44), p. 111: "Combining (4.42) and (4.43) for `x = S`, we get ... the search
reservation threshold `S`: `(S − R)/(r + λ + θq(θ)) = (β/(1 − β))c/q(θ) − (σ/p)/(θq(θ))`". -/
theorem eq_4_44 {r lam σ β p c θ qθ R S JS : ℝ} (hp : p ≠ 0) (hβ1 : β < 1)
    (hrf : r + lam + θ * qθ ≠ 0) (hθ : θ ≠ 0) (hq : qθ ≠ 0)
    (h42 : JS = β * (p * c / qθ) - (1 - β) * (σ / (θ * qθ)))
    (h43 : JS = (1 - β) * p * (S - R) / (r + lam + θ * qθ)) :
    (S - R) / (r + lam + θ * qθ) = β / (1 - β) * (c / qθ) - σ / p / (θ * qθ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : (S - R) / (r + lam + θ * qθ) =
      ((1 - β) * p * (S - R) / (r + lam + θ * qθ)) / ((1 - β) * p) := by
    field_simp
  rw [e, ← h43, h42]
  field_simp

/-- Pissarides, (4.45), p. 111: "From (4.40) we get that
`(r + λ)[Jⁿˢ(1) − J(S)] = (1 − β)p(1 − S)`". -/
theorem eq_4_45 {Jns : ℝ → ℝ} {r lam β p c z θ IJ S : ℝ}
    (h40 : ∀ x, (r + lam) * Jns x = (1 - β) * (p * x - z) - β * p * c * θ + lam * IJ) :
    (r + lam) * (Jns 1 - Jns S) = (1 - β) * p * (1 - S) := by
  linear_combination h40 1 - h40 S

/-- Pissarides, (4.46), p. 111: "Making use of (4.42) and the free entry condition
`Jⁿˢ(1) = pc/q(θ)`, we derive `(1 − S)/(r + λ) = c/q(θ) + (σ/p)/(θq(θ))`". -/
theorem eq_4_46 {r lam σ β p c θ qθ S J1 JS : ℝ} (hp : p ≠ 0) (hβ1 : β < 1) (hrl : r + lam ≠ 0)
    (hθ : θ ≠ 0) (hq : qθ ≠ 0) (h45 : (r + lam) * (J1 - JS) = (1 - β) * p * (1 - S))
    (h42 : JS = β * (p * c / qθ) - (1 - β) * (σ / (θ * qθ))) (h6 : J1 = p * c / qθ) :
    (1 - S) / (r + lam) = c / qθ + σ / p / (θ * qθ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : (1 - S) / (r + lam) = (J1 - JS) / ((1 - β) * p) := by
    rw [div_eq_div_iff hrl (mul_ne_zero h1 hp)]
    linear_combination (-1 : ℝ) * h45
  rw [e, h42, h6]
  field_simp
  ring

/-- Pissarides, (4.47), p. 111: "It can be turned into a more familiar form by making use of the
search condition (4.44)": (4.44) and (4.46) give
`(1 − β)(1 − R)/(r + λ) = c/q(θ) + (βcθ − (1 − β)σ/p)/(r + λ)`. -/
theorem eq_4_47 {q : ℝ → ℝ} {r lam σ β p c θ R S : ℝ} (hβ1 : β < 1) (hrl : 0 < r + lam)
    (hθ : 0 < θ) (hq : 0 < q θ)
    (h44 : (S - R) / (r + lam + θ * q θ) = β / (1 - β) * (c / q θ) - σ / p / (θ * q θ))
    (h46 : (1 - S) / (r + lam) = c / q θ + σ / p / (θ * q θ)) : eqm_JC q r lam β c p σ R θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hrf : 0 < r + lam + θ * q θ := by have := mul_pos hθ hq; linarith
  unfold eqm_JC
  rw [div_eq_iff hrf.ne'] at h44
  rw [div_eq_iff hrl.ne'] at h46
  have e : 1 - R = (1 - S) + (S - R) := by ring
  rw [e, h44, h46]
  field_simp
  ring

/-- Pissarides, (4.49), p. 112: "a similar expression for `Jⁿˢ(x)` derived from (4.40),
`Jⁿˢ(x) = (1 − β)p(x − R)/(r + λ) − ((1 − β)/(r + λ))(βpcθ/(1 − β) − σ)`", using (4.41) at `R`
(`Jˢ(R) = 0`). -/
theorem eq_4_49 {Js Jns : ℝ → ℝ} {r lam σ β p c z θ f IJ R : ℝ} (hβ1 : β < 1)
    (hrl : 0 < r + lam)
    (h40 : ∀ x, (r + lam) * Jns x = (1 - β) * (p * x - z) - β * p * c * θ + lam * IJ)
    (h41 : (r + lam + f) * Js R = (1 - β) * (p * R - z - σ) + lam * IJ) (hR : Js R = 0) (x : ℝ) :
    Jns x = (1 - β) / (r + lam) * p * (x - R) -
      (1 - β) / (r + lam) * (β / (1 - β) * p * c * θ - σ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [hR, mul_zero] at h41
  have := h40 x
  have e : (r + lam) * Jns x = (1 - β) * p * (x - R) - (β * p * c * θ - (1 - β) * σ) := by
    linear_combination this - h41
  rw [show Jns x = (r + lam) * Jns x / (r + lam) by field_simp, e]
  field_simp

/-- Pissarides, (4.55), p. 113: "Making use now of (4.41) and (4.51), we re-write the job
destruction condition `Jˢ(R) = 0` as `R + λΛ(R, θ, σ) = (z + σ)/p`": if (4.41) holds at `R` with
`Jˢ(R) = 0` and the option-value integral is `(1 − β)pΛ` (`eq_4_48`). -/
theorem eq_4_55 {r lam σ β p z f IJ R Lam : ℝ} (hp : p ≠ 0) (hβ1 : β < 1)
    (h41 : (r + lam + f) * 0 = (1 - β) * (p * R - z - σ) + lam * IJ)
    (h48 : IJ = (1 - β) * p * Lam) : R + lam * Lam = (z + σ) / p := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [h48] at h41
  rw [eq_div_iff hp]
  apply mul_left_cancel₀ h1
  linear_combination -h41

/-- Pissarides, (4.44), p. 111: `S − R = (r + λ + θq(θ))K/(θq(θ))` with
`K = βcθ/(1 − β) − σ/p`; so `S ≥ R` iff `K ≥ 0` ("we assume that the cost `σ` is sufficiently
small to imply ... `S > R`", p. 105). -/
theorem eqm_S_sub_R {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hθ : 0 < θ) (hq : 0 < q θ) :
    eqm_S q r lam β c p σ R θ - R = (r + lam + θ * q θ) * eqm_K β c p σ θ / (θ * q θ) := by
  unfold eqm_S eqm_K
  field_simp
  ring

/-- The search condition (4.44) in the form used by the option value: with `a = 1/(r + λ + f)`,
`b = 1/(r + λ)`, `(b − a)(S − R) = bK`. -/
theorem eqm_h44 {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hrl : 0 < r + lam) (hθ : 0 < θ)
    (hq : 0 < q θ) :
    (1 / (r + lam) - 1 / (r + lam + θ * q θ)) * (eqm_S q r lam β c p σ R θ - R) =
      1 / (r + lam) * (R + eqm_K β c p σ θ - R) := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  rw [eqm_S_sub_R hθ hq]
  have : 0 < r + lam + θ * q θ := by linarith
  field_simp
  ring

/-- Pissarides, (4.51), p. 112: in equilibrium (`K ≥ 0`, so `S ≥ R`),
`Λ = Φ(R)/(r + λ + θq(θ)) + (1/(r + λ) − 1/(r + λ + θq(θ)))Φ(S)`. -/
theorem eqm_Lam_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hrl : 0 < r + lam) (hθ : 0 < θ) (hq : 0 < q θ)
    (hK : 0 ≤ eqm_K β c p σ θ) :
    option_Lam μ r lam (θ * q θ) (eqm_K β c p σ θ) R =
      1 / (r + lam + θ * q θ) * jd_Phi μ R +
        (1 / (r + lam) - 1 / (r + lam + θ * q θ)) * jd_Phi μ (eqm_S q r lam β c p σ R θ) := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have hrf : 0 < r + lam + θ * q θ := by linarith
  have hab : 1 / (r + lam + θ * q θ) ≤ 1 / (r + lam) :=
    one_div_le_one_div_of_le hrl (by linarith)
  have hRS : R ≤ eqm_S q r lam β c p σ R θ := by
    have := eqm_S_sub_R (r := r) (lam := lam) (β := β) (c := c) (p := p) (σ := σ) (R := R) hθ hq
    have : 0 ≤ (r + lam + θ * q θ) * eqm_K β c p σ θ / (θ * q θ) := by positivity
    linarith
  exact eq_4_51 hint (by positivity) hab hRS (eqm_h44 hrl hθ hq)

/-- Pissarides, p. 113: "The option value now is lower, however, by an amount that depends on
the returns from on-the-job search": in equilibrium (`K ≥ 0`) the normalised option value is at
most the option value `Φ(R)/(r + λ)` of a job without on-the-job search (Chapter 2's (2.15)). -/
theorem eqm_Lam_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hrl : 0 < r + lam) (hθ : 0 < θ) (hq : 0 < q θ)
    (hK : 0 ≤ eqm_K β c p σ θ) :
    option_Lam μ r lam (θ * q θ) (eqm_K β c p σ θ) R ≤ 1 / (r + lam) * jd_Phi μ R := by
  rw [eqm_Lam_eq hint hrl hθ hq hK]
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have hab : 1 / (r + lam + θ * q θ) ≤ 1 / (r + lam) :=
    one_div_le_one_div_of_le hrl (by linarith)
  have hRS : R ≤ eqm_S q r lam β c p σ R θ := by
    have := eqm_S_sub_R (r := r) (lam := lam) (β := β) (c := c) (p := p) (σ := σ) (R := R) hθ hq
    have : 0 ≤ (r + lam + θ * q θ) * eqm_K β c p σ θ / (θ * q θ) := by
      have : 0 < r + lam + θ * q θ := by linarith
      positivity
    linarith
  have hΦ := jd_Phi_antitone hint hRS
  have := mul_le_mul_of_nonneg_left hΦ (by linarith : 0 ≤ 1 / (r + lam) - 1 / (r + lam + θ * q θ))
  linarith

/-- Pissarides, p. 113: "For given `R`, however, the curve now lies to the left of the one without
on-the-job search, namely at given `R`, market tightness is everywhere less": if `(R, θ₀)` solves
the job creation condition without search ((2.14)/(4.14)) and `(R, θ)` solves (4.47) with `K ≥ 0`,
then `θ ≤ θ₀` (for `q` positive and strictly decreasing, `c > 0`, `β < 1`, `r + λ > 0`). -/
theorem eqm_JC_left {q : ℝ → ℝ} {r lam β c p σ R θ θ₀ : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ : 0 < θ)
    (hθ₀ : 0 < θ₀) (hK : 0 ≤ eqm_K β c p σ θ)
    (h14 : Pissarides.JobDestruction.equilibrium_JC q r lam β c R θ₀)
    (h47 : eqm_JC q r lam β c p σ R θ) : θ ≤ θ₀ := by
  unfold Pissarides.JobDestruction.equilibrium_JC at h14
  unfold eqm_JC at h47
  have h1 : 0 < 1 - β := by linarith
  have hKe : β * c * θ - (1 - β) * (σ / p) = (1 - β) * eqm_K β c p σ θ := by
    unfold eqm_K; field_simp
  rw [hKe] at h47
  have hle : c / q θ ≤ c / q θ₀ := by
    have : 0 ≤ (1 - β) * eqm_K β c p σ θ / (r + lam) := by positivity
    linarith
  by_contra hcon
  have hlt : θ₀ < θ := not_le.mp hcon
  have hqq : q θ < q θ₀ := hanti hθ₀ hθ hlt
  have : c / q θ₀ < c / q θ := div_lt_div_of_pos_left hc (hq θ hθ) hqq
  linarith

/-- Pissarides, p. 108: "That is, `S < 1` at all `σ ≥ 0`": by (4.46),
`1 − S = (r + λ)(c/q(θ) + (σ/p)/(θq(θ))) > 0` for `c > 0`, `σ/p ≥ 0`. -/
theorem eqm_S_lt_one {r lam σ p c θ qθ S : ℝ} (hrl : 0 < r + lam) (hc : 0 < c) (hθ : 0 < θ)
    (hq : 0 < qθ) (hσ : 0 ≤ σ / p) (h46 : (1 - S) / (r + lam) = c / qθ + σ / p / (θ * qθ)) :
    S < 1 := by
  have : 0 < c / qθ + σ / p / (θ * qθ) := by
    have := div_pos hc hq
    have : 0 ≤ σ / p / (θ * qθ) := div_nonneg hσ (mul_pos hθ hq).le
    linarith
  rw [← h46] at this
  have := (div_pos_iff_of_pos_right hrl).mp this
  linarith

/-- Pissarides, p. 109: "if the cost of search is zero, all workers in jobs below maximum
productivity should search. But if `β < 1` ... there are some workers with productivity strictly
below maximum that do not search": with `Jˢ(x) = κa(x − R)` and `Jⁿˢ(x) = κb(x − R − K)`, `κ > 0`,
`0 < a < b` and `(b − a)(S − R) = bK`, if `S < 1` then `Jˢ(x) < Jⁿˢ(1)` for every `x ≤ 1` (at
`σ = 0` the joint criterion (4.35) holds everywhere), while privately nobody searches at
`x ∈ (S, 1]` (`Jˢ(x) > Jⁿˢ(x)` fails there). -/
theorem eqm_zero_cost_joint {κ a b R S K : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hab : a < b)
    (h44 : (b - a) * (S - R) = b * K) (hS1 : S < 1) :
    (∀ x, x ≤ 1 → κ * (a * (x - R)) < κ * (b * (1 - (R + K)))) ∧
      ∀ x, S < x → κ * (a * (x - R)) < κ * (b * (x - (R + K))) := by
  have key : ∀ x, b * (x - (R + K)) - a * (x - R) = (b - a) * (x - S) := fun x => by
    linear_combination h44
  constructor
  · intro x hx
    apply mul_lt_mul_of_pos_left _ hκ
    have h1 := key 1
    have : 0 < (b - a) * (1 - S) := mul_pos (by linarith) (by linarith)
    have : a * (x - R) ≤ a * (1 - R) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    linarith
  · intro x hx
    apply mul_lt_mul_of_pos_left _ hκ
    have h1 := key x
    have : 0 < (b - a) * (x - S) := mul_pos (by linarith) (by linarith)
    linarith

/-- Pissarides, (4.47), p. 113, in terms of `R̃ = R − σ/p`: the job creation condition is
`(1 − β)(1 − R̃) = (r + λ)c/q(θ) + βcθ`, which does not involve `σ` (for `r + λ > 0`). -/
theorem eqm_JC_tilde {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hrl : 0 < r + lam) :
    eqm_JC q r lam β c p σ R θ ↔
      (1 - β) * (1 - (R - σ / p)) = (r + lam) * (c / q θ) + β * c * θ := by
  unfold eqm_JC
  have e : c / q θ + (β * c * θ - (1 - β) * (σ / p)) / (r + lam) =
      ((r + lam) * (c / q θ) + (β * c * θ - (1 - β) * (σ / p))) / (r + lam) := by
    field_simp
  rw [e, div_left_inj' hrl.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 113 ("The job creation condition (4.47) gives a negatively sloped curve in
`R, θ` space"): along (4.47) written in `R̃ = R − σ/p`, `θ₁ ≤ θ₂` implies `R̃₂ ≤ R̃₁`, strictly if
`θ₁ < θ₂` (for `q` positive and strictly decreasing, `0 ≤ β < 1`, `c > 0`, `r + λ > 0`). -/
theorem eqm_JC_mono {q : ℝ → ℝ} {r lam β c t₁ t₂ R₁' R₂' : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (hβ0 : 0 ≤ β) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hle : t₁ ≤ t₂)
    (e₁ : (1 - β) * (1 - R₁') = (r + lam) * (c / q t₁) + β * c * t₁)
    (e₂ : (1 - β) * (1 - R₂') = (r + lam) * (c / q t₂) + β * c * t₂) :
    R₂' ≤ R₁' ∧ (t₁ < t₂ → R₂' < R₁') := by
  have h1β : 0 < 1 - β := by linarith
  have hqt₁ := hq t₁ ht₁
  have hqt₂ := hq t₂ ht₂
  have hqq : q t₂ ≤ q t₁ := by
    rcases hle.lt_or_eq with h | h
    · exact (hanti ht₁ ht₂ h).le
    · rw [h]
  have hcq : c / q t₁ ≤ c / q t₂ := div_le_div_of_nonneg_left hc.le hqt₂ hqq
  have hb : β * c * t₁ ≤ β * c * t₂ := mul_le_mul_of_nonneg_left hle (mul_nonneg hβ0 hc.le)
  have hcq' := mul_le_mul_of_nonneg_left hcq hrl.le
  refine ⟨by nlinarith, fun hlt => ?_⟩
  have hcq2 : c / q t₁ < c / q t₂ := div_lt_div_of_pos_left hc hqt₂ (hanti ht₁ ht₂ hlt)
  have := mul_lt_mul_of_pos_left hcq2 hrl
  nlinarith

/-- Pissarides, pp. 113–120 (the comparison behind uniqueness and the comparative statics):
`(R₁, θ₁)` and `(R₂, θ₂)` solve (4.47) and (4.55) at `(p₁, z₁, σ₁)` and `(p₂, z₂, σ₂)` (all else
equal). If `z₁/p₁ ≤ z₂/p₂` and `σ₁/p₁ ≤ σ₂/p₂`, then `θ₂ ≤ θ₁` and `R₁ − σ₁/p₁ ≤ R₂ − σ₂/p₂`.
Hypotheses: `r > 0`, `λ ≥ 0`, `0 ≤ β < 1`, `c > 0`, `q` positive and strictly decreasing and
`θq(θ)` nondecreasing on `θ > 0`. -/
theorem eqm_compare {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p₁ p₂ z₁ z₂ σ₁ σ₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hz : z₁ / p₁ ≤ z₂ / p₂) (hs : σ₁ / p₁ ≤ σ₂ / p₂)
    (hC₁ : eqm_JC q r lam β c p₁ σ₁ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p₁ z₁ σ₁ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p₂ σ₂ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p₂ z₂ σ₂ R₂ θ₂) :
    θ₂ ≤ θ₁ ∧ R₁ - σ₁ / p₁ ≤ R₂ - σ₂ / p₂ := by
  have hrl : 0 < r + lam := by linarith
  have h1β : 0 < 1 - β := by linarith
  rw [eqm_JC_tilde hrl] at hC₁ hC₂
  unfold eqm_JD at hD₁ hD₂
  rw [add_div] at hD₁ hD₂
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have hJC : ∀ {t₁ t₂ R₁' R₂' : ℝ}, 0 < t₁ → 0 < t₂ → t₁ ≤ t₂ →
      (1 - β) * (1 - R₁') = (r + lam) * (c / q t₁) + β * c * t₁ →
      (1 - β) * (1 - R₂') = (r + lam) * (c / q t₂) + β * c * t₂ →
      R₂' ≤ R₁' ∧ (t₁ < t₂ → R₂' < R₁') := fun ht₁ ht₂ hle e₁ e₂ =>
    eqm_JC_mono hrl hβ1 hβ0 hc hq hanti ht₁ ht₂ hle e₁ e₂
  have hθ : θ₂ ≤ θ₁ := by
    by_contra hcon
    have hlt : θ₁ < θ₂ := not_le.mp hcon
    obtain ⟨-, hR⟩ := hJC hθ₁ hθ₂ hlt.le hC₁ hC₂
    have hR := hR hlt
    set d := (R₁ - σ₁ / p₁) - (R₂ - σ₂ / p₂) with hd
    have hd0 : 0 < d := by linarith
    have hff : θ₁ * q θ₁ ≤ θ₂ * q θ₂ := hf hθ₁ hθ₂ hlt.le
    have hf₁ : 0 < θ₁ * q θ₁ := mul_pos hθ₁ hq₁
    have ha : 1 / (r + lam + θ₂ * q θ₂) ≤ 1 / (r + lam + θ₁ * q θ₁) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hab : 1 / (r + lam + θ₁ * q θ₁) ≤ 1 / (r + lam) :=
      one_div_le_one_div_of_le hrl (by linarith)
    have hT : (R₁ + eqm_K β c p₁ σ₁ θ₁) - d ≤ R₂ + eqm_K β c p₂ σ₂ θ₂ := by
      unfold eqm_K
      have : β * c * θ₁ / (1 - β) ≤ β * c * θ₂ / (1 - β) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hβ0 hc.le))
          h1β.le
      linarith
    have hshift := option_H_le_shift hint (by positivity) ha hab hd0.le
      (by linarith : R₁ - d ≤ R₂) hT
    unfold option_Lam at hD₁ hD₂
    have hlb : lam * (1 / (r + lam)) < 1 := by rw [mul_one_div, div_lt_one hrl]; linarith
    have := mul_le_mul_of_nonneg_left hshift hlam
    have : lam * (1 / (r + lam) * d) < d := by
      rw [← mul_assoc]; exact mul_lt_of_lt_one_left hd0 hlb
    nlinarith
  exact ⟨hθ, (hJC hθ₂ hθ₁ hθ hC₂ hC₁).1⟩

/-- Pissarides, p. 114: "the `R, θ` pair is uniquely determined in a diagram similar to figure
2.1": two solutions of (4.47) and (4.55) with `θ > 0` coincide (hypotheses of `eqm_compare`). -/
theorem eqm_unique {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z σ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : eqm_JC q r lam β c p σ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p z σ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p σ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p z σ R₂ θ₂) :
    R₁ = R₂ ∧ θ₁ = θ₂ := by
  obtain ⟨a1, a2⟩ := eqm_compare hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₁ hθ₂ le_rfl le_rfl
    hC₁ hD₁ hC₂ hD₂
  obtain ⟨b1, b2⟩ := eqm_compare hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₂ hθ₁ le_rfl le_rfl
    hC₂ hD₂ hC₁ hD₁
  exact ⟨by linarith, le_antisymm b1 a1⟩

/-- Pissarides, pp. 119–120: with `σ/p` unchanged, a strictly higher `z/p` strictly lowers
equilibrium tightness and strictly raises `R` (hypotheses of `eqm_compare`). -/
theorem eqm_compare_strict {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p₁ p₂ z₁ z₂ σ₁ σ₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hz : z₁ / p₁ < z₂ / p₂) (hs : σ₁ / p₁ = σ₂ / p₂)
    (hC₁ : eqm_JC q r lam β c p₁ σ₁ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p₁ z₁ σ₁ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p₂ σ₂ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p₂ z₂ σ₂ R₂ θ₂) :
    θ₂ < θ₁ ∧ R₁ < R₂ := by
  obtain ⟨hθ, hR⟩ := eqm_compare hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₁ hθ₂ hz.le hs.le
    hC₁ hD₁ hC₂ hD₂
  have hrl : 0 < r + lam := by linarith
  have hθlt : θ₂ < θ₁ := by
    rcases hθ.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [eqm_JC_tilde hrl] at hC₁ hC₂
      rw [h] at hC₂
      have hReq : R₂ - σ₂ / p₂ = R₁ - σ₁ / p₁ := by
        have : (1 - β) * (1 - (R₂ - σ₂ / p₂)) = (1 - β) * (1 - (R₁ - σ₁ / p₁)) := by
          rw [hC₂, hC₁]
        have h1β : (1 - β) ≠ 0 := by linarith
        have := mul_left_cancel₀ h1β this
        linarith
      have hR12 : R₂ = R₁ := by linarith
      have hK : eqm_K β c p₂ σ₂ θ₂ = eqm_K β c p₁ σ₁ θ₁ := by unfold eqm_K; rw [h, hs]
      unfold eqm_JD at hD₁ hD₂
      rw [add_div] at hD₁ hD₂
      rw [hK, hR12, h] at hD₂
      linarith
  refine ⟨hθlt, ?_⟩
  rw [eqm_JC_tilde hrl] at hC₁ hC₂
  have := (eqm_JC_mono hrl hβ1 hβ0 hc hq hanti hθ₂ hθ₁ hθlt.le hC₂ hC₁).2 hθlt
  linarith

/-- Pissarides, pp. 110–114 (the book's guess-and-verify, as a verification theorem): if
`(R, θ)` solves (4.47) and (4.55) with `K = βcθ/(1 − β) − σ/p ≥ 0` (so `S ≥ R`), `r > 0`, `λ ≥ 0`,
`0 < β < 1`, `p > 0`, `θ, q(θ) > 0`, then the job values `Jˢ(x) = (1 − β)p(x − R)/(r + λ + θq(θ))`
and (4.49), the wages (4.27)–(4.28), `rU = z + βpcθ/(1 − β)` and the sharing rules (4.23) solve the
value system (4.20), (4.21), (4.24), (4.25) — with `max(Wⁿˢ, Wˢ)` and `max(Jˢ, Jⁿˢ)` inside the
integrals — together with free entry (4.6), (4.9) at `d = 0`, and `Jˢ(R) = 0`; and workers search
exactly at `x ≤ S`, with `S` from (4.44). -/
theorem eqm_solution_exists {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z σ R θ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hθ : 0 < θ) (hq : 0 < q θ)
    (hK : 0 ≤ eqm_K β c p σ θ) (hC : eqm_JC q r lam β c p σ R θ)
    (hD : eqm_JD μ q r lam β c p z σ R θ) :
    ∃ Js Jns Ws Wns ws wns : ℝ → ℝ, ∃ U : ℝ,
      IntegrableOn (fun s => max (Js s) (Jns s)) (Set.Ioi R) μ ∧
      (∀ x, r * Ws x = ws x - σ + lam * ∫ s in Set.Ioi R, max (Wns s) (Ws s) ∂μ +
        lam * jd_G μ R * U - lam * Ws x + θ * q θ * (Wns 1 - Ws x)) ∧
      (∀ x, r * Wns x = wns x + lam * ∫ s in Set.Ioi R, max (Wns s) (Ws s) ∂μ +
        lam * jd_G μ R * U - lam * Wns x) ∧
      (∀ x, Ws x - U = β / (1 - β) * Js x) ∧ (∀ x, Wns x - U = β / (1 - β) * Jns x) ∧
      (∀ x, r * Js x = p * x - ws x + lam * ∫ s in Set.Ioi R, max (Js s) (Jns s) ∂μ -
        (lam + θ * q θ) * Js x) ∧
      (∀ x, r * Jns x = p * x - wns x + lam * ∫ s in Set.Ioi R, max (Js s) (Jns s) ∂μ -
        lam * Jns x) ∧
      Jns 1 = p * c / q θ ∧ r * U = z + θ * q θ * (Wns 1 - U) ∧ Js R = 0 ∧
      (∀ x, wns x = (1 - β) * z + β * p * (x + c * θ)) ∧
      (∀ x, ws x = (1 - β) * (z + σ) + β * p * x) ∧
      ∀ x, Wns x ≤ Ws x ↔ x ≤ eqm_S q r lam β c p σ R θ := by
  have hrl : 0 < r + lam := by linarith
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have hrf : 0 < r + lam + θ * q θ := by linarith
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / (r + lam + θ * q θ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 / (r + lam) := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = eqm_K β c p σ θ := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = eqm_S q r lam β c p σ R θ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = option_Lam μ r lam (θ * q θ) K R := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = (z + β / (1 - β) * p * c * θ) / r := ⟨_, rfl⟩
  have ha1 : (r + lam + θ * q θ) * a = 1 := by rw [ha]; field_simp
  have hb1 : (r + lam) * b = 1 := by rw [hb]; field_simp
  have ha0 : 0 < a := by rw [ha]; positivity
  have hab : a < b := by rw [ha, hb]; exact one_div_lt_one_div_of_lt hrl (by linarith)
  have hK0 : 0 ≤ K := hKd ▸ hK
  have hKdef : (1 - β) * K = β * c * θ - (1 - β) * (σ / p) := by
    rw [hKd]; unfold eqm_K; field_simp
  have hps : p * (σ / p) = σ := by field_simp
  have h44 : (b - a) * (S - R) = b * (R + K - R) := by
    rw [ha, hb, hSd, hKd]; exact eqm_h44 hrl hθ hq
  have hRS : R ≤ S := by
    have := eqm_S_sub_R (r := r) (lam := lam) (β := β) (c := c) (p := p) (σ := σ) (R := R) hθ hq
    rw [← hSd, ← hKd] at this
    have : 0 ≤ (r + lam + θ * q θ) * K / (θ * q θ) := by positivity
    linarith
  -- the option-value integral
  have hint48 := (eq_4_48 hint (κ := (1 - β) * p) (by positivity) ha0.le hab.le hRS
    (by linarith) h44).1
  have hIJ : ∫ s in Set.Ioi R, max ((1 - β) * p * (a * (s - R)))
      ((1 - β) * p * (b * (s - (R + K)))) ∂μ = (1 - β) * p * L := by
    rw [hL]
    simp only [max_comm ((1 - β) * p * (a * _))]
    rw [hint48]
    unfold option_Lam
    rw [← ha, ← hb]
  have hJD : (1 - β) * p * R + lam * ((1 - β) * p * L) = (1 - β) * (z + σ) := by
    unfold eqm_JD at hD
    rw [← hKd, ← hL] at hD
    have e : (1 - β) * p * (R + lam * L) = (1 - β) * p * ((z + σ) / p) := by rw [hD]
    rw [show (1 - β) * p * ((z + σ) / p) = (1 - β) * (z + σ) by field_simp] at e
    linear_combination e
  have hJC : (1 - β) * p * (b * (1 - (R + K))) = p * c / q θ := by
    unfold eqm_JC at hC
    rw [hb]
    have e : (1 - β) * (1 - (R + K)) = (1 - β) * (1 - R) - (β * c * θ - (1 - β) * (σ / p)) := by
      rw [← hKdef]; ring
    have e2 : (1 - β) * (1 - (R + K)) / (r + lam) = c / q θ := by rw [e, sub_div, hC]; ring
    calc (1 - β) * p * (1 / (r + lam) * (1 - (R + K))) =
        p * ((1 - β) * (1 - (R + K)) / (r + lam)) := by ring
      _ = p * c / q θ := by rw [e2]; ring
  have hIntJ : IntegrableOn (fun s => max ((1 - β) * p * (a * (s - R)))
      ((1 - β) * p * (b * (s - (R + K))))) (Set.Ioi R) μ := by
    refine Integrable.integrableOn ?_
    exact (((hint.sub (integrable_const R)).const_mul a).const_mul _).sup
      (((hint.sub (integrable_const (R + K))).const_mul b).const_mul _)
  have hG := Pissarides.JobDestruction.distribution_G_add μ R
  have hrU : r * U = z + β / (1 - β) * p * c * θ := by rw [hU]; field_simp
  have hkβ : β / (1 - β) * (1 - β) = β := by field_simp
  have hfq : θ * q θ * (p * c / q θ) = p * c * θ := by field_simp
  -- the worker's integral
  have hIW : ∫ s in Set.Ioi R, max (U + β / (1 - β) * ((1 - β) * p * (b * (s - (R + K)))))
      (U + β / (1 - β) * ((1 - β) * p * (a * (s - R)))) ∂μ =
      U * μ.real (Set.Ioi R) + β / (1 - β) * ((1 - β) * p * L) := by
    have h := search_int_W (μ := μ) (Js := fun s => (1 - β) * p * (a * (s - R)))
      (Jns := fun s => (1 - β) * p * (b * (s - (R + K))))
      (Ws := fun s => U + β / (1 - β) * ((1 - β) * p * (a * (s - R))))
      (Wns := fun s => U + β / (1 - β) * ((1 - β) * p * (b * (s - (R + K)))))
      (U := U) hβ0.le hβ1 hIntJ (fun s => by ring) (fun s => by ring)
    rw [hIJ] at h
    have h1 : (1 - β) ≠ 0 := h1β.ne'
    field_simp at h ⊢
    linear_combination h
  refine ⟨fun x => (1 - β) * p * (a * (x - R)), fun x => (1 - β) * p * (b * (x - (R + K))),
    fun x => U + β / (1 - β) * ((1 - β) * p * (a * (x - R))),
    fun x => U + β / (1 - β) * ((1 - β) * p * (b * (x - (R + K)))),
    fun x => (1 - β) * (z + σ) + β * p * x, fun x => (1 - β) * z + β * p * (x + c * θ), U,
    hIntJ, fun x => ?_, fun x => ?_, fun x => by ring, fun x => by ring, fun x => ?_,
    fun x => ?_, hJC, ?_, by simp, fun x => rfl, fun x => rfl, fun x => ?_⟩
  · -- (4.20)
    rw [hIW]
    linear_combination (β / (1 - β) * (1 - β) * p * (x - R)) * ha1 + hrU -
      lam * U * hG - (β / (1 - β)) * hJD - (β / (1 - β) * θ * q θ) * hJC -
      (β / (1 - β)) * hfq + (p * x - z - σ) * hkβ
  · -- (4.21)
    rw [hIW]
    linear_combination (β / (1 - β) * (1 - β) * p * (x - (R + K))) * hb1 + hrU -
      lam * U * hG - (β / (1 - β)) * hJD - (β / (1 - β) * p) * hKdef +
      (β / (1 - β) * (1 - β)) * hps + (p * x - z + p * c * θ) * hkβ
  · -- (4.24)
    rw [hIJ]
    linear_combination ((1 - β) * p * (x - R)) * ha1 - hJD
  · -- (4.25)
    rw [hIJ]
    linear_combination ((1 - β) * p * (x - (R + K))) * hb1 - hJD - p * hKdef + (1 - β) * hps
  · -- (4.9) with `d = 0`
    rw [hrU]
    linear_combination (-(β / (1 - β) * θ * q θ)) * hJC - (β / (1 - β)) * hfq
  · -- search iff `x ≤ S`
    rw [← hSd]
    have hk : 0 < β / (1 - β) := div_pos hβ0 h1β
    have hκ : 0 < (1 - β) * p := mul_pos h1β hp
    have key : b * (x - (R + K)) - a * (x - R) = (b - a) * (x - S) := by
      linear_combination h44
    constructor
    · intro h
      have h' : β / (1 - β) * ((1 - β) * p * (b * (x - (R + K)))) ≤
          β / (1 - β) * ((1 - β) * p * (a * (x - R))) := by linarith
      have h'' := le_of_mul_le_mul_left (le_of_mul_le_mul_left h' hk) hκ
      by_contra hc
      have : 0 < (b - a) * (x - S) := mul_pos (by linarith) (by linarith)
      linarith
    · intro h
      have : (b - a) * (x - S) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h1 : b * (x - (R + K)) ≤ a * (x - R) := by linarith
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hκ.le) hk.le
      linarith

/-- Pissarides, p. 114 (existence, which the book reads off the diagram), at zero search cost:
with support in `[0, 1]`, `r > 0`, `λ ≥ 0`, `0 < β < 1`, `c > 0`, `z/p < 1`, and `q` positive and
continuous on `θ > 0` with `q(θ) → ∞` as `θ → 0⁺`, the block (4.47), (4.55) at `σ = 0` has a
solution with `θ > 0`. -/
theorem eqm_exists_sigma_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p z : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hzp : z / p < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hcont : ContinuousOn q (Set.Ioi 0))
    (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ R θ : ℝ, 0 < θ ∧ eqm_JC q r lam β c p 0 R θ ∧ eqm_JD μ q r lam β c p z 0 R θ := by
  have hrl : 0 < r + lam := by linarith
  have h1β : 0 < 1 - β := by linarith
  set n : ℝ := (r + lam) * c / (1 - β) with hn
  set k : ℝ := β * c / (1 - β) with hk
  have hn0 : 0 < n := by positivity
  have hk0 : 0 < k := by positivity
  set b : ℝ := 1 / (r + lam) with hb
  have hlb : lam * b < 1 := by rw [hb, mul_one_div, div_lt_one hrl]; linarith
  have hb0 : 0 < b := by positivity
  set Rjc : ℝ → ℝ := fun θ => 1 - n / q θ - k * θ with hRjc
  set S : ℝ → ℝ := fun θ => eqm_S q r lam β c p 0 (Rjc θ) θ with hS
  set F : ℝ → ℝ := fun θ => Rjc θ + lam * (1 / (r + lam + θ * q θ) * jd_Phi μ (Rjc θ) +
    (b - 1 / (r + lam + θ * q θ)) * jd_Phi μ (S θ)) - z / p with hF
  have hK : ∀ θ > 0, 0 ≤ eqm_K β c p 0 θ := fun θ hθ => by
    unfold eqm_K; simp only [zero_div, sub_zero]; positivity
  have hJC : ∀ θ > 0, eqm_JC q r lam β c p 0 (Rjc θ) θ := fun θ hθ => by
    rw [eqm_JC_tilde hrl]
    simp only [zero_div, sub_zero, hRjc, hn, hk]
    have := hq θ hθ
    field_simp
    ring
  have hJD : ∀ θ > 0, eqm_JD μ q r lam β c p z 0 (Rjc θ) θ ↔ F θ = 0 := fun θ hθ => by
    unfold eqm_JD
    rw [eqm_Lam_eq hint hrl hθ (hq θ hθ) (hK θ hθ)]
    simp only [hF, add_zero, hS, hb]
    constructor <;> intro h <;> linarith
  -- `F(θ) ≥ R_jc(θ) − z/p` (the option value is nonnegative)
  have hFge : ∀ θ > 0, Rjc θ - z / p ≤ F θ := fun θ hθ => by
    have hL : 0 ≤ option_Lam μ r lam (θ * q θ) (eqm_K β c p 0 θ) (Rjc θ) :=
      integral_nonneg fun s => option_h_nonneg _ _ _ _ s
    rw [eqm_Lam_eq hint hrl hθ (hq θ hθ) (hK θ hθ)] at hL
    simp only [hF, hS, hb]
    nlinarith
  -- `F(θ) ≤ 1 − (1 − λb)kθ − z/p`
  have hFle : ∀ θ > 0, F θ ≤ 1 - (1 - lam * b) * (k * θ) - z / p := fun θ hθ => by
    have hLle := eqm_Lam_le (R := Rjc θ) hint hrl hθ (hq θ hθ) (hK θ hθ)
    rw [eqm_Lam_eq hint hrl hθ (hq θ hθ) (hK θ hθ)] at hLle
    have hR1 : Rjc θ ≤ 1 - k * θ := by
      have := div_pos hn0 (hq θ hθ); simp only [hRjc]; linarith
    have hgap := Pissarides.JobDestruction.distribution_D_gap hint
      (mul_nonneg hlam hb0.le) (le_trans hR1 (by nlinarith : 1 - k * θ ≤ 1))
    rw [Pissarides.JobDestruction.distribution_Phi_eq_zero h1 le_rfl] at hgap
    have := mul_le_mul_of_nonneg_left hLle hlam
    have hkθ : k * θ ≤ 1 - Rjc θ := by linarith
    have := mul_le_mul_of_nonneg_left hkθ (by linarith : 0 ≤ 1 - lam * b)
    simp only [hF, hS, hb] at *
    nlinarith
  -- small `θ`: `R_jc(θ) → 1`
  have hRlim : Tendsto Rjc (𝓝[>] 0) (𝓝 1) := by
    have h := (hinada.inv_tendsto_atTop.const_mul n).const_sub 1
    have h2 : Tendsto (fun θ : ℝ => k * θ) (𝓝[>] 0) (𝓝 (k * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 := h.sub h2
    simp only [mul_zero, sub_zero] at h3
    refine h3.congr' (Eventually.of_forall fun θ => ?_)
    simp only [hRjc, Pi.inv_apply, div_eq_mul_inv]
  obtain ⟨θl, hFl, hθl⟩ :=
    ((hRlim.eventually (lt_mem_nhds (show z / p < 1 by linarith))).and
      self_mem_nhdsWithin).exists
  have hθl : 0 < θl := hθl
  have hFl' : 0 < F θl := by have := hFge θl hθl; linarith
  set θh : ℝ := max θl ((1 - z / p) / ((1 - lam * b) * k)) + 1 with hθh
  have hlh : θl < θh := by have := le_max_left θl ((1 - z / p) / ((1 - lam * b) * k)); linarith
  have hθh0 : 0 < θh := by linarith
  have hFh : F θh < 0 := by
    have hpos : 0 < (1 - lam * b) * k := mul_pos (by linarith) hk0
    have h1' : (1 - z / p) / ((1 - lam * b) * k) < θh := by
      have := le_max_right θl ((1 - z / p) / ((1 - lam * b) * k)); linarith
    rw [div_lt_iff₀ hpos] at h1'
    have := hFle θh hθh0
    nlinarith
  have hsub : Set.Icc θl θh ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hθl hx.1
  have hqc : ContinuousOn q (Set.Icc θl θh) := hcont.mono hsub
  have hqne : ∀ x ∈ Set.Icc θl θh, q x ≠ 0 := fun x hx => (hq x (hsub hx)).ne'
  have hRc : ContinuousOn Rjc (Set.Icc θl θh) :=
    (continuousOn_const.sub (continuousOn_const.div hqc hqne)).sub
      (continuous_const.mul continuous_id).continuousOn
  have hxc : ContinuousOn (fun θ => θ * q θ) (Set.Icc θl θh) := continuousOn_id.mul hqc
  have hane : ∀ x ∈ Set.Icc θl θh, r + lam + x * q x ≠ 0 := fun x hx => by
    have := mul_pos (hsub hx) (hq x (hsub hx)); exact (by linarith : 0 < r + lam + x * q x).ne'
  have hac : ContinuousOn (fun θ => 1 / (r + lam + θ * q θ)) (Set.Icc θl θh) :=
    continuousOn_const.div (continuousOn_const.add hxc) hane
  have hSc : ContinuousOn S (Set.Icc θl θh) := by
    have hxne : ∀ x ∈ Set.Icc θl θh, x * q x ≠ 0 := fun x hx =>
      (mul_pos (hsub hx) (hq x (hsub hx))).ne'
    simp only [hS, eqm_S]
    exact hRc.add ((continuousOn_const.add hxc).mul ((continuousOn_const.div hqc hqne).sub
      (continuousOn_const.div hxc hxne)))
  have hΦ := jd_Phi_continuous (μ := μ) hint
  have hFc : ContinuousOn F (Set.Icc θl θh) :=
    ((hRc.add (continuousOn_const.mul ((hac.mul (hΦ.comp_continuousOn hRc)).add
      ((continuousOn_const.sub hac).mul (hΦ.comp_continuousOn hSc))))).sub continuousOn_const)
  have hmem : (0 : ℝ) ∈ Set.Icc (F θh) (F θl) := ⟨hFh.le, hFl'.le⟩
  obtain ⟨θ, hθI, hθ⟩ := intermediate_value_Icc' hlh.le hFc hmem
  have hθ0 : 0 < θ := hsub hθI
  exact ⟨Rjc θ, θ, hθ0, hJC θ hθ0, (hJD θ hθ0).mpr hθ⟩

/-- Pissarides, p. 114: at zero search cost there is exactly one `(R, θ)` with `θ > 0` solving
(4.47) and (4.55), under the hypotheses of `eqm_exists_sigma_zero` together with `q` strictly
decreasing and `θq(θ)` nondecreasing. -/
theorem eqm_existsUnique_sigma_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : μ (Set.Ioi 1) = 0) (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p z : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hzp : z / p < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hcont : ContinuousOn q (Set.Ioi 0))
    (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! x : ℝ × ℝ, 0 < x.2 ∧ eqm_JC q r lam β c p 0 x.1 x.2 ∧
      eqm_JD μ q r lam β c p z 0 x.1 x.2 := by
  obtain ⟨R, θ, hθ, hC, hD⟩ :=
    eqm_exists_sigma_zero h1 hint hr hlam hβ0 hβ1 hc hzp hq hcont hinada
  refine ⟨(R, θ), ⟨hθ, hC, hD⟩, ?_⟩
  rintro ⟨R', θ'⟩ ⟨hθ', hC', hD'⟩
  obtain ⟨e1, e2⟩ := eqm_unique hint hr hlam hβ0.le hβ1 hc hq hanti hf hθ' hθ hC' hD' hC hD
  simp only at e1 e2
  rw [e1, e2]

end Pissarides.OnTheJobSearch
