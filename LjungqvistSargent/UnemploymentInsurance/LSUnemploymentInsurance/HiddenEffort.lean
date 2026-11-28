/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSUnemploymentInsurance.FullInformation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Unemployment insurance with asymmetric information

LS, §23.2.4, pp. 992–993 (Shavell–Weiss, Hopenhayn–Nicolini). The agency controls `c` but not
`a`; the worker chooses `a` by (23.2.4), which under the first-order approach becomes the
equality constraint `βp′(a)(V^e − V^u) = 1` with multiplier `η`.

* The Lagrangian `ui_heLagr` and its partial derivatives give (23.2.8a) `θ = 1/u′(c)`, (23.2.8b)
  `C(V^u) = θ[1/(βp′(a)) − (V^e − V^u)] − η(p″(a)/p′(a))(V^e − V^u)` and (23.2.8c)
  `C′(V^u) = θ − ηp′(a)/(1 − p(a))` (`eq_23_2_8a`, `eq_23_2_8b`, `eq_23_2_8c`, `eq_23_2_8`);
  with the incentive constraint the first term of (23.2.8b) vanishes (`eq_23_2_8b_ic`).
* The envelope condition `C′(V) = θ` (`ui_he_envelope`).
* `C(V^u) > 0` and `p″ < 0` give `η > 0` (`ui_he_eta_pos`); then `C′(V^u) < C′(V)` and, by
  convexity of `C`, `V^u < V` (`ui_he_Vu_lt_V`).
* Duration dependence: along a spell the promised value and consumption fall and search effort
  rises, strictly, in every period (`ui_he_duration`).
* The benchmark `p′(a) = 0`: then `V^u = V` (`ui_he_flat_benchmark`).
* Non-vacuity: a closed-form path satisfying every hypothesis of `ui_he_duration`, with
  `u = log`, `p(a) = 1 − e^{−a}`, `β = 1/2`, `C(V) = −1/V` and `V_t = −4·(√2)ᵗ`
  (`ui_he_instance`).

Departure: as in the book (following Hopenhayn and Nicolini), strict convexity and
differentiability of `C` and the first-order approach are assumptions; here they are explicit
hypotheses, and `ui_he_instance` shows they are jointly satisfiable.
-/

namespace LS.UnemploymentInsurance

/-- The Lagrangian of the asymmetric-information problem: the full-information Lagrangian minus
`η[βp′(a)(V^e − V^u) − 1]`, the first-order incentive constraint (23.2.4). -/
def ui_heLagr (β Ve V θ η : ℝ) (u p dp C : ℝ → ℝ) (c a Vu : ℝ) : ℝ :=
  ui_fiLagr β Ve V θ u p C c a Vu - η * (β * dp a * (Ve - Vu) - 1)

/-- LS, (23.2.8a), p. 992: the derivative in `c` is `1 − θu′(c)`; it vanishes iff
`θ = 1/u′(c)`. -/
theorem eq_23_2_8a {β Ve V θ η c a Vu du : ℝ} {u p dp C : ℝ → ℝ} (hu : HasDerivAt u du c)
    (hdu : du ≠ 0) :
    HasDerivAt (fun x => ui_heLagr β Ve V θ η u p dp C x a Vu) (1 - θ * du) c ∧
      (1 - θ * du = 0 ↔ θ = 1 / du) := by
  obtain ⟨h, e⟩ := eq_23_2_7a (β := β) (Ve := Ve) (V := V) (θ := θ) (a := a) (Vu := Vu)
    (p := p) (C := C) hu hdu
  exact ⟨by simpa [ui_heLagr] using h.sub_const (η * (β * dp a * (Ve - Vu) - 1)), e⟩

/-- LS, (23.2.8b), p. 992, first equality: the derivative in `a` is
`−βp′C(V^u) + θ[1 − βp′(V^e − V^u)] − ηβp″(V^e − V^u)`; it vanishes iff
`C(V^u) = θ[1/(βp′) − (V^e − V^u)] − η(p″/p′)(V^e − V^u)`. -/
theorem eq_23_2_8b {β Ve V θ η c a Vu dpa ddpa : ℝ} {u p dp C : ℝ → ℝ}
    (hp : HasDerivAt p dpa a) (hdp : HasDerivAt dp ddpa a) (hβp : β * dpa ≠ 0) :
    HasDerivAt (fun x => ui_heLagr β Ve V θ η u p dp C c x Vu)
        (-(β * dpa * C Vu) + θ * (1 - β * dpa * (Ve - Vu)) - η * (β * ddpa * (Ve - Vu))) a ∧
      (-(β * dpa * C Vu) + θ * (1 - β * dpa * (Ve - Vu)) - η * (β * ddpa * (Ve - Vu)) = 0 ↔
        C Vu = θ * (1 / (β * dpa) - (Ve - Vu)) - η * (ddpa / dpa) * (Ve - Vu)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h, -⟩ := eq_23_2_7b (Ve := Ve) (V := V) (θ := θ) (c := c) (Vu := Vu) (u := u)
      (C := C) hp hβp
    have h2 := h.sub (((hdp.const_mul (β * (Ve - Vu))).sub_const 1).const_mul η)
    have e : (fun x => ui_heLagr β Ve V θ η u p dp C c x Vu) = fun x =>
        ui_fiLagr β Ve V θ u p C c x Vu - η * (β * (Ve - Vu) * dp x - 1) := by
      funext x
      simp only [ui_heLagr]
      ring
    rw [e]
    convert h2 using 1
    ring
  · obtain ⟨hb, hd⟩ := mul_ne_zero_iff.1 hβp
    have e : θ * (1 / (β * dpa) - (Ve - Vu)) - η * (ddpa / dpa) * (Ve - Vu) =
        (θ * (1 - β * dpa * (Ve - Vu)) - η * (β * ddpa * (Ve - Vu))) / (β * dpa) := by
      rw [eq_div_iff hβp]
      field_simp
    rw [e, eq_div_iff hβp]
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h

/-- LS, (23.2.8b), p. 993, second equality: with the incentive constraint at equality,
`βp′(a)(V^e − V^u) = 1`, the first-order condition reads `C(V^u) = −η(p″/p′)(V^e − V^u)`. -/
theorem eq_23_2_8b_ic {β Ve Vu θ η dpa ddpa CVu : ℝ}
    (h8b : CVu = θ * (1 / (β * dpa) - (Ve - Vu)) - η * (ddpa / dpa) * (Ve - Vu))
    (hIC : β * dpa * (Ve - Vu) = 1) : CVu = -η * (ddpa / dpa) * (Ve - Vu) := by
  have hβp : β * dpa ≠ 0 := by
    intro h
    rw [h, zero_mul] at hIC
    exact zero_ne_one hIC
  have : 1 / (β * dpa) = Ve - Vu := by
    rw [div_eq_iff hβp]
    linarith
  rw [h8b, this]
  ring

/-- LS, (23.2.8c), p. 993: the derivative in `V^u` is `β(1 − p(a))(C′(V^u) − θ) + ηβp′(a)`; it
vanishes iff `C′(V^u) = θ − ηp′(a)/(1 − p(a))` (when `β(1 − p(a)) ≠ 0`). -/
theorem eq_23_2_8c {β Ve V θ η c a Vu dC : ℝ} {u p dp C : ℝ → ℝ} (hC : HasDerivAt C dC Vu)
    (hβp : β * (1 - p a) ≠ 0) :
    HasDerivAt (fun x => ui_heLagr β Ve V θ η u p dp C c a x)
        (β * (1 - p a) * (dC - θ) + η * (β * dp a)) Vu ∧
      (β * (1 - p a) * (dC - θ) + η * (β * dp a) = 0 ↔
        dC = θ - η * dp a / (1 - p a)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h, -⟩ := eq_23_2_7c (Ve := Ve) (V := V) (θ := θ) (c := c) (u := u) hC hβp
    have h2 := h.sub ((((hasDerivAt_id Vu).const_mul (-(β * dp a))).add_const
      (β * dp a * Ve - 1)).const_mul η)
    have e : (fun x => ui_heLagr β Ve V θ η u p dp C c a x) = fun x =>
        ui_fiLagr β Ve V θ u p C c a x - η * (-(β * dp a) * id x + (β * dp a * Ve - 1)) := by
      funext x
      simp only [ui_heLagr, id]
      ring
    rw [e]
    convert h2 using 1
    ring
  · obtain ⟨hb, hd⟩ := mul_ne_zero_iff.1 hβp
    have e : θ - η * dp a / (1 - p a) =
        (β * (1 - p a) * θ - η * (β * dp a)) / (β * (1 - p a)) := by
      rw [eq_div_iff hβp]
      field_simp
    rw [e, eq_div_iff hβp]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h

/-- LS, (23.2.8a)–(23.2.8c), pp. 992–993: an interior minimiser of the Lagrangian in each of
`c`, `a`, `V^u` satisfies the three first-order conditions. -/
theorem eq_23_2_8 {β Ve V θ η c a Vu du dpa ddpa dC : ℝ} {u p dp C : ℝ → ℝ}
    (hu : HasDerivAt u du c) (hp : HasDerivAt p dpa a) (hdp : HasDerivAt dp ddpa a)
    (hC : HasDerivAt C dC Vu) (hdu : du ≠ 0) (hβp : β * dpa ≠ 0)
    (hβ1p : β * (1 - p a) ≠ 0)
    (hminc : IsLocalMin (fun x => ui_heLagr β Ve V θ η u p dp C x a Vu) c)
    (hmina : IsLocalMin (fun x => ui_heLagr β Ve V θ η u p dp C c x Vu) a)
    (hminV : IsLocalMin (fun x => ui_heLagr β Ve V θ η u p dp C c a x) Vu) :
    θ = 1 / du ∧ C Vu = θ * (1 / (β * dpa) - (Ve - Vu)) - η * (ddpa / dpa) * (Ve - Vu) ∧
      dC = θ - η * dp a / (1 - p a) := by
  obtain ⟨h1, e1⟩ := eq_23_2_8a (β := β) (Ve := Ve) (V := V) (θ := θ) (η := η) (a := a)
    (Vu := Vu) (p := p) (dp := dp) (C := C) hu hdu
  obtain ⟨h2, e2⟩ := eq_23_2_8b (Ve := Ve) (V := V) (θ := θ) (η := η) (c := c) (Vu := Vu)
    (u := u) (C := C) hp hdp hβp
  obtain ⟨h3, e3⟩ := eq_23_2_8c (Ve := Ve) (V := V) (θ := θ) (η := η) (c := c) (u := u)
    (dp := dp) hC hβ1p
  exact ⟨e1.1 (hminc.hasDerivAt_eq_zero h1), e2.1 (hmina.hasDerivAt_eq_zero h2),
    e3.1 (hminV.hasDerivAt_eq_zero h3)⟩

/-- LS, p. 993: the envelope condition `C′(V) = θ` for the asymmetric-information problem, with
promise keeping at equality and the first-order incentive constraint as an equality constraint
with multiplier `η`. -/
theorem ui_he_envelope {β Ve V θ η dC : ℝ} {u p dp C : ℝ → ℝ} {xs : ℝ × ℝ × ℝ}
    (hC : HasDerivAt C dC V) (hθ : 0 ≤ θ)
    (hfeas : ∀ v', ∃ x : ℝ × ℝ × ℝ, β * dp x.2.1 * (Ve - x.2.2) - 1 = 0 ∧
      v' ≤ u x.1 - x.2.1 + β * (p x.2.1 * Ve + (1 - p x.2.1) * x.2.2) ∧
        x.1 + β * (1 - p x.2.1) * C x.2.2 ≤ C v')
    (hsaddle : ∀ x : ℝ × ℝ × ℝ, ui_heLagr β Ve V θ η u p dp C xs.1 xs.2.1 xs.2.2 ≤
      ui_heLagr β Ve V θ η u p dp C x.1 x.2.1 x.2.2)
    (hval : xs.1 + β * (1 - p xs.2.1) * C xs.2.2 = C V)
    (hIC : β * dp xs.2.1 * (Ve - xs.2.2) - 1 = 0)
    (hcs : θ * (u xs.1 - xs.2.1 + β * (p xs.2.1 * Ve + (1 - p xs.2.1) * xs.2.2) - V) = 0) :
    dC = θ := by
  refine ui_envelope_min (η := η) (fun x : ℝ × ℝ × ℝ => x.1 + β * (1 - p x.2.1) * C x.2.2)
    (fun x => β * dp x.2.1 * (Ve - x.2.2) - 1)
    (fun x => u x.1 - x.2.1 + β * (p x.2.1 * Ve + (1 - p x.2.1) * x.2.2)) C xs
    hC hθ hfeas (fun x => ?_) hval hIC hcs
  have := hsaddle x
  simp only [ui_heLagr, ui_fiLagr] at this
  linarith

/-- LS, p. 993: "as long as the insurance scheme is associated with costs, so that
`C(V^u) > 0`, first-order condition (23.2.8b) implies that the multiplier `η` is strictly
positive" (with `p″(a) < 0`, `p′(a) > 0` and the incentive constraint at equality). -/
theorem ui_he_eta_pos {β Ve Vu η dpa ddpa CVu : ℝ} (hβ : 0 < β) (hdp : 0 < dpa)
    (hddp : ddpa < 0) (hcost : 0 < CVu) (hIC : β * dpa * (Ve - Vu) = 1)
    (h8b : CVu = -η * (ddpa / dpa) * (Ve - Vu)) : 0 < η := by
  have hgap : 0 < Ve - Vu := by
    by_contra h
    have : β * dpa * (Ve - Vu) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hβ hdp).le (not_lt.1 h)
    linarith
  have hr : ddpa / dpa < 0 := div_neg_of_neg_of_pos hddp hdp
  by_contra hη
  have : -η * (ddpa / dpa) * (Ve - Vu) ≤ 0 := by
    have h1 : 0 ≤ -η := by linarith [not_lt.1 hη]
    have h2 : -η * (ddpa / dpa) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 hr.le
    exact mul_nonpos_of_nonpos_of_nonneg h2 hgap.le
  linarith

/-- LS, p. 993: (23.2.8c) and the envelope condition give `C′(V^u) < C′(V)`, so convexity of
`C` gives `V^u < V`. -/
theorem ui_he_Vu_lt_V {S : Set ℝ} {C dC : ℝ → ℝ} {V Vu θ η dpa pa : ℝ} (hC : ConvexOn ℝ S C)
    (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) (hV : V ∈ S) (hVu : Vu ∈ S) (hη : 0 < η)
    (hdp : 0 < dpa) (hp1 : pa < 1) (henv : dC V = θ) (h8c : dC Vu = θ - η * dpa / (1 - pa)) :
    dC Vu < dC V ∧ Vu < V := by
  have hlt : dC Vu < dC V := by
    rw [henv, h8c]
    have : 0 < η * dpa / (1 - pa) := div_pos (mul_pos hη hdp) (by linarith)
    linarith
  exact ⟨hlt, ui_lt_of_deriv_lt hC hd hVu hV hlt⟩

/-- LS, p. 993, duration dependence: "the consumption of the unemployed worker must decrease as
the duration of the unemployment spell lengthens", and "search effort `a` rises as `V^u` falls".
Along a path where each period satisfies (23.2.8a)–(23.2.8c), the envelope condition, the
incentive constraint at equality and `C(V_{t+1}) > 0`, with `C` convex, `u` strictly concave,
`p` strictly concave with `p′ > 0`, `p″ < 0` and `p < 1`: the promised value and consumption
strictly fall and effort strictly rises every period. -/
theorem ui_he_duration {S U : Set ℝ} {C dC u du p dp : ℝ → ℝ} {β Ve : ℝ}
    (hC : ConvexOn ℝ S C) (hdC : ∀ x ∈ S, HasDerivAt C (dC x) x)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x)
    (hdupos : ∀ x ∈ U, 0 < du x) (hp : StrictConcaveOn ℝ (Set.Ici 0) p)
    (hdp : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt p (dp x) x)
    (hdppos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < dp x) (hp1 : ∀ x ∈ Set.Ici (0 : ℝ), p x < 1)
    (hβ : 0 < β) (V c a θ η ddp : ℕ → ℝ) (hV : ∀ t, V t ∈ S) (hc : ∀ t, c t ∈ U)
    (ha : ∀ t, 0 ≤ a t) (h8a : ∀ t, θ t = 1 / du (c t)) (henv : ∀ t, dC (V t) = θ t)
    (hIC : ∀ t, β * dp (a t) * (Ve - V (t + 1)) = 1)
    (h8b : ∀ t, C (V (t + 1)) = -η t * (ddp t / dp (a t)) * (Ve - V (t + 1)))
    (h8c : ∀ t, dC (V (t + 1)) = θ t - η t * dp (a t) / (1 - p (a t)))
    (hcost : ∀ t, 0 < C (V (t + 1))) (hddp : ∀ t, ddp t < 0) :
    ∀ t, V (t + 1) < V t ∧ c (t + 1) < c t ∧ a t < a (t + 1) := by
  have hVdec : ∀ t, V (t + 1) < V t ∧ dC (V (t + 1)) < θ t := by
    intro t
    have hη := ui_he_eta_pos hβ (hdppos _ (ha t)) (hddp t) (hcost t) (hIC t) (h8b t)
    obtain ⟨h1, h2⟩ := ui_he_Vu_lt_V hC hdC (hV t) (hV (t + 1)) hη (hdppos _ (ha t))
      (hp1 _ (ha t)) (henv t) (h8c t)
    exact ⟨h2, by rw [← henv t]; exact h1⟩
  intro t
  refine ⟨(hVdec t).1, ?_, ?_⟩
  · have h := (hVdec t).2
    rw [henv (t + 1), h8a (t + 1), h8a t] at h
    exact ui_lt_of_inv_deriv_lt hu hdu hdupos (hc (t + 1)) (hc t) h
  · have hx1 : 0 < Ve - V (t + 1) := by
      by_contra h
      have : β * dp (a t) * (Ve - V (t + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hβ (hdppos _ (ha t))).le (not_lt.1 h)
      linarith [hIC t]
    have hx12 : Ve - V (t + 1) < Ve - V (t + 1 + 1) := by linarith [(hVdec (t + 1)).1]
    have hdplt : dp (a (t + 1)) < dp (a t) := by
      have e1 := hIC t
      have e2 := hIC (t + 1)
      have hpos0 := hdppos _ (ha t)
      have hpos1 := hdppos _ (ha (t + 1))
      by_contra hge
      have hge' : dp (a t) ≤ dp (a (t + 1)) := not_lt.1 hge
      have : β * dp (a t) * (Ve - V (t + 1)) < β * dp (a (t + 1)) * (Ve - V (t + 1 + 1)) := by
        have h1 : β * dp (a t) ≤ β * dp (a (t + 1)) := mul_le_mul_of_nonneg_left hge' hβ.le
        have h2 : 0 < β * dp (a (t + 1)) := mul_pos hβ hpos1
        calc β * dp (a t) * (Ve - V (t + 1)) ≤ β * dp (a (t + 1)) * (Ve - V (t + 1)) :=
              mul_le_mul_of_nonneg_right h1 hx1.le
          _ < β * dp (a (t + 1)) * (Ve - V (t + 1 + 1)) := mul_lt_mul_of_pos_left hx12 h2
      linarith
    exact ui_lt_of_deriv_gt hp hdp (ha t) (ha (t + 1)) hdplt

/-- LS, p. 993: "If `p′(a) = 0`, then (23.2.8c) and the strict convexity of `C` imply that
`V^u = V`": there is then no reason for consumption to fall. -/
theorem ui_he_flat_benchmark {S : Set ℝ} {C dC : ℝ → ℝ} {V Vu θ η pa : ℝ}
    (hC : StrictConvexOn ℝ S C) (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) (hV : V ∈ S)
    (hVu : Vu ∈ S) (henv : dC V = θ) (h8c : dC Vu = θ - η * 0 / (1 - pa)) : Vu = V :=
  ui_fi_Vu_eq_V hC hd hV hVu henv (by rw [h8c]; simp)

/-- The cost function of the instance, `C(V) = −1/V` on `V < 0`, is convex. -/
theorem ui_he_inst_convex : ConvexOn ℝ (Set.Iio 0) (fun x : ℝ => -(1 / x)) := by
  have hd : ∀ x ∈ Set.Iio (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / x)) (1 / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := (Set.mem_Iio.1 hx).ne
    have h := (hasDerivAt_inv hx0).neg
    have e : (fun x : ℝ => -(1 / x)) = -fun y => y⁻¹ := by
      funext y
      simp
    rw [e]
    convert h using 1
    simp
  refine MonotoneOn.convexOn_of_deriv (convex_Iio 0) ?_ ?_ ?_
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Iio]
    intro x hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Iio]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have hx' : x < 0 := hx
    have hy' : y < 0 := hy
    have h1 : 0 < y ^ 2 := by nlinarith
    have h2 : y ^ 2 ≤ x ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le h1 h2

/-- Non-vacuity of `ui_he_duration`: with `u = log`, `p(a) = 1 − e^{−a}`, `β = 1/2`, `V^e = 0`
(`w = 1`), `C(V) = −1/V`, `V_t = −y_t` with `y_t = 4(√2)ᵗ`, `c_t = θ_t = 1/y_t²`,
`a_t = log(y_{t+1}/2)`, `η_t = 1/y_{t+1}²` and `p″(a_t) = −e^{−a_t}`, every hypothesis of
`ui_he_duration` holds. -/
theorem ui_he_instance :
    let q : ℝ := Real.sqrt 2
    let y : ℕ → ℝ := fun t => 4 * q ^ t
    let dp : ℝ → ℝ := fun x => 1 * Real.exp (-(1 * x))
    ConvexOn ℝ (Set.Iio 0) (fun x : ℝ => -(1 / x)) ∧
      (∀ x ∈ Set.Iio (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / x)) (1 / x ^ 2) x) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) Real.log ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt Real.log (x⁻¹) x) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < x⁻¹) ∧
      StrictConcaveOn ℝ (Set.Ici 0) (ui_hnP 1) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (ui_hnP 1) (dp x) x) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), 0 < dp x) ∧ (∀ x ∈ Set.Ici (0 : ℝ), ui_hnP 1 x < 1) ∧
      ∀ t : ℕ, -y t ∈ Set.Iio 0 ∧ 1 / y t ^ 2 ∈ Set.Ioi 0 ∧
        0 ≤ Real.log (y (t + 1) / 2) ∧
        1 / y t ^ 2 = 1 / (1 / y t ^ 2)⁻¹ ∧ 1 / (-y t) ^ 2 = 1 / y t ^ 2 ∧
        1 / 2 * dp (Real.log (y (t + 1) / 2)) * (0 - -y (t + 1)) = 1 ∧
        -(1 / -y (t + 1)) = -(1 / y (t + 1) ^ 2) *
          ((-Real.exp (-Real.log (y (t + 1) / 2))) / dp (Real.log (y (t + 1) / 2))) *
          (0 - -y (t + 1)) ∧
        1 / (-y (t + 1)) ^ 2 = 1 / y t ^ 2 - 1 / y (t + 1) ^ 2 *
          dp (Real.log (y (t + 1) / 2)) / (1 - ui_hnP 1 (Real.log (y (t + 1) / 2))) ∧
        0 < -(1 / -y (t + 1)) ∧ -Real.exp (-Real.log (y (t + 1) / 2)) < 0 := by
  intro q y dp
  have hq : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq1 : 1 ≤ q := by
    rw [Real.one_le_sqrt]
    norm_num
  have hy : ∀ t, 4 ≤ y t := by
    intro t
    have : 1 ≤ q ^ t := one_le_pow₀ hq1
    change 4 ≤ 4 * q ^ t
    linarith
  have hysucc : ∀ t, y (t + 1) ^ 2 = 2 * y t ^ 2 := by
    intro t
    change (4 * q ^ (t + 1)) ^ 2 = 2 * (4 * q ^ t) ^ 2
    calc (4 * q ^ (t + 1)) ^ 2 = 16 * (q ^ t) ^ 2 * q ^ 2 := by ring
      _ = 2 * (4 * q ^ t) ^ 2 := by rw [hq]; ring
  have hexp : ∀ t, Real.exp (-Real.log (y (t + 1) / 2)) = 2 / y (t + 1) := by
    intro t
    have hpos : 0 < y (t + 1) / 2 := by linarith [hy (t + 1)]
    rw [Real.exp_neg, Real.exp_log hpos]
    field_simp
  have hdpv : ∀ t, dp (Real.log (y (t + 1) / 2)) = 2 / y (t + 1) := by
    intro t
    change 1 * Real.exp (-(1 * Real.log (y (t + 1) / 2))) = _
    rw [one_mul, one_mul, hexp]
  refine ⟨ui_he_inst_convex, ?_, strictConcaveOn_log_Ioi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := (Set.mem_Iio.1 hx).ne
    have h := (hasDerivAt_inv hx0).neg
    have e : (fun x : ℝ => -(1 / x)) = -fun y => y⁻¹ := by
      funext y
      simp
    rw [e]
    convert h using 1
    simp
  · intro x hx
    exact Real.hasDerivAt_log (Set.mem_Ioi.1 hx).ne'
  · intro x hx
    exact inv_pos.2 hx
  · exact (ui_hnP_strictConcave one_pos).subset (Set.subset_univ _) (convex_Ici 0)
  · intro x _
    exact ui_hnP_hasDerivAt 1 x
  · intro x _
    change 0 < 1 * Real.exp (-(1 * x))
    positivity
  · intro x _
    unfold ui_hnP
    have := Real.exp_pos (-(1 * x))
    linarith
  · intro t
    have hy0 := hy t
    have hy1 := hy (t + 1)
    have hyt : 0 < y t := by linarith
    have hyt1 : 0 < y (t + 1) := by linarith
    have hp1 : ui_hnP 1 (Real.log (y (t + 1) / 2)) = 1 - 2 / y (t + 1) := by
      unfold ui_hnP
      rw [one_mul, hexp]
    refine ⟨by simp only [Set.mem_Iio]; linarith, by simp only [Set.mem_Ioi]; positivity,
      ?_, by simp, by rw [neg_sq], ?_, ?_, ?_, ?_, ?_⟩
    · exact Real.log_nonneg (by linarith)
    · rw [hdpv]
      field_simp
      ring
    · rw [hdpv, hexp]
      field_simp
      ring
    · rw [hdpv, hp1, neg_sq]
      have hy2 := hysucc t
      field_simp
      rw [hy2]
      ring
    · rw [div_neg, neg_neg]
      positivity
    · rw [hexp]
      have : 0 < 2 / y (t + 1) := by positivity
      linarith

end LS.UnemploymentInsurance
