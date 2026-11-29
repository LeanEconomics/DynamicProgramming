/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSUnemploymentInsurance.Autarky
import RecursiveContracts.HAModel

/-!
# Unemployment insurance with full information, and the incentive problem

LS, §23.2.2–§23.2.3, pp. 990–991. The agency observes and controls consumption `c` and search
effort `a`. The cost function solves (23.2.5) `C(V) = min {c + β[1 − p(a)]C(V^u)}` subject to
promise keeping (23.2.6) `V ≤ u(c) − a + β{p(a)V^e + [1 − p(a)]V^u}`.

* The Lagrangian `ui_fiLagr` and its three partial derivatives; setting them to zero gives
  (23.2.7a) `θ = 1/u′(c)`, (23.2.7b) `C(V^u) = θ[1/(βp′(a)) − (V^e − V^u)]` and (23.2.7c)
  `C′(V^u) = θ` (`eq_23_2_7a`, `eq_23_2_7b`, `eq_23_2_7c`), and an interior minimiser of the
  Lagrangian satisfies all three (`eq_23_2_7`).
* The envelope condition `C′(V) = θ` (`ui_fi_envelope`), from a general minimisation form of the
  envelope theorem (`ui_envelope_min`) that reuses Miao's `ha_envelope`.
* Strict convexity of `C` then gives `V^u = V` (`ui_fi_Vu_eq_V`), and along a spell the promised
  value, consumption and effort are all constant (`ui_fi_constant_spell`).
* Smoothing across states: with `V^u = V` and `c = w`, promise keeping gives
  `V = V^e − a/(1 − β + βp(a))`, so `V = V^e` iff `a = 0` (`ui_fi_smoothing`).
* §23.2.3: if the scheme is costly, `C(V^u) > 0`, then `[βp′(a)]⁻¹ > V^e − V^u`; a worker left
  to choose effort given `(c, V^u)` strictly prefers every effort below the prescribed one to
  any effort above it, and some lower effort to the prescribed one (`ui_incentive_problem`).

Departure: the book assumes `C` strictly convex and differentiable (p. 990). Here these are
explicit hypotheses; see `docs/corrections.md`.
-/

namespace LS.UnemploymentInsurance

open Filter Topology

/-- The Lagrangian of (23.2.5)–(23.2.6) with multiplier `θ` on promise keeping:
`c + β(1 − p(a))C(V^u) − θ[u(c) − a + β(p(a)V^e + (1 − p(a))V^u) − V]`. -/
def ui_fiLagr (β Ve V θ : ℝ) (u p C : ℝ → ℝ) (c a Vu : ℝ) : ℝ :=
  c + β * (1 - p a) * C Vu - θ * (u c - a + β * (p a * Ve + (1 - p a) * Vu) - V)

/-- LS, (23.2.7a), p. 990: the derivative of the Lagrangian in `c` is `1 − θu′(c)`; it vanishes
iff `θ = 1/u′(c)`. -/
theorem eq_23_2_7a {β Ve V θ c a Vu du : ℝ} {u p C : ℝ → ℝ} (hu : HasDerivAt u du c)
    (hdu : du ≠ 0) :
    HasDerivAt (fun x => ui_fiLagr β Ve V θ u p C x a Vu) (1 - θ * du) c ∧
      (1 - θ * du = 0 ↔ θ = 1 / du) := by
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id c).add_const (β * (1 - p a) * C Vu)).sub
      ((hu.sub_const (a - β * (p a * Ve + (1 - p a) * Vu) + V)).const_mul θ)
    have e : (fun x => ui_fiLagr β Ve V θ u p C x a Vu) = fun x =>
        id x + β * (1 - p a) * C Vu - θ * (u x - (a - β * (p a * Ve + (1 - p a) * Vu) + V)) := by
      funext x
      simp only [ui_fiLagr, id]
      ring
    rw [e]
    convert h using 1
  · constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring

/-- LS, (23.2.7b), p. 990: the derivative of the Lagrangian in `a` is
`−βp′(a)C(V^u) + θ[1 − βp′(a)(V^e − V^u)]`; it vanishes iff
`C(V^u) = θ[1/(βp′(a)) − (V^e − V^u)]` (when `βp′(a) ≠ 0`). -/
theorem eq_23_2_7b {β Ve V θ c a Vu dp : ℝ} {u p C : ℝ → ℝ} (hp : HasDerivAt p dp a)
    (hβp : β * dp ≠ 0) :
    HasDerivAt (fun x => ui_fiLagr β Ve V θ u p C c x Vu)
        (-(β * dp * C Vu) + θ * (1 - β * dp * (Ve - Vu))) a ∧
      (-(β * dp * C Vu) + θ * (1 - β * dp * (Ve - Vu)) = 0 ↔
        C Vu = θ * (1 / (β * dp) - (Ve - Vu))) := by
  refine ⟨?_, ?_⟩
  · have h1 := (hp.const_mul (β * (Ve - Vu))).sub (hasDerivAt_id a)
    have h2 := ((hp.const_mul (β * C Vu)).const_sub (c + β * C Vu)).sub
      ((h1.add_const (u c + β * Vu - V)).const_mul θ)
    have e : (fun x => ui_fiLagr β Ve V θ u p C c x Vu) = fun x =>
        c + β * C Vu - β * C Vu * p x -
          θ * (β * (Ve - Vu) * p x - id x + (u c + β * Vu - V)) := by
      funext x
      simp only [ui_fiLagr, id]
      ring
    rw [e]
    convert h2 using 1
    ring
  · have e : θ * (1 / (β * dp) - (Ve - Vu)) = θ * (1 - β * dp * (Ve - Vu)) / (β * dp) := by
      obtain ⟨hb, hd⟩ := mul_ne_zero_iff.1 hβp
      rw [eq_div_iff hβp]
      field_simp
    rw [e, eq_div_iff hβp]
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h

/-- LS, (23.2.7c), p. 990: the derivative of the Lagrangian in `V^u` is
`β(1 − p(a))(C′(V^u) − θ)`; it vanishes iff `C′(V^u) = θ` (when `β(1 − p(a)) ≠ 0`). -/
theorem eq_23_2_7c {β Ve V θ c a Vu dC : ℝ} {u p C : ℝ → ℝ} (hC : HasDerivAt C dC Vu)
    (hβp : β * (1 - p a) ≠ 0) :
    HasDerivAt (fun x => ui_fiLagr β Ve V θ u p C c a x) (β * (1 - p a) * (dC - θ)) Vu ∧
      (β * (1 - p a) * (dC - θ) = 0 ↔ dC = θ) := by
  refine ⟨?_, ?_⟩
  · have h := ((hC.const_mul (β * (1 - p a))).const_add c).sub
      (((hasDerivAt_id Vu).const_mul (β * (1 - p a))).add_const
        (u c - a + β * p a * Ve - V) |>.const_mul θ)
    have e : (fun x => ui_fiLagr β Ve V θ u p C c a x) = fun x =>
        c + β * (1 - p a) * C x -
          θ * (β * (1 - p a) * id x + (u c - a + β * p a * Ve - V)) := by
      funext x
      simp only [ui_fiLagr, id]
      ring
    rw [e]
    convert h using 1
    ring
  · constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h hβp
      · linarith
    · intro h
      rw [h, sub_self, mul_zero]

/-- LS, (23.2.7a)–(23.2.7c), p. 990: at an interior solution, a minimiser of the Lagrangian in
each of `c`, `a`, `V^u` satisfies the three first-order conditions. -/
theorem eq_23_2_7 {β Ve V θ c a Vu du dp dC : ℝ} {u p C : ℝ → ℝ} (hu : HasDerivAt u du c)
    (hp : HasDerivAt p dp a) (hC : HasDerivAt C dC Vu) (hdu : du ≠ 0) (hβp : β * dp ≠ 0)
    (hβ1p : β * (1 - p a) ≠ 0)
    (hminc : IsLocalMin (fun x => ui_fiLagr β Ve V θ u p C x a Vu) c)
    (hmina : IsLocalMin (fun x => ui_fiLagr β Ve V θ u p C c x Vu) a)
    (hminV : IsLocalMin (fun x => ui_fiLagr β Ve V θ u p C c a x) Vu) :
    θ = 1 / du ∧ C Vu = θ * (1 / (β * dp) - (Ve - Vu)) ∧ dC = θ := by
  obtain ⟨h1, e1⟩ := eq_23_2_7a (β := β) (Ve := Ve) (V := V) (θ := θ) (a := a) (Vu := Vu)
    (p := p) (C := C) hu hdu
  obtain ⟨h2, e2⟩ := eq_23_2_7b (Ve := Ve) (V := V) (θ := θ) (c := c) (Vu := Vu) (u := u)
    (C := C) hp hβp
  obtain ⟨h3, e3⟩ := eq_23_2_7c (Ve := Ve) (V := V) (θ := θ) (c := c) (u := u) hC hβ1p
  exact ⟨e1.1 (hminc.hasDerivAt_eq_zero h1), e2.1 (hmina.hasDerivAt_eq_zero h2),
    e3.1 (hminV.hasDerivAt_eq_zero h3)⟩

/-- The envelope theorem for a cost-minimisation problem, from Miao's `ha_envelope` applied to
`−cost` and `−C`. Contracts `x ∈ X` have cost `cost x`, an equality constraint `G x = 0` with
multiplier `η` and promised utility `K x ≥ v` with multiplier `θ ≥ 0`. If every `C(v′)` is
attained by a feasible contract, the contract `xs` attaining `C(V)` minimises the Lagrangian
`cost − θ(K − V) − ηG`, and complementary slackness holds, then `C′(V) = θ`. -/
theorem ui_envelope_min {X : Type*} (cost G K : X → ℝ) (C : ℝ → ℝ) (xs : X) {V dC η θ : ℝ}
    (hC : HasDerivAt C dC V) (hθ : 0 ≤ θ)
    (hfeas : ∀ v', ∃ x, G x = 0 ∧ v' ≤ K x ∧ cost x ≤ C v')
    (hsaddle : ∀ x, cost xs - θ * (K xs - V) - η * G xs ≤ cost x - θ * (K x - V) - η * G x)
    (hval : cost xs = C V) (hG : G xs = 0) (hcs : θ * (K xs - V) = 0) : dC = θ := by
  have h := Miao.RecursiveContracts.ha_envelope (fun x => -cost x) G K (fun v => -C v) xs
    (μ := η) hC.neg hθ (fun v' => by
      obtain ⟨x, h1, h2, h3⟩ := hfeas v'
      exact ⟨x, h1, h2, by linarith⟩)
    (fun x => by have := hsaddle x; linarith) (by rw [hval]) hG hcs
  linarith

/-- LS, p. 990: the envelope condition `C′(V) = θ` for the full-information problem
(23.2.5)–(23.2.6): if `C` solves the Bellman equation with attainment, the solution
`(c, a, V^u)` minimises the Lagrangian with `θ ≥ 0`, and promise keeping binds or `θ = 0`. -/
theorem ui_fi_envelope {β Ve V θ dC : ℝ} {u p C : ℝ → ℝ} {xs : ℝ × ℝ × ℝ}
    (hC : HasDerivAt C dC V) (hθ : 0 ≤ θ)
    (hfeas : ∀ v', ∃ x : ℝ × ℝ × ℝ,
      v' ≤ u x.1 - x.2.1 + β * (p x.2.1 * Ve + (1 - p x.2.1) * x.2.2) ∧
        x.1 + β * (1 - p x.2.1) * C x.2.2 ≤ C v')
    (hsaddle : ∀ x : ℝ × ℝ × ℝ, ui_fiLagr β Ve V θ u p C xs.1 xs.2.1 xs.2.2 ≤
      ui_fiLagr β Ve V θ u p C x.1 x.2.1 x.2.2)
    (hval : xs.1 + β * (1 - p xs.2.1) * C xs.2.2 = C V)
    (hcs : θ * (u xs.1 - xs.2.1 + β * (p xs.2.1 * Ve + (1 - p xs.2.1) * xs.2.2) - V) = 0) :
    dC = θ := by
  refine ui_envelope_min (η := 0) (fun x : ℝ × ℝ × ℝ => x.1 + β * (1 - p x.2.1) * C x.2.2)
    (fun _ => 0) (fun x => u x.1 - x.2.1 + β * (p x.2.1 * Ve + (1 - p x.2.1) * x.2.2)) C xs
    hC hθ (fun v' => ?_) (fun x => ?_) hval rfl hcs
  · obtain ⟨x, h1, h2⟩ := hfeas v'
    exact ⟨x, rfl, h1, h2⟩
  · have := hsaddle x
    simp only [ui_fiLagr] at this
    linarith

/-- LS, p. 990: the envelope condition `C′(V) = θ` and (23.2.7c) `C′(V^u) = θ` imply, by strict
convexity of `C`, that `V^u = V`. -/
theorem ui_fi_Vu_eq_V {S : Set ℝ} {C dC : ℝ → ℝ} {V Vu θ : ℝ} (hC : StrictConvexOn ℝ S C)
    (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) (hV : V ∈ S) (hVu : Vu ∈ S) (henv : dC V = θ)
    (hfoc : dC Vu = θ) : Vu = V :=
  ui_eq_of_deriv_eq hC hd hVu hV (by rw [henv, hfoc])

/-- LS, pp. 990–991: under full information the continuation value stays constant over the whole
spell of unemployment, and consumption and search effort are "fully smoothed": along a path
satisfying the envelope condition and (23.2.7a)–(23.2.7c) in every period, `V_t = V_0`,
`c_t = c_0` and `a_t = a_0` for all `t`. -/
theorem ui_fi_constant_spell {S U : Set ℝ} {C dC u du p dp : ℝ → ℝ} {β Ve : ℝ}
    (hC : StrictConvexOn ℝ S C) (hdC : ∀ x ∈ S, HasDerivAt C (dC x) x)
    (hu : StrictConcaveOn ℝ U u) (hdu : ∀ x ∈ U, HasDerivAt u (du x) x)
    (hdupos : ∀ x ∈ U, 0 < du x) (hp : StrictConcaveOn ℝ (Set.Ici 0) p)
    (hdp : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt p (dp x) x) (hβ : β ≠ 0)
    (V c a θ : ℕ → ℝ) (hV : ∀ t, V t ∈ S) (hc : ∀ t, c t ∈ U) (ha : ∀ t, 0 ≤ a t)
    (h7a : ∀ t, θ t = 1 / du (c t)) (henv : ∀ t, dC (V t) = θ t)
    (h7b : ∀ t, C (V (t + 1)) = θ t * (1 / (β * dp (a t)) - (Ve - V (t + 1))))
    (h7c : ∀ t, dC (V (t + 1)) = θ t) :
    ∀ t, V t = V 0 ∧ c t = c 0 ∧ a t = a 0 := by
  have hVc : ∀ t, V t = V 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      exact ui_fi_Vu_eq_V hC hdC (hV n) (hV (n + 1)) (henv n) (h7c n)
  have hθ : ∀ t, θ t = θ 0 := fun t => by rw [← henv t, ← henv 0, hVc t]
  intro t
  refine ⟨hVc t, ?_, ?_⟩
  · exact ui_eq_of_inv_deriv_eq hu hdu (hc t) (hc 0) (by rw [← h7a, ← h7a, hθ t])
  · have hθ0 : θ 0 ≠ 0 := by
      rw [h7a 0]
      exact (one_div_pos.2 (hdupos _ (hc 0))).ne'
    have h1 := h7b t
    have h2 := h7b 0
    rw [hVc (t + 1), hθ t] at h1
    rw [hVc 1] at h2
    have h3 : 1 / (β * dp (a t)) = 1 / (β * dp (a 0)) := by
      have := h1.symm.trans h2
      have := mul_left_cancel₀ hθ0 this
      linarith
    have h4 : β * dp (a t) = β * dp (a 0) := by
      have := congrArg (fun z => 1 / z) h3
      simpa using this
    exact ui_eq_of_deriv_eq_concave hp hdp (ha t) (ha 0) (mul_left_cancel₀ hβ h4)

/-- LS, p. 991: "the worker's consumption is not smoothed across states of employment and
unemployment unless `V = V^e`", in its exact form. With `V^u = V` (full information), promise
keeping (23.2.6) at equality, and full smoothing `c = w` with `V^e = u(w)/(1 − β)`, the promised
value is `V = V^e − a/(1 − β + βp(a))`; hence `V = V^e` iff the agency also asks for no search,
`a = 0`. -/
theorem ui_fi_smoothing {β V a w : ℝ} {u p : ℝ → ℝ} (hβ1 : β < 1) (hp : 0 ≤ p a)
    (hβ0 : 0 ≤ β)
    (hPK : V = u w - a + β * (p a * ui_Ve u w β + (1 - p a) * V)) :
    V = ui_Ve u w β - a / (1 - β + β * p a) ∧ (V = ui_Ve u w β ↔ a = 0) := by
  have hpos : 0 < 1 - β := by linarith
  have hD : 0 < 1 - β + β * p a := by nlinarith
  have hVe : u w = (1 - β) * ui_Ve u w β := by
    unfold ui_Ve
    field_simp
  have key : (1 - β + β * p a) * V = (1 - β + β * p a) * ui_Ve u w β - a := by
    rw [hVe] at hPK
    linarith
  have h1 : V = ui_Ve u w β - a / (1 - β + β * p a) := by
    field_simp
    linarith
  refine ⟨h1, ?_⟩
  constructor
  · intro h
    rw [h] at h1
    have : a / (1 - β + β * p a) = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h hD.ne'
  · intro h
    rw [h1, h, zero_div, sub_zero]

/-- LS, §23.2.3, p. 991, the incentive problem. Under (23.2.7a)–(23.2.7b) with `u′(c) > 0` and a
costly scheme `C(V^u) > 0`, the prescribed effort satisfies `[βp′(a)]⁻¹ > V^e − V^u`. A worker
who is guaranteed `(c, V^u)` and chooses effort himself, with concave `p` and `V^u ≤ V^e`, then
(i) does strictly worse with any effort above `a`, and (ii) if `a > 0`, does strictly better with
some effort in `[0, a)`: he would lower `a`. -/
theorem ui_incentive_problem {β Ve Vu θ a du dp u0 : ℝ} {C p dpf : ℝ → ℝ} (hβ : 0 < β)
    (hdu : 0 < du) (hdp : 0 < dp) (hVu : Vu ≤ Ve) (ha : 0 ≤ a) (h7a : θ = 1 / du)
    (h7b : C Vu = θ * (1 / (β * dp) - (Ve - Vu))) (hcost : 0 < C Vu)
    (hpc : ConcaveOn ℝ (Set.Ici 0) p) (hdpf : ∀ b, 0 ≤ b → HasDerivAt p (dpf b) b)
    (hdpa : dpf a = dp) :
    Ve - Vu < 1 / (β * dp) ∧
      (∀ b, a < b → ui_searchObj u0 β Ve p Vu b < ui_searchObj u0 β Ve p Vu a) ∧
      (0 < a → ∃ b, 0 ≤ b ∧ b < a ∧ ui_searchObj u0 β Ve p Vu a < ui_searchObj u0 β Ve p Vu b) := by
  have hθ : 0 < θ := by rw [h7a]; exact one_div_pos.2 hdu
  have hlt : Ve - Vu < 1 / (β * dp) := by
    have : 0 < 1 / (β * dp) - (Ve - Vu) := by
      have := hcost
      rw [h7b] at this
      exact pos_of_mul_pos_right this hθ.le
    linarith
  have hneg : β * dp * (Ve - Vu) < 1 := by
    have hbd : 0 < β * dp := mul_pos hβ hdp
    have := mul_lt_mul_of_pos_left hlt hbd
    rwa [mul_one_div_cancel hbd.ne'] at this
  refine ⟨hlt, ?_, ?_⟩
  · intro b hab
    have htan := ui_concave_tangent hpc (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (by linarith))
      (hdpf a ha)
    rw [ui_searchObj_eq, ui_searchObj_eq]
    rw [hdpa] at htan
    have hk : 0 ≤ β * (Ve - Vu) := mul_nonneg hβ.le (by linarith)
    have h1 := mul_le_mul_of_nonneg_left htan hk
    nlinarith
  · intro hpos
    have hd := ui_searchObj_hasDerivAt (u0 := u0) (β := β) (Ve := Ve) (x := Vu) (hdpf a ha)
    rw [hdpa] at hd
    have hD : -1 + β * dp * (Ve - Vu) < 0 := by linarith
    have ht := hasDerivAt_iff_tendsto_slope.1 hd
    have hsub : 𝓝[<] a ≤ 𝓝[≠] a :=
      nhdsWithin_mono _ fun y hy => ne_of_lt (Set.mem_Iio.1 hy)
    have hev : ∀ᶠ y in 𝓝[<] a, slope (fun b => ui_searchObj u0 β Ve p Vu b) a y < 0 :=
      (ht.mono_left hsub).eventually (gt_mem_nhds hD)
    obtain ⟨y, hy, hya⟩ := (hev.and (Ioo_mem_nhdsLT hpos)).exists
    refine ⟨y, hya.1.le, hya.2, ?_⟩
    rw [slope_def_field, div_neg_iff] at hy
    rcases hy with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith [hya.2]
    · linarith

end LS.UnemploymentInsurance
