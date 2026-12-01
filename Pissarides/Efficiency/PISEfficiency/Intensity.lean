/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISEfficiency.Optimality
import PISEfficiency.ReturnToSearch
import PISSearchIntensity.Equilibrium

/-!
# §8.3: search intensity and job advertising

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §8.3, pp. 190–195.

The planner maximises `∫e^{−rt}((1 − u)p + u[z − σ(s)] − uθpc(a))dt` (8.24) subject to
`u̇ = λ(1 − u) − θq(s, a, θ)u` (8.25), with `q = m(su, av)/v = m(s/θ, a)` (8.26; Chapter 5's
`matching_q`). The book's costate is again minus the costate on `u`.

* `intensity_hamiltonian`, `eq_8_27_8_28`: the Euler conditions (8.27), (8.28) and (8.4) (with
  `c(a)`) are the derivatives of the Hamiltonian in `s`, `a` and `θ`, where
  `η = (s/θ)m₁/m` at `(s/θ, a)` (Chapter 5's (5.7)).
* `eq_8_31_8_32`: `(∂q/∂s)(s/q) = η` and `(∂q/∂a)(a/q) = 1 − η` (Euler's theorem).
* `eq_8_33`: (8.4) with `c(a)` gives `μ = e^{−rt}pc(a)/((1 − η)q)` — not the printed
  `c(a)/((1 − η)q)`; `intensity_printed_8_33`: the printed costate violates (8.4), and with it
  (8.27) does not give (8.34).
* `eq_8_34`, `eq_8_35`: the social conditions for intensity and advertising.
* `intensity_hosios`: given `a`, the social (8.34) and private (8.29) intensity conditions agree
  iff `β = η`.
* `intensity_advertising`: "the choice of job advertising is always efficient": with a strictly
  convex cost the private rule (8.30) and the social rule (8.35) have the same unique solution,
  for every `β`.
* `intensity_identity`, `intensity_max`: "search intensity is never too high": for every
  constant-returns matching function and convex search cost, the equilibrium return to search
  at any `β` is at most its value at the `β = η` equilibrium, and (strictly convex cost) so is
  the equilibrium intensity. The proof is the envelope argument of `rts_envelope` in
  `(s, θ)`, using the joint concavity of `(s, θ) ↦ m(s, aθ)`.

Departures: (8.28) prints `q_a(c, a, θ)` for `q_a(s, a, θ)` and (8.33) drops the factor
`e^{−rt}p` (`docs/corrections.md`). The ambiguous claims about unemployment (p. 193) are not
precise statements and are not formalised.
-/

namespace Pissarides.Efficiency

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (8.24)–(8.26), p. 191: the planner's Hamiltonian with search intensity `s` and
advertising `a`, in the book's sign convention:
`e^{−rt}[(1 − u)p + u(z − σ(s)) − uθpc(a)] − μ[λ(1 − u) − θq(s, a, θ)u]`. -/
noncomputable def intensity_hamiltonian (MF : DMMatchingFn) (σ c : ℝ → ℝ)
    (r p z lam t u s a θ μ : ℝ) : ℝ :=
  Real.exp (-r * t) * ((1 - u) * p + u * (z - σ s) - u * θ * p * c a) -
    μ * (lam * (1 - u) - θ * SearchIntensity.matching_q MF s a θ * u)

/-- Pissarides, (8.27), (8.28) and (8.4), pp. 191–192: with `m` differentiable at `(s/θ, a)`
(derivative `D`), `σ′(s) = σ_s` and `c′(a) = c′`, the Hamiltonian has
`∂H/∂s = −e^{−rt}σ_s u + μθq_s u` with `q_s = m₁/θ` (8.27),
`∂H/∂a = −e^{−rt}uθpc′ + μθq_a u` with `q_a = m₂` (8.28), and
`∂H/∂θ = −e^{−rt}pc(a)u + μu(1 − η)q` with `η = (s/θ)m₁/m` (the analogue of (8.4)). -/
theorem eq_8_27_8_28 (MF : DMMatchingFn) {σ c : ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    {r p z lam t u s a θ μ σs c' : ℝ} (hs : 0 < s) (ha : 0 < a) (hθ : 0 < θ)
    (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (s / θ, a)) (hσ : HasDerivAt σ σs s)
    (hc : HasDerivAt c c' a) :
    HasDerivAt (fun x ↦ intensity_hamiltonian MF σ c r p z lam t u x a θ μ)
        (-(Real.exp (-r * t) * σs * u) + μ * θ * (D (1, 0) / θ) * u) s ∧
      HasDerivAt (fun x ↦ intensity_hamiltonian MF σ c r p z lam t u s x θ μ)
        (-(Real.exp (-r * t) * u * θ * p * c') + μ * θ * D (0, 1) * u) a ∧
      HasDerivAt (fun x ↦ intensity_hamiltonian MF σ c r p z lam t u s a x μ)
        (-(Real.exp (-r * t) * p * c a * u) +
          μ * u * (1 - s / θ * D (1, 0) / MF.M (s / θ) a) *
            SearchIntensity.matching_q MF s a θ) θ := by
  set E := Real.exp (-r * t)
  have hM : 0 < MF.M (s / θ) a := MF.pos _ _ (div_pos hs hθ) ha
  have heul := optimality_euler MF (div_pos hs hθ) ha hD
  rw [optimality_clm_apply] at heul
  refine ⟨?_, ?_, ?_⟩
  · have hpath : HasDerivAt (fun x : ℝ ↦ (x / θ, a)) ((1 / θ, 0) : ℝ × ℝ) s :=
      ((hasDerivAt_id' s).div_const θ).prodMk (hasDerivAt_const s a)
    have hq0 := hD.comp_hasDerivAt s hpath
    have hq : HasDerivAt (fun x ↦ SearchIntensity.matching_q MF x a θ) (D (1 / θ, 0)) s := hq0
    rw [optimality_clm_apply] at hq
    have h1 : HasDerivAt (fun x ↦ (1 - u) * p + u * (z - σ x) - u * θ * p * c a)
        (-(u * σs)) s := by
      simpa using ((hσ.const_sub z).const_mul u).const_add ((1 - u) * p) |>.sub_const
        (u * θ * p * c a)
    have h2 : HasDerivAt (fun x ↦ lam * (1 - u) - θ * SearchIntensity.matching_q MF x a θ * u)
        (-(θ * (1 / θ * D (1, 0) + 0 * D (0, 1)) * u)) s := by
      simpa using ((hq.const_mul θ).mul_const u).const_sub (lam * (1 - u))
    have e : -(E * σs * u) + μ * θ * (D (1, 0) / θ) * u =
        E * -(u * σs) - μ * -(θ * (1 / θ * D (1, 0) + 0 * D (0, 1)) * u) := by
      field_simp
      ring
    rw [e]
    exact (h1.const_mul E).sub (h2.const_mul μ)
  · have hpath : HasDerivAt (fun x : ℝ ↦ (s / θ, x)) ((0, 1) : ℝ × ℝ) a :=
      (hasDerivAt_const a (s / θ)).prodMk (hasDerivAt_id' a)
    have hq0 := hD.comp_hasDerivAt a hpath
    have hq : HasDerivAt (fun x ↦ SearchIntensity.matching_q MF s x θ) (D (0, 1)) a := hq0
    have h1 : HasDerivAt (fun x ↦ (1 - u) * p + u * (z - σ s) - u * θ * p * c x)
        (-(u * θ * p * c')) a := by
      simpa using (hc.const_mul (u * θ * p)).const_sub ((1 - u) * p + u * (z - σ s))
    have h2 : HasDerivAt (fun x ↦ lam * (1 - u) - θ * SearchIntensity.matching_q MF s x θ * u)
        (-(θ * D (0, 1) * u)) a := by
      simpa using ((hq.const_mul θ).mul_const u).const_sub (lam * (1 - u))
    have e : -(E * u * θ * p * c') + μ * θ * D (0, 1) * u =
        E * -(u * θ * p * c') - μ * -(θ * D (0, 1) * u) := by ring
    rw [e]
    exact (h1.const_mul E).sub (h2.const_mul μ)
  · have hpath : HasDerivAt (fun x : ℝ ↦ (s / x, a)) ((-(s / θ ^ 2), 0) : ℝ × ℝ) θ := by
      have h := (hasDerivAt_inv hθ.ne').const_mul s
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const θ a)
      convert h using 1
      · funext x; simp [div_eq_mul_inv]
      · ring
    have hq0 := hD.comp_hasDerivAt θ hpath
    have hq : HasDerivAt (fun x ↦ SearchIntensity.matching_q MF s a x) (D (-(s / θ ^ 2), 0)) θ :=
      hq0
    rw [optimality_clm_apply] at hq
    have hθq := (hasDerivAt_id' θ).mul hq
    have h1 : HasDerivAt (fun x ↦ (1 - u) * p + u * (z - σ s) - u * x * p * c a)
        (-(u * 1 * p * c a)) θ := by
      simpa using ((((hasDerivAt_id' θ).const_mul u).mul_const p).mul_const (c a)).const_sub
        ((1 - u) * p + u * (z - σ s))
    have h2 : HasDerivAt
        (fun x ↦ lam * (1 - u) - x * SearchIntensity.matching_q MF s a x * u)
        (-((1 * SearchIntensity.matching_q MF s a θ +
          θ * (-(s / θ ^ 2) * D (1, 0) + 0 * D (0, 1))) * u)) θ :=
      (hθq.mul_const u).const_sub (lam * (1 - u))
    have hqdef : SearchIntensity.matching_q MF s a θ = MF.M (s / θ) a := rfl
    have e : -(E * p * c a * u) + μ * u * (1 - s / θ * D (1, 0) / MF.M (s / θ) a) *
        SearchIntensity.matching_q MF s a θ =
        E * -(u * 1 * p * c a) - μ * -((1 * SearchIntensity.matching_q MF s a θ +
          θ * (-(s / θ ^ 2) * D (1, 0) + 0 * D (0, 1))) * u) := by
      rw [hqdef]
      field_simp
      ring
    rw [e]
    exact (h1.const_mul E).sub (h2.const_mul μ)

/-- Pissarides, (8.31)–(8.32), p. 192: "we note from (8.26) that" the elasticities of
`q(s, a, θ) = m(s/θ, a)` are `(∂q/∂s)(s/q) = η` and `(∂q/∂a)(a/q) = 1 − η`, where
`η = (s/θ)m₁/m` at `(s/θ, a)` (Euler's theorem for the constant-returns `m`). -/
theorem eq_8_31_8_32 (MF : DMMatchingFn) {D : ℝ × ℝ →L[ℝ] ℝ} {s a θ : ℝ} (hs : 0 < s)
    (ha : 0 < a) (hθ : 0 < θ) (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (s / θ, a)) :
    let q := SearchIntensity.matching_q MF s a θ
    let η := s / θ * D (1, 0) / MF.M (s / θ) a
    HasDerivAt (fun x ↦ SearchIntensity.matching_q MF x a θ) (D (1, 0) / θ) s ∧
      D (1, 0) / θ * s / q = η ∧
      HasDerivAt (fun x ↦ SearchIntensity.matching_q MF s x θ) (D (0, 1)) a ∧
      D (0, 1) * a / q = 1 - η := by
  intro q η
  have hM : 0 < MF.M (s / θ) a := MF.pos _ _ (div_pos hs hθ) ha
  have hqdef : q = MF.M (s / θ) a := rfl
  have heul := optimality_euler MF (div_pos hs hθ) ha hD
  rw [optimality_clm_apply] at heul
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpath : HasDerivAt (fun x : ℝ ↦ (x / θ, a)) ((1 / θ, 0) : ℝ × ℝ) s :=
      ((hasDerivAt_id' s).div_const θ).prodMk (hasDerivAt_const s a)
    have h := hD.comp_hasDerivAt s hpath
    rw [optimality_clm_apply] at h
    have e : D (1, 0) / θ = 1 / θ * D (1, 0) + 0 * D (0, 1) := by ring
    rw [e]
    exact h
  · simp only [η, hqdef]
    ring
  · have h := hD.comp_hasDerivAt a ((hasDerivAt_const a (s / θ)).prodMk (hasDerivAt_id' a))
    exact h
  · simp only [η, hqdef]
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hM.ne']
    linarith

/-- Pissarides, (8.33), p. 192 (corrected): "(8.4) with `c(a)` replacing `c` implies"
`μ = e^{−rt}pc(a)/((1 − η)q)` (for `u, q > 0`, `η < 1`). The book prints `c(a)/((1 − η)q)`. -/
theorem eq_8_33 {E p ca u q η μ : ℝ} (hu : 0 < u) (hq : 0 < q) (hη : η < 1)
    (h84 : -(E * p * ca * u) + μ * u * (1 - η) * q = 0) :
    μ = E * p * ca / ((1 - η) * q) := by
  have h1η : 0 < 1 - η := by linarith
  rw [eq_div_iff (by positivity)]
  have h0 : u * (μ * ((1 - η) * q) - E * p * ca) = 0 := by linear_combination h84
  linarith [(mul_eq_zero.mp h0).resolve_left hu.ne']

/-- Pissarides, (8.33)–(8.34), p. 192: the printed costate `μ = c(a)/((1 − η)q)` is wrong. At
`t = 0` (`e^{−rt} = 1`), `p = 2`, `c(a) = 1`, `η = 1/2`, `q = 1`, `u = θ = s = 1` it violates
(8.4), and with `q_s = ηq/s` (8.31) the condition (8.27) then gives `σ_s = 1`, at which (8.34),
`−sσ_s + η/(1 − η)pc(a)θ = 0`, fails. -/
theorem intensity_printed_8_33 :
    let E : ℝ := Real.exp (-0 * 0)
    let p : ℝ := 2
    let ca : ℝ := 1
    let η : ℝ := 1 / 2
    let q : ℝ := 1
    let u : ℝ := 1
    let θ : ℝ := 1
    let s : ℝ := 1
    let μ : ℝ := ca / ((1 - η) * q)
    let σs : ℝ := 1
    (-(E * p * ca * u) + μ * u * (1 - η) * q ≠ 0) ∧
      -(E * σs * u) + μ * θ * (η * q / s) * u = 0 ∧
      -(s * σs) + η / (1 - η) * p * ca * θ ≠ 0 := by
  intro E p ca η q u θ s μ σs
  have hE : E = 1 := by simp [E]
  simp only [hE, p, ca, η, q, u, θ, s, μ, σs]
  norm_num

/-- Pissarides, (8.34), p. 192: substituting (8.31) and the (corrected) costate (8.33) into
(8.27) gives the social condition for search intensity, `−sσ_s + η/(1 − η)pc(a)θ = 0`. -/
theorem eq_8_34 {E p ca u q η μ σs qs s θ : ℝ} (hE : 0 < E) (hu : 0 < u) (hq : 0 < q)
    (hs : 0 < s) (hη : η < 1) (hμ : μ = E * p * ca / ((1 - η) * q))
    (h827 : -(E * σs * u) + μ * θ * qs * u = 0) (h831 : qs * s / q = η) :
    -(s * σs) + η / (1 - η) * p * ca * θ = 0 := by
  have h1η : 0 < 1 - η := by linarith
  have hqs : qs = η * q / s := by rw [← h831]; field_simp
  rw [hμ, hqs] at h827
  field_simp at h827 ⊢
  have h0 : E * u * (η * p * ca * θ - s * σs * (1 - η)) = 0 := by linear_combination h827
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (mul_pos hE hu).ne'
  · linarith

/-- Pissarides, (8.35), p. 192: substituting (8.32) and the costate (8.33) into (8.28) gives the
social condition for advertising, `c′(a)a/c(a) = 1`. -/
theorem eq_8_35 {E p ca c' u q η μ qa a θ : ℝ} (hE : 0 < E) (hp : 0 < p) (hu : 0 < u)
    (hq : 0 < q) (ha : 0 < a) (hθ : 0 < θ) (hca : 0 < ca) (hη : η < 1)
    (hμ : μ = E * p * ca / ((1 - η) * q))
    (h828 : -(E * u * θ * p * c') + μ * θ * qa * u = 0) (h832 : qa * a / q = 1 - η) :
    c' * a / ca = 1 := by
  have h1η : 0 < 1 - η := by linarith
  have hqa : qa = (1 - η) * q / a := by rw [← h832]; field_simp
  rw [hμ, hqa] at h828
  field_simp at h828
  rw [div_eq_one_iff_eq hca.ne']
  have h0 : E * u * θ * p * (ca - c' * a) = 0 := by linear_combination h828
  have hne : E * u * θ * p ≠ 0 := by positivity
  linarith [(mul_eq_zero.mp h0).resolve_left hne]

/-- Pissarides, p. 192: "Comparison with the private condition (8.29) shows that given `a`, the
condition that equalizes the social and private equilibrium is again (8.7)": if `(s, θ)`
satisfies the social condition (8.34), then it satisfies the private condition (8.29)
(Chapter 5's `equilibrium_sc`) iff `β = η` (for `pc(a)θ > 0`, `β, η < 1`). -/
theorem intensity_hosios {σs : ℝ → ℝ} {β η p ca s θ : ℝ} (hp : 0 < p) (hca : 0 < ca)
    (hθ : 0 < θ) (hβ1 : β < 1) (hη1 : η < 1)
    (h834 : -(s * σs s) + η / (1 - η) * p * ca * θ = 0) :
    SearchIntensity.equilibrium_sc σs β p ca s θ ↔ β = η := by
  unfold SearchIntensity.equilibrium_sc
  constructor
  · intro h
    have heq : β / (1 - β) * (p * ca * θ) = η / (1 - η) * (p * ca * θ) := by
      linear_combination -h - h834
    have hk := mul_right_cancel₀ (by positivity : p * ca * θ ≠ 0) heq
    have h1 : 0 < 1 - β := by linarith
    have h2 : 0 < 1 - η := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hk
    linarith
  · rintro rfl
    linarith

/-- Pissarides, pp. 192–193: "The choice of job advertising is always efficient, regardless of
the relation between `β` and `η`": with a strictly convex advertising cost, the private
advertising `a` (Chapter 5's (5.22)/(8.30)) and the planner's `a*` (8.35) coincide, at every
labour share. -/
theorem intensity_advertising {c c' : ℝ → ℝ} (hc : StrictConvexOn ℝ (Set.Ioi 0) c)
    (hd : ∀ x, 0 < x → HasDerivAt c (c' x) x) {a as : ℝ} (ha : 0 < a) (has : 0 < as)
    (hca : 0 < c a) (hcas : 0 < c as) (h830 : c' a * a / c a = 1)
    (h835 : c' as * as / c as = 1) : a = as := by
  rw [div_eq_one_iff_eq hca.ne'] at h830
  rw [div_eq_one_iff_eq hcas.ne'] at h835
  exact SearchIntensity.choice_adv_unique hc hd ha has h830 h835

/-- Pissarides, (8.29) and (8.11), p. 193 (with `z` replaced by `z − σ(s)`): on the equilibrium
block (5.28)–(5.29), the return to search `rU = z − σ(s) + β/(1 − β)pc(a)θ` satisfies
`(r + λ)rU = (r + λ)(z − σ(s)) + m(s, aθ)(p − rU) − (r + λ)pc(a)θ`. -/
theorem intensity_identity (MF : DMMatchingFn) {σ : ℝ → ℝ} {r lam β p z c a s θ : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hθ : 0 < θ) (hβ1 : β < 1)
    (hjc : SearchIntensity.equilibrium_jc σ β p z c r lam (SearchIntensity.matching_q MF s a θ)
      s θ) :
    (r + lam) * (z - σ s + β / (1 - β) * p * c * θ) = (r + lam) * (z - σ s) +
      MF.M s (a * θ) * (p - (z - σ s + β / (1 - β) * p * c * θ)) - (r + lam) * (p * c) * θ := by
  have h1 : 0 < 1 - β := by linarith
  have hq : 0 < SearchIntensity.matching_q MF s a θ := MF.pos _ _ (div_pos hs hθ) ha
  have h56 := SearchIntensity.eq_5_6 MF hs ha hθ
  unfold SearchIntensity.matching_qw at h56
  rw [h56]
  unfold SearchIntensity.equilibrium_jc at hjc
  generalize SearchIntensity.matching_q MF s a θ = q at *
  field_simp at hjc ⊢
  linear_combination (-θ) * hjc

/-- Pissarides, p. 193: "in equilibrium search intensity is never too high". Let `m` be any
constant-returns matching function, differentiable at `(s*, aθ*)` with derivative `D`, and
`η = s*m₁/m(s*, aθ*)` (Chapter 5's (5.7)); let the search cost `σ` be convex with derivative
`σ_s`. If `(s*, θ*)` is the equilibrium (5.28)–(5.29) at `β = η` and `(s, θ)` the equilibrium at
any `β < 1` (same advertising `a`), then `rU(β) ≤ rU(η)`, and if `σ_s` is strictly increasing,
`s ≤ s*`. -/
theorem intensity_max (MF : DMMatchingFn) {σ σs : ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    {r lam β p z c a s θ ss θs : ℝ} (hrl : 0 < r + lam) (hp : 0 < p) (hc : 0 < c) (ha : 0 < a)
    (hs : 0 < s) (hθ : 0 < θ) (hss : 0 < ss) (hθs : 0 < θs) (hβ1 : β < 1)
    (hσ : ConvexOn ℝ (Set.Ioi 0) σ) (hσd : ∀ x, 0 < x → HasDerivAt σ (σs x) x)
    (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (ss, a * θs))
    (hη1 : ss * D (1, 0) / MF.M ss (a * θs) < 1)
    (hsc : SearchIntensity.equilibrium_sc σs β p c s θ)
    (hjc : SearchIntensity.equilibrium_jc σ β p z c r lam (SearchIntensity.matching_q MF s a θ)
      s θ)
    (hscs : SearchIntensity.equilibrium_sc σs (ss * D (1, 0) / MF.M ss (a * θs)) p c ss θs)
    (hjcs : SearchIntensity.equilibrium_jc σ (ss * D (1, 0) / MF.M ss (a * θs)) p z c r lam
      (SearchIntensity.matching_q MF ss a θs) ss θs) :
    z - σ s + β / (1 - β) * p * c * θ ≤
        z - σ ss + (ss * D (1, 0) / MF.M ss (a * θs)) /
          (1 - ss * D (1, 0) / MF.M ss (a * θs)) * p * c * θs ∧
      (StrictMonoOn σs (Set.Ioi 0) → s ≤ ss) := by
  set η := ss * D (1, 0) / MF.M ss (a * θs) with hηdef
  set K := r + lam with hK
  set y := z - σ s + β / (1 - β) * p * c * θ with hy
  set ys := z - σ ss + η / (1 - η) * p * c * θs with hys
  have haθs : 0 < a * θs := mul_pos ha hθs
  have hMs : 0 < MF.M ss (a * θs) := MF.pos _ _ hss haθs
  have h1η : 0 < 1 - η := by linarith
  have heul := optimality_euler MF hss haθs hD
  rw [optimality_clm_apply] at heul
  have hid := intensity_identity MF hs ha hθ hβ1 hjc
  have hids := intensity_identity MF hss ha hθs hη1 hjcs
  rw [← hy] at hid
  rw [← hys] at hids
  -- the first-order conditions at the efficient point
  have hD10 : D (1, 0) * ss = η * MF.M ss (a * θs) := by
    simp only [hηdef]; field_simp
  have hD01 : D (0, 1) * (a * θs) = (1 - η) * MF.M ss (a * θs) := by linarith
  have hX : K * (η / (1 - η) * p * c * θs) = MF.M ss (a * θs) * (p - ys) - K * (p * c) * θs := by
    linear_combination hids - K * hys
  have hX2 : K * (η * (p * c * θs)) =
      (1 - η) * (MF.M ss (a * θs) * (p - ys) - K * (p * c) * θs) := by
    rw [← hX]; field_simp
  have hjc' : (1 - η) * (p - ys) * MF.M ss (a * θs) = K * (p * c) * θs := by
    linear_combination (-1 : ℝ) * hX2
  have hpy : 0 < p - ys := by
    have h0 : 0 < (1 - η) * (p - ys) * MF.M ss (a * θs) := by rw [hjc']; positivity
    have h01 : 0 < (1 - η) * MF.M ss (a * θs) := mul_pos h1η hMs
    nlinarith
  have hfocθ : D (0, 1) * a * (p - ys) = K * (p * c) := by
    have : D (0, 1) * a * (p - ys) * θs = K * (p * c) * θs := by
      linear_combination (p - ys) * hD01 + hjc'
    exact mul_right_cancel₀ hθs.ne' this
  have hfocs : D (1, 0) * (p - ys) = K * σs ss := by
    unfold SearchIntensity.equilibrium_sc at hscs
    have hscs' : ss * σs ss * (1 - η) = η * (p * c * θs) := by rw [hscs]; field_simp
    have e1 : (1 - η) * ss * (D (1, 0) * (p - ys) - K * σs ss) = 0 := by
      linear_combination (1 - η) * (p - ys) * hD10 + η * hjc' - K * hscs'
    have e2 := (mul_eq_zero.mp e1).resolve_left (mul_pos h1η hss).ne'
    linarith
  -- the envelope argument in `(s, θ)`
  set hh : ℝ → ℝ × ℝ → ℝ := fun b w ↦
    K * (z - σ w.1) + MF.M w.1 (a * w.2) * (p - b) - K * (p * c) * w.2 with hhdef
  have hk : StrictMono fun b : ℝ ↦ K * b := fun b b' hb ↦ mul_lt_mul_of_pos_left hb hrl
  have hM : 0 < MF.M s (a * θ) := MF.pos _ _ hs (mul_pos ha hθ)
  have hanti : ∀ b b' : ℝ, b ≤ b' → hh b' (s, θ) ≤ hh b (s, θ) := by
    intro b b' hb
    simp only [hhdef]
    nlinarith
  have hmax : hh ys (s, θ) ≤ hh ys (ss, θs) := by
    simp only [hhdef]
    have hsup := optimality_support MF.concave (a := (ss, a * θs)) (b := (s, a * θ))
      ⟨hss, haθs⟩ ⟨hs, mul_pos ha hθ⟩ hD
    have e : ((s, a * θ) : ℝ × ℝ) - (ss, a * θs) = (s - ss, a * (θ - θs)) := by
      ext <;> simp; ring
    rw [e, optimality_clm_apply] at hsup
    have htan := SearchIntensity.choice_tangent hσ hss hs (hσd ss hss)
    have h1 := mul_le_mul_of_nonneg_right hsup hpy.le
    have h2 := mul_le_mul_of_nonneg_left htan hrl.le
    have f1 := congrArg (· * (s - ss)) hfocs
    have f2 := congrArg (· * (θ - θs)) hfocθ
    linarith
  have heq : K * y = hh y (s, θ) := by simp only [hhdef]; linarith
  have hstar : K * ys = hh ys (ss, θs) := by simp only [hhdef]; linarith
  obtain ⟨hyle, -⟩ := rts_envelope hk hanti hmax hstar heq
  refine ⟨hyle, fun hmono ↦ ?_⟩
  by_contra hlt'
  have hlt := not_le.mp hlt'
  unfold SearchIntensity.equilibrium_sc at hsc hscs
  have hσlt := hmono hss hs hlt
  have htan := SearchIntensity.choice_tangent hσ hs hss (hσd s hs)
  have hy' : y = z - σ s + s * σs s := by rw [hy, hsc]
  have hys' : ys = z - σ ss + ss * σs ss := by rw [hys, hscs]
  have hprod := mul_pos hss (sub_pos.mpr hσlt)
  have : ys < y := by
    rw [hy', hys']
    linarith
  linarith

end Pissarides.Efficiency
