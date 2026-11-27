/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncentivesInsurance.ClosedForm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Order.Monotone.Basic

/-!
# The recursive formulation with one-sided commitment (LS §21.3.2)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.3.2, pp. 877–883.

The moneylender's Bellman equation (21.3.4) maximises `Σₛ Πₛ [(yₛ − cₛ) + βP(wₛ)]` subject to
promise keeping (21.3.5), the participation constraints (21.3.6) and the bounds (21.3.7)–(21.3.8).
This module states the one-step problem and its Lagrangian (21.3.9) and proves:
* the first-order conditions (21.3.10)–(21.3.11) as derivatives of the Lagrangian, and their
  consequences (21.3.12)–(21.3.13);
* the binding case: `wₛ > v`, `cₛ < yₛ`, and amnesia (21.3.14)–(21.3.16) (the solution of
  (21.3.14)–(21.3.15) is unique, hence a function of `yₛ` alone);
* the slack case (21.3.17): `wₛ = v`, `cₛ = g₂(v)`;
* the optimal policy (21.3.18)–(21.3.19): `c = max{g₁(y), g₂(v)}`, `w = max{ℓ₁(y), v}`;
* the cutoff (21.3.20): `ȳ(v)` is increasing and the participation constraint is slack below it;
* sufficiency: a feasible plan satisfying the first-order and complementary slackness conditions,
  with `u` and `P` concave (supergradients), solves the one-step problem.

The book "proceeds under the assumption that `P` is differentiable"; here differentiability and
strict concavity of `P` enter as hypotheses on the derivative `dP` (`StrictAnti dP`, `dP < 0`).
Miao's Markov counterparts are `Miao.RecursiveContracts.lc_binding_case`, `lc_slack_case` and
`lc_optimal_contract`; the statements here are in Ljungqvist and Sargent's i.i.d. timing.
-/

namespace LS.IncentivesInsurance

open Finset

/-- LS, (21.3.5), p. 878: promise keeping `Σₛ Πₛ [u(cₛ) + βwₛ] ≥ v`. -/
def rc_PK (β : ℝ) (p : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) (v : ℝ) (c w : ℕ → ℝ) : Prop :=
  v ≤ ∑ s ∈ Ioc 0 S, p s * (u (c s) + β * w s)

/-- LS, (21.3.6), p. 878: the participation constraints `u(cₛ) + βwₛ ≥ u(yₛ) + βv_aut`. -/
def rc_PC (β : ℝ) (y : ℕ → ℝ) (u : ℝ → ℝ) (vaut : ℝ) (S : ℕ) (c w : ℕ → ℝ) : Prop :=
  ∀ s ∈ Ioc 0 S, u (y s) + β * vaut ≤ u (c s) + β * w s

/-- LS, (21.3.7)–(21.3.8), p. 878: `cₛ ∈ [c_min, c_max]`, `wₛ ∈ [v_aut, v̄]`. -/
def rc_bounds (cmin cmax vaut vbar : ℝ) (S : ℕ) (c w : ℕ → ℝ) : Prop :=
  ∀ s ∈ Ioc 0 S, c s ∈ Set.Icc cmin cmax ∧ w s ∈ Set.Icc vaut vbar

/-- The constraint set of (21.3.4): (21.3.5)–(21.3.8). -/
def rc_feasible (β : ℝ) (p y : ℕ → ℝ) (u : ℝ → ℝ) (cmin cmax vaut vbar : ℝ) (S : ℕ) (v : ℝ)
    (c w : ℕ → ℝ) : Prop :=
  rc_PK β p u S v c w ∧ rc_PC β y u vaut S c w ∧ rc_bounds cmin cmax vaut vbar S c w

/-- LS, (21.3.4), p. 878: the objective `Σₛ Πₛ [(yₛ − cₛ) + βP(wₛ)]`. -/
def rc_obj (β : ℝ) (p y : ℕ → ℝ) (P : ℝ → ℝ) (S : ℕ) (c w : ℕ → ℝ) : ℝ :=
  ∑ s ∈ Ioc 0 S, p s * ((y s - c s) + β * P (w s))

/-- LS, (21.3.9), p. 879: the Lagrangian. -/
def rc_lagr (β : ℝ) (p y : ℕ → ℝ) (u P : ℝ → ℝ) (vaut : ℝ) (S : ℕ) (v μ : ℝ) (lam c w : ℕ → ℝ) :
    ℝ :=
  rc_obj β p y P S c w + μ * (∑ s ∈ Ioc 0 S, p s * (u (c s) + β * w s) - v) +
    ∑ s ∈ Ioc 0 S, lam s * (u (c s) + β * w s - (u (y s) + β * vaut))

/-- The Lagrangian is separable: `L = Σₛ ℓₛ(cₛ, wₛ) − μv − Σₛ λₛ [u(yₛ) + βv_aut]` with
`ℓₛ(c, w) = Πₛ (yₛ − c) + Πₛ βP(w) + (λₛ + μΠₛ)(u(c) + βw)`. -/
theorem rc_lagr_eq (β : ℝ) (p y : ℕ → ℝ) (u P : ℝ → ℝ) (vaut : ℝ) (S : ℕ) (v μ : ℝ)
    (lam c w : ℕ → ℝ) :
    rc_lagr β p y u P vaut S v μ lam c w = ∑ s ∈ Ioc 0 S, (p s * (y s - c s) +
      p s * β * P (w s) + (lam s + μ * p s) * (u (c s) + β * w s)) - μ * v -
        ∑ s ∈ Ioc 0 S, lam s * (u (y s) + β * vaut) := by
  have h1 : ∑ s ∈ Ioc 0 S, (p s * (y s - c s) + p s * β * P (w s) +
      (lam s + μ * p s) * (u (c s) + β * w s)) =
      ∑ s ∈ Ioc 0 S, p s * ((y s - c s) + β * P (w s)) +
      μ * ∑ s ∈ Ioc 0 S, p s * (u (c s) + β * w s) +
      ∑ s ∈ Ioc 0 S, lam s * (u (c s) + β * w s) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  have h2 : ∑ s ∈ Ioc 0 S, lam s * (u (c s) + β * w s - (u (y s) + β * vaut)) =
      ∑ s ∈ Ioc 0 S, lam s * (u (c s) + β * w s) - ∑ s ∈ Ioc 0 S, lam s * (u (y s) + β * vaut) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  unfold rc_lagr rc_obj
  rw [h1, h2]
  ring

/-- LS, (21.3.10), p. 879: the derivative of the Lagrangian's `s`-th term in `cₛ` is
`−Πₛ + (λₛ + μΠₛ) u'(cₛ)`; it vanishes iff `(λₛ + μΠₛ) u'(cₛ) = Πₛ`. -/
theorem eq_21_3_10 {u : ℝ → ℝ} {c du : ℝ} (hu : HasDerivAt u du c) (ps ys m : ℝ) :
    HasDerivAt (fun x => ps * (ys - x) + m * u x) (-ps + m * du) c ∧
      (-ps + m * du = 0 ↔ m * du = ps) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  have h1 := ((hasDerivAt_id c).const_sub ys).const_mul ps
  exact (h1.add (hu.const_mul m)).congr_deriv (by ring)

/-- LS, (21.3.11), p. 879: the derivative in `wₛ` is `βΠₛP'(wₛ) + β(λₛ + μΠₛ)`; it vanishes
iff `λₛ + μΠₛ = −ΠₛP'(wₛ)` (for `β ≠ 0`). -/
theorem eq_21_3_11 {P : ℝ → ℝ} {w dP : ℝ} (hP : HasDerivAt P dP w) {β : ℝ} (hβ : β ≠ 0)
    (ps m : ℝ) :
    HasDerivAt (fun x => ps * β * P x + m * (β * x)) (ps * β * dP + m * β) w ∧
      (ps * β * dP + m * β = 0 ↔ m = -(ps * dP)) := by
  refine ⟨?_, ?_⟩
  · exact ((hP.const_mul (ps * β)).add
      (((hasDerivAt_id w).const_mul β).const_mul m)).congr_deriv (by ring)
  · constructor
    · intro h
      have : β * (m + ps * dP) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hβ
      · linarith
    · intro h; rw [h]; ring

/-- LS, (21.3.12), p. 879: (21.3.10) and (21.3.11) imply `u'(cₛ) = −P'(wₛ)⁻¹`. -/
theorem eq_21_3_12 {ps lam μ du dPw : ℝ} (hps : 0 < ps) (h10 : (lam + μ * ps) * du = ps)
    (h11 : lam + μ * ps = -(ps * dPw)) : du = -dPw⁻¹ := by
  rw [h11] at h10
  have hdPw : dPw ≠ 0 := by
    rintro rfl
    simp at h10
    linarith
  field_simp
  have : ps * (dPw * du + 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

/-- LS, (21.3.13), p. 879: with the envelope condition `P'(v) = −μ`, (21.3.11) reads
`P'(wₛ) = P'(v) − λₛ/Πₛ`. -/
theorem eq_21_3_13 {ps lam μ dPv dPw : ℝ} (hps : 0 < ps) (henv : dPv = -μ)
    (h11 : lam + μ * ps = -(ps * dPw)) : dPw = dPv - lam / ps := by
  rw [henv]
  field_simp
  linarith

/-- LS, p. 880, "States where `λₛ > 0`": with `P` strictly concave (`P'` strictly decreasing),
`P'(wₛ) < P'(v)` gives `wₛ > v`; the binding participation constraint and `v ≥ v_aut` then
give `cₛ < yₛ`. -/
theorem rc_binding {ps lam : ℝ} (hps : 0 < ps) (hlam : 0 < lam) {dP : ℝ → ℝ}
    (hdP : StrictAnti dP) {v ws : ℝ} (h13 : dP ws = dP v - lam / ps) {β : ℝ} (hβ : 0 < β)
    {u : ℝ → ℝ} (hu : StrictMono u) {cs ys vaut : ℝ} (hv : vaut ≤ v)
    (hbind : u cs + β * ws = u ys + β * vaut) : v < ws ∧ cs < ys := by
  have hlt : dP ws < dP v := by
    have := div_pos hlam hps
    linarith
  have hvw : v < ws := by
    rcases lt_or_ge v ws with h | h
    · exact h
    · rcases h.lt_or_eq with h' | h'
      · exact absurd (hdP h') (not_lt.mpr hlt.le)
      · rw [h'] at hlt; exact absurd hlt (lt_irrefl _)
  refine ⟨hvw, ?_⟩
  have : u cs < u ys := by nlinarith
  exact hu.lt_iff_lt.mp this

/-- Along the expansion path `u'(c) = −P'(w)⁻¹`, consumption increases strictly with `w`
(`u'` and `P'` strictly decreasing, `P' < 0`). -/
theorem rc_expansion_mono {du dP : ℝ → ℝ} {D : Set ℝ} (hdu : StrictAntiOn du D)
    (hdP : StrictAnti dP) (hneg : ∀ w, dP w < 0) {c₁ c₂ w₁ w₂ : ℝ} (hc₁ : c₁ ∈ D)
    (hc₂ : c₂ ∈ D) (h₁ : du c₁ = -(dP w₁)⁻¹) (h₂ : du c₂ = -(dP w₂)⁻¹) (hw : w₁ < w₂) :
    c₁ < c₂ := by
  have hd : dP w₂ < dP w₁ := hdP hw
  have hinv : -(dP w₂)⁻¹ < -(dP w₁)⁻¹ := by
    rw [neg_lt_neg_iff]
    have h1 := hneg w₁
    have h2 := hneg w₂
    rw [inv_lt_inv_of_neg h1 h2]
    exact hd
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with h | h
  · have := hdu hc₂ hc₁ h
    rw [h₁, h₂] at this
    linarith
  · rw [h] at h₂
    rw [h₂] at h₁
    linarith

/-- LS, (21.3.14)–(21.3.16), p. 881, amnesia: the system `u(c) + βw = u(yₛ) + βv_aut`,
`u'(c) = −P'(w)⁻¹` has at most one solution, so it defines `c = g₁(yₛ)`, `w = ℓ₁(yₛ)`
independently of the promised value `v`. -/
theorem eq_21_3_16 {β : ℝ} (hβ : 0 < β) {u du dP : ℝ → ℝ} {D : Set ℝ} (hu : StrictMono u)
    (hdu : StrictAntiOn du D) (hdP : StrictAnti dP) (hneg : ∀ w, dP w < 0) {ys vaut : ℝ}
    {c c' w w' : ℝ} (hc : c ∈ D) (hc' : c' ∈ D)
    (h14 : u c + β * w = u ys + β * vaut) (h15 : du c = -(dP w)⁻¹)
    (h14' : u c' + β * w' = u ys + β * vaut) (h15' : du c' = -(dP w')⁻¹) :
    c = c' ∧ w = w' := by
  have key : ∀ {a a' b b'}, a ∈ D → a' ∈ D → u a + β * b = u ys + β * vaut →
      du a = -(dP b)⁻¹ → u a' + β * b' = u ys + β * vaut → du a' = -(dP b')⁻¹ → ¬ b < b' := by
    intro a a' b b' ha ha' e1 e2 e3 e4 hlt
    have := rc_expansion_mono hdu hdP hneg ha ha' e2 e4 hlt
    have := hu this
    nlinarith
  have hw : w = w' := by
    rcases lt_trichotomy w w' with h | h | h
    · exact absurd h (key hc hc' h14 h15 h14' h15')
    · exact h
    · exact absurd h (key hc' hc h14' h15' h14 h15)
  refine ⟨?_, hw⟩
  rw [hw] at h14
  exact hu.injective (by linarith)

/-- LS, (21.3.17), p. 881, "States where `λₛ = 0`": then `P'(wₛ) = P'(v)`, so `wₛ = v`, and
`u'(cₛ) = −P'(v)⁻¹`, i.e. `cₛ = g₂(v)` depends on `v` but not on `yₛ`. -/
theorem eq_21_3_17 {ps : ℝ} {dP : ℝ → ℝ} (hdP : StrictAnti dP) {v ws du : ℝ}
    (h13 : dP ws = dP v - 0 / ps) (h12 : du = -(dP ws)⁻¹) : ws = v ∧ du = -(dP v)⁻¹ := by
  rw [zero_div, sub_zero] at h13
  have := hdP.injective h13
  exact ⟨this, by rw [h12, this]⟩

/-- LS, (21.3.18)–(21.3.19), p. 882: the optimal policy. Let `(cₛ, wₛ)` satisfy the participation
constraint, the first-order conditions (21.3.12)–(21.3.13) with `λₛ ≥ 0` and complementary
slackness; let `(g₁, ℓ₁)` solve (21.3.14)–(21.3.15) and `g₂(v)` solve `u'(g₂(v)) = −P'(v)⁻¹`.
Then `cₛ = max{g₁(yₛ), g₂(v)}` and `wₛ = max{ℓ₁(yₛ), v}`. -/
theorem eq_21_3_18_19 {β : ℝ} (hβ : 0 < β) {u du dP : ℝ → ℝ} {D : Set ℝ} (hu : StrictMono u)
    (hdu : StrictAntiOn du D) (hdP : StrictAnti dP) (hneg : ∀ w, dP w < 0) {ys vaut v : ℝ}
    {ps lam cs ws g1 l1 g2 : ℝ} (hps : 0 < ps) (hlam : 0 ≤ lam) (hcs : cs ∈ D) (hg1 : g1 ∈ D)
    (hg2 : g2 ∈ D) (hv : vaut ≤ v)
    (hPC : u ys + β * vaut ≤ u cs + β * ws)
    (hCS : lam * (u cs + β * ws - (u ys + β * vaut)) = 0)
    (h12 : du cs = -(dP ws)⁻¹) (h13 : dP ws = dP v - lam / ps)
    (h14 : u g1 + β * l1 = u ys + β * vaut) (h15 : du g1 = -(dP l1)⁻¹)
    (hg2v : du g2 = -(dP v)⁻¹) :
    cs = max g1 g2 ∧ ws = max l1 v := by
  rcases hlam.lt_or_eq with hpos | hzero
  · have hbind : u cs + β * ws = u ys + β * vaut := by
      rcases mul_eq_zero.mp hCS with h | h
      · linarith
      · linarith
    have hvw := (rc_binding hps hpos hdP h13 hβ hu hv hbind).1
    obtain ⟨hc, hw⟩ := eq_21_3_16 hβ hu hdu hdP hneg hcs hg1 hbind h12 h14 h15
    have hgc : g2 < cs := rc_expansion_mono hdu hdP hneg hg2 hcs hg2v h12 hvw
    rw [← hc, ← hw]
    exact ⟨(max_eq_left hgc.le).symm, (max_eq_left hvw.le).symm⟩
  · rw [← hzero] at h13
    obtain ⟨hwv, hdc⟩ := eq_21_3_17 hdP h13 h12
    have hcg : cs = g2 := hdu.injOn hcs hg2 (by rw [hdc, hg2v])
    have hl1 : l1 ≤ v := by
      by_contra hlt
      push Not at hlt
      have hgt : g2 < g1 := rc_expansion_mono hdu hdP hneg hg2 hg1 hg2v h15 hlt
      have := hu hgt
      rw [hcg, hwv] at hPC
      nlinarith
    have hg12 : g1 ≤ g2 := by
      rcases hl1.lt_or_eq with h | h
      · exact (rc_expansion_mono hdu hdP hneg hg1 hg2 h15 hg2v h).le
      · rw [h] at h15
        exact (hdu.injOn hg1 hg2 (by rw [h15, hg2v])).le
    rw [hcg, hwv]
    exact ⟨(max_eq_right hg12).symm, (max_eq_right hl1).symm⟩

/-- LS, (21.3.20), p. 882: the cutoff `ȳ(v)` defined by `u(ȳ(v)) = u(g₂(v)) + β(v − v_aut)` is
strictly increasing in `v`; and if `yₛ < ȳ(v)` the slack allocation `(g₂(v), v)` satisfies the
participation constraint strictly, so the constraint binds only for `yₛ ≥ ȳ(v)`. -/
theorem eq_21_3_20 {β : ℝ} (hβ : 0 < β) {u du dP : ℝ → ℝ} {D : Set ℝ} (hu : StrictMono u)
    (hdu : StrictAntiOn du D) (hdP : StrictAnti dP) (hneg : ∀ w, dP w < 0) {vaut : ℝ}
    {g2 ybar : ℝ → ℝ} (hg2D : ∀ v, g2 v ∈ D) (hg2 : ∀ v, du (g2 v) = -(dP v)⁻¹)
    (hybar : ∀ v, u (ybar v) = u (g2 v) + β * (v - vaut)) :
    StrictMono ybar ∧ ∀ v ys, ys < ybar v → u ys + β * vaut < u (g2 v) + β * v := by
  refine ⟨fun v v' h => ?_, fun v ys h => ?_⟩
  · have hg := rc_expansion_mono hdu hdP hneg (hg2D v) (hg2D v') (hg2 v) (hg2 v') h
    have h1 := hu hg
    have : u (ybar v) < u (ybar v') := by rw [hybar, hybar]; nlinarith
    exact hu.lt_iff_lt.mp this
  · have := hu h
    rw [hybar] at this
    linarith

/-- LS, p. 879, sufficiency of the first-order conditions: if `u` and `P`
have supergradients `u'ₛ`, `P'ₛ` at `c*ₛ`, `w*ₛ` (concavity), and there are multipliers `μ ≥ 0`,
`λₛ ≥ 0` satisfying (21.3.10)–(21.3.11) and complementary slackness, then no plan in the
constraint set (21.3.5)–(21.3.8) does better than `(c*, w*)`; a feasible such `(c*, w*)`
therefore attains the maximum on the right side of (21.3.4). -/
theorem rc_sufficiency {β : ℝ} (hβ : 0 ≤ β) {p y : ℕ → ℝ} {u P : ℝ → ℝ}
    {cmin cmax vaut vbar : ℝ} {S : ℕ} {v μ : ℝ} {lam c w du dP : ℕ → ℝ}
    (hp : ∀ s ∈ Ioc 0 S, 0 ≤ p s) (hμ : 0 ≤ μ) (hlam : ∀ s ∈ Ioc 0 S, 0 ≤ lam s)
    (hu : ∀ s ∈ Ioc 0 S, ∀ x ∈ Set.Icc cmin cmax, u x ≤ u (c s) + du s * (x - c s))
    (hP : ∀ s ∈ Ioc 0 S, ∀ x ∈ Set.Icc vaut vbar, P x ≤ P (w s) + dP s * (x - w s))
    (h10 : ∀ s ∈ Ioc 0 S, (lam s + μ * p s) * du s = p s)
    (h11 : ∀ s ∈ Ioc 0 S, lam s + μ * p s = -(p s * dP s))
    (hCSμ : μ * (∑ s ∈ Ioc 0 S, p s * (u (c s) + β * w s) - v) = 0)
    (hCSl : ∀ s ∈ Ioc 0 S, lam s * (u (c s) + β * w s - (u (y s) + β * vaut)) = 0)
    {c' w' : ℕ → ℝ} (hfeas' : rc_feasible β p y u cmin cmax vaut vbar S v c' w') :
    rc_obj β p y P S c' w' ≤ rc_obj β p y P S c w := by
  obtain ⟨hPK', hPC', hb'⟩ := hfeas'
  have h1 : rc_obj β p y P S c' w' ≤ rc_lagr β p y u P vaut S v μ lam c' w' := by
    unfold rc_lagr
    have ha : 0 ≤ ∑ s ∈ Ioc 0 S, lam s * (u (c' s) + β * w' s - (u (y s) + β * vaut)) :=
      sum_nonneg fun s hs => mul_nonneg (hlam s hs) (by linarith [hPC' s hs])
    have hb : 0 ≤ μ * (∑ s ∈ Ioc 0 S, p s * (u (c' s) + β * w' s) - v) :=
      mul_nonneg hμ (by unfold rc_PK at hPK'; linarith)
    linarith
  have h2 : rc_lagr β p y u P vaut S v μ lam c w = rc_obj β p y P S c w := by
    unfold rc_lagr
    rw [hCSμ, sum_eq_zero hCSl]
    ring
  have h3 : rc_lagr β p y u P vaut S v μ lam c' w' ≤ rc_lagr β p y u P vaut S v μ lam c w := by
    rw [rc_lagr_eq, rc_lagr_eq]
    have := sum_le_sum fun s (hs : s ∈ Ioc 0 S) => show
        p s * (y s - c' s) + p s * β * P (w' s) + (lam s + μ * p s) * (u (c' s) + β * w' s) ≤
          p s * (y s - c s) + p s * β * P (w s) + (lam s + μ * p s) * (u (c s) + β * w s) by
      have hm : 0 ≤ lam s + μ * p s := add_nonneg (hlam s hs) (mul_nonneg hμ (hp s hs))
      have hus := mul_le_mul_of_nonneg_left (hu s hs (c' s) (hb' s hs).1) hm
      have hPs := mul_le_mul_of_nonneg_left (hP s hs (w' s) (hb' s hs).2)
        (mul_nonneg (hp s hs) hβ)
      have e10 := h10 s hs
      have e11 := h11 s hs
      have key : p s * (y s - c s) + p s * β * P (w s) + (lam s + μ * p s) * (u (c s) + β * w s) -
          (p s * (y s - c' s) + p s * β * (P (w s) + dP s * (w' s - w s)) +
            (lam s + μ * p s) * (u (c s) + du s * (c' s - c s)) +
              (lam s + μ * p s) * (β * w' s)) = 0 := by
        linear_combination (-(c' s - c s)) * e10 + (-(β * (w' s - w s))) * e11
      nlinarith [hus, hPs, key]
    linarith
  linarith

end LS.IncentivesInsurance
