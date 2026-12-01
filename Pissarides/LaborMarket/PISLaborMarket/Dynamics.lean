/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISLaborMarket.Capital
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# §1.7: out-of-steady-state dynamics

Pissarides, §1.7, pp. 26–33. Out of the steady state the asset values are functions of time and
the arbitrage equations carry capital gains `V̇`, `J̇`, `U̇`, `Ẇ` (1.33)–(1.38). All results are
proved with Mathlib's `HasDerivAt` on `t ≥ 0`.

* `eq_1_35`, `eq_1_36`: free entry at all times (`V = V̇ = 0`) gives `J = pc/q(θ)` (1.35), and
  (1.34) is `J̇ = (r + λ)J − (p − w)` (1.36).
* `eq_1_20_dynamic`: if the sharing rule (1.17) holds at every date (so also "in rates of
  change"), the arbitrage equations (1.34), (1.37), (1.38) give the wage equation (1.20) out of
  the steady state.
* `dynamics_J_unstable`: with a constant wage every solution of (1.36) is
  `J* + (J(0) − J*)e^{(r+λ)t}`: "all differential equations for asset values are unstable".
* `dynamics_thetaDot`, `dynamics_thetaDot_sign`: substituting (1.35) and (1.20) into (1.36)
  gives `θ̇ = θq(θ)[(r + λ)pc/q(θ) − (1 − β)(p − z) + βpcθ]/(pcη(θ))`, an equation in `θ` alone;
  `θ̇ > 0` iff `θ > θ*`: it is unstable.
* `dynamics_instability`: along any path satisfying (1.35), (1.36) and (1.20),
  `|J(t) − J*| ≥ |J(t₀) − J*|e^{(r+λ)(t−t₀)}`; `eq_1_35_36_unique`: hence the only path with
  bounded tightness is `θ(t) = θ*` (and `w(t) = w*`) for all `t ≥ 0`, "`J̇ = θ̇ = 0`": tightness
  and wages jump to the steady state at once (pp. 28–29); `eq_1_35_36_steady` shows that this
  path does solve the equations.
* `eq_1_39`: the linearisation of `(u̇, θ̇)` at the steady state has the sign pattern
  `(−, −; 0, +)` (1.39), computed as derivatives (`dynamics_cd_derivative`: its hypotheses hold
  for Cobb–Douglas matching); `dynamics_saddle_det`: its determinant is negative and its
  eigenvalues are its diagonal entries, one negative and one positive.
* `dynamics_saddle_path`: from any initial unemployment `u(0)` the unique path with bounded
  tightness has `θ ≡ θ*` and `u(t) = u* + (u(0) − u*)e^{−(λ+θ*q(θ*))t}`, converging to `u*`; the
  saddle path is the `θ`-stationary (Figure 1.3), and `dynamics_saddle_path_exists` shows it is a
  solution.
* `dynamics_vacancies`, `dynamics_ratio`: along it vacancies `v = θ*u` move in the same direction
  as unemployment (Figure 1.4), and pairwise matching alone keeps `v/u` constant only if `θ* = 1`
  (p. 31).
* `dynamics_loop`: after a rise in `p` (with `z > 0`) `θ` and `w` jump up, vacancies jump from `A`
  to `B` above the new steady state `C` and then fall with unemployment to `C`; after the fall
  back they jump down to `D` and rise to `A`: the anticlockwise loop of Figure 1.5 (p. 32).

Departure: "the only rational-expectations solution" is formalised as "the only solution with
bounded tightness"; the linearisation (1.39) assumes `q` continuously differentiable at `θ*`.
-/

namespace Pissarides.LaborMarket

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (1.33) and (1.35), p. 28: if `V(t) = 0` for all `t` (free entry out of the steady
state) then `V̇ = 0` and the arbitrage equation `rV = −pc + V̇ + q(θ)(J − V)` gives
`J = pc/q(θ)`. -/
theorem eq_1_35 {V : ℝ → ℝ} {r p c qθ J Vd t : ℝ} (hV : ∀ s, V s = 0) (hVd : HasDerivAt V Vd t)
    (hq : 0 < qθ) (h33 : r * V t = -(p * c) + Vd + qθ * (J - V t)) : J = p * c / qθ := by
  have hV' : V = fun _ => 0 := funext hV
  have h0 : Vd = 0 := by
    rw [hV'] at hVd
    exact hVd.unique (hasDerivAt_const t 0)
  rw [hV t, h0] at h33
  rw [eq_div_iff hq.ne']
  linarith

/-- Pissarides, (1.34) and (1.36), p. 28: `rJ = p − w + J̇ − λJ` iff `J̇ = (r + λ)J − (p − w)`. -/
theorem eq_1_36 {r lam p w J Jd : ℝ} :
    r * J = p - w + Jd - lam * J ↔ Jd = (r + lam) * J - (p - w) := by
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 28: "Because we allow wages to be renegotiated continually, (1.17) holds also
in rates of change. Going through the same substitutions as for the steady-state wage equation,
we derive the same equation as before, (1.20), which now holds both in and out of the steady
state": if `W − U = β(J + W − U)` at every date, `J = pc/q(θ)`, and the arbitrage equations
(1.34), (1.37), (1.38) hold at `t`, then `w(t) = (1 − β)z + βp(1 + cθ(t))`. -/
theorem eq_1_20_dynamic {J W U : ℝ → ℝ} {r lam β p c z θ qθ w Jd Wd Ud t : ℝ}
    (hq : 0 < qθ) (hJ : HasDerivAt J Jd t) (hW : HasDerivAt W Wd t) (hU : HasDerivAt U Ud t)
    (h17 : ∀ s, W s - U s = β * (J s + W s - 0 - U s)) (h35 : J t = p * c / qθ)
    (h34 : r * J t = p - w + Jd - lam * J t) (h37 : r * U t = z + Ud + θ * qθ * (W t - U t))
    (h38 : r * W t = w + Wd + lam * (U t - W t)) :
    w = (1 - β) * z + β * p * (1 + c * θ) := by
  -- (1.17) in rates of change
  have hzero : (fun s => (1 - β) * (W s - U s) - β * J s) = fun _ => 0 := by
    funext s; have := h17 s; linarith
  have hd : HasDerivAt (fun s => (1 - β) * (W s - U s) - β * J s)
      ((1 - β) * (Wd - Ud) - β * Jd) t := ((hW.sub hU).const_mul (1 - β)).sub (hJ.const_mul β)
  rw [hzero] at hd
  have hrate : (1 - β) * (Wd - Ud) - β * Jd = 0 := hd.unique (hasDerivAt_const t 0)
  have hlev : (1 - β) * (W t - U t) = β * J t := by have := h17 t; linarith
  have hθJ : θ * qθ * J t = p * c * θ := by rw [h35]; field_simp
  have key : (1 - β) * (w - z) - β * (p - w) - β * (θ * qθ * J t) = 0 := by
    linear_combination (-(1 - β)) * h38 + (1 - β) * h37 + β * h34 + (r + lam) * hlev -
      hrate + θ * qθ * hlev
  rw [hθJ] at key
  linarith

/-- Pissarides, p. 28: "All differential equations for asset values are unstable": with a
constant wage, every solution of `J̇ = (r + λ)J − (p − w)` (1.36) on `t ≥ 0` is
`J(t) = J* + (J(0) − J*)e^{(r+λ)t}` with `J* = (p − w)/(r + λ)`, which diverges unless
`J(0) = J*`. -/
theorem dynamics_J_unstable {r lam p w : ℝ} {J : ℝ → ℝ} (hrl : r + lam ≠ 0)
    (hJ : ∀ t, 0 ≤ t → HasDerivAt J ((r + lam) * J t - (p - w)) t) {t : ℝ} (ht : 0 ≤ t) :
    J t = (p - w) / (r + lam) + (J 0 - (p - w) / (r + lam)) * Real.exp ((r + lam) * t) := by
  set Js := (p - w) / (r + lam) with hJs
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun x => J x - Js) ((r + lam) * (J s - Js)) s := by
    intro s hs
    convert (hJ s hs).sub_const Js using 1
    rw [hJs]; field_simp
  have h := SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt rfl hd ht
  linarith

/-- Pissarides, p. 29: "Substitution of wages and job value `J` from (1.17) and (1.35) into
(1.36) gives an unstable equation in `θ`, with no other unknown in it": if `θ` has derivative
`θ̇` at `t`, `q` has derivative `q′ ≠ 0` at `θ(t)`, and `J = pc/q(θ)` satisfies (1.36) with the
wage (1.20), then `θ̇ = −q(θ)²/(pcq′(θ)) · [(r + λ)pc/q(θ) − (1 − β)(p − z) + βpcθ]`, and the
factor is `θq(θ)/(pcη(θ))` with `η = −θq′/q`. -/
theorem dynamics_thetaDot {q : ℝ → ℝ} {θ : ℝ → ℝ} {r lam β p z c qd θd t : ℝ} (hp : 0 < p)
    (hc : 0 < c) (hθt : 0 < θ t) (hq0 : q (θ t) ≠ 0) (hqd : qd ≠ 0) (hθd : HasDerivAt θ θd t)
    (hqd' : HasDerivAt q qd (θ t))
    (hJ : HasDerivAt (fun s => p * c / q (θ s))
      ((r + lam) * (p * c / q (θ t)) - (p - ((1 - β) * z + β * p * (1 + c * θ t)))) t) :
    θd = -(q (θ t)) ^ 2 / (p * c * qd) *
        ((r + lam) * (p * c) / q (θ t) - (1 - β) * (p - z) + β * p * c * θ t) ∧
      -(q (θ t)) ^ 2 / (p * c * qd) = θ t * q (θ t) / (p * c * (-(θ t) * qd / q (θ t))) := by
  have h1 : HasDerivAt (fun s => p * c * (q (θ s))⁻¹)
      (p * c * (-(qd * θd) / q (θ t) ^ 2)) t := ((hqd'.comp t hθd).inv hq0).const_mul (p * c)
  have h2 : HasDerivAt (fun s => p * c / q (θ s)) (p * c * (-(qd * θd) / q (θ t) ^ 2)) t :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun s => div_eq_mul_inv _ _)
  have hu := hJ.unique h2
  have hpc : p * c ≠ 0 := (mul_pos hp hc).ne'
  constructor
  · field_simp at hu ⊢
    linear_combination hu
  · field_simp

/-- Pissarides, p. 29: the `θ`-equation is unstable: with `q′ < 0`, the right-hand side of
`dynamics_thetaDot` is positive iff `θ > θ*`, where `θ*` solves (1.24) (for `r + λ > 0`,
`β ≥ 0`, `p, c > 0` and `q` positive and strictly decreasing). -/
theorem dynamics_thetaDot_sign {q : ℝ → ℝ} {r lam β p z c qd θ θs : ℝ} (hrl : 0 < r + lam)
    (hβ : 0 ≤ β) (hp : 0 < p) (hc : 0 < c) (hq : ∀ x > 0, 0 < q x)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ : 0 < θ) (hθs : 0 < θs) (hqd : qd < 0)
    (heq : equilibrium_gap q r lam β p z (p * c) θs = 0) :
    0 < -(q θ) ^ 2 / (p * c * qd) *
        ((r + lam) * (p * c) / q θ - (1 - β) * (p - z) + β * p * c * θ) ↔ θs < θ := by
  have hF := equilibrium_gap_strictAnti (r := r) (lam := lam) (P := p) (z := z) hrl hβ
    (mul_pos hp hc) hq hanti
  have hqθ := hq θ hθ
  have hfac : 0 < -(q θ) ^ 2 / (p * c * qd) :=
    div_pos_of_neg_of_neg (by nlinarith) (mul_neg_of_pos_of_neg (mul_pos hp hc) hqd)
  have hG : (r + lam) * (p * c) / q θ - (1 - β) * (p - z) + β * p * c * θ =
      -equilibrium_gap q r lam β p z (p * c) θ := by
    rw [equilibrium_gap_eq hqθ.ne']; ring
  rw [hG, mul_pos_iff_of_pos_left hfac, neg_pos]
  constructor
  · intro h
    by_contra hc'
    rcases (not_lt.mp hc').lt_or_eq with hlt | heq'
    · have := hF hθ hθs hlt; linarith
    · rw [heq'] at h; linarith
  · intro h
    have := hF hθs hθ h; linarith

/-- Pissarides, pp. 28–29 (the instability of tightness): if `θ(t) > 0` and `J = pc/q(θ)`
satisfies (1.36) with the wage (1.20) on `t ≥ 0`, and `θ*` solves (1.24) with
`J* = pc/q(θ*)`, then for `0 ≤ t₀ ≤ t`,
`(J(t₀) − J*)²e^{2(r+λ)(t−t₀)} ≤ (J(t) − J*)²`: any deviation grows exponentially. -/
theorem dynamics_instability {q : ℝ → ℝ} {θ : ℝ → ℝ} {r lam β p z c θs : ℝ}
    (hβ : 0 ≤ β) (hp : 0 < p) (hc : 0 < c) (hq : ∀ x > 0, 0 < q x)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθs : 0 < θs)
    (heq : equilibrium_gap q r lam β p z (p * c) θs = 0) (hθ : ∀ t, 0 ≤ t → 0 < θ t)
    (hJ : ∀ t, 0 ≤ t → HasDerivAt (fun s => p * c / q (θ s))
      ((r + lam) * (p * c / q (θ t)) - (p - ((1 - β) * z + β * p * (1 + c * θ t)))) t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    (p * c / q (θ t₀) - p * c / q θs) ^ 2 * Real.exp (2 * (r + lam) * (t - t₀)) ≤
      (p * c / q (θ t) - p * c / q θs) ^ 2 := by
  obtain ⟨Js, hJs⟩ : ∃ Js, Js = p * c / q θs := ⟨_, rfl⟩
  rw [← hJs]
  have hqs := hq θs hθs
  -- the job creation condition at `θ*`
  have hJC : (r + lam) * Js = (1 - β) * (p - z) - β * (p * c) * θs := by
    rw [equilibrium_gap_eq hqs.ne'] at heq
    rw [hJs]
    have e : (r + lam) * (p * c / q θs) = (r + lam) * (p * c) / q θs := by ring
    rw [e]; linarith
  -- sign: `(J − J*)(θ − θ*) ≥ 0`
  have hsign : ∀ x > 0, 0 ≤ (p * c / q x - Js) * (x - θs) := by
    intro x hx
    have hqx := hq x hx
    have hpc : 0 < p * c := mul_pos hp hc
    rcases le_total x θs with hle | hle
    · have h1 : q θs ≤ q x := hanti.antitoneOn hx hθs hle
      have h2 : p * c / q x ≤ Js := hJs ▸ div_le_div_of_nonneg_left hpc.le hqs h1
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h1 : q x ≤ q θs := hanti.antitoneOn hθs hx hle
      have h2 : Js ≤ p * c / q x := hJs ▸ div_le_div_of_nonneg_left hpc.le hqx h1
      exact mul_nonneg (by linarith) (by linarith)
  have hgd : ∀ s, 0 ≤ s → HasDerivAt (fun x => (p * c / q (θ x) - Js) *
      (p * c / q (θ x) - Js) * Real.exp (-(2 * (r + lam)) * x))
      (2 * β * (p * c) * ((p * c / q (θ s) - Js) * (θ s - θs)) *
        Real.exp (-(2 * (r + lam)) * s)) s := by
    intro s hs
    have h1 := (hJ s hs).sub_const Js
    have h2 : HasDerivAt (fun x => Real.exp (-(2 * (r + lam)) * x))
        (Real.exp (-(2 * (r + lam)) * s) * (-(2 * (r + lam)) * 1)) s :=
      ((hasDerivAt_id' s).const_mul (-(2 * (r + lam)))).exp
    refine ((h1.mul h1).mul h2).congr_deriv ?_
    simp only [Pi.mul_apply]
    linear_combination 2 * (p * c / q (θ s) - Js) * Real.exp (-(2 * (r + lam)) * s) * hJC
  have hmono : MonotoneOn (fun x => (p * c / q (θ x) - Js) * (p * c / q (θ x) - Js) *
      Real.exp (-(2 * (r + lam)) * x)) (Set.Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => 2 * β * (p * c) *
      ((p * c / q (θ s) - Js) * (θ s - θs)) * Real.exp (-(2 * (r + lam)) * s)) (convex_Ici t₀)
      (fun s hs => (hgd s (ht₀.trans hs)).continuousAt.continuousWithinAt) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (hgd s (ht₀.trans hs.le)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 ≤ s := ht₀.trans hs.le
      have := hsign (θ s) (hθ s hs0)
      have : 0 ≤ 2 * β * (p * c) := by positivity
      positivity
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only at hle
  have he : Real.exp (2 * (r + lam) * (t - t₀)) =
      Real.exp (-(2 * (r + lam)) * t₀) * Real.exp (2 * (r + lam) * t) := by
    rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (-(2 * (r + lam)) * t) * Real.exp (2 * (r + lam) * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpos := Real.exp_pos (2 * (r + lam) * t)
  calc (p * c / q (θ t₀) - Js) ^ 2 * Real.exp (2 * (r + lam) * (t - t₀))
      = (p * c / q (θ t₀) - Js) * (p * c / q (θ t₀) - Js) *
          Real.exp (-(2 * (r + lam)) * t₀) * Real.exp (2 * (r + lam) * t) := by rw [he]; ring
    _ ≤ (p * c / q (θ t) - Js) * (p * c / q (θ t) - Js) * Real.exp (-(2 * (r + lam)) * t) *
          Real.exp (2 * (r + lam) * t) := mul_le_mul_of_nonneg_right hle hpos.le
    _ = (p * c / q (θ t) - Js) ^ 2 := by
        rw [mul_assoc, he2]; ring

/-- Pissarides, pp. 28–29: "the dynamic system in (1.35) and (1.36) can have only one rational
expectations solution, `J̇ = θ̇ = 0` ... Whatever the initial conditions in this economy, vacancies
and wages instantaneously jump to the intersection of the two curves": every path with `θ(t) > 0`
bounded above on `t ≥ 0` satisfying (1.35), (1.36) and (1.20) has `θ(t) = θ*` and
`w(t) = w*` for all `t ≥ 0`. -/
theorem eq_1_35_36_unique {q : ℝ → ℝ} {θ : ℝ → ℝ} {r lam β p z c θs B : ℝ}
    (hrl : 0 < r + lam) (hβ : 0 ≤ β) (hp : 0 < p) (hc : 0 < c) (hq : ∀ x > 0, 0 < q x)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθs : 0 < θs)
    (heq : equilibrium_gap q r lam β p z (p * c) θs = 0) (hθ : ∀ t, 0 ≤ t → 0 < θ t)
    (hB : ∀ t, 0 ≤ t → θ t ≤ B)
    (hJ : ∀ t, 0 ≤ t → HasDerivAt (fun s => p * c / q (θ s))
      ((r + lam) * (p * c / q (θ t)) - (p - ((1 - β) * z + β * p * (1 + c * θ t)))) t) :
    ∀ t, 0 ≤ t → θ t = θs ∧
      (1 - β) * z + β * p * (1 + c * θ t) = (1 - β) * z + β * p * (1 + c * θs) := by
  intro t₀ ht₀
  have hpc : 0 < p * c := mul_pos hp hc
  have hB0 : 0 < B := lt_of_lt_of_le (hθ 0 le_rfl) (hB 0 le_rfl)
  set Js := p * c / q θs with hJs
  have hJs0 : 0 < Js := div_pos hpc (hq θs hθs)
  set M := p * c / q B + Js with hM
  have hbound : ∀ t, 0 ≤ t → (p * c / q (θ t) - Js) ^ 2 ≤ M ^ 2 := by
    intro t ht
    have h0 := hθ t ht
    have h1 : q B ≤ q (θ t) := hanti.antitoneOn h0 hB0 (hB t ht)
    have h2 : p * c / q (θ t) ≤ p * c / q B := div_le_div_of_nonneg_left hpc.le (hq _ hB0) h1
    have h3 : 0 < p * c / q (θ t) := div_pos hpc (hq _ h0)
    have h4 : 0 < p * c / q B := div_pos hpc (hq _ hB0)
    apply sq_le_sq' <;> linarith
  have hJeq : p * c / q (θ t₀) = Js := by
    by_contra hne
    set d := (p * c / q (θ t₀) - Js) ^ 2 with hd
    have hd0 : 0 < d := by positivity
    set T := M ^ 2 / (d * (2 * (r + lam))) with hT
    have hT0 : 0 ≤ T := div_nonneg (sq_nonneg _) (mul_pos hd0 (by linarith)).le
    have hgrow := dynamics_instability hβ hp hc hq hanti hθs heq hθ hJ ht₀
      (by linarith : t₀ ≤ t₀ + T)
    have hexp : 2 * (r + lam) * (t₀ + T - t₀) + 1 ≤ Real.exp (2 * (r + lam) * (t₀ + T - t₀)) :=
      Real.add_one_le_exp _
    have hcalc : 2 * (r + lam) * (t₀ + T - t₀) = M ^ 2 / d := by
      rw [hT]; field_simp; ring
    rw [hcalc] at hexp
    have hb := hbound (t₀ + T) (by linarith)
    have : d * (M ^ 2 / d + 1) ≤ d * Real.exp (M ^ 2 / d) := mul_le_mul_of_nonneg_left hexp hd0.le
    have e : d * (M ^ 2 / d + 1) = M ^ 2 + d := by field_simp
    rw [hcalc] at hgrow
    nlinarith
  have hqeq : q (θ t₀) = q θs := by
    have hq1 := hq _ (hθ t₀ ht₀)
    have hq2 := hq θs hθs
    rw [hJs] at hJeq
    field_simp at hJeq
    nlinarith
  have hθeq : θ t₀ = θs := hanti.injOn (hθ t₀ ht₀) hθs hqeq
  exact ⟨hθeq, by rw [hθeq]⟩

/-- Pissarides, p. 29: the steady state is a rational-expectations path: the constant path
`θ(t) = θ*` (with `J = pc/q(θ*)` constant) satisfies (1.36) with the wage (1.20). -/
theorem eq_1_35_36_steady {q : ℝ → ℝ} {r lam β p z c θs : ℝ} (hqs : 0 < q θs)
    (heq : equilibrium_gap q r lam β p z (p * c) θs = 0) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => p * c / q θs)
      ((r + lam) * (p * c / q θs) - (p - ((1 - β) * z + β * p * (1 + c * θs)))) t := by
  have h : (r + lam) * (p * c / q θs) - (p - ((1 - β) * z + β * p * (1 + c * θs))) = 0 := by
    rw [equilibrium_gap_eq hqs.ne'] at heq
    have e : (r + lam) * (p * c / q θs) = (r + lam) * (p * c) / q θs := by ring
    rw [e]; linarith
  rw [h]
  exact hasDerivAt_const t _

/-- Pissarides, p. 29: a product with a vanishing factor: if `G(x₀) = 0`, `G` has derivative `G′`
at `x₀` and `a` is continuous at `x₀`, then `x ↦ a(x)G(x)` has derivative `a(x₀)G′` at `x₀`
(used for the linearisation (1.39) of `θ̇ = a(θ)G(θ)` at the steady state). -/
theorem dynamics_hasDerivAt_mul_of_zero {a G : ℝ → ℝ} {x₀ G' : ℝ} (ha : ContinuousAt a x₀)
    (hG : HasDerivAt G G' x₀) (hG0 : G x₀ = 0) :
    HasDerivAt (fun x => a x * G x) (a x₀ * G') x₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hG ⊢
  have h := (ha.tendsto.mono_left nhdsWithin_le_nhds).mul hG
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [slope_def_field, hG0, mul_zero, sub_zero]
  ring

/-- Pissarides, (1.39), p. 29: the sign pattern of the linearisation of
`u̇ = λ(1 − u) − θq(θ)u`, `θ̇ = −q(θ)²/(pcq′(θ))·[(r + λ)pc/q(θ) − (1 − β)(p − z) + βpcθ]`
(`dynamics_thetaDot`) at the steady state `(u*, θ*)`: `∂u̇/∂u = −(λ + θ*q(θ*)) < 0`,
`∂u̇/∂θ = −u*q(θ*)(1 − η(θ*)) < 0`, `∂θ̇/∂u = 0` (`θ̇` does not involve `u`) and
`∂θ̇/∂θ = r + λ − βq(θ*)²/q′(θ*) > 0`. Here `m` is differentiable in `u`, `q′` is the derivative
of `q` on `θ > 0`, continuous at `θ*`. -/
theorem eq_1_39 (MF : DMMatchingFn) {q' : ℝ → ℝ} {r lam β p z c θs d : ℝ} (hlam : 0 < lam)
    (hrl : 0 < r + lam) (hβ : 0 ≤ β) (hp : 0 < p) (hc : 0 < c) (hθs : 0 < θs)
    (heq : equilibrium_gap (dm_q MF) r lam β p z (p * c) θs = 0)
    (hq' : ∀ x > 0, HasDerivAt (dm_q MF) (q' x) x) (hq'c : ContinuousAt q' θs)
    (hd : HasDerivAt (fun x => MF.M x 1) d θs⁻¹) :
    HasDerivAt (fun u => lam * (1 - u) - θs * dm_q MF θs * u) (-(lam + θs * dm_q MF θs))
        (lam / (lam + θs * dm_q MF θs)) ∧
      HasDerivAt (fun θ => lam * (1 - lam / (lam + θs * dm_q MF θs)) -
          θ * dm_q MF θ * (lam / (lam + θs * dm_q MF θs)))
        (-(dm_q MF θs * (1 - dm_xi MF θs) * (lam / (lam + θs * dm_q MF θs)))) θs ∧
      HasDerivAt (fun θ => -(dm_q MF θ) ^ 2 / (p * c * q' θ) *
          ((r + lam) * (p * c) / dm_q MF θ - (1 - β) * (p - z) + β * p * c * θ))
        (r + lam - β * dm_q MF θs ^ 2 / q' θs) θs ∧
      -(lam + θs * dm_q MF θs) < 0 ∧
      -(dm_q MF θs * (1 - dm_xi MF θs) * (lam / (lam + θs * dm_q MF θs))) < 0 ∧
      0 < r + lam - β * dm_q MF θs ^ 2 / q' θs := by
  have hq0 := dm_q_pos MF hθs
  have hf : 0 < θs * dm_q MF θs := mul_pos hθs hq0
  have hus : 0 < lam / (lam + θs * dm_q MF θs) := by positivity
  have hqneg : q' θs < 0 := by
    have := (dm_q_elasticity MF hθs hd).1
    rwa [(hq' θs hθs).deriv] at this
  have hxi := (dm_xi_mem MF hθs hd).2
  refine ⟨?_, ?_, ?_, by linarith, ?_, ?_⟩
  · have h := ((hasDerivAt_id (lam / (lam + θs * dm_q MF θs))).const_sub 1).const_mul lam
    have h2 := (hasDerivAt_id (lam / (lam + θs * dm_q MF θs))).const_mul (θs * dm_q MF θs)
    refine (h.sub h2).congr_deriv ?_
    ring
  · have h := (dm_jobFinding_hasDerivAt MF hθs (hq' θs hθs)).mul_const
      (lam / (lam + θs * dm_q MF θs))
    refine (h.const_sub (lam * (1 - lam / (lam + θs * dm_q MF θs)))).congr_deriv ?_
    ring
  · -- `G` vanishes at `θ*` and has a derivative there
    have hG0 : (r + lam) * (p * c) / dm_q MF θs - (1 - β) * (p - z) + β * p * c * θs = 0 := by
      rw [equilibrium_gap_eq hq0.ne'] at heq; linarith
    have hGd : HasDerivAt (fun θ => (r + lam) * (p * c) / dm_q MF θ - (1 - β) * (p - z) +
        β * p * c * θ) ((r + lam) * (p * c) * (-(q' θs) / dm_q MF θs ^ 2) + β * p * c) θs := by
      have h1 : HasDerivAt (fun θ => (r + lam) * (p * c) * (dm_q MF θ)⁻¹ - (1 - β) * (p - z) +
          β * p * c * θ) ((r + lam) * (p * c) * (-(q' θs) / dm_q MF θs ^ 2) + β * p * c * 1) θs :=
        ((((hq' θs hθs).inv hq0.ne').const_mul ((r + lam) * (p * c))).sub_const
          ((1 - β) * (p - z))).add ((hasDerivAt_id' θs).const_mul (β * p * c))
      rw [mul_one] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun θ => by simp only [div_eq_mul_inv])
    have hac : ContinuousAt (fun θ => -(dm_q MF θ) ^ 2 / (p * c * q' θ)) θs :=
      (((hq' θs hθs).continuousAt.pow 2).neg).div (continuousAt_const.mul hq'c)
        (mul_ne_zero (mul_pos hp hc).ne' hqneg.ne)
    have h := dynamics_hasDerivAt_mul_of_zero hac hGd hG0
    refine h.congr_deriv ?_
    have hq'0 : q' θs ≠ 0 := hqneg.ne
    field_simp
    ring
  · have : 0 < dm_q MF θs * (1 - dm_xi MF θs) * (lam / (lam + θs * dm_q MF θs)) :=
      mul_pos (mul_pos hq0 (by linarith)) hus
    linarith
  · have : β * dm_q MF θs ^ 2 / q' θs ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by positivity) hqneg.le
    linarith

/-- Pissarides, (1.39), p. 29: the differentiability hypotheses of `eq_1_39` hold for
Cobb–Douglas matching: `q(θ) = μθ^{−α}` has derivative `q′(θ) = −αμθ^{−α−1}` on `θ > 0`, which is
continuous there, and `x ↦ m(x, 1) = μx^α` is differentiable at `1/θ`. -/
theorem dynamics_cd_derivative {μ α θs : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1)
    (hθs : 0 < θs) :
    (∀ x > 0, HasDerivAt (dm_q (dm_cdMatching μ α hμ hα0 hα1)) (μ * (-α * x ^ (-α - 1))) x) ∧
      ContinuousAt (fun x => μ * (-α * x ^ (-α - 1))) θs ∧
      HasDerivAt (fun x => (dm_cdMatching μ α hμ hα0 hα1).M x 1)
        (μ * (α * θs⁻¹ ^ (α - 1))) θs⁻¹ := by
  refine ⟨fun x hx => ?_, ?_, dm_cd_hasDerivAt hμ hα0 hα1 hθs⟩
  · have h := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx.ne')).const_mul μ
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact dm_cd_q hμ hα0 hα1 hy
  · exact continuousAt_const.mul (continuousAt_const.mul
      (Real.continuousAt_rpow_const θs _ (Or.inl hθs.ne')))

/-- Pissarides, p. 29: "With negative determinant in (1.39), the necessary and sufficient
conditions for a saddle-point equilibrium are satisfied": a matrix with the sign pattern
`(−, ·; 0, +)` has negative determinant, and its characteristic equation has exactly the roots
`a₁₁ < 0 < a₂₂` — one stable root, matching the one predetermined variable `u` (p. 30). -/
theorem dynamics_saddle_det {a₁₁ a₁₂ a₂₂ : ℝ} (h₁₁ : a₁₁ < 0) (h₂₂ : 0 < a₂₂) :
    Matrix.det !![a₁₁, a₁₂; 0, a₂₂] < 0 ∧
      ∀ μ : ℝ, Matrix.det !![a₁₁ - μ, a₁₂; 0, a₂₂ - μ] = 0 ↔ μ = a₁₁ ∨ μ = a₂₂ := by
  refine ⟨?_, fun μ => ?_⟩
  · rw [Matrix.det_fin_two_of]; nlinarith
  · rw [Matrix.det_fin_two_of, mul_zero, sub_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor <;> rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- Pissarides, p. 30 (Figure 1.3): "the saddle path is the `θ`-stationary ... Adjustment then
takes place along the saddle path, with `θ` constant and unemployment falling until there is
convergence": every solution `(u, θ)` on `t ≥ 0` of (1.3) and of (1.35)–(1.36) with (1.20), with
`θ` bounded, has `θ(t) = θ*` and `u(t) = u* + (u(0) − u*)e^{−(λ+θ*q(θ*))t}`, which converges to
`u* = λ/(λ + θ*q(θ*))`. -/
theorem dynamics_saddle_path {q : ℝ → ℝ} {θ u : ℝ → ℝ} {r lam β p z c θs B : ℝ}
    (hlam : 0 < lam) (hrl : 0 < r + lam) (hβ : 0 ≤ β) (hp : 0 < p) (hc : 0 < c)
    (hq : ∀ x > 0, 0 < q x) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθs : 0 < θs)
    (heq : equilibrium_gap q r lam β p z (p * c) θs = 0) (hθ : ∀ t, 0 ≤ t → 0 < θ t)
    (hB : ∀ t, 0 ≤ t → θ t ≤ B)
    (hJ : ∀ t, 0 ≤ t → HasDerivAt (fun s => p * c / q (θ s))
      ((r + lam) * (p * c / q (θ t)) - (p - ((1 - β) * z + β * p * (1 + c * θ t)))) t)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * (1 - u t) - θ t * q (θ t) * u t) t) :
    (∀ t, 0 ≤ t → θ t = θs ∧ u t = lam / (lam + θs * q θs) +
        (u 0 - lam / (lam + θs * q θs)) * Real.exp (-(lam + θs * q θs) * t)) ∧
      Tendsto u atTop (𝓝 (lam / (lam + θs * q θs))) := by
  have hθeq := fun t ht => (eq_1_35_36_unique hrl hβ hp hc hq hanti hθs heq hθ hB hJ t ht).1
  have hf : 0 < θs * q θs := mul_pos hθs (hq θs hθs)
  have hu' : ∀ t, 0 ≤ t → HasDerivAt u (lam * (1 - u t) - θs * q θs * u t) t := by
    intro t ht; rw [← hθeq t ht]; exact hu t ht
  exact ⟨fun t ht => ⟨hθeq t ht, eq_1_3_unique (by linarith) hu' ht⟩,
    (eq_1_3_converges hlam hf hu').1⟩

/-- Pissarides, p. 30: the saddle path exists: the constant tightness `θ*` together with
`u(t) = u* + (u₀ − u*)e^{−(λ+θ*q(θ*))t}` solves (1.3) and (1.36) with (1.20), from any initial
unemployment `u₀`. -/
theorem dynamics_saddle_path_exists {q : ℝ → ℝ} {r lam β p z c θs u₀ : ℝ} (hlam : 0 < lam)
    (hqs : 0 < q θs) (hθs : 0 < θs) (heq : equilibrium_gap q r lam β p z (p * c) θs = 0)
    (t : ℝ) :
    HasDerivAt (fun _ : ℝ => p * c / q θs)
        ((r + lam) * (p * c / q θs) - (p - ((1 - β) * z + β * p * (1 + c * θs)))) t ∧
      HasDerivAt (fun s => lam / (lam + θs * q θs) +
          (u₀ - lam / (lam + θs * q θs)) * Real.exp (-(lam + θs * q θs) * s))
        (lam * (1 - (lam / (lam + θs * q θs) +
          (u₀ - lam / (lam + θs * q θs)) * Real.exp (-(lam + θs * q θs) * t))) -
          θs * q θs * (lam / (lam + θs * q θs) +
          (u₀ - lam / (lam + θs * q θs)) * Real.exp (-(lam + θs * q θs) * t))) t :=
  ⟨eq_1_35_36_steady hqs heq t,
    eq_1_3_solution lam (θs * q θs) u₀ t (by have := mul_pos hθs hqs; linarith)⟩

/-- Pissarides, p. 31 (Figure 1.4): "both unemployment and vacancies change in the same direction
during adjustment": along the saddle path `u(t) = u* + (u₀ − u*)e^{−kt}` (`k > 0`), vacancies
`v(t) = θ*u(t)` satisfy `v(t) − θ*u* = θ*(u₀ − u*)e^{−kt}`; if `u₀ > u*` both are strictly
decreasing, and if `u₀ < u*` both are strictly increasing. -/
theorem dynamics_vacancies {θs us u₀ k : ℝ} (hθs : 0 < θs) (hk : 0 < k) :
    (∀ t, θs * (us + (u₀ - us) * Real.exp (-k * t)) - θs * us =
        θs * (u₀ - us) * Real.exp (-k * t)) ∧
      (us < u₀ → StrictAnti (fun t => us + (u₀ - us) * Real.exp (-k * t)) ∧
        StrictAnti (fun t => θs * (us + (u₀ - us) * Real.exp (-k * t)))) ∧
      (u₀ < us → StrictMono (fun t => us + (u₀ - us) * Real.exp (-k * t)) ∧
        StrictMono (fun t => θs * (us + (u₀ - us) * Real.exp (-k * t)))) := by
  have hexp : StrictAnti (fun t : ℝ => Real.exp (-k * t)) := by
    intro x y hxy
    simp only
    exact Real.exp_lt_exp.mpr (by nlinarith)
  refine ⟨fun t => by ring, fun h => ?_, fun h => ?_⟩
  · have hu : StrictAnti (fun t => us + (u₀ - us) * Real.exp (-k * t)) := by
      intro x y hxy
      have := hexp hxy
      simp only at this ⊢
      nlinarith
    exact ⟨hu, fun x y hxy => by have := hu hxy; simp only at this ⊢; nlinarith⟩
  · have hu : StrictMono (fun t => us + (u₀ - us) * Real.exp (-k * t)) := by
      intro x y hxy
      have := hexp hxy
      simp only at this ⊢
      nlinarith
    exact ⟨hu, fun x y hxy => by have := hu hxy; simp only at this ⊢; nlinarith⟩

/-- Pissarides, p. 31: "the ratio of vacancies to unemployment does not stay the same when
vacancies and workers are matched in pairs, unless ... `θ = 1`": along the saddle path
`v̇ = θ*u̇`, and this equals the pairwise change `u̇` iff `θ* = 1` or `u̇ = 0`. -/
theorem dynamics_ratio {θs ud : ℝ} : θs * ud = ud ↔ θs = 1 ∨ ud = 0 := by
  constructor
  · intro h
    have : (θs - 1) * ud = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr h1
  · rintro (h | h) <;> simp [h]

/-- Pissarides, p. 32 (Figure 1.5): "A rise in `p` ... causing an immediate rise in both market
tightness and wages ... equilibrium jumps to `B` ... toward the new steady-state equilibrium point
`C`. In the case of a fall in `p`, the adjustment dynamics move the economy ... from `C` to `D`
and then up to `A`": with `z > 0`, `p₀ < p₁`, equilibria `θ₀ < θ₁` and wages `w₀ < w₁`; at
`A = (u_A, θ₀u_A)`, `B = (u_A, θ₁u_A)`, `C = (u_C, θ₁u_C)`, `D = (u_C, θ₀u_C)` with `u_A`, `u_C`
the steady-state rates: `u_C < u_A`, `v_A < v_C < v_B` (vacancies overshoot) and `v_D < v_A`,
`v_D < v_C`: the loop `A → B → C → D → A` is anticlockwise. -/
theorem dynamics_loop {q : ℝ → ℝ} {r lam β z c p₀ p₁ θ₀ θ₁ : ℝ} (hrl : 0 < r + lam)
    (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p₀) (hp01 : p₀ < p₁)
    (hz : 0 < z) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (h₀ : equilibrium_gap q r lam β p₀ z (p₀ * c) θ₀ = 0)
    (h₁ : equilibrium_gap q r lam β p₁ z (p₁ * c) θ₁ = 0) :
    θ₀ < θ₁ ∧ (1 - β) * z + β * p₀ * (1 + c * θ₀) < (1 - β) * z + β * p₁ * (1 + c * θ₁) ∧
      matching_ssUnemp q lam θ₁ < matching_ssUnemp q lam θ₀ ∧
      θ₀ * matching_ssUnemp q lam θ₀ < θ₁ * matching_ssUnemp q lam θ₁ ∧
      θ₁ * matching_ssUnemp q lam θ₁ < θ₁ * matching_ssUnemp q lam θ₀ ∧
      θ₀ * matching_ssUnemp q lam θ₁ < θ₀ * matching_ssUnemp q lam θ₀ ∧
      θ₀ * matching_ssUnemp q lam θ₁ < θ₁ * matching_ssUnemp q lam θ₁ := by
  obtain ⟨hlt, hw, hu, hv⟩ := statics_p hrl hlam hβ0 hβ1 hc hp hp01 hz hq hanti hmono hθ₀ hθ₁
    h₀ h₁
  have hus : 0 < matching_ssUnemp q lam θ₁ := by
    have := mul_pos hθ₁ (hq θ₁ hθ₁)
    exact div_pos hlam (by linarith)
  exact ⟨hlt, hw, hu, hv, mul_lt_mul_of_pos_left hu hθ₁, mul_lt_mul_of_pos_left hu hθ₀,
    mul_lt_mul_of_pos_right hlt hus⟩

end Pissarides.LaborMarket
