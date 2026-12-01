/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISEfficiency.Planner
import PISSearchIntensity.Choice
import PISParticipationHours.Participation
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# §8.1 and §8.5: the return to search is maximised at `β = η`

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §8.1, p. 187 ((8.11)), and §8.5,
pp. 196–197.

"In full equilibrium ... there is a unique `β` that maximizes the expected returns of
unemployed workers, and this is the `β` that satisfies the efficiency condition (8.7)." The
proof is an envelope argument that also organises §§8.2–8.5 (`rts_envelope`): along the
equilibrium locus (8.6), `y = rU` solves `(r + λ)(y − z) = h_y(θ)` with
`h_y(θ) = θq(θ)(p − y) − (r + λ)pcθ` (`rts_identity`), `h_y` falls with `y`, and at the
efficient point `h_{y*}` is maximised (`rts_planner_foc`, concavity of `θq(θ) = m(1, θ)`).

* `rts_envelope`: the abstract envelope lemma.
* `rts_identity`, `rts_planner_foc`, `rts_concave_v`.
* `rts_core`, `rts_max`: for every constant-returns matching function, the equilibrium `rU` at
  any `β` is at most the `rU` at the efficient tightness (where `β = η(θ*)`) — globally, not
  only to first order.
* `rts_max_cd`: with Cobb–Douglas matching the maximum is unique: `rU(β) < rU(η)` for `β ≠ η`.
* `rts_foc`: the book's first-order statement for general `η(θ)`: along a differentiable
  equilibrium path `β ↦ θ(β)` with `θ′ ≠ 0`, `drU/dβ = 0` iff `β = η(θ(β))`.
* `rts_participation`, `rts_participation_cd` (§8.5): with a participation threshold at `rU`
  (Chapter 7's (7.5), `z = 0`), participation is at most its efficient level, strictly below it
  for `β ≠ η` under Cobb–Douglas matching and a strictly increasing participation function.

Departure: the book's "unique maximum" is proved globally and uniquely for Cobb–Douglas
matching; for a general matching function the global weak maximum is proved, and uniqueness is
stated as the first-order condition (as the book does).
-/

namespace Pissarides.Efficiency

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, §8.6, pp. 197–199 (why "the social rule maximizes unemployed workers' expected
returns"): the abstract envelope argument. If `k` is strictly increasing, `h_y(x)` is
nonincreasing in `y`, `y` solves `k(y) = h_y(x)` and `y*` solves `k(y*) = h_{y*}(x*)` with
`h_{y*}(x) ≤ h_{y*}(x*)`, then `y ≤ y*`; and if `y = y*` then `x` also attains `h_{y*}(x*)`. -/
theorem rts_envelope {X : Type*} {h : ℝ → X → ℝ} {k : ℝ → ℝ} (hk : StrictMono k) {y ys : ℝ}
    {x xs : X} (hanti : ∀ a b, a ≤ b → h b x ≤ h a x) (hmax : h ys x ≤ h ys xs)
    (hstar : k ys = h ys xs) (heq : k y = h y x) : y ≤ ys ∧ (y = ys → h ys x = h ys xs) := by
  refine ⟨?_, fun hy ↦ ?_⟩
  · by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := hanti ys y hlt.le
    have h2 := hk hlt
    linarith
  · subst hy
    linarith

/-- Pissarides, (8.6) and (8.11), p. 187: on the equilibrium locus, with
`rU = z + β/(1 − β)pcθ`, `(r + λ)(rU − z) = θq(θ)(p − rU) − (r + λ)pcθ`. -/
theorem rts_identity {q : ℝ → ℝ} {r lam β p z c θ : ℝ} (hq : 0 < q θ) (hβ1 : β < 1)
    (h86 : LaborMarket.equilibrium_gap q r lam β p z (p * c) θ = 0) :
    (r + lam) * (z + β / (1 - β) * p * c * θ - z) =
      θ * q θ * (p - (z + β / (1 - β) * p * c * θ)) - (r + lam) * (p * c) * θ := by
  have h1 : 0 < 1 - β := by linarith
  unfold LaborMarket.equilibrium_gap at h86
  field_simp at h86 ⊢
  linear_combination (-θ) * h86

/-- Pissarides, (8.5) and (8.11), pp. 184 and 187: at a solution of (8.5), with
`rU* = z + η/(1 − η)pcθ`, the first-order condition `q(θ)(1 − η)(p − rU*) = (r + λ)pc` holds
(the derivative of `h_{rU*}` vanishes). -/
theorem rts_planner_foc {q : ℝ → ℝ} {r lam η p z c θ : ℝ} (hq : 0 < q θ) (hη1 : η < 1)
    (h85 : LaborMarket.equilibrium_gap q r lam η p z (p * c) θ = 0) :
    q θ * (1 - η) * (p - (z + η / (1 - η) * p * c * θ)) = (r + lam) * (p * c) := by
  have h1 : 0 < 1 - η := by linarith
  unfold LaborMarket.equilibrium_gap at h85
  field_simp at h85 ⊢
  linear_combination h85

/-- Pissarides, p. 187 (with (1.1)): `θ ↦ θq(θ) = m(1, θ)` is concave on `θ > 0`. -/
theorem rts_concave_v (MF : DMMatchingFn) : ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ MF.M 1 x) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := MF.concave.2 (x := (1, x)) (y := (1, y)) ⟨by norm_num, hx⟩ ⟨by norm_num, hy⟩ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, hab] at h
  exact h

/-- Pissarides, p. 187 (concavity of the job-finding rate): if `q` is differentiable at
`θ* > 0`, then `θq(θ) = m(1, θ)` lies below its tangent at `θ*`, whose slope is
`q(θ*)(1 − η(θ*))`: `m(1, θ) ≤ m(1, θ*) + q(θ*)(1 − η(θ*))(θ − θ*)` for `θ > 0`. -/
theorem rts_tangent (MF : DMMatchingFn) {θ θs q' : ℝ} (hθ : 0 < θ) (hθs : 0 < θs)
    (hq' : HasDerivAt (dm_q MF) q' θs) :
    MF.M 1 θ ≤ MF.M 1 θs + dm_q MF θs * (1 - dm_xi MF θs) * (θ - θs) := by
  have hFd : HasDerivAt (fun x ↦ MF.M 1 x) (dm_q MF θs * (1 - dm_xi MF θs)) θs := by
    refine (dm_jobFinding_hasDerivAt MF hθs hq').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hθs] with x hx
    exact (dm_jobFinding MF hx).symm
  have := SearchIntensity.choice_tangent (rts_concave_v MF).neg hθs hθ hFd.neg
  simp only [Pi.neg_apply] at this
  linarith

/-- Pissarides, (8.8), p. 185: with Cobb–Douglas matching `m = m₀u^ηv^{1−η}`,
`m(1, θ) = m₀θ^{1−η}` lies strictly below its tangent at `θ* > 0` at every `θ > 0`, `θ ≠ θ*`:
`m(1, θ) < m(1, θ*) + q(θ*)(1 − η)(θ − θ*)`. -/
theorem rts_tangent_cd {m₀ η : ℝ} (hm : 0 < m₀) (hη0 : 0 < η) (hη1 : η < 1) {θ θs : ℝ}
    (hθ : 0 < θ) (hθs : 0 < θs) (hne : θ ≠ θs) :
    (dm_cdMatching m₀ η hm hη0 hη1).M 1 θ < (dm_cdMatching m₀ η hm hη0 hη1).M 1 θs +
      dm_q (dm_cdMatching m₀ η hm hη0 hη1) θs * (1 - η) * (θ - θs) := by
  set MF := dm_cdMatching m₀ η hm hη0 hη1
  have hq' := dm_q_hasDerivAt MF hθs.ne' (dm_cd_hasDerivAt hm hη0 hη1 hθs)
  have hxi : dm_xi MF θs = η := dm_cd_xi hm hη0 hη1 hθs
  have hFd : HasDerivAt (fun x ↦ MF.M 1 x) (dm_q MF θs * (1 - η)) θs := by
    rw [← hxi]
    refine (dm_jobFinding_hasDerivAt MF hθs hq').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hθs] with x hx
    exact (dm_jobFinding MF hx).symm
  have hpow : ∀ x, MF.M 1 x = m₀ * x ^ (1 - η) := fun x ↦ by
    simp [MF, dm_cdMatching]
  have hFd' : HasDerivAt (fun x ↦ MF.M 1 x) (m₀ * ((1 - η) * θs ^ (1 - η - 1))) θs := by
    simp only [hpow]
    exact (Real.hasDerivAt_rpow_const (Or.inl hθs.ne')).const_mul m₀
  have hD := hFd.unique hFd'
  have hsc : StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ -(x ^ (1 - η))) :=
    neg_strictConvexOn_iff.mpr ((Real.strictConcaveOn_rpow (by linarith) (by linarith)).subset
      Set.Ioi_subset_Ici_self (convex_Ioi 0))
  have h := SearchIntensity.choice_tangent_strict hsc hθs hθ hne
    ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hθs.ne')).neg)
  rw [hpow, hpow, hD]
  have := mul_lt_mul_of_pos_left h hm
  nlinarith

/-- Pissarides, (8.11), p. 187, the core of "rU attains a unique maximum at `β = η(θ)`": let
`F(x) = xq(x)` lie below its tangent `F(θ*) + F′(θ − θ*)` at `θ`, with `F′ = q(θ*)(1 − η)`,
`θ*` solve (8.5) at `η` and `θ` solve (8.6) at `β`. Then
`z + β/(1 − β)pcθ ≤ z + η/(1 − η)pcθ*`, and equality forces equality in the tangent inequality. -/
theorem rts_core {q F : ℝ → ℝ} {r lam β η p z c θ θs F' : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs) (hq : ∀ x > 0, 0 < q x) (hβ1 : β < 1)
    (hη1 : η < 1) (hF : ∀ x > 0, F x = x * q x) (hF' : F' = q θs * (1 - η))
    (htan : F θ ≤ F θs + F' * (θ - θs))
    (h86 : LaborMarket.equilibrium_gap q r lam β p z (p * c) θ = 0)
    (h85 : LaborMarket.equilibrium_gap q r lam η p z (p * c) θs = 0) :
    z + β / (1 - β) * p * c * θ ≤ z + η / (1 - η) * p * c * θs ∧
      (z + β / (1 - β) * p * c * θ = z + η / (1 - η) * p * c * θs →
        F θ = F θs + F' * (θ - θs)) := by
  set ys := z + η / (1 - η) * p * c * θs with hys
  set y := z + β / (1 - β) * p * c * θ with hy
  have hfoc := rts_planner_foc (hq θs hθs) hη1 h85
  rw [← hys] at hfoc
  have hpy : 0 < p - ys := by
    have h0 : 0 < q θs * (1 - η) * (p - ys) := by rw [hfoc]; positivity
    have : 0 < q θs * (1 - η) := mul_pos (hq θs hθs) (by linarith)
    exact pos_of_mul_pos_right h0 this.le
  set hh : ℝ → ℝ → ℝ := fun a x ↦ F x * (p - a) - (r + lam) * (p * c) * x with hhdef
  have heq : (r + lam) * (y - z) = hh y θ := by
    simp only [hhdef, hF θ hθ]
    exact rts_identity (hq θ hθ) hβ1 h86
  have hstar : (r + lam) * (ys - z) = hh ys θs := by
    simp only [hhdef, hF θs hθs]
    exact rts_identity (hq θs hθs) hη1 h85
  have hFθ : 0 < F θ := by rw [hF θ hθ]; exact mul_pos hθ (hq θ hθ)
  have hanti : ∀ a b : ℝ, a ≤ b → hh b θ ≤ hh a θ := by
    intro a b hab
    simp only [hhdef]
    nlinarith
  have hmax : hh ys θ ≤ hh ys θs := by
    simp only [hhdef]
    have := mul_le_mul_of_nonneg_right htan hpy.le
    rw [hF'] at this
    nlinarith
  have hk : StrictMono fun a ↦ (r + lam) * (a - z) := fun a b hab ↦ by
    simp only
    nlinarith
  obtain ⟨h1, h2⟩ := rts_envelope (k := fun a ↦ (r + lam) * (a - z)) hk hanti hmax hstar heq
  refine ⟨h1, fun he ↦ ?_⟩
  have h3 := h2 he
  simp only [hhdef] at h3
  have hm : (F θ - (F θs + F' * (θ - θs))) * (p - ys) = 0 := by
    rw [hF']
    linear_combination h3 - (θ - θs) * hfoc
  rcases mul_eq_zero.mp hm with h | h
  · linarith
  · linarith

/-- Pissarides, (8.11), p. 187: "Maximization of (8.11) with respect to `β`, subject to (8.6),
shows that `rU` attains a unique maximum at `β = η(θ)`" — the global maximum, for every
constant-returns matching function `m`: if `θ* > 0` solves (8.5) at `η* = η(θ*) < 1` (`q`
differentiable at `θ*`) and `θ > 0` solves (8.6) at `β < 1`, then
`rU = z + β/(1 − β)pcθ ≤ z + η*/(1 − η*)pcθ* = rU*`. -/
theorem rts_max (MF : DMMatchingFn) {r lam β p z c θ θs q' : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs) (hβ1 : β < 1) (hη1 : dm_xi MF θs < 1)
    (hq' : HasDerivAt (dm_q MF) q' θs)
    (h86 : LaborMarket.equilibrium_gap (dm_q MF) r lam β p z (p * c) θ = 0)
    (h85 : LaborMarket.equilibrium_gap (dm_q MF) r lam (dm_xi MF θs) p z (p * c) θs = 0) :
    z + β / (1 - β) * p * c * θ ≤ z + dm_xi MF θs / (1 - dm_xi MF θs) * p * c * θs := by
  have hF : ∀ x > 0, MF.M 1 x = x * dm_q MF x := fun x hx ↦ (dm_jobFinding MF hx).symm
  have htan := rts_tangent MF hθ hθs hq'
  exact (rts_core hrl hp hc hθ hθs (fun x hx ↦ dm_q_pos MF hx) hβ1 hη1 hF rfl htan h86 h85).1

/-- Pissarides, (8.8) and (8.11), p. 187, uniqueness under Cobb–Douglas matching
`m = m₀u^ηv^{1−η}`: if `θ > 0` solves (8.6) at `β ∈ [0, 1)`, `β ≠ η`, and `θ* > 0` solves (8.6)
at `β = η` (the efficient tightness), then `rU(β) < rU(η)`. -/
theorem rts_max_cd {m₀ η : ℝ} (hm : 0 < m₀) (hη0 : 0 < η) (hη1 : η < 1)
    {r lam β p z c θ θs : ℝ} (hrl : 0 < r + lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ)
    (hθs : 0 < θs) (hβ1 : β < 1) (hne : β ≠ η)
    (h86 : LaborMarket.equilibrium_gap (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam β p z
      (p * c) θ = 0)
    (h85 : LaborMarket.equilibrium_gap (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam η p z
      (p * c) θs = 0) :
    z + β / (1 - β) * p * c * θ < z + η / (1 - η) * p * c * θs := by
  set MF := dm_cdMatching m₀ η hm hη0 hη1
  have hF : ∀ x > 0, MF.M 1 x = x * dm_q MF x := fun x hx ↦ (dm_jobFinding MF hx).symm
  have hstrict : θ ≠ θs → MF.M 1 θ < MF.M 1 θs + dm_q MF θs * (1 - η) * (θ - θs) :=
    fun hne' ↦ rts_tangent_cd hm hη0 hη1 hθ hθs hne'
  have htan : MF.M 1 θ ≤ MF.M 1 θs + dm_q MF θs * (1 - η) * (θ - θs) := by
    by_cases he : θ = θs
    · rw [he]; simp
    · exact (hstrict he).le
  obtain ⟨hle, heq⟩ := rts_core hrl hp hc hθ hθs (fun x hx ↦ dm_q_pos MF hx) hβ1 hη1 hF rfl
    htan h86 h85
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have he := heq h
    by_cases hθe : θ = θs
    · subst hθe
      exact hne ((eq_8_7 hrl hp hc hθ (dm_q_pos MF hθ) hβ1 hη1 h85).mp h86)
    · have := hstrict hθe
      linarith

/-- Pissarides, (8.11), p. 187, the first-order statement for a general elasticity `η(θ)`. On
the equilibrium locus (8.6), `rU − z = Ψ(θ) = [θq(θ)(p − z) − (r + λ)pcθ]/(r + λ + θq(θ))`.
If `θ(·)` is a differentiable equilibrium path with `θ′(β) ≠ 0`, and `θq(θ)` has derivative
`q(θ)(1 − η)` at `θ(β)`, then `drU/dβ = Ψ′(θ(β))θ′(β)` and it vanishes iff `β = η`. -/
theorem rts_foc {q θf : ℝ → ℝ} {r lam β p z c η θ' : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θf β) (hq : 0 < q (θf β)) (hβ1 : β < 1) (hη1 : η < 1)
    (hf : HasDerivAt (fun x ↦ x * q x) (q (θf β) * (1 - η)) (θf β))
    (hθf : HasDerivAt θf θ' β) (hθ' : θ' ≠ 0)
    (h86 : LaborMarket.equilibrium_gap q r lam β p z (p * c) (θf β) = 0) :
    let Ψ : ℝ → ℝ := fun x ↦ (x * q x * (p - z) - (r + lam) * (p * c) * x) /
      (r + lam + x * q x)
    z + β / (1 - β) * p * c * θf β = z + Ψ (θf β) ∧
      ∃ d, HasDerivAt (fun b ↦ z + Ψ (θf b)) d β ∧ (d = 0 ↔ β = η) := by
  intro Ψ
  set θ := θf β with hθdef
  have hD : 0 < r + lam + θ * q θ := by have := mul_pos hθ hq; linarith
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, ?_⟩
  · have hid := rts_identity hq hβ1 h86
    simp only [Ψ]
    rw [add_right_inj, eq_div_iff hD.ne']
    linear_combination hid
  · have hN : HasDerivAt (fun x ↦ x * q x * (p - z) - (r + lam) * (p * c) * x)
        (q θ * (1 - η) * (p - z) - (r + lam) * (p * c) * 1) θ :=
      (hf.mul_const (p - z)).sub ((hasDerivAt_id' θ).const_mul _)
    have hDd : HasDerivAt (fun x ↦ r + lam + x * q x) (q θ * (1 - η)) θ := hf.const_add _
    have hΨ := hN.div hDd hD.ne'
    have hcomp := (hΨ.comp β hθf).const_add z
    refine ⟨_, hcomp, ?_⟩
    have hgap : (q θ * (1 - η) * (p - z) - (r + lam) * (p * c) * 1) * (r + lam + θ * q θ) -
        (θ * q θ * (p - z) - (r + lam) * (p * c) * θ) * (q θ * (1 - η)) =
        (r + lam) * q θ * LaborMarket.equilibrium_gap q r lam η p z (p * c) θ := by
      unfold LaborMarket.equilibrium_gap
      field_simp
      ring
    constructor
    · intro h0
      rw [mul_eq_zero] at h0
      rcases h0 with h0 | h0
      · rw [div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · rw [hgap] at h0
          have h85 : LaborMarket.equilibrium_gap q r lam η p z (p * c) θ = 0 := by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (mul_pos hrl hq).ne'
            · exact h
          exact (eq_8_7 hrl hp hc hθ hq hβ1 hη1 h85).mp h86
        · exact absurd h0 (pow_pos hD 2).ne'
      · exact absurd h0 hθ'
    · intro hβη
      rw [hgap, ← hβη, h86]
      simp

/-- Pissarides, §8.5, pp. 196–197: "the participation rate is efficient only when the expected
return from search is efficiently determined ... Thus the equilibrium participation rate is too
low, except for the special case `β = η`." In Chapter 7's model (`z = 0`, job creation (1.22),
wage (1.23), labour force `L = P·H(rU)` (7.5) with `H` monotone), the equilibrium participation
rate `L/P` at any `β < 1` is at most `H(rU*)`, its value at the efficient tightness. -/
theorem rts_participation (MF : DMMatchingFn) {Hp : ℝ → ℝ} (hH : Monotone Hp)
    {r lam β p c θ θs q' w P L : ℝ} (hrl : 0 < r + lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ)
    (hθs : 0 < θs) (hβ1 : β < 1) (hη1 : dm_xi MF θs < 1) (hq' : HasDerivAt (dm_q MF) q' θs)
    (h22 : p - w - (r + lam) * (p * c) / dm_q MF θ = 0) (h23 : w = β * p * (1 + c * θ))
    (hP : 0 < P)
    (hL : L = P * Hp (ParticipationHours.participation_rU r lam (θ * dm_q MF θ) w))
    (h85 : LaborMarket.equilibrium_gap (dm_q MF) r lam (dm_xi MF θs) p 0 (p * c) θs = 0) :
    L / P ≤ Hp (dm_xi MF θs / (1 - dm_xi MF θs) * p * c * θs) := by
  have hq := dm_q_pos MF hθ
  rw [(ParticipationHours.eq_7_5 hβ1 hp hc hθ hq h22 h23 hP hL).2]
  have h86 := ((LaborMarket.eq_1_24 (z := 0) hq.ne').mp ⟨h22, by rw [h23]; ring⟩).2
  apply hH
  have := rts_max MF hrl hp hc hθ hθs hβ1 hη1 hq' h86 h85
  linarith

/-- Pissarides, §8.5, p. 197, strictly: with Cobb–Douglas matching and a strictly increasing
participation function `H`, participation is strictly below its efficient level at every
`β ≠ η`. -/
theorem rts_participation_cd {m₀ η : ℝ} (hm : 0 < m₀) (hη0 : 0 < η) (hη1 : η < 1)
    {Hp : ℝ → ℝ} (hH : StrictMono Hp) {r lam β p c θ θs : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs) (hβ1 : β < 1) (hne : β ≠ η)
    (h86 : LaborMarket.equilibrium_gap (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam β p 0
      (p * c) θ = 0)
    (h85 : LaborMarket.equilibrium_gap (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam η p 0
      (p * c) θs = 0) :
    Hp (β / (1 - β) * p * c * θ) < Hp (η / (1 - η) * p * c * θs) := by
  apply hH
  have := rts_max_cd hm hη0 hη1 hrl hp hc hθ hθs hβ1 hne h86 h85
  linarith

end Pissarides.Efficiency
