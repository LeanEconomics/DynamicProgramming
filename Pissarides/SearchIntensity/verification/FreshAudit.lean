import PISLaborMarket.Matching
import PISLaborMarket.Values
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §5.1: the matching technology with variable intensity

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §5.1, pp. 124–126. Search intensity `s`
and job advertising `a` augment the inputs of a constant-returns matching function,
`m = m(su, av)` (5.1). We use Miao's `DMMatchingFn` (imported): `MF.M X Y` is `m(X, Y)`,
positive, linearly homogeneous, strictly increasing in both arguments and jointly concave on the
open orthant.

* `matching_qwi`, `eq_5_2`: worker `i` supplying `sᵢ` efficiency units leaves unemployment at
  rate `qᵢʷ = (sᵢ/su) m(su, av)` (5.2), linear in `sᵢ` with slope `m(su, av)/su`;
  `matching_rate_worker`: this slope rises in `av` and falls in `su` (p. 127).
* `matching_qj`, `eq_5_3`: a vacancy advertised at `aⱼ` is filled at rate
  `qⱼ = (aⱼ/av) m(su, av)` (5.3); `matching_rate_firm`: its slope rises in `su`, falls in `av`.
* `eq_5_4`, `eq_5_5`, `eq_5_6`: in symmetric equilibrium `qʷ = m(su, av)/u = m(s, aθ)`,
  `q = m(su, av)/v = m(s/θ, a)` and `qʷ = θq` (`θ = v/u`).
* `matching_qw_mono`, `matching_q_mono`: `qʷ` rises in `s`, `a`, `θ`; `q` rises in `s`, `a` and
  falls in `θ` (p. 126).
* `matching_Mu_homog`, `matching_Mu_bounds`: the partial derivative `m₁` is homogeneous of degree
  zero, and `0 < m₁` and `x m₁(x, y) < m(x, y)` (Euler's theorem with `m₂ > 0`).
* `eq_5_7`: `η = su m₁(su, av)/m(su, av)` depends only on `s` and `aθ` and lies in `(0, 1)`;
  `matching_eta_elasticity`: `η` is the elasticity of `1/q` with respect to `θ`;
  `matching_eta_cd`: with Cobb–Douglas matching `η` is the constant exponent.
* `eq_5_8`: the Beveridge curve `u = λ/(λ + θq(s, a, θ))` (Ch. 1 `eq_1_5`, imported), and
  `matching_beveridge_shift`: unemployment on it falls with `s`, `a` and `θ` (p. 126).

Departures: "increasing" is read as strictly increasing, all intensities and stocks are positive,
and the elasticity statements assume `m` differentiable in its first argument at the point.
-/

namespace Pissarides.SearchIntensity

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (5.2), p. 125: the transition rate of worker `i`, searching with intensity `sᵢ`
when the market averages are `s`, `a` and the stocks are `u`, `v`:
`qᵢʷ = (sᵢ/(su)) m(su, av)`. -/
noncomputable def matching_qwi (MF : DMMatchingFn) (si s a u v : ℝ) : ℝ :=
  si / (s * u) * MF.M (s * u) (a * v)

/-- Pissarides, (5.3), p. 125: the transition rate of a vacancy of firm `j`, advertised with
intensity `aⱼ`: `qⱼ = (aⱼ/(av)) m(su, av)`. -/
noncomputable def matching_qj (MF : DMMatchingFn) (aj s a u v : ℝ) : ℝ :=
  aj / (a * v) * MF.M (s * u) (a * v)

/-- Pissarides, (5.4), p. 126: the symmetric job-finding rate `qʷ(s, a, θ) = m(s, aθ)`. -/
noncomputable def matching_qw (MF : DMMatchingFn) (s a θ : ℝ) : ℝ := MF.M s (a * θ)

/-- Pissarides, (5.5), p. 126: the symmetric job-filling rate `q(s, a, θ) = m(s/θ, a)`. -/
noncomputable def matching_q (MF : DMMatchingFn) (s a θ : ℝ) : ℝ := MF.M (s / θ) a

/-- Pissarides, p. 126 (linear homogeneity): `m(X, Y)/X = m(1, Y/X)` for `X, Y > 0`. -/
theorem matching_M_div (MF : DMMatchingFn) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    MF.M X Y / X = MF.M 1 (Y / X) := by
  have h := MF.homog X 1 (Y / X) hX one_pos (div_pos hY hX)
  have e : X * (Y / X) = Y := by field_simp
  rw [mul_one, e] at h
  rw [h]
  field_simp

/-- Pissarides, (5.2), p. 125: the individual rate `qᵢʷ` is linear in the worker's own intensity,
`qᵢʷ = sᵢ · m(su, av)/(su)`, with derivative `m(su, av)/(su)`: constant returns to efficiency
units of search. -/
theorem eq_5_2 (MF : DMMatchingFn) (si s a u v : ℝ) :
    matching_qwi MF si s a u v = si * (MF.M (s * u) (a * v) / (s * u)) ∧
      HasDerivAt (fun x ↦ matching_qwi MF x s a u v) (MF.M (s * u) (a * v) / (s * u)) si := by
  have hf : (fun x ↦ matching_qwi MF x s a u v) =
      fun x ↦ x * (MF.M (s * u) (a * v) / (s * u)) :=
    funext fun x ↦ by simp only [matching_qwi]; ring
  refine ⟨by simp only [matching_qwi]; ring, ?_⟩
  rw [hf]
  exact hasDerivAt_mul_const _

/-- Pissarides, (5.3), p. 125: the vacancy's rate `qⱼ` is linear in its own advertising,
`qⱼ = aⱼ · m(su, av)/(av)`, with derivative `m(su, av)/(av)`. -/
theorem eq_5_3 (MF : DMMatchingFn) (aj s a u v : ℝ) :
    matching_qj MF aj s a u v = aj * (MF.M (s * u) (a * v) / (a * v)) ∧
      HasDerivAt (fun x ↦ matching_qj MF x s a u v) (MF.M (s * u) (a * v) / (a * v)) aj := by
  have hf : (fun x ↦ matching_qj MF x s a u v) =
      fun x ↦ x * (MF.M (s * u) (a * v) / (a * v)) :=
    funext fun x ↦ by simp only [matching_qj]; ring
  refine ⟨by simp only [matching_qj]; ring, ?_⟩
  rw [hf]
  exact hasDerivAt_mul_const _

/-- Pissarides, p. 127: the rate per efficiency unit of a worker's search, `m(su, av)/(su)`,
strictly increases in the efficiency units of firms, `av`, and strictly decreases in those of the
other workers, `su` (the congestion externalities). -/
theorem matching_rate_worker (MF : DMMatchingFn) {X Y X' Y' : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hX' : 0 < X') (hY' : 0 < Y') :
    (Y < Y' → MF.M X Y / X < MF.M X Y' / X) ∧ (X < X' → MF.M X' Y / X' < MF.M X Y / X) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [matching_M_div MF hX hY, matching_M_div MF hX hY']
    exact MF.mono_v _ _ _ one_pos (div_pos hY hX) (div_lt_div_of_pos_right h hX)
  · rw [matching_M_div MF hX' hY, matching_M_div MF hX hY]
    exact MF.mono_v _ _ _ one_pos (div_pos hY hX') (div_lt_div_of_pos_left hY hX h)

/-- Pissarides, p. 129 (the firm's analogue of p. 127): the rate per efficiency unit of
advertising, `m(su, av)/(av)`, strictly increases in `su` and strictly decreases in `av`. -/
theorem matching_rate_firm (MF : DMMatchingFn) {X Y X' Y' : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hX' : 0 < X') (hY' : 0 < Y') :
    (X < X' → MF.M X Y / Y < MF.M X' Y / Y) ∧ (Y < Y' → MF.M X Y' / Y' < MF.M X Y / Y) := by
  have e : ∀ A B : ℝ, 0 < A → 0 < B → MF.M A B / B = MF.M (A / B) 1 := by
    intro A B hA hB
    have h := MF.homog B (A / B) 1 hB (div_pos hA hB) one_pos
    have e1 : B * (A / B) = A := by field_simp
    rw [mul_one, e1] at h
    rw [h]
    field_simp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [e X Y hX hY, e X' Y hX' hY]
    exact MF.mono_u _ _ _ (div_pos hX hY) (div_lt_div_of_pos_right h hY) one_pos
  · rw [e X Y' hX hY', e X Y hX hY]
    exact MF.mono_u _ _ _ (div_pos hX hY') (div_lt_div_of_pos_left hX hY h) one_pos

/-- Pissarides, (5.4), p. 126: at `sᵢ = s` the worker's rate is
`qʷ = m(su, av)/u = m(s, aθ)`, `θ = v/u`. -/
theorem eq_5_4 (MF : DMMatchingFn) {s a u v : ℝ} (hs : 0 < s) (ha : 0 < a) (hu : 0 < u)
    (hv : 0 < v) :
    matching_qwi MF s s a u v = MF.M (s * u) (a * v) / u ∧
      MF.M (s * u) (a * v) / u = matching_qw MF s a (v / u) := by
  refine ⟨by simp only [matching_qwi]; field_simp, ?_⟩
  have h := MF.homog u s (a * (v / u)) hu hs (by positivity)
  have e1 : u * s = s * u := mul_comm u s
  have e2 : u * (a * (v / u)) = a * v := by field_simp
  rw [e1, e2] at h
  rw [h, matching_qw]
  field_simp

/-- Pissarides, (5.5), p. 126: at `aⱼ = a` the vacancy's rate is
`q = m(su, av)/v = m(s/θ, a)`, `θ = v/u`. -/
theorem eq_5_5 (MF : DMMatchingFn) {s a u v : ℝ} (hs : 0 < s) (ha : 0 < a) (hu : 0 < u)
    (hv : 0 < v) :
    matching_qj MF a s a u v = MF.M (s * u) (a * v) / v ∧
      MF.M (s * u) (a * v) / v = matching_q MF s a (v / u) := by
  refine ⟨by simp only [matching_qj]; field_simp, ?_⟩
  have h := MF.homog v (s / (v / u)) a hv (by positivity) ha
  have e1 : v * (s / (v / u)) = s * u := by field_simp
  have e2 : v * a = a * v := mul_comm v a
  rw [e1, e2] at h
  rw [h, matching_q]
  field_simp

/-- Pissarides, (5.6), p. 126: `qʷ(s, a, θ) = θq(s, a, θ)`. -/
theorem eq_5_6 (MF : DMMatchingFn) {s a θ : ℝ} (hs : 0 < s) (ha : 0 < a) (hθ : 0 < θ) :
    matching_qw MF s a θ = θ * matching_q MF s a θ := by
  have h := MF.homog θ (s / θ) a hθ (div_pos hs hθ) ha
  have e1 : θ * (s / θ) = s := by field_simp
  rw [e1, mul_comm θ a] at h
  rw [matching_qw, h, matching_q]

/-- Pissarides, p. 126: `qʷ(s, a, θ)` is strictly increasing in each of `s`, `a` and `θ`. -/
theorem matching_qw_mono (MF : DMMatchingFn) {s a θ : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hθ : 0 < θ) :
    (∀ s', s < s' → matching_qw MF s a θ < matching_qw MF s' a θ) ∧
      (∀ a', a < a' → matching_qw MF s a θ < matching_qw MF s a' θ) ∧
      (∀ θ', θ < θ' → matching_qw MF s a θ < matching_qw MF s a θ') := by
  refine ⟨fun s' h ↦ MF.mono_u _ _ _ hs h (by positivity), fun a' h ↦ ?_, fun θ' h ↦ ?_⟩
  · exact MF.mono_v _ _ _ hs (by positivity) (mul_lt_mul_of_pos_right h hθ)
  · exact MF.mono_v _ _ _ hs (by positivity) (mul_lt_mul_of_pos_left h ha)

/-- Pissarides, p. 126: `q(s, a, θ)` is strictly increasing in `s` and `a` and strictly
decreasing in `θ`. -/
theorem matching_q_mono (MF : DMMatchingFn) {s a θ : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hθ : 0 < θ) :
    (∀ s', s < s' → matching_q MF s a θ < matching_q MF s' a θ) ∧
      (∀ a', a < a' → matching_q MF s a θ < matching_q MF s a' θ) ∧
      (∀ θ', θ < θ' → matching_q MF s a θ' < matching_q MF s a θ) := by
  refine ⟨fun s' h ↦ MF.mono_u _ _ _ (div_pos hs hθ) (div_lt_div_of_pos_right h hθ) ha,
    fun a' h ↦ MF.mono_v _ _ _ (div_pos hs hθ) ha h, fun θ' h ↦ ?_⟩
  exact MF.mono_u _ _ _ (div_pos hs (by linarith)) (div_lt_div_of_pos_left hs hθ h) ha

/-- Pissarides, p. 126 (Euler's theorem for the augmented arguments): the partial derivative
`m₁` is homogeneous of degree zero, `m₁(tx, tb) = m₁(x, b)` for `t > 0`. -/
theorem matching_Mu_homog (MF : DMMatchingFn) {x b d t : ℝ} (hx : 0 < x) (hb : 0 < b)
    (ht : 0 < t) (hd : HasDerivAt (fun y ↦ MF.M y b) d x) :
    HasDerivAt (fun y ↦ MF.M y (t * b)) d (t * x) := by
  have hin : HasDerivAt (fun y : ℝ ↦ y / t) (1 / t) (t * x) := by
    simpa using (hasDerivAt_id (t * x)).div_const t
  have e : t * x / t = x := by field_simp
  have hd' : HasDerivAt (fun y ↦ MF.M y b) d ((fun y : ℝ ↦ y / t) (t * x)) := by
    simp only; rw [e]; exact hd
  have hc := (hd'.comp (t * x) hin).const_mul t
  have heq : (fun y ↦ MF.M y (t * b)) =ᶠ[𝓝 (t * x)]
      fun y ↦ t * ((fun y ↦ MF.M y b) ∘ (fun y : ℝ ↦ y / t)) y := by
    filter_upwards [Ioi_mem_nhds (mul_pos ht hx)] with y hy
    have h := MF.homog t (y / t) b ht (div_pos hy ht) hb
    have e1 : t * (y / t) = y := by field_simp
    rw [e1] at h
    simp only [Function.comp_apply]
    exact h
  have e2 : t * (d * (1 / t)) = d := by field_simp
  rw [e2] at hc
  exact hc.congr_of_eventuallyEq heq

/-- Pissarides, p. 126: with `m` concave and homogeneous, `m₁(x, y) > 0` and `x m₁(x, y) <
m(x, y)` at every point of the open orthant (by Euler's theorem the latter is `m₂ > 0`). -/
theorem matching_Mu_bounds (MF : DMMatchingFn) {x y d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : HasDerivAt (fun z ↦ MF.M z y) d x) : 0 < d ∧ d * x < MF.M x y := by
  have hcv := dm_concave_u MF hy
  constructor
  · have h := hcv.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr hx)
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1)) (by linarith) hd
    rw [slope_def_field] at h
    have hm := MF.mono_u x (x + 1) y hx (by linarith) hy
    have : 0 < (MF.M (x + 1) y - MF.M x y) / (x + 1 - x) := by
      apply div_pos <;> linarith
    linarith
  · have h := hcv.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x / 2))
      (Set.mem_Ioi.mpr hx) (by linarith) hd
    rw [slope_def_field] at h
    have hh := MF.homog (1 / 2) x y (by norm_num) hx hy
    have hm := MF.mono_v (1 / 2 * x) (1 / 2 * y) y (by linarith) (by linarith) (by linarith)
    have e : x - x / 2 = x / 2 := by ring
    rw [e, le_div_iff₀ (by linarith)] at h
    have e2 : 1 / 2 * x = x / 2 := by ring
    rw [e2] at hh hm
    rw [hh] at hm
    nlinarith

/-- Pissarides, (5.7), p. 126: `η = su m₁(su, av)/m(su, av)` is a function of `s` and `aθ` only
(here `v = θu`, so `av = u(aθ)`), and `0 < η < 1`. -/
theorem eq_5_7 (MF : DMMatchingFn) {s a θ d : ℝ} (hs : 0 < s) (ha : 0 < a) (hθ : 0 < θ)
    (hd : HasDerivAt (fun x ↦ MF.M x (a * θ)) d s) :
    (∀ u : ℝ, 0 < u → HasDerivAt (fun x ↦ MF.M x (u * (a * θ))) d (u * s) ∧
      u * s * d / MF.M (u * s) (u * (a * θ)) = s * d / MF.M s (a * θ)) ∧
      0 < s * d / MF.M s (a * θ) ∧ s * d / MF.M s (a * θ) < 1 := by
  have haθ : 0 < a * θ := mul_pos ha hθ
  obtain ⟨hd0, hd1⟩ := matching_Mu_bounds MF hs haθ hd
  have hM : 0 < MF.M s (a * θ) := MF.pos _ _ hs haθ
  refine ⟨fun u hu ↦ ⟨matching_Mu_homog MF hs haθ hu hd, ?_⟩, by positivity, ?_⟩
  · rw [MF.homog u s (a * θ) hu hs haθ]
    field_simp
  · rw [div_lt_one hM]; linarith

/-- Pissarides, (5.7), p. 126: `η` is the elasticity of `1/q(s, a, θ)` with respect to `θ`:
`(1/q)′(θ) = s m₁/(θ² q²)` and `θ (1/q)′/(1/q) = s m₁(s, aθ)/m(s, aθ)`. -/
theorem matching_eta_elasticity (MF : DMMatchingFn) {s a θ d : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hθ : 0 < θ) (hd : HasDerivAt (fun x ↦ MF.M x (a * θ)) d s) :
    HasDerivAt (fun t ↦ (matching_q MF s a t)⁻¹)
        (s * d / θ ^ 2 / matching_q MF s a θ ^ 2) θ ∧
      θ * (s * d / θ ^ 2 / matching_q MF s a θ ^ 2) / (matching_q MF s a θ)⁻¹ =
        s * d / MF.M s (a * θ) := by
  have haθ : 0 < a * θ := mul_pos ha hθ
  have hti : 0 < θ⁻¹ := inv_pos.mpr hθ
  have h1 := matching_Mu_homog MF hs haθ hti hd
  have e1 : θ⁻¹ * (a * θ) = a := by field_simp
  have e2 : θ⁻¹ * s = s / θ := by ring
  rw [e1, e2] at h1
  have hin : HasDerivAt (fun t : ℝ ↦ s / t) (-(s / θ ^ 2)) θ := by
    have := (hasDerivAt_inv hθ.ne').const_mul s
    simpa [div_eq_mul_inv] using this
  have hq : HasDerivAt (fun t ↦ matching_q MF s a t) (d * -(s / θ ^ 2)) θ := by
    have h1' : HasDerivAt (fun x ↦ MF.M x a) d ((fun t : ℝ ↦ s / t) θ) := h1
    exact h1'.comp θ hin
  have hq0 : 0 < matching_q MF s a θ := MF.pos _ _ (div_pos hs hθ) ha
  have hinv := hq.inv hq0.ne'
  have e3 : -(d * -(s / θ ^ 2)) / matching_q MF s a θ ^ 2 =
      s * d / θ ^ 2 / matching_q MF s a θ ^ 2 := by ring
  rw [e3] at hinv
  refine ⟨hinv, ?_⟩
  rw [show MF.M s (a * θ) = θ * matching_q MF s a θ from eq_5_6 MF hs ha hθ]
  field_simp

/-- Pissarides, p. 126: with Cobb–Douglas matching `m = μX^αY^{1−α}` the elasticity
`η = s m₁/m` is the constant `α`. -/
theorem matching_eta_cd {μ α s a θ : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (ha : 0 < a) (hθ : 0 < θ) :
    HasDerivAt (fun x ↦ (dm_cdMatching μ α hμ hα0 hα1).M x (a * θ))
        (μ * (α * s ^ (α - 1)) * (a * θ) ^ (1 - α)) s ∧
      s * (μ * (α * s ^ (α - 1)) * (a * θ) ^ (1 - α)) /
        (dm_cdMatching μ α hμ hα0 hα1).M s (a * θ) = α := by
  have hder := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')).const_mul μ).mul_const
    ((a * θ) ^ (1 - α))
  refine ⟨hder, ?_⟩
  change s * (μ * (α * s ^ (α - 1)) * (a * θ) ^ (1 - α)) / (μ * s ^ α * (a * θ) ^ (1 - α)) = α
  have hY : 0 < (a * θ) ^ (1 - α) := by positivity
  have hsα : 0 < s ^ α := by positivity
  rw [Real.rpow_sub_one hs.ne']
  field_simp

/-- Pissarides, (5.8), p. 126: the Beveridge curve. Flows into unemployment equal flows out,
`λ(1 − u) = θq(s, a, θ)u`, iff `u = λ/(λ + θq(s, a, θ))`, and this rate lies in `(0, 1)`
(Ch. 1 `eq_1_5`). -/
theorem eq_5_8 (MF : DMMatchingFn) {lam s a θ u : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (ha : 0 < a) (hθ : 0 < θ) :
    (lam * (1 - u) = θ * matching_q MF s a θ * u ↔
        u = lam / (lam + θ * matching_q MF s a θ)) ∧
      0 < lam / (lam + θ * matching_q MF s a θ) ∧
      lam / (lam + θ * matching_q MF s a θ) < 1 := by
  have hf : 0 < θ * matching_q MF s a θ := mul_pos hθ (MF.pos _ _ (div_pos hs hθ) ha)
  have h := Pissarides.LaborMarket.eq_1_5 (u := u) hlam hf
  exact h

/-- Pissarides, p. 126: intensity and advertising are shift variables of the Beveridge curve:
steady-state unemployment `λ/(λ + qʷ(s, a, θ))` strictly falls when `s`, `a` or `θ` rises. -/
theorem matching_beveridge_shift (MF : DMMatchingFn) {lam s a θ s' a' θ' : ℝ} (hlam : 0 < lam)
    (hs : 0 < s) (ha : 0 < a) (hθ : 0 < θ) (hss : s ≤ s') (haa : a ≤ a') (hθθ : θ ≤ θ')
    (hne : s < s' ∨ a < a' ∨ θ < θ') :
    lam / (lam + matching_qw MF s' a' θ') < lam / (lam + matching_qw MF s a θ) := by
  have h0 : 0 < matching_qw MF s a θ := MF.pos _ _ hs (mul_pos ha hθ)
  have hle1 : matching_qw MF s a θ ≤ matching_qw MF s' a θ := by
    rcases hss.lt_or_eq with h | h
    · exact ((matching_qw_mono MF hs ha hθ).1 s' h).le
    · rw [h]
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  have hle2 : matching_qw MF s' a θ ≤ matching_qw MF s' a' θ := by
    rcases haa.lt_or_eq with h | h
    · exact ((matching_qw_mono MF hs' ha hθ).2.1 a' h).le
    · rw [h]
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  have hle3 : matching_qw MF s' a' θ ≤ matching_qw MF s' a' θ' := by
    rcases hθθ.lt_or_eq with h | h
    · exact ((matching_qw_mono MF hs' ha' hθ).2.2 θ' h).le
    · rw [h]
  have hlt : matching_qw MF s a θ < matching_qw MF s' a' θ' := by
    rcases hne with h | h | h
    · have := (matching_qw_mono MF hs ha hθ).1 s' h; linarith
    · have := (matching_qw_mono MF hs' ha hθ).2.1 a' h; linarith
    · have := (matching_qw_mono MF hs' ha' hθ).2.2 θ' h; linarith
  apply div_lt_div_of_pos_left hlam (by linarith) (by linarith)

end Pissarides.SearchIntensity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §§5.2–5.3: the choice of search intensity and of job advertising

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §5.2, pp. 126–129, and §5.3,
pp. 129–131. Both choices have the same structure: an agent whose Poisson rate is linear in its
own intensity `x`, `kx`, pays a flow cost `C(x)` and has the asset equation
`rV = y − C(x) + kx(X − V)`, with the value `X` of the other state taken as given. For the worker
`x = sᵢ`, `y = z`, `C = σ(·, z)`, `X = W`, `k = m(su, av)/(su)`; for the firm `x = aⱼ`, `y = 0`,
`C = pc(·)`, `X = J`, `k = m(su, av)/(av)`.

* `choice_value`, `choice_value_eq`, `choice_value_hasDerivAt`: the value
  `V(x) = (y − C(x) + kxX)/(r + kx)` and its derivative `(−C′(x) + k(X − V(x)))/(r + kx)`.
* `choice_optimum_iff`, `choice_optimum_unique`: for convex `C` the first-order condition
  `−C′(x) + k(X − V(x)) = 0` holds iff `x` maximises `V`; for strictly convex `C` the maximiser is
  unique. `choice_linear`, `choice_linear_foc`, `choice_linear_example`: with linear cost
  (`σ_ss = 0`, allowed by (5.9)) `V` is constant or strictly monotone, and if the first-order
  condition holds anywhere every intensity is optimal, so (5.11) has no unique solution.
* Worker: (5.10)–(5.14) (`eq_5_10`, `eq_5_11`, `eq_5_12`, `eq_5_13`, `eq_5_14`); `choice_psi`:
  (5.14) multiplied by `r + λ + qʷ` is `ψ(s) = k(w − z + σ(s)) − σ′(s)(r + λ + ks) = 0`
  (`choice_psi_iff`), and `ψ` is strictly decreasing when `σ_ss > 0` (`choice_psi_strictAnti`).
* Partial statics of the solution of (5.14) (p. 128): it rises with `w`
  (`choice_statics_y`), falls with `r` and `λ` (`choice_statics_R`), rises with the rate per
  unit of search `k` (`choice_statics_k`), hence with `θ` and `a` (`choice_statics_theta`,
  `choice_statics_a`); it falls with `z` when `σ_sz ≥ 0` AND `σ_z ≤ 1`
  (`choice_statics_z`), and `choice_statics_z_counter` shows that `σ_sz ≥ 0` alone does not
  suffice.
* Firm: (5.15)–(5.22) (`eq_5_16`, `eq_5_17`, `eq_5_18`, `eq_5_19`, `eq_5_20`, `eq_5_21`,
  `eq_5_22`); partial statics of (5.20) in `p` (`choice_firm_statics_p`) and, through the generic
  results, in `w`, `r`, `λ`, `s`, `θ`; with free entry the advertising rule `c′(a)a = c(a)` has at
  most one solution (`choice_adv_unique`) and minimises the cost per efficiency unit `c(a)/a`
  (`choice_adv_min`).

Departures. The cost assumptions (5.9) and (5.15) are imposed as convexity on `x > 0` with a
derivative there; `σ_ss > 0` is strict convexity. The partial statics are statements about the
solution of the optimality condition holding the market variables (including the averages `s`,
`a`) fixed. (5.20) uses `rJ = p − w + λ(V − J)`, which is Ch. 1's (1.7)–(1.8) when `V = 0`.
-/

namespace Pissarides.SearchIntensity

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (5.10) and (5.16), pp. 127 and 129: the value `V(x) = (y − C(x) + kxX)/(r + kx)`
of an agent searching with intensity `x` at rate `kx`, flow income `y`, flow cost `C(x)` and value
`X` of a match. -/
noncomputable def choice_value (r y k X : ℝ) (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  (y - C x + k * x * X) / (r + k * x)

/-- Pissarides, (5.10), p. 127: `V` solves the asset equation `rV = y − C(x) + kx(X − V)` iff it
is `choice_value`. -/
theorem choice_value_eq {r y k X V : ℝ} {C : ℝ → ℝ} {x : ℝ} (h : r + k * x ≠ 0) :
    r * V = y - C x + k * x * (X - V) ↔ V = choice_value r y k X C x := by
  rw [choice_value, eq_div_iff h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (5.11), p. 127: the derivative of the value in the own intensity,
`V′(x) = (−C′(x) + k(X − V(x)))/(r + kx)`. -/
theorem choice_value_hasDerivAt {r y k X x c' : ℝ} {C : ℝ → ℝ} (h : r + k * x ≠ 0)
    (hC : HasDerivAt C c' x) :
    HasDerivAt (choice_value r y k X C) ((-c' + k * (X - choice_value r y k X C x)) /
      (r + k * x)) x := by
  have hN : HasDerivAt (fun t ↦ y - C t + k * t * X) (-c' + k * X) x := by
    have h1 := ((hasDerivAt_const x y).sub hC).add
      (((hasDerivAt_id x).const_mul k).mul_const X)
    convert h1 using 1
    · funext t; simp only [Pi.add_apply, Pi.sub_apply, id]
    · ring
  have hD : HasDerivAt (fun t ↦ r + k * t) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).const_add r
  have hq := hN.div hD h
  have e : ((-c' + k * X) * (r + k * x) - (y - C x + k * x * X) * k) / (r + k * x) ^ 2 =
      (-c' + k * (X - choice_value r y k X C x)) / (r + k * x) := by
    rw [choice_value]
    field_simp
    ring
  rw [e] at hq
  exact hq

/-- Pissarides, (5.9), p. 127: a convex differentiable cost lies above its tangent lines,
`C(x₀) + C′(x₀)(x − x₀) ≤ C(x)` on `x, x₀ > 0`. -/
theorem choice_tangent {C : ℝ → ℝ} {x₀ x c' : ℝ} (hC : ConvexOn ℝ (Set.Ioi 0) C)
    (hx₀ : 0 < x₀) (hx : 0 < x) (hd : HasDerivAt C c' x₀) : C x₀ + c' * (x - x₀) ≤ C x := by
  rcases lt_trichotomy x₀ x with h | h | h
  · have hs := hC.le_slope_of_hasDerivAt hx₀ hx h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at hs
    linarith
  · rw [h]; simp
  · have hs := hC.slope_le_of_hasDerivAt hx hx₀ h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at hs
    linarith

/-- Pissarides, p. 128 (`σ_ss > 0`): a strictly convex cost lies strictly above its tangent lines
away from the point of tangency. -/
theorem choice_tangent_strict {C : ℝ → ℝ} {x₀ x c' : ℝ} (hC : StrictConvexOn ℝ (Set.Ioi 0) C)
    (hx₀ : 0 < x₀) (hx : 0 < x) (hne : x ≠ x₀) (hd : HasDerivAt C c' x₀) :
    C x₀ + c' * (x - x₀) < C x := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := hC.slope_lt_of_hasDerivAt hx hx₀ h hd
    rw [slope_def_field, div_lt_iff₀ (by linarith)] at hs
    linarith
  · have hs := hC.lt_slope_of_hasDerivAt hx₀ hx h hd
    rw [slope_def_field, lt_div_iff₀ (by linarith)] at hs
    linarith

/-- Pissarides, p. 128 (`σ_ss ≥ 0`, resp. `> 0`): the marginal cost of a convex cost is
nondecreasing, and strictly increasing for a strictly convex cost. -/
theorem choice_deriv_mono {C C' : ℝ → ℝ} {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ < x₂)
    (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x) :
    (ConvexOn ℝ (Set.Ioi 0) C → C' x₁ ≤ C' x₂) ∧
      (StrictConvexOn ℝ (Set.Ioi 0) C → C' x₁ < C' x₂) := by
  have hx₂ : (0 : ℝ) < x₂ := by linarith
  refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · exact (hC.le_slope_of_hasDerivAt hx₁ hx₂ hx (hd x₁ hx₁)).trans
      (hC.slope_le_of_hasDerivAt hx₁ hx₂ hx (hd x₂ hx₂))
  · exact (hC.lt_slope_of_hasDerivAt hx₁ hx₂ hx (hd x₁ hx₁)).trans
      (hC.slope_lt_of_hasDerivAt hx₁ hx₂ hx (hd x₂ hx₂))

/-- Pissarides, (5.11), p. 127 (sufficiency): with a convex cost, an intensity `x₀ > 0` at which
`−C′(x₀) + k(X − V(x₀)) = 0` maximises the value over all `x > 0`. -/
theorem choice_optimum {r y k X x₀ c' : ℝ} {C : ℝ → ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hC : ConvexOn ℝ (Set.Ioi 0) C) (hx₀ : 0 < x₀) (hd : HasDerivAt C c' x₀)
    (hfoc : -c' + k * (X - choice_value r y k X C x₀) = 0) :
    ∀ x, 0 < x → choice_value r y k X C x ≤ choice_value r y k X C x₀ := by
  intro x hx
  set V₀ := choice_value r y k X C x₀ with hV₀
  have hD₀ : 0 < r + k * x₀ := by positivity
  have hD : 0 < r + k * x := by positivity
  have hdef : y - C x₀ + k * x₀ * X = V₀ * (r + k * x₀) := by
    rw [hV₀, choice_value]; field_simp
  have ht := choice_tangent hC hx₀ hx hd
  rw [choice_value, div_le_iff₀ hD]
  have hc' : c' = k * (X - V₀) := by linarith
  rw [hc'] at ht
  nlinarith

/-- Pissarides, p. 128: "the optimum in (5.11) is unique because the cost ... is increasing at the
margin": with a strictly convex cost (`σ_ss > 0`) every other intensity gives a strictly lower
value. -/
theorem choice_optimum_unique {r y k X x₀ c' : ℝ} {C : ℝ → ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hx₀ : 0 < x₀) (hd : HasDerivAt C c' x₀)
    (hfoc : -c' + k * (X - choice_value r y k X C x₀) = 0) :
    ∀ x, 0 < x → x ≠ x₀ → choice_value r y k X C x < choice_value r y k X C x₀ := by
  intro x hx hne
  set V₀ := choice_value r y k X C x₀ with hV₀
  have hD₀ : 0 < r + k * x₀ := by positivity
  have hD : 0 < r + k * x := by positivity
  have hdef : y - C x₀ + k * x₀ * X = V₀ * (r + k * x₀) := by
    rw [hV₀, choice_value]; field_simp
  have ht := choice_tangent_strict hC hx₀ hx hne hd
  rw [choice_value, div_lt_iff₀ hD]
  have hc' : c' = k * (X - V₀) := by linarith
  rw [hc'] at ht
  nlinarith

/-- Pissarides, (5.11), p. 127: with a convex cost the first-order condition
`−C′(x₀) + k(X − V(x₀)) = 0` is necessary and sufficient for `x₀ > 0` to maximise the value. -/
theorem choice_optimum_iff {r y k X x₀ c' : ℝ} {C : ℝ → ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hC : ConvexOn ℝ (Set.Ioi 0) C) (hx₀ : 0 < x₀) (hd : HasDerivAt C c' x₀) :
    (∀ x, 0 < x → choice_value r y k X C x ≤ choice_value r y k X C x₀) ↔
      -c' + k * (X - choice_value r y k X C x₀) = 0 := by
  refine ⟨fun hmax ↦ ?_, choice_optimum hr hk hC hx₀ hd⟩
  have hD₀ : 0 < r + k * x₀ := by positivity
  have hloc : IsLocalMax (choice_value r y k X C) x₀ := by
    filter_upwards [Ioi_mem_nhds hx₀] with x hx
    exact hmax x hx
  have h0 := hloc.hasDerivAt_eq_zero (choice_value_hasDerivAt hD₀.ne' hd)
  rwa [div_eq_zero_iff, or_iff_left hD₀.ne'] at h0

/-- Pissarides, (5.9) and p. 128 (the degenerate case `σ_ss = 0`): with a linear cost
`C(x) = c₀ + c₁x` the value is constant or strictly monotone on `x > 0`, since
`V(x₂) − V(x₁) = (x₂ − x₁)((kX − c₁)r − (y − c₀)k)/((r + kx₁)(r + kx₂))`. -/
theorem choice_linear {r y k X c₀ c₁ : ℝ} (hr : 0 < r) (hk : 0 ≤ k) :
    (∀ x, 0 < x → choice_value r y k X (fun t ↦ c₀ + c₁ * t) x =
        choice_value r y k X (fun t ↦ c₀ + c₁ * t) 1) ∨
      StrictMonoOn (choice_value r y k X (fun t ↦ c₀ + c₁ * t)) (Set.Ioi 0) ∨
      StrictAntiOn (choice_value r y k X (fun t ↦ c₀ + c₁ * t)) (Set.Ioi 0) := by
  set g := (k * X - c₁) * r - (y - c₀) * k with hg
  have key : ∀ x₁ x₂ : ℝ, 0 < x₁ → 0 < x₂ →
      choice_value r y k X (fun t ↦ c₀ + c₁ * t) x₂ -
        choice_value r y k X (fun t ↦ c₀ + c₁ * t) x₁ =
        (x₂ - x₁) * g / ((r + k * x₁) * (r + k * x₂)) := by
    intro x₁ x₂ h₁ h₂
    have : 0 < r + k * x₁ := by positivity
    have : 0 < r + k * x₂ := by positivity
    simp only [choice_value, hg]
    field_simp
    ring
  rcases lt_trichotomy g 0 with hg0 | hg0 | hg0
  · refine Or.inr (Or.inr fun x₁ h₁ x₂ h₂ h ↦ ?_)
    have h₁' : (0 : ℝ) < x₁ := h₁
    have h₂' : (0 : ℝ) < x₂ := h₂
    have hk := key x₁ x₂ h₁' h₂'
    have : (x₂ - x₁) * g / ((r + k * x₁) * (r + k * x₂)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hg0) (by positivity)
    linarith
  · refine Or.inl fun x hx ↦ ?_
    have hk := key 1 x one_pos hx
    rw [hg0, mul_zero, zero_div] at hk
    linarith
  · refine Or.inr (Or.inl fun x₁ h₁ x₂ h₂ h ↦ ?_)
    have h₁' : (0 : ℝ) < x₁ := h₁
    have h₂' : (0 : ℝ) < x₂ := h₂
    have hk := key x₁ x₂ h₁' h₂'
    have : 0 < (x₂ - x₁) * g / ((r + k * x₁) * (r + k * x₂)) :=
      div_pos (mul_pos (by linarith) hg0) (by positivity)
    linarith

/-- Pissarides, p. 128 (the degenerate case `σ_ss = 0`): with a linear cost, if the first-order
condition (5.11) holds at one intensity then the value is the same at every intensity, so every
`x > 0` is optimal and the optimum is not unique. -/
theorem choice_linear_foc {r y k X c₀ c₁ x₀ : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hx₀ : 0 < x₀)
    (hfoc : -c₁ + k * (X - choice_value r y k X (fun t ↦ c₀ + c₁ * t) x₀) = 0) :
    ∀ x, 0 < x → choice_value r y k X (fun t ↦ c₀ + c₁ * t) x =
      choice_value r y k X (fun t ↦ c₀ + c₁ * t) x₀ := by
  intro x hx
  set V₀ := choice_value r y k X (fun t ↦ c₀ + c₁ * t) x₀ with hV₀
  have hD₀ : 0 < r + k * x₀ := by positivity
  have hD : 0 < r + k * x := by positivity
  have hdef : y - (c₀ + c₁ * x₀) + k * x₀ * X = V₀ * (r + k * x₀) := by
    rw [hV₀, choice_value]; field_simp
  rw [choice_value, div_eq_iff hD.ne']
  have hc : c₁ = k * (X - V₀) := by linarith
  rw [hc] at hdef ⊢
  linarith

/-- Pissarides, (5.9) and p. 128 (counterexample to uniqueness when only `σ_ss ≥ 0`): the cost
`σ(s) = s` satisfies (5.9) (`σ_s = 1 > 0`, `σ_ss = 0`); with `r = 1`, `k = 1`, `z = 1`, `W = 2`
the value is `U(s) = 1` for every `s > 0`, and the first-order condition (5.11) holds at every
`s`: every intensity is optimal. -/
theorem choice_linear_example :
    ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ 0 + 1 * t) ∧
      ∀ x : ℝ, 0 < x → choice_value 1 1 1 2 (fun t ↦ 0 + 1 * t) x = 1 ∧
        -1 + 1 * (2 - choice_value 1 1 1 2 (fun t ↦ 0 + 1 * t) x) = 0 := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  · have hv : choice_value 1 1 1 2 (fun t ↦ 0 + 1 * t) x = 1 := by
      have : (1 : ℝ) + 1 * x ≠ 0 := by positivity
      simp only [choice_value]
      field_simp
      ring
    refine ⟨hv, ?_⟩
    rw [hv]; norm_num

/-- Pissarides, (5.10), p. 127: the unemployed worker's asset equation
`rUᵢ = z − σ(sᵢ) + qᵢʷ(W − Uᵢ)` with `qᵢʷ` from (5.2) has the solution
`Uᵢ = (z − σ(sᵢ) + ksᵢW)/(r + ksᵢ)`, `k = m(su, av)/(su)`. -/
theorem eq_5_10 (MF : DMMatchingFn) {r z W U si s a u v : ℝ} {σ : ℝ → ℝ}
    (h : r + MF.M (s * u) (a * v) / (s * u) * si ≠ 0) :
    r * U = z - σ si + matching_qwi MF si s a u v * (W - U) ↔
      U = choice_value r z (MF.M (s * u) (a * v) / (s * u)) W σ si := by
  rw [(eq_5_2 MF si s a u v).1, ← choice_value_eq h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (5.11), p. 127: with a convex search cost, the intensity `sᵢ > 0` maximises
`Uᵢ` iff `−σ_s(sᵢ) + (∂qᵢʷ/∂sᵢ)(W − Uᵢ) = 0`, where `∂qᵢʷ/∂sᵢ = m(su, av)/(su)` (`eq_5_2`). -/
theorem eq_5_11 (MF : DMMatchingFn) {r z W si s a u v σs : ℝ} {σ : ℝ → ℝ} (hr : 0 < r)
    (hs : 0 < s) (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hσ : ConvexOn ℝ (Set.Ioi 0) σ)
    (hsi : 0 < si) (hd : HasDerivAt σ σs si) :
    (∀ x, 0 < x → choice_value r z (MF.M (s * u) (a * v) / (s * u)) W σ x ≤
        choice_value r z (MF.M (s * u) (a * v) / (s * u)) W σ si) ↔
      -σs + MF.M (s * u) (a * v) / (s * u) *
        (W - choice_value r z (MF.M (s * u) (a * v) / (s * u)) W σ si) = 0 := by
  have hk : 0 ≤ MF.M (s * u) (a * v) / (s * u) :=
    (div_pos (MF.pos _ _ (mul_pos hs hu) (mul_pos ha hv)) (mul_pos hs hu)).le
  exact choice_optimum_iff hr hk hσ hsi hd

/-- Pissarides, (5.12), p. 128: at `sᵢ = s`, `∂qᵢʷ/∂sᵢ = qʷ(s, a, θ)/s`, `θ = v/u`. -/
theorem eq_5_12 (MF : DMMatchingFn) {s a u v : ℝ} (hs : 0 < s) (ha : 0 < a) (hu : 0 < u)
    (hv : 0 < v) :
    HasDerivAt (fun x ↦ matching_qwi MF x s a u v) (matching_qw MF s a (v / u) / s) s := by
  have h := (eq_5_2 MF s s a u v).2
  have e : MF.M (s * u) (a * v) / (s * u) = matching_qw MF s a (v / u) / s := by
    rw [← (eq_5_4 MF hs ha hu hv).2]
    field_simp
  rwa [e] at h

/-- Pissarides, (5.13), p. 128: from `rU = z − σ + qʷ(W − U)` and `rW = w + λ(U − W)`,
`W − U = (w − z + σ)/(r + λ + qʷ)` (Ch. 1 (1.12)–(1.13), `eq_1_12_13`, with income `z − σ`). -/
theorem eq_5_13 {r lam z σ w qw U W : ℝ} (hs : 0 < r + lam + qw)
    (h10 : r * U = z - σ + qw * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    W - U = (w - z + σ) / (r + lam + qw) := by
  have h := (Pissarides.LaborMarket.eq_1_12_13 hs h10 h11).1
  rw [h]
  ring

/-- Pissarides, (5.14), p. 128: substituting (5.12) and (5.13) into (5.11), the optimal intensity
satisfies `−σ_s(s) + ((w − z + σ(s))/(r + λ + qʷ)) qʷ/s = 0`. -/
theorem eq_5_14 {r lam z σ σs w qw s U W : ℝ} (hs : 0 < r + lam + qw)
    (h10 : r * U = z - σ + qw * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    -σs + qw / s * (W - U) = 0 ↔ -σs + (w - z + σ) / (r + lam + qw) * (qw / s) = 0 := by
  rw [eq_5_13 hs h10 h11]
  constructor <;> intro h <;> linarith

/-- Pissarides, (5.14) and (5.20), pp. 128 and 130: the optimality condition multiplied by
`R + kx`, `ψ(x) = k(y + C(x)) − C′(x)(R + kx)`; for the worker `y = w − z`, `C = σ`,
`R = r + λ`, `k = qʷ/s`. -/
noncomputable def choice_psi (R y k : ℝ) (C C' : ℝ → ℝ) (x : ℝ) : ℝ :=
  k * (y + C x) - C' x * (R + k * x)

/-- Pissarides, (5.14), p. 128: with `qʷ = ks`, (5.14) holds iff `ψ(s) = 0`. -/
theorem choice_psi_iff {R y k s : ℝ} {C C' : ℝ → ℝ} (hs : 0 < s) (hD : 0 < R + k * s) :
    -C' s + (y + C s) / (R + k * s) * (k * s / s) = 0 ↔ choice_psi R y k C C' s = 0 := by
  rw [choice_psi]
  have e : -C' s + (y + C s) / (R + k * s) * (k * s / s) =
      (k * (y + C s) - C' s * (R + k * s)) / (R + k * s) := by
    field_simp
    ring
  rw [e, div_eq_zero_iff, or_iff_left hD.ne']

/-- Pissarides, p. 128: when the cost is strictly convex (`σ_ss > 0`), `ψ` is strictly decreasing
on `x > 0` (its derivative is `−C″(x)(R + kx)`), so (5.14) has at most one solution. -/
theorem choice_psi_strictAnti {R y k : ℝ} {C C' : ℝ → ℝ} (hR : 0 < R) (hk : 0 ≤ k)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x) :
    StrictAntiOn (choice_psi R y k C C') (Set.Ioi 0) := by
  intro x₁ h₁ x₂ h₂ h
  have h₁' : (0 : ℝ) < x₁ := h₁
  have h₂' : (0 : ℝ) < x₂ := h₂
  have hm := (choice_deriv_mono h₁' h (fun x hx ↦ hd x hx)).2 hC
  have ht := choice_tangent hC.convexOn h₂' h₁' (hd x₂ h₂')
  simp only [choice_psi]
  have e1 : 0 ≤ k * (x₁ * (C' x₂ - C' x₁)) := mul_nonneg hk (mul_nonneg h₁'.le (by linarith))
  have e2 : 0 ≤ k * (C x₁ - C x₂ - C' x₂ * (x₁ - x₂)) := mul_nonneg hk (by linarith)
  nlinarith

/-- Pissarides, p. 128: the comparison principle behind the partial statics. If `Ψ` is strictly
decreasing on `x > 0`, `Ψ(x₂) = 0` and `Ψ(x₁) > 0`, then `x₁ < x₂`. -/
theorem choice_root_lt {Ψ : ℝ → ℝ} {x₁ x₂ : ℝ} (hΨ : StrictAntiOn Ψ (Set.Ioi 0)) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (h₂ : Ψ x₂ = 0) (h₁ : 0 < Ψ x₁) : x₁ < x₂ := by
  by_contra hc
  rcases (not_lt.mp hc).lt_or_eq with h | h
  · have := hΨ hx₂ hx₁ h; linarith
  · rw [h] at h₂; linarith

/-- Pissarides, p. 128: the solution of (5.14) rises with the net return `y = w − z`, so "an
increase in the wage increases search intensity" (and, for the firm's (5.20) with `y = p − w`,
a lower wage raises advertising, p. 130). -/
theorem choice_statics_y {R k y₁ y₂ x₁ x₂ : ℝ} {C C' : ℝ → ℝ} (hR : 0 < R) (hk : 0 < k)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy : y₁ < y₂) (h₁ : choice_psi R y₁ k C C' x₁ = 0)
    (h₂ : choice_psi R y₂ k C C' x₂ = 0) : x₁ < x₂ := by
  refine choice_root_lt (choice_psi_strictAnti hR hk.le hC hd) hx₁ hx₂ h₂ ?_
  simp only [choice_psi] at h₁ ⊢
  nlinarith

/-- Pissarides, pp. 128 and 130: the solution of (5.14) (and of (5.20)) falls when the rate of
discount `r` or of job loss `λ` rises, i.e. when `R = r + λ` rises (given `C′ > 0`). -/
theorem choice_statics_R {R₁ R₂ k y x₁ x₂ : ℝ} {C C' : ℝ → ℝ} (hR : 0 < R₁) (hk : 0 ≤ k)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x)
    (hpos : ∀ x, 0 < x → 0 < C' x) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hRR : R₁ < R₂)
    (h₁ : choice_psi R₁ y k C C' x₁ = 0) (h₂ : choice_psi R₂ y k C C' x₂ = 0) : x₂ < x₁ := by
  refine choice_root_lt (choice_psi_strictAnti hR hk hC hd) hx₂ hx₁ h₁ ?_
  have hc := hpos x₂ hx₂
  simp only [choice_psi] at h₂ ⊢
  nlinarith

/-- Pissarides, pp. 128–130: the solution of (5.14) (and of (5.20)) rises with the rate `k` per
efficiency unit of search, since at a solution `y + C(x) − C′(x)x = C′(x)R/k > 0`. -/
theorem choice_statics_k {R k₁ k₂ y x₁ x₂ : ℝ} {C C' : ℝ → ℝ} (hR : 0 < R) (hk : 0 < k₁)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x)
    (hpos : ∀ x, 0 < x → 0 < C' x) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hkk : k₁ < k₂)
    (h₁ : choice_psi R y k₁ C C' x₁ = 0) (h₂ : choice_psi R y k₂ C C' x₂ = 0) : x₁ < x₂ := by
  refine choice_root_lt (choice_psi_strictAnti hR (by linarith) hC hd) hx₁ hx₂ h₂ ?_
  have hc := hpos x₁ hx₁
  simp only [choice_psi] at h₁ ⊢
  have hpsi : 0 < k₂ * (y + C x₁) - C' x₁ * (R + k₂ * x₁) := by
    have e2 : (k₂ * (y + C x₁) - C' x₁ * (R + k₂ * x₁)) * k₁ = (k₂ - k₁) * (C' x₁ * R) := by
      linear_combination k₂ * h₁
    have : 0 < (k₂ - k₁) * (C' x₁ * R) := by
      have := mul_pos hc hR
      exact mul_pos (by linarith) this
    rw [← e2] at this
    exact pos_of_mul_pos_left this hk.le
  exact hpsi

/-- Pissarides, p. 128: "an increase in labor-market tightness increases the intensity of
search": with the market intensity `s` fixed, the rate per unit of search
`k = qʷ(s, a, θ)/s` rises with `θ`, and so does the solution of (5.14). -/
theorem choice_statics_theta (MF : DMMatchingFn) {R y s a θ₁ θ₂ x₁ x₂ : ℝ} {C C' : ℝ → ℝ}
    (hR : 0 < R) (hs : 0 < s) (ha : 0 < a) (hθ : 0 < θ₁) (hθθ : θ₁ < θ₂)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x)
    (hpos : ∀ x, 0 < x → 0 < C' x) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (h₁ : choice_psi R y (matching_qw MF s a θ₁ / s) C C' x₁ = 0)
    (h₂ : choice_psi R y (matching_qw MF s a θ₂ / s) C C' x₂ = 0) : x₁ < x₂ :=
  choice_statics_k hR (div_pos (MF.pos _ _ hs (mul_pos ha hθ)) hs) hC hd hpos hx₁ hx₂
    (div_lt_div_of_pos_right ((matching_qw_mono MF hs ha hθ).2.2 θ₂ hθθ) hs) h₁ h₂

/-- Pissarides, p. 129: "the effect of job advertising on intensity": with `s` and `θ` fixed,
`k = qʷ(s, a, θ)/s` rises with `a`, and so does the solution of (5.14). -/
theorem choice_statics_a (MF : DMMatchingFn) {R y s a₁ a₂ θ x₁ x₂ : ℝ} {C C' : ℝ → ℝ}
    (hR : 0 < R) (hs : 0 < s) (ha : 0 < a₁) (hθ : 0 < θ) (haa : a₁ < a₂)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x)
    (hpos : ∀ x, 0 < x → 0 < C' x) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (h₁ : choice_psi R y (matching_qw MF s a₁ θ / s) C C' x₁ = 0)
    (h₂ : choice_psi R y (matching_qw MF s a₂ θ / s) C C' x₂ = 0) : x₁ < x₂ :=
  choice_statics_k hR (div_pos (MF.pos _ _ hs (mul_pos ha hθ)) hs) hC hd hpos hx₁ hx₂
    (div_lt_div_of_pos_right ((matching_qw_mono MF hs ha hθ).2.1 a₂ haa) hs) h₁ h₂

/-- Pissarides, p. 128 (corrected): "an increase in unemployment income has the opposite effect
(under the assumption `σ_sz ≥ 0`)". The solution of (5.14), with cost `σ(s, z)`, does not rise
with `z` provided `σ_sz ≥ 0` (here: `σ_s(s, z₁) ≤ σ_s(s, z₂)`) AND `σ_z ≤ 1`
(`σ(s, z₂) − σ(s, z₁) ≤ z₂ − z₁`); it strictly falls if either inequality is strict at `s₂`. -/
theorem choice_statics_z {R w k z₁ z₂ x₁ x₂ : ℝ} {σ σs : ℝ → ℝ → ℝ} (hR : 0 < R) (hk : 0 < k)
    (hσ : StrictConvexOn ℝ (Set.Ioi 0) (fun s ↦ σ s z₁))
    (hd : ∀ x, 0 < x → HasDerivAt (fun s ↦ σ s z₁) (σs x z₁) x)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hz1 : σ x₂ z₂ - σ x₂ z₁ ≤ z₂ - z₁) (hsz : σs x₂ z₁ ≤ σs x₂ z₂)
    (h₁ : choice_psi R (w - z₁) k (fun s ↦ σ s z₁) (fun s ↦ σs s z₁) x₁ = 0)
    (h₂ : choice_psi R (w - z₂) k (fun s ↦ σ s z₂) (fun s ↦ σs s z₂) x₂ = 0) :
    x₂ ≤ x₁ ∧ (σ x₂ z₂ - σ x₂ z₁ < z₂ - z₁ ∨ σs x₂ z₁ < σs x₂ z₂ → x₂ < x₁) := by
  have hanti := choice_psi_strictAnti (y := w - z₁) hR hk.le hσ hd
  have hD : 0 < R + k * x₂ := by positivity
  have hdiff : choice_psi R (w - z₂) k (fun s ↦ σ s z₂) (fun s ↦ σs s z₂) x₂ -
      choice_psi R (w - z₁) k (fun s ↦ σ s z₁) (fun s ↦ σs s z₁) x₂ =
      -k * ((z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁)) - (σs x₂ z₂ - σs x₂ z₁) * (R + k * x₂) := by
    simp only [choice_psi]; ring
  have hle : -k * ((z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁)) - (σs x₂ z₂ - σs x₂ z₁) * (R + k * x₂) ≤ 0 := by
    have := mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ (z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁))
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ σs x₂ z₂ - σs x₂ z₁) hD.le
    linarith
  have hweak : x₂ ≤ x₁ := by
    by_contra hc
    have hlt := hanti hx₁ hx₂ (not_le.mp hc)
    linarith
  refine ⟨hweak, fun hstr ↦ ?_⟩
  · have hlt :
        -k * ((z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁)) - (σs x₂ z₂ - σs x₂ z₁) * (R + k * x₂) < 0 := by
      rcases hstr with h | h
      · have := mul_pos hk (by linarith : (0 : ℝ) < (z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁))
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ σs x₂ z₂ - σs x₂ z₁) hD.le
        linarith
      · have := mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ (z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁))
        have := mul_pos (by linarith : (0 : ℝ) < σs x₂ z₂ - σs x₂ z₁) hD
        linarith
    rcases hweak.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at h₁
      linarith

/-- Pissarides, p. 128 (counterexample: `σ_sz ≥ 0` alone does not suffice). The cost
`σ(s, z) = 2z + s²/2` satisfies (5.9) (`σ_s = s > 0`, `σ_ss = 1`, `σ_z = 2 ≥ 0`, `σ_sz = 0`) but
`σ_z > 1`. With `r + λ = 1`, `k = 1`, `w = 1` the unique solution of (5.14) is `s = 1` at
`z = 1/2` and `s = 2` at `z = 3`: intensity rises with unemployment income. -/
theorem choice_statics_z_counter :
    (∀ z : ℝ, StrictConvexOn ℝ (Set.Ioi 0) (fun s : ℝ ↦ 2 * z + s ^ 2 / 2)) ∧
      (∀ z x : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * z + s ^ 2 / 2) x x) ∧
      choice_psi 1 (1 - 1 / 2) 1 (fun s ↦ 2 * (1 / 2) + s ^ 2 / 2) id 1 = 0 ∧
      choice_psi 1 (1 - 3) 1 (fun s ↦ 2 * 3 + s ^ 2 / 2) id 2 = 0 ∧
      (∀ x : ℝ, 0 < x → choice_psi 1 (1 - 1 / 2) 1 (fun s ↦ 2 * (1 / 2) + s ^ 2 / 2) id x = 0 →
        x = 1) ∧
      (∀ x : ℝ, 0 < x → choice_psi 1 (1 - 3) 1 (fun s ↦ 2 * 3 + s ^ 2 / 2) id x = 0 → x = 2) := by
  have hconv : ∀ z : ℝ, StrictConvexOn ℝ (Set.Ioi 0) (fun s : ℝ ↦ 2 * z + s ^ 2 / 2) := by
    intro z
    have h := (Even.strictConvexOn_pow (n := 2) even_two (by norm_num)).subset
      (Set.subset_univ (Set.Ioi (0 : ℝ))) (convex_Ioi 0)
    refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have h1 := h.2 hx hy hxy ha hb hab
    have h2 : a * (2 * z) + b * (2 * z) = 2 * z := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul] at h1 ⊢
    linarith
  have hder : ∀ z x : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * z + s ^ 2 / 2) x x := by
    intro z x
    have := ((hasDerivAt_pow 2 x).div_const 2).const_add (2 * z)
    convert this using 1
    simp
  have hroot : ∀ (z s₀ : ℝ), 0 < s₀ →
      choice_psi 1 (1 - z) 1 (fun s ↦ 2 * z + s ^ 2 / 2) id s₀ = 0 →
      ∀ x : ℝ, 0 < x → choice_psi 1 (1 - z) 1 (fun s ↦ 2 * z + s ^ 2 / 2) id x = 0 → x = s₀ := by
    intro z s₀ hs₀ h0 x hx h
    have hanti := choice_psi_strictAnti (y := 1 - z) (C' := id) one_pos zero_le_one (hconv z)
      (fun x _ ↦ hder z x)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := hanti hx hs₀ hl; linarith
    · have := hanti hs₀ hx hl; linarith
  have r1 : choice_psi 1 (1 - 1 / 2) 1 (fun s ↦ 2 * (1 / 2) + s ^ 2 / 2) id 1 = 0 := by
    norm_num [choice_psi]
  have r2 : choice_psi 1 (1 - 3) 1 (fun s ↦ 2 * 3 + s ^ 2 / 2) id 2 = 0 := by
    norm_num [choice_psi]
  exact ⟨hconv, hder, r1, r2, hroot (1 / 2) 1 one_pos r1, hroot 3 2 two_pos r2⟩

/-- Pissarides, (5.16), p. 129: the vacancy's asset equation `rVⱼ = −pc(aⱼ) + qⱼ(J − Vⱼ)` with
`qⱼ` from (5.3) has the solution `Vⱼ = (−pc(aⱼ) + κaⱼJ)/(r + κaⱼ)`, `κ = m(su, av)/(av)`. -/
theorem eq_5_16 (MF : DMMatchingFn) {r p J V aj s a u v : ℝ} {c : ℝ → ℝ}
    (h : r + MF.M (s * u) (a * v) / (a * v) * aj ≠ 0) :
    r * V = -(p * c aj) + matching_qj MF aj s a u v * (J - V) ↔
      V = choice_value r 0 (MF.M (s * u) (a * v) / (a * v)) J (fun x ↦ p * c x) aj := by
  rw [(eq_5_3 MF aj s a u v).1, ← choice_value_eq h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (5.15), p. 129: `p > 0` times a strictly convex advertising cost is strictly
convex. -/
theorem choice_strictConvex_mul {p : ℝ} {c : ℝ → ℝ} (hp : 0 < p)
    (hc : StrictConvexOn ℝ (Set.Ioi 0) c) : StrictConvexOn ℝ (Set.Ioi 0) (fun x ↦ p * c x) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hc.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith

/-- Pissarides, (5.17), p. 130: with a convex advertising cost, `aⱼ > 0` maximises `Vⱼ` iff
`−pc′(aⱼ) + (∂qⱼ/∂aⱼ)(J − Vⱼ) = 0`, where `∂qⱼ/∂aⱼ = κ = m(su, av)/(av)` (`eq_5_3`). -/
theorem eq_5_17 {r p J κ aj c' : ℝ} {c : ℝ → ℝ} (hr : 0 < r) (hp : 0 < p) (hκ : 0 ≤ κ)
    (hc : ConvexOn ℝ (Set.Ioi 0) c) (haj : 0 < aj) (hd : HasDerivAt c c' aj) :
    (∀ x, 0 < x → choice_value r 0 κ J (fun x ↦ p * c x) x ≤
        choice_value r 0 κ J (fun x ↦ p * c x) aj) ↔
      -(p * c') + κ * (J - choice_value r 0 κ J (fun x ↦ p * c x) aj) = 0 := by
  have hc' : ConvexOn ℝ (Set.Ioi 0) (fun x ↦ p * c x) := by
    simpa [smul_eq_mul] using hc.smul hp.le
  exact choice_optimum_iff hr hκ hc' haj (hd.const_mul p)

/-- Pissarides, (5.18), p. 130: at `aⱼ = a`, `∂qⱼ/∂aⱼ = q(s, a, θ)/a`, `θ = v/u`. -/
theorem eq_5_18 (MF : DMMatchingFn) {s a u v : ℝ} (hs : 0 < s) (ha : 0 < a) (hu : 0 < u)
    (hv : 0 < v) :
    HasDerivAt (fun x ↦ matching_qj MF x s a u v) (matching_q MF s a (v / u) / a) a := by
  have h := (eq_5_3 MF a s a u v).2
  have e : MF.M (s * u) (a * v) / (a * v) = matching_q MF s a (v / u) / a := by
    rw [← (eq_5_5 MF hs ha hu hv).2]
    field_simp
  rwa [e] at h

/-- Pissarides, (5.19), p. 130: by (5.18) the firm's first-order condition (5.17) at `aⱼ = a` is
`−pc′(a) + (q(s, a, θ)/a)(J − V) = 0`, and with a convex cost it characterises the optimum. -/
theorem eq_5_19 (MF : DMMatchingFn) {r p J s a u v c' : ℝ} {c : ℝ → ℝ} (hr : 0 < r)
    (hp : 0 < p) (hs : 0 < s) (ha : 0 < a) (hu : 0 < u) (hv : 0 < v)
    (hc : ConvexOn ℝ (Set.Ioi 0) c) (hd : HasDerivAt c c' a) :
    (∀ x, 0 < x → choice_value r 0 (matching_q MF s a (v / u) / a) J (fun x ↦ p * c x) x ≤
        choice_value r 0 (matching_q MF s a (v / u) / a) J (fun x ↦ p * c x) a) ↔
      -(p * c') + matching_q MF s a (v / u) / a *
        (J - choice_value r 0 (matching_q MF s a (v / u) / a) J (fun x ↦ p * c x) a) = 0 :=
  eq_5_17 hr hp (div_pos (MF.pos _ _ (div_pos hs (div_pos hv hu)) ha) ha).le hc ha hd

/-- Pissarides, (5.20), p. 130: from `rV = −pc(a) + q(J − V)` and `rJ = p − w + λ(V − J)`,
`J − V = (p − w + pc(a))/(r + λ + q)`, so (5.19) becomes
`−pc′(a) + ((p − w + pc(a))/(r + λ + q)) q/a = 0`. -/
theorem eq_5_20 {r lam p w ca c' q a J V : ℝ} (hs : 0 < r + lam + q)
    (h16 : r * V = -(p * ca) + q * (J - V)) (h8 : r * J = p - w + lam * (V - J)) :
    J - V = (p - w + p * ca) / (r + lam + q) ∧
      (-(p * c') + q / a * (J - V) = 0 ↔
        -(p * c') + (p - w + p * ca) / (r + lam + q) * (q / a) = 0) := by
  have hJV : J - V = (p - w + p * ca) / (r + lam + q) := by
    rw [eq_div_iff hs.ne']; linarith
  refine ⟨hJV, ?_⟩
  rw [hJV]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 130: "an increase in the marginal product of labor, `p`, ... increases job
advertising". With `ψ(a) = κ(p − w + pc(a)) − pc′(a)(r + λ + κa)` (the form of (5.20)), its
solution rises with `p` when the wage is positive. -/
theorem choice_firm_statics_p {R κ w p₁ p₂ a₁ a₂ : ℝ} {c c' : ℝ → ℝ} (hR : 0 < R) (hκ : 0 < κ)
    (hw : 0 < w) (hp : 0 < p₁) (hpp : p₁ < p₂) (hc : StrictConvexOn ℝ (Set.Ioi 0) c)
    (hd : ∀ x, 0 < x → HasDerivAt c (c' x) x) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h₁ : choice_psi R (p₁ - w) κ (fun x ↦ p₁ * c x) (fun x ↦ p₁ * c' x) a₁ = 0)
    (h₂ : choice_psi R (p₂ - w) κ (fun x ↦ p₂ * c x) (fun x ↦ p₂ * c' x) a₂ = 0) :
    a₁ < a₂ := by
  have hp₂ : 0 < p₂ := by linarith
  refine choice_root_lt (choice_psi_strictAnti hR hκ.le (choice_strictConvex_mul hp₂ hc)
    (fun x hx ↦ (hd x hx).const_mul p₂)) ha₁ ha₂ h₂ ?_
  simp only [choice_psi] at h₁ ⊢
  have e : (κ * (p₂ - w + p₂ * c a₁) - p₂ * c' a₁ * (R + κ * a₁)) * p₁ =
      κ * w * (p₂ - p₁) := by
    linear_combination p₂ * h₁
  have : 0 < κ * w * (p₂ - p₁) := mul_pos (mul_pos hκ hw) (by linarith)
  rw [← e] at this
  exact pos_of_mul_pos_left this hp.le

/-- Pissarides, (5.21), p. 131: with free entry, `Vⱼ = 0` in (5.16) gives `J = pc(aⱼ)/qⱼ`. -/
theorem eq_5_21 {r p ca qj J : ℝ} (hq : 0 < qj) :
    r * 0 = -(p * ca) + qj * (J - 0) ↔ J = p * ca / qj := by
  rw [eq_div_iff hq.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, (5.22), p. 131: with free entry (5.21) the first-order condition (5.19) at
`aⱼ = a` gives the unit-elasticity rule `c′(a)a/c(a) = 1`. -/
theorem eq_5_22 {p q a ca c' J : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hca : 0 < ca)
    (h19 : -(p * c') + q / a * (J - 0) = 0) (h21 : J = p * ca / q) : c' * a / ca = 1 := by
  rw [h21, sub_zero] at h19
  have e : q / a * (p * ca / q) = p * ca / a := by field_simp
  rw [e] at h19
  rw [div_eq_one_iff_eq hca.ne']
  have : p * (c' * a) = p * ca := by
    field_simp at h19
    linarith
  exact mul_left_cancel₀ hp.ne' this

/-- Pissarides, p. 131: with a strictly convex advertising cost the rule (5.22),
`c′(a)a = c(a)`, has at most one solution `a > 0` (`c(a) − ac′(a)` is strictly decreasing). -/
theorem choice_adv_unique {c c' : ℝ → ℝ} (hc : StrictConvexOn ℝ (Set.Ioi 0) c)
    (hd : ∀ x, 0 < x → HasDerivAt c (c' x) x) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h₁ : c' a₁ * a₁ = c a₁) (h₂ : c' a₂ * a₂ = c a₂) : a₁ = a₂ := by
  have key : ∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ < x₂ → c' x₁ * x₁ = c x₁ → c' x₂ * x₂ = c x₂ → False := by
    intro x₁ x₂ hx₁ hx h1 h2
    have hx₂ : 0 < x₂ := by linarith
    have hm := (choice_deriv_mono hx₁ hx hd).2 hc
    have ht := choice_tangent hc.convexOn hx₂ hx₁ (hd x₂ hx₂)
    nlinarith
  rcases lt_trichotomy a₁ a₂ with h | h | h
  · exact (key a₁ a₂ ha₁ h h₁ h₂).elim
  · exact h
  · exact (key a₂ a₁ ha₂ h h₂ h₁).elim

/-- Pissarides, p. 131: the firm "uses ... its level of advertising in order to minimize the
cost of each vacancy": with a convex cost, a solution of (5.22) minimises the cost per efficiency
unit `c(a)/a` over `a > 0`, independently of all market variables. -/
theorem choice_adv_min {c : ℝ → ℝ} {a₀ c' : ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) c) (ha₀ : 0 < a₀)
    (hd : HasDerivAt c c' a₀) (h22 : c' * a₀ = c a₀) :
    ∀ a, 0 < a → c a₀ / a₀ ≤ c a / a := by
  intro a ha
  have ht := choice_tangent hc ha₀ ha hd
  rw [div_le_div_iff₀ ha₀ ha]
  nlinarith

end Pissarides.SearchIntensity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §5.4: equilibrium with search intensity and job advertising

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §5.4, pp. 131–135. With Nash wages
and free entry, the equilibrium is the Beveridge curve (5.27) = (5.8), the wage equation (5.23),
the job creation condition (5.28), the intensity condition (5.29) and the advertising rule
(5.30) = (5.22). The system is recursive: (5.30) gives `a`, then the intensity–tightness block
(5.28)–(5.29) gives `(s, θ)`.

* `eq_5_23`–`eq_5_26`, `eq_5_28`: the wage equation, Nash sharing, (5.25), the equilibrium
  intensity condition `sσ_s(s) = (β/(1 − β))pcθ` (5.26) = (5.29), and job creation (5.28);
  `equilibrium_5_26_from_5_14`: the alternative derivation of (5.26) from (5.14) (p. 132).
* `equilibrium_sc`, `equilibrium_jc`: the conditions (5.29) and (5.28).
  `equilibrium_jc_rising`, `equilibrium_sc_rising`: on (5.28) `θ` rises with `s`; on (5.29) `s`
  rises with `θ` (p. 133).
* `equilibrium_unique`: with constant returns, input-augmenting intensity and `σ_ss > 0`, the
  block (5.28)–(5.29) has at most one solution (p. 133). The proof is global: along (5.29),
  `s/θ = βpc/((1 − β)σ_s(s))` falls with `s`, so `q` falls, while (5.28) needs it to rise.
* `equilibrium_slopes`: the book's local argument. At a crossing the slope of (5.28) is exactly
  `θ/s` (constant returns), while the slope of (5.29) is `(θ/s)(1 + sσ_ss/σ_s)`, larger iff
  `σ_ss > 0`.
* `equilibrium_linear_iff`: with linear search cost (`σ_ss = 0`, allowed by (5.9)) the block
  degenerates: either every point of a ray is an equilibrium or there is none.
* `equilibrium_irs`: with increasing returns (`m(X, Y) = XY`) and a strictly convex cost the
  full steady state has two distinct equilibria (pp. 134–135, Diamond's multiplicity).

Departures. The book's claim that the curve (5.29) is "everywhere steeper" than (5.28) is proved
where it is used, at crossing points (`equilibrium_slopes`); uniqueness is proved globally
(`equilibrium_unique`). Uniqueness needs `σ_ss > 0` strictly. The IRS example is stated for the
general steady-state system, with `u` (the Beveridge curve) among the unknowns.
-/

namespace Pissarides.SearchIntensity

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (5.29), p. 133: the equilibrium intensity condition
`sσ_s(s) = (β/(1 − β))pcθ`, for a marginal cost `σs` and `c = c(a)`. -/
def equilibrium_sc (σs : ℝ → ℝ) (β p c s θ : ℝ) : Prop :=
  s * σs s = β / (1 - β) * p * c * θ

/-- Pissarides, (5.28), p. 132: the job creation condition
`(1 − β)[p − z + σ(s)] − βpcθ − ((r + λ)/q)pc = 0`, with `q = q(s, a, θ)`. -/
def equilibrium_jc (σ : ℝ → ℝ) (β p z c r lam q s θ : ℝ) : Prop :=
  (1 - β) * (p - z + σ s) - β * p * c * θ - (r + lam) / q * (p * c) = 0

/-- Pissarides, (5.23), p. 132: with Nash sharing `(1 − β)(W − U) = βJ`, the asset equations
`rU = z − σ + θq(W − U)`, `rW = w + λ(U − W)`, `rJ = p − w − λJ` and free entry `J = pc/q`,
the wage is `w = (1 − β)[z − σ] + βp(1 + cθ)`. -/
theorem eq_5_23 {r lam β p c z σ θ q w U W J : ℝ} (hq : q ≠ 0) (hN : (1 - β) * (W - U) = β * J)
    (hU : r * U = z - σ + θ * q * (W - U)) (hW : r * W = w + lam * (U - W))
    (hJ : r * J = p - w - lam * J) (hfe : J = p * c / q) :
    w = (1 - β) * (z - σ) + β * p * (1 + c * θ) := by
  have hJq : J * q = p * c := by rw [hfe]; field_simp
  have h1 : (r + lam) * (W - U) = w - r * U := by linarith
  have h2 : (r + lam) * J = p - w := by linarith
  have h3 : (1 - β) * (w - r * U) = β * (p - w) := by
    rw [← h1, ← h2]; linear_combination (r + lam) * hN
  have h4 : (1 - β) * (r * U) = (1 - β) * (z - σ) + β * p * c * θ := by
    rw [hU]; linear_combination θ * q * hN + β * θ * hJq
  linear_combination h3 + h4

/-- Pissarides, (5.24), p. 132: the Nash sharing rule `(1 − β)(W − U) = β(J − V)` with `V = 0`
is `W − U = (β/(1 − β))J`. -/
theorem eq_5_24 {β J W U : ℝ} (hβ : β < 1) :
    (1 - β) * (W - U) = β * (J - 0) ↔ W - U = β / (1 - β) * J := by
  have h : (1 - β) ≠ 0 := by linarith
  rw [sub_zero, div_mul_eq_mul_div, eq_div_iff h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (5.25), p. 132: in equilibrium (5.11) and (5.12), `−σ_s + (qʷ/s)(W − U) = 0`
with `qʷ = θq`, give `W − U = σ_s s/(θq)`. -/
theorem eq_5_25 {σs s θ q W U : ℝ} (hs : 0 < s) (hθq : θ * q ≠ 0)
    (h11 : -σs + θ * q / s * (W - U) = 0) : W - U = σs * s / (θ * q) := by
  rw [eq_div_iff hθq]
  field_simp at h11
  linarith

/-- Pissarides, (5.26), p. 132: combining (5.24), (5.25) and `J = pc/q`,
`sσ_s(s) = (β/(1 − β))pcθ`; this is (5.29). -/
theorem eq_5_26 {β p c s θ q W U J : ℝ} {σs : ℝ → ℝ} (hβ : β < 1) (hq : 0 < q) (hθ : 0 < θ)
    (h24 : W - U = β / (1 - β) * J) (h25 : W - U = σs s * s / (θ * q)) (hJ : J = p * c / q) :
    equilibrium_sc σs β p c s θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [equilibrium_sc]
  rw [h25, hJ] at h24
  field_simp at h24
  field_simp
  linarith

/-- Pissarides, p. 132: "another way of deriving (5.26) is by substituting equilibrium wages and
the firm's condition for the optimal supply of jobs into (5.14)". With the wage (5.23) and job
creation `p − w − (r + λ)pc/q = 0`, the intensity condition (5.14) (with `qʷ = θq`) holds iff
(5.26) holds. -/
theorem equilibrium_5_26_from_5_14 {r lam β p c z σ s θ q w : ℝ} {σs : ℝ → ℝ} (hβ : β < 1)
    (hβ0 : 0 < β) (hq : 0 < q) (hθ : 0 < θ) (hs : 0 < s) (hrl : 0 < r + lam)
    (hw : w = (1 - β) * (z - σ) + β * p * (1 + c * θ))
    (hjc : p - w - (r + lam) * (p * c) / q = 0) :
    -σs s + (w - z + σ) / (r + lam + θ * q) * (θ * q / s) = 0 ↔
      equilibrium_sc σs β p c s θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hD : 0 < r + lam + θ * q := by positivity
  have key : (w - z + σ) * q * (1 - β) = β * p * c * (r + lam + θ * q) := by
    have hjc' : (p - w) * q = (r + lam) * (p * c) := by
      field_simp at hjc; linarith
    rw [hw] at hjc' ⊢
    linear_combination β * hjc'
  rw [equilibrium_sc]
  have hwz : w - z + σ = β * p * c * (r + lam + θ * q) / (q * (1 - β)) := by
    rw [eq_div_iff (mul_ne_zero hq.ne' h1)]; linear_combination key
  have e : (w - z + σ) / (r + lam + θ * q) * (θ * q / s) = β / (1 - β) * p * c * θ / s := by
    rw [hwz]
    field_simp
  rw [e]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [← h]
    field_simp
    ring

/-- Pissarides, (5.28), p. 132: substituting the wage (5.23) into the job creation condition
`p − w − (r + λ)pc(a)/q = 0` (Ch. 1 (1.22)) gives (5.28). -/
theorem eq_5_28 {r lam β p c z s θ q w : ℝ} {σ : ℝ → ℝ}
    (hw : w = (1 - β) * (z - σ s) + β * p * (1 + c * θ)) :
    p - w - (r + lam) / q * (p * c) = 0 ↔ equilibrium_jc σ β p z c r lam q s θ := by
  rw [equilibrium_jc, hw]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 133: along the job creation curve (5.28) tightness rises with intensity: if
`(s₁, θ₁)` and `(s₂, θ₂)` satisfy (5.28) with `q = m(s/θ, a)`, `σ` is nondecreasing and
`s₁ < s₂`, then `θ₁ < θ₂`. -/
theorem equilibrium_jc_rising (MF : DMMatchingFn) {σ : ℝ → ℝ} {β p z c r lam a s₁ s₂ θ₁ θ₂ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hrl : 0 < r + lam) (ha : 0 < a)
    (hs₁ : 0 < s₁) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hss : s₁ < s₂) (hσ : σ s₁ ≤ σ s₂)
    (h₁ : equilibrium_jc σ β p z c r lam (matching_q MF s₁ a θ₁) s₁ θ₁)
    (h₂ : equilibrium_jc σ β p z c r lam (matching_q MF s₂ a θ₂) s₂ θ₂) : θ₁ < θ₂ := by
  by_contra hcon
  have hθ : θ₂ ≤ θ₁ := not_lt.mp hcon
  have hratio : s₁ / θ₁ < s₂ / θ₂ := by
    rw [div_lt_div_iff₀ hθ₁ hθ₂]; nlinarith
  have hq₁ : 0 < matching_q MF s₁ a θ₁ := MF.pos _ _ (div_pos hs₁ hθ₁) ha
  have hq : matching_q MF s₁ a θ₁ < matching_q MF s₂ a θ₂ :=
    MF.mono_u _ _ _ (div_pos hs₁ hθ₁) hratio ha
  have hinv : (r + lam) / matching_q MF s₂ a θ₂ < (r + lam) / matching_q MF s₁ a θ₁ :=
    div_lt_div_of_pos_left hrl hq₁ hq
  rw [equilibrium_jc] at h₁ h₂
  have hpc : 0 < p * c := mul_pos hp hc
  have := mul_lt_mul_of_pos_right hinv hpc
  have : β * p * c * θ₂ ≤ β * p * c * θ₁ := by
    have : 0 ≤ β * p * c := by positivity
    exact mul_le_mul_of_nonneg_left hθ this
  nlinarith

/-- Pissarides, p. 133: along the intensity curve (5.29) intensity rises with tightness: with a
convex cost and `σ_s > 0`, `sσ_s(s)` is strictly increasing, so `θ₁ < θ₂` gives `s₁ < s₂`. -/
theorem equilibrium_sc_rising {σ σs : ℝ → ℝ} {β p c s₁ s₂ θ₁ θ₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp : 0 < p) (hc : 0 < c) (hσ : ConvexOn ℝ (Set.Ioi 0) σ)
    (hd : ∀ x, 0 < x → HasDerivAt σ (σs x) x) (hpos : ∀ x, 0 < x → 0 < σs x)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hθθ : θ₁ < θ₂)
    (h₁ : equilibrium_sc σs β p c s₁ θ₁) (h₂ : equilibrium_sc σs β p c s₂ θ₂) : s₁ < s₂ := by
  by_contra hcon
  have hle : s₂ ≤ s₁ := not_lt.mp hcon
  have hk : 0 < β / (1 - β) * p * c := by
    have : 0 < 1 - β := by linarith
    positivity
  have hmono : σs s₂ ≤ σs s₁ := by
    rcases hle.lt_or_eq with h | h
    · exact (choice_deriv_mono hs₂ h hd).1 hσ
    · rw [h]
  rw [equilibrium_sc] at h₁ h₂
  have := mul_lt_mul_of_pos_left hθθ hk
  have := hpos s₂ hs₂
  nlinarith

/-- Pissarides, p. 133: "two restrictions satisfied by our model ensure the uniqueness of
equilibrium": with constant returns (`q = m(s/θ, a)`), input-augmenting intensity and a strictly
convex search cost (`σ_ss > 0`) with `σ_s > 0`, the block (5.28)–(5.29) has at most one
solution. -/
theorem equilibrium_unique (MF : DMMatchingFn) {σ σs : ℝ → ℝ} {β p z c r lam a s₁ s₂ θ₁ θ₂ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hrl : 0 < r + lam) (ha : 0 < a)
    (hσ : StrictConvexOn ℝ (Set.Ioi 0) σ) (hd : ∀ x, 0 < x → HasDerivAt σ (σs x) x)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hsc₁ : equilibrium_sc σs β p c s₁ θ₁) (hsc₂ : equilibrium_sc σs β p c s₂ θ₂)
    (hjc₁ : equilibrium_jc σ β p z c r lam (matching_q MF s₁ a θ₁) s₁ θ₁)
    (hjc₂ : equilibrium_jc σ β p z c r lam (matching_q MF s₂ a θ₂) s₂ θ₂) :
    s₁ = s₂ ∧ θ₁ = θ₂ := by
  have h1b : 0 < 1 - β := by linarith
  have hpc : 0 < p * c := mul_pos hp hc
  -- (5.29) cleared of the fraction: `βpcθ = (1 − β)sσ_s(s)`
  have sc' : ∀ s θ : ℝ, equilibrium_sc σs β p c s θ → β * p * c * θ = (1 - β) * (s * σs s) := by
    intro s θ h
    rw [equilibrium_sc] at h
    rw [h]; field_simp
  have key : ∀ s θ s' θ' : ℝ, 0 < s → 0 < θ → 0 < θ' → s < s' →
      equilibrium_sc σs β p c s θ → equilibrium_sc σs β p c s' θ' →
      equilibrium_jc σ β p z c r lam (matching_q MF s a θ) s θ →
      equilibrium_jc σ β p z c r lam (matching_q MF s' a θ') s' θ' → False := by
    intro s θ s' θ' hs hθ hθ' hlt h1 h2 j1 j2
    have hs' : 0 < s' := by linarith
    have hm := (choice_deriv_mono hs hlt hd).2 hσ
    have ht := choice_tangent hσ.convexOn hs' hs (hd s' hs')
    have e1 := sc' s θ h1
    have e2 := sc' s' θ' h2
    -- `s'/θ' < s/θ`
    have hratio : s' / θ' < s / θ := by
      rw [div_lt_div_iff₀ hθ' hθ]
      have hpos : 0 < β * p * c := by positivity
      have : β * p * c * (s' * θ) < β * p * c * (s * θ') := by
        have : β * p * c * (s' * θ) - β * p * c * (s * θ') =
            (1 - β) * (s * s') * (σs s - σs s') := by linear_combination s' * e1 - s * e2
        have : (1 - β) * (s * s') * (σs s - σs s') < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (by linarith)
        linarith
      exact lt_of_mul_lt_mul_left this hpos.le
    have hq' : 0 < matching_q MF s' a θ' := MF.pos _ _ (div_pos hs' hθ') ha
    have hq : matching_q MF s' a θ' < matching_q MF s a θ :=
      MF.mono_u _ _ _ (div_pos hs' hθ') hratio ha
    have hinv : (r + lam) / matching_q MF s a θ < (r + lam) / matching_q MF s' a θ' :=
      div_lt_div_of_pos_left hrl hq' hq
    have := mul_lt_mul_of_pos_right hinv hpc
    rw [equilibrium_jc] at j1 j2
    have hconv : σ s' - s' * σs s' ≤ σ s - s * σs s := by nlinarith
    have : (1 - β) * (σ s' - s' * σs s') ≤ (1 - β) * (σ s - s * σs s) :=
      mul_le_mul_of_nonneg_left hconv h1b.le
    nlinarith
  rcases lt_trichotomy s₁ s₂ with h | h | h
  · exact (key s₁ θ₁ s₂ θ₂ hs₁ hθ₁ hθ₂ h hsc₁ hsc₂ hjc₁ hjc₂).elim
  · refine ⟨h, ?_⟩
    have e1 := sc' s₁ θ₁ hsc₁
    have e2 := sc' s₂ θ₂ hsc₂
    rw [← h] at e2
    have hpos : 0 < β * p * c := by positivity
    have : β * p * c * θ₁ = β * p * c * θ₂ := by rw [e1, e2]
    exact mul_left_cancel₀ hpos.ne' this
  · exact (key s₂ θ₂ s₁ θ₁ hs₂ hθ₂ hθ₁ h hsc₂ hsc₁ hjc₂ hjc₁).elim

/-- Pissarides, p. 133 (Figure 5.1): the slopes at a crossing. With `d = m₁(s/θ, a)`, the partial
derivatives of `q(s, θ) = m(s/θ, a)` are `q_s = d/θ` and `q_θ = −ds/θ²` (constant returns:
`θq_θ = −sq_s`). Let `F(s, θ)` be the left side of (5.28), with `F_s = (1 − β)σ_s + (r + λ)pc
q_s/q²` and `F_θ = −βpc + (r + λ)pc q_θ/q²`. Where (5.29) also holds, the slope of the job
creation curve, `−F_s/F_θ`, equals `θ/s`. The slope of the curve (5.29),
`Θ′(s) = (1 − β)(σ_s + sσ_ss)/(βpc)`, exceeds `Θ(s)/s = θ/s` iff `σ_ss > 0`. -/
theorem equilibrium_slopes (MF : DMMatchingFn) {σ : ℝ → ℝ} {β p z c r lam a s θ d σs σss : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hrl : 0 < r + lam) (ha : 0 < a)
    (hs : 0 < s) (hθ : 0 < θ) (hd : HasDerivAt (fun x ↦ MF.M x a) d (s / θ))
    (hσ : HasDerivAt σ σs s) (hsc : equilibrium_sc (fun _ ↦ σs) β p c s θ) :
    HasDerivAt (fun x ↦ matching_q MF x a θ) (d / θ) s ∧
      HasDerivAt (fun t ↦ matching_q MF s a t) (-(d * s / θ ^ 2)) θ ∧
      HasDerivAt (fun x ↦ (1 - β) * (p - z + σ x) - β * p * c * θ -
          (r + lam) / matching_q MF x a θ * (p * c))
        ((1 - β) * σs + (r + lam) * (p * c) * (d / θ) / matching_q MF s a θ ^ 2) s ∧
      HasDerivAt (fun t ↦ (1 - β) * (p - z + σ s) - β * p * c * t -
          (r + lam) / matching_q MF s a t * (p * c))
        (-(β * p * c) + (r + lam) * (p * c) * (-(d * s / θ ^ 2)) / matching_q MF s a θ ^ 2) θ ∧
      -((1 - β) * σs + (r + lam) * (p * c) * (d / θ) / matching_q MF s a θ ^ 2) /
          (-(β * p * c) + (r + lam) * (p * c) * (-(d * s / θ ^ 2)) /
            matching_q MF s a θ ^ 2) = θ / s ∧
      ((1 - β) * (σs + s * σss) / (β * p * c) > θ / s ↔ 0 < σss) := by
  have hq0 : 0 < matching_q MF s a θ := MF.pos _ _ (div_pos hs hθ) ha
  have hqs : HasDerivAt (fun x ↦ matching_q MF x a θ) (d / θ) s := by
    have hin : HasDerivAt (fun x : ℝ ↦ x / θ) (1 / θ) s := (hasDerivAt_id s).div_const θ
    have h := hd.comp s hin
    have e : d * (1 / θ) = d / θ := by ring
    rw [e] at h
    exact h
  have hqt : HasDerivAt (fun t ↦ matching_q MF s a t) (-(d * s / θ ^ 2)) θ := by
    have hin : HasDerivAt (fun t : ℝ ↦ s / t) (-(s / θ ^ 2)) θ := by
      have := (hasDerivAt_inv hθ.ne').const_mul s
      simpa [div_eq_mul_inv] using this
    have h := hd.comp θ hin
    have e : d * -(s / θ ^ 2) = -(d * s / θ ^ 2) := by ring
    rw [e] at h
    exact h
  have hFs : HasDerivAt (fun x ↦ (1 - β) * (p - z + σ x) - β * p * c * θ -
      (r + lam) / matching_q MF x a θ * (p * c))
      ((1 - β) * σs + (r + lam) * (p * c) * (d / θ) / matching_q MF s a θ ^ 2) s := by
    have h1 := ((hσ.const_add (p - z)).const_mul (1 - β)).sub_const (β * p * c * θ)
    have h2 := ((hqs.inv hq0.ne').const_mul (r + lam)).mul_const (p * c)
    have h3 := h1.sub h2
    convert h3 using 1
    · funext x; simp only [Pi.sub_apply, Pi.inv_apply, div_eq_mul_inv]
    · ring
  have hFt : HasDerivAt (fun t ↦ (1 - β) * (p - z + σ s) - β * p * c * t -
      (r + lam) / matching_q MF s a t * (p * c))
      (-(β * p * c) + (r + lam) * (p * c) * (-(d * s / θ ^ 2)) / matching_q MF s a θ ^ 2) θ := by
    have h1 := ((hasDerivAt_id θ).const_mul (β * p * c)).const_sub ((1 - β) * (p - z + σ s))
    have h2 := ((hqt.inv hq0.ne').const_mul (r + lam)).mul_const (p * c)
    have h3 := h1.sub h2
    convert h3 using 1
    · funext t; simp only [Pi.sub_apply, Pi.inv_apply, id, div_eq_mul_inv]
    · ring
  refine ⟨hqs, hqt, hFs, hFt, ?_, ?_⟩
  · rw [equilibrium_sc] at hsc
    have h1b : 0 < 1 - β := by linarith
    have e : (1 - β) * σs = β * p * c * θ / s := by
      field_simp at hsc ⊢; linarith
    rw [e]
    have hden : -(β * p * c) + (r + lam) * (p * c) * (-(d * s / θ ^ 2)) /
        matching_q MF s a θ ^ 2 ≠ 0 := by
      have hd0 : 0 < d := (matching_Mu_bounds MF (div_pos hs hθ) ha hd).1
      have : 0 < (r + lam) * (p * c) * (d * s / θ ^ 2) / matching_q MF s a θ ^ 2 := by
        positivity
      have : 0 < β * p * c := by positivity
      intro h0
      have : (r + lam) * (p * c) * (-(d * s / θ ^ 2)) / matching_q MF s a θ ^ 2 =
          -((r + lam) * (p * c) * (d * s / θ ^ 2) / matching_q MF s a θ ^ 2) := by ring
      linarith
    rw [div_eq_iff hden]
    field_simp
    ring
  · rw [equilibrium_sc] at hsc
    have h1b : 0 < 1 - β := by linarith
    have hθe : θ = (1 - β) * (s * σs) / (β * p * c) := by
      field_simp at hsc ⊢; linarith
    rw [hθe, gt_iff_lt, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    constructor
    · intro h
      by_contra hc
      have : (1 - β) * (s * σs) * (β * p * c) ≥ (1 - β) * (σs + s * σss) * (β * p * c * s) := by
        have : 0 ≤ (1 - β) * (β * p * c) * s := by positivity
        nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ -σss)]
      linarith
    · intro h
      have : 0 < (1 - β) * (β * p * c) * s * (s * σss) := by positivity
      nlinarith

/-- Pissarides, (5.9) and p. 133 (the degenerate case `σ_ss = 0`): with a linear cost
`σ(s) = σ₀ + σ₁s`, `σ₁ > 0`, a point `(s, θ)` with `s > 0` solves (5.28)–(5.29) iff
`θ = (1 − β)σ₁s/(βpc)` and the parameter condition
`(1 − β)(p − z + σ₀) = ((r + λ)/m(βpc/((1 − β)σ₁), a))pc` holds. So either every point of the
ray is an equilibrium (a continuum) or there is none: the equilibrium is never unique. -/
theorem equilibrium_linear_iff (MF : DMMatchingFn) {β p z c r lam a σ₀ σ₁ s θ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hσ₁ : 0 < σ₁) (hs : 0 < s) :
    (equilibrium_sc (fun _ ↦ σ₁) β p c s θ ∧
        equilibrium_jc (fun t ↦ σ₀ + σ₁ * t) β p z c r lam (matching_q MF s a θ) s θ) ↔
      (θ = (1 - β) * σ₁ * s / (β * p * c) ∧
        (1 - β) * (p - z + σ₀) =
          (r + lam) / MF.M (β * p * c / ((1 - β) * σ₁)) a * (p * c)) := by
  have h1b : 0 < 1 - β := by linarith
  have hsc_iff : equilibrium_sc (fun _ ↦ σ₁) β p c s θ ↔ θ = (1 - β) * σ₁ * s / (β * p * c) := by
    rw [equilibrium_sc]
    constructor
    · intro h; field_simp at h ⊢; linarith
    · intro h; rw [h]; field_simp
  rw [hsc_iff]
  constructor
  · rintro ⟨hθ, hj⟩
    refine ⟨hθ, ?_⟩
    have hθs : s / θ = β * p * c / ((1 - β) * σ₁) := by
      rw [hθ]; field_simp
    rw [equilibrium_jc, matching_q, hθs, hθ] at hj
    have e : β * p * c * ((1 - β) * σ₁ * s / (β * p * c)) = (1 - β) * σ₁ * s := by field_simp
    rw [e] at hj
    linarith
  · rintro ⟨hθ, hj⟩
    refine ⟨hθ, ?_⟩
    have hθs : s / θ = β * p * c / ((1 - β) * σ₁) := by
      rw [hθ]; field_simp
    rw [equilibrium_jc, matching_q, hθs, hθ]
    have e : β * p * c * ((1 - β) * σ₁ * s / (β * p * c)) = (1 - β) * σ₁ * s := by field_simp
    rw [e]
    linarith

/-- Pissarides, pp. 134–135: "it is also possible to get multiple equilibria in our model if the
matching technology has increasing returns to scale". With `m(X, Y) = XY` (homogeneous of
degree 2), `a = 1`, the strictly convex cost `σ(s) = s²/2`, `β = 1/2`, `p = 20`, `c = 1/20`,
`z = 15/4`, `λ = 25/6`, `r = 115/48`, the steady state, i.e. (5.29), (5.28) with
`q = m(su, θu)/(θu)` and the Beveridge curve `λ(1 − u) = m(su, θu)`, has the two solutions
`(s, θ, u) = (1, 1, 5/6)` and `(5/2, 25/4, 2/5)`. -/
theorem equilibrium_irs :
    (∀ t X Y : ℝ, (t * X) * (t * Y) = t ^ 2 * (X * Y)) ∧
      (∀ t X Y : ℝ, 1 < t → 0 < X → 0 < Y → t * (X * Y) < (t * X) * (t * Y)) ∧
      StrictConvexOn ℝ (Set.Ioi 0) (fun s : ℝ ↦ s ^ 2 / 2) ∧
      (∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x) ∧
      (∀ x : ℝ × ℝ × ℝ, x = (1, 1, 5 / 6) ∨ x = (5 / 2, 25 / 4, 2 / 5) →
        equilibrium_sc id (1 / 2) 20 (1 / 20) x.1 x.2.1 ∧
        equilibrium_jc (fun s ↦ s ^ 2 / 2) (1 / 2) 20 (15 / 4) (1 / 20) (115 / 48) (25 / 6)
          ((x.1 * x.2.2) * (1 * (x.2.1 * x.2.2)) / (x.2.1 * x.2.2)) x.1 x.2.1 ∧
        25 / 6 * (1 - x.2.2) = (x.1 * x.2.2) * (1 * (x.2.1 * x.2.2))) := by
  refine ⟨fun t X Y ↦ by ring, fun t X Y ht hX hY ↦ ?_, ?_, ?_, ?_⟩
  · have e : (t * X) * (t * Y) - t * (X * Y) = t * (t - 1) * (X * Y) := by ring
    have : 0 < t * (t - 1) * (X * Y) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos hX hY)
    linarith
  · have h := (Even.strictConvexOn_pow (n := 2) even_two (by norm_num)).subset
      (Set.subset_univ (Set.Ioi (0 : ℝ))) (convex_Ioi 0)
    refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have h1 := h.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    linarith
  · intro x
    have := (hasDerivAt_pow 2 x).div_const 2
    convert this using 1
    simp
  · rintro x (rfl | rfl) <;> norm_num [equilibrium_sc, equilibrium_jc]

end Pissarides.SearchIntensity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §5.5: unemployment and search intensity

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §5.5, pp. 135–141. With search
measured in hours `h(s)` and unemployment income `z` the imputed value of leisure, the search
cost is `σ(s, z) = zh(s)` (5.31) and the equilibrium intensity condition is
`zsh′(s) = (β/(1 − β))pcθ` (5.32). Hours are normalised so that `h(s) ≤ 1` (leisure
`1 − h(s) ≥ 0`, p. 137).

* `eq_5_31`: with `σ = zh(s)` the partial effect of `z` on intensity is negative (`σ_z = h ≤ 1`,
  `σ_sz = h′ > 0`); `eq_5_32`: (5.29) becomes (5.32).
* `unemp_normal`, `unemp_homog`: the equilibrium depends on `p` and `z` only through `z/p`.
* `unemp_shift_sc`, `unemp_shift_jc`: for given `θ`, higher `p` raises `s` on (5.32); for given
  `s`, higher `p` raises `θ` on (5.28) (Figure 5.2).
* `unemp_statics`, `unemp_statics_p`, `unemp_statics_z`: equilibrium `s` and `θ` rise with
  `p/z`; unemployment falls with `p` and rises with `z` (pp. 139–140, Figure 5.3).
* `unemp_v_rises`: the book says the effect of `p` on vacancies is "generally ambiguous"
  (p. 140). Under its own specification with `h < 1` and `h` strictly convex, `θ/s` rises with
  `p`, so `q` falls and `v` rises: the effect is unambiguous. It can be negative only if
  `h(s) > 1` is allowed (`LaborShare.share_v_counter`, with `h = s²/2` and `s = 2, 14`).
* `unemp_wage_rises`: in equilibrium `w = βp + (1 − β)z(1 − h(s) + sh′(s))`, so the wage rises
  with `p`, although the book calls the sign indeterminate (p. 140).
* `unemp_beta_given_theta`: at given `θ`, (5.32) makes intensity rise with `β` (p. 138; the
  general-equilibrium statement is corrected in `LaborShare`).
* `unemp_separable`, `unemp_separable_partial`: with a separable cost `z` does not shift (5.29)
  or the Beveridge curve, and lowers intensity only with wages held fixed (p. 137).
* `eq_5_33`, `eq_5_34`, `unemp_5_34_rise`: imputed income `z = ρw` plus benefits `bw` (p. 139).

Departures. Hours satisfy `h(s) ≤ 1` (strictly `< 1` where stated) at the equilibrium points
used; a convex increasing `h` cannot satisfy it for all `s`. `h` is convex (strictly where
stated) with `h′ > 0`, as in (5.9). The statics are comparisons of any two equilibria.
-/

namespace Pissarides.SearchIntensity

open Miao.SearchAndMatching

/-- Pissarides, (5.31), p. 137, and p. 128: with `σ(s, z) = zh(s)`, `σ_z = h ≤ 1` and
`σ_sz = h′ > 0`, so the partial effect of unemployment income on the solution of (5.14) is
strictly negative (`choice_statics_z`). -/
theorem eq_5_31 {R w k z₁ z₂ x₁ x₂ : ℝ} {h h' : ℝ → ℝ} (hR : 0 < R) (hk : 0 < k) (hz : 0 < z₁)
    (hzz : z₁ < z₂) (hh : StrictConvexOn ℝ (Set.Ioi 0) h)
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x) (hpos : ∀ x, 0 < x → 0 < h' x)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hle : h x₂ ≤ 1)
    (h₁ : choice_psi R (w - z₁) k (fun s ↦ z₁ * h s) (fun s ↦ z₁ * h' s) x₁ = 0)
    (h₂ : choice_psi R (w - z₂) k (fun s ↦ z₂ * h s) (fun s ↦ z₂ * h' s) x₂ = 0) : x₂ < x₁ := by
  have hz1 : z₂ * h x₂ - z₁ * h x₂ ≤ z₂ - z₁ := by nlinarith
  have hsz : z₁ * h' x₂ < z₂ * h' x₂ := mul_lt_mul_of_pos_right hzz (hpos x₂ hx₂)
  exact (choice_statics_z (σ := fun s z ↦ z * h s) (σs := fun s z ↦ z * h' s) hR hk
    (choice_strictConvex_mul hz hh) (fun x hx ↦ (hd x hx).const_mul z₁) hx₁ hx₂ hz1 hsz.le
    h₁ h₂).2 (Or.inr hsz)

/-- Pissarides, (5.32), p. 138: with `σ_s = zh′(s)` the intensity condition (5.29) is
`zsh′(s) = (β/(1 − β))pcθ`. -/
theorem eq_5_32 {β p c z s θ : ℝ} {h' : ℝ → ℝ} :
    equilibrium_sc (fun x ↦ z * h' x) β p c s θ ↔ z * s * h' s = β / (1 - β) * p * c * θ := by
  rw [equilibrium_sc, show s * (z * h' s) = z * s * h' s by ring]

/-- Pissarides, p. 139: dividing (5.32) and (5.28) by `p`, with `ζ = z/p`:
`βcθ = (1 − β)ζsh′(s)` and `(1 − β)(1 − ζ(1 − h(s))) − βcθ = ((r + λ)/q)c`. -/
theorem unemp_normal {β p z c r lam Q s θ : ℝ} {h h' : ℝ → ℝ} (hβ1 : β < 1) (hp : 0 < p)
    (hsc : equilibrium_sc (fun x ↦ z * h' x) β p c s θ)
    (hjc : equilibrium_jc (fun x ↦ z * h x) β p z c r lam Q s θ) :
    β * c * θ = (1 - β) * (z / p) * (s * h' s) ∧
      (1 - β) * (1 - z / p * (1 - h s)) - β * c * θ = (r + lam) / Q * c := by
  have h1b : (1 - β) ≠ 0 := by linarith
  rw [equilibrium_sc] at hsc
  rw [equilibrium_jc] at hjc
  set ζ := z / p with hζ
  have hz : z = ζ * p := by rw [hζ]; field_simp
  have e1 : β * p * c * θ = (1 - β) * (s * (z * h' s)) := by
    rw [hsc]; field_simp
  rw [hz] at e1 hjc
  constructor
  · apply mul_left_cancel₀ hp.ne'
    linear_combination e1
  · apply mul_left_cancel₀ hp.ne'
    linear_combination hjc

/-- Pissarides, p. 139 ("the effects of higher `p/z`"): the equilibrium of (5.28) and (5.32) is
homogeneous of degree zero in `(p, z)`: `(s, θ)` is an equilibrium at `(p, z)` iff it is one at
`(tp, tz)`, `t > 0`. -/
theorem unemp_homog (MF : DMMatchingFn) {h h' : ℝ → ℝ} {β p z c r lam a s θ t : ℝ}
    (ht : 0 < t) :
    (equilibrium_sc (fun x ↦ z * h' x) β p c s θ ∧
        equilibrium_jc (fun x ↦ z * h x) β p z c r lam (matching_q MF s a θ) s θ) ↔
      (equilibrium_sc (fun x ↦ (t * z) * h' x) β (t * p) c s θ ∧
        equilibrium_jc (fun x ↦ (t * z) * h x) β (t * p) (t * z) c r lam
          (matching_q MF s a θ) s θ) := by
  simp only [equilibrium_sc, equilibrium_jc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination t * h1, by linear_combination t * h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_left_cancel₀ ht.ne' (by linear_combination h1),
      mul_left_cancel₀ ht.ne' (by linear_combination h2)⟩

/-- Pissarides, p. 139 (Figure 5.2): "for given `θ`, higher `p` implies higher `s`": on (5.32),
with `h` convex and `h′ > 0`, `p₁ < p₂` gives `s₁ < s₂`. -/
theorem unemp_shift_sc {h h' : ℝ → ℝ} {β c z θ p₁ p₂ s₁ s₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hz : 0 < z) (hθ : 0 < θ) (hpp : p₁ < p₂) (hh : ConvexOn ℝ (Set.Ioi 0) h)
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x) (hpos : ∀ x, 0 < x → 0 < h' x)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h₁ : equilibrium_sc (fun x ↦ z * h' x) β p₁ c s₁ θ)
    (h₂ : equilibrium_sc (fun x ↦ z * h' x) β p₂ c s₂ θ) : s₁ < s₂ := by
  by_contra hcon
  have hle : s₂ ≤ s₁ := not_lt.mp hcon
  have hm : h' s₂ ≤ h' s₁ := by
    rcases hle.lt_or_eq with h | h
    · exact (choice_deriv_mono hs₂ h hd).1 hh
    · rw [h]
  rw [equilibrium_sc] at h₁ h₂
  have hk : 0 < β / (1 - β) * c * θ := by
    have : 0 < 1 - β := by linarith
    positivity
  have : β / (1 - β) * p₁ * c * θ < β / (1 - β) * p₂ * c * θ := by nlinarith
  have := hpos s₂ hs₂
  have : s₂ * (z * h' s₂) ≤ s₁ * (z * h' s₁) := by
    have : z * h' s₂ ≤ z * h' s₁ := mul_le_mul_of_nonneg_left hm hz.le
    exact mul_le_mul hle this (by positivity) hs₁.le
  linarith

/-- Pissarides, p. 139 (Figure 5.2): "for given `s`, higher `p` also implies higher `θ`": on the
job creation condition (5.28) with `σ = zh(s)` and `h(s) < 1`, `p₁ < p₂` gives `θ₁ < θ₂`. -/
theorem unemp_shift_jc (MF : DMMatchingFn) {h : ℝ → ℝ} {β c z r lam a s p₁ p₂ θ₁ θ₂ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hz : 0 < z) (hrl : 0 < r + lam) (ha : 0 < a)
    (hs : 0 < s) (hp₁ : 0 < p₁) (hpp : p₁ < p₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hlt : h s < 1)
    (h₁ : equilibrium_jc (fun x ↦ z * h x) β p₁ z c r lam (matching_q MF s a θ₁) s θ₁)
    (h₂ : equilibrium_jc (fun x ↦ z * h x) β p₂ z c r lam (matching_q MF s a θ₂) s θ₂) :
    θ₁ < θ₂ := by
  have hp₂ : 0 < p₂ := by linarith
  rw [equilibrium_jc] at h₁ h₂
  -- divide by `p`
  have n1 : (1 - β) * (1 - z / p₁ * (1 - h s)) - β * c * θ₁ =
      (r + lam) / matching_q MF s a θ₁ * c := by
    apply mul_left_cancel₀ hp₁.ne'
    have hz' : z = z / p₁ * p₁ := by field_simp
    rw [hz'] at h₁
    linear_combination h₁
  have n2 : (1 - β) * (1 - z / p₂ * (1 - h s)) - β * c * θ₂ =
      (r + lam) / matching_q MF s a θ₂ * c := by
    apply mul_left_cancel₀ hp₂.ne'
    have hz' : z = z / p₂ * p₂ := by field_simp
    rw [hz'] at h₂
    linear_combination h₂
  by_contra hcon
  have hθ : θ₂ ≤ θ₁ := not_lt.mp hcon
  have hq₁ : 0 < matching_q MF s a θ₁ := MF.pos _ _ (div_pos hs hθ₁) ha
  have hq : matching_q MF s a θ₁ ≤ matching_q MF s a θ₂ := by
    rcases hθ.lt_or_eq with h | h
    · exact ((matching_q_mono MF hs ha hθ₂).2.2 θ₁ h).le
    · rw [h]
  have hR : (r + lam) / matching_q MF s a θ₂ * c ≤ (r + lam) / matching_q MF s a θ₁ * c :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hrl.le hq₁ hq) hc.le
  have hζ : z / p₂ < z / p₁ := div_lt_div_of_pos_left hz hp₁ hpp
  have h1b : 0 < 1 - β := by linarith
  have : 0 < (1 - β) * ((z / p₁ - z / p₂) * (1 - h s)) :=
    mul_pos h1b (mul_pos (by linarith) (by linarith))
  have : β * c * θ₂ ≤ β * c * θ₁ := mul_le_mul_of_nonneg_left hθ (by positivity)
  nlinarith

/-- Pissarides, pp. 139–140 (Figure 5.2): equilibrium intensity and tightness rise with `p/z`.
If `(s₁, θ₁)` and `(s₂, θ₂)` solve (5.28) and (5.32) at `(p₁, z₁)` and `(p₂, z₂)` with
`z₂/p₂ < z₁/p₁`, `h` convex, `h′ > 0` and hours `h(s₂) ≤ 1`, then `s₁ < s₂` and `θ₁ < θ₂`. -/
theorem unemp_statics (MF : DMMatchingFn) {h h' : ℝ → ℝ}
    {β c r lam a p₁ p₂ z₁ z₂ s₁ s₂ θ₁ θ₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hrl : 0 < r + lam) (ha : 0 < a) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hz₂ : 0 < z₂)
    (hζ : z₂ / p₂ < z₁ / p₁) (hh : ConvexOn ℝ (Set.Ioi 0) h)
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x) (hpos : ∀ x, 0 < x → 0 < h' x)
    (hle : h s₂ ≤ 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hsc₁ : equilibrium_sc (fun x ↦ z₁ * h' x) β p₁ c s₁ θ₁)
    (hjc₁ : equilibrium_jc (fun x ↦ z₁ * h x) β p₁ z₁ c r lam (matching_q MF s₁ a θ₁) s₁ θ₁)
    (hsc₂ : equilibrium_sc (fun x ↦ z₂ * h' x) β p₂ c s₂ θ₂)
    (hjc₂ : equilibrium_jc (fun x ↦ z₂ * h x) β p₂ z₂ c r lam (matching_q MF s₂ a θ₂) s₂ θ₂) :
    s₁ < s₂ ∧ θ₁ < θ₂ := by
  obtain ⟨n1, j1⟩ := unemp_normal hβ1 hp₁ hsc₁ hjc₁
  obtain ⟨n2, j2⟩ := unemp_normal hβ1 hp₂ hsc₂ hjc₂
  set ζ₁ := z₁ / p₁ with hζ₁
  set ζ₂ := z₂ / p₂ with hζ₂
  have hζ₂0 : 0 < ζ₂ := div_pos hz₂ hp₂
  have h1b : 0 < 1 - β := by linarith
  have hq₁ : 0 < matching_q MF s₁ a θ₁ := MF.pos _ _ (div_pos hs₁ hθ₁) ha
  have hβc : 0 < β * c := mul_pos hβ0 hc
  have hs : s₁ < s₂ := by
    by_contra hcon
    have hle' : s₂ ≤ s₁ := not_lt.mp hcon
    have hm : h' s₂ ≤ h' s₁ := by
      rcases hle'.lt_or_eq with h | h
      · exact (choice_deriv_mono hs₂ h hd).1 hh
      · rw [h]
    have ht := choice_tangent hh hs₁ hs₂ (hd s₁ hs₁)
    have hp2 := hpos s₂ hs₂
    have hG : ζ₂ * h' s₂ < ζ₁ * h' s₁ := by
      have : ζ₂ * h' s₂ < ζ₁ * h' s₂ := mul_lt_mul_of_pos_right hζ hp2
      have : ζ₁ * h' s₂ ≤ ζ₁ * h' s₁ := mul_le_mul_of_nonneg_left hm (by linarith)
      linarith
    have hratio : s₁ / θ₁ < s₂ / θ₂ := by
      rw [div_lt_div_iff₀ hθ₁ hθ₂]
      have e : β * c * (s₂ * θ₁) - β * c * (s₁ * θ₂) =
          (1 - β) * (s₁ * s₂) * (ζ₁ * h' s₁ - ζ₂ * h' s₂) := by
        linear_combination s₂ * n1 - s₁ * n2
      have : 0 < (1 - β) * (s₁ * s₂) * (ζ₁ * h' s₁ - ζ₂ * h' s₂) :=
        mul_pos (mul_pos h1b (mul_pos hs₁ hs₂)) (by linarith)
      exact lt_of_mul_lt_mul_left (by linarith : β * c * (s₁ * θ₂) < β * c * (s₂ * θ₁)) hβc.le
    have hq := MF.mono_u _ _ _ (div_pos hs₁ hθ₁) hratio ha
    have hR : (r + lam) / matching_q MF s₂ a θ₂ * c < (r + lam) / matching_q MF s₁ a θ₁ * c :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hrl hq₁ hq) hc
    have hA : 1 - h s₂ + s₂ * h' s₂ ≤ 1 - h s₁ + s₁ * h' s₁ := by
      linarith [mul_nonneg hs₂.le (sub_nonneg.mpr hm)]
    have hA2 : 0 < 1 - h s₂ + s₂ * h' s₂ := by
      have := hle
      have := mul_pos hs₂ hp2
      linarith
    have hZ : ζ₂ * (1 - h s₂ + s₂ * h' s₂) < ζ₁ * (1 - h s₁ + s₁ * h' s₁) := by
      have : ζ₂ * (1 - h s₂ + s₂ * h' s₂) < ζ₁ * (1 - h s₂ + s₂ * h' s₂) :=
        mul_lt_mul_of_pos_right hζ hA2
      have : ζ₁ * (1 - h s₂ + s₂ * h' s₂) ≤ ζ₁ * (1 - h s₁ + s₁ * h' s₁) :=
        mul_le_mul_of_nonneg_left hA (by linarith)
      linarith
    have k1 : (1 - β) * (1 - ζ₁ * (1 - h s₁ + s₁ * h' s₁)) =
        (r + lam) / matching_q MF s₁ a θ₁ * c := by linear_combination j1 + n1
    have k2 : (1 - β) * (1 - ζ₂ * (1 - h s₂ + s₂ * h' s₂)) =
        (r + lam) / matching_q MF s₂ a θ₂ * c := by linear_combination j2 + n2
    have := mul_lt_mul_of_pos_left hZ h1b
    linarith
  refine ⟨hs, ?_⟩
  by_contra hcon
  have hθ : θ₂ ≤ θ₁ := not_lt.mp hcon
  have hratio : s₁ / θ₁ < s₂ / θ₂ := by
    rw [div_lt_div_iff₀ hθ₁ hθ₂]
    linarith [mul_le_mul_of_nonneg_left hθ hs₁.le, mul_lt_mul_of_pos_right hs hθ₁]
  have hq := MF.mono_u _ _ _ (div_pos hs₁ hθ₁) hratio ha
  have hR : (r + lam) / matching_q MF s₂ a θ₂ * c < (r + lam) / matching_q MF s₁ a θ₁ * c :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hrl hq₁ hq) hc
  have ht := choice_tangent hh hs₁ hs₂ (hd s₁ hs₁)
  have hhm : h s₁ ≤ h s₂ := by
    linarith [mul_pos (hpos s₁ hs₁) (by linarith : (0 : ℝ) < s₂ - s₁)]
  have h2le := hle
  have hZ : ζ₂ * (1 - h s₂) ≤ ζ₁ * (1 - h s₁) := by
    have : ζ₂ * (1 - h s₂) ≤ ζ₁ * (1 - h s₂) := mul_le_mul_of_nonneg_right hζ.le (by linarith)
    have : ζ₁ * (1 - h s₂) ≤ ζ₁ * (1 - h s₁) := mul_le_mul_of_nonneg_left (by linarith)
      (by linarith)
    linarith
  have : β * c * θ₂ ≤ β * c * θ₁ := mul_le_mul_of_nonneg_left hθ hβc.le
  have := mul_le_mul_of_nonneg_left hZ h1b.le
  linarith

/-- Pissarides, pp. 139–140 (Figures 5.2–5.3): higher productivity raises equilibrium intensity
and tightness, and unemployment `u = λ/(λ + qʷ(s, a, θ))` "unambiguously falls". -/
theorem unemp_statics_p (MF : DMMatchingFn) {h h' : ℝ → ℝ}
    {β c r lam a z p₁ p₂ s₁ s₂ θ₁ θ₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hrl : 0 < r + lam) (hlam : 0 < lam) (ha : 0 < a) (hp₁ : 0 < p₁) (hpp : p₁ < p₂)
    (hz : 0 < z) (hh : ConvexOn ℝ (Set.Ioi 0) h)
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x) (hpos : ∀ x, 0 < x → 0 < h' x)
    (hle : h s₂ ≤ 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hsc₁ : equilibrium_sc (fun x ↦ z * h' x) β p₁ c s₁ θ₁)
    (hjc₁ : equilibrium_jc (fun x ↦ z * h x) β p₁ z c r lam (matching_q MF s₁ a θ₁) s₁ θ₁)
    (hsc₂ : equilibrium_sc (fun x ↦ z * h' x) β p₂ c s₂ θ₂)
    (hjc₂ : equilibrium_jc (fun x ↦ z * h x) β p₂ z c r lam (matching_q MF s₂ a θ₂) s₂ θ₂) :
    s₁ < s₂ ∧ θ₁ < θ₂ ∧
      lam / (lam + matching_qw MF s₂ a θ₂) < lam / (lam + matching_qw MF s₁ a θ₁) := by
  obtain ⟨hs, hθ⟩ := unemp_statics MF hβ0 hβ1 hc hrl ha hp₁ (by linarith) hz
    (div_lt_div_of_pos_left hz hp₁ hpp) hh hd hpos hle hs₁ hs₂ hθ₁ hθ₂ hsc₁ hjc₁ hsc₂ hjc₂
  exact ⟨hs, hθ, matching_beveridge_shift MF hlam hs₁ ha hθ₁ hs.le le_rfl hθ.le (Or.inl hs)⟩

/-- Pissarides, pp. 138–139: higher unemployment income lowers equilibrium intensity and
tightness and raises unemployment. -/
theorem unemp_statics_z (MF : DMMatchingFn) {h h' : ℝ → ℝ}
    {β c r lam a p z₁ z₂ s₁ s₂ θ₁ θ₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hrl : 0 < r + lam) (hlam : 0 < lam) (ha : 0 < a) (hp : 0 < p) (hz : 0 < z₁)
    (hzz : z₁ < z₂) (hh : ConvexOn ℝ (Set.Ioi 0) h)
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x) (hpos : ∀ x, 0 < x → 0 < h' x)
    (hle : h s₁ ≤ 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hsc₁ : equilibrium_sc (fun x ↦ z₁ * h' x) β p c s₁ θ₁)
    (hjc₁ : equilibrium_jc (fun x ↦ z₁ * h x) β p z₁ c r lam (matching_q MF s₁ a θ₁) s₁ θ₁)
    (hsc₂ : equilibrium_sc (fun x ↦ z₂ * h' x) β p c s₂ θ₂)
    (hjc₂ : equilibrium_jc (fun x ↦ z₂ * h x) β p z₂ c r lam (matching_q MF s₂ a θ₂) s₂ θ₂) :
    s₂ < s₁ ∧ θ₂ < θ₁ ∧
      lam / (lam + matching_qw MF s₁ a θ₁) < lam / (lam + matching_qw MF s₂ a θ₂) := by
  obtain ⟨hs, hθ⟩ := unemp_statics MF hβ0 hβ1 hc hrl ha hp hp hz
    (div_lt_div_of_pos_right hzz hp) hh hd hpos hle hs₂ hs₁ hθ₂ hθ₁ hsc₂ hjc₂ hsc₁ hjc₁
  exact ⟨hs, hθ, matching_beveridge_shift MF hlam hs₂ ha hθ₂ hs.le le_rfl hθ.le (Or.inl hs)⟩

/-- Pissarides, p. 140 (corrected): "the effect on job vacancies is generally ambiguous". Under
(5.31)–(5.32) with hours `h(s₂) < 1` and `h` strictly convex, a rise in `p/z` raises `θ/s`, hence
lowers the job-filling rate `q = m(s/θ, a)`, and vacancies `v = θu = λθ/(λ + θq)` rise: the
effect is unambiguous. -/
theorem unemp_v_rises (MF : DMMatchingFn) {h h' : ℝ → ℝ}
    {β c r lam a p₁ p₂ z₁ z₂ s₁ s₂ θ₁ θ₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hrl : 0 < r + lam) (hlam : 0 < lam) (ha : 0 < a) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hz₂ : 0 < z₂) (hζ : z₂ / p₂ < z₁ / p₁) (hh : StrictConvexOn ℝ (Set.Ioi 0) h)
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x) (hpos : ∀ x, 0 < x → 0 < h' x)
    (hlt : h s₂ < 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hsc₁ : equilibrium_sc (fun x ↦ z₁ * h' x) β p₁ c s₁ θ₁)
    (hjc₁ : equilibrium_jc (fun x ↦ z₁ * h x) β p₁ z₁ c r lam (matching_q MF s₁ a θ₁) s₁ θ₁)
    (hsc₂ : equilibrium_sc (fun x ↦ z₂ * h' x) β p₂ c s₂ θ₂)
    (hjc₂ : equilibrium_jc (fun x ↦ z₂ * h x) β p₂ z₂ c r lam (matching_q MF s₂ a θ₂) s₂ θ₂) :
    s₂ / θ₂ < s₁ / θ₁ ∧
      lam * θ₁ / (lam + θ₁ * matching_q MF s₁ a θ₁) <
        lam * θ₂ / (lam + θ₂ * matching_q MF s₂ a θ₂) := by
  obtain ⟨hs, hθ⟩ := unemp_statics MF hβ0 hβ1 hc hrl ha hp₁ hp₂ hz₂ hζ hh.convexOn hd hpos
    hlt.le hs₁ hs₂ hθ₁ hθ₂ hsc₁ hjc₁ hsc₂ hjc₂
  obtain ⟨n1, j1⟩ := unemp_normal hβ1 hp₁ hsc₁ hjc₁
  obtain ⟨n2, j2⟩ := unemp_normal hβ1 hp₂ hsc₂ hjc₂
  set ζ₁ := z₁ / p₁ with hζ₁
  set ζ₂ := z₂ / p₂ with hζ₂
  have hζ₂0 : 0 < ζ₂ := div_pos hz₂ hp₂
  have h1b : 0 < 1 - β := by linarith
  have hβc : 0 < β * c := mul_pos hβ0 hc
  have hp1 := hpos s₁ hs₁
  have hp2 := hpos s₂ hs₂
  -- `G = ζh′(s)` rises
  have hG : ζ₁ * h' s₁ < ζ₂ * h' s₂ := by
    by_contra hcon
    have hGle : ζ₂ * h' s₂ ≤ ζ₁ * h' s₁ := not_lt.mp hcon
    have hratio : s₁ / θ₁ ≤ s₂ / θ₂ := by
      rw [div_le_div_iff₀ hθ₁ hθ₂]
      have e : β * c * (s₂ * θ₁) - β * c * (s₁ * θ₂) =
          (1 - β) * (s₁ * s₂) * (ζ₁ * h' s₁ - ζ₂ * h' s₂) := by
        linear_combination s₂ * n1 - s₁ * n2
      have : 0 ≤ (1 - β) * (s₁ * s₂) * (ζ₁ * h' s₁ - ζ₂ * h' s₂) :=
        mul_nonneg (mul_pos h1b (mul_pos hs₁ hs₂)).le (by linarith)
      exact le_of_mul_le_mul_left (by linarith : β * c * (s₁ * θ₂) ≤ β * c * (s₂ * θ₁)) hβc
    have hq₁ : 0 < matching_q MF s₁ a θ₁ := MF.pos _ _ (div_pos hs₁ hθ₁) ha
    have hq : matching_q MF s₁ a θ₁ ≤ matching_q MF s₂ a θ₂ := by
      rcases hratio.lt_or_eq with h | h
      · exact (MF.mono_u _ _ _ (div_pos hs₁ hθ₁) h ha).le
      · simp only [matching_q]; rw [h]
    have hR : (r + lam) / matching_q MF s₂ a θ₂ * c ≤ (r + lam) / matching_q MF s₁ a θ₁ * c :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hrl.le hq₁ hq) hc.le
    -- `T(s) = (1 − h(s))/h′(s) + s` strictly falls
    have hm := (choice_deriv_mono hs₁ hs hd).2 hh
    have ht := choice_tangent hh.convexOn hs₁ hs₂ (hd s₁ hs₁)
    have h2 := hlt
    have hT : (1 - h s₂ + s₂ * h' s₂) / h' s₂ < (1 - h s₁ + s₁ * h' s₁) / h' s₁ := by
      rw [div_lt_div_iff₀ hp2 hp1]
      set E := h s₂ - h s₁ - h' s₁ * (s₂ - s₁) with hE
      have hE0 : 0 ≤ E := by rw [hE]; linarith
      have e : (1 - h s₁ + s₁ * h' s₁) * h' s₂ - (1 - h s₂ + s₂ * h' s₂) * h' s₁ =
          (h' s₂ - h' s₁) * (1 - h s₂ + E) + E * h' s₁ := by rw [hE]; ring
      have : 0 < (h' s₂ - h' s₁) * (1 - h s₂ + E) := mul_pos (by linarith) (by linarith)
      have : 0 ≤ E * h' s₁ := mul_nonneg hE0 hp1.le
      linarith
    have hX : ∀ ζ s : ℝ, 0 < h' s →
        ζ * (1 - h s + s * h' s) = ζ * h' s * ((1 - h s + s * h' s) / h' s) := by
      intro ζ s hs; field_simp
    have hT2 : 0 < (1 - h s₂ + s₂ * h' s₂) / h' s₂ := by
      apply div_pos _ hp2; have := mul_pos hs₂ hp2; linarith
    have hG10 : 0 < ζ₁ * h' s₁ := by
      have : 0 < ζ₂ * h' s₂ := mul_pos hζ₂0 hp2
      linarith
    have hX12 : ζ₂ * (1 - h s₂ + s₂ * h' s₂) < ζ₁ * (1 - h s₁ + s₁ * h' s₁) := by
      rw [hX ζ₂ s₂ hp2, hX ζ₁ s₁ hp1]
      calc ζ₂ * h' s₂ * ((1 - h s₂ + s₂ * h' s₂) / h' s₂)
          ≤ ζ₁ * h' s₁ * ((1 - h s₂ + s₂ * h' s₂) / h' s₂) :=
            mul_le_mul_of_nonneg_right hGle hT2.le
        _ < ζ₁ * h' s₁ * ((1 - h s₁ + s₁ * h' s₁) / h' s₁) :=
            mul_lt_mul_of_pos_left hT hG10
    have k1 : (1 - β) * (1 - ζ₁ * (1 - h s₁ + s₁ * h' s₁)) =
        (r + lam) / matching_q MF s₁ a θ₁ * c := by linear_combination j1 + n1
    have k2 : (1 - β) * (1 - ζ₂ * (1 - h s₂ + s₂ * h' s₂)) =
        (r + lam) / matching_q MF s₂ a θ₂ * c := by linear_combination j2 + n2
    have := mul_lt_mul_of_pos_left hX12 h1b
    nlinarith
  have hratio : s₂ / θ₂ < s₁ / θ₁ := by
    rw [div_lt_div_iff₀ hθ₂ hθ₁]
    have e : β * c * (s₁ * θ₂) - β * c * (s₂ * θ₁) =
        (1 - β) * (s₁ * s₂) * (ζ₂ * h' s₂ - ζ₁ * h' s₁) := by
      linear_combination s₁ * n2 - s₂ * n1
    have : 0 < (1 - β) * (s₁ * s₂) * (ζ₂ * h' s₂ - ζ₁ * h' s₁) :=
      mul_pos (mul_pos h1b (mul_pos hs₁ hs₂)) (by linarith)
    exact lt_of_mul_lt_mul_left (by linarith : β * c * (s₂ * θ₁) < β * c * (s₁ * θ₂)) hβc.le
  refine ⟨hratio, ?_⟩
  have hq₂ : 0 < matching_q MF s₂ a θ₂ := MF.pos _ _ (div_pos hs₂ hθ₂) ha
  have hq : matching_q MF s₂ a θ₂ < matching_q MF s₁ a θ₁ :=
    MF.mono_u _ _ _ (div_pos hs₂ hθ₂) hratio ha
  have hD₁ : 0 < lam + θ₁ * matching_q MF s₁ a θ₁ := by
    have := mul_pos hθ₁ (show 0 < matching_q MF s₁ a θ₁ from MF.pos _ _ (div_pos hs₁ hθ₁) ha)
    linarith
  have hD₂ : 0 < lam + θ₂ * matching_q MF s₂ a θ₂ := by
    have := mul_pos hθ₂ hq₂; linarith
  rw [div_lt_div_iff₀ hD₁ hD₂]
  have : 0 < lam * θ₁ * θ₂ * (matching_q MF s₁ a θ₁ - matching_q MF s₂ a θ₂) :=
    mul_pos (by positivity) (by linarith)
  have : 0 < lam * lam * (θ₂ - θ₁) := mul_pos (by positivity) (by linarith)
  nlinarith

/-- Pissarides, p. 140: with `σ = zh(s)` the wage (5.23) is
`w = (1 − β)z(1 − h(s)) + βp(1 + cθ)`, and by (5.32) this is `βp + (1 − β)z(1 − h(s) + sh′(s))`.
The term `1 − h(s) + sh′(s)` is nondecreasing in `s` for convex `h`, so the wage strictly rises
with `p`, although the book calls the overall effect "of indeterminate sign". -/
theorem unemp_wage_rises (MF : DMMatchingFn) {h h' : ℝ → ℝ}
    {β c r lam a z p₁ p₂ s₁ s₂ θ₁ θ₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hrl : 0 < r + lam) (ha : 0 < a) (hp₁ : 0 < p₁) (hpp : p₁ < p₂)
    (hz : 0 < z) (hh : ConvexOn ℝ (Set.Ioi 0) h)
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x) (hpos : ∀ x, 0 < x → 0 < h' x)
    (hle : h s₂ ≤ 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hsc₁ : equilibrium_sc (fun x ↦ z * h' x) β p₁ c s₁ θ₁)
    (hjc₁ : equilibrium_jc (fun x ↦ z * h x) β p₁ z c r lam (matching_q MF s₁ a θ₁) s₁ θ₁)
    (hsc₂ : equilibrium_sc (fun x ↦ z * h' x) β p₂ c s₂ θ₂)
    (hjc₂ : equilibrium_jc (fun x ↦ z * h x) β p₂ z c r lam (matching_q MF s₂ a θ₂) s₂ θ₂) :
    (1 - β) * (z - z * h s₁) + β * p₁ * (1 + c * θ₁) <
      (1 - β) * (z - z * h s₂) + β * p₂ * (1 + c * θ₂) := by
  have hp₂ : 0 < p₂ := by linarith
  obtain ⟨hs, -⟩ := unemp_statics MF hβ0 hβ1 hc hrl ha hp₁ hp₂ hz
    (div_lt_div_of_pos_left hz hp₁ hpp) hh hd hpos hle hs₁ hs₂ hθ₁ hθ₂ hsc₁ hjc₁ hsc₂ hjc₂
  have h1b : (1 - β) ≠ 0 := by linarith
  rw [equilibrium_sc] at hsc₁ hsc₂
  have e1 : β * p₁ * c * θ₁ = (1 - β) * (s₁ * (z * h' s₁)) := by rw [hsc₁]; field_simp
  have e2 : β * p₂ * c * θ₂ = (1 - β) * (s₂ * (z * h' s₂)) := by rw [hsc₂]; field_simp
  have hm := (choice_deriv_mono hs₁ hs hd).1 hh
  have ht := choice_tangent hh hs₂ hs₁ (hd s₂ hs₂)
  have hA : 1 - h s₁ + s₁ * h' s₁ ≤ 1 - h s₂ + s₂ * h' s₂ := by
    nlinarith [mul_nonneg hs₁.le (sub_nonneg.mpr hm)]
  have : 0 ≤ (1 - β) * z * ((1 - h s₂ + s₂ * h' s₂) - (1 - h s₁ + s₁ * h' s₁)) :=
    mul_nonneg (mul_nonneg (by linarith) hz.le) (by linarith)
  have : 0 < β * (p₂ - p₁) := mul_pos hβ0 (by linarith)
  nlinarith

/-- Pissarides, (5.32), p. 138: "equilibrium search intensity rises ... in ... `β`" holds at
given `θ`: on (5.32), with `h` convex and `h′ > 0`, `β₁ < β₂` gives `s₁ < s₂`. (In general
equilibrium the claim is false: `LaborShare.share_beta_counter`.) -/
theorem unemp_beta_given_theta {h h' : ℝ → ℝ} {β₁ β₂ c z p θ s₁ s₂ : ℝ}
    (hββ : β₁ < β₂) (hβ1 : β₂ < 1) (hc : 0 < c) (hz : 0 < z) (hp : 0 < p) (hθ : 0 < θ)
    (hh : ConvexOn ℝ (Set.Ioi 0) h) (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x)
    (hpos : ∀ x, 0 < x → 0 < h' x) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h₁ : equilibrium_sc (fun x ↦ z * h' x) β₁ p c s₁ θ)
    (h₂ : equilibrium_sc (fun x ↦ z * h' x) β₂ p c s₂ θ) : s₁ < s₂ := by
  by_contra hcon
  have hle : s₂ ≤ s₁ := not_lt.mp hcon
  have hm : h' s₂ ≤ h' s₁ := by
    rcases hle.lt_or_eq with h | h
    · exact (choice_deriv_mono hs₂ h hd).1 hh
    · rw [h]
  rw [equilibrium_sc] at h₁ h₂
  have hb : β₁ / (1 - β₁) < β₂ / (1 - β₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hk : 0 < p * c * θ := by positivity
  have : β₁ / (1 - β₁) * p * c * θ < β₂ / (1 - β₂) * p * c * θ := by
    have := mul_lt_mul_of_pos_right hb hk
    linarith
  have := hpos s₂ hs₂
  have : s₂ * (z * h' s₂) ≤ s₁ * (z * h' s₁) := by
    have : z * h' s₂ ≤ z * h' s₁ := mul_le_mul_of_nonneg_left hm hz.le
    exact mul_le_mul hle this (by positivity) hs₁.le
  linarith

/-- Pissarides, p. 137: "if the cost of search is separable ... `z` is not a shift variable in
the Beveridge curve". With a cost `σ(s)` independent of `z`, the intensity curve (5.29) does not
involve `z`: at a given `θ` two economies that differ in `z` have the same intensity `s`, hence
the same Beveridge-curve unemployment `λ/(λ + qʷ(s, a, θ))`. -/
theorem unemp_separable (MF : DMMatchingFn) {σ σs : ℝ → ℝ} {β p c lam a θ s₁ s₂ : ℝ}
    (hσ : ConvexOn ℝ (Set.Ioi 0) σ)
    (hd : ∀ x, 0 < x → HasDerivAt σ (σs x) x) (hpos : ∀ x, 0 < x → 0 < σs x)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (h₁ : equilibrium_sc σs β p c s₁ θ)
    (h₂ : equilibrium_sc σs β p c s₂ θ) :
    s₁ = s₂ ∧ lam / (lam + matching_qw MF s₁ a θ) = lam / (lam + matching_qw MF s₂ a θ) := by
  have hs : s₁ = s₂ := by
    rcases lt_trichotomy s₁ s₂ with h | h | h
    · have hm := (choice_deriv_mono hs₁ h hd).1 hσ
      rw [equilibrium_sc] at h₁ h₂
      have := hpos s₁ hs₁
      nlinarith
    · exact h
    · have hm := (choice_deriv_mono hs₂ h hd).1 hσ
      rw [equilibrium_sc] at h₁ h₂
      have := hpos s₂ hs₂
      nlinarith
  exact ⟨hs, by rw [hs]⟩

/-- Pissarides, p. 137: with a separable cost, "a rise in `z` shifts the Beveridge curve to the
right only in a partial model, with wages held fixed": the solution of (5.14) at a fixed wage
strictly falls with `z`. -/
theorem unemp_separable_partial {R w k z₁ z₂ x₁ x₂ : ℝ} {σ σs : ℝ → ℝ} (hR : 0 < R)
    (hk : 0 < k) (hzz : z₁ < z₂) (hσ : StrictConvexOn ℝ (Set.Ioi 0) σ)
    (hd : ∀ x, 0 < x → HasDerivAt σ (σs x) x) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (h₁ : choice_psi R (w - z₁) k σ σs x₁ = 0) (h₂ : choice_psi R (w - z₂) k σ σs x₂ = 0) :
    x₂ < x₁ :=
  choice_statics_y hR hk hσ hd hx₂ hx₁ (by linarith) h₂ h₁

/-- Pissarides, (5.33), p. 139: with imputed income `ρw`, benefits `bw` and search cost
`ρwh(s)`, unemployment income net of search cost is `bw + ρw(1 − h(s))`, and the wage equation
(5.23) gives `w = β(1 + cθ)p/(1 − (1 − β)[b + ρ(1 − h(s))])`. -/
theorem eq_5_33 {β p c θ ρ b hs w z σ : ℝ} (hD : 1 - (1 - β) * (b + ρ * (1 - hs)) ≠ 0)
    (hz : z = b * w + ρ * w) (hσ : σ = ρ * w * hs)
    (h23 : w = (1 - β) * (z - σ) + β * p * (1 + c * θ)) :
    w = β * (1 + c * θ) / (1 - (1 - β) * (b + ρ * (1 - hs))) * p := by
  rw [div_mul_eq_mul_div, eq_div_iff hD]
  rw [hz, hσ] at h23
  linear_combination h23

/-- Pissarides, (5.34), p. 139: with the marginal cost `ρwh′(s)`, (5.29) and the wage (5.33)
give `ρs(1 + cθ)h′(s)/(1 − (1 − β)[b + ρ(1 − h(s))]) = cθ/(1 − β)`. -/
theorem eq_5_34 {β p c θ ρ b hs hs' s w : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p)
    (hD : 1 - (1 - β) * (b + ρ * (1 - hs)) ≠ 0)
    (hw : w = β * (1 + c * θ) / (1 - (1 - β) * (b + ρ * (1 - hs))) * p)
    (h29 : s * (ρ * w * hs') = β / (1 - β) * p * c * θ) :
    ρ * s * (1 + c * θ) * hs' / (1 - (1 - β) * (b + ρ * (1 - hs))) = c * θ / (1 - β) := by
  have h1b : (1 - β) ≠ 0 := by linarith
  rw [hw] at h29
  rw [div_eq_div_iff hD h1b]
  apply mul_left_cancel₀ (mul_pos hβ0 hp).ne'
  field_simp at h29
  linear_combination (β * p) * h29

/-- Pissarides, p. 139: "both the numerator and denominator of the left-hand fraction [of (5.34)]
increase in `s`" (given `θ`), for `h` convex with `h′ > 0`, `ρ > 0`. -/
theorem unemp_5_34_rise {h h' : ℝ → ℝ} {β c θ ρ b s₁ s₂ : ℝ} (hβ1 : β < 1) (hc : 0 ≤ c)
    (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hh : ConvexOn ℝ (Set.Ioi 0) h)
    (hd : ∀ x, 0 < x → HasDerivAt h (h' x) x) (hpos : ∀ x, 0 < x → 0 < h' x) (hs₁ : 0 < s₁)
    (hss : s₁ < s₂) :
    ρ * s₁ * (1 + c * θ) * h' s₁ < ρ * s₂ * (1 + c * θ) * h' s₂ ∧
      1 - (1 - β) * (b + ρ * (1 - h s₁)) < 1 - (1 - β) * (b + ρ * (1 - h s₂)) := by
  have hm := (choice_deriv_mono hs₁ hss hd).1 hh
  have hs₂ : 0 < s₂ := by linarith
  have ht := choice_tangent hh hs₁ hs₂ (hd s₁ hs₁)
  have hp1 := hpos s₁ hs₁
  have hcθ : 0 < 1 + c * θ := by positivity
  constructor
  · have : s₁ * h' s₁ < s₂ * h' s₂ := by nlinarith
    have := mul_lt_mul_of_pos_left this (mul_pos hρ hcθ)
    nlinarith
  · have hhm : h s₁ < h s₂ := by nlinarith [mul_pos hp1 (by linarith : (0 : ℝ) < s₂ - s₁)]
    have : 0 < (1 - β) * ρ * (h s₂ - h s₁) := mul_pos (mul_pos (by linarith) hρ) (by linarith)
    nlinarith

end Pissarides.SearchIntensity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §5.5: the labor share `β`, and an example on vacancies (Cobb–Douglas matching)

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §5.5, pp. 138–140, with the
Cobb–Douglas matching function `m(X, Y) = μX^{1/2}Y^{1/2}` (elasticity `η = 1/2`) and the
quadratic hours function `h(s) = s²/2`, so `σ(s, z) = zs²/2` (5.31).

* `share_cd`, `share_cd_M`: the matching function, `m(X, Y) = μ√X√Y`.
* `share_reduced`: (5.28) and (5.32) reduce to `θ = (1 − β)zs²/(βpc)` and
  `(p − z − zs²/2)√(β(1 − β)) μ√a√(pc) = (r + λ)pc√(zs)`: the share `β` enters only through
  `β(1 − β)`.
* `share_beta`: equilibrium intensity is a strictly increasing function of `β(1 − β)`; hence
  `share_beta_max`: it is maximal at `β = 1/2 = η` and lower at every other `β`.
* `share_exists`: for `0 < z < p` an equilibrium exists (intermediate value theorem), with
  `zs²/2 < p − z`, so hours `h(s) < 1` when `p ≤ 2z`.
* `share_beta_counter`: the book's claim (p. 138) that equilibrium intensity "rises in ... `β`"
  is false: raising `β` from `1/2` to `3/4` strictly lowers `s` in every equilibrium, and
  equilibria with feasible hours exist at both.
* `share_v_counter`: with `h(s) > 1` allowed, a rise in `p` can lower vacancies (the exact
  example behind `unemp_v_rises`).

Departure: the general-equilibrium effect of `β` is proved for this specification (Cobb–Douglas
`η = 1/2`, quadratic hours); it suffices to refute the book's unconditional claim.
-/

namespace Pissarides.SearchIntensity

open Miao.SearchAndMatching

/-- Pissarides, p. 126 (Cobb–Douglas restrictions): the matching function
`m(X, Y) = μX^{1/2}Y^{1/2}` (Miao's `dm_cdMatching` with exponent `1/2`). -/
noncomputable def share_cd (μ : ℝ) (hμ : 0 < μ) : DMMatchingFn :=
  dm_cdMatching μ (1 / 2) hμ (by norm_num) (by norm_num)

/-- Pissarides, p. 126: `m(X, Y) = μ√X√Y` for `X, Y ≥ 0`. -/
theorem share_cd_M {μ x y : ℝ} (hμ : 0 < μ) :
    (share_cd μ hμ).M x y = μ * √x * √y := by
  change μ * x ^ (1 / 2 : ℝ) * y ^ (1 - 1 / 2 : ℝ) = μ * √x * √y
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

/-- Pissarides, (5.28) and (5.32), pp. 132 and 138, with `m = μ√X√Y` and `σ = zs²/2`: a point
with `s > 0` is an equilibrium iff `θ = (1 − β)zs²/(βpc)` and
`(p − z − zs²/2)√(β(1 − β)) μ√a√(pc) = (r + λ)pc√(zs)`. -/
theorem share_reduced {μ β p z c r lam a s θ : ℝ} (hμ : 0 < μ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp : 0 < p) (hz : 0 < z) (hc : 0 < c) (ha : 0 < a) (hs : 0 < s) :
    (equilibrium_sc (fun x ↦ z * x) β p c s θ ∧
        equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) β p z c r lam
          (matching_q (share_cd μ hμ) s a θ) s θ) ↔
      (θ = (1 - β) * z * s ^ 2 / (β * p * c) ∧
        (p - z - z * s ^ 2 / 2) * (√(β * (1 - β)) * (μ * √a * √(p * c))) =
          (r + lam) * (p * c) * √(z * s)) := by
  have h1b : 0 < 1 - β := by linarith
  have hsc_iff : equilibrium_sc (fun x ↦ z * x) β p c s θ ↔
      θ = (1 - β) * z * s ^ 2 / (β * p * c) := by
    rw [equilibrium_sc]
    constructor
    · intro h
      rw [eq_div_iff (by positivity)]
      field_simp at h
      linarith
    · intro h
      rw [h]
      field_simp
  rw [hsc_iff]
  -- common facts once `θ` is known
  have common : θ = (1 - β) * z * s ^ 2 / (β * p * c) →
      (0 < θ ∧ β * p * c * θ = (1 - β) * z * s ^ 2 ∧
        matching_q (share_cd μ hμ) s a θ = μ * √(s / θ) * √a ∧
        (1 - β) * √(s / θ) * √(z * s) = √(β * (1 - β)) * √(p * c)) := by
    intro hθ
    have hθ0 : 0 < θ := by rw [hθ]; positivity
    refine ⟨hθ0, by rw [hθ]; field_simp, share_cd_M hμ, ?_⟩
    have hsθ : s / θ = β * p * c / ((1 - β) * z * s) := by rw [hθ]; field_simp
    have hX : 0 ≤ (1 - β) * √(s / θ) * √(z * s) := by positivity
    have hY : 0 ≤ √(β * (1 - β)) * √(p * c) := by positivity
    have hsq : ((1 - β) * √(s / θ) * √(z * s)) ^ 2 = (√(β * (1 - β)) * √(p * c)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsθ]
      field_simp
    exact (pow_left_inj₀ hX hY two_ne_zero).mp hsq
  constructor
  · rintro ⟨hθ, hj⟩
    obtain ⟨hθ0, e1, hq, key⟩ := common hθ
    refine ⟨hθ, ?_⟩
    have hq0 : 0 < matching_q (share_cd μ hμ) s a θ := (share_cd μ hμ).pos _ _ (div_pos hs hθ0) ha
    rw [equilibrium_jc] at hj
    have hL : (1 - β) * (p - z - z * s ^ 2 / 2) =
        (r + lam) / matching_q (share_cd μ hμ) s a θ * (p * c) := by linarith
    calc (p - z - z * s ^ 2 / 2) * (√(β * (1 - β)) * (μ * √a * √(p * c)))
        = (p - z - z * s ^ 2 / 2) * μ * √a * ((1 - β) * √(s / θ) * √(z * s)) := by
          rw [key]; ring
      _ = (1 - β) * (p - z - z * s ^ 2 / 2) * (μ * √(s / θ) * √a) * √(z * s) := by ring
      _ = (r + lam) / matching_q (share_cd μ hμ) s a θ * (p * c) *
            matching_q (share_cd μ hμ) s a θ * √(z * s) := by rw [hL, hq]
      _ = (r + lam) * (p * c) * √(z * s) := by field_simp
  · rintro ⟨hθ, hr⟩
    obtain ⟨hθ0, e1, hq, key⟩ := common hθ
    refine ⟨hθ, ?_⟩
    have hq0 : 0 < matching_q (share_cd μ hμ) s a θ := (share_cd μ hμ).pos _ _ (div_pos hs hθ0) ha
    have hzs : 0 < √(z * s) := Real.sqrt_pos.mpr (by positivity)
    have hL : (1 - β) * (p - z - z * s ^ 2 / 2) * (matching_q (share_cd μ hμ) s a θ * √(z * s)) =
        (r + lam) / matching_q (share_cd μ hμ) s a θ * (p * c) *
          (matching_q (share_cd μ hμ) s a θ * √(z * s)) := by
      calc (1 - β) * (p - z - z * s ^ 2 / 2) * (matching_q (share_cd μ hμ) s a θ * √(z * s))
          = (p - z - z * s ^ 2 / 2) * μ * √a * ((1 - β) * √(s / θ) * √(z * s)) := by
            rw [hq]; ring
        _ = (p - z - z * s ^ 2 / 2) * (√(β * (1 - β)) * (μ * √a * √(p * c))) := by
            rw [key]; ring
        _ = _ := by rw [hr]; field_simp
    have hL' := mul_right_cancel₀ (mul_pos hq0 hzs).ne' hL
    rw [equilibrium_jc]
    linarith

/-- Pissarides, p. 138 (corrected): with `m = μ√X√Y` and `σ = zs²/2`, equilibrium intensity is a
strictly increasing function of `β(1 − β)`: if `(s₁, θ₁)` and `(s₂, θ₂)` are equilibria at `β₁`
and `β₂` (all else equal) and `β₁(1 − β₁) < β₂(1 − β₂)`, then `s₁ < s₂`. -/
theorem share_beta {μ β₁ β₂ p z c r lam a s₁ s₂ θ₁ θ₂ : ℝ} (hμ : 0 < μ) (hβ₁0 : 0 < β₁)
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hp : 0 < p) (hz : 0 < z) (hc : 0 < c)
    (ha : 0 < a) (hrl : 0 < r + lam) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hg : β₁ * (1 - β₁) < β₂ * (1 - β₂))
    (hsc₁ : equilibrium_sc (fun x ↦ z * x) β₁ p c s₁ θ₁)
    (hjc₁ : equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) β₁ p z c r lam
      (matching_q (share_cd μ hμ) s₁ a θ₁) s₁ θ₁)
    (hsc₂ : equilibrium_sc (fun x ↦ z * x) β₂ p c s₂ θ₂)
    (hjc₂ : equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) β₂ p z c r lam
      (matching_q (share_cd μ hμ) s₂ a θ₂) s₂ θ₂) : s₁ < s₂ := by
  obtain ⟨-, r1⟩ := (share_reduced hμ hβ₁0 hβ₁1 hp hz hc ha hs₁).mp ⟨hsc₁, hjc₁⟩
  obtain ⟨-, r2⟩ := (share_reduced hμ hβ₂0 hβ₂1 hp hz hc ha hs₂).mp ⟨hsc₂, hjc₂⟩
  set C := μ * √a * √(p * c) with hC
  have hC0 : 0 < C := by positivity
  have hg₁ : 0 < √(β₁ * (1 - β₁)) := Real.sqrt_pos.mpr (mul_pos hβ₁0 (by linarith))
  have hgg : √(β₁ * (1 - β₁)) < √(β₂ * (1 - β₂)) :=
    Real.sqrt_lt_sqrt (mul_pos hβ₁0 (by linarith)).le hg
  have hR1 : 0 < (r + lam) * (p * c) * √(z * s₁) :=
    mul_pos (mul_pos hrl (mul_pos hp hc)) (Real.sqrt_pos.mpr (mul_pos hz hs₁))
  have hL1 : 0 < p - z - z * s₁ ^ 2 / 2 := by
    by_contra hcon
    have : (p - z - z * s₁ ^ 2 / 2) * (√(β₁ * (1 - β₁)) * C) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) (by positivity)
    linarith
  by_contra hcon
  have hle : s₂ ≤ s₁ := not_lt.mp hcon
  have hL : p - z - z * s₁ ^ 2 / 2 ≤ p - z - z * s₂ ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₂.le hle 2) hz.le
    linarith
  have hsq : √(z * s₂) ≤ √(z * s₁) := Real.sqrt_le_sqrt (by nlinarith)
  have : (p - z - z * s₁ ^ 2 / 2) * (√(β₁ * (1 - β₁)) * C) <
      (p - z - z * s₂ ^ 2 / 2) * (√(β₂ * (1 - β₂)) * C) := by
    calc (p - z - z * s₁ ^ 2 / 2) * (√(β₁ * (1 - β₁)) * C)
        < (p - z - z * s₁ ^ 2 / 2) * (√(β₂ * (1 - β₂)) * C) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hgg hC0) hL1
      _ ≤ (p - z - z * s₂ ^ 2 / 2) * (√(β₂ * (1 - β₂)) * C) :=
          mul_le_mul_of_nonneg_right hL (by positivity)
  have : (r + lam) * (p * c) * √(z * s₂) ≤ (r + lam) * (p * c) * √(z * s₁) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- Pissarides, p. 138 (corrected): with `m = μ√X√Y` (`η = 1/2`) and `σ = zs²/2`, equilibrium
intensity is maximal at `β = η = 1/2`: at any other `β ∈ (0, 1)` it is strictly lower. -/
theorem share_beta_max {μ β p z c r lam a s s₀ θ θ₀ : ℝ} (hμ : 0 < μ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hβ : β ≠ 1 / 2) (hp : 0 < p) (hz : 0 < z) (hc : 0 < c) (ha : 0 < a)
    (hrl : 0 < r + lam) (hs : 0 < s) (hs₀ : 0 < s₀)
    (hsc : equilibrium_sc (fun x ↦ z * x) β p c s θ)
    (hjc : equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) β p z c r lam
      (matching_q (share_cd μ hμ) s a θ) s θ)
    (hsc₀ : equilibrium_sc (fun x ↦ z * x) (1 / 2) p c s₀ θ₀)
    (hjc₀ : equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) (1 / 2) p z c r lam
      (matching_q (share_cd μ hμ) s₀ a θ₀) s₀ θ₀) : s < s₀ := by
  have hg : β * (1 - β) < 1 / 2 * (1 - 1 / 2) := by
    have : 0 < (β - 1 / 2) ^ 2 := by
      have : β - 1 / 2 ≠ 0 := sub_ne_zero.mpr hβ
      positivity
    nlinarith
  exact share_beta hμ hβ0 hβ1 (by norm_num) (by norm_num) hp hz hc ha hrl hs hs₀ hg hsc hjc
    hsc₀ hjc₀

/-- Pissarides, §5.5, p. 138: existence. With `m = μ√X√Y`, `σ = zs²/2`, `β ∈ (0, 1)` and
`0 < z < p`, the block (5.28), (5.32) has a solution, and it satisfies `zs²/2 < p − z` (so hours
`h(s) = s²/2 < 1` when `p ≤ 2z`). -/
theorem share_exists {μ β p z c r lam a : ℝ} (hμ : 0 < μ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hz : 0 < z) (hzp : z < p) (hc : 0 < c) (ha : 0 < a) (hrl : 0 < r + lam) :
    ∃ s θ : ℝ, 0 < s ∧ 0 < θ ∧ equilibrium_sc (fun x ↦ z * x) β p c s θ ∧
      equilibrium_jc (fun x ↦ z * (x ^ 2 / 2)) β p z c r lam
        (matching_q (share_cd μ hμ) s a θ) s θ ∧ z * s ^ 2 / 2 < p - z := by
  have hp : 0 < p := by linarith
  set G := √(β * (1 - β)) * (μ * √a * √(p * c)) with hG
  have hG0 : 0 < G := by
    have : 0 < β * (1 - β) := mul_pos hβ0 (by linarith)
    positivity
  set φ : ℝ → ℝ := fun s ↦ (p - z - z * s ^ 2 / 2) * G - (r + lam) * (p * c) * √(z * s)
    with hφ
  have hcont : Continuous φ := by
    rw [hφ]; fun_prop
  set S : ℝ := 2 * p / z + 1 with hS
  have hS1 : 1 ≤ S := by
    have : 0 < 2 * p / z := by positivity
    rw [hS]; linarith
  have hφ0 : 0 < φ 0 := by
    simp only [hφ, mul_zero, Real.sqrt_zero, sub_zero]
    norm_num
    exact mul_pos (by linarith) hG0
  have hφS : φ S < 0 := by
    simp only [hφ]
    have hzS : z * S = 2 * p + z := by rw [hS]; field_simp
    have hS2 : S ≤ S ^ 2 := by nlinarith
    have : p - z - z * S ^ 2 / 2 < 0 := by nlinarith
    have : 0 ≤ (r + lam) * (p * c) * √(z * S) := by positivity
    nlinarith
  obtain ⟨s, hsI, hs0⟩ : ∃ s ∈ Set.Icc (0 : ℝ) S, φ s = 0 :=
    intermediate_value_Icc' (by linarith) hcont.continuousOn ⟨hφS.le, hφ0.le⟩
  have hs : 0 < s := by
    rcases hsI.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hs0; linarith
  have hr : (p - z - z * s ^ 2 / 2) * G = (r + lam) * (p * c) * √(z * s) := by
    simp only [hφ] at hs0; linarith
  refine ⟨s, (1 - β) * z * s ^ 2 / (β * p * c), hs, by positivity, ?_⟩
  obtain ⟨h1, h2⟩ := (share_reduced hμ hβ0 hβ1 hp hz hc ha hs).mpr ⟨rfl, hr⟩
  refine ⟨h1, h2, ?_⟩
  have : 0 < (r + lam) * (p * c) * √(z * s) :=
    mul_pos (mul_pos hrl (mul_pos hp hc)) (Real.sqrt_pos.mpr (mul_pos hz hs))
  have : 0 < (p - z - z * s ^ 2 / 2) * G := by linarith
  have := (pos_iff_pos_of_mul_pos this).mpr hG0
  linarith

/-- Pissarides, p. 138: "by differentiation we establish that equilibrium search intensity rises
in ... the share of wages in the wage bargain, `β`" is false in general equilibrium.
Counterexample with `m = √X√Y`, `σ = zs²/2`, `p = 3/2`, `z = 1`, `c = 1`, `a = 1`, `r = 1/20`,
`λ = 1/10`: equilibria exist at `β = 1/2` and at `β = 3/4`, with hours `s²/2 < 1` in both, and in
every such pair intensity is strictly lower at the higher `β`. -/
theorem share_beta_counter :
    (∃ s₁ θ₁ s₂ θ₂ : ℝ, 0 < s₁ ∧ 0 < θ₁ ∧ 0 < s₂ ∧ 0 < θ₂ ∧
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (3 / 2) 1 s₁ θ₁ ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₁ 1 θ₁) s₁ θ₁ ∧
      equilibrium_sc (fun x ↦ 1 * x) (3 / 4) (3 / 2) 1 s₂ θ₂ ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (3 / 4) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₂ 1 θ₂) s₂ θ₂ ∧
      s₂ < s₁ ∧ s₁ ^ 2 / 2 < 1 ∧ s₂ ^ 2 / 2 < 1) ∧
    ∀ s₁ θ₁ s₂ θ₂ : ℝ, 0 < s₁ → 0 < s₂ →
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (3 / 2) 1 s₁ θ₁ →
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₁ 1 θ₁) s₁ θ₁ →
      equilibrium_sc (fun x ↦ 1 * x) (3 / 4) (3 / 2) 1 s₂ θ₂ →
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (3 / 4) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₂ 1 θ₂) s₂ θ₂ → s₂ < s₁ := by
  have hall : ∀ s₁ θ₁ s₂ θ₂ : ℝ, 0 < s₁ → 0 < s₂ →
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (3 / 2) 1 s₁ θ₁ →
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₁ 1 θ₁) s₁ θ₁ →
      equilibrium_sc (fun x ↦ 1 * x) (3 / 4) (3 / 2) 1 s₂ θ₂ →
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (3 / 4) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₂ 1 θ₂) s₂ θ₂ → s₂ < s₁ := by
    intro s₁ θ₁ s₂ θ₂ hs₁ hs₂ a1 b1 a2 b2
    exact share_beta one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) one_pos one_pos one_pos (by norm_num) hs₂ hs₁ (by norm_num) a2 b2 a1 b1
  refine ⟨?_, hall⟩
  obtain ⟨s₁, θ₁, hs₁, hθ₁, a1, b1, c1⟩ := share_exists (μ := 1) (β := 1 / 2) (p := 3 / 2)
    (z := 1) (c := 1) (r := 1 / 20) (lam := 1 / 10) (a := 1) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num) one_pos one_pos (by norm_num)
  obtain ⟨s₂, θ₂, hs₂, hθ₂, a2, b2, c2⟩ := share_exists (μ := 1) (β := 3 / 4) (p := 3 / 2)
    (z := 1) (c := 1) (r := 1 / 20) (lam := 1 / 10) (a := 1) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num) one_pos one_pos (by norm_num)
  exact ⟨s₁, θ₁, s₂, θ₂, hs₁, hθ₁, hs₂, hθ₂, a1, b1, a2, b2,
    hall s₁ θ₁ s₂ θ₂ hs₁ hs₂ a1 b1 a2 b2, by linarith, by linarith⟩

/-- Pissarides, pp. 139–140 (Figures 5.2–5.3): an instance of `unemp_statics_p` and
`unemp_v_rises`. With `m = √X√Y`, `h(s) = s²/2`, `β = 1/2`, `z = 1`, `c = 1`, `a = 1`,
`r = 1/20`, `λ = 1/10`, equilibria exist at `p = 5/4` and `p = 3/2` with hours `h(s) < 1`, and
from the first to the second `s` and `θ` rise and vacancies `v = λθ/(λ + θq)` rise. -/
theorem share_v_rises_instance :
    ∃ s₁ θ₁ s₂ θ₂ : ℝ, 0 < s₁ ∧ 0 < θ₁ ∧ 0 < s₂ ∧ 0 < θ₂ ∧
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (5 / 4) 1 s₁ θ₁ ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (5 / 4) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₁ 1 θ₁) s₁ θ₁ ∧
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (3 / 2) 1 s₂ θ₂ ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (3 / 2) 1 1 (1 / 20) (1 / 10)
        (matching_q (share_cd 1 one_pos) s₂ 1 θ₂) s₂ θ₂ ∧
      s₁ ^ 2 / 2 < 1 ∧ s₂ ^ 2 / 2 < 1 ∧ s₁ < s₂ ∧ θ₁ < θ₂ ∧
      1 / 10 * θ₁ / (1 / 10 + θ₁ * matching_q (share_cd 1 one_pos) s₁ 1 θ₁) <
        1 / 10 * θ₂ / (1 / 10 + θ₂ * matching_q (share_cd 1 one_pos) s₂ 1 θ₂) := by
  obtain ⟨-, -, hconv, hder, -⟩ := equilibrium_irs
  obtain ⟨s₁, θ₁, hs₁, hθ₁, a1, b1, c1⟩ := share_exists (μ := 1) (β := 1 / 2) (p := 5 / 4)
    (z := 1) (c := 1) (r := 1 / 20) (lam := 1 / 10) (a := 1) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num) one_pos one_pos (by norm_num)
  obtain ⟨s₂, θ₂, hs₂, hθ₂, a2, b2, c2⟩ := share_exists (μ := 1) (β := 1 / 2) (p := 3 / 2)
    (z := 1) (c := 1) (r := 1 / 20) (lam := 1 / 10) (a := 1) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num) one_pos one_pos (by norm_num)
  have h2 : s₂ ^ 2 / 2 < 1 := by linarith
  obtain ⟨hs, hθ⟩ := unemp_statics (share_cd 1 one_pos) (h := fun x ↦ x ^ 2 / 2) (h' := fun x ↦ x)
    (by norm_num) (by norm_num) one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
    one_pos (by norm_num) hconv.convexOn (fun x _ ↦ hder x) (fun x hx ↦ hx) h2.le hs₁ hs₂ hθ₁
    hθ₂ a1 b1 a2 b2
  obtain ⟨-, hv⟩ := unemp_v_rises (share_cd 1 one_pos) (h := fun x ↦ x ^ 2 / 2)
    (h' := fun x ↦ x) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) one_pos (by norm_num) hconv (fun x _ ↦ hder x) (fun x hx ↦ hx)
    h2 hs₁ hs₂ hθ₁ hθ₂ a1 b1 a2 b2
  exact ⟨s₁, θ₁, s₂, θ₂, hs₁, hθ₁, hs₂, hθ₂, a1, b1, a2, b2, by linarith, h2, hs, hθ, hv⟩

/-- Pissarides, p. 140 ("the effect on job vacancies is generally ambiguous"): the effect can be
negative only if hours `h(s) > 1` are allowed. Example with `m = √X√Y`, `h(s) = s²/2`
(`h(2) = 2 > 1`), `β = 1/2`, `z = 1`, `c = 57/7`, `a = 1`, `r = 3/76`, `λ = 1/38`: at `p = 57/14`
the equilibrium is `(s, θ) = (2, 392/3249)`, at `p = 114` it is `(14, 686/3249)`, and vacancies
`v = λθ/(λ + θq)` fall although `p` rises. -/
theorem share_v_counter :
    equilibrium_sc (fun x ↦ 1 * x) (1 / 2) (57 / 14) (57 / 7) 2 (392 / 3249) ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) (57 / 14) 1 (57 / 7) (3 / 76) (1 / 38)
        (matching_q (share_cd 1 one_pos) 2 1 (392 / 3249)) 2 (392 / 3249) ∧
      equilibrium_sc (fun x ↦ 1 * x) (1 / 2) 114 (57 / 7) 14 (686 / 3249) ∧
      equilibrium_jc (fun x ↦ 1 * (x ^ 2 / 2)) (1 / 2) 114 1 (57 / 7) (3 / 76) (1 / 38)
        (matching_q (share_cd 1 one_pos) 14 1 (686 / 3249)) 14 (686 / 3249) ∧
      1 / 38 * (686 / 3249) /
          (1 / 38 + 686 / 3249 * matching_q (share_cd 1 one_pos) 14 1 (686 / 3249)) <
        1 / 38 * (392 / 3249) /
          (1 / 38 + 392 / 3249 * matching_q (share_cd 1 one_pos) 2 1 (392 / 3249)) ∧
      1 < (2 : ℝ) ^ 2 / 2 := by
  have q1 : matching_q (share_cd 1 one_pos) 2 1 (392 / 3249) = 57 / 14 := by
    rw [matching_q, share_cd_M, show (2 : ℝ) / (392 / 3249) = (57 / 14) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  have q2 : matching_q (share_cd 1 one_pos) 14 1 (686 / 3249) = 57 / 7 := by
    rw [matching_q, share_cd_M, show (14 : ℝ) / (686 / 3249) = (57 / 7) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  rw [q1, q2]
  norm_num [equilibrium_sc, equilibrium_jc]

end Pissarides.SearchIntensity

set_option linter.style.longLine false
#print axioms Pissarides.SearchIntensity.matching_qwi
#print axioms Pissarides.SearchIntensity.matching_qj
#print axioms Pissarides.SearchIntensity.matching_qw
#print axioms Pissarides.SearchIntensity.matching_q
#print axioms Pissarides.SearchIntensity.matching_M_div
#print axioms Pissarides.SearchIntensity.eq_5_2
#print axioms Pissarides.SearchIntensity.eq_5_3
#print axioms Pissarides.SearchIntensity.matching_rate_worker
#print axioms Pissarides.SearchIntensity.matching_rate_firm
#print axioms Pissarides.SearchIntensity.eq_5_4
#print axioms Pissarides.SearchIntensity.eq_5_5
#print axioms Pissarides.SearchIntensity.eq_5_6
#print axioms Pissarides.SearchIntensity.matching_qw_mono
#print axioms Pissarides.SearchIntensity.matching_q_mono
#print axioms Pissarides.SearchIntensity.matching_Mu_homog
#print axioms Pissarides.SearchIntensity.matching_Mu_bounds
#print axioms Pissarides.SearchIntensity.eq_5_7
#print axioms Pissarides.SearchIntensity.matching_eta_elasticity
#print axioms Pissarides.SearchIntensity.matching_eta_cd
#print axioms Pissarides.SearchIntensity.eq_5_8
#print axioms Pissarides.SearchIntensity.matching_beveridge_shift
#print axioms Pissarides.SearchIntensity.choice_value
#print axioms Pissarides.SearchIntensity.choice_value_eq
#print axioms Pissarides.SearchIntensity.choice_value_hasDerivAt
#print axioms Pissarides.SearchIntensity.choice_tangent
#print axioms Pissarides.SearchIntensity.choice_tangent_strict
#print axioms Pissarides.SearchIntensity.choice_deriv_mono
#print axioms Pissarides.SearchIntensity.choice_optimum
#print axioms Pissarides.SearchIntensity.choice_optimum_unique
#print axioms Pissarides.SearchIntensity.choice_optimum_iff
#print axioms Pissarides.SearchIntensity.choice_linear
#print axioms Pissarides.SearchIntensity.choice_linear_foc
#print axioms Pissarides.SearchIntensity.choice_linear_example
#print axioms Pissarides.SearchIntensity.eq_5_10
#print axioms Pissarides.SearchIntensity.eq_5_11
#print axioms Pissarides.SearchIntensity.eq_5_12
#print axioms Pissarides.SearchIntensity.eq_5_13
#print axioms Pissarides.SearchIntensity.eq_5_14
#print axioms Pissarides.SearchIntensity.choice_psi
#print axioms Pissarides.SearchIntensity.choice_psi_iff
#print axioms Pissarides.SearchIntensity.choice_psi_strictAnti
#print axioms Pissarides.SearchIntensity.choice_root_lt
#print axioms Pissarides.SearchIntensity.choice_statics_y
#print axioms Pissarides.SearchIntensity.choice_statics_R
#print axioms Pissarides.SearchIntensity.choice_statics_k
#print axioms Pissarides.SearchIntensity.choice_statics_theta
#print axioms Pissarides.SearchIntensity.choice_statics_a
#print axioms Pissarides.SearchIntensity.choice_statics_z
#print axioms Pissarides.SearchIntensity.choice_statics_z_counter
#print axioms Pissarides.SearchIntensity.eq_5_16
#print axioms Pissarides.SearchIntensity.choice_strictConvex_mul
#print axioms Pissarides.SearchIntensity.eq_5_17
#print axioms Pissarides.SearchIntensity.eq_5_18
#print axioms Pissarides.SearchIntensity.eq_5_19
#print axioms Pissarides.SearchIntensity.eq_5_20
#print axioms Pissarides.SearchIntensity.choice_firm_statics_p
#print axioms Pissarides.SearchIntensity.eq_5_21
#print axioms Pissarides.SearchIntensity.eq_5_22
#print axioms Pissarides.SearchIntensity.choice_adv_unique
#print axioms Pissarides.SearchIntensity.choice_adv_min
#print axioms Pissarides.SearchIntensity.equilibrium_sc
#print axioms Pissarides.SearchIntensity.equilibrium_jc
#print axioms Pissarides.SearchIntensity.eq_5_23
#print axioms Pissarides.SearchIntensity.eq_5_24
#print axioms Pissarides.SearchIntensity.eq_5_25
#print axioms Pissarides.SearchIntensity.eq_5_26
#print axioms Pissarides.SearchIntensity.equilibrium_5_26_from_5_14
#print axioms Pissarides.SearchIntensity.eq_5_28
#print axioms Pissarides.SearchIntensity.equilibrium_jc_rising
#print axioms Pissarides.SearchIntensity.equilibrium_sc_rising
#print axioms Pissarides.SearchIntensity.equilibrium_unique
#print axioms Pissarides.SearchIntensity.equilibrium_slopes
#print axioms Pissarides.SearchIntensity.equilibrium_linear_iff
#print axioms Pissarides.SearchIntensity.equilibrium_irs
#print axioms Pissarides.SearchIntensity.eq_5_31
#print axioms Pissarides.SearchIntensity.eq_5_32
#print axioms Pissarides.SearchIntensity.unemp_normal
#print axioms Pissarides.SearchIntensity.unemp_homog
#print axioms Pissarides.SearchIntensity.unemp_shift_sc
#print axioms Pissarides.SearchIntensity.unemp_shift_jc
#print axioms Pissarides.SearchIntensity.unemp_statics
#print axioms Pissarides.SearchIntensity.unemp_statics_p
#print axioms Pissarides.SearchIntensity.unemp_statics_z
#print axioms Pissarides.SearchIntensity.unemp_v_rises
#print axioms Pissarides.SearchIntensity.unemp_wage_rises
#print axioms Pissarides.SearchIntensity.unemp_beta_given_theta
#print axioms Pissarides.SearchIntensity.unemp_separable
#print axioms Pissarides.SearchIntensity.unemp_separable_partial
#print axioms Pissarides.SearchIntensity.eq_5_33
#print axioms Pissarides.SearchIntensity.eq_5_34
#print axioms Pissarides.SearchIntensity.unemp_5_34_rise
#print axioms Pissarides.SearchIntensity.share_cd
#print axioms Pissarides.SearchIntensity.share_cd_M
#print axioms Pissarides.SearchIntensity.share_reduced
#print axioms Pissarides.SearchIntensity.share_beta
#print axioms Pissarides.SearchIntensity.share_beta_max
#print axioms Pissarides.SearchIntensity.share_exists
#print axioms Pissarides.SearchIntensity.share_beta_counter
#print axioms Pissarides.SearchIntensity.share_v_rises_instance
#print axioms Pissarides.SearchIntensity.share_v_counter
