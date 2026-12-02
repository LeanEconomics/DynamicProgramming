/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISLaborMarket.Matching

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
