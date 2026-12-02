/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISSearchIntensity.Equilibrium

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
