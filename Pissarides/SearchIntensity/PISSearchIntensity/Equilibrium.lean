/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISSearchIntensity.Choice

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
