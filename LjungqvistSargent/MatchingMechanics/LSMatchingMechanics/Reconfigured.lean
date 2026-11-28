/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSMatchingMechanics.FundamentalSurplus

/-!
# Reconfigured matching models: fixed matching costs, sticky wages, alternating offers

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.2.6-30.2.8,
pp. 1277-1282.

Each model's equilibrium equation is put in the template form `y − x = K·H(θ)` of (30.2.1)
(`eq_30_2_1`), which yields a differentiable local tightness function and the factorisation
`η_{θ,y} = Υ·y/(y − x)`.

* §30.2.6, fixed matching cost `H` (Pissarides): (30.2.8)-(30.2.14) and the annuity
  `a = β(r + s)H` (`eq_30_2_8` … `eq_30_2_14`, `rc_annuity`); `x = z + β(r + s)H`, `Υ = Υ_Nash`.
* §30.2.7, Hall's sticky wage `ŵ`: (30.2.15); an equilibrium with `q(θ) ≤ 1` exists iff
  `ŵ ≤ y − (r + s)c`, and it is unique (`rc_sticky_exists_iff`, `rc_sticky_unique`); (30.2.16)
  with `Υ_sticky = 1/α` (`eq_30_2_16`); `ŵ = z` is Nash bargaining with `φ = 0`
  (`rc_sticky_nash`).
* §30.2.8, Hall–Milgrom alternating offers: (30.2.17)-(30.2.26). The two indifference conditions
  have the unique solution (30.2.24) (`eq_30_2_24`); footnote 8 (`rc_hm_fn8`); with Cobb–Douglas
  matching an equilibrium exists and is unique iff `z + β̃γ < y` (`rc_hm_existsUnique`);
  (30.2.26) with `x = z + β̃γ` and `Υ = 1/α` (`eq_30_2_26`). The worker's outside value drops out
  of (30.2.21) exactly when `δ = s` (`rc_hm_U_dropout`).

The book takes the barely acceptable offers `w_f`, `w_w` as given; the subgame-perfect
alternating-offer game behind them is not formalised (see the source map).
-/

namespace LS.MatchingMechanics

open Filter Topology LS.SearchMatchingLotteries

/-- LS, (30.2.8), p. 1277: `∑ β^t(1 − s)^t[y − (1 − β)U] = [y − (1 − β)U]/(1 − β(1 − s))`, so
the match surplus net of the fixed cost is `S = [y − (1 − β)U − (1 − β(1 − s))H]/(1 − β(1 − s))`.
-/
theorem eq_30_2_8 {β s y U H : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasSum (fun t : ℕ ↦ β ^ t * (1 - s) ^ t * (y - (1 - β) * U))
      ((y - (1 - β) * U) / (1 - β * (1 - s))) ∧
    (y - (1 - β) * U) / (1 - β * (1 - s)) - H =
      (y - (1 - β) * U - (1 - β * (1 - s)) * H) / (1 - β * (1 - s)) := by
  have hb0 : 0 ≤ β * (1 - s) := mul_nonneg hβ0 (by linarith)
  have hb1 : β * (1 - s) < 1 := by nlinarith
  have hd : 0 < 1 - β * (1 - s) := by linarith
  refine ⟨?_, by field_simp⟩
  have := (hasSum_geometric_of_lt_one hb0 hb1).mul_right (y - (1 - β) * U)
  convert this using 1
  · funext t; rw [mul_pow]
  · field_simp

/-- LS, (30.2.10), p. 1277: `U = z + β[θqS_w + U]` with `S_w = φS`, `S_f = (1 − φ)S` gives
`U = [z + βθq·φ/(1 − φ)·S_f]/(1 − β)`. -/
theorem eq_30_2_10 {β z f U φ S : ℝ} (hβ1 : β < 1) (hφ1 : φ < 1)
    (hU : U = z + β * (f * (φ * S) + U)) :
    U = (z + β * f * (φ / (1 - φ)) * ((1 - φ) * S)) / (1 - β) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : (1 - φ) ≠ 0 := by linarith
  field_simp
  linear_combination hU

/-- LS, (30.2.11), p. 1278: from (30.2.8)-(30.2.10), with `β(1 + r) = 1` and
`1 − β(1 − s) = β(r + s)`, `S_f = (1 − φ)(y − z − β(r + s)H)/(β(r + s) + βθqφ)`. -/
theorem eq_30_2_11 {β r s y z f U φ S H : ℝ} (hβ0 : 0 < β) (hβ : β * (1 + r) = 1)
    (hrs : 0 < r + s) (hf : 0 ≤ f) (hφ0 : 0 ≤ φ)
    (h8 : S = (y - (1 - β) * U - (1 - β * (1 - s)) * H) / (1 - β * (1 - s)))
    (h10 : (1 - β) * U = z + β * f * (φ * S)) :
    (1 - φ) * S = (1 - φ) * (y - z - β * (r + s) * H) / (β * (r + s) + β * f * φ) := by
  have hk : 1 - β * (1 - s) = β * (r + s) := by linear_combination (-1 : ℝ) * hβ
  have hp : 0 < β * (r + s) := by positivity
  have hd : 0 < β * (r + s) + β * f * φ := by positivity
  rw [hk, h10] at h8
  have : S * (β * (r + s) + β * f * φ) = y - z - β * (r + s) * H := by
    field_simp at h8; linear_combination h8
  field_simp
  linear_combination (1 - φ) * this

/-- LS, (30.2.12), p. 1278: the zero-profit condition `c = βq(θ)S_f` iff `S_f = c/(βq(θ))`. -/
theorem eq_30_2_12 {β c q Sf : ℝ} (hβ : 0 < β) (hq : 0 < q) :
    c = β * q * Sf ↔ Sf = c / (β * q) := by
  rw [eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- LS, (30.2.13), p. 1278: (30.2.11) and (30.2.12) together give
`(1 − φ)/c·[y − z − β(r + s)H] = (r + s)/q(θ) + φθ`. -/
theorem eq_30_2_13 {β r s y z c θ q φ H Sf : ℝ} (hβ0 : 0 < β) (hq : 0 < q) (hc : 0 < c)
    (hrs : 0 < r + s) (hθ : 0 ≤ θ) (hφ0 : 0 ≤ φ)
    (h11 : Sf = (1 - φ) * (y - z - β * (r + s) * H) / (β * (r + s) + β * (θ * q) * φ))
    (h12 : Sf = c / (β * q)) :
    (1 - φ) / c * (y - z - β * (r + s) * H) = (r + s) / q + φ * θ := by
  have hd : 0 < β * (r + s) + β * (θ * q) * φ := by positivity
  rw [h12, eq_div_iff hd.ne'] at h11
  field_simp at h11 ⊢
  nlinarith [h11]

/-- LS, p. 1278: the annuity `a` with `∑ β^t(1 − s)^t a = H` is `a = [1 − β(1 − s)]H = β(r + s)H`.
-/
theorem rc_annuity {β r s a H : ℝ} (hβ0 : 0 < β) (hβ : β * (1 + r) = 1) (hr : 0 < r)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasSum (fun t : ℕ ↦ β ^ t * (1 - s) ^ t * a) H ↔ a = β * (r + s) * H := by
  rw [fs_fn4_annuity hβ0 hβ hr hs0 hs1]
  constructor <;> intro h <;> rw [h] <;> ring

/-- LS, (30.2.14), p. 1278: with a fixed matching cost the elasticity of tightness is
`Υ_Nash·y/(y − z − β(r + s)H)`: near any solution `θ₀ > 0` of (30.2.13) there is a
differentiable solution `θ(y)` with `dθ/dy·y/θ` equal to that expression. -/
theorem eq_30_2_14 {q : ℝ → ℝ} {q' r s φ α c β H y₀ z θ₀ : ℝ} (hq : HasStrictDerivAt q q' θ₀)
    (hθ : 0 < θ₀) (hq0 : 0 < q θ₀) (hel : -q' * θ₀ / q θ₀ = α) (hα : 0 < α) (hrs : 0 < r + s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c)
    (h13 : (1 - φ) / c * (y₀ - z - β * (r + s) * H) = (r + s) / q θ₀ + φ * θ₀) :
    ∃ θf : ℝ → ℝ, θf y₀ = θ₀ ∧
      (∀ᶠ y in 𝓝 y₀,
        (1 - φ) / c * (y - z - β * (r + s) * H) = (r + s) / q (θf y) + φ * θf y) ∧
      HasDerivAt θf ((r + s + φ * θ₀ * q θ₀) / (α * (r + s) + φ * θ₀ * q θ₀) *
        (θ₀ / (y₀ - z - β * (r + s) * H))) y₀ := by
  have h2 : (1 - φ) / c * (y₀ - (z + β * (r + s) * H)) = (r + s) / q θ₀ + φ * θ₀ := by
    rw [← h13]; ring
  obtain ⟨θf, h0, hev, hd, -⟩ := eq_30_2_4 hq hθ hq0 hel hα hrs hφ0 hφ1 hc h2
  refine ⟨θf, h0, ?_, ?_⟩
  · filter_upwards [hev] with y hy
    rw [← hy]; ring
  · convert hd using 3; ring

/-- LS, (30.2.15), p. 1279: with a constant wage `ŵ`, the firm's value `J = (y − ŵ)/(1 − β(1 − s))`
and zero profits `J = c/(βq(θ))` give `ŵ = y − (r + s)c/q(θ)` (with `β(1 + r) = 1`). -/
theorem eq_30_2_15 {β r s y w c q J : ℝ} (hβ0 : 0 < β) (hβ : β * (1 + r) = 1)
    (hrs : 0 < r + s) (hq : 0 < q)
    (hJ : J = (y - w) / (1 - β * (1 - s))) (h5 : J = c / (β * q)) :
    w = y - (r + s) * c / q := by
  have hk : 1 - β * (1 - s) = β * (r + s) := by linear_combination (-1 : ℝ) * hβ
  rw [hk, h5] at hJ
  have hp : 0 < β * (r + s) := by positivity
  field_simp at hJ ⊢
  nlinarith [hJ]

/-- LS, p. 1279: with Cobb–Douglas `q(θ) = Aθ^{−α}`, there is an equilibrium `θ > 0` of (30.2.15)
with a vacancy-filling probability `q(θ) ≤ 1` iff `ŵ ≤ y − (r + s)c`. -/
theorem rc_sticky_exists_iff {A α r s y w c : ℝ} (hA : 0 < A) (hα : 0 < α) (hrs : 0 < r + s)
    (hc : 0 < c) :
    (∃ θ, 0 < θ ∧ w = y - (r + s) * c / cdq A α θ ∧ cdq A α θ ≤ 1) ↔
      w ≤ y - (r + s) * c := by
  have hk : 0 < (r + s) * c := by positivity
  constructor
  · rintro ⟨θ, hθ, h15, hq1⟩
    have hq0 : 0 < cdq A α θ := (fs_cdq_strict (α := α) hA hθ).2.2
    have : (r + s) * c ≤ (r + s) * c / cdq A α θ := by
      rw [le_div_iff₀ hq0]; nlinarith
    linarith
  · intro hw
    have hyw : 0 < y - w := by linarith
    obtain ⟨θ, ⟨hθ, hq⟩, -⟩ := fs_cdq_existsUnique hA hα (div_pos hk hyw)
    refine ⟨θ, hθ, ?_, ?_⟩
    · rw [hq]; field_simp; ring
    · rw [hq, div_le_one hyw]; linarith

/-- LS, p. 1279: the sticky-wage equilibrium tightness is unique. -/
theorem rc_sticky_unique {A α r s y w c θ θ' : ℝ} (hA : 0 < A) (hα : 0 < α) (hrs : 0 < r + s)
    (hc : 0 < c) (hθ : 0 < θ) (hθ' : 0 < θ') (h : w = y - (r + s) * c / cdq A α θ)
    (h' : w = y - (r + s) * c / cdq A α θ') : θ = θ' := by
  have hq0 := (fs_cdq_strict (α := α) hA hθ).2.2
  have hq0' := (fs_cdq_strict (α := α) hA hθ').2.2
  have hk : 0 < (r + s) * c := by positivity
  have hyw : 0 < y - w := by
    have : y - w = (r + s) * c / cdq A α θ := by rw [h]; ring
    rw [this]; positivity
  obtain ⟨t, -, ht⟩ := fs_cdq_existsUnique hA hα (div_pos hk hyw)
  have e1 : cdq A α θ = (r + s) * c / (y - w) := by
    rw [h]; field_simp; ring
  have e2 : cdq A α θ' = (r + s) * c / (y - w) := by
    rw [h']; field_simp; ring
  exact (ht θ ⟨hθ, e1⟩).trans (ht θ' ⟨hθ', e2⟩).symm

/-- The function `θ ↦ 1/q(θ)` has the strict derivative `α/(θq(θ))` when `−q′θ/q = α`, and
`(1/q)/(θ·α/(θq)) = 1/α`. -/
theorem rc_inv_q {q : ℝ → ℝ} {q' α θ : ℝ} (hq : HasStrictDerivAt q q' θ) (hθ : 0 < θ)
    (hq0 : 0 < q θ) (hel : -q' * θ / q θ = α) (hα : 0 < α) :
    HasStrictDerivAt (fun t ↦ 1 / q t) (α / (θ * q θ)) θ ∧
    1 / q θ / (θ * (α / (θ * q θ))) = 1 / α := by
  have hq' : q' = -α * q θ / θ := by rw [← hel]; field_simp
  refine ⟨?_, by field_simp⟩
  have h1 := (hasStrictDerivAt_const θ (1 : ℝ)).div hq hq0.ne'
  convert h1 using 1
  rw [hq']; field_simp; ring

/-- LS, (30.2.16), p. 1279: near any sticky-wage equilibrium `θ₀ > 0`, the tightness is a
differentiable function of `y` with `η_{θ,y} = (1/α)·y/(y − ŵ)`; `Υ_sticky = 1/α`. -/
theorem eq_30_2_16 {q : ℝ → ℝ} {q' r s α c w y₀ θ₀ : ℝ} (hq : HasStrictDerivAt q q' θ₀)
    (hθ : 0 < θ₀) (hq0 : 0 < q θ₀) (hel : -q' * θ₀ / q θ₀ = α) (hα : 0 < α) (hrs : 0 < r + s)
    (hc : 0 < c) (h15 : w = y₀ - (r + s) * c / q θ₀) :
    ∃ θf : ℝ → ℝ, θf y₀ = θ₀ ∧ (∀ᶠ y in 𝓝 y₀, w = y - (r + s) * c / q (θf y)) ∧
      ∃ d, HasDerivAt θf d y₀ ∧ d * y₀ / θ₀ = 1 / α * (y₀ / (y₀ - w)) := by
  obtain ⟨hH, hΥ⟩ := rc_inv_q hq hθ hq0 hel hα
  have hK : 0 < (r + s) * c := by positivity
  have heq : y₀ - w = (r + s) * c * (1 / q θ₀) := by rw [h15]; field_simp; ring
  have hyw : y₀ - w ≠ 0 := by rw [heq]; positivity
  obtain ⟨θf, h0, hev, hd, hel'⟩ :=
    eq_30_2_1 hH hK.ne' (by positivity) hθ.ne' heq hyw
  refine ⟨θf, h0, ?_, _, hd, by rw [hel', hΥ]⟩
  filter_upwards [hev] with y hy
  have : (r + s) * c / q (θf y) = (r + s) * c * (1 / q (θf y)) := by ring
  rw [this]; linarith

/-- LS, p. 1279: with `ŵ = z`, the sticky-wage equilibrium (30.2.15) is the Nash-bargaining
equilibrium (30.2.2) with `φ = 0`, and then `Υ_Nash = 1/α = Υ_sticky`. -/
theorem rc_sticky_nash {r s y z c θ q α : ℝ} (hc : 0 < c) (hq : 0 < q) (hα : 0 < α)
    (hrs : 0 < r + s) :
    (z = y - (r + s) * c / q ↔ (1 - 0) / c * (y - z) = (r + s) / q + 0 * θ) ∧
    (r + s + 0 * θ * q) / (α * (r + s) + 0 * θ * q) = 1 / α := by
  refine ⟨?_, by rw [zero_mul, zero_mul, add_zero, add_zero]; field_simp⟩
  constructor
  · intro h; rw [h]; field_simp; ring
  · intro h
    field_simp at h
    field_simp
    linarith

/-- LS, (30.2.17)-(30.2.18), p. 1281: (29.3.7) `E = w + β[(1 − s)E + sU]` iff
`E = (w + βsU)/(1 − β(1 − s))`, and (29.3.3) with `V = 0` iff `J = (y − w)/(1 − β(1 − s))`. -/
theorem eq_30_2_17_18 {β s w y U E J : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hs0 : 0 ≤ s) :
    (E = w + β * ((1 - s) * E + s * U) ↔ E = (w + β * s * U) / (1 - β * (1 - s))) ∧
    (J = y - w + β * ((1 - s) * J + s * 0) ↔ J = (y - w) / (1 - β * (1 - s))) := by
  have hd : 0 < 1 - β * (1 - s) := by nlinarith
  refine ⟨?_, ?_⟩ <;> rw [eq_div_iff hd.ne'] <;> constructor <;> intro h <;> linarith

/-- LS, (30.2.19)-(30.2.21), p. 1281: the worker's indifference condition (30.2.19) is
equivalent to (30.2.21), in which `U` enters with the coefficient
`β(1 − β)(δ − s)/(1 − β(1 − s))`. -/
theorem eq_30_2_21 {β s δ z U wf ww : ℝ} (hd : 1 - β * (1 - s) ≠ 0) :
    ((wf + β * s * U) / (1 - β * (1 - s)) =
        z + β * ((1 - δ) * ((ww + β * s * U) / (1 - β * (1 - s))) + δ * U)) ↔
      wf / (1 - β * (1 - s)) = z + β * (1 - δ) * (ww / (1 - β * (1 - s))) +
        β * ((1 - β) / (1 - β * (1 - s))) * (δ - s) * U := by
  constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination h

/-- LS, p. 1281: the outside value `U` drops out of (30.2.21) iff `δ = s` (for `0 < β < 1`). -/
theorem rc_hm_U_dropout {β s δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < 1 - β * (1 - s)) :
    β * ((1 - β) / (1 - β * (1 - s))) * (δ - s) = 0 ↔ δ = s := by
  have : β * ((1 - β) / (1 - β * (1 - s))) ≠ 0 := by
    have : 0 < 1 - β := by linarith
    positivity
  rw [mul_eq_zero, or_iff_right this, sub_eq_zero]

/-- LS, (30.2.22)-(30.2.23), p. 1281: with `δ = s` and `β̃ = β(1 − s)`, (30.2.21) becomes
`w_f = (1 − β̃)z + β̃w_w` and (30.2.20) becomes `y − w_w = −(1 − β̃)γ + β̃(y − w_f)`. -/
theorem eq_30_2_22_23 {β s z γ y wf ww U : ℝ} (hd : 1 - β * (1 - s) ≠ 0) :
    (wf / (1 - β * (1 - s)) = z + β * (1 - s) * (ww / (1 - β * (1 - s))) +
        β * ((1 - β) / (1 - β * (1 - s))) * (s - s) * U ↔
      wf = (1 - β * (1 - s)) * z + β * (1 - s) * ww) ∧
    ((y - ww) / (1 - β * (1 - s)) = -γ + β * (1 - s) * ((y - wf) / (1 - β * (1 - s))) ↔
      y - ww = -(1 - β * (1 - s)) * γ + β * (1 - s) * (y - wf)) := by
  refine ⟨?_, ?_⟩ <;> constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination h

/-- LS, (30.2.24), p. 1282: for `0 ≤ β̃ < 1`, the two indifference conditions (30.2.22)-(30.2.23)
have the unique solution `w_f = (1 − β̃)[z + β̃(y + γ)]/(1 − β̃²) = [z + β̃(y + γ)]/(1 + β̃)`,
`w_w = (y + γ + β̃z)/(1 + β̃)`. -/
theorem eq_30_2_24 {bt z γ y wf ww : ℝ} (hb0 : 0 ≤ bt) (hb1 : bt < 1) :
    ((wf = (1 - bt) * z + bt * ww ∧ y - ww = -(1 - bt) * γ + bt * (y - wf)) ↔
      (wf = (z + bt * (y + γ)) / (1 + bt) ∧ ww = (y + γ + bt * z) / (1 + bt))) ∧
    (1 - bt) * (z + bt * (y + γ)) / (1 - bt ^ 2) = (z + bt * (y + γ)) / (1 + bt) := by
  have h1 : (0 : ℝ) < 1 + bt := by linarith
  have h2 : (1 : ℝ) - bt ^ 2 ≠ 0 := by nlinarith
  have h3 : (1 : ℝ) - bt ≠ 0 := by linarith
  refine ⟨⟨fun ⟨e1, e2⟩ ↦ ?_, fun ⟨e1, e2⟩ ↦ ?_⟩, ?_⟩
  · have hww : ww * (1 + bt) = y + γ + bt * z := by
      have : (1 - bt) * (ww * (1 + bt)) = (1 - bt) * (y + γ + bt * z) := by
        rw [e1] at e2; linear_combination (-1 : ℝ) * e2
      exact mul_left_cancel₀ h3 this
    refine ⟨?_, by field_simp; linarith⟩
    rw [e1, eq_div_iff h1.ne']
    linear_combination bt * hww
  · refine ⟨?_, ?_⟩
    · rw [e1, e2]; field_simp; ring
    · rw [e1, e2]; field_simp; ring
  · have : (1 : ℝ) - bt ^ 2 = (1 - bt) * (1 + bt) := by ring
    rw [this]; field_simp

/-- LS, footnote 8, p. 1282: the firm's first offer is below productivity, `w_f < y`, iff
`z + β̃γ < y`. -/
theorem rc_hm_fn8 {bt z γ y : ℝ} (hb0 : 0 ≤ bt) :
    (z + bt * (y + γ)) / (1 + bt) < y ↔ z + bt * γ < y := by
  have h1 : (0 : ℝ) < 1 + bt := by linarith
  rw [div_lt_iff₀ h1]
  constructor <;> intro h <;> linarith

/-- LS, (30.2.25), p. 1282: substituting `w = w_f` into the no-profit condition
`w = y − (r + s)c/q(θ)` is equivalent to `y − z − β̃γ = (1 + β̃)(r + s)c/q(θ)`. -/
theorem eq_30_2_25 {bt z γ y r s c q : ℝ} (hb0 : 0 ≤ bt) (hq : 0 < q) :
    (z + bt * (y + γ)) / (1 + bt) = y - (r + s) / q * c ↔
      y - (z + bt * γ) = (1 + bt) * (r + s) * c * (1 / q) := by
  have h1 : (0 : ℝ) < 1 + bt := by linarith
  rw [div_eq_iff h1.ne']
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · field_simp at h ⊢; linarith

/-- LS, (30.2.25), p. 1282, Cobb–Douglas: the Hall–Milgrom equilibrium tightness `θ > 0` exists
iff footnote 8's condition `z + β̃γ < y` holds, and it is then unique. -/
theorem rc_hm_existsUnique {A α bt z γ y r s c : ℝ} (hA : 0 < A) (hα : 0 < α) (hb0 : 0 ≤ bt)
    (hrs : 0 < r + s) (hc : 0 < c) :
    (∃! θ, 0 < θ ∧ (z + bt * (y + γ)) / (1 + bt) = y - (r + s) / cdq A α θ * c) ↔
      z + bt * γ < y := by
  have h1 : (0 : ℝ) < 1 + bt := by linarith
  have hK : 0 < (1 + bt) * (r + s) * c := by positivity
  constructor
  · rintro ⟨θ, ⟨hθ, h⟩, -⟩
    have hq0 := (fs_cdq_strict (α := α) hA hθ).2.2
    rw [eq_30_2_25 hb0 hq0] at h
    have : 0 < (1 + bt) * (r + s) * c * (1 / cdq A α θ) := by positivity
    linarith
  · intro hy
    have hp : 0 < y - (z + bt * γ) := by linarith
    obtain ⟨θ, ⟨hθ, hq⟩, hu⟩ := fs_cdq_existsUnique hA hα (div_pos hK hp)
    refine ⟨θ, ⟨hθ, ?_⟩, fun θ' ⟨hθ', h'⟩ ↦ hu θ' ⟨hθ', ?_⟩⟩
    · rw [eq_30_2_25 hb0 (by rw [hq]; positivity), hq]; field_simp
    · have hq0 := (fs_cdq_strict (α := α) hA hθ').2.2
      rw [eq_30_2_25 hb0 hq0] at h'
      rw [eq_div_iff hp.ne', h']; field_simp

/-- LS, (30.2.26), p. 1282: near any Hall–Milgrom equilibrium `θ₀ > 0`, the tightness is a
differentiable function of `y` with `η_{θ,y} = (1/α)·y/(y − z − β̃γ)`: the fundamental surplus
deducts the leisure value `z` and the firm's discounted cost of delay `β̃γ`. -/
theorem eq_30_2_26 {q : ℝ → ℝ} {q' r s α c bt z γ y₀ θ₀ : ℝ} (hq : HasStrictDerivAt q q' θ₀)
    (hθ : 0 < θ₀) (hq0 : 0 < q θ₀) (hel : -q' * θ₀ / q θ₀ = α) (hα : 0 < α) (hrs : 0 < r + s)
    (hc : 0 < c) (hb0 : 0 ≤ bt)
    (h25 : (z + bt * (y₀ + γ)) / (1 + bt) = y₀ - (r + s) / q θ₀ * c) :
    ∃ θf : ℝ → ℝ, θf y₀ = θ₀ ∧
      (∀ᶠ y in 𝓝 y₀, (z + bt * (y + γ)) / (1 + bt) = y - (r + s) / q (θf y) * c) ∧
      ∃ d, HasDerivAt θf d y₀ ∧ d * y₀ / θ₀ = 1 / α * (y₀ / (y₀ - (z + bt * γ))) := by
  obtain ⟨hH, hΥ⟩ := rc_inv_q hq hθ hq0 hel hα
  have h1 : (0 : ℝ) < 1 + bt := by linarith
  have hK : 0 < (1 + bt) * (r + s) * c := by positivity
  have heq := (eq_30_2_25 hb0 hq0).1 h25
  have hyx : y₀ - (z + bt * γ) ≠ 0 := by rw [heq]; positivity
  obtain ⟨θf, h0, hev, hd, hel'⟩ := eq_30_2_1 hH hK.ne' (by positivity) hθ.ne' heq hyx
  refine ⟨θf, h0, ?_, _, hd, by rw [hel', hΥ]⟩
  have hc' : ContinuousAt θf y₀ := hd.continuousAt
  have hev2 : ∀ᶠ y in 𝓝 y₀, 0 < q (θf y) := by
    have hqc : ContinuousAt q θ₀ := hq.hasDerivAt.continuousAt
    have : ContinuousAt (fun y ↦ q (θf y)) y₀ := by
      apply ContinuousAt.comp (g := q) _ hc'
      rwa [h0]
    exact this.eventually (lt_mem_nhds (by change 0 < q (θf y₀); rw [h0]; exact hq0))
  filter_upwards [hev, hev2] with y hy hqy
  exact (eq_30_2_25 hb0 hqy).2 hy

end LS.MatchingMechanics
