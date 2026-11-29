/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Mean-preserving spreads (LS §6.2.2, pp. 159–161)

Distributions on `[0, B]` are compared through their c.d.f.s `F(θ, r₁)`, `F(θ, r₂)`, here two
functions `F₁ F₂ : ℝ → ℝ`.

* (i) identical means (`IdenticalMeans`), (ii) the single-crossing property as printed
  (`SingleCrossing`), (iii) `∫₀ʸ [F₂ − F₁] ≥ 0` (`IntegralCondition`); a mean-preserving spread
  is (i) and (iii) (`IsMPSCdf`).
* (i) and (ii) imply (iii) (`mps_iii_of_i_ii`).
* Footnote 2: (i) and (iii) define a transitive order (`mps_trans`), but (i) and (ii) do not:
  three step c.d.f.s with `F₂` a single-crossing spread of `F₁` and `F₃` of `F₂`, while `F₃` and
  `F₁` cross twice, so (ii) fails even in the weakest form (`footnote_2`).
* (iv)–(v), the differential versions of Diamond and Stiglitz: if `r ↦ ∫₀ʸ F(θ, r) dθ` has
  derivative `∫₀ʸ F_r(θ, r) dθ`, then (iv) and (v) make every increment `r₁ ≤ r₂` a
  mean-preserving spread (`mps_of_iv_v`); the mixture family `(1 − r)F₁ + rF₂` is an instance
  (`mps_mixture_iv_v`).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set

/-- (i) (LS, p. 159): identical means, `∫₀ᴮ [F(θ, r₁) − F(θ, r₂)] dθ = 0`. -/
def IdenticalMeans (F₁ F₂ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∫ θ in (0)..B, (F₁ θ - F₂ θ) = 0

/-- (ii) (LS, p. 159), as printed: there is `0 < θ̂ < B` with `F(θ, r₂) − F(θ, r₁) ≤ 0` for
`θ ≥ θ̂` and `≥ 0` for `θ ≤ θ̂` (on `[0, B]`). -/
def SingleCrossing (F₁ F₂ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ θh, 0 < θh ∧ θh < B ∧ (∀ θ ∈ Icc 0 B, θh ≤ θ → F₂ θ - F₁ θ ≤ 0) ∧
    ∀ θ ∈ Icc 0 B, θ ≤ θh → 0 ≤ F₂ θ - F₁ θ

/-- The weakest form of (ii): a sign change at `θ̂` with nothing required at `θ̂` itself. -/
def WeakSingleCrossing (F₁ F₂ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ θh, (∀ θ ∈ Icc 0 B, θh < θ → F₂ θ - F₁ θ ≤ 0) ∧ ∀ θ ∈ Icc 0 B, θ < θh → 0 ≤ F₂ θ - F₁ θ

/-- (iii) (LS, p. 160): `∫₀ʸ [F(θ, r₂) − F(θ, r₁)] dθ ≥ 0` for `0 ≤ y ≤ B`. -/
def IntegralCondition (F₁ F₂ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ y ∈ Icc 0 B, 0 ≤ ∫ θ in (0)..y, (F₂ θ - F₁ θ)

/-- LS, p. 160: `F₂` is obtained from `F₁` by a mean-preserving spread, (i) and (iii). -/
def IsMPSCdf (F₁ F₂ : ℝ → ℝ) (B : ℝ) : Prop :=
  IdenticalMeans F₁ F₂ B ∧ IntegralCondition F₁ F₂ B

/-- LS, p. 160: properties (i) and (ii) imply property (iii). -/
theorem mps_iii_of_i_ii {F₁ F₂ : ℝ → ℝ} {B : ℝ} (h₁ : IntervalIntegrable F₁ volume 0 B)
    (h₂ : IntervalIntegrable F₂ volume 0 B) (hi : IdenticalMeans F₁ F₂ B)
    (hii : SingleCrossing F₁ F₂ B) : IntegralCondition F₁ F₂ B := by
  obtain ⟨θh, hθ0, hθB, hge, hle⟩ := hii
  intro y hy
  have hD : IntervalIntegrable (fun θ => F₂ θ - F₁ θ) volume 0 B := h₂.sub h₁
  have hsub : ∀ a b, a ∈ uIcc 0 B → b ∈ uIcc 0 B →
      IntervalIntegrable (fun θ => F₂ θ - F₁ θ) volume a b := fun a b ha hb =>
    hD.mono_set (uIcc_subset_uIcc ha hb)
  have hB0 : 0 ≤ B := hθ0.le.trans hθB.le
  have hy' : y ∈ uIcc 0 B := by rw [uIcc_of_le hB0]; exact hy
  have h0 : (0 : ℝ) ∈ uIcc 0 B := by rw [uIcc_of_le hB0]; exact ⟨le_rfl, hB0⟩
  have hBm : B ∈ uIcc 0 B := by rw [uIcc_of_le hB0]; exact ⟨hB0, le_rfl⟩
  rcases le_total y θh with hyθ | hyθ
  · exact intervalIntegral.integral_nonneg hy.1 fun θ hθ =>
      hle θ ⟨hθ.1, hθ.2.trans hy.2⟩ (hθ.2.trans hyθ)
  · have htot : ∫ θ in (0)..B, (F₂ θ - F₁ θ) = 0 := by
      have : ∫ θ in (0)..B, (F₂ θ - F₁ θ) = -∫ θ in (0)..B, (F₁ θ - F₂ θ) := by
        rw [← intervalIntegral.integral_neg]
        congr 1
        funext θ
        ring
      rw [this, hi, neg_zero]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hsub 0 y h0 hy')
      (hsub y B hy' hBm)
    have htail : ∫ θ in y..B, (F₂ θ - F₁ θ) ≤ 0 := by
      have := intervalIntegral.integral_nonneg (μ := volume) (f := fun θ => -(F₂ θ - F₁ θ))
        hy.2 fun θ hθ =>
        neg_nonneg.2 (hge θ ⟨hy.1.trans hθ.1, hθ.2⟩ (hyθ.trans hθ.1))
      rw [intervalIntegral.integral_neg] at this
      linarith
    linarith

/-- LS, p. 160, footnote 2: a mean-preserving spread in the sense of (i) and (iii) is a
transitive relation. -/
theorem mps_trans {F₁ F₂ F₃ : ℝ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (h₁ : IntervalIntegrable F₁ volume 0 B) (h₂ : IntervalIntegrable F₂ volume 0 B)
    (h₃ : IntervalIntegrable F₃ volume 0 B) (h12 : IsMPSCdf F₁ F₂ B) (h23 : IsMPSCdf F₂ F₃ B) :
    IsMPSCdf F₁ F₃ B := by
  have hsub : ∀ {G : ℝ → ℝ}, IntervalIntegrable G volume 0 B → ∀ y ∈ Icc 0 B,
      IntervalIntegrable G volume 0 y := fun hG y hy =>
    hG.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hB0]; exact ⟨le_rfl, hB0⟩)
      (by rw [uIcc_of_le hB0]; exact hy))
  constructor
  · have e : ∫ θ in (0)..B, (F₁ θ - F₃ θ) =
        (∫ θ in (0)..B, (F₁ θ - F₂ θ)) + ∫ θ in (0)..B, (F₂ θ - F₃ θ) := by
      rw [← intervalIntegral.integral_add (h₁.sub h₂) (h₂.sub h₃)]
      congr 1
      funext θ
      ring
    rw [IdenticalMeans, e, h12.1, h23.1, add_zero]
  · intro y hy
    have e : ∫ θ in (0)..y, (F₃ θ - F₁ θ) =
        (∫ θ in (0)..y, (F₂ θ - F₁ θ)) + ∫ θ in (0)..y, (F₃ θ - F₂ θ) := by
      rw [← intervalIntegral.integral_add ((hsub h₂ y hy).sub (hsub h₁ y hy))
        ((hsub h₃ y hy).sub (hsub h₂ y hy))]
      congr 1
      funext θ
      ring
    rw [e]
    exact add_nonneg (h12.2 y hy) (h23.2 y hy)

/-- The unit step `θ ↦ 1{a ≤ θ}`, the c.d.f. of a point mass at `a`. -/
noncomputable def mpsStep (a θ : ℝ) : ℝ := if a ≤ θ then 1 else 0

theorem mpsStep_mono (a : ℝ) : Monotone (mpsStep a) := fun x y hxy => by
  unfold mpsStep
  by_cases h1 : a ≤ x
  · simp [h1, h1.trans hxy]
  · by_cases h2 : a ≤ y
    · simp [h1, h2]
    · simp [h1, h2]

theorem mpsStep_integrable (a b c : ℝ) : IntervalIntegrable (mpsStep a) volume b c :=
  (mpsStep_mono a).intervalIntegrable

theorem mpsStep_integral {a B : ℝ} (ha : 0 ≤ a) (haB : a ≤ B) :
    ∫ θ in (0)..B, mpsStep a θ = B - a := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (mpsStep_integrable a 0 a)
    (mpsStep_integrable a a B)
  have h1 : ∫ θ in (0)..a, mpsStep a θ = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    rw [setIntegral_congr_ae measurableSet_Ioc (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · have : ∀ᵐ θ : ℝ ∂volume, θ ≠ a := by
        simpa using (Set.countable_singleton a).measure_zero volume |>
          measure_eq_zero_iff_ae_notMem.1
      filter_upwards [this] with θ hθa hθ
      simp [mpsStep, not_le.2 (lt_of_le_of_ne hθ.2 hθa)]
  have h2 : ∫ θ in a..B, mpsStep a θ = B - a := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
    · simp
    · intro θ hθ
      rw [uIcc_of_le haB] at hθ
      simp [mpsStep, hθ.1]
  linarith

/-- The three step c.d.f.s of footnote 2 on `[0, 7]`: `F₁` puts `1/4` on each of `2, 3, 5, 6`,
`F₂` on each of `2, 3, 4, 7`, and `F₃` puts `1/4` on `1`, `1/2` on `4` and `1/4` on `7`. All have
mean `4`. -/
noncomputable def fn2F₁ (θ : ℝ) : ℝ :=
  (mpsStep 2 θ + mpsStep 3 θ + mpsStep 5 θ + mpsStep 6 θ) / 4

noncomputable def fn2F₂ (θ : ℝ) : ℝ :=
  (mpsStep 2 θ + mpsStep 3 θ + mpsStep 4 θ + mpsStep 7 θ) / 4

noncomputable def fn2F₃ (θ : ℝ) : ℝ := (mpsStep 1 θ + 2 * mpsStep 4 θ + mpsStep 7 θ) / 4

theorem fn2_isCdf : (Monotone fn2F₁ ∧ fn2F₁ 0 = 0 ∧ fn2F₁ 7 = 1) ∧
    (Monotone fn2F₂ ∧ fn2F₂ 0 = 0 ∧ fn2F₂ 7 = 1) ∧
      (Monotone fn2F₃ ∧ fn2F₃ 0 = 0 ∧ fn2F₃ 7 = 1) := by
  have m := mpsStep_mono
  refine ⟨⟨fun x y h => ?_, ?_, ?_⟩, ⟨fun x y h => ?_, ?_, ?_⟩, ⟨fun x y h => ?_, ?_, ?_⟩⟩
  · unfold fn2F₁
    linarith [m 2 h, m 3 h, m 5 h, m 6 h]
  · norm_num [fn2F₁, mpsStep]
  · norm_num [fn2F₁, mpsStep]
  · unfold fn2F₂
    linarith [m 2 h, m 3 h, m 4 h, m 7 h]
  · norm_num [fn2F₂, mpsStep]
  · norm_num [fn2F₂, mpsStep]
  · unfold fn2F₃
    linarith [m 1 h, m 4 h, m 7 h]
  · norm_num [fn2F₃, mpsStep]
  · norm_num [fn2F₃, mpsStep]

/-- **Footnote 2** (LS, p. 160): properties (i) and (ii) are not transitive. `F₂` is obtained
from `F₁`, and `F₃` from `F₂`, by spreads satisfying (i) and (ii) as printed, but `F₃` and `F₁`
fail (ii) even in its weakest form: `F₃ − F₁` is `−1/4` at `3` and `+1/4` at `4`. -/
theorem footnote_2 :
    (IdenticalMeans fn2F₁ fn2F₂ 7 ∧ SingleCrossing fn2F₁ fn2F₂ 7) ∧
      (IdenticalMeans fn2F₂ fn2F₃ 7 ∧ SingleCrossing fn2F₂ fn2F₃ 7) ∧
        IdenticalMeans fn2F₁ fn2F₃ 7 ∧ ¬ WeakSingleCrossing fn2F₁ fn2F₃ 7 := by
  have I := mpsStep_integrable
  have E : ∀ a : ℝ, 0 ≤ a → a ≤ 7 → ∫ θ in (0)..7, mpsStep a θ = 7 - a := fun a h1 h2 =>
    mpsStep_integral h1 h2
  have hF₁ : ∫ θ in (0)..7, fn2F₁ θ = 3 := by
    unfold fn2F₁
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (((I 2 0 7).add (I 3 0 7)).add (I 5 0 7)) (I 6 0 7), intervalIntegral.integral_add
      ((I 2 0 7).add (I 3 0 7)) (I 5 0 7), intervalIntegral.integral_add (I 2 0 7) (I 3 0 7),
      E 2 (by norm_num) (by norm_num), E 3 (by norm_num) (by norm_num),
      E 5 (by norm_num) (by norm_num), E 6 (by norm_num) (by norm_num)]
    norm_num
  have hF₂ : ∫ θ in (0)..7, fn2F₂ θ = 3 := by
    unfold fn2F₂
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (((I 2 0 7).add (I 3 0 7)).add (I 4 0 7)) (I 7 0 7), intervalIntegral.integral_add
      ((I 2 0 7).add (I 3 0 7)) (I 4 0 7), intervalIntegral.integral_add (I 2 0 7) (I 3 0 7),
      E 2 (by norm_num) (by norm_num), E 3 (by norm_num) (by norm_num),
      E 4 (by norm_num) (by norm_num), E 7 (by norm_num) (by norm_num)]
    norm_num
  have hF₃ : ∫ θ in (0)..7, fn2F₃ θ = 3 := by
    unfold fn2F₃
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((I 1 0 7).add ((I 4 0 7).const_mul 2)) (I 7 0 7), intervalIntegral.integral_add
      (I 1 0 7) ((I 4 0 7).const_mul 2), intervalIntegral.integral_const_mul,
      E 1 (by norm_num) (by norm_num), E 4 (by norm_num) (by norm_num),
      E 7 (by norm_num) (by norm_num)]
    norm_num
  have i1 : IntervalIntegrable fn2F₁ volume 0 7 :=
    (((((I 2 0 7).add (I 3 0 7)).add (I 5 0 7)).add (I 6 0 7)).div_const 4)
  have i2 : IntervalIntegrable fn2F₂ volume 0 7 :=
    (((((I 2 0 7).add (I 3 0 7)).add (I 4 0 7)).add (I 7 0 7)).div_const 4)
  have i3 : IntervalIntegrable fn2F₃ volume 0 7 :=
    ((((I 1 0 7).add ((I 4 0 7).const_mul 2)).add (I 7 0 7)).div_const 4)
  have IM : ∀ {F G : ℝ → ℝ}, IntervalIntegrable F volume 0 7 → IntervalIntegrable G volume 0 7 →
      ∫ θ in (0)..7, F θ = 3 → ∫ θ in (0)..7, G θ = 3 → IdenticalMeans F G 7 :=
    fun hF hG eF eG => by
      rw [IdenticalMeans, intervalIntegral.integral_sub hF hG, eF, eG, sub_self]
  refine ⟨⟨IM i1 i2 hF₁ hF₂, 11 / 2, by norm_num, by norm_num, fun θ _ hθ => ?_,
    fun θ _ hθ => ?_⟩, ⟨IM i2 i3 hF₂ hF₃, 5 / 2, by norm_num, by norm_num, fun θ _ hθ => ?_,
    fun θ _ hθ => ?_⟩, IM i1 i3 hF₁ hF₃, ?_⟩
  · simp only [fn2F₁, fn2F₂, mpsStep]
    split_ifs <;> linarith
  · simp only [fn2F₁, fn2F₂, mpsStep]
    split_ifs <;> linarith
  · simp only [fn2F₂, fn2F₃, mpsStep]
    split_ifs <;> linarith
  · simp only [fn2F₂, fn2F₃, mpsStep]
    split_ifs <;> linarith
  · rintro ⟨θh, hgt, hlt⟩
    have h3 : fn2F₃ 3 - fn2F₁ 3 = -1 / 4 := by norm_num [fn2F₁, fn2F₃, mpsStep]
    have h4 : fn2F₃ 4 - fn2F₁ 4 = 1 / 4 := by norm_num [fn2F₁, fn2F₃, mpsStep]
    rcases lt_or_ge 3 θh with h | h
    · have := hlt 3 ⟨by norm_num, by norm_num⟩ h
      linarith
    · have := hgt 4 ⟨by norm_num, by norm_num⟩ (by linarith)
      linarith

/-- (iv) (LS, p. 161): `∫₀ᴮ F_r(θ, r) dθ = 0`. -/
def DiamondStiglitzIV (Fr : ℝ → ℝ → ℝ) (B r : ℝ) : Prop := ∫ θ in (0)..B, Fr θ r = 0

/-- (v) (LS, p. 161): `∫₀ʸ F_r(θ, r) dθ ≥ 0` for `0 ≤ y ≤ B`. -/
def DiamondStiglitzV (Fr : ℝ → ℝ → ℝ) (B r : ℝ) : Prop :=
  ∀ y ∈ Icc 0 B, 0 ≤ ∫ θ in (0)..y, Fr θ r

/-- (iv)–(v) (LS, p. 161): if `r ↦ ∫₀ʸ F(θ, r) dθ` has derivative `∫₀ʸ F_r(θ, r) dθ` for each
`y ∈ [0, B]`, and every `r` satisfies (iv) and (v), then each increment `r₁ ≤ r₂` is a
mean-preserving spread, (i) and (iii). -/
theorem mps_of_iv_v {F Fr : ℝ → ℝ → ℝ} {B : ℝ}
    (hint : ∀ r, ∀ y ∈ Icc 0 B, IntervalIntegrable (fun θ => F θ r) volume 0 y)
    (hderiv : ∀ y ∈ Icc 0 B, ∀ r,
      HasDerivAt (fun s => ∫ θ in (0)..y, F θ s) (∫ θ in (0)..y, Fr θ r) r)
    (hiv : ∀ r, DiamondStiglitzIV Fr B r) (hv : ∀ r, DiamondStiglitzV Fr B r) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (hB0 : 0 ≤ B) : IsMPSCdf (fun θ => F θ r₁) (fun θ => F θ r₂) B := by
  have hBm : B ∈ Icc 0 B := ⟨hB0, le_rfl⟩
  constructor
  · have hconst : ∀ s t, ∫ θ in (0)..B, F θ s = ∫ θ in (0)..B, F θ t := fun s t =>
      is_const_of_deriv_eq_zero (fun r => (hderiv B hBm r).differentiableAt)
        (fun r => by rw [(hderiv B hBm r).deriv]; exact hiv r) s t
    rw [IdenticalMeans, intervalIntegral.integral_sub (hint r₁ B hBm) (hint r₂ B hBm),
      hconst r₁ r₂, sub_self]
  · intro y hy
    have hmono : Monotone fun s => ∫ θ in (0)..y, F θ s :=
      monotone_of_deriv_nonneg (fun r => (hderiv y hy r).differentiableAt)
        fun r => by rw [(hderiv y hy r).deriv]; exact hv r y hy
    rw [intervalIntegral.integral_sub (hint r₂ y hy) (hint r₁ y hy)]
    exact sub_nonneg.2 (hmono hr)

/-- Non-vacuity of `mps_of_iv_v` (LS, p. 161): the mixture `F(θ, r) = (1 − r)F₁(θ) + rF₂(θ)`
has `F_r = F₂ − F₁`, and satisfies the derivative hypothesis, and (iv)–(v) when `F₂` is a
mean-preserving spread of `F₁`. -/
theorem mps_mixture_iv_v {F₁ F₂ : ℝ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (h₁ : ∀ y ∈ Icc 0 B, IntervalIntegrable F₁ volume 0 y)
    (h₂ : ∀ y ∈ Icc 0 B, IntervalIntegrable F₂ volume 0 y) (h : IsMPSCdf F₁ F₂ B) :
    (∀ y ∈ Icc 0 B, ∀ r, HasDerivAt (fun s => ∫ θ in (0)..y, ((1 - s) * F₁ θ + s * F₂ θ))
      (∫ θ in (0)..y, (F₂ θ - F₁ θ)) r) ∧
      (∀ r : ℝ, DiamondStiglitzIV (fun θ _ => F₂ θ - F₁ θ) B r) ∧
        ∀ r : ℝ, DiamondStiglitzV (fun θ _ => F₂ θ - F₁ θ) B r := by
  refine ⟨fun y hy r => ?_, fun r => ?_, fun r => h.2⟩
  · have e : (fun s => ∫ θ in (0)..y, ((1 - s) * F₁ θ + s * F₂ θ)) =
        fun s => (∫ θ in (0)..y, F₁ θ) + s * ∫ θ in (0)..y, (F₂ θ - F₁ θ) := by
      funext s
      have e2 : (fun θ => (1 - s) * F₁ θ + s * F₂ θ) = fun θ => F₁ θ + s * (F₂ θ - F₁ θ) := by
        funext θ
        ring
      rw [e2, intervalIntegral.integral_add (h₁ y hy) (((h₂ y hy).sub (h₁ y hy)).const_mul s),
        intervalIntegral.integral_const_mul]
    rw [e]
    simpa using ((hasDerivAt_id r).mul_const (∫ θ in (0)..y, (F₂ θ - F₁ θ))).const_add
      (∫ θ in (0)..y, F₁ θ)
  · have hBm : B ∈ Icc 0 B := ⟨hB0, le_rfl⟩
    have := h.1
    rw [IdenticalMeans, intervalIntegral.integral_sub (h₁ B hBm) (h₂ B hBm)] at this
    rw [DiamondStiglitzIV, intervalIntegral.integral_sub (h₂ B hBm) (h₁ B hBm)]
    linarith

end LS.SearchUnemployment
