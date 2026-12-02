/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISJobDestruction.Values
import PISLaborMarket.Matching
import Mathlib.Topology.Order.IntermediateValue

/-!
# §2.2: the steady-state equilibrium `(R, θ)`

Pissarides, §2.2, pp. 43–46. The reduced-form block is the job creation condition (2.14),
`(1 − β)(1 − R)/(r + λ) = c/q(θ)` (`equilibrium_JC`), and the job destruction condition (2.15),
`R − z/p − βcθ/(1 − β) + (λ/(r + λ))∫_R^1 (s − R)dG(s) = 0` (`equilibrium_JD`).

* `equilibrium_JC_slope`, `equilibrium_JD_slope`: in `(θ, R)` space the job creation curve slopes
  down and the job destruction curve slopes up (Figure 2.1).
* `equilibrium_unique`, `equilibrium_exists`, `equilibrium_existsUnique`: "Figure 2.1 shows that
  the equilibrium `θ` and `R` are unique" (p. 46); existence under explicit boundary conditions:
  `q` positive and continuous with `q(θ) → ∞` as `θ → 0⁺`, `r > 0`, `0 < β < 1`, `z < p`.
  `equilibrium_R_lt_one`, `equilibrium_R_pos`: every equilibrium has `R < 1`, and `R > 0` when
  `z/p ≥ (λ/(r + λ))x̄`. `equilibrium_cd`: Cobb–Douglas matching satisfies all hypotheses.
* `equilibrium_labourHoarding`: `pR = rU − pλΦ(R)/(r + λ) ≤ rU`, strictly when jobs above `R`
  have positive probability (p. 44); `equilibrium_optionValue`: the option value rises with `λ` and
  falls with `r` (p. 45).
* At given `θ`, `R` rises with `z`, `β` and `r` and falls with `λ` and `p`
  (`equilibrium_R_z`, `equilibrium_R_beta`, `equilibrium_R_r`, `equilibrium_R_lam`,
  `equilibrium_R_p`); at given `R`, `θ` falls with `β`, `r + λ` and mismatch, and does not depend
  on `p` (`equilibrium_JC_beta`, `equilibrium_JC_discount`, `equilibrium_JC_mismatch`,
  `equilibrium_JC_p`) (pp. 43–45).
* `eq_2_17`, `eq_2_18`, `eq_2_19`, `equilibrium_eq_2_19_p_free`: with `z = ρE[w | x ≥ R]` the job
  destruction condition becomes (2.19), which does not involve `p` (pp. 45–46);
  `equilibrium_eq_2_18_rho`: `z` rises with the replacement rate.
* `equilibrium_eq_2_19_slope`: the (2.19) curve slopes up when `ρβ/(1 − ρ(1 − β))` times the
  growth of `E(x | x > R)` is below `(r/(r + λ))` times the growth of `R`;
  `equilibrium_eq_2_19_slope_false`: in general it does not (a counterexample).

Departures: existence is not in the book (it reads uniqueness off Figure 2.1); its boundary
conditions are made explicit. The book's claim that "the positive slope of the job destruction
curve ... is not affected by these substitutions" (p. 46) is false in general; see `docs`.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (2.14), p. 43: the job creation condition `(1 − β)(1 − R)/(r + λ) = c/q(θ)`. -/
def equilibrium_JC (q : ℝ → ℝ) (r lam β c R θ : ℝ) : Prop :=
  (1 - β) * (1 - R) / (r + lam) = c / q θ

/-- Pissarides, (2.15), p. 44: the job destruction condition
`R − z/p − βcθ/(1 − β) + (λ/(r + λ))∫_R^1 (s − R)dG(s) = 0`. -/
def equilibrium_JD (μ : Measure ℝ) (r lam β p c z R θ : ℝ) : Prop :=
  R - z / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R = 0

/-- Pissarides, (2.15), p. 44: the job destruction condition in the form
`R + (λ/(r + λ))Φ(R) = z/p + βcθ/(1 − β)`. -/
theorem equilibrium_JD_iff {μ : Measure ℝ} {r lam β p c z R θ : ℝ} :
    equilibrium_JD μ r lam β p c z R θ ↔
      R + lam / (r + lam) * jd_Phi μ R = z / p + β * c / (1 - β) * θ := by
  unfold equilibrium_JD
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 43 (Figure 2.1, "drawn ... as a downward-sloping curve"): along the job
creation curve, `R₁ < R₂` iff `θ₂ < θ₁` (for `q` positive and strictly decreasing, `β < 1`,
`r + λ > 0`, `c > 0`). -/
theorem equilibrium_JC_slope {q : ℝ → ℝ} {r lam β c R₁ R₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_JC q r lam β c R₁ θ₁)
    (h₂ : equilibrium_JC q r lam β c R₂ θ₂) : R₁ < R₂ ↔ θ₂ < θ₁ := by
  unfold equilibrium_JC at h₁ h₂
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have hn : 0 < (1 - β) / (r + lam) := div_pos (by linarith) hrl
  have e : ∀ R, (1 - β) * (1 - R) / (r + lam) = (1 - β) / (r + lam) * (1 - R) := fun R => by
    ring
  rw [e] at h₁ h₂
  constructor
  · intro h
    have : c / q θ₂ < c / q θ₁ := by
      rw [← h₁, ← h₂]; exact mul_lt_mul_of_pos_left (by linarith) hn
    have hqq : q θ₁ < q θ₂ := (div_lt_div_iff_of_pos_left hc hq₂ hq₁).mp this
    by_contra hc'
    rcases (not_lt.mp hc').lt_or_eq with h' | h'
    · exact absurd (hanti hθ₁ hθ₂ h') (not_lt.mpr hqq.le)
    · rw [h'] at hqq; exact lt_irrefl _ hqq
  · intro h
    have hqq : q θ₁ < q θ₂ := hanti hθ₂ hθ₁ h
    have : c / q θ₂ < c / q θ₁ := div_lt_div_of_pos_left hc hq₁ hqq
    rw [← h₁, ← h₂] at this
    have := lt_of_mul_lt_mul_left this hn.le
    linarith

/-- Pissarides, p. 44 (Figure 2.1, the job destruction curve "slopes up because at higher `θ`,
the worker's outside opportunities are better"): along the job destruction curve, `R₁ < R₂` iff
`θ₁ < θ₂` (for `r > 0`, `λ ≥ 0`, `0 < β < 1`, `c > 0`). -/
theorem equilibrium_JD_slope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (h₁ : equilibrium_JD μ r lam β p c z R₁ θ₁) (h₂ : equilibrium_JD μ r lam β p c z R₂ θ₂) :
    R₁ < R₂ ↔ θ₁ < θ₂ := by
  rw [equilibrium_JD_iff] at h₁ h₂
  have hrl : 0 < r + lam := by linarith
  have hD := distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))
  have hk : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have hD' : R₁ < R₂ ↔ R₁ + lam / (r + lam) * jd_Phi μ R₁ < R₂ + lam / (r + lam) * jd_Phi μ R₂ :=
    hD.lt_iff_lt.symm
  rw [hD', h₁, h₂]
  constructor
  · intro h; exact lt_of_mul_lt_mul_left (by linarith) hk.le
  · intro h; nlinarith

/-- Pissarides, p. 46: "Figure 2.1 shows that the equilibrium `θ` and `R` are unique": two
solutions `(R, θ)` of (2.14)–(2.15) with `θ > 0` coincide. -/
theorem equilibrium_unique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : equilibrium_JC q r lam β c R₁ θ₁) (hD₁ : equilibrium_JD μ r lam β p c z R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam β c R₂ θ₂) (hD₂ : equilibrium_JD μ r lam β p c z R₂ θ₂) :
    R₁ = R₂ ∧ θ₁ = θ₂ := by
  have hrl : 0 < r + lam := by linarith
  have hC := fun (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (Ra Rb : ℝ)
    (h1 : equilibrium_JC q r lam β c Ra a) (h2 : equilibrium_JC q r lam β c Rb b) =>
    equilibrium_JC_slope hrl hβ1 hc hq hanti ha hb h1 h2
  have hD := fun (a b Ra Rb : ℝ) (h1 : equilibrium_JD μ r lam β p c z Ra a)
    (h2 : equilibrium_JD μ r lam β p c z Rb b) =>
    equilibrium_JD_slope hint hr hlam hβ0 hβ1 hc h1 h2
  have hR : R₁ = R₂ := by
    rcases lt_trichotomy R₁ R₂ with h | h | h
    · have a1 := (hC θ₁ θ₂ hθ₁ hθ₂ R₁ R₂ hC₁ hC₂).mp h
      have a2 := (hD θ₁ θ₂ R₁ R₂ hD₁ hD₂).mp h
      linarith
    · exact h
    · have a1 := (hC θ₂ θ₁ hθ₂ hθ₁ R₂ R₁ hC₂ hC₁).mp h
      have a2 := (hD θ₂ θ₁ R₂ R₁ hD₂ hD₁).mp h
      linarith
  refine ⟨hR, ?_⟩
  rcases lt_trichotomy θ₁ θ₂ with h | h | h
  · have := (hD θ₁ θ₂ R₁ R₂ hD₁ hD₂).mpr h; rw [hR] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := (hD θ₂ θ₁ R₂ R₁ hD₂ hD₁).mpr h; rw [hR] at this; exact absurd this (lt_irrefl _)

/-- Pissarides, (2.14), p. 43: every solution of the job creation condition with `q(θ) > 0`,
`c > 0`, `β < 1` and `r + λ > 0` has `R < 1`. -/
theorem equilibrium_R_lt_one {q : ℝ → ℝ} {r lam β c R θ : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (hc : 0 < c) (hqθ : 0 < q θ) (h : equilibrium_JC q r lam β c R θ) : R < 1 := by
  unfold equilibrium_JC at h
  have : 0 < (1 - β) * (1 - R) / (r + lam) := by rw [h]; exact div_pos hc hqθ
  have h2 : 0 < (1 - β) * (1 - R) := by
    by_contra hc'
    have : (1 - β) * (1 - R) / (r + lam) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (not_lt.mp hc') hrl.le
    linarith
  by_contra hc'
  have : (1 - β) * (1 - R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- Pissarides, p. 44 (the reservation productivity is interior): with support in `[0, 1]`, if
`z/p ≥ (λ/(r + λ))x̄` then every solution of (2.15) with `θ > 0` has `R > 0`. -/
theorem equilibrium_R_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable (fun s => s) μ) {r lam β p c z R θ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hθ : 0 < θ)
    (hz : lam / (r + lam) * ∫ s, s ∂μ ≤ z / p) (h : equilibrium_JD μ r lam β p c z R θ) :
    0 < R := by
  rw [equilibrium_JD_iff] at h
  by_contra hR
  have hR' := not_lt.mp hR
  have hrl : 0 < r + lam := by linarith
  have hk0 : 0 ≤ lam / (r + lam) := div_nonneg hlam hrl.le
  have hk1 : lam / (r + lam) < 1 := (div_lt_one hrl).mpr (by linarith)
  rw [distribution_Phi_of_nonpos h0 hint hR'] at h
  have hk : 0 < β * c / (1 - β) * θ := mul_pos (div_pos (mul_pos hβ0 hc) (by linarith)) hθ
  nlinarith

/-- Pissarides, p. 46 (existence, which the book takes from Figure 2.1): with support in `[0, 1]`,
`r > 0`, `λ ≥ 0`, `0 < β < 1`, `c, p > 0`, `z < p`, and `q` positive and continuous on `θ > 0`
with `q(θ) → ∞` as `θ → 0⁺`, the system (2.14)–(2.15) has a solution with `θ > 0` and `R < 1`. -/
theorem equilibrium_exists {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hzp : z / p < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hcont : ContinuousOn q (Set.Ioi 0))
    (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ R θ : ℝ, 0 < θ ∧ R < 1 ∧ equilibrium_JC q r lam β c R θ ∧
      equilibrium_JD μ r lam β p c z R θ := by
  have hrl : 0 < r + lam := by linarith
  set a : ℝ := lam / (r + lam) with ha
  have ha0 : 0 ≤ a := div_nonneg hlam hrl.le
  have ha1 : a < 1 := (div_lt_one hrl).mpr (by linarith)
  set k : ℝ := β * c / (1 - β) with hk
  have hk0 : 0 < k := div_pos (mul_pos hβ0 hc) (by linarith)
  set n : ℝ := (r + lam) * c / (1 - β) with hn
  have hn0 : 0 < n := div_pos (mul_pos hrl hc) (by linarith)
  set Rjc : ℝ → ℝ := fun θ => 1 - n / q θ with hRjc
  set D : ℝ → ℝ := fun R => R + a * jd_Phi μ R with hD
  set F : ℝ → ℝ := fun θ => D (Rjc θ) - z / p - k * θ with hF
  have hDc : Continuous D := continuous_id.add (continuous_const.mul (jd_Phi_continuous hint))
  have hJC : ∀ θ > 0, equilibrium_JC q r lam β c (Rjc θ) θ := fun θ hθ => by
    have := hq θ hθ
    have h1' : (1 - β) ≠ 0 := by linarith
    unfold equilibrium_JC
    simp only [hRjc, hn]
    field_simp
    ring
  have hRlt : ∀ θ > 0, Rjc θ < 1 := fun θ hθ => by
    have := div_pos hn0 (hq θ hθ)
    simp only [hRjc]; linarith
  have hFle : ∀ θ > 0, F θ ≤ 1 + a * jd_Phi μ 0 - z / p - k * θ := fun θ hθ => by
    have := distribution_D_le hint ha0 ha1.le (hRlt θ hθ).le
    simp only [hF, hD]; linarith
  -- `F(θ) → 1 − z/p > 0` as `θ → 0⁺`
  have hRlim : Tendsto Rjc (𝓝[>] 0) (𝓝 1) := by
    have h := (hinada.inv_tendsto_atTop.const_mul n).const_sub 1
    simp only [mul_zero, sub_zero] at h
    refine h.congr' (Eventually.of_forall fun θ => ?_)
    simp only [hRjc, Pi.inv_apply, div_eq_mul_inv]
  have hFlim : Tendsto F (𝓝[>] 0) (𝓝 (1 - z / p)) := by
    have h1' : Tendsto (fun θ => D (Rjc θ)) (𝓝[>] 0) (𝓝 (D 1)) :=
      (hDc.tendsto 1).comp hRlim
    have hD1 : D 1 = 1 := by simp [hD, distribution_Phi_eq_zero h1 le_rfl]
    rw [hD1] at h1'
    have h2' : Tendsto (fun θ : ℝ => k * θ) (𝓝[>] 0) (𝓝 (k * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 := (h1'.sub_const (z / p)).sub h2'
    simp only [mul_zero, sub_zero] at h3
    exact h3
  obtain ⟨θl, hFl, hθl⟩ :=
    ((hFlim.eventually (lt_mem_nhds (show (0 : ℝ) < 1 - z / p by linarith))).and
      self_mem_nhdsWithin).exists
  have hθl : 0 < θl := hθl
  set θh : ℝ := max θl ((1 + a * jd_Phi μ 0 - z / p) / k) + 1 with hθh
  have hlh : θl < θh := by have := le_max_left θl ((1 + a * jd_Phi μ 0 - z / p) / k); linarith
  have hθh0 : 0 < θh := by linarith
  have hFh : F θh < 0 := by
    have h1' : (1 + a * jd_Phi μ 0 - z / p) / k < θh := by
      have := le_max_right θl ((1 + a * jd_Phi μ 0 - z / p) / k); linarith
    rw [div_lt_iff₀ hk0] at h1'
    have := hFle θh hθh0
    linarith
  have hsub : Set.Icc θl θh ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hθl hx.1
  have hFc : ContinuousOn F (Set.Icc θl θh) := by
    have hRc : ContinuousOn Rjc (Set.Icc θl θh) :=
      continuousOn_const.sub (continuousOn_const.div (hcont.mono hsub)
        fun x hx => (hq x (hsub hx)).ne')
    exact ((hDc.comp_continuousOn hRc).sub continuousOn_const).sub
      (continuous_const.mul continuous_id).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (F θh) (F θl) := ⟨hFh.le, hFl.le⟩
  obtain ⟨θ, hθI, hθ⟩ := intermediate_value_Icc' hlh.le hFc hmem
  have hθ0 : 0 < θ := hsub hθI
  refine ⟨Rjc θ, θ, hθ0, hRlt θ hθ0, hJC θ hθ0, ?_⟩
  rw [equilibrium_JD_iff]
  simp only [hF, hD] at hθ
  rw [← ha, ← hk]
  linarith

/-- Pissarides, pp. 42–46 ("The two equations will form a self-contained block that will give a
unique solution for `R` and `θ`"): under the hypotheses of `equilibrium_exists` and `q` strictly
decreasing, there is exactly one `(R, θ)` with `θ > 0` solving (2.14)–(2.15); it has `R < 1`. -/
theorem equilibrium_existsUnique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : μ (Set.Ioi 1) = 0) (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hzp : z / p < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! x : ℝ × ℝ, 0 < x.2 ∧ equilibrium_JC q r lam β c x.1 x.2 ∧
      equilibrium_JD μ r lam β p c z x.1 x.2 := by
  obtain ⟨R, θ, hθ, -, hC, hD⟩ :=
    equilibrium_exists h1 hint hr hlam hβ0 hβ1 hc hzp hq hcont hinada
  refine ⟨(R, θ), ⟨hθ, hC, hD⟩, ?_⟩
  rintro ⟨R', θ'⟩ ⟨hθ', hC', hD'⟩
  obtain ⟨e1, e2⟩ := equilibrium_unique hint hr hlam hβ0 hβ1 hc hq hanti hθ' hθ hC' hD' hC hD
  simp only at e1 e2
  rw [e1, e2]

/-- Pissarides, pp. 6–7 and 43–46: Cobb–Douglas matching `m = Au^αv^{1−α}` (so
`q(θ) = Aθ^{−α}`) satisfies the hypotheses of `equilibrium_existsUnique`, for every productivity
distribution supported in `[0, 1]` (for example the point mass at `1`). -/
theorem equilibrium_cd {A α : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0) (hint : Integrable (fun s => s) μ)
    {r lam β p c z : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hzp : z / p < 1) :
    ∃! x : ℝ × ℝ, 0 < x.2 ∧ equilibrium_JC (dm_q (dm_cdMatching A α hA hα0 hα1)) r lam β c x.1 x.2 ∧
      equilibrium_JD μ r lam β p c z x.1 x.2 :=
  equilibrium_existsUnique h1 hint hr hlam hβ0 hβ1 hc hzp (fun _ hθ => dm_q_pos _ hθ)
    (dm_q_strictAntiOn _) (dm_q_continuousOn _) (Pissarides.LaborMarket.matching_cd hA hα0 hα1).2

/-- Pissarides, p. 44 ("By equation (2.9), the reservation productivity is less than the
reservation wage of unemployed workers, `rU`"): with `rU = z + βpcθ/(1 − β)` and (2.15),
`pR = rU − pλΦ(R)/(r + λ)`, so `pR ≤ rU`, strictly iff `μ(R, 1] > 0` (labour hoarding: the
option value of an occupied job is positive). -/
theorem equilibrium_labourHoarding {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z R θ U : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (hrl : 0 < r + lam) (h9 : r * U = z + β / (1 - β) * p * c * θ)
    (h : equilibrium_JD μ r lam β p c z R θ) :
    p * R = r * U - p * (lam / (r + lam)) * jd_Phi μ R ∧ p * R ≤ r * U ∧
      (p * R < r * U ↔ 0 < μ.real (Set.Ioi R)) := by
  rw [equilibrium_JD_iff] at h
  have e : p * R = r * U - p * (lam / (r + lam)) * jd_Phi μ R := by
    rw [h9]
    have : p * (R + lam / (r + lam) * jd_Phi μ R) = p * (z / p + β * c / (1 - β) * θ) := by
      rw [h]
    field_simp at this ⊢
    linarith
  have hk : 0 < p * (lam / (r + lam)) := mul_pos hp (div_pos hlam hrl)
  have hP := jd_Phi_nonneg μ R
  refine ⟨e, by nlinarith, ⟨fun hlt => ?_, fun hpos => ?_⟩⟩
  · have : 0 < jd_Phi μ R := by
      by_contra hc
      have : jd_Phi μ R = 0 := le_antisymm (not_lt.mp hc) hP
      rw [this, mul_zero, sub_zero] at e
      linarith
    exact (jd_Phi_pos_iff_real hint R).mp this
  · have := (jd_Phi_pos_iff_real hint R).mpr hpos
    nlinarith

/-- Pissarides, p. 45: "if productivities change more frequently (higher `λ`), the option value
of keeping a worker is higher. The option value is also higher if the discount rate is lower":
`(λ/(r + λ))Φ(R)` is increasing in `λ` and decreasing in `r` (for `r > 0`, `λ ≥ 0`). -/
theorem equilibrium_optionValue {μ : Measure ℝ} {r r' lam lam' R : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) :
    (lam ≤ lam' → lam / (r + lam) * jd_Phi μ R ≤ lam' / (r + lam') * jd_Phi μ R) ∧
      (r ≤ r' → lam / (r' + lam) * jd_Phi μ R ≤ lam / (r + lam) * jd_Phi μ R) := by
  have hP := jd_Phi_nonneg μ R
  refine ⟨fun h => mul_le_mul_of_nonneg_right ?_ hP, fun h => mul_le_mul_of_nonneg_right ?_ hP⟩
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · exact div_le_div_of_nonneg_left hlam (by linarith) (by linarith)

/-- The comparison principle behind the statics of (2.15) at given `θ`: for `0 ≤ a < 1`,
`R₁ + aΦ(R₁) ≤ R₂ + aΦ(R₂)` iff `R₁ ≤ R₂`, and strictly. -/
theorem equilibrium_D_compare {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a R₁ R₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (R₁ + a * jd_Phi μ R₁ ≤ R₂ + a * jd_Phi μ R₂ ↔ R₁ ≤ R₂) ∧
      (R₁ + a * jd_Phi μ R₁ < R₂ + a * jd_Phi μ R₂ ↔ R₁ < R₂) :=
  ⟨(distribution_D_strictMono hint ha0 ha1).le_iff_le,
    (distribution_D_strictMono hint ha0 ha1).lt_iff_lt⟩

/-- Pissarides, p. 45: "at given `θ`, the reservation productivity is higher when unemployment
income is higher": `z₁ < z₂` gives `R₁ < R₂` (for `p > 0`, `r > 0`, `λ ≥ 0`). -/
theorem equilibrium_R_z {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z₁ z₂ R₁ R₂ θ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hp : 0 < p) (hz : z₁ < z₂) (h₁ : equilibrium_JD μ r lam β p c z₁ R₁ θ)
    (h₂ : equilibrium_JD μ r lam β p c z₂ R₂ θ) : R₁ < R₂ := by
  have hrl : 0 < r + lam := by linarith
  rw [equilibrium_JD_iff] at h₁ h₂
  refine ((equilibrium_D_compare hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))).2).mp ?_
  rw [h₁, h₂]
  have := div_lt_div_of_pos_right hz hp
  linarith

/-- Pissarides, p. 45: "the reservation productivity is lower when productivities in all jobs
increase by the same proportion, represented by an increase `p`": at given `θ`, `p₁ < p₂` gives
`R₂ < R₁` (for `z > 0`). -/
theorem equilibrium_R_p {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p₁ p₂ c z R₁ R₂ θ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hp : 0 < p₁) (hpp : p₁ < p₂) (hz : 0 < z)
    (h₁ : equilibrium_JD μ r lam β p₁ c z R₁ θ) (h₂ : equilibrium_JD μ r lam β p₂ c z R₂ θ) :
    R₂ < R₁ := by
  have hrl : 0 < r + lam := by linarith
  rw [equilibrium_JD_iff] at h₁ h₂
  refine ((equilibrium_D_compare hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))).2).mp ?_
  rw [h₁, h₂]
  have := div_lt_div_of_pos_left hz hp hpp
  linarith

/-- Pissarides, p. 45: "the reservation productivity is higher ... when labor's share of profits,
`β`, is higher": at given `θ > 0`, `β₁ < β₂ < 1` gives `R₁ < R₂` (for `c > 0`). -/
theorem equilibrium_R_beta {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β₁ β₂ p c z R₁ R₂ θ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hββ : β₁ < β₂) (hβ1 : β₂ < 1) (hc : 0 < c) (hθ : 0 < θ)
    (h₁ : equilibrium_JD μ r lam β₁ p c z R₁ θ) (h₂ : equilibrium_JD μ r lam β₂ p c z R₂ θ) :
    R₁ < R₂ := by
  have hrl : 0 < r + lam := by linarith
  rw [equilibrium_JD_iff] at h₁ h₂
  refine ((equilibrium_D_compare hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))).2).mp ?_
  rw [h₁, h₂]
  have : β₁ * c / (1 - β₁) < β₂ * c / (1 - β₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  nlinarith

/-- Pissarides, p. 45: "The reservation productivity is also higher ... when the interest rate is
higher": at given `θ`, `r₁ < r₂` gives `R₁ ≤ R₂`, strictly when `λ > 0` and `Φ(R₁) > 0`. -/
theorem equilibrium_R_r {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r₁ r₂ lam β p c z R₁ R₂ θ : ℝ} (hr : 0 < r₁)
    (hrr : r₁ < r₂) (hlam : 0 ≤ lam) (h₁ : equilibrium_JD μ r₁ lam β p c z R₁ θ)
    (h₂ : equilibrium_JD μ r₂ lam β p c z R₂ θ) :
    R₁ ≤ R₂ ∧ (0 < lam → 0 < jd_Phi μ R₁ → R₁ < R₂) := by
  have hrl : 0 < r₂ + lam := by linarith
  rw [equilibrium_JD_iff] at h₁ h₂
  have hc := equilibrium_D_compare (R₁ := R₁) (R₂ := R₂) hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))
  have hP := jd_Phi_nonneg μ R₁
  have hmono : lam / (r₂ + lam) ≤ lam / (r₁ + lam) :=
    div_le_div_of_nonneg_left hlam (by linarith) (by linarith)
  refine ⟨hc.1.mp (by nlinarith), fun hl hΦ => hc.2.mp ?_⟩
  have : lam / (r₂ + lam) < lam / (r₁ + lam) :=
    div_lt_div_of_pos_left hl (by linarith) (by linarith)
  nlinarith

/-- Pissarides, p. 45: "The reservation productivity is also higher when the rate of arrival of
idiosyncratic shocks is lower": at given `θ`, `λ₁ < λ₂` gives `R₂ ≤ R₁`, strictly when
`Φ(R₂) > 0`. -/
theorem equilibrium_R_lam {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam₁ lam₂ β p c z R₁ R₂ θ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam₁) (hll : lam₁ < lam₂) (h₁ : equilibrium_JD μ r lam₁ β p c z R₁ θ)
    (h₂ : equilibrium_JD μ r lam₂ β p c z R₂ θ) :
    R₂ ≤ R₁ ∧ (0 < jd_Phi μ R₂ → R₂ < R₁) := by
  have hrl : 0 < r + lam₁ := by linarith
  rw [equilibrium_JD_iff] at h₁ h₂
  have hc := equilibrium_D_compare (R₁ := R₂) (R₂ := R₁) hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))
  have hP := jd_Phi_nonneg μ R₂
  have hlt : lam₁ / (r + lam₁) < lam₂ / (r + lam₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨hc.1.mp (by nlinarith), fun hΦ => hc.2.mp (by nlinarith)⟩

/-- Pissarides, pp. 43–44 (the shifts of the job creation curve at given `R`): with `q` positive
and strictly decreasing, `c > 0`, if `c/q(θ₁) < c/q(θ₂)` then `θ₁ < θ₂`. -/
theorem equilibrium_theta_of_cost {q : ℝ → ℝ} {c θ₁ θ₂ : ℝ} (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h : c / q θ₁ < c / q θ₂) : θ₁ < θ₂ := by
  have hqq : q θ₂ < q θ₁ := (div_lt_div_iff_of_pos_left hc (hq θ₁ hθ₁) (hq θ₂ hθ₂)).mp h
  by_contra hc'
  rcases (not_lt.mp hc').lt_or_eq with h' | h'
  · exact absurd (hanti hθ₂ hθ₁ h') (not_lt.mpr hqq.le)
  · rw [h'] at hqq; exact lt_irrefl _ hqq

/-- Pissarides, p. 43: "General productivity `p` does not enter this expression because both the
firm's expected revenues and costs are proportional to `p`": (2.14) is (2.8) with (2.12) at
`x = 1` for every `p ≠ 0`, `(1 − β)p(1 − R)/(r + λ) = pc/q(θ)` iff (2.14). -/
theorem equilibrium_JC_p {q : ℝ → ℝ} {r lam β p c R θ : ℝ} (hp : p ≠ 0) :
    (1 - β) * p * (1 - R) / (r + lam) = p * c / q θ ↔ equilibrium_JC q r lam β c R θ := by
  unfold equilibrium_JC
  constructor
  · intro h
    have e1 : (1 - β) * p * (1 - R) / (r + lam) = p * ((1 - β) * (1 - R) / (r + lam)) := by ring
    have e2 : p * c / q θ = p * (c / q θ) := by ring
    rw [e1, e2] at h
    exact mul_left_cancel₀ hp h
  · intro h
    have e1 : (1 - β) * p * (1 - R) / (r + lam) = p * ((1 - β) * (1 - R) / (r + lam)) := by ring
    rw [e1, h]; ring

/-- Pissarides, p. 43: "Higher `β` leads to less job creation": at given `R < 1`, `β₁ < β₂`
gives `θ₂ < θ₁` on the job creation curve. -/
theorem equilibrium_JC_beta {q : ℝ → ℝ} {r lam β₁ β₂ c R θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hββ : β₁ < β₂) (hR : R < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_JC q r lam β₁ c R θ₁) (h₂ : equilibrium_JC q r lam β₂ c R θ₂) :
    θ₂ < θ₁ := by
  unfold equilibrium_JC at h₁ h₂
  refine equilibrium_theta_of_cost hc hq hanti hθ₂ hθ₁ ?_
  rw [← h₁, ← h₂]
  exact div_lt_div_of_pos_right (by nlinarith) hrl

/-- Pissarides, pp. 43–44: "Higher `r` or `λ` also decrease job creation because the future
returns from new jobs are discounted at higher rates": at given `R < 1`, a higher `r + λ` gives a
lower `θ` on the job creation curve. -/
theorem equilibrium_JC_discount {q : ℝ → ℝ} {r₁ r₂ lam₁ lam₂ β c R θ₁ θ₂ : ℝ}
    (hrl : 0 < r₁ + lam₁) (hrr : r₁ + lam₁ < r₂ + lam₂) (hβ1 : β < 1) (hR : R < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_JC q r₁ lam₁ β c R θ₁) (h₂ : equilibrium_JC q r₂ lam₂ β c R θ₂) :
    θ₂ < θ₁ := by
  unfold equilibrium_JC at h₁ h₂
  refine equilibrium_theta_of_cost hc hq hanti hθ₂ hθ₁ ?_
  rw [← h₁, ← h₂]
  exact div_lt_div_of_pos_left (mul_pos (by linarith) (by linarith)) hrl hrr

/-- Pissarides, p. 44: "higher mismatch, in the sense of lower arrival rate of workers at given
tightness, also reduces job creation": with `q` replaced by `Aq` (matching efficiency `A`), at
given `R`, `A₂ < A₁` gives `θ₂ < θ₁`. -/
theorem equilibrium_JC_mismatch {q : ℝ → ℝ} {r lam β c R A₁ A₂ θ₁ θ₂ : ℝ}
    (hc : 0 < c) (hA : 0 < A₂) (hAA : A₂ < A₁)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_JC (fun θ => A₁ * q θ) r lam β c R θ₁)
    (h₂ : equilibrium_JC (fun θ => A₂ * q θ) r lam β c R θ₂) : θ₂ < θ₁ := by
  unfold equilibrium_JC at h₁ h₂
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have e : c / (A₁ * q θ₁) = c / (A₂ * q θ₂) := by rw [← h₁, ← h₂]
  rw [div_eq_div_iff (mul_pos (by linarith) hq₁).ne' (mul_pos hA hq₂).ne'] at e
  have hc' : A₂ * q θ₂ = A₁ * q θ₁ := mul_left_cancel₀ hc.ne' (by linarith)
  have : q θ₁ < q θ₂ := by nlinarith
  by_contra hc''
  rcases (not_lt.mp hc'').lt_or_eq with h' | h'
  · exact absurd (hanti hθ₁ hθ₂ h') (not_lt.mpr this.le)
  · rw [h'] at this; exact lt_irrefl _ this

/-- Pissarides, p. 45: the conditional mean `E(x | x ≥ R) = ∫_R^1 s dG(s) / (1 − G(R))`. -/
noncomputable def equilibrium_condMean (μ : Measure ℝ) (R : ℝ) : ℝ :=
  (∫ s in Set.Ioi R, s ∂μ) / μ.real (Set.Ioi R)

/-- Pissarides, (2.17), p. 45: "from (2.10), `E[w(x) | x ≥ R] = (1 − β)z + βp[E(x | x ≥ R) +
cθ]`" (when `μ(R, 1] > 0`). -/
theorem eq_2_17 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {w : ℝ → ℝ} {β p c z θ R : ℝ} (hm : 0 < μ.real (Set.Ioi R))
    (h10 : ∀ x, w x = (1 - β) * z + β * p * (x + c * θ)) :
    (∫ s in Set.Ioi R, w s ∂μ) / μ.real (Set.Ioi R) =
      (1 - β) * z + β * p * (equilibrium_condMean μ R + c * θ) := by
  have e : w = fun s => ((1 - β) * z + β * p * c * θ) + β * p * s := by
    funext s; rw [h10]; ring
  rw [e, integral_add (integrable_const _) (hint.integrableOn.const_mul _), setIntegral_const,
    integral_const_mul, equilibrium_condMean, smul_eq_mul]
  field_simp
  ring

/-- Pissarides, (2.16)–(2.18), pp. 45–46: if `z = ρE[w | x ≥ R]` and (2.17) holds, with
`1 − ρ(1 − β) ≠ 0`, then `z = ρβ/(1 − ρ(1 − β)) · p[E(x | x ≥ R) + cθ]`. -/
theorem eq_2_18 {β p c z θ ρ E Ew : ℝ} (hD : 1 - ρ * (1 - β) ≠ 0) (h16 : z = ρ * Ew)
    (h17 : Ew = (1 - β) * z + β * p * (E + c * θ)) :
    z = ρ * β / (1 - ρ * (1 - β)) * p * (E + c * θ) := by
  rw [h17] at h16
  field_simp
  linarith

/-- Pissarides, p. 46: "unemployment income is higher when the replacement rate ... [is] higher":
for `0 ≤ ρ₁ < ρ₂ ≤ 1` and `β > 0`, `ρβ/(1 − ρ(1 − β))` is strictly increasing in `ρ`, and it
is at most `1`. -/
theorem equilibrium_eq_2_18_rho {β ρ₁ ρ₂ : ℝ} (hβ0 : 0 < β) (hρ0 : 0 ≤ ρ₁)
    (hρρ : ρ₁ < ρ₂) (hρ1 : ρ₂ ≤ 1) :
    ρ₁ * β / (1 - ρ₁ * (1 - β)) < ρ₂ * β / (1 - ρ₂ * (1 - β)) ∧
      ρ₂ * β / (1 - ρ₂ * (1 - β)) ≤ 1 := by
  have h1 : 0 < 1 - ρ₁ * (1 - β) := by nlinarith
  have h2 : 0 < 1 - ρ₂ * (1 - β) := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ h1 h2]; nlinarith
  · rw [div_le_one h2]; nlinarith

/-- Pissarides, (2.19), p. 46: "Substitution of `z` from (2.18) into (2.15) gives the new job
destruction condition `R − ρβE(x | x ≥ R)/(1 − ρ(1 − β)) − βcθ/((1 − β)(1 − ρ(1 − β))) +
(λ/(r + λ))∫_R^1 (s − R)dG(s) = 0`." -/
theorem eq_2_19 {μ : Measure ℝ} {r lam β p c θ ρ R : ℝ} (hp : p ≠ 0) (hβ1 : β < 1)
    (hD : 1 - ρ * (1 - β) ≠ 0) :
    equilibrium_JD μ r lam β p c
        (ρ * β / (1 - ρ * (1 - β)) * p * (equilibrium_condMean μ R + c * θ)) R θ ↔
      R - ρ * β / (1 - ρ * (1 - β)) * equilibrium_condMean μ R -
        β / (1 - β) * (c * θ / (1 - ρ * (1 - β))) + lam / (r + lam) * jd_Phi μ R = 0 := by
  have h1 : (1 - β) ≠ 0 := by linarith
  unfold equilibrium_JD
  have e : R - ρ * β / (1 - ρ * (1 - β)) * p * (equilibrium_condMean μ R + c * θ) / p -
      β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R =
      R - ρ * β / (1 - ρ * (1 - β)) * equilibrium_condMean μ R -
        β / (1 - β) * (c * θ / (1 - ρ * (1 - β))) + lam / (r + lam) * jd_Phi μ R := by
    field_simp
    ring
  rw [e]

/-- Pissarides, p. 46: "The reservation productivity is now independent of `p`": with
`z = ρE[w | x ≥ R]` (that is, `z` from (2.18)), `(R, θ)` satisfies the job destruction condition
at productivity `p₁` iff it does at `p₂` (and the job creation condition (2.14) does not involve
`p`). -/
theorem equilibrium_eq_2_19_p_free {μ : Measure ℝ} {r lam β p₁ p₂ c θ ρ R : ℝ} (hp₁ : p₁ ≠ 0)
    (hp₂ : p₂ ≠ 0) (hβ1 : β < 1) (hD : 1 - ρ * (1 - β) ≠ 0) :
    equilibrium_JD μ r lam β p₁ c
        (ρ * β / (1 - ρ * (1 - β)) * p₁ * (equilibrium_condMean μ R + c * θ)) R θ ↔
      equilibrium_JD μ r lam β p₂ c
        (ρ * β / (1 - ρ * (1 - β)) * p₂ * (equilibrium_condMean μ R + c * θ)) R θ := by
  rw [eq_2_19 hp₁ hβ1 hD, eq_2_19 hp₂ hβ1 hD]

/-- Pissarides, p. 46 (corrected): the job destruction curve of (2.19) slopes up in `(θ, R)`
space provided `a·(E(x | x > R₂) − E(x | x > R₁)) < (r/(r + λ))(R₂ − R₁)` for `R₁ < R₂`, where
`a = ρβ/(1 − ρ(1 − β))`: then two points `(R₁, θ₁)`, `(R₂, θ₂)` of the curve with `R₁ < R₂` have
`θ₁ < θ₂`. -/
theorem equilibrium_eq_2_19_slope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam a b R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hb : 0 < b) (hR : R₁ < R₂)
    (hE : a * (equilibrium_condMean μ R₂ - equilibrium_condMean μ R₁) <
      r / (r + lam) * (R₂ - R₁))
    (h₁ : R₁ - a * equilibrium_condMean μ R₁ - b * θ₁ + lam / (r + lam) * jd_Phi μ R₁ = 0)
    (h₂ : R₂ - a * equilibrium_condMean μ R₂ - b * θ₂ + lam / (r + lam) * jd_Phi μ R₂ = 0) :
    θ₁ < θ₂ := by
  have hrl : 0 < r + lam := by linarith
  have hgap := distribution_D_gap hint (div_nonneg hlam hrl.le) hR.le (μ := μ)
  have e : 1 - lam / (r + lam) = r / (r + lam) := by field_simp; ring
  rw [e] at hgap
  have : b * θ₁ < b * θ₂ := by linarith
  exact lt_of_mul_lt_mul_left this hb.le

/-- Pissarides, p. 46 ("The positive slope of the job destruction curve in figure 2.1 is not
affected by these substitutions"), counterexample: with `G = ½δ_{1/2} + ½δ_1`, `β = 1/2`,
`ρ = 2/3`, `r = λ = 1` and `c = 1`, the points `(R, θ) = (2/5, 2/15)` and `(1/2, 1/12)` both
satisfy (2.19) (with `E(x | x > R)` the conditional mean), so the (2.19) curve has a decreasing
stretch. -/
theorem equilibrium_eq_2_19_slope_false :
    let μ := distribution_twoPoint (1 / 2) (1 / 2)
    let a : ℝ := (2 / 3) * (1 / 2) / (1 - (2 / 3) * (1 - 1 / 2))
    let b : ℝ := (1 / 2) / (1 - 1 / 2) * (1 / (1 - (2 / 3) * (1 - 1 / 2)))
    (2 / 5 : ℝ) - a * equilibrium_condMean μ (2 / 5) - b * (2 / 15) +
        1 / (1 + 1) * jd_Phi μ (2 / 5) = 0 ∧
      (1 / 2 : ℝ) - a * equilibrium_condMean μ (1 / 2) - b * (1 / 12) +
        1 / (1 + 1) * jd_Phi μ (1 / 2) = 0 ∧
      (2 / 5 : ℝ) < 1 / 2 ∧ (1 / 12 : ℝ) < 2 / 15 := by
  intro μ a b
  have hw0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hw1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hreal : ∀ R : ℝ, μ.real (Set.Ioi R) =
      (1 - 1 / 2) * (Set.Ioi R).indicator 1 (1 / 2) + 1 / 2 * (Set.Ioi R).indicator 1 1 :=
    fun R => by
      rw [← integral_indicator_one measurableSet_Ioi, distribution_twoPoint_integral hw0 hw1]
  have hE : ∀ R : ℝ, equilibrium_condMean μ R =
      ((1 - 1 / 2) * (Set.Ioi R).indicator (fun s => s) (1 / 2) +
        1 / 2 * (Set.Ioi R).indicator (fun s => s) 1) /
      ((1 - 1 / 2) * (Set.Ioi R).indicator 1 (1 / 2) + 1 / 2 * (Set.Ioi R).indicator 1 1) :=
    fun R => by
      rw [equilibrium_condMean, hreal, distribution_twoPoint_setIntegral hw0 hw1 measurableSet_Ioi]
  have hP : ∀ R : ℝ, jd_Phi μ R = (1 - 1 / 2) * max (1 / 2 - R) 0 + 1 / 2 * max (1 - R) 0 :=
    fun R => by rw [jd_Phi, distribution_twoPoint_integral hw0 hw1]
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [hE, hP]
    simp only [a, b, Set.indicator, Set.mem_Ioi]
    norm_num
  · rw [hE, hP]
    simp only [a, b, Set.indicator, Set.mem_Ioi]
    norm_num

end Pissarides.JobDestruction
