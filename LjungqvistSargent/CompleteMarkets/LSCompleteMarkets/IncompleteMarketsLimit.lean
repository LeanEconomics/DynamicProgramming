/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.HeterogeneousBeliefs
import LSCompleteMarkets.IncompleteMarkets

/-!
# Appendix C.2: consumer 2's consumption vanishes almost surely

Ljungqvist and Sargent (LS), Chapter 8, Appendix C.2, pp. 299–301.

The asset pays the i.i.d. aggregate endowment, `μ_t = Y_t = Y(s_t)`, so (8.C.11)
`ξ¹(s) = Y(s)^{1−γ} / Σ π¹ Y^{1−γ}` (`ls_xiY`), and (8.C.13) says that
`r_t = [c¹_t]^γ / c²_t` obeys `r_{t+1} = (β₁/(β₂ ξ¹(s_{t+1}))) r_t`.

* (8.C.14) and the law of large numbers: `(1/T) Σ_{j=1}^T log ξ¹(s_j) → L(π¹)` almost surely, with
  `L(π¹) = Σ π log Y^{1−γ} − log Σ π¹ Y^{1−γ}` (`ls_xiLimit`, `eq_8_C_14`).
* Jensen: if `γ ≠ 1` and `Y` is not constant, `L(π) < 0` (`ls_xiLimit_true_neg`), and by
  continuity there is `δ > 0` with `L(π¹) < −δ` whenever `|π¹(s) − π(s)| < δ` for all `s`
  (`ls_xiLimit_near_neg`).
* The Beker–Chattopadhyay example (`ls_beker_chattopadhyay`): if `L(π¹) < log(β₁/β₂)`, then
  almost surely `r_t → ∞` and `c²_t → 0` (since `c¹_t ≤ Y_t` is bounded). Consumer 2's beliefs do
  not enter.
* With market clearing, `c¹_t / c²_t → ∞` almost surely (`ls_bc_ratio_diverges`).
* Corollaries: with equal discount factors and true beliefs for consumer 1, consumer 2's
  consumption vanishes (`ls_bc_true_beliefs`); and there is `δ > 0` such that it still vanishes
  when consumer 1's beliefs are within `δ` of the truth and consumer 1 is marginally less
  patient, `log(β₁/β₂) > −δ` (`ls_bc_near`).
* The hypotheses are satisfiable (`ls_bc_instance`).

The text says "the ratio of consumer 1's consumption to consumer 2's consumption diverges"; what
(8.C.13) delivers is the divergence of `[c¹_t]^γ / c²_t`, which suffices for `c²_t → 0` because
`c¹_t ≤ Y_t` (recorded in the corrections).
-/

namespace LS.CompleteMarkets

open MeasureTheory Filter Topology Finset Real

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- The point masses of a probability measure on a finite set sum to one. -/
theorem ls_sum_measureReal_singleton (μ : Measure S) [IsProbabilityMeasure μ] :
    ∑ s, μ.real {s} = 1 := by
  rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun s _ ↦ measurableSet_singleton s)]
  simp [Set.iUnion_of_singleton]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- LS, (8.C.11), p. 299: `ξ¹(s) = Y(s)^{1−γ} / Σ_s π¹(s) Y(s)^{1−γ}`. -/
noncomputable def ls_xiY (q Y : S → ℝ) (γ : ℝ) (s : S) : ℝ :=
  Y s ^ (1 - γ) / ∑ s', q s' * Y s' ^ (1 - γ)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- LS, (8.C.14), p. 300: the almost-sure limit of `(1/T) Σ_{j=1}^T log ξ¹(s_j)`,
`L = Σ π log Y^{1−γ} − log Σ π¹ Y^{1−γ}`. -/
noncomputable def ls_xiLimit (pr q Y : S → ℝ) (γ : ℝ) : ℝ :=
  ∑ s, pr s * log (Y s ^ (1 - γ)) - log (∑ s, q s * Y s ^ (1 - γ))

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem ls_xiY_pos {q Y : S → ℝ} (hq : ∀ s, 0 < q s) (hY : ∀ s, 0 < Y s) (γ : ℝ) (s : S) :
    0 < ls_xiY q Y γ s := by
  have hZ : ∀ s, 0 < Y s ^ (1 - γ) := fun s ↦ rpow_pos_of_pos (hY s) _
  exact div_pos (hZ s) ((mul_pos (hq s) (hZ s)).trans_le
    (single_le_sum (fun s' _ ↦ (mul_pos (hq s') (hZ s')).le) (mem_univ s)))

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The mean of `log ξ¹` under the true distribution is `L(π¹)`. -/
theorem ls_mean_log_xiY {pr q Y : S → ℝ} (hpr1 : ∑ s, pr s = 1) (hq : ∀ s, 0 < q s)
    (hY : ∀ s, 0 < Y s) (γ : ℝ) :
    ∑ s, pr s * log (ls_xiY q Y γ s) = ls_xiLimit pr q Y γ := by
  obtain h | ⟨⟨s₀⟩⟩ := isEmpty_or_nonempty S
  · simp at hpr1
  have hZ : ∀ s, 0 < Y s ^ (1 - γ) := fun s ↦ rpow_pos_of_pos (hY s) _
  have hA : 0 < ∑ s', q s' * Y s' ^ (1 - γ) := (mul_pos (hq s₀) (hZ s₀)).trans_le
    (single_le_sum (fun s' _ ↦ (mul_pos (hq s') (hZ s')).le) (mem_univ s₀))
  simp only [ls_xiY, ls_xiLimit]
  rw [show log (∑ s', q s' * Y s' ^ (1 - γ)) =
    ∑ s, pr s * log (∑ s', q s' * Y s' ^ (1 - γ)) by rw [← sum_mul, hpr1, one_mul],
    ← sum_sub_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [log_div (hZ s).ne' hA.ne']; ring

/-- LS, (8.C.14), p. 300: by the law of large numbers, almost surely
`(1/T) Σ_{j=1}^T log ξ¹(s_j) → Σ π log Y^{1−γ} − log Σ π¹ Y^{1−γ}`. -/
theorem eq_8_C_14 (μ : Measure S) [IsProbabilityMeasure μ] {q Y : S → ℝ}
    (hq : ∀ s, 0 < q s) (hY : ∀ s, 0 < Y s) (γ : ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ j ∈ range T, log (ls_xiY q Y γ (ω (j + 1))))
        atTop (𝓝 (ls_xiLimit (fun s ↦ μ.real {s}) q Y γ)) := by
  set f : S → ℝ := fun s ↦ log (ls_xiY q Y γ s)
  have hmean : ∑ s, μ.real {s} * f s = ls_xiLimit (fun s ↦ μ.real {s}) q Y γ :=
    ls_mean_log_xiY (ls_sum_measureReal_singleton μ) hq hY γ
  filter_upwards [ls_path_lln μ f] with ω hω
  rw [hmean] at hω
  have h1 := ls_avg_succ hω
  have h0 : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * f (ω 0)) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using this.mul_const (f (ω 0))
  have h2 := h1.sub h0
  rw [sub_zero] at h2
  refine h2.congr fun T ↦ ?_
  rw [sum_range_succ']
  simp only [f]
  ring

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- LS, p. 300 (Jensen's inequality): if `γ ≠ 1` and the endowment is not constant, then with
true beliefs `L(π) = Σ π log Y^{1−γ} − log Σ π Y^{1−γ} < 0`. -/
theorem ls_xiLimit_true_neg {pr Y : S → ℝ} (hpr : ∀ s, 0 < pr s) (hpr1 : ∑ s, pr s = 1)
    (hY : ∀ s, 0 < Y s) (hnc : ∃ s s', Y s ≠ Y s') {γ : ℝ} (hγ : γ ≠ 1) :
    ls_xiLimit pr pr Y γ < 0 := by
  have hZ : ∀ s, 0 < Y s ^ (1 - γ) := fun s ↦ rpow_pos_of_pos (hY s) _
  have hncZ : ∃ s s', Y s ^ (1 - γ) ≠ Y s' ^ (1 - γ) := by
    obtain ⟨s, s', h⟩ := hnc
    refine ⟨s, s', fun he ↦ h ?_⟩
    have := congrArg log he
    rw [log_rpow (hY s), log_rpow (hY s')] at this
    have h1γ : (1 - γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
    exact log_injOn_pos (Set.mem_Ioi.mpr (hY s)) (Set.mem_Ioi.mpr (hY s'))
      (mul_left_cancel₀ h1γ this)
  have := ls_jensen_log_strict hpr hpr1 hZ hncZ
  rw [ls_xiLimit]
  linarith

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- LS, p. 300 ("by continuity, the inequality in (8.C.14) also holds for `π¹` sufficiently close
to `π`"): there is `δ > 0` such that `L(π¹) < −δ` whenever `|π¹(s) − π(s)| < δ` for every `s`. -/
theorem ls_xiLimit_near_neg {pr Y : S → ℝ} (hpr : ∀ s, 0 < pr s) (hpr1 : ∑ s, pr s = 1)
    (hY : ∀ s, 0 < Y s) (hnc : ∃ s s', Y s ≠ Y s') {γ : ℝ} (hγ : γ ≠ 1) :
    ∃ δ > 0, ∀ q : S → ℝ, (∀ s, |q s - pr s| < δ) → ls_xiLimit pr q Y γ < -δ := by
  obtain ⟨s₀, -, -⟩ := id hnc
  set Z : S → ℝ := fun s ↦ Y s ^ (1 - γ)
  have hZ : ∀ s, 0 < Z s := fun s ↦ rpow_pos_of_pos (hY s) _
  set A := ∑ s, pr s * Z s
  set B := ∑ s, pr s * log (Z s)
  set D := ∑ s, Z s
  have hA : 0 < A := (mul_pos (hpr s₀) (hZ s₀)).trans_le
    (single_le_sum (fun s _ ↦ (mul_pos (hpr s) (hZ s)).le) (mem_univ s₀))
  have hD : 0 < D := (hZ s₀).trans_le (single_le_sum (fun s _ ↦ (hZ s).le) (mem_univ s₀))
  have hBA : B < log A := by
    have := ls_xiLimit_true_neg hpr hpr1 hY ‹_› hγ
    rw [ls_xiLimit] at this
    linarith
  set κ := (log A - B) / 2
  have hκ : 0 < κ := by simp only [κ]; linarith
  set m := (B + log A) / 2
  have hm : exp m < A := by
    rw [← exp_log hA]; exact exp_lt_exp.mpr (by simp only [m]; linarith)
  set δ := min κ ((A - exp m) / (D + 1))
  have hδ : 0 < δ := lt_min hκ (div_pos (by linarith) (by linarith))
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hlow : A - δ * D ≤ ∑ s, q s * Z s := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun s _ ↦ ?_
    have := (abs_lt.mp (hq s)).1
    nlinarith [hZ s]
  have hδD : δ * D < A - exp m := by
    have h1 : δ ≤ (A - exp m) / (D + 1) := min_le_right _ _
    have h2 : (A - exp m) / (D + 1) * D < A - exp m := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    calc δ * D ≤ (A - exp m) / (D + 1) * D := mul_le_mul_of_nonneg_right h1 hD.le
      _ < A - exp m := h2
  have hgt : exp m < ∑ s, q s * Z s := by linarith
  have hlog : m < log (∑ s, q s * Z s) := by
    rw [← log_exp m]; exact log_lt_log (exp_pos m) hgt
  have : ls_xiLimit pr q Y γ = B - log (∑ s, q s * Z s) := rfl
  rw [this]
  have : δ ≤ κ := min_le_left _ _
  simp only [m, κ] at hlog this ⊢
  linarith

/-- LS, Appendix C.2, pp. 299–301 (the Beker–Chattopadhyay example). The events are i.i.d. with
law `μ` (`π(s) = μ{s} > 0`), the endowment `Y(s_t) > 0` is also the asset payoff, consumer 1 has
CRRA parameter `γ > 0` and i.i.d. beliefs `π¹ > 0`; consumptions are positive with
`c¹_t ≤ Y(s_t)`, and `[c¹_t]^γ/c²_t` obeys the recursion (8.C.13). If
`L(π¹) < log(β₁/β₂)`, then almost surely `[c¹_t]^γ/c²_t → ∞` and `c²_t → 0`. Consumer 2's
beliefs do not appear. -/
theorem ls_beker_chattopadhyay (μ : Measure S) [IsProbabilityMeasure μ] {Y p1 : S → ℝ}
    (hY : ∀ s, 0 < Y s) (hp1 : ∀ s, 0 < p1 s) {γ β₁ β₂ : ℝ} (hγ : 0 < γ) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (c1 c2 : ℕ → (ℕ → S) → ℝ) (hc1 : ∀ t ω, 0 < c1 t ω)
    (hc2 : ∀ t ω, 0 < c2 t ω) (hc1Y : ∀ t ω, c1 t ω ≤ Y (ω t))
    (hrec : ∀ t ω, c1 (t + 1) ω ^ γ / c2 (t + 1) ω =
      β₁ / (β₂ * ls_xiY p1 Y γ (ω (t + 1))) * (c1 t ω ^ γ / c2 t ω))
    (hgap : ls_xiLimit (fun s ↦ μ.real {s}) p1 Y γ < log (β₁ / β₂)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t ↦ c1 t ω ^ γ / c2 t ω) atTop atTop ∧
        Tendsto (fun t ↦ c2 t ω) atTop (𝓝 0) := by
  set g : S → ℝ := fun s ↦ log (β₁ / β₂) - log (ls_xiY p1 Y γ s)
  have hmean : 0 < ∑ s, μ.real {s} * g s := by
    have e : ∑ s, μ.real {s} * g s =
        log (β₁ / β₂) - ∑ s, μ.real {s} * log (ls_xiY p1 Y γ s) := by
      simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, ls_sum_measureReal_singleton μ,
        one_mul]
    rw [e, ls_mean_log_xiY (ls_sum_measureReal_singleton μ) hp1 hY γ]
    linarith
  filter_upwards [ls_path_sum_atTop μ g hmean] with ω hω
  -- the shifted partial sums `G_T = Σ_{j<T} g(s_{j+1})` diverge
  set G : ℕ → ℝ := fun T ↦ ∑ j ∈ range T, g (ω (j + 1))
  have hG : Tendsto G atTop atTop := by
    have h1 : Tendsto (fun T ↦ ∑ j ∈ range (T + 1), g (ω j)) atTop atTop :=
      (tendsto_add_atTop_iff_nat 1).mpr hω
    refine (tendsto_atTop_add_const_right _ (-g (ω 0)) h1).congr fun T ↦ ?_
    simp only [G, sum_range_succ']
    ring
  -- closed form `r_T = exp(G_T) r_0`
  set r : ℕ → ℝ := fun t ↦ c1 t ω ^ γ / c2 t ω
  have hr0 : 0 < r 0 := div_pos (rpow_pos_of_pos (hc1 0 ω) _) (hc2 0 ω)
  have hclosed : ∀ T, r T = exp (G T) * r 0 := by
    intro T
    induction T with
    | zero => simp [G]
    | succ n ih =>
      have hxi := ls_xiY_pos hp1 hY γ (ω (n + 1))
      have hfac : β₁ / (β₂ * ls_xiY p1 Y γ (ω (n + 1))) = exp (g (ω (n + 1))) := by
        simp only [g]
        rw [exp_sub, exp_log (div_pos hβ₁ hβ₂), exp_log hxi]
        field_simp
      simp only [r] at ih ⊢
      rw [hrec n ω, hfac, ih]
      simp only [G, sum_range_succ, exp_add]
      ring
  have hrdiv : Tendsto r atTop atTop :=
    ((tendsto_exp_atTop.comp hG).atTop_mul_const hr0).congr fun T ↦ (hclosed T).symm
  refine ⟨hrdiv, ?_⟩
  -- `c²_T = [c¹_T]^γ / r_T ≤ Ȳ^γ / r_T → 0`
  obtain ⟨Ybar, hYbar⟩ : ∃ Ybar, ∀ s, Y s ≤ Ybar :=
    ⟨∑ s, |Y s|, fun s ↦ (le_abs_self _).trans
      (single_le_sum (fun s _ ↦ abs_nonneg (Y s)) (mem_univ s))⟩
  have hup : Tendsto (fun T ↦ Ybar ^ γ * (r T)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hrdiv).const_mul (Ybar ^ γ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun T ↦ (hc2 T ω).le) (fun T ↦ ?_)
  have hc1γ : c1 T ω ^ γ ≤ Ybar ^ γ :=
    rpow_le_rpow (hc1 T ω).le ((hc1Y T ω).trans (hYbar _)) hγ.le
  have hx : 0 < c1 T ω ^ γ := rpow_pos_of_pos (hc1 T ω) _
  have hc2T := hc2 T ω
  have e : c2 T ω = c1 T ω ^ γ * (r T)⁻¹ := by
    simp only [r]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hc1γ (inv_nonneg.mpr (by
    simp only [r]; exact (div_pos hx hc2T).le))

/-- LS, p. 301 ("the ratio of consumer 1's consumption to consumer 2's consumption diverges to
`+∞`"): under the hypotheses of `ls_beker_chattopadhyay` and market clearing
`c¹_t + c²_t = Y(s_t)`, almost surely `c¹_t / c²_t → ∞`. -/
theorem ls_bc_ratio_diverges (μ : Measure S) [IsProbabilityMeasure μ] {Y p1 : S → ℝ}
    (hY : ∀ s, 0 < Y s) (hp1 : ∀ s, 0 < p1 s) {γ β₁ β₂ : ℝ} (hγ : 0 < γ) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (c1 c2 : ℕ → (ℕ → S) → ℝ) (hc1 : ∀ t ω, 0 < c1 t ω)
    (hc2 : ∀ t ω, 0 < c2 t ω) (hclear : ∀ t ω, c1 t ω + c2 t ω = Y (ω t))
    (hrec : ∀ t ω, c1 (t + 1) ω ^ γ / c2 (t + 1) ω =
      β₁ / (β₂ * ls_xiY p1 Y γ (ω (t + 1))) * (c1 t ω ^ γ / c2 t ω))
    (hgap : ls_xiLimit (fun s ↦ μ.real {s}) p1 Y γ < log (β₁ / β₂)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t ↦ c1 t ω / c2 t ω) atTop atTop := by
  have hc1Y : ∀ t ω, c1 t ω ≤ Y (ω t) := fun t ω ↦ by
    linarith [hclear t ω, hc2 t ω]
  filter_upwards [ls_beker_chattopadhyay μ hY hp1 hγ hβ₁ hβ₂ c1 c2 hc1 hc2 hc1Y hrec hgap]
    with ω hω
  obtain ⟨smin, -, hsmin⟩ := exists_min_image univ Y ⟨ω 0, mem_univ _⟩
  have h0 : Tendsto (fun t ↦ c2 t ω) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hω.2, Eventually.of_forall fun t ↦ hc2 t ω⟩
  have hinv : Tendsto (fun t ↦ Y smin * (c2 t ω)⁻¹ + -1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop (hY smin))
  refine tendsto_atTop_mono (fun t ↦ ?_) hinv
  have hc2t := hc2 t ω
  have e : c1 t ω / c2 t ω = Y (ω t) * (c2 t ω)⁻¹ + -1 := by
    rw [← hclear t ω]; field_simp; ring
  rw [e]
  have := hsmin (ω t) (mem_univ _)
  have : Y smin * (c2 t ω)⁻¹ ≤ Y (ω t) * (c2 t ω)⁻¹ :=
    mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hc2t.le)
  linarith

/-- LS, p. 301: with equal discount factors `β₁ = β₂` and consumer 1 holding the true beliefs,
`γ ≠ 1` and a non-constant endowment, consumer 2's consumption vanishes with probability one
(whatever consumer 2 believes). -/
theorem ls_bc_true_beliefs (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ∀ s, 0 < μ.real {s}) {Y : S → ℝ} (hY : ∀ s, 0 < Y s) (hnc : ∃ s s', Y s ≠ Y s')
    {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hβ : 0 < β) (c1 c2 : ℕ → (ℕ → S) → ℝ)
    (hc1 : ∀ t ω, 0 < c1 t ω) (hc2 : ∀ t ω, 0 < c2 t ω) (hc1Y : ∀ t ω, c1 t ω ≤ Y (ω t))
    (hrec : ∀ t ω, c1 (t + 1) ω ^ γ / c2 (t + 1) ω =
      β / (β * ls_xiY (fun s ↦ μ.real {s}) Y γ (ω (t + 1))) * (c1 t ω ^ γ / c2 t ω)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun t ↦ c2 t ω) atTop (𝓝 0) := by
  have hgap : ls_xiLimit (fun s ↦ μ.real {s}) (fun s ↦ μ.real {s}) Y γ < log (β / β) := by
    rw [div_self hβ.ne', log_one]
    exact ls_xiLimit_true_neg hμ (ls_sum_measureReal_singleton μ) hY hnc hγ1
  filter_upwards [ls_beker_chattopadhyay μ hY hμ hγ hβ hβ c1 c2 hc1 hc2 hc1Y hrec hgap]
    with ω hω
  exact hω.2

/-- LS, p. 301: there is `δ > 0` such that consumer 2's consumption vanishes almost surely
whenever consumer 1's beliefs are within `δ` of the truth and consumer 1 is at most marginally
less patient, `log(β₁/β₂) > −δ` (so possibly `β₁ < β₂` and `π¹ ≠ π`). -/
theorem ls_bc_near (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ∀ s, 0 < μ.real {s}) {Y : S → ℝ} (hY : ∀ s, 0 < Y s) (hnc : ∃ s s', Y s ≠ Y s')
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) :
    ∃ δ > 0, ∀ p1 : S → ℝ, (∀ s, 0 < p1 s) → (∀ s, |p1 s - μ.real {s}| < δ) →
      ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ → -δ < log (β₁ / β₂) →
      ∀ c1 c2 : ℕ → (ℕ → S) → ℝ, (∀ t ω, 0 < c1 t ω) → (∀ t ω, 0 < c2 t ω) →
      (∀ t ω, c1 t ω ≤ Y (ω t)) →
      (∀ t ω, c1 (t + 1) ω ^ γ / c2 (t + 1) ω =
        β₁ / (β₂ * ls_xiY p1 Y γ (ω (t + 1))) * (c1 t ω ^ γ / c2 t ω)) →
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun t ↦ c2 t ω) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hnear⟩ :=
    ls_xiLimit_near_neg hμ (ls_sum_measureReal_singleton μ) hY hnc hγ1
  refine ⟨δ, hδ, fun p1 hp1 hclose β₁ β₂ hβ₁ hβ₂ hβ c1 c2 hc1 hc2 hc1Y hrec ↦ ?_⟩
  have hgap : ls_xiLimit (fun s ↦ μ.real {s}) p1 Y γ < log (β₁ / β₂) :=
    (hnear p1 hclose).trans hβ
  filter_upwards [ls_beker_chattopadhyay μ hY hp1 hγ hβ₁ hβ₂ c1 c2 hc1 hc2 hc1Y hrec hgap]
    with ω hω
  exact hω.2

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The hypotheses of `ls_beker_chattopadhyay` are satisfiable: `c¹_t = Y(s_t)/2` and
`c²_t = [c¹_t]^γ / Π_{j<t} β₁/(β₂ ξ¹(s_{j+1}))` are positive, `c¹_t ≤ Y(s_t)`, and they obey
the recursion (8.C.13). -/
theorem ls_bc_instance {Y p1 : S → ℝ} (hY : ∀ s, 0 < Y s) (hp1 : ∀ s, 0 < p1 s)
    {γ β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    ∃ c1 c2 : ℕ → (ℕ → S) → ℝ, (∀ t ω, 0 < c1 t ω) ∧ (∀ t ω, 0 < c2 t ω) ∧
      (∀ t ω, c1 t ω ≤ Y (ω t)) ∧
      ∀ t ω, c1 (t + 1) ω ^ γ / c2 (t + 1) ω =
        β₁ / (β₂ * ls_xiY p1 Y γ (ω (t + 1))) * (c1 t ω ^ γ / c2 t ω) := by
  set R : ℕ → (ℕ → S) → ℝ := fun t ω ↦
    ∏ j ∈ range t, β₁ / (β₂ * ls_xiY p1 Y γ (ω (j + 1)))
  have hR : ∀ t ω, 0 < R t ω := fun t ω ↦ prod_pos fun j _ ↦
    div_pos hβ₁ (mul_pos hβ₂ (ls_xiY_pos hp1 hY γ _))
  set c1 : ℕ → (ℕ → S) → ℝ := fun t ω ↦ Y (ω t) / 2
  have hc1 : ∀ t ω, 0 < c1 t ω := fun t ω ↦ half_pos (hY _)
  have hratio : ∀ t ω, c1 t ω ^ γ / (c1 t ω ^ γ / R t ω) = R t ω := fun t ω ↦ by
    have := rpow_pos_of_pos (hc1 t ω) γ
    have := hR t ω
    field_simp
  refine ⟨c1, fun t ω ↦ c1 t ω ^ γ / R t ω, hc1,
    fun t ω ↦ div_pos (rpow_pos_of_pos (hc1 t ω) _) (hR t ω),
    fun t ω ↦ by simp only [c1]; linarith [hY (ω t)], fun t ω ↦ ?_⟩
  rw [hratio, hratio]
  simp only [R, prod_range_succ]
  ring

end LS.CompleteMarkets
