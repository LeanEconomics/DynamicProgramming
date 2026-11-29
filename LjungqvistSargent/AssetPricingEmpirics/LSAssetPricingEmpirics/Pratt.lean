/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.OrderClosed

/-!
# Interpretation of the risk-aversion parameter: Pratt's premium

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.1–§14.2, pp. 549–552.

* The CRRA utility `u(C) = C^{1−γ}/(1−γ)` (`pratt_crra`) has `u' = C^{−γ}`, `u'' = −γC^{−γ−1}`
  and relative risk aversion `−Cu''/u' = γ` (`pratt_crra_hasDerivAt`, `pratt_crra_hasDerivAt₂`,
  `pratt_crra_rra`); the form `(1 − γ)C^{1−γ}` printed on p. 560 is a positive multiple of it
  and gives the same discount factor (`pratt_p560_printed_utility`).
* The premium `∆_C(y, C)` of (14.2.1): for CRRA it exists and is unique, given in closed form by
  `pratt_premium` (`eq_14_2_1`, `pratt_premium_unique`).
* The Taylor expansions (14.2.2)–(14.2.4) in exact (mean-value) form: `eq_14_2_2`, `eq_14_2_4`
  (`½u(C+y) + ½u(C−y) = u(C) + ½y²u''(ξ)` for some `ξ ∈ (C−y, C+y)`).
* Pratt's approximation `∆_C(y, C) ≈ ½y²(−u''(C)/u'(C))` (p. 551), made precise as the limit
  `∆_C(y, C)/y² → −u''(C)/(2u'(C))` as `y → 0` for any `C²`-type utility with `u' > 0`
  (`pratt_premium_tendsto`), and for CRRA the form (14.2.5),
  `(∆_C/y)/(y/C) → γ/2` (`eq_14_2_5`).
* Table 14.2.1 (`C = 50,000`): for `γ = 2` the premium is exactly `y²/C`
  (`pratt_premium_gamma_two`), so the `γ = 2` row is `.002, .2, 20, 500`
  (`table_14_2_1_gamma_two`); the `γ = 5` and `γ = 10` entries at `y = 10` and the `γ = 5`
  entry at `y = 100` lie in `(.0049, .0051)`, `(.0099, .0101)`, `(.49, .51)`
  (`table_14_2_1_g5_y10`, `table_14_2_1_g10_y10`, `table_14_2_1_g5_y100`).

Departure (printed error): Table 14.2.1 prints `.02, .05, .1` in the `y = 10` column and `5` for
`(γ, y) = (5, 100)`; each is ten times the solution of (14.2.1).
-/

namespace LS.AssetPricingEmpirics

open Filter Topology

/-- LS, p. 550: the CRRA utility `u(C) = C^{1−γ}/(1−γ)`. -/
noncomputable def pratt_crra (γ C : ℝ) : ℝ := C ^ (1 - γ) / (1 - γ)

/-- LS, p. 550: `u'(C) = C^{−γ}` for the CRRA utility. -/
theorem pratt_crra_hasDerivAt {γ C : ℝ} (hγ : γ ≠ 1) (hC : 0 < C) :
    HasDerivAt (pratt_crra γ) (C ^ (-γ)) C := by
  have h : HasDerivAt (pratt_crra γ) ((1 - γ) * C ^ (1 - γ - 1) / (1 - γ)) C :=
    (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hC.ne')).div_const (1 - γ)
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  convert h using 1
  rw [show 1 - γ - 1 = -γ by ring]
  field_simp

/-- LS, p. 550: `u''(C) = −γC^{−γ−1}` for the CRRA utility. -/
theorem pratt_crra_hasDerivAt₂ {γ C : ℝ} (hC : 0 < C) :
    HasDerivAt (fun x : ℝ => x ^ (-γ)) (-γ * C ^ (-γ - 1)) C :=
  Real.hasDerivAt_rpow_const (Or.inl hC.ne')

/-- LS, p. 550: the CRRA coefficient of relative risk aversion is `−Cu''(C)/u'(C) = γ`. -/
theorem pratt_crra_rra {γ C : ℝ} (hC : 0 < C) :
    -C * (-γ * C ^ (-γ - 1)) / C ^ (-γ) = γ := by
  have hp : 0 < C ^ (-γ) := Real.rpow_pos_of_pos hC _
  rw [Real.rpow_sub_one hC.ne']
  field_simp

/-- LS, p. 560 (printed form `U(C) = (1 − γ)C^{1−γ}`): the printed function is
`(1 − γ)²` times the CRRA utility, with derivative `(1 − γ)²C^{−γ}`, so the discount factor
`βU'(C')/U'(C) = β(C'/C)^{−γ}` is unchanged. -/
theorem pratt_p560_printed_utility {γ C C' β : ℝ} (hγ : γ ≠ 1) (hC : 0 < C) (hC' : 0 < C') :
    (1 - γ) * C ^ (1 - γ) = (1 - γ) ^ 2 * pratt_crra γ C ∧
      HasDerivAt (fun x : ℝ => (1 - γ) * x ^ (1 - γ)) ((1 - γ) ^ 2 * C ^ (-γ)) C ∧
      β * ((1 - γ) ^ 2 * C' ^ (-γ)) / ((1 - γ) ^ 2 * C ^ (-γ)) = β * (C' / C) ^ (-γ) := by
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  refine ⟨?_, ?_, ?_⟩
  · unfold pratt_crra
    field_simp
  · have h := (pratt_crra_hasDerivAt hγ hC).const_mul ((1 - γ) ^ 2)
    have e : (fun x : ℝ => (1 - γ) * x ^ (1 - γ)) = fun x => (1 - γ) ^ 2 * pratt_crra γ x := by
      funext x
      unfold pratt_crra
      field_simp
    rw [e]
    exact h
  · rw [Real.div_rpow hC'.le hC.le]
    have := Real.rpow_pos_of_pos hC (-γ)
    field_simp

/-- LS, (14.2.2), p. 550, exact (mean-value) form: `u(C − ∆) = u(C) − ∆u'(η)` for some `η`
between `C − ∆` and `C`. -/
theorem eq_14_2_2 {u u' : ℝ → ℝ} {I : Set ℝ} {C Δ : ℝ} (hΔ : 0 < Δ)
    (hI : Set.Icc (C - Δ) C ⊆ I) (hu : ∀ x ∈ I, HasDerivAt u (u' x) x) :
    ∃ η ∈ Set.Ioo (C - Δ) C, u (C - Δ) = u C - Δ * u' η := by
  obtain ⟨η, hη, h⟩ := exists_hasDerivAt_eq_slope u u' (by linarith : C - Δ < C)
    (fun x hx => (hu x (hI hx)).continuousAt.continuousWithinAt)
    (fun x hx => hu x (hI (Set.Ioo_subset_Icc_self hx)))
  refine ⟨η, hη, ?_⟩
  have e : Δ * ((u C - u (C - Δ)) / (C - (C - Δ))) = u C - u (C - Δ) := by
    rw [show C - (C - Δ) = Δ by ring]
    field_simp
  rw [h, e]
  ring

/-- LS, (14.2.3)–(14.2.4), pp. 550–551, exact form: for the fair lottery `C ± y`,
`½u(C + y) + ½u(C − y) = u(C) + ½y²u''(ξ)` for some `ξ ∈ (C − y, C + y)`. -/
theorem eq_14_2_4 {u u' u'' : ℝ → ℝ} {I : Set ℝ} {C y : ℝ} (hy : 0 < y)
    (hI : Set.Icc (C - y) (C + y) ⊆ I) (hu : ∀ x ∈ I, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ I, HasDerivAt u' (u'' x) x) :
    ∃ ξ ∈ Set.Ioo (C - y) (C + y), u (C + y) / 2 + u (C - y) / 2 = u C + y ^ 2 / 2 * u'' ξ := by
  have hmem : ∀ t ∈ Set.Icc 0 y, C + t ∈ I ∧ C - t ∈ I := fun t ht =>
    ⟨hI ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
      hI ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  have hf : ∀ t ∈ Set.Icc 0 y,
      HasDerivAt (fun s => u (C + s) + u (C - s)) (u' (C + t) - u' (C - t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => u (C + s)) (u' (C + t)) t :=
      (hu _ (hmem t ht).1).comp_const_add C t
    have h2 : HasDerivAt (fun s => u (C - s)) (-u' (C - t)) t :=
      (hu _ (hmem t ht).2).comp_const_sub C t
    exact (h1.add h2).congr_deriv (by ring)
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨c, hc, hcm⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun s => u (C + s) + u (C - s)) (fun t => u' (C + t) - u' (C - t)) hy
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Set.Ioo_subset_Icc_self ht))
    (fun s => s ^ 2) (fun t => 2 * t) (continuous_pow 2).continuousOn (fun t _ => hg t)
  have hcI : Set.Icc (C - c) (C + c) ⊆ I := fun x hx =>
    hI ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.2]⟩
  obtain ⟨ξ, hξ, hξm⟩ := exists_hasDerivAt_eq_slope u' u'' (by linarith [hc.1] : C - c < C + c)
    (fun x hx => (hu' x (hcI hx)).continuousAt.continuousWithinAt)
    (fun x hx => hu' x (hcI (Set.Ioo_subset_Icc_self hx)))
  refine ⟨ξ, ⟨by linarith [hξ.1, hc.2], by linarith [hξ.2, hc.2]⟩, ?_⟩
  have hc0 : (2 * c) ≠ 0 := by linarith [hc.1]
  have hd : u' (C + c) - u' (C - c) = 2 * c * u'' ξ := by
    have hc' : c ≠ 0 := by linarith [hc.1]
    rw [hξm, show C + c - (C - c) = 2 * c by ring]
    field_simp
  simp only [add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hcm
  rw [hd] at hcm
  have key : (u (C + y) + u (C - y) - 2 * u C - y ^ 2 * u'' ξ) * (2 * c) = 0 := by
    linear_combination -hcm
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · exact absurd h hc0

/-- LS, p. 551: Pratt's local argument made precise. If `u` is twice differentiable on an open
interval-like set `I ∋ C` with `u' > 0` and `u''` continuous at `C`, and `∆(y)` solves (14.2.1)
for small `y ≠ 0`, then `∆(y)/y² → −u''(C)/(2u'(C))`, i.e. `∆_C(y, C) ≈ ½y²(−u''(C)/u'(C))`. -/
theorem pratt_premium_tendsto {u u' u'' : ℝ → ℝ} {I : Set ℝ} {C : ℝ} (hIo : IsOpen I)
    (hIc : Convex ℝ I) (hC : C ∈ I) (hu : ∀ x ∈ I, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ I, HasDerivAt u' (u'' x) x) (hpos : ∀ x ∈ I, 0 < u' x)
    (hcont : ContinuousAt u'' C) {Δ : ℝ → ℝ}
    (hΔ : ∀ᶠ y in 𝓝[≠] 0, C - Δ y ∈ I ∧ u (C - Δ y) = u (C + y) / 2 + u (C - y) / 2) :
    Tendsto (fun y => Δ y / y ^ 2) (𝓝[≠] 0) (𝓝 (-u'' C / (2 * u' C))) := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hIo C hC
  have hmono : StrictMonoOn u I := strictMonoOn_of_deriv_pos hIc
    (fun x hx => (hu x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [hIo.interior_eq] at hx
      rw [(hu x hx).deriv]
      exact hpos x hx)
  have hmemb : ∀ x, C - r < x → x < C + r → x ∈ I := fun x h1 h2 =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hucont : ContinuousAt u C := (hu C hC).continuousAt
  have hf : Tendsto (fun y => u (C + y) / 2 + u (C - y) / 2) (𝓝[≠] 0) (𝓝 (u C)) := by
    have h1 : Tendsto (fun y : ℝ => u (C + y)) (𝓝 0) (𝓝 (u C)) :=
      hucont.tendsto.comp ((continuous_const.add continuous_id).tendsto' 0 C (by simp))
    have h2 : Tendsto (fun y : ℝ => u (C - y)) (𝓝 0) (𝓝 (u C)) :=
      hucont.tendsto.comp ((continuous_const.sub continuous_id).tendsto' 0 C (by simp))
    have := (h1.div_const 2).add (h2.div_const 2)
    rw [add_halves] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- the certainty equivalent `C − ∆(y)` tends to `C`
  have hD : Tendsto (fun y => C - Δ y) (𝓝[≠] 0) (𝓝 C) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      have ha'I : max a (C - r / 2) ∈ I :=
        hmemb _ (lt_max_of_lt_right (by linarith)) (max_lt (by linarith) (by linarith))
      have hua : u (max a (C - r / 2)) < u C :=
        hmono ha'I hC (max_lt ha (by linarith))
      filter_upwards [hΔ, hf.eventually (lt_mem_nhds hua)] with y hy hfy
      have h : u (max a (C - r / 2)) < u (C - Δ y) := by rw [hy.2]; exact hfy
      exact lt_of_le_of_lt (le_max_left _ _) ((hmono.lt_iff_lt ha'I hy.1).1 h)
    · intro b hb
      have hb'I : min b (C + r / 2) ∈ I :=
        hmemb _ (lt_min (by linarith) (by linarith)) (min_lt_of_right_lt (by linarith))
      have hub : u C < u (min b (C + r / 2)) :=
        hmono hC hb'I (lt_min hb (by linarith))
      filter_upwards [hΔ, hf.eventually (gt_mem_nhds hub)] with y hy hfy
      have h : u (C - Δ y) < u (min b (C + r / 2)) := by rw [hy.2]; exact hfy
      exact lt_of_lt_of_le ((hmono.lt_iff_lt hy.1 hb'I).1 h) (min_le_left _ _)
  -- the second-order expansion at each small `y ≠ 0`
  have hex : ∀ y : ℝ, ∃ ξ : ℝ, (y ≠ 0 ∧ |y| < r) →
      (|ξ - C| < |y| ∧ u (C + y) / 2 + u (C - y) / 2 = u C + y ^ 2 / 2 * u'' ξ) := by
    intro y
    by_cases hy : y ≠ 0 ∧ |y| < r
    · have hay : 0 < |y| := abs_pos.2 hy.1
      obtain ⟨ξ, hξ, h⟩ := eq_14_2_4 (u := u) (u' := u') (u'' := u'') (C := C) hay
        (fun x hx => hmemb x (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.2])) hu hu'
      refine ⟨ξ, fun _ => ⟨?_, ?_⟩⟩
      · rw [abs_lt]
        constructor <;> linarith [hξ.1, hξ.2]
      · rcases le_or_gt 0 y with h0 | h0
        · rwa [abs_of_nonneg h0] at h
        · rw [abs_of_neg h0, show C + -y = C - y by ring, show C - -y = C + y by ring,
            neg_sq] at h
          linarith [h]
    · exact ⟨C, fun h => absurd h hy⟩
  choose ξ hξ using hex
  have hnear : ∀ᶠ y in 𝓝[≠] (0 : ℝ), y ≠ 0 ∧ |y| < r := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)] with y hy hyr
    refine ⟨hy, ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hyr
  have hξlim : Tendsto ξ (𝓝[≠] 0) (𝓝 C) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have habs : Tendsto (fun y : ℝ => |y|) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ habs
    filter_upwards [hnear] with y hy
    rw [Real.dist_eq]
    exact (hξ y hy).1.le
  have hu''lim : Tendsto (fun y => u'' (ξ y)) (𝓝[≠] 0) (𝓝 (u'' C)) :=
    hcont.tendsto.comp hξlim
  -- the slope `(u(C) − u(C − ∆))/∆`, extended by `u'(C)` at `∆ = 0`
  set F := Function.update (slope u C) C (u' C) with hFdef
  have hFcont : ContinuousAt F C :=
    continuousAt_update_same.2 (hasDerivAt_iff_tendsto_slope.1 (hu C hC))
  have hFC : F C = u' C := Function.update_self _ _ _
  have hS : Tendsto (fun y => F (C - Δ y)) (𝓝[≠] 0) (𝓝 (u' C)) := by
    have := hFcont.tendsto.comp hD
    rwa [hFC] at this
  have hid : ∀ y, Δ y * F (C - Δ y) = u C - u (C - Δ y) := by
    intro y
    by_cases h : Δ y = 0
    · simp [h]
    · have hne : C - Δ y ≠ C := by intro h'; apply h; linarith
      rw [hFdef, Function.update_of_ne hne, slope_def_field]
      field_simp
      ring
  have hu'C : 0 < u' C := hpos C hC
  have hFpos : ∀ᶠ y in 𝓝[≠] (0 : ℝ), 0 < F (C - Δ y) := hS.eventually (lt_mem_nhds hu'C)
  have hlim : Tendsto (fun y => -u'' (ξ y) / (2 * F (C - Δ y))) (𝓝[≠] 0)
      (𝓝 (-u'' C / (2 * u' C))) :=
    hu''lim.neg.div (hS.const_mul 2) (by positivity)
  refine hlim.congr' ?_
  filter_upwards [hnear, hFpos, hΔ] with y hy hFp hΔy
  have h1 := hid y
  rw [hΔy.2, (hξ y hy).2] at h1
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.1
  rw [div_eq_div_iff (by positivity) hy2]
  linear_combination -2 * h1

/-- LS, (14.2.1), p. 550: the CRRA premium in closed form,
`∆_C(y, C) = C − (½(C+y)^{1−γ} + ½(C−y)^{1−γ})^{1/(1−γ)}`. -/
noncomputable def pratt_premium (γ C y : ℝ) : ℝ :=
  C - ((C + y) ^ (1 - γ) / 2 + (C - y) ^ (1 - γ) / 2) ^ (1 - γ)⁻¹

/-- LS, (14.2.1), p. 550: for CRRA utility and `|y| < C`, `pratt_premium` solves
`u(C − ∆_C) = ½u(C + y) + ½u(C − y)` with `C − ∆_C > 0`. -/
theorem eq_14_2_1 {γ C y : ℝ} (hγ : γ ≠ 1) (hy : |y| < C) :
    0 < C - pratt_premium γ C y ∧
      pratt_crra γ (C - pratt_premium γ C y) =
        pratt_crra γ (C + y) / 2 + pratt_crra γ (C - y) / 2 := by
  have h1 : 0 < C + y := by linarith [neg_abs_le y]
  have h2 : 0 < C - y := by linarith [le_abs_self y]
  have hA : 0 < (C + y) ^ (1 - γ) / 2 + (C - y) ^ (1 - γ) / 2 := by
    have := Real.rpow_pos_of_pos h1 (1 - γ)
    have := Real.rpow_pos_of_pos h2 (1 - γ)
    positivity
  have hg : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  unfold pratt_premium
  rw [sub_sub_cancel]
  refine ⟨Real.rpow_pos_of_pos hA _, ?_⟩
  unfold pratt_crra
  rw [Real.rpow_inv_rpow hA.le hg]
  ring

/-- CRRA utility is strictly increasing on `(0, ∞)`. -/
theorem pratt_crra_strictMonoOn {γ : ℝ} (hγ : γ ≠ 1) : StrictMonoOn (pratt_crra γ) (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (pratt_crra_hasDerivAt hγ hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ioi] at hx
      rw [(pratt_crra_hasDerivAt hγ hx).deriv]
      exact Real.rpow_pos_of_pos hx _)

/-- LS, (14.2.1), p. 550: the CRRA premium is unique: any `∆` with `C − ∆ > 0` solving (14.2.1)
equals `pratt_premium`. -/
theorem pratt_premium_unique {γ C y Δ : ℝ} (hγ : γ ≠ 1) (hy : |y| < C) (hΔ : 0 < C - Δ)
    (h : pratt_crra γ (C - Δ) = pratt_crra γ (C + y) / 2 + pratt_crra γ (C - y) / 2) :
    Δ = pratt_premium γ C y := by
  have hs := eq_14_2_1 hγ hy
  have := (pratt_crra_strictMonoOn hγ).injOn hΔ hs.1 (h.trans hs.2.symm)
  linarith

/-- LS, (14.2.5), p. 551: for CRRA utility the premium satisfies
`∆_C/y ≈ ½γ(y/C)`, precisely `(∆_C(y, C)/y)/(y/C) → γ/2` as `y → 0`. -/
theorem eq_14_2_5 {γ C : ℝ} (hγ : γ ≠ 1) (hC : 0 < C) :
    Tendsto (fun y => (pratt_premium γ C y / y) / (y / C)) (𝓝[≠] 0) (𝓝 (γ / 2)) := by
  have hcont : ContinuousAt (fun x : ℝ => -γ * x ^ (-γ - 1)) C :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hC.ne'))
  have hΔ : ∀ᶠ y in 𝓝[≠] (0 : ℝ), C - pratt_premium γ C y ∈ Set.Ioi 0 ∧
      pratt_crra γ (C - pratt_premium γ C y) =
        pratt_crra γ (C + y) / 2 + pratt_crra γ (C - y) / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hC)] with y hy
    have hy' : |y| < C := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    exact eq_14_2_1 hγ hy'
  have h := pratt_premium_tendsto isOpen_Ioi (convex_Ioi 0) hC
    (fun x hx => pratt_crra_hasDerivAt hγ hx) (fun x hx => pratt_crra_hasDerivAt₂ hx)
    (fun x hx => Real.rpow_pos_of_pos hx _) hcont hΔ
  have hval : C * (-(-γ * C ^ (-γ - 1)) / (2 * C ^ (-γ))) = γ / 2 := by
    have hp : 0 < C ^ (-γ) := Real.rpow_pos_of_pos hC _
    rw [Real.rpow_sub_one hC.ne']
    field_simp
  rw [← hval]
  refine (h.const_mul C).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y ≠ 0 := hy
  field_simp

/-- LS, Table 14.2.1, p. 552 (`γ = 2`): the CRRA premium is exactly `∆_C(y, C) = y²/C`. -/
theorem pratt_premium_gamma_two {C y : ℝ} (hy : |y| < C) : pratt_premium 2 C y = y ^ 2 / C := by
  have hC : 0 < C := lt_of_le_of_lt (abs_nonneg y) hy
  have h1 : 0 < C + y := by linarith [neg_abs_le y]
  have h2 : 0 < C - y := by linarith [le_abs_self y]
  have hyC : y ^ 2 < C ^ 2 := by
    exact sq_lt_sq' (by linarith [neg_abs_le y, le_abs_self y])
      (lt_of_le_of_lt (le_abs_self y) hy)
  have hpos : 0 < C - y ^ 2 / C := by
    rw [sub_pos, div_lt_iff₀ hC]
    nlinarith
  refine (pratt_premium_unique (by norm_num) hy hpos ?_).symm
  unfold pratt_crra
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one]
  have hne : C ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- LS, Table 14.2.1, p. 552, row `γ = 2` (`C = 50,000`): the premia for `y = 10, 100, 1000,
5000` are `.002, .2, 20, 500`; the printed `.02` for `y = 10` is wrong. -/
theorem table_14_2_1_gamma_two :
    pratt_premium 2 50000 10 = 0.002 ∧ pratt_premium 2 50000 100 = 0.2 ∧
      pratt_premium 2 50000 1000 = 20 ∧ pratt_premium 2 50000 5000 = 500 ∧
      pratt_premium 2 50000 10 ≠ 0.02 := by
  have e : ∀ y : ℝ, 0 ≤ y → y < 50000 → pratt_premium 2 50000 y = y ^ 2 / 50000 := fun y h0 h1 =>
    pratt_premium_gamma_two (by rw [abs_of_nonneg h0]; exact h1)
  rw [e 10 (by norm_num) (by norm_num), e 100 (by norm_num) (by norm_num),
    e 1000 (by norm_num) (by norm_num), e 5000 (by norm_num) (by norm_num)]
  norm_num

/-- For `γ = n + 1`, `n ≥ 1`, the CRRA utility is `u(x) = −x^{−n}/n` on `x > 0`. -/
theorem pratt_crra_nat {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    pratt_crra ((n : ℝ) + 1) x = -(x ^ n)⁻¹ / n := by
  unfold pratt_crra
  rw [show (1 : ℝ) - (n + 1) = -(n : ℝ) by ring, Real.rpow_neg hx.le, Real.rpow_natCast]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp

/-- The integer-`γ` premium equation: for `γ = n + 1`, (14.2.1) at `C − ∆ > 0`, `|y| < C` is
`(C − ∆)^{−n} = ½(C+y)^{−n} + ½(C−y)^{−n}`. -/
theorem pratt_premium_nat_eq {n : ℕ} (hn : n ≠ 0) {C y : ℝ} (hy : |y| < C) :
    ((C - pratt_premium ((n : ℝ) + 1) C y) ^ n)⁻¹ =
      ((C + y) ^ n)⁻¹ / 2 + ((C - y) ^ n)⁻¹ / 2 := by
  have h1 : 0 < C + y := by linarith [neg_abs_le y]
  have h2 : 0 < C - y := by linarith [le_abs_self y]
  have hγ : (n : ℝ) + 1 ≠ 1 := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    intro h; apply this; linarith
  obtain ⟨hpos, h⟩ := eq_14_2_1 hγ hy
  rw [pratt_crra_nat hn hpos, pratt_crra_nat hn h1, pratt_crra_nat hn h2] at h
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp at h ⊢
  linarith

/-- Bracketing the integer-`γ` premium: if the premium equation's right side `H` lies strictly
between `(C − lo)^{−n}` and `(C − hi)^{−n}` then `lo < ∆ < hi`. -/
theorem pratt_premium_bracket {n : ℕ} (hn : n ≠ 0) {C y lo hi : ℝ} (hy : |y| < C)
    (hlo : 0 < C - lo)
    (h1 : ((C + y) ^ n)⁻¹ / 2 + ((C - y) ^ n)⁻¹ / 2 < ((C - hi) ^ n)⁻¹)
    (h2 : ((C - lo) ^ n)⁻¹ < ((C + y) ^ n)⁻¹ / 2 + ((C - y) ^ n)⁻¹ / 2) :
    lo < pratt_premium ((n : ℝ) + 1) C y ∧ pratt_premium ((n : ℝ) + 1) C y < hi := by
  have hγ : (n : ℝ) + 1 ≠ 1 := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    intro h; apply this; linarith
  have hM := (eq_14_2_1 hγ hy).1
  have he := pratt_premium_nat_eq hn hy
  constructor
  · by_contra hc
    replace hc := not_lt.1 hc
    have hle : (C - lo) ^ n ≤ (C - pratt_premium ((n : ℝ) + 1) C y) ^ n :=
      pow_le_pow_left₀ hlo.le (by linarith) n
    have := inv_anti₀ (pow_pos hlo n) hle
    linarith
  · by_contra hc
    replace hc := not_lt.1 hc
    have hle : (C - pratt_premium ((n : ℝ) + 1) C y) ^ n ≤ (C - hi) ^ n :=
      pow_le_pow_left₀ hM.le (by linarith) n
    have := inv_anti₀ (pow_pos hM n) hle
    linarith

/-- LS, Table 14.2.1, p. 552, entry `(γ, y) = (5, 10)`: the premium lies in `(.0049, .0051)`
(it is `≈ .005`), so the printed `.05` is ten times too large. -/
theorem table_14_2_1_g5_y10 :
    0.0049 < pratt_premium 5 50000 10 ∧ pratt_premium 5 50000 10 < 0.0051 ∧
      pratt_premium 5 50000 10 ≠ 0.05 := by
  have h := pratt_premium_bracket (n := 4) (C := 50000) (y := 10) (lo := 0.0049) (hi := 0.0051)
    (by norm_num) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num] at h
  exact ⟨h.1, h.2, ne_of_lt (h.2.trans (by norm_num))⟩

/-- LS, Table 14.2.1, p. 552, entry `(γ, y) = (10, 10)`: the premium lies in `(.0099, .0101)`
(it is `≈ .01`), so the printed `.1` is ten times too large. -/
theorem table_14_2_1_g10_y10 :
    0.0099 < pratt_premium 10 50000 10 ∧ pratt_premium 10 50000 10 < 0.0101 ∧
      pratt_premium 10 50000 10 ≠ 0.1 := by
  have h := pratt_premium_bracket (n := 9) (C := 50000) (y := 10) (lo := 0.0099) (hi := 0.0101)
    (by norm_num) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show ((9 : ℕ) : ℝ) + 1 = 10 by norm_num] at h
  exact ⟨h.1, h.2, ne_of_lt (h.2.trans (by norm_num))⟩

/-- LS, Table 14.2.1, p. 552, entry `(γ, y) = (5, 100)`: the premium lies in `(.49, .51)`
(it is `≈ .5`), so the printed `5` is ten times too large. -/
theorem table_14_2_1_g5_y100 :
    0.49 < pratt_premium 5 50000 100 ∧ pratt_premium 5 50000 100 < 0.51 ∧
      pratt_premium 5 50000 100 ≠ 5 := by
  have h := pratt_premium_bracket (n := 4) (C := 50000) (y := 100) (lo := 0.49) (hi := 0.51)
    (by norm_num) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num] at h
  exact ⟨h.1, h.2, ne_of_lt (h.2.trans (by norm_num))⟩

end LS.AssetPricingEmpirics
