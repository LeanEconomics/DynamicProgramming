/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import AKMMLaborSupply.IndivisibleLabor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Employment lotteries, and lotteries for households versus firms

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.5-29.6,
pp. 1227-1234.

Utility `u` is differentiable with derivative `u′ > 0` strictly decreasing on `c ≥ 0` (`u`
increasing and strictly concave); the disutility of work is `v(0) = 0`, `v(1) = A > 0`; the
technology is `f(n) = γn`.

* The supergradient inequality `u(x) < u(c) + u′(c)(x − c)` for `x ≠ c` (`lot_supergrad`), by
  the mean value theorem.
* §29.5: with equal consumption the lottery objective is `u(c) − ψA` (`lot_objective_equal`,
  AKMM's `il_lottery`); at an interior `ψ` the first-order conditions force `c₁ = c₂`
  (`lot_foc_equal`); every feasible `(c₁, c₂, ψ)` is weakly worse than `c₁ = c₂ = ψγ`, so the
  problem reduces to (29.5.2) with `c = ψγ` (`eq_29_5_2`). The three cases: `ψ = 0`
  (`lot_case_1`), interior `ψ*` with `A/u′(γψ*) = γ`, strictly better than both `ψ = 0` and
  `ψ = 1` (`lot_case_2`), `ψ = 1` (`lot_case_3`); an instance of case 2 (`lot_case_2_example`).
* §29.6: `g′(1) < γ` (`lot_g_slope`); the aggregate production function (29.6.2) (`lotF`) is
  `min{Nγ, Zg(N/Z)}` (`lot_F_eq_min`) and is **concave** (`lot_F_concave`; the book's "convex"
  means a convex technology); it is the maximal output when each active firm employs at least one
  worker (`lot_F_max`). Under (29.6.3) neither `N = 0` nor `N = 1` is an equilibrium
  (`lot_reject_N0`, `lot_reject_N1`), an interior equilibrium exists (`lot_interior_eq`), and with
  `A = 0` the household supplies one unit (`lot_A0_full`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology Set

/-- **Supergradient inequality** (strict): if `f′ = df` is strictly decreasing on `[0, ∞)`, then
`f(x) < f(c) + f′(c)(x − c)` for `x ≠ c` in `[0, ∞)`. -/
theorem lot_supergrad {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hdf : StrictAntiOn df (Ici 0)) {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : x ≠ c) :
    f x < f c + df c * (x - c) := by
  have hcont : ∀ a b : ℝ, ContinuousOn f (Icc a b) :=
    fun a b ↦ fun y _ ↦ (hf y).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hxc with h | h
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f df h (hcont x c)
      fun y _ ↦ hf y
    have hlt : df c < df ξ := hdf (mem_Ici.2 (hx.trans hξ.1.le)) (mem_Ici.2 hc) hξ.2
    rw [eq_div_iff (by linarith)] at hslope
    nlinarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f df h (hcont c x)
      fun y _ ↦ hf y
    have hlt : df ξ < df c := hdf (mem_Ici.2 hc) (mem_Ici.2 (hc.trans hξ.1.le)) hξ.1
    rw [eq_div_iff (by linarith)] at hslope
    nlinarith

/-- The weak supergradient inequality on `[0, ∞)`. -/
theorem lot_supergrad_le {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hdf : StrictAntiOn df (Ici 0)) {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    f x ≤ f c + df c * (x - c) := by
  rcases eq_or_ne x c with h | h
  · rw [h]; simp
  · exact (lot_supergrad hf hdf hx hc h).le

/-- An increasing function: `f′ > 0` on `[0, ∞)` and `f′` strictly decreasing give
`f(c) < f(x)` for `0 ≤ c < x`. -/
theorem lot_strictMono {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hdf : StrictAntiOn df (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < df x) {x c : ℝ} (hc : 0 ≤ c)
    (hcx : c < x) : f c < f x := by
  have := lot_supergrad hf hdf hc (hc.trans hcx.le) hcx.ne
  have := hpos x (hc.trans hcx.le)
  nlinarith

/-- LS, p. 1228: with equal consumption `c₁ = c₂ = c` the lottery objective is
`ψ[u(c) − A] + (1 − ψ)u(c) = u(c) − ψA` (AKMM's `il_lottery` with `v(0) = 0`, `v(1) = A`). -/
theorem lot_objective_equal (u : ℝ → ℝ) (A c ψ : ℝ) :
    ψ * (u c - A) + (1 - ψ) * u c = u c - ψ * A := by
  have := AKMM.LaborSupply.il_lottery u (fun n ↦ n * A) 1 c ψ 1
  simp only [one_mul, zero_mul, mul_zero, sub_zero] at this
  linarith

/-- LS, p. 1228: at an interior `ψ ∈ (0, 1)`, the first-order conditions `ψu′(c₁) = ψλ`,
`(1 − ψ)u′(c₂) = (1 − ψ)λ` imply `c₁ = c₂`. -/
theorem lot_foc_equal {du : ℝ → ℝ} (hdu : StrictAntiOn du (Ici 0)) {ψ lam c₁ c₂ : ℝ}
    (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h1 : ψ * du c₁ = ψ * lam)
    (h2 : (1 - ψ) * du c₂ = (1 - ψ) * lam) : c₁ = c₂ := by
  have e1 : du c₁ = lam := mul_left_cancel₀ hψ0.ne' h1
  have e2 : du c₂ = lam := mul_left_cancel₀ (by linarith : (1 - ψ) ≠ 0) h2
  exact hdu.injOn (mem_Ici.2 hc₁) (mem_Ici.2 hc₂) (e1.trans e2.symm)

/-- LS, (29.5.2), p. 1228: every feasible lottery `(c₁, c₂, ψ)` (`ψc₁ + (1 − ψ)c₂ ≤ ψγ`,
`c₁, c₂ ≥ 0`, `ψ ∈ [0, 1]`) gives at most `u(ψγ) − ψA`, which `c₁ = c₂ = ψγ` attains: the problem
reduces to `max u(c) − ψA` subject to `c ≤ ψγ`. -/
theorem eq_29_5_2 {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) {γ A ψ c₁ c₂ : ℝ}
    (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hbud : ψ * c₁ + (1 - ψ) * c₂ ≤ ψ * γ) :
    ψ * (u c₁ - A) + (1 - ψ) * u c₂ ≤ u (ψ * γ) - ψ * A ∧
      ψ * (u (ψ * γ) - A) + (1 - ψ) * u (ψ * γ) = u (ψ * γ) - ψ * A := by
  refine ⟨?_, lot_objective_equal u A _ ψ⟩
  set c := ψ * c₁ + (1 - ψ) * c₂ with hcdef
  have hc : 0 ≤ c := by
    have : 0 ≤ 1 - ψ := by linarith
    positivity
  have j1 := lot_supergrad_le hu hdu hc₁ hc
  have j2 := lot_supergrad_le hu hdu hc₂ hc
  have hjensen : ψ * u c₁ + (1 - ψ) * u c₂ ≤ u c := by
    have : ψ * (u c + du c * (c₁ - c)) + (1 - ψ) * (u c + du c * (c₂ - c)) = u c := by
      rw [hcdef]; ring
    nlinarith
  have hmono : u c ≤ u (ψ * γ) := by
    rcases eq_or_lt_of_le hbud with h | h
    · rw [h]
    · exact (lot_strictMono hu hdu hpos hc h).le
  nlinarith

/-- The lottery objective `h(ψ) = u(γψ) − ψA` satisfies the strict supergradient inequality
`h(ψ) < h(ψ₀) + (γu′(γψ₀) − A)(ψ − ψ₀)` for `ψ ≠ ψ₀` in `[0, ∞)`. -/
theorem lot_h_supergrad {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) {γ A ψ ψ₀ : ℝ} (hγ : 0 < γ) (hψ : 0 ≤ ψ) (hψ₀ : 0 ≤ ψ₀)
    (hne : ψ ≠ ψ₀) :
    u (γ * ψ) - ψ * A < u (γ * ψ₀) - ψ₀ * A + (γ * du (γ * ψ₀) - A) * (ψ - ψ₀) := by
  have := lot_supergrad hu hdu (by positivity : 0 ≤ γ * ψ) (by positivity : 0 ≤ γ * ψ₀)
    (fun h ↦ hne (mul_left_cancel₀ hγ.ne' h))
  nlinarith

/-- LS, p. 1228, **case 1**, `A/u′(0) ≥ γ`: not working, `ψ = 0`, is strictly optimal. -/
theorem lot_case_1 {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) {γ A : ℝ} (hγ : 0 < γ)
    (hcase : γ ≤ A / du 0) {ψ : ℝ} (hψ0 : 0 < ψ) :
    u (γ * ψ) - ψ * A < u (γ * 0) - 0 * A := by
  have h0 := hpos 0 le_rfl
  have hc : γ * du (γ * 0) - A ≤ 0 := by
    rw [mul_zero]; rw [le_div_iff₀ h0] at hcase; linarith
  have := lot_h_supergrad hu hdu hγ hψ0.le le_rfl hψ0.ne' (A := A)
  nlinarith

/-- LS, p. 1229, **case 3**, `A/u′(γ) ≤ γ`: working, `ψ = 1`, is strictly optimal. -/
theorem lot_case_3 {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) {γ A : ℝ} (hγ : 0 < γ)
    (hcase : A / du γ ≤ γ) {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < 1) :
    u (γ * ψ) - ψ * A < u (γ * 1) - 1 * A := by
  have h0 := hpos γ hγ.le
  have hc : 0 ≤ γ * du (γ * 1) - A := by
    rw [mul_one]; rw [div_le_iff₀ h0] at hcase; linarith
  have := lot_h_supergrad hu hdu hγ hψ0 zero_le_one hψ1.ne (A := A)
  nlinarith

/-- LS, p. 1229, **case 2**, `A/u′(0) < γ < A/u′(γ)`: there is a unique `ψ* ∈ (0, 1)` with
`A/u′(γψ*) = γ`, and it is strictly better than every other `ψ ∈ [0, 1]`, in particular than
`ψ = 0` and `ψ = 1`: employment lotteries are welfare enhancing. -/
theorem lot_case_2 {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) (hcont : Continuous du)
    {γ A : ℝ} (hγ : 0 < γ) (hlow : A / du 0 < γ) (hhigh : γ < A / du γ) :
    ∃! ψs, 0 < ψs ∧ ψs < 1 ∧ A / du (γ * ψs) = γ ∧
      ∀ ψ, 0 ≤ ψ → ψ ≠ ψs → u (γ * ψ) - ψ * A < u (γ * ψs) - ψs * A := by
  have h0 := hpos 0 le_rfl
  have hγ0 := hpos γ hγ.le
  rw [div_lt_iff₀ h0] at hlow
  rw [lt_div_iff₀ hγ0] at hhigh
  set k : ℝ → ℝ := fun ψ ↦ γ * du (γ * ψ) with hk
  have hkc : ContinuousOn k (Icc 0 1) :=
    (continuous_const.mul (hcont.comp (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨ψs, hψI, hψs⟩ := intermediate_value_Icc' zero_le_one hkc
    (show A ∈ Icc (k 1) (k 0) from
      ⟨by simp only [hk, mul_one]; linarith, by simp only [hk, mul_zero]; linarith⟩)
  have hψ0 : 0 < ψs := by
    rcases eq_or_lt_of_le hψI.1 with h | h
    · rw [← h] at hψs; simp only [hk, mul_zero] at hψs; linarith
    · exact h
  have hψ1 : ψs < 1 := by
    rcases eq_or_lt_of_le hψI.2 with h | h
    · rw [h] at hψs; simp only [hk, mul_one] at hψs; linarith
    · exact h
  have hfoc : γ * du (γ * ψs) - A = 0 := by simp only [hk] at hψs; linarith
  have hopt : ∀ ψ, 0 ≤ ψ → ψ ≠ ψs → u (γ * ψ) - ψ * A < u (γ * ψs) - ψs * A := by
    intro ψ hψ hne
    have := lot_h_supergrad hu hdu hγ hψ hψ0.le hne (A := A)
    rw [hfoc, zero_mul, add_zero] at this
    exact this
  refine ⟨ψs, ⟨hψ0, hψ1, ?_, hopt⟩, fun ψ' ⟨h0', h1', _, hopt'⟩ ↦ ?_⟩
  · have := hpos (γ * ψs) (by positivity)
    rw [div_eq_iff this.ne']; linarith
  · by_contra hne
    have a := hopt ψ' h0'.le hne
    have b := hopt' ψs hψ0.le (Ne.symm hne)
    linarith

/-- An instance of case 2 (LS, Figure 29.5.1): `u(c) = 1 − e^{−c}`, `γ = 1`, `A = e^{−1/2}`
satisfy all hypotheses, with `ψ* = 1/2`. -/
theorem lot_case_2_example :
    (∀ x, HasDerivAt (fun c ↦ 1 - Real.exp (-c)) (Real.exp (-x)) x) ∧
      StrictAntiOn (fun c ↦ Real.exp (-c)) (Ici 0) ∧ (∀ x : ℝ, 0 ≤ x → 0 < Real.exp (-x)) ∧
      Continuous (fun c ↦ Real.exp (-c)) ∧
      Real.exp (-(1 / 2)) / Real.exp (-0) < 1 ∧ 1 < Real.exp (-(1 / 2)) / Real.exp (-1) ∧
      Real.exp (-(1 / 2)) / Real.exp (-(1 * (1 / 2))) = 1 := by
  refine ⟨fun x ↦ ?_, fun x _ y _ hxy ↦ ?_, fun x _ ↦ Real.exp_pos _,
    Real.continuous_exp.comp continuous_neg, ?_, ?_, ?_⟩
  · have := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 1
    simpa using this
  · exact Real.exp_lt_exp.2 (by linarith)
  · rw [neg_zero, Real.exp_zero, div_one]
    exact Real.exp_lt_one_iff.2 (by norm_num)
  · rw [one_lt_div (Real.exp_pos _)]
    exact Real.exp_lt_exp.2 (by norm_num)
  · rw [one_mul, div_self (Real.exp_pos _).ne']

/-- LS, p. 1231: `g(0) = 0`, `g(1) = γ` and `g″ < 0` (here: `g′` strictly decreasing on
`[0, ∞)`) imply `g′(1) < γ`. -/
theorem lot_g_slope {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) {γ : ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = γ) : dg 1 < γ := by
  have := lot_supergrad hg hdg le_rfl zero_le_one (by norm_num : (0 : ℝ) ≠ 1)
  rw [hg0, hg1] at this
  linarith

/-- The aggregate production function (29.6.2) (LS, p. 1231): `F(N) = Nγ` if `N < Z`,
`F(N) = Zg(N/Z)` if `N ≥ Z`. -/
noncomputable def lotF (Z γ : ℝ) (g : ℝ → ℝ) (N : ℝ) : ℝ := if N < Z then N * γ else Z * g (N / Z)

/-- Concavity of `g` on `[0, ∞)` from the supergradient inequality. -/
theorem lot_g_concave {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) : ConcaveOn ℝ (Ici 0) g := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hm : 0 ≤ a * x + b * y := by
    have := mem_Ici.1 hx; have := mem_Ici.1 hy; positivity
  have j1 := lot_supergrad_le hg hdg (mem_Ici.1 hx) hm
  have j2 := lot_supergrad_le hg hdg (mem_Ici.1 hy) hm
  have : a * (g (a * x + b * y) + dg (a * x + b * y) * (x - (a * x + b * y))) +
      b * (g (a * x + b * y) + dg (a * x + b * y) * (y - (a * x + b * y))) =
      g (a * x + b * y) := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  nlinarith

/-- LS, p. 1232: `F(N) = min{Nγ, Zg(N/Z)}` for `N ≥ 0`: `g(x) ≥ γx` on `[0, 1]` and
`g(x) ≤ γx` on `[1, ∞)` by concavity. -/
theorem lot_F_eq_min {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) {γ Z : ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = γ) (hZ : 0 < Z)
    {N : ℝ} (hN : 0 ≤ N) : lotF Z γ g N = min (N * γ) (Z * g (N / Z)) := by
  have hc := lot_g_concave hg hdg
  simp only [lotF]
  split_ifs with h
  · -- `x = N/Z ∈ [0, 1)`: `g(x) ≥ γx`
    have hx0 : 0 ≤ N / Z := div_nonneg hN hZ.le
    have hx1 : N / Z ≤ 1 := by rw [div_le_one hZ]; exact h.le
    have := hc.2 (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 zero_le_one)
      (by linarith : 0 ≤ 1 - N / Z) hx0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hg0, hg1] at this
    rw [min_eq_left]
    have h' : N * γ = Z * (N / Z * γ) := by field_simp
    rw [h']
    nlinarith
  · -- `x = N/Z ≥ 1`: `g(1) ≥ g(x)/x`
    have hx1 : 1 ≤ N / Z := by rw [le_div_iff₀ hZ]; linarith
    have hx0 : 0 < N / Z := by linarith
    have := hc.2 (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 hx0.le)
      (by have := one_div_le_one_div_of_le zero_lt_one hx1; rw [one_div_one] at this; linarith :
        0 ≤ 1 - 1 / (N / Z)) (by positivity : 0 ≤ 1 / (N / Z)) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, hg0] at this
    rw [one_div_mul_cancel hx0.ne', hg1] at this
    rw [min_eq_right]
    have h' : N * γ = Z * (N / Z * γ) := by field_simp
    rw [h']
    have key : g (N / Z) ≤ N / Z * γ := by
      have h2 := mul_le_mul_of_nonneg_left this hx0.le
      rwa [← mul_assoc, mul_one_div_cancel hx0.ne', one_mul] at h2
    exact mul_le_mul_of_nonneg_left key hZ.le

end LS.SearchMatchingLotteries
