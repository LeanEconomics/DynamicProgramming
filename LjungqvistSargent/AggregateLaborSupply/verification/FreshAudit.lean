import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import AKMMLaborSupply.IndivisibleLabor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Logarithmic tangent lines and log-affine maximisation

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., Chapter 31,
pp. 1315-1368: tools used throughout the chapter.

Almost every problem in §31.2-31.7 reduces to maximising `K log(a + bR) − BR` over an
interval, because utility is logarithmic and the lifetime budget is affine in career length.

* The tangent-line inequality `log x ≤ log y + (x − y)/y`, strict for `x ≠ y`
  (`basic_log_le_tangent`, `basic_log_lt_tangent`).
* Sufficiency of the first-order condition `Kb = B(a + bR̂)`: `R̂` maximises
  `K log(a + bR) − BR` over all `R` with `a + bR > 0`, strictly when `b ≠ 0`
  (`basic_logAffine_max`, `basic_logAffine_strict`).
* The two corner cases: if the derivative is `≤ 0` at a left endpoint it is the maximum to its
  right, and dually (`basic_logAffine_left_corner`, `basic_logAffine_right_corner`).
* Necessity: at an interior local maximum the first-order condition holds
  (`basic_logAffine_foc`); at a one-sided maximum the one-sided sign condition holds
  (`basic_deriv_nonpos_of_right_max`, `basic_deriv_nonneg_of_left_max`).
-/

namespace LS.AggregateLaborSupply

open Filter Topology

/-- The tangent-line inequality for the logarithm: `log x ≤ log y + (x − y)/y`. -/
theorem basic_log_le_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x ≤ Real.log y + (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have : x / y - 1 = (x - y) / y := by field_simp
  linarith

/-- The strict tangent-line inequality for the logarithm, `x ≠ y`. -/
theorem basic_log_lt_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    Real.log x < Real.log y + (x - y) / y := by
  have hne : x / y ≠ 1 := by
    intro h; exact hxy (by field_simp at h; linarith)
  have h := Real.log_lt_sub_one_of_pos (div_pos hx hy) hne
  rw [Real.log_div hx.ne' hy.ne'] at h
  have : x / y - 1 = (x - y) / y := by field_simp
  linarith

/-- The objective `K log(a + bR) − BR`. -/
noncomputable def logAffine (K a b B R : ℝ) : ℝ := K * Real.log (a + b * R) - B * R

/-- The tangent bound for the log-affine objective:
`f(R) ≤ f(R₀) + (Kb/(a + bR₀) − B)(R − R₀)`. -/
theorem basic_logAffine_tangent {K a b B R₀ R : ℝ} (hK : 0 ≤ K) (h0 : 0 < a + b * R₀)
    (h : 0 < a + b * R) :
    logAffine K a b B R ≤
      logAffine K a b B R₀ + (K * b / (a + b * R₀) - B) * (R - R₀) := by
  unfold logAffine
  have ht := mul_le_mul_of_nonneg_left (basic_log_le_tangent h h0) hK
  have : K * ((a + b * R - (a + b * R₀)) / (a + b * R₀)) =
      K * b / (a + b * R₀) * (R - R₀) := by field_simp; ring
  nlinarith

/-- **Sufficiency of the first-order condition.** If `Kb = B(a + bR̂)` with `a + bR̂ > 0`, then
`R̂` maximises `K log(a + bR) − BR` over every `R` with `a + bR > 0`. -/
theorem basic_logAffine_max {K a b B Rh : ℝ} (hK : 0 ≤ K) (h0 : 0 < a + b * Rh)
    (hfoc : K * b = B * (a + b * Rh)) {R : ℝ} (h : 0 < a + b * R) :
    logAffine K a b B R ≤ logAffine K a b B Rh := by
  have ht := basic_logAffine_tangent (B := B) hK h0 h
  have : K * b / (a + b * Rh) - B = 0 := by
    rw [hfoc]; field_simp; ring
  rw [this, zero_mul, add_zero] at ht
  exact ht

/-- The maximiser of the first-order condition is strict when `K > 0` and `b ≠ 0`. -/
theorem basic_logAffine_strict {K a b B Rh : ℝ} (hK : 0 < K) (hb : b ≠ 0) (h0 : 0 < a + b * Rh)
    (hfoc : K * b = B * (a + b * Rh)) {R : ℝ} (h : 0 < a + b * R) (hR : R ≠ Rh) :
    logAffine K a b B R < logAffine K a b B Rh := by
  unfold logAffine
  have hne : a + b * R ≠ a + b * Rh := by
    intro he; exact hR (mul_left_cancel₀ hb (by linarith))
  have ht := mul_lt_mul_of_pos_left (basic_log_lt_tangent h h0 hne) hK
  have : K * ((a + b * R - (a + b * Rh)) / (a + b * Rh)) = B * (R - Rh) := by
    field_simp
    linear_combination (R - Rh) * hfoc
  nlinarith

/-- **The left corner.** If `Kb ≤ B(a + bR₀)`, then `R₀` is the maximum over `R ≥ R₀`. -/
theorem basic_logAffine_left_corner {K a b B R₀ : ℝ} (hK : 0 ≤ K) (h0 : 0 < a + b * R₀)
    (hd : K * b ≤ B * (a + b * R₀)) {R : ℝ} (hR : R₀ ≤ R) (h : 0 < a + b * R) :
    logAffine K a b B R ≤ logAffine K a b B R₀ := by
  have ht := basic_logAffine_tangent (B := B) hK h0 h
  have : K * b / (a + b * R₀) - B ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ h0]; linarith
  nlinarith

/-- **The right corner.** If `Kb ≥ B(a + bR₁)`, then `R₁` is the maximum over `R ≤ R₁`. -/
theorem basic_logAffine_right_corner {K a b B R₁ : ℝ} (hK : 0 ≤ K) (h0 : 0 < a + b * R₁)
    (hd : B * (a + b * R₁) ≤ K * b) {R : ℝ} (hR : R ≤ R₁) (h : 0 < a + b * R) :
    logAffine K a b B R ≤ logAffine K a b B R₁ := by
  have ht := basic_logAffine_tangent (B := B) hK h0 h
  have : 0 ≤ K * b / (a + b * R₁) - B := by
    rw [sub_nonneg, le_div_iff₀ h0]; linarith
  nlinarith

/-- The derivative of the log-affine objective. -/
theorem basic_logAffine_hasDerivAt {K a b B R : ℝ} (h : 0 < a + b * R) :
    HasDerivAt (logAffine K a b B) (K * b / (a + b * R) - B) R := by
  have h1 : HasDerivAt (fun R => a + b * R) b R := by
    simpa using ((hasDerivAt_id R).const_mul b).const_add a
  have h2 := ((h1.log h.ne').const_mul K).sub ((hasDerivAt_id R).const_mul B)
  convert h2 using 1
  · funext y; simp [logAffine]
  · ring

/-- **Necessity of the first-order condition** at an interior local maximum. -/
theorem basic_logAffine_foc {K a b B Rh : ℝ} (h0 : 0 < a + b * Rh)
    (hmax : IsLocalMax (logAffine K a b B) Rh) : K * b = B * (a + b * Rh) := by
  have := hmax.hasDerivAt_eq_zero (basic_logAffine_hasDerivAt (K := K) (B := B) h0)
  field_simp at this
  linarith

/-- **A one-sided maximum on the right**: if `g′(x) = d` and `g(y) ≤ g(x)` on `(x, x + ε)`,
then `d ≤ 0`. -/
theorem basic_deriv_nonpos_of_right_max {g : ℝ → ℝ} {x d ε : ℝ} (hd : HasDerivAt g d x)
    (hε : 0 < ε) (hmax : ∀ y ∈ Set.Ioo x (x + ε), g y ≤ g x) : d ≤ 0 := by
  by_contra h
  push Not at h
  have ht : Tendsto (slope g x) (𝓝[>] x) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 hd.hasDerivWithinAt
  have h1 : ∀ᶠ y in 𝓝[>] x, 0 < slope g x y := ht.eventually (lt_mem_nhds h)
  have h2 : ∀ᶠ y in 𝓝[>] x, y ∈ Set.Ioo x (x + ε) := Ioo_mem_nhdsGT (by linarith)
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  rw [slope_def_field] at hy1
  have hyx : 0 < y - x := by linarith [hy2.1]
  have := (div_pos_iff_of_pos_right hyx).1 hy1
  linarith [hmax y hy2]

/-- **A one-sided maximum on the left**: if `g′(x) = d` and `g(y) ≤ g(x)` on `(x − ε, x)`,
then `0 ≤ d`. -/
theorem basic_deriv_nonneg_of_left_max {g : ℝ → ℝ} {x d ε : ℝ} (hd : HasDerivAt g d x)
    (hε : 0 < ε) (hmax : ∀ y ∈ Set.Ioo (x - ε) x, g y ≤ g x) : 0 ≤ d := by
  by_contra h
  push Not at h
  have ht : Tendsto (slope g x) (𝓝[<] x) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : x ∉ Set.Iio x)).1 hd.hasDerivWithinAt
  have h1 : ∀ᶠ y in 𝓝[<] x, slope g x y < 0 := ht.eventually (gt_mem_nhds h)
  have h2 : ∀ᶠ y in 𝓝[<] x, y ∈ Set.Ioo (x - ε) x := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  rw [slope_def_field] at hy1
  have hyx : y - x < 0 := by linarith [hy2.2]
  have := (div_neg_iff.1 hy1)
  rcases this with ⟨h3, _⟩ | ⟨_, h4⟩
  · linarith [hmax y hy2]
  · linarith

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Maximising `log(ATᵏ + x) − BT` with a convex earnings function

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.4.3 and §31.6.3,
pp. 1331 and 1341-1342: a tool for the Prescott tax-and-transfer economies with an
earnings-experience profile or Ben-Porath human capital.

There the agent's lifetime income is `ATᵏ + x` with `k > 1` (convex in career length `T`) plus
a lump-sum transfer `x > 0`, and the objective `g(T) = log(ATᵏ + x) − BT` is **not concave**.
Write `g′(T) = k/D(T) − B` with `D(T) = T + (x/A)T^{1−k}` (`pl_deriv`); `D` falls on
`(0, T_m]` and rises on `[T_m, ∞)`, `T_mᵏ = (k − 1)x/A` (`pl_D_strictAnti`, `pl_D_mono`). So `g`
falls, rises, falls: a critical point `T*` (`D(T*) = k/B`) is the global maximum on `[0, ∞)` iff
it beats `T = 0`, `g(0) ≤ g(T*)` (`pl_global_max`, `pl_iff`), and then automatically
`T* ≥ T_m` (`pl_branch`). At a critical point `g(T*) = log x + log(k/(k − BT*)) − BT*`
(`pl_value`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

/-- The objective `g(T) = log(ATᵏ + x) − BT`. -/
noncomputable def plG (A x B k T : ℝ) : ℝ := Real.log (A * T ^ k + x) - B * T

/-- `D(T) = T + cT^{1−k}`; with `c = x/A`, `g′(T) = k/D(T) − B`. -/
noncomputable def plD (c k T : ℝ) : ℝ := T + c * T ^ (1 - k)

/-- The turning point `T_m = ((k − 1)x/A)^{1/k}` of `D`. -/
noncomputable def plTm (A x k : ℝ) : ℝ := (x / A * (k - 1)) ^ k⁻¹

/-- `A T^{k−1} D(T) = ATᵏ + x` for `T > 0`. -/
theorem pl_mul_D {A x k T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    A * T ^ (k - 1) * plD (x / A) k T = A * T ^ k + x := by
  unfold plD
  have h1 : T ^ k = T ^ (k - 1) * T := by
    rw [← Real.rpow_add_one hT.ne']; ring_nf
  have h2 : T ^ (1 - k) = (T ^ (k - 1))⁻¹ := by
    rw [← Real.rpow_neg hT.le]; ring_nf
  have hp : 0 < T ^ (k - 1) := Real.rpow_pos_of_pos hT _
  rw [h1, h2]
  field_simp

/-- `D(T) > 0` for `T > 0` and `c ≥ 0`. -/
theorem pl_D_pos {c k T : ℝ} (hc : 0 ≤ c) (hT : 0 < T) : 0 < plD c k T := by
  unfold plD
  have := Real.rpow_pos_of_pos hT (1 - k)
  positivity

/-- **The derivative** `g′(T) = k/D(T) − B` for `T > 0`. -/
theorem pl_deriv {A x B k T : ℝ} (hA : 0 < A) (hx : 0 < x) (hT : 0 < T) :
    HasDerivAt (plG A x B k) (k / plD (x / A) k T - B) T := by
  have hp : 0 < A * T ^ k + x := by
    have := Real.rpow_pos_of_pos hT k; positivity
  have h1 : HasDerivAt (fun T => A * T ^ k + x) (A * (k * T ^ (k - 1))) T :=
    ((Real.hasDerivAt_rpow_const (Or.inl hT.ne')).const_mul A).add_const x
  have h2 := (h1.log hp.ne').sub ((hasDerivAt_id T).const_mul B)
  convert h2 using 1
  · funext y; simp [plG]
  · have hm := pl_mul_D (x := x) (k := k) hA hT
    have hD := pl_D_pos (k := k) (div_pos hx hA).le hT
    have hq : 0 < T ^ (k - 1) := Real.rpow_pos_of_pos hT _
    rw [← hm]
    field_simp

/-- The derivative of `D`. -/
theorem pl_D_deriv {c k T : ℝ} (hT : 0 < T) :
    HasDerivAt (plD c k) (1 + c * ((1 - k) * T ^ (1 - k - 1))) T := by
  have := ((Real.hasDerivAt_rpow_const (p := 1 - k) (Or.inl hT.ne')).const_mul c)
  exact (hasDerivAt_id T).add this

/-- `T_mᵏ = (k − 1)x/A`. -/
theorem pl_Tm_pow {A x k : ℝ} (hA : 0 < A) (hx : 0 < x) (hk : 1 < k) :
    plTm A x k ^ k = x / A * (k - 1) := by
  unfold plTm
  have : 0 ≤ x / A * (k - 1) := by
    have := div_pos hx hA; nlinarith
  rw [Real.rpow_inv_rpow this (by linarith)]

/-- `T_m > 0`. -/
theorem pl_Tm_pos {A x k : ℝ} (hA : 0 < A) (hx : 0 < x) (hk : 1 < k) : 0 < plTm A x k := by
  unfold plTm
  apply Real.rpow_pos_of_pos
  have := div_pos hx hA; nlinarith

/-- The sign of `D′`: `D′(T) = 1 − (k − 1)(x/A)/Tᵏ`. -/
theorem pl_D_deriv_eq {A x k T : ℝ} (hT : 0 < T) :
    1 + x / A * ((1 - k) * T ^ (1 - k - 1)) = 1 - x / A * (k - 1) / T ^ k := by
  have : T ^ (1 - k - 1) = (T ^ k)⁻¹ := by
    rw [← Real.rpow_neg hT.le]; ring_nf
  rw [this]; field_simp; ring

/-- `D` rises on `[T_m, ∞)`. -/
theorem pl_D_mono {A x k : ℝ} (hA : 0 < A) (hx : 0 < x) (hk : 1 < k) :
    MonotoneOn (plD (x / A) k) (Ici (plTm A x k)) := by
  have hTm := pl_Tm_pos hA hx hk
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun T hT => (pl_D_deriv (c := x / A) (k := k)
      (hTm.trans_le hT)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun T hT => (pl_D_deriv (c := x / A) (k := k)
      (hTm.trans hT)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro T hT
    have hT0 : 0 < T := hTm.trans hT
    rw [(pl_D_deriv hT0).deriv, pl_D_deriv_eq hT0]
    have hpow : x / A * (k - 1) ≤ T ^ k := by
      rw [← pl_Tm_pow hA hx hk]
      exact Real.rpow_le_rpow hTm.le hT.le (by linarith)
    have hTk : 0 < T ^ k := Real.rpow_pos_of_pos hT0 k
    rw [sub_nonneg, div_le_one hTk]
    exact hpow

/-- `D` falls strictly on `(0, T_m]`. -/
theorem pl_D_strictAnti {A x k : ℝ} (hA : 0 < A) (hx : 0 < x) (hk : 1 < k) :
    StrictAntiOn (plD (x / A) k) (Ioc 0 (plTm A x k)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun T hT => (pl_D_deriv (c := x / A) (k := k) hT.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    intro T hT
    have hT0 : 0 < T := hT.1
    rw [(pl_D_deriv hT0).deriv, pl_D_deriv_eq hT0]
    have hpow : T ^ k < x / A * (k - 1) := by
      rw [← pl_Tm_pow hA hx hk]
      exact Real.rpow_lt_rpow hT0.le hT.2 (by linarith)
    have hTk : 0 < T ^ k := Real.rpow_pos_of_pos hT0 k
    rw [sub_neg, one_lt_div hTk]
    exact hpow

/-- `g` is continuous on `[0, ∞)`. -/
theorem pl_G_continuousOn {A x B k : ℝ} (hA : 0 < A) (hx : 0 < x) (hk : 1 < k) :
    ContinuousOn (plG A x B k) (Ici 0) := by
  have hc : Continuous fun T : ℝ => A * T ^ k + x :=
    ((Real.continuous_rpow_const (by linarith)).const_smul A).add continuous_const
  intro T hT
  have hp : 0 < A * T ^ k + x := by
    have := Real.rpow_nonneg (mem_Ici.1 hT) k; positivity
  exact (((hc.continuousAt).log hp.ne').sub
    (continuousAt_const.mul continuousAt_id)).continuousWithinAt

/-- `g` rises on `[a, b]` (`0 ≤ a`) where `D ≤ k/B`. -/
theorem pl_G_mono_of {A x B k a b : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hk : 1 < k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hD : ∀ t ∈ Ioo a b, plD (x / A) k t ≤ k / B) :
    plG A x B k a ≤ plG A x B k b := by
  have hmono : MonotoneOn (plG A x B k) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (pl_G_continuousOn hA hx hk).mono fun t ht => mem_Ici.2 (ha.trans ht.1)
    · rw [interior_Icc]
      exact fun t ht => (pl_deriv (B := B) (k := k) hA hx
        (ha.trans_lt ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := ha.trans_lt ht.1
      rw [(pl_deriv hA hx ht0).deriv, sub_nonneg,
        le_div_iff₀ (pl_D_pos (div_pos hx hA).le ht0)]
      have := hD t ht
      rw [le_div_iff₀ hB] at this
      linarith
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- `g` falls on `[a, b]` (`0 ≤ a`) where `D ≥ k/B`. -/
theorem pl_G_anti_of {A x B k a b : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hk : 1 < k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hD : ∀ t ∈ Ioo a b, k / B ≤ plD (x / A) k t) :
    plG A x B k b ≤ plG A x B k a := by
  have hanti : AntitoneOn (plG A x B k) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (pl_G_continuousOn hA hx hk).mono fun t ht => mem_Ici.2 (ha.trans ht.1)
    · rw [interior_Icc]
      exact fun t ht => (pl_deriv (B := B) (k := k) hA hx
        (ha.trans_lt ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := ha.trans_lt ht.1
      rw [(pl_deriv hA hx ht0).deriv, sub_nonpos,
        div_le_iff₀ (pl_D_pos (div_pos hx hA).le ht0)]
      have := hD t ht
      rw [div_le_iff₀ hB] at this
      linarith
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- `g` falls strictly on `[a, b]` (`0 ≤ a < b`) where `D > k/B`. -/
theorem pl_G_strictAnti_of {A x B k a b : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B)
    (hk : 1 < k) (ha : 0 ≤ a) (hab : a < b) (hD : ∀ t ∈ Ioo a b, k / B < plD (x / A) k t) :
    plG A x B k b < plG A x B k a := by
  have hanti : StrictAntiOn (plG A x B k) (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (pl_G_continuousOn hA hx hk).mono fun t ht => mem_Ici.2 (ha.trans ht.1)
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := ha.trans_lt ht.1
      rw [(pl_deriv hA hx ht0).deriv, sub_neg,
        div_lt_iff₀ (pl_D_pos (div_pos hx hA).le ht0)]
      have := hD t ht
      rw [div_lt_iff₀ hB] at this
      linarith
  exact hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- The first-order condition in the book's form: `D(T*) = k/B` iff
`kA T*^{k−1} = B(AT*ᵏ + x)`. -/
theorem pl_foc_iff {A x B k Ts : ℝ} (hA : 0 < A) (hB : 0 < B) (hTs : 0 < Ts) :
    plD (x / A) k Ts = k / B ↔ k * A * Ts ^ (k - 1) = B * (A * Ts ^ k + x) := by
  have hm := pl_mul_D (x := x) (k := k) hA hTs
  have hq : 0 < Ts ^ (k - 1) := Real.rpow_pos_of_pos hTs _
  rw [← hm, eq_div_iff hB.ne']
  constructor
  · intro h; linear_combination (-(A * Ts ^ (k - 1))) * h
  · intro h
    have h2 : A * Ts ^ (k - 1) * (plD (x / A) k Ts * B) = A * Ts ^ (k - 1) * k := by
      linarith
    have := mul_left_cancel₀ (mul_pos hA hq).ne' h2
    linarith

/-- **The critical point beats every career length iff it beats `T = 0`.** Let `k > 1` and
`T* ≥ T_m` with `D(T*) = k/B`. If `g(0) ≤ g(T*)`, then `g(T) ≤ g(T*)` for every `T ≥ 0`. -/
theorem pl_global_max {A x B k Ts : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hk : 1 < k)
    (hTm : plTm A x k ≤ Ts) (hfoc : plD (x / A) k Ts = k / B)
    (h0 : plG A x B k 0 ≤ plG A x B k Ts) {T : ℝ} (hT : 0 ≤ T) :
    plG A x B k T ≤ plG A x B k Ts := by
  have hTm0 := pl_Tm_pos hA hx hk
  have hmono := pl_D_mono hA hx hk
  have hanti := pl_D_strictAnti hA hx hk
  -- on `[T_m, T*]` the objective rises
  have hmid : ∀ T, plTm A x k ≤ T → T ≤ Ts → plG A x B k T ≤ plG A x B k Ts := by
    intro T h1 h2
    refine pl_G_mono_of hA hx hB hk (hTm0.le.trans h1) h2 fun t ht => ?_
    rw [← hfoc]
    exact hmono (mem_Ici.2 (h1.trans ht.1.le)) (mem_Ici.2 hTm) ht.2.le
  rcases le_total Ts T with h | h
  · -- beyond `T*` it falls
    refine pl_G_anti_of hA hx hB hk (hTm0.le.trans hTm) h fun t ht => ?_
    rw [← hfoc]
    exact hmono (mem_Ici.2 hTm) (mem_Ici.2 (hTm.trans ht.1.le)) ht.1.le
  rcases le_or_gt (plTm A x k) T with h' | h'
  · exact hmid T h' h
  rcases hT.eq_or_lt with h0' | hT0
  · rw [← h0']; exact h0
  rcases le_or_gt (k / B) (plD (x / A) k T) with hD | hD
  · -- `D ≥ k/B` on `(0, T]`: `g(T) ≤ g(0)`
    have := pl_G_anti_of hA hx hB hk le_rfl hT fun t ht =>
      hD.trans (hanti.antitoneOn ⟨ht.1, ht.2.le.trans h'.le⟩ ⟨hT0, h'.le⟩ ht.2.le)
    exact this.trans h0
  · -- `D < k/B` on `[T, T_m]`: `g(T) ≤ g(T_m)`
    have := pl_G_mono_of hA hx hB hk hT h'.le fun t ht =>
      ((hanti.antitoneOn ⟨hT0, h'.le⟩ ⟨hT0.trans ht.1, ht.2.le⟩ ht.1.le).trans hD.le)
    exact this.trans (hmid _ le_rfl hTm)

/-- **A critical point that beats `T = 0` lies on the falling branch**, `T* ≥ T_m`. -/
theorem pl_branch {A x B k Ts : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hk : 1 < k)
    (hTs : 0 < Ts) (hfoc : plD (x / A) k Ts = k / B)
    (h0 : plG A x B k 0 ≤ plG A x B k Ts) : plTm A x k ≤ Ts := by
  by_contra hlt
  push Not at hlt
  have hanti := pl_D_strictAnti hA hx hk
  have := pl_G_strictAnti_of hA hx hB hk le_rfl hTs fun t ht => by
    rw [← hfoc]
    exact hanti ⟨ht.1, ht.2.le.trans hlt.le⟩ ⟨hTs, hlt.le⟩ ht.2
  linarith

/-- **Characterisation.** For a critical point `T* > 0` and any `U ≥ T*`, `T*` maximises `g`
on `[0, U]` iff `g(0) ≤ g(T*)`. -/
theorem pl_iff {A x B k Ts U : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hk : 1 < k)
    (hTs : 0 < Ts) (hU : Ts ≤ U) (hfoc : plD (x / A) k Ts = k / B) :
    (∀ T ∈ Icc 0 U, plG A x B k T ≤ plG A x B k Ts) ↔ plG A x B k 0 ≤ plG A x B k Ts := by
  refine ⟨fun h => h 0 ⟨le_rfl, hTs.le.trans hU⟩, fun h0 T hT => ?_⟩
  exact pl_global_max hA hx hB hk (pl_branch hA hx hB hk hTs hfoc h0) hfoc h0 hT.1

/-- **The value at a critical point**: `AT*ᵏ + x = kx/(k − BT*)` with `BT* < k`, so
`g(T*) = log x + log(k/(k − BT*)) − BT*`. -/
theorem pl_value {A x B k Ts : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hTs : 0 < Ts)
    (hfoc : plD (x / A) k Ts = k / B) :
    B * Ts < k ∧ A * Ts ^ k + x = k * x / (k - B * Ts) ∧
      plG A x B k Ts = Real.log x + Real.log (k / (k - B * Ts)) - B * Ts := by
  have hf := (pl_foc_iff hA hB hTs).1 hfoc
  have hTk : Ts ^ k = Ts ^ (k - 1) * Ts := by
    rw [← Real.rpow_add_one hTs.ne']; ring_nf
  have hq : 0 < Ts ^ (k - 1) := Real.rpow_pos_of_pos hTs _
  -- `k(ATᵏ) = BT(ATᵏ + x)`
  have h1 : k * (A * Ts ^ k) = B * Ts * (A * Ts ^ k + x) := by
    linear_combination Ts * hf + k * A * hTk
  have hP : 0 < A * Ts ^ k := by rw [hTk]; positivity
  have hkpos : 0 < k := by
    have := pl_D_pos (k := k) (div_pos hx hA).le hTs
    rw [hfoc] at this
    exact (div_pos_iff_of_pos_right hB).1 this
  have hlt : B * Ts < k := by
    by_contra hc
    push Not at hc
    nlinarith
  have hk' : 0 < k - B * Ts := by linarith
  have h2 : A * Ts ^ k + x = k * x / (k - B * Ts) := by
    rw [eq_div_iff hk'.ne']; linarith
  refine ⟨hlt, h2, ?_⟩
  unfold plG
  rw [h2, show k * x / (k - B * Ts) = x * (k / (k - B * Ts)) by ring,
    Real.log_mul hx.ne' (div_pos hkpos hk').ne']

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Equivalent allocations in continuous time

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.2, pp. 1317-1321.

An agent lives on `[0, 1]`, maximises `∫₀¹ e^{−ρt}[u(c_t) − Bn_t] dt` with `n_t ∈ {0, 1}`, and
saves at `r = ρ`. **We follow the book's own logic without Pontryagin's principle**: the costate
argument (31.2.3)-(31.2.5) only serves to show that consumption is constant, and we replace it
by a supergradient (Jensen) inequality.

* (31.2.9): integrating `ȧ = ra + wn − c` with `a₀ = 0` gives
  `e^{−r}a₁ = ∫₀¹ e^{−rt}(wn_t − c_t) dt`, so `a₁ ≥ 0` is the present-value budget
  (`eq_31_2_9`).
* Jensen: if `μ` is a supergradient of `u` at `c̄`, every consumption path is dominated,
  `∫e^{−ρt}u(c_t) ≤ Du(c̄) + μ(∫e^{−ρt}c_t − c̄D)`, `D = ∫₀¹e^{−ρt}dt` (`ct_agent_bound`),
  strictly if `c_t ≠ c̄` on a set of positive measure and the inequality is strict off `c̄`
  (`ct_constant_consumption`): optimal consumption is constant, as (31.2.4a)-(31.2.5) assert.
  A concave differentiable `u` has the supergradient `u′(c̄)` (`ct_supergrad`).
* **(31.2.6), the three cases.** With `c̄ = wψ̄` and the Kuhn-Tucker condition
  `(μw − B)(ψ − ψ̄) ≤ 0` for `ψ ∈ [0, 1]`, every feasible plan is worth at most
  `D[u(c̄) − Bψ̄]` (`eq_31_2_6`), and `c ≡ c̄` with any labour path of present value `ψ̄D` attains
  it (`ct_attain`): the agent is indifferent about timing. Such paths exist, e.g. a career
  `[0, s]` (`ct_exists_career`). The cases: never work (`ct_case_1`), the interior case with
  `u′(c̄) = B/w`, (31.2.7) (`eq_31_2_7`), always work (`ct_case_3`).
* (31.2.8): with `u = log`, `c̄ = w/B` (`eq_31_2_8`); with `ρ = 0`, (31.2.10)-(31.2.11): the
  career length is `T = c̄/w = 1/B` (`eq_31_2_10`, `eq_31_2_11`).
* §31.2.2, lotteries: a planner over a continuum of agents (any probability space) with the
  aggregate budget (31.2.13) attains at most the same value (`eq_31_2_12`); with lotteries the
  flow utility is `u(c̄) − Bψ_t` (`eq_31_2_14`, AKMM's `il_lottery`), and both lottery designs of
  footnote 3 give the expected disutility `Bψ̄D` (`ct_fn3_designs`). Hence the allocations and
  expected utilities of the two economies coincide (`ct_equivalence`).
-/

namespace LS.AggregateLaborSupply

open MeasureTheory Set Filter Topology intervalIntegral

/-- The discounted length of life `D = ∫₀¹ e^{−ρt} dt`. -/
noncomputable def ctD (ρ : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t)

theorem ct_exp_intervalIntegrable (ρ a b : ℝ) :
    IntervalIntegrable (fun t => Real.exp (-ρ * t)) volume a b :=
  (by fun_prop : Continuous fun t : ℝ => Real.exp (-ρ * t)).intervalIntegrable a b

/-- `D > 0`. -/
theorem ct_D_pos (ρ : ℝ) : 0 < ctD ρ :=
  intervalIntegral_pos_of_pos_on (ct_exp_intervalIntegrable ρ 0 1)
    (fun _ _ => Real.exp_pos _) zero_lt_one

/-- With no discounting `D = 1`. -/
theorem ct_D_zero : ctD 0 = 1 := by simp [ctD]

/-- A concave function with derivative `μ` at `c` has the supergradient `μ` there:
`u(x) ≤ u(c) + μ(x − c)`. -/
theorem ct_supergrad {u : ℝ → ℝ} {S : Set ℝ} {c μ : ℝ} (hu : ConcaveOn ℝ S u) (hc : c ∈ S)
    (hd : HasDerivAt u μ c) {x : ℝ} (hx : x ∈ S) : u x ≤ u c + μ * (x - c) := by
  rcases lt_trichotomy x c with h | h | h
  · have := hu.le_slope_of_hasDerivAt hx hc h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := hu.slope_le_of_hasDerivAt hc hx h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

/-- **(31.2.9)**, LS p. 1319: integrating the budget constraint (31.2.2) `ȧ = ra + wn − c` from
`a₀ = 0` gives `e^{−r}a₁ = ∫₀¹ e^{−rt}(wn_t − c_t) dt`. -/
theorem eq_31_2_9 {a c n : ℝ → ℝ} {r w : ℝ} (ha0 : a 0 = 0)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a (r * a t + w * n t - c t) t)
    (hi : IntervalIntegrable (fun t => Real.exp (-r * t) * (w * n t - c t)) volume 0 1) :
    Real.exp (-r) * a 1 = ∫ t in (0 : ℝ)..1, Real.exp (-r * t) * (w * n t - c t) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => Real.exp (-r * t) * a t)
      (Real.exp (-r * t) * (w * n t - c t)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have he : HasDerivAt (fun t => Real.exp (-r * t)) (Real.exp (-r * t) * (-r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r)).exp
    convert he.mul (ha t ht) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hd hi]
  simp [ha0]

/-- (31.2.9) as a no-Ponzi condition: `a₁ ≥ 0` iff `∫₀¹ e^{−rt}c_t dt ≤ w∫₀¹ e^{−rt}n_t dt`. -/
theorem ct_terminal_iff {a c n : ℝ → ℝ} {r w : ℝ} (ha0 : a 0 = 0)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a (r * a t + w * n t - c t) t)
    (hin : IntervalIntegrable (fun t => Real.exp (-r * t) * n t) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-r * t) * c t) volume 0 1) :
    0 ≤ a 1 ↔ ∫ t in (0 : ℝ)..1, Real.exp (-r * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-r * t) * n t := by
  have hi : IntervalIntegrable (fun t => Real.exp (-r * t) * (w * n t - c t)) volume 0 1 := by
    have := (hin.const_mul w).sub hic
    refine this.congr ?_
    exact fun _ _ => by ring
  have h := eq_31_2_9 ha0 ha hi
  have hsplit : ∫ t in (0 : ℝ)..1, Real.exp (-r * t) * (w * n t - c t) =
      w * (∫ t in (0 : ℝ)..1, Real.exp (-r * t) * n t) -
        ∫ t in (0 : ℝ)..1, Real.exp (-r * t) * c t := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hin.const_mul w) hic]
    congr 1; funext t; ring
  rw [hsplit] at h
  have he := Real.exp_pos (-r)
  constructor
  · intro h1; nlinarith
  · intro h1
    by_contra h2
    push Not at h2
    nlinarith

/-- **Jensen's inequality by a supergradient**, LS p. 1318: if `μ` is a supergradient of `u` at
`c̄` on a set `S` containing the consumption path, then
`∫₀¹ e^{−ρt}u(c_t) dt ≤ Du(c̄) + μ(∫₀¹ e^{−ρt}c_t dt − c̄D)`. -/
theorem ct_agent_bound {u c : ℝ → ℝ} {S : Set ℝ} {ρ cb μ : ℝ}
    (hsup : ∀ x ∈ S, u x ≤ u cb + μ * (x - cb)) (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c t) ≤
      ctD ρ * u cb + μ * ((∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t) - cb * ctD ρ) := by
  have hD := ct_exp_intervalIntegrable ρ 0 1
  have key := integral_mono_on zero_le_one hiu ((hD.const_mul (u cb - μ * cb)).add
      (hic.const_mul μ)) fun t ht => by
    have h1 := mul_le_mul_of_nonneg_left (hsup (c t) (hS t ht)) (Real.exp_pos (-ρ * t)).le
    linarith
  rw [intervalIntegral.integral_add (hD.const_mul _) (hic.const_mul μ),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at key
  unfold ctD
  linarith

/-- **Constant consumption is strictly better** (LS pp. 1318 and 1320, from (31.2.4a) and
(31.2.5) with `r = ρ`): if the supergradient inequality is strict off `c̄` and `c_t ≠ c̄` on a
subset of `(0, 1]` of positive measure, the inequality of `ct_agent_bound` is strict. -/
theorem ct_constant_consumption {u c : ℝ → ℝ} {S : Set ℝ} {ρ cb μ : ℝ}
    (hsup : ∀ x ∈ S, x ≠ cb → u x < u cb + μ * (x - cb)) (hcb : cb ∈ S)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hpos : 0 < volume {t ∈ Ioc (0 : ℝ) 1 | c t ≠ cb}) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c t) <
      ctD ρ * u cb + μ * ((∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t) - cb * ctD ρ) := by
  have hD := ct_exp_intervalIntegrable ρ 0 1
  have hsup' : ∀ x ∈ S, u x ≤ u cb + μ * (x - cb) := fun x hx => by
    rcases eq_or_ne x cb with h | h
    · subst h; simp
    · exact (hsup x hx h).le
  set f : ℝ → ℝ := fun t => Real.exp (-ρ * t) * (u cb + μ * (c t - cb)) -
    Real.exp (-ρ * t) * u (c t) with hf
  have hgi : IntervalIntegrable (fun t => Real.exp (-ρ * t) * (u cb + μ * (c t - cb)))
      volume 0 1 := by
    refine ((hD.const_mul (u cb - μ * cb)).add (hic.const_mul μ)).congr ?_
    exact fun _ _ => by ring
  have hfi : IntervalIntegrable f volume 0 1 := hgi.sub hiu
  have hnn : 0 ≤ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] f := by
    rw [uIoc_of_le zero_le_one]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have := mul_le_mul_of_nonneg_left (hsup' (c t) (hS t (Ioc_subset_Icc_self ht)))
      (Real.exp_pos (-ρ * t)).le
    simp only [hf, Pi.zero_apply]
    linarith
  have hsub : {t ∈ Ioc (0 : ℝ) 1 | c t ≠ cb} ⊆ Function.support f ∩ Ioc 0 1 := by
    intro t ⟨ht, hne⟩
    refine ⟨?_, ht⟩
    have := mul_lt_mul_of_pos_left (hsup (c t) (hS t (Ioc_subset_Icc_self ht)) hne)
      (Real.exp_pos (-ρ * t))
    simp only [Function.mem_support, hf]
    linarith
  have hint : 0 < ∫ t in (0 : ℝ)..1, f t :=
    (integral_pos_iff_support_of_nonneg_ae' hnn hfi).2
      ⟨zero_lt_one, hpos.trans_le (measure_mono hsub)⟩
  have hsplit : ∫ t in (0 : ℝ)..1, f t =
      (ctD ρ * u cb + μ * ((∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t) - cb * ctD ρ)) -
        ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c t) := by
    rw [intervalIntegral.integral_sub hgi hiu]
    have : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u cb + μ * (c t - cb)) =
        ∫ t in (0 : ℝ)..1, ((u cb - μ * cb) * Real.exp (-ρ * t) +
          μ * (Real.exp (-ρ * t) * c t)) := by
      congr 1; funext t; ring
    rw [this, intervalIntegral.integral_add (hD.const_mul _) (hic.const_mul μ),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    unfold ctD; ring
  linarith

/-- The Kuhn-Tucker algebra shared by the agent's and the planner's problems: from
`U ≤ Du(c̄) + μ(C − c̄D) − BN`, `C ≤ wN`, `0 ≤ N ≤ D`, `c̄ = wψ̄`, `μ ≥ 0` and
`(μw − B)(ψ − ψ̄) ≤ 0` on `[0, 1]`, `U ≤ D[u(c̄) − Bψ̄]`. -/
theorem ct_kkt_algebra {U C N D ucb cb ψb μ w B : ℝ} (hD : 0 < D) (hμ : 0 ≤ μ)
    (hcb : cb = w * ψb) (hkkt : ∀ ψ ∈ Icc (0 : ℝ) 1, (μ * w - B) * (ψ - ψb) ≤ 0)
    (hU : U ≤ D * ucb + μ * (C - cb * D) - B * N) (hC : C ≤ w * N) (hN0 : 0 ≤ N)
    (hN1 : N ≤ D) : U ≤ D * (ucb - B * ψb) := by
  have h := hkkt (N / D) ⟨div_nonneg hN0 hD.le, (div_le_one hD).2 hN1⟩
  have h2 : (μ * w - B) * (N - ψb * D) ≤ 0 := by
    have : (μ * w - B) * (N - ψb * D) = D * ((μ * w - B) * (N / D - ψb)) := by
      field_simp
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hD.le h
  have h3 : μ * C ≤ μ * (w * N) := mul_le_mul_of_nonneg_left hC hμ
  subst hcb
  nlinarith

/-- The discounted labour `N = ∫₀¹ e^{−ρt}n_t dt` lies in `[0, D]` when `n_t ∈ [0, 1]`. -/
theorem ct_N_bounds {n : ℝ → ℝ} {ρ : ℝ} (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1) :
    0 ≤ ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t ≤ ctD ρ := by
  constructor
  · exact integral_nonneg zero_le_one fun t ht =>
      mul_nonneg (Real.exp_pos _).le (hn t ht).1
  · exact integral_mono_on zero_le_one hin (ct_exp_intervalIntegrable ρ 0 1) fun t ht => by
      have := mul_le_mul_of_nonneg_left (hn t ht).2 (Real.exp_pos (-ρ * t)).le
      linarith

/-- The objective splits as `∫e^{−ρt}u(c_t) − B∫e^{−ρt}n_t`. -/
theorem ct_objective_split {u c n : ℝ → ℝ} {ρ B : ℝ}
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c t) - B * n t) =
      (∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c t)) -
        B * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hiu (hin.const_mul B)]
  congr 1; funext t; ring

/-- **(31.2.6)**, LS pp. 1318-1319: **the agent's problem and its three cases.** Let `r = ρ`,
`c̄ = wψ̄` with `ψ̄ ∈ [0, 1]`, let `μ ≥ 0` be a supergradient of `u` at `c̄` on `S`, and let
`(μw − B)(ψ − ψ̄) ≤ 0` for every `ψ ∈ [0, 1]` (case 1: `ψ̄ = 0`, `μw ≤ B`; case 2:
`μw = B`; case 3: `ψ̄ = 1`, `μw ≥ B`). Then every plan with `c_t ∈ S`, `n_t ∈ [0, 1]`
(in particular `n_t ∈ {0, 1}`) and the present-value budget (31.2.9) is worth at most
`D[u(c̄) − Bψ̄]`. -/
theorem eq_31_2_6 {u c n : ℝ → ℝ} {S : Set ℝ} {ρ w B cb ψb μ : ℝ} (hμ : 0 ≤ μ)
    (hcb : cb = w * ψb) (hsup : ∀ x ∈ S, u x ≤ u cb + μ * (x - cb))
    (hkkt : ∀ ψ ∈ Icc (0 : ℝ) 1, (μ * w - B) * (ψ - ψb) ≤ 0)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S) (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hbud : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c t) - B * n t) ≤
      ctD ρ * (u cb - B * ψb) := by
  rw [ct_objective_split hiu hin]
  have h1 := ct_agent_bound hsup hS hiu hic
  have hN := ct_N_bounds hn hin
  exact ct_kkt_algebra (ct_D_pos ρ) hμ hcb hkkt (by linarith) hbud hN.1 hN.2

/-- **Attainment and indifference about timing** (LS p. 1319): constant consumption `c̄` with
any labour path of discounted value `ψ̄D` meets the budget (31.2.9) with equality and is worth
exactly `D[u(c̄) − Bψ̄]`, whatever the timing. -/
theorem ct_attain {u n : ℝ → ℝ} {ρ w B cb ψb : ℝ} (hcb : cb = w * ψb)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hN : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t = ψb * ctD ρ) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * cb =
        w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u cb - B * n t) = ctD ρ * (u cb - B * ψb) := by
  have hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u cb) volume 0 1 :=
    (ct_exp_intervalIntegrable ρ 0 1).mul_const _
  have hc : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * cb = cb * ctD ρ := by
    rw [intervalIntegral.integral_mul_const]; unfold ctD; ring
  refine ⟨by rw [hc, hN, hcb]; ring, ?_⟩
  rw [ct_objective_split (c := fun _ => cb) hiu hin, hN, intervalIntegral.integral_mul_const]
  unfold ctD; ring

/-- **Many careers finance `c̄`** (LS p. 1319): for every `ψ̄ ∈ [0, 1]` there is a career
`[0, s]`, i.e. `n = 1_{(0, s]} ∈ {0, 1}`, with discounted labour `ψ̄D`. -/
theorem ct_exists_career (ρ : ℝ) {ψb : ℝ} (h0 : 0 ≤ ψb) (h1 : ψb ≤ 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1,
      Real.exp (-ρ * t) * (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t = ψb * ctD ρ := by
  set F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, Real.exp (-ρ * t) with hF
  have hcont : Continuous F :=
    continuous_primitive (fun a b => ct_exp_intervalIntegrable ρ a b) 0
  have hD := ct_D_pos ρ
  have hmem : ψb * ctD ρ ∈ Icc (F 0) (F 1) := by
    have e0 : F 0 = 0 := integral_same
    have e1 : F 1 = ctD ρ := rfl
    rw [e0, e1]
    exact ⟨by positivity, by nlinarith⟩
  obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
  refine ⟨s, hs, ?_⟩
  have hind : (fun t => Real.exp (-ρ * t) * (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t) =
      (Ioc 0 s).indicator (fun t => Real.exp (-ρ * t)) := by
    funext t
    by_cases ht : t ∈ Ioc 0 s <;> simp [ht]
  rw [hind, integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 (Ioc_subset_Ioc_right hs.2), ← integral_of_le hs.1]
  exact hFs

/-- **Case 1 of (31.2.6)** (LS p. 1318): if `u` has a supergradient `μ` at `0` with
`μw ≤ B`, never working and never consuming is optimal. -/
theorem ct_case_1 {u c n : ℝ → ℝ} {S : Set ℝ} {ρ w B μ : ℝ} (hμ : 0 ≤ μ)
    (hsup : ∀ x ∈ S, u x ≤ u 0 + μ * (x - 0)) (hcase : μ * w ≤ B)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S) (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hbud : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c t) - B * n t) ≤ ctD ρ * u 0 := by
  have := eq_31_2_6 (B := B) (ψb := 0) hμ (by ring) hsup
    (fun ψ hψ => mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hψ.1]))
    hS hn hiu hic hin hbud
  simpa using this

/-- **Case 3 of (31.2.6)** (LS p. 1318): if `u` has a supergradient `μ` at `w` with
`μw ≥ B`, always working and consuming `w` is optimal. -/
theorem ct_case_3 {u c n : ℝ → ℝ} {S : Set ℝ} {ρ w B μ : ℝ} (hμ : 0 ≤ μ)
    (hsup : ∀ x ∈ S, u x ≤ u w + μ * (x - w)) (hcase : B ≤ μ * w)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S) (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hbud : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c t) - B * n t) ≤ ctD ρ * (u w - B) := by
  have := eq_31_2_6 (B := B) (ψb := 1) (cb := w) hμ (by ring) hsup
    (fun ψ hψ => mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hψ.2]))
    hS hn hiu hic hin hbud
  simpa using this

/-- **(31.2.7)**, LS p. 1319, case 2: with `u` concave on `S`, differentiable at `c̄ ∈ S`,
`u′(c̄) = B/w > 0` and `c̄/w ∈ [0, 1]`, every feasible plan is worth at most
`D[u(c̄) − Bc̄/w]`, the value of consuming `c̄` throughout. -/
theorem eq_31_2_7 {u c n : ℝ → ℝ} {S : Set ℝ} {ρ w B cb : ℝ} (hw : 0 < w) (hB : 0 < B)
    (hu : ConcaveOn ℝ S u) (hcbS : cb ∈ S) (hd : HasDerivAt u (B / w) cb)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S) (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hbud : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c t) - B * n t) ≤
      ctD ρ * (u cb - B * (cb / w)) := by
  refine eq_31_2_6 (div_pos hB hw).le (by field_simp) (fun x hx => ct_supergrad hu hcbS hd hx)
    (fun ψ _ => ?_) hS hn hiu hic hin hbud
  have : B / w * w - B = 0 := by field_simp; ring
  rw [this, zero_mul]

/-- **(31.2.8)**, LS p. 1319: with `u = log`, the interior consumption is `c̄ = w/B`:
`log′(w/B) = B/w`, and when `B ≥ 1` every feasible plan with positive consumption is worth at
most `D[log(w/B) − 1]`. -/
theorem eq_31_2_8 {c n : ℝ → ℝ} {ρ w B : ℝ} (hw : 0 < w) (hB : 0 < B)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, 0 < c t) (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * Real.log (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hbud : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t) :
    HasDerivAt Real.log (B / w) (w / B) ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (Real.log (c t) - B * n t) ≤
        ctD ρ * (Real.log (w / B) - 1) := by
  have hd : HasDerivAt Real.log (B / w) (w / B) := by
    have := Real.hasDerivAt_log (div_pos hw hB).ne'
    rwa [inv_div] at this
  refine ⟨hd, ?_⟩
  have := eq_31_2_7 hw hB strictConcaveOn_log_Ioi.concaveOn (mem_Ioi.2 (div_pos hw hB)) hd
    (fun t ht => mem_Ioi.2 (hc t ht)) hn hiu hic hin hbud
  have h1 : B * (w / B / w) = 1 := by field_simp
  rwa [h1] at this

/-- **(31.2.10)**, LS p. 1320: with no discounting, the career length financing `c̄`
satisfies `T = ∫₀¹ n_t dt = c̄/w`. -/
theorem eq_31_2_10 {n : ℝ → ℝ} {w cb : ℝ} (hw : 0 < w)
    (hbud : w * ∫ t in (0 : ℝ)..1, n t = ∫ _ in (0 : ℝ)..1, cb) :
    ∫ t in (0 : ℝ)..1, n t = cb / w := by
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hbud
  rw [eq_div_iff hw.ne']; linarith

/-- **(31.2.11)**, LS p. 1320: with log utility and no discounting the interior career length
is `T = 1/B`, which lies in `[0, 1]` iff `B ≥ 1`. -/
theorem eq_31_2_11 {n : ℝ → ℝ} {w B : ℝ} (hw : 0 < w) (hB : 0 < B)
    (hbud : w * ∫ t in (0 : ℝ)..1, n t = ∫ _ in (0 : ℝ)..1, w / B) :
    ∫ t in (0 : ℝ)..1, n t = 1 / B ∧ (1 / B ≤ 1 ↔ 1 ≤ B) := by
  refine ⟨?_, by rw [div_le_one hB]⟩
  rw [eq_31_2_10 hw hbud]; field_simp

/-- **(31.2.14)**, LS p. 1321: with constant consumption `c̄` and a lottery that sends an agent
to work with probability `ψ_t`, the expected flow utility is `u(c̄) − Bψ_t` (AKMM's
`il_lottery` with `v(0) = 0`, `v(1) = 1`). -/
theorem eq_31_2_14 (u : ℝ → ℝ) (B cb ψt : ℝ) :
    ψt * (u cb - B * 1) + (1 - ψt) * (u cb - B * 0) = u cb - B * ψt := by
  have := AKMM.LaborSupply.il_lottery u id B cb ψt 1
  simp only [id] at this
  rw [this]; ring

/-- **(31.2.12)-(31.2.13)**, LS p. 1320: **the lottery planner can do no better.** Agents are
indexed by a probability space `(Ω, P)` (LS's `j ∈ [0, 1]`), each with consumption `c_{jt} ∈ S`
and work `n_{jt} ∈ [0, 1]`, subject only to the aggregate present-value budget (31.2.13).
Under the hypotheses of (31.2.6) the planner's objective (31.2.12) is at most `D[u(c̄) − Bψ̄]`. -/
theorem eq_31_2_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ → ℝ} {c n : Ω → ℝ → ℝ} {S : Set ℝ} {ρ w B cb ψb μ : ℝ} (hμ : 0 ≤ μ)
    (hcb : cb = w * ψb) (hsup : ∀ x ∈ S, u x ≤ u cb + μ * (x - cb))
    (hkkt : ∀ ψ ∈ Icc (0 : ℝ) 1, (μ * w - B) * (ψ - ψb) ≤ 0)
    (hS : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, c j t ∈ S)
    (hn : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, n j t ∈ Icc (0 : ℝ) 1)
    (hiu : ∀ j, IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c j t)) volume 0 1)
    (hic : ∀ j, IntervalIntegrable (fun t => Real.exp (-ρ * t) * c j t) volume 0 1)
    (hin : ∀ j, IntervalIntegrable (fun t => Real.exp (-ρ * t) * n j t) volume 0 1)
    (hUi : Integrable (fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c j t)) P)
    (hCi : Integrable (fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c j t) P)
    (hNi : Integrable (fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n j t) P)
    (hbud : ∫ j, (∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c j t) ∂P ≤
      w * ∫ j, (∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n j t) ∂P) :
    ∫ j, (∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c j t) - B * n j t)) ∂P ≤
      ctD ρ * (u cb - B * ψb) := by
  set Uj := fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c j t)
  set Cj := fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c j t
  set Nj := fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n j t
  have hobj : (fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c j t) - B * n j t)) =
      fun j => Uj j - B * Nj j := funext fun j => ct_objective_split (hiu j) (hin j)
  rw [hobj, MeasureTheory.integral_sub hUi (hNi.const_mul B),
    MeasureTheory.integral_const_mul]
  -- integrate the agent-by-agent bound
  have hU : ∫ j, Uj j ∂P ≤ ctD ρ * u cb + μ * (∫ j, Cj j ∂P - cb * ctD ρ) := by
    have := integral_mono hUi ((integrable_const (ctD ρ * u cb - μ * (cb * ctD ρ))).add
      (hCi.const_mul μ)) fun j => by
        have := ct_agent_bound hsup (hS j) (hiu j) (hic j)
        simp only [Pi.add_apply]
        linarith
    simp only [Pi.add_apply] at this
    rw [MeasureTheory.integral_add (integrable_const _) (hCi.const_mul μ),
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, probReal_univ, one_smul] at this
    linarith
  have hN0 : 0 ≤ ∫ j, Nj j ∂P := integral_nonneg fun j => (ct_N_bounds (hn j) (hin j)).1
  have hN1 : ∫ j, Nj j ∂P ≤ ctD ρ := by
    have := integral_mono hNi (integrable_const (ctD ρ)) fun j =>
      (ct_N_bounds (hn j) (hin j)).2
    rwa [MeasureTheory.integral_const, probReal_univ, one_smul] at this
  exact ct_kkt_algebra (ct_D_pos ρ) hμ hcb hkkt (by linarith) hbud hN0 hN1

/-- **Footnote 3**, LS p. 1321: the two lottery designs. Assigning a fraction `ψ̄` of agents
`j ∈ [0, 1]` to work throughout, or sending a fraction `ψ̄` to work at every instant, both give
the expected discounted disutility of work `Bψ̄D`. -/
theorem ct_fn3_designs (ρ B : ℝ) {ψb : ℝ} (h0 : 0 ≤ ψb) (h1 : ψb ≤ 1) :
    ∫ j in (0 : ℝ)..1, (Ioc 0 ψb).indicator
        (fun _ => B * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * 1) j = B * ψb * ctD ρ ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (B * ψb) = B * ψb * ctD ρ := by
  constructor
  · rw [integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc_right h1), setIntegral_const]
    simp only [mul_one, Real.volume_real_Ioc, sub_zero, max_eq_left h0, smul_eq_mul]
    unfold ctD; ring
  · rw [intervalIntegral.integral_mul_const]; unfold ctD; ring

/-- **Equivalence of the two economies** (LS p. 1321): under the hypotheses of (31.2.6), the
time-averaging agent and the lottery planner have the same optimal value `D[u(c̄) − Bψ̄]`,
attained in both by constant consumption `c̄` and any labour path (or lottery) of discounted
value `ψ̄D`, and the planner's constraint is met when every agent follows such a career. -/
theorem ct_equivalence {u : ℝ → ℝ} (ρ w B : ℝ) {cb ψb : ℝ} (hcb : cb = w * ψb)
    (h0 : 0 ≤ ψb) (h1 : ψb ≤ 1) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * cb = w * ∫ t in (0 : ℝ)..1,
          Real.exp (-ρ * t) * (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t ∧
        ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) *
            (u cb - B * (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t) = ctD ρ * (u cb - B * ψb) ∧
        ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u cb - B * ψb) = ctD ρ * (u cb - B * ψb) := by
  obtain ⟨s, hs, hN⟩ := ct_exists_career ρ h0 h1
  have hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) *
      (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t) volume 0 1 := by
    have : (fun t => Real.exp (-ρ * t) * (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t) =
        (Ioc 0 s).indicator (fun t => Real.exp (-ρ * t)) := by
      funext t; by_cases ht : t ∈ Ioc 0 s <;> simp [ht]
    rw [this]
    have h := ct_exp_intervalIntegrable ρ 0 1
    exact ⟨h.1.indicator measurableSet_Ioc, h.2.indicator measurableSet_Ioc⟩
  obtain ⟨hb, hv⟩ := ct_attain (u := u) (B := B) hcb hin hN
  refine ⟨s, hs, hb, hv, ?_⟩
  rw [intervalIntegral.integral_mul_const]; unfold ctD; ring

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Taxation and social security

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.3,
pp. 1322-1328. Log utility, no discounting: an agent chooses a career length `T ∈ [0, 1]`.

**Prescott taxation (§31.3.1).** The agent maximises `log((1 − τ)wT + x) − BT` (31.3.2)-(31.3.3).
At an interior optimum (31.3.4) holds (`eq_31_3_4`); with the balanced budget `x = τwT*` (31.3.1)
the equilibrium career length is `T* = (1 − τ)/B` (31.3.5): it is optimal given `x`, and it is
the only interior equilibrium (`eq_31_3_5`). Without rebates the tax has no effect
(`tax_no_rebate`). The elasticity with respect to `1 − τ` is one (`tax_elasticity_one`). The
lottery economy of footnote 3 has the same problem with `ψ` for `T`, hence the same consumption
and expected utility (`tax_lottery_equiv`, a "reader can verify" item).

**Social security (§31.3.2).** With official age `R`, tax `τ` and replacement rate
`ρ = τT̃/(1 − max{R, T̃})` (31.3.6)-(31.3.7), the agent maximises
`log[(1 − τ)wT + ρw min{1 − R, 1 − T}] − BT` (31.3.8) (`ssObj`).
* (31.3.6)-(31.3.7): the balanced budget (`eq_31_3_7`).
* (31.3.9)-(31.3.10): an equilibrium with `T̃ < R` has `T̃ = T⁺(τ) = (1 − τ)/B`
  (`eq_31_3_10`); (31.3.11)-(31.3.13): one with `T̃ > R` solves `BT̃² − (1 + B)T̃ + 1 − τ = 0`
  (`eq_31_3_12`, `eq_31_3_13`), whose smaller root is `T⁻(τ)` (31.3.14) (`eq_31_3_14`).
* Footnote 5: `T⁻(0) = 1/B` and the roots at `τ = 0` are `1/B` and `1` (`ss_fn5`); `T⁻`
  decreases strictly to `T⁻(1) = 0` (`ss_Tminus_strictAnti`, `ss_Tminus_tendsto`);
  `T⁺(τ) > T⁻(τ)` (`ss_Tplus_gt_Tminus`).
* **The Proposition** (p. 1326): for `R, τ ∈ (0, 1)` and `B ≥ 1` the equilibrium career length
  is unique and given by the three cases (`ss_proposition`, `ss_proposition_cases`).
* Figure 31.3.1: with `B = 1`, `R = 0.6` the kinks are at `τ = 0.16` and `τ = 0.40`
  (`ss_fig_kinks`). The remark on p. 1328 that the response is stronger when agents retire
  after `R`: the elasticity of `T⁻` with respect to `1 − τ` exceeds one, that of `T⁺`
  (`ss_sensitivity`); the absolute slope need not be larger (`ss_sensitivity_slope`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

/-! ### Prescott taxation -/

/-- **(31.3.4)**, LS p. 1323: at an interior optimum of `log((1 − τ)wT + x) − BT`,
`(1 − τ)w/((1 − τ)wT + x) = B`. -/
theorem eq_31_3_4 {τ w x B T : ℝ} (h0 : 0 < x + (1 - τ) * w * T)
    (hmax : IsLocalMax (logAffine 1 x ((1 - τ) * w) B) T) :
    (1 - τ) * w / (x + (1 - τ) * w * T) = B := by
  have := basic_logAffine_foc h0 hmax
  rw [div_eq_iff h0.ne']; linarith

/-- **(31.3.5)**, LS p. 1324: with `x = τwT*` (31.3.1), `T* = (1 − τ)/B` maximises the agent's
objective over every career length with positive consumption, and it is the only interior
equilibrium. -/
theorem eq_31_3_5 {τ w B : ℝ} (hτ1 : τ < 1) (hw : 0 < w) (hB : 0 < B) :
    (∀ T, 0 < τ * w * ((1 - τ) / B) + (1 - τ) * w * T →
      logAffine 1 (τ * w * ((1 - τ) / B)) ((1 - τ) * w) B T ≤
        logAffine 1 (τ * w * ((1 - τ) / B)) ((1 - τ) * w) B ((1 - τ) / B)) ∧
    ∀ Ts, 0 < Ts → IsLocalMax (logAffine 1 (τ * w * Ts) ((1 - τ) * w) B) Ts →
      Ts = (1 - τ) / B := by
  have hτ : 0 < 1 - τ := by linarith
  refine ⟨fun T hT => basic_logAffine_max zero_le_one ?_ ?_ hT, fun Ts hTs hmax => ?_⟩
  · have : τ * w * ((1 - τ) / B) + (1 - τ) * w * ((1 - τ) / B) = w * ((1 - τ) / B) := by
      ring
    rw [this]; positivity
  · field_simp; ring
  · have hpos : 0 < τ * w * Ts + (1 - τ) * w * Ts := by
      have : τ * w * Ts + (1 - τ) * w * Ts = w * Ts := by ring
      rw [this]; positivity
    have := basic_logAffine_foc hpos hmax
    rw [eq_div_iff hB.ne']
    have h2 : τ * w * Ts + (1 - τ) * w * Ts = w * Ts := by ring
    rw [h2] at this
    nlinarith

/-- LS p. 1323: **without rebates the tax has no effect**: with `x = 0`, `T = 1/B` is optimal
for every `τ < 1`. -/
theorem tax_no_rebate {τ w B : ℝ} (hτ1 : τ < 1) (hw : 0 < w) (hB : 0 < B) {T : ℝ}
    (hT : 0 < 0 + (1 - τ) * w * T) :
    logAffine 1 0 ((1 - τ) * w) B T ≤ logAffine 1 0 ((1 - τ) * w) B (1 / B) := by
  have hτ : 0 < 1 - τ := by linarith
  refine basic_logAffine_max zero_le_one (by positivity) ?_ hT
  field_simp; ring

/-- **Elasticity one**, LS p. 1324: a supply proportional to `1 − τ`, `T = k(1 − τ)`, has
elasticity one with respect to the net-of-tax rate: `d log T/d log(1 − τ) = 1`. -/
theorem tax_elasticity_one {k : ℝ} (hk : 0 < k) (s : ℝ) :
    HasDerivAt (fun s => Real.log (k * Real.exp s)) 1 s := by
  have : (fun s => Real.log (k * Real.exp s)) = fun s => Real.log k + s := by
    funext s; rw [Real.log_mul hk.ne' (Real.exp_pos s).ne', Real.log_exp]
  rw [this]
  simpa using (hasDerivAt_id s).const_add (Real.log k)

/-- LS p. 1324, **the lottery version** ("the reader can verify"): a planner who sends a
fraction `ψ` of each cohort to work for life faces `log c̄ − Bψ` subject to
`c̄ ≤ (1 − τ)wψ + x`, the agent's problem with `ψ` for `T`. With `x = τwψ*` the optimum is
`ψ* = T* = (1 − τ)/B`, consumption is `wT* = w(1 − τ)/B` in both economies, and the expected
utility `ψ*(log c̄ − B) + (1 − ψ*)log c̄` equals the time-averaging utility `log c̄ − BT*`. -/
theorem tax_lottery_equiv {τ w B : ℝ} (hτ1 : τ < 1) (hw : 0 < w) (hB : 0 < B) :
    (∀ ψ, 0 < τ * w * ((1 - τ) / B) + (1 - τ) * w * ψ →
      logAffine 1 (τ * w * ((1 - τ) / B)) ((1 - τ) * w) B ψ ≤
        logAffine 1 (τ * w * ((1 - τ) / B)) ((1 - τ) * w) B ((1 - τ) / B)) ∧
    τ * w * ((1 - τ) / B) + (1 - τ) * w * ((1 - τ) / B) = w * ((1 - τ) / B) ∧
    (1 - τ) / B * (Real.log (w * ((1 - τ) / B)) - B * 1) +
        (1 - (1 - τ) / B) * (Real.log (w * ((1 - τ) / B)) - B * 0) =
      Real.log (w * ((1 - τ) / B)) - B * ((1 - τ) / B) :=
  ⟨(eq_31_3_5 hτ1 hw hB).1, by ring, eq_31_2_14 Real.log B _ _⟩

/-! ### Social security -/

/-- The balanced-budget replacement rate (31.3.7), `ρ = τT̃/(1 − max{R, T̃})`. -/
noncomputable def ssRho (τ R T : ℝ) : ℝ := τ * T / (1 - max R T)

/-- Lifetime income `(1 − τ)wT + ρw min{1 − R, 1 − T}` in (31.3.8). -/
noncomputable def ssArg (τ w R ρ T : ℝ) : ℝ := (1 - τ) * w * T + ρ * w * min (1 - R) (1 - T)

/-- The objective (31.3.8). -/
noncomputable def ssObj (τ w B R ρ T : ℝ) : ℝ := Real.log (ssArg τ w R ρ T) - B * T

/-- An **equilibrium career length**: `T̃ ∈ (0, 1)` maximises (31.3.8) on `[0, 1]` at the
replacement rate (31.3.7) that `T̃` itself implies. -/
def ssEq (τ w B R T : ℝ) : Prop :=
  T ∈ Ioo (0 : ℝ) 1 ∧ ∀ T' ∈ Icc (0 : ℝ) 1, ssObj τ w B R (ssRho τ R T) T' ≤
    ssObj τ w B R (ssRho τ R T) T

/-- `T⁺(τ) = (1 − τ)/B` (31.3.10). -/
noncomputable def Tplus (τ B : ℝ) : ℝ := (1 - τ) / B

/-- The discriminant `(1 + B)² − 4B(1 − τ)` of (31.3.13). -/
noncomputable def ssDisc (τ B : ℝ) : ℝ := (1 + B) ^ 2 - 4 * B * (1 - τ)

/-- `T⁻(τ)`, the smaller root (31.3.14). -/
noncomputable def Tminus (τ B : ℝ) : ℝ := (1 + B - √(ssDisc τ B)) / (2 * B)

/-- The larger root of (31.3.13). -/
noncomputable def Thigh (τ B : ℝ) : ℝ := (1 + B + √(ssDisc τ B)) / (2 * B)

/-- The equilibrium career length of the Proposition. -/
noncomputable def ssTilde (R τ B : ℝ) : ℝ :=
  if R ≤ Tminus τ B then Tminus τ B else if Tplus τ B ≤ R then Tplus τ B else R

/-- **(31.3.6)-(31.3.7)**, LS pp. 1324-1325: the budget `τwT̃ = (1 − max{R, T̃})ρw` holds iff
`ρ = τT̃/(1 − max{R, T̃})` (`w > 0`, `max{R, T̃} < 1`). -/
theorem eq_31_3_7 {τ w R T ρ : ℝ} (hw : 0 < w) (hm : max R T < 1) :
    τ * w * T = (1 - max R T) * ρ * w ↔ ρ = ssRho τ R T := by
  unfold ssRho
  have h : 0 < 1 - max R T := by linarith
  rw [eq_div_iff h.ne']
  constructor
  · intro h1; have := mul_right_cancel₀ hw.ne' (by linarith : τ * T * w = ρ * (1 - max R T) * w)
    exact this.symm
  · intro h1; linear_combination (-w) * h1

theorem ss_disc_eq (τ B : ℝ) : ssDisc τ B = (1 - B) ^ 2 + 4 * B * τ := by
  unfold ssDisc; ring

theorem ss_disc_nonneg {τ B : ℝ} (hτ : 0 ≤ τ) (hB : 0 < B) : 0 ≤ ssDisc τ B := by
  rw [ss_disc_eq]; positivity

/-- `BT² − (1 + B)T + 1 − τ = B(T − T⁻)(T − T_high)`. -/
theorem ss_factor {τ B : ℝ} (hτ : 0 ≤ τ) (hB : 0 < B) (T : ℝ) :
    B * T ^ 2 - (1 + B) * T + 1 - τ = B * (T - Tminus τ B) * (T - Thigh τ B) := by
  unfold Tminus Thigh
  have hs := Real.sq_sqrt (ss_disc_nonneg hτ hB)
  set q := √(ssDisc τ B)
  have : B * (T - (1 + B - q) / (2 * B)) * (T - (1 + B + q) / (2 * B)) =
      B * T ^ 2 - (1 + B) * T + ((1 + B) ^ 2 - q ^ 2) / (4 * B) := by
    field_simp; ring
  rw [this, hs]
  unfold ssDisc
  field_simp
  ring

/-- `T_high ≥ 1`, with `T_high > 1` when `τ > 0`. -/
theorem ss_one_lt_Thigh {τ B : ℝ} (hτ : 0 < τ) (hB : 0 < B) : 1 < Thigh τ B := by
  have h1 := ss_factor hτ.le hB 1
  have h2 : (B - 1) ≤ √(ssDisc τ B) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [ss_disc_eq]; nlinarith
  have h3 : 1 ≤ Thigh τ B := by
    unfold Thigh; rw [le_div_iff₀ (by linarith)]; linarith
  rcases h3.eq_or_lt with h | h
  · rw [← h] at h1; nlinarith
  · exact h

/-- `T⁻(τ) < 1` for `τ ∈ (0, 1)`. -/
theorem ss_Tminus_lt_one {τ B : ℝ} (hτ : 0 < τ) (hB : 0 < B) : Tminus τ B < 1 := by
  have h1 := ss_factor hτ.le hB 1
  have h2 := ss_one_lt_Thigh hτ hB
  by_contra h
  push Not at h
  have : 0 ≤ B * (1 - Tminus τ B) * (1 - Thigh τ B) :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hB.le (by linarith))
      (by linarith)
  nlinarith

/-- `T⁻(τ) > 0` for `τ < 1`. -/
theorem ss_Tminus_pos {τ B : ℝ} (hτ1 : τ < 1) (hB : 0 < B) : 0 < Tminus τ B := by
  unfold Tminus
  apply div_pos _ (by linarith)
  have : √(ssDisc τ B) < 1 + B := by
    rw [Real.sqrt_lt' (by linarith)]
    unfold ssDisc; nlinarith
  linarith

/-- `T⁺(τ) ∈ (0, 1)` for `τ ∈ (0, 1)` and `B ≥ 1`. -/
theorem ss_Tplus_mem {τ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B) :
    Tplus τ B ∈ Ioo (0 : ℝ) 1 := by
  unfold Tplus
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- **`T⁺(τ) > T⁻(τ)`**, LS p. 1326, for `τ ∈ (0, 1)` and `B ≥ 1`. -/
theorem ss_Tplus_gt_Tminus {τ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B) :
    Tminus τ B < Tplus τ B := by
  have hB0 : 0 < B := by linarith
  have h1 := ss_factor hτ0.le hB0 (Tplus τ B)
  have hq : B * Tplus τ B ^ 2 - (1 + B) * Tplus τ B + 1 - τ = -(τ * (1 - τ)) / B := by
    unfold Tplus; field_simp; ring
  have hneg : -(τ * (1 - τ)) / B < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) hB0
  have h2 := (ss_Tplus_mem hτ0 hτ1 hB).2
  have h3 := ss_one_lt_Thigh hτ0 hB0
  by_contra h
  push Not at h
  have : 0 ≤ B * (Tplus τ B - Tminus τ B) * (Tplus τ B - Thigh τ B) :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hB0.le (by linarith))
      (by linarith)
  linarith

/-- On `T ≤ 1`, `BT² − (1 + B)T + 1 − τ ≤ 0` iff `T ≥ T⁻(τ)` (`τ ∈ (0, 1)`). -/
theorem ss_q_nonpos_iff {τ B T : ℝ} (hτ0 : 0 < τ) (hB : 0 < B) (hT : T ≤ 1) :
    B * T ^ 2 - (1 + B) * T + 1 - τ ≤ 0 ↔ Tminus τ B ≤ T := by
  rw [ss_factor hτ0.le hB]
  have h3 := ss_one_lt_Thigh hτ0 hB
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have : 0 < B * (T - Tminus τ B) * (T - Thigh τ B) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hB (by linarith)) (by linarith)
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hB.le (by linarith)) (by linarith)

/-- **(31.3.12) ⇔ (31.3.13)**, LS p. 1326: for `T̃ ∈ (0, 1)`,
`T̃ = (1 − τ/(1 − T̃))/B` iff `BT̃² − (1 + B)T̃ + 1 − τ = 0`. -/
theorem eq_31_3_13 {τ B T : ℝ} (hB : 0 < B) (hT1 : T < 1) :
    T = (1 - τ / (1 - T)) / B ↔ B * T ^ 2 - (1 + B) * T + 1 - τ = 0 := by
  have h : 0 < 1 - T := by linarith
  rw [eq_div_iff hB.ne']
  have key : 1 - τ / (1 - T) = ((1 - T) - τ) / (1 - T) := by field_simp
  rw [key, eq_div_iff h.ne']
  constructor <;> intro h' <;> linear_combination (-1 : ℝ) * h'

/-- **(31.3.14)**, LS p. 1326: a root of (31.3.13) below `1` is the smaller root `T⁻(τ)`. -/
theorem eq_31_3_14 {τ B T : ℝ} (hτ0 : 0 < τ) (hB : 0 < B) (hT1 : T < 1)
    (hq : B * T ^ 2 - (1 + B) * T + 1 - τ = 0) : T = Tminus τ B := by
  rw [ss_factor hτ0.le hB] at hq
  have h3 := ss_one_lt_Thigh hτ0 hB
  rcases mul_eq_zero.1 hq with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h hB.ne'
    · linarith
  · linarith

/-- **Footnote 5**, LS p. 1326: at `τ = 0` the roots of (31.3.13) are `1/B` and `1`
(`B ≥ 1`), so `T⁻(0) = 1/B`, the career length (31.2.11). -/
theorem ss_fn5 {B : ℝ} (hB : 1 ≤ B) : Tminus 0 B = 1 / B ∧ Thigh 0 B = 1 := by
  have hB0 : 0 < B := by linarith
  have hs : √(ssDisc 0 B) = B - 1 := by
    rw [ss_disc_eq, mul_zero, add_zero, show (1 - B) ^ 2 = (B - 1) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  unfold Tminus Thigh
  rw [hs]
  constructor <;> field_simp <;> ring

/-- **`T⁻` decreases strictly** in `τ` on `[0, 1]` (LS p. 1326). -/
theorem ss_Tminus_strictAnti {B : ℝ} (hB : 0 < B) :
    StrictAntiOn (fun τ => Tminus τ B) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  simp only [Tminus]
  apply div_lt_div_of_pos_right _ (by linarith)
  have : √(ssDisc a B) < √(ssDisc b B) := by
    apply Real.sqrt_lt_sqrt (ss_disc_nonneg ha.1 hB)
    unfold ssDisc; nlinarith
  linarith

/-- `T⁻(1) = 0`. -/
theorem ss_Tminus_one {B : ℝ} (hB : 0 < B) : Tminus 1 B = 0 := by
  unfold Tminus ssDisc
  rw [show (1 + B) ^ 2 - 4 * B * (1 - 1) = (1 + B) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  simp

/-- **`T⁻(τ) → 0` as `τ → 1`** (LS p. 1326). -/
theorem ss_Tminus_tendsto {B : ℝ} (hB : 0 < B) :
    Tendsto (fun τ => Tminus τ B) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous fun τ => Tminus τ B := by
    unfold Tminus ssDisc
    fun_prop
  have := hc.tendsto 1
  rw [ss_Tminus_one hB] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The replacement rate is positive at `T̃ ∈ (0, 1)`, `R < 1`, `τ > 0`. -/
theorem ss_rho_pos {τ R T : ℝ} (hτ : 0 < τ) (hR : R < 1) (hT : T ∈ Ioo (0 : ℝ) 1) :
    0 < ssRho τ R T := by
  unfold ssRho
  have : max R T < 1 := max_lt hR hT.2
  exact div_pos (mul_pos hτ hT.1) (by linarith)

/-- Lifetime income is positive on `[0, 1]` when `ρ > 0`, `τ < 1`, `R < 1`. -/
theorem ss_arg_pos {τ w R ρ T : ℝ} (hτ : τ < 1) (hw : 0 < w) (hR : R < 1) (hρ : 0 < ρ)
    (hT : T ∈ Icc (0 : ℝ) 1) : 0 < ssArg τ w R ρ T := by
  unfold ssArg
  rcases hT.1.eq_or_lt with h | h
  · rw [← h]
    have : 0 < min (1 - R) (1 - 0) := lt_min (by linarith) (by norm_num)
    simp only [mul_zero, zero_add]; positivity
  · have h1 : 0 < (1 - τ) * w * T := by
      have : 0 < 1 - τ := by linarith
      positivity
    have h2 : 0 ≤ min (1 - R) (1 - T) := le_min (by linarith) (by linarith [hT.2])
    have := mul_nonneg (mul_nonneg hρ.le hw.le) h2
    linarith

/-- **Sufficiency by a supergradient.** If `s` is a supergradient of lifetime income at `T̃` on
`[0, 1]` and `s = B · income(T̃)`, then `T̃` maximises (31.3.8) on `[0, 1]`. -/
theorem ss_max_of_supergrad {τ w B R ρ T s : ℝ} (hτ : τ < 1) (hw : 0 < w) (hR : R < 1)
    (hρ : 0 < ρ) (hT : T ∈ Icc (0 : ℝ) 1)
    (hsup : ∀ T' ∈ Icc (0 : ℝ) 1, ssArg τ w R ρ T' ≤ ssArg τ w R ρ T + s * (T' - T))
    (hs : s = B * ssArg τ w R ρ T) :
    ∀ T' ∈ Icc (0 : ℝ) 1, ssObj τ w B R ρ T' ≤ ssObj τ w B R ρ T := by
  intro T' hT'
  have hA := ss_arg_pos hτ hw hR hρ hT
  have hA' := ss_arg_pos hτ hw hR hρ hT'
  have hpos : 0 < (ssArg τ w R ρ T - s * T) + s * T' := by linarith [hsup T' hT']
  have h1 : Real.log (ssArg τ w R ρ T') ≤ Real.log ((ssArg τ w R ρ T - s * T) + s * T') :=
    Real.log_le_log hA' (by linarith [hsup T' hT'])
  have h2 := basic_logAffine_max (K := 1) (a := ssArg τ w R ρ T - s * T) (b := s) (B := B)
    (Rh := T) zero_le_one (by linarith) (by rw [hs]; ring) hpos
  unfold logAffine at h2
  unfold ssObj
  simp only [one_mul, sub_add_cancel] at h2
  linarith

/-- Case (i) existence: if `R ≤ T⁻(τ)`, then `T⁻(τ)` is an equilibrium. -/
theorem ss_eq_Tminus {τ w B R : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 0 < B) (hw : 0 < w)
    (hR : R ≤ Tminus τ B) : ssEq τ w B R (Tminus τ B) := by
  set T := Tminus τ B with hTdef
  have hT : T ∈ Ioo (0 : ℝ) 1 := ⟨ss_Tminus_pos hτ1 hB, ss_Tminus_lt_one hτ0 hB⟩
  have hR1 : R < 1 := hR.trans_lt hT.2
  refine ⟨hT, ?_⟩
  set ρ := ssRho τ R T with hρ
  have hρT : ρ * (1 - T) = τ * T := by
    rw [hρ, ssRho, max_eq_right hR]; field_simp [show (1 - T) ≠ 0 by linarith [hT.2]]
  -- the quadratic gives `1 − τ − ρ = BT`
  have hq : B * T ^ 2 - (1 + B) * T + 1 - τ = 0 := by
    rw [ss_factor hτ0.le hB, ← hTdef]; ring
  have hfoc : 1 - τ - ρ = B * T := by
    have h1T : 0 < 1 - T := by linarith [hT.2]
    have : ρ = τ * T / (1 - T) := by rw [eq_div_iff h1T.ne']; exact hρT
    rw [this]
    field_simp
    nlinarith
  have hargT : ssArg τ w R ρ T = w * T := by
    unfold ssArg; rw [min_eq_right (by linarith)]; linear_combination w * hρT
  refine ss_max_of_supergrad hτ1 hw hR1 (ss_rho_pos hτ0 hR1 hT) ⟨hT.1.le, hT.2.le⟩
    (s := (1 - τ - ρ) * w) (fun T' _ => ?_) (by rw [hargT, hfoc]; ring)
  unfold ssArg
  have := min_le_right (1 - R) (1 - T')
  have hρ0 := (ss_rho_pos hτ0 hR1 hT).le
  rw [min_eq_right (by linarith : 1 - T ≤ 1 - R)]
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hρ0 hw.le)]

/-- Case (ii) existence: if `T⁺(τ) ≤ R < 1`, then `T⁺(τ)` is an equilibrium. -/
theorem ss_eq_Tplus {τ w B R : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B) (hw : 0 < w)
    (hR : Tplus τ B ≤ R) (hR1 : R < 1) : ssEq τ w B R (Tplus τ B) := by
  have hB0 : 0 < B := by linarith
  set T := Tplus τ B with hTdef
  have hT := ss_Tplus_mem hτ0 hτ1 hB
  refine ⟨hT, ?_⟩
  set ρ := ssRho τ R T with hρ
  have hρT : ρ * (1 - R) = τ * T := by
    rw [hρ, ssRho, max_eq_left hR]; field_simp [show (1 - R) ≠ 0 by linarith]
  have hargT : ssArg τ w R ρ T = w * T := by
    unfold ssArg; rw [min_eq_left (by linarith)]; linear_combination w * hρT
  refine ss_max_of_supergrad hτ1 hw hR1 (ss_rho_pos hτ0 hR1 hT) ⟨hT.1.le, hT.2.le⟩
    (s := (1 - τ) * w) (fun T' _ => ?_) ?_
  · unfold ssArg
    have := min_le_left (1 - R) (1 - T')
    have hρ0 := (ss_rho_pos hτ0 hR1 hT).le
    rw [min_eq_left (by linarith : 1 - R ≤ 1 - T)]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hρ0 hw.le)]
  · rw [hargT, hTdef, Tplus]; field_simp

/-- Case (iii) existence: if `T⁻(τ) ≤ R ≤ T⁺(τ)` and `0 < R`, then `R` is an equilibrium. -/
theorem ss_eq_R {τ w B R : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B) (hw : 0 < w)
    (hR0 : 0 < R) (hRm : Tminus τ B ≤ R) (hRp : R ≤ Tplus τ B) : ssEq τ w B R R := by
  have hB0 : 0 < B := by linarith
  have hR1 : R < 1 := hRp.trans_lt (ss_Tplus_mem hτ0 hτ1 hB).2
  have hT : R ∈ Ioo (0 : ℝ) 1 := ⟨hR0, hR1⟩
  refine ⟨hT, ?_⟩
  set ρ := ssRho τ R R with hρ
  have h1R : 0 < 1 - R := by linarith
  have hρR : ρ * (1 - R) = τ * R := by
    rw [hρ, ssRho, max_self]; field_simp
  have hargR : ssArg τ w R ρ R = w * R := by
    unfold ssArg; rw [min_self]; linear_combination w * hρR
  -- the two slope conditions
  have hup : B * R ≤ 1 - τ := by
    unfold Tplus at hRp; rwa [le_div_iff₀ hB0, mul_comm] at hRp
  have hlo : 1 - τ - ρ ≤ B * R := by
    have hq := (ss_q_nonpos_iff hτ0 hB0 hR1.le).2 hRm
    have : ρ = τ * R / (1 - R) := by rw [eq_div_iff h1R.ne']; exact hρR
    have h3 : 1 - τ - B * R ≤ τ * R / (1 - R) := by
      rw [le_div_iff₀ h1R]; nlinarith
    linarith
  have hρ0 := (ss_rho_pos hτ0 hR1 hT).le
  refine ss_max_of_supergrad hτ1 hw hR1 (ss_rho_pos hτ0 hR1 hT) ⟨hR0.le, hR1.le⟩
    (s := B * (w * R)) (fun T' hT' => ?_) (by rw [hargR])
  rw [hargR]
  unfold ssArg
  rcases le_total T' R with h | h
  · have := min_le_left (1 - R) (1 - T')
    have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg hρ0 hw.le)
    have h3 : (1 - τ) * w * (T' - R) ≤ B * (w * R) * (T' - R) := by
      have := mul_le_mul_of_nonneg_left hup hw.le
      nlinarith
    nlinarith
  · have := min_le_right (1 - R) (1 - T')
    have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg hρ0 hw.le)
    have h3 : (1 - τ - ρ) * w * (T' - R) ≤ B * (w * R) * (T' - R) := by
      have := mul_le_mul_of_nonneg_left hlo hw.le
      nlinarith
    nlinarith

/-- **(31.3.9)-(31.3.10)**, LS p. 1325: an equilibrium with `T̃ < R` has `T̃ = T⁺(τ)`. -/
theorem eq_31_3_10 {τ w B R T : ℝ} (hB : 0 < B) (hw : 0 < w)
    (heq : ssEq τ w B R T) (hTR : T < R) (hR1 : R < 1) : T = Tplus τ B := by
  obtain ⟨hT, hmax⟩ := heq
  set ρ := ssRho τ R T with hρ
  have hρT : ρ * (1 - R) = τ * T := by
    rw [hρ, ssRho, max_eq_left hTR.le]; field_simp [show (1 - R) ≠ 0 by linarith]
  have hloc : IsLocalMax (logAffine 1 (ρ * w * (1 - R)) ((1 - τ) * w) B) T := by
    filter_upwards [Ioo_mem_nhds hT.1 hTR] with T' hT'
    have e : ∀ y, y ≤ R → logAffine 1 (ρ * w * (1 - R)) ((1 - τ) * w) B y =
        ssObj τ w B R ρ y := fun y hy => by
      unfold logAffine ssObj ssArg; rw [min_eq_left (by linarith)]; ring_nf
    rw [e T' hT'.2.le, e T hTR.le]
    exact hmax T' ⟨hT'.1.le, hT'.2.le.trans hR1.le⟩
  have hpos : 0 < ρ * w * (1 - R) + (1 - τ) * w * T := by
    have : ρ * w * (1 - R) + (1 - τ) * w * T = w * T := by linear_combination w * hρT
    rw [this]; exact mul_pos hw hT.1
  have hf := basic_logAffine_foc hpos hloc
  have : ρ * w * (1 - R) + (1 - τ) * w * T = w * T := by linear_combination w * hρT
  rw [this] at hf
  unfold Tplus
  rw [eq_div_iff hB.ne']
  nlinarith

/-- **(31.3.11)-(31.3.12)**, LS pp. 1325-1326: an equilibrium with `T̃ > R` satisfies
`T̃ = (1 − τ − ρ)/B` with `ρ = τT̃/(1 − T̃)`, i.e. `T̃ = (1 − τ/(1 − T̃))/B`. -/
theorem eq_31_3_12 {τ w B R T : ℝ} (hB : 0 < B) (hw : 0 < w)
    (heq : ssEq τ w B R T) (hTR : R < T) :
    T = (1 - τ - ssRho τ R T) / B ∧ T = (1 - τ / (1 - T)) / B := by
  obtain ⟨hT, hmax⟩ := heq
  set ρ := ssRho τ R T with hρ
  have h1T : 0 < 1 - T := by linarith [hT.2]
  have hρT : ρ * (1 - T) = τ * T := by
    rw [hρ, ssRho, max_eq_right hTR.le]; field_simp
  have hloc : IsLocalMax (logAffine 1 (ρ * w) ((1 - τ - ρ) * w) B) T := by
    filter_upwards [Ioo_mem_nhds (max_lt hTR hT.1) hT.2] with T' hT'
    have hT'R : R ≤ T' := (le_max_left R 0).trans hT'.1.le
    have hT'0 : 0 ≤ T' := (le_max_right R 0).trans hT'.1.le
    have e : ∀ y, R ≤ y → logAffine 1 (ρ * w) ((1 - τ - ρ) * w) B y =
        ssObj τ w B R ρ y := fun y hy => by
      unfold logAffine ssObj ssArg; rw [min_eq_right (by linarith)]; ring_nf
    rw [e T' hT'R, e T hTR.le]
    exact hmax T' ⟨hT'0, hT'.2.le⟩
  have hsum : ρ * w + (1 - τ - ρ) * w * T = w * T := by linear_combination w * hρT
  have hpos : 0 < ρ * w + (1 - τ - ρ) * w * T := by rw [hsum]; exact mul_pos hw hT.1
  have hf := basic_logAffine_foc hpos hloc
  rw [hsum] at hf
  have h1 : T = (1 - τ - ρ) / B := by
    rw [eq_div_iff hB.ne']; nlinarith
  refine ⟨h1, ?_⟩
  have hr : ρ = τ * T / (1 - T) := by rw [eq_div_iff h1T.ne']; exact hρT
  have key : 1 - τ - ρ = 1 - τ / (1 - T) := by
    rw [hr]; field_simp; ring
  calc T = (1 - τ - ρ) / B := h1
    _ = (1 - τ / (1 - T)) / B := by rw [key]

/-- An equilibrium at the kink `T̃ = R` satisfies `T⁻(τ) ≤ R ≤ T⁺(τ)`: the right derivative is
`≤ 0` and the left derivative `≥ 0`. -/
theorem ss_eq_R_bounds {τ w B R : ℝ} (hτ0 : 0 < τ) (hB : 0 < B) (hw : 0 < w)
    (heq : ssEq τ w B R R) : Tminus τ B ≤ R ∧ R ≤ Tplus τ B := by
  obtain ⟨hT, hmax⟩ := heq
  set ρ := ssRho τ R R with hρ
  have h1R : 0 < 1 - R := by linarith [hT.2]
  have hρR : ρ * (1 - R) = τ * R := by rw [hρ, ssRho, max_self]; field_simp
  have hsum2 : ρ * w + (1 - τ - ρ) * w * R = w * R := by linear_combination w * hρR
  have hsum1 : ρ * w * (1 - R) + (1 - τ) * w * R = w * R := by linear_combination w * hρR
  have hwR : 0 < w * R := mul_pos hw hT.1
  constructor
  · -- right derivative `≤ 0`
    have hd := basic_logAffine_hasDerivAt (K := 1) (a := ρ * w) (b := (1 - τ - ρ) * w) (B := B)
      (R := R) (by rw [hsum2]; exact hwR)
    have := basic_deriv_nonpos_of_right_max hd (ε := 1 - R) h1R fun y hy => by
      have e : ∀ y, R ≤ y → logAffine 1 (ρ * w) ((1 - τ - ρ) * w) B y =
          ssObj τ w B R ρ y := fun y hy => by
        unfold logAffine ssObj ssArg; rw [min_eq_right (by linarith)]; ring_nf
      rw [e y hy.1.le, e R le_rfl]
      exact hmax y ⟨hT.1.le.trans hy.1.le, by linarith [hy.2]⟩
    rw [hsum2, sub_nonpos, div_le_iff₀ hwR] at this
    have hlo : 1 - τ - ρ ≤ B * R := by nlinarith
    have : ρ = τ * R / (1 - R) := by rw [eq_div_iff h1R.ne']; exact hρR
    have h3 : 1 - τ - B * R ≤ τ * R / (1 - R) := by rw [← this]; linarith
    rw [le_div_iff₀ h1R] at h3
    exact (ss_q_nonpos_iff hτ0 hB hT.2.le).1 (by nlinarith)
  · -- left derivative `≥ 0`
    have hd := basic_logAffine_hasDerivAt (K := 1) (a := ρ * w * (1 - R)) (b := (1 - τ) * w)
      (B := B) (R := R) (by rw [hsum1]; exact hwR)
    have := basic_deriv_nonneg_of_left_max hd (ε := R) hT.1 fun y hy => by
      have e : ∀ y, y ≤ R → logAffine 1 (ρ * w * (1 - R)) ((1 - τ) * w) B y =
          ssObj τ w B R ρ y := fun y hy => by
        unfold logAffine ssObj ssArg; rw [min_eq_left (by linarith)]; ring_nf
      rw [e y hy.2.le, e R le_rfl]
      exact hmax y ⟨by linarith [hy.1], hy.2.le.trans hT.2.le⟩
    rw [hsum1, sub_nonneg, le_div_iff₀ hwR] at this
    unfold Tplus
    rw [le_div_iff₀ hB]
    nlinarith

/-- **The Proposition**, LS pp. 1326-1327: for `R, τ ∈ (0, 1)` and `B ≥ 1`, the equilibrium
career length is unique: `T̃` is an equilibrium iff `T̃ = T̃(R, τ)`. -/
theorem ss_proposition {τ w B R : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B) (hw : 0 < w)
    (hR0 : 0 < R) (hR1 : R < 1) (T : ℝ) : ssEq τ w B R T ↔ T = ssTilde R τ B := by
  have hB0 : 0 < B := by linarith
  have hmp := ss_Tplus_gt_Tminus hτ0 hτ1 hB
  constructor
  · intro heq
    rcases lt_trichotomy T R with h | h | h
    · have hT := eq_31_3_10 hB0 hw heq h hR1
      have hn : ¬ R ≤ Tminus τ B := not_le.2 (by linarith)
      have hp : Tplus τ B ≤ R := by linarith
      simp only [ssTilde, hn, hp, ↓reduceIte]
      exact hT
    · subst h
      obtain ⟨h1, h2⟩ := ss_eq_R_bounds hτ0 hB0 hw heq
      unfold ssTilde
      split_ifs with ha hb
      · linarith
      · linarith
      · rfl
    · have hT1 := heq.1.2
      have hq := (eq_31_3_13 hB0 hT1).1 (eq_31_3_12 hB0 hw heq h).2
      have hT := eq_31_3_14 hτ0 hB0 hT1 hq
      have hp : R ≤ Tminus τ B := by linarith
      simp only [ssTilde, hp, ↓reduceIte]
      exact hT
  · intro hT
    subst hT
    unfold ssTilde
    split_ifs with ha hb
    · exact ss_eq_Tminus hτ0 hτ1 hB0 hw ha
    · exact ss_eq_Tplus hτ0 hτ1 hB hw hb hR1
    · push Not at ha hb
      exact ss_eq_R hτ0 hτ1 hB hw hR0 ha.le hb.le

/-- **The three cases of the Proposition**, LS p. 1327: (i) if `R ≤ T⁻(τ)` the agent retires
at `T⁻(τ)`; (ii) if `R ≥ T⁺(τ)` at `T⁺(τ)`; (iii) otherwise at `R`. In each case this is the
unique equilibrium. -/
theorem ss_proposition_cases {τ w B R : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 1 ≤ B)
    (hw : 0 < w) (hR0 : 0 < R) (hR1 : R < 1) :
    (R ≤ Tminus τ B → ∀ T, ssEq τ w B R T ↔ T = Tminus τ B) ∧
    (Tplus τ B ≤ R → ∀ T, ssEq τ w B R T ↔ T = Tplus τ B) ∧
    (Tminus τ B < R → R < Tplus τ B → ∀ T, ssEq τ w B R T ↔ T = R) := by
  have hmp := ss_Tplus_gt_Tminus hτ0 hτ1 hB
  refine ⟨fun h T => ?_, fun h T => ?_, fun h1 h2 T => ?_⟩
  · rw [ss_proposition hτ0 hτ1 hB hw hR0 hR1]
    simp only [ssTilde, h, ↓reduceIte]
  · have hn : ¬ R ≤ Tminus τ B := not_le.2 (by linarith)
    rw [ss_proposition hτ0 hτ1 hB hw hR0 hR1]
    simp only [ssTilde, hn, h, ↓reduceIte]
  · have hn : ¬ R ≤ Tminus τ B := not_le.2 h1
    have hn' : ¬ Tplus τ B ≤ R := not_le.2 h2
    rw [ss_proposition hτ0 hτ1 hB hw hR0 hR1]
    simp only [ssTilde, hn, hn', ↓reduceIte]

/-- **Figure 31.3.1**, LS p. 1327: with `B = 1` and `R = 0.6` the kinks are at `τ = 0.16`
(`T⁻(0.16) = 0.6`) and `τ = 0.40` (`T⁺(0.40) = 0.6`). -/
theorem ss_fig_kinks : Tminus 0.16 1 = 0.6 ∧ Tplus 0.4 1 = 0.6 := by
  constructor
  · unfold Tminus ssDisc
    rw [show ((1 : ℝ) + 1) ^ 2 - 4 * 1 * (1 - 0.16) = 0.8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · unfold Tplus; norm_num

/-- **Sensitivity** (LS p. 1328): `dT⁻/dτ = −1/√Δ`, and the elasticity of `T⁻` with respect to
the net-of-tax rate, `(1 − τ)/(√Δ T⁻)`, exceeds one, the elasticity of `T⁺`. -/
theorem ss_sensitivity {τ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hB : 0 < B) :
    HasDerivAt (fun τ => Tminus τ B) (-1 / √(ssDisc τ B)) τ ∧
      1 < (1 - τ) / (√(ssDisc τ B) * Tminus τ B) ∧
      (1 - τ) / Tplus τ B * (1 / B) = 1 := by
  have hΔ : 0 < ssDisc τ B := by rw [ss_disc_eq]; positivity
  have hs : 0 < √(ssDisc τ B) := Real.sqrt_pos.2 hΔ
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun τ => ssDisc τ B) (4 * B) τ := by
      have h := (((hasDerivAt_id τ).const_sub 1).const_mul (4 * B)).const_sub ((1 + B) ^ 2)
      have e : (fun τ => ssDisc τ B) = fun x => (1 + B) ^ 2 - 4 * B * (1 - id x) := by
        funext x; simp [ssDisc]
      rw [e]; convert h using 1; ring
    have h2 := ((h1.sqrt hΔ.ne').const_sub (1 + B)).div_const (2 * B)
    have hs' := hs.ne'
    convert h2 using 1
    · rfl
    · field_simp; norm_num
  · have hTm := ss_Tminus_pos hτ1 hB
    rw [lt_div_iff₀ (mul_pos hs hTm), one_mul]
    have hlt : √(ssDisc τ B) < 1 + B := by
      rw [Real.sqrt_lt' (by linarith)]; unfold ssDisc; nlinarith
    have hsq := Real.sq_sqrt hΔ.le
    unfold Tminus
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    unfold ssDisc at hsq hlt ⊢
    nlinarith [sq_pos_of_pos (by linarith : 0 < 1 + B - √((1 + B) ^ 2 - 4 * B * (1 - τ)))]
  · have h1τ : 1 - τ ≠ 0 := by linarith
    unfold Tplus; field_simp

/-- **The remark on p. 1328 holds for elasticities, not slopes**: with `B = 1`, `τ = 1/2`,
`|dT⁻/dτ| = 1/√Δ = 1/√2 < 1 = |dT⁺/dτ|`, so the absolute response of `T⁻` is smaller than that
of `T⁺`, although its elasticity is larger (`ss_sensitivity`). -/
theorem ss_sensitivity_slope : 1 / √(ssDisc (1 / 2) 1) < 1 / 1 := by
  unfold ssDisc
  rw [show ((1 : ℝ) + 1) ^ 2 - 4 * 1 * (1 - 1 / 2) = 2 by norm_num]
  have : 1 < √(2 : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) one_pos]
  linarith

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Earnings-experience profiles

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.4,
pp. 1328-1332. The wage is `w_t = Wh_t^φ`, `h_t = ∫₀ᵗ n_s ds`, `φ ∈ [0, 1]`; no discounting,
log utility.

* (31.4.2): `∫₀ᵀ Wt^φ dt = WT^{φ+1}/(φ + 1)` (`eq_31_4_2`).
* Time averaging (31.4.3)-(31.4.5): `T = (φ + 1)/B` is optimal (`eq_31_4_5`).
* Lotteries (31.4.6)-(31.4.8): extremal assignments dominate, `∫WT_j^{φ+1}/(φ+1) ≤ ψW/(φ+1)`
  with `ψ = ∫T_j` (`exp_whole_life`), and `ψ = 1/B` (`eq_31_4_8`); lottery agents work less
  for `φ > 0` and the two economies coincide for `φ = 0` (`exp_lotteries_work_less`,
  `exp_phi_zero`).
* **Prescott taxation (31.4.9)-(31.4.10)**, "we invite the readers to verify". The lottery
  outcome `ψ* = (1 − τ)/B` is an equilibrium (`eq_31_4_10`). For time averaging,
  `T* = (1 − τ)(φ + 1)/B` is the only interior critical point compatible with the government
  budget (`eq_31_4_9_foc`), but **lifetime income is convex in `T` and it is an equilibrium
  iff `(1 − τ)(1 + φ) ≤ log(1/τ)`** (`eq_31_4_9`): otherwise the agent prefers not to work and
  to live on the transfer. For `φ = 1`, `τ = 1/2`, `B = 2` it fails
  (`eq_31_4_9_counterexample`); for `φ = 1`, `τ = 1/8`, `B = 2` it holds
  (`eq_31_4_9_instance`).
* §31.4.4, "no discounting now matters": with `ρ = r > 0` and `φ > 0`, for every front-loaded
  career `[0, L]` and every longer career `[b, b + M]` with the same discounted disutility
  (such `b > 0` exists for every `M > L`), the later career earns strictly more
  (`exp_backload`); with `φ = 0` the two earn the same (`exp_backload_flat`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology MeasureTheory intervalIntegral

/-- **(31.4.2)**, LS p. 1329: `∫₀ᵀ Wt^φ dt = WT^{φ+1}/(φ + 1)` for `φ ≥ 0`, `T ≥ 0`. -/
theorem eq_31_4_2 {W φ T : ℝ} (hφ : 0 ≤ φ) :
    ∫ t in (0 : ℝ)..T, W * t ^ φ = W * T ^ (φ + 1) / (φ + 1) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith)]
  ring

/-- The log of lifetime income: `log(WT^{φ+1}/(φ + 1)) = log(W/(φ + 1)) + (φ + 1)log T`. -/
theorem exp_log_income {W φ T : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hT : 0 < T) :
    Real.log (W * T ^ (φ + 1) / (φ + 1)) = Real.log (W / (φ + 1)) + (φ + 1) * Real.log T := by
  rw [show W * T ^ (φ + 1) / (φ + 1) = W / (φ + 1) * T ^ (φ + 1) by ring,
    Real.log_mul (div_pos hW (by linarith)).ne' (Real.rpow_pos_of_pos hT _).ne',
    Real.log_rpow hT]

/-- **(31.4.5)**, LS p. 1329: the time-averaging career length `T = (φ + 1)/B` maximises
`log(WT^{φ+1}/(φ + 1)) − BT` over `T > 0` (it is interior when `B ≥ φ + 1`). -/
theorem eq_31_4_5 {W φ B : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) {T : ℝ} (hT : 0 < T) :
    Real.log (W * T ^ (φ + 1) / (φ + 1)) - B * T ≤
      Real.log (W * ((φ + 1) / B) ^ (φ + 1) / (φ + 1)) - B * ((φ + 1) / B) := by
  have hT' : 0 < (φ + 1) / B := div_pos (by linarith) hB
  rw [exp_log_income hW hφ hT, exp_log_income hW hφ hT']
  have := basic_logAffine_max (K := φ + 1) (a := 0) (b := 1) (B := B) (Rh := (φ + 1) / B)
    (by linarith) (by simpa using hT') (by field_simp; ring) (R := T) (by simpa using hT)
  unfold logAffine at this
  simp only [zero_add, one_mul] at this
  linarith

/-- **(31.4.8)**, LS p. 1330: the lottery planner's `ψ = 1/B` maximises
`log(ψW/(φ + 1)) − Bψ` over `ψ > 0`. -/
theorem eq_31_4_8 {W φ B : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) {ψ : ℝ} (hψ : 0 < ψ) :
    logAffine 1 0 (W / (φ + 1)) B ψ ≤ logAffine 1 0 (W / (φ + 1)) B (1 / B) := by
  have hb : 0 < W / (φ + 1) := div_pos hW (by linarith)
  refine basic_logAffine_max zero_le_one (by positivity) ?_ (by positivity)
  field_simp; ring

/-- **Whole-life assignments dominate** (LS p. 1330): for careers `T_j ∈ [0, 1]` over any
probability space of agents, total earnings `∫ WT_j^{φ+1}/(φ + 1)` are at most `ψW/(φ + 1)`
with `ψ = ∫ T_j`, which a lottery assigning a fraction `ψ` to work for life attains. -/
theorem exp_whole_life {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W φ : ℝ}
    (hW : 0 < W) (hφ : 0 ≤ φ) {T : Ω → ℝ} (hT : ∀ j, T j ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun j => W * T j ^ (φ + 1) / (φ + 1)) P) (hiT : Integrable T P) :
    ∫ j, W * T j ^ (φ + 1) / (φ + 1) ∂P ≤ (∫ j, T j ∂P) * (W / (φ + 1)) := by
  rw [← MeasureTheory.integral_mul_const]
  refine integral_mono hi (hiT.mul_const _) fun j => ?_
  have h1 : T j ^ (φ + 1) ≤ T j := by
    rw [Real.rpow_add_one' (hT j).1 (by linarith)]
    rcases (hT j).1.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.rpow_le_one (hT j).1 (hT j).2 hφ
      nlinarith
  simp only
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
  nlinarith

/-- LS p. 1330: **lottery agents work less**, `1/B < (φ + 1)/B` for `φ > 0`. -/
theorem exp_lotteries_work_less {φ B : ℝ} (hφ : 0 < φ) (hB : 0 < B) : 1 / B < (φ + 1) / B :=
  div_lt_div_of_pos_right (by linarith) hB

/-- LS pp. 1330-1331: with `φ = 0` the career length, the employment rate and the utilities of
the two economies coincide: `T = ψ = 1/B` and `log(WT) − BT = log(ψW) − Bψ`. -/
theorem exp_phi_zero {W B : ℝ} :
    (0 + 1) / B = 1 / B ∧
      Real.log (W * (1 / B) ^ ((0 : ℝ) + 1) / (0 + 1)) - B * (1 / B) =
        logAffine 1 0 (W / (0 + 1)) B (1 / B) := by
  refine ⟨by ring, ?_⟩
  unfold logAffine
  simp only [zero_add, Real.rpow_one, div_one, one_mul]

/-- **(31.4.10)**, LS p. 1331 ("the reader can verify"): with lump-sum rebates
`x = τψ*W/(φ + 1)`, the lottery planner's `ψ* = (1 − τ)/B` maximises
`log((1 − τ)ψW/(φ + 1) + x) − Bψ` over all `ψ` with positive consumption. -/
theorem eq_31_4_10 {W φ B τ : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) (hτ1 : τ < 1)
    {ψ : ℝ} (hψ : 0 < τ * ((1 - τ) / B) * W / (φ + 1) + (1 - τ) * W / (φ + 1) * ψ) :
    logAffine 1 (τ * ((1 - τ) / B) * W / (φ + 1)) ((1 - τ) * W / (φ + 1)) B ψ ≤
      logAffine 1 (τ * ((1 - τ) / B) * W / (φ + 1)) ((1 - τ) * W / (φ + 1)) B
        ((1 - τ) / B) := by
  have hφ1 : 0 < φ + 1 := by linarith
  have hτ : 0 < 1 - τ := by linarith
  refine basic_logAffine_max zero_le_one ?_ ?_ hψ
  · have : τ * ((1 - τ) / B) * W / (φ + 1) + (1 - τ) * W / (φ + 1) * ((1 - τ) / B) =
        (1 - τ) / B * W / (φ + 1) := by ring
    rw [this]; positivity
  · field_simp; ring

/-- The agent's Prescott-tax objective (31.4.9) is `plG` with `A = (1 − τ)W/(φ + 1)`,
`k = φ + 1`, and the first-order condition at `T* = (1 − τ)(φ + 1)/B` holds with the
balanced-budget transfer `x = τWT*^{φ+1}/(φ + 1)`. -/
theorem exp_foc_Tstar {W φ B τ : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) :
    plD ((τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1)) / ((1 - τ) * W / (φ + 1)))
      (φ + 1) ((1 - τ) * (φ + 1) / B) = (φ + 1) / B := by
  have hφ1 : 0 < φ + 1 := by linarith
  have hτ : 0 < 1 - τ := by linarith
  set Ts := (1 - τ) * (φ + 1) / B with hTs
  have hTs0 : 0 < Ts := by positivity
  have hA : 0 < (1 - τ) * W / (φ + 1) := by positivity
  have hx : 0 < τ * W * Ts ^ (φ + 1) / (φ + 1) := by
    have := Real.rpow_pos_of_pos hTs0 (φ + 1); positivity
  rw [pl_foc_iff hA hB hTs0]
  have hk : Ts ^ (φ + 1) = Ts ^ (φ + 1 - 1) * Ts := by
    rw [← Real.rpow_add_one hTs0.ne']; ring_nf
  rw [hk]
  have hp : 0 < Ts ^ (φ + 1 - 1) := Real.rpow_pos_of_pos hTs0 _
  rw [hTs]
  field_simp
  ring

/-- **(31.4.9)**, LS p. 1331, the first-order condition: an interior local maximum `T > 0` of
the agent's objective, at the transfer `x = τWT^{φ+1}/(φ + 1)` that `T` implies, is
`T = (1 − τ)(φ + 1)/B`. -/
theorem eq_31_4_9_foc {W φ B τ T : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hT : 0 < T)
    (hmax : IsLocalMax (plG ((1 - τ) * W / (φ + 1)) (τ * W * T ^ (φ + 1) / (φ + 1)) B (φ + 1))
      T) : T = (1 - τ) * (φ + 1) / B := by
  have hφ1 : 0 < φ + 1 := by linarith
  have hτ : 0 < 1 - τ := by linarith
  have hA : 0 < (1 - τ) * W / (φ + 1) := by positivity
  have hx : 0 < τ * W * T ^ (φ + 1) / (φ + 1) := by
    have := Real.rpow_pos_of_pos hT (φ + 1); positivity
  have h0 := hmax.hasDerivAt_eq_zero (pl_deriv (B := B) hA hx hT)
  have hD : plD (τ * W * T ^ (φ + 1) / (φ + 1) / ((1 - τ) * W / (φ + 1))) (φ + 1) T =
      (φ + 1) / B := by
    have hDp := pl_D_pos (k := φ + 1) (div_pos hx hA).le hT
    rw [sub_eq_zero, div_eq_iff hDp.ne'] at h0
    rw [eq_div_iff hB.ne']; linarith
  have hf := (pl_foc_iff hA hB hT).1 hD
  have hk : T ^ (φ + 1) = T ^ (φ + 1 - 1) * T := by
    rw [← Real.rpow_add_one hT.ne']; ring_nf
  rw [hk] at hf
  have hp : 0 < T ^ (φ + 1 - 1) := Real.rpow_pos_of_pos hT _
  rw [eq_div_iff hB.ne']
  field_simp at hf
  have : T ^ (φ + 1 - 1) * ((1 - τ) * (φ + 1)) = T ^ (φ + 1 - 1) * (T * B) := by
    nlinarith
  have := mul_left_cancel₀ hp.ne' this
  linarith

/-- The value at `T*` against not working: `g(T*) − g(0) = log(1/τ) − (1 − τ)(φ + 1)`. -/
theorem exp_value_gap {W φ B τ : ℝ} (hW : 0 < W) (hφ : 0 ≤ φ) (hB : 0 < B) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) :
    plG ((1 - τ) * W / (φ + 1)) (τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1)) B
        (φ + 1) ((1 - τ) * (φ + 1) / B) -
      plG ((1 - τ) * W / (φ + 1)) (τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1)) B
        (φ + 1) 0 = Real.log (1 / τ) - (1 - τ) * (φ + 1) := by
  have hφ1 : 0 < φ + 1 := by linarith
  have hτ : 0 < 1 - τ := by linarith
  set Ts := (1 - τ) * (φ + 1) / B with hTs
  have hTs0 : 0 < Ts := by positivity
  set P := Ts ^ (φ + 1) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hTs0 _
  unfold plG
  rw [Real.zero_rpow (by linarith)]
  have e1 : (1 - τ) * W / (φ + 1) * P + τ * W * P / (φ + 1) = (τ * W * P / (φ + 1)) * (1 / τ) := by
    field_simp; ring
  rw [e1, Real.log_mul (by positivity) (by positivity)]
  simp only [mul_zero, zero_add, sub_zero]
  rw [hTs]; field_simp; ring

/-- **(31.4.9) corrected**, LS p. 1331: for `φ > 0`, `τ ∈ (0, 1)` and `T* ≤ 1`, the career
length `T* = (1 − τ)(φ + 1)/B` maximises the agent's objective on `[0, 1]` (at the transfer it
implies) **iff** `(1 − τ)(1 + φ) ≤ log(1/τ)`. -/
theorem eq_31_4_9 {W φ B τ : ℝ} (hW : 0 < W) (hφ : 0 < φ) (hB : 0 < B) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hT1 : (1 - τ) * (φ + 1) / B ≤ 1) :
    (∀ T ∈ Icc (0 : ℝ) 1,
      plG ((1 - τ) * W / (φ + 1)) (τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1)) B
          (φ + 1) T ≤
        plG ((1 - τ) * W / (φ + 1)) (τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1)) B
          (φ + 1) ((1 - τ) * (φ + 1) / B)) ↔
      (1 - τ) * (1 + φ) ≤ Real.log (1 / τ) := by
  have hφ1 : 0 < φ + 1 := by linarith
  have hτ : 0 < 1 - τ := by linarith
  have hTs0 : 0 < (1 - τ) * (φ + 1) / B := by positivity
  have hA : 0 < (1 - τ) * W / (φ + 1) := by positivity
  have hx : 0 < τ * W * ((1 - τ) * (φ + 1) / B) ^ (φ + 1) / (φ + 1) := by
    have := Real.rpow_pos_of_pos hTs0 (φ + 1); positivity
  rw [pl_iff hA hx hB (by linarith) hTs0 hT1 (exp_foc_Tstar hW hφ.le hB hτ0 hτ1)]
  have := exp_value_gap hW hφ.le hB hτ0 hτ1
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Counterexample to (31.4.9)**: with `φ = 1`, `τ = 1/2`, `B = 2` (so `B ≥ φ + 1` and
`T* = 1/2`), not working (`T = 0`) beats `T*`, since `log 2 < 1`. -/
theorem eq_31_4_9_counterexample {W : ℝ} (hW : 0 < W) :
    plG ((1 - 1 / 2) * W / (1 + 1)) (1 / 2 * W * ((1 - 1 / 2) * (1 + 1) / 2) ^ ((1 : ℝ) + 1) /
        (1 + 1)) 2 (1 + 1) ((1 - 1 / 2) * (1 + 1) / 2) <
      plG ((1 - 1 / 2) * W / (1 + 1)) (1 / 2 * W * ((1 - 1 / 2) * (1 + 1) / 2) ^ ((1 : ℝ) + 1) /
        (1 + 1)) 2 (1 + 1) 0 := by
  have := exp_value_gap (φ := 1) (B := 2) (τ := 1 / 2) hW zero_le_one two_pos (by norm_num)
    (by norm_num)
  have hl : Real.log (1 / (1 / 2 : ℝ)) < (1 - 1 / 2) * (1 + 1) := by
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  linarith

/-- **An instance of (31.4.9)**: with `φ = 1`, `τ = 1/8`, `B = 2` (so `T* = 7/8`), `T*` is the
equilibrium career length, since `log 8 = 3 log 2 > 7/4`. -/
theorem eq_31_4_9_instance {W : ℝ} (hW : 0 < W) :
    ∀ T ∈ Icc (0 : ℝ) 1,
      plG ((1 - 1 / 8) * W / (1 + 1)) (1 / 8 * W * ((1 - 1 / 8) * (1 + 1) / 2) ^ ((1 : ℝ) + 1) /
          (1 + 1)) 2 (1 + 1) T ≤
        plG ((1 - 1 / 8) * W / (1 + 1)) (1 / 8 * W * ((1 - 1 / 8) * (1 + 1) / 2) ^
          ((1 : ℝ) + 1) / (1 + 1)) 2 (1 + 1) ((1 - 1 / 8) * (1 + 1) / 2) := by
  refine (eq_31_4_9 (φ := 1) (B := 2) (τ := 1 / 8) hW one_pos two_pos (by norm_num)
    (by norm_num) (by norm_num)).2 ?_
  rw [show (1 : ℝ) / (1 / 8) = 2 ^ 3 by norm_num, Real.log_pow]
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- The discounted length `G(M) = ∫₀ᴹ e^{−ρu} du`. -/
noncomputable def expG (ρ M : ℝ) : ℝ := ∫ u in (0 : ℝ)..M, Real.exp (-ρ * u)

/-- The discounted experience earnings `F(M) = ∫₀ᴹ e^{−ρu}u^φ du` (per unit of `W`). -/
noncomputable def expF (ρ φ M : ℝ) : ℝ := ∫ u in (0 : ℝ)..M, Real.exp (-ρ * u) * u ^ φ

theorem exp_cont_F (ρ φ : ℝ) (hφ : 0 ≤ φ) :
    Continuous fun u : ℝ => Real.exp (-ρ * u) * u ^ φ :=
  (by fun_prop : Continuous fun u : ℝ => Real.exp (-ρ * u)).mul
    (Real.continuous_rpow_const hφ)

/-- The present value of earnings of a career `[b, b + M]` is `e^{−ρb}WF(M)`. -/
theorem exp_shift {ρ φ W b M : ℝ} :
    ∫ t in b..b + M, Real.exp (-ρ * t) * (W * (t - b) ^ φ) =
      Real.exp (-ρ * b) * W * expF ρ φ M := by
  have := intervalIntegral.integral_comp_add_right
    (fun t => Real.exp (-ρ * t) * (W * (t - b) ^ φ)) (a := 0) (b := M) b
  simp only [zero_add, add_sub_cancel_right] at this
  rw [add_comm b M, ← this, expF, ← intervalIntegral.integral_const_mul]
  congr 1; funext u
  rw [show -ρ * (u + b) = -ρ * b + -ρ * u by ring, Real.exp_add]; ring

/-- The discounted disutility of a career `[b, b + M]` is `Be^{−ρb}G(M)`. -/
theorem exp_shift_G {ρ B b M : ℝ} :
    ∫ t in b..b + M, B * Real.exp (-ρ * t) = B * Real.exp (-ρ * b) * expG ρ M := by
  have := intervalIntegral.integral_comp_add_right (fun t => B * Real.exp (-ρ * t))
    (a := 0) (b := M) b
  simp only [zero_add] at this
  rw [add_comm b M, ← this, expG, ← intervalIntegral.integral_const_mul]
  congr 1; funext u
  rw [show -ρ * (u + b) = -ρ * b + -ρ * u by ring, Real.exp_add]; ring

/-- `F(M)G(L) > F(L)G(M)` for `0 < L < M`, `φ > 0`: the `e^{−ρu}`-weighted mean of `u^φ` over
`[0, M]` rises with `M`. -/
theorem exp_ratio_mono {ρ φ L M : ℝ} (hφ : 0 < φ) (hL : 0 < L) (hLM : L < M) :
    expF ρ φ L * expG ρ M < expF ρ φ M * expG ρ L := by
  have hcE : Continuous fun u : ℝ => Real.exp (-ρ * u) := by fun_prop
  have hcF := exp_cont_F ρ φ hφ.le
  have hiE : ∀ a b : ℝ, IntervalIntegrable (fun u => Real.exp (-ρ * u)) volume a b :=
    fun a b => hcE.intervalIntegrable a b
  have hiF : ∀ a b : ℝ, IntervalIntegrable (fun u => Real.exp (-ρ * u) * u ^ φ) volume a b :=
    fun a b => hcF.intervalIntegrable a b
  have hGsplit : expG ρ M = expG ρ L + ∫ u in L..M, Real.exp (-ρ * u) := by
    unfold expG; rw [integral_add_adjacent_intervals (hiE 0 L) (hiE L M)]
  have hFsplit : expF ρ φ M = expF ρ φ L + ∫ u in L..M, Real.exp (-ρ * u) * u ^ φ := by
    unfold expF; rw [integral_add_adjacent_intervals (hiF 0 L) (hiF L M)]
  -- `F(L) ≤ L^φ G(L)`
  have h1 : expF ρ φ L ≤ L ^ φ * expG ρ L := by
    unfold expF expG
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on hL.le (hiF 0 L) ((hiE 0 L).const_mul _) fun u hu => ?_
    have := Real.rpow_le_rpow hu.1 hu.2 hφ.le
    nlinarith [Real.exp_pos (-ρ * u)]
  -- `ΔF > L^φ ΔG`
  have h2 : L ^ φ * ∫ u in L..M, Real.exp (-ρ * u) <
      ∫ u in L..M, Real.exp (-ρ * u) * u ^ φ := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hLM
      (hcE.const_smul (L ^ φ) |>.continuousOn) hcF.continuousOn (fun u hu => ?_)
      ⟨M, ⟨hLM.le, le_rfl⟩, ?_⟩
    · have := Real.rpow_le_rpow hL.le hu.1.le hφ.le
      nlinarith [Real.exp_pos (-ρ * u)]
    · have := Real.rpow_lt_rpow hL.le hLM hφ
      nlinarith [Real.exp_pos (-ρ * M)]
  have hG : 0 < expG ρ L :=
    intervalIntegral_pos_of_pos_on (hiE 0 L) (fun _ _ => Real.exp_pos _) hL
  have hΔG : 0 < ∫ u in L..M, Real.exp (-ρ * u) :=
    intervalIntegral_pos_of_pos_on (hiE L M) (fun _ _ => Real.exp_pos _) hLM
  rw [hGsplit, hFsplit]
  nlinarith

/-- **§31.4.4, back-loading is strictly better**, LS pp. 1331-1332. Let `ρ = r > 0`, `φ > 0`,
`W > 0` and `0 < L < M`. There is a start date `b > 0` at which the career `[b, b + M]` has the
same discounted disutility as the front-loaded career `[0, L]`, and for every such `b` the later,
longer career has strictly larger present value of earnings. -/
theorem exp_backload {ρ φ W B L M : ℝ} (hρ : 0 < ρ) (hφ : 0 < φ) (hW : 0 < W) (hL : 0 < L)
    (hLM : L < M) :
    (∃ b > 0, ∫ t in b..b + M, B * Real.exp (-ρ * t) = ∫ t in (0 : ℝ)..L,
      B * Real.exp (-ρ * t)) ∧
    ∀ b, Real.exp (-ρ * b) * expG ρ M = expG ρ L →
      ∫ t in (0 : ℝ)..L, Real.exp (-ρ * t) * (W * t ^ φ) <
        ∫ t in b..b + M, Real.exp (-ρ * t) * (W * (t - b) ^ φ) := by
  have hcE : Continuous fun u : ℝ => Real.exp (-ρ * u) := by fun_prop
  have hG : 0 < expG ρ L :=
    intervalIntegral_pos_of_pos_on (hcE.intervalIntegrable 0 L) (fun _ _ => Real.exp_pos _) hL
  have hGM : expG ρ L < expG ρ M := by
    have hsplit : expG ρ M = expG ρ L + ∫ u in L..M, Real.exp (-ρ * u) := by
      unfold expG
      rw [integral_add_adjacent_intervals (hcE.intervalIntegrable 0 L)
        (hcE.intervalIntegrable L M)]
    have := intervalIntegral_pos_of_pos_on (hcE.intervalIntegrable L M)
      (fun _ _ => Real.exp_pos _) hLM
    linarith
  have hGM0 : 0 < expG ρ M := hG.trans hGM
  refine ⟨⟨-Real.log (expG ρ L / expG ρ M) / ρ, ?_, ?_⟩, fun b hb => ?_⟩
  · apply div_pos _ hρ
    rw [neg_pos]
    exact Real.log_neg (div_pos hG hGM0) ((div_lt_one hGM0).2 hGM)
  · have he : Real.exp (-ρ * (-Real.log (expG ρ L / expG ρ M) / ρ)) = expG ρ L / expG ρ M := by
      rw [show -ρ * (-Real.log (expG ρ L / expG ρ M) / ρ) = Real.log (expG ρ L / expG ρ M) by
        field_simp]
      exact Real.exp_log (div_pos hG hGM0)
    rw [exp_shift_G, he]
    have h0 := exp_shift_G (ρ := ρ) (B := B) (b := 0) (M := L)
    simp only [zero_add, mul_zero, Real.exp_zero, mul_one] at h0
    rw [h0]; field_simp
  · rw [exp_shift]
    have h0 := exp_shift (ρ := ρ) (φ := φ) (W := W) (b := 0) (M := L)
    simp only [zero_add, sub_zero, mul_zero, Real.exp_zero, one_mul] at h0
    rw [h0]
    have hr := exp_ratio_mono (ρ := ρ) hφ hL hLM
    have hF : 0 ≤ expF ρ φ M := integral_nonneg (by linarith) fun u hu =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1 _)
    -- `e^{−ρb} F(M) = F(M) G(L)/G(M) > F(L)`
    have : expF ρ φ L < Real.exp (-ρ * b) * expF ρ φ M := by
      have hb' : Real.exp (-ρ * b) = expG ρ L / expG ρ M := by
        rw [eq_div_iff hGM0.ne']; exact hb
      rw [hb', div_mul_eq_mul_div, lt_div_iff₀ hGM0]
      linarith
    nlinarith

/-- With a flat profile (`φ = 0`) the two careers of `exp_backload` earn the same
(LS p. 1331, the indifference of §31.2). -/
theorem exp_backload_flat {ρ W L M b : ℝ} (hb : Real.exp (-ρ * b) * expG ρ M = expG ρ L) :
    ∫ t in (0 : ℝ)..L, Real.exp (-ρ * t) * (W * t ^ (0 : ℝ)) =
      ∫ t in b..b + M, Real.exp (-ρ * t) * (W * (t - b) ^ (0 : ℝ)) := by
  rw [exp_shift]
  have h0 := exp_shift (ρ := ρ) (φ := 0) (W := W) (b := 0) (M := L)
  simp only [zero_add, sub_zero, mul_zero, Real.exp_zero, one_mul] at h0
  rw [h0]
  have hF : ∀ M, expF ρ 0 M = expG ρ M := fun M => by
    unfold expF expG; simp
  rw [hF, hF, ← hb]; ring

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The intensive margin

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.5,
pp. 1332-1336 (Prescott, Rogerson and Wallenius 2009). Hours `n ∈ [0, 1]` produce effective
labour `e(n) = max{n − n̲, 0}` with `n̲ ∈ (0, 1)`; `v` is increasing and convex, `v(0) = 0`.

**A correction.** The budget (31.5.2) and (31.5.8) integrate `n_j − n̲` over all agents,
which charges `−n̲` for every agent who does not work. Effective labour must be counted for
workers only; we use `e(n) = max{n − n̲, 0}`.

* The key inequality: under (31.5.6) and convexity, `v′(n̄)e(n) ≤ v(n)` for every
  `n ∈ [0, 1]` (`im_cost`): `v(n̄)/(n̄ − n̲)` is the least disutility per effective hour.
* **(31.5.3)-(31.5.4), sufficiency.** If `c̄ = w(n̄ − n̲)ψ` and `λ = u′(c̄)` satisfy (31.5.5a)
  and (31.5.5b), every allocation `(c_j, n_j)` of a continuum of agents (any probability space)
  meeting (31.5.2) is worth at most `u(c̄) − ψv(n̄)` (`eq_31_5_3`), attained by sending a set of
  measure `ψ` to work `n̄` (`im_attain`).
* (31.5.5a)-(31.5.6): at an interior optimum of the reduced problem the two first-order
  conditions hold, and dividing gives (31.5.6) (`eq_31_5_5`, `eq_31_5_6`).
* (31.5.7)-(31.5.10): the time-averaging agent's problem is the same problem with
  `P = Lebesgue on [0, 1]` (`eq_31_5_9`).
* An instance: `u = log`, `v(n) = 8n²`, `n̲ = 1/4`, `n̄ = 1/2`, `ψ = 1/2`, `c̄ = w/8`
  (`im_instance`).
* **Prescott taxation (31.5.11)-(31.5.15).** The first-order conditions (31.5.14a,b) and their
  ratio (31.5.15) (`eq_31_5_14`, `eq_31_5_15`); with (31.5.6) and the balanced budget, the plan
  `(n̄, T* = (1 − τ)/v(n̄))` maximises the agent's objective over all `(m, T)`, so the intensive
  margin does not respond to the tax (`im_prescott`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology MeasureTheory

/-- Effective labour `e(n) = max{n − n̲, 0}`. -/
noncomputable def imEff (nl n : ℝ) : ℝ := max (n - nl) 0

/-- **The least cost per effective hour.** If `v ≥ 0` on `[0, 1]`, `v` has the subgradient
`v′(n̄)` at `n̄` and `v′(n̄)(n̄ − n̲) = v(n̄)` (31.5.6), then `v′(n̄)e(n) ≤ v(n)` on `[0, 1]`. -/
theorem im_cost {v : ℝ → ℝ} {nl nb dv : ℝ} (hv0 : ∀ n ∈ Icc (0 : ℝ) 1, 0 ≤ v n)
    (hvsub : ∀ n ∈ Icc (0 : ℝ) 1, v nb + dv * (n - nb) ≤ v n)
    (h56 : dv * (nb - nl) = v nb) {n : ℝ} (hn : n ∈ Icc (0 : ℝ) 1) : dv * imEff nl n ≤ v n := by
  unfold imEff
  rcases le_total (n - nl) 0 with h | h
  · rw [max_eq_right h, mul_zero]; exact hv0 n hn
  · rw [max_eq_left h]
    have := hvsub n hn
    linarith

/-- **(31.5.3)-(31.5.4)**, LS p. 1333: **the planner's problem reduces to `(c̄, n̄, ψ)`.** Let
`c̄ = w(n̄ − n̲)ψ`, let `λ ≥ 0` be a supergradient of `u` at `c̄` on `S`, and let (31.5.5a)
`λw(n̄ − n̲) = v(n̄)` and (31.5.5b) `λw = v′(n̄)` hold with `v′(n̄)` a subgradient of `v ≥ 0`.
Then every allocation with `c_j ∈ S`, `n_j ∈ [0, 1]` and `∫c ≤ w∫e(n)` is worth at most
`u(c̄) − ψv(n̄)`. -/
theorem eq_31_5_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u v : ℝ → ℝ} {S : Set ℝ} {w nl nb ψ cb lam dv : ℝ} {c n : Ω → ℝ}
    (hlam : 0 ≤ lam) (hcb : cb = w * (nb - nl) * ψ)
    (hsup : ∀ x ∈ S, u x ≤ u cb + lam * (x - cb))
    (hv0 : ∀ m ∈ Icc (0 : ℝ) 1, 0 ≤ v m)
    (hvsub : ∀ m ∈ Icc (0 : ℝ) 1, v nb + dv * (m - nb) ≤ v m)
    (h55a : lam * w * (nb - nl) = v nb) (h55b : lam * w = dv)
    (hS : ∀ j, c j ∈ S) (hn : ∀ j, n j ∈ Icc (0 : ℝ) 1)
    (hiu : Integrable (fun j => u (c j)) P) (hic : Integrable c P)
    (hiv : Integrable (fun j => v (n j)) P) (hie : Integrable (fun j => imEff nl (n j)) P)
    (hbud : ∫ j, c j ∂P ≤ w * ∫ j, imEff nl (n j) ∂P) :
    ∫ j, (u (c j) - v (n j)) ∂P ≤ u cb - ψ * v nb := by
  have h56 : dv * (nb - nl) = v nb := by rw [← h55b]; exact h55a
  rw [integral_sub hiu hiv]
  have hU : ∫ j, u (c j) ∂P ≤ u cb + lam * (∫ j, c j ∂P - cb) := by
    have := integral_mono hiu ((integrable_const (u cb - lam * cb)).add (hic.const_mul lam))
      fun j => by
        have := hsup (c j) (hS j)
        simp only [Pi.add_apply]
        linarith
    simp only [Pi.add_apply] at this
    rw [integral_add (integrable_const _) (hic.const_mul lam), integral_const_mul,
      integral_const, probReal_univ, one_smul] at this
    linarith
  have hV : dv * ∫ j, imEff nl (n j) ∂P ≤ ∫ j, v (n j) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (hie.const_mul dv) hiv fun j => im_cost hv0 hvsub h56 (hn j)
  have h1 : lam * ∫ j, c j ∂P ≤ lam * (w * ∫ j, imEff nl (n j) ∂P) :=
    mul_le_mul_of_nonneg_left hbud hlam
  rw [← h55b] at hV
  have h2 : lam * cb = ψ * v nb := by rw [hcb, ← h55a]; ring
  linarith

/-- **Attainment** (LS p. 1333): all agents consume `c̄` and a set `A` of measure `ψ` works
`n̄ > n̲`; the budget holds with equality and the value is `u(c̄) − ψv(n̄)` (`v(0) = 0`). -/
theorem im_attain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u v : ℝ → ℝ} {w nl nb ψ cb : ℝ} {A : Set Ω} (hA : MeasurableSet A) (hPA : P.real A = ψ)
    (hv0 : v 0 = 0) (hnl : 0 ≤ nl) (hnb : nl < nb) (hcb : cb = w * (nb - nl) * ψ) :
    ∫ _j, cb ∂P = w * ∫ j, imEff nl (A.indicator (fun _ => nb) j) ∂P ∧
      ∫ j, (u cb - v (A.indicator (fun _ => nb) j)) ∂P = u cb - ψ * v nb := by
  have he : (fun j => imEff nl (A.indicator (fun _ => nb) j)) =
      A.indicator (fun _ => nb - nl) := by
    funext j
    by_cases hj : j ∈ A
    · simp [hj, imEff, max_eq_left (by linarith : 0 ≤ nb - nl)]
    · simp [hj, imEff, hnl]
  have hv : (fun j => u cb - v (A.indicator (fun _ => nb) j)) =
      fun j => u cb - A.indicator (fun _ => v nb) j := by
    funext j
    by_cases hj : j ∈ A <;> simp [hj, hv0]
  refine ⟨?_, ?_⟩
  · rw [he, integral_indicator hA, setIntegral_const, integral_const, probReal_univ, hPA,
      hcb]
    simp only [smul_eq_mul]; ring
  · rw [hv, integral_sub (integrable_const _) ((integrable_const _).indicator hA),
      integral_indicator hA, setIntegral_const, integral_const, probReal_univ, hPA]
    simp only [smul_eq_mul, one_mul]

/-- **(31.5.5a)-(31.5.5b)**, LS p. 1333: at an interior optimum of
`G(ψ, n̄) = u(ψw(n̄ − n̲)) − ψv(n̄)` (a local maximum in each argument),
`u′(c̄)w(n̄ − n̲) = v(n̄)` and `u′(c̄)wψ = ψv′(n̄)`. -/
theorem eq_31_5_5 {u v : ℝ → ℝ} {w nl nb ψ du dv : ℝ}
    (hu : HasDerivAt u du (ψ * w * (nb - nl))) (hv : HasDerivAt v dv nb)
    (hψ : IsLocalMax (fun p => u (p * w * (nb - nl)) - p * v nb) ψ)
    (hn : IsLocalMax (fun m => u (ψ * w * (m - nl)) - ψ * v m) nb) :
    du * (w * (nb - nl)) = v nb ∧ du * (w * ψ) = ψ * dv := by
  constructor
  · have h1 : HasDerivAt (fun p => p * w * (nb - nl)) (w * (nb - nl)) ψ := by
      have := ((hasDerivAt_id ψ).mul_const w).mul_const (nb - nl)
      simpa using this
    have h2 := (hu.comp ψ h1).sub ((hasDerivAt_id ψ).mul_const (v nb))
    have := hψ.hasDerivAt_eq_zero h2
    simp only [one_mul] at this
    linarith
  · have h1 : HasDerivAt (fun m => ψ * w * (m - nl)) (ψ * w) nb := by
      have := ((hasDerivAt_id nb).sub_const nl).const_mul (ψ * w)
      simpa using this
    have h2 := (hu.comp nb h1).sub (hv.const_mul ψ)
    have := hn.hasDerivAt_eq_zero h2
    linarith

/-- **(31.5.6)**, LS p. 1334: dividing (31.5.5a) by (31.5.5b) (`ψ > 0`, `n̄ > n̲`),
`v′(n̄) = v(n̄)/(n̄ − n̲)`; `n̄` depends on neither `c̄` nor `ψ`. -/
theorem eq_31_5_6 {v : ℝ → ℝ} {w nl nb ψ du dv : ℝ} (hψ : 0 < ψ) (hnb : nl < nb)
    (h55a : du * (w * (nb - nl)) = v nb) (h55b : du * (w * ψ) = ψ * dv) :
    dv = v nb / (nb - nl) := by
  rw [eq_div_iff (by linarith)]
  have : du * w = dv := by
    have := mul_right_cancel₀ hψ.ne' (by linarith : du * w * ψ = dv * ψ)
    exact this
  rw [← this]; linarith

/-- **(31.5.7)-(31.5.10)**, LS p. 1334: **time averaging is the same problem**, with agents
replaced by instants `t ∈ [0, 1]` (`P` = Lebesgue measure on `[0, 1]`): under the hypotheses of
`eq_31_5_3`, every lifetime plan meeting (31.5.8) is worth at most `u(c̄) − Tv(n̄)`, `T = ψ`. -/
theorem eq_31_5_9 {u v : ℝ → ℝ} {S : Set ℝ} {w nl nb T cb lam dv : ℝ} {c n : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hcb : cb = w * (nb - nl) * T)
    (hsup : ∀ x ∈ S, u x ≤ u cb + lam * (x - cb))
    (hv0 : ∀ m ∈ Icc (0 : ℝ) 1, 0 ≤ v m)
    (hvsub : ∀ m ∈ Icc (0 : ℝ) 1, v nb + dv * (m - nb) ≤ v m)
    (h55a : lam * w * (nb - nl) = v nb) (h55b : lam * w = dv)
    (hS : ∀ t, c t ∈ S) (hn : ∀ t, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntegrableOn (fun t => u (c t)) (Icc 0 1)) (hic : IntegrableOn c (Icc 0 1))
    (hiv : IntegrableOn (fun t => v (n t)) (Icc 0 1))
    (hie : IntegrableOn (fun t => imEff nl (n t)) (Icc 0 1))
    (hbud : ∫ t in Icc (0 : ℝ) 1, c t ≤ w * ∫ t in Icc (0 : ℝ) 1, imEff nl (n t)) :
    ∫ t in Icc (0 : ℝ) 1, (u (c t) - v (n t)) ≤ u cb - T * v nb := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  exact eq_31_5_3 hlam hcb hsup hv0 hvsub h55a h55b hS hn hiu hic hiv hie hbud

/-- **An instance** of (31.5.5a)-(31.5.6): `u = log`, `v(n) = 8n²`, `n̲ = 1/4`, `n̄ = 1/2`,
`ψ = 1/2`, `c̄ = w/8`, `λ = 8/w`: `λ` is a supergradient of `log` at `c̄`, `16n̄ = 8` is a
subgradient of `v` at `n̄`, and (31.5.5a), (31.5.5b) hold. -/
theorem im_instance {w : ℝ} (hw : 0 < w) :
    w / 8 = w * (1 / 2 - 1 / 4) * (1 / 2) ∧
    (∀ x ∈ Ioi (0 : ℝ), Real.log x ≤ Real.log (w / 8) + 8 / w * (x - w / 8)) ∧
    (∀ m ∈ Icc (0 : ℝ) 1, 0 ≤ 8 * m ^ 2) ∧
    (∀ m ∈ Icc (0 : ℝ) 1, 8 * (1 / 2) ^ 2 + 8 * (m - 1 / 2) ≤ 8 * m ^ 2) ∧
    8 / w * w * (1 / 2 - 1 / 4) = 8 * (1 / 2 : ℝ) ^ 2 ∧ 8 / w * w = 8 := by
  refine ⟨by ring, fun x hx => ?_, fun m _ => by positivity,
    fun m _ => by nlinarith [sq_nonneg (m - 1 / 2)], by field_simp; norm_num, by field_simp⟩
  have := basic_log_le_tangent hx (div_pos hw (by norm_num : (0 : ℝ) < 8))
  have e : (x - w / 8) / (w / 8) = 8 / w * (x - w / 8) := by field_simp
  linarith

/-- **(31.5.14a)-(31.5.14b)**, LS p. 1335: at an interior optimum of
`log((1 − τ)w(n̄ − n̲)T + x) − Tv(n̄)` (a local maximum in `T` and in `n̄`), with
`I = (1 − τ)w(n̄ − n̲)T + x > 0`: `(1 − τ)w(n̄ − n̲)/I = v(n̄)` and `(1 − τ)wT/I = Tv′(n̄)`. -/
theorem eq_31_5_14 {v : ℝ → ℝ} {τ w nl nb x T dv : ℝ} (hv : HasDerivAt v dv nb)
    (hI : 0 < (1 - τ) * w * (nb - nl) * T + x)
    (hT : IsLocalMax (fun T' => Real.log ((1 - τ) * w * (nb - nl) * T' + x) - T' * v nb) T)
    (hn : IsLocalMax (fun m => Real.log ((1 - τ) * w * (m - nl) * T + x) - T * v m) nb) :
    (1 - τ) * w * (nb - nl) / ((1 - τ) * w * (nb - nl) * T + x) = v nb ∧
      (1 - τ) * w * T / ((1 - τ) * w * (nb - nl) * T + x) = T * dv := by
  constructor
  · have h1 : HasDerivAt (fun T' => (1 - τ) * w * (nb - nl) * T' + x) ((1 - τ) * w * (nb - nl))
        T := by
      simpa using ((hasDerivAt_id T).const_mul ((1 - τ) * w * (nb - nl))).add_const x
    have h2 := (h1.log hI.ne').sub ((hasDerivAt_id T).mul_const (v nb))
    have := hT.hasDerivAt_eq_zero h2
    simp only [one_mul] at this
    linarith
  · have h1 : HasDerivAt (fun m => (1 - τ) * w * (m - nl) * T + x) ((1 - τ) * w * T) nb := by
      have := (((hasDerivAt_id nb).sub_const nl).const_mul ((1 - τ) * w)).mul_const T
      simpa using this.add_const x
    have h2 := (h1.log hI.ne').sub (hv.const_mul T)
    have := hn.hasDerivAt_eq_zero h2
    linarith

/-- **(31.5.15)**, LS p. 1335: dividing (31.5.14a) by (31.5.14b) gives (31.5.6),
`v′(n̄) = v(n̄)/(n̄ − n̲)`, whatever the tax. -/
theorem eq_31_5_15 {v : ℝ → ℝ} {τ w nl nb x T dv : ℝ} (hτ : τ < 1) (hT : 0 < T)
    (hnb : nl < nb) (hI : 0 < (1 - τ) * w * (nb - nl) * T + x)
    (h14a : (1 - τ) * w * (nb - nl) / ((1 - τ) * w * (nb - nl) * T + x) = v nb)
    (h14b : (1 - τ) * w * T / ((1 - τ) * w * (nb - nl) * T + x) = T * dv) :
    dv = v nb / (nb - nl) := by
  have hτ' : 0 < 1 - τ := by linarith
  set I := (1 - τ) * w * (nb - nl) * T + x
  rw [div_eq_iff hI.ne'] at h14a h14b
  rw [eq_div_iff (by linarith)]
  have e1 : (1 - τ) * w = dv * I :=
    mul_left_cancel₀ hT.ne' (by linear_combination h14b)
  have e2 : I * (dv * (nb - nl)) = I * v nb := by linear_combination h14a - (nb - nl) * e1
  exact mul_left_cancel₀ hI.ne' e2

/-- **Prescott taxation with an intensive margin** (LS p. 1335): under (31.5.6) with `v′(n̄)` a
subgradient of `v ≥ 0` and `v(n̄) > 0`, and the balanced budget `x = τw(n̄ − n̲)T*` (31.5.11),
the plan `(n̄, T* = (1 − τ)/v(n̄))` maximises `log((1 − τ)we(m)T + x) − Tv(m)` over all
`m ∈ [0, 1]` and `T ≥ 0` with positive consumption: hours stay at `n̄` and only the career
length responds to `τ`. -/
theorem im_prescott {v : ℝ → ℝ} {τ w nl nb dv : ℝ} (hτ : τ < 1) (hw : 0 < w) (hnb : nl < nb)
    (hv0 : ∀ m ∈ Icc (0 : ℝ) 1, 0 ≤ v m)
    (hvsub : ∀ m ∈ Icc (0 : ℝ) 1, v nb + dv * (m - nb) ≤ v m)
    (h56 : dv * (nb - nl) = v nb) (hvpos : 0 < v nb) {m T : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (hT : 0 ≤ T)
    (hc : 0 < (1 - τ) * w * imEff nl m * T + τ * w * (nb - nl) * ((1 - τ) / v nb)) :
    Real.log ((1 - τ) * w * imEff nl m * T + τ * w * (nb - nl) * ((1 - τ) / v nb)) -
        T * v m ≤
      Real.log ((1 - τ) * w * imEff nl nb * ((1 - τ) / v nb) +
        τ * w * (nb - nl) * ((1 - τ) / v nb)) - (1 - τ) / v nb * v nb := by
  have hτ' : 0 < 1 - τ := by linarith
  have hnbl : 0 < nb - nl := by linarith
  have heff : imEff nl nb = nb - nl := by unfold imEff; rw [max_eq_left hnbl.le]
  have hcost := mul_le_mul_of_nonneg_left (im_cost hv0 hvsub h56 hm) hT
  set x := τ * w * (nb - nl) * ((1 - τ) / v nb) with hx
  set ys := (nb - nl) * ((1 - τ) / v nb) with hys
  have hys0 : 0 < ys := by positivity
  have hsum : x + (1 - τ) * w * ys = w * ys := by rw [hx, hys]; ring
  have hdvys : dv * ys = 1 - τ := by
    rw [hys, ← mul_assoc, h56]; field_simp
  have hmax := basic_logAffine_max (K := 1) (a := x) (b := (1 - τ) * w) (B := dv) (Rh := ys)
    zero_le_one (by rw [hsum]; positivity) (by rw [hsum]; linear_combination (-w) * hdvys)
    (R := imEff nl m * T) (by linarith)
  unfold logAffine at hmax
  rw [heff, show (1 - τ) * w * (nb - nl) * ((1 - τ) / v nb) = (1 - τ) * w * ys by rw [hys]; ring,
    show (1 - τ) / v nb * v nb = dv * ys by rw [hdvys]; field_simp]
  have e1 : (1 - τ) * w * imEff nl m * T + x = x + (1 - τ) * w * (imEff nl m * T) := by ring
  rw [e1, add_comm ((1 - τ) * w * ys) x]
  nlinarith

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Ben-Porath human capital

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.6,
pp. 1337-1343. Investing `m ≥ 0` goods once gives human capital `h = m^γ`, `γ ∈ (0, 1)`;
labour income is taxed at `τ ∈ (0, 1)` and a fraction `ε ∈ [0, 1]` of `m` is deductible, so
lifetime income is `I(m, T) = (1 − τ)wm^γT − (1 − τε)m` (31.6.3).

* (31.6.4a): for each `T > 0`, `m*(T)` with `m*^{1−γ} = γ(1−τ)wT/(1 − τε)` maximises `I(·, T)`
  (`eq_31_6_4a`, by the weighted AM-GM inequality), and `I(m*(T), T) = A′T^{1/(1−γ)}`
  (`hc_Ystar`). (31.6.4b) holds at the optimum (`eq_31_6_4b`).
* (31.6.5): `T = 1/((1 − γ)B)` and `m*(T)` maximise `log I(m, T) − BT` (`eq_31_6_5`); with
  `ε = 1` investment does not depend on `τ` (`hc_eps1_invariant`);
  with `ε = 0`, `h = [γ(1 − τ)wT]^{γ/(1−γ)}` (`hc_h_eps0`), whose elasticity with respect to
  `1 − τ` is `γ/(1 − γ)` (`hc_elasticity`).
* Lotteries (31.6.6)-(31.6.8): `m^{1−γ} = γ(1 − τ)w/(1 − τε)` and `ψ = 1/B` (`eq_31_6_8`);
  lottery agents work less and invest more (`hc_lottery_less`, `hc_lottery_invest_more`).
* **Prescott taxation (31.6.9)-(31.6.14).** The `m`-condition is unchanged (`eq_31_6_11`);
  at the budget-balancing transfer (31.6.9), `T*` of (31.6.13) satisfies (31.6.12) and the
  first-order condition (`eq_31_6_12`, `hc_foc_Tstar`). **As with (31.4.9), income is convex in
  `T` and `T*` is an equilibrium iff `BT* ≤ log(k/(k − BT*))`, `k = 1/(1 − γ)`**
  (`eq_31_6_13`); it fails for `ε = 1`, `γ = τ = 1/2`, `B = 2` (`eq_31_6_13_counterexample`)
  and holds for `ε = 1`, `γ = 1/2`, `τ = 1/8`, `B = 2` (`eq_31_6_13_instance`). (31.6.14) at `ε = 1`
  (`eq_31_6_14`); the career is shorter than without rebates (`hc_shorter`).
* The lottery case (31.6.15)-(31.6.16), "left as an exercise": `ψ*` is the planner's optimum
  (`eq_31_6_15`), `ψ* < 1/B` (`hc_psi_lt`), and `ψ* = (1 − τ)/B` at `ε = 1` (`eq_31_6_16`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

/-- Lifetime income (31.6.3), `I(m, T) = (1 − τ)wm^γT − (1 − τε)m`. -/
noncomputable def hcInc (τ ε w γ m T : ℝ) : ℝ := (1 - τ) * w * m ^ γ * T - (1 - τ * ε) * m

/-- The coefficient `a = γ(1 − τ)w/(1 − τε)` of (31.6.4a). -/
noncomputable def hcA (τ ε w γ : ℝ) : ℝ := γ * (1 - τ) * w / (1 - τ * ε)

/-- The investment `m*(T) = (aT)^{1/(1−γ)}`, i.e. `m*^{1−γ} = aT` (31.6.4a). -/
noncomputable def hcMs (a γ T : ℝ) : ℝ := (a * T) ^ (1 - γ)⁻¹

/-- `A′ = (1 − γ)(1 − τ)wa^{γ/(1−γ)}`, so that `I(m*(T), T) = A′T^{1/(1−γ)}`. -/
noncomputable def hcAp (τ ε w γ : ℝ) : ℝ :=
  (1 - γ) * (1 - τ) * w * hcA τ ε w γ ^ ((1 - γ)⁻¹ * γ)

theorem hc_one_sub_te_pos {τ ε : ℝ} (hτ1 : τ < 1) (hε1 : ε ≤ 1) (hτ0 : 0 ≤ τ) :
    0 < 1 - τ * ε := by nlinarith

theorem hc_A_pos {τ ε w γ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) : 0 < hcA τ ε w γ := by
  unfold hcA
  have := hc_one_sub_te_pos hτ1 hε1 hτ0
  have : 0 < 1 - τ := by linarith
  positivity

/-- `m*(T)^{1−γ} = aT`. -/
theorem hc_Ms_pow {a γ T : ℝ} (hγ1 : γ < 1) (h : 0 ≤ a * T) : hcMs a γ T ^ (1 - γ) = a * T := by
  unfold hcMs; exact Real.rpow_inv_rpow h (by linarith)

theorem hc_Ms_pos {a γ T : ℝ} (h : 0 < a * T) : 0 < hcMs a γ T := Real.rpow_pos_of_pos h _

/-- **The weighted AM-GM step**: if `γAm*^{γ−1} = c`, then `m*` maximises `Am^γ − cm` over
`m ≥ 0`. -/
theorem hc_inc_max {A c γ ms : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hms : 0 < ms)
    (hfoc : γ * A * ms ^ (γ - 1) = c) {m : ℝ} (hm : 0 ≤ m) :
    A * m ^ γ - c * m ≤ A * ms ^ γ - c * ms := by
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hγ0.le (by linarith : 0 ≤ 1 - γ) hm
    hms.le (by ring)
  have hq : 0 < ms ^ (γ - 1) := Real.rpow_pos_of_pos hms _
  have h1 : ms ^ (1 - γ) * ms ^ (γ - 1) = 1 := by
    rw [← Real.rpow_add hms]; simp
  have h2 : ms ^ (γ - 1) * ms = ms ^ γ := by
    rw [← Real.rpow_add_one hms.ne']; ring_nf
  have h3 := mul_le_mul_of_nonneg_left hamgm (mul_pos hA hq).le
  have h4 : A * ms ^ (γ - 1) * (m ^ γ * ms ^ (1 - γ)) = A * m ^ γ := by
    rw [show A * ms ^ (γ - 1) * (m ^ γ * ms ^ (1 - γ)) =
      A * m ^ γ * (ms ^ (1 - γ) * ms ^ (γ - 1)) by ring, h1, mul_one]
  rw [h4] at h3
  have h5 : A * ms ^ (γ - 1) * (γ * m + (1 - γ) * ms) = c * m + (1 - γ) * A * ms ^ γ := by
    rw [← hfoc, ← h2]; ring
  rw [h5] at h3
  have h6 : A * ms ^ γ - c * ms = (1 - γ) * A * ms ^ γ := by
    rw [← hfoc, ← h2]; ring
  linarith

/-- The first-order condition for `m*(T)`: `γ(1 − τ)wT · m*^{γ−1} = 1 − τε`. -/
theorem hc_Ms_foc {τ ε w γ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) :
    γ * ((1 - τ) * w * T) * hcMs (hcA τ ε w γ) γ T ^ (γ - 1) = 1 - τ * ε := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  have hp := hc_Ms_pow (T := T) hγ1 (mul_pos ha hT).le
  have hms := hc_Ms_pos (γ := γ) (mul_pos ha hT)
  have : hcMs (hcA τ ε w γ) γ T ^ (γ - 1) = (hcA τ ε w γ * T)⁻¹ := by
    rw [show γ - 1 = -(1 - γ) by ring, Real.rpow_neg hms.le, hp]
  rw [this]
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0
  have : (1 - τ) ≠ 0 := by linarith
  unfold hcA
  field_simp

/-- **(31.6.4a)**, LS p. 1338: for `T > 0`, `m*(T)` maximises lifetime income `I(·, T)` over
`m ≥ 0`. -/
theorem eq_31_6_4a {τ ε w γ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) {m : ℝ} (hm : 0 ≤ m) :
    hcInc τ ε w γ m T ≤ hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ T) T := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  have h := hc_inc_max (A := (1 - τ) * w * T) (c := 1 - τ * ε) (by
    have : 0 < 1 - τ := by linarith
    positivity) hγ0 hγ1 (hc_Ms_pos (mul_pos ha hT))
    (hc_Ms_foc hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT) hm
  unfold hcInc
  linarith

/-- **The maximal income** `I(m*(T), T) = A′T^{1/(1−γ)}` for `T > 0`. -/
theorem hc_Ystar {τ ε w γ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) :
    hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ T) T = hcAp τ ε w γ * T ^ (1 - γ)⁻¹ := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  set ms := hcMs (hcA τ ε w γ) γ T
  have hms : 0 < ms := hc_Ms_pos (mul_pos ha hT)
  have hfoc := hc_Ms_foc hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT
  have h2 : ms ^ (γ - 1) * ms = ms ^ γ := by
    rw [← Real.rpow_add_one hms.ne']; ring_nf
  -- `I(m*) = (1 − γ)(1 − τ)wT m*^γ`
  have hv : hcInc τ ε w γ ms T = (1 - γ) * ((1 - τ) * w * T) * ms ^ γ := by
    unfold hcInc; rw [← hfoc, ← h2]; ring
  -- `m*^γ = a^{kγ}T^{kγ}`
  have hg : ms ^ γ = hcA τ ε w γ ^ ((1 - γ)⁻¹ * γ) * T ^ ((1 - γ)⁻¹ * γ) := by
    simp only [ms, hcMs]
    rw [← Real.rpow_mul (mul_pos ha hT).le, Real.mul_rpow ha.le hT.le]
  have hk : T * T ^ ((1 - γ)⁻¹ * γ) = T ^ (1 - γ)⁻¹ := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    field_simp [show (1 - γ) ≠ 0 by linarith]
    ring
  rw [hv, hg, hcAp, ← hk]; ring

/-- **(31.6.4b)**, LS p. 1338: at `T* = 1/((1 − γ)B)` and `m* = m*(T*)`,
`T* = 1/B + ((1 − τε)/(1 − τ))m*^{1−γ}/w`. -/
theorem eq_31_6_4b {τ ε w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) :
    1 / ((1 - γ) * B) = 1 / B + (1 - τ * ε) / (1 - τ) *
      hcMs (hcA τ ε w γ) γ (1 / ((1 - γ) * B)) ^ (1 - γ) / w := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  have hT : 0 < 1 / ((1 - γ) * B) := by
    have : 0 < 1 - γ := by linarith
    positivity
  rw [hc_Ms_pow hγ1 (mul_pos ha hT).le]
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0
  have : (1 - τ) ≠ 0 := by linarith
  have : (1 - γ) ≠ 0 := by linarith
  unfold hcA
  field_simp
  ring

/-- `log I(m*(T), T) = log A′ + k log T` with `k = 1/(1 − γ)`. -/
theorem hc_log_Ystar {τ ε w γ T : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) :
    Real.log (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ T) T) =
      Real.log (hcAp τ ε w γ) + (1 - γ)⁻¹ * Real.log T := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  have hAp : 0 < hcAp τ ε w γ := by
    unfold hcAp
    have : 0 < 1 - γ := by linarith
    have : 0 < 1 - τ := by linarith
    have := Real.rpow_pos_of_pos ha ((1 - γ)⁻¹ * γ)
    positivity
  rw [hc_Ystar hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT, Real.log_mul hAp.ne'
    (Real.rpow_pos_of_pos hT _).ne', Real.log_rpow hT]

/-- **(31.6.5)**, LS p. 1339: `T* = 1/((1 − γ)B)` with `m*(T*)` maximises
`log I(m, T) − BT` over all `m ≥ 0`, `T > 0` with positive consumption; the career length is
invariant to the tax. -/
theorem eq_31_6_5 {τ ε w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) {m T : ℝ} (hm : 0 ≤ m) (hT : 0 < T)
    (hI : 0 < hcInc τ ε w γ m T) :
    Real.log (hcInc τ ε w γ m T) - B * T ≤
      Real.log (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ (1 / ((1 - γ) * B)))
        (1 / ((1 - γ) * B))) - B * (1 / ((1 - γ) * B)) := by
  have hγ' : 0 < 1 - γ := by linarith
  have hTs : 0 < 1 / ((1 - γ) * B) := by positivity
  have h1 := Real.log_le_log hI (eq_31_6_4a hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT hm)
  rw [hc_log_Ystar hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT] at h1
  rw [hc_log_Ystar hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hTs]
  have h2 := basic_logAffine_max (K := (1 - γ)⁻¹) (a := 0) (b := 1) (B := B)
    (Rh := 1 / ((1 - γ) * B)) (by positivity) (by simpa using hTs) (by field_simp; ring)
    (R := T) (by simpa using hT)
  unfold logAffine at h2
  simp only [zero_add, one_mul] at h2
  linarith

/-- LS p. 1339: with full deductibility `ε = 1` the investment rule does not depend on the
tax: `a = γ(1 − τ)w/(1 − τ) = γw`, so `m*(T) = (γwT)^{1/(1−γ)}`. -/
theorem hc_eps1_invariant {τ w γ : ℝ} (hτ1 : τ < 1) : hcA τ 1 w γ = γ * w := by
  unfold hcA
  have : (1 - τ) ≠ 0 := by linarith
  rw [mul_one]
  field_simp

/-- LS p. 1339: with `ε = 0`, `h = m*^γ = [γ(1 − τ)wT]^{γ/(1−γ)}`. -/
theorem hc_h_eps0 {τ w γ T : ℝ} (hτ1 : τ < 1) (hw : 0 < w) (hγ0 : 0 < γ) (hT : 0 < T) :
    hcMs (hcA τ 0 w γ) γ T ^ γ = (γ * (1 - τ) * w * T) ^ (γ / (1 - γ)) := by
  unfold hcMs hcA
  have : 0 < γ * (1 - τ) * w / (1 - τ * 0) * T := by
    have : 0 < 1 - τ := by linarith
    simp only [mul_zero, sub_zero, div_one]; positivity
  rw [← Real.rpow_mul this.le]
  simp only [mul_zero, sub_zero, div_one]
  congr 1
  field_simp

/-- **The elasticity `γ/(1 − γ)`** (LS p. 1339): a quantity `K(1 − τ)^e` has elasticity `e`
with respect to `1 − τ`: `d log(K e^{se})/ds = e` with `s = log(1 − τ)`. -/
theorem hc_elasticity {K e : ℝ} (hK : 0 < K) (s : ℝ) :
    HasDerivAt (fun s => Real.log (K * Real.exp s ^ e)) e s := by
  have : (fun s => Real.log (K * Real.exp s ^ e)) = fun s => Real.log K + e * s := by
    funext s
    rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos (Real.exp_pos s) _).ne',
      Real.log_rpow (Real.exp_pos s), Real.log_exp]
  rw [this]
  simpa using ((hasDerivAt_id s).const_mul e).const_add (Real.log K)

/-- With `ε = 0`, `h = (1 − τ)^{γ/(1−γ)} (γwT)^{γ/(1−γ)}`: proportional to
`(1 − τ)^{γ/(1−γ)}`, elasticity `γ/(1 − γ)` (LS p. 1339). -/
theorem hc_h_eps0_factor {τ w γ T : ℝ} (hτ1 : τ < 1) (hw : 0 < w) (hγ0 : 0 < γ)
    (hT : 0 < T) :
    hcMs (hcA τ 0 w γ) γ T ^ γ = (γ * w * T) ^ (γ / (1 - γ)) * (1 - τ) ^ (γ / (1 - γ)) := by
  rw [hc_h_eps0 hτ1 hw hγ0 hT, ← Real.mul_rpow (by positivity) (by linarith)]
  congr 1; ring

/-- **(31.6.8)**, LS p. 1340: the lottery planner's `m_L = m*(1)` (31.6.8a) and `ψ = 1/B`
(31.6.8b) maximise `log(ψI(m, 1)) − Bψ` over `m ≥ 0`, `ψ > 0` with positive consumption. -/
theorem eq_31_6_8 {τ ε w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) {m ψ : ℝ} (hm : 0 ≤ m) (hψ : 0 < ψ)
    (hI : 0 < ψ * hcInc τ ε w γ m 1) :
    Real.log (ψ * hcInc τ ε w γ m 1) - B * ψ ≤
      Real.log (1 / B * hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1) - B * (1 / B) := by
  have hle := eq_31_6_4a hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 one_pos hm
  have hIs : 0 < hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1 := by
    have := (pos_iff_pos_of_mul_pos hI).1 hψ; linarith
  have h1 := Real.log_le_log hI (mul_le_mul_of_nonneg_left hle hψ.le)
  have h2 := basic_logAffine_max (K := 1) (a := 0) (b := hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1)
    (B := B) (Rh := 1 / B) zero_le_one (by positivity) (by field_simp; ring) (R := ψ)
    (by positivity)
  unfold logAffine at h2
  simp only [zero_add, one_mul] at h2
  rw [mul_comm (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1) ψ,
    mul_comm (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1) (1 / B)] at h2
  linarith

/-- LS p. 1340: **lottery agents work less**, `1/B < 1/((1 − γ)B)`. -/
theorem hc_lottery_less {γ B : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) :
    1 / B < 1 / ((1 - γ) * B) := by
  apply one_div_lt_one_div_of_lt (by nlinarith); nlinarith

/-- LS pp. 1340-1341: **the planner invests more per worker** when the time-averaging career
`T* < 1`: `m*(T*) < m*(1)`. -/
theorem hc_lottery_invest_more {a γ T : ℝ} (ha : 0 < a) (hγ1 : γ < 1) (hT : 0 < T)
    (hT1 : T < 1) : hcMs a γ T < hcMs a γ 1 := by
  unfold hcMs
  exact Real.rpow_lt_rpow (by positivity) (by nlinarith) (inv_pos.2 (by linarith))

/-- **(31.6.11)**, LS p. 1341: with a lump-sum transfer `x` the investment condition is
unchanged: `m*(T)` maximises `log(I(m, T) + x)` over `m ≥ 0`. -/
theorem eq_31_6_11 {τ ε w γ T x : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) {m : ℝ} (hm : 0 ≤ m)
    (hc : 0 < hcInc τ ε w γ m T + x) :
    Real.log (hcInc τ ε w γ m T + x) ≤
      Real.log (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ T) T + x) :=
  Real.log_le_log hc (by linarith [eq_31_6_4a hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hT hm])

/-- `T*` of (31.6.13). -/
noncomputable def hcTs (τ ε γ B : ℝ) : ℝ := (1 - τ) / ((1 - γ * ((1 - τ) / (1 - τ * ε))) * B)

/-- The balanced-budget transfer (31.6.9), `x = τwh*T* − τεm*`. -/
noncomputable def hcX (τ ε w γ B : ℝ) : ℝ :=
  τ * w * hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B) ^ γ * hcTs τ ε γ B -
    τ * ε * hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B)

theorem hc_denom_pos {τ ε γ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε1 : ε ≤ 1)
    (hγ1 : γ < 1) (hγ0 : 0 < γ) : 0 < 1 - γ * ((1 - τ) / (1 - τ * ε)) := by
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0
  have : (1 - τ) / (1 - τ * ε) ≤ 1 := (div_le_one h1).2 (by nlinarith)
  nlinarith

theorem hc_denom_pos' {τ ε γ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε1 : ε ≤ 1) (hγ1 : γ < 1) :
    0 < 1 - τ * ε - (1 - τ) * γ := by nlinarith

theorem hc_Ts_pos {τ ε γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) : 0 < hcTs τ ε γ B := by
  unfold hcTs
  have := hc_denom_pos hτ0 hτ1 hε1 hγ1 hγ0
  have : 0 < 1 - τ := by linarith
  positivity

/-- **(31.6.12)**, LS p. 1342: `T* = (1 − τ)/B + m*^{1−γ}/w`. -/
theorem eq_31_6_12 {τ ε w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) :
    hcTs τ ε γ B = (1 - τ) / B + hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B) ^ (1 - γ) / w := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  have hT := hc_Ts_pos hτ0 hτ1 hε0 hε1 hγ0 hγ1 hB
  rw [hc_Ms_pow hγ1 (mul_pos ha hT).le]
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0
  have hd := hc_denom_pos hτ0 hτ1 hε1 hγ1 hγ0
  have hd' := (hc_denom_pos' hτ0 hτ1 hε1 hγ1).ne'
  have hTd : hcTs τ ε γ B * (1 - γ * ((1 - τ) / (1 - τ * ε))) = (1 - τ) / B := by
    unfold hcTs; field_simp
  have haT : hcA τ ε w γ * hcTs τ ε γ B / w =
      γ * ((1 - τ) / (1 - τ * ε)) * hcTs τ ε γ B := by
    unfold hcA; field_simp
  rw [haT, ← hTd]; ring

/-- The transfer is positive: `x = τm*^γT*(w − εa) > 0`. -/
theorem hc_X_pos {τ ε w γ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) : 0 < hcX τ ε w γ B := by
  have ha := hc_A_pos hτ0.le hτ1 hε1 hw hγ0
  have hT := hc_Ts_pos hτ0.le hτ1 hε0 hε1 hγ0 hγ1 hB
  set ms := hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B)
  have hms : 0 < ms := hc_Ms_pos (mul_pos ha hT)
  have hp := hc_Ms_pow (T := hcTs τ ε γ B) hγ1 (mul_pos ha hT).le
  -- `m* = m*^γ · aT*`
  have hsplit : ms = ms ^ γ * (hcA τ ε w γ * hcTs τ ε γ B) := by
    rw [← hp, ← Real.rpow_add hms]; simp
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0.le
  have hεa : ε * hcA τ ε w γ < w := by
    unfold hcA
    rw [show ε * (γ * (1 - τ) * w / (1 - τ * ε)) = w * (ε * γ * (1 - τ) / (1 - τ * ε)) by ring]
    have : ε * γ * (1 - τ) / (1 - τ * ε) < 1 := by
      rw [div_lt_one h1]; nlinarith
    nlinarith
  have hg : 0 < ms ^ γ := Real.rpow_pos_of_pos hms _
  unfold hcX
  rw [show τ * ε * ms = τ * ε * (ms ^ γ * (hcA τ ε w γ * hcTs τ ε γ B)) by rw [← hsplit]]
  have : 0 < τ * ms ^ γ * hcTs τ ε γ B * (w - ε * hcA τ ε w γ) := by
    have : 0 < w - ε * hcA τ ε w γ := by linarith
    positivity
  nlinarith

/-- **The first-order condition at `T*`** (LS p. 1342): with `x` of (31.6.9), `T*` of (31.6.13)
satisfies `kA′T*^{k−1} = B(A′T*^k + x)`, `k = 1/(1 − γ)`, i.e. `D(T*) = k/B`. -/
theorem hc_foc_Tstar {τ ε w γ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) :
    plD (hcX τ ε w γ B / hcAp τ ε w γ) (1 - γ)⁻¹ (hcTs τ ε γ B) = (1 - γ)⁻¹ / B := by
  have ha := hc_A_pos hτ0.le hτ1 hε1 hw hγ0
  have hT := hc_Ts_pos hτ0.le hτ1 hε0 hε1 hγ0 hγ1 hB
  have hγ' : 0 < 1 - γ := by linarith
  have hτ' : 0 < 1 - τ := by linarith
  have hAp : 0 < hcAp τ ε w γ := by
    unfold hcAp
    have := Real.rpow_pos_of_pos ha ((1 - γ)⁻¹ * γ)
    positivity
  rw [pl_foc_iff hAp hB hT]
  set T := hcTs τ ε γ B with hTdef
  set ms := hcMs (hcA τ ε w γ) γ T
  have hms : 0 < ms := hc_Ms_pos (mul_pos ha hT)
  have hp := hc_Ms_pow (T := T) hγ1 (mul_pos ha hT).le
  have hsplit : ms = ms ^ γ * (hcA τ ε w γ * T) := by
    rw [← hp, ← Real.rpow_add hms]; simp
  -- `A′Tᵏ = (1 − γ)(1 − τ)wT m*^γ`
  have hY := hc_Ystar hτ0.le hτ1 hε0 hε1 hw hγ0 hγ1 hT
  have hfoc := hc_Ms_foc hτ0.le hτ1 hε0 hε1 hw hγ0 hγ1 hT
  have h2 : ms ^ (γ - 1) * ms = ms ^ γ := by
    rw [← Real.rpow_add_one hms.ne']; ring_nf
  have hv : hcAp τ ε w γ * T ^ (1 - γ)⁻¹ = (1 - γ) * ((1 - τ) * w * T) * ms ^ γ := by
    rw [← hY]; unfold hcInc; rw [← hfoc, ← h2]; ring
  have hTk : T ^ (1 - γ)⁻¹ = T ^ ((1 - γ)⁻¹ - 1) * T := by
    rw [← Real.rpow_add_one hT.ne']; ring_nf
  have hv' : hcAp τ ε w γ * T ^ ((1 - γ)⁻¹ - 1) = (1 - γ) * ((1 - τ) * w) * ms ^ γ := by
    have : hcAp τ ε w γ * T ^ ((1 - γ)⁻¹ - 1) * T = (1 - γ) * ((1 - τ) * w) * ms ^ γ * T := by
      rw [mul_assoc, ← hTk, hv]; ring
    exact mul_right_cancel₀ hT.ne' this
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0.le
  have hd' := (hc_denom_pos' hτ0.le hτ1 hε1 hγ1).ne'
  have hTdB : T * (1 - γ * ((1 - τ) / (1 - τ * ε))) * B = 1 - τ := by
    rw [hTdef, hcTs]; field_simp
  have key : (1 - γ) * (1 - τ) * w + τ * w - τ * ε * hcA τ ε w γ =
      w * (1 - γ * ((1 - τ) / (1 - τ * ε))) := by
    unfold hcA; field_simp; ring
  have hx : hcX τ ε w γ B = τ * w * ms ^ γ * T - τ * ε * (ms ^ γ * (hcA τ ε w γ * T)) := by
    rw [← hsplit]; rfl
  rw [hx, show (1 - γ)⁻¹ * hcAp τ ε w γ * T ^ ((1 - γ)⁻¹ - 1) =
      (1 - γ)⁻¹ * (hcAp τ ε w γ * T ^ ((1 - γ)⁻¹ - 1)) by ring, hv', hv]
  have e1 : (1 - γ)⁻¹ * ((1 - γ) * ((1 - τ) * w) * ms ^ γ) = (1 - τ) * w * ms ^ γ := by
    field_simp
  rw [e1]
  linear_combination (-(B * ms ^ γ * T)) * key + (-(ms ^ γ * w)) * hTdB

/-- The reduced objective: for `m ≥ 0` and `T ∈ [0, 1]` with positive consumption,
`log(I(m, T) + x) − BT ≤ log(A′Tᵏ + x) − BT`. -/
theorem hc_reduce {τ ε w γ B x : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) {m T : ℝ} (hm : 0 ≤ m) (hT : 0 ≤ T)
    (hc : 0 < hcInc τ ε w γ m T + x) :
    Real.log (hcInc τ ε w γ m T + x) - B * T ≤ plG (hcAp τ ε w γ) x B (1 - γ)⁻¹ T := by
  unfold plG
  rcases hT.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (inv_pos.2 (by linarith)).ne']
    have : hcInc τ ε w γ m 0 ≤ 0 := by
      unfold hcInc; have := hc_one_sub_te_pos hτ1 hε1 hτ0; nlinarith
    have := Real.log_le_log hc (by linarith : hcInc τ ε w γ m 0 + x ≤ hcAp τ ε w γ * 0 + x)
    linarith
  · have := eq_31_6_11 hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 h hm hc
    rw [hc_Ystar hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 h] at this
    linarith

/-- **(31.6.13) corrected**, LS p. 1342. With the transfer (31.6.9) and `T* ≤ 1`, the plan
`(m*(T*), T*)` maximises `log(I(m, T) + x) − BT` over all `m ≥ 0`, `T ∈ [0, 1]` with positive
consumption **iff** `BT* ≤ log(k/(k − BT*))`, `k = 1/(1 − γ)`. -/
theorem eq_31_6_13 {τ ε w γ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) (hT1 : hcTs τ ε γ B ≤ 1) :
    (∀ m T, 0 ≤ m → T ∈ Icc (0 : ℝ) 1 → 0 < hcInc τ ε w γ m T + hcX τ ε w γ B →
      Real.log (hcInc τ ε w γ m T + hcX τ ε w γ B) - B * T ≤
        Real.log (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B)) (hcTs τ ε γ B) +
          hcX τ ε w γ B) - B * hcTs τ ε γ B) ↔
      B * hcTs τ ε γ B ≤ Real.log ((1 - γ)⁻¹ / ((1 - γ)⁻¹ - B * hcTs τ ε γ B)) := by
  have ha := hc_A_pos hτ0.le hτ1 hε1 hw hγ0
  have hT := hc_Ts_pos hτ0.le hτ1 hε0 hε1 hγ0 hγ1 hB
  have hx := hc_X_pos hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hB
  have hγ' : 0 < 1 - γ := by linarith
  have hk : 1 < (1 - γ)⁻¹ := by rw [lt_inv_comm₀ one_pos hγ']; linarith
  have hAp : 0 < hcAp τ ε w γ := by
    unfold hcAp
    have := Real.rpow_pos_of_pos ha ((1 - γ)⁻¹ * γ)
    have : 0 < 1 - τ := by linarith
    positivity
  have hfoc := hc_foc_Tstar hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 hB
  obtain ⟨_, _, hval⟩ := pl_value hAp hx hB hT hfoc
  have hstar : Real.log (hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ (hcTs τ ε γ B)) (hcTs τ ε γ B) +
      hcX τ ε w γ B) - B * hcTs τ ε γ B = plG (hcAp τ ε w γ) (hcX τ ε w γ B) B (1 - γ)⁻¹
        (hcTs τ ε γ B) := by
    unfold plG; rw [hc_Ystar hτ0.le hτ1 hε0 hε1 hw hγ0 hγ1 hT]
  have hzero : plG (hcAp τ ε w γ) (hcX τ ε w γ B) B (1 - γ)⁻¹ 0 =
      Real.log (hcX τ ε w γ B) := by
    unfold plG; rw [Real.zero_rpow (inv_pos.2 hγ').ne']; simp
  rw [hstar]
  constructor
  · intro h
    have h0 := h 0 0 le_rfl ⟨le_rfl, zero_le_one⟩
      (by unfold hcInc; simp [Real.zero_rpow hγ0.ne', hx])
    have e0 : Real.log (hcInc τ ε w γ 0 0 + hcX τ ε w γ B) - B * 0 =
        Real.log (hcX τ ε w γ B) := by unfold hcInc; simp
    rw [e0, hval] at h0
    linarith
  · intro h m T hm hTI hc
    have hiff := (pl_iff hAp hx hB hk hT hT1 hfoc).2 (by rw [hzero, hval]; linarith)
    exact (hc_reduce hτ0.le hτ1 hε0 hε1 hw hγ0 hγ1 hm hTI.1 hc).trans (hiff T hTI)

/-- The value of `T*` in the special case `ε = 1`: `T* = (1 − τ)/((1 − γ)B)`, (31.6.14). -/
theorem eq_31_6_14 {τ γ B : ℝ} (hτ1 : τ < 1) : hcTs τ 1 γ B = (1 - τ) / ((1 - γ) * B) := by
  unfold hcTs
  have : (1 - τ) / (1 - τ * 1) = 1 := by rw [mul_one]; exact div_self (by linarith)
  rw [this, mul_one]

/-- **Counterexample to (31.6.13)**: with `ε = 1`, `γ = τ = 1/2`, `B = 2` (so `(1 − γ)B ≥ 1`
and `T* = 1/2`), `BT* = 1 > log 2 = log(k/(k − BT*))`, so `T*` is not an equilibrium. -/
theorem eq_31_6_13_counterexample :
    ¬ (2 * hcTs (1 / 2) 1 (1 / 2) 2 ≤
      Real.log ((1 - 1 / 2)⁻¹ / ((1 - 1 / 2)⁻¹ - 2 * hcTs (1 / 2) 1 (1 / 2) 2))) := by
  rw [eq_31_6_14 (by norm_num)]
  have := Real.log_two_lt_d9
  norm_num
  norm_num at this
  linarith

/-- **An instance of (31.6.13)**: with `ε = 1`, `γ = 1/2`, `τ = 1/8`, `B = 2`, `T* = 7/8` and
`BT* = 7/4 ≤ log 8`, so `T*` is the equilibrium career length. -/
theorem eq_31_6_13_instance :
    hcTs (1 / 8) 1 (1 / 2) 2 = 7 / 8 ∧ 2 * hcTs (1 / 8) 1 (1 / 2) 2 ≤
      Real.log ((1 - 1 / 2)⁻¹ / ((1 - 1 / 2)⁻¹ - 2 * hcTs (1 / 8) 1 (1 / 2) 2)) := by
  rw [eq_31_6_14 (by norm_num)]
  refine ⟨by norm_num, ?_⟩
  rw [show ((1 : ℝ) - 1 / 2)⁻¹ / ((1 - 1 / 2)⁻¹ - 2 * ((1 - 1 / 8) / ((1 - 1 / 2) * 2))) = 2 ^ 3
    by norm_num, Real.log_pow]
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- LS p. 1342: **rebates shorten the career**, `T* < 1/((1 − γ)B)`. -/
theorem hc_shorter {τ ε γ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) : hcTs τ ε γ B < 1 / ((1 - γ) * B) := by
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0.le
  have hd := hc_denom_pos hτ0.le hτ1 hε1 hγ1 hγ0
  unfold hcTs
  rw [div_lt_div_iff₀ (by positivity) (by nlinarith)]
  -- `(1 − τ)(1 − γ) < 1 − γ(1 − τ)/(1 − τε)`, the gap being `τ(1 − γεr)`, `r = (1−τ)/(1−τε)`
  set r := (1 - τ) / (1 - τ * ε) with hr
  have hr1 : r ≤ 1 := (div_le_one h1).2 (by nlinarith)
  have hr0 : 0 ≤ r := div_nonneg (by linarith) h1.le
  have hrel : r * (1 - τ * ε) = 1 - τ := by rw [hr]; field_simp
  have hγr : γ * r * ε < 1 := by
    have : r * ε ≤ 1 := by nlinarith
    nlinarith
  have gap : 1 - γ * r - (1 - τ) * (1 - γ) = τ * (1 - γ * r * ε) := by
    linear_combination (-γ) * hrel
  have key : (1 - τ) * (1 - γ) < 1 - γ * r := by nlinarith
  have := mul_lt_mul_of_pos_right key hB
  linarith

/-- The lottery employment rate (31.6.15). -/
noncomputable def hcPsi (τ ε w γ B : ℝ) : ℝ :=
  hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1 /
    ((w * hcMs (hcA τ ε w γ) γ 1 ^ γ - hcMs (hcA τ ε w γ) γ 1) * B)

/-- The lottery transfer `x = ψ*(τwm_L^γ − τεm_L)`. -/
noncomputable def hcXL (τ ε w γ B : ℝ) : ℝ :=
  hcPsi τ ε w γ B * (τ * w * hcMs (hcA τ ε w γ) γ 1 ^ γ - τ * ε * hcMs (hcA τ ε w γ) γ 1)

/-- Positivity facts for the lottery: `I(m_L, 1) > 0`, `wm_L^γ − m_L > 0` and
`εm_L < wm_L^γ`. -/
theorem hc_lottery_pos {τ ε w γ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1 ∧
      0 < w * hcMs (hcA τ ε w γ) γ 1 ^ γ - hcMs (hcA τ ε w γ) γ 1 ∧
      ε * hcMs (hcA τ ε w γ) γ 1 < w * hcMs (hcA τ ε w γ) γ 1 ^ γ := by
  have ha := hc_A_pos hτ0 hτ1 hε1 hw hγ0
  set ms := hcMs (hcA τ ε w γ) γ 1
  have hms : 0 < ms := hc_Ms_pos (by simpa using ha)
  have hp := hc_Ms_pow (T := 1) hγ1 (by simpa using ha.le)
  have hsplit : ms = ms ^ γ * hcA τ ε w γ := by
    rw [show hcA τ ε w γ = hcA τ ε w γ * 1 by ring, ← hp, ← Real.rpow_add hms]; simp
  have hg : 0 < ms ^ γ := Real.rpow_pos_of_pos hms _
  have h1 := hc_one_sub_te_pos hτ1 hε1 hτ0
  have hτ' : 0 < 1 - τ := by linarith
  have haw : hcA τ ε w γ < w := by
    unfold hcA; rw [div_lt_iff₀ h1]
    have : γ * (1 - τ) < 1 - τ * ε := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right this hw]
  have heaw : ε * hcA τ ε w γ < w := by
    unfold hcA
    rw [show ε * (γ * (1 - τ) * w / (1 - τ * ε)) = w * (ε * γ * (1 - τ) / (1 - τ * ε)) by ring]
    have : ε * γ * (1 - τ) / (1 - τ * ε) < 1 := by rw [div_lt_one h1]; nlinarith
    nlinarith
  have hA1 : hcA τ ε w γ * (1 - τ * ε) = γ * (1 - τ) * w := by unfold hcA; field_simp
  have e1 : (1 - τ * ε) * ms = ms ^ γ * (γ * (1 - τ) * w) := by
    rw [← hA1, show ms ^ γ * (hcA τ ε w γ * (1 - τ * ε)) =
      (1 - τ * ε) * (ms ^ γ * hcA τ ε w γ) by ring, ← hsplit]
  have e3 : ε * ms = ε * (ms ^ γ * hcA τ ε w γ) := by rw [← hsplit]
  refine ⟨?_, ?_, ?_⟩
  · unfold hcInc
    have : 0 < ms ^ γ * ((1 - τ) * w * (1 - γ)) := by
      apply mul_pos hg; have : 0 < 1 - γ := by linarith
      positivity
    nlinarith
  · have : 0 < ms ^ γ * (w - hcA τ ε w γ) := mul_pos hg (by linarith)
    nlinarith
  · have : 0 < ms ^ γ * (w - ε * hcA τ ε w γ) := mul_pos hg (by linarith)
    nlinarith

/-- **(31.6.15)**, LS p. 1342 ("we leave it as an exercise"): with the lump-sum transfer
`x = ψ*(τwm_L^γ − τεm_L)`, the planner's `(m_L, ψ*)` maximises `log(ψI(m, 1) + x) − Bψ` over
`m ≥ 0`, `ψ ≥ 0` with positive consumption. -/
theorem eq_31_6_15 {τ ε w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) {m ψ : ℝ} (hm : 0 ≤ m) (hψ : 0 ≤ ψ)
    (hc : 0 < ψ * hcInc τ ε w γ m 1 + hcXL τ ε w γ B) :
    Real.log (ψ * hcInc τ ε w γ m 1 + hcXL τ ε w γ B) - B * ψ ≤
      Real.log (hcPsi τ ε w γ B * hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1 +
        hcXL τ ε w γ B) - B * hcPsi τ ε w γ B := by
  obtain ⟨hI, hD, _⟩ := hc_lottery_pos hτ0 hτ1 hε0 hε1 hw hγ0 hγ1
  set I := hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1
  set ms := hcMs (hcA τ ε w γ) γ 1
  have hle := eq_31_6_4a hτ0 hτ1 hε0 hε1 hw hγ0 hγ1 one_pos hm
  have h1 := Real.log_le_log hc (by
    have := mul_le_mul_of_nonneg_left hle hψ; linarith :
      ψ * hcInc τ ε w γ m 1 + hcXL τ ε w γ B ≤ ψ * I + hcXL τ ε w γ B)
  -- `x + Iψ* = ψ*(wm^γ − m)`
  have hsum : hcXL τ ε w γ B + I * hcPsi τ ε w γ B =
      hcPsi τ ε w γ B * (w * ms ^ γ - ms) := by
    unfold hcXL; simp only [I, ms, hcInc]; ring
  have hpsi : 0 < hcPsi τ ε w γ B := by unfold hcPsi; positivity
  have hψs : hcPsi τ ε w γ B * (w * ms ^ γ - ms) * B = I := by
    change I / ((w * ms ^ γ - ms) * B) * (w * ms ^ γ - ms) * B = I
    field_simp
  have h2 := basic_logAffine_max (K := 1) (a := hcXL τ ε w γ B) (b := I) (B := B)
    (Rh := hcPsi τ ε w γ B) zero_le_one (by rw [hsum]; positivity)
    (by rw [hsum]; linear_combination (-1 : ℝ) * hψs) (R := ψ)
    (by nlinarith [mul_le_mul_of_nonneg_left hle hψ])
  unfold logAffine at h2
  simp only [one_mul] at h2
  rw [add_comm (ψ * I), mul_comm ψ I] at h1
  rw [add_comm (hcPsi τ ε w γ B * I), mul_comm (hcPsi τ ε w γ B) I]
  linarith

/-- **`ψ* < 1/B`** (LS p. 1343): rebates lower employment in the lottery economy. -/
theorem hc_psi_lt {τ ε w γ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hw : 0 < w) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) : hcPsi τ ε w γ B < 1 / B := by
  obtain ⟨hI, hD, hε⟩ := hc_lottery_pos hτ0.le hτ1 hε0 hε1 hw hγ0 hγ1
  have hlt : hcInc τ ε w γ (hcMs (hcA τ ε w γ) γ 1) 1 <
      w * hcMs (hcA τ ε w γ) γ 1 ^ γ - hcMs (hcA τ ε w γ) γ 1 := by
    unfold hcInc; nlinarith [mul_pos hτ0 (sub_pos.2 hε)]
  unfold hcPsi
  rw [div_lt_div_iff₀ (mul_pos hD hB) hB]
  nlinarith [mul_lt_mul_of_pos_right hlt hB]

/-- **(31.6.16)**, LS p. 1343: with full deductibility `ε = 1`, `ψ* = (1 − τ)/B`. -/
theorem eq_31_6_16 {τ w γ B : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hw : 0 < w) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hB : 0 < B) : hcPsi τ 1 w γ B = (1 - τ) / B := by
  obtain ⟨_, hD, _⟩ := hc_lottery_pos hτ0 hτ1 zero_le_one le_rfl hw hγ0 hγ1
  unfold hcPsi hcInc
  rw [div_eq_div_iff (by positivity) hB.ne']
  ring

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# An unanticipated permanent earnings shock

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.7,
pp. 1343-1346. Log utility, no discounting, a flat profile and `B > 1`: the agent consumes
`c̄ = w/B` and works on `[t₀, R̄]`, `R̄ = t₀ + 1/B` (31.7.1), `t₀ ∈ (0, 1 − 1/B)`.

* (31.7.2): assets `A(t) = w(t − t₀) − (w/B)t` on `[t₀, R̄]` (`eq_31_7_2`).
* (31.7.3): debt is repaid at `t̄ = Bt₀/(B − 1) ∈ (t₀, R̄)` (`eq_31_7_3`), and `A(t) > 0` iff
  `t > t̄` (`es_A_pos_iff`).
* (31.7.4): wealth after a shock to `ŵ` at `t̂` (`eq_31_7_4`); the post-shock objective
  `(1 − t̂)log((A(t̂) + ŵ(R − t̂))/(1 − t̂)) − B(R − t̂)` is a log-affine function of `R`
  (`es_obj_eq`).
* (31.7.5): the three cases of the first-order condition (`eq_31_7_5_interior`,
  `eq_31_7_5_left`, `eq_31_7_5_right`).
* **(31.7.6)**: the interior retirement age is
  `R̂ = R̄ + ((ŵ − w)/ŵ)((B − 1)/B)(t̂ − t̄)` and it is optimal (`eq_31_7_6`).
* **The sign theorem** (p. 1345): `R̂ − R̄` has the sign of `(ŵ − w)(t̂ − t̄)`, equivalently of
  `(ŵ − w)A(t̂)` (`es_sign`, `es_sign_assets`).
-/

namespace LS.AggregateLaborSupply

open Set

/-- Assets on `[t₀, R̄]`: `A(t) = w(t − t₀) − (w/B)t`. -/
noncomputable def esA (t0 B w t : ℝ) : ℝ := w * (t - t0) - w / B * t

/-- The debt-repayment date `t̄ = Bt₀/(B − 1)`. -/
noncomputable def esTbar (t0 B : ℝ) : ℝ := B * t0 / (B - 1)

/-- **(31.7.2)**, LS p. 1343: `A(t) = ∫₀^{t₀} −c̄ ds + ∫_{t₀}^t (w − c̄) ds = w(t − t₀) − (w/B)t`
with `c̄ = w/B`. -/
theorem eq_31_7_2 (t0 B w t : ℝ) :
    (∫ _ in (0 : ℝ)..t0, -(w / B)) + (∫ _ in t0..t, (w - w / B)) = esA t0 B w t := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, esA]
  ring

/-- **(31.7.3)**, LS p. 1344: for `B > 1`, `A(t̄) = 0` iff `t̄ = Bt₀/(B − 1)`, and for
`t₀ ∈ (0, 1 − 1/B)`, `t₀ < t̄ < R̄ = t₀ + 1/B`. -/
theorem eq_31_7_3 {t0 B w : ℝ} (hB : 1 < B) (hw : 0 < w) (ht0 : 0 < t0) (ht1 : t0 < 1 - 1 / B)
    (t : ℝ) : (esA t0 B w t = 0 ↔ t = esTbar t0 B) ∧ t0 < esTbar t0 B ∧
      esTbar t0 B < t0 + 1 / B := by
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < B - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold esA esTbar
    rw [eq_div_iff hB1.ne']
    constructor
    · intro h
      field_simp at h
      nlinarith
    · intro h
      field_simp
      nlinarith
  · unfold esTbar
    rw [lt_div_iff₀ hB1]; nlinarith
  · unfold esTbar
    rw [div_lt_iff₀ hB1]
    have e : (t0 + 1 / B) * (B - 1) = t0 * B - t0 + (1 - 1 / B) := by field_simp
    rw [e]; linarith

/-- `A(t) > 0` iff `t > t̄` (`B > 1`): assets turn positive at `t̄`. -/
theorem es_A_pos_iff {t0 B w t : ℝ} (hB : 1 < B) (hw : 0 < w) :
    0 < esA t0 B w t ↔ esTbar t0 B < t := by
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < B - 1 := by linarith
  have e : esA t0 B w t = w * (B - 1) / B * (t - esTbar t0 B) := by
    unfold esA esTbar; field_simp; ring
  rw [e]
  have hc : 0 < w * (B - 1) / B := by positivity
  constructor
  · intro h; by_contra h'; push Not at h'
    nlinarith
  · intro h; exact mul_pos hc (by linarith)

/-- **(31.7.4)**, LS p. 1344: financial plus non-financial wealth at `t̂` when working until
`R` at the new wage `ŵ`: `A(t̂) + ∫_{t̂}^R ŵ ds = w(t̂ − t₀) − (w/B)t̂ + ŵ(R − t̂)`. -/
theorem eq_31_7_4 (t0 B w wh th R : ℝ) :
    esA t0 B w th + ∫ _ in th..R, wh = w * (th - t0) - w / B * th + wh * (R - th) := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, esA]; ring

/-- The post-shock objective `(1 − t̂)log((A(t̂) + ŵ(R − t̂))/(1 − t̂)) − B(R − t̂)`. -/
noncomputable def esObj (t0 B w wh th R : ℝ) : ℝ :=
  (1 - th) * Real.log ((esA t0 B w th + wh * (R - th)) / (1 - th)) - B * (R - th)

/-- The post-shock objective is log-affine in `R`, up to a constant. -/
theorem es_obj_eq {t0 B w wh th R : ℝ} (hth : th < 1)
    (hR : 0 < esA t0 B w th + wh * (R - th)) :
    esObj t0 B w wh th R = logAffine (1 - th) (esA t0 B w th - wh * th) wh B R -
      (1 - th) * Real.log (1 - th) + B * th := by
  unfold esObj logAffine
  rw [Real.log_div hR.ne' (by linarith)]
  ring_nf

/-- **(31.7.5), interior case**, LS p. 1344: if `(1 − t̂)ŵ = B(A(t̂) + ŵ(R̂ − t̂))`, then `R̂`
maximises the post-shock objective over every `R` with positive consumption. -/
theorem eq_31_7_5_interior {t0 B w wh th Rh : ℝ} (hth : th < 1)
    (h0 : 0 < esA t0 B w th + wh * (Rh - th))
    (hfoc : (1 - th) * wh = B * (esA t0 B w th + wh * (Rh - th))) {R : ℝ}
    (hR : 0 < esA t0 B w th + wh * (R - th)) :
    esObj t0 B w wh th R ≤ esObj t0 B w wh th Rh := by
  rw [es_obj_eq hth hR, es_obj_eq hth h0]
  have := basic_logAffine_max (K := 1 - th) (a := esA t0 B w th - wh * th) (b := wh) (B := B)
    (Rh := Rh) (by linarith) (by linarith) (by linarith) (R := R) (by linarith)
  linarith

/-- **(31.7.5), corner `R̂ = t̂`**, LS p. 1344: if `A(t̂) > 0` and `(1 − t̂)ŵ/A(t̂) − B ≤ 0`,
retiring at once is optimal among `R ≥ t̂`. -/
theorem eq_31_7_5_left {t0 B w wh th : ℝ} (hth : th < 1) (hA : 0 < esA t0 B w th)
    (hd : (1 - th) * wh / esA t0 B w th - B ≤ 0) {R : ℝ} (hRt : th ≤ R)
    (hR : 0 < esA t0 B w th + wh * (R - th)) :
    esObj t0 B w wh th R ≤ esObj t0 B w wh th th := by
  have h0 : 0 < esA t0 B w th + wh * (th - th) := by simpa using hA
  rw [es_obj_eq hth hR, es_obj_eq hth h0]
  have hd' : (1 - th) * wh ≤ B * (esA t0 B w th - wh * th + wh * th) := by
    rw [sub_nonpos, div_le_iff₀ hA] at hd; linarith
  have := basic_logAffine_left_corner (K := 1 - th) (a := esA t0 B w th - wh * th) (b := wh)
    (B := B) (R₀ := th) (by linarith) (by linarith) hd' hRt (by linarith)
  linarith

/-- **(31.7.5), corner `R̂ = 1`**, LS p. 1344: if `(1 − t̂)ŵ/(A(t̂) + ŵ(1 − t̂)) − B ≥ 0`,
working to the end of life is optimal among `R ≤ 1`. -/
theorem eq_31_7_5_right {t0 B w wh th : ℝ} (hth : th < 1)
    (h1 : 0 < esA t0 B w th + wh * (1 - th))
    (hd : 0 ≤ (1 - th) * wh / (esA t0 B w th + wh * (1 - th)) - B) {R : ℝ} (hR1 : R ≤ 1)
    (hR : 0 < esA t0 B w th + wh * (R - th)) :
    esObj t0 B w wh th R ≤ esObj t0 B w wh th 1 := by
  rw [es_obj_eq hth hR, es_obj_eq hth h1]
  have hd' : B * (esA t0 B w th - wh * th + wh * 1) ≤ (1 - th) * wh := by
    rw [sub_nonneg, le_div_iff₀ h1] at hd; linarith
  have := basic_logAffine_right_corner (K := 1 - th) (a := esA t0 B w th - wh * th) (b := wh)
    (B := B) (R₁ := 1) (by linarith) (by linarith) hd' hR1 (by linarith)
  linarith

/-- The interior post-shock retirement age (31.7.6). -/
noncomputable def esRhat (t0 B w wh th : ℝ) : ℝ :=
  t0 + 1 / B + (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B)

/-- **(31.7.6)**, LS p. 1345: `R̂ = R̄ + ((ŵ − w)/ŵ)((B − 1)/B)(t̂ − t̄)` satisfies the interior
first-order condition, `A(t̂) + ŵ(R̂ − t̂) = ŵ(1 − t̂)/B`, and so maximises the post-shock
objective over every `R` with positive consumption (in particular over `[t̂, 1]` when
`R̂ ∈ [t̂, 1]`). -/
theorem eq_31_7_6 {t0 B w wh th : ℝ} (hB : 1 < B) (hwh : 0 < wh) (hth : th < 1) :
    esA t0 B w th + wh * (esRhat t0 B w wh th - th) = wh * (1 - th) / B ∧
    ∀ R, 0 < esA t0 B w th + wh * (R - th) →
      esObj t0 B w wh th R ≤ esObj t0 B w wh th (esRhat t0 B w wh th) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < B - 1 := by linarith
  have key : esA t0 B w th + wh * (esRhat t0 B w wh th - th) = wh * (1 - th) / B := by
    unfold esA esRhat esTbar
    field_simp
    ring
  refine ⟨key, fun R hR => ?_⟩
  have h0 : 0 < esA t0 B w th + wh * (esRhat t0 B w wh th - th) := by
    rw [key]; have : 0 < 1 - th := by linarith
    positivity
  exact eq_31_7_5_interior hth h0 (by rw [key]; field_simp) hR

/-- **The sign theorem**, LS p. 1345: `R̂ − R̄ = ((ŵ − w)/ŵ)((B − 1)/B)(t̂ − t̄)`, so for `B > 1`
a negative shock lowers (raises) the retirement age when `t̂ > t̄` (`t̂ < t̄`), and a positive
shock raises (lowers) it when `t̂ > t̄` (`t̂ < t̄`). -/
theorem es_sign {t0 B w wh th : ℝ} (hB : 1 < B) (hwh : 0 < wh) :
    (wh < w → esTbar t0 B < th → esRhat t0 B w wh th < t0 + 1 / B) ∧
    (wh < w → th < esTbar t0 B → t0 + 1 / B < esRhat t0 B w wh th) ∧
    (w < wh → esTbar t0 B < th → t0 + 1 / B < esRhat t0 B w wh th) ∧
    (w < wh → th < esTbar t0 B → esRhat t0 B w wh th < t0 + 1 / B) := by
  have hB0 : 0 < B := by linarith
  have hc : 0 < (B - 1) / B := div_pos (by linarith) hB0
  have e : esRhat t0 B w wh th - (t0 + 1 / B) =
      (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B) := by unfold esRhat; ring
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have : (wh - w) / wh < 0 := div_neg_of_neg_of_pos (by linarith) hwh
    have : (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this hc) (by linarith)
    linarith
  · have : (wh - w) / wh < 0 := div_neg_of_neg_of_pos (by linarith) hwh
    have : 0 < (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B) :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos this hc) (by linarith)
    linarith
  · have : 0 < (wh - w) / wh := div_pos (by linarith) hwh
    have : 0 < (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B) :=
      mul_pos (mul_pos this hc) (by linarith)
    linarith
  · have : 0 < (wh - w) / wh := div_pos (by linarith) hwh
    have : (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos this hc) (by linarith)
    linarith

/-- **The sign theorem in terms of assets** (LS p. 1345): for `B > 1`, `w > 0`, the revision
`R̂ − R̄` has the sign of `(ŵ − w)A(t̂)`: positive assets and a negative shock shorten the career,
negative assets and a negative shock lengthen it, and conversely for a positive shock. -/
theorem es_sign_assets {t0 B w wh th : ℝ} (hB : 1 < B) (hw : 0 < w) (hwh : 0 < wh) :
    (wh < w → 0 < esA t0 B w th → esRhat t0 B w wh th < t0 + 1 / B) ∧
    (wh < w → esA t0 B w th < 0 → t0 + 1 / B < esRhat t0 B w wh th) ∧
    (w < wh → 0 < esA t0 B w th → t0 + 1 / B < esRhat t0 B w wh th) ∧
    (w < wh → esA t0 B w th < 0 → esRhat t0 B w wh th < t0 + 1 / B) := by
  have hs := es_sign (t0 := t0) (w := w) (th := th) hB hwh
  have hlt : esA t0 B w th < 0 → th < esTbar t0 B := fun h => by
    by_contra h'; push Not at h'
    rcases h'.eq_or_lt with h'' | h''
    · have : esA t0 B w th = 0 := by
        unfold esA; rw [← h'']; unfold esTbar
        have : (B - 1) ≠ 0 := by linarith
        field_simp; ring
      linarith
    · linarith [(es_A_pos_iff hB hw).2 h'']
  exact ⟨fun h1 h2 => hs.1 h1 ((es_A_pos_iff hB hw).1 h2), fun h1 h2 => hs.2.1 h1 (hlt h2),
    fun h1 h2 => hs.2.2.1 h1 ((es_A_pos_iff hB hw).1 h2), fun h1 h2 => hs.2.2.2 h1 (hlt h2)⟩

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Time averaging in a Bewley model

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.8,
pp. 1347-1356 (Chang and Kim 2007).

**Correction 1 (production).** The text states `F(L, K) = L^α K^{1−α}` (p. 1347), but
(31.8.5a)-(31.8.5b), and (31.8.9), are the marginal products of `K^α L^{1−α}`. For the stated
`F`, `F_L = α(K/L)^{1−α}` and `F_K = (1 − α)(K/L)^{−α}` (`bew_F_mpl`, `bew_F_mpk`); the printed
formulas hold for `G = K^α L^{1−α}` (`eq_31_8_5a`, `eq_31_8_5b`); for `α = 1/4`, `K = L = 1` the
printed wage is `3/4` while `F_L = 1/4` (`bew_counterexample`). We use `G` from here on.

**Correction 2 (invariant distribution).** The printed formula for `J(a°, z°)` integrates the
indicator of `a′ = a′(a, z)` against Lebesgue measure `da′`, which is zero
(`bew_printed_zero`). The correct statement: `J` is invariant for the kernel
`(a, z) ↦ δ_{a′(a,z)} ⊗ π(·|z)`, whose image of `J` gives
`J(a°, z°) = ∫ 1{a′(a, z) ≤ a°} π(z°|z) dJ(a, z)` (`bew_invariant_cdf`).

* Euler's theorem and goods-market clearing in a steady state (`bew_euler`,
  `bew_goods_market`).
* §31.8.2, complete markets. The family sends its most productive members to work: with
  shadow price `λ`, the cutoff `z* = B/(λw)` maximises `λw∫zn(z)dG − B∫n dG` over all work
  rules `n ∈ [0, 1]` (`bew_reservation`); (31.8.8)-(31.8.10): `1 + r = 1/β` and `c = wz*/B`
  (`eq_31_8_9`, `eq_31_8_10`); the modified golden rule determines `K/L` uniquely
  (`bew_kappa`); (31.8.11)-(31.8.12) (`eq_31_8_12`); for a continuous decreasing tail
  `H(z) = ∫_{z*}^∞ z dG` with `H(0) > 0` there is a unique `z* ≥ 0` (`bew_zstar_exists`,
  `bew_zstar_unique`).
* p. 1354, given a stationary equilibrium of the incomplete-markets economy with `r < 1/β − 1`:
  its capital-labour ratio and wage exceed the complete-markets ones (`bew_r_lt_rho`). The
  existence of that equilibrium is not proved (beyond the text).
* (31.9.9), the case `z ≡ 1` (`eq_31_9_9`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology MeasureTheory ProbabilityTheory

/-- The production function **as printed** on p. 1347, `F(L, K) = L^α K^{1−α}`. -/
noncomputable def bewF (α L K : ℝ) : ℝ := L ^ α * K ^ (1 - α)

/-- The production function **implied by (31.8.5)**, `G(L, K) = K^α L^{1−α}`. -/
noncomputable def bewG (α L K : ℝ) : ℝ := K ^ α * L ^ (1 - α)

/-- **Correction 1**: the marginal product of labour of the printed `F` is `α(K/L)^{1−α}`. -/
theorem bew_F_mpl {α L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    HasDerivAt (fun L => bewF α L K) (α * (K / L) ^ (1 - α)) L := by
  have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hL.ne')).mul_const (K ^ (1 - α))
  refine h.congr_deriv ?_
  rw [Real.div_rpow hK.le hL.le, show α - 1 = -(1 - α) by ring, Real.rpow_neg hL.le]
  field_simp

/-- **Correction 1**: the marginal product of capital of the printed `F` is
`(1 − α)(K/L)^{−α}`. -/
theorem bew_F_mpk {α L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    HasDerivAt (fun K => bewF α L K) ((1 - α) * (K / L) ^ (-α)) K := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hK.ne')).const_mul (L ^ α)
  refine h.congr_deriv ?_
  rw [Real.div_rpow hK.le hL.le, show 1 - α - 1 = -α by ring, Real.rpow_neg hL.le]
  field_simp

/-- **(31.8.5a)**, LS p. 1348, corrected: for `G = K^α L^{1−α}`, `G_L = (1 − α)(K/L)^α`. -/
theorem eq_31_8_5a {α L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    HasDerivAt (fun L => bewG α L K) ((1 - α) * (K / L) ^ α) L := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul (K ^ α)
  refine h.congr_deriv ?_
  rw [Real.div_rpow hK.le hL.le, show 1 - α - 1 = -α by ring, Real.rpow_neg hL.le]
  field_simp

/-- **(31.8.5b)**, LS p. 1348, corrected: for `G = K^α L^{1−α}`, `G_K = α(K/L)^{α−1}`. -/
theorem eq_31_8_5b {α L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    HasDerivAt (fun K => bewG α L K) (α * (K / L) ^ (α - 1)) K := by
  have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).mul_const (L ^ (1 - α))
  refine h.congr_deriv ?_
  rw [Real.div_rpow hK.le hL.le, show α - 1 = -(1 - α) by ring, Real.rpow_neg hL.le,
    Real.rpow_neg hK.le]
  field_simp

/-- **Counterexample to (31.8.5a) for the printed `F`**: with `α = 1/4`, `K = L = 1`, the
marginal product of labour is `1/4`, but the printed wage `(1 − α)(K/L)^α` is `3/4`. -/
theorem bew_counterexample :
    HasDerivAt (fun L => bewF (1 / 4) L 1) (1 / 4) 1 ∧
      (1 - 1 / 4 : ℝ) * (1 / 1 : ℝ) ^ (1 / 4 : ℝ) = 3 / 4 ∧ (1 / 4 : ℝ) ≠ 3 / 4 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have := bew_F_mpl (α := 1 / 4) one_pos one_pos
  simpa using this

/-- **Euler's theorem**: `G = (1 − α)(K/L)^α L + α(K/L)^{α−1} K`. -/
theorem bew_euler {α L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    bewG α L K = (1 - α) * (K / L) ^ α * L + α * (K / L) ^ (α - 1) * K := by
  unfold bewG
  rw [Real.div_rpow hK.le hL.le, Real.div_rpow hK.le hL.le]
  have h1 : K ^ (α - 1) * K = K ^ α := by rw [← Real.rpow_add_one hK.ne']; ring_nf
  have h2 : L ^ (1 - α) = L / L ^ α := by
    rw [Real.rpow_sub hL, Real.rpow_one]
  have h3 : L ^ (α - 1) = L ^ α / L := by rw [Real.rpow_sub_one hL.ne']
  have hLa : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  rw [h2, h3, ← h1]
  field_simp
  ring

/-- **Goods-market clearing** (LS p. 1349): with factor prices (31.8.5) and a steady-state
budget `K = (1 + r)K + wL − c`, output plus undepreciated capital is `K + c`. -/
theorem bew_goods_market {α δ L K c : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hbud : K = (1 + (α * (K / L) ^ (α - 1) - δ)) * K + (1 - α) * (K / L) ^ α * L - c) :
    bewG α L K + (1 - δ) * K = K + c := by
  rw [bew_euler hL hK]; linarith

/-- **(31.8.9)**, LS p. 1350: from (31.8.8a) `1/c = λ`, (31.8.8b) `λ = βV′(a′)` and the
Benveniste-Scheinkman formula `V′ = (1 + r)/c` in a steady state, `1 + r = 1/β`; with (31.8.5b),
`1/β = 1 − δ + α(K/L)^{α−1}`. -/
theorem eq_31_8_9 {α δ β c r lam κ : ℝ} (hβ : 0 < β) (hc : 0 < c) (h8a : 1 / c - lam = 0)
    (h8b : -lam + β * ((1 + r) / c) = 0) (hr : r = α * κ ^ (α - 1) - δ) :
    1 + r = 1 / β ∧ 1 / β = 1 - δ + α * κ ^ (α - 1) := by
  have h : 1 + r = 1 / β := by
    have : β * (1 + r) = 1 := by
      field_simp at h8a h8b; nlinarith
    field_simp; linarith
  exact ⟨h, by rw [← h, hr]; ring⟩

/-- The steady-state capital-labour ratio `κ* = ((1/β − 1 + δ)/α)^{1/(α−1)}`. -/
noncomputable def bewKappa (α β δ : ℝ) : ℝ := ((1 / β - 1 + δ) / α) ^ (α - 1)⁻¹

/-- **The modified golden rule determines `K/L`** (LS p. 1350, step one): for `α ∈ (0, 1)` and
`1/β − 1 + δ > 0`, `κ*` solves `ακ^{α−1} − δ = 1/β − 1`, and it is the only `κ > 0` that does. -/
theorem bew_kappa {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < 1 / β - 1 + δ) :
    0 < bewKappa α β δ ∧ α * bewKappa α β δ ^ (α - 1) - δ = 1 / β - 1 ∧
      ∀ κ, 0 < κ → α * κ ^ (α - 1) - δ = 1 / β - 1 → κ = bewKappa α β δ := by
  have hx : 0 < (1 / β - 1 + δ) / α := div_pos hρ hα0
  have hpos : 0 < bewKappa α β δ := Real.rpow_pos_of_pos hx _
  have hpow : bewKappa α β δ ^ (α - 1) = (1 / β - 1 + δ) / α := by
    unfold bewKappa; exact Real.rpow_inv_rpow hx.le (by linarith)
  refine ⟨hpos, by rw [hpow]; field_simp; ring, fun κ hκ h => ?_⟩
  have hk : κ ^ (α - 1) = bewKappa α β δ ^ (α - 1) := by
    rw [hpow]; field_simp; linarith
  rcases lt_trichotomy κ (bewKappa α β δ) with h1 | h1 | h1
  · exact absurd hk (Real.rpow_lt_rpow_of_neg hκ h1 (by linarith)).ne'
  · exact h1
  · exact absurd hk (Real.rpow_lt_rpow_of_neg hpos h1 (by linarith)).ne

/-- **The incomplete-markets wage is higher** (LS p. 1354), given existence: if the incomplete-
markets interest rate `r_I = ακ_I^{α−1} − δ` is below `1/β − 1 = ακ_C^{α−1} − δ`, then
`κ_I > κ_C` and `w_I = (1 − α)κ_I^α > w_C`. -/
theorem bew_r_lt_rho {α β δ κI κC : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hI : 0 < κI) (hC : 0 < κC)
    (hrC : α * κC ^ (α - 1) - δ = 1 / β - 1) (hrI : α * κI ^ (α - 1) - δ < 1 / β - 1) :
    κC < κI ∧ (1 - α) * κC ^ α < (1 - α) * κI ^ α := by
  have hlt : κC < κI := by
    by_contra h
    push Not at h
    have : κC ^ (α - 1) ≤ κI ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hI h (by linarith)
    nlinarith
  exact ⟨hlt, mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hC.le hlt hα0) (by linarith)⟩

/-- **The family's assignment** (LS p. 1349): with shadow price `λ > 0`, wage `w > 0` and the
cutoff `z* = B/(λw)`, the rule "work iff `z ≥ z*`" maximises `∫(λwz − B)n(z) dG(z)` over all
work rules `n` with values in `[0, 1]`. -/
theorem bew_reservation {G : Measure ℝ} {lam w B : ℝ} (hlam : 0 < lam) (hw : 0 < w)
    {n : ℝ → ℝ} (hn : ∀ z, n z ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun z => (lam * w * z - B) * n z) G)
    (hi' : Integrable (fun z => (lam * w * z - B) * (Ici (B / (lam * w))).indicator 1 z) G) :
    ∫ z, (lam * w * z - B) * n z ∂G ≤
      ∫ z, (lam * w * z - B) * (Ici (B / (lam * w))).indicator 1 z ∂G := by
  refine integral_mono hi hi' fun z => ?_
  have hlw : 0 < lam * w := mul_pos hlam hw
  by_cases hz : z ∈ Ici (B / (lam * w))
  · simp only [indicator_of_mem hz, Pi.one_apply, mul_one]
    have : 0 ≤ lam * w * z - B := by
      have := mem_Ici.1 hz; rw [div_le_iff₀ hlw] at this; linarith
    nlinarith [(hn z).2]
  · simp only [indicator_of_notMem hz, mul_zero]
    have : lam * w * z - B < 0 := by
      have := not_le.1 (mt mem_Ici.2 hz); rw [lt_div_iff₀ hlw] at this; linarith
    nlinarith [(hn z).1]

/-- **(31.8.10)**, LS p. 1350: from (31.8.8a) `λ = 1/c` and (31.8.8c)
`BG′(z*) − λwz*G′(z*) = 0` with `G′(z*) ≠ 0`, consumption is `c = wz*/B`. -/
theorem eq_31_8_10 {B w c lam zs g : ℝ} (hB : 0 < B) (hc : 0 < c) (hg : g ≠ 0)
    (h8a : 1 / c - lam = 0) (h8c : B * g + lam * w * (-zs * g) = 0) : c = w * zs / B := by
  have h1 : B = lam * w * zs := by
    have := mul_right_cancel₀ hg (by linarith : B * g = lam * w * zs * g)
    exact this
  have hl : lam = 1 / c := by linarith
  have hwz : w * zs ≠ 0 := by
    intro h0
    have : B = 0 := by rw [h1]; linear_combination lam * h0
    linarith
  rw [h1, hl]; field_simp; exact (div_self hwz).symm

/-- **(31.8.11)-(31.8.12)**, LS p. 1350: substituting `K = a = a′`, `1 + r = 1/β` and
`c = wz*/B` into (31.8.7), and dividing by `L = ∫_{z*}^∞ z dG > 0`,
`K/L = (1/β)(K/L) + w − wz*/(B L)`. -/
theorem eq_31_8_12 {β K L w zs B c : ℝ} (hL : 0 < L)
    (h87 : K = 1 / β * K + w * L - c) (hc : c = w * zs / B) :
    K / L = 1 / β * (K / L) + w - w * zs / (B * L) := by
  rw [hc] at h87
  field_simp
  field_simp at h87
  linear_combination h87

/-- (31.8.12) as an equation for `z*`: given `κ = K/L` and `w`, with `L = H(z*) > 0`, (31.8.12)
holds iff `H(z*) = wz*/(B(w + κ(1/β − 1)))`. -/
theorem bew_zstar_eq {β κ w zs B H : ℝ} (hH : 0 < H) (hB : 0 < B)
    (hd : 0 < w + κ * (1 / β - 1)) :
    κ = 1 / β * κ + w - w * zs / (B * H) ↔ H = w * zs / (B * (w + κ * (1 / β - 1))) := by
  rw [eq_div_iff (by positivity)]
  constructor
  · intro h
    have : w * zs / (B * H) = w + κ * (1 / β - 1) := by linarith
    rw [div_eq_iff (by positivity)] at this
    linarith
  · intro h
    have : w * zs / (B * H) = w + κ * (1 / β - 1) := by
      rw [div_eq_iff (by positivity)]; linarith
    linarith

/-- **Uniqueness of `z*`** (LS p. 1350, step three): if the tail `H` is antitone on `[0, ∞)`
and `s > 0`, the equation `H(z) = sz` has at most one solution `z ≥ 0`. -/
theorem bew_zstar_unique {H : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hH : AntitoneOn H (Ici 0))
    {z₁ z₂ : ℝ} (h1 : 0 ≤ z₁) (h2 : 0 ≤ z₂) (e1 : H z₁ = s * z₁) (e2 : H z₂ = s * z₂) :
    z₁ = z₂ := by
  rcases lt_trichotomy z₁ z₂ with h | h | h
  · have := hH (mem_Ici.2 h1) (mem_Ici.2 h2) h.le
    nlinarith
  · exact h
  · have := hH (mem_Ici.2 h2) (mem_Ici.2 h1) h.le
    nlinarith

/-- **Existence of `z*`** (LS p. 1350, step three): if `H` is continuous and antitone on
`[0, ∞)` with `H(0) > 0`, and `s > 0`, then `H(z) = sz` for some `z ≥ 0`. -/
theorem bew_zstar_exists {H : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hH : AntitoneOn H (Ici 0))
    (hc : ContinuousOn H (Ici 0)) (h0 : 0 < H 0) : ∃ z, 0 ≤ z ∧ H z = s * z := by
  set M := H 0 / s + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hφc : ContinuousOn (fun z => H z - s * z) (Icc 0 M) :=
    (hc.mono fun z hz => mem_Ici.2 hz.1).sub (continuousOn_const.mul continuousOn_id)
  have hφ0 : 0 ≤ H 0 - s * 0 := by linarith
  have hφM : H M - s * M ≤ 0 := by
    have := hH (mem_Ici.2 le_rfl) (mem_Ici.2 hM0) hM0
    have : s * M = H 0 + s := by rw [hM]; field_simp
    linarith
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hM0 hφc ⟨hφM, hφ0⟩
  exact ⟨z, hz.1, by simp only at hz0; linarith⟩

/-- **(31.9.9)**, LS p. 1363: with productivity `z ≡ 1`, `c = w/B` and
`L = w/(B(w + κ(1/β − 1)))` solve `K/L = (1/β)K/L + w − w/(BL)`. -/
theorem eq_31_9_9 {β κ w B : ℝ} (hB : 0 < B) (hw : 0 < w) (hd : 0 < w + κ * (1 / β - 1)) :
    κ = 1 / β * κ + w - w / (B * (w / (B * (w + κ * (1 / β - 1))))) := by
  have : w / (B * (w / (B * (w + κ * (1 / β - 1))))) = w + κ * (1 / β - 1) := by
    field_simp
  rw [this]; ring

/-- **Correction 2**: the printed inner integral vanishes, `∫_{a′ ≤ a°} 1{a′ = x} da′ = 0`, so
the printed formula would make `J ≡ 0`. -/
theorem bew_printed_zero (x a0 : ℝ) :
    ∫ a' in Iic a0, ({x} : Set ℝ).indicator (fun _ => (1 : ℝ)) a' = 0 := by
  rw [integral_indicator (measurableSet_singleton x), Measure.restrict_restrict
    (measurableSet_singleton x)]
  simp only [setIntegral_const, smul_eq_mul, mul_one]
  rw [Measure.real, measure_mono_null inter_subset_left Real.volume_singleton,
    ENNReal.toReal_zero]

/-- **Correction 2, the correct formula** (LS p. 1348): for the decision rule `g = a′(a, z)` and
the productivity kernel `π`, the image of `J` under the transition `δ_{g(a,z)} ⊗ π(·|z)` assigns
to `{a′ ≤ a°, z′ ≤ z°}` the mass `∫ 1{g(a, z) ≤ a°} π((−∞, z°]|z) dJ(a, z)`. `J` is invariant iff
it equals this image. -/
theorem bew_invariant_cdf (π : Kernel ℝ ℝ) [IsMarkovKernel π] {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) (J : Measure (ℝ × ℝ)) (a0 z0 : ℝ) :
    J.bind (Kernel.deterministic g hg ×ₖ π.comap Prod.snd measurable_snd)
        (Iic a0 ×ˢ Iic z0) =
      ∫⁻ p, (Iic a0).indicator 1 (g p) * π p.2 (Iic z0) ∂J := by
  rw [Measure.bind_apply (measurableSet_Iic.prod measurableSet_Iic)
    (Kernel.measurable _).aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [Kernel.prod_apply_prod, Kernel.deterministic_apply' hg _ measurableSet_Iic,
    Kernel.comap_apply]
  rfl

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Krusell et al.: guess and verify the value function

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.9.1-31.9.2,
pp. 1357-1362 (Krusell, Mukoyama, Rogerson and Şahin 2008). A deterministic Chang-Kim agent
with `z ≡ 1`, `1 + r = 1/β`, utility `log c − Bn`, `n ∈ {0, 1}`, budget
`a′ = a/β + wn − c`, `B > 1`.

**Method.** We write the guess (31.9.1) as a *lottery value*:
`V(a) = max_{ψ ∈ [0, 1]} [log((1 − β)a/β + wψ) − Bψ]/(1 − β)`, the value of consuming the
annuity of wealth plus a fraction `ψ` of the wage forever (`ksV`, `ks_phi_le`). This is the
time-averaging/lottery insight of §31.2. The Bellman inequality then follows from concavity of
the logarithm alone: for every choice `(n, a′)`,
`(1 − β)[log c − Bn] + β(1 − β)V(a′) ≤ φ(a, (1 − β)n + βψ*(a′)) ≤ (1 − β)V(a)`
(`ks_bellman_le`). This verifies (31.9.4) on all segments at once, including the corner regions
and the strict preferences the book leaves to the reader (see `KrusellPolicy`).

* The thresholds (31.9.2), (31.9.3), (31.9.6), (31.9.8) (`ksAlo`, `ksAhi`, `ksAsHi`, `ksAsLo`;
  `eq_31_9_2`, `eq_31_9_3`),
  footnote 11 (`a̲ < 0` iff `B > 1`, `ks_alo_neg`), footnote 14 (`a⋆ < a^⋆` iff `β > 1/2`,
  `ks_fn14`), and the ordering `a̲ < a⋆ < a^⋆ < ā` (`ks_order`).
* **(31.9.1)**: the three segments of `V` (`eq_31_9_1`).
* `V` is concave and `C¹` on `(a_lim, ∞)`, `a_lim = −βw/(1 − β)`, with
  `V′(a) = 1/(βc*(a))` (`ks_supergrad`, `ks_V_concave`, `ks_V_hasDerivAt`), strictly increasing
  (`ks_V_strictMono`); smooth pasting at `a̲` and `ā` with slope `B/(βw)`
  (`ks_smooth_pasting`).
* (31.9.5)-(31.9.8) and footnotes 12-13 (`eq_31_9_5`, `eq_31_9_7`, `ks_fn12`, `ks_fn13`).
* **The Bellman inequality** for every choice `(n, a′)`, with the equality conditions
  (`ks_bellman`, `ks_bellman_le`, `ks_bellman_eq`). The policies, the strict preferences and
  (31.9.4) itself are in `KrusellPolicy`; the sequence problem in `KrusellSequence`.
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

/-- The natural borrowing limit `a_lim = −βw/(1 − β)`. -/
noncomputable def ksAlim (β w : ℝ) : ℝ := -(β * w) / (1 - β)

/-- (31.9.2): `a̲ = βw(B⁻¹ − 1)/(1 − β)`. -/
noncomputable def ksAlo (β w B : ℝ) : ℝ := β * w / (1 - β) * (1 / B - 1)

/-- (31.9.3): `ā = βwB⁻¹/(1 − β)`. -/
noncomputable def ksAhi (β w B : ℝ) : ℝ := β * w / (1 - β) * (1 / B)

/-- (31.9.8): `a⋆ = a̲ + βw`. -/
noncomputable def ksAsLo (β w B : ℝ) : ℝ := ksAlo β w B + β * w

/-- (31.9.6): `a^⋆ = ā − βw`. -/
noncomputable def ksAsHi (β w B : ℝ) : ℝ := ksAhi β w B - β * w

/-- The unconstrained lottery weight `(w/B − (1 − β)a/β)/w`. -/
noncomputable def ksRaw (β w B a : ℝ) : ℝ := (w / B - (1 - β) * a / β) / w

/-- The optimal lottery weight `ψ*(a) ∈ [0, 1]`. -/
noncomputable def ksPsi (β w B a : ℝ) : ℝ := max 0 (min 1 (ksRaw β w B a))

/-- Optimal consumption `c*(a) = (1 − β)a/β + wψ*(a)`. -/
noncomputable def ksC (β w B a : ℝ) : ℝ := (1 - β) * a / β + w * ksPsi β w B a

/-- The flow value `φ(a, ψ) = log((1 − β)a/β + wψ) − Bψ`. -/
noncomputable def ksPhi (β w B a ψ : ℝ) : ℝ := Real.log ((1 - β) * a / β + w * ψ) - B * ψ

/-- The guessed value function (31.9.1), `V(a) = φ(a, ψ*(a))/(1 − β)`. -/
noncomputable def ksV (β w B a : ℝ) : ℝ := (Real.log (ksC β w B a) - B * ksPsi β w B a) / (1 - β)

variable {β w B : ℝ}

theorem ks_psi_mem (a : ℝ) : ksPsi β w B a ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ks_raw_eq (hβ0 : 0 < β) (hw : 0 < w) (a : ℝ) :
    ksRaw β w B a = 1 / B - (1 - β) * a / (β * w) := by
  unfold ksRaw; field_simp

/-- `ψ*(a) = 1` iff `a ≤ a̲` (the poor region). -/
theorem ks_raw_ge_one_iff (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} :
    1 ≤ ksRaw β w B a ↔ a ≤ ksAlo β w B := by
  rw [ks_raw_eq hβ0 hw, ksAlo]
  have h1 : 0 < 1 - β := by linarith
  constructor
  · intro h
    have : (1 - β) * a / (β * w) ≤ 1 / B - 1 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]; linarith
  · intro h
    rw [div_mul_eq_mul_div, le_div_iff₀ h1] at h
    have : (1 - β) * a / (β * w) ≤ 1 / B - 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith

/-- `raw(a) ≤ 0` iff `a ≥ ā` (the rich region). -/
theorem ks_raw_le_zero_iff (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} :
    ksRaw β w B a ≤ 0 ↔ ksAhi β w B ≤ a := by
  rw [ks_raw_eq hβ0 hw, ksAhi]
  have h1 : 0 < 1 - β := by linarith
  constructor
  · intro h
    have : 1 / B ≤ (1 - β) * a / (β * w) := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ h1]; linarith
  · intro h
    rw [div_mul_eq_mul_div, div_le_iff₀ h1] at h
    have : 1 / B ≤ (1 - β) * a / (β * w) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

/-- The poor region `a ≤ a̲`: `ψ* = 1`, `c* = (1 − β)a/β + w`. -/
theorem ks_poor (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} (ha : a ≤ ksAlo β w B) :
    ksPsi β w B a = 1 ∧ ksC β w B a = (1 - β) * a / β + w := by
  have h := (ks_raw_ge_one_iff hβ0 hβ1 hw).2 ha
  have : ksPsi β w B a = 1 := by
    unfold ksPsi; rw [min_eq_left h, max_eq_right zero_le_one]
  exact ⟨this, by unfold ksC; rw [this, mul_one]⟩

/-- The rich region `a ≥ ā`: `ψ* = 0`, `c* = (1 − β)a/β`. -/
theorem ks_rich (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} (ha : ksAhi β w B ≤ a) :
    ksPsi β w B a = 0 ∧ ksC β w B a = (1 - β) * a / β := by
  have h := (ks_raw_le_zero_iff hβ0 hβ1 hw).2 ha
  have : ksPsi β w B a = 0 := by
    unfold ksPsi; rw [max_eq_left (le_trans (min_le_right _ _) h)]
  exact ⟨this, by unfold ksC; rw [this, mul_zero, add_zero]⟩

/-- The middle region `a̲ ≤ a ≤ ā`: `ψ* = raw(a)` and `c* = w/B`. -/
theorem ks_mid (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} (h1 : ksAlo β w B ≤ a)
    (h2 : a ≤ ksAhi β w B) : ksPsi β w B a = ksRaw β w B a ∧ ksC β w B a = w / B := by
  have hlo : ksRaw β w B a ≤ 1 := by
    rcases h1.eq_or_lt with h | h
    · rw [← h]
      have := (ks_raw_ge_one_iff (B := B) hβ0 hβ1 hw).2 le_rfl
      rw [ks_raw_eq hβ0 hw, ksAlo]
      rw [ks_raw_eq hβ0 hw, ksAlo] at this
      have e : (1 - β) * (β * w / (1 - β) * (1 / B - 1)) / (β * w) = 1 / B - 1 := by
        field_simp [show (1 - β) ≠ 0 by linarith]
      rw [e]; linarith
    · by_contra hc; push Not at hc
      exact absurd ((ks_raw_ge_one_iff hβ0 hβ1 hw).1 hc.le) (not_le.2 h)
  have hhi : 0 ≤ ksRaw β w B a := by
    rcases h2.eq_or_lt with h | h
    · rw [h, ks_raw_eq hβ0 hw, ksAhi]
      have e : (1 - β) * (β * w / (1 - β) * (1 / B)) / (β * w) = 1 / B := by
        field_simp [show (1 - β) ≠ 0 by linarith]
      rw [e]; linarith
    · by_contra hc; push Not at hc
      exact absurd ((ks_raw_le_zero_iff hβ0 hβ1 hw).1 hc.le) (not_le.2 h)
  have hp : ksPsi β w B a = ksRaw β w B a := by
    unfold ksPsi; rw [min_eq_right hlo, max_eq_right hhi]
  refine ⟨hp, ?_⟩
  unfold ksC; rw [hp, ksRaw]; field_simp; ring

/-- `c*(a) > 0` above the natural borrowing limit. -/
theorem ks_C_pos (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) : 0 < ksC β w B a := by
  have h1 : 0 < 1 - β := by linarith
  rcases le_or_gt a (ksAlo β w B) with h | h
  · rw [(ks_poor hβ0 hβ1 hw h).2]
    unfold ksAlim at ha
    rw [div_lt_iff₀ h1] at ha
    have : 0 < (1 - β) * a + β * w := by linarith
    have e : (1 - β) * a / β + w = ((1 - β) * a + β * w) / β := by field_simp
    rw [e]; positivity
  rcases le_or_gt a (ksAhi β w B) with h' | h'
  · rw [(ks_mid hβ0 hβ1 hw h.le h').2]; positivity
  · rw [(ks_rich hβ0 hβ1 hw h'.le).2]
    have : 0 < ksAhi β w B := by unfold ksAhi; positivity
    have : 0 < a := by linarith
    positivity

/-- **The Kuhn-Tucker condition for `ψ*`**: `(w/c*(a) − B)(ψ − ψ*(a)) ≤ 0` on `[0, 1]`. -/
theorem ks_kkt (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) {ψ : ℝ} (hψ : ψ ∈ Icc (0 : ℝ) 1) :
    (w / ksC β w B a - B) * (ψ - ksPsi β w B a) ≤ 0 := by
  have hc := ks_C_pos hβ0 hβ1 hw hB ha
  rcases le_or_gt a (ksAlo β w B) with h | h
  · obtain ⟨hp, hcc⟩ := ks_poor hβ0 hβ1 hw h
    rw [hp]
    have hraw := (ks_raw_ge_one_iff (B := B) hβ0 hβ1 hw).2 h
    have : B ≤ w / ksC β w B a := by
      rw [le_div_iff₀ hc, hcc]
      unfold ksRaw at hraw
      rw [le_div_iff₀ hw] at hraw
      have : B * ((1 - β) * a / β + w) ≤ B * (w / B) := by
        apply mul_le_mul_of_nonneg_left _ hB.le; linarith
      rw [show B * (w / B) = w by field_simp] at this
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hψ.2])
  rcases le_or_gt a (ksAhi β w B) with h' | h'
  · rw [(ks_mid hβ0 hβ1 hw h.le h').2]
    have : w / (w / B) - B = 0 := by field_simp; ring
    rw [this, zero_mul]
  · obtain ⟨hp, hcc⟩ := ks_rich hβ0 hβ1 hw h'.le
    rw [hp]
    have hraw := (ks_raw_le_zero_iff (B := B) hβ0 hβ1 hw).2 h'.le
    have : w / ksC β w B a ≤ B := by
      rw [div_le_iff₀ hc, hcc]
      unfold ksRaw at hraw
      rw [div_nonpos_iff] at hraw
      rcases hraw with ⟨_, h1⟩ | ⟨h1, _⟩
      · linarith
      · have : w / B ≤ (1 - β) * a / β := by linarith
        have := mul_le_mul_of_nonneg_left this hB.le
        rw [show B * (w / B) = w by field_simp] at this
        linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hψ.1])

/-- **`ψ*(a)` maximises `φ(a, ·)` on `[0, 1]`**, strictly. -/
theorem ks_phi_le (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a ψ : ℝ}
    (ha : ksAlim β w < a) (hψ : ψ ∈ Icc (0 : ℝ) 1) (hpos : 0 < (1 - β) * a / β + w * ψ) :
    ksPhi β w B a ψ ≤ ksPhi β w B a (ksPsi β w B a) ∧
      (ψ ≠ ksPsi β w B a → ksPhi β w B a ψ < ksPhi β w B a (ksPsi β w B a)) := by
  have hc := ks_C_pos hβ0 hβ1 hw hB ha
  have hk := ks_kkt hβ0 hβ1 hw hB ha hψ
  have e : (1 - β) * a / β + w * ψ - ksC β w B a = w * (ψ - ksPsi β w B a) := by
    unfold ksC; ring
  have e2 : (w * (ψ - ksPsi β w B a)) / ksC β w B a =
      w / ksC β w B a * (ψ - ksPsi β w B a) := by field_simp
  unfold ksPhi
  rw [show (1 - β) * a / β + w * ksPsi β w B a = ksC β w B a from rfl]
  constructor
  · have := basic_log_le_tangent hpos hc
    rw [e, e2] at this
    nlinarith
  · intro hne
    have hne' : (1 - β) * a / β + w * ψ ≠ ksC β w B a := by
      intro h; apply hne
      have : w * (ψ - ksPsi β w B a) = 0 := by rw [← e, h, sub_self]
      have := (mul_eq_zero.1 this).resolve_left hw.ne'
      linarith
    have := basic_log_lt_tangent hpos hc hne'
    rw [e, e2] at this
    nlinarith

/-- `(1 − β)V(a) = φ(a, ψ*(a))`. -/
theorem ks_V_phi (hβ1 : β < 1) (a : ℝ) :
    (1 - β) * ksV β w B a = ksPhi β w B a (ksPsi β w B a) := by
  unfold ksV ksPhi ksC
  field_simp [show (1 - β) ≠ 0 by linarith]

/-- **The Bellman inequality by Jensen** (the core of §31.9.2): for `a, a′ > a_lim`,
`n ∈ [0, 1]` (in particular `n ∈ {0, 1}`) and `c = a/β + wn − a′ > 0`,
`log c − Bn + βV(a′) ≤ V(a)`. Equality forces `c = c*(a′)` and
`(1 − β)n + βψ*(a′) = ψ*(a)`; otherwise the inequality is strict. -/
theorem ks_bellman (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a n a' : ℝ}
    (ha : ksAlim β w < a) (hn : n ∈ Icc (0 : ℝ) 1) (ha' : ksAlim β w < a')
    (hc : 0 < a / β + w * n - a') :
    Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' ≤ ksV β w B a ∧
      ((a / β + w * n - a' ≠ ksC β w B a' ∨
          (1 - β) * n + β * ksPsi β w B a' ≠ ksPsi β w B a) →
        Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' < ksV β w B a) := by
  have h1β : 0 < 1 - β := by linarith
  set c := a / β + w * n - a' with hcdef
  have hc' := ks_C_pos hβ0 hβ1 hw hB ha'
  set ψh := (1 - β) * n + β * ksPsi β w B a' with hψh
  have hψh_mem : ψh ∈ Icc (0 : ℝ) 1 := by
    have := ks_psi_mem (β := β) (w := w) (B := B) a'
    constructor <;> nlinarith [hn.1, hn.2, this.1, this.2]
  have hsum : (1 - β) * c + β * ksC β w B a' = (1 - β) * a / β + w * ψh := by
    rw [hcdef, hψh]; simp only [ksC]; field_simp; ring
  have hpos : 0 < (1 - β) * a / β + w * ψh := by rw [← hsum]; positivity
  -- Jensen for the logarithm
  have hJ : (1 - β) * Real.log c + β * Real.log (ksC β w B a') ≤
      Real.log ((1 - β) * c + β * ksC β w B a') := by
    have := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 hc) (mem_Ioi.2 hc') h1β.le hβ0.le
      (by ring)
    simpa [smul_eq_mul] using this
  have hφ := ks_phi_le hβ0 hβ1 hw hB ha hψh_mem hpos
  have hVa := ks_V_phi (w := w) (B := B) hβ1 a
  have hVa' : (1 - β) * (β * ksV β w B a') =
      β * (Real.log (ksC β w B a') - B * ksPsi β w B a') := by
    unfold ksV; field_simp
  have key : (1 - β) * (Real.log c - B * n + β * ksV β w B a') =
      (1 - β) * Real.log c + β * Real.log (ksC β w B a') - B * ψh := by
    rw [mul_add, hVa', hψh]; ring
  have hphi : ksPhi β w B a ψh = Real.log ((1 - β) * c + β * ksC β w B a') - B * ψh := by
    unfold ksPhi; rw [hsum]
  constructor
  · have : (1 - β) * (Real.log c - B * n + β * ksV β w B a') ≤ (1 - β) * ksV β w B a := by
      rw [key, hVa]; linarith [hφ.1]
    exact le_of_mul_le_mul_left this h1β
  · intro hne
    have : (1 - β) * (Real.log c - B * n + β * ksV β w B a') < (1 - β) * ksV β w B a := by
      rw [key, hVa]
      rcases hne with hne | hne
      · have hJs : (1 - β) * Real.log c + β * Real.log (ksC β w B a') <
            Real.log ((1 - β) * c + β * ksC β w B a') := by
          have := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 hc) (mem_Ioi.2 hc') hne h1β hβ0
            (by ring)
          simpa [smul_eq_mul] using this
        linarith [hφ.1]
      · linarith [hφ.2 hne]
    exact lt_of_mul_lt_mul_left this h1β.le

/-- `ks_bellman`, the weak inequality. -/
theorem ks_bellman_le (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a n a' : ℝ}
    (ha : ksAlim β w < a) (hn : n ∈ Icc (0 : ℝ) 1) (ha' : ksAlim β w < a')
    (hc : 0 < a / β + w * n - a') :
    Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' ≤ ksV β w B a :=
  (ks_bellman hβ0 hβ1 hw hB ha hn ha' hc).1

/-- **Equality in the Bellman inequality**: if `c = c*(a′)` and
`(1 − β)n + βψ*(a′) = ψ*(a)`, then `log c − Bn + βV(a′) = V(a)`. -/
theorem ks_bellman_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a n a' : ℝ}
    (ha' : ksAlim β w < a') (hcc : a / β + w * n - a' = ksC β w B a')
    (hψ : (1 - β) * n + β * ksPsi β w B a' = ksPsi β w B a) :
    Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' = ksV β w B a := by
  have h1β : 0 < 1 - β := by linarith
  have hc' := ks_C_pos hβ0 hβ1 hw hB ha'
  -- `c*(a) = (1 − β)c + βc*(a′) = c*(a′)`
  have hCa : ksC β w B a = ksC β w B a' := by
    have : ksC β w B a = (1 - β) * (a / β + w * n - a') + β * ksC β w B a' := by
      simp only [ksC]; rw [← hψ]; field_simp; ring
    rw [this, hcc]; ring
  have e : (1 - β) * (Real.log (a / β + w * n - a') - B * n + β * ksV β w B a') =
      (1 - β) * ksV β w B a := by
    unfold ksV
    rw [hcc, hCa, ← hψ]
    field_simp
    ring
  exact mul_left_cancel₀ h1β.ne' e

/-! ### Thresholds -/

/-- **Footnote 11**, LS p. 1358: `a̲ < 0` iff `B > 1`. -/
theorem ks_alo_neg (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    ksAlo β w B < 0 ↔ 1 < B := by
  unfold ksAlo
  have hc : 0 < β * w / (1 - β) := div_pos (mul_pos hβ0 hw) (by linarith)
  constructor
  · intro h
    have : 1 / B - 1 < 0 := by
      by_contra h'; push Not at h'; nlinarith
    rw [sub_neg, div_lt_one hB] at this; exact this
  · intro h
    have : 1 / B - 1 < 0 := by rw [sub_neg, div_lt_one hB]; exact h
    nlinarith

/-- **Footnote 14**, LS pp. 1362-1363: `a⋆ < a^⋆` iff `β > 1/2`. -/
theorem ks_fn14 (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    ksAsLo β w B < ksAsHi β w B ↔ 1 / 2 < β := by
  unfold ksAsLo ksAsHi ksAlo ksAhi
  have h1 : 0 < 1 - β := by linarith
  have e : β * w / (1 - β) * (1 / B) - β * w - (β * w / (1 - β) * (1 / B - 1) + β * w) =
      β * w * (2 * β - 1) / (1 - β) := by field_simp; ring
  constructor
  · intro h
    have : 0 < β * w * (2 * β - 1) / (1 - β) := by linarith
    have : 0 < β * w * (2 * β - 1) := by
      by_contra h'; push Not at h'
      exact absurd this (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h' h1.le))
    have := (pos_iff_pos_of_mul_pos this).1 (mul_pos hβ0 hw)
    linarith
  · intro h
    have : 0 < β * w * (2 * β - 1) / (1 - β) := by
      have : 0 < 2 * β - 1 := by linarith
      positivity
    linarith

/-- `a_lim < a̲` for every `β ∈ (0, 1)`. -/
theorem ks_order_lim (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    ksAlim β w < ksAlo β w B := by
  unfold ksAlim ksAlo
  have : 0 < 1 - β := by linarith
  have e : β * w / (1 - β) * (1 / B - 1) - -(β * w) / (1 - β) =
      β * w / (1 - β) * (1 / B) := by field_simp; ring
  have : 0 < β * w / (1 - β) * (1 / B) := by positivity
  linarith

/-- LS p. 1362: for `β > 1/2`, `a̲ < a⋆ < a^⋆ < ā`; and `a_lim < a̲`. -/
theorem ks_order (hβ0 : 1 / 2 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    ksAlim β w < ksAlo β w B ∧ ksAlo β w B < ksAsLo β w B ∧
      ksAsLo β w B < ksAsHi β w B ∧ ksAsHi β w B < ksAhi β w B := by
  have hβ : 0 < β := by linarith
  refine ⟨ks_order_lim hβ hβ1 hw hB, ?_, (ks_fn14 hβ hβ1 hw hB).2 hβ0, ?_⟩
  · unfold ksAsLo; nlinarith
  · unfold ksAsHi; nlinarith

/-- `a̲` is a fixed point of working with `c = w/B`: `a̲/β + w − w/B = a̲`; and `ā` of not working:
`ā/β − w/B = ā`. -/
theorem ks_fixed (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) :
    ksAlo β w B / β + w - w / B = ksAlo β w B ∧ ksAhi β w B / β - w / B = ksAhi β w B := by
  have : (1 - β) ≠ 0 := by linarith
  unfold ksAlo ksAhi
  constructor <;> field_simp <;> ring

/-- **(31.9.2)**, LS p. 1358: the highest constant consumption from working forever,
`w + ra = w + (1 − β)a/β`, equals `w/B` iff `a = a̲`. -/
theorem eq_31_9_2 (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) {a : ℝ} :
    w + (1 - β) / β * a = w / B ↔ a = ksAlo β w B := by
  have h1 : (1 - β) ≠ 0 := by linarith
  unfold ksAlo
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **(31.9.3)**, LS p. 1358: the highest constant consumption from never working,
`ra = (1 − β)a/β`, equals `w/B` iff `a = ā`. -/
theorem eq_31_9_3 (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) {a : ℝ} :
    (1 - β) / β * a = w / B ↔ a = ksAhi β w B := by
  have h1 : (1 - β) ≠ 0 := by linarith
  unfold ksAhi
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp

/-- **(31.9.5)**, LS p. 1360: with `V′(a′) = B/(βw)` the working first-order condition
`1/((1 + r)a + w − a′) = βV′(a′)` gives `a′ = a/β + w − w/B`, and consumption `w/B`. -/
theorem eq_31_9_5 (hβ0 : 0 < β) (hw : 0 < w) (hB : 0 < B) {a a' : ℝ}
    (hpos : 0 < a / β + w - a') :
    1 / (a / β + w - a') = β * (B / (β * w)) ↔ a' = a / β + w - w / B := by
  rw [show β * (B / (β * w)) = B / w by field_simp, div_eq_div_iff hpos.ne' hw.ne']
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **(31.9.7)**, LS p. 1361: not working, `a′ = a/β − w/B`, consumption `w/B`. -/
theorem eq_31_9_7 (hβ0 : 0 < β) (hw : 0 < w) (hB : 0 < B) {a a' : ℝ}
    (hpos : 0 < a / β - a') :
    1 / (a / β - a') = β * (B / (β * w)) ↔ a' = a / β - w / B := by
  rw [show β * (B / (β * w)) = B / w by field_simp, div_eq_div_iff hpos.ne' hw.ne']
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **Footnote 12 / (31.9.6)**, LS p. 1360: `a^⋆/β + w − w/B = ā`. -/
theorem ks_fn12 (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) :
    ksAsHi β w B / β + w - w / B = ksAhi β w B := by
  have := (ks_fixed (w := w) hβ0 hβ1 hB).2
  unfold ksAsHi; field_simp; field_simp at this; linarith

/-- **Footnote 13 / (31.9.8)**, LS p. 1361: `a⋆/β − w/B = a̲`. -/
theorem ks_fn13 (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) :
    ksAsLo β w B / β - w / B = ksAlo β w B := by
  have := (ks_fixed (w := w) hβ0 hβ1 hB).1
  unfold ksAsLo; field_simp; field_simp at this; linarith

/-! ### The value function -/

/-- **(31.9.1)**, LS p. 1357: the three segments of the guessed value function. -/
theorem eq_31_9_1 (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ} :
    (a ≤ ksAlo β w B →
      ksV β w B a = (Real.log ((1 - β) / β * a + w) - B) / (1 - β)) ∧
    (ksAlo β w B ≤ a → a ≤ ksAhi β w B →
      ksV β w B a = 1 / (1 - β) * (Real.log (w / B) - 1) + B / (β * w) * a) ∧
    (ksAhi β w B ≤ a → ksV β w B a = Real.log ((1 - β) / β * a) / (1 - β)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · obtain ⟨hp, hc⟩ := ks_poor hβ0 hβ1 hw h
    unfold ksV; rw [hp, hc]; ring_nf
  · obtain ⟨hp, hc⟩ := ks_mid hβ0 hβ1 hw h h'
    unfold ksV; rw [hp, hc, ks_raw_eq hβ0 hw]
    field_simp
    ring
  · obtain ⟨hp, hc⟩ := ks_rich hβ0 hβ1 hw h
    unfold ksV; rw [hp, hc]; ring_nf

/-- **The supergradient of `V`**: for `x, y > a_lim`, `V(x) ≤ V(y) + (x − y)/(βc*(y))`. -/
theorem ks_supergrad (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {x y : ℝ}
    (hx : ksAlim β w < x) (hy : ksAlim β w < y) :
    ksV β w B x ≤ ksV β w B y + (x - y) / (β * ksC β w B y) := by
  have h1β : 0 < 1 - β := by linarith
  have hcx := ks_C_pos hβ0 hβ1 hw hB hx
  have hcy := ks_C_pos hβ0 hβ1 hw hB hy
  have hk := ks_kkt hβ0 hβ1 hw hB hy (ks_psi_mem (β := β) (w := w) (B := B) x)
  have ht := basic_log_le_tangent hcx hcy
  have e : ksC β w B x - ksC β w B y =
      (1 - β) * (x - y) / β + w * (ksPsi β w B x - ksPsi β w B y) := by unfold ksC; ring
  rw [e] at ht
  have hx' := ks_V_phi (w := w) (B := B) hβ1 x
  have hy' := ks_V_phi (w := w) (B := B) hβ1 y
  unfold ksPhi at hx' hy'
  rw [show (1 - β) * x / β + w * ksPsi β w B x = ksC β w B x from rfl] at hx'
  rw [show (1 - β) * y / β + w * ksPsi β w B y = ksC β w B y from rfl] at hy'
  have e2 : ((1 - β) * (x - y) / β + w * (ksPsi β w B x - ksPsi β w B y)) / ksC β w B y =
      (1 - β) * ((x - y) / (β * ksC β w B y)) +
        w / ksC β w B y * (ksPsi β w B x - ksPsi β w B y) := by
    field_simp
  rw [e2] at ht
  have : (1 - β) * ksV β w B x ≤ (1 - β) * (ksV β w B y + (x - y) / (β * ksC β w B y)) := by
    nlinarith
  exact le_of_mul_le_mul_left this h1β

/-- **`V` is concave** on `(a_lim, ∞)` (LS p. 1360). -/
theorem ks_V_concave (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    ConcaveOn ℝ (Ioi (ksAlim β w)) (ksV β w B) := by
  refine ⟨convex_Ioi _, fun x hx y hy s t hs ht hst => ?_⟩
  have hx' := sub_pos.2 (mem_Ioi.1 hx)
  have hy' := sub_pos.2 (mem_Ioi.1 hy)
  have hz : ksAlim β w < s * x + t * y := by
    have e : s * x + t * y - ksAlim β w = s * (x - ksAlim β w) + t * (y - ksAlim β w) := by
      rw [show t = 1 - s by linarith]; ring
    rcases hs.eq_or_lt with h | h
    · have ht1 : t = 1 := by linarith
      rw [← h, ht1]; simp only [zero_mul, one_mul, zero_add]; exact mem_Ioi.1 hy
    · nlinarith [mul_pos h hx', mul_nonneg ht hy'.le]
  set z := s * x + t * y with hzdef
  have h1 := ks_supergrad (B := B) hβ0 hβ1 hw hB hx hz
  have h2 := ks_supergrad (B := B) hβ0 hβ1 hw hB hy hz
  set G := 1 / (β * ksC β w B z) with hG
  have e1 : (x - z) / (β * ksC β w B z) = (x - z) * G := by rw [hG]; ring
  have e2 : (y - z) / (β * ksC β w B z) = (y - z) * G := by rw [hG]; ring
  rw [e1] at h1
  rw [e2] at h2
  have e : s * (x - z) + t * (y - z) = 0 := by
    rw [hzdef, show t = 1 - s by linarith]; ring
  have e3 : G * (s * (x - z) + t * (y - z)) = 0 := by rw [e, mul_zero]
  simp only [smul_eq_mul]
  rw [← hzdef]
  have e4 : s * ksV β w B z + t * ksV β w B z = ksV β w B z := by rw [← add_mul, hst, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

/-- `c*` is continuous. -/
theorem ks_C_continuous : Continuous (ksC β w B) := by
  unfold ksC ksPsi ksRaw
  fun_prop

/-- **`V` is differentiable** with `V′(a) = 1/(βc*(a))` on `(a_lim, ∞)`: it is `C¹`
(LS p. 1360). -/
theorem ks_V_hasDerivAt (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) : HasDerivAt (ksV β w B) (1 / (β * ksC β w B a)) a := by
  set g : ℝ → ℝ := fun y => 1 / (β * ksC β w B y) with hg
  have hca := ks_C_pos hβ0 hβ1 hw hB ha
  have hgc : ContinuousAt g a := by
    apply ContinuousAt.div continuousAt_const
      (continuousAt_const.mul ks_C_continuous.continuousAt)
    exact (mul_pos hβ0 hca).ne'
  rw [hasDerivAt_iff_tendsto]
  have hev : ∀ᶠ x in 𝓝 a, ksAlim β w < x := lt_mem_nhds ha
  have hbound : ∀ᶠ x in 𝓝 a, ‖x - a‖⁻¹ * ‖ksV β w B x - ksV β w B a - (x - a) • g a‖ ≤
      |g x - g a| := by
    filter_upwards [hev] with x hx
    have h1 := ks_supergrad (B := B) hβ0 hβ1 hw hB hx ha
    have h2 := ks_supergrad (B := B) hβ0 hβ1 hw hB ha hx
    simp only [Real.norm_eq_abs, smul_eq_mul]
    have e1 : (x - a) / (β * ksC β w B a) = (x - a) * g a := by simp only [hg]; ring
    have e2 : (a - x) / (β * ksC β w B x) = -((x - a) * g x) := by simp only [hg]; ring
    have hu : ksV β w B x - ksV β w B a - (x - a) * g a ≤ 0 := by linarith
    have hl : (g x - g a) * (x - a) ≤ ksV β w B x - ksV β w B a - (x - a) * g a := by
      linarith
    have hD : |ksV β w B x - ksV β w B a - (x - a) * g a| ≤ |g x - g a| * |x - a| := by
      rw [abs_of_nonpos hu]
      have := neg_abs_le ((g x - g a) * (x - a))
      rw [abs_mul] at this
      linarith
    rcases eq_or_ne x a with h | h
    · subst h; simp
    have hxa : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 h)
    rw [inv_mul_le_iff₀ hxa]
    linarith [mul_comm (|g x - g a|) (|x - a|)]
  have hlim : Tendsto (fun x => |g x - g a|) (𝓝 a) (𝓝 0) := by
    have h3 : ContinuousAt (fun x => |g x - g a|) a := (hgc.sub continuousAt_const).abs
    simpa using h3.tendsto
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) hbound hlim

/-- **`V` is strictly increasing** on `(a_lim, ∞)`. -/
theorem ks_V_strictMono (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {x y : ℝ}
    (hx : ksAlim β w < x) (hxy : x < y) : ksV β w B x < ksV β w B y := by
  have hy : ksAlim β w < y := hx.trans hxy
  have h := ks_supergrad (B := B) hβ0 hβ1 hw hB hx hy
  have hc := ks_C_pos hβ0 hβ1 hw hB hy
  have : (x - y) / (β * ksC β w B y) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

/-- **Smooth pasting**, LS p. 1359: the poor segment has slope `B/(βw)` at `a̲` and the rich
segment has slope `B/(βw)` at `ā`, the slope of the linear segment; and `V′ = B/(βw)` on
`[a̲, ā]`. -/
theorem ks_smooth_pasting (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    HasDerivAt (fun a => (Real.log ((1 - β) / β * a + w) - B) / (1 - β)) (B / (β * w))
        (ksAlo β w B) ∧
      HasDerivAt (fun a => Real.log ((1 - β) / β * a) / (1 - β)) (B / (β * w))
        (ksAhi β w B) ∧
      ∀ a ∈ Icc (ksAlo β w B) (ksAhi β w B),
        HasDerivAt (ksV β w B) (B / (β * w)) a := by
  have h1β : 0 < 1 - β := by linarith
  have hlo : (1 - β) / β * ksAlo β w B + w = w / B := by
    unfold ksAlo; field_simp; ring
  have hhi : (1 - β) / β * ksAhi β w B = w / B := by
    unfold ksAhi; field_simp
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · have hd : HasDerivAt (fun a => (1 - β) / β * a + w) ((1 - β) / β) (ksAlo β w B) := by
      simpa using ((hasDerivAt_id _).const_mul ((1 - β) / β)).add_const w
    have := ((hd.log (by rw [hlo]; positivity)).sub_const B).div_const (1 - β)
    convert this using 1
    rw [hlo]; field_simp
  · have hd : HasDerivAt (fun a => (1 - β) / β * a) ((1 - β) / β) (ksAhi β w B) := by
      simpa using (hasDerivAt_id _).const_mul ((1 - β) / β)
    have := (hd.log (by rw [hhi]; positivity)).div_const (1 - β)
    convert this using 1
    rw [hhi]; field_simp
  · have hlim : ksAlim β w < a := (ks_order_lim hβ0 hβ1 hw hB).trans_le ha.1
    have := ks_V_hasDerivAt hβ0 hβ1 hw hB hlim
    rw [(ks_mid hβ0 hβ1 hw ha.1 ha.2).2] at this
    convert this using 1
    field_simp

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Krusell et al.: completing the verification of (31.9.4)

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.9.2,
pp. 1359-1362. "We leave as an exercise for the reader to complete the verification of
conjectured value function (31.9.1)": here it is, for all segments.

* The working value equals `V` on `(a_lim, a^⋆]`: below `a̲` by staying put (work forever,
  `c = w + ra`, `ks_stay_work`), on `[a̲, a^⋆]` by (31.9.5) (`ks_mid_work`); together
  `ks_work_eq`. The leisure value equals `V` on `[a⋆, ∞)`: on `[a⋆, ā]` by (31.9.7)
  (`ks_mid_leisure`), above `ā` by staying put (`c = ra`, `ks_stay_leisure`); together
  `ks_leisure_eq`.
* **Strict preferences**: on `(a_lim, a⋆)` every no-work choice is strictly worse than `V`, and
  on `(a^⋆, ∞)` every work choice is (`ks_strict_work`, `ks_strict_leisure`). So agents
  below `a̲` strictly prefer to work forever and agents above `ā` never to work, and on
  `(a̲, a⋆)` (`(a^⋆, ā)`) agents strictly prefer to work (not to work).
* **(31.9.4)** for `β ≥ 1/2` (`eq_31_9_4`): `V(a)` is the maximum over `n ∈ {0, 1}` and `a′`.
* For `β < 1/2` no choice attains `V(a)` on the nonempty interval `(a^⋆, a⋆)`
  (`ks_beta_needed`): the book's assumption `β > 1/2` cannot be dropped.
-/

namespace LS.AggregateLaborSupply

open Set

variable {β w B : ℝ}

/-- `c*(a) = w/B` only on `[a̲, ā]`. -/
theorem ks_C_eq_mid (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (h : ksC β w B a = w / B) : ksAlo β w B ≤ a ∧ a ≤ ksAhi β w B := by
  have h1β : 0 < 1 - β := by linarith
  have hlo := (ks_fixed (w := w) hβ0 hβ1 hB).1
  have hhi := (ks_fixed (w := w) hβ0 hβ1 hB).2
  constructor
  · by_contra hc; push Not at hc
    rw [(ks_poor hβ0 hβ1 hw hc.le).2] at h
    -- `(1 − β)a/β + w < (1 − β)a̲/β + w = w/B`
    have e : (1 - β) * ksAlo β w B / β + w = w / B := by
      field_simp at hlo ⊢; linarith
    have : (1 - β) * a / β < (1 - β) * ksAlo β w B / β :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hc h1β) hβ0
    linarith
  · by_contra hc; push Not at hc
    rw [(ks_rich hβ0 hβ1 hw hc.le).2] at h
    have e : (1 - β) * ksAhi β w B / β = w / B := by
      field_simp at hhi ⊢; linarith
    have : (1 - β) * ksAhi β w B / β < (1 - β) * a / β :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hc h1β) hβ0
    linarith

/-- If `(1 − β)n + βψ*(a′) = ψ*(a)`, then `c*(a) = (1 − β)(a/β + wn − a′) + βc*(a′)`. -/
theorem ks_C_comb (hβ0 : 0 < β) {a n a' : ℝ}
    (hψ : (1 - β) * n + β * ksPsi β w B a' = ksPsi β w B a) :
    ksC β w B a = (1 - β) * (a / β + w * n - a') + β * ksC β w B a' := by
  simp only [ksC]; rw [← hψ]; field_simp; ring

/-- In the middle region the lottery weight is affine: `ψ*(a) = 1/B − (1 − β)a/(βw)`. -/
theorem ks_mid_psi (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} (h1 : ksAlo β w B ≤ a)
    (h2 : a ≤ ksAhi β w B) : ksPsi β w B a = 1 / B - (1 - β) * a / (β * w) := by
  rw [(ks_mid hβ0 hβ1 hw h1 h2).1, ks_raw_eq hβ0 hw]

/-- `a⋆ ≤ ā` and `a̲ ≤ a^⋆` for every `β ∈ (0, 1)`. -/
theorem ks_star_bounds (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) :
    ksAsLo β w B ≤ ksAhi β w B ∧ ksAlo β w B ≤ ksAsHi β w B := by
  have h1β : 0 < 1 - β := by linarith
  have e : ksAhi β w B - ksAlo β w B = β * w / (1 - β) := by
    unfold ksAhi ksAlo; ring
  have : β * w ≤ β * w / (1 - β) := by
    rw [le_div_iff₀ h1β]; nlinarith [mul_pos hβ0 hw]
  unfold ksAsLo ksAsHi
  constructor <;> linarith

/-- **Working forever below `a̲`** (LS p. 1358): for `a ∈ (a_lim, a̲]`, `a′ = a` and
`c = w + ra` attain `V(a)`. -/
theorem ks_stay_work (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) (h : a ≤ ksAlo β w B) :
    0 < a / β + w * 1 - a ∧
      Real.log (a / β + w * 1 - a) - B * 1 + β * ksV β w B a = ksV β w B a := by
  refine ⟨?_, ks_bellman_eq hβ0 hβ1 hw hB ha ?_ ?_⟩
  · have := ks_C_pos hβ0 hβ1 hw hB ha
    rw [(ks_poor hβ0 hβ1 hw h).2] at this
    have e : a / β + w * 1 - a = (1 - β) * a / β + w := by field_simp; ring
    rw [e]; exact this
  · rw [(ks_poor hβ0 hβ1 hw h).2]; field_simp; ring
  · rw [(ks_poor hβ0 hβ1 hw h).1]; ring

/-- **Working in the middle region** (LS pp. 1360-1361): for `a ∈ [a̲, a^⋆]`,
`a′ = a/β + w − w/B ∈ [a̲, ā]` (31.9.5) and `c = w/B` attain `V(a)`. -/
theorem ks_mid_work (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (h : ksAlo β w B ≤ a) (has : a ≤ ksAsHi β w B) :
    ksAlo β w B ≤ a / β + w - w / B ∧ a / β + w - w / B ≤ ksAhi β w B ∧
      a / β + w * 1 - (a / β + w - w / B) = w / B ∧
      Real.log (a / β + w * 1 - (a / β + w - w / B)) - B * 1 +
        β * ksV β w B (a / β + w - w / B) = ksV β w B a := by
  have hah : a ≤ ksAhi β w B := has.trans (by unfold ksAsHi; nlinarith [mul_pos hβ0 hw])
  have hfx := (ks_fixed (w := w) hβ0 hβ1 hB).1
  have hlo' : ksAlo β w B ≤ a / β + w - w / B := by
    have : ksAlo β w B / β ≤ a / β := div_le_div_of_nonneg_right h hβ0.le
    linarith
  have hhi' : a / β + w - w / B ≤ ksAhi β w B := by
    have := ks_fn12 (w := w) hβ0 hβ1 hB
    have : a / β ≤ ksAsHi β w B / β := div_le_div_of_nonneg_right has hβ0.le
    linarith
  have hlim' : ksAlim β w < a / β + w - w / B := (ks_order_lim hβ0 hβ1 hw hB).trans_le hlo'
  have hc : a / β + w * 1 - (a / β + w - w / B) = w / B := by ring
  refine ⟨hlo', hhi', hc, ks_bellman_eq hβ0 hβ1 hw hB hlim' ?_ ?_⟩
  · rw [hc, (ks_mid hβ0 hβ1 hw hlo' hhi').2]
  · rw [ks_mid_psi hβ0 hβ1 hw hlo' hhi', ks_mid_psi hβ0 hβ1 hw h hah]
    field_simp
    ring

/-- **Leisure in the middle region** (LS pp. 1361-1362): for `a ∈ [a⋆, ā]`,
`a′ = a/β − w/B ∈ [a̲, ā]` (31.9.7) and `c = w/B` attain `V(a)`. -/
theorem ks_mid_leisure (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (has : ksAsLo β w B ≤ a) (h : a ≤ ksAhi β w B) :
    ksAlo β w B ≤ a / β - w / B ∧ a / β - w / B ≤ ksAhi β w B ∧
      a / β + w * 0 - (a / β - w / B) = w / B ∧
      Real.log (a / β + w * 0 - (a / β - w / B)) - B * 0 +
        β * ksV β w B (a / β - w / B) = ksV β w B a := by
  have hlo : ksAlo β w B ≤ a := le_trans (by unfold ksAsLo; nlinarith [mul_pos hβ0 hw]) has
  have hfx := (ks_fixed (w := w) hβ0 hβ1 hB).2
  have hlo' : ksAlo β w B ≤ a / β - w / B := by
    have := ks_fn13 (w := w) hβ0 hβ1 hB
    have : ksAsLo β w B / β ≤ a / β := div_le_div_of_nonneg_right has hβ0.le
    linarith
  have hhi' : a / β - w / B ≤ ksAhi β w B := by
    have : a / β ≤ ksAhi β w B / β := div_le_div_of_nonneg_right h hβ0.le
    linarith
  have hlim' : ksAlim β w < a / β - w / B := (ks_order_lim hβ0 hβ1 hw hB).trans_le hlo'
  have hc : a / β + w * 0 - (a / β - w / B) = w / B := by ring
  refine ⟨hlo', hhi', hc, ks_bellman_eq hβ0 hβ1 hw hB hlim' ?_ ?_⟩
  · rw [hc, (ks_mid hβ0 hβ1 hw hlo' hhi').2]
  · rw [ks_mid_psi hβ0 hβ1 hw hlo' hhi', ks_mid_psi hβ0 hβ1 hw hlo h]
    field_simp
    ring

/-- **Never working above `ā`** (LS pp. 1358-1359): for `a ≥ ā`, `a′ = a` and `c = ra` attain
`V(a)`. -/
theorem ks_stay_leisure (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (h : ksAhi β w B ≤ a) :
    0 < a / β + w * 0 - a ∧
      Real.log (a / β + w * 0 - a) - B * 0 + β * ksV β w B a = ksV β w B a := by
  have hlo : ksAlo β w B ≤ a :=
    ((ks_star_bounds hβ0 hβ1 hw).2.trans (by unfold ksAsHi; nlinarith [mul_pos hβ0 hw])).trans h
  have ha : ksAlim β w < a := (ks_order_lim hβ0 hβ1 hw hB).trans_le hlo
  refine ⟨?_, ks_bellman_eq hβ0 hβ1 hw hB ha ?_ ?_⟩
  · have := ks_C_pos hβ0 hβ1 hw hB ha
    rw [(ks_rich hβ0 hβ1 hw h).2] at this
    have e : a / β + w * 0 - a = (1 - β) * a / β := by field_simp; ring
    rw [e]; exact this
  · rw [(ks_rich hβ0 hβ1 hw h).2]; field_simp; ring
  · rw [(ks_rich hβ0 hβ1 hw h).1]; ring

/-- **The working value equals `V` on `(a_lim, a^⋆]`** (LS pp. 1358 and 1361). -/
theorem ks_work_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) (has : a ≤ ksAsHi β w B) :
    ∃ a', ksAlim β w < a' ∧ 0 < a / β + w * 1 - a' ∧
      Real.log (a / β + w * 1 - a') - B * 1 + β * ksV β w B a' = ksV β w B a := by
  rcases le_or_gt a (ksAlo β w B) with h | h
  · exact ⟨a, ha, ks_stay_work hβ0 hβ1 hw hB ha h⟩
  · obtain ⟨h1, _, h3, h4⟩ := ks_mid_work hβ0 hβ1 hw hB h.le has
    exact ⟨_, (ks_order_lim hβ0 hβ1 hw hB).trans_le h1, by rw [h3]; positivity, h4⟩

/-- **The leisure value equals `V` on `[a⋆, ∞)`** (LS pp. 1358-1359 and 1362). -/
theorem ks_leisure_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (has : ksAsLo β w B ≤ a) :
    ∃ a', ksAlim β w < a' ∧ 0 < a / β + w * 0 - a' ∧
      Real.log (a / β + w * 0 - a') - B * 0 + β * ksV β w B a' = ksV β w B a := by
  rcases le_or_gt (ksAhi β w B) a with h | h
  · have hlo : ksAlo β w B ≤ a := le_trans (by unfold ksAsLo; nlinarith [mul_pos hβ0 hw]) has
    exact ⟨a, (ks_order_lim hβ0 hβ1 hw hB).trans_le hlo, ks_stay_leisure hβ0 hβ1 hw hB h⟩
  · obtain ⟨h1, _, h3, h4⟩ := ks_mid_leisure hβ0 hβ1 hw hB has h.le
    exact ⟨_, (ks_order_lim hβ0 hβ1 hw hB).trans_le h1, by rw [h3]; positivity, h4⟩

/-- **Strict preference for work below `a⋆`** (LS p. 1362, "the reader can verify"): for
`a ∈ (a_lim, a⋆)`, every no-work choice `a′` is strictly worse than `V(a)`. -/
theorem ks_strict_work (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a a' : ℝ}
    (ha : ksAlim β w < a) (has : a < ksAsLo β w B) (ha' : ksAlim β w < a')
    (hc : 0 < a / β + w * 0 - a') :
    Real.log (a / β + w * 0 - a') - B * 0 + β * ksV β w B a' < ksV β w B a := by
  refine (ks_bellman hβ0 hβ1 hw hB ha ⟨le_rfl, zero_le_one⟩ ha' hc).2 ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hcc, hψ⟩ := hcon
  have hpsi := ks_psi_mem (β := β) (w := w) (B := B) a'
  have hCa := ks_C_comb (w := w) (B := B) (n := 0) hβ0 hψ
  rw [hcc] at hCa
  have hCa' : ksC β w B a = ksC β w B a' := by rw [hCa]; ring
  rcases le_or_gt a (ksAlo β w B) with h | h
  · -- `ψ*(a) = 1 > β ≥ βψ*(a′)`
    rw [(ks_poor hβ0 hβ1 hw h).1] at hψ
    nlinarith [hpsi.2]
  · have hah : a ≤ ksAhi β w B := has.le.trans (ks_star_bounds hβ0 hβ1 hw).1
    rw [(ks_mid hβ0 hβ1 hw h.le hah).2] at hCa'
    have hmid' := ks_C_eq_mid hβ0 hβ1 hw hB hCa'.symm
    -- `a′ = a/β − w/B < a⋆/β − w/B = a̲`
    have hval : a' = a / β - w / B := by
      have : a / β + w * 0 - a' = w / B := by rw [hcc, ← hCa']
      linarith
    have := ks_fn13 (w := w) hβ0 hβ1 hB
    have : a / β < ksAsLo β w B / β := div_lt_div_of_pos_right has hβ0
    linarith [hmid'.1]

/-- **Strict preference for leisure above `a^⋆`** (LS p. 1362, "the reader can verify"): for
`a > a^⋆`, every work choice `a′` is strictly worse than `V(a)`. -/
theorem ks_strict_leisure (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a a' : ℝ}
    (ha : ksAlim β w < a) (has : ksAsHi β w B < a) (ha' : ksAlim β w < a')
    (hc : 0 < a / β + w * 1 - a') :
    Real.log (a / β + w * 1 - a') - B * 1 + β * ksV β w B a' < ksV β w B a := by
  refine (ks_bellman hβ0 hβ1 hw hB ha ⟨zero_le_one, le_rfl⟩ ha' hc).2 ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hcc, hψ⟩ := hcon
  have hpsi := ks_psi_mem (β := β) (w := w) (B := B) a'
  have hCa := ks_C_comb (w := w) (B := B) (n := 1) hβ0 hψ
  rw [hcc] at hCa
  have hCa' : ksC β w B a = ksC β w B a' := by rw [hCa]; ring
  rcases le_or_gt (ksAhi β w B) a with h | h
  · -- `ψ*(a) = 0 < 1 − β ≤ (1 − β) + βψ*(a′)`
    rw [(ks_rich hβ0 hβ1 hw h).1] at hψ
    nlinarith [hpsi.1]
  · have hal : ksAlo β w B ≤ a := (ks_star_bounds hβ0 hβ1 hw).2.trans has.le
    rw [(ks_mid hβ0 hβ1 hw hal h.le).2] at hCa'
    have hmid' := ks_C_eq_mid hβ0 hβ1 hw hB hCa'.symm
    -- `a′ = a/β + w − w/B > a^⋆/β + w − w/B = ā`
    have hval : a' = a / β + w - w / B := by
      have : a / β + w * 1 - a' = w / B := by rw [hcc, ← hCa']
      linarith
    have := ks_fn12 (w := w) hβ0 hβ1 hB
    have : ksAsHi β w B / β < a / β := div_lt_div_of_pos_right has hβ0
    linarith [hmid'.2]

/-- **(31.9.4)**, LS p. 1359: for `β ≥ 1/2` the guess `V` solves the Bellman equation on
`(a_lim, ∞)`: no choice `(n ∈ {0, 1}, a′)` beats `V(a)`, and some choice attains it. -/
theorem eq_31_9_4 (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) :
    (∀ n ∈ ({0, 1} : Set ℝ), ∀ a', ksAlim β w < a' → 0 < a / β + w * n - a' →
      Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' ≤ ksV β w B a) ∧
    (1 / 2 ≤ β → ∃ n ∈ ({0, 1} : Set ℝ), ∃ a', ksAlim β w < a' ∧ 0 < a / β + w * n - a' ∧
      Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' = ksV β w B a) := by
  refine ⟨fun n hn a' ha' hc => ks_bellman_le hβ0 hβ1 hw hB ha ?_ ha' hc, fun hβ => ?_⟩
  · rcases hn with h | h <;> rw [h]
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · rcases le_or_gt a (ksAsHi β w B) with h | h
    · obtain ⟨a', h1, h2, h3⟩ := ks_work_eq hβ0 hβ1 hw hB ha h
      exact ⟨1, Or.inr rfl, a', h1, h2, h3⟩
    · have hst : ksAsLo β w B ≤ ksAsHi β w B := by
        unfold ksAsLo ksAsHi ksAlo ksAhi
        have : 0 < 1 - β := by linarith
        have e : β * w / (1 - β) * (1 / B) - β * w - (β * w / (1 - β) * (1 / B - 1) + β * w) =
            β * w * (2 * β - 1) / (1 - β) := by field_simp; ring
        have : 0 ≤ β * w * (2 * β - 1) / (1 - β) := by
          have : 0 ≤ 2 * β - 1 := by linarith
          positivity
        linarith
      obtain ⟨a', h1, h2, h3⟩ := ks_leisure_eq hβ0 hβ1 hw hB (hst.trans h.le)
      exact ⟨0, Or.inl rfl, a', h1, h2, h3⟩

/-- **`β > 1/2` is needed** (LS p. 1362): for `β < 1/2` the interval `(a^⋆, a⋆)` is nonempty and
on it every choice `(n ∈ {0, 1}, a′)` is strictly worse than `V(a)`, so the guess (31.9.1)
does not solve (31.9.4) there. -/
theorem ks_beta_needed (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hw : 0 < w) (hB : 0 < B) :
    ksAsHi β w B < ksAsLo β w B ∧
    ∀ a, ksAsHi β w B < a → a < ksAsLo β w B → ∀ n ∈ ({0, 1} : Set ℝ), ∀ a',
      ksAlim β w < a' → 0 < a / β + w * n - a' →
        Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' < ksV β w B a := by
  have hβ1' : β < 1 := by linarith
  refine ⟨?_, fun a h1 h2 n hn a' ha' hc => ?_⟩
  · unfold ksAsLo ksAsHi ksAlo ksAhi
    have : 0 < 1 - β := by linarith
    have e : β * w / (1 - β) * (1 / B - 1) + β * w - (β * w / (1 - β) * (1 / B) - β * w) =
        β * w * (1 - 2 * β) / (1 - β) := by field_simp; ring
    have : 0 < β * w * (1 - 2 * β) / (1 - β) := by
      have : 0 < 1 - 2 * β := by linarith
      positivity
    linarith
  · have ha : ksAlim β w < a :=
      (ks_order_lim hβ0 hβ1' hw hB).trans_le ((ks_star_bounds hβ0 hβ1' hw).2.trans h1.le)
    rcases hn with h | h <;> subst h
    · exact ks_strict_work hβ0 hβ1' hw hB ha h2 ha' hc
    · exact ks_strict_leisure hβ0 hβ1' hw hB ha h1 ha' hc

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Krusell et al.: verification for the sequence problem with unbounded log returns

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.9,
pp. 1357-1363. Beyond the text (proposal decision 5): **the guess `V` of (31.9.1) is the value
of the sequence problem** `max Σ_t β^t [log c_t − Bn_t]`, although `log` is unbounded in both
directions and the returns are unbounded along feasible plans.

A plan from `a₀` is `(a_t, n_t, c_t)` with `n_t ∈ [0, 1]` (in particular `n_t ∈ {0, 1}`),
`c_t > 0`, `a_{t+1} = a_t/β + wn_t − c_t` (`1 + r = 1/β`) and assets bounded below (a weak
no-Ponzi condition; any borrowing limit qualifies).

* **The upper bound** (an Euler/transversality argument with the constant shadow price
  `1/c*(a₀)`, as in Ekeland-Scheinkman): every partial sum satisfies
  `Σ_{t<T} β^t[log c_t − Bn_t] ≤ (1 − β^T)V(a₀) + β^T(a₀ − L)/(βc*(a₀))` (`ks_seq_bound`), so
  every plan is eventually below `V(a₀) + ε` (`ks_seq_upper`).
* **Attainment**: the policy (work iff `a ≤ a^⋆`; stay put outside `[a̲, ā]`, (31.9.5) or
  (31.9.7) inside) (`ksPolN`, `ksPolA`) generates a feasible plan whose assets stay in
  `[min(a₀, a̲), max(a₀, ā)]` (`ks_path_bounds`), whose partial sums are
  `V(a₀) − β^TV(a_T)` (`ks_path_partial`), and which therefore converge to `V(a₀)`
  (`ks_seq_attain`), for `β ∈ [1/2, 1)`.
* Together: `V(a₀)` is the value of the sequence problem (`ks_sequence_value`). Consumption is
  constant along the optimal plan (`ks_path_consumption`): `c = w/B` once assets are in
  `[a̲, ā]`.
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

variable {β w B : ℝ}

/-- The labour policy: work iff `a ≤ a^⋆`. -/
noncomputable def ksPolN (β w B a : ℝ) : ℝ := if a ≤ ksAsHi β w B then 1 else 0

/-- The savings policy. -/
noncomputable def ksPolA (β w B a : ℝ) : ℝ :=
  if a ≤ ksAlo β w B then a
  else if a ≤ ksAsHi β w B then a / β + w - w / B
  else if a < ksAhi β w B then a / β - w / B
  else a

/-- The asset path generated by the policy from `a₀`. -/
noncomputable def ksPath (β w B a0 : ℝ) : ℕ → ℝ
  | 0 => a0
  | t + 1 => ksPolA β w B (ksPath β w B a0 t)

/-- **One step of the policy** (`β ≥ 1/2`): from `a > a_lim` the policy chooses
`n ∈ {0, 1}` and `a′ > a_lim` with positive consumption attaining `V(a)`; it keeps any interval
`[m, M] ⊇ [a̲, ā]` invariant. -/
theorem ks_policy_step (hβh : 1 / 2 ≤ β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) :
    (ksPolN β w B a = 0 ∨ ksPolN β w B a = 1) ∧ ksAlim β w < ksPolA β w B a ∧
      0 < a / β + w * ksPolN β w B a - ksPolA β w B a ∧
      Real.log (a / β + w * ksPolN β w B a - ksPolA β w B a) - B * ksPolN β w B a +
        β * ksV β w B (ksPolA β w B a) = ksV β w B a ∧
      ∀ m M, m ≤ ksAlo β w B → ksAhi β w B ≤ M → a ∈ Icc m M →
        ksPolA β w B a ∈ Icc m M := by
  have hβ0 : 0 < β := by linarith
  have hb := ks_star_bounds (B := B) hβ0 hβ1 hw
  have hst : ksAsLo β w B ≤ ksAsHi β w B := by
    rcases hβh.eq_or_lt with h | h
    · subst h; unfold ksAsLo ksAsHi ksAlo ksAhi; ring_nf; rfl
    · exact ((ks_fn14 hβ0 hβ1 hw hB).2 h).le
  have hsh : ksAsHi β w B < ksAhi β w B := by unfold ksAsHi; nlinarith [mul_pos hβ0 hw]
  rcases le_or_gt a (ksAlo β w B) with h1 | h1
  · have hn : ksPolN β w B a = 1 := by
      simp only [ksPolN, h1.trans hb.2, ↓reduceIte]
    have hA : ksPolA β w B a = a := by simp only [ksPolA, h1, ↓reduceIte]
    rw [hn, hA]
    obtain ⟨hc, he⟩ := ks_stay_work hβ0 hβ1 hw hB ha h1
    exact ⟨Or.inr rfl, ha, hc, he, fun m M _ _ h => h⟩
  rcases le_or_gt a (ksAsHi β w B) with h2 | h2
  · have hn : ksPolN β w B a = 1 := by simp only [ksPolN, h2, ↓reduceIte]
    have hA : ksPolA β w B a = a / β + w - w / B := by
      simp only [ksPolA, not_le.2 h1, h2, ↓reduceIte]
    rw [hn, hA]
    obtain ⟨hl, hh, hc, he⟩ := ks_mid_work hβ0 hβ1 hw hB h1.le h2
    exact ⟨Or.inr rfl, (ks_order_lim hβ0 hβ1 hw hB).trans_le hl, by rw [hc]; positivity, he,
      fun m M hm hM _ => ⟨hm.trans hl, hh.trans hM⟩⟩
  rcases lt_or_ge a (ksAhi β w B) with h3 | h3
  · have hn : ksPolN β w B a = 0 := by simp only [ksPolN, not_le.2 h2, ↓reduceIte]
    have hA : ksPolA β w B a = a / β - w / B := by
      simp only [ksPolA, not_le.2 h1, not_le.2 h2, h3, ↓reduceIte]
    rw [hn, hA]
    obtain ⟨hl, hh, hc, he⟩ := ks_mid_leisure hβ0 hβ1 hw hB (hst.trans h2.le) h3.le
    exact ⟨Or.inl rfl, (ks_order_lim hβ0 hβ1 hw hB).trans_le hl, by rw [hc]; positivity, he,
      fun m M hm hM _ => ⟨hm.trans hl, hh.trans hM⟩⟩
  · have hn : ksPolN β w B a = 0 := by simp only [ksPolN, not_le.2 h2, ↓reduceIte]
    have hA : ksPolA β w B a = a := by
      simp only [ksPolA, not_le.2 h1, not_le.2 h2, not_lt.2 h3, ↓reduceIte]
    rw [hn, hA]
    obtain ⟨hc, he⟩ := ks_stay_leisure hβ0 hβ1 hw hB h3
    exact ⟨Or.inl rfl, ha, hc, he, fun m M _ _ h => h⟩

/-- **The optimal asset path stays in `[min(a₀, a̲), max(a₀, ā)]`**, above `a_lim`. -/
theorem ks_path_bounds (hβh : 1 / 2 ≤ β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a0 : ℝ}
    (ha0 : ksAlim β w < a0) (t : ℕ) :
    ksPath β w B a0 t ∈ Icc (min a0 (ksAlo β w B)) (max a0 (ksAhi β w B)) := by
  have hβ0 : 0 < β := by linarith
  have hlim : ksAlim β w < min a0 (ksAlo β w B) := lt_min ha0 (ks_order_lim hβ0 hβ1 hw hB)
  induction t with
  | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | succ t ih =>
    exact (ks_policy_step hβh hβ1 hw hB (hlim.trans_le ih.1)).2.2.2.2 _ _ (min_le_right _ _)
      (le_max_right _ _) ih

theorem ks_path_lim (hβh : 1 / 2 ≤ β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a0 : ℝ}
    (ha0 : ksAlim β w < a0) (t : ℕ) : ksAlim β w < ksPath β w B a0 t := by
  have hβ0 : 0 < β := by linarith
  exact (lt_min ha0 (ks_order_lim hβ0 hβ1 hw hB)).trans_le
    (ks_path_bounds hβh hβ1 hw hB ha0 t).1

/-- Labour and consumption along the policy path. -/
noncomputable def ksPathN (β w B a0 : ℝ) (t : ℕ) : ℝ := ksPolN β w B (ksPath β w B a0 t)

noncomputable def ksPathC (β w B a0 : ℝ) (t : ℕ) : ℝ :=
  ksPath β w B a0 t / β + w * ksPathN β w B a0 t - ksPath β w B a0 (t + 1)

/-- **The partial sums along the policy path**:
`Σ_{t<T} β^t[log c_t − Bn_t] = V(a₀) − β^TV(a_T)`. -/
theorem ks_path_partial (hβh : 1 / 2 ≤ β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a0 : ℝ}
    (ha0 : ksAlim β w < a0) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * (Real.log (ksPathC β w B a0 t) - B * ksPathN β w B a0 t) =
      ksV β w B a0 - β ^ T * ksV β w B (ksPath β w B a0 T) := by
  induction T with
  | zero => simp [ksPath]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    have h := (ks_policy_step hβh hβ1 hw hB (ks_path_lim hβh hβ1 hw hB ha0 T)).2.2.2.1
    have e : ksPathC β w B a0 T = ksPath β w B a0 T / β + w * ksPolN β w B (ksPath β w B a0 T) -
        ksPolA β w B (ksPath β w B a0 T) := rfl
    have e2 : ksPath β w B a0 (T + 1) = ksPolA β w B (ksPath β w B a0 T) := rfl
    rw [e, e2, show ksPathN β w B a0 T = ksPolN β w B (ksPath β w B a0 T) from rfl, pow_succ]
    linear_combination (β ^ T) * h

/-- **Attainment** (`β ∈ [1/2, 1)`, `a₀ > a_lim`): the policy plan is feasible (`n_t ∈ {0, 1}`,
`c_t > 0`, the budget, assets bounded below) and its partial sums converge to `V(a₀)`. -/
theorem ks_seq_attain (hβh : 1 / 2 ≤ β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a0 : ℝ}
    (ha0 : ksAlim β w < a0) :
    (∀ t, ksPathN β w B a0 t = 0 ∨ ksPathN β w B a0 t = 1) ∧ (∀ t, 0 < ksPathC β w B a0 t) ∧
      (∀ t, ksPath β w B a0 (t + 1) = ksPath β w B a0 t / β + w * ksPathN β w B a0 t -
        ksPathC β w B a0 t) ∧ (∀ t, min a0 (ksAlo β w B) ≤ ksPath β w B a0 t) ∧
      Tendsto (fun T => ∑ t ∈ Finset.range T,
        β ^ t * (Real.log (ksPathC β w B a0 t) - B * ksPathN β w B a0 t)) atTop
        (𝓝 (ksV β w B a0)) := by
  have hβ0 : 0 < β := by linarith
  have hstep := fun t => ks_policy_step hβh hβ1 hw hB (ks_path_lim hβh hβ1 hw hB ha0 t)
  refine ⟨fun t => (hstep t).1, fun t => (hstep t).2.2.1, fun t => by
    unfold ksPathC; ring, fun t => (ks_path_bounds hβh hβ1 hw hB ha0 t).1, ?_⟩
  simp_rw [ks_path_partial hβh hβ1 hw hB ha0]
  -- `β^T V(a_T) → 0` since `V(a_T)` is bounded
  set m := min a0 (ksAlo β w B)
  set M := max a0 (ksAhi β w B)
  have hlim : ksAlim β w < m := lt_min ha0 (ks_order_lim hβ0 hβ1 hw hB)
  have hVb : ∀ T, ksV β w B m ≤ ksV β w B (ksPath β w B a0 T) ∧
      ksV β w B (ksPath β w B a0 T) ≤ ksV β w B M := by
    intro T
    have hb := ks_path_bounds hβh hβ1 hw hB ha0 T
    constructor
    · rcases hb.1.eq_or_lt with h | h
      · exact (congrArg (ksV β w B) h).le
      · exact (ks_V_strictMono hβ0 hβ1 hw hB hlim h).le
    · rcases hb.2.eq_or_lt with h | h
      · exact (congrArg (ksV β w B) h).le
      · exact (ks_V_strictMono hβ0 hβ1 hw hB (hlim.trans_le hb.1) h).le
  have hp : Tendsto (fun T : ℕ => β ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  have hlo : Tendsto (fun T : ℕ => β ^ T * ksV β w B m) atTop (𝓝 0) := by
    simpa using hp.mul_const (ksV β w B m)
  have hhi : Tendsto (fun T : ℕ => β ^ T * ksV β w B M) atTop (𝓝 0) := by
    simpa using hp.mul_const (ksV β w B M)
  have hsq : Tendsto (fun T : ℕ => β ^ T * ksV β w B (ksPath β w B a0 T)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun T => mul_le_mul_of_nonneg_left (hVb T).1 (pow_nonneg hβ0.le T))
      (fun T => mul_le_mul_of_nonneg_left (hVb T).2 (pow_nonneg hβ0.le T))
  simpa using (tendsto_const_nhds (x := ksV β w B a0)).sub hsq

/-- **The finite-horizon bound** for any plan: with `c₀ = c*(a₀)`, assets `a_t ≥ L`,
`Σ_{t<T} β^t[log c_t − Bn_t] ≤ (1 − β^T)V(a₀) + β^T(a₀ − L)/(βc₀)`. -/
theorem ks_seq_bound (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a0 L : ℝ}
    (ha0 : ksAlim β w < a0) {a n c : ℕ → ℝ} (h0 : a 0 = a0)
    (hn : ∀ t, n t ∈ Icc (0 : ℝ) 1) (hc : ∀ t, 0 < c t)
    (hbud : ∀ t, a (t + 1) = a t / β + w * n t - c t) (hL : ∀ t, L ≤ a t) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * (Real.log (c t) - B * n t) ≤
      (1 - β ^ T) * ksV β w B a0 + β ^ T * (a0 - L) / (β * ksC β w B a0) := by
  have h1β : 0 < 1 - β := by linarith
  set c0 := ksC β w B a0 with hc0
  have hc0p : 0 < c0 := ks_C_pos hβ0 hβ1 hw hB ha0
  have hV := ks_V_phi (w := w) (B := B) hβ1 a0
  unfold ksPhi at hV
  rw [show (1 - β) * a0 / β + w * ksPsi β w B a0 = c0 from rfl] at hV
  -- the per-period bound
  have hper : ∀ t, Real.log (c t) - B * n t ≤
      (1 - β) * ksV β w B a0 + (c t - w * n t - (1 - β) * a0 / β) / c0 := by
    intro t
    have ht := basic_log_le_tangent (hc t) hc0p
    have hk := ks_kkt hβ0 hβ1 hw hB ha0 (hn t)
    have e : (c t - w * n t - (1 - β) * a0 / β) / c0 =
        (c t - c0) / c0 - w / c0 * (n t - ksPsi β w B a0) := by
      rw [hc0]; unfold ksC; field_simp; ring
    rw [e]
    nlinarith
  -- the stronger statement with `a_T`
  have key : ∀ T, ∑ t ∈ Finset.range T, β ^ t * (Real.log (c t) - B * n t) ≤
      (1 - β ^ T) * ksV β w B a0 + (β ^ T * a0 - β ^ T * a T) / (β * c0) := by
    intro T
    induction T with
    | zero => simp [h0]
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have h1 := mul_le_mul_of_nonneg_left (hper T) (pow_nonneg hβ0.le T)
      have e : c T - w * n T = a T / β - a (T + 1) := by rw [hbud T]; ring
      have e2 : (1 - β ^ (T + 1)) * ksV β w B a0 +
          (β ^ (T + 1) * a0 - β ^ (T + 1) * a (T + 1)) / (β * c0) =
          (1 - β ^ T) * ksV β w B a0 + (β ^ T * a0 - β ^ T * a T) / (β * c0) +
            β ^ T * ((1 - β) * ksV β w B a0 + (a T / β - a (T + 1) - (1 - β) * a0 / β) / c0) := by
        rw [pow_succ]; field_simp; ring
      rw [e2, ← e]
      linarith
  have h := key T
  have hb : (β ^ T * a0 - β ^ T * a T) / (β * c0) ≤ β ^ T * (a0 - L) / (β * c0) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (hL T) (pow_nonneg hβ0.le T)]
  linarith

/-- **The upper bound**: every feasible plan with assets bounded below is eventually within any
`ε > 0` of `V(a₀)` from below: `limsup_T Σ_{t<T} β^t[log c_t − Bn_t] ≤ V(a₀)`. -/
theorem ks_seq_upper (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a0 L : ℝ}
    (ha0 : ksAlim β w < a0) {a n c : ℕ → ℝ} (h0 : a 0 = a0)
    (hn : ∀ t, n t ∈ Icc (0 : ℝ) 1) (hc : ∀ t, 0 < c t)
    (hbud : ∀ t, a (t + 1) = a t / β + w * n t - c t) (hL : ∀ t, L ≤ a t) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T in atTop,
      ∑ t ∈ Finset.range T, β ^ t * (Real.log (c t) - B * n t) ≤ ksV β w B a0 + ε := by
  have hp : Tendsto (fun T : ℕ => β ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  have hR : Tendsto (fun T : ℕ => (1 - β ^ T) * ksV β w B a0 +
      β ^ T * (a0 - L) / (β * ksC β w B a0)) atTop (𝓝 (ksV β w B a0)) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).mul_const (ksV β w B a0)).add
      ((hp.mul_const (a0 - L)).div_const (β * ksC β w B a0))
    simpa using this
  filter_upwards [hR.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with T hT
  exact (ks_seq_bound hβ0 hβ1 hw hB ha0 h0 hn hc hbud hL T).trans hT.le

/-- **`V` is the value of the sequence problem** (beyond the text; LS §31.9): for
`β ∈ [1/2, 1)` and `a₀ > a_lim`, no feasible plan with assets bounded below has
`limsup` of partial sums above `V(a₀)`, and the policy plan's partial sums converge to `V(a₀)`. -/
theorem ks_sequence_value (hβh : 1 / 2 ≤ β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a0 : ℝ}
    (ha0 : ksAlim β w < a0) :
    (∀ (a n c : ℕ → ℝ) (L : ℝ), a 0 = a0 → (∀ t, n t ∈ Icc (0 : ℝ) 1) → (∀ t, 0 < c t) →
      (∀ t, a (t + 1) = a t / β + w * n t - c t) → (∀ t, L ≤ a t) → ∀ ε > 0,
        ∀ᶠ T in atTop, ∑ t ∈ Finset.range T, β ^ t * (Real.log (c t) - B * n t) ≤
          ksV β w B a0 + ε) ∧
    Tendsto (fun T => ∑ t ∈ Finset.range T,
      β ^ t * (Real.log (ksPathC β w B a0 t) - B * ksPathN β w B a0 t)) atTop
      (𝓝 (ksV β w B a0)) := by
  have hβ0 : 0 < β := by linarith
  exact ⟨fun a n c L h0 hn hc hbud hL ε hε => ks_seq_upper hβ0 hβ1 hw hB ha0 h0 hn hc hbud hL hε,
    (ks_seq_attain hβh hβ1 hw hB ha0).2.2.2.2⟩

/-- **Constant consumption** along the policy (LS p. 1357): `c_t = c*(a_t)`, and `c_t = w/B`
whenever `a_t ∈ [a̲, ā]` (31.2.8). -/
theorem ks_path_consumption (hβh : 1 / 2 ≤ β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B)
    {a0 : ℝ} (ha0 : ksAlim β w < a0) (t : ℕ) (h1 : ksAlo β w B ≤ ksPath β w B a0 t)
    (h2 : ksPath β w B a0 t ≤ ksAhi β w B) : ksPathC β w B a0 t = w / B := by
  have hβ0 : 0 < β := by linarith
  set a := ksPath β w B a0 t with ha
  have hst : ksAsLo β w B ≤ ksAsHi β w B := by
    rcases hβh.eq_or_lt with h | h
    · subst h; unfold ksAsLo ksAsHi ksAlo ksAhi; ring_nf; rfl
    · exact ((ks_fn14 hβ0 hβ1 hw hB).2 h).le
  have e : ksPathC β w B a0 t = a / β + w * ksPolN β w B a - ksPolA β w B a := rfl
  rw [e]
  rcases h1.eq_or_lt with h | h
  · have hn : ksPolN β w B a = 1 := by
      simp only [ksPolN, ← h, (ks_star_bounds (B := B) hβ0 hβ1 hw).2, ↓reduceIte]
    have hA : ksPolA β w B a = a := by simp only [ksPolA, ← h, le_refl, ↓reduceIte]
    rw [hn, hA, ← h]
    have := (ks_fixed (w := w) hβ0 hβ1 hB).1
    linarith
  rcases le_or_gt a (ksAsHi β w B) with h3 | h3
  · have hn : ksPolN β w B a = 1 := by simp only [ksPolN, h3, ↓reduceIte]
    have hA : ksPolA β w B a = a / β + w - w / B := by
      simp only [ksPolA, not_le.2 h, h3, ↓reduceIte]
    rw [hn, hA]; ring
  rcases h2.lt_or_eq with h4 | h4
  · have hn : ksPolN β w B a = 0 := by simp only [ksPolN, not_le.2 h3, ↓reduceIte]
    have hA : ksPolA β w B a = a / β - w / B := by
      simp only [ksPolA, not_le.2 h, not_le.2 h3, h4, ↓reduceIte]
    rw [hn, hA]; ring
  · have hn : ksPolN β w B a = 0 := by simp only [ksPolN, not_le.2 h3, ↓reduceIte]
    have hA : ksPolA β w B a = a := by
      simp only [ksPolA, not_le.2 h, not_le.2 h3, not_lt.2 h4.symm.le, ↓reduceIte]
    rw [hn, hA, h4]
    have := (ks_fixed (w := w) hβ0 hβ1 hB).2
    linarith

end LS.AggregateLaborSupply

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# No pillars at the intensive margin

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.10-31.11,
pp. 1364-1368 (Rogerson and Wallenius 2013, "RW").

* (31.11.1)-(31.11.2): `v^RW` has IES for labour `γ(1 − n)/n` and `v^P(n) = n^{1+1/φ}` has
  IES `φ` (`eq_31_11_1`, `eq_31_11_2`), computed from first and second derivatives.
* **(31.11.3) as a time-averaging choice**: with no discounting and log utility, an hours option
  `n` at wage `w_n` is worth `log(w_n n/v(n)) − 1` at its optimal career length `T = 1/v(n)`
  (`pil_option_value`), so full time is preferred iff (31.11.3) (`eq_31_11_3`).
* For `v^P`, (31.11.3) is `φ ≥ log ε_n/log ε_w` (`eq_31_11_3_P`); at RW's `ε_n = 1/2`,
  `ε_w = 3/4` the bound lies in `(2.4, 2.5)` (`pil_rw_bound`).
* For `v^RW` with `γ = 1/2`, `v(n) = n/(1 − n)` and (31.11.3) holds at `n_f = 0.385`
  (`pil_rw_half`); the RW threshold `γ* ≈ 0.476` (IES `≈ 0.76`, printed `0.77`) is a numerical
  root and is not formalised.
* **Fragility (31.11.4)**, footnotes 16-17: the blend `v^LS = μ₁v₀ + μ₂v^P(n − n_p)` meets the
  normalisations `v^LS(n_p) = ε_nε_w`, `v^LS(n_f) = 1` (`pil_normalise`), its derivatives at
  `n_f` (`pil_vP_shift_deriv`), and its IES at `n_f` is below any `η > 0` for small `φ`
  (`pil_fragility`). The condition `μ₁v₀(n_f) < 1` of footnote 16 holds for `v₀ = v^RW`,
  `γ = 1/2` at RW's numbers (`pil_fn16_instance`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

/-- RW's disutility (31.11.1), `v^RW(n) = [1 − (1 − n)^{1−1/γ}]/(1 − 1/γ)`. -/
noncomputable def vRW (γ n : ℝ) : ℝ := (1 - (1 - n) ^ (1 - 1 / γ)) / (1 - 1 / γ)

/-- The Prescott et al. disutility (31.11.2), `v^P(n) = n^{1+1/φ}`. -/
noncomputable def vP (φ n : ℝ) : ℝ := n ^ (1 + 1 / φ)

/-- **(31.11.1)**, LS p. 1365: for `γ > 0`, `γ ≠ 1`, `n ∈ (0, 1)`:
`v^RW′(n) = (1 − n)^{−1/γ}`, `v^RW″(n) = (1/γ)(1 − n)^{−1/γ−1}`, and the IES for labour
`v′/(nv″)` is `γ(1 − n)/n`. -/
theorem eq_31_11_1 {γ n : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hn0 : 0 < n) (hn1 : n < 1) :
    HasDerivAt (vRW γ) ((1 - n) ^ (-(1 / γ))) n ∧
      HasDerivAt (fun m => (1 - m) ^ (-(1 / γ))) (1 / γ * (1 - n) ^ (-(1 / γ) - 1)) n ∧
      (1 - n) ^ (-(1 / γ)) / (n * (1 / γ * (1 - n) ^ (-(1 / γ) - 1))) = γ * (1 - n) / n := by
  have h1n : 0 < 1 - n := by linarith
  have hp : 1 - 1 / γ ≠ 0 := by
    intro h; apply hγ1; field_simp at h; linarith
  have hsub : HasDerivAt (fun m : ℝ => 1 - m) (-1) n := by
    simpa using (hasDerivAt_id n).const_sub 1
  refine ⟨?_, ?_, ?_⟩
  · have h := ((hsub.rpow_const (p := 1 - 1 / γ) (Or.inl h1n.ne')).const_sub 1).div_const
      (1 - 1 / γ)
    refine h.congr_deriv ?_
    rw [show 1 - 1 / γ - 1 = -(1 / γ) by ring]
    field_simp
  · have h := hsub.rpow_const (p := -(1 / γ)) (Or.inl h1n.ne')
    refine h.congr_deriv ?_
    ring
  · have e : (1 - n) ^ (-(1 / γ)) = (1 - n) ^ (-(1 / γ) - 1) * (1 - n) := by
      rw [← Real.rpow_add_one h1n.ne']; ring_nf
    rw [e]
    have := Real.rpow_pos_of_pos h1n (-(1 / γ) - 1)
    field_simp

/-- **(31.11.2)**, LS p. 1365: `v^P′(n) = (1 + 1/φ)n^{1/φ}`, `v^P″(n) = (1 + 1/φ)(1/φ)n^{1/φ−1}`,
and the IES for labour is the constant `φ` (`n > 0`, `φ > 0`). -/
theorem eq_31_11_2 {φ n : ℝ} (hφ : 0 < φ) (hn : 0 < n) :
    HasDerivAt (vP φ) ((1 + 1 / φ) * n ^ (1 / φ)) n ∧
      HasDerivAt (fun m => (1 + 1 / φ) * m ^ (1 / φ)) ((1 + 1 / φ) * (1 / φ * n ^ (1 / φ - 1))) n ∧
      (1 + 1 / φ) * n ^ (1 / φ) / (n * ((1 + 1 / φ) * (1 / φ * n ^ (1 / φ - 1)))) = φ := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Real.hasDerivAt_rpow_const (x := n) (p := 1 + 1 / φ) (Or.inl hn.ne')
    refine h.congr_deriv ?_
    ring_nf
  · exact (Real.hasDerivAt_rpow_const (x := n) (p := 1 / φ) (Or.inl hn.ne')).const_mul _
  · have e : n ^ (1 / φ) = n ^ (1 / φ - 1) * n := by
      rw [← Real.rpow_add_one hn.ne']; ring_nf
    rw [e]
    have := Real.rpow_pos_of_pos hn (1 / φ - 1)
    field_simp

/-- **The value of an hours option** (LS p. 1366): with no discounting and log utility, working
`n > 0` hours at wage `w_n > 0` per hour with disutility `v(n) > 0` for a career `T > 0` is worth
`log(w_n nT) − Tv(n) ≤ log(w_n n/v(n)) − 1`, with equality at `T = 1/v(n)`. -/
theorem pil_option_value {wn n vn T : ℝ} (hw : 0 < wn) (hn : 0 < n) (hv : 0 < vn) (hT : 0 < T) :
    Real.log (wn * n * T) - T * vn ≤ Real.log (wn * n / vn) - 1 ∧
      Real.log (wn * n * (1 / vn)) - 1 / vn * vn = Real.log (wn * n / vn) - 1 := by
  have h := basic_logAffine_max (K := 1) (a := 0) (b := wn * n) (B := vn) (Rh := 1 / vn)
    zero_le_one (by positivity) (by field_simp; ring) (R := T) (by positivity)
  unfold logAffine at h
  simp only [zero_add, one_mul] at h
  have e : 1 / vn * vn = 1 := by field_simp
  have e' : vn * (1 / vn) = 1 := by field_simp
  have e2 : wn * n * (1 / vn) = wn * n / vn := by ring
  refine ⟨?_, by rw [e, e2]⟩
  rw [e', e2] at h
  linarith [mul_comm T vn]

/-- **(31.11.3)**, LS p. 1366: full time `n_f` (wage `w_f`) beats part time `n_p = ε_nn_f`
(wage `ε_ww_f`) iff `v(ε_nn_f)/(ε_nn_f) ≥ (ε_ww_f/w_f) v(n_f)/n_f`. -/
theorem eq_31_11_3 {v : ℝ → ℝ} {nf wf en ew : ℝ} (hnf : 0 < nf) (hwf : 0 < wf) (hen : 0 < en)
    (hew : 0 < ew) (hvf : 0 < v nf) (hvp : 0 < v (en * nf)) :
    Real.log (ew * wf * (en * nf) / v (en * nf)) - 1 ≤ Real.log (wf * nf / v nf) - 1 ↔
      ew * wf / wf * (v nf / nf) ≤ v (en * nf) / (en * nf) := by
  rw [sub_le_sub_iff_right, Real.log_le_log_iff (by positivity) (by positivity),
    div_le_div_iff₀ hvp hvf]
  have e : ew * wf / wf * (v nf / nf) = ew * v nf / nf := by field_simp
  rw [e, div_le_div_iff₀ hnf (mul_pos hen hnf)]
  have hwn := mul_pos hwf hnf
  constructor
  · intro h
    have : ew * en * v nf ≤ v (en * nf) := by nlinarith
    nlinarith
  · intro h
    have : ew * en * v nf ≤ v (en * nf) := by nlinarith
    nlinarith

/-- **(31.11.3) for `v^P`**, LS p. 1366: with `ε_n, ε_w ∈ (0, 1)`, full time is preferred iff
`φ ≥ log ε_n/log ε_w`. -/
theorem eq_31_11_3_P {φ nf en ew : ℝ} (hφ : 0 < φ) (hnf : 0 < nf) (hen0 : 0 < en)
    (hew0 : 0 < ew) (hew1 : ew < 1) :
    ew * (vP φ nf / nf) ≤ vP φ (en * nf) / (en * nf) ↔ Real.log en / Real.log ew ≤ φ := by
  have hlog : Real.log ew < 0 := Real.log_neg hew0 hew1
  have e1 : vP φ nf / nf = nf ^ (1 / φ) := by
    unfold vP; rw [Real.rpow_add hnf, Real.rpow_one]; field_simp
  have e2 : vP φ (en * nf) / (en * nf) = en ^ (1 / φ) * nf ^ (1 / φ) := by
    unfold vP
    have hp := mul_pos hen0 hnf
    rw [Real.rpow_add hp, Real.rpow_one, Real.mul_rpow hen0.le hnf.le]
    field_simp
  rw [e1, e2, mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hnf _),
    ← Real.log_le_log_iff hew0 (Real.rpow_pos_of_pos hen0 _), Real.log_rpow hen0,
    div_le_iff_of_neg hlog]
  constructor
  · intro h
    have : Real.log ew * φ ≤ Real.log en := by
      have := mul_le_mul_of_nonneg_left h hφ.le
      field_simp at this; linarith
    linarith
  · intro h
    have : Real.log ew ≤ 1 / φ * Real.log en := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hφ]; linarith
    exact this

/-- **The `v^P` bound at RW's numbers**, LS p. 1366: `2.4 < log(1/2)/log(3/4) < 2.5`
("greater than 2.4"). -/
theorem pil_rw_bound :
    (2.4 : ℝ) < Real.log (1 / 2) / Real.log (3 / 4) ∧
      Real.log (1 / 2) / Real.log (3 / 4) < 2.5 := by
  have h34 : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have e1 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have e2 : Real.log (3 / 4) = -Real.log (4 / 3) := by
    rw [show (3 : ℝ) / 4 = (4 / 3)⁻¹ by norm_num, Real.log_inv]
  -- `12 log(4/3) < 5 log 2` and `2 log 2 < 5 log(4/3)`
  have p1 : Real.log ((4 / 3 : ℝ) ^ 12) = 12 * Real.log (4 / 3) := by
    rw [Real.log_pow]; norm_num
  have p2 : Real.log ((2 : ℝ) ^ 5) = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have p3 : Real.log ((2 : ℝ) ^ 2) = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have p4 : Real.log ((4 / 3 : ℝ) ^ 5) = 5 * Real.log (4 / 3) := by
    rw [Real.log_pow]; norm_num
  have h1 : 12 * Real.log (4 / 3) < 5 * Real.log 2 := by
    rw [← p1, ← p2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : 2 * Real.log 2 < 5 * Real.log (4 / 3) := by
    rw [← p3, ← p4]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hpos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  rw [e1, e2, neg_div_neg_eq]
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- **`v^RW` with `γ = 1/2`**: `v(n) = n/(1 − n)`, and (31.11.3) holds at RW's
`n_f = 0.385`, `ε_n = 1/2`, `ε_w = 3/4`, with IES for labour `γ(1 − n_f)/n_f = 123/154 ≈ 0.80`
at `n_f`. -/
theorem pil_rw_half {n : ℝ} (hn : n < 1) :
    vRW (1 / 2) n = n / (1 - n) ∧
      3 / 4 * (vRW (1 / 2) 0.385 / 0.385) ≤ vRW (1 / 2) (1 / 2 * 0.385) / (1 / 2 * 0.385) ∧
      (1 / 2 : ℝ) * (1 - 0.385) / 0.385 = 123 / 154 := by
  have hv : ∀ m : ℝ, m < 1 → vRW (1 / 2) m = m / (1 - m) := by
    intro m hm
    unfold vRW
    rw [show (1 : ℝ) - 1 / (1 / 2) = -1 by norm_num, Real.rpow_neg_one]
    have : 1 - m ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨hv n hn, ?_, by norm_num⟩
  rw [hv _ (by norm_num), hv _ (by norm_num)]
  norm_num

/-- The blended disutility (31.11.4), `v^LS(n) = μ₁v₀(n) + μ₂v^P(max{0, n − n_p})`. -/
noncomputable def vLS (v0 : ℝ → ℝ) (μ1 μ2 φ np n : ℝ) : ℝ := μ1 * v0 n + μ2 * vP φ (max 0 (n - np))

/-- **Footnote 16**, LS p. 1368: with `μ₁ = ε_nε_w/v₀(n_p)` and
`μ₂ = (1 − μ₁v₀(n_f))/v^P(n_f − n_p)`, `v^LS(n_p) = ε_nε_w` and `v^LS(n_f) = 1`. -/
theorem pil_normalise {v0 : ℝ → ℝ} {φ np nf κ : ℝ} (hφ : 0 < φ) (hnp : np < nf)
    (hv0 : 0 < v0 np) :
    vLS v0 (κ / v0 np) ((1 - κ / v0 np * v0 nf) / vP φ (nf - np)) φ np np = κ ∧
      vLS v0 (κ / v0 np) ((1 - κ / v0 np * v0 nf) / vP φ (nf - np)) φ np nf = 1 := by
  have hx : 0 < nf - np := by linarith
  have hvP : 0 < vP φ (nf - np) := Real.rpow_pos_of_pos hx _
  unfold vLS
  constructor
  · rw [sub_self, max_self]
    unfold vP
    rw [Real.zero_rpow (by positivity)]
    field_simp
    ring
  · rw [max_eq_right hx.le]
    field_simp
    ring

/-- The derivatives of the Prescott component at `n_f > n_p`:
`d/dn (n − n_p)^{1+1/φ} = (1 + 1/φ)(n − n_p)^{1/φ}` and
`d/dn (1 + 1/φ)(n − n_p)^{1/φ} = (1 + 1/φ)(1/φ)(n − n_p)^{1/φ−1}`. -/
theorem pil_vP_shift_deriv {φ np nf : ℝ} (hnp : np < nf) :
    HasDerivAt (fun n => (n - np) ^ (1 + 1 / φ)) ((1 + 1 / φ) * (nf - np) ^ (1 / φ)) nf ∧
      HasDerivAt (fun n => (1 + 1 / φ) * (n - np) ^ (1 / φ))
        ((1 + 1 / φ) * (1 / φ * (nf - np) ^ (1 / φ - 1))) nf := by
  have hx : 0 < nf - np := by linarith
  have hs : HasDerivAt (fun n : ℝ => n - np) 1 nf := by simpa using (hasDerivAt_id nf).sub_const np
  constructor
  · have h := hs.rpow_const (p := 1 + 1 / φ) (Or.inl hx.ne')
    refine h.congr_deriv ?_
    ring_nf
  · have h := (hs.rpow_const (p := 1 / φ) (Or.inl hx.ne')).const_mul (1 + 1 / φ)
    refine h.congr_deriv ?_
    ring

/-- The IES at `n_f` of the blend, from its derivatives: with `x = n_f − n_p`,
`D = 1 − μ₁v₀(n_f)`, `μ₂x^{1+1/φ} = D`, `v′ = μ₁d₁ + D(1 + 1/φ)/x` and
`v″ = μ₁d₂ + D(1 + 1/φ)/(φx²)`. -/
noncomputable def pilIES (μ1 d1 d2 D x φ nf : ℝ) : ℝ :=
  (μ1 * d1 + D * (1 + 1 / φ) / x) / (nf * (μ1 * d2 + D * (1 + 1 / φ) / (φ * x ^ 2)))

/-- The derivatives of `μ₂(n − n_p)^{1+1/φ}` at `n_f` with `μ₂ = D/x^{1+1/φ}` are
`D(1 + 1/φ)/x` and `D(1 + 1/φ)/(φx²)`. -/
theorem pil_blend_derivs {φ D x : ℝ} (hx : 0 < x) :
    D / x ^ (1 + 1 / φ) * ((1 + 1 / φ) * x ^ (1 / φ)) = D * (1 + 1 / φ) / x ∧
      D / x ^ (1 + 1 / φ) * ((1 + 1 / φ) * (1 / φ * x ^ (1 / φ - 1))) =
        D * (1 + 1 / φ) / (φ * x ^ 2) := by
  have h1 : x ^ (1 + 1 / φ) = x ^ (1 / φ) * x := by
    rw [add_comm, Real.rpow_add_one hx.ne']
  have h2 : x ^ (1 / φ) = x ^ (1 / φ - 1) * x := by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  have hp : 0 < x ^ (1 / φ - 1) := Real.rpow_pos_of_pos hx _
  rw [h1, h2]
  constructor
  · field_simp
  · field_simp

/-- **Fragility** (LS pp. 1367-1368, footnotes 16-17): if `μ₁, d₁, d₂ ≥ 0` (the base `v₀` is
increasing and convex), `D = 1 − μ₁v₀(n_f) > 0`, `x = n_f − n_p > 0` and `n_f > 0`, then for
every `η > 0` some `φ > 0` makes the IES of `v^LS` at `n_f` smaller than `η`. -/
theorem pil_fragility {μ1 d1 d2 D x nf : ℝ} (hμ : 0 ≤ μ1) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hD : 0 < D) (hx : 0 < x) (hnf : 0 < nf) {η : ℝ} (hη : 0 < η) :
    ∃ φ > 0, pilIES μ1 d1 d2 D x φ nf < η := by
  set K := x ^ 2 * μ1 * d1 / (nf * D) + x / nf + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨η / K, div_pos hη hK0, ?_⟩
  set φ := η / K with hφ
  have hφ0 : 0 < φ := div_pos hη hK0
  have ha : 0 < 1 + 1 / φ := by positivity
  unfold pilIES
  have hden : 0 < nf * (μ1 * d2 + D * (1 + 1 / φ) / (φ * x ^ 2)) := by positivity
  rw [div_lt_iff₀ hden]
  -- the IES is at most `φ(x²μ₁d₁/(n_f D) + x/n_f) < φK = η`
  have hlow : nf * (D * (1 + 1 / φ) / (φ * x ^ 2)) ≤
      nf * (μ1 * d2 + D * (1 + 1 / φ) / (φ * x ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hnf.le
    linarith [mul_nonneg hμ hd2]
  have hφK : φ * K = η := by rw [hφ]; field_simp
  have key : μ1 * d1 + D * (1 + 1 / φ) / x <
      η * (nf * (D * (1 + 1 / φ) / (φ * x ^ 2))) := by
    rw [← hφK, hK]
    have e : φ * (x ^ 2 * μ1 * d1 / (nf * D) + x / nf + 1) *
        (nf * (D * (1 + 1 / φ) / (φ * x ^ 2))) =
        (1 + 1 / φ) * (μ1 * d1) + D * (1 + 1 / φ) / x + D * (1 + 1 / φ) * nf / x ^ 2 := by
      field_simp
    rw [e]
    have h1 : μ1 * d1 ≤ (1 + 1 / φ) * (μ1 * d1) := by
      have : 0 ≤ 1 / φ * (μ1 * d1) := by positivity
      linarith
    have h2 : 0 < D * (1 + 1 / φ) * nf / x ^ 2 := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hlow hη.le]

/-- **Footnote 16's condition for `v₀ = v^RW`, `γ = 1/2`** at RW's numbers: with
`ε_nε_w = 3/8`, `n_f = 0.385`, `n_p = n_f/2`, `μ₁ = (3/8)/v^RW(n_p)` gives `μ₁v^RW(n_f) < 1`,
leaving room for the Prescott component. -/
theorem pil_fn16_instance :
    3 / 8 / vRW (1 / 2) (1 / 2 * 0.385) * vRW (1 / 2) 0.385 < 1 := by
  have hv : ∀ m : ℝ, m < 1 → vRW (1 / 2) m = m / (1 - m) := fun m hm => (pil_rw_half hm).1
  rw [hv _ (by norm_num), hv _ (by norm_num)]
  norm_num

end LS.AggregateLaborSupply

set_option linter.style.longLine false
#print axioms LS.AggregateLaborSupply.basic_log_le_tangent
#print axioms LS.AggregateLaborSupply.basic_log_lt_tangent
#print axioms LS.AggregateLaborSupply.logAffine
#print axioms LS.AggregateLaborSupply.basic_logAffine_tangent
#print axioms LS.AggregateLaborSupply.basic_logAffine_max
#print axioms LS.AggregateLaborSupply.basic_logAffine_strict
#print axioms LS.AggregateLaborSupply.basic_logAffine_left_corner
#print axioms LS.AggregateLaborSupply.basic_logAffine_right_corner
#print axioms LS.AggregateLaborSupply.basic_logAffine_hasDerivAt
#print axioms LS.AggregateLaborSupply.basic_logAffine_foc
#print axioms LS.AggregateLaborSupply.basic_deriv_nonpos_of_right_max
#print axioms LS.AggregateLaborSupply.basic_deriv_nonneg_of_left_max
#print axioms LS.AggregateLaborSupply.plG
#print axioms LS.AggregateLaborSupply.plD
#print axioms LS.AggregateLaborSupply.plTm
#print axioms LS.AggregateLaborSupply.pl_mul_D
#print axioms LS.AggregateLaborSupply.pl_D_pos
#print axioms LS.AggregateLaborSupply.pl_deriv
#print axioms LS.AggregateLaborSupply.pl_D_deriv
#print axioms LS.AggregateLaborSupply.pl_Tm_pow
#print axioms LS.AggregateLaborSupply.pl_Tm_pos
#print axioms LS.AggregateLaborSupply.pl_D_deriv_eq
#print axioms LS.AggregateLaborSupply.pl_D_mono
#print axioms LS.AggregateLaborSupply.pl_D_strictAnti
#print axioms LS.AggregateLaborSupply.pl_G_continuousOn
#print axioms LS.AggregateLaborSupply.pl_G_mono_of
#print axioms LS.AggregateLaborSupply.pl_G_anti_of
#print axioms LS.AggregateLaborSupply.pl_G_strictAnti_of
#print axioms LS.AggregateLaborSupply.pl_foc_iff
#print axioms LS.AggregateLaborSupply.pl_global_max
#print axioms LS.AggregateLaborSupply.pl_branch
#print axioms LS.AggregateLaborSupply.pl_iff
#print axioms LS.AggregateLaborSupply.pl_value
#print axioms LS.AggregateLaborSupply.ctD
#print axioms LS.AggregateLaborSupply.ct_exp_intervalIntegrable
#print axioms LS.AggregateLaborSupply.ct_D_pos
#print axioms LS.AggregateLaborSupply.ct_D_zero
#print axioms LS.AggregateLaborSupply.ct_supergrad
#print axioms LS.AggregateLaborSupply.eq_31_2_9
#print axioms LS.AggregateLaborSupply.ct_terminal_iff
#print axioms LS.AggregateLaborSupply.ct_agent_bound
#print axioms LS.AggregateLaborSupply.ct_constant_consumption
#print axioms LS.AggregateLaborSupply.ct_kkt_algebra
#print axioms LS.AggregateLaborSupply.ct_N_bounds
#print axioms LS.AggregateLaborSupply.ct_objective_split
#print axioms LS.AggregateLaborSupply.eq_31_2_6
#print axioms LS.AggregateLaborSupply.ct_attain
#print axioms LS.AggregateLaborSupply.ct_exists_career
#print axioms LS.AggregateLaborSupply.ct_case_1
#print axioms LS.AggregateLaborSupply.ct_case_3
#print axioms LS.AggregateLaborSupply.eq_31_2_7
#print axioms LS.AggregateLaborSupply.eq_31_2_8
#print axioms LS.AggregateLaborSupply.eq_31_2_10
#print axioms LS.AggregateLaborSupply.eq_31_2_11
#print axioms LS.AggregateLaborSupply.eq_31_2_14
#print axioms LS.AggregateLaborSupply.eq_31_2_12
#print axioms LS.AggregateLaborSupply.ct_fn3_designs
#print axioms LS.AggregateLaborSupply.ct_equivalence
#print axioms LS.AggregateLaborSupply.eq_31_3_4
#print axioms LS.AggregateLaborSupply.eq_31_3_5
#print axioms LS.AggregateLaborSupply.tax_no_rebate
#print axioms LS.AggregateLaborSupply.tax_elasticity_one
#print axioms LS.AggregateLaborSupply.tax_lottery_equiv
#print axioms LS.AggregateLaborSupply.ssRho
#print axioms LS.AggregateLaborSupply.ssArg
#print axioms LS.AggregateLaborSupply.ssObj
#print axioms LS.AggregateLaborSupply.ssEq
#print axioms LS.AggregateLaborSupply.Tplus
#print axioms LS.AggregateLaborSupply.ssDisc
#print axioms LS.AggregateLaborSupply.Tminus
#print axioms LS.AggregateLaborSupply.Thigh
#print axioms LS.AggregateLaborSupply.ssTilde
#print axioms LS.AggregateLaborSupply.eq_31_3_7
#print axioms LS.AggregateLaborSupply.ss_disc_eq
#print axioms LS.AggregateLaborSupply.ss_disc_nonneg
#print axioms LS.AggregateLaborSupply.ss_factor
#print axioms LS.AggregateLaborSupply.ss_one_lt_Thigh
#print axioms LS.AggregateLaborSupply.ss_Tminus_lt_one
#print axioms LS.AggregateLaborSupply.ss_Tminus_pos
#print axioms LS.AggregateLaborSupply.ss_Tplus_mem
#print axioms LS.AggregateLaborSupply.ss_Tplus_gt_Tminus
#print axioms LS.AggregateLaborSupply.ss_q_nonpos_iff
#print axioms LS.AggregateLaborSupply.eq_31_3_13
#print axioms LS.AggregateLaborSupply.eq_31_3_14
#print axioms LS.AggregateLaborSupply.ss_fn5
#print axioms LS.AggregateLaborSupply.ss_Tminus_strictAnti
#print axioms LS.AggregateLaborSupply.ss_Tminus_one
#print axioms LS.AggregateLaborSupply.ss_Tminus_tendsto
#print axioms LS.AggregateLaborSupply.ss_rho_pos
#print axioms LS.AggregateLaborSupply.ss_arg_pos
#print axioms LS.AggregateLaborSupply.ss_max_of_supergrad
#print axioms LS.AggregateLaborSupply.ss_eq_Tminus
#print axioms LS.AggregateLaborSupply.ss_eq_Tplus
#print axioms LS.AggregateLaborSupply.ss_eq_R
#print axioms LS.AggregateLaborSupply.eq_31_3_10
#print axioms LS.AggregateLaborSupply.eq_31_3_12
#print axioms LS.AggregateLaborSupply.ss_eq_R_bounds
#print axioms LS.AggregateLaborSupply.ss_proposition
#print axioms LS.AggregateLaborSupply.ss_proposition_cases
#print axioms LS.AggregateLaborSupply.ss_fig_kinks
#print axioms LS.AggregateLaborSupply.ss_sensitivity
#print axioms LS.AggregateLaborSupply.ss_sensitivity_slope
#print axioms LS.AggregateLaborSupply.eq_31_4_2
#print axioms LS.AggregateLaborSupply.exp_log_income
#print axioms LS.AggregateLaborSupply.eq_31_4_5
#print axioms LS.AggregateLaborSupply.eq_31_4_8
#print axioms LS.AggregateLaborSupply.exp_whole_life
#print axioms LS.AggregateLaborSupply.exp_lotteries_work_less
#print axioms LS.AggregateLaborSupply.exp_phi_zero
#print axioms LS.AggregateLaborSupply.eq_31_4_10
#print axioms LS.AggregateLaborSupply.exp_foc_Tstar
#print axioms LS.AggregateLaborSupply.eq_31_4_9_foc
#print axioms LS.AggregateLaborSupply.exp_value_gap
#print axioms LS.AggregateLaborSupply.eq_31_4_9
#print axioms LS.AggregateLaborSupply.eq_31_4_9_counterexample
#print axioms LS.AggregateLaborSupply.eq_31_4_9_instance
#print axioms LS.AggregateLaborSupply.expG
#print axioms LS.AggregateLaborSupply.expF
#print axioms LS.AggregateLaborSupply.exp_cont_F
#print axioms LS.AggregateLaborSupply.exp_shift
#print axioms LS.AggregateLaborSupply.exp_shift_G
#print axioms LS.AggregateLaborSupply.exp_ratio_mono
#print axioms LS.AggregateLaborSupply.exp_backload
#print axioms LS.AggregateLaborSupply.exp_backload_flat
#print axioms LS.AggregateLaborSupply.imEff
#print axioms LS.AggregateLaborSupply.im_cost
#print axioms LS.AggregateLaborSupply.eq_31_5_3
#print axioms LS.AggregateLaborSupply.im_attain
#print axioms LS.AggregateLaborSupply.eq_31_5_5
#print axioms LS.AggregateLaborSupply.eq_31_5_6
#print axioms LS.AggregateLaborSupply.eq_31_5_9
#print axioms LS.AggregateLaborSupply.im_instance
#print axioms LS.AggregateLaborSupply.eq_31_5_14
#print axioms LS.AggregateLaborSupply.eq_31_5_15
#print axioms LS.AggregateLaborSupply.im_prescott
#print axioms LS.AggregateLaborSupply.hcInc
#print axioms LS.AggregateLaborSupply.hcA
#print axioms LS.AggregateLaborSupply.hcMs
#print axioms LS.AggregateLaborSupply.hcAp
#print axioms LS.AggregateLaborSupply.hc_one_sub_te_pos
#print axioms LS.AggregateLaborSupply.hc_A_pos
#print axioms LS.AggregateLaborSupply.hc_Ms_pow
#print axioms LS.AggregateLaborSupply.hc_Ms_pos
#print axioms LS.AggregateLaborSupply.hc_inc_max
#print axioms LS.AggregateLaborSupply.hc_Ms_foc
#print axioms LS.AggregateLaborSupply.eq_31_6_4a
#print axioms LS.AggregateLaborSupply.hc_Ystar
#print axioms LS.AggregateLaborSupply.eq_31_6_4b
#print axioms LS.AggregateLaborSupply.hc_log_Ystar
#print axioms LS.AggregateLaborSupply.eq_31_6_5
#print axioms LS.AggregateLaborSupply.hc_eps1_invariant
#print axioms LS.AggregateLaborSupply.hc_h_eps0
#print axioms LS.AggregateLaborSupply.hc_elasticity
#print axioms LS.AggregateLaborSupply.hc_h_eps0_factor
#print axioms LS.AggregateLaborSupply.eq_31_6_8
#print axioms LS.AggregateLaborSupply.hc_lottery_less
#print axioms LS.AggregateLaborSupply.hc_lottery_invest_more
#print axioms LS.AggregateLaborSupply.eq_31_6_11
#print axioms LS.AggregateLaborSupply.hcTs
#print axioms LS.AggregateLaborSupply.hcX
#print axioms LS.AggregateLaborSupply.hc_denom_pos
#print axioms LS.AggregateLaborSupply.hc_denom_pos'
#print axioms LS.AggregateLaborSupply.hc_Ts_pos
#print axioms LS.AggregateLaborSupply.eq_31_6_12
#print axioms LS.AggregateLaborSupply.hc_X_pos
#print axioms LS.AggregateLaborSupply.hc_foc_Tstar
#print axioms LS.AggregateLaborSupply.hc_reduce
#print axioms LS.AggregateLaborSupply.eq_31_6_13
#print axioms LS.AggregateLaborSupply.eq_31_6_14
#print axioms LS.AggregateLaborSupply.eq_31_6_13_counterexample
#print axioms LS.AggregateLaborSupply.eq_31_6_13_instance
#print axioms LS.AggregateLaborSupply.hc_shorter
#print axioms LS.AggregateLaborSupply.hcPsi
#print axioms LS.AggregateLaborSupply.hcXL
#print axioms LS.AggregateLaborSupply.hc_lottery_pos
#print axioms LS.AggregateLaborSupply.eq_31_6_15
#print axioms LS.AggregateLaborSupply.hc_psi_lt
#print axioms LS.AggregateLaborSupply.eq_31_6_16
#print axioms LS.AggregateLaborSupply.esA
#print axioms LS.AggregateLaborSupply.esTbar
#print axioms LS.AggregateLaborSupply.eq_31_7_2
#print axioms LS.AggregateLaborSupply.eq_31_7_3
#print axioms LS.AggregateLaborSupply.es_A_pos_iff
#print axioms LS.AggregateLaborSupply.eq_31_7_4
#print axioms LS.AggregateLaborSupply.esObj
#print axioms LS.AggregateLaborSupply.es_obj_eq
#print axioms LS.AggregateLaborSupply.eq_31_7_5_interior
#print axioms LS.AggregateLaborSupply.eq_31_7_5_left
#print axioms LS.AggregateLaborSupply.eq_31_7_5_right
#print axioms LS.AggregateLaborSupply.esRhat
#print axioms LS.AggregateLaborSupply.eq_31_7_6
#print axioms LS.AggregateLaborSupply.es_sign
#print axioms LS.AggregateLaborSupply.es_sign_assets
#print axioms LS.AggregateLaborSupply.bewF
#print axioms LS.AggregateLaborSupply.bewG
#print axioms LS.AggregateLaborSupply.bew_F_mpl
#print axioms LS.AggregateLaborSupply.bew_F_mpk
#print axioms LS.AggregateLaborSupply.eq_31_8_5a
#print axioms LS.AggregateLaborSupply.eq_31_8_5b
#print axioms LS.AggregateLaborSupply.bew_counterexample
#print axioms LS.AggregateLaborSupply.bew_euler
#print axioms LS.AggregateLaborSupply.bew_goods_market
#print axioms LS.AggregateLaborSupply.eq_31_8_9
#print axioms LS.AggregateLaborSupply.bewKappa
#print axioms LS.AggregateLaborSupply.bew_kappa
#print axioms LS.AggregateLaborSupply.bew_r_lt_rho
#print axioms LS.AggregateLaborSupply.bew_reservation
#print axioms LS.AggregateLaborSupply.eq_31_8_10
#print axioms LS.AggregateLaborSupply.eq_31_8_12
#print axioms LS.AggregateLaborSupply.bew_zstar_eq
#print axioms LS.AggregateLaborSupply.bew_zstar_unique
#print axioms LS.AggregateLaborSupply.bew_zstar_exists
#print axioms LS.AggregateLaborSupply.eq_31_9_9
#print axioms LS.AggregateLaborSupply.bew_printed_zero
#print axioms LS.AggregateLaborSupply.bew_invariant_cdf
#print axioms LS.AggregateLaborSupply.ksAlim
#print axioms LS.AggregateLaborSupply.ksAlo
#print axioms LS.AggregateLaborSupply.ksAhi
#print axioms LS.AggregateLaborSupply.ksAsLo
#print axioms LS.AggregateLaborSupply.ksAsHi
#print axioms LS.AggregateLaborSupply.ksRaw
#print axioms LS.AggregateLaborSupply.ksPsi
#print axioms LS.AggregateLaborSupply.ksC
#print axioms LS.AggregateLaborSupply.ksPhi
#print axioms LS.AggregateLaborSupply.ksV
#print axioms LS.AggregateLaborSupply.ks_psi_mem
#print axioms LS.AggregateLaborSupply.ks_raw_eq
#print axioms LS.AggregateLaborSupply.ks_raw_ge_one_iff
#print axioms LS.AggregateLaborSupply.ks_raw_le_zero_iff
#print axioms LS.AggregateLaborSupply.ks_poor
#print axioms LS.AggregateLaborSupply.ks_rich
#print axioms LS.AggregateLaborSupply.ks_mid
#print axioms LS.AggregateLaborSupply.ks_C_pos
#print axioms LS.AggregateLaborSupply.ks_kkt
#print axioms LS.AggregateLaborSupply.ks_phi_le
#print axioms LS.AggregateLaborSupply.ks_V_phi
#print axioms LS.AggregateLaborSupply.ks_bellman
#print axioms LS.AggregateLaborSupply.ks_bellman_le
#print axioms LS.AggregateLaborSupply.ks_bellman_eq
#print axioms LS.AggregateLaborSupply.ks_alo_neg
#print axioms LS.AggregateLaborSupply.ks_fn14
#print axioms LS.AggregateLaborSupply.ks_order_lim
#print axioms LS.AggregateLaborSupply.ks_order
#print axioms LS.AggregateLaborSupply.ks_fixed
#print axioms LS.AggregateLaborSupply.eq_31_9_2
#print axioms LS.AggregateLaborSupply.eq_31_9_3
#print axioms LS.AggregateLaborSupply.eq_31_9_5
#print axioms LS.AggregateLaborSupply.eq_31_9_7
#print axioms LS.AggregateLaborSupply.ks_fn12
#print axioms LS.AggregateLaborSupply.ks_fn13
#print axioms LS.AggregateLaborSupply.eq_31_9_1
#print axioms LS.AggregateLaborSupply.ks_supergrad
#print axioms LS.AggregateLaborSupply.ks_V_concave
#print axioms LS.AggregateLaborSupply.ks_C_continuous
#print axioms LS.AggregateLaborSupply.ks_V_hasDerivAt
#print axioms LS.AggregateLaborSupply.ks_V_strictMono
#print axioms LS.AggregateLaborSupply.ks_smooth_pasting
#print axioms LS.AggregateLaborSupply.ks_C_eq_mid
#print axioms LS.AggregateLaborSupply.ks_C_comb
#print axioms LS.AggregateLaborSupply.ks_mid_psi
#print axioms LS.AggregateLaborSupply.ks_star_bounds
#print axioms LS.AggregateLaborSupply.ks_stay_work
#print axioms LS.AggregateLaborSupply.ks_mid_work
#print axioms LS.AggregateLaborSupply.ks_mid_leisure
#print axioms LS.AggregateLaborSupply.ks_stay_leisure
#print axioms LS.AggregateLaborSupply.ks_work_eq
#print axioms LS.AggregateLaborSupply.ks_leisure_eq
#print axioms LS.AggregateLaborSupply.ks_strict_work
#print axioms LS.AggregateLaborSupply.ks_strict_leisure
#print axioms LS.AggregateLaborSupply.eq_31_9_4
#print axioms LS.AggregateLaborSupply.ks_beta_needed
#print axioms LS.AggregateLaborSupply.ksPolN
#print axioms LS.AggregateLaborSupply.ksPolA
#print axioms LS.AggregateLaborSupply.ksPath
#print axioms LS.AggregateLaborSupply.ks_policy_step
#print axioms LS.AggregateLaborSupply.ks_path_bounds
#print axioms LS.AggregateLaborSupply.ks_path_lim
#print axioms LS.AggregateLaborSupply.ksPathN
#print axioms LS.AggregateLaborSupply.ksPathC
#print axioms LS.AggregateLaborSupply.ks_path_partial
#print axioms LS.AggregateLaborSupply.ks_seq_attain
#print axioms LS.AggregateLaborSupply.ks_seq_bound
#print axioms LS.AggregateLaborSupply.ks_seq_upper
#print axioms LS.AggregateLaborSupply.ks_sequence_value
#print axioms LS.AggregateLaborSupply.ks_path_consumption
#print axioms LS.AggregateLaborSupply.vRW
#print axioms LS.AggregateLaborSupply.vP
#print axioms LS.AggregateLaborSupply.eq_31_11_1
#print axioms LS.AggregateLaborSupply.eq_31_11_2
#print axioms LS.AggregateLaborSupply.pil_option_value
#print axioms LS.AggregateLaborSupply.eq_31_11_3
#print axioms LS.AggregateLaborSupply.eq_31_11_3_P
#print axioms LS.AggregateLaborSupply.pil_rw_bound
#print axioms LS.AggregateLaborSupply.pil_rw_half
#print axioms LS.AggregateLaborSupply.vLS
#print axioms LS.AggregateLaborSupply.pil_normalise
#print axioms LS.AggregateLaborSupply.pil_vP_shift_deriv
#print axioms LS.AggregateLaborSupply.pilIES
#print axioms LS.AggregateLaborSupply.pil_blend_derivs
#print axioms LS.AggregateLaborSupply.pil_fragility
#print axioms LS.AggregateLaborSupply.pil_fn16_instance
