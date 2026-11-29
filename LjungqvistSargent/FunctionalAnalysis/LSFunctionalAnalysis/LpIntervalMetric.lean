/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFunctionalAnalysis.MetricSpaces
import MathematicalPreliminaries.L1Incomplete
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# `C[a, b]` with the `Lᵖ` distance

LS, Appendix A.1, Example A.5 (p. 1374) and the list of incomplete spaces on p. 1376.

`distLp p hab x y = (∫ₐᵇ |x(t) − y(t)|ᵖ dt)^{1/p}` on `C[a, b]` (the book's `C[0, T]` is
`a = 0`, `b = T`). Functions in `C[a, b]` are continuous maps on the subtype `Icc a b`;
integrals use their continuous extension `ext` to `ℝ` from SLP
(`RecursiveMethods/MathematicalPreliminaries`). For continuous integrands the Lebesgue
integral used here is the book's Riemann integral.

* `example_A_5`: for `1 ≤ p` and `a < b`, `distLp p` is a metric (SLP's `IsMetric`). The
  triangle inequality is Minkowski's inequality (Mathlib's `eLpNorm'_add_le`); strict
  positivity uses continuity.
* `not_isComplete_distLp`: for `1 ≤ p` and `a < b`, `(C[a, b], d_p)` is not complete. The
  ramps `sₙ` rising from `0` to `1` at the midpoint are `d_p`-Cauchy (`isCauchy_distLp_ramp`),
  and a `d_p` limit would be an `L¹` limit (`lsfa_converges_l1_of_distLp`, by
  `u ≤ ε + ε^{1−p} uᵖ`), which SLP shows is `0` left of the midpoint and `1` right of it.

Departures: the book does not restrict `p` in Example A.5; `p ≥ 1` (as in its list on p. 1376)
is needed for the triangle inequality, and `T > 0` for strict positivity (on `C[0, 0]` every
`d_p` distance is zero). The book's own argument for incompleteness (the sequence `tⁿ`) fails,
see `LSFunctionalAnalysis.PowerSequence`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

namespace LS.FunctionalAnalysis

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- LS, Example A.5, p. 1374: `d_p(x, y) = (∫ₐᵇ |x(t) − y(t)|ᵖ dt)^{1/p}` on `C[a, b]`. -/
noncomputable def distLp (p : ℝ) {a b : ℝ} (hab : a ≤ b) (x y : C(Icc a b, ℝ)) : ℝ :=
  (∫ t in a..b, |ext hab x t - ext hab y t| ^ p) ^ (1 / p)

/-- For a continuous `h`, `(∫ₐᵇ |h|ᵖ)^{1/p}` is the (finite) `Lᵖ` seminorm `eLpNorm'` of `h`
on `(a, b]`. -/
theorem lsfa_integral_rpow_eq_eLpNorm' {p : ℝ} (hp : 0 < p) {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ t in a..b, |h t| ^ p) ^ (1 / p) = (eLpNorm' h p (volume.restrict (Ioc a b))).toReal ∧
      eLpNorm' h p (volume.restrict (Ioc a b)) ≠ ⊤ := by
  have hc : Continuous fun t => |h t| ^ p := hh.abs.rpow_const fun _ => Or.inr hp.le
  have hint : IntegrableOn (fun t => |h t| ^ p) (Ioc a b) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hlin : ∫⁻ t, ‖h t‖ₑ ^ p ∂(volume.restrict (Ioc a b)) =
      ENNReal.ofReal (∫ t in Ioc a b, |h t| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun t => Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun t => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [intervalIntegral.integral_of_le hab, eLpNorm', hlin]
  refine ⟨?_, ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
    (integral_nonneg fun t => Real.rpow_nonneg (abs_nonneg _) p)]

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- **Example A.5** (LS, p. 1374): for `1 ≤ p` and `a < b`, `d_p` is a metric on `C[a, b]`. -/
theorem example_A_5 {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a < b) :
    IsMetric (distLp p hab.le) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hcont : ∀ x y : C(Icc a b, ℝ), Continuous fun t => ext hab.le x t - ext hab.le y t :=
    fun x y => (continuous_ext hab.le x).sub (continuous_ext hab.le y)
  have hInn : ∀ x y : C(Icc a b, ℝ),
      0 ≤ ∫ t in a..b, |ext hab.le x t - ext hab.le y t| ^ p := fun x y =>
    intervalIntegral.integral_nonneg hab.le fun t _ => Real.rpow_nonneg (abs_nonneg _) p
  refine ⟨fun x y => Real.rpow_nonneg (hInn x y) _, fun x y => ⟨fun h => ?_, ?_⟩,
    fun x y => ?_, fun x y z => ?_⟩
  · -- strict positivity
    have hI : ∫ t in a..b, |ext hab.le x t - ext hab.le y t| ^ p = 0 :=
      (Real.rpow_eq_zero (hInn x y) (by positivity)).1 h
    by_contra hne
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 hne
    have hpos := integral_pos_of_pos ((hcont x y).abs.rpow_const fun _ => Or.inr hp0.le) hab
      (fun s _ => Real.rpow_nonneg (abs_nonneg _) p) t.2 (by
        rw [ext_of_mem hab.le x t.2, ext_of_mem hab.le y t.2]
        exact Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 ht)) p)
    linarith
  · rintro rfl
    simp only [distLp, sub_self, abs_zero, Real.zero_rpow hp0.ne', intervalIntegral.integral_zero]
    exact Real.zero_rpow (by positivity)
  · unfold distLp
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [abs_sub_comm]
  · -- the triangle inequality is Minkowski's
    set μ := volume.restrict (Ioc a b)
    obtain ⟨exz, hxz⟩ := lsfa_integral_rpow_eq_eLpNorm' hp0 hab.le (hcont x z)
    obtain ⟨exy, hxy⟩ := lsfa_integral_rpow_eq_eLpNorm' hp0 hab.le (hcont x y)
    obtain ⟨eyz, hyz⟩ := lsfa_integral_rpow_eq_eLpNorm' hp0 hab.le (hcont y z)
    simp only [distLp]
    rw [exz, exy, eyz, ← ENNReal.toReal_add hxy hyz]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hxy, hyz⟩) ?_
    have hsum : (fun t => ext hab.le x t - ext hab.le z t) =
        (fun t => ext hab.le x t - ext hab.le y t) + fun t => ext hab.le y t - ext hab.le z t := by
      funext t
      simp only [Pi.add_apply]
      ring
    rw [hsum]
    exact eLpNorm'_add_le (hcont x y).aestronglyMeasurable (hcont y z).aestronglyMeasurable hp

/-- For `p ≥ 1`, `ε > 0` and `u ≥ 0`: `u ≤ ε + ε^{1−p} uᵖ`. -/
theorem lsfa_le_eps_add_rpow {p ε u : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) (hu : 0 ≤ u) :
    u ≤ ε + ε ^ (1 - p) * u ^ p := by
  rcases le_or_gt u ε with h | h
  · have := mul_nonneg (Real.rpow_nonneg hε.le (1 - p)) (Real.rpow_nonneg hu p)
    linarith
  · have hu0 : 0 < u := hε.trans h
    have h1 : u ^ p = u * u ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hu0, Real.rpow_one]
    have h2 : ε ^ (p - 1) ≤ u ^ (p - 1) := Real.rpow_le_rpow hε.le h.le (by linarith)
    have h3 : ε ^ (1 - p) * ε ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hε, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
    have h4 : u ≤ ε ^ (1 - p) * u ^ p := by
      calc u = u * (ε ^ (1 - p) * ε ^ (p - 1)) := by rw [h3, mul_one]
        _ ≤ u * (ε ^ (1 - p) * u ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hε.le _)) hu
        _ = ε ^ (1 - p) * u ^ p := by rw [h1]; ring
    linarith

/-- `∫ₐᵇ |h| ≤ ε(b − a) + ε^{1−p} ∫ₐᵇ |h|ᵖ` for continuous `h`, `p ≥ 1`, `ε > 0`. -/
theorem lsfa_integral_abs_le {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ t in a..b, |h t| ≤ ε * (b - a) + ε ^ (1 - p) * ∫ t in a..b, |h t| ^ p := by
  have hc : Continuous fun t => |h t| ^ p :=
    hh.abs.rpow_const fun _ => Or.inr (lt_of_lt_of_le one_pos hp).le
  have hc2 : Continuous fun t => ε + ε ^ (1 - p) * |h t| ^ p :=
    continuous_const.add (continuous_const.mul hc)
  have hle := intervalIntegral.integral_mono_on (μ := volume) hab
    (hh.abs.intervalIntegrable a b) (hc2.intervalIntegrable a b)
    fun t _ => lsfa_le_eps_add_rpow hp hε (abs_nonneg (h t))
  rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
    ((hc.intervalIntegrable a b).const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at hle
  linarith

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- The ramps `sₙ` of SLP form a `d_p`-Cauchy sequence, `p ≥ 1`: `|sₙ − s_k| ≤ 1`, so
`d_p(sₙ, s_k)ᵖ ≤ ∫ |sₙ − s_k|`, and the ramps are `L¹`-Cauchy. -/
theorem isCauchy_distLp_ramp {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a ≤ b) :
    IsCauchy (distLp p hab) (stepRamp a b) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  intro ε hε
  obtain ⟨N, hN⟩ := isCauchy_stepRamp hab (ε ^ p) (Real.rpow_pos_of_pos hε p)
  refine ⟨N, fun n hn k hk => ?_⟩
  have hl1 : l1 hab (stepRamp a b n - stepRamp a b k) < ε ^ p := hN n hn k hk
  have hcont : Continuous fun t => ext hab (stepRamp a b n) t - ext hab (stepRamp a b k) t :=
    (continuous_ext hab _).sub (continuous_ext hab _)
  have hle : ∫ t in a..b, |ext hab (stepRamp a b n) t - ext hab (stepRamp a b k) t| ^ p ≤
      l1 hab (stepRamp a b n - stepRamp a b k) := by
    unfold l1
    refine intervalIntegral.integral_mono_on hab
      ((hcont.abs.rpow_const fun _ => Or.inr hp0.le).intervalIntegrable a b)
      ((continuous_ext hab _).abs.intervalIntegrable a b) fun t ht => ?_
    rw [ext_sub, ext_of_mem hab _ ht, ext_of_mem hab _ ht]
    have h1 := stepRamp_nonneg n ⟨t, ht⟩
    have h2 := stepRamp_le_one n ⟨t, ht⟩
    have h3 := stepRamp_nonneg k ⟨t, ht⟩
    have h4 := stepRamp_le_one k ⟨t, ht⟩
    exact Real.rpow_le_self_of_le_one (abs_nonneg _) (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
      hp
  have hI0 : 0 ≤ ∫ t in a..b, |ext hab (stepRamp a b n) t - ext hab (stepRamp a b k) t| ^ p :=
    intervalIntegral.integral_nonneg hab fun t _ => Real.rpow_nonneg (abs_nonneg _) p
  calc distLp p hab (stepRamp a b n) (stepRamp a b k)
      ≤ (l1 hab (stepRamp a b n - stepRamp a b k)) ^ (1 / p) :=
        Real.rpow_le_rpow hI0 hle (by positivity)
    _ < (ε ^ p) ^ (1 / p) :=
        Real.rpow_lt_rpow (l1_nonneg hab _) hl1 (by positivity)
    _ = ε := by rw [one_div, Real.rpow_rpow_inv hε.le hp0.ne']

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- A `d_p` limit (`p ≥ 1`) of continuous functions on `[a, b]`, `a < b`, is an `L¹` limit. -/
theorem lsfa_converges_l1_of_distLp {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a < b)
    {x : ℕ → C(Icc a b, ℝ)} {g : C(Icc a b, ℝ)} (hg : Converges (distLp p hab.le) x g) :
    Converges (fun u v : C(Icc a b, ℝ) => l1 hab.le (u - v)) x g := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  intro ε hε
  have hba : 0 < b - a := sub_pos.2 hab
  set η := ε / (2 * (b - a)) with hη_def
  have hη : 0 < η := by positivity
  have hηp : 0 < η ^ (1 - p) := Real.rpow_pos_of_pos hη _
  set c := ε / 2 / η ^ (1 - p) with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨N, hN⟩ := hg (c ^ (1 / p)) (Real.rpow_pos_of_pos hc _)
  refine ⟨N, fun n hn => ?_⟩
  have hcont : Continuous fun t => ext hab.le (x n) t - ext hab.le g t :=
    (continuous_ext hab.le _).sub (continuous_ext hab.le _)
  have hI0 : 0 ≤ ∫ t in a..b, |ext hab.le (x n) t - ext hab.le g t| ^ p :=
    intervalIntegral.integral_nonneg hab.le fun t _ => Real.rpow_nonneg (abs_nonneg _) p
  have hIc : ∫ t in a..b, |ext hab.le (x n) t - ext hab.le g t| ^ p < c :=
    (Real.rpow_lt_rpow_iff hI0 hc.le (by positivity)).1 (hN n hn)
  have hmain := lsfa_integral_abs_le hp hη hab.le hcont
  have h1 : η * (b - a) = ε / 2 := by rw [hη_def]; field_simp
  have h2 : η ^ (1 - p) * ∫ t in a..b, |ext hab.le (x n) t - ext hab.le g t| ^ p < ε / 2 := by
    calc _ < η ^ (1 - p) * c := mul_lt_mul_of_pos_left hIc hηp
      _ = ε / 2 := by rw [hc_def]; field_simp
  change l1 hab.le (x n - g) < ε
  unfold l1
  simp only [ext_sub]
  linarith

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- LS, p. 1376: for `1 ≤ p < ∞`, `(C[a, b], d_p)` is **not complete** (`a < b`; the book's
`C[0, T]`). -/
theorem not_isComplete_distLp {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a < b) :
    ¬ IsCompleteFor (distLp p hab.le) := by
  intro hc
  obtain ⟨g, hg⟩ := hc _ (isCauchy_distLp_ramp hp hab.le)
  have hg1 := lsfa_converges_l1_of_distLp hp hab hg
  set m := (a + b) / 2 with hm
  have hcont := (continuous_ext hab.le g).tendsto m
  have h0 : ext hab.le g m = 0 := by
    have hl : Tendsto (ext hab.le g) (𝓝[<] m) (𝓝 (ext hab.le g m)) :=
      hcont.mono_left nhdsWithin_le_nhds
    have hl0 : Tendsto (ext hab.le g) (𝓝[<] m) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show a < m by linarith)] with t ht
      exact (limit_eq_zero_left hab hg1 ht.1.le ht.2).symm
    exact tendsto_nhds_unique hl hl0
  have h1 : ext hab.le g m = 1 := by
    have hl : Tendsto (ext hab.le g) (𝓝[>] m) (𝓝 (ext hab.le g m)) :=
      hcont.mono_left nhdsWithin_le_nhds
    have hl1 : Tendsto (ext hab.le g) (𝓝[>] m) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show m < b by linarith)] with t ht
      exact (limit_eq_one_right hab hg1 ht.1 ht.2.le).symm
    exact tendsto_nhds_unique hl hl1
  rw [h0] at h1
  exact zero_ne_one h1

end LS.FunctionalAnalysis
