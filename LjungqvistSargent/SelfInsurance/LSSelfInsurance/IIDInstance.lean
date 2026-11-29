/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSelfInsurance.IIDEuler
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A closed-form solution of the savings problem (degenerate income)

Ljungqvist and Sargent (LS), §17.2, p. 760, assume that the Bellman equation (17.2.3) has a
solution `V` that is increasing, strictly concave and differentiable with `V'(a) = u'(c(a))`
(`Miao.IncompleteMarkets.SIModel.Solution`). This module shows that the assumption is
consistent, with a closed-form instance at `β(1 + r) = 1`:

* `iidSqrtModel`: utility `u(c) = 2√c` (`u'(c) = 1/√c`, Inada at `0`), constant income `y₀ > 0`,
  no borrowing, `R = β⁻¹`.
* `iidSqrtSolution`: `V(a) = 2√((1 − β)a + βy₀)/(1 − β)`, saving `β(a − y₀)`; all properties of
  `SIModel.Solution` are proved (the maximisation by two tangent-line bounds).
* `iid_instance_annuity`, `iid_instance_no_divergence`: consumption is the annuity value
  `(1 − β)a + βy₀` and assets stay constant. Without income risk assets do not diverge: the
  non-degeneracy hypotheses of `iid_divergence` cannot be dropped (cf. LS footnote 3 of
  Chapter 1, `LS.Overview.overview_fn3_counterexample`).
-/

open MeasureTheory Filter Topology

namespace LS.SelfInsurance

open Miao.IncompleteMarkets

/-- The tangent-line bound for `2√·`: `2√w ≤ 2√q + (w − q)/√q` for `w ≥ 0`, `q > 0`. -/
theorem iid_sqrt_tangent {w q : ℝ} (hw : 0 ≤ w) (hq : 0 < q) :
    2 * Real.sqrt w ≤ 2 * Real.sqrt q + (w - q) / Real.sqrt q := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ w = a ^ 2 := ⟨Real.sqrt w, Real.sqrt_nonneg _,
    (Real.sq_sqrt hw).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ q = b ^ 2 := ⟨Real.sqrt q, Real.sqrt_pos.2 hq,
    (Real.sq_sqrt hq.le).symm⟩
  rw [Real.sqrt_sq ha, Real.sqrt_sq hb.le]
  rw [← sub_nonneg]
  have : 2 * b + (a ^ 2 - b ^ 2) / b - 2 * a = (a - b) ^ 2 / b := by field_simp; ring
  rw [this]
  positivity

/-- The model of the closed-form instance: `u(c) = 2√c`, income `y₀` for sure, `b = 0`,
`R = β⁻¹`. -/
noncomputable def iidSqrtModel (β y0 : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hy : 0 < y0) : SIModel where
  β := β
  R := β⁻¹
  b := 0
  ymin := y0
  ymax := y0
  μ := ⟨Measure.dirac y0, inferInstance⟩
  u := fun c => 2 * Real.sqrt c
  du := fun c => (Real.sqrt c)⁻¹
  β_pos := hβ
  β_lt_one := hβ1
  R_pos := inv_pos.2 hβ
  b_nonneg := le_rfl
  ymin_le_ymax := le_rfl
  supp := by
    rw [ProbabilityMeasure.coe_mk, ae_dirac_eq]
    exact ⟨le_rfl, le_rfl⟩
  xmin_pos := by simpa using hy
  u_cont := (continuous_const.mul Real.continuous_sqrt).continuousOn
  hasDerivAt_u := fun c hc => by
    have := (Real.hasDerivAt_sqrt hc.ne').const_mul 2
    convert this using 1
    have : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    field_simp
  du_pos := fun c hc => inv_pos.2 (Real.sqrt_pos.2 hc)
  du_anti := fun a ha b _ hab =>
    inv_strictAnti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_lt_sqrt (le_of_lt ha) hab)
  du_cont := Real.continuous_sqrt.continuousOn.inv₀ fun c hc => (Real.sqrt_pos.2 hc).ne'
  inada_zero := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.sqrt_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact Real.sqrt_pos.2 hc
  inada_top := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop

variable {β y0 : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hy : 0 < y0)

theorem iid_sqrt_xmin : (iidSqrtModel β y0 hβ hβ1 hy).xmin = y0 := by
  simp [SIModel.xmin, iidSqrtModel]

theorem iid_sqrt_next (s y : ℝ) : (iidSqrtModel β y0 hβ hβ1 hy).next s y = β⁻¹ * s + y := by
  simp [SIModel.next, iidSqrtModel]

theorem iid_sqrt_integral (f : ℝ → ℝ) : ∫ y, f y ∂(iidSqrtModel β y0 hβ hβ1 hy).law = f y0 := by
  simp [SIModel.law, iidSqrtModel]

/-- The closed-form solution: `V(a) = 2√((1 − β)a + βy₀)/(1 − β)`, `V'(a) = 1/√((1 − β)a + βy₀)`,
saving `β(a − y₀)`. -/
noncomputable def iidSqrtSolution : (iidSqrtModel β y0 hβ hβ1 hy).Solution where
  V := fun x => 2 * Real.sqrt ((1 - β) * x + β * y0) / (1 - β)
  dV := fun x => (Real.sqrt ((1 - β) * x + β * y0))⁻¹
  sav := fun x => β * (x - y0)
  hasDerivAt_V := fun x hx => by
    rw [iid_sqrt_xmin] at hx
    have hz : 0 < (1 - β) * x + β * y0 := by nlinarith
    have h1 : HasDerivAt (fun x => (1 - β) * x + β * y0) (1 - β) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 - β)).add_const (β * y0)
    have h2 := (h1.sqrt hz.ne').const_mul 2 |>.div_const (1 - β)
    convert h2 using 1
    have : Real.sqrt ((1 - β) * x + β * y0) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
    have : 1 - β ≠ 0 := by linarith
    field_simp
  dV_cont := by
    rw [iid_sqrt_xmin]
    refine (Real.continuous_sqrt.comp (by fun_prop : Continuous fun x => (1 - β) * x + β * y0)
      ).continuousOn.inv₀ fun x hx => (Real.sqrt_pos.2 ?_).ne'
    have : y0 ≤ x := hx
    nlinarith
  V_mono := by
    rw [iid_sqrt_xmin]
    intro a ha b hb hab
    have ha' : y0 ≤ a := ha
    have h1 : 0 < 1 - β := by linarith
    refine div_lt_div_of_pos_right ?_ h1
    have := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith : (1 - β) * a + β * y0 <
      (1 - β) * b + β * y0)
    linarith
  V_concave := by
    rw [iid_sqrt_xmin]
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici y0) ?_ ?_
    · refine ((continuous_const.mul (Real.continuous_sqrt.comp
        (by fun_prop : Continuous fun x => (1 - β) * x + β * y0))).div_const _).continuousOn
    · rw [interior_Ici]
      intro a ha b hb hab
      have ha' : y0 < a := ha
      have hza : 0 < (1 - β) * a + β * y0 := by nlinarith
      have hzb : 0 < (1 - β) * b + β * y0 := by nlinarith [show y0 < b from hb]
      have hd : ∀ x, 0 < (1 - β) * x + β * y0 →
          deriv (fun x => 2 * Real.sqrt ((1 - β) * x + β * y0) / (1 - β)) x =
            (Real.sqrt ((1 - β) * x + β * y0))⁻¹ := fun x hz => by
        have h1 : HasDerivAt (fun x => (1 - β) * x + β * y0) (1 - β) x := by
          simpa using ((hasDerivAt_id x).const_mul (1 - β)).add_const (β * y0)
        have h2 := (h1.sqrt hz.ne').const_mul 2 |>.div_const (1 - β)
        rw [h2.deriv]
        have : Real.sqrt ((1 - β) * x + β * y0) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
        have : 1 - β ≠ 0 := by linarith
        field_simp
      rw [hd a hza, hd b hzb]
      exact inv_strictAnti₀ (Real.sqrt_pos.2 hza) (Real.sqrt_lt_sqrt hza.le (by nlinarith))
  sav_mem := fun x hx => by
    rw [iid_sqrt_xmin] at hx
    exact ⟨mul_nonneg hβ.le (by linarith), by nlinarith⟩
  bellman := fun x hx => by
    rw [iid_sqrt_xmin] at hx
    rw [iid_sqrt_integral, iid_sqrt_next]
    simp only [iidSqrtModel]
    have h1 : 1 - β ≠ 0 := by linarith
    have hb : β ≠ 0 := hβ.ne'
    have e1 : x - β * (x - y0) = (1 - β) * x + β * y0 := by ring
    have e2 : (1 - β) * (β⁻¹ * (β * (x - y0)) + y0) + β * y0 = (1 - β) * x + β * y0 := by
      field_simp; ring
    rw [e1, e2]
    field_simp
    ring
  bellman_le := fun x hx s hs => by
    rw [iid_sqrt_xmin] at hx
    rw [iid_sqrt_integral, iid_sqrt_next]
    simp only [iidSqrtModel]
    have h1 : 0 < 1 - β := by linarith
    have hb : β ≠ 0 := hβ.ne'
    set q := (1 - β) * x + β * y0
    have hq : 0 < q := by simp only [q]; nlinarith
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
    have t1 := iid_sqrt_tangent (w := x - s) (by linarith [hs.2]) hq
    have hw2 : 0 ≤ (1 - β) * (β⁻¹ * s + y0) + β * y0 := by
      have : 0 ≤ β⁻¹ * s := mul_nonneg (inv_pos.2 hβ).le hs.1
      nlinarith
    have t2 := iid_sqrt_tangent hw2 hq
    have key : (x - s - q) / Real.sqrt q + β / (1 - β) *
        (((1 - β) * (β⁻¹ * s + y0) + β * y0 - q) / Real.sqrt q) = 0 := by
      simp only [q]
      field_simp
      ring
    have e : 2 * Real.sqrt ((1 - β) * (β⁻¹ * s + y0) + β * y0) / (1 - β) =
        1 / (1 - β) * (2 * Real.sqrt ((1 - β) * (β⁻¹ * s + y0) + β * y0)) := by ring
    have hβ' : 0 ≤ β / (1 - β) := div_nonneg hβ.le h1.le
    have t2' := mul_le_mul_of_nonneg_left t2 hβ'
    have goal_eq : 2 * Real.sqrt q / (1 - β) = 2 * Real.sqrt q + β / (1 - β) *
        (2 * Real.sqrt q) := by field_simp; ring
    rw [goal_eq]
    have e3 : β * (2 * Real.sqrt ((1 - β) * (β⁻¹ * s + y0) + β * y0) / (1 - β)) =
        β / (1 - β) * (2 * Real.sqrt ((1 - β) * (β⁻¹ * s + y0) + β * y0)) := by ring
    rw [e3]
    nlinarith [key, t1, t2']
  envelope := fun x _ => by
    simp only [iidSqrtModel]
    congr 2
    ring

/-- With degenerate income and `β(1 + r) = 1`, consumption is the annuity value
`(1 − β)a + βy₀` and `β(1 + r) = 1` holds for the instance. -/
theorem iid_instance_annuity (x : ℝ) :
    (iidSqrtModel β y0 hβ hβ1 hy).β * (iidSqrtModel β y0 hβ hβ1 hy).R = 1 ∧
      (iidSqrtSolution hβ hβ1 hy).cons x = (1 - β) * x + β * y0 := by
  refine ⟨by simp [iidSqrtModel, hβ.ne'], ?_⟩
  simp only [SIModel.Solution.cons, iidSqrtSolution]
  ring

/-- Without income risk assets do not diverge: next period's assets equal this period's,
`(1 + r)(a − c(a)) + y₀ = a`. The non-degeneracy hypotheses of `iid_divergence` are needed. -/
theorem iid_instance_no_divergence (x : ℝ) :
    (iidSqrtModel β y0 hβ hβ1 hy).next ((iidSqrtSolution hβ hβ1 hy).sav x) y0 = x := by
  rw [iid_sqrt_next]
  simp only [iidSqrtSolution]
  field_simp
  ring

end LS.SelfInsurance
