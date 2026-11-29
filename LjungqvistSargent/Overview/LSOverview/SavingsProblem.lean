/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The savings problem, the Hall martingale and precautionary saving

Ljungqvist and Sargent (LS), §1.3–§1.3.2, pp. 4–7. A consumer with utility `u` faces
`A_{t+1} = R_{t+1}(A_t + y_t − c_t)`; the Euler inequality (1.3.3) is
`β E_t[R_{t+1} u'(c_{t+1})/u'(c_t)] ≤ 1`. Conditional expectations are Mathlib's `μ[· | ℱ t]`
on a probability space with a filtration `ℱ`.

* `eq_1_3_3_le_iff`, `eq_1_3_3_eq_iff`: when `u'(c_t) > 0` is `ℱ_t`-measurable, the ratio form
  (1.3.3) is equivalent to the multiplied form `β E_t[R_{t+1} u'(c_{t+1})] ≤ u'(c_t)` (and with
  `=`), by pulling the known factor `1/u'(c_t)` out of the conditional expectation.
* `overview_quadratic_deriv`, `eq_1_3_4`, `eq_1_3_4_martingale`: with `u(c) = −(c − γ)²`
  and `R = β⁻¹` the Euler equation gives `E_t c_{t+1} = c_t`, so consumption is a martingale.
* `overview_supermartingale`, `overview_fn3_supermartingale`: with `βR = 1` and `u' > 0` the
  Euler inequality makes marginal utility (equivalently `V'(A_t + y_t)`, footnote 3) a
  nonnegative supermartingale; `overview_marginal_utility_converges`: it converges almost surely
  (the supermartingale convergence theorem).
* `overview_fn3_counterexample`: the further step of footnote 3, "that in turn implies that `A`
  almost surely diverges to `+∞`", does not follow from the supermartingale property: with
  constant income a constant plan satisfies the budget and the Euler equation with `βR = 1`,
  marginal utility is a (constant) nonnegative supermartingale, and assets stay constant. The
  divergence needs genuinely random income (Chamberlain–Wilson, LS Ch 17).

**Departures.** The ratio form of (1.3.3) is undefined where `u'(c_t) = 0`, which happens in the
quadratic case of §1.3.1 at the bliss point `c = γ`; there the multiplied form is the
first-order condition, and (1.3.4) is derived from it.
-/

open MeasureTheory Filter Topology

namespace LS.Overview

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

omit [IsProbabilityMeasure μ] in
/-- LS, (1.3.3), p. 4: the ratio form of the Euler inequality is equivalent to the multiplied
form. Here `X = β R_{t+1} u'(c_{t+1})` and `m = u'(c_t)`, which is positive and
`ℱ_t`-measurable: `E_t[X/m] ≤ 1` a.s. iff `E_t[X] ≤ m` a.s. -/
theorem eq_1_3_3_le_iff (t : ℕ) (X m : Ω → ℝ) (hm : StronglyMeasurable[ℱ t] m)
    (hpos : ∀ ω, 0 < m ω) (hX : Integrable X μ) (hXm : Integrable (fun ω => X ω / m ω) μ) :
    μ[fun ω => X ω / m ω | ℱ t] ≤ᵐ[μ] (fun _ => (1 : ℝ)) ↔ μ[X | ℱ t] ≤ᵐ[μ] m := by
  have hinv : StronglyMeasurable[ℱ t] (fun ω => (m ω)⁻¹) :=
    (hm.measurable.inv).stronglyMeasurable
  have heq : (fun ω => X ω / m ω) = (fun ω => (m ω)⁻¹) * X := by
    funext ω
    simp [div_eq_inv_mul]
  have hpull : μ[fun ω => X ω / m ω | ℱ t] =ᵐ[μ] (fun ω => (m ω)⁻¹) * μ[X | ℱ t] := by
    rw [heq]
    exact condExp_mul_of_stronglyMeasurable_left hinv (heq ▸ hXm) hX
  constructor
  · intro h
    filter_upwards [h, hpull] with ω h1 h2
    rw [h2] at h1
    have := hpos ω
    simp only [Pi.mul_apply] at h1
    rw [inv_mul_le_iff₀ this, mul_one] at h1
    exact h1
  · intro h
    filter_upwards [h, hpull] with ω h1 h2
    rw [h2]
    have := hpos ω
    simp only [Pi.mul_apply]
    rw [inv_mul_le_iff₀ this, mul_one]
    exact h1

omit [IsProbabilityMeasure μ] in
/-- LS, (1.3.3), p. 4, the equality case (`A_{t+1} > A`): `E_t[X/m] = 1` a.s. iff
`E_t[X] = m` a.s., for `m = u'(c_t) > 0` known at `t`. -/
theorem eq_1_3_3_eq_iff (t : ℕ) (X m : Ω → ℝ) (hm : StronglyMeasurable[ℱ t] m)
    (hpos : ∀ ω, 0 < m ω) (hX : Integrable X μ) (hXm : Integrable (fun ω => X ω / m ω) μ) :
    μ[fun ω => X ω / m ω | ℱ t] =ᵐ[μ] (fun _ => (1 : ℝ)) ↔ μ[X | ℱ t] =ᵐ[μ] m := by
  have hinv : StronglyMeasurable[ℱ t] (fun ω => (m ω)⁻¹) :=
    (hm.measurable.inv).stronglyMeasurable
  have heq : (fun ω => X ω / m ω) = (fun ω => (m ω)⁻¹) * X := by
    funext ω
    simp [div_eq_inv_mul]
  have hpull : μ[fun ω => X ω / m ω | ℱ t] =ᵐ[μ] (fun ω => (m ω)⁻¹) * μ[X | ℱ t] := by
    rw [heq]
    exact condExp_mul_of_stronglyMeasurable_left hinv (heq ▸ hXm) hX
  constructor
  · intro h
    filter_upwards [h, hpull] with ω h1 h2
    rw [h2] at h1
    have := (hpos ω).ne'
    simp only [Pi.mul_apply] at h1
    field_simp at h1
    exact h1
  · intro h
    filter_upwards [h, hpull] with ω h1 h2
    rw [h2]
    have := (hpos ω).ne'
    simp only [Pi.mul_apply]
    rw [h1]
    field_simp

/-- LS, §1.3.1, p. 5: the quadratic utility `u(c) = −(c − γ)²` has marginal utility
`u'(c) = −2(c − γ)`. -/
theorem overview_quadratic_deriv (γ c : ℝ) :
    HasDerivAt (fun x : ℝ => -(x - γ) ^ 2) (-2 * (c - γ)) c := by
  have h1 : HasDerivAt (fun x : ℝ => x - γ) 1 c := (hasDerivAt_id c).sub_const γ
  have h2 : HasDerivAt (fun x : ℝ => (x - γ) ^ 2) (2 * (c - γ)) c := by
    simpa using HasDerivAt.fun_pow h1 2
  have h3 : HasDerivAt (fun x : ℝ => -(x - γ) ^ 2) (-(2 * (c - γ))) c := HasDerivAt.neg h2
  convert h3 using 1
  ring

/-- LS, (1.3.4), p. 5: with `u(c) = −(c − γ)²`, `R = β⁻¹` and the Euler equation
`β R E_t[u'(c_{t+1})] = u'(c_t)` (the multiplied form of (1.3.3) at equality, there being no
lower bound on assets), consumption satisfies `E_t c_{t+1} = c_t`. -/
theorem eq_1_3_4 (β R γ : ℝ) (hβR : β * R = 1) (c : ℕ → Ω → ℝ) (t : ℕ)
    (hint : Integrable (c (t + 1)) μ)
    (heul : μ[fun ω => β * R * (-2 * (c (t + 1) ω - γ)) | ℱ t] =ᵐ[μ]
      fun ω => -2 * (c t ω - γ)) :
    μ[c (t + 1) | ℱ t] =ᵐ[μ] c t := by
  have hfun : (fun ω => β * R * (-2 * (c (t + 1) ω - γ))) =
      (-2 : ℝ) • c (t + 1) + fun _ => 2 * γ := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hβR]
    ring
  have hlin : μ[fun ω => β * R * (-2 * (c (t + 1) ω - γ)) | ℱ t] =ᵐ[μ]
      (-2 : ℝ) • μ[c (t + 1) | ℱ t] + fun _ => 2 * γ := by
    rw [hfun]
    refine (condExp_add (hint.smul (-2 : ℝ)) (integrable_const _) _).trans ?_
    rw [condExp_const (ℱ.le t)]
    exact (condExp_smul (-2 : ℝ) (c (t + 1)) _).add EventuallyEq.rfl
  filter_upwards [heul, hlin] with ω h1 h2
  rw [h2] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  linarith

/-- LS, (1.3.4), p. 5: "the Euler inequality (1.3.3) then implies that consumption is a
martingale". With quadratic utility, `βR = 1`, consumption adapted and integrable, and the
Euler equation at every date, `{c_t}` is a martingale. -/
theorem eq_1_3_4_martingale (β R γ : ℝ) (hβR : β * R = 1) (c : ℕ → Ω → ℝ)
    (hadp : StronglyAdapted ℱ c) (hint : ∀ t, Integrable (c t) μ)
    (heul : ∀ t, μ[fun ω => β * R * (-2 * (c (t + 1) ω - γ)) | ℱ t] =ᵐ[μ]
      fun ω => -2 * (c t ω - γ)) :
    Martingale c ℱ μ :=
  martingale_nat hadp hint fun t => (eq_1_3_4 β R γ hβR c t (hint (t + 1)) (heul t)).symm

/-- LS, §1.3.2, p. 6: with `βR = 1`, the Euler inequality `β R E_t[u'(c_{t+1})] ≤ u'(c_t)`
makes marginal utility `m_t = u'(c_t)` a supermartingale (nonnegative when `u' > 0`). -/
theorem overview_supermartingale (β R : ℝ) (hβR : β * R = 1) (m : ℕ → Ω → ℝ)
    (hadp : StronglyAdapted ℱ m) (hint : ∀ t, Integrable (m t) μ)
    (heul : ∀ t, μ[fun ω => β * R * m (t + 1) ω | ℱ t] ≤ᵐ[μ] m t) :
    Supermartingale m ℱ μ := by
  refine supermartingale_nat hadp hint fun t => ?_
  have hfun : (fun ω => β * R * m (t + 1) ω) = m (t + 1) := by
    funext ω
    rw [hβR, one_mul]
  have := heul t
  rwa [hfun] at this

/-- LS, footnote 3, p. 6: if `V'(A_t + y_t) = u'(c_t)` (Benveniste–Scheinkman), then with
`βR = 1` the Euler inequality states `E_t V'(A_{t+1} + y_{t+1}) ≤ V'(A_t + y_t)`, i.e. the
derivative of the value function along the path is a supermartingale. -/
theorem overview_fn3_supermartingale (β R : ℝ) (hβR : β * R = 1) (V' u' : ℝ → ℝ)
    (A y c : ℕ → Ω → ℝ) (hBS : ∀ t ω, V' (A t ω + y t ω) = u' (c t ω))
    (hadp : StronglyAdapted ℱ fun t ω => u' (c t ω))
    (hint : ∀ t, Integrable (fun ω => u' (c t ω)) μ)
    (heul : ∀ t, μ[fun ω => β * R * u' (c (t + 1) ω) | ℱ t] ≤ᵐ[μ] fun ω => u' (c t ω)) :
    Supermartingale (fun t ω => V' (A t ω + y t ω)) ℱ μ := by
  have hfun : (fun t ω => V' (A t ω + y t ω)) = fun t ω => u' (c t ω) := by
    funext t ω
    exact hBS t ω
  rw [hfun]
  exact overview_supermartingale β R hβR _ hadp hint heul

/-- LS, §1.3.2, p. 6 and footnote 3: a nonnegative supermartingale converges almost surely, so
marginal utility `u'(c_t)` converges almost surely to a finite limit. -/
theorem overview_marginal_utility_converges (m : ℕ → Ω → ℝ) (hm : Supermartingale m ℱ μ)
    (hnn : ∀ t ω, 0 ≤ m t ω) :
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun t => m t ω) atTop (𝓝 L) := by
  have hsub : Submartingale (-m) ℱ μ := hm.neg
  have hbdd : ∀ n, eLpNorm ((-m) n) 1 μ ≤ ENNReal.ofReal (∫ ω, m 0 ω ∂μ) := by
    intro n
    have hneg : eLpNorm ((-m) n) 1 μ = eLpNorm (m n) 1 μ := by
      rw [Pi.neg_apply, eLpNorm_neg]
    rw [hneg, eLpNorm_one_eq_lintegral_enorm (hm.integrable n).aestronglyMeasurable]
    have hcongr : ∫⁻ ω, ‖m n ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (m n ω) ∂μ := by
      refine lintegral_congr fun ω => ?_
      exact Real.enorm_eq_ofReal (hnn n ω)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hm.integrable n)
      (Eventually.of_forall (hnn n))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hm.setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    simpa using h
  filter_upwards [hsub.exists_ae_tendsto_of_bdd hbdd] with ω ⟨L, hL⟩
  refine ⟨-L, ?_⟩
  have := hL.neg
  simpa using this

/-- LS, footnote 3, p. 6, corrected: the supermartingale property does not by itself imply
that assets diverge. With `βR = 1`, constant income `y` and any initial assets `A₀`, the
constant plan `c = y + (1 − β)A₀`, `A_t = A₀` satisfies the budget constraint (1.3.2) and the
Euler equation, its marginal utility is a constant nonnegative supermartingale when `u' > 0`, and
`A_t` does not tend to `+∞`. -/
theorem overview_fn3_counterexample (β : ℝ) (hβ : 0 < β) (u' : ℝ → ℝ) (y A₀ : ℝ) :
    let R := β⁻¹
    let c := y + (1 - β) * A₀
    let A : ℕ → ℝ := fun _ => A₀
    (∀ t, A (t + 1) = R * (A t + y - c)) ∧ (β * R * u' c = u' c) ∧
      Supermartingale (fun (_ : ℕ) (_ : Ω) => u' c) ℱ μ ∧ ¬ Tendsto A atTop atTop := by
  intro R c A
  refine ⟨fun t => ?_, ?_, (martingale_const ℱ μ (u' c)).supermartingale, ?_⟩
  · simp only [A, R, c]
    field_simp
    ring
  · simp only [R]
    field_simp
  · intro h
    have := h.eventually (eventually_gt_atTop A₀)
    obtain ⟨n, hn⟩ := this.exists
    exact lt_irrefl _ hn

end LS.Overview
