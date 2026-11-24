import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import RationalExpectations.Basics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import CompleteMarkets.BPAssetPricing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The permanent income consumption rule

Ljungqvist and Sargent (LS), §1.3.1, (1.3.5), p. 5. Conditional expectations are an abstract
`Miao.RationalExpectations.CondExpSystem ℝ V` (Miao, Ch 2): continuous linear maps `E_t` on a
normed space of random variables with `‖E_t‖ ≤ 1` and the law of iterated expectations. Mathlib's
conditional expectations on `L¹` are an instance (`condExpSystemL1_real` in that library).

With `R = 1 + r`, `r > 0`, `β = R⁻¹`:

* `overview_condExp_future`: the martingale property (1.3.4) gives `E_t c_{t+j} = c_t`.
* `overview_budget_telescope`: the budget constraints (1.3.2) give
  `∑_{j<N} β^j c_{t+j} = ∑_{j<N} β^j y_{t+j} + A_t − β^N A_{t+N}`.
* `overview_boundary_tendsto`: the boundary condition `∑_t β^t ‖A_t‖² < ∞` (footnote 2's
  `E_0 ∑ β^t A_t² < ∞`, which implies it for the `L¹` and `L²` norms) gives
  `β^N E_t A_{t+N} → 0`.
* `overview_human_wealth_tendsto`, `eq_1_3_5`: the expected present value of income converges and
  `c_t = (r/(1+r)) (∑_j β^j E_t y_{t+j} + A_t)`; `eq_1_3_5_book`: the book's form
  `c_t = (r/(1+r)) (E_t ∑_j β^j y_{t+j} + A_t)` when the income series converges.
* `overview_certainty_equivalence` and `overview_ricardian`: features (3) and (2) of p. 5 —
  consumption depends on income only through conditional forecasts, and only through their
  present value.
* `overview_idSystem`, `overview_eq_1_3_5_instance`: the identity system (perfect foresight) and
  a plan satisfying every hypothesis.

**Departures.** The book writes `E_t ∑_j`; the derivation yields convergence of `∑_j β^j E_t
y_{t+j}` (a consequence, not an assumption), which equals `E_t ∑_j β^j y_{t+j}` whenever that
series converges. Stationarity of `{y_t}` is not needed.
-/

open Filter Topology

namespace LS.Overview

open Miao.RationalExpectations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- LS, (1.3.4), p. 5: if `E_t c_{t+1} = c_t` for all `t`, then `E_t c_{t+j} = c_t` for all
`j` (law of iterated expectations). -/
theorem overview_condExp_future (E : CondExpSystem ℝ V) (c : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (t j : ℕ) : E.E t (c (t + j)) = c t := by
  induction j with
  | zero =>
    calc E.E t (c (t + 0)) = E.E t (E.E t (c (t + 1))) := by rw [hmart t]; rfl
      _ = E.E t (c (t + 1)) := E.idem t _
      _ = c t := hmart t
  | succ j ih =>
    calc E.E t (c (t + (j + 1))) = E.E t (E.E (t + j) (c (t + j + 1))) := by
          rw [E.tower_le_apply (Nat.le_add_right t j)]; rfl
      _ = c t := by rw [hmart (t + j), ih]

/-- LS, (1.3.2), p. 4, iterated (the step to (1.3.5), p. 5): with `A_{t+1} = R(A_t + y_t − c_t)`
and `β = R⁻¹`, `∑_{j<N} β^j c_{t+j} = ∑_{j<N} β^j y_{t+j} + A_t − β^N A_{t+N}`. -/
theorem overview_budget_telescope (R : ℝ) (hR : R ≠ 0) (c y A : ℕ → V)
    (hbud : ∀ t, A (t + 1) = R • (A t + y t - c t)) (t N : ℕ) :
    ∑ j ∈ Finset.range N, (R⁻¹) ^ j • c (t + j) =
      ∑ j ∈ Finset.range N, (R⁻¹) ^ j • y (t + j) + A t - (R⁻¹) ^ N • A (t + N) := by
  have hc : ∀ s, c s = A s + y s - R⁻¹ • A (s + 1) := by
    intro s
    rw [hbud s, smul_smul, inv_mul_cancel₀ hR, one_smul]
    abel
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hc (t + N), pow_succ, mul_smul,
      smul_sub, smul_add, ← add_assoc t N 1]
    abel

omit [NormedSpace ℝ V] in
/-- LS, footnote 2, p. 5: the boundary condition `∑_t β^t ‖A_t‖² < ∞` with `0 < β ≤ 1` gives
`β^N ‖A_{t+N}‖ → 0`. -/
theorem overview_boundary_tendsto (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (A : ℕ → V)
    (hbd : Summable fun t => β ^ t * ‖A t‖ ^ 2) (t : ℕ) :
    Tendsto (fun N => β ^ N * ‖A (t + N)‖) atTop (𝓝 0) := by
  have ha : Tendsto (fun N => β ^ (t + N) * ‖A (t + N)‖ ^ 2) atTop (𝓝 0) := by
    have h0 := hbd.tendsto_atTop_zero
    have hshift : Tendsto (fun N : ℕ => t + N) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_left n t) tendsto_id
    exact h0.comp hshift
  have hbt : 0 < β ^ t := pow_pos hβ0 t
  have hsq : Tendsto (fun N => (β ^ N * ‖A (t + N)‖) ^ 2) atTop (𝓝 0) := by
    have hup : Tendsto (fun N => β ^ (t + N) * ‖A (t + N)‖ ^ 2 / β ^ t) atTop (𝓝 0) := by
      simpa using ha.div_const (β ^ t)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun N => sq_nonneg _) (fun N => ?_)
    rw [le_div_iff₀ hbt, pow_add]
    have hN : β ^ N ≤ 1 := pow_le_one₀ hβ0.le hβ1
    have hn : 0 ≤ ‖A (t + N)‖ ^ 2 := sq_nonneg _
    have hbN : 0 ≤ β ^ N := (pow_pos hβ0 N).le
    have : (β ^ N * ‖A (t + N)‖) ^ 2 * β ^ t =
        β ^ N * (β ^ t * β ^ N * ‖A (t + N)‖ ^ 2) := by ring
    rw [this]
    have hX : 0 ≤ β ^ t * β ^ N * ‖A (t + N)‖ ^ 2 := by positivity
    calc β ^ N * (β ^ t * β ^ N * ‖A (t + N)‖ ^ 2)
        ≤ 1 * (β ^ t * β ^ N * ‖A (t + N)‖ ^ 2) := by gcongr
      _ = β ^ t * β ^ N * ‖A (t + N)‖ ^ 2 := one_mul _
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_sq (mul_nonneg (pow_pos hβ0 N).le (norm_nonneg _))]

/-- LS, (1.3.5), p. 5, the human-wealth part: under (1.3.4), (1.3.2), `A_t` known at `t` and
the boundary condition, the expected present value of income `∑_{j<N} β^j E_t y_{t+j}`
converges, to `(1 − β)⁻¹ c_t − A_t`. -/
theorem overview_human_wealth_tendsto (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r)
    (c y A : ℕ → V) (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hA : ∀ t, E.E t (A t) = A t)
    (hbud : ∀ t, A (t + 1) = (1 + r) • (A t + y t - c t))
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2) (t : ℕ) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • E.E t (y (t + j))) atTop
      (𝓝 ((1 - (1 + r)⁻¹)⁻¹ • c t - A t)) := by
  set β := (1 + r)⁻¹ with hβdef
  have hR : (1 + r) ≠ 0 := by positivity
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have key : ∀ N, ∑ j ∈ Finset.range N, β ^ j • E.E t (y (t + j)) =
      (∑ j ∈ Finset.range N, β ^ j) • c t - A t + β ^ N • E.E t (A (t + N)) := by
    intro N
    have h := congrArg (E.E t) (overview_budget_telescope (1 + r) hR c y A hbud t N)
    simp only [map_sum, map_sub, map_add, map_smul] at h
    rw [hA t] at h
    simp only [overview_condExp_future E c hmart t] at h
    rw [Finset.sum_smul]
    rw [h]
    abel
  simp_rw [key]
  have hgeom : Tendsto (fun N => ∑ j ∈ Finset.range N, β ^ j) atTop (𝓝 (1 - β)⁻¹) :=
    (hasSum_geometric_of_lt_one hβ0.le hβ1).tendsto_sum_nat
  have hrest : Tendsto (fun N => β ^ N • E.E t (A (t + N))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
      (overview_boundary_tendsto β hβ0 hβ1.le A hbd t)
    rw [norm_smul, Real.norm_of_nonneg (pow_pos hβ0 N).le]
    exact mul_le_mul_of_nonneg_left (E.norm_apply_le t _) (pow_pos hβ0 N).le
  have := ((hgeom.smul_const (c t)).sub_const (A t)).add hrest
  simpa using this

/-- LS, (1.3.5), p. 5: under the martingale property (1.3.4), the budget constraints (1.3.2),
`A_t` known at `t` and the boundary condition `∑_t β^t ‖A_t‖² < ∞`, the expected present value
of income `h_t = ∑_j (1+r)^{-j} E_t y_{t+j}` exists and `c_t = (r/(1+r)) (h_t + A_t)`. -/
theorem eq_1_3_5 (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r) (c y A : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hA : ∀ t, E.E t (A t) = A t)
    (hbud : ∀ t, A (t + 1) = (1 + r) • (A t + y t - c t))
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2) (t : ℕ) (h : V)
    (hh : Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • E.E t (y (t + j))) atTop
      (𝓝 h)) :
    c t = (r / (1 + r)) • (h + A t) := by
  have hlim := overview_human_wealth_tendsto E r hr c y A hmart hA hbud hbd t
  have he := tendsto_nhds_unique hh hlim
  have hR : (1 + r) ≠ 0 := by positivity
  have h1 : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp; ring
  have hne : r / (1 + r) ≠ 0 := by positivity
  rw [he, h1, sub_add_cancel, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- LS, (1.3.5), p. 5, in the book's form: if moreover `∑_{j<N} β^j y_{t+j} → Y_t` (human wealth
as a random variable), then `c_t = (r/(1+r)) (E_t Y_t + A_t)`. -/
theorem eq_1_3_5_book (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r) (c y A : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hA : ∀ t, E.E t (A t) = A t)
    (hbud : ∀ t, A (t + 1) = (1 + r) • (A t + y t - c t))
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2) (t : ℕ) (Y : V)
    (hY : Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • y (t + j)) atTop (𝓝 Y)) :
    c t = (r / (1 + r)) • (E.E t Y + A t) := by
  refine eq_1_3_5 E r hr c y A hmart hA hbud hbd t (E.E t Y) ?_
  have := ((E.E t).continuous.tendsto Y).comp hY
  refine this.congr fun N => ?_
  simp [map_sum, map_smul]

/-- LS, p. 5, feature (3), certainty equivalence: two plans satisfying the hypotheses of (1.3.5)
whose incomes have the same conditional forecasts `E_t y_{t+j}` and whose assets agree at `t`
have the same consumption at `t`; higher-order features of the income distribution (such as
conditional variances) do not matter. -/
theorem overview_certainty_equivalence (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r)
    (c y A c' y' A' : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hA : ∀ t, E.E t (A t) = A t)
    (hbud : ∀ t, A (t + 1) = (1 + r) • (A t + y t - c t))
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2)
    (hmart' : ∀ t, E.E t (c' (t + 1)) = c' t) (hA' : ∀ t, E.E t (A' t) = A' t)
    (hbud' : ∀ t, A' (t + 1) = (1 + r) • (A' t + y' t - c' t))
    (hbd' : Summable fun t => (1 + r)⁻¹ ^ t * ‖A' t‖ ^ 2) (t : ℕ)
    (hfor : ∀ j, E.E t (y (t + j)) = E.E t (y' (t + j))) (hAt : A t = A' t) : c t = c' t := by
  have h1 := overview_human_wealth_tendsto E r hr c y A hmart hA hbud hbd t
  have h2 := overview_human_wealth_tendsto E r hr c' y' A' hmart' hA' hbud' hbd' t
  have h1' := h1
  simp_rw [hfor] at h1'
  rw [eq_1_3_5 E r hr c y A hmart hA hbud hbd t _ h1,
    eq_1_3_5 E r hr c' y' A' hmart' hA' hbud' hbd' t _ h2, tendsto_nhds_unique h1' h2, hAt]

/-- LS, p. 5, feature (2), Ricardian equivalence: two income processes (e.g. before and after a
redistribution of lump-sum taxes over time) with the same expected present value at `t`, and the
same assets at `t`, give the same consumption at `t`. -/
theorem overview_ricardian (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r)
    (c y A c' y' A' : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hA : ∀ t, E.E t (A t) = A t)
    (hbud : ∀ t, A (t + 1) = (1 + r) • (A t + y t - c t))
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2)
    (hmart' : ∀ t, E.E t (c' (t + 1)) = c' t) (hA' : ∀ t, E.E t (A' t) = A' t)
    (hbud' : ∀ t, A' (t + 1) = (1 + r) • (A' t + y' t - c' t))
    (hbd' : Summable fun t => (1 + r)⁻¹ ^ t * ‖A' t‖ ^ 2) (t : ℕ) (h : V)
    (hh : Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • E.E t (y (t + j))) atTop
      (𝓝 h))
    (hh' : Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • E.E t (y' (t + j))) atTop
      (𝓝 h)) (hAt : A t = A' t) : c t = c' t := by
  rw [eq_1_3_5 E r hr c y A hmart hA hbud hbd t h hh,
    eq_1_3_5 E r hr c' y' A' hmart' hA' hbud' hbd' t h hh', hAt]

/-- The identity conditional-expectation system on `ℝ` (perfect foresight), an instance of
`CondExpSystem`. -/
noncomputable def overview_idSystem : CondExpSystem ℝ ℝ where
  E := fun _ => ContinuousLinearMap.id ℝ ℝ
  norm_le := fun _ => ContinuousLinearMap.norm_id_le
  tower_le := fun _ _ _ => ContinuousLinearMap.id_comp _
  tower_ge := fun _ _ _ => ContinuousLinearMap.id_comp _

/-- LS, (1.3.5), p. 5, a concrete instance of the hypotheses: under perfect foresight, income
`y_t = 1`, assets `A_t = 0` and consumption `c_t = 1` satisfy (1.3.4), (1.3.2) and the boundary
condition, and (1.3.5) holds with human wealth `(1 + r)/r`. -/
theorem overview_eq_1_3_5_instance (r : ℝ) (hr : 0 < r) :
    let c : ℕ → ℝ := fun _ => 1
    let y : ℕ → ℝ := fun _ => 1
    let A : ℕ → ℝ := fun _ => 0
    (∀ t, overview_idSystem.E t (c (t + 1)) = c t) ∧ (∀ t, overview_idSystem.E t (A t) = A t) ∧
      (∀ t, A (t + 1) = (1 + r) • (A t + y t - c t)) ∧
      (Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2) ∧
      ∀ t, c t = (r / (1 + r)) • ((1 + r) / r + A t) := by
  intro c y A
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => by simp [A, y, c], ?_, fun _ => ?_⟩
  · simp [A]
  · have : (1 + r) ≠ 0 := by positivity
    simp only [c, A, smul_eq_mul, add_zero]
    field_simp

end LS.Overview

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Complete markets, insurance and the distribution of wealth

Ljungqvist and Sargent (LS), §1.3.3, pp. 7–8, with footnotes 5–6. The Markov state takes values
in a finite set `S` with transition probabilities `π(s'|s)`; `Q(s'|s)` is the price of one unit
of consumption next period in state `s'`. Conditional expectations at a node are Miao's
`bp_E` (Miao, Ch 13) under the conditional distribution `π(·|s)`.

* `eq_1_3_6`: the household's first-order condition for an Arrow security,
  `Q(s'|s) = β u'(c_{t+1}(s'))/u'(c_t(s)) π(s'|s)`, derived from optimality along the one-security
  perturbation (Miao's `bp_ccapm_euler`).
* `eq_1_3_6_sum`: summing (1.3.6) over `s'` gives the Euler equation (1.3.3) at equality, with
  risk-free return `R = 1/∑_{s'} Q(s'|s)` (footnote 5: `R` is known at `t`).
* `overview_fn6`: with `Q = βπ`, the risk-free price is `β` and `R = β⁻¹` (footnote 6).
* `eq_1_3_7`, `eq_1_3_7_constant`: with finitely many households whose first-order conditions
  (1.3.6) all hold, strictly decreasing positive marginal utility and no aggregate risk
  (aggregate consumption the same today and tomorrow), the prices are `Q = βπ` and every
  household's consumption is constant across time and states. `eq_1_3_7_instance`: a two-household
  instance.

**Departures.** The book has a continuum of households (`∫ c^i di`); the argument is the same with
finitely many, which is what is formalised. "It can be shown" (p. 7) is proved: if `Q/(βπ)` were
above (below) one, every household's consumption would fall (rise), contradicting constant
aggregate consumption.
-/

namespace LS.Overview

open Miao.CompleteMarkets

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, (1.3.6), p. 7: if buying `ε` units of the Arrow security for state `s'` (price
`Q(s'|s)`, paying one unit in `s'`) is locally optimal at `ε = 0`, then
`Q(s'|s) u'(c_t) = β π(s'|s) u'(c_{t+1}(s'))`, and so
`Q(s'|s) = β u'(c_{t+1}(s'))/u'(c_t) π(s'|s)` when `u'(c_t) ≠ 0`. -/
theorem eq_1_3_6 (π : S → S → ℝ) (u u' : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (u' x) x) (β : ℝ)
    (Q : S → S → ℝ) (s s' : S) (c : ℝ) (c' : S → ℝ) (hc : u' c ≠ 0)
    (hmax : IsLocalMax (fun ε => u (c - Q s s' * ε) +
      β * bp_E (π s) (fun ω => u (c' ω + (if ω = s' then 1 else 0) * ε))) 0) :
    Q s s' = β * (u' (c' s') / u' c) * π s s' := by
  have h := bp_ccapm_euler (π s) u u' hu β c (Q s s') c' (fun ω => if ω = s' then 1 else 0) hmax
  have hsum : bp_E (π s) (fun ω => u' (c' ω) * (if ω = s' then 1 else 0)) =
      π s s' * u' (c' s') := by
    unfold bp_E
    simp [Finset.sum_ite_eq']
  rw [hsum] at h
  field_simp
  linarith

omit [DecidableEq S] in
/-- LS, p. 7 and footnote 5: summing (1.3.6) over `s'` gives the Euler equation (1.3.3) at
equality, `β E_t[R u'(c_{t+1})/u'(c_t)] = 1`, for the risk-free return
`R = 1/∑_{s'} Q(s'|s)`, which is known at `t`. -/
theorem eq_1_3_6_sum (π : S → S → ℝ) (u' : ℝ → ℝ) (β : ℝ) (Q : S → S → ℝ) (s : S) (c : ℝ)
    (c' : S → ℝ) (hfoc : ∀ s', Q s s' = β * (u' (c' s') / u' c) * π s s')
    (hQ : ∑ s', Q s s' ≠ 0) :
    β * bp_E (π s) (fun s' => (1 / ∑ s'', Q s s'') * (u' (c' s') / u' c)) = 1 := by
  unfold bp_E
  have : ∑ s', Q s s' = β * ∑ s', π s s' * (u' (c' s') / u' c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by rw [hfoc s']; ring
  have h2 : β * ∑ x, π s x * ((1 / ∑ s'', Q s s'') * (u' (c' x) / u' c)) =
      (1 / ∑ s'', Q s s'') * (β * ∑ s', π s s' * (u' (c' s') / u' c)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, ← this]
  field_simp

omit [DecidableEq S] in
/-- LS, footnote 6, p. 8: with `Q(s'|s) = βπ(s'|s)` the price of a risk-free claim is
`∑_{s'} Q(s'|s) = β`, so the risk-free gross return is `R = β⁻¹`. -/
theorem overview_fn6 (π : S → S → ℝ) (hπ : ∀ s, ∑ s', π s s' = 1) (β : ℝ) (Q : S → S → ℝ)
    (hQ : ∀ s s', Q s s' = β * π s s') (s : S) :
    ∑ s', Q s s' = β ∧ 1 / ∑ s', Q s s' = β⁻¹ := by
  have h : ∑ s', Q s s' = β := by
    simp_rw [hQ, ← Finset.mul_sum, hπ s, mul_one]
  exact ⟨h, by rw [h, one_div]⟩

/-- LS, (1.3.7), p. 7, and p. 8: with finitely many households, each satisfying (1.3.6) in
state `s'`, `β, π(s'|s) > 0`, a common marginal utility `u'` that is positive and strictly
decreasing on `(0, ∞)`, positive consumptions and no aggregate risk
(`∑_i c^i_{t+1}(s') = ∑_i c^i_t(s)`), the price is `Q(s'|s) = βπ(s'|s)` and
`c^i_{t+1}(s') = c^i_t(s)` for every household. -/
theorem eq_1_3_7 {ι : Type*} [Fintype ι] [Nonempty ι] (u' : ℝ → ℝ)
    (hanti : StrictAntiOn u' (Set.Ioi 0)) (hpos : ∀ x, 0 < x → 0 < u' x) (β q p : ℝ)
    (hβ : 0 < β) (hp : 0 < p) (c c' : ι → ℝ) (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 < c' i)
    (hfoc : ∀ i, q = β * (u' (c' i) / u' (c i)) * p) (hagg : ∑ i, c' i = ∑ i, c i) :
    q = β * p ∧ ∀ i, c' i = c i := by
  set L := q / (β * p) with hLdef
  have hbp : 0 < β * p := mul_pos hβ hp
  have hratio : ∀ i, u' (c' i) = L * u' (c i) := by
    intro i
    have h1 := (hpos _ (hc i)).ne'
    rw [hLdef, hfoc i]
    field_simp
  rcases lt_trichotomy L 1 with hL | hL | hL
  · exfalso
    have hlt : ∀ i, c i < c' i := by
      intro i
      by_contra hge
      push Not at hge
      have h1 := hanti.antitoneOn (hc' i) (hc i) hge
      have h2 := hpos _ (hc i)
      rw [hratio i] at h1
      nlinarith
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
    linarith
  · have hq : q = β * p := by
      rw [hLdef, div_eq_one_iff_eq hbp.ne'] at hL
      exact hL
    refine ⟨hq, fun i => ?_⟩
    have h1 := hratio i
    rw [hL, one_mul] at h1
    exact hanti.injOn (hc' i) (hc i) h1
  · exfalso
    have hlt : ∀ i, c' i < c i := by
      intro i
      by_contra hge
      push Not at hge
      have h1 := hanti.antitoneOn (hc i) (hc' i) hge
      have h2 := hpos _ (hc i)
      rw [hratio i] at h1
      nlinarith
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
    linarith

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 8: with no aggregate risk and the first-order conditions (1.3.6) in every successor
state, `Q(s'|s) = βπ(s'|s)` for all `s'` and every household's consumption is the same in every
successor state as today: all idiosyncratic risk is insured away. -/
theorem eq_1_3_7_constant {ι : Type*} [Fintype ι] [Nonempty ι] (π : S → S → ℝ) (u' : ℝ → ℝ)
    (hanti : StrictAntiOn u' (Set.Ioi 0)) (hpos : ∀ x, 0 < x → 0 < u' x) (β : ℝ) (hβ : 0 < β)
    (Q : S → S → ℝ) (s : S) (hπ : ∀ s', 0 < π s s') (c : ι → ℝ) (c' : ι → S → ℝ)
    (hc : ∀ i, 0 < c i) (hc' : ∀ i s', 0 < c' i s')
    (hfoc : ∀ i s', Q s s' = β * (u' (c' i s') / u' (c i)) * π s s')
    (hagg : ∀ s', ∑ i, c' i s' = ∑ i, c i) :
    (∀ s', Q s s' = β * π s s') ∧ ∀ i s', c' i s' = c i :=
  ⟨fun s' => (eq_1_3_7 u' hanti hpos β (Q s s') (π s s') hβ (hπ s') c (fun i => c' i s') hc
      (fun i => hc' i s') (fun i => hfoc i s') (hagg s')).1,
    fun i s' => (eq_1_3_7 u' hanti hpos β (Q s s') (π s s') hβ (hπ s') c (fun j => c' j s') hc
      (fun j => hc' j s') (fun j => hfoc j s') (hagg s')).2 i⟩

/-- LS, (1.3.7), p. 7, an instance of the hypotheses: two households with `u'(x) = 1/x` (log
utility) consuming `1` and `2` in both periods, `β = 1/2`, `π = 1/2` and `Q = βπ = 1/4`. -/
theorem eq_1_3_7_instance :
    StrictAntiOn (fun x : ℝ => 1 / x) (Set.Ioi 0) ∧ (∀ x : ℝ, 0 < x → 0 < 1 / x) ∧
      ∀ i : Fin 2, (1 / 4 : ℝ) = 1 / 2 * ((1 / ((i : ℝ) + 1)) / (1 / ((i : ℝ) + 1))) * (1 / 2) := by
  refine ⟨fun x hx y hy hxy => ?_, fun x hx => by positivity, fun i => ?_⟩
  · simp only [one_div]
    exact inv_strictAntiOn hx hy hxy
  · have : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    norm_num

end LS.Overview

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Growth theory and the Chamley–Judd limit

Ljungqvist and Sargent (LS), §1.3.6–§1.3.7, pp. 11–13. The household's Euler equation with
leisure is (1.3.8), `U_c(t) = β U_c(t+1)[F_k(t+1) + (1 − δ)]`, and with a flat capital-income tax
(1.3.10), `U_c(t) = β U_c(t+1)[F_k(t+1)(1 − τ_{k,t+1}) + (1 − δ)]`; the Ramsey planner's Euler
equation is (1.3.12), `W_c(t) = β W_c(t+1)[F_k(t+1) + (1 − δ)]`, with `W` from (1.3.13)
(`overview_ramseyW`). Throughout `β⁻¹ = 1 + ρ` and `f'` is the derivative of the intensive
production function.

* `overview_crs_marginal_product`: with constant returns, `F(K, N) = N f(K/N)` has
  `F_K(K, N) = f'(K/N)`.
* `eq_1_3_9`, `eq_1_3_11`: at a steady state in which `c`, `ℓ` and `k` (and `τ_k`) are constant,
  `ρ + δ = f'(k)` and `ρ + δ = (1 − τ_k) f'(k)`.
* `eq_1_3_9_counterexample`: with `c` and `k` constant but leisure varying, as the book's
  wording "a steady state in which `k` and `c` are constant" allows, (1.3.8) can hold for all `t`
  while `ρ + δ ≠ f'(k)` (utility `√(cℓ)`, `overview_sqrt_utility_deriv`).
* `overview_tax_lowers_capital`: with `f'` strictly decreasing, a tax `0 < τ_k < 1` lowers the
  steady-state capital–labour ratio (p. 12).
* `overview_euler_limit`, `overview_chamley_judd`: if `c_t, ℓ_t, k_t, τ_{k,t}` converge and
  (1.3.10) and (1.3.12) hold at every date, the limits satisfy (1.3.9) and (1.3.11), and hence
  `τ_k = 0` (p. 13).

**Departures.** (1.3.9) needs leisure constant too (or `U_c` constant), which the book states for
the limit argument of §1.3.7 but not at (1.3.9). The Chamley–Judd step needs nonzero limiting
marginal utilities `U_c, W_c` and `f'(k) ≠ 0` (the book: `f' > 0`); these are hypotheses.
-/

open Filter Topology

namespace LS.Overview

/-- LS, (1.3.13), p. 12: the Ramsey planner's pseudo-utility
`W(c, ℓ) = U(c, ℓ) + Φ[U_c c − U_ℓ (1 − ℓ)]`. -/
def overview_ramseyW (U Uc Ul : ℝ → ℝ → ℝ) (Φ c l : ℝ) : ℝ :=
  U c l + Φ * (Uc c l * c - Ul c l * (1 - l))

/-- LS, (1.3.13), p. 12: with `Φ = 0` (no distorting taxes needed) the planner's pseudo-utility
is the household's utility. -/
theorem overview_ramseyW_zero (U Uc Ul : ℝ → ℝ → ℝ) (c l : ℝ) :
    overview_ramseyW U Uc Ul 0 c l = U c l := by
  simp [overview_ramseyW]

/-- LS, p. 11: with constant returns, `F(K, N) = N f(K/N)`, the marginal product of capital is
`F_K(K, N) = f'(K/N)` for `N > 0`. -/
theorem overview_crs_marginal_product (f f' : ℝ → ℝ) (K N : ℝ) (hN : 0 < N)
    (hf : HasDerivAt f (f' (K / N)) (K / N)) :
    HasDerivAt (fun K' => N * f (K' / N)) (f' (K / N)) K := by
  have hin : HasDerivAt (fun K' : ℝ => K' / N) (1 / N) K := by
    simpa using HasDerivAt.div_const (hasDerivAt_id K) N
  have h := HasDerivAt.const_mul N (HasDerivAt.comp K hf hin)
  convert h using 1
  · rfl
  · field_simp

/-- LS, (1.3.9), p. 11: at a steady state of (1.3.8) with `c`, `ℓ`, `k` constant and
`U_c(c, ℓ) ≠ 0`, `ρ + δ = f'(k)`, where `β⁻¹ = 1 + ρ`. -/
theorem eq_1_3_9 (Uc : ℝ → ℝ → ℝ) (fk : ℝ → ℝ) (β ρ δ c l k : ℝ) (hβ : β * (1 + ρ) = 1)
    (hU : Uc c l ≠ 0) (heul : Uc c l = β * Uc c l * (fk k + (1 - δ))) : ρ + δ = fk k := by
  have h1 : β * (fk k + (1 - δ)) = 1 := by
    have : Uc c l * (β * (fk k + (1 - δ)) - 1) = 0 := by linear_combination -heul
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hU
    · linarith
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp at hβ
  have : fk k + (1 - δ) = 1 + ρ := by
    apply mul_left_cancel₀ hβ0
    rw [h1, hβ]
  linarith

/-- LS, (1.3.11), p. 12: at a steady state of (1.3.10) with `c`, `ℓ`, `k` and `τ_k` constant
and `U_c(c, ℓ) ≠ 0`, `ρ + δ = (1 − τ_k) f'(k)`. -/
theorem eq_1_3_11 (Uc : ℝ → ℝ → ℝ) (fk : ℝ → ℝ) (β ρ δ τ c l k : ℝ) (hβ : β * (1 + ρ) = 1)
    (hU : Uc c l ≠ 0) (heul : Uc c l = β * Uc c l * (fk k * (1 - τ) + (1 - δ))) :
    ρ + δ = (1 - τ) * fk k := by
  have h := eq_1_3_9 Uc (fun x => fk x * (1 - τ)) β ρ δ c l k hβ hU heul
  linarith

/-- LS, §1.3.6, p. 11: `U(c, ℓ) = √(cℓ)` has marginal utility of consumption
`U_c(c, ℓ) = √(ℓ/c)/2` for `c, ℓ > 0`. -/
theorem overview_sqrt_utility_deriv (c l : ℝ) (hc : 0 < c) (hl : 0 < l) :
    HasDerivAt (fun x => Real.sqrt (x * l)) (Real.sqrt (l / c) / 2) c := by
  have hin : HasDerivAt (fun x : ℝ => x * l) l c := by
    simpa using HasDerivAt.mul_const (hasDerivAt_id c) l
  have h := hin.sqrt (by positivity)
  convert h using 1
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsl : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  rw [Real.sqrt_div' l hc.le, Real.sqrt_mul hc.le l]
  field_simp
  exact Real.sq_sqrt hl.le

/-- LS, (1.3.9), p. 11, corrected: constant `c` and `k` alone do not give (1.3.9). With
`U(c, ℓ) = √(cℓ)` (so `U_c = √(ℓ/c)/2`, `overview_sqrt_utility_deriv`), `c_t = 1`, leisure
`ℓ_t = (λ^t)²` with `0 < λ < 1`, and `f'(k) = 1/(βλ) − (1 − δ)`, the Euler equation (1.3.8)
holds at every date but `ρ + δ ≠ f'(k)`. -/
theorem eq_1_3_9_counterexample (β ρ δ lam : ℝ) (hβ0 : 0 < β) (hβ : β * (1 + ρ) = 1)
    (hl0 : 0 < lam) (hl1 : lam < 1) :
    let Uc : ℝ → ℝ → ℝ := fun c l => Real.sqrt (l / c) / 2
    let fkk : ℝ := 1 / (β * lam) - (1 - δ)
    let l : ℕ → ℝ := fun t => (lam ^ t) ^ 2
    (∀ t, Uc 1 (l t) = β * Uc 1 (l (t + 1)) * (fkk + (1 - δ))) ∧ ρ + δ ≠ fkk := by
  intro Uc fkk l
  refine ⟨fun t => ?_, fun h => ?_⟩
  · simp only [Uc, l, fkk, div_one]
    rw [Real.sqrt_sq (pow_nonneg hl0.le t), Real.sqrt_sq (pow_nonneg hl0.le (t + 1)), pow_succ]
    field_simp
    ring
  · simp only [fkk] at h
    have hρ : ρ = 1 / β - 1 := by field_simp; linarith
    rw [hρ] at h
    have : 1 / β = 1 / (β * lam) := by linarith
    field_simp at this
    linarith

/-- LS, p. 12: "taxing capital diminishes the steady-state capital labor ratio". If `f'` is
strictly decreasing on `(0, ∞)`, `ρ + δ > 0`, `0 < τ < 1`, `k₀` solves (1.3.9) and `k_τ` solves
(1.3.11), then `k_τ < k₀`. -/
theorem overview_tax_lowers_capital (fk : ℝ → ℝ) (hanti : StrictAntiOn fk (Set.Ioi 0))
    (ρ δ τ k₀ kτ : ℝ) (hρδ : 0 < ρ + δ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hk₀ : 0 < k₀)
    (hkτ : 0 < kτ) (h₀ : ρ + δ = fk k₀) (hτ : ρ + δ = (1 - τ) * fk kτ) : kτ < k₀ := by
  by_contra hge
  push Not at hge
  have h1 : fk kτ ≤ fk k₀ := hanti.antitoneOn hk₀ hkτ hge
  have h2 : 0 < fk kτ := by
    by_contra hneg
    push Not at hneg
    nlinarith
  nlinarith

/-- LS, §1.3.7, p. 13: passing to the limit in an Euler equation. If `a_t → a`, `b_t → b` and
`a_t = β a_{t+1} b_{t+1}` for all `t`, then `a = β a b`. -/
theorem overview_euler_limit (β a b : ℝ) (as bs : ℕ → ℝ) (ha : Tendsto as atTop (𝓝 a))
    (hb : Tendsto bs atTop (𝓝 b)) (heul : ∀ t, as t = β * as (t + 1) * bs (t + 1)) :
    a = β * a * b := by
  have ha1 : Tendsto (fun t => as (t + 1)) atTop (𝓝 a) := ha.comp (tendsto_add_atTop_nat 1)
  have hb1 : Tendsto (fun t => bs (t + 1)) atTop (𝓝 b) := hb.comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun t => β * as (t + 1) * bs (t + 1)) atTop (𝓝 (β * a * b)) :=
    (ha1.const_mul β).mul hb1
  exact tendsto_nhds_unique ha (hr.congr fun t => (heul t).symm)

/-- LS, §1.3.7, p. 13 (Chamley–Judd): if `c_t → c`, `ℓ_t → ℓ`, `k_t → k`, `τ_{k,t} → τ`, the
marginal utilities `U_c`, `W_c` are continuous at `(c, ℓ)` and nonzero there, `f'` is continuous
at `k` with `f'(k) ≠ 0`, and the household's (1.3.10) and the planner's (1.3.12) Euler equations
hold at every date, then the limits satisfy (1.3.9) and (1.3.11), and `τ = 0`. -/
theorem overview_chamley_judd (Uc Wc : ℝ → ℝ → ℝ) (fk : ℝ → ℝ) (β ρ δ c l k τ : ℝ)
    (hβ : β * (1 + ρ) = 1) (cs ls ks τs : ℕ → ℝ) (hc : Tendsto cs atTop (𝓝 c))
    (hl : Tendsto ls atTop (𝓝 l)) (hk : Tendsto ks atTop (𝓝 k))
    (hτ : Tendsto τs atTop (𝓝 τ))
    (hUc : ContinuousAt (Function.uncurry Uc) (c, l))
    (hWc : ContinuousAt (Function.uncurry Wc) (c, l)) (hfk : ContinuousAt fk k)
    (hU0 : Uc c l ≠ 0) (hW0 : Wc c l ≠ 0) (hf0 : fk k ≠ 0)
    (hhh : ∀ t, Uc (cs t) (ls t) =
      β * Uc (cs (t + 1)) (ls (t + 1)) * (fk (ks (t + 1)) * (1 - τs (t + 1)) + (1 - δ)))
    (hram : ∀ t, Wc (cs t) (ls t) =
      β * Wc (cs (t + 1)) (ls (t + 1)) * (fk (ks (t + 1)) + (1 - δ))) :
    ρ + δ = fk k ∧ ρ + δ = (1 - τ) * fk k ∧ τ = 0 := by
  have hcl : Tendsto (fun t => (cs t, ls t)) atTop (𝓝 (c, l)) := hc.prodMk_nhds hl
  have hU : Tendsto (fun t => Uc (cs t) (ls t)) atTop (𝓝 (Uc c l)) := hUc.tendsto.comp hcl
  have hW : Tendsto (fun t => Wc (cs t) (ls t)) atTop (𝓝 (Wc c l)) := hWc.tendsto.comp hcl
  have hF : Tendsto (fun t => fk (ks t)) atTop (𝓝 (fk k)) := hfk.tendsto.comp hk
  have hb1 : Tendsto (fun t => fk (ks t) * (1 - τs t) + (1 - δ)) atTop
      (𝓝 (fk k * (1 - τ) + (1 - δ))) :=
    (hF.mul (tendsto_const_nhds.sub hτ)).add tendsto_const_nhds
  have hb2 : Tendsto (fun t => fk (ks t) + (1 - δ)) atTop (𝓝 (fk k + (1 - δ))) :=
    hF.add tendsto_const_nhds
  have e1 := overview_euler_limit β _ _ _ _ hU hb1 hhh
  have e2 := overview_euler_limit β _ _ _ _ hW hb2 hram
  have h9 := eq_1_3_9 Wc fk β ρ δ c l k hβ hW0 e2
  have h11 := eq_1_3_11 Uc fk β ρ δ τ c l k hβ hU0 e1
  refine ⟨h9, h11, ?_⟩
  have : τ * fk k = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h hf0

end LS.Overview

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asset pricing and the stochastic discount factor

Ljungqvist and Sargent (LS), §1.3.8–§1.3.9, pp. 13–15. Conditional moments at a date are Miao's
`bp_E`, `bp_Cov`, `bp_sd` (Miao, Ch 13) under a finite conditional distribution `w` on the
successor states (`w ≥ 0`, `∑ w = 1`).

* `eq_1_3_14`: for a Lucas tree with consumption `c_t = g(X_t)` and price `p_t = p(X_t)`, the
  Euler equation (1.3.14) at state `x` is equivalent to Lucas's functional equation
  `p(x) u'(g(x)) = β ∑_{x'} π(x'|x) u'(g(x')) (p(x') + g(x'))`.
* `eq_1_3_17`: (1.3.15) is (1.3.17) for the stochastic discount factor (1.3.16)
  `m = β u'(c_{t+1})/u'(c_t)`.
* `eq_1_3_18`: with `R = o/q`, (1.3.17) is equivalent to `q = E_t[m o]`;
  `overview_riskfree_price`: setting `o = 1`, `E_t m` is the price of a risk-free claim.
* `eq_1_3_19`: `q/E_t m ≥ E_t o − (σ_t(m)/E_t m) σ_t(o)` (covariance and Cauchy–Schwarz, Miao's
  `bp_cov_ge_neg_sd`), for `E_t m > 0`; `eq_1_3_19_tight`: the bound is attained by a payout
  perfectly negatively correlated with `m`.

**Departures.** (1.3.19) divides by `E_t m`, which must be positive (true for `m > 0`); this is a
hypothesis. The printed `E_t m_{t+1,1}` (p. 15) is a typo for `E_t m_{t+1,t}`.
-/

namespace LS.Overview

open Miao.CompleteMarkets

variable {Ω : Type*} [Fintype Ω]

/-- LS, (1.3.14), p. 13: with `c = g(X)` and `p = p(X)` on a finite Markov chain with
transition probabilities `π(·|x)`, `u'(g) > 0` and `p > 0`, the Euler equation
`E_t[β u'(c_{t+1})/u'(c_t) (p_{t+1} + c_{t+1})/p_t] = 1` at `x` is equivalent to Lucas's
functional equation `p(x) u'(g(x)) = β ∑_{x'} π(x'|x) u'(g(x'))(p(x') + g(x'))`. -/
theorem eq_1_3_14 (π : Ω → Ω → ℝ) (u' : ℝ → ℝ) (β : ℝ) (g p : Ω → ℝ) (x : Ω)
    (hu : 0 < u' (g x)) (hp : 0 < p x) :
    bp_E (π x) (fun x' => β * (u' (g x') / u' (g x)) * ((p x' + g x') / p x)) = 1 ↔
      p x * u' (g x) = β * bp_E (π x) (fun x' => u' (g x') * (p x' + g x')) := by
  have h : bp_E (π x) (fun x' => β * (u' (g x') / u' (g x)) * ((p x' + g x') / p x)) =
      (β * bp_E (π x) (fun x' => u' (g x') * (p x' + g x'))) / (p x * u' (g x)) := by
    unfold bp_E
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x' _ => ?_
    field_simp
  rw [h, div_eq_one_iff_eq (mul_pos hp hu).ne', eq_comm]

/-- LS, (1.3.16)–(1.3.17), p. 14: with the stochastic discount factor
`m_{t+1,t} = β u'(c_{t+1})/u'(c_t)`, (1.3.15) `E_t[β u'(c_{t+1})/u'(c_t) R_{j,t+1}] = 1` is
`E_t[m_{t+1,t} R_{j,t+1}] = 1`. -/
theorem eq_1_3_17 (w : Ω → ℝ) (u' : ℝ → ℝ) (β c : ℝ) (c' Rj : Ω → ℝ) :
    let m : Ω → ℝ := fun ω => β * u' (c' ω) / u' c
    (bp_E w (fun ω => β * (u' (c' ω) / u' c) * Rj ω) = 1 ↔ bp_E w (fun ω => m ω * Rj ω) = 1) := by
  intro m
  have : (fun ω => β * (u' (c' ω) / u' c) * Rj ω) = fun ω => m ω * Rj ω := by
    funext ω
    simp only [m]
    ring
  rw [this]

/-- LS, (1.3.18), p. 14: with gross return `R_{t+1} = o_{t+1}/q_t`, `q_t ≠ 0`, (1.3.17) is
equivalent to `q_t = E_t[m_{t+1,t} o_{t+1}]`. -/
theorem eq_1_3_18 (w m o : Ω → ℝ) (q : ℝ) (hq : q ≠ 0) :
    bp_E w (fun ω => m ω * (o ω / q)) = 1 ↔ q = bp_E w (fun ω => m ω * o ω) := by
  have : (fun ω => m ω * (o ω / q)) = fun ω => q⁻¹ * (m ω * o ω) := by
    funext ω
    field_simp
  rw [this, bp_E_mul_left]
  constructor
  · intro h
    field_simp at h
    exact h.symm
  · intro h
    rw [← h, inv_mul_cancel₀ hq]

/-- LS, p. 15: setting `o_{t+1} = 1` in (1.3.18) shows that `E_t m_{t+1,t}` is the time-`t`
price of a risk-free one-period security. -/
theorem overview_riskfree_price (w m : Ω → ℝ) (q : ℝ) (h : q = bp_E w (fun ω => m ω * 1)) :
    q = bp_E w m := by
  simpa using h

/-- LS, (1.3.19), p. 14: if `q = E_t[m o]` and `E_t m > 0`, then
`q/E_t m ≥ E_t o − (σ_t(m)/E_t m) σ_t(o)`. -/
theorem eq_1_3_19 (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw : ∑ ω, w ω = 1) (m o : Ω → ℝ) (q : ℝ)
    (hq : q = bp_E w (fun ω => m ω * o ω)) (hm : 0 < bp_E w m) :
    bp_E w o - bp_sd w m / bp_E w m * bp_sd w o ≤ q / bp_E w m := by
  have hc := bp_cov_ge_neg_sd w hw0 hw m o
  have hq' : q = bp_Cov w m o + bp_E w m * bp_E w o := by
    rw [hq]
    unfold bp_Cov
    ring
  rw [le_div_iff₀ hm]
  have he : bp_sd w m / bp_E w m * bp_sd w o * bp_E w m = bp_sd w m * bp_sd w o := by
    field_simp
  rw [sub_mul, he, hq']
  linarith

/-- LS, (1.3.19), p. 14: the bound is attained. Under the uniform distribution on two states,
`m = (1, 3)` and the payout `o = (1, 0)` (perfectly negatively correlated with `m`) have
`q = E[m o] = 1/2`, `E m = 2`, `E o = 1/2`, `σ(m) = 1`, `σ(o) = 1/2`, and both sides of (1.3.19)
equal `1/4`. -/
theorem eq_1_3_19_tight :
    let w : Fin 2 → ℝ := fun _ => 1 / 2
    let m : Fin 2 → ℝ := ![1, 3]
    let o : Fin 2 → ℝ := ![1, 0]
    bp_E w (fun ω => m ω * o ω) / bp_E w m = 1 / 4 ∧
      bp_E w o - bp_sd w m / bp_E w m * bp_sd w o = 1 / 4 := by
  intro w m o
  have hEm : bp_E w m = 2 := by
    simp [bp_E, w, m, Fin.sum_univ_two]
    norm_num
  have hEo : bp_E w o = 1 / 2 := by
    simp [bp_E, w, o, Fin.sum_univ_two]
  have hEmo : bp_E w (fun ω => m ω * o ω) = 1 / 2 := by
    simp [bp_E, w, m, o, Fin.sum_univ_two]
  have hsdm : bp_sd w m = 1 := by
    simp only [bp_sd, bp_Var, bp_Cov, hEm]
    simp [bp_E, w, m, Fin.sum_univ_two]
    norm_num
  have hsdo : bp_sd w o = 1 / 2 := by
    have hv : bp_Var w o = (1 / 2) ^ 2 := by
      simp only [bp_Var, bp_Cov, hEo]
      norm_num [bp_E, w, o, Fin.sum_univ_two]
    rw [bp_sd, hv, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [hEmo, hEm]
    norm_num
  · rw [hEo, hsdm, hEm, hsdo]
    norm_num

end LS.Overview

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Recursive methods, history dependence and promised values

Ljungqvist and Sargent (LS), §1.4, pp. 16–25. The Markov state takes values in a finite set `S`
with transition probabilities `π(s'|s)` (`π ≥ 0`, rows summing to one) and an initial density
`μ = π₀`. A history to date `t` is `h : Fin (t + 1) → S` with `h k = s_k` (the book's
`s^t = [s_t, …, s_0]`, listed in the other order), with probability
`π_t(h) = μ(s_0) ∏_{k<t} π(s_{k+1}|s_k)` (`overview_histDens`). A consumption allocation rule is
`σ_t(h)`, and its value (1.4.5) is `v(c) = ∑_t β^t ∑_{h} u(σ_t(h)) π_t(h)` (`overview_value`).

* `overview_assets_encode_history`: iterating a policy `A' = g(A, s)` (1.4.1b) makes `A_{t+1}` a
  function of `A_0` and the history `(s_0, …, s_t)` (p. 17).
* `overview_histDens_cons`, `overview_histDens_sum`: the probability of a history starting with
  `s_0` factors as `μ(s_0)` times the probability of the continuation history under the initial
  density `π(·|s_0)`; history probabilities sum to `∑ μ`.
* `eq_1_4_6_hasSum`, `eq_1_4_6`: the recursive decomposition
  `v(c) = ∑_{s_0} [u(c_0(s_0)) + β v(c|s_0)] π₀(s_0)`, where the continuation rule is
  `(c|s_0)_t(h) = σ_{t+1}(s_0, h)` and its value `v(c|s_0)` is computed with initial density
  `π(·|s_0)`; the first form needs only that the continuation values exist, the second that `u ∘ σ`
  is bounded (`overview_value_hasSum`).
* `eq_1_4_7`: the i.i.d. case, `v = ∑_s [u(c_s) + β w_s] Π_s`.
* `overview_autarky_value`, `overview_autarky_contract`: the value of always consuming the
  endowment, `v_aut = ∑_s Π_s u(y_s)/(1 − β)`; the autarky contract satisfies the promise-keeping
  constraint (1.4.7), the participation constraints (1.4.11) and the truth-telling constraints
  (1.4.12) (`overview_promiseKeeping`, `overview_participation`, `overview_truthTelling`).
* `overview_truthTelling_constant_w`: with strictly increasing `u`, truth-telling (1.4.12) and
  equal continuation values force the net transfer `c_s − y_s` to be the same in every state: the
  planner can insure only by making continuation values vary with the report (p. 24).

**Departures.** The book's continuation value `v(c|s_0)` is the value (1.4.5) of the continuation
rule with initial density `π(·|s_0)`, not `π₀`; the formalisation makes the initial density an
argument of the value. The planner's problem (1.4.10) and the maximisation (1.4.8) are
previews of Chapters 21–22 with unspecified constraints and are stated only as objects
(`overview_plannerObjective`).
-/

open Filter Topology

namespace LS.Overview

variable {S : Type*} [Fintype S]

/-- LS, (1.4.1b), p. 17: the asset level reached from `A_0` along a history `(s_0, …, s_t)`
under the policy `A' = g(A, s)`. -/
def overview_assetPath (g : ℝ → S → ℝ) (A₀ : ℝ) : (t : ℕ) → (Fin (t + 1) → S) → ℝ
  | 0 => fun h => g A₀ (h 0)
  | t + 1 => fun h => g (overview_assetPath g A₀ t (Fin.init h)) (h (Fin.last (t + 1)))

omit [Fintype S] in
/-- LS, p. 17: "by iterating (1.4.1b), `A_{t+1}` can be expressed as a function of the history
`[s_t, …, s_0]` and `A_0`": along any state path, `A_{t+1} = Φ_t(A_0, s_0, …, s_t)`. -/
theorem overview_assets_encode_history (g : ℝ → S → ℝ) (s : ℕ → S) (A : ℕ → ℝ)
    (hA : ∀ t, A (t + 1) = g (A t) (s t)) (t : ℕ) :
    A (t + 1) = overview_assetPath g (A 0) t (fun k => s k) := by
  induction t with
  | zero => simp [overview_assetPath, hA 0]
  | succ t ih =>
    rw [hA (t + 1), ih]
    simp only [overview_assetPath]
    congr 2

/-- LS, p. 21: the probability `π_t(h)` of the history `h = (s_0, …, s_t)` induced by the
transition `π` and the initial density `μ`. -/
def overview_histDens (π : S → S → ℝ) (μ : S → ℝ) (t : ℕ) (h : Fin (t + 1) → S) : ℝ :=
  μ (h 0) * ∏ k : Fin t, π (h k.castSucc) (h k.succ)

/-- LS, (1.4.5), p. 21: the date-`t` term `∑_{h} u(σ_t(h)) π_t(h)`. -/
noncomputable def overview_periodValue (u : ℝ → ℝ) (π : S → S → ℝ) (μ : S → ℝ)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (t : ℕ) : ℝ :=
  ∑ h, u (σ t h) * overview_histDens π μ t h

/-- LS, (1.4.5), p. 21: the (ex ante) value `v(c) = ∑_t β^t ∑_{h} u(σ_t(h)) π_t(h)` of the
allocation rule `σ` from the initial density `μ`. -/
noncomputable def overview_value (u : ℝ → ℝ) (π : S → S → ℝ) (β : ℝ) (μ : S → ℝ)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) : ℝ :=
  ∑' t, β ^ t * overview_periodValue u π μ σ t

/-- LS, p. 21: the one-period continuation rule `c|s_0`, whose date-`t` component on the
continuation history `h` is `σ_{t+1}(s_0, h)`. -/
def overview_contPlan (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (s₀ : S) :
    (t : ℕ) → (Fin (t + 1) → S) → ℝ :=
  fun t h => σ (t + 1) (Fin.cons s₀ h)

omit [Fintype S] in
/-- LS, p. 21: the probability of the history `(s_0, h)` is `μ(s_0)` times the probability of
the continuation history `h` under the initial density `π(·|s_0)`. -/
theorem overview_histDens_cons (π : S → S → ℝ) (μ : S → ℝ) (t : ℕ) (s₀ : S)
    (h : Fin (t + 1) → S) :
    overview_histDens π μ (t + 1) (Fin.cons s₀ h) = μ s₀ * overview_histDens π (π s₀) t h := by
  unfold overview_histDens
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

/-- Sums over histories of length `t + 2` split into the first state and the continuation. -/
theorem overview_sum_hist_succ {M : Type*} [AddCommMonoid M] (t : ℕ)
    (F : (Fin (t + 2) → S) → M) :
    ∑ h, F h = ∑ s₀, ∑ h : Fin (t + 1) → S, F (Fin.cons s₀ h) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 2) => S)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Sums over histories of length one are sums over states. -/
theorem overview_sum_hist_zero {M : Type*} [AddCommMonoid M] (F : (Fin 1 → S) → M) :
    ∑ h, F h = ∑ s, F (fun _ => s) := by
  rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
  rfl

/-- LS, (1.4.5), p. 21: the date-0 term is `∑_{s_0} u(c_0(s_0)) μ(s_0)`. -/
theorem overview_periodValue_zero (u : ℝ → ℝ) (π : S → S → ℝ) (μ : S → ℝ)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) :
    overview_periodValue u π μ σ 0 = ∑ s₀, u (σ 0 (fun _ => s₀)) * μ s₀ := by
  unfold overview_periodValue
  rw [overview_sum_hist_zero]
  simp [overview_histDens]

/-- LS, (1.4.5)–(1.4.6), p. 21: the date-`t+1` term of `v(c)` is the `μ`-average of the date-`t`
terms of the continuation rules `c|s_0` under the initial densities `π(·|s_0)`. -/
theorem overview_periodValue_succ (u : ℝ → ℝ) (π : S → S → ℝ) (μ : S → ℝ)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (t : ℕ) :
    overview_periodValue u π μ σ (t + 1) =
      ∑ s₀, μ s₀ * overview_periodValue u π (π s₀) (overview_contPlan σ s₀) t := by
  unfold overview_periodValue
  rw [overview_sum_hist_succ]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [overview_histDens_cons]
  simp only [overview_contPlan]
  ring

/-- LS, (1.4.6), p. 21: if the continuation rule `c|s_0` has value `w(s_0)` (a convergent sum,
with initial density `π(·|s_0)`) for every `s_0`, then the value of `c` is
`∑_{s_0} [u(c_0(s_0)) + β w(s_0)] μ(s_0)`. -/
theorem eq_1_4_6_hasSum (u : ℝ → ℝ) (π : S → S → ℝ) (β : ℝ) (μ : S → ℝ)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (w : S → ℝ)
    (hw : ∀ s₀, HasSum (fun t => β ^ t * overview_periodValue u π (π s₀)
      (overview_contPlan σ s₀) t) (w s₀)) :
    HasSum (fun t => β ^ t * overview_periodValue u π μ σ t)
      (∑ s₀, (u (σ 0 (fun _ => s₀)) + β * w s₀) * μ s₀) := by
  have hsucc : HasSum (fun t => β ^ (t + 1) * overview_periodValue u π μ σ (t + 1))
      (β * ∑ s₀, μ s₀ * w s₀) := by
    have h1 : HasSum (fun t => ∑ s₀, μ s₀ * (β ^ t * overview_periodValue u π (π s₀)
        (overview_contPlan σ s₀) t)) (∑ s₀, μ s₀ * w s₀) :=
      hasSum_sum fun s₀ _ => (hw s₀).mul_left (μ s₀)
    have h2 := h1.mul_left β
    refine h2.congr_fun fun t => ?_
    rw [overview_periodValue_succ, pow_succ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    ring
  have h := HasSum.zero_add (f := fun t => β ^ t * overview_periodValue u π μ σ t) hsucc
  convert h using 1
  · rw [pow_zero, one_mul, overview_periodValue_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    ring

omit [Fintype S] in
/-- History probabilities are nonnegative. -/
theorem overview_histDens_nonneg (π : S → S → ℝ) (hπ0 : ∀ s s', 0 ≤ π s s') (μ : S → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (t : ℕ) (h : Fin (t + 1) → S) : 0 ≤ overview_histDens π μ t h :=
  mul_nonneg (hμ _) (Finset.prod_nonneg fun _ _ => hπ0 _ _)

/-- LS, p. 21: the history probabilities `π_t` sum to `∑ μ` (to one for a density `μ`). -/
theorem overview_histDens_sum (π : S → S → ℝ) (hπ1 : ∀ s, ∑ s', π s s' = 1) (t : ℕ) :
    ∀ μ : S → ℝ, ∑ h, overview_histDens π μ t h = ∑ s, μ s := by
  induction t with
  | zero =>
    intro μ
    rw [overview_sum_hist_zero]
    simp [overview_histDens]
  | succ t ih =>
    intro μ
    rw [overview_sum_hist_succ]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    simp_rw [overview_histDens_cons]
    rw [← Finset.mul_sum, ih, hπ1, mul_one]

/-- LS, (1.4.5), p. 21: if `|u(σ_t(h))| ≤ B` then each date term is bounded by `B ∑ μ`. -/
theorem overview_periodValue_bound (u : ℝ → ℝ) (π : S → S → ℝ) (hπ0 : ∀ s s', 0 ≤ π s s')
    (hπ1 : ∀ s, ∑ s', π s s' = 1) (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (B : ℝ) (hB : ∀ t h, |u (σ t h)| ≤ B) (t : ℕ) :
    |overview_periodValue u π μ σ t| ≤ B * ∑ s, μ s := by
  unfold overview_periodValue
  rw [← overview_histDens_sum π hπ1 t μ, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [abs_mul, abs_of_nonneg (overview_histDens_nonneg π hπ0 μ hμ t h)]
  exact mul_le_mul_of_nonneg_right (hB t h) (overview_histDens_nonneg π hπ0 μ hμ t h)

/-- LS, (1.4.5), p. 21: for `0 ≤ β < 1` and `u ∘ σ` bounded, the series defining `v(c)`
converges, to `overview_value`. -/
theorem overview_value_hasSum (u : ℝ → ℝ) (π : S → S → ℝ) (hπ0 : ∀ s s', 0 ≤ π s s')
    (hπ1 : ∀ s, ∑ s', π s s' = 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : S → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (B : ℝ)
    (hB : ∀ t h, |u (σ t h)| ≤ B) :
    HasSum (fun t => β ^ t * overview_periodValue u π μ σ t) (overview_value u π β μ σ) := by
  have hs : Summable fun t => β ^ t * overview_periodValue u π μ σ t := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right
      (B * ∑ s, μ s)) fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
    exact mul_le_mul_of_nonneg_left
      (overview_periodValue_bound u π hπ0 hπ1 μ hμ σ B hB t) (pow_nonneg hβ0 t)
  exact hs.hasSum

/-- LS, (1.4.6), p. 21: for `0 ≤ β < 1` and `u ∘ σ` bounded,
`v(c) = ∑_{s_0} [u(c_0(s_0)) + β v(c|s_0)] π₀(s_0)`, where `v(c|s_0)` is the value of the
continuation rule from the initial density `π(·|s_0)`. -/
theorem eq_1_4_6 (u : ℝ → ℝ) (π : S → S → ℝ) (hπ0 : ∀ s s', 0 ≤ π s s')
    (hπ1 : ∀ s, ∑ s', π s s' = 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : S → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (B : ℝ)
    (hB : ∀ t h, |u (σ t h)| ≤ B) :
    overview_value u π β μ σ = ∑ s₀, (u (σ 0 (fun _ => s₀)) +
      β * overview_value u π β (π s₀) (overview_contPlan σ s₀)) * μ s₀ := by
  have hw : ∀ s₀, HasSum (fun t => β ^ t * overview_periodValue u π (π s₀)
      (overview_contPlan σ s₀) t) (overview_value u π β (π s₀) (overview_contPlan σ s₀)) :=
    fun s₀ => overview_value_hasSum u π hπ0 hπ1 β hβ0 hβ1 (π s₀) (hπ0 s₀) _ B
      (fun t h => hB (t + 1) _)
  exact (overview_value_hasSum u π hπ0 hπ1 β hβ0 hβ1 μ hμ σ B hB).unique
    (eq_1_4_6_hasSum u π β μ σ _ hw)

/-- LS, (1.4.7), p. 22: when the states are i.i.d. with distribution `Π` (`π(·|s) = Π` and
`π₀ = Π`), `v = ∑_s [u(c_s) + β w_s] Π_s` with `c_s = c_0(s)` and `w_s = v(c|s)`. -/
theorem eq_1_4_7 (u : ℝ → ℝ) (Pi : S → ℝ) (hP0 : ∀ s, 0 ≤ Pi s) (hP1 : ∑ s, Pi s = 1) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (B : ℝ)
    (hB : ∀ t h, |u (σ t h)| ≤ B) :
    overview_value u (fun _ => Pi) β Pi σ = ∑ s, (u (σ 0 (fun _ => s)) +
      β * overview_value u (fun _ => Pi) β Pi (overview_contPlan σ s)) * Pi s :=
  eq_1_4_6 u (fun _ => Pi) (fun _ => hP0) (fun _ => hP1) β hβ0 hβ1 Pi hP0 σ B hB

/-- LS, p. 24: the autarky allocation rule, consuming the endowment `y(s_t)` at every date. -/
def overview_autarkyPlan (y : S → ℝ) : (t : ℕ) → (Fin (t + 1) → S) → ℝ :=
  fun t h => y (h (Fin.last t))

omit [Fintype S] in
/-- LS, p. 24: the continuation of the autarky rule is the autarky rule. -/
theorem overview_contPlan_autarky (y : S → ℝ) (s₀ : S) :
    overview_contPlan (overview_autarkyPlan y) s₀ = overview_autarkyPlan y := by
  funext t h
  simp only [overview_contPlan, overview_autarkyPlan, ← Fin.succ_last, Fin.cons_succ]

/-- LS, p. 24: in the i.i.d. case the value of autarky is `v_aut = ∑_s Π_s u(y_s)/(1 − β)`. -/
theorem overview_autarky_value (u : ℝ → ℝ) (Pi : S → ℝ) (hP0 : ∀ s, 0 ≤ Pi s)
    (hP1 : ∑ s, Pi s = 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : S → ℝ) :
    overview_value u (fun _ => Pi) β Pi (overview_autarkyPlan y) =
      (∑ s, Pi s * u (y s)) / (1 - β) := by
  have hB : ∀ t h, |u (overview_autarkyPlan y t h)| ≤ ∑ s, |u (y s)| := fun t h =>
    Finset.single_le_sum (f := fun s => |u (y s)|) (fun s _ => abs_nonneg _)
      (Finset.mem_univ (h (Fin.last t)))
  have h := eq_1_4_7 u Pi hP0 hP1 β hβ0 hβ1 (overview_autarkyPlan y) _ hB
  simp only [overview_contPlan_autarky] at h
  set v := overview_value u (fun _ => Pi) β Pi (overview_autarkyPlan y)
  have h2 : v = ∑ s, Pi s * u (y s) + β * v := by
    refine h.trans ?_
    rw [Finset.sum_congr rfl (fun s _ =>
      (show (u (overview_autarkyPlan y 0 fun _ => s) + β * v) * Pi s =
        Pi s * u (y s) + Pi s * (β * v) by simp only [overview_autarkyPlan]; ring)),
      Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul]
  have hne : 1 - β ≠ 0 := by linarith
  field_simp
  linarith

/-- LS, (1.4.7), p. 23: the promise-keeping constraint, `∑_s [u(c_s) + β w_s] Π_s = v`. -/
def overview_promiseKeeping (u : ℝ → ℝ) (Pi : S → ℝ) (β v : ℝ) (c w : S → ℝ) : Prop :=
  ∑ s, (u (c s) + β * w s) * Pi s = v

/-- LS, (1.4.11), p. 24: the participation constraints `u(c_s) + β w_s ≥ u(y_s) + β v_aut`. -/
def overview_participation (u : ℝ → ℝ) (β vaut : ℝ) (y c w : S → ℝ) : Prop :=
  ∀ s, u (y s) + β * vaut ≤ u (c s) + β * w s

/-- LS, (1.4.12), p. 24: the truth-telling constraints
`u(c_s) + β w_s ≥ u(y_s − y_τ + c_τ) + β w_τ`. -/
def overview_truthTelling (u : ℝ → ℝ) (β : ℝ) (y c w : S → ℝ) : Prop :=
  ∀ s τ, u (y s - y τ + c τ) + β * w τ ≤ u (c s) + β * w s

/-- LS, (1.4.10), p. 23: the planner's objective `∑_s [y_s − c_s + β P(w_s)] Π_s`. -/
def overview_plannerObjective (Pi : S → ℝ) (β : ℝ) (P : ℝ → ℝ) (y c w : S → ℝ) : ℝ :=
  ∑ s, (y s - c s + β * P (w s)) * Pi s

/-- LS, pp. 23–24: the autarky contract `c_s = y_s`, `w_s = v_aut` delivers `v_aut` (promise
keeping (1.4.7)), satisfies the participation constraints (1.4.11) and the truth-telling
constraints (1.4.12), and gives the planner `β P(v_aut)` in (1.4.10). -/
theorem overview_autarky_contract (u : ℝ → ℝ) (Pi : S → ℝ) (hP0 : ∀ s, 0 ≤ Pi s)
    (hP1 : ∑ s, Pi s = 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : S → ℝ) (P : ℝ → ℝ) :
    let vaut := overview_value u (fun _ => Pi) β Pi (overview_autarkyPlan y)
    overview_promiseKeeping u Pi β vaut y (fun _ => vaut) ∧
      overview_participation u β vaut y y (fun _ => vaut) ∧
      overview_truthTelling u β y y (fun _ => vaut) ∧
      overview_plannerObjective Pi β P y y (fun _ => vaut) = β * P vaut := by
  intro vaut
  refine ⟨?_, fun s => le_rfl, fun s τ => by simp, ?_⟩
  · have hv := overview_autarky_value u Pi hP0 hP1 β hβ0 hβ1 y
    unfold overview_promiseKeeping
    have hne : 1 - β ≠ 0 := by linarith
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hP1]
    rw [show vaut = (∑ s, Pi s * u (y s)) / (1 - β) from hv]
    rw [show ∑ s, u (y s) * Pi s = ∑ s, Pi s * u (y s) from
      Finset.sum_congr rfl fun s _ => mul_comm _ _]
    field_simp
    ring
  · unfold overview_plannerObjective
    simp only [sub_self, zero_add]
    rw [← Finset.mul_sum, hP1, mul_one]

omit [Fintype S] in
/-- LS, p. 24, the role of continuation values in (1.4.12): with `u` strictly increasing, if
the truth-telling constraints hold and continuation values do not depend on the report
(`w_s = w̄`), then the net transfer `c_s − y_s` is the same in every state — no insurance. -/
theorem overview_truthTelling_constant_w (u : ℝ → ℝ) (hu : StrictMono u) (β wbar : ℝ)
    (y c : S → ℝ) (h : overview_truthTelling u β y c (fun _ => wbar)) (s τ : S) :
    c s - y s = c τ - y τ := by
  have h1 := h s τ
  have h2 := h τ s
  simp only [add_le_add_iff_right] at h1 h2
  have e1 := hu.le_iff_le.mp h1
  have e2 := hu.le_iff_le.mp h2
  linarith

end LS.Overview

set_option linter.style.longLine false
#print axioms LS.Overview.eq_1_3_3_le_iff
#print axioms LS.Overview.eq_1_3_3_eq_iff
#print axioms LS.Overview.overview_quadratic_deriv
#print axioms LS.Overview.eq_1_3_4
#print axioms LS.Overview.eq_1_3_4_martingale
#print axioms LS.Overview.overview_supermartingale
#print axioms LS.Overview.overview_fn3_supermartingale
#print axioms LS.Overview.overview_marginal_utility_converges
#print axioms LS.Overview.overview_fn3_counterexample
#print axioms LS.Overview.overview_condExp_future
#print axioms LS.Overview.overview_budget_telescope
#print axioms LS.Overview.overview_boundary_tendsto
#print axioms LS.Overview.overview_human_wealth_tendsto
#print axioms LS.Overview.eq_1_3_5
#print axioms LS.Overview.eq_1_3_5_book
#print axioms LS.Overview.overview_certainty_equivalence
#print axioms LS.Overview.overview_ricardian
#print axioms LS.Overview.overview_idSystem
#print axioms LS.Overview.overview_eq_1_3_5_instance
#print axioms LS.Overview.eq_1_3_6
#print axioms LS.Overview.eq_1_3_6_sum
#print axioms LS.Overview.overview_fn6
#print axioms LS.Overview.eq_1_3_7
#print axioms LS.Overview.eq_1_3_7_constant
#print axioms LS.Overview.eq_1_3_7_instance
#print axioms LS.Overview.overview_ramseyW
#print axioms LS.Overview.overview_ramseyW_zero
#print axioms LS.Overview.overview_crs_marginal_product
#print axioms LS.Overview.eq_1_3_9
#print axioms LS.Overview.eq_1_3_11
#print axioms LS.Overview.overview_sqrt_utility_deriv
#print axioms LS.Overview.eq_1_3_9_counterexample
#print axioms LS.Overview.overview_tax_lowers_capital
#print axioms LS.Overview.overview_euler_limit
#print axioms LS.Overview.overview_chamley_judd
#print axioms LS.Overview.eq_1_3_14
#print axioms LS.Overview.eq_1_3_17
#print axioms LS.Overview.eq_1_3_18
#print axioms LS.Overview.overview_riskfree_price
#print axioms LS.Overview.eq_1_3_19
#print axioms LS.Overview.eq_1_3_19_tight
#print axioms LS.Overview.overview_assetPath
#print axioms LS.Overview.overview_assets_encode_history
#print axioms LS.Overview.overview_histDens
#print axioms LS.Overview.overview_periodValue
#print axioms LS.Overview.overview_value
#print axioms LS.Overview.overview_contPlan
#print axioms LS.Overview.overview_histDens_cons
#print axioms LS.Overview.overview_sum_hist_succ
#print axioms LS.Overview.overview_sum_hist_zero
#print axioms LS.Overview.overview_periodValue_zero
#print axioms LS.Overview.overview_periodValue_succ
#print axioms LS.Overview.eq_1_4_6_hasSum
#print axioms LS.Overview.overview_histDens_nonneg
#print axioms LS.Overview.overview_histDens_sum
#print axioms LS.Overview.overview_periodValue_bound
#print axioms LS.Overview.overview_value_hasSum
#print axioms LS.Overview.eq_1_4_6
#print axioms LS.Overview.eq_1_4_7
#print axioms LS.Overview.overview_autarkyPlan
#print axioms LS.Overview.overview_contPlan_autarky
#print axioms LS.Overview.overview_autarky_value
#print axioms LS.Overview.overview_promiseKeeping
#print axioms LS.Overview.overview_participation
#print axioms LS.Overview.overview_truthTelling
#print axioms LS.Overview.overview_plannerObjective
#print axioms LS.Overview.overview_autarky_contract
#print axioms LS.Overview.overview_truthTelling_constant_w
