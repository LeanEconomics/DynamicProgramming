import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Martingale.Basic
import StochasticDiscounting.AssetPricing
import StochasticDiscounting.PerronFrobenius
import AKMMAssetPrices.MehraPrescott
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathematicalPreliminaries.Blackwell
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import LSCompleteMarkets.Recursive
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Finite-state tools for Chapter 13

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Chapter 13, pp. 503–548.
Finite-state tools used throughout the chapter.

* `apb_E`, `apb_cov` and `apb_E_mul_eq_add_cov`: the formula `E xz = Ex Ez + cov(x, z)` of
  p. 506, for a probability vector on a finite state space.
* `apb_nonneg_of_le_mulVec`: if `x ≥ βPx` for a stochastic `P` and `0 ≤ β < 1`, then `x ≥ 0`
  (the comparison principle behind the ordering of the prices in Appendix A).
* `apb_abs_pow_mulVec_le`: `|((βP)ᵏv)(s)| ≤ βᵏ max|v|` for stochastic `P` (the vanishing of the
  bubble term in finite-state models).
* `apb_exists_unique_fixed`: an operator on `ℝ^X` (`X` finite) that shrinks sup-distances by
  `κ < 1` has a unique fixed point, and the successive approximations converge to it from any
  starting point (used for the Harrison–Kreps operator (13.A.3) and the option Bellman
  equations of Exercises 13.1 and 13.3).
* `apb_jensen_inv`: Jensen's inequality `E(y)E(y⁻¹) > 1` for a nondegenerate positive `y`, in
  the form used for (13.9.15)–(13.9.16), via the identity
  `E(y)E(y⁻¹) − 1 = ½ ΣᵢΣⱼ qᵢqⱼ (yᵢ − yⱼ)² / (yᵢyⱼ)`.
-/

namespace LS.AssetPricingTheory

open Filter Topology

variable {S : Type*} [Fintype S]

/-- The expectation `E f = Σₛ pr(s) f(s)` under the probability vector `pr`. -/
def apb_E (pr f : S → ℝ) : ℝ := ∑ s, pr s * f s

/-- The covariance `cov(x, z) = E (x − Ex)(z − Ez)` (LS, p. 506). -/
def apb_cov (pr x z : S → ℝ) : ℝ := apb_E pr fun s => (x s - apb_E pr x) * (z s - apb_E pr z)

/-- LS, pp. 506–507: for any two random variables, `E xz = Ex Ez + cov(x, z)`. -/
theorem apb_E_mul_eq_add_cov {pr : S → ℝ} (hpr : ∑ s, pr s = 1) (x z : S → ℝ) :
    apb_E pr (fun s => x s * z s) = apb_E pr x * apb_E pr z + apb_cov pr x z := by
  unfold apb_cov apb_E
  have e : ∀ s, pr s * ((x s - ∑ s, pr s * x s) * (z s - ∑ s, pr s * z s)) =
      pr s * (x s * z s) - (∑ s, pr s * z s) * (pr s * x s) - (∑ s, pr s * x s) * (pr s * z s)
        + (∑ s, pr s * x s) * (∑ s, pr s * z s) * pr s := fun s => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hpr]
  ring

/-- The covariance with a constant is zero. -/
theorem apb_cov_const_left {pr : S → ℝ} (hpr : ∑ s, pr s = 1) (a : ℝ) (z : S → ℝ) :
    apb_cov pr (fun _ => a) z = 0 := by
  unfold apb_cov apb_E
  simp [← Finset.sum_mul, hpr]

/-- The covariance with a constant is zero. -/
theorem apb_cov_const_right {pr : S → ℝ} (hpr : ∑ s, pr s = 1) (x : S → ℝ) (a : ℝ) :
    apb_cov pr x (fun _ => a) = 0 := by
  unfold apb_cov apb_E
  simp [← Finset.sum_mul, hpr]

/-- Under a degenerate distribution (no uncertainty) every covariance is zero. -/
theorem apb_cov_degenerate [DecidableEq S] (s₀ : S) (x z : S → ℝ) :
    apb_cov (fun s => if s = s₀ then 1 else 0) x z = 0 := by
  unfold apb_cov apb_E
  simp

/-- If `x ≥ βPx` componentwise, with `P ≥ 0` having unit row sums and `0 ≤ β < 1`, then
`x ≥ 0`. -/
theorem apb_nonneg_of_le_mulVec {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x : S → ℝ}
    (hx : ∀ s, β * ∑ s', P s s' * x s' ≤ x s) (s : S) : 0 ≤ x s := by
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ x ⟨s, Finset.mem_univ s⟩
  have h1 : β * x m ≤ x m := by
    calc β * x m = β * ∑ s', P m s' * x m := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ β * ∑ s', P m s' * x s' :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ =>
            mul_le_mul_of_nonneg_left (hm s' (Finset.mem_univ _)) (hP m s')) hβ0
      _ ≤ x m := hx m
  have h2 : 0 ≤ x m := by nlinarith
  exact h2.trans (hm s (Finset.mem_univ s))

/-- `|((βP)ᵏ v)(s)| ≤ βᵏ M` when `P ≥ 0` has unit row sums, `β ≥ 0` and `|v| ≤ M`. -/
theorem apb_abs_pow_mulVec_le [DecidableEq S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) {v : S → ℝ} {M : ℝ}
    (hv : ∀ s, |v s| ≤ M) (k : ℕ) (s : S) : |((β • P) ^ k).mulVec v s| ≤ β ^ k * M := by
  induction k generalizing s with
  | zero => simpa using hv s
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    calc |∑ s', β * P s s' * ((β • P) ^ k).mulVec v s'|
        ≤ ∑ s', β * P s s' * (β ^ k * M) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg hβ0 (hP s s'))]
          exact mul_le_mul_of_nonneg_left (ih s') (mul_nonneg hβ0 (hP s s'))
      _ = β ^ (k + 1) * M := by
          simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
          ring

/-- `((βP)ᵏ v)(s) → 0` as `k → ∞` when `P ≥ 0` has unit row sums and `0 ≤ β < 1`: in a finite
state space every price vector is bounded, so the remainder term of the iterated Euler equation
vanishes. -/
theorem apb_tendsto_pow_mulVec [DecidableEq S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (v : S → ℝ) (s : S) :
    Tendsto (fun k => ((β • P) ^ k).mulVec v s) atTop (𝓝 0) := by
  set M := ∑ s', |v s'|
  have hv : ∀ s, |v s| ≤ M := fun s =>
    Finset.single_le_sum (f := fun s' => |v s'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  have hg : Tendsto (fun k => β ^ k * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const M
  refine squeeze_zero_norm (fun k => ?_) hg
  rw [Real.norm_eq_abs]
  exact apb_abs_pow_mulVec_le hP hsum hβ0 hv k s

omit [Fintype S] in
/-- A sup-distance contraction on `ℝ^X` (`X` finite, nonempty): if `|T f − T g| ≤ κD` whenever
`|f − g| ≤ D`, with `0 ≤ κ < 1`, then `T` has a unique fixed point and the successive
approximations `Tⁿ f₀` converge to it from every `f₀`. -/
theorem apb_exists_unique_fixed [Finite S] [Nonempty S] {T : (S → ℝ) → (S → ℝ)} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hT : ∀ f g : S → ℝ, ∀ D, (∀ s, |f s - g s| ≤ D) → ∀ s, |T f s - T g s| ≤ κ * D) :
    ∃ p, T p = p ∧ (∀ q, T q = q → q = p) ∧ ∀ f₀, Tendsto (fun n => T^[n] f₀) atTop (𝓝 p) := by
  have := Fintype.ofFinite S
  have hlip : LipschitzWith ⟨κ, hκ0⟩ T := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    have hfg : ∀ s, |f s - g s| ≤ dist f g := fun s => by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist f g s
    refine (dist_pi_le_iff (mul_nonneg hκ0 dist_nonneg)).2 fun s => ?_
    rw [Real.dist_eq]
    exact hT f g _ hfg s
  have hc : ContractingWith ⟨κ, hκ0⟩ T := ⟨by
    change (⟨κ, hκ0⟩ : NNReal) < 1
    exact_mod_cast hκ1, hlip⟩
  refine ⟨ContractingWith.fixedPoint T hc, hc.fixedPoint_isFixedPt, fun q hq => ?_, fun f₀ =>
    hc.tendsto_iterate_fixedPoint f₀⟩
  exact hc.fixedPoint_unique hq

/-- The identity behind Jensen's inequality for `y ↦ 1/y`:
`E(y)E(y⁻¹) − 1 = ½ ΣᵢΣⱼ qᵢqⱼ (yᵢ − yⱼ)²/(yᵢyⱼ)` for a probability vector `q` and `y > 0`. -/
theorem apb_jensen_inv_identity {q y : S → ℝ} (hq : ∑ s, q s = 1) (hy : ∀ s, 0 < y s) :
    apb_E q y * apb_E q (fun s => 1 / y s) - 1 =
      (∑ i, ∑ j, q i * q j * (y i - y j) ^ 2 / (y i * y j)) / 2 := by
  unfold apb_E
  have e : ∀ i j, q i * q j * (y i - y j) ^ 2 / (y i * y j) =
      q i * y i * (q j * (1 / y j)) + q j * y j * (q i * (1 / y i)) - 2 * (q i * q j) := by
    intro i j
    have := (hy i).ne'
    have := (hy j).ne'
    field_simp
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hq]
  ring

/-- Jensen's inequality (LS, p. 523): `E(y⁻¹) > [E(y)]⁻¹`, i.e. `E(y)E(y⁻¹) > 1`, for a positive
random variable `y` taking two different values with positive probability. -/
theorem apb_jensen_inv {q y : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) (hq : ∑ s, q s = 1)
    (hy : ∀ s, 0 < y s) {i₀ j₀ : S} (hi : 0 < q i₀) (hj : 0 < q j₀) (hij : y i₀ ≠ y j₀) :
    1 < apb_E q y * apb_E q (fun s => 1 / y s) := by
  have hterm : ∀ i j, 0 ≤ q i * q j * (y i - y j) ^ 2 / (y i * y j) := fun i j =>
    div_nonneg (mul_nonneg (mul_nonneg (hq0 i) (hq0 j)) (sq_nonneg _))
      (mul_pos (hy i) (hy j)).le
  have hpos : 0 < q i₀ * q j₀ * (y i₀ - y j₀) ^ 2 / (y i₀ * y j₀) :=
    div_pos (mul_pos (mul_pos hi hj) (pow_pos (abs_pos.2 (sub_ne_zero.2 hij)) 2 |>.trans_eq
      (sq_abs _))) (mul_pos (hy i₀) (hy j₀))
  have hrow : 0 < ∑ j, q i₀ * q j * (y i₀ - y j) ^ 2 / (y i₀ * y j) :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hterm i₀ j) (Finset.mem_univ j₀))
  have hall : 0 < ∑ i, ∑ j, q i * q j * (y i - y j) ^ 2 / (y i * y j) :=
    lt_of_lt_of_le hrow (Finset.single_le_sum (f := fun i => ∑ j, q i * q j * (y i - y j) ^ 2 /
      (y i * y j)) (fun i _ => Finset.sum_nonneg fun j _ => hterm i j) (Finset.mem_univ i₀))
  have := apb_jensen_inv_identity hq hy
  linarith

/-- The weak form `E(y)E(y⁻¹) ≥ 1` for every positive `y`. -/
theorem apb_jensen_inv_le {q y : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) (hq : ∑ s, q s = 1)
    (hy : ∀ s, 0 < y s) : 1 ≤ apb_E q y * apb_E q (fun s => 1 / y s) := by
  have := apb_jensen_inv_identity hq hy
  have : 0 ≤ ∑ i, ∑ j, q i * q j * (y i - y j) ^ 2 / (y i * y j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (mul_nonneg (hq0 i) (hq0 j)) (sq_nonneg _))
        (mul_pos (hy i) (hy j)).le
  linarith

end LS.AssetPricingTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Euler equations and martingale theories of consumption and stock prices

Ljungqvist and Sargent, §§13.2–13.3, pp. 504–507.

* (13.2.4)–(13.2.5) (`eq_13_2_4`, `eq_13_2_5`): the household chooses bond and equity holdings
  `L, N` to maximise `u(A − R⁻¹L − pN) + β Σ_{s'} π(s') V_{s'}(L + (p' + y')N)` over the finite
  set of next-period states; at an interior maximum, with the envelope condition
  `V'_{s'} = u'(c_{t+1}(s'))` (Benveniste–Scheinkman), the two first-order conditions are the
  Euler equations `u'(c)R⁻¹ = βEu'(c')` and `u'(c)p = βE(y' + p')u'(c')`.
* (13.3.1) (`eq_13_3_1`, `eq_13_3_1_crra`): Hall's martingale `Eu'(c') = (βR)⁻¹u'(c)`, and its
  CRRA form `(βR)⁻¹ = E(c'/c)^{−γ}`.
* (13.3.2) (`eq_13_3_2`): the risk adjustment of the stock-price Euler equation by the
  covariance of `y' + p'` with `u'(c')/u'(c)`; (13.3.3) (`eq_13_3_3`): under risk neutrality
  `p = βE(y' + p')`.
* (13.3.4) (`eq_13_3_4`): on a filtered probability space, given one solution `f` of
  `pₜ = βEₜ(yₜ₊₁ + pₜ₊₁)`, an adapted integrable `p` solves the same equation iff
  `ξₜ = βᵗ(pₜ − fₜ)` is a martingale, i.e. `pₜ = fₜ + ξₜβ^{−t}` with `ξ` a martingale. With
  `f` the expected discounted dividends this is the class of solutions (13.3.4).
* `eu_bubble_solves`, `eu_bubble_violates_tvc`: a deterministic instance, the bubble
  `pₜ = βy/(1 − β) + ξβ^{−t}` with a constant (hence martingale) `ξ ≠ 0`, solves (13.3.3) but
  violates the transversality condition (13.2.7) with `N = 1` and constant marginal utility.

The transversality conditions (13.2.6)–(13.2.7) are not proved necessary (the text states them
with a reference to Benveniste–Scheinkman and Brock); they are used as hypotheses where the
text uses them.
-/

namespace LS.AssetPricingTheory

open Filter Topology MeasureTheory

variable {S : Type*} [Fintype S]

/-- The household's objective in (13.2.1)–(13.2.3), one period ahead: consumption
`A − R⁻¹L − pN` today and next-period wealth `L + (p'(s') + y'(s'))N`, valued by `V_{s'}`. -/
noncomputable def eu_obj (u : ℝ → ℝ) (V : S → ℝ → ℝ) (pr p' y' : S → ℝ) (β A Rinv p L N : ℝ) :
    ℝ :=
  u (A - Rinv * L - p * N) + β * ∑ s, pr s * V s (L + (p' s + y' s) * N)

/-- LS, (13.2.4), p. 505: at an interior optimum for the bond holding `L`, with `u'(c) = du`
and the envelope condition `V'_{s'}(A'(s')) = u'(c'(s')) = du' s'`,
`u'(c)R⁻¹ = βE u'(c')`. -/
theorem eq_13_2_4 {u : ℝ → ℝ} {V : S → ℝ → ℝ} {pr p' y' du' : S → ℝ} {β A Rinv p L N du : ℝ}
    (hu : HasDerivAt u du (A - Rinv * L - p * N))
    (hV : ∀ s, HasDerivAt (V s) (du' s) (L + (p' s + y' s) * N))
    (hmax : IsLocalMax (fun L' => eu_obj u V pr p' y' β A Rinv p L' N) L) :
    du * Rinv = β * ∑ s, pr s * du' s := by
  have h1 : HasDerivAt (fun L' => A - Rinv * L' - p * N) (-Rinv) L := by
    simpa using ((hasDerivAt_id L).const_mul Rinv).const_sub A |>.sub_const (p * N)
  have h2 : ∀ s ∈ Finset.univ, HasDerivAt (fun L' => pr s * V s (L' + (p' s + y' s) * N))
      (pr s * du' s) L := fun s _ => by
    have := (hV s).comp L ((hasDerivAt_id L).add_const ((p' s + y' s) * N))
    simpa using this.const_mul (pr s)
  have hd : HasDerivAt (fun L' => eu_obj u V pr p' y' β A Rinv p L' N)
      (du * -Rinv + β * ∑ s, pr s * du' s) L := by
    exact (hu.comp L h1).add ((HasDerivAt.fun_sum h2).const_mul β)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, (13.2.5), p. 505: at an interior optimum for the equity holding `N`,
`u'(c)p = βE(y' + p')u'(c')`. -/
theorem eq_13_2_5 {u : ℝ → ℝ} {V : S → ℝ → ℝ} {pr p' y' du' : S → ℝ} {β A Rinv p L N du : ℝ}
    (hu : HasDerivAt u du (A - Rinv * L - p * N))
    (hV : ∀ s, HasDerivAt (V s) (du' s) (L + (p' s + y' s) * N))
    (hmax : IsLocalMax (fun N' => eu_obj u V pr p' y' β A Rinv p L N') N) :
    du * p = β * ∑ s, pr s * ((y' s + p' s) * du' s) := by
  have h1 : HasDerivAt (fun N' => A - Rinv * L - p * N') (-p) N := by
    simpa using ((hasDerivAt_id N).const_mul p).const_sub (A - Rinv * L)
  have h2 : ∀ s ∈ Finset.univ, HasDerivAt (fun N' => pr s * V s (L + (p' s + y' s) * N'))
      (pr s * ((y' s + p' s) * du' s)) N := fun s _ => by
    have := (hV s).comp N (((hasDerivAt_id N).const_mul (p' s + y' s)).const_add L)
    exact (this.const_mul (pr s)).congr_deriv (by ring)
  have hd : HasDerivAt (fun N' => eu_obj u V pr p' y' β A Rinv p L N')
      (du * -p + β * ∑ s, pr s * ((y' s + p' s) * du' s)) N := by
    exact (hu.comp N h1).add ((HasDerivAt.fun_sum h2).const_mul β)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, (13.3.1), p. 506 (Hall): with a constant gross rate `R`, (13.2.4) becomes
`E u'(c') = (βR)⁻¹ u'(c)`. -/
theorem eq_13_3_1 {pr du' : S → ℝ} {β R du : ℝ} (hβ : β ≠ 0) (hR : R ≠ 0)
    (h : du * R⁻¹ = β * ∑ s, pr s * du' s) :
    apb_E pr du' = (β * R)⁻¹ * du := by
  unfold apb_E
  field_simp
  field_simp at h
  linarith

/-- LS, p. 506: with CRRA utility, `u'(c) = c^{−γ}`, Hall's equation (13.3.1) reads
`(βR)⁻¹ = E(c'/c)^{−γ}`. -/
theorem eq_13_3_1_crra {pr c' : S → ℝ} {β R c γ : ℝ} (hβ : β ≠ 0) (hR : R ≠ 0) (hc : 0 < c)
    (hc' : ∀ s, 0 < c' s)
    (h : c ^ (-γ) * R⁻¹ = β * ∑ s, pr s * c' s ^ (-γ)) :
    (β * R)⁻¹ = apb_E pr fun s => (c' s / c) ^ (-γ) := by
  have h1 := eq_13_3_1 (du' := fun s => c' s ^ (-γ)) hβ hR h
  have hcpos : 0 < c ^ (-γ) := Real.rpow_pos_of_pos hc _
  have e : (apb_E pr fun s => (c' s / c) ^ (-γ)) = apb_E pr (fun s => c' s ^ (-γ)) / c ^ (-γ) := by
    unfold apb_E
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only
    rw [Real.div_rpow (hc' s).le hc.le, mul_div_assoc]
  rw [e, h1]
  field_simp

/-- LS, (13.3.2), p. 507: the Euler equation `p = βE(y' + p')m` with `m = u'(c')/u'(c)` is
`p = βE(y' + p')Em + β cov(y' + p', m)`. -/
theorem eq_13_3_2 {pr x m : S → ℝ} (hpr : ∑ s, pr s = 1) {β p : ℝ}
    (h : p = β * apb_E pr (fun s => x s * m s)) :
    β * apb_E pr x * apb_E pr m + β * apb_cov pr x m = p := by
  rw [h, apb_E_mul_eq_add_cov hpr]
  ring

/-- LS, (13.3.3), p. 507: under risk neutrality (`u'` constant, so `m = 1`), (13.3.2) gives
`p = βE(y' + p')`. -/
theorem eq_13_3_3 {pr x : S → ℝ} (hpr : ∑ s, pr s = 1) {β p : ℝ}
    (h : p = β * apb_E pr (fun s => x s * 1)) : p = β * apb_E pr x := by
  have := eq_13_3_2 (m := fun _ => 1) hpr h
  rw [apb_cov_const_right hpr] at this
  have hE : apb_E pr (fun _ => (1 : ℝ)) = 1 := by simp [apb_E, hpr]
  rw [hE] at this
  linarith

/-- The expectational difference equation (13.3.3) on a filtered probability space:
`pₜ = β Eₜ(yₜ₊₁ + pₜ₊₁)` almost surely, for every `t`. -/
def eu_Solves {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m₀)
    (β : ℝ) (y p : ℕ → Ω → ℝ) : Prop :=
  ∀ t, p t =ᵐ[μ] β • μ[y (t + 1) + p (t + 1) | ℱ t]

/-- LS, (13.3.4), p. 507: given a solution `f` of (13.3.3) (for example the expected discounted
dividend stream), an adapted integrable process `p` solves (13.3.3) iff
`ξₜ = βᵗ(pₜ − fₜ)` is a martingale; that is, the solutions are exactly `pₜ = fₜ + ξₜ(1/β)ᵗ` with
`Eₜξₜ₊₁ = ξₜ`. -/
theorem eq_13_3_4 {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {β : ℝ} (hβ : 0 < β) {y p f : ℕ → Ω → ℝ}
    (hy : ∀ t, Integrable (y t) μ) (hp : ∀ t, Integrable (p t) μ) (hf : ∀ t, Integrable (f t) μ)
    (hpa : StronglyAdapted ℱ p) (hfa : StronglyAdapted ℱ f) (hfs : eu_Solves μ ℱ β y f) :
    eu_Solves μ ℱ β y p ↔ Martingale (fun t => (β ^ t) • (p t - f t)) ℱ μ := by
  -- the key one-step identity for the conditional expectation of `ξₜ₊₁`
  have key : ∀ t, μ[(β ^ (t + 1)) • (p (t + 1) - f (t + 1)) | ℱ t] =ᵐ[μ]
      (β ^ t) • (β • μ[p (t + 1) | ℱ t] - β • μ[f (t + 1) | ℱ t]) := fun t => by
    filter_upwards [condExp_smul (μ := μ) (β ^ (t + 1)) (p (t + 1) - f (t + 1)) (ℱ t),
      condExp_sub (hp (t + 1)) (hf (t + 1)) (ℱ t)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsplit : ∀ (g : ℕ → Ω → ℝ), (∀ t, Integrable (g t) μ) → ∀ t,
      μ[y (t + 1) + g (t + 1) | ℱ t] =ᵐ[μ] μ[y (t + 1) | ℱ t] + μ[g (t + 1) | ℱ t] :=
    fun g hg t => condExp_add (hy (t + 1)) (hg (t + 1)) (ℱ t)
  have hadp : StronglyAdapted ℱ (fun t => (β ^ t) • (p t - f t)) := fun t =>
    ((hpa t).sub (hfa t)).const_smul _
  constructor
  · intro hps
    refine martingale_nat hadp (fun t => ((hp t).sub (hf t)).smul _) fun t => ?_
    filter_upwards [key t, hps t, hfs t, hsplit p hp t, hsplit f hf t] with ω hk h1 h2 h3 h4
    rw [hk]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.add_apply] at h1 h2 h3 h4 ⊢
    rw [h3] at h1
    rw [h4] at h2
    rw [h1, h2]
    ring
  · intro hm t
    have hmt := (hm.2 t (t + 1) (Nat.le_succ t)).symm
    filter_upwards [key t, hmt, hfs t, hsplit p hp t, hsplit f hf t] with ω hk h1 h2 h3 h4
    rw [hk] at h1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.add_apply] at h1 h2 h3 h4 ⊢
    rw [h3]
    rw [h4] at h2
    have hβt : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
    have h5 : p t ω - f t ω = β * (μ[p (t + 1)|ℱ t]) ω - β * (μ[f (t + 1)|ℱ t]) ω :=
      mul_left_cancel₀ hβt (by rw [h1])
    linarith

/-- LS, (13.3.4), p. 507, a deterministic instance: with a constant dividend `y` and a
constant `ξ` (a martingale), `pₜ = βy/(1 − β) + ξβ^{−t}` solves `pₜ = β(y + pₜ₊₁)`. -/
theorem eu_bubble_solves {β y ξ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (t : ℕ) :
    β * y / (1 - β) + ξ * (β ^ t)⁻¹ = β * (y + (β * y / (1 - β) + ξ * (β ^ (t + 1))⁻¹)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : β ^ t ≠ 0 := pow_ne_zero _ hβ0.ne'
  rw [pow_succ]
  field_simp
  ring

/-- LS, (13.2.7) and p. 507: the bubble of `eu_bubble_solves` is ruled out by the
transversality condition: with `u'` constant and `N = 1`, `βᵏpₜ₊ₖ → ξβ^{−t} ≠ 0`. -/
theorem eu_bubble_violates_tvc {β y ξ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hξ : ξ ≠ 0) (t : ℕ) :
    Tendsto (fun k : ℕ => β ^ k * (β * y / (1 - β) + ξ * (β ^ (t + k))⁻¹)) atTop
      (𝓝 (ξ * (β ^ t)⁻¹)) ∧ ξ * (β ^ t)⁻¹ ≠ 0 := by
  refine ⟨?_, mul_ne_zero hξ (inv_ne_zero (pow_ne_zero _ hβ0.ne'))⟩
  have e : ∀ k : ℕ, β ^ k * (β * y / (1 - β) + ξ * (β ^ (t + k))⁻¹) =
      β ^ k * (β * y / (1 - β)) + ξ * (β ^ t)⁻¹ := fun k => by
    have : β ^ k ≠ 0 := pow_ne_zero _ hβ0.ne'
    rw [pow_add]
    field_simp
  simp only [e]
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (β * y / (1 - β))).add_const
    (ξ * (β ^ t)⁻¹)
  simpa using this

end LS.AssetPricingTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The equivalent martingale measure

Ljungqvist and Sargent, §13.4, pp. 508–510 (with fns. 7–9).

The state follows a finite Markov chain with transition matrix `π(s'|s)` (here `P s s'`), and
`mu s = u'(cⁱ(s)) > 0` is agent `i`'s marginal utility.

* (13.4.4) `emm_Rinv`: `R⁻¹(s) = β Σ_{s'} u'(c(s'))/u'(c(s)) π(s'|s)`, positive
  (`emm_Rinv_pos`).
* (13.4.5a) `emm_twist`: `π̃(s'|s) = R(s)βu'(c(s'))/u'(c(s)) π(s'|s)` is a transition matrix
  (`eq_13_4_5a`) equivalent to `π` (`emm_twist_pos_iff`); (13.4.5b) for two steps
  (`eq_13_4_5b`).
* (13.4.1)–(13.4.3), (13.4.9): `β Σ u'(c')/u'(c) a' π = R⁻¹ Ẽ a'` (`eq_13_4_2`), hence the
  pricing recursion in either form, and `Ẽ[a(s')|s] = R(s)[a(s) − d(s)]` (`eq_13_4_9`).
* (13.4.6), (13.4.8): `emm_disc k g` is the twisted expectation of `g(s_{t+k})` discounted by the
  `k` one-period risk-free rates along the path, defined by the law of iterated expectations.
  The price of a claim to `d(s_T)` is `a_t = emm_disc (T − t) d` (`eq_13_4_6`), and the
  interest-adjusted price is a `π̃`-martingale, `a_t = emm_disc j a_{t+j}` (`eq_13_4_8`).
* (13.4.10): the European call price is `Y_t = emm_disc (T − t) (a_T − K)⁺` (`eq_13_4_10`): it
  is discounted by the `T − t` factors `R_t ⋯ R_{T−1}`, not the `T` factors
  `R_t ⋯ R_{t+T−1}` printed (`eq_13_4_10_printed_counterexample`).
* Fn. 9: the likelihood ratio `L(sᵗ) = π̃ᵗ(sᵗ)/πᵗ(sᵗ)` is a `π`-martingale
  (`fn9_one_step`, `fn9_martingale`).
-/

namespace LS.AssetPricingTheory

variable {S : Type*} [Fintype S]

/-- LS, (13.4.4), p. 508: the reciprocal of the gross risk-free rate,
`R⁻¹(s) = β Σ_{s'} u'(c(s'))/u'(c(s)) π(s'|s)`. -/
noncomputable def emm_Rinv (P : S → S → ℝ) (mu : S → ℝ) (β : ℝ) (s : S) : ℝ :=
  β * ∑ s', mu s' / mu s * P s s'

/-- LS, (13.4.5a), p. 508: the twisted transition density
`π̃(s'|s) = R(s) β u'(c(s'))/u'(c(s)) π(s'|s)`. -/
noncomputable def emm_twist (P : S → S → ℝ) (mu : S → ℝ) (β : ℝ) (s s' : S) : ℝ :=
  (emm_Rinv P mu β s)⁻¹ * (β * (mu s' / mu s) * P s s')

/-- LS, (13.4.4), p. 508: `R⁻¹(s) > 0` when `β > 0`, `u' > 0` and `π(·|s)` is a distribution. -/
theorem emm_Rinv_pos {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) (s : S) : 0 < emm_Rinv P mu β s := by
  obtain ⟨s', hs'⟩ : ∃ s', 0 < P s s' := by
    by_contra h
    push Not at h
    have : ∑ s', P s s' = 0 := Finset.sum_eq_zero fun s' _ => le_antisymm (h s') (hP s s')
    rw [hsum] at this
    exact one_ne_zero this
  refine mul_pos hβ (lt_of_lt_of_le (mul_pos (div_pos (hmu s') (hmu s)) hs') ?_)
  exact Finset.single_le_sum (f := fun s' => mu s' / mu s * P s s')
    (fun t _ => mul_nonneg (div_pos (hmu t) (hmu s)).le (hP s t)) (Finset.mem_univ s')

/-- LS, (13.4.5a) and p. 508: `π̃(·|s)` is a probability distribution: `π̃ ≥ 0` and
`Σ_{s'} π̃(s'|s) = 1`. -/
theorem eq_13_4_5a {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) :
    (∀ s s', 0 ≤ emm_twist P mu β s s') ∧ ∀ s, ∑ s', emm_twist P mu β s s' = 1 := by
  refine ⟨fun s s' => mul_nonneg (inv_nonneg.2 (emm_Rinv_pos hP hsum hmu hβ s).le)
    (mul_nonneg (mul_nonneg hβ.le (div_pos (hmu s') (hmu s)).le) (hP s s')), fun s => ?_⟩
  have hR := (emm_Rinv_pos hP hsum hmu hβ s).ne'
  unfold emm_twist
  rw [← Finset.mul_sum]
  have : ∑ s', β * (mu s' / mu s) * P s s' = emm_Rinv P mu β s := by
    unfold emm_Rinv
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [this, inv_mul_cancel₀ hR]

/-- LS, p. 509: `π̃` and `π` are equivalent: `π̃(s'|s) > 0` iff `π(s'|s) > 0` (because
`u' > 0`). -/
theorem emm_twist_pos_iff {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β)
    (s s' : S) : 0 < emm_twist P mu β s s' ↔ 0 < P s s' := by
  have hk : 0 < (emm_Rinv P mu β s)⁻¹ * (β * (mu s' / mu s)) :=
    mul_pos (inv_pos.2 (emm_Rinv_pos hP hsum hmu hβ s)) (mul_pos hβ (div_pos (hmu s') (hmu s)))
  unfold emm_twist
  rw [← mul_assoc]
  exact ⟨fun h => pos_of_mul_pos_right h hk.le, fun h => mul_pos hk h⟩

/-- LS, (13.4.5b), p. 509: the two-step twisted density
`π̃(s₂|s₁)π̃(s₁|s) = R(s)R(s₁)β² u'(c(s₂))/u'(c(s)) π(s₂|s₁)π(s₁|s)`. -/
theorem eq_13_4_5b (P : S → S → ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (β : ℝ) (s s₁ s₂ : S) :
    emm_twist P mu β s s₁ * emm_twist P mu β s₁ s₂ =
      (emm_Rinv P mu β s)⁻¹ * (emm_Rinv P mu β s₁)⁻¹ * β ^ 2 * (mu s₂ / mu s) * P s₁ s₂ *
        P s s₁ := by
  have := (hmu s₁).ne'
  have := (hmu s).ne'
  unfold emm_twist
  field_simp

/-- LS, (13.4.1)–(13.4.3), p. 508: the risk adjustment is absorbed by the twisted measure,
`β Σ u'(c(s'))/u'(c(s)) a(s') π(s'|s) = R⁻¹(s) Σ a(s') π̃(s'|s)`. -/
theorem eq_13_4_2 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) (a : S → ℝ) (s : S) :
    β * ∑ s', mu s' / mu s * a s' * P s s' =
      emm_Rinv P mu β s * ∑ s', a s' * emm_twist P mu β s s' := by
  have hR := (emm_Rinv_pos hP hsum hmu hβ s).ne'
  unfold emm_twist
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  field_simp

/-- LS, (13.4.1) ⇔ (13.4.3), p. 508: the cum-dividend price recursion
`a(s) = d(s) + β Σ u'(c')/u'(c) a(s') π(s'|s)` holds iff `a(s) = d(s) + R⁻¹(s) Ẽ a(s')`. -/
theorem eq_13_4_3 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) (a a' d : S → ℝ) (s : S) :
    a s = d s + β * ∑ s', mu s' / mu s * a' s' * P s s' ↔
      a s = d s + emm_Rinv P mu β s * ∑ s', a' s' * emm_twist P mu β s s' := by
  rw [eq_13_4_2 hP hsum hmu hβ]

/-- LS, (13.4.9), p. 510: `Ẽ[a(s')|s] = R(s)[a(s) − d(s)]`. -/
theorem eq_13_4_9 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) {a d : S → ℝ} {s : S}
    (h : a s = d s + β * ∑ s', mu s' / mu s * a s' * P s s') :
    ∑ s', a s' * emm_twist P mu β s s' = (emm_Rinv P mu β s)⁻¹ * (a s - d s) := by
  have hR := (emm_Rinv_pos hP hsum hmu hβ s).ne'
  rw [(eq_13_4_3 hP hsum hmu hβ a a d s).1 h]
  field_simp
  ring

/-- LS, (13.4.6), p. 509: the `k`-step twisted expectation discounted at the one-period
risk-free rates along the path, `Ẽ_t[R_t⁻¹ R_{t+1}⁻¹ ⋯ R_{t+k−1}⁻¹ g(s_{t+k})]`, defined by the
law of iterated expectations. -/
noncomputable def emm_disc (P : S → S → ℝ) (mu : S → ℝ) (β : ℝ) : ℕ → (S → ℝ) → S → ℝ
  | 0, g => g
  | k + 1, g => fun s => emm_Rinv P mu β s * ∑ s', emm_disc P mu β k g s' * emm_twist P mu β s s'

/-- LS, (13.4.6a)–(13.4.6c), p. 509: if `a_T = d` and `a_t` satisfies (13.4.1) with no dividend
before `T`, then `a_t = Ẽ_t[R_t⁻¹ ⋯ R_{T−1}⁻¹ d(s_T)]`, a product of `T − t` factors. -/
theorem eq_13_4_6 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) {T : ℕ} {a : ℕ → S → ℝ}
    {d : S → ℝ} (hT : a T = d)
    (ha : ∀ t < T, ∀ s, a t s = β * ∑ s', mu s' / mu s * a (t + 1) s' * P s s') :
    ∀ t ≤ T, a t = emm_disc P mu β (T - t) d := by
  intro t ht
  induction h : T - t generalizing t with
  | zero =>
    have : t = T := by omega
    rw [this, hT]
    rfl
  | succ k ih =>
    have hlt : t < T := by omega
    have := ih (t + 1) (by omega) (by omega)
    funext s
    rw [ha t hlt s, eq_13_4_2 hP hsum hmu hβ, this]
    rfl

/-- LS, (13.4.7)–(13.4.8), p. 510: the interest-adjusted price is a martingale under `π̃`:
`a_t = Ẽ_t[a_{t+j}/(R_t ⋯ R_{t+j−1})]` for `t + j ≤ T`. -/
theorem eq_13_4_8 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) {T : ℕ} {a : ℕ → S → ℝ}
    (ha : ∀ t < T, ∀ s, a t s = β * ∑ s', mu s' / mu s * a (t + 1) s' * P s s') :
    ∀ t j, t + j ≤ T → a t = emm_disc P mu β j (a (t + j)) := by
  intro t j htj
  have := eq_13_4_6 hP hsum hmu hβ (T := t + j) (a := a) (d := a (t + j)) rfl
    (fun t' ht' s => ha t' (by omega) s) t (by omega)
  rwa [Nat.add_sub_cancel_left] at this

/-- LS, (13.4.10), p. 510: the European call on the claim to `a_T`, struck at `K` and priced by
(13.4.1) (`Y_T = (a_T − K)⁺`, `Y_t = βE_t[u'(c')/u'(c) Y_{t+1}]`), has price
`Y_t = Ẽ_t[(a_T − K)⁺/(R_t ⋯ R_{T−1})]`. -/
theorem eq_13_4_10 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) {T : ℕ} {aT : S → ℝ} {K : ℝ}
    {Y : ℕ → S → ℝ} (hT : Y T = fun s => max (aT s - K) 0)
    (hY : ∀ t < T, ∀ s, Y t s = β * ∑ s', mu s' / mu s * Y (t + 1) s' * P s s') :
    ∀ t ≤ T, Y t = emm_disc P mu β (T - t) fun s => max (aT s - K) 0 :=
  eq_13_4_6 hP hsum hmu hβ hT hY

/-- LS, (13.4.10), p. 510, as printed, is wrong: the discount `R_t R_{t+1} ⋯ R_{t+T−1}` has `T`
factors. In a one-state economy with `β = 1/2` and constant marginal utility (so `R⁻¹ = 1/2`),
at `t = 1`, `T = 2`, the claim to `1` is worth `emm_disc 1 = 1/2`, but the printed discount gives
`(1/2)²`. -/
theorem eq_13_4_10_printed_counterexample :
    emm_disc (S := Unit) (fun _ _ => 1) (fun _ => 1) (1 / 2) (2 - 1) (fun _ => 1) () = 1 / 2 ∧
      emm_Rinv (S := Unit) (fun _ _ => 1) (fun _ => 1) (1 / 2) () ^ 2 * 1 ≠ 1 / 2 := by
  simp [emm_disc, emm_twist, emm_Rinv]
  norm_num

/-- LS, fn. 9, p. 509: `E[π̃(s'|s)/π(s'|s) | s] = Σ_{s'} π̃(s'|s) = 1` (the sum runs over the
next state `s'`; the footnote's index `s_{t+1}` is a typo for `s_t`). -/
theorem fn9_one_step {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) (s : S) :
    ∑ s', P s s' * (emm_twist P mu β s s' / P s s') = 1 := by
  rw [← (eq_13_4_5a hP hsum hmu hβ).2 s]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rcases (hP s s').eq_or_lt with h | h
  · have : emm_twist P mu β s s' = 0 := by
      unfold emm_twist
      rw [← h, mul_zero, mul_zero]
    rw [← h, this, zero_mul]
  · field_simp

/-- LS, fn. 9, p. 509: the likelihood ratio `L(sᵗ) = L(s^{t−1}) π̃(sₜ|sₜ₋₁)/π(sₜ|sₜ₋₁)` is a
martingale under `π`: `E[L(sᵗ)|s^{t−1}] = L(s^{t−1})`. -/
theorem fn9_martingale {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β)
    (Lprev : ℝ) (s : S) :
    ∑ s', P s s' * (Lprev * (emm_twist P mu β s s' / P s s')) = Lprev := by
  have := fn9_one_step hP hsum hmu hβ s
  calc ∑ s', P s s' * (Lprev * (emm_twist P mu β s s' / P s s'))
      = Lprev * ∑ s', P s s' * (emm_twist P mu β s s' / P s s') := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ => by ring
    _ = Lprev := by rw [this, mul_one]

end LS.AssetPricingTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Lucas's tree: equilibrium prices without bubbles, and three closed forms

Ljungqvist and Sargent, §§13.5–13.7, pp. 511–516 (with fn. 13).

The dividend `yₜ = σ(sₜ)` follows a finite Markov chain with stochastic matrix `P`, and in
equilibrium `cₜ = yₜ`, so marginal utility is `mu s = u'(σ(s)) > 0`.

* (13.5.1) `eq_13_5_1`: `u'(yₜ)Rₜ⁻¹ = βEₜu'(yₜ₊₁)`; (13.5.2) `lt_IsPrice`: the share-price
  Euler equation.
* (13.7.2) `eq_13_7_2`: with `v = u'(σ)p` and `αₖ = βΣₗσₗu'(σₗ)Pₖₗ`, the Euler equation is
  `v = α + βPv`.
* (13.6.1) `eq_13_6_1`: iterating `k` times,
  `v = Σ_{j<k}(βP)ʲα + (βP)ᵏv`; the remainder is the bubble term.
* (13.6.2) `eq_13_6_2`, `eq_13_6_2_kernel`: in a finite-state economy the remainder vanishes
  (`(βP)ᵏv → 0`), so `p(s) = Σ_{j≥1} βʲ E[u'(y_{t+j})y_{t+j}|s]/u'(y_t)`: no bubbles.
* Fn. 13 (`fn13_specRad`, `fn13_neumann`): the spectral radius of `βP` is `β`, so `I − βP` is
  invertible with inverse `I + βP + β²P² + ⋯`; (13.7.3) (`eq_13_7_3`, `lt_price_exists`):
  `v = (I − βP)⁻¹α` is the unique solution.
* (13.7.1) `eq_13_7_1`: with `u = ln`, `p = βy/(1 − β)` is the unique equilibrium price
  (`eq_13_7_1_series`: `Σ_{j≥1}βʲ = β/(1 − β)`).
* (13.7.4) (`eq_13_7_4_step`, `eq_13_7_4`, `lt_growth_iff`, `lt_growth_rowsum`): with
  `yₜ₊₁ = λₜ₊₁yₜ` and CRRA utility, `pₜ = wᵢyₜ` solves the Euler equation iff
  `wᵢ = βΣⱼPᵢⱼλⱼ^{1−γ}(wⱼ + 1)`; this has the unique solution `w = (I − A)⁻¹A𝟙`,
  `A = βPΛ^{1−γ}`, when `ρ(A) < 1`, and `ρ(A) < 1` is necessary and sufficient for a unique
  positive solution (Sargent–Stachurski, Exercise 6.3.1); row sums below one suffice.
-/

namespace LS.AssetPricingTheory

open Filter Topology Matrix SargentStachurski.StochasticDiscounting

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, (13.5.2), p. 512, in a Markov economy:
`u'(σ(s))p(s) = βΣ_{s'}P(s, s')(σ(s') + p(s'))u'(σ(s'))`. -/
def lt_IsPrice (P : Matrix S S ℝ) (mu σ : S → ℝ) (β : ℝ) (p : S → ℝ) : Prop :=
  ∀ s, mu s * p s = β * ∑ s', P s s' * ((σ s' + p s') * mu s')

/-- LS, (13.7.2), p. 514: `αₖ = βΣₗσₗu'(σₗ)Pₖₗ`. -/
def lt_alpha (P : Matrix S S ℝ) (mu σ : S → ℝ) (β : ℝ) : S → ℝ :=
  (β • P) *ᵥ fun s => σ s * mu s

omit [DecidableEq S] in
/-- LS, (13.5.1), p. 512: with `cₜ = yₜ`, `u'(yₜ)Rₜ⁻¹ = βEₜu'(yₜ₊₁)`, where
`R⁻¹(s) = βΣ_{s'}u'(σ(s'))/u'(σ(s))P(s, s')` as in (13.4.4). -/
theorem eq_13_5_1 (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (β : ℝ) (s : S) :
    mu s * (β * ∑ s', mu s' / mu s * P s s') = β * ∑ s', P s s' * mu s' := by
  have := (hmu s).ne'
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  field_simp

omit [DecidableEq S] in
/-- LS, (13.7.2), p. 514: the Euler equation (13.5.2) in the variable `v = u'(σ)p` is
`v = α + βPv`. -/
theorem eq_13_7_2 (P : Matrix S S ℝ) (mu σ : S → ℝ) (β : ℝ) (p : S → ℝ) :
    lt_IsPrice P mu σ β p ↔
      (fun s => mu s * p s) = lt_alpha P mu σ β + (β • P) *ᵥ fun s => mu s * p s := by
  constructor
  · intro h
    funext s
    rw [h s]
    simp only [lt_alpha, Pi.add_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  · intro h s
    have := congrFun h s
    simp only [lt_alpha, Pi.add_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib] at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring

omit [Fintype S] [DecidableEq S] in
/-- LS, (13.6.1), p. 512: iterating `v = α + Mv` (`M = βP`) `k` times gives
`v = Σ_{j<k} Mʲα + Mᵏv`, the last term being the bubble term `βᵏEₜu'(y_{t+k})p_{t+k}`. -/
theorem eq_13_6_1 [Fintype S] [DecidableEq S] {M : Matrix S S ℝ} {α v : S → ℝ}
    (hv : v = α + M *ᵥ v) (k : ℕ) :
    v = ∑ j ∈ Finset.range k, (M ^ j) *ᵥ α + (M ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : M ^ k *ᵥ v = M ^ k *ᵥ α + M ^ (k + 1) *ᵥ v := by
      conv_lhs => rw [hv]
      rw [mulVec_add, mulVec_mulVec, ← pow_succ]
    rw [Finset.sum_range_succ, add_assoc, ← h]
    exact ih

omit [DecidableEq S] in
/-- The vector `|v|`-bound used for the vanishing of the bubble term. -/
theorem lt_abs_le_sum (v : S → ℝ) (s : S) : |v s| ≤ ∑ s', |v s'| :=
  Finset.single_le_sum (f := fun s' => |v s'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)

/-- LS, (13.6.2), p. 513: in a finite-state Lucas economy (`P` stochastic, `0 ≤ β < 1`) every
solution of `v = α + βPv` is the sum of discounted future dividends, `v = Σ_{j≥0}(βP)ʲα`: the
bubble term `(βP)ᵏv` of (13.6.1) vanishes. -/
theorem eq_13_6_2 {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {α v : S → ℝ} (hv : v = α + (β • P) *ᵥ v) (s : S) :
    HasSum (fun j => ((β • P) ^ j *ᵥ α) s) (v s) := by
  have hb : ∀ j, ‖((β • P) ^ j *ᵥ α) s‖ ≤ β ^ j * ∑ s', |α s'| := fun j => by
    rw [Real.norm_eq_abs]
    exact apb_abs_pow_mulVec_le hP hsum hβ0 (lt_abs_le_sum α) j s
  have hsm : Summable fun j => ((β • P) ^ j *ᵥ α) s :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _) hb
  rw [hsm.hasSum_iff_tendsto_nat]
  have hrem := apb_tendsto_pow_mulVec hP hsum hβ0 hβ1 v s
  have e : ∀ k, ∑ j ∈ Finset.range k, ((β • P) ^ j *ᵥ α) s = v s - ((β • P) ^ k *ᵥ v) s :=
    fun k => by
      have := congrFun (eq_13_6_1 hv k) s
      rw [Pi.add_apply, Finset.sum_apply] at this
      linarith
  simp only [e]
  simpa using (tendsto_const_nhds (x := v s)).sub hrem

/-- LS, (13.6.2), p. 513, in the book's form: `(βP)ʲα = β^{j+1}P^{j+1}(σu'(σ))`, so
`u'(σ(s))p(s) = Σ_{j≥1} βʲ E[u'(y_{t+j})y_{t+j} | sₜ = s]`. -/
theorem eq_13_6_2_kernel (P : Matrix S S ℝ) (mu σ : S → ℝ) (β : ℝ) (j : ℕ) :
    (β • P) ^ j *ᵥ lt_alpha P mu σ β = (β ^ (j + 1) • P ^ (j + 1)) *ᵥ fun s => σ s * mu s := by
  unfold lt_alpha
  rw [mulVec_mulVec, ← pow_succ, smul_pow]

omit [DecidableEq S] in
/-- LS, fn. 13, p. 515: for a stochastic matrix `P` and `β ≥ 0`, the eigenvalue of maximum
modulus of `βP` has modulus `β`: `ρ(βP) = β`. -/
theorem fn13_specRad [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) : specRad (β • P) = β := by
  refine specRad_eq_of_rowsum_eq _ (fun i j => ?_) hβ0 fun i => ?_
  · simpa using mul_nonneg hβ0 (hP i j)
  · simp [Matrix.smul_apply, ← Finset.mul_sum, hsum]

/-- LS, fn. 13, p. 515: for `0 ≤ β < 1`, `I − βP` is invertible and
`(I − βP)⁻¹ = I + βP + β²P² + ⋯`. -/
theorem fn13_neumann [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsUnit (1 - β • P) ∧ (1 - β • P)⁻¹ = ∑' k : ℕ, (β • P) ^ k :=
  neumann_series _ (by rw [fn13_specRad hP hsum hβ0]; exact hβ1)

/-- LS, (13.7.3), p. 515: `v = α + βPv` has the unique solution `v = (I − βP)⁻¹α`. -/
theorem eq_13_7_3 [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α v : S → ℝ) :
    v = α + (β • P) *ᵥ v ↔ v = (1 - β • P)⁻¹ *ᵥ α :=
  eq_add_mulVec_iff (by rw [fn13_specRad hP hsum hβ0]; exact hβ1) α v

/-- LS, (13.7.3), p. 515: the equilibrium price exists and is unique:
`p(σₖ) = vₖ/u'(σₖ)` with `v = (I − βP)⁻¹α`. -/
theorem lt_price_exists [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {mu : S → ℝ}
    (hmu : ∀ s, 0 < mu s) (σ : S → ℝ) (p : S → ℝ) :
    lt_IsPrice P mu σ β p ↔ p = fun s => ((1 - β • P)⁻¹ *ᵥ lt_alpha P mu σ β) s / mu s := by
  rw [eq_13_7_2, eq_13_7_3 hP hsum hβ0 hβ1]
  constructor
  · intro h
    funext s
    rw [← h]
    field_simp [(hmu s).ne']
  · intro h
    funext s
    rw [h]
    field_simp [(hmu s).ne']

/-- LS, (13.7.3) and p. 515: `v = (I + βP + β²P² + ⋯)α`. -/
theorem lt_price_series [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α : S → ℝ) :
    (1 - β • P)⁻¹ *ᵥ α = ∑' k : ℕ, (β • P) ^ k *ᵥ α :=
  inv_mulVec_eq_tsum (by rw [fn13_specRad hP hsum hβ0]; exact hβ1) α

/-- LS, (13.7.1), p. 514: `Σ_{j≥1} βʲ = β/(1 − β)`, so with `u = ln` (`u'(y)y = 1`) the price
(13.6.2) is `pₜ = Σ_{j≥1}βʲ(yₜ/y_{t+j})y_{t+j} = βyₜ/(1 − β)`. -/
theorem eq_13_7_1_series {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : ℝ) :
    HasSum (fun j : ℕ => β ^ (j + 1) * y) (β * y / (1 - β)) := by
  have := ((hasSum_geometric_of_lt_one hβ0 hβ1).mul_left (β * y))
  have e : β * y * (1 - β)⁻¹ = β * y / (1 - β) := by ring
  rw [e] at this
  convert this using 1
  funext j
  ring

omit [DecidableEq S] in
/-- LS, (13.7.1), p. 514: in the Markov economy with `u = ln` (`u'(σ) = 1/σ`, `σ > 0`), the
unique equilibrium price is `p = βσ/(1 − β)`. -/
theorem eq_13_7_1 [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {σ : S → ℝ}
    (hσ : ∀ s, 0 < σ s) (p : S → ℝ) :
    lt_IsPrice P (fun s => 1 / σ s) σ β p ↔ p = fun s => β * σ s / (1 - β) := by
  classical
  have h1 : (1 - β) ≠ 0 := by linarith
  have hsol : lt_IsPrice P (fun s => 1 / σ s) σ β fun s => β * σ s / (1 - β) := by
    intro s
    have : ∀ s', P s s' * ((σ s' + β * σ s' / (1 - β)) * (1 / σ s')) = P s s' * (1 / (1 - β)) :=
      fun s' => by
        have := (hσ s').ne'
        field_simp
        ring
    simp only [this, ← Finset.sum_mul, hsum]
    have := (hσ s).ne'
    field_simp
  constructor
  · intro hp
    have e := (lt_price_exists hP hsum hβ0 hβ1 (fun s => one_div_pos.2 (hσ s)) σ p).1 hp
    have e' := (lt_price_exists hP hsum hβ0 hβ1 (fun s => one_div_pos.2 (hσ s)) σ _).1 hsol
    rw [e, ← e']
  · rintro rfl
    exact hsol

omit [Fintype S] [DecidableEq S] in
/-- LS, (13.7.4), p. 515, the one-step algebra: with `yₜ₊₁ = λyₜ`, `cₜ = yₜ`, CRRA
`u'(c) = c^{−γ}` and `pₜ = wyₜ`, the summand `β(cₜ₊₁/cₜ)^{−γ}(pₜ₊₁ + yₜ₊₁)/yₜ` equals
`βλ^{1−γ}(wₜ₊₁ + 1)` (AKMM's `mp_pd_step`). -/
theorem eq_13_7_4_step {β γ lam y w' : ℝ} (hlam : 0 < lam) (hy : 0 < y) :
    β * lam ^ (-γ) * (lam * y + w' * (lam * y)) / y = β * lam ^ (1 - γ) * (w' + 1) := by
  rw [AKMM.AssetPrices.mp_pd_step hlam hy, add_comm w']

/-- LS, (13.7.4), p. 515: the price-dividend ratio equation `wᵢ = βΣⱼPᵢⱼλⱼ^{1−γ}(wⱼ + 1)`,
i.e. `w = A(𝟙 + w)` with `A = βPΛ^{1−γ}`. -/
noncomputable def lt_growthA (P : Matrix S S ℝ) (lam : S → ℝ) (β γ : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j => β * (P i j * lam j ^ (1 - γ))

omit [DecidableEq S] in
/-- LS, (13.7.4), p. 515: the ex-dividend tree price `pₜ = wᵢyₜ` (in growth state `i`, for
every dividend level `y > 0`) satisfies the Euler equation `pₜ = Eₜβ(cₜ₊₁/cₜ)^{−γ}(pₜ₊₁ +
yₜ₊₁)` iff `w` solves (13.7.4). -/
theorem eq_13_7_4 (P : Matrix S S ℝ) {lam : S → ℝ} (hlam : ∀ j, 0 < lam j) (β γ : ℝ)
    (w : S → ℝ) :
    (∀ i, ∀ y > 0, w i * y = ∑ j, P i j * (β * lam j ^ (-γ) * (w j * (lam j * y) + lam j * y)))
      ↔ ∀ i, w i = ∑ j, lt_growthA P lam β γ i j * (w j + 1) := by
  constructor
  · intro h i
    have := h i 1 one_pos
    rw [mul_one] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := eq_13_7_4_step (β := β) (γ := γ) (w' := w j) (hlam j) one_pos
    simp only [lt_growthA, Matrix.of_apply, div_one] at e ⊢
    rw [show w j * (lam j * 1) + lam j * 1 = lam j * 1 + w j * (lam j * 1) by ring, e]
    ring
  · intro h i y hy
    rw [h i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := eq_13_7_4_step (β := β) (γ := γ) (w' := w j) (hlam j) one_pos
    simp only [mul_one, div_one] at e
    simp only [lt_growthA, Matrix.of_apply]
    linear_combination (-(P i j * y)) * e

/-- LS, (13.7.4), p. 515: when `ρ(βPΛ^{1−γ}) < 1`, (13.7.4) has the unique solution
`w = (I − A)⁻¹A𝟙` (Sargent–Stachurski, Exercise 6.3.6), which equals `Σ_{t≥1}Aᵗ𝟙`. -/
theorem lt_growth_unique [Nonempty S] {P : Matrix S S ℝ} {lam : S → ℝ} {β γ : ℝ}
    (hρ : specRad (lt_growthA P lam β γ) < 1) (w : S → ℝ) :
    (∀ i, w i = ∑ j, lt_growthA P lam β γ i j * (w j + 1)) ↔
      w = (1 - lt_growthA P lam β γ)⁻¹ *ᵥ (lt_growthA P lam β γ *ᵥ fun _ => 1) := by
  rw [← isPDRatio_iff hρ, IsPDRatio]
  constructor
  · intro h
    funext i
    rw [h i]
    simp only [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro h i
    have := congrFun h i
    simp only [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq S] in
/-- LS, (13.7.4), p. 515: `ρ(βPΛ^{1−γ}) < 1` is necessary and sufficient for (13.7.4) to have a
unique positive solution (Sargent–Stachurski, Exercise 6.3.1, with `m(i, j) = βλⱼ^{1−γ}` and
the unit dividend). -/
theorem lt_growth_iff [Nonempty S] {P : Matrix S S ℝ} (hP : IsMarkov P) {lam : S → ℝ}
    (hlam : ∀ j, 0 < lam j) {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    specRad (lt_growthA P lam β γ) < 1 ↔
      ∃! w : S → ℝ, (∀ i, 0 < w i) ∧ IsExDivPrice (lt_growthA P lam β γ) (fun _ => 1) w := by
  have e : lt_growthA P lam β γ = adOp (fun _ j => β * lam j ^ (1 - γ)) P := by
    ext i j
    simp only [lt_growthA, Matrix.of_apply, adOp, discountOp]
    ring
  rw [e]
  exact specRad_lt_one_iff_existsUnique_pos_exDivPrice
    (fun _ j => mul_pos hβ (Real.rpow_pos_of_pos (hlam j) _)) hP (fun _ => one_pos)

omit [DecidableEq S] in
/-- LS, (13.7.4), p. 515: a sufficient condition, every row sum `βΣⱼPᵢⱼλⱼ^{1−γ}` at most
`C < 1`. -/
theorem lt_growth_rowsum [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    {lam : S → ℝ} (hlam : ∀ j, 0 < lam j) {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) {C : ℝ} (hC : C < 1)
    (hrow : ∀ i, ∑ j, β * (P i j * lam j ^ (1 - γ)) ≤ C) :
    specRad (lt_growthA P lam β γ) < 1 := by
  classical
  refine lt_of_le_of_lt (specRad_le_of_rowsum_le _ (fun i j => ?_) fun i => ?_) hC
  · exact mul_nonneg hβ (mul_nonneg (hP i j) (Real.rpow_pos_of_pos (hlam j) _).le)
  · simpa [lt_growthA] using hrow i

end LS.AssetPricingTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The term structure of interest rates

Ljungqvist and Sargent, §13.8, pp. 516–518.

The state `sₜ = yₜ` follows a finite Markov chain with stochastic matrix `P`, `cₜ = yₜ`, and
`mu s = u'(s) > 0`.

* (13.8.7) `ts_Rinv`: the price of a sure claim to one unit at `t + j`,
  `R_{jt}⁻¹ = βʲEₜ[u'(s_{t+j})]/u'(sₜ) = βʲ(Pʲu')(s)/u'(s)`; (13.8.5) `eq_13_8_5`; (13.8.6)
  `eq_13_8_6` and in general `eq_13_8_7_rec`: the law of iterated expectations
  `R_{j+1,t}⁻¹ = βEₜ[u'(sₜ₊₁)/u'(sₜ) R_{j,t+1}⁻¹]`.
* (13.8.8) `eq_13_8_8`: the yield to maturity
  `R̃_{jt} = R_{jt}^{1/j} = β⁻¹{u'(sₜ)[Eₜu'(s_{t+j})]⁻¹}^{1/j}`.
* i.i.d. dividends (`ts_iid_pow`, `ts_iid_yield_rel`, `ts_iid_upward`): `R̃_{jt} =
  R̃_{kt}{u'(sₜ)[Eu'(s)]⁻¹}^{(k−j)/(kj)}`, and the term structure is upward sloping when
  `u'(sₜ) < Eu'(s)`.
* (13.8.9) `eq_13_8_9`: `R_{2t}⁻¹ = R_{1t}⁻¹EₜR_{1,t+1}⁻¹ + covₜ(βu'(sₜ₊₁)/u'(sₜ), R_{1,t+1}⁻¹)`,
  and the pure expectations theory under linear utility (`ts_expectations_linear`) or no
  uncertainty (`ts_expectations_certain`).
-/

namespace LS.AssetPricingTheory

open Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, (13.8.7), p. 517: `R_j(s)⁻¹ = βʲ E[u'(s_{t+j}) | sₜ = s]/u'(s)`. -/
noncomputable def ts_Rinv (P : Matrix S S ℝ) (mu : S → ℝ) (β : ℝ) (j : ℕ) (s : S) : ℝ :=
  β ^ j * ((P ^ j) *ᵥ mu) s / mu s

/-- LS, (13.8.5), p. 517: `R₁(s)⁻¹ = βEₜ[u'(sₜ₊₁)/u'(sₜ)]`. -/
theorem eq_13_8_5 (P : Matrix S S ℝ) (mu : S → ℝ) (β : ℝ) (s : S) :
    ts_Rinv P mu β 1 s = β * ∑ s', P s s' * (mu s' / mu s) := by
  simp only [ts_Rinv, pow_one, mulVec, dotProduct, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- LS, (13.8.7), p. 517, recursively (the law of iterated expectations):
`R_{j+1}(s)⁻¹ = βΣ_{s'}P(s, s')u'(s')/u'(s) R_j(s')⁻¹`. -/
theorem eq_13_8_7_rec (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (β : ℝ) (j : ℕ)
    (s : S) :
    ts_Rinv P mu β (j + 1) s = β * ∑ s', P s s' * (mu s' / mu s) * ts_Rinv P mu β j s' := by
  simp only [ts_Rinv]
  rw [pow_succ' P j, pow_succ' β j, ← mulVec_mulVec]
  simp only [mulVec, dotProduct, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have := (hmu s').ne'
  have := (hmu s).ne'
  field_simp

/-- LS, (13.8.6), p. 517: `R₂(s)⁻¹ = βEₜ[u'(sₜ₊₁)/u'(sₜ) R_{1,t+1}⁻¹] = β²Eₜu'(sₜ₊₂)/u'(sₜ)`. -/
theorem eq_13_8_6 (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (β : ℝ) (s : S) :
    β * ∑ s', P s s' * (mu s' / mu s) * ts_Rinv P mu β 1 s' =
      β ^ 2 * ((P ^ 2) *ᵥ mu) s / mu s :=
  (eq_13_8_7_rec P hmu β 1 s).symm

omit [DecidableEq S] in
/-- LS, (13.8.8), p. 517: with `R_j = (R_j⁻¹)⁻¹ = u'(s)/(βʲEu'(s_{t+j}))`, the yield to maturity
is `R_j^{1/j} = β⁻¹{u'(s)[Eu'(s_{t+j})]⁻¹}^{1/j}` (`E = Eₜu'(s_{t+j}) > 0`). -/
theorem eq_13_8_8 {β m E : ℝ} (hβ : 0 < β) (hm : 0 < m) (hE : 0 < E) {j : ℕ} (hj : j ≠ 0) :
    (β ^ j * E / m)⁻¹ ^ (1 / (j : ℝ)) = β⁻¹ * (m / E) ^ (1 / (j : ℝ)) := by
  have e : (β ^ j * E / m)⁻¹ = (β⁻¹) ^ j * (m / E) := by
    rw [inv_div, inv_pow]
    field_simp
  rw [e, Real.mul_rpow (pow_nonneg (inv_nonneg.2 hβ.le) _) (div_pos hm hE).le, one_div,
    Real.pow_rpow_inv_natCast (inv_nonneg.2 hβ.le) hj]

/-- LS, p. 518: with i.i.d. dividends (`P(s, s') = q(s')`), `Eₜu'(s_{t+j}) = Eu'(s)` for every
`j ≥ 1`. -/
theorem ts_iid_pow {q : S → ℝ} (hq : ∑ s, q s = 1) (mu : S → ℝ) {j : ℕ} (hj : j ≠ 0) (s : S) :
    (((Matrix.of fun (_ : S) s' => q s') ^ j) *ᵥ mu) s = apb_E q mu := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  induction k generalizing s with
  | zero => simp [mulVec, dotProduct, apb_E]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    simp only [mulVec, dotProduct, Matrix.of_apply]
    have : ∀ s', (((Matrix.of fun (_ : S) s' => q s') ^ (k + 1)) *ᵥ mu) s' = apb_E q mu :=
      fun s' => ih s' (Nat.succ_ne_zero k)
    simp only [mulVec, dotProduct] at this
    simp only [this, ← Finset.sum_mul, hq, one_mul]

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 518: under i.i.d. dividends, with `X = u'(sₜ)[Eu'(s)]⁻¹` the yields
`R̃_j = β⁻¹X^{1/j}` satisfy `R̃_j = R̃_k X^{(k−j)/(kj)}`. -/
theorem ts_iid_yield_rel {β X : ℝ} (hX : 0 < X) {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) :
    β⁻¹ * X ^ (1 / (j : ℝ)) = β⁻¹ * X ^ (1 / (k : ℝ)) * X ^ (((k : ℝ) - j) / (k * j)) := by
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [mul_assoc, ← Real.rpow_add hX]
  congr 2
  field_simp
  ring

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 518: the term structure is upward sloping (`R̃_j < R̃_k` for `1 ≤ j < k`) whenever
`u'(sₜ) < Eu'(s)`, i.e. `X < 1`. -/
theorem ts_iid_upward {β X : ℝ} (hβ : 0 < β) (hX0 : 0 < X) (hX1 : X < 1) {j k : ℕ}
    (hj : j ≠ 0) (hjk : j < k) : β⁻¹ * X ^ (1 / (j : ℝ)) < β⁻¹ * X ^ (1 / (k : ℝ)) := by
  refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt hX0 hX1 ?_) (inv_pos.2 hβ)
  have hj' : (0 : ℝ) < j := Nat.cast_pos.2 (Nat.pos_of_ne_zero hj)
  have hjk' : (j : ℝ) < k := Nat.cast_lt.2 hjk
  exact one_div_lt_one_div_of_lt hj' hjk'

/-- LS, (13.8.9), p. 518: `R_{2t}⁻¹ = R_{1t}⁻¹ EₜR_{1,t+1}⁻¹ + covₜ(βu'(sₜ₊₁)/u'(sₜ),
R_{1,t+1}⁻¹)`, the covariance being taken under `P(s, ·)`. -/
theorem eq_13_8_9 {P : Matrix S S ℝ} (hsum : ∀ s, ∑ s', P s s' = 1) {mu : S → ℝ}
    (hmu : ∀ s, 0 < mu s) (β : ℝ) (s : S) :
    ts_Rinv P mu β 2 s = ts_Rinv P mu β 1 s * apb_E (P s) (ts_Rinv P mu β 1) +
      apb_cov (P s) (fun s' => β * (mu s' / mu s)) (ts_Rinv P mu β 1) := by
  have h2 := eq_13_8_7_rec P hmu β 1 s
  have hE : apb_E (P s) (fun s' => β * (mu s' / mu s)) = ts_Rinv P mu β 1 s := by
    rw [eq_13_8_5]
    unfold apb_E
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [← hE, ← apb_E_mul_eq_add_cov (hsum s), h2]
  unfold apb_E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- LS, p. 518: with linear utility (`u'` constant), `R₁ = β⁻¹` and the covariance in (13.8.9)
vanishes, so the pure expectations theory `R_{2t}⁻¹ = R_{1t}⁻¹EₜR_{1,t+1}⁻¹` holds. -/
theorem ts_expectations_linear {P : Matrix S S ℝ} (hsum : ∀ s, ∑ s', P s s' = 1) {m : ℝ}
    (hm : 0 < m) (β : ℝ) (s : S) :
    ts_Rinv P (fun _ => m) β 1 s = β ∧
      ts_Rinv P (fun _ => m) β 2 s =
        ts_Rinv P (fun _ => m) β 1 s * apb_E (P s) (ts_Rinv P (fun _ => m) β 1) := by
  have h1 : ∀ s, ts_Rinv P (fun _ => m) β 1 s = β := fun s => by
    rw [eq_13_8_5]
    simp only [div_self hm.ne', mul_one, hsum]
  refine ⟨h1 s, ?_⟩
  rw [eq_13_8_9 hsum (fun _ => hm) β s]
  have : apb_cov (P s) (fun s' => β * (m / m)) (ts_Rinv P (fun _ => m) β 1) = 0 :=
    apb_cov_const_left (hsum s) _ _
  rw [this, add_zero]

/-- LS, p. 518: without uncertainty (`P(s, ·)` degenerate at `s₀`) the covariance in (13.8.9)
vanishes and the pure expectations theory holds. -/
theorem ts_expectations_certain {P : Matrix S S ℝ} (hsum : ∀ s, ∑ s', P s s' = 1) {mu : S → ℝ}
    (hmu : ∀ s, 0 < mu s) (β : ℝ) {s s₀ : S} (hdet : P s = fun s' => if s' = s₀ then 1 else 0) :
    ts_Rinv P mu β 2 s = ts_Rinv P mu β 1 s * apb_E (P s) (ts_Rinv P mu β 1) := by
  rw [eq_13_8_9 hsum hmu β s, hdet, apb_cov_degenerate, add_zero]

end LS.AssetPricingTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# State-contingent prices: insurance, lotteries and the Modigliani–Miller theorem

Ljungqvist and Sargent, §13.9, pp. 519–524, in the finite-state version of the Lucas economy
(`sₜ = yₜ = σ(state)`, stochastic matrix `P`, `mu = u'(σ) > 0`); the text's densities become
transition probabilities and its integrals sums.

* (13.9.1)–(13.9.2): `sc_Q j s s' = βʲu'(s')/u'(s) Pʲ(s, s')` (`eq_13_9_2`: Chapman–Kolmogorov,
  `sc_Q_succ`: `Q_{j+1} = Q_j Q₁`).
* §13.9.1 (`eq_13_9_3` … `eq_13_9_5`): the crop-insurance price `q_α(s)`, its factorisation as
  `β/u'(s) · prob{s' ≤ α} · E[u'(s')|s' ≤ α]`, the risk-neutral case, and the premium
  `q_α(s) > β prob{s' ≤ α}` for a strictly concave `u` when `s > α`
  (`sc_insurance_premium`; the weak inequality for `s ≥ α`, `sc_insurance_premium_le`).
* §13.9.2 (`eq_13_9_7`): with a prize independent of `s'`, `q_L(s) = R₁(s)⁻¹E{ω|s}`.
* §13.9.3 (`eq_13_9_10`, `sc_modigliani_miller`): the value of bonds plus equity,
  `p^B B + p^N N = Σ_{j≥1}Σ yQⱼ`, equals the tree price (13.6.2), for every `B`, `r`, `N`.
* Log utility and i.i.d. dividends (`eq_13_9_12`, `eq_13_9_13`, `eq_13_9_14`, `eq_13_9_15`,
  `eq_13_9_16`, `sc_equity_return_mono`): the closed-form prices, equal expected capital gains,
  and bond < tree < equity expected returns by Jensen's inequality; the expected equity return
  rises with leverage `rB`.
-/

namespace LS.AssetPricingTheory

open Matrix Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, (13.9.1), p. 519: the `j`-step state-contingent price
`Qⱼ(s'|s) = βʲ u'(s')/u'(s) fʲ(s', s)`. -/
noncomputable def sc_Q (P : Matrix S S ℝ) (mu : S → ℝ) (β : ℝ) (j : ℕ) (s s' : S) : ℝ :=
  β ^ j * (mu s' / mu s) * (P ^ j) s s'

/-- LS, (13.9.2), p. 519: the `j`-step transition probabilities obey
`f^{j+1}(s'', s) = Σ_{s'} f(s'', s') fʲ(s', s)`. -/
theorem eq_13_9_2 (P : Matrix S S ℝ) (j : ℕ) (s s'' : S) :
    (P ^ (j + 1)) s s'' = ∑ s', (P ^ j) s s' * P s' s'' := by
  rw [pow_succ, mul_apply]

/-- LS, (13.9.1)–(13.9.2): `Q_{j+1}(s''|s) = Σ_{s'} Qⱼ(s'|s) Q₁(s''|s')`. -/
theorem sc_Q_succ (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (β : ℝ) (j : ℕ)
    (s s'' : S) :
    sc_Q P mu β (j + 1) s s'' = ∑ s', sc_Q P mu β j s s' * sc_Q P mu β 1 s' s'' := by
  simp only [sc_Q]
  rw [eq_13_9_2, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have := (hmu s').ne'
  have := (hmu s).ne'
  field_simp
  ring_nf

/-- The value `Σ_{s'} Qⱼ(s'|s)x(s')` of the claim to `x(s_{t+j})`, in matrix form
`((βP)ʲ(u'x))(s)/u'(s)`. -/
theorem sc_Q_sum (P : Matrix S S ℝ) (mu : S → ℝ) (β : ℝ) (j : ℕ)
    (x : S → ℝ) (s : S) :
    ∑ s', sc_Q P mu β j s s' * x s' = ((β • P) ^ j *ᵥ fun s' => mu s' * x s') s / mu s := by
  rw [smul_pow]
  simp only [sc_Q, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- `prob{s_{t+1} ≤ α | s_t = s}`. -/
noncomputable def sc_prob (P : Matrix S S ℝ) (σ : S → ℝ) (α : ℝ) (s : S) : ℝ :=
  ∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), P s s'

/-- LS, (13.9.3), p. 520: the price of crop insurance,
`q_α(s) = β Σ_{s' ≤ α} u'(s')/u'(s) f(s', s)`. -/
noncomputable def sc_qα (P : Matrix S S ℝ) (mu σ : S → ℝ) (β α : ℝ) (s : S) : ℝ :=
  β * ∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' / mu s * P s s'

omit [DecidableEq S] in
/-- LS, (13.9.4), p. 520: `q_α(s) = β/u'(s) · prob{s' ≤ α|s} · E{u'(s')|s' ≤ α, s}`. -/
theorem eq_13_9_4 (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (σ : S → ℝ) (β α : ℝ)
    (s : S) (hpr : sc_prob P σ α s ≠ 0) :
    sc_qα P mu σ β α s = β / mu s * sc_prob P σ α s *
      ((∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' * P s s') / sc_prob P σ α s) := by
  have := (hmu s).ne'
  calc sc_qα P mu σ β α s
      = β * (∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' * P s s') / mu s := by
        unfold sc_qα
        rw [mul_div_assoc, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun s' _ => by ring
    _ = _ := by field_simp

omit [DecidableEq S] in
/-- LS, p. 520: under risk neutrality (`u'` constant), `q_α(s) = β prob{s' ≤ α|s}`. -/
theorem eq_13_9_4_neutral (P : Matrix S S ℝ) {m : ℝ} (hm : 0 < m) (σ : S → ℝ) (β α : ℝ)
    (s : S) : sc_qα P (fun _ => m) σ β α s = β * sc_prob P σ α s := by
  simp [sc_qα, sc_prob, div_self hm.ne']

omit [DecidableEq S] in
/-- LS, p. 520: if `u'` is decreasing (`u'' ≤ 0`) and `s ≥ α`, then
`q_α(s) ≥ β prob{s' ≤ α|s}`. -/
theorem sc_insurance_premium_le {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') {σ : S → ℝ}
    {du : ℝ → ℝ} (hdu : AntitoneOn du (Set.Ioi 0)) (hσ : ∀ s, 0 < σ s) (hdu0 : ∀ s, 0 < du (σ s))
    {β α : ℝ} (hβ : 0 ≤ β) {s : S} (hs : α ≤ σ s) :
    β * sc_prob P σ α s ≤ sc_qα P (fun s => du (σ s)) σ β α s := by
  unfold sc_qα sc_prob
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' hs' => ?_) hβ
  have h1 : σ s' ≤ σ s := ((Finset.mem_filter.1 hs').2).trans hs
  have h2 : du (σ s) ≤ du (σ s') := hdu (hσ s') (hσ s) h1
  have h3 : 1 ≤ du (σ s') / du (σ s) := (one_le_div (hdu0 s)).2 h2
  nlinarith [hP s s']

omit [DecidableEq S] in
/-- LS, p. 520: if `u'` is strictly decreasing (`u'' < 0`), `s > α` and
`prob{s' ≤ α|s} > 0`, the price of insurance exceeds the actuarially fair price:
`q_α(s) > β prob{s' ≤ α|s}`. -/
theorem sc_insurance_premium {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') {σ : S → ℝ}
    {du : ℝ → ℝ} (hdu : StrictAntiOn du (Set.Ioi 0)) (hσ : ∀ s, 0 < σ s)
    (hdu0 : ∀ s, 0 < du (σ s)) {β α : ℝ} (hβ : 0 < β) {s : S} (hs : α < σ s)
    (hpr : 0 < sc_prob P σ α s) :
    β * sc_prob P σ α s < sc_qα P (fun s => du (σ s)) σ β α s := by
  unfold sc_qα
  refine mul_lt_mul_of_pos_left ?_ hβ
  unfold sc_prob at hpr ⊢
  obtain ⟨s₀, hs₀, hpos⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ.filter
    (fun s' => σ s' ≤ α)) (f := fun _ => (0 : ℝ)) (g := fun s' => P s s') (by simpa using hpr)
  have hterm : ∀ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α),
      P s s' ≤ du (σ s') / du (σ s) * P s s' := fun s' hs' => by
    have h1 : σ s' < σ s := lt_of_le_of_lt (Finset.mem_filter.1 hs').2 hs
    have h2 : du (σ s) < du (σ s') := hdu (hσ s') (hσ s) h1
    have h3 : 1 ≤ du (σ s') / du (σ s) := (one_le_div (hdu0 s)).2 h2.le
    nlinarith [hP s s']
  refine Finset.sum_lt_sum hterm ⟨s₀, hs₀, ?_⟩
  have h1 : σ s₀ < σ s := lt_of_le_of_lt (Finset.mem_filter.1 hs₀).2 hs
  have h2 : du (σ s) < du (σ s₀) := hdu (hσ s₀) (hσ s) h1
  have h3 : 1 < du (σ s₀) / du (σ s) := (one_lt_div (hdu0 s)).2 h2
  nlinarith

omit [DecidableEq S] in
/-- LS, (13.9.5), p. 520: with `Rₜ(α) = 1/q_α(sₜ)` on `{s' ≤ α}` and `0` otherwise,
`1 = β/u'(sₜ) E[u'(sₜ₊₁)Rₜ(α) | sₜ]`. -/
theorem eq_13_9_5 (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (σ : S → ℝ) (β α : ℝ)
    (s : S) (hq : sc_qα P mu σ β α s ≠ 0) :
    β / mu s * ∑ s', P s s' * (mu s' * if σ s' ≤ α then 1 / sc_qα P mu σ β α s else 0) = 1 := by
  have e : ∑ s', P s s' * (mu s' * if σ s' ≤ α then 1 / sc_qα P mu σ β α s else 0) =
      (∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' * P s s') /
        sc_qα P mu σ β α s := by
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun s' _ => ?_
    split_ifs <;> ring
  rw [e]
  have hm := (hmu s).ne'
  have : sc_qα P mu σ β α s = β / mu s *
      ∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' * P s s' := by
    unfold sc_qα
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [this] at hq ⊢
  have hX : β * ∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' * P s s' ≠ 0 := by
    intro h0
    apply hq
    rw [div_mul_eq_mul_div, h0, zero_div]
  have hβ := left_ne_zero_of_mul hX
  have hX' := right_ne_zero_of_mul hX
  field_simp

omit [DecidableEq S] in
/-- LS, (13.9.6)–(13.9.7), p. 521: with prizes `ω(w)` drawn with probability `h(w|s', s)`, the
lottery price is `q_L(s) = βΣ_{s'}Σ_w u'(s')/u'(s) ω h f`; when `h` does not depend on `s'`
it factors as `q_L(s) = R₁(s)⁻¹ E{ω|s}`. -/
theorem eq_13_9_7 {W : Type*} [Fintype W] (P : Matrix S S ℝ) (mu : S → ℝ) (β : ℝ)
    (ω : W → ℝ) (h0 : W → S → ℝ) (s : S) :
    β * ∑ s', ∑ w, mu s' / mu s * ω w * h0 w s * P s s' =
      (β * ∑ s', P s s' * (mu s' / mu s)) * ∑ w, ω w * h0 w s := by
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The claim to `x(s_{t+j+1})` is summable over `j` (its value is at most `β^{j+1}C`). -/
theorem sc_summable {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : S → ℝ)
    (s : S) : Summable fun j => ∑ s', sc_Q P mu β (j + 1) s s' * x s' := by
  simp only [sc_Q_sum P mu]
  refine Summable.of_norm_bounded (g := fun j => β ^ (j + 1) * (∑ s', |mu s' * x s'|) / mu s)
    ?_ fun j => ?_
  · simp only [pow_succ, mul_assoc]
    exact ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _).div_const _
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hmu s)]
    exact div_le_div_of_nonneg_right (apb_abs_pow_mulVec_le hP hsum hβ0
      (lt_abs_le_sum fun s' => mu s' * x s') (j + 1) s) (hmu s).le

/-- LS, (13.9.10) with (13.6.2), p. 522: the tree price is the value of its dividends at the
state-contingent prices, `p(s) = Σ_{j≥1}Σ_{s'} y(s')Qⱼ(s'|s)`. -/
theorem eq_13_9_10 {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {σ p : S → ℝ}
    (hp : lt_IsPrice P mu σ β p) (s : S) :
    HasSum (fun j => ∑ s', sc_Q P mu β (j + 1) s s' * σ s') (p s) := by
  have hv := (eq_13_7_2 P mu σ β p).1 hp
  have h := eq_13_6_2 hP hsum hβ0 hβ1 hv s
  have e : ∀ j, ∑ s', sc_Q P mu β (j + 1) s s' * σ s' =
      ((β • P) ^ j *ᵥ lt_alpha P mu σ β) s / mu s := fun j => by
    rw [sc_Q_sum P mu, lt_alpha, mulVec_mulVec, ← pow_succ]
    congr 2
    funext s'
    ring
  simp only [e]
  have := h.div_const (mu s)
  rwa [mul_div_cancel_left₀ _ (hmu s).ne'] at this

/-- LS, (13.9.8)–(13.9.10), p. 522 (Modigliani–Miller): a firm owning the tree issues `B`
bonds paying `r` each period and `N` shares entitled to `(y − rB)/N`; with the bond and share
prices `p^B = Σ_{j≥1}Σ rQⱼ` and `p^N = Σ_{j≥1}Σ (y − rB)/N Qⱼ`, the value of the firm
`p^B B + p^N N` equals the tree price `p(s)`, whatever `B`, `r` and `N ≠ 0`. -/
theorem sc_modigliani_miller {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {σ p : S → ℝ} (hp : lt_IsPrice P mu σ β p) (r B N : ℝ) (hN : N ≠ 0) (s : S) :
    (∑' j, ∑ s', sc_Q P mu β (j + 1) s s' * r) * B +
      (∑' j, ∑ s', sc_Q P mu β (j + 1) s s' * ((σ s' - r * B) / N)) * N = p s := by
  have hb := (sc_summable hP hsum hmu hβ0 hβ1 (fun _ => r) s).hasSum
  have hn := (sc_summable hP hsum hmu hβ0 hβ1 (fun s' => (σ s' - r * B) / N) s).hasSum
  have htot := (hb.mul_right B).add (hn.mul_right N)
  refine htot.unique ?_
  convert eq_13_9_10 hP hsum hmu hβ0 hβ1 hp s using 1
  funext j
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  field_simp
  ring

/-! ### Log utility and i.i.d. dividends (13.9.11)–(13.9.16) -/

/-- The i.i.d. transition matrix `P(s, s') = q(s')`. -/
def sc_iid (q : S → ℝ) : Matrix S S ℝ := Matrix.of fun _ s' => q s'

/-- Under log utility and i.i.d. dividends, `Σ_{s'} Q_{j+1}(s'|s) x(s') = β^{j+1}y(s)E[x/y]`. -/
theorem sc_logiid_Q {q : S → ℝ} (hq : ∑ s, q s = 1) {σ : S → ℝ} (hσ : ∀ s, 0 < σ s) (β : ℝ)
    (x : S → ℝ) (j : ℕ) (s : S) :
    ∑ s', sc_Q (sc_iid q) (fun s => 1 / σ s) β (j + 1) s s' * x s' =
      β ^ (j + 1) * σ s * apb_E q (fun s' => x s' / σ s') := by
  rw [sc_Q_sum, smul_pow, smul_mulVec, Pi.smul_apply]
  unfold sc_iid
  rw [ts_iid_pow hq _ (Nat.succ_ne_zero j), smul_eq_mul]
  unfold apb_E
  have := (hσ s).ne'
  field_simp

/-- LS, (13.9.12), p. 522: under log utility and i.i.d. dividends the bond price is
`p^B = β/(1 − β) rE(y⁻¹)yₜ`. -/
theorem eq_13_9_12 {q : S → ℝ} (hq : ∑ s, q s = 1) {σ : S → ℝ} (hσ : ∀ s, 0 < σ s) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (r : ℝ) (s : S) :
    HasSum (fun j => ∑ s', sc_Q (sc_iid q) (fun s => 1 / σ s) β (j + 1) s s' * r)
      (β / (1 - β) * r * apb_E q (fun s' => 1 / σ s') * σ s) := by
  simp only [sc_logiid_Q hq hσ β]
  have h := eq_13_7_1_series hβ0 hβ1 (r * apb_E q (fun s' => 1 / σ s') * σ s)
  have e1 : apb_E q (fun s' => r / σ s') = r * apb_E q (fun s' => 1 / σ s') := by
    unfold apb_E
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  have e2 : β / (1 - β) * r * apb_E q (fun s' => 1 / σ s') * σ s =
      β * (r * apb_E q (fun s' => 1 / σ s') * σ s) / (1 - β) := by ring
  rw [e2]
  convert h using 1
  funext j
  rw [e1]
  ring

/-- LS, (13.9.13), p. 523: the share price is `p^N = β/(1 − β)[1 − rBE(y⁻¹)]yₜ/N`. -/
theorem eq_13_9_13 {q : S → ℝ} (hq : ∑ s, q s = 1) {σ : S → ℝ} (hσ : ∀ s, 0 < σ s) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (r B N : ℝ) (s : S) :
    HasSum (fun j => ∑ s', sc_Q (sc_iid q) (fun s => 1 / σ s) β (j + 1) s s' *
      ((σ s' - r * B) / N))
      (β / (1 - β) * (1 - r * B * apb_E q (fun s' => 1 / σ s')) * σ s / N) := by
  simp only [sc_logiid_Q hq hσ β]
  have h := eq_13_7_1_series hβ0 hβ1 ((1 - r * B * apb_E q (fun s' => 1 / σ s')) * σ s / N)
  have e1 : apb_E q (fun s' => (σ s' - r * B) / N / σ s') =
      (1 - r * B * apb_E q (fun s' => 1 / σ s')) / N := by
    unfold apb_E
    have : ∀ s', q s' * ((σ s' - r * B) / N / σ s') = (q s' - r * B * (q s' * (1 / σ s'))) / N :=
      fun s' => by
        have := (hσ s').ne'
        field_simp
    simp only [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hq]
  have e2 : β / (1 - β) * (1 - r * B * apb_E q (fun s' => 1 / σ s')) * σ s / N =
      β * ((1 - r * B * apb_E q (fun s' => 1 / σ s')) * σ s / N) / (1 - β) := by ring
  rw [e2]
  convert h using 1
  funext j
  rw [e1]
  ring

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 523: `1 − rBE(y⁻¹) > 0` because `rB` is below the lowest realisation of `y`. -/
theorem sc_one_sub_pos [Fintype S] {q : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) (hq : ∑ s, q s = 1)
    {σ : S → ℝ} (hσ : ∀ s, 0 < σ s) {rB : ℝ} (hrB : ∀ s, rB < σ s) :
    0 < 1 - rB * apb_E q (fun s' => 1 / σ s') := by
  have h : rB * apb_E q (fun s' => 1 / σ s') < 1 := by
    unfold apb_E
    rw [Finset.mul_sum]
    calc ∑ s', rB * (q s' * (1 / σ s')) ≤ ∑ s', q s' * (rB / σ s') :=
          Finset.sum_le_sum fun s' _ => le_of_eq (by ring)
      _ < ∑ s', q s' * 1 := by
          obtain ⟨s₀, hs₀⟩ : ∃ s₀, 0 < q s₀ := by
            by_contra hc
            push Not at hc
            have : ∑ s, q s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hc s) (hq0 s)
            rw [hq] at this
            exact one_ne_zero this
          refine Finset.sum_lt_sum (fun s' _ => mul_le_mul_of_nonneg_left
            ((div_lt_one (hσ s')).2 (hrB s')).le (hq0 s')) ⟨s₀, Finset.mem_univ _, ?_⟩
          exact mul_lt_mul_of_pos_left ((div_lt_one (hσ s₀)).2 (hrB s₀)) hs₀
      _ = 1 := by simp [hq]
  linarith

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 523: the share price `β/(1 − β)[1 − rBE(y⁻¹)]yₜ/N` falls with the number of bonds
`B` (for `r > 0`), the coupon `r` (for `B > 0`) and the number of shares `N`. -/
theorem sc_share_price_decreasing {β Einv y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hE : 0 < Einv)
    (hy : 0 < y) :
    (∀ r B B' N, 0 < r → 0 < N → B < B' →
      β / (1 - β) * (1 - r * B' * Einv) * y / N < β / (1 - β) * (1 - r * B * Einv) * y / N) ∧
    (∀ r r' B N, 0 < B → 0 < N → r < r' →
      β / (1 - β) * (1 - r' * B * Einv) * y / N < β / (1 - β) * (1 - r * B * Einv) * y / N) ∧
    (∀ r B N N', 0 < 1 - r * B * Einv → 0 < N → N < N' →
      β / (1 - β) * (1 - r * B * Einv) * y / N' < β / (1 - β) * (1 - r * B * Einv) * y / N) := by
  have hk : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  refine ⟨fun r B B' N hr hN hB => ?_, fun r r' B N hB hN hr => ?_, fun r B N N' h1 hN hN' => ?_⟩
  · refine div_lt_div_of_pos_right ?_ hN
    refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ hk) hy
    nlinarith [mul_pos hr hE]
  · refine div_lt_div_of_pos_right ?_ hN
    refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ hk) hy
    nlinarith [mul_pos hB hE]
  · exact div_lt_div_of_pos_left (mul_pos (mul_pos hk h1) hy) hN hN'

omit [DecidableEq S] in
/-- LS, (13.9.14), p. 523: with prices proportional to the dividend (`p^B`, `p^N`, `p`
are all `k · y` with `k ≠ 0`), the expected capital gain `Eₜ[k yₜ₊₁]/(k yₜ) = Eₜ[yₜ₊₁]/yₜ` is the
same for bonds, shares and the tree. -/
theorem eq_13_9_14 (q σ : S → ℝ) {k : ℝ} (hk : k ≠ 0) (s : S) :
    apb_E q (fun s' => k * σ s') / (k * σ s) = apb_E q σ / σ s := by
  unfold apb_E
  have : ∑ s', q s' * (k * σ s') = k * ∑ s', q s' * σ s' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [this, mul_div_mul_left _ _ hk]

omit [Fintype S] [DecidableEq S] in
/-- LS, (13.9.15), p. 523: with `p = βy/(1 − β)` and `p^B = β/(1 − β) rE(y⁻¹)y`, the bond's
expected yield is `r/p^B = [1 − E(y)E(y⁻¹)]/(E(y⁻¹)p) + E(y)/p`, below the tree's `E(y)/p`
when `E(y)E(y⁻¹) > 1` (Jensen's inequality, `apb_jensen_inv`). -/
theorem eq_13_9_15 {β r Ey Einv y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : r ≠ 0)
    (hEinv : 0 < Einv) (hy : 0 < y) (hJ : 1 < Ey * Einv) :
    r / (β / (1 - β) * r * Einv * y) =
        (1 - Ey * Einv) / (Einv * (β * y / (1 - β))) + Ey / (β * y / (1 - β)) ∧
      r / (β / (1 - β) * r * Einv * y) < Ey / (β * y / (1 - β)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hp : 0 < β * y / (1 - β) := div_pos (mul_pos hβ0 hy) (by linarith)
  have e : r / (β / (1 - β) * r * Einv * y) =
      (1 - Ey * Einv) / (Einv * (β * y / (1 - β))) + Ey / (β * y / (1 - β)) := by
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have : (1 - Ey * Einv) / (Einv * (β * y / (1 - β))) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos hEinv hp)
  linarith

omit [Fintype S] [DecidableEq S] in
/-- LS, (13.9.16), p. 523: with `p^N = β/(1 − β)(1 − rBE(y⁻¹))y/N`, the equity's expected yield
`[(E(y) − rB)/N]/p^N` equals `E(y)/p + rB[E(y⁻¹)E(y) − 1]/([1 − rBE(y⁻¹)]p)`, above the
tree's `E(y)/p` when `rB > 0` and `E(y)E(y⁻¹) > 1`. -/
theorem eq_13_9_16 {β rB N Ey Einv y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hN : N ≠ 0)
    (hy : 0 < y) (h1 : 0 < 1 - rB * Einv) (hrB : 0 < rB) (hJ : 1 < Ey * Einv) :
    (Ey - rB) / N / (β / (1 - β) * (1 - rB * Einv) * y / N) =
        Ey / (β * y / (1 - β)) + rB * (Einv * Ey - 1) / ((1 - rB * Einv) * (β * y / (1 - β))) ∧
      Ey / (β * y / (1 - β)) < (Ey - rB) / N / (β / (1 - β) * (1 - rB * Einv) * y / N) := by
  have hb : (1 - β) ≠ 0 := by linarith
  have hp : 0 < β * y / (1 - β) := div_pos (mul_pos hβ0 hy) (by linarith)
  have h1' := h1.ne'
  have e : (Ey - rB) / N / (β / (1 - β) * (1 - rB * Einv) * y / N) =
      Ey / (β * y / (1 - β)) + rB * (Einv * Ey - 1) / ((1 - rB * Einv) * (β * y / (1 - β))) := by
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have : 0 < rB * (Einv * Ey - 1) / ((1 - rB * Einv) * (β * y / (1 - β))) :=
    div_pos (mul_pos hrB (by linarith)) (mul_pos h1 hp)
  linarith

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 524: the expected return on equity `(E(y) − x)/((1 − xE(y⁻¹))p)` is strictly
increasing in the payments to bondholders `x = rB` (over `xE(y⁻¹) < 1`) when
`E(y)E(y⁻¹) > 1`: equity owners demand a higher return from a more leveraged firm. -/
theorem sc_equity_return_mono {Ey Einv p x x' : ℝ} (hp : 0 < p) (hE : 0 < Einv)
    (hJ : 1 < Ey * Einv) (hx : 0 < 1 - x' * Einv) (hxx : x < x') :
    (Ey - x) / ((1 - x * Einv) * p) < (Ey - x') / ((1 - x' * Einv) * p) := by
  have h0 : 0 < 1 - x * Einv := by nlinarith
  rw [div_lt_div_iff₀ (mul_pos h0 hp) (mul_pos hx hp)]
  have : (Ey - x) * (1 - x' * Einv) < (Ey - x') * (1 - x * Einv) := by nlinarith
  nlinarith

end LS.AssetPricingTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Government debt and the Ricardian proposition

Ljungqvist and Sargent, §13.10.1, pp. 524–530 (with fns. 17–19).

The commodity space is the event tree of histories `h : List S` (the newest state first, as in
`LSCompleteMarkets`), with one-period state prices `Q h s ≥ 0` for a unit of consumption at the
successor `s :: h`. `ric_PV k F h = Σ_{h' ⊒ h, |h'| = |h| + k} q^t_{t+k}(h') F(h')` is the value
at `h` of the claim to `F` `k` periods ahead, `q` being the product (13.10.4) of the `Q`'s along
the path.

* (13.10.5)–(13.10.10) (`ric_iterate`, `eq_13_10_8`, `eq_13_10_9`, `eq_13_10_9_split`): the
  government's budget `b_{t−1} = τ − g + Σ_s Q b_t` iterated `k` times is
  `b_{t−1} = Σ_{j<k} PVⱼ(τ − g) + PV_k(b)`; under the transversality condition (13.10.10) the
  debt is the present value of the surpluses (13.10.9).
* Fn. 17 (`ric_PV_markov`): with Markov prices `Q h s = Q(s_t, s)` and state-dependent `g`,
  `PVⱼ g = Σ_{s'} Qʲ(s_t, s') g(s')`, the `Qⱼ` form of (13.10.9).
* (13.10.6) `eq_13_10_6`: with safe debt `Σ_s Q b = b/R₁`.
* p. 528 (`ric_surplus_somewhere`): positive debt must be backed by a primary surplus at some
  future node.
* (13.10.11)–(13.10.13) (`ric_iterate_le`, `eq_13_10_12`, `eq_13_10_13`): the household's
  budgets consolidate, under the arbitrage condition and the transversality conditions, to
  `Σ_j PVⱼ(c + τ) ≤ (p + y)N_{t−1} + b^d_{t−1}`.
* (13.10.14) and the Ricardian Proposition (`eq_13_10_14`, `ric_equilibrium_budget`): in
  equilibrium the household's present-value budget is `Σ PVⱼ c ≤ Σ PVⱼ(y − g)`, which involves
  no tax or debt variable, and `c = y − g` satisfies every sequential budget with equality
  under every tax and debt policy that satisfies the government's budget.
* (13.10.15) `eq_13_10_15`: `Σ Qⱼx = Rⱼ⁻¹Eₜx + covₜ(βʲu'(c_{t+j})/u'(cₜ), x)`.
* Fn. 19 `fn19_history_independent`: consumption does not depend on the history leading to a
  state.
-/

namespace LS.AssetPricingTheory

open Filter Topology Matrix

variable {S : Type*} [Fintype S]

/-- LS, (13.10.4) and (13.10.8), p. 526: the value at history `h` of a claim to `F` `k` periods
ahead, `∫ q^t_{t+k}(s^{t+k}) F(s^{t+k}) d(s^{t+k}|s^t)`, computed by backward recursion. -/
noncomputable def ric_PV (Q : List S → S → ℝ) : ℕ → (List S → ℝ) → List S → ℝ
  | 0, F => F
  | k + 1, F => fun h => ∑ s, Q h s * ric_PV Q k F (s :: h)

/-- `PVₖ` is additive. -/
theorem ric_PV_add (Q : List S → S → ℝ) (k : ℕ) (F G : List S → ℝ) (h : List S) :
    ric_PV Q k (fun h => F h + G h) h = ric_PV Q k F h + ric_PV Q k G h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [ric_PV, ih, mul_add, Finset.sum_add_distrib]

/-- `PVₖ` is subtractive. -/
theorem ric_PV_sub (Q : List S → S → ℝ) (k : ℕ) (F G : List S → ℝ) (h : List S) :
    ric_PV Q k (fun h => F h - G h) h = ric_PV Q k F h - ric_PV Q k G h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [ric_PV, ih, mul_sub, Finset.sum_sub_distrib]

/-- `PVₖ` commutes with finite sums. -/
theorem ric_PV_sum (Q : List S → S → ℝ) (k : ℕ) (n : ℕ) (F : ℕ → List S → ℝ) (h : List S) :
    ∑ j ∈ Finset.range n, ric_PV Q k (F j) h = ric_PV Q k (fun h => ∑ j ∈ Finset.range n, F j h) h
    := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [ric_PV, ← ih, Finset.mul_sum]
    exact Finset.sum_comm

/-- `PVₖ` is monotone when the state prices are nonnegative. -/
theorem ric_PV_mono {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s) (k : ℕ) {F G : List S → ℝ}
    (hFG : ∀ h, F h ≤ G h) (h : List S) : ric_PV Q k F h ≤ ric_PV Q k G h := by
  induction k generalizing h with
  | zero => exact hFG h
  | succ k ih =>
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih (s :: h)) (hQ h s)

/-- `PV_{k+1} F = PVₖ (PV₁ F)`: claims `k + 1` periods ahead are valued by iterating. -/
theorem ric_PV_succ (Q : List S → S → ℝ) (k : ℕ) (F : List S → ℝ) (h : List S) :
    ric_PV Q (k + 1) F h = ric_PV Q k (ric_PV Q 1 F) h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    change ∑ s, Q h s * ric_PV Q (k + 1) F (s :: h) =
      ∑ s, Q h s * ric_PV Q k (ric_PV Q 1 F) (s :: h)
    simp only [ih]

/-- Iterated substitution: if `X(h) = F(h) + Σ_s Q(h, s)X(s :: h)` at every node then
`X(h) = Σ_{j<k} PVⱼ F(h) + PV_k X(h)`. -/
theorem ric_iterate {Q : List S → S → ℝ} {F X : List S → ℝ}
    (hX : ∀ h, X h = F h + ∑ s, Q h s * X (s :: h)) (k : ℕ) (h : List S) :
    X h = ∑ j ∈ Finset.range k, ric_PV Q j F h + ric_PV Q k X h := by
  induction k generalizing h with
  | zero => simp [ric_PV]
  | succ k ih =>
    rw [hX h]
    simp only [ih]
    rw [Finset.sum_range_succ', ric_PV]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [ric_PV]
    ring

/-- LS, (13.10.7)–(13.10.8), pp. 526–527: one substitution of the next period's budget,
`b_{t−1} = (τₜ − gₜ) + ∫q^t_{t+1}(τ − g) + ∫q^t_{t+2}b_{t+1}`. -/
theorem eq_13_10_8 {Q : List S → S → ℝ} {τ g bprev : List S → ℝ}
    (hb : ∀ h, bprev h = τ h - g h + ∑ s, Q h s * bprev (s :: h)) (h : List S) :
    bprev h = (τ h - g h) + ric_PV Q 1 (fun h => τ h - g h) h + ric_PV Q 2 bprev h := by
  rw [ric_iterate (F := fun h => τ h - g h) hb 2 h]
  simp [Finset.sum_range_succ, ric_PV]

/-- LS, (13.10.9)–(13.10.10), pp. 527–528: if the government's budget constraint (13.10.7)
holds at every node and the transversality condition (13.10.10) holds at `h`
(`PV_k b → 0`), then the debt is the present value of the primary surpluses:
`Σ_{j<k} PVⱼ(τ − g)(h) → b_{t−1}(h)`. -/
theorem eq_13_10_9 {Q : List S → S → ℝ} {τ g bprev : List S → ℝ}
    (hb : ∀ h, bprev h = τ h - g h + ∑ s, Q h s * bprev (s :: h)) {h : List S}
    (htvc : Tendsto (fun k => ric_PV Q k bprev h) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j (fun h => τ h - g h) h) atTop
      (𝓝 (bprev h)) := by
  have e : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j (fun h => τ h - g h) h =
      bprev h - ric_PV Q k bprev h := fun k => by
    have := ric_iterate (F := fun h => τ h - g h) hb k h
    linarith
  simp only [e]
  simpa using (tendsto_const_nhds (x := bprev h)).sub htvc

/-- LS, (13.10.9), p. 527, second equality: when the present values of taxes and of spending
converge separately, `b_{t−1} = Σ PVⱼτ − Σ PVⱼg`. -/
theorem eq_13_10_9_split {Q : List S → S → ℝ} {τ g bprev : List S → ℝ}
    (hb : ∀ h, bprev h = τ h - g h + ∑ s, Q h s * bprev (s :: h)) {h : List S}
    (htvc : Tendsto (fun k => ric_PV Q k bprev h) atTop (𝓝 0)) {Tτ Tg : ℝ}
    (hτ : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j τ h) atTop (𝓝 Tτ))
    (hg : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j g h) atTop (𝓝 Tg)) :
    bprev h = Tτ - Tg := by
  have h1 := eq_13_10_9 hb htvc
  have e : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j (fun h => τ h - g h) h =
      ∑ j ∈ Finset.range k, ric_PV Q j τ h - ∑ j ∈ Finset.range k, ric_PV Q j g h := fun k => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => ric_PV_sub Q j τ g h
  simp only [e] at h1
  exact tendsto_nhds_unique h1 (hτ.sub hg)

/-- LS, fn. 17, p. 527: with Markov state prices `Q(h, s) = Q(sₜ, s)` and a state-dependent `F`,
`PVⱼF(h) = Σ_{s'} Qʲ(sₜ, s')f(s')` — the `j`-step pricing kernel `Qⱼ(s_{t+j}|sₜ)` of (13.10.3),
by exchanging the order of summation. -/
theorem ric_PV_markov [DecidableEq S] (Qm : Matrix S S ℝ) (s₀ : S) (f : S → ℝ) (k : ℕ)
    (h : List S) :
    ric_PV (fun h s => Qm (h.headD s₀) s) k (fun h => f (h.headD s₀)) h =
      (Qm ^ k *ᵥ f) (h.headD s₀) := by
  induction k generalizing h with
  | zero => simp [ric_PV]
  | succ k ih =>
    simp only [ric_PV, ih, List.headD_cons]
    rw [pow_succ', ← mulVec_mulVec]
    rfl

/-- LS, (13.10.6), p. 526: with one-period risk-free debt (`b(h, s) = b(h)` for every `s`),
`Σ_s Q(h, s)b(h, s) = b(h)/R₁(h)`, where `R₁(h)⁻¹ = Σ_s Q(h, s)`. -/
theorem eq_13_10_6 (Q : List S → S → ℝ) (b : List S → ℝ) (h : List S) :
    ∑ s, Q h s * b h = b h * ∑ s, Q h s := by
  rw [← Finset.sum_mul, mul_comm]

/-- If `F ≤ 0` at every node below `h`, then `PVₖ F(h) ≤ 0` (for `Q ≥ 0`). -/
theorem ric_PV_nonpos {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s) {F : List S → ℝ} (k : ℕ)
    {h : List S} (hF : ∀ l : List S, F (l ++ h) ≤ 0) : ric_PV Q k F h ≤ 0 := by
  induction k generalizing h with
  | zero => simpa [ric_PV] using hF []
  | succ k ih =>
    refine Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (hQ h s) (ih fun l => ?_)
    have := hF (l ++ [s])
    rwa [List.append_assoc, List.singleton_append] at this

/-- LS, p. 528: a government that starts with positive debt must run a primary surplus
`τ − g > 0` at some node of the future event tree. -/
theorem ric_surplus_somewhere {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s)
    {τ g bprev : List S → ℝ} (hb : ∀ h, bprev h = τ h - g h + ∑ s, Q h s * bprev (s :: h))
    {h : List S} (htvc : Tendsto (fun k => ric_PV Q k bprev h) atTop (𝓝 0))
    (hpos : 0 < bprev h) : ∃ l : List S, 0 < τ (l ++ h) - g (l ++ h) := by
  by_contra hc
  push Not at hc
  have hle : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j (fun h => τ h - g h) h ≤ 0 := fun k =>
    Finset.sum_nonpos fun j _ => ric_PV_nonpos hQ j hc
  have := le_of_tendsto' (eq_13_10_9 hb htvc) hle
  linarith

/-- Iterated substitution with inequalities: if `F(h) + Σ_s Q(h, s)X(s :: h) ≤ X(h)` at every node
and `Q ≥ 0`, then `Σ_{j<k} PVⱼF(h) + PV_kX(h) ≤ X(h)`. -/
theorem ric_iterate_le {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s) {F X : List S → ℝ}
    (hX : ∀ h, F h + ∑ s, Q h s * X (s :: h) ≤ X h) (k : ℕ) (h : List S) :
    ∑ j ∈ Finset.range k, ric_PV Q j F h + ric_PV Q k X h ≤ X h := by
  induction k generalizing h with
  | zero => simp [ric_PV]
  | succ k ih =>
    have eF : ∀ j, ric_PV Q (j + 1) F h = ∑ s, Q h s * ric_PV Q j F (s :: h) := fun j => rfl
    have eX : ric_PV Q (k + 1) X h = ∑ s, Q h s * ric_PV Q k X (s :: h) := rfl
    have e0 : ric_PV Q 0 F h = F h := rfl
    rw [Finset.sum_range_succ', eX]
    simp only [eF, e0]
    have hs : ∑ s, Q h s * (∑ j ∈ Finset.range k, ric_PV Q j F (s :: h) +
        ric_PV Q k X (s :: h)) ≤ ∑ s, Q h s * X (s :: h) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih (s :: h)) (hQ h s)
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hs
    rw [Finset.sum_comm] at hs
    linarith [hX h]

/-- LS, (13.10.11)–(13.10.12), p. 528: with wealth `W(h) = (p(h) + y(h))N_{t−1}(h) +
b^d_{t−1}(h)` and the arbitrage condition `p(h) = Σ_s Q(h, s)(p(s :: h) + y(s :: h))` (the
expression in braces in (13.10.12) is zero), the household's budget (13.10.11) is
`c + τ + Σ_s Q(h, s)W(s :: h) ≤ W(h)`. -/
theorem eq_13_10_12 {Q : List S → S → ℝ} {c τ p y N : List S → ℝ} {bd : List S → S → ℝ}
    {W : List S → ℝ} (hW : ∀ h s, W (s :: h) = (p (s :: h) + y (s :: h)) * N h + bd h s)
    (harb : ∀ h, p h = ∑ s, Q h s * (p (s :: h) + y (s :: h))) (h : List S)
    (hbud : c h + τ h + p h * N h + ∑ s, Q h s * bd h s ≤ W h) :
    c h + τ h + ∑ s, Q h s * W (s :: h) ≤ W h := by
  have e : ∑ s, Q h s * W (s :: h) = p h * N h + ∑ s, Q h s * bd h s := by
    simp only [hW, mul_add, Finset.sum_add_distrib, harb h]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  linarith

/-- LS, (13.10.13), p. 528: consolidating all future budgets, under the transversality
conditions (`PV_k W → 0`), the present value of consumption and taxes cannot exceed initial
wealth: if `Σ_{j<k} PVⱼ(c + τ)(h) → C` then `C ≤ W(h)`. -/
theorem eq_13_10_13 {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s) {c τ W : List S → ℝ}
    (hbud : ∀ h, c h + τ h + ∑ s, Q h s * W (s :: h) ≤ W h) {h : List S}
    (htvc : Tendsto (fun k => ric_PV Q k W h) atTop (𝓝 0)) {C : ℝ}
    (hC : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j (fun h => c h + τ h) h) atTop
      (𝓝 C)) : C ≤ W h := by
  have hle : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j (fun h => c h + τ h) h +
      ric_PV Q k W h ≤ W h := fun k => ric_iterate_le hQ hbud k h
  have := le_of_tendsto' (hC.add htvc) hle
  simpa using this

/-- LS, (13.10.14) and the Ricardian Proposition, pp. 529–530: in equilibrium
(`N_{t−1} = 1`, `b^d_{t−1} = b_{t−1}`, arbitrage pricing of the tree, the government's budget
(13.10.5) and the transversality conditions for the tree, the debt and the household's
wealth), if the present values of `c`, `τ`, `y`, `g` converge then
`Σ PVⱼ c ≤ Σ PVⱼ(y − g)`, an inequality in which no tax or debt variable appears. -/
theorem eq_13_10_14 {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s)
    {c τ g y p bprev : List S → ℝ}
    (hgov : ∀ h, bprev h = τ h - g h + ∑ s, Q h s * bprev (s :: h))
    (harb : ∀ h, p h = ∑ s, Q h s * (p (s :: h) + y (s :: h)))
    (hbud : ∀ h, c h + τ h + ∑ s, Q h s * ((p (s :: h) + y (s :: h)) * 1 + bprev (s :: h)) ≤
      (p h + y h) * 1 + bprev h) {h : List S}
    (htvcW : Tendsto (fun k => ric_PV Q k (fun h => (p h + y h) * 1 + bprev h) h) atTop (𝓝 0))
    (htvcp : Tendsto (fun k => ric_PV Q k (fun h => p h + y h) h) atTop (𝓝 0))
    (htvcb : Tendsto (fun k => ric_PV Q k bprev h) atTop (𝓝 0)) {Cc Cτ Cy Cg : ℝ}
    (hc : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j c h) atTop (𝓝 Cc))
    (hτ : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j τ h) atTop (𝓝 Cτ))
    (hy : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j y h) atTop (𝓝 Cy))
    (hg : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j g h) atTop (𝓝 Cg)) :
    Cc ≤ Cy - Cg := by
  -- the household's consolidated budget (13.10.13)
  have hsplit : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j (fun h => c h + τ h) h =
      ∑ j ∈ Finset.range k, ric_PV Q j c h + ∑ j ∈ Finset.range k, ric_PV Q j τ h := fun k => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => ric_PV_add Q j c τ h
  have h13 := eq_13_10_13 hQ hbud htvcW (C := Cc + Cτ) (by simpa only [hsplit] using hc.add hτ)
  -- the tree is worth the present value of its dividends
  have hZ : ∀ h, p h + y h = y h + ∑ s, Q h s * (p (s :: h) + y (s :: h)) := fun h => by
    rw [← harb h]
    ring
  have hfund : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j y h) atTop
      (𝓝 (p h + y h)) := by
    have e : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j y h =
        (p h + y h) - ric_PV Q k (fun h => p h + y h) h := fun k => by
      have := ric_iterate (F := y) (X := fun h => p h + y h) hZ k h
      linarith
    simp only [e]
    simpa using (tendsto_const_nhds (x := p h + y h)).sub htvcp
  have hpy : p h + y h = Cy := tendsto_nhds_unique hfund hy
  -- the government's present-value budget (13.10.9)
  have hb := eq_13_10_9_split hgov htvcb hτ hg
  rw [mul_one, hpy, hb] at h13
  linarith

/-- LS, p. 529 and the Ricardian Proposition, p. 530: under any tax and debt policy that satisfies
the government's budget (13.10.5) at `h`, the equilibrium allocation `c = y − g` with
`N_{t−1} = N_t = 1` and `b^d = b` satisfies the household's budget (13.10.11) with equality,
given arbitrage pricing of the tree. -/
theorem ric_equilibrium_budget {Q : List S → S → ℝ} {τ g y p : List S → ℝ}
    {b : List S → S → ℝ} {bprev : List S → ℝ} {h : List S}
    (hgov : bprev h = τ h - g h + ∑ s, Q h s * b h s) :
    (y h - g h) + τ h + p h * 1 + ∑ s, Q h s * b h s = (p h + y h) * 1 + bprev h := by
  rw [hgov]
  ring

/-- LS, (13.10.15), p. 530: `Σ_{s'} Qⱼ(s'|s)x(s') = Rⱼ(s)⁻¹ Eₜx + covₜ(βʲu'(c')/u'(c), x)`
(state-contingent prices discount by the risk-free rate plus a covariance term). -/
theorem eq_13_10_15 [DecidableEq S] {P : Matrix S S ℝ} {mu : S → ℝ} (β : ℝ) (j : ℕ) (s : S)
    (hrow : ∑ s', (P ^ j) s s' = 1) (x : S → ℝ) :
    ∑ s', sc_Q P mu β j s s' * x s' =
      ts_Rinv P mu β j s * apb_E ((P ^ j) s) x +
        apb_cov ((P ^ j) s) (fun s' => β ^ j * (mu s' / mu s)) x := by
  have hE : apb_E ((P ^ j) s) (fun s' => β ^ j * (mu s' / mu s)) = ts_Rinv P mu β j s := by
    unfold apb_E ts_Rinv
    simp only [mulVec, dotProduct, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [← hE, ← apb_E_mul_eq_add_cov hrow]
  unfold apb_E sc_Q
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- LS, fn. 19, p. 529: if the first-order conditions
`u'(cₜ)q(h) = βʲu'(c(h))π(h)` hold at two histories `h, h̃` with the same ratio `q/π` (the
prices (13.10.4) give `q/π = βʲu'(y − g)(s_{t+j})/u'(y − g)(sₜ)`, which depends only on the
final state) and `u'` is injective, then `c(h) = c(h̃)`. -/
theorem fn19_history_independent {du : ℝ → ℝ} (hdu : Function.Injective du) {mu0 β : ℝ}
    {j : ℕ} (hβ : β ≠ 0) {q qt pr prt c ct : ℝ} (hpr : pr ≠ 0) (hprt : prt ≠ 0)
    (h1 : mu0 * q = β ^ j * du c * pr) (h2 : mu0 * qt = β ^ j * du ct * prt)
    (hratio : q / pr = qt / prt) : c = ct := by
  apply hdu
  have hb : β ^ j ≠ 0 := pow_ne_zero _ hβ
  have e1 : du c = mu0 * (q / pr) / β ^ j := by
    field_simp
    linarith
  have e2 : du ct = mu0 * (qt / prt) / β ^ j := by
    field_simp
    linarith
  rw [e1, e2, hratio]

end LS.AssetPricingTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# No Ponzi schemes: Bohn's example

Ljungqvist and Sargent, §13.10.2, pp. 531–535 (with fns. 20–21 and Fig. 13.10.1).

Histories `h : List S` carry conditional probabilities `π(h, s)`; the conditional expectation
`Eₜ[F_{t+k}]` is `ric_PV π k F` (the present-value recursion with the probabilities in place of
prices). Consumption is `c = c̄ · y`, the state prices are (13.10.18),
`q̃(h, s) = βu'(c(s :: h))/u'(c(h)) π(h, s)`, and the government keeps the debt-income ratio
constant, `b(h) = R₁(h) b̄ y(h)`.

* (13.10.17) (`eq_13_10_17_identity`, `eq_13_10_17`): the value of the debt maturing `j + 1`
  periods ahead equals `b̄/(c̄u'(cₜ)) βʲEₜ[u'(c_{t+j})c_{t+j}]`, so the government's
  transversality condition follows from (13.10.16).
* Fn. 20 (`fn20_concave`, `fn20_counterexample`, `fn20_crra_identity`, `fn20_log`): the bound
  `u(c) ≥ u'(c)c` used to justify (13.10.16) needs `u(0) ≥ 0` (for concave `u`,
  `u(c) − u(0) ≥ u'(c)c`); it fails for the CRRA utility `(c^{1−γ} − 1)/(1 − γ)` with
  `γ ≥ 1` used right after. For that utility (13.10.16) holds anyway: `u'(c)c = (1 − γ)u(c) + 1`
  (`γ ≠ 1`) and `u'(c)c = 1` for `ln`.
* i.i.d. growth (`bohn_PV_iid`, `bohn_Rinv_pow`, `bohn_E_growth`): with i.i.d. growth
  `ỹ`, `R_j⁻¹ = (R₁⁻¹)ʲ` and `Eₜy_{t+j} = (Eỹ)ʲyₜ`.
* (13.10.19) (`eq_13_10_19_identity`, `eq_13_10_19`): `Eₜ[b_{t+j}/R_{j+1}] = b̄yₜ(Eỹ/R₁)ʲ`,
  which tends to `0`, `b̄yₜ` or `∞` as `R₁ >, =, < Eỹ`.
* (13.10.20) (`eq_13_10_20`, `eq_13_10_20_sign`): `Eₜ(τ_{t+j} − g_{t+j}) =
  [R₁ − E(ỹ)]b̄[E(ỹ)]^{j−1}yₜ`, with the sign of `R₁ − Eỹ`; `bohn_cov_sum_pos`: for `R₁ ≤ Eỹ` the
  covariance terms of (13.10.15) sum to at least `b_{t−1} − (τₜ − gₜ) = b̄yₜ > 0`.
* Fig. 13.10.1 (`fig_13_10_1_neutral`, `fig_13_10_1_certain`, `fig_13_10_1_below`): with two
  equally likely growth rates `1.01 ± σ` and `β = 0.98`, `R₁ = 1/β` at `γ = 0`, `R₁` rises with
  `γ` when `σ = 0`, and `R₁ < E(ỹ)` at `γ = 5`, `σ = 0.1`.
-/

namespace LS.AssetPricingTheory

open Filter Topology

variable {S : Type*} [Fintype S]

/-- Under probabilities, `Eₜ[1] = 1`. -/
theorem bohn_E_one {pr : List S → S → ℝ} (hpr : ∀ h, ∑ s, pr h s = 1) (k : ℕ) (h : List S) :
    ric_PV pr k (fun _ => 1) h = 1 := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih => simp [ric_PV, ih, hpr]

/-- `Eₜ[aF] = aEₜ[F]`. -/
theorem bohn_PV_smul (Q : List S → S → ℝ) (a : ℝ) (k : ℕ) (F : List S → ℝ) (h : List S) :
    ric_PV Q k (fun h => a * F h) h = a * ric_PV Q k F h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [ric_PV, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- Pricing with the stochastic discount factor: with `Q(h, s) = βm(s :: h)/m(h) π(h, s)`
(`m = u'(c) > 0`), `PVₖF(h) = βᵏ/m(h) Eₜ[m F]`. -/
theorem bohn_PV_sdf {pr : List S → S → ℝ} {m : List S → ℝ} (hm : ∀ h, 0 < m h) (β : ℝ) (k : ℕ)
    (F : List S → ℝ) (h : List S) :
    ric_PV (fun h s => β * (m (s :: h) / m h) * pr h s) k F h =
      β ^ k / m h * ric_PV pr k (fun h => m h * F h) h := by
  induction k generalizing h with
  | zero =>
    simp only [ric_PV, pow_zero]
    field_simp [(hm h).ne']
  | succ k ih =>
    simp only [ric_PV, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := (hm (s :: h)).ne'
    have := (hm h).ne'
    field_simp
    ring

/-- LS, (13.10.17)–(13.10.18), p. 532, the identity: with `Q` as in (13.10.18),
`R₁(h)⁻¹ = Σ_s Q(h, s)`, the debt policy `b(h) = R₁(h) b̄ y(h)` (`b(h)R₁(h)⁻¹ = b̄y(h)`) and
`c = c̄y` (`c̄ ≠ 0`), the value of the debt `b_{t+j}` maturing at `t + j + 1` is
`Σ q̃^t_{t+j+1} b_{t+j} = b̄/(c̄u'(cₜ)) βʲEₜ[u'(c_{t+j})c_{t+j}]`. -/
theorem eq_13_10_17_identity {pr : List S → S → ℝ} {m : List S → ℝ} (hm : ∀ h, 0 < m h)
    {β bbar cbar : ℝ} (hc : cbar ≠ 0) {y b : List S → ℝ}
    (hb : ∀ h, b h * ∑ s, β * (m (s :: h) / m h) * pr h s = bbar * y h) (j : ℕ) (h : List S) :
    ric_PV (fun h s => β * (m (s :: h) / m h) * pr h s) j
        (fun h' => ∑ s, β * (m (s :: h') / m h') * pr h' s * b h') h =
      bbar / (cbar * m h) * (β ^ j * ric_PV pr j (fun h' => m h' * (cbar * y h')) h) := by
  have e : (fun h' => ∑ s, β * (m (s :: h') / m h') * pr h' s * b h') =
      fun h' => (bbar / cbar) * (cbar * y h') := by
    funext h'
    rw [← Finset.sum_mul, mul_comm, hb h']
    field_simp
  rw [e, bohn_PV_sdf hm, show (fun h' => m h' * (bbar / cbar * (cbar * y h'))) =
    fun h' => bbar / cbar * (m h' * (cbar * y h')) from funext fun h' => by ring, bohn_PV_smul]
  field_simp

/-- LS, (13.10.17), p. 531: Bohn's debt policy satisfies the government's transversality
condition when (13.10.16) holds, `βʲEₜ[u'(c_{t+j})c_{t+j}] → 0`. -/
theorem eq_13_10_17 {pr : List S → S → ℝ} {m : List S → ℝ} (hm : ∀ h, 0 < m h)
    {β bbar cbar : ℝ} (hc : cbar ≠ 0) {y b : List S → ℝ}
    (hb : ∀ h, b h * ∑ s, β * (m (s :: h) / m h) * pr h s = bbar * y h) {h : List S}
    (h16 : Tendsto (fun j => β ^ j * ric_PV pr j (fun h' => m h' * (cbar * y h')) h) atTop
      (𝓝 0)) :
    Tendsto (fun j => ric_PV (fun h s => β * (m (s :: h) / m h) * pr h s) j
        (fun h' => ∑ s, β * (m (s :: h') / m h') * pr h' s * b h') h) atTop (𝓝 0) := by
  simp only [eq_13_10_17_identity hm hc hb]
  simpa using h16.const_mul (bbar / (cbar * m h))

/-- LS, fn. 20, p. 531, the corrected bound: for `u` concave on `[0, ∞)` with `u'(c)` at
`c > 0`, `u(c) − u(0) ≥ u'(c)c`; so `u(c) ≥ u'(c)c` needs `u(0) ≥ 0`. -/
theorem fn20_concave {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.Ici 0) u) {c du : ℝ} (hc : 0 < c)
    (hd : HasDerivAt u du c) : du * c ≤ u c - u 0 := by
  have := hu.le_slope_of_hasDerivAt (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hc.le) hc hd
  rw [slope_def_field, sub_zero, le_div_iff₀ hc] at this
  exact this

/-- LS, fn. 20, p. 531, as printed, fails for the utilities used next: with `u = ln` and with
the CRRA `u(c) = (c^{1−γ} − 1)/(1 − γ)` at `γ = 2` (i.e. `1 − 1/c`), `u(1) = 0 < 1 = u'(1)·1`,
so the termwise inequality `u(c) ≥ u'(c)c` behind (13.10.16) is false. -/
theorem fn20_counterexample :
    Real.log 1 < (1 / 1) * 1 ∧ ((1 : ℝ) ^ (1 - (2 : ℝ)) - 1) / (1 - 2) < (1 : ℝ) ^ (-(2 : ℝ)) * 1 :=
  by norm_num

/-- LS, fn. 20, p. 531: for the CRRA utility `u(c) = (c^{1−γ} − 1)/(1 − γ)`, `γ ≠ 1`, the
identity `u'(c)c = c^{−γ}c = (1 − γ)u(c) + 1` holds, so (13.10.16) follows from
`βʲEu(c_{t+j}) → 0` (bounded utility) and `βʲ → 0`. -/
theorem fn20_crra_identity {γ c : ℝ} (hγ : γ ≠ 1) (hc : 0 < c) :
    c ^ (-γ) * c = (1 - γ) * ((c ^ (1 - γ) - 1) / (1 - γ)) + 1 := by
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  rw [mul_div_assoc', mul_div_cancel_left₀ _ h1, sub_add_cancel, sub_eq_add_neg,
    Real.rpow_add hc, Real.rpow_one, mul_comm]

/-- LS, (13.10.16) for CRRA via `fn20_crra_identity`: if `βʲEₜ[u(c_{t+j})] → 0`, `0 ≤ β < 1`
and `π` are probabilities, then `βʲEₜ[u'(c_{t+j})c_{t+j}] → 0`. -/
theorem fn20_crra {pr : List S → S → ℝ} (hpr : ∀ h, ∑ s, pr h s = 1) {β γ : ℝ} (hγ : γ ≠ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c : List S → ℝ} (hc : ∀ h, 0 < c h) {h : List S}
    (hU : Tendsto (fun j => β ^ j * ric_PV pr j (fun h => (c h ^ (1 - γ) - 1) / (1 - γ)) h)
      atTop (𝓝 0)) :
    Tendsto (fun j => β ^ j * ric_PV pr j (fun h => c h ^ (-γ) * c h) h) atTop (𝓝 0) := by
  have e : ∀ j, β ^ j * ric_PV pr j (fun h => c h ^ (-γ) * c h) h =
      (1 - γ) * (β ^ j * ric_PV pr j (fun h => (c h ^ (1 - γ) - 1) / (1 - γ)) h) + β ^ j :=
    fun j => by
      have : (fun h => c h ^ (-γ) * c h) =
          fun h => (1 - γ) * ((c h ^ (1 - γ) - 1) / (1 - γ)) + 1 :=
        funext fun h => fn20_crra_identity hγ (hc h)
      rw [this, ric_PV_add, bohn_PV_smul, bohn_E_one hpr]
      ring
  simp only [e]
  simpa using (hU.const_mul (1 - γ)).add (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1)

/-- LS, (13.10.16) for `u = ln`: `u'(c)c = 1`, so `βʲEₜ[u'(c)c] = βʲ → 0`. -/
theorem fn20_log {pr : List S → S → ℝ} (hpr : ∀ h, ∑ s, pr h s = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {c : List S → ℝ} (hc : ∀ h, 0 < c h) (h : List S) :
    Tendsto (fun j => β ^ j * ric_PV pr j (fun h => 1 / c h * c h) h) atTop (𝓝 0) := by
  have : (fun h => 1 / c h * c h) = fun _ => (1 : ℝ) :=
    funext fun h => one_div_mul_cancel (hc h).ne'
  simp only [this, bohn_E_one hpr, mul_one]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1

/-- With i.i.d. one-period prices `Q(h, s) = q(s)`, `PVⱼ1 = (Σ_s q(s))ʲ`. -/
theorem bohn_PV_iid (q : S → ℝ) (j : ℕ) (h : List S) :
    ric_PV (fun _ s => q s) j (fun _ => 1) h = (∑ s, q s) ^ j := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih => simp [ric_PV, ih, ← Finset.sum_mul, pow_succ, mul_comm]

/-- LS, p. 532: with CRRA utility and i.i.d. growth `ỹ` (probabilities `ψ`),
`R_j⁻¹ = Eₜβʲ∏ỹ_{t+i}^{−γ} = (Eβỹ^{−γ})ʲ = R₁^{−j}`: the term structure is flat. -/
theorem bohn_Rinv_pow {ψ g : S → ℝ} {β γ : ℝ} (j : ℕ) (h : List S) :
    ric_PV (fun _ s => β * g s ^ (-γ) * ψ s) j (fun _ => 1) h =
      (∑ s, β * g s ^ (-γ) * ψ s) ^ j :=
  bohn_PV_iid _ j h

/-- LS, p. 533: with i.i.d. growth, `y(s :: h) = g(s)y(h)`, `Eₜy_{t+j} = (Eỹ)ʲyₜ`. -/
theorem bohn_E_growth {ψ g : S → ℝ} {y : List S → ℝ} (hy : ∀ h s, y (s :: h) = g s * y h)
    (j : ℕ) (h : List S) :
    ric_PV (fun _ s => ψ s) j y h = (∑ s, ψ s * g s) ^ j * y h := by
  induction j generalizing h with
  | zero => simp [ric_PV]
  | succ j ih =>
    simp only [ric_PV, ih, hy]
    set E := ∑ s, ψ s * g s
    have : ∀ s, ψ s * (E ^ j * (g s * y h)) = E ^ j * y h * (ψ s * g s) := fun s => by ring
    simp only [this, ← Finset.mul_sum]
    ring

/-- LS, (13.10.19), p. 533, the identity: with `b_{t+j} = R₁b̄y_{t+j}`, `R_{j+1} = R₁^{j+1}`
and `Eₜy_{t+j} = (Eỹ)ʲyₜ`, `Eₜ[b_{t+j}/R_{j+1}] = b̄yₜ(Eỹ/R₁)ʲ`. -/
theorem eq_13_10_19_identity {ψ g : S → ℝ} {y : List S → ℝ}
    (hy : ∀ h s, y (s :: h) = g s * y h) {R1 bbar : ℝ} (hR : 0 < R1) (j : ℕ) (h : List S) :
    ric_PV (fun _ s => ψ s) j (fun h => R1 * bbar * y h) h / R1 ^ (j + 1) =
      bbar * y h * ((∑ s, ψ s * g s) / R1) ^ j := by
  rw [bohn_PV_smul, bohn_E_growth hy, div_pow, pow_succ]
  field_simp

/-- LS, (13.10.19), p. 533: the discounted expected debt `b̄yₜ(Eỹ/R₁)ʲ` tends to `0` if
`R₁ > E(ỹ)`, to `b̄yₜ` if `R₁ = E(ỹ)`, and to `∞` if `R₁ < E(ỹ)` (for `b̄yₜ > 0`). -/
theorem eq_13_10_19 {R1 Eg K : ℝ} (hR : 0 < R1) (hE : 0 ≤ Eg) (hK : 0 < K) :
    (Eg < R1 → Tendsto (fun j : ℕ => K * (Eg / R1) ^ j) atTop (𝓝 0)) ∧
      (Eg = R1 → Tendsto (fun j : ℕ => K * (Eg / R1) ^ j) atTop (𝓝 K)) ∧
      (R1 < Eg → Tendsto (fun j : ℕ => K * (Eg / R1) ^ j) atTop atTop) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : Eg / R1 < 1 := (div_lt_one hR).2 h
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hE hR.le) h1).const_mul K
  · rw [h, div_self hR.ne']
    simp
  · have h1 : 1 < Eg / R1 := (one_lt_div hR).2 h
    exact (tendsto_pow_atTop_atTop_of_one_lt h1).const_mul_atTop hK

/-- LS, (13.10.20), p. 534, first equality: by the budget (13.10.6), with `b = R₁b̄y`, the
surplus at the successor `s` of `h` is `b(h) − b(s :: h)/R₁ = (R₁ − ỹ(s))b̄y(h)`. -/
theorem eq_13_10_20_budget {R1 bbar yh gs : ℝ} (hR : R1 ≠ 0) :
    R1 * bbar * yh - R1 * bbar * (gs * yh) / R1 = (R1 - gs) * bbar * yh := by
  field_simp

/-- LS, (13.10.20), p. 534: if the surplus at `s :: h` is `(R₁ − ỹ(s))b̄y(h)` and growth is
i.i.d., then `E_t(τ_{t+j+1} − g_{t+j+1}) = [R₁ − E(ỹ)]b̄[E(ỹ)]ʲyₜ`. -/
theorem eq_13_10_20 {ψ g : S → ℝ} (hψ : ∑ s, ψ s = 1) {y F : List S → ℝ}
    (hy : ∀ h s, y (s :: h) = g s * y h) {R1 bbar : ℝ}
    (hF : ∀ h s, F (s :: h) = (R1 - g s) * bbar * y h) (j : ℕ) (h : List S) :
    ric_PV (fun _ s => ψ s) (j + 1) F h = (R1 - ∑ s, ψ s * g s) * bbar *
      ((∑ s, ψ s * g s) ^ j * y h) := by
  rw [ric_PV_succ]
  have e : ric_PV (fun _ s => ψ s) 1 F = fun h' => (R1 - ∑ s, ψ s * g s) * bbar * y h' := by
    funext h'
    simp only [ric_PV, hF]
    have : ∀ s, ψ s * ((R1 - g s) * bbar * y h') = bbar * y h' * (R1 * ψ s - ψ s * g s) :=
      fun s => by ring
    simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, hψ]
    ring
  rw [e, show (fun h' => (R1 - ∑ s, ψ s * g s) * bbar * y h') =
    fun h' => ((R1 - ∑ s, ψ s * g s) * bbar) * y h' from rfl, bohn_PV_smul, bohn_E_growth hy]

/-- LS, (13.10.20), p. 534: the expected surplus `[R₁ − E(ỹ)]b̄[E(ỹ)]^{j}yₜ` is positive, zero or
negative as `R₁ >, =, < E(ỹ)` (for `b̄ > 0`, `Eỹ > 0`, `yₜ > 0`). -/
theorem eq_13_10_20_sign {R1 Eg bbar y : ℝ} (j : ℕ) (hb : 0 < bbar) (hE : 0 < Eg) (hy : 0 < y) :
    (Eg < R1 → 0 < (R1 - Eg) * bbar * (Eg ^ j * y)) ∧
      (Eg = R1 → (R1 - Eg) * bbar * (Eg ^ j * y) = 0) ∧
      (R1 < Eg → (R1 - Eg) * bbar * (Eg ^ j * y) < 0) := by
  have hp : 0 < bbar * (Eg ^ j * y) := mul_pos hb (mul_pos (pow_pos hE j) hy)
  refine ⟨fun h => ?_, fun h => by rw [h, sub_self, zero_mul, zero_mul], fun h => ?_⟩
  · rw [mul_assoc]
    exact mul_pos (by linarith) hp
  · rw [mul_assoc]
    exact mul_neg_of_neg_of_pos (by linarith) hp

/-- LS, p. 534: in (13.10.15), `b_{t−1} − (τₜ − gₜ) = Σ_j (Aⱼ + Cⱼ)` with `Aⱼ = Rⱼ⁻¹Eₜ(τ − g)`
and `Cⱼ` the covariance terms. If every `Aⱼ ≤ 0` (as for `R₁ ≤ E(ỹ)` by (13.10.20)) and the
covariance terms sum to `T_C`, then `T_C ≥ b_{t−1} − (τₜ − gₜ)`; here
`b_{t−1} − (τₜ − gₜ) = R₁b̄y_{t−1} − (R₁ − ỹₜ)b̄y_{t−1} = b̄yₜ > 0`. -/
theorem bohn_cov_sum_pos {A C : ℕ → ℝ} {B TC : ℝ}
    (hsum : Tendsto (fun k => ∑ j ∈ Finset.range k, (A j + C j)) atTop (𝓝 B))
    (hA : ∀ j, A j ≤ 0) (hC : Tendsto (fun k => ∑ j ∈ Finset.range k, C j) atTop (𝓝 TC)) :
    B ≤ TC := by
  refine le_of_tendsto_of_tendsto' hsum hC fun k => ?_
  rw [Finset.sum_add_distrib]
  linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.range k) => hA j]

/-- LS, p. 534: `b_{t−1} − (τₜ − gₜ) = b̄yₜ` under Bohn's policy (`yₜ = ỹₜy_{t−1}`). -/
theorem bohn_initial {R1 bbar ytm1 gt : ℝ} :
    R1 * bbar * ytm1 - (R1 - gt) * bbar * ytm1 = bbar * (gt * ytm1) := by ring

/-- LS, Fig. 13.10.1, p. 534: the risk-free rate `R₁ = [βE ỹ^{−γ}]⁻¹` with two equally likely
growth rates `1 + μ ± σ`. -/
noncomputable def fig_R1 (β μ σ γ : ℝ) : ℝ :=
  (β * ((1 / 2) * (1 + μ - σ) ^ (-γ) + (1 / 2) * (1 + μ + σ) ^ (-γ)))⁻¹

/-- LS, p. 533: for `γ = 0` (risk neutrality) `R₁ = β⁻¹` regardless of the uncertainty. -/
theorem fig_13_10_1_neutral (β μ σ : ℝ) : fig_R1 β μ σ 0 = β⁻¹ := by
  simp only [fig_R1, neg_zero, Real.rpow_zero]
  norm_num

/-- LS, p. 533: with no uncertainty (`σ = 0`) and growth `μ > 0`, `R₁ = (1 + μ)^γ/β` rises
strictly with `γ`. -/
theorem fig_13_10_1_certain {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) :
    StrictMono fun γ => fig_R1 β μ 0 γ := by
  have e : ∀ γ, fig_R1 β μ 0 γ = (1 + μ) ^ γ / β := fun γ => by
    simp only [fig_R1, sub_zero, add_zero]
    rw [Real.rpow_neg (by linarith)]
    have : (0 : ℝ) < (1 + μ) ^ γ := Real.rpow_pos_of_pos (by linarith) _
    field_simp
    ring
  intro γ γ' hγ
  simp only [e]
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt (by linarith) hγ) hβ

/-- LS, p. 533 and Fig. 13.10.1: at `β = 0.98`, `E(ỹ) = 1.01`, the risk-free rate falls below
the expected growth rate when risk aversion and the dispersion of growth are large:
`R₁ < 1.01` at `γ = 5`, `σ = 0.1`. -/
theorem fig_13_10_1_below : fig_R1 (98 / 100) (1 / 100) (1 / 10) 5 < 1 + 1 / 100 := by
  unfold fig_R1
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
    show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

end LS.AssetPricingTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Harrison–Kreps heterogeneous beliefs

Ljungqvist and Sargent, Appendix 13.A, pp. 535–541 (with fn. 23), and the operator of
Exercise 13.2(c).

The asset pays `d(s)` and investors of type `h` believe the transition matrix `Pₕ`; all are
risk neutral with discount factor `β`. `hk_val P d p s = Σ_{s'} P(s, s')(p(s') + d(s'))` is the
expected payoff of holding the asset from `s` to the next period.

* (13.A.1) `eq_13_A_1`: with one type, `p = βPₕ(p + d)` iff `p = (I − βPₕ)⁻¹βPₕd`.
* (13.A.2)–(13.A.3) `hk_Tmax`: the Harrison–Kreps operator `T p(s) = β max_h hk_val Pₕ d p s`;
  it is monotone and discounts (`hk_Tmax_mono`, `hk_Tmax_discount`: Blackwell's conditions,
  Exercise 13.2(c)), so it is a contraction of modulus `β` (`hk_Tmax_contraction`, via SLP
  Theorem 3.3) with a unique fixed point reached by iteration from any guess (`hk_Tmax_fixed`).
* (13.A.4) `hk_Tmin`: the pessimistic operator, with the same properties (`hk_Tmin_fixed`).
* p. 538 and p. 540: the optimistic price weakly exceeds each homogeneous-belief price,
  the pessimistic price lies weakly below each (`hk_le_max_price`, `hk_min_price_le`).
* The book's example (`hk_Pa`, `hk_Pb`, `β = 3/4`, `d = (0, 1)`): the invariant
  distributions `(4/7, 3/7)`, `(3/7, 4/7)` (`hk_invariant`); temporary and long-run optimism
  (`hk_optimism`); Table 13.A.1 exactly: `pₐ = (4/3, 11/9)`, `p_b = (16/11, 21/11)`,
  `p = (24/13, 27/13)` with the marginal investor of type `a` in state 1 and `b` in state 2,
  `p̂ₐ = (24/13, 22/13)`, `p̂_b = (22/13, 27/13)`, `p̌ = (1, 1)`
  (`hk_table_pa`, `hk_table_pb`, `hk_table_p`, `hk_table_phat`, `hk_table_pcheck`), the
  printed two-decimal values (`hk_table_rounding`), and the strict comparisons of the text
  (`hk_table_bubble`).
-/

namespace LS.AssetPricingTheory

open Matrix SargentStachurski.StochasticDiscounting StokeyLucasPrescott.MathematicalPreliminaries

variable {S : Type*} [Fintype S]

/-- The expected payoff `Σ_{s'} P(s, s')(p(s') + d(s'))`. -/
def hk_val (P : Matrix S S ℝ) (d p : S → ℝ) (s : S) : ℝ := ∑ s', P s s' * (p s' + d s')

/-- LS, (13.A.1), p. 537: with a single type of investor, `p = βPₕ(p + d)` has the unique
solution `p = (I − βPₕ)⁻¹βPₕd`. -/
theorem eq_13_A_1 [DecidableEq S] [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d p : S → ℝ) :
    (∀ s, p s = β * hk_val P d p s) ↔ p = (1 - β • P)⁻¹ *ᵥ ((β • P) *ᵥ d) := by
  rw [← eq_13_7_3 hP hsum hβ0 hβ1]
  constructor
  · intro h
    funext s
    rw [h s]
    simp only [hk_val, Pi.add_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s' _ => by ring
  · intro h s
    have := congrFun h s
    simp only [Pi.add_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib] at this
    rw [this, hk_val, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring

/-- LS, (13.A.2)–(13.A.3), p. 538: the Harrison–Kreps operator
`T p(s) = β max{hk_val Pₐ d p s, hk_val P_b d p s}`. -/
noncomputable def hk_Tmax (β : ℝ) (Pa Pb : Matrix S S ℝ) (d p : S → ℝ) (s : S) : ℝ :=
  β * max (hk_val Pa d p s) (hk_val Pb d p s)

/-- LS, (13.A.4), p. 540: the pessimistic operator `p̌(s) = β min{…}`. -/
noncomputable def hk_Tmin (β : ℝ) (Pa Pb : Matrix S S ℝ) (d p : S → ℝ) (s : S) : ℝ :=
  β * min (hk_val Pa d p s) (hk_val Pb d p s)

theorem hk_val_mono {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') (d : S → ℝ) {p q : S → ℝ}
    (hpq : p ≤ q) (s : S) : hk_val P d p s ≤ hk_val P d q s :=
  Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (by linarith [hpq s']) (hP s s')

theorem hk_val_add_const {P : Matrix S S ℝ} (hsum : ∀ s, ∑ s', P s s' = 1) (d p : S → ℝ)
    (a : ℝ) (s : S) : hk_val P d (fun x => p x + a) s = hk_val P d p s + a := by
  have : ∀ s', P s s' * (p s' + a + d s') = P s s' * (p s' + d s') + a * P s s' :=
    fun s' => by ring
  simp only [hk_val, this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]

/-- LS, Exercise 13.2(c), p. 545 (Blackwell's monotonicity): `p ≤ q ⇒ Tp ≤ Tq`. -/
theorem hk_Tmax_mono {Pa Pb : Matrix S S ℝ} (hPa : ∀ s s', 0 ≤ Pa s s')
    (hPb : ∀ s s', 0 ≤ Pb s s') {β : ℝ} (hβ : 0 ≤ β) (d : S → ℝ) {p q : S → ℝ} (hpq : p ≤ q) :
    hk_Tmax β Pa Pb d p ≤ hk_Tmax β Pa Pb d q := fun s =>
  mul_le_mul_of_nonneg_left (max_le_max (hk_val_mono hPa d hpq s) (hk_val_mono hPb d hpq s)) hβ

/-- LS, Exercise 13.2(c), p. 545 (Blackwell's discounting): `T(p + a) = Tp + βa`. -/
theorem hk_Tmax_discount {Pa Pb : Matrix S S ℝ} (hPa : ∀ s, ∑ s', Pa s s' = 1)
    (hPb : ∀ s, ∑ s', Pb s s' = 1) (β : ℝ) (d p : S → ℝ) (a : ℝ) (s : S) :
    hk_Tmax β Pa Pb d (fun x => p x + a) s = hk_Tmax β Pa Pb d p s + β * a := by
  simp only [hk_Tmax, hk_val_add_const hPa, hk_val_add_const hPb, max_add_add_right]
  ring

/-- The pessimistic operator is monotone. -/
theorem hk_Tmin_mono {Pa Pb : Matrix S S ℝ} (hPa : ∀ s s', 0 ≤ Pa s s')
    (hPb : ∀ s s', 0 ≤ Pb s s') {β : ℝ} (hβ : 0 ≤ β) (d : S → ℝ) {p q : S → ℝ} (hpq : p ≤ q) :
    hk_Tmin β Pa Pb d p ≤ hk_Tmin β Pa Pb d q := fun s =>
  mul_le_mul_of_nonneg_left (min_le_min (hk_val_mono hPa d hpq s) (hk_val_mono hPb d hpq s)) hβ

/-- The pessimistic operator discounts. -/
theorem hk_Tmin_discount {Pa Pb : Matrix S S ℝ} (hPa : ∀ s, ∑ s', Pa s s' = 1)
    (hPb : ∀ s, ∑ s', Pb s s' = 1) (β : ℝ) (d p : S → ℝ) (a : ℝ) (s : S) :
    hk_Tmin β Pa Pb d (fun x => p x + a) s = hk_Tmin β Pa Pb d p s + β * a := by
  simp only [hk_Tmin, hk_val_add_const hPa, hk_val_add_const hPb, min_add_add_right]
  ring

/-- LS, Exercise 13.2(c), p. 545: by Blackwell's sufficient conditions (SLP Theorem 3.3),
`‖Tp − Tq‖ ≤ β‖p − q‖` in the sup norm. -/
theorem hk_Tmax_contraction [Nonempty S] {Pa Pb : Matrix S S ℝ} (hPa0 : ∀ s s', 0 ≤ Pa s s')
    (hPb0 : ∀ s s', 0 ≤ Pb s s') (hPa : ∀ s, ∑ s', Pa s s' = 1) (hPb : ∀ s, ∑ s', Pb s s' = 1)
    {β : ℝ} (hβ : 0 ≤ β) (d : S → ℝ) {p q : S → ℝ} (hp : IsBdd p) (hq : IsBdd q) :
    supDist (hk_Tmax β Pa Pb d p) (hk_Tmax β Pa Pb d q) ≤ β * supDist p q :=
  theorem_3_3 (fun _ _ _ _ hfg => hk_Tmax_mono hPa0 hPb0 hβ d hfg)
    (fun f _ a _ s => le_of_eq (hk_Tmax_discount hPa hPb β d f a s)) hp hq

omit [Fintype S] in
/-- A monotone operator that discounts constants exactly shrinks sup-distances by `β`. -/
theorem hk_shrink {T : (S → ℝ) → (S → ℝ)} {β : ℝ}
    (hmono : ∀ p q : S → ℝ, p ≤ q → T p ≤ T q)
    (hdisc : ∀ (p : S → ℝ) (a : ℝ) (s : S), T (fun x => p x + a) s = T p s + β * a)
    (p q : S → ℝ) (D : ℝ) (hD : ∀ s, |p s - q s| ≤ D) (s : S) : |T p s - T q s| ≤ β * D := by
  have h1 : p ≤ fun x => q x + D := fun x => by linarith [(abs_le.1 (hD x)).2]
  have h2 : q ≤ fun x => p x + D := fun x => by linarith [(abs_le.1 (hD x)).1]
  have e1 := hmono _ _ h1 s
  have e2 := hmono _ _ h2 s
  rw [hdisc] at e1 e2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- LS, (13.A.3), p. 538: the Harrison–Kreps equation (13.A.2) has a unique solution, and the
iterates `p_{j+1} = T pⱼ` converge to it from any initial guess. -/
theorem hk_Tmax_fixed [Nonempty S] {Pa Pb : Matrix S S ℝ} (hPa0 : ∀ s s', 0 ≤ Pa s s')
    (hPb0 : ∀ s s', 0 ≤ Pb s s') (hPa : ∀ s, ∑ s', Pa s s' = 1) (hPb : ∀ s, ∑ s', Pb s s' = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d : S → ℝ) :
    ∃ p, hk_Tmax β Pa Pb d p = p ∧ (∀ q, hk_Tmax β Pa Pb d q = q → q = p) ∧
      ∀ p₀, Filter.Tendsto (fun n => (hk_Tmax β Pa Pb d)^[n] p₀) Filter.atTop (nhds p) :=
  apb_exists_unique_fixed hβ0 hβ1 (hk_shrink (fun _ _ h => hk_Tmax_mono hPa0 hPb0 hβ0 d h)
    (hk_Tmax_discount hPa hPb β d))

/-- LS, (13.A.4), p. 540: the pessimistic equation has a unique solution, computable by
iteration. -/
theorem hk_Tmin_fixed [Nonempty S] {Pa Pb : Matrix S S ℝ} (hPa0 : ∀ s s', 0 ≤ Pa s s')
    (hPb0 : ∀ s s', 0 ≤ Pb s s') (hPa : ∀ s, ∑ s', Pa s s' = 1) (hPb : ∀ s, ∑ s', Pb s s' = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d : S → ℝ) :
    ∃ p, hk_Tmin β Pa Pb d p = p ∧ (∀ q, hk_Tmin β Pa Pb d q = q → q = p) ∧
      ∀ p₀, Filter.Tendsto (fun n => (hk_Tmin β Pa Pb d)^[n] p₀) Filter.atTop (nhds p) :=
  apb_exists_unique_fixed hβ0 hβ1 (hk_shrink (fun _ _ h => hk_Tmin_mono hPa0 hPb0 hβ0 d h)
    (hk_Tmin_discount hPa hPb β d))

/-- LS, p. 538: the Harrison–Kreps price weakly exceeds the homogeneous-belief price of type
`a` (and, symmetrically, of type `b`): `p ≥ pₐ`. -/
theorem hk_le_max_price {Pa Pb : Matrix S S ℝ} (hPa0 : ∀ s s', 0 ≤ Pa s s')
    (hPa : ∀ s, ∑ s', Pa s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d p pa : S → ℝ}
    (hp : ∀ s, p s = hk_Tmax β Pa Pb d p s) (hpa : ∀ s, pa s = β * hk_val Pa d pa s) (s : S) :
    pa s ≤ p s := by
  have := apb_nonneg_of_le_mulVec hPa0 hPa hβ0 hβ1 (x := fun s => p s - pa s) (fun s => by
    have h1 : β * hk_val Pa d p s ≤ p s := by
      rw [hp s]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hβ0
    have e : β * ∑ s', Pa s s' * (p s' - pa s') = β * hk_val Pa d p s - β * hk_val Pa d pa s := by
      simp only [hk_val, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun s' _ => by ring
    rw [e]
    linarith [hpa s]) s
  linarith

/-- LS, p. 540: the pessimistic price lies weakly below the homogeneous-belief price of type `a`
(and, symmetrically, of type `b`): `p̌ ≤ pₐ`. -/
theorem hk_min_price_le {Pa Pb : Matrix S S ℝ} (hPa0 : ∀ s s', 0 ≤ Pa s s')
    (hPa : ∀ s, ∑ s', Pa s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d p pa : S → ℝ}
    (hp : ∀ s, p s = hk_Tmin β Pa Pb d p s) (hpa : ∀ s, pa s = β * hk_val Pa d pa s) (s : S) :
    p s ≤ pa s := by
  have := apb_nonneg_of_le_mulVec hPa0 hPa hβ0 hβ1 (x := fun s => pa s - p s) (fun s => by
    have h1 : p s ≤ β * hk_val Pa d p s := by
      rw [hp s]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hβ0
    have e : β * ∑ s', Pa s s' * (pa s' - p s') = β * hk_val Pa d pa s - β * hk_val Pa d p s := by
      simp only [hk_val, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun s' _ => by ring
    rw [e]
    linarith [hpa s]) s
  linarith

/-! ### The book's example (Table 13.A.1) -/

/-- LS, p. 535: type `a`'s beliefs `Pₐ = [1/2 1/2; 2/3 1/3]`. -/
noncomputable def hk_Pa : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 2 / 3, 1 / 3]

/-- LS, p. 536: type `b`'s beliefs `P_b = [2/3 1/3; 1/4 3/4]`. -/
noncomputable def hk_Pb : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 3, 1 / 3; 1 / 4, 3 / 4]

/-- LS, p. 535: the dividend `d = 0` in state 1 and `1` in state 2. -/
noncomputable def hk_d : Fin 2 → ℝ := ![0, 1]

/-- LS, p. 536: the invariant distributions are `πₐ = (4/7, 3/7) ≈ (.57, .43)` and
`π_b = (3/7, 4/7) ≈ (.43, .57)`. -/
theorem hk_invariant :
    ![(4 : ℝ) / 7, 3 / 7] ᵥ* hk_Pa = ![4 / 7, 3 / 7] ∧
      ![(3 : ℝ) / 7, 4 / 7] ᵥ* hk_Pb = ![3 / 7, 4 / 7] := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [hk_Pa, hk_Pb, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- LS, §13.A.1, p. 536: in state 1 type `a` puts more probability on the high dividend next
period, in state 2 type `b` does, and in the long run type `b` is the more optimistic. -/
theorem hk_optimism :
    hk_Pb 0 1 < hk_Pa 0 1 ∧ hk_Pa 1 1 < hk_Pb 1 1 ∧ (3 : ℝ) / 7 < 4 / 7 := by
  simp [hk_Pa, hk_Pb]
  norm_num

/-- LS, Table 13.A.1, row 1, p. 539: `pₐ = (4/3, 11/9)` solves (13.A.1) under `Pₐ`. -/
theorem hk_table_pa : ∀ s, ![(4 : ℝ) / 3, 11 / 9] s = 3 / 4 * hk_val hk_Pa hk_d ![4 / 3, 11 / 9] s
    := by
  intro s
  fin_cases s <;> simp [hk_val, hk_Pa, hk_d, Fin.sum_univ_two] <;> norm_num

/-- LS, Table 13.A.1, row 2, p. 539: `p_b = (16/11, 21/11)` solves (13.A.1) under `P_b`. -/
theorem hk_table_pb :
    ∀ s, ![(16 : ℝ) / 11, 21 / 11] s = 3 / 4 * hk_val hk_Pb hk_d ![16 / 11, 21 / 11] s := by
  intro s
  fin_cases s <;> simp [hk_val, hk_Pb, hk_d, Fin.sum_univ_two] <;> norm_num

/-- LS, Table 13.A.1, row 3, p. 539: `p = (24/13, 27/13)` solves (13.A.2); type `a` is the
marginal (more optimistic) investor in state 1 and type `b` in state 2. -/
theorem hk_table_p :
    (∀ s, ![(24 : ℝ) / 13, 27 / 13] s = hk_Tmax (3 / 4) hk_Pa hk_Pb hk_d ![24 / 13, 27 / 13] s) ∧
      hk_val hk_Pb hk_d ![24 / 13, 27 / 13] 0 < hk_val hk_Pa hk_d ![24 / 13, 27 / 13] 0 ∧
      hk_val hk_Pa hk_d ![24 / 13, 27 / 13] 1 < hk_val hk_Pb hk_d ![24 / 13, 27 / 13] 1 := by
  refine ⟨fun s => ?_, ?_, ?_⟩
  · fin_cases s <;> simp [hk_Tmax, hk_val, hk_Pa, hk_Pb, hk_d, Fin.sum_univ_two] <;> norm_num
  · simp [hk_val, hk_Pa, hk_Pb, hk_d, Fin.sum_univ_two]
    norm_num
  · simp [hk_val, hk_Pa, hk_Pb, hk_d, Fin.sum_univ_two]
    norm_num

/-- LS, Table 13.A.1, rows 4–5, pp. 538–539: `p̂ₐ = (p(1), βhk_val Pₐ(2)) = (24/13, 22/13)`,
`p̂_b = (βhk_val P_b(1), p(2)) = (22/13, 27/13)`, so `p̂ₐ(2) < p(2)` and `p̂_b(1) < p(1)`. -/
theorem hk_table_phat :
    3 / 4 * hk_val hk_Pa hk_d ![24 / 13, 27 / 13] 1 = 22 / 13 ∧
      3 / 4 * hk_val hk_Pb hk_d ![24 / 13, 27 / 13] 0 = 22 / 13 ∧
      (22 : ℝ) / 13 < 27 / 13 ∧ (22 : ℝ) / 13 < 24 / 13 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;>
    simp [hk_val, hk_Pa, hk_Pb, hk_d, Fin.sum_univ_two] <;> norm_num

/-- LS, Table 13.A.1, row 6, p. 539: `p̌ = (1, 1)` solves (13.A.4). -/
theorem hk_table_pcheck :
    ∀ s, ![(1 : ℝ), 1] s = hk_Tmin (3 / 4) hk_Pa hk_Pb hk_d ![1, 1] s := by
  intro s
  fin_cases s <;> simp [hk_Tmin, hk_val, hk_Pa, hk_Pb, hk_d, Fin.sum_univ_two] <;> norm_num

/-- LS, pp. 538 and 540: in the example the inequalities are strict: `p > max(pₐ, p_b)` (a
bubble: every investor values the asset above its fundamental value) and
`p̌ < min(pₐ, p_b)` in both states. -/
theorem hk_table_bubble :
    (4 : ℝ) / 3 < 24 / 13 ∧ (16 : ℝ) / 11 < 24 / 13 ∧ (11 : ℝ) / 9 < 27 / 13 ∧
      (21 : ℝ) / 11 < 27 / 13 ∧ (1 : ℝ) < 4 / 3 ∧ (1 : ℝ) < 16 / 11 ∧ (1 : ℝ) < 11 / 9 ∧
      (1 : ℝ) < 21 / 11 := by
  norm_num

/-- LS, Table 13.A.1, p. 539: the printed values are the exact prices rounded to two decimals
(`|exact − printed| < 0.005`). -/
theorem hk_table_rounding :
    |(4 : ℝ) / 3 - 1.33| < 0.005 ∧ |(11 : ℝ) / 9 - 1.22| < 0.005 ∧
      |(16 : ℝ) / 11 - 1.45| < 0.005 ∧ |(21 : ℝ) / 11 - 1.91| < 0.005 ∧
      |(24 : ℝ) / 13 - 1.85| < 0.005 ∧ |(27 : ℝ) / 13 - 2.08| < 0.005 ∧
      |(22 : ℝ) / 13 - 1.69| < 0.005 := by
  norm_num [abs_lt]

end LS.AssetPricingTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Gaussian asset-pricing model

Ljungqvist and Sargent, Appendix 13.B, pp. 541–543.

The state follows `s_{t+1} = As_t + Cw_{t+1}` with `Ew = 0` and `Eww' = I` (Gaussian in the
text; only these two moments are used, so `w` may have any law `ν` on `ℝᵐ` with them).

* (13.B.4)–(13.B.5) `eq_13_B_5`: substituting the pricing kernel
  `q⁰_t = βᵗu'(c_t)π(sᵗ)/u'(c₀)` gives `p₀ = E Σ βᵗ u'(c_t)/u'(c₀) d_t` (term by term).
* (13.B.6)–(13.B.9) `eq_13_B_9`: with quadratic utility, `u'(c) = b − c = S_f s` and
  `d = S_d s`, `u'(c_t)d_t = s'_t S_f'S_d s_t`.
* (13.B.10)–(13.B.11) `eq_13_B_11`: if `μ = S + βA'μA` and `σ = βσ + β tr(μCC')` then the
  quadratic value `V(s) = s'μs + σ` satisfies the Bellman equation
  `V(s) = s'Ss + βE V(As + Cw)`, the recursion whose solution is
  `α₀ = E₀Σβᵗs'_tSs_t` (here `S = S_f'S_d`). The second equation gives
  `σ = β tr(μCC')/(1 − β)` (`eq_13_B_11_sigma`). The moment computations are
  `gau_E_lin` (`E v'w = 0`) and `gau_E_quad` (`E w'Mw = tr M`).
-/

namespace LS.AssetPricingTheory

open Matrix MeasureTheory

variable {n m : Type*} [Fintype n] [Fintype m]

/-- LS, (13.B.4)–(13.B.5), p. 542: summing the dividend against the pricing kernel
`q(x) = βᵗu'(c(x))π(x)/u'(c₀)` over histories `x` gives `E[βᵗu'(c)/u'(c₀) d]`. -/
theorem eq_13_B_5 {X : Type*} [Fintype X] (β mu0 : ℝ) (t : ℕ) (mu π d : X → ℝ) :
    ∑ x, β ^ t * mu x * π x / mu0 * d x = ∑ x, π x * (β ^ t * (mu x / mu0) * d x) :=
  Finset.sum_congr rfl fun x _ => by ring

/-- LS, (13.B.9), p. 543: with `b − c_t = S_f s_t` and `d_t = S_d s_t`,
`(b − c_t)d_t = s'_t (S_f'S_d) s_t`, the outer product `S_f'S_d` being `vecMulVec S_f S_d`. -/
theorem eq_13_B_9 (Sb Sc Sd s : n → ℝ) :
    (Sb ⬝ᵥ s - Sc ⬝ᵥ s) * (Sd ⬝ᵥ s) = s ⬝ᵥ (vecMulVec (Sb - Sc) Sd *ᵥ s) := by
  rw [← sub_dotProduct]
  simp only [dotProduct, mulVec, vecMulVec, Matrix.of_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic form in coordinates, `w'Mw = ΣₖΣₗ Mₖₗ wₖwₗ`. -/
theorem gau_quad_coord (M : Matrix m m ℝ) (w : m → ℝ) :
    w ⬝ᵥ (M *ᵥ w) = ∑ k, ∑ l, M k l * (w k * w l) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The expansion `(a + Cw)'μ(a + Cw) = a'μa + (a'μC + (μa)'C)w + w'(C'μC)w`. -/
theorem gau_expand (μ : Matrix n n ℝ) (C : Matrix n m ℝ) (a : n → ℝ) (w : m → ℝ) :
    (a + C *ᵥ w) ⬝ᵥ (μ *ᵥ (a + C *ᵥ w)) =
      a ⬝ᵥ (μ *ᵥ a) + (a ᵥ* (μ * C) + (μ *ᵥ a) ᵥ* C) ⬝ᵥ w + w ⬝ᵥ ((Cᵀ * μ * C) *ᵥ w) := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct]
  have h1 : a ⬝ᵥ (μ *ᵥ (C *ᵥ w)) = (a ᵥ* (μ * C)) ⬝ᵥ w := by
    rw [mulVec_mulVec, dotProduct_mulVec]
  have h2 : (C *ᵥ w) ⬝ᵥ (μ *ᵥ a) = ((μ *ᵥ a) ᵥ* C) ⬝ᵥ w := by
    rw [dotProduct_comm, dotProduct_mulVec]
  have h3 : (C *ᵥ w) ⬝ᵥ (μ *ᵥ (C *ᵥ w)) = w ⬝ᵥ ((Cᵀ * μ * C) *ᵥ w) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, mulVec_mulVec,
      mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, h2, h3]
  ring

variable {ν : Measure (m → ℝ)} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- `E[v'w] = 0` when `Ewₖ = 0`. -/
theorem gau_E_lin (h1 : ∀ k, Integrable (fun w : m → ℝ => w k) ν)
    (hmean : ∀ k, ∫ w, w k ∂ν = 0) (v : m → ℝ) : ∫ w, v ⬝ᵥ w ∂ν = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun k _ => (h1 k).const_mul (v k)]
  simp [integral_const_mul, hmean]

omit [IsProbabilityMeasure ν] in
/-- `E[w'Mw] = tr M` when `Ewₖwₗ = δₖₗ`. -/
theorem gau_E_quad [DecidableEq m] (h2 : ∀ k l, Integrable (fun w : m → ℝ => w k * w l) ν)
    (hcov : ∀ k l, ∫ w, w k * w l ∂ν = if k = l then 1 else 0) (M : Matrix m m ℝ) :
    ∫ w, w ⬝ᵥ (M *ᵥ w) ∂ν = trace M := by
  simp only [gau_quad_coord]
  calc ∫ w, ∑ k, ∑ l, M k l * (w k * w l) ∂ν = ∑ k, ∫ w, ∑ l, M k l * (w k * w l) ∂ν :=
        integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (h2 k l).const_mul _
    _ = ∑ k, ∑ l, ∫ w, M k l * (w k * w l) ∂ν := Finset.sum_congr rfl fun k _ =>
        integral_finsetSum _ fun l _ => (h2 k l).const_mul _
    _ = trace M := by
        simp only [integral_const_mul, hcov, trace, diag]
        simp

omit [IsProbabilityMeasure ν] in
/-- A linear function `v'w` of the shock is integrable. -/
theorem gau_int_lin (h1 : ∀ k, Integrable (fun w : m → ℝ => w k) ν) (v : m → ℝ) :
    Integrable (fun w : m → ℝ => v ⬝ᵥ w) ν :=
  (integrable_finsetSum _ fun k _ => (h1 k).const_mul _ :
    Integrable (fun w : m → ℝ => ∑ k, v k * w k) ν)

omit [IsProbabilityMeasure ν] in
/-- A quadratic form `w'Mw` of the shock is integrable. -/
theorem gau_int_quad (h2 : ∀ k l, Integrable (fun w : m → ℝ => w k * w l) ν)
    (M : Matrix m m ℝ) : Integrable (fun w : m → ℝ => w ⬝ᵥ (M *ᵥ w)) ν := by
  rw [show (fun w : m → ℝ => w ⬝ᵥ (M *ᵥ w)) =
    fun w => ∑ k, ∑ l, M k l * (w k * w l) from funext fun w => gau_quad_coord _ w]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (h2 k l).const_mul _

/-- LS, (13.B.10)–(13.B.11), p. 543: if `μ = H + βA'μA` and `σ = βσ + β tr(μCC')`, then
`V(s) = s'μs + σ` satisfies `V(s) = s'Hs + βE V(As + Cw)`, for any shock law with
`Ew = 0` and `Eww' = I`. -/
theorem eq_13_B_11 [DecidableEq m] (h1 : ∀ k, Integrable (fun w : m → ℝ => w k) ν)
    (h2 : ∀ k l, Integrable (fun w : m → ℝ => w k * w l) ν)
    (hmean : ∀ k, ∫ w, w k ∂ν = 0)
    (hcov : ∀ k l, ∫ w, w k * w l ∂ν = if k = l then 1 else 0)
    {H μ A : Matrix n n ℝ} {C : Matrix n m ℝ} {β σ : ℝ} (hμ : μ = H + β • (Aᵀ * μ * A))
    (hσ : σ = β * σ + β * trace (μ * C * Cᵀ)) (s : n → ℝ) :
    s ⬝ᵥ (μ *ᵥ s) + σ =
      s ⬝ᵥ (H *ᵥ s) +
        β * ∫ w, ((A *ᵥ s + C *ᵥ w) ⬝ᵥ (μ *ᵥ (A *ᵥ s + C *ᵥ w)) + σ) ∂ν := by
  set a := A *ᵥ s
  set α := a ᵥ* (μ * C) + (μ *ᵥ a) ᵥ* C
  rw [show (fun w => (a + C *ᵥ w) ⬝ᵥ (μ *ᵥ (a + C *ᵥ w)) + σ) = fun w => a ⬝ᵥ (μ *ᵥ a) +
    α ⬝ᵥ w + w ⬝ᵥ ((Cᵀ * μ * C) *ᵥ w) + σ from funext fun w => by rw [gau_expand]]
  have i1 : Integrable (fun w : m → ℝ => a ⬝ᵥ (μ *ᵥ a) + α ⬝ᵥ w) ν :=
    (integrable_const _).add (gau_int_lin h1 α)
  have i2 : Integrable (fun w : m → ℝ => a ⬝ᵥ (μ *ᵥ a) + α ⬝ᵥ w +
      w ⬝ᵥ ((Cᵀ * μ * C) *ᵥ w)) ν := i1.add (gau_int_quad h2 _)
  rw [integral_add i2 (integrable_const σ), integral_add i1 (gau_int_quad h2 _),
    integral_add (integrable_const _) (gau_int_lin h1 α), integral_const, integral_const,
    probReal_univ, one_smul, one_smul, gau_E_lin h1 hmean, gau_E_quad h2 hcov]
  have htr : trace (Cᵀ * μ * C) = trace (μ * C * Cᵀ) := by
    rw [Matrix.mul_assoc, trace_mul_comm]
  have hq : (A *ᵥ s) ⬝ᵥ (μ *ᵥ (A *ᵥ s)) = s ⬝ᵥ ((Aᵀ * μ * A) *ᵥ s) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, mulVec_mulVec,
      mulVec_mulVec, Matrix.mul_assoc]
  rw [htr, hq]
  conv_lhs => rw [hμ, hσ]
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

omit [Fintype n] [Fintype m] in
/-- LS, (13.B.11), p. 543, second equation: `σ = βσ + β tr(μCC')` gives
`σ = β tr(μCC')/(1 − β)`. -/
theorem eq_13_B_11_sigma {β σ τr : ℝ} (hβ : β ≠ 1) (h : σ = β * σ + β * τr) :
    σ = β * τr / (1 - β) := by
  have : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  field_simp
  linarith

end LS.AssetPricingTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 13

Ljungqvist and Sargent, Exercises 13.1–13.5, pp. 544–548.

* 13.1 (Markov economy, CRRA, `C_{t+1} = λ_{t+1}C_t`): (a) Arrow prices `Qᵢⱼ = βPᵢⱼλ̄ⱼ^{−γ}`
  (`exercise_13_1_a`); (b) two-step prices `Q²` (`exercise_13_1_b`); (c) the tree price
  `p = wC`, `w = (I − βPΛ^{1−γ})⁻¹βPΛ^{1−γ}𝟙`, with `βPΛ^{1−γ} = QΛ` (`exercise_13_1_c`);
  (d)–(e) the call-option Bellman operator `TY(i, C) = max{wᵢC − p̌, Σⱼ QᵢⱼY(j, λ̄ⱼC)}` shrinks
  the `C`-weighted sup distance by the largest row sum `κ` of `βPΛ^{1−γ}`
  (`exercise_13_1_e`), so it has at most one solution with weighted-bounded differences when
  `κ < 1` (`exercise_13_1_e_unique`).
* 13.2: (a), (b) the counterparts of Table 13.A.1 (`exercise_13_2_a`, `exercise_13_2_b`);
  (c) Blackwell's conditions for the operator of (13.A.2) (`exercise_13_2_c`).
* 13.3 (consol): (a) the Euler equation (`exercise_13_3_a`); (b) `p(λ) = ζ(I − A)⁻¹A𝟙` with
  `A = βPΛ^{−γ}`, and `ρ(A) < 1` iff a unique positive price exists (`exercise_13_3_b`,
  `exercise_13_3_b_iff`); (c) call and (d) put options on the consol: their Bellman equations have
  unique solutions computed by iteration when the row sums of `A` are below one
  (`exercise_13_3_c`, `exercise_13_3_d`).
* 13.4 (deterministic baby Lucas): (a) `c_{t+1}/c_t = (Q(t, t+1)/β)^{−1/γ}` (`exercise_13_4_a`);
  (b) the constant growth factor with `X_t = φᵗX₀` (`exercise_13_4_b`); (c) the plan
  `c_t = (1 − ρ)gᵗ`, its time-0 budget and bond holdings `b_t = gᵗ` (`exercise_13_4_c`); (d) with
  `δ = β`, `γ = θ`, `g = φ` and prices are those that support `c ∝ X`, but `c = X` only if
  `X₀ = 1 − βφ^{1−γ}` (`exercise_13_4_d`, `exercise_13_4_d_cannot`).
* 13.5 (stochastic baby Lucas): (a) the first-order conditions force `c ∝ x`
  (`exercise_13_5_a_growth`, `exercise_13_5_a_euler`); the value `v = x + Qv` exists, is unique
  and positive (`exercise_13_5_a_value`); the plan `c = x/v(s₀)` with Arrow holdings
  `a(i → j) = v(j)/v(s₀)` satisfies the budgets (`exercise_13_5_a_budget`); (b) the prices are
  those that support `c ∝ x` (`exercise_13_5_b`).
-/

namespace LS.AssetPricingTheory

open Matrix Filter Topology SargentStachurski.StochasticDiscounting

/-! ### Exercise 13.1 -/

/-- LS, Exercise 13.1(a), p. 544: the price of the Arrow security paying in growth state `j`
next period is `Qᵢⱼ = βPᵢⱼU'(λ̄ⱼC)/U'(C) = βPᵢⱼλ̄ⱼ^{−γ}`. -/
theorem exercise_13_1_a {β P lam C γ : ℝ} (hlam : 0 < lam) (hC : 0 < C) :
    β * P * ((lam * C) ^ (-γ) / C ^ (-γ)) = β * P * lam ^ (-γ) := by
  rw [Real.mul_rpow hlam.le hC.le, mul_div_assoc, div_self (Real.rpow_pos_of_pos hC _).ne',
    mul_one]

/-- The one-step Arrow price matrix of Exercise 13.1, `Qᵢⱼ = βPᵢⱼλ̄ⱼ^{−γ}`. -/
noncomputable def ex_Q {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (β γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => β * P i j * lam j ^ (-γ)

/-- LS, Exercise 13.1(b), p. 544: the two-step Arrow price (from state `i` to state `j` in two
periods) is `Σₖ β²PᵢₖPₖⱼ(λ̄ₖλ̄ⱼ)^{−γ} = (Q²)ᵢⱼ`. -/
theorem exercise_13_1_b {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (β γ : ℝ) (i j : Fin n) :
    ∑ k, β ^ 2 * P i k * P k j * (lam k * lam j) ^ (-γ) = (ex_Q P lam β γ ^ 2) i j := by
  rw [show ex_Q P lam β γ ^ 2 = ex_Q P lam β γ * ex_Q P lam β γ from pow_two _, mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ex_Q, Matrix.of_apply]
  rw [Real.mul_rpow (hlam k).le (hlam j).le]
  ring

/-- LS, Exercise 13.1(c), p. 544: the tree price is `p(i, C) = wᵢC`, where (by the resolvent
formula) `w = (I − A)⁻¹A𝟙`, `A = βPΛ^{1−γ} = QΛ`, whenever `ρ(A) < 1`. -/
theorem exercise_13_1_c {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) {β γ : ℝ} (hρ : specRad (lt_growthA P lam β γ) < 1)
    (w : Fin n → ℝ) :
    (∀ i, w i = ∑ j, ex_Q P lam β γ i j * lam j * (w j + 1)) ↔
      w = (1 - lt_growthA P lam β γ)⁻¹ *ᵥ (lt_growthA P lam β γ *ᵥ fun _ => 1) := by
  have e : ∀ i j, ex_Q P lam β γ i j * lam j = lt_growthA P lam β γ i j := fun i j => by
    simp only [ex_Q, lt_growthA, Matrix.of_apply]
    rw [sub_eq_add_neg, add_comm, Real.rpow_add (hlam j), Real.rpow_one]
    ring
  simp only [e]
  exact lt_growth_unique hρ w

/-- LS, Exercise 13.1(d), p. 544: the Bellman operator for the infinite-horizon call option on
the tree struck at `p̌`: `TY(i, C) = max{wᵢC − p̌, Σⱼ QᵢⱼY(j, λ̄ⱼC)}`. -/
noncomputable def ex_callOp {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (lam w : Fin n → ℝ)
    (pcheck : ℝ) (Y : Fin n → ℝ → ℝ) (i : Fin n) (C : ℝ) : ℝ :=
  max (w i * C - pcheck) (∑ j, Q i j * Y j (lam j * C))

/-- LS, Exercise 13.1(e), p. 544: the operator `T` is a contraction in the `C`-weighted sup
distance: if `|Y₁ − Y₂|(j, C') ≤ DC'` for all `j` and `C' > 0`, then
`|TY₁ − TY₂|(i, C) ≤ κDC`, where `κ ≥ Σⱼ Qᵢⱼλ̄ⱼ` (the row sums of `βPΛ^{1−γ}`). -/
theorem exercise_13_1_e {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {κ : ℝ} (hκ : ∀ i, ∑ j, Q i j * lam j ≤ κ)
    (w : Fin n → ℝ) (pcheck : ℝ) {Y₁ Y₂ : Fin n → ℝ → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ j C', 0 < C' → |Y₁ j C' - Y₂ j C'| ≤ D * C') (i : Fin n) {C : ℝ} (hC : 0 < C) :
    |ex_callOp Q lam w pcheck Y₁ i C - ex_callOp Q lam w pcheck Y₂ i C| ≤ κ * D * C := by
  unfold ex_callOp
  rw [max_comm (w i * C - pcheck), max_comm (w i * C - pcheck)]
  refine (abs_max_sub_max_le_abs _ _ (w i * C - pcheck)).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |Q i j * Y₁ j (lam j * C) - Q i j * Y₂ j (lam j * C)|
      ≤ ∑ j, Q i j * lam j * (D * C) := Finset.sum_le_sum fun j _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hQ i j), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hQ i j)
        have := hD j (lam j * C) (mul_pos (hlam j) hC)
        linarith
    _ = (∑ j, Q i j * lam j) * (D * C) := by rw [Finset.sum_mul]
    _ ≤ κ * (D * C) := mul_le_mul_of_nonneg_right (hκ i) (mul_nonneg hD0 hC.le)
    _ = κ * D * C := by ring

/-- LS, Exercise 13.1(e), p. 544: when `κ < 1`, two solutions of the call-option Bellman
equation whose difference is bounded by `DC` coincide (for `C > 0`). -/
theorem exercise_13_1_e_unique {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hκ : ∀ i, ∑ j, Q i j * lam j ≤ κ) (w : Fin n → ℝ) (pcheck : ℝ)
    {Y₁ Y₂ : Fin n → ℝ → ℝ} (h₁ : ∀ i C, 0 < C → Y₁ i C = ex_callOp Q lam w pcheck Y₁ i C)
    (h₂ : ∀ i C, 0 < C → Y₂ i C = ex_callOp Q lam w pcheck Y₂ i C) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ j C', 0 < C' → |Y₁ j C' - Y₂ j C'| ≤ D * C') :
    ∀ i C, 0 < C → Y₁ i C = Y₂ i C := by
  have hk : ∀ k : ℕ, ∀ j C', 0 < C' → |Y₁ j C' - Y₂ j C'| ≤ κ ^ k * D * C' := by
    intro k
    induction k with
    | zero => simpa using hD
    | succ k ih =>
      intro j C' hC'
      rw [h₁ j C' hC', h₂ j C' hC']
      have := exercise_13_1_e hQ hlam hκ w pcheck (mul_nonneg (pow_nonneg hκ0 k) hD0) ih j hC'
      calc _ ≤ κ * (κ ^ k * D) * C' := this
        _ = κ ^ (k + 1) * D * C' := by ring
  intro i C hC
  have ht : Tendsto (fun k : ℕ => κ ^ k * D * C) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const D).mul_const C
  have h0 : |Y₁ i C - Y₂ i C| ≤ 0 := ge_of_tendsto' ht fun k => hk k i C hC
  have := abs_nonpos_iff.1 h0
  linarith

/-! ### Exercise 13.2 -/

/-- LS, Exercise 13.2(a), p. 545: with `Pₐ = [1/2 1/2; 3/4 1/4]`, `P_b = [3/4 1/4; 1/2 1/2]` and
`β = 3/4`: `pₐ = (24/19, 21/19)`, `p_b = (12/13, 15/13)`, the optimistic price
`p = (3/2, 3/2)` (type `a` marginal in state 1, `b` in state 2), `p̂ₐ(2) = p̂_b(1) = 21/16`,
and the pessimistic price `p̌ = (3/4, 3/4)`. -/
theorem exercise_13_2_a :
    let Pa : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 3 / 4, 1 / 4]
    let Pb : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 2, 1 / 2]
    (∀ s, ![(24 : ℝ) / 19, 21 / 19] s = 3 / 4 * hk_val Pa hk_d ![24 / 19, 21 / 19] s) ∧
    (∀ s, ![(12 : ℝ) / 13, 15 / 13] s = 3 / 4 * hk_val Pb hk_d ![12 / 13, 15 / 13] s) ∧
    (∀ s, ![(3 : ℝ) / 2, 3 / 2] s = hk_Tmax (3 / 4) Pa Pb hk_d ![3 / 2, 3 / 2] s) ∧
    hk_val Pb hk_d ![3 / 2, 3 / 2] 0 < hk_val Pa hk_d ![3 / 2, 3 / 2] 0 ∧
    hk_val Pa hk_d ![3 / 2, 3 / 2] 1 < hk_val Pb hk_d ![3 / 2, 3 / 2] 1 ∧
    3 / 4 * hk_val Pa hk_d ![3 / 2, 3 / 2] 1 = 21 / 16 ∧
    3 / 4 * hk_val Pb hk_d ![3 / 2, 3 / 2] 0 = 21 / 16 ∧
    (∀ s, ![(3 : ℝ) / 4, 3 / 4] s = hk_Tmin (3 / 4) Pa Pb hk_d ![3 / 4, 3 / 4] s) := by
  intro Pa Pb
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, ?_, ?_, ?_, ?_, fun s => ?_⟩ <;>
    try fin_cases s
  all_goals simp [Pa, Pb, hk_Tmax, hk_Tmin, hk_val, hk_d, Fin.sum_univ_two]
  all_goals norm_num

/-- LS, Exercise 13.2(b), p. 545: with `Pₐ = [1/2 1/2; 1/2 1/2]`, `P_b = [3/4 1/4; 2/3 1/3]` and
`β = 3/4`: `pₐ = (3/2, 3/2)`, `p_b = (4/5, 13/15)`, the optimistic price `p = pₐ` (type `a` is
marginal in both states), `p̂_b(1) = 21/16`, and the pessimistic price `p̌ = p_b`. -/
theorem exercise_13_2_b :
    let Pa : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
    let Pb : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 2 / 3, 1 / 3]
    (∀ s, ![(3 : ℝ) / 2, 3 / 2] s = 3 / 4 * hk_val Pa hk_d ![3 / 2, 3 / 2] s) ∧
    (∀ s, ![(4 : ℝ) / 5, 13 / 15] s = 3 / 4 * hk_val Pb hk_d ![4 / 5, 13 / 15] s) ∧
    (∀ s, ![(3 : ℝ) / 2, 3 / 2] s = hk_Tmax (3 / 4) Pa Pb hk_d ![3 / 2, 3 / 2] s) ∧
    (∀ s, hk_val Pb hk_d ![3 / 2, 3 / 2] s < hk_val Pa hk_d ![3 / 2, 3 / 2] s) ∧
    3 / 4 * hk_val Pb hk_d ![3 / 2, 3 / 2] 0 = 21 / 16 ∧
    (∀ s, ![(4 : ℝ) / 5, 13 / 15] s = hk_Tmin (3 / 4) Pa Pb hk_d ![4 / 5, 13 / 15] s) := by
  intro Pa Pb
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, ?_, fun s => ?_⟩ <;>
    try fin_cases s
  all_goals simp [Pa, Pb, hk_Tmax, hk_Tmin, hk_val, hk_d, Fin.sum_univ_two]
  all_goals norm_num

/-- LS, Exercise 13.2(c), p. 545: the operator `T` of (13.A.2) satisfies Blackwell's sufficient
conditions — monotonicity and discounting `T(p + a) = Tp + βa` — and hence is a contraction of
modulus `β` in the sup norm. -/
theorem exercise_13_2_c {S : Type*} [Fintype S] [Nonempty S] {Pa Pb : Matrix S S ℝ}
    (hPa0 : ∀ s s', 0 ≤ Pa s s') (hPb0 : ∀ s s', 0 ≤ Pb s s') (hPa : ∀ s, ∑ s', Pa s s' = 1)
    (hPb : ∀ s, ∑ s', Pb s s' = 1) {β : ℝ} (hβ : 0 ≤ β) (d : S → ℝ) :
    (∀ p q : S → ℝ, p ≤ q → hk_Tmax β Pa Pb d p ≤ hk_Tmax β Pa Pb d q) ∧
      (∀ (p : S → ℝ) (a : ℝ) (s : S),
        hk_Tmax β Pa Pb d (fun x => p x + a) s = hk_Tmax β Pa Pb d p s + β * a) ∧
      ∀ p q : S → ℝ, StokeyLucasPrescott.MathematicalPreliminaries.IsBdd p →
        StokeyLucasPrescott.MathematicalPreliminaries.IsBdd q →
        StokeyLucasPrescott.MathematicalPreliminaries.supDist (hk_Tmax β Pa Pb d p)
          (hk_Tmax β Pa Pb d q) ≤ β * StokeyLucasPrescott.MathematicalPreliminaries.supDist p q :=
  ⟨fun _ _ h => hk_Tmax_mono hPa0 hPb0 hβ d h, hk_Tmax_discount hPa hPb β d,
    fun _ _ hp hq => hk_Tmax_contraction hPa0 hPb0 hPa hPb hβ d hp hq⟩

/-! ### Exercise 13.3 -/

/-- LS, Exercise 13.3(a), p. 546: an investor who takes the consol price process and her own
consumption plan as given, and is at an interior optimum in her consol holding `N`, satisfies
`u'(c_t)p_t = βE_t[u'(c_{t+1})(ζ + p_{t+1})]` ((13.2.5) with dividend `ζ`). -/
theorem exercise_13_3_a {S : Type*} [Fintype S] {u : ℝ → ℝ} {V : S → ℝ → ℝ} {pr p' du' : S → ℝ}
    {β A Rinv p L N du ζ : ℝ} (hu : HasDerivAt u du (A - Rinv * L - p * N))
    (hV : ∀ s, HasDerivAt (V s) (du' s) (L + (p' s + ζ) * N))
    (hmax : IsLocalMax (fun N' => eu_obj u V pr p' (fun _ => ζ) β A Rinv p L N') N) :
    du * p = β * ∑ s, pr s * ((ζ + p' s) * du' s) :=
  eq_13_2_5 hu hV hmax

/-- LS, Exercise 13.3(b), p. 546: with `c_{t+1} = λ_{t+1}c_t` the stochastic discount factor is
`λ^{−γ} = λ^{1−(γ+1)}`, so the consol price `p(λ)` solves
`p_i = Σⱼ Aᵢⱼ(ζ + pⱼ)`, `A = βPΛ^{−γ}` (`lt_growthA` at `γ + 1`). When `ρ(A) < 1` its unique
solution is `p = ζ(I − A)⁻¹A𝟙`. -/
theorem exercise_13_3_b {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {β γ ζ : ℝ} (hζ : ζ ≠ 0) (hρ : specRad (lt_growthA P lam β (γ + 1)) < 1) (p : Fin n → ℝ) :
    (∀ i, p i = ∑ j, lt_growthA P lam β (γ + 1) i j * (ζ + p j)) ↔
      p = ζ • ((1 - lt_growthA P lam β (γ + 1))⁻¹ *ᵥ (lt_growthA P lam β (γ + 1) *ᵥ fun _ => 1))
      := by
  have e := lt_growth_unique hρ (fun i => p i / ζ)
  constructor
  · intro h
    have hw : ∀ i, p i / ζ = ∑ j, lt_growthA P lam β (γ + 1) i j * (p j / ζ + 1) := fun i => by
      rw [h i, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp; ring
    have := e.1 hw
    funext i
    have hi := congrFun this i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [← hi]
    field_simp
  · intro h
    have hw : (fun i => p i / ζ) =
        (1 - lt_growthA P lam β (γ + 1))⁻¹ *ᵥ (lt_growthA P lam β (γ + 1) *ᵥ fun _ => 1) := by
      funext i
      rw [h]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have := e.2 hw
    intro i
    have hi := this i
    have hpi : p i = ζ * (p i / ζ) := by field_simp
    rw [hpi, hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp; ring

/-- LS, Exercise 13.3(b), p. 546: with growth rates `λ > 0`, `β > 0` and a Markov `P`,
`ρ(βPΛ^{−γ}) < 1` is necessary and sufficient for a unique positive consol price-coupon
ratio. -/
theorem exercise_13_3_b_iff {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P)
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    specRad (lt_growthA P lam β (γ + 1)) < 1 ↔
      ∃! w : Fin n → ℝ, (∀ i, 0 < w i) ∧
        IsExDivPrice (lt_growthA P lam β (γ + 1)) (fun _ => 1) w :=
  lt_growth_iff hP hlam hβ (γ + 1)

/-- An operator `w ↦ max(g, Aw)` (`A ≥ 0` with row sums at most `κ`) shrinks sup distances by
`κ`. -/
theorem ex_option_shrink {S : Type*} [Fintype S] {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {κ : ℝ} (hκ : ∀ i, ∑ j, A i j ≤ κ) (g : S → ℝ) (f f' : S → ℝ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ s, |f s - f' s| ≤ D) (i : S) :
    |max (g i) (∑ j, A i j * f j) - max (g i) (∑ j, A i j * f' j)| ≤ κ * D := by
  rw [max_comm (g i), max_comm (g i)]
  refine (abs_max_sub_max_le_abs _ _ (g i)).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |A i j * f j - A i j * f' j| ≤ ∑ j, A i j * D := Finset.sum_le_sum fun j _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hA i j)]
        exact mul_le_mul_of_nonneg_left (hD j) (hA i j)
    _ = (∑ j, A i j) * D := by rw [Finset.sum_mul]
    _ ≤ κ * D := mul_le_mul_of_nonneg_right (hκ i) hD0

/-- An operator `w ↦ max(g, Aw)` with nonnegative `A` whose row sums are at most `κ < 1` has a
unique fixed point, reached by iteration from any start. -/
theorem ex_option_fixed {S : Type*} [Fintype S] [Nonempty S] {A : Matrix S S ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hκ : ∀ i, ∑ j, A i j ≤ κ)
    (g : S → ℝ) :
    ∃ w, (fun i => max (g i) (∑ j, A i j * w j)) = w ∧
      (∀ w', (fun i => max (g i) (∑ j, A i j * w' j)) = w' → w' = w) ∧
      ∀ w₀, Tendsto (fun k => (fun f : S → ℝ => fun i => max (g i) (∑ j, A i j * f j))^[k] w₀)
        atTop (𝓝 w) := by
  refine apb_exists_unique_fixed hκ0 hκ1 fun f f' D hD s => ?_
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD s)
  exact ex_option_shrink hA hκ g f f' D hD0 hD s

/-- LS, Exercise 13.3(c), p. 546: the infinite-horizon call option on the consol struck at
`p_S` satisfies `w(λᵢ) = max{p(λᵢ) − p_S, Σⱼ Aᵢⱼw(λⱼ)}`, `A = βPΛ^{−γ}`; when every row sum of
`A` (the one-period bond price `R₁(λᵢ)⁻¹`) is at most `κ < 1`, this Bellman equation has a
unique solution, the limit of successive approximations. -/
theorem exercise_13_3_c {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {β γ κ : ℝ} (hβ : 0 ≤ β)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hκ : ∀ i, ∑ j, lt_growthA P lam β (γ + 1) i j ≤ κ)
    (p : Fin n → ℝ) (pS : ℝ) :
    ∃ w, (fun i => max (p i - pS) (∑ j, lt_growthA P lam β (γ + 1) i j * w j)) = w ∧
      (∀ w', (fun i => max (p i - pS) (∑ j, lt_growthA P lam β (γ + 1) i j * w' j)) = w' →
        w' = w) ∧
      ∀ w₀, Tendsto (fun k => (fun f : Fin n → ℝ => fun i => max (p i - pS)
        (∑ j, lt_growthA P lam β (γ + 1) i j * f j))^[k] w₀) atTop (𝓝 w) :=
  ex_option_fixed (fun i j => mul_nonneg hβ (mul_nonneg (hP i j)
    (Real.rpow_pos_of_pos (hlam j) _).le)) hκ0 hκ1 hκ (fun i => p i - pS)

/-- LS, Exercise 13.3(d), p. 547: the infinite-horizon put option on the consol,
`J(λᵢ) = max{p_S − p(λᵢ), Σⱼ AᵢⱼJ(λⱼ)}`, likewise has a unique solution computed by
iteration. -/
theorem exercise_13_3_d {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {β γ κ : ℝ} (hβ : 0 ≤ β)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hκ : ∀ i, ∑ j, lt_growthA P lam β (γ + 1) i j ≤ κ)
    (p : Fin n → ℝ) (pS : ℝ) :
    ∃ J, (fun i => max (pS - p i) (∑ j, lt_growthA P lam β (γ + 1) i j * J j)) = J ∧
      (∀ J', (fun i => max (pS - p i) (∑ j, lt_growthA P lam β (γ + 1) i j * J' j)) = J' →
        J' = J) ∧
      ∀ J₀, Tendsto (fun k => (fun f : Fin n → ℝ => fun i => max (pS - p i)
        (∑ j, lt_growthA P lam β (γ + 1) i j * f j))^[k] J₀) atTop (𝓝 J) :=
  ex_option_fixed (fun i j => mul_nonneg hβ (mul_nonneg (hP i j)
    (Real.rpow_pos_of_pos (hlam j) _).le)) hκ0 hκ1 hκ (fun i => pS - p i)

/-! ### Exercise 13.4 -/

/-- For `x, y > 0` and `γ ≠ 0`: `x^{−γ} = y ↔ x = y^{−1/γ}`. -/
theorem ex_rpow_neg_iff {x y γ : ℝ} (hx : 0 < x) (hy : 0 < y) (hγ : γ ≠ 0) :
    x ^ (-γ) = y ↔ x = y ^ (-1 / γ) := by
  constructor
  · rintro rfl
    rw [← Real.rpow_mul hx.le]
    field_simp
    simp
  · rintro rfl
    rw [← Real.rpow_mul hy.le]
    field_simp
    simp

/-- LS, Exercise 13.4(a), p. 547: the first-order condition
`βᵗ⁺¹c_{t+1}^{−γ} = Q(t, t+1)βᵗc_t^{−γ}` is equivalent to
`c_{t+1}/c_t = (δX_{t+1}^{−θ}X_t^{θ}/β)^{−1/γ}` (for `Q = δ(X_{t+1}/X_t)^{−θ}`). -/
theorem exercise_13_4_a {β δ θ γ c c' X X' : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hγ : γ ≠ 0)
    (hc : 0 < c) (hc' : 0 < c') (hX : 0 < X) (hX' : 0 < X') :
    β * c' ^ (-γ) = δ * (X' / X) ^ (-θ) * c ^ (-γ) ↔
      c' / c = (δ * X' ^ (-θ) * X ^ θ / β) ^ (-1 / γ) := by
  have hcpos : 0 < c ^ (-γ) := Real.rpow_pos_of_pos hc _
  have hQ : δ * (X' / X) ^ (-θ) = δ * X' ^ (-θ) * X ^ θ := by
    rw [Real.div_rpow hX'.le hX.le, Real.rpow_neg hX.le, div_inv_eq_mul, mul_assoc]
  rw [← ex_rpow_neg_iff (div_pos hc' hc) (div_pos (by positivity) hβ) hγ,
    Real.div_rpow hc'.le hc.le, ← hQ]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- LS, Exercise 13.4(b), p. 547: with `X_t = φᵗX₀`, `Q(t, t+1) = δφ^{−θ}` for every `t`, so the
optimal growth factor `c_{t+1}/c_t = (δφ^{−θ}/β)^{−1/γ}` is constant. -/
theorem exercise_13_4_b {δ θ φ X0 : ℝ} (hφ : 0 < φ) (hX0 : 0 < X0) (t : ℕ) :
    δ * (φ ^ (t + 1) * X0 / (φ ^ t * X0)) ^ (-θ) = δ * φ ^ (-θ) := by
  have : φ ^ (t + 1) * X0 / (φ ^ t * X0) = φ := by
    rw [pow_succ]
    field_simp
  rw [this]

/-- LS, Exercise 13.4(c), p. 548: with `Q = δφ^{−θ} > 0`, growth factor `g > 0` and
`ρ = Qg ∈ [0, 1)` (the condition for the objects to be well defined), the plan
`c_t = (1 − ρ)gᵗ` exhausts the time-0 budget `Σ_t Qᵗc_t = 1`, grows at `g`, and is financed by
holding `b_t = gᵗ` one-period bonds: `c_t + Qb_{t+1} = b_t`, `b₀ = 1`. -/
theorem exercise_13_4_c {Q g : ℝ} (hρ0 : 0 ≤ Q * g) (hρ1 : Q * g < 1) :
    HasSum (fun t : ℕ => Q ^ t * ((1 - Q * g) * g ^ t)) 1 ∧
      (∀ t : ℕ, (1 - Q * g) * g ^ (t + 1) = g * ((1 - Q * g) * g ^ t)) ∧
      (∀ t : ℕ, (1 - Q * g) * g ^ t + Q * g ^ (t + 1) = g ^ t) ∧ g ^ 0 = 1 := by
  refine ⟨?_, fun t => by ring, fun t => by ring, pow_zero g⟩
  have h := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (1 - Q * g)
  have e : (1 - Q * g) * (1 - Q * g)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  rw [e] at h
  convert h using 1
  funext t
  rw [mul_pow]
  ring

/-- LS, Exercise 13.4(d), p. 548: with `δ = β` and `γ = θ` the growth factor is
`g = (βφ^{−γ}/β)^{−1/γ} = φ`, so `c_t ∝ X_t`, and the bond price equals
`β(c_{t+1}/c_t)^{−γ}`: the prices are those that would support the consumption of a
representative consumer whose consumption is proportional to `X`. -/
theorem exercise_13_4_d {β φ γ : ℝ} (hβ : 0 < β) (hφ : 0 < φ) (hγ : γ ≠ 0) :
    (β * φ ^ (-γ) / β) ^ (-1 / γ) = φ ∧ β * φ ^ (-γ) = β * (φ ^ (1 : ℕ)) ^ (-γ) := by
  refine ⟨?_, by rw [pow_one]⟩
  rw [mul_div_cancel_left₀ _ hβ.ne']
  exact ((ex_rpow_neg_iff hφ (Real.rpow_pos_of_pos hφ _) hγ).1 rfl).symm

/-- LS, Exercise 13.4(d), p. 548: the consumer is not literally a representative consumer of an
economy with endowment `X`: her plan `c_t = (1 − ρ)φᵗ` equals `X_t = φᵗX₀` at every date iff
`X₀ = 1 − ρ`, `ρ = βφ^{1−γ}`. -/
theorem exercise_13_4_d_cannot (φ ρ X0 : ℝ) :
    (∀ t : ℕ, (1 - ρ) * φ ^ t = φ ^ t * X0) ↔ X0 = 1 - ρ := by
  constructor
  · intro h
    have := h 0
    simp at this
    linarith
  · rintro rfl t
    ring

/-! ### Exercise 13.5 -/

/-- LS, Exercise 13.5(a), p. 548: the first-order conditions
`Qᵢⱼu'(cᵢ) = βPᵢⱼu'(cⱼ)` with `Qᵢⱼ = β(xⱼ/xᵢ)^{−γ}Pᵢⱼ`, `Pᵢⱼ > 0` and CRRA `u'(c) = c^{−γ}`
(`γ ≠ 0`) force `cⱼ/cᵢ = xⱼ/xᵢ`: consumption is proportional to `x`. -/
theorem exercise_13_5_a_growth {β γ P ci cj xi xj : ℝ} (hβ : 0 < β) (hγ : γ ≠ 0) (hP : 0 < P)
    (hci : 0 < ci) (hcj : 0 < cj) (hxi : 0 < xi) (hxj : 0 < xj)
    (h : β * (xj / xi) ^ (-γ) * P * ci ^ (-γ) = β * P * cj ^ (-γ)) : cj / ci = xj / xi := by
  have h1 : (cj / ci) ^ (-γ) = (xj / xi) ^ (-γ) := by
    rw [Real.div_rpow hcj.le hci.le]
    have := Real.rpow_pos_of_pos hci (-γ)
    field_simp
    nlinarith [mul_pos hβ hP]
  have h2 := (ex_rpow_neg_iff (div_pos hcj hci) (Real.rpow_pos_of_pos (div_pos hxj hxi) _) hγ).1
    h1
  rw [h2, ← (ex_rpow_neg_iff (div_pos hxj hxi) (Real.rpow_pos_of_pos (div_pos hxj hxi) _)
    hγ).1 rfl]

/-- LS, Exercise 13.5(a), p. 548: the plan `cᵢ = κxᵢ` satisfies the first-order conditions
`Qᵢⱼu'(cᵢ) = βPᵢⱼu'(cⱼ)`. -/
theorem exercise_13_5_a_euler {β γ P κ xi xj : ℝ} (hκ : 0 < κ) (hxi : 0 < xi) (hxj : 0 < xj) :
    β * (xj / xi) ^ (-γ) * P * (κ * xi) ^ (-γ) = β * P * (κ * xj) ^ (-γ) := by
  rw [Real.div_rpow hxj.le hxi.le, Real.mul_rpow hκ.le hxi.le, Real.mul_rpow hκ.le hxj.le]
  have := Real.rpow_pos_of_pos hxi (-γ)
  field_simp

/-- LS, Exercise 13.5(a), p. 548: the cum-dividend value `v = x + Qv` of the claim to `x` exists,
is unique and is positive (for `x > 0`, `P` stochastic, `0 ≤ β < 1`). -/
theorem exercise_13_5_a_value {S : Type*} [Fintype S] {P : S → S → ℝ}
    (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {x : S → ℝ} (hx : ∀ s, 0 < x s) (γ : ℝ) :
    ∃! v : S → ℝ, (∀ s, v s = x s + ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s') ∧
      ∀ s, 0 < v s := by
  classical
  set d : S → ℝ := fun s => x s ^ (-γ)
  have hd : ∀ s, 0 < d s := fun s => Real.rpow_pos_of_pos (hx s) _
  have hQ : ∀ s s', β * (x s' / x s) ^ (-γ) * P s s' = β * d s' / d s * P s s' := fun s s' => by
    simp only [d]
    rw [Real.div_rpow (hx s').le (hx s).le]
    ring
  set Q : Matrix S S ℝ := Matrix.of fun s s' => β * d s' / d s * P s s'
  have hinj : Function.Injective (1 - Q).mulVec := by
    intro a b hab
    have hsub : (1 - Q).mulVec (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hsub
    have := LS.CompleteMarkets.ls_eq_8_9_13_unique hP hsum hβ0 hβ1 (ybar := 0) (A1 := a - b)
      (A2 := 0) hd (fun s => by
        have e := congrFun hsub s
        simp only [Pi.sub_apply, Pi.zero_apply, Q, Matrix.mulVec, dotProduct,
          Matrix.of_apply] at e
        simp only [Pi.sub_apply, Pi.zero_apply, zero_add]
        linarith) (fun s => by simp)
    exact sub_eq_zero.mp this
  have hunit : IsUnit (1 - Q) := (Matrix.mulVec_injective_iff_isUnit).mp hinj
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  set v := (1 - Q)⁻¹.mulVec x
  have hv : (1 - Q).mulVec v = x := by
    simp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hveq : ∀ s, v s = x s + ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s' := fun s => by
    have e := congrFun hv s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at e
    simp only [Pi.sub_apply, Q, Matrix.mulVec, dotProduct, Matrix.of_apply] at e
    simp only [hQ]
    linarith
  have hpos : ∀ s, 0 < v s := by
    have hw := apb_nonneg_of_le_mulVec hP hsum hβ0 hβ1 (x := fun s => d s * v s) (fun s => by
      have e := hveq s
      have h1 : β * ∑ s', P s s' * (d s' * v s') = d s * ∑ s', β * (x s' / x s) ^ (-γ) *
          P s s' * v s' := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [hQ]
        field_simp [(hd s).ne']
      rw [h1]
      have h2 := mul_pos (hd s) (hx s)
      have e2 : d s * v s = d s * x s + d s * ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s' := by
        rw [e]
        ring
      linarith)
    intro s
    have h0 := hw s
    have : d s * v s = d s * x s + d s * ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s' := by
      rw [← mul_add, ← hveq s]
    have hsum_nonneg : 0 ≤ d s * ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s' := by
      have h1 : d s * ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s' =
          β * ∑ s', P s s' * (d s' * v s') := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [hQ]
        field_simp [(hd s).ne']
      rw [h1]
      exact mul_nonneg hβ0 (Finset.sum_nonneg fun s' _ => mul_nonneg (hP s s') (hw s'))
    have hdv : 0 < d s * v s := by nlinarith [mul_pos (hd s) (hx s)]
    exact pos_of_mul_pos_right hdv (hd s).le
  refine ⟨v, ⟨hveq, hpos⟩, fun v' ⟨hv', _⟩ => ?_⟩
  exact LS.CompleteMarkets.ls_eq_8_9_13_unique (ybar := x) hP hsum hβ0 hβ1 hd
    (fun s => by rw [hv' s]; simp only [hQ]) (fun s => by rw [hveq s]; simp only [hQ])

/-- LS, Exercise 13.5(a), p. 548: with `κ = 1/v(s₀)`, consumption `cᵢ = κxᵢ` and holdings
`a(i → j) = κv(j)` of the Arrow security paying in state `j`, the budget
`cᵢ + Σⱼ Qᵢⱼa(i → j) = κv(i)` (the wealth carried into state `i`) holds at every node, and the
initial wealth is the one unit of time-0 consumption. -/
theorem exercise_13_5_a_budget {S : Type*} [Fintype S] {Q : S → S → ℝ} {x v : S → ℝ}
    (hv : ∀ s, v s = x s + ∑ s', Q s s' * v s') {s₀ : S} (hv0 : 0 < v s₀) (i : S) :
    (1 / v s₀) * x i + ∑ j, Q i j * ((1 / v s₀) * v j) = (1 / v s₀) * v i ∧
      (1 / v s₀) * v s₀ = 1 := by
  refine ⟨?_, one_div_mul_cancel hv0.ne'⟩
  rw [hv i, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- LS, Exercise 13.5(b), p. 548: the Arrow prices `Qᵢⱼ = β(xⱼ/xᵢ)^{−γ}Pᵢⱼ` are those that
support the plan `c = κx` (any `κ > 0`): `Qᵢⱼ = βPᵢⱼu'(cⱼ)/u'(cᵢ)`; in this sense the consumer
is a representative consumer of an economy whose aggregate endowment is proportional to `x`. -/
theorem exercise_13_5_b {β γ P κ xi xj : ℝ} (hκ : 0 < κ) (hxi : 0 < xi) (hxj : 0 < xj) :
    β * (xj / xi) ^ (-γ) * P = β * P * ((κ * xj) ^ (-γ) / (κ * xi) ^ (-γ)) := by
  rw [Real.div_rpow hxj.le hxi.le, Real.mul_rpow hκ.le hxi.le, Real.mul_rpow hκ.le hxj.le]
  have := Real.rpow_pos_of_pos hxi (-γ)
  have := Real.rpow_pos_of_pos hκ (-γ)
  field_simp

end LS.AssetPricingTheory

set_option linter.style.longLine false
#print axioms LS.AssetPricingTheory.apb_E
#print axioms LS.AssetPricingTheory.apb_cov
#print axioms LS.AssetPricingTheory.apb_E_mul_eq_add_cov
#print axioms LS.AssetPricingTheory.apb_cov_const_left
#print axioms LS.AssetPricingTheory.apb_cov_const_right
#print axioms LS.AssetPricingTheory.apb_cov_degenerate
#print axioms LS.AssetPricingTheory.apb_nonneg_of_le_mulVec
#print axioms LS.AssetPricingTheory.apb_abs_pow_mulVec_le
#print axioms LS.AssetPricingTheory.apb_tendsto_pow_mulVec
#print axioms LS.AssetPricingTheory.apb_exists_unique_fixed
#print axioms LS.AssetPricingTheory.apb_jensen_inv_identity
#print axioms LS.AssetPricingTheory.apb_jensen_inv
#print axioms LS.AssetPricingTheory.apb_jensen_inv_le
#print axioms LS.AssetPricingTheory.eu_obj
#print axioms LS.AssetPricingTheory.eq_13_2_4
#print axioms LS.AssetPricingTheory.eq_13_2_5
#print axioms LS.AssetPricingTheory.eq_13_3_1
#print axioms LS.AssetPricingTheory.eq_13_3_1_crra
#print axioms LS.AssetPricingTheory.eq_13_3_2
#print axioms LS.AssetPricingTheory.eq_13_3_3
#print axioms LS.AssetPricingTheory.eu_Solves
#print axioms LS.AssetPricingTheory.eq_13_3_4
#print axioms LS.AssetPricingTheory.eu_bubble_solves
#print axioms LS.AssetPricingTheory.eu_bubble_violates_tvc
#print axioms LS.AssetPricingTheory.emm_Rinv
#print axioms LS.AssetPricingTheory.emm_twist
#print axioms LS.AssetPricingTheory.emm_Rinv_pos
#print axioms LS.AssetPricingTheory.eq_13_4_5a
#print axioms LS.AssetPricingTheory.emm_twist_pos_iff
#print axioms LS.AssetPricingTheory.eq_13_4_5b
#print axioms LS.AssetPricingTheory.eq_13_4_2
#print axioms LS.AssetPricingTheory.eq_13_4_3
#print axioms LS.AssetPricingTheory.eq_13_4_9
#print axioms LS.AssetPricingTheory.emm_disc
#print axioms LS.AssetPricingTheory.eq_13_4_6
#print axioms LS.AssetPricingTheory.eq_13_4_8
#print axioms LS.AssetPricingTheory.eq_13_4_10
#print axioms LS.AssetPricingTheory.eq_13_4_10_printed_counterexample
#print axioms LS.AssetPricingTheory.fn9_one_step
#print axioms LS.AssetPricingTheory.fn9_martingale
#print axioms LS.AssetPricingTheory.lt_IsPrice
#print axioms LS.AssetPricingTheory.lt_alpha
#print axioms LS.AssetPricingTheory.eq_13_5_1
#print axioms LS.AssetPricingTheory.eq_13_7_2
#print axioms LS.AssetPricingTheory.eq_13_6_1
#print axioms LS.AssetPricingTheory.lt_abs_le_sum
#print axioms LS.AssetPricingTheory.eq_13_6_2
#print axioms LS.AssetPricingTheory.eq_13_6_2_kernel
#print axioms LS.AssetPricingTheory.fn13_specRad
#print axioms LS.AssetPricingTheory.fn13_neumann
#print axioms LS.AssetPricingTheory.eq_13_7_3
#print axioms LS.AssetPricingTheory.lt_price_exists
#print axioms LS.AssetPricingTheory.lt_price_series
#print axioms LS.AssetPricingTheory.eq_13_7_1_series
#print axioms LS.AssetPricingTheory.eq_13_7_1
#print axioms LS.AssetPricingTheory.eq_13_7_4_step
#print axioms LS.AssetPricingTheory.lt_growthA
#print axioms LS.AssetPricingTheory.eq_13_7_4
#print axioms LS.AssetPricingTheory.lt_growth_unique
#print axioms LS.AssetPricingTheory.lt_growth_iff
#print axioms LS.AssetPricingTheory.lt_growth_rowsum
#print axioms LS.AssetPricingTheory.ts_Rinv
#print axioms LS.AssetPricingTheory.eq_13_8_5
#print axioms LS.AssetPricingTheory.eq_13_8_7_rec
#print axioms LS.AssetPricingTheory.eq_13_8_6
#print axioms LS.AssetPricingTheory.eq_13_8_8
#print axioms LS.AssetPricingTheory.ts_iid_pow
#print axioms LS.AssetPricingTheory.ts_iid_yield_rel
#print axioms LS.AssetPricingTheory.ts_iid_upward
#print axioms LS.AssetPricingTheory.eq_13_8_9
#print axioms LS.AssetPricingTheory.ts_expectations_linear
#print axioms LS.AssetPricingTheory.ts_expectations_certain
#print axioms LS.AssetPricingTheory.sc_Q
#print axioms LS.AssetPricingTheory.eq_13_9_2
#print axioms LS.AssetPricingTheory.sc_Q_succ
#print axioms LS.AssetPricingTheory.sc_Q_sum
#print axioms LS.AssetPricingTheory.sc_prob
#print axioms LS.AssetPricingTheory.sc_qα
#print axioms LS.AssetPricingTheory.eq_13_9_4
#print axioms LS.AssetPricingTheory.eq_13_9_4_neutral
#print axioms LS.AssetPricingTheory.sc_insurance_premium_le
#print axioms LS.AssetPricingTheory.sc_insurance_premium
#print axioms LS.AssetPricingTheory.eq_13_9_5
#print axioms LS.AssetPricingTheory.eq_13_9_7
#print axioms LS.AssetPricingTheory.sc_summable
#print axioms LS.AssetPricingTheory.eq_13_9_10
#print axioms LS.AssetPricingTheory.sc_modigliani_miller
#print axioms LS.AssetPricingTheory.sc_iid
#print axioms LS.AssetPricingTheory.sc_logiid_Q
#print axioms LS.AssetPricingTheory.eq_13_9_12
#print axioms LS.AssetPricingTheory.eq_13_9_13
#print axioms LS.AssetPricingTheory.sc_one_sub_pos
#print axioms LS.AssetPricingTheory.sc_share_price_decreasing
#print axioms LS.AssetPricingTheory.eq_13_9_14
#print axioms LS.AssetPricingTheory.eq_13_9_15
#print axioms LS.AssetPricingTheory.eq_13_9_16
#print axioms LS.AssetPricingTheory.sc_equity_return_mono
#print axioms LS.AssetPricingTheory.ric_PV
#print axioms LS.AssetPricingTheory.ric_PV_add
#print axioms LS.AssetPricingTheory.ric_PV_sub
#print axioms LS.AssetPricingTheory.ric_PV_sum
#print axioms LS.AssetPricingTheory.ric_PV_mono
#print axioms LS.AssetPricingTheory.ric_PV_succ
#print axioms LS.AssetPricingTheory.ric_iterate
#print axioms LS.AssetPricingTheory.eq_13_10_8
#print axioms LS.AssetPricingTheory.eq_13_10_9
#print axioms LS.AssetPricingTheory.eq_13_10_9_split
#print axioms LS.AssetPricingTheory.ric_PV_markov
#print axioms LS.AssetPricingTheory.eq_13_10_6
#print axioms LS.AssetPricingTheory.ric_PV_nonpos
#print axioms LS.AssetPricingTheory.ric_surplus_somewhere
#print axioms LS.AssetPricingTheory.ric_iterate_le
#print axioms LS.AssetPricingTheory.eq_13_10_12
#print axioms LS.AssetPricingTheory.eq_13_10_13
#print axioms LS.AssetPricingTheory.eq_13_10_14
#print axioms LS.AssetPricingTheory.ric_equilibrium_budget
#print axioms LS.AssetPricingTheory.eq_13_10_15
#print axioms LS.AssetPricingTheory.fn19_history_independent
#print axioms LS.AssetPricingTheory.bohn_E_one
#print axioms LS.AssetPricingTheory.bohn_PV_smul
#print axioms LS.AssetPricingTheory.bohn_PV_sdf
#print axioms LS.AssetPricingTheory.eq_13_10_17_identity
#print axioms LS.AssetPricingTheory.eq_13_10_17
#print axioms LS.AssetPricingTheory.fn20_concave
#print axioms LS.AssetPricingTheory.fn20_counterexample
#print axioms LS.AssetPricingTheory.fn20_crra_identity
#print axioms LS.AssetPricingTheory.fn20_crra
#print axioms LS.AssetPricingTheory.fn20_log
#print axioms LS.AssetPricingTheory.bohn_PV_iid
#print axioms LS.AssetPricingTheory.bohn_Rinv_pow
#print axioms LS.AssetPricingTheory.bohn_E_growth
#print axioms LS.AssetPricingTheory.eq_13_10_19_identity
#print axioms LS.AssetPricingTheory.eq_13_10_19
#print axioms LS.AssetPricingTheory.eq_13_10_20_budget
#print axioms LS.AssetPricingTheory.eq_13_10_20
#print axioms LS.AssetPricingTheory.eq_13_10_20_sign
#print axioms LS.AssetPricingTheory.bohn_cov_sum_pos
#print axioms LS.AssetPricingTheory.bohn_initial
#print axioms LS.AssetPricingTheory.fig_R1
#print axioms LS.AssetPricingTheory.fig_13_10_1_neutral
#print axioms LS.AssetPricingTheory.fig_13_10_1_certain
#print axioms LS.AssetPricingTheory.fig_13_10_1_below
#print axioms LS.AssetPricingTheory.hk_val
#print axioms LS.AssetPricingTheory.eq_13_A_1
#print axioms LS.AssetPricingTheory.hk_Tmax
#print axioms LS.AssetPricingTheory.hk_Tmin
#print axioms LS.AssetPricingTheory.hk_val_mono
#print axioms LS.AssetPricingTheory.hk_val_add_const
#print axioms LS.AssetPricingTheory.hk_Tmax_mono
#print axioms LS.AssetPricingTheory.hk_Tmax_discount
#print axioms LS.AssetPricingTheory.hk_Tmin_mono
#print axioms LS.AssetPricingTheory.hk_Tmin_discount
#print axioms LS.AssetPricingTheory.hk_Tmax_contraction
#print axioms LS.AssetPricingTheory.hk_shrink
#print axioms LS.AssetPricingTheory.hk_Tmax_fixed
#print axioms LS.AssetPricingTheory.hk_Tmin_fixed
#print axioms LS.AssetPricingTheory.hk_le_max_price
#print axioms LS.AssetPricingTheory.hk_min_price_le
#print axioms LS.AssetPricingTheory.hk_Pa
#print axioms LS.AssetPricingTheory.hk_Pb
#print axioms LS.AssetPricingTheory.hk_d
#print axioms LS.AssetPricingTheory.hk_invariant
#print axioms LS.AssetPricingTheory.hk_optimism
#print axioms LS.AssetPricingTheory.hk_table_pa
#print axioms LS.AssetPricingTheory.hk_table_pb
#print axioms LS.AssetPricingTheory.hk_table_p
#print axioms LS.AssetPricingTheory.hk_table_phat
#print axioms LS.AssetPricingTheory.hk_table_pcheck
#print axioms LS.AssetPricingTheory.hk_table_bubble
#print axioms LS.AssetPricingTheory.hk_table_rounding
#print axioms LS.AssetPricingTheory.eq_13_B_5
#print axioms LS.AssetPricingTheory.eq_13_B_9
#print axioms LS.AssetPricingTheory.gau_quad_coord
#print axioms LS.AssetPricingTheory.gau_expand
#print axioms LS.AssetPricingTheory.gau_E_lin
#print axioms LS.AssetPricingTheory.gau_E_quad
#print axioms LS.AssetPricingTheory.gau_int_lin
#print axioms LS.AssetPricingTheory.gau_int_quad
#print axioms LS.AssetPricingTheory.eq_13_B_11
#print axioms LS.AssetPricingTheory.eq_13_B_11_sigma
#print axioms LS.AssetPricingTheory.exercise_13_1_a
#print axioms LS.AssetPricingTheory.ex_Q
#print axioms LS.AssetPricingTheory.exercise_13_1_b
#print axioms LS.AssetPricingTheory.exercise_13_1_c
#print axioms LS.AssetPricingTheory.ex_callOp
#print axioms LS.AssetPricingTheory.exercise_13_1_e
#print axioms LS.AssetPricingTheory.exercise_13_1_e_unique
#print axioms LS.AssetPricingTheory.exercise_13_2_a
#print axioms LS.AssetPricingTheory.exercise_13_2_b
#print axioms LS.AssetPricingTheory.exercise_13_2_c
#print axioms LS.AssetPricingTheory.exercise_13_3_a
#print axioms LS.AssetPricingTheory.exercise_13_3_b
#print axioms LS.AssetPricingTheory.exercise_13_3_b_iff
#print axioms LS.AssetPricingTheory.ex_option_shrink
#print axioms LS.AssetPricingTheory.ex_option_fixed
#print axioms LS.AssetPricingTheory.exercise_13_3_c
#print axioms LS.AssetPricingTheory.exercise_13_3_d
#print axioms LS.AssetPricingTheory.ex_rpow_neg_iff
#print axioms LS.AssetPricingTheory.exercise_13_4_a
#print axioms LS.AssetPricingTheory.exercise_13_4_b
#print axioms LS.AssetPricingTheory.exercise_13_4_c
#print axioms LS.AssetPricingTheory.exercise_13_4_d
#print axioms LS.AssetPricingTheory.exercise_13_4_d_cannot
#print axioms LS.AssetPricingTheory.exercise_13_5_a_growth
#print axioms LS.AssetPricingTheory.exercise_13_5_a_euler
#print axioms LS.AssetPricingTheory.exercise_13_5_a_value
#print axioms LS.AssetPricingTheory.exercise_13_5_a_budget
#print axioms LS.AssetPricingTheory.exercise_13_5_b
