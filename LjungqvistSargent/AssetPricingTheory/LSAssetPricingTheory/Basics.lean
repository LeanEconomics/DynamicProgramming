/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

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
