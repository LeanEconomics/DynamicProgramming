/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import HMFunctionApproximation.Orthogonal
import HMFunctionApproximation.Chebyshev

/-!
# Chebyshev regression

HM, §13.8.4, pp. 771–774. Zeros `z⁰ⱼ = cos((2j − 1)π/(2m))`, `j = 1, …, m`, of `Tₘ`
(`chebZ m j`, indexed by `j : Fin m`), and `cₖ = 1` for `k = 0`, `2` for `k > 0`.

* The continuous problem: for continuous `f` on `[−1, 1]` the minimiser of
  `I(γ) = ∫₋₁¹ (f − p_K)²/√(1 − z²) dz` has `γ₀ = b₀/π`, `γₖ = 2bₖ/π` (`cheb_ls_coeffs`).
* The Gauss–Chebyshev step: `bₖ = ∫ f Tₖ w` equals `(π/m)∑ⱼ f(z⁰ⱼ)Tₖ(z⁰ⱼ)` for polynomial `f`
  with `deg f + k < 2m` (`cheb_gauss_rhs`).
* (13.35) (`chebCoef`): exactness, `γₖ = αₖ` whenever `f = ∑_{i ≤ K} αᵢTᵢ` and `m ≥ K + 1`
  (`eq_13_35_exact`); for `m = K + 1` the polynomial `p_K` interpolates `f` at the zeros
  (`eq_13_35_interp`).
* (13.36) (`chebLobCoef`): the Gauss–Lobatto version is exact for `f = ∑_{i < m} αᵢTᵢ`
  (`eq_13_36_exact`).
* **Algorithm 13.8.1** (`chebRegression`) on `[a, b]` through `ξ`: exact for polynomials of
  degree `≤ K` and interpolating for `m = K + 1` (`algorithm_13_8_1_exact`,
  `algorithm_13_8_1_interp`); (13.37)–(13.39), `γ = D T_{K,m} y` (`eq_13_39`).
* **Theorem 13.8.1** (truncation, `theorem_13_8_1`): if `f(z) = ∑ₖ γₖTₖ(z)` with `∑|γₖ| < ∞`,
  then `|f(z) − f_K(z)| ≤ ∑_{i > K} |γᵢ|` on `[−1, 1]`.

Correction: Theorem 13.8.1 claims the bound "for all `f(z)`". It needs `f` to equal its
Chebyshev series; with the coefficients `γₖ = (cₖ/π)∫ f Tₖ w` the indicator of `{0}` has all
`γₖ = 0` but `f(0) = 1` (`theorem_13_8_1_counterexample`).
-/

namespace HM.FunctionApproximation

open Polynomial Polynomial.Chebyshev Real Finset MeasureTheory

/-- The zeros `z⁰ⱼ = cos((2j − 1)π/(2m))`, `j = 1, …, m`, of `Tₘ` (HM (13.29)), indexed by
`j : Fin m`. -/
noncomputable def chebZ (m : ℕ) (j : Fin m) : ℝ := Miao.NumericalMethods.ni_chebNode m (j + 1)

/-- The weight `cₖ` of HM (13.35): `1` for `k = 0`, `2` for `k > 0`. -/
noncomputable def chebCk (k : ℕ) : ℝ := if k = 0 then 1 else 2

/-- HM (13.32) over `j : Fin m`. -/
theorem cheb_orth_fin {m i k : ℕ} (hi : i < m) (hk : k < m) :
    ∑ j : Fin m, (T ℝ i).eval (chebZ m j) * (T ℝ k).eval (chebZ m j) =
      if i ≠ k then 0 else if i = 0 then (m : ℝ) else m / 2 := by
  rw [← Miao.NumericalMethods.ni_cheb_discrete_orthogonality hi hk]
  simp only [chebZ]
  rw [Fin.sum_univ_eq_sum_range (fun j => (T ℝ i).eval (Miao.NumericalMethods.ni_chebNode m
    (j + 1)) * (T ℝ k).eval (Miao.NumericalMethods.ni_chebNode m (j + 1))) m,
    Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => (T ℝ i).eval
      (Miao.NumericalMethods.ni_chebNode m j) * (T ℝ k).eval
      (Miao.NumericalMethods.ni_chebNode m j)) 0 m 1]
  rfl

/-- `cₖ/m · (m or m/2) = 1`: the normalisation of (13.35). -/
theorem cheb_ck_norm {m k : ℕ} (hm : 0 < m) :
    chebCk k / m * (if k = 0 then (m : ℝ) else m / 2) = 1 := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold chebCk
  split_ifs <;> field_simp

/-- **HM, (13.35)**, p. 772: the Chebyshev coefficients `γₖ = (cₖ/m) ∑ⱼ f(z⁰ⱼ)Tₖ(z⁰ⱼ)` on the
`m` zeros of `Tₘ`. -/
noncomputable def chebCoef (m : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  chebCk k / m * ∑ j : Fin m, f (chebZ m j) * (T ℝ k).eval (chebZ m j)

/-- HM, p. 771: for continuous `f` on `[−1, 1]`, `γ₀ = (1/π)∫ f T₀ w`, `γₖ = (2/π)∫ f Tₖ w`
minimises `I(γ) = ∫₋₁¹ (f(z) − ∑ₖ γₖTₖ(z))²/√(1 − z²) dz` (with `w = (1 − z²)^{−1/2}`). -/
theorem cheb_ls_coeffs {K : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (γ' : Fin (K + 1) → ℝ) :
    orthObj measureT f (fun (k : Fin (K + 1)) z => (T ℝ (k : ℕ)).eval z)
        (fun k => chebCk k / π * ∫ z, f z * (T ℝ (k : ℕ)).eval z ∂measureT) ≤
      orthObj measureT f (fun (k : Fin (K + 1)) z => (T ℝ (k : ℕ)).eval z) γ' := by
  have hT : ∀ k : ℕ, ContinuousOn (fun z => (T ℝ k).eval z) (Set.Icc (-1) 1) :=
    fun k => (T ℝ k).continuous.continuousOn
  have h := eq_13_20_orthogonal (μ := measureT) (f := f)
    (φ := fun (k : Fin (K + 1)) z => (T ℝ (k : ℕ)).eval z)
    (integrable_measureT (hf.pow 2)) (fun k => integrable_measureT (hf.mul (hT k)))
    (fun j k => integrable_measureT ((hT j).mul (hT k)))
    (fun j k hjk => integral_eval_T_real_mul_eval_T_real_measureT_of_ne
      (fun h => hjk (Fin.ext h)))
    (fun k => by
      unfold orthGram
      dsimp only
      rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | hpos
      · rw [h0, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
        exact pi_ne_zero
      · rw [integral_T_real_mul_self_measureT_of_ne_zero (by omega)]; positivity) γ'
  convert h using 2
  funext k
  unfold orthRhs orthGram chebCk
  dsimp only
  rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | hpos
  · rw [h0, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
    simp only [↓reduceIte]
    ring
  · rw [integral_T_real_mul_self_measureT_of_ne_zero (by omega)]
    simp only [show (k : ℕ) ≠ 0 by omega, ↓reduceIte]
    field_simp

/-- HM, p. 772, the Gauss–Chebyshev step: for a polynomial `f` with `deg f + k < 2m`,
`bₖ = ∫ f Tₖ w = (π/m) ∑ⱼ f(z⁰ⱼ)Tₖ(z⁰ⱼ)` exactly. -/
theorem cheb_gauss_rhs {m k : ℕ} (hm : m ≠ 0) {P : ℝ[X]} (hP : (P * T ℝ k).degree < 2 * m) :
    ∫ z, P.eval z * (T ℝ k).eval z ∂measureT =
      π / m * ∑ i ∈ range m, P.eval (cos ((2 * i + 1) / (2 * m) * π)) *
        (T ℝ k).eval (cos ((2 * i + 1) / (2 * m) * π)) := by
  have := integral_eq_sumZeroes hm hP
  simp only [eval_mul] at this
  rw [this, sumZeroes]
  simp only [eval_mul]

/-- **HM, (13.35)**, p. 772, exactness: if `f = ∑_{i ≤ K} αᵢTᵢ` and `m ≥ K + 1`, the coefficients
(13.35) recover `γₖ = αₖ` for every `k ≤ K`. -/
theorem eq_13_35_exact {K m : ℕ} (hKm : K + 1 ≤ m) (α : ℕ → ℝ) {k : ℕ} (hk : k ≤ K) :
    chebCoef m (fun z => ∑ i ∈ range (K + 1), α i * (T ℝ i).eval z) k = α k := by
  unfold chebCoef
  have hsum : ∑ j : Fin m, (∑ i ∈ range (K + 1), α i * (T ℝ i).eval (chebZ m j)) *
      (T ℝ k).eval (chebZ m j) =
      α k * (if k = 0 then (m : ℝ) else m / 2) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum, cheb_orth_fin (by omega) (by omega)]
      simp
    · intro i hi hik
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, cheb_orth_fin (by simp only [mem_range] at hi; omega) (by omega)]
      simp [hik]
    · intro h; simp only [mem_range] at h; omega
  rw [hsum, mul_comm (α k), ← mul_assoc, cheb_ck_norm (by omega), one_mul]

/-- **HM, (13.35)**, p. 772, interpolation: with `m = K + 1` nodes, `p_K = ∑_{k ≤ K} γₖTₖ`
reproduces `f` at every zero `z⁰ⱼ` of `Tₘ`. -/
theorem eq_13_35_interp {m : ℕ} (hm : 0 < m) (f : ℝ → ℝ) (l : Fin m) :
    ∑ k ∈ range m, chebCoef m f k * (T ℝ k).eval (chebZ m l) = f (chebZ m l) := by
  set A : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun k j => chebCk k / m * (T ℝ (k : ℕ)).eval (chebZ m j) with hA
  set B : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun j k => (T ℝ (k : ℕ)).eval (chebZ m j) with hB
  have hAB : A * B = 1 := by
    ext k i
    simp only [hA, hB, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, cheb_orth_fin k.isLt i.isLt]
    by_cases hki : k = i
    · subst hki; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact cheb_ck_norm hm
    · have : (k : ℕ) ≠ i := fun h => hki (Fin.ext h)
      simp [this, hki]
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  rw [← Fin.sum_univ_eq_sum_range (fun k => chebCoef m f k * (T ℝ k).eval (chebZ m l)) m]
  unfold chebCoef
  have : ∀ k : Fin m, chebCk k / m * (∑ j : Fin m, f (chebZ m j) * (T ℝ (k : ℕ)).eval
      (chebZ m j)) * (T ℝ (k : ℕ)).eval (chebZ m l) =
      ∑ j : Fin m, f (chebZ m j) * (B l k * A k j) := by
    intro k
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hA, hB, Matrix.of_apply]
    ring
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_comm]
  have h2 : ∀ j : Fin m, ∑ k : Fin m, f (chebZ m j) * (B l k * A k j) =
      f (chebZ m j) * (B * A) l j := by
    intro j; rw [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => h2 j), hBA]
  simp [Matrix.one_apply]

/-- **HM, (13.36)**, p. 772: the Gauss–Lobatto coefficients
`γ̄ₖ = (cₖ/m) ∑_{j=0}^{m} f(z̄ⱼ)Tₖ(z̄ⱼ)/dⱼ` with `z̄ⱼ = cos(jπ/m)`, `dⱼ = 2` for `j ∈ {0, m}`, `1`
otherwise. -/
noncomputable def chebLobCoef (m : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  chebCk k / m * ∑ j ∈ range (m + 1),
    f (cos (j * π / m)) * (T ℝ k).eval (cos (j * π / m)) / chebLobC m j

/-- HM, (13.36), p. 772, exactness: if `f = ∑_{i < m} αᵢTᵢ`, then `γ̄ₖ = αₖ` for every `k < m`. -/
theorem eq_13_36_exact {m : ℕ} (hm : 0 < m) (α : ℕ → ℝ) {k : ℕ} (hk : k < m) :
    chebLobCoef m (fun z => ∑ i ∈ range m, α i * (T ℝ i).eval z) k = α k := by
  unfold chebLobCoef
  have hsum : ∑ j ∈ range (m + 1), (∑ i ∈ range m, α i * (T ℝ i).eval (cos (j * π / m))) *
      (T ℝ k).eval (cos (j * π / m)) / chebLobC m j =
      α k * (if k = 0 then (m : ℝ) else m / 2) := by
    simp_rw [Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    have hterm : ∀ i, ∑ j ∈ range (m + 1), α i * (T ℝ i).eval (cos (j * π / m)) *
        (T ℝ k).eval (cos (j * π / m)) / chebLobC m j = α i * ∑ j ∈ range (m + 1),
        (T ℝ i).eval (cos (j * π / m)) * (T ℝ k).eval (cos (j * π / m)) / chebLobC m j :=
      fun i => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_eq_single k]
    · rw [eq_13_33 hm hk.le hk.le]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, show k ≠ m by omega, or_false]
    · intro i hi hik
      rw [eq_13_33 hm (by simp only [mem_range] at hi; omega) hk.le]
      simp [hik]
    · intro h; simp only [mem_range] at h; omega
  rw [hsum, mul_comm (α k), ← mul_assoc, cheb_ck_norm hm, one_mul]

/-- **Algorithm 13.8.1** (Chebyshev regression, HM, p. 772): for `f : [a, b] → ℝ`, degree `K` and
`m ≥ K + 1` zeros, `γₖ = (cₖ/m) ∑ⱼ f(ξ(z⁰ⱼ))Tₖ(z⁰ⱼ)`, `k = 0, …, K`. -/
noncomputable def chebRegression (a b : ℝ) (f : ℝ → ℝ) (K m : ℕ) (k : Fin (K + 1)) : ℝ :=
  chebCoef m (fun z => f (chebXi a b z)) k

/-- HM, Algorithm 13.8.1, p. 772: the algorithm is exact for polynomials of degree `≤ K`: if
`f(ξ(z)) = ∑_{i ≤ K} αᵢTᵢ(z)` on `[−1, 1]`, it returns `α₀, …, α_K`. -/
theorem algorithm_13_8_1_exact {a b : ℝ} {f : ℝ → ℝ} {K m : ℕ} (hKm : K + 1 ≤ m)
    (α : ℕ → ℝ) (hf : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      f (chebXi a b z) = ∑ i ∈ range (K + 1), α i * (T ℝ i).eval z) (k : Fin (K + 1)) :
    chebRegression a b f K m k = α k := by
  have hz : ∀ j : Fin m, chebZ m j ∈ Set.Icc (-1 : ℝ) 1 :=
    fun j => ⟨neg_one_le_cos _, cos_le_one _⟩
  have : chebRegression a b f K m k =
      chebCoef m (fun z => ∑ i ∈ range (K + 1), α i * (T ℝ i).eval z) k := by
    unfold chebRegression chebCoef
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by dsimp only; rw [hf _ (hz j)])
  rw [this, eq_13_35_exact hKm α (by omega)]

/-- HM, Algorithm 13.8.1, p. 772: with `m = K + 1`, the approximation
`f̂(x) = ∑ₖ γₖTₖ(ξ⁻¹(x))` interpolates `f` at the nodes `ξ(z⁰ⱼ)` (for `a < b`). -/
theorem algorithm_13_8_1_interp {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (K : ℕ)
    (l : Fin (K + 1)) :
    ∑ k : Fin (K + 1), chebRegression a b f K (K + 1) k *
        (T ℝ (k : ℕ)).eval (chebXiInv a b (chebXi a b (chebZ (K + 1) l))) =
      f (chebXi a b (chebZ (K + 1) l)) := by
  rw [(eq_13_28 hab).2.2.1]
  have := eq_13_35_interp (Nat.succ_pos K) (fun z => f (chebXi a b z)) l
  rw [← Fin.sum_univ_eq_sum_range (fun k => chebCoef (K + 1) (fun z => f (chebXi a b z)) k *
    (T ℝ k).eval (chebZ (K + 1) l)) (K + 1)] at this
  exact this

/-- HM, (13.37): the matrix `T_{K,m}` of `Tₖ(z⁰ⱼ)`, `k = 0, …, K`, `j = 1, …, m`. -/
noncomputable def chebTMatrix (K m : ℕ) : Matrix (Fin (K + 1)) (Fin m) ℝ :=
  Matrix.of fun k j => (T ℝ (k : ℕ)).eval (chebZ m j)

/-- HM, (13.38): `D = diag(1/m, 2/m, …, 2/m)`. -/
noncomputable def chebD (K m : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.diagonal fun k => chebCk k / m

/-- **HM, (13.39)**, p. 773: the coefficients of Algorithm 13.8.1 are `γ = D T_{K,m} y` with
`yⱼ = f(ξ(z⁰ⱼ))`. -/
theorem eq_13_39 (a b : ℝ) (f : ℝ → ℝ) (K m : ℕ) :
    chebRegression a b f K m =
      (chebD K m).mulVec ((chebTMatrix K m).mulVec fun j => f (chebXi a b (chebZ m j))) := by
  funext k
  rw [chebD, Matrix.mulVec_diagonal]
  simp only [chebRegression, chebCoef, chebTMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => mul_comm (f (chebXi a b (chebZ m j))) _)

/-- **Theorem 13.8.1** (Chebyshev Truncation Theorem, HM, p. 773): if `f(z) = ∑ₖ γₖTₖ(z)` on
`[−1, 1]` with `∑ₖ |γₖ| < ∞`, then `|f(z) − ∑_{k ≤ K} γₖTₖ(z)| ≤ ∑_{i > K} |γᵢ|`. -/
theorem theorem_13_8_1 {γ : ℕ → ℝ} (hγ : Summable fun k => |γ k|) {f : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hf : f z = ∑' k, γ k * (T ℝ k).eval z) (K : ℕ) :
    |f z - ∑ k ∈ range (K + 1), γ k * (T ℝ k).eval z| ≤ ∑' i, |γ (i + (K + 1))| := by
  have hTb : ∀ k : ℕ, |(T ℝ k).eval z| ≤ 1 := fun k => cheb_bounded k hz
  have hs : Summable fun k => γ k * (T ℝ k).eval z := by
    refine Summable.of_norm_bounded hγ (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hTb k)
  have hsplit := hs.sum_add_tsum_nat_add (K + 1)
  have htail : f z - ∑ k ∈ range (K + 1), γ k * (T ℝ k).eval z =
      ∑' i, γ (i + (K + 1)) * (T ℝ (i + (K + 1) : ℕ)).eval z := by
    rw [hf, ← hsplit]; ring
  rw [htail]
  have hγt : Summable fun i => |γ (i + (K + 1))| :=
    (summable_nat_add_iff (f := fun k => |γ k|) (K + 1)).mpr hγ
  have hnt : Summable fun i => ‖γ (i + (K + 1)) * (T ℝ (i + (K + 1) : ℕ)).eval z‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hγt
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hTb _)
  calc |∑' i, γ (i + (K + 1)) * (T ℝ (i + (K + 1) : ℕ)).eval z|
      = ‖∑' i, γ (i + (K + 1)) * (T ℝ (i + (K + 1) : ℕ)).eval z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, ‖γ (i + (K + 1)) * (T ℝ (i + (K + 1) : ℕ)).eval z‖ := norm_tsum_le_tsum_norm hnt
    _ ≤ ∑' i, |γ (i + (K + 1))| := by
        refine hnt.tsum_le_tsum (fun i => ?_) hγt
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hTb _)

/-- The Chebyshev coefficients of HM (13.34)–(13.35) in integral form,
`γₖ(f) = (cₖ/π) ∫₋₁¹ f(z)Tₖ(z)/√(1 − z²) dz`. -/
noncomputable def chebIntCoef (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  chebCk k / π * ∫ z in (-1 : ℝ)..1, f z * (T ℝ k).eval z / √(1 - z ^ 2)

/-- **HM, Theorem 13.8.1**, p. 774, as printed ("for all `f(z)`") is false: the indicator `f` of
`{0}` has every coefficient `γₖ(f) = 0`, so the bound would give `|f(0) − f₀(0)| ≤ 0`, but
`f(0) = 1`. -/
theorem theorem_13_8_1_counterexample :
    ¬ ∀ (f : ℝ → ℝ) (K : ℕ) (z : ℝ), z ∈ Set.Icc (-1 : ℝ) 1 →
      |f z - ∑ k ∈ range (K + 1), chebIntCoef f k * (T ℝ k).eval z| ≤
        ∑' i, |chebIntCoef f (i + (K + 1))| := by
  intro h
  set f : ℝ → ℝ := Set.indicator {0} (fun _ => 1) with hf
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton)
  have hc : ∀ k, chebIntCoef f k = 0 := by
    intro k
    unfold chebIntCoef
    rw [intervalIntegral.integral_zero_ae, mul_zero]
    filter_upwards [hae] with x hx _
    rw [show f x = 0 from Set.indicator_of_notMem hx _]
    simp
  have := h f 0 0 ⟨by norm_num, by norm_num⟩
  simp only [hc, zero_mul, Finset.sum_const_zero, sub_zero, abs_zero, tsum_zero] at this
  simp [hf] at this
  norm_num at this

end HM.FunctionApproximation
