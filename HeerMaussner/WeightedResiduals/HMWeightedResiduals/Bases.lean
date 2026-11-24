/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMFunctionApproximation
import HMDifferentiationIntegration

/-!
# Basis functions, collocation nodes and Gauss–Chebyshev Galerkin integrals

HM, §5.3.2 and §5.3.4, pp. 246–255. Multivariate bases from univariate Chebyshev polynomials,
the collocation nodes (5.16) and the Gauss–Chebyshev evaluation (5.18) of the Galerkin and
least-squares integrals (5.17).

Proved:
* the tensor product basis `{0, …, d}ⁿ` has `(1 + d)ⁿ` members, `9` for `n = d = 2`, and with
  degrees `Kᵢ` it has `∏(1 + Kᵢ)` (footnote 11) (`bs_tensor_card`, `bs_tensor_card_degrees`);
* the complete set `∑ kᵢ ≤ d` has `C(n + d, d)` members, `1 + n + n(n + 1)/2` for `d = 2`, and
  in two dimensions `6` (`d = 2`) and `10` (`d = 3`); the index set of (5.23)–(5.24),
  `k₁ ≤ d`, `k₂ ≤ d − k₁`, is the same set (`bs_complete_card`, `bs_complete_card_two`,
  `bs_complete_2d`, `bs_complete_23_card`);
* the collocation nodes (5.16) lie in the box `X` (`eq_5_16`);
* the change of variables: `ξ⁻¹ = ξᵢ⁻¹` has derivative `(x̄ᵢ − xᵢ)/2` in each coordinate, so
  the Jacobian is `2⁻ⁿ ∏(x̄ᵢ − xᵢ)` (`bs_xi_deriv`, `bs_jacobian`);
* (5.18): with the weight `w(x) = ∏ 1/√(1 − ξᵢ(xᵢ)²)` the multiple sum
  `πⁿ/2ⁿ ∏(x̄ᵢ − xᵢ)/L ∑ ∏ pᵢ(z⁰_{lᵢ})` is exact for products of polynomials `pᵢ(ξᵢ(xᵢ))` of
  degree `< 2L` in each dimension (`eq_5_18`, from Theorem 14.3.1 via `eq_14_23`);
* the node counts quoted on p. 255: `3¹⁶ = 43 046 721`, and `2·16 + 2¹⁶ + 1 = 65 569` for the
  degree-5 rule (14.26) (`bs_node_counts`).

Departure: (5.18) is proved with the same number `L` of nodes in every dimension (the book
allows `Lᵢ`), as in `eq_14_23`.
-/

namespace HM.WeightedResiduals

open Polynomial Real

/-- HM, p. 247: the tensor product of `{0, 1, …, d}` has `(1 + d)ⁿ` members (`9` for
`n = d = 2`), from `multi_tensor_card`. -/
theorem bs_tensor_card (n d : ℕ) :
    Fintype.card (Fin n → Fin (d + 1)) = (1 + d) ^ n ∧ Fintype.card (Fin 2 → Fin 3) = 9 :=
  ⟨HM.FunctionApproximation.multi_tensor_card n d, by simp⟩

/-- HM, p. 251 and footnote 11: with degree `Kᵢ` in dimension `i` the tensor product basis has
`K = ∏ᵢ(1 + Kᵢ)` members. -/
theorem bs_tensor_card_degrees {n : ℕ} (K : Fin n → ℕ) :
    Fintype.card ((i : Fin n) → Fin (K i + 1)) = ∏ i, (1 + K i) := by
  simp [Fintype.card_pi, add_comm]

/-- HM, p. 248: the complete set `{k ∈ ℕⁿ : ∑ kᵢ ≤ d}` has `C(n + d, d)` members, which is
`1 + n + n(n + 1)/2` for `d = 2` (Judd's Table 6.6), from `multi_complete_card`. -/
theorem bs_complete_card (n d : ℕ) :
    (HM.FunctionApproximation.multiComplete n d).card = (n + d).choose d ∧
      (HM.FunctionApproximation.multiComplete n 2).card = 1 + n + n * (n + 1) / 2 :=
  ⟨HM.FunctionApproximation.multi_complete_card n d,
    HM.FunctionApproximation.multi_complete_card_two n⟩

/-- HM, p. 248 and Table 5.2: in two dimensions the complete set has `6` members for `d = 2`
(the book's list `(0,0), (0,1), (1,0), (0,2), (1,1), (2,0)`) and `10` for `d = 3`
(p. 252: "the 10 nodes of the complete set"). -/
theorem bs_complete_card_two :
    (HM.FunctionApproximation.multiComplete 2 2).card = 6 ∧
      (HM.FunctionApproximation.multiComplete 2 3).card = 10 := by
  rw [HM.FunctionApproximation.multi_complete_card, HM.FunctionApproximation.multi_complete_card]
  decide

/-- The index set of the complete basis (5.23): `k₁ = 0, …, d`, `k₂ = 0, …, d − k₁`. -/
def bsComplete2 (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter fun k => k.1 + k.2 ≤ d

/-- **HM, (5.23)**, p. 261: the index set `k₂ ≤ d − k₁` of the complete product basis is the
complete set `k₁ + k₂ ≤ d`. -/
theorem bs_complete_2d (d k₁ k₂ : ℕ) :
    (k₁, k₂) ∈ bsComplete2 d ↔ k₁ ≤ d ∧ k₂ ≤ d - k₁ := by
  simp only [bsComplete2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- HM, p. 263: the complete product bases of (5.23) with `d = 2` and `d = 3` have `6` and `10`
coefficients (against `9` and `16` for the tensor bases with `K₁ = K₂ = 2, 3`). -/
theorem bs_complete_23_card :
    (bsComplete2 2).card = 6 ∧ (bsComplete2 3).card = 10 ∧
      Fintype.card (Fin 2 → Fin 3) = 9 ∧ Fintype.card (Fin 2 → Fin 4) = 16 := by
  refine ⟨by decide, by decide, by simp, by simp⟩

/-- **HM, (5.16)**, p. 252: the collocation nodes `xⱼ = (x_{1l₁}, …, x_{nlₙ})`,
`x_{i,l} = ξ(z⁰_{i,l})`, built from the zeros of `T_{Kᵢ+1}`, lie in the box
`X = [x₁, x̄₁] × ⋯ × [xₙ, x̄ₙ]`. -/
theorem eq_5_16 {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (K : Fin n → ℕ)
    (l : (i : Fin n) → Fin (K i + 1)) (i : Fin n) :
    HM.FunctionApproximation.chebXi (a i) (b i)
        (Miao.NumericalMethods.nqChebNode (K i + 1) (l i)) ∈ Set.Icc (a i) (b i) :=
  (HM.FunctionApproximation.eq_13_28 (hab i)).1
    (Set.Ioo_subset_Icc_self (HM.DifferentiationIntegration.gcv_node_mem (l i)))

/-- HM, p. 254: the map `z ↦ ξ⁻¹(z) = x + (1 + z)(x̄ − x)/2` (`chebXi` in the code) has
derivative `(x̄ − x)/2`. -/
theorem bs_xi_deriv (a b z : ℝ) :
    HasDerivAt (HM.FunctionApproximation.chebXi a b) ((b - a) / 2) z := by
  have h := ((((hasDerivAt_id z).const_add 1).mul_const (b - a)).div_const 2).const_add a
  convert h using 1
  · ext y
    simp [HM.FunctionApproximation.chebXi]
  · simp

/-- HM, p. 254: the Jacobian of the coordinatewise map `ξ⁻¹ : [−1, 1]ⁿ → X` is the product of
the derivatives, `∏ᵢ (x̄ᵢ − xᵢ)/2 = 2⁻ⁿ (x̄₁ − x₁) ⋯ (x̄ₙ − xₙ)`. -/
theorem bs_jacobian {n : ℕ} (a b : Fin n → ℝ) :
    ∏ i, (b i - a i) / 2 = (∏ i, (b i - a i)) / 2 ^ n := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **HM, (5.18)**, pp. 254–255: with the Chebyshev weight `w(x) = ∏ᵢ 1/√(1 − ξᵢ(xᵢ)²)` the
Galerkin integral over the box is evaluated exactly by the product Gauss–Chebyshev sum
`πⁿ/2ⁿ ∏ᵢ (x̄ᵢ − xᵢ)/L ∑_{l₁…lₙ} ∏ᵢ pᵢ(z⁰_{lᵢ})` whenever the integrand is a product
`∏ᵢ pᵢ(ξᵢ(xᵢ))` of polynomials of degree `< 2L` (`ξᵢ` maps `[xᵢ, x̄ᵢ]` to `[−1, 1]`). -/
theorem eq_5_18 {d m : ℕ} (hm : 0 < m) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {p : Fin d → ℝ[X]} (hp : ∀ i, (p i).natDegree < 2 * m) :
    ∫ x, ∏ i, (p i).eval (HM.FunctionApproximation.chebXiInv (a i) (b i) (x i)) /
        √(1 - HM.FunctionApproximation.chebXiInv (a i) (b i) (x i) ^ 2)
        ∂(MeasureTheory.Measure.pi fun i => MeasureTheory.volume.restrict (Set.Ioc (a i) (b i))) =
      π ^ d / 2 ^ d * (∏ i, (b i - a i)) / (m : ℝ) ^ d *
        ∑ k : Fin d → Fin m, ∏ i, (p i).eval (Miao.NumericalMethods.nqChebNode m (k i)) := by
  have hinv : ∀ i z, HM.FunctionApproximation.chebXiInv (a i) (b i)
      (HM.FunctionApproximation.chebXi (a i) (b i) z) = z :=
    fun i => (HM.FunctionApproximation.eq_13_28 (hab i)).2.2.1
  have hcancel : ∀ i, ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (fun x => (p i).eval (HM.FunctionApproximation.chebXiInv (a i) (b i) x) /
        √(1 - HM.FunctionApproximation.chebXiInv (a i) (b i) x ^ 2))
          (HM.FunctionApproximation.chebXi (a i) (b i) z) * √(1 - z ^ 2) = (p i).eval z := by
    intro i z hz
    have hpos : 0 < √(1 - z ^ 2) := by
      apply Real.sqrt_pos.mpr
      nlinarith [hz.1, hz.2]
    simp only [hinv]
    field_simp
  refine (HM.DifferentiationIntegration.eq_14_23 (f := fun i x =>
    (p i).eval (HM.FunctionApproximation.chebXiInv (a i) (b i) x) /
      √(1 - HM.FunctionApproximation.chebXiInv (a i) (b i) x ^ 2)) hm hab hp hcancel).trans ?_
  have hsum : ∀ k : Fin d → Fin m,
      ∏ i, ((p i).eval (HM.FunctionApproximation.chebXiInv (a i) (b i)
          (HM.FunctionApproximation.chebXi (a i) (b i)
            (Miao.NumericalMethods.nqChebNode m (k i)))) /
          √(1 - HM.FunctionApproximation.chebXiInv (a i) (b i)
            (HM.FunctionApproximation.chebXi (a i) (b i)
              (Miao.NumericalMethods.nqChebNode m (k i))) ^ 2) *
          √(1 - Miao.NumericalMethods.nqChebNode m (k i) ^ 2)) =
        ∏ i, (p i).eval (Miao.NumericalMethods.nqChebNode m (k i)) := by
    intro k
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hcancel i _ (HM.DifferentiationIntegration.gcv_node_mem (k i))
  simp only [hsum]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_pow]
  field_simp

/-- HM, p. 255: the node counts quoted for the 16-dimensional Galerkin problem: three nodes per
dimension give `3¹⁶ = 43 046 721` evaluations, and the degree-5 monomial rule (14.26), with
`2n + 2ⁿ + 1` nodes, has `2¹⁶ + 33 = 65 569` at `n = 16`. -/
theorem bs_node_counts : 3 ^ 16 = 43046721 ∧ 2 * 16 + 2 ^ 16 + 1 = 65569 ∧
    2 ^ 16 + 33 = 65569 := by
  norm_num

end HM.WeightedResiduals
