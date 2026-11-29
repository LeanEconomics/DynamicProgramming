/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import HMFunctionApproximation.ChebyshevRegression

/-!
# Multivariate extensions

HM, §13.9.1–13.9.3, pp. 777–783.

* §13.9.1: the tensor product basis (13.41) has `(1 + K)ᵈ` members (`multi_tensor_card`); the
  complete set `P_K^d` (exponents with `∑ kᵢ ≤ K`) has `C(d + K, K)` members
  (`multi_complete_card`), so `1 + d + d(d + 1)/2` for `K = 2` (`multi_complete_card_two`); for
  `d = K = 2` the sets have `6` and `9` members (`multi_example_counts`).
* §13.9.2, bilinear interpolation (13.42) (`bilinear`): it is the two-step tensor product of
  linear interpolations (`eq_13_42_two_step`), reproduces `f` at the four corners
  (`eq_13_42_corners`) and is the polynomial `c₀ + c₁(x₁ − x₁ᵢ) + c₂(x₂ − x₂ⱼ) +
  c₃(x₁ − x₁ᵢ)(x₂ − x₂ⱼ)` (`eq_13_42_coeffs`).
* §13.9.3: the Gram matrix of the 2-D least-squares problem is diagonal with `π²`, `π²/2`
  (exactly one index `0`) and `π²/4` (`cheb2_gram`); the coefficients (13.43) are exact for
  tensor polynomials of degree `≤ K` in each variable (`eq_13_43_exact`); (13.44)
  `Γ = D T F T′ D` (`eq_13_44`); the `d`-dimensional formula (13.45) is exact on the tensor basis
  and its combinations (`eq_13_45_basis`, `eq_13_45_exact`).

Corrections. The Gram diagonal is printed as `π²/2` for `i = j = 2, …, 3 + K` and `π²/4` for
`i = j = 4 + K, …, (1 + K)²` with `i = 1 + r₂ + r₁(1 + K)`; the `π²/2` entries are those with
exactly one of `r₁, r₂` zero, which are not contiguous: at `K = 1` the index `4 ≤ 3 + K` is
`(r₁, r₂) = (1, 1)`, whose entry is `π²/4` (`cheb2_gram_printed_counterexample`). The count
`C(d + K, K)` for general `K` is not in the book (it cites Judd for `K = 2`).
-/

namespace HM.FunctionApproximation

open Polynomial Polynomial.Chebyshev Real Finset

/-- **HM, p. 778**: the tensor product basis (13.41) with `K + 1` polynomials in each of `d`
variables has `(1 + K)ᵈ` members. -/
theorem multi_tensor_card (d K : ℕ) : Fintype.card (Fin d → Fin (K + 1)) = (1 + K) ^ d := by
  simp [add_comm]

/-- HM, p. 778: the exponent vectors `(k₁, …, k_d)` of the complete set of polynomials
`P_K^d`, `∑ kᵢ ≤ K`. -/
def multiComplete (d K : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ => range (K + 1)).filter fun k => ∑ i, k i ≤ K

/-- HM, p. 778: the complete set `P_K^d` has `C(d + K, K)` members (by stars and bars, via the
slack variable `K − ∑ kᵢ`). -/
theorem multi_complete_card (d K : ℕ) : (multiComplete d K).card = (d + K).choose K := by
  have hpi : (piAntidiag (univ : Finset (Fin (d + 1))) K).card = (d + K).choose K := by
    have h1 := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin (d + 1)))) K
    rw [finsuppAntidiag, card_map, card_attach] at h1
    rw [h1, card_univ, Fintype.card_fin]
    congr 1; omega
  rw [← hpi]
  refine card_bij' (fun k _ => Fin.snoc k (K - ∑ i, k i)) (fun g _ => Fin.init g) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [multiComplete, mem_filter] at hk
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega
  · intro g hg
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hg
    rw [Fin.sum_univ_castSucc] at hg
    simp only [multiComplete, mem_filter, Fintype.mem_piFinset, mem_range, Fin.init]
    refine ⟨fun i => ?_, by omega⟩
    have : g i.castSucc ≤ ∑ j : Fin d, g j.castSucc :=
      single_le_sum (f := fun j : Fin d => g j.castSucc) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
    omega
  · intro k _
    exact Fin.init_snoc _ _
  · intro g hg
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hg
    rw [Fin.sum_univ_castSucc] at hg
    have hlast : K - ∑ i, Fin.init g i = g (Fin.last d) := by
      simp only [Fin.init]; omega
    rw [hlast]
    exact Fin.snoc_init_self g

/-- **HM, p. 778**: for `K = 2` the complete set has `1 + d + d(d + 1)/2` members. -/
theorem multi_complete_card_two (d : ℕ) :
    (multiComplete d 2).card = 1 + d + d * (d + 1) / 2 := by
  rw [multi_complete_card, Nat.choose_two_right]
  have h : (d + 2) * (d + 2 - 1) = d * (d + 1) + 2 * (d + 1) := by
    rw [show d + 2 - 1 = d + 1 by omega]; ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]
  omega

/-- HM, p. 778: for `d = K = 2` the complete set `P₂²` has 6 members and the tensor product set
`Φ` has 9. -/
theorem multi_example_counts :
    (multiComplete 2 2).card = 6 ∧ Fintype.card (Fin 2 → Fin 3) = 9 := by
  refine ⟨by rw [multi_complete_card_two], by simp⟩

/-- HM, (13.42), p. 780: the bilinear interpolant on `[x₁ᵢ, x₁ᵢ₊₁] × [x₂ⱼ, x₂ⱼ₊₁]` with corner
values `f₀₀ = f(x₁ᵢ, x₂ⱼ)`, `f₁₀ = f(x₁ᵢ₊₁, x₂ⱼ)`, `f₀₁ = f(x₁ᵢ, x₂ⱼ₊₁)`,
`f₁₁ = f(x₁ᵢ₊₁, x₂ⱼ₊₁)`. -/
noncomputable def bilinear (u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ x₁ x₂ : ℝ) : ℝ :=
  (u₁ - x₁) / (u₁ - u₀) * ((v₁ - x₂) / (v₁ - v₀)) * f₀₀ +
    (x₁ - u₀) / (u₁ - u₀) * ((v₁ - x₂) / (v₁ - v₀)) * f₁₀ +
    (u₁ - x₁) / (u₁ - u₀) * ((x₂ - v₀) / (v₁ - v₀)) * f₀₁ +
    (x₁ - u₀) / (u₁ - u₀) * ((x₂ - v₀) / (v₁ - v₀)) * f₁₁

/-- HM, p. 780: (13.42) is the interpolation in `x₂` of the two interpolations in `x₁`,
`f̂(x₁, x₂) = L₂,₀(x₂) f̂(x₁, x₂ⱼ) + L₂,₁(x₂) f̂(x₁, x₂ⱼ₊₁)`. -/
theorem eq_13_42_two_step (u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ x₁ x₂ : ℝ) :
    bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ x₁ x₂ =
      (v₁ - x₂) / (v₁ - v₀) * ((u₁ - x₁) / (u₁ - u₀) * f₀₀ + (x₁ - u₀) / (u₁ - u₀) * f₁₀) +
      (x₂ - v₀) / (v₁ - v₀) * ((u₁ - x₁) / (u₁ - u₀) * f₀₁ + (x₁ - u₀) / (u₁ - u₀) * f₁₁) := by
  unfold bilinear; ring

/-- HM, p. 780: the bilinear interpolant reproduces `f` at the four corners. -/
theorem eq_13_42_corners {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (f₀₀ f₁₀ f₀₁ f₁₁ : ℝ) :
    bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ u₀ v₀ = f₀₀ ∧
      bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ u₁ v₀ = f₁₀ ∧
      bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ u₀ v₁ = f₀₁ ∧
      bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ u₁ v₁ = f₁₁ := by
  have hu' : u₁ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hv' : v₁ - v₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  unfold bilinear
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [div_self hu', div_self hv']

/-- HM, p. 779: (13.42) is the bilinear polynomial
`p₂ⁱʲ(x) = c₀ + c₁(x₁ − x₁ᵢ) + c₂(x₂ − x₂ⱼ) + c₃(x₁ − x₁ᵢ)(x₂ − x₂ⱼ)` with `c₀ = f₀₀`,
`c₁ = (f₁₀ − f₀₀)/h₁`, `c₂ = (f₀₁ − f₀₀)/h₂`, `c₃ = (f₁₁ − f₁₀ − f₀₁ + f₀₀)/(h₁h₂)`. -/
theorem eq_13_42_coeffs {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (f₀₀ f₁₀ f₀₁ f₁₁ x₁ x₂ : ℝ) :
    bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ x₁ x₂ =
      f₀₀ + (f₁₀ - f₀₀) / (u₁ - u₀) * (x₁ - u₀) + (f₀₁ - f₀₀) / (v₁ - v₀) * (x₂ - v₀) +
        (f₁₁ - f₁₀ - f₀₁ + f₀₀) / ((u₁ - u₀) * (v₁ - v₀)) * (x₁ - u₀) * (x₂ - v₀) := by
  have hu' : u₁ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hv' : v₁ - v₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  unfold bilinear
  field_simp
  ring

/-- The one-dimensional Chebyshev Gram entry `∫₋₁¹ T_r T_k /√(1 − z²) dz` of HM p. 782. -/
noncomputable def chebGram1 (r k : ℕ) : ℝ :=
  ∫ z in (-1 : ℝ)..1, (T ℝ r).eval z * (T ℝ k).eval z / √(1 - z ^ 2)

/-- HM, p. 782: the entry `a_{ij} = ∫ T_{r₁}T_{k₁}/√(1 − z₁²) (∫ T_{r₂}T_{k₂}/√(1 − z₂²) dz₂) dz₁`
of the 2-D normal equations, `i = 1 + r₂ + r₁(1 + K)`, `j = 1 + k₂ + k₁(1 + K)`. -/
noncomputable def chebGram2 (r₁ r₂ k₁ k₂ : ℕ) : ℝ :=
  ∫ z₁ in (-1 : ℝ)..1, (T ℝ r₁).eval z₁ * (T ℝ k₁).eval z₁ / √(1 - z₁ ^ 2) *
    ∫ z₂ in (-1 : ℝ)..1, (T ℝ r₂).eval z₂ * (T ℝ k₂).eval z₂ / √(1 - z₂ ^ 2)

/-- **HM, p. 782** (corrected): the 2-D Gram matrix is diagonal, with entry `π²` at
`r₁ = r₂ = 0`, `π²/2` when exactly one of `r₁, r₂` is `0`, and `π²/4` when neither is. -/
theorem cheb2_gram (r₁ r₂ k₁ k₂ : ℕ) :
    chebGram2 r₁ r₂ k₁ k₂ = if r₁ ≠ k₁ ∨ r₂ ≠ k₂ then 0 else
      if r₁ = 0 ∧ r₂ = 0 then π ^ 2 else if r₁ = 0 ∨ r₂ = 0 then π ^ 2 / 2 else π ^ 2 / 4 := by
  have hprod : chebGram2 r₁ r₂ k₁ k₂ = chebGram1 r₁ k₁ * chebGram1 r₂ k₂ := by
    unfold chebGram2 chebGram1; exact intervalIntegral.integral_mul_const _ _
  rw [hprod]
  unfold chebGram1
  rw [eq_13_31, eq_13_31]
  rcases eq_or_ne r₁ k₁ with h1 | h1 <;> rcases eq_or_ne r₂ k₂ with h2 | h2
  · subst h1 h2
    by_cases a : r₁ = 0 <;> by_cases b : r₂ = 0 <;> simp [a, b] <;> ring
  · simp [h2]
  · simp [h1]
  · simp [h1]

/-- **HM, p. 782**, the printed index ranges are wrong: at `K = 1` the index
`i = 1 + r₂ + r₁(1 + K) = 4` lies in the printed range `2, …, 3 + K` of `π²/2`, but it is
`(r₁, r₂) = (1, 1)` and its entry is `π²/4`. -/
theorem cheb2_gram_printed_counterexample :
    (1 + 1 + 1 * (1 + 1) = 4 ∧ 2 ≤ 4 ∧ 4 ≤ 3 + 1) ∧ chebGram2 1 1 1 1 = π ^ 2 / 4 ∧
      π ^ 2 / 4 ≠ π ^ 2 / 2 := by
  refine ⟨by norm_num, by rw [cheb2_gram]; simp, ?_⟩
  have : 0 < π ^ 2 := by positivity
  intro h; linarith

/-- The weight `c_r` of HM (13.43): `2` for `r = 0`, `1` otherwise. -/
noncomputable def chebC43 (r : ℕ) : ℝ := if r = 0 then 2 else 1

/-- **HM, (13.43)**, p. 782: the 2-D Chebyshev coefficients
`γ_{r₁r₂} = 4/(c_{r₁}c_{r₂}m²) ∑_{k₁}∑_{k₂} T_{r₁}(z⁰_{k₁})T_{r₂}(z⁰_{k₂}) f(z⁰_{k₁}, z⁰_{k₂})`. -/
noncomputable def cheb2Coef (m : ℕ) (f : ℝ → ℝ → ℝ) (r₁ r₂ : ℕ) : ℝ :=
  4 / (chebC43 r₁ * chebC43 r₂ * m ^ 2) * ∑ k₁ : Fin m, ∑ k₂ : Fin m,
    (T ℝ r₁).eval (chebZ m k₁) * (T ℝ r₂).eval (chebZ m k₂) * f (chebZ m k₁) (chebZ m k₂)

/-- (13.43) as two one-dimensional coefficients (13.35), the inner in `z₂`. -/
theorem cheb2Coef_nested (m : ℕ) (f : ℝ → ℝ → ℝ) (r₁ r₂ : ℕ) :
    cheb2Coef m f r₁ r₂ = chebCoef m (fun z₁ => chebCoef m (fun z₂ => f z₁ z₂) r₂) r₁ := by
  have hc : 4 / (chebC43 r₁ * chebC43 r₂ * (m : ℝ) ^ 2) = chebCk r₁ / m * (chebCk r₂ / m) := by
    unfold chebC43 chebCk
    split_ifs <;> ring
  unfold cheb2Coef chebCoef
  dsimp only
  rw [hc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k₁ _ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k₂ _ => ?_)
  ring

/-- **HM, (13.43)**, p. 782, exactness: if `f(z₁, z₂) = ∑_{i₁, i₂ ≤ K} α_{i₁i₂}T_{i₁}(z₁)T_{i₂}(z₂)`
and `m ≥ K + 1`, then `γ_{r₁r₂} = α_{r₁r₂}` for `r₁, r₂ ≤ K`. -/
theorem eq_13_43_exact {K m : ℕ} (hKm : K + 1 ≤ m) (α : ℕ → ℕ → ℝ) {r₁ r₂ : ℕ}
    (h₁ : r₁ ≤ K) (h₂ : r₂ ≤ K) :
    cheb2Coef m (fun z₁ z₂ => ∑ i₁ ∈ range (K + 1), ∑ i₂ ∈ range (K + 1),
      α i₁ i₂ * (T ℝ i₁).eval z₁ * (T ℝ i₂).eval z₂) r₁ r₂ = α r₁ r₂ := by
  rw [cheb2Coef_nested]
  have hinner : ∀ z₁ : ℝ, chebCoef m (fun z₂ => ∑ i₁ ∈ range (K + 1), ∑ i₂ ∈ range (K + 1),
      α i₁ i₂ * (T ℝ i₁).eval z₁ * (T ℝ i₂).eval z₂) r₂ =
      ∑ i₁ ∈ range (K + 1), α i₁ r₂ * (T ℝ i₁).eval z₁ := by
    intro z₁
    have e : (fun z₂ => ∑ i₁ ∈ range (K + 1), ∑ i₂ ∈ range (K + 1),
        α i₁ i₂ * (T ℝ i₁).eval z₁ * (T ℝ i₂).eval z₂) =
        fun z₂ => ∑ i₂ ∈ range (K + 1), (∑ i₁ ∈ range (K + 1), α i₁ i₂ * (T ℝ i₁).eval z₁) *
          (T ℝ i₂).eval z₂ := by
      funext z₂
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i₂ _ => by rw [Finset.sum_mul])
    rw [e, eq_13_35_exact hKm _ h₂]
  simp_rw [hinner]
  exact eq_13_35_exact hKm (fun i₁ => α i₁ r₂) h₁

/-- **HM, (13.44)**, p. 783: with `F_{k₁k₂} = f(z⁰_{k₁}, z⁰_{k₂})`, the coefficient matrix of
(13.43) is `Γ = D T_{K,m} F T_{K,m}′ D`. -/
theorem eq_13_44 (K m : ℕ) (f : ℝ → ℝ → ℝ) (r₁ r₂ : Fin (K + 1)) :
    (chebD K m * chebTMatrix K m * Matrix.of (fun k₁ k₂ => f (chebZ m k₁) (chebZ m k₂)) *
      (chebTMatrix K m).transpose * chebD K m) r₁ r₂ = cheb2Coef m f r₁ r₂ := by
  rw [cheb2Coef_nested]
  have hDT : chebD K m * chebTMatrix K m =
      Matrix.of (fun (k : Fin (K + 1)) (j : Fin m) =>
        chebCk (k : ℕ) / m * (T ℝ (k : ℕ)).eval (chebZ m j)) := by
    ext k j
    simp [chebD, chebTMatrix, Matrix.diagonal_mul]
  rw [hDT, chebD, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, chebTMatrix, chebCoef]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => ?_))
  ring

/-- **HM, (13.45)**, p. 783: the `d`-dimensional coefficients
`γ_r = 2ᵈ/(c_{r₁}⋯c_{r_d} mᵈ) ∑_{k} T_{r₁}(z⁰_{k₁})⋯T_{r_d}(z⁰_{k_d}) f(z⁰_{k₁}, …, z⁰_{k_d})`,
written with `2ᵈ/(c_{r₁}⋯c_{r_d}) = ∏ⱼ chebCk(rⱼ)`. -/
noncomputable def chebDCoef (d m : ℕ) (f : (Fin d → ℝ) → ℝ) (r : Fin d → ℕ) : ℝ :=
  (∏ j, chebCk (r j)) / (m : ℝ) ^ d * ∑ k : Fin d → Fin m,
    (∏ j, (T ℝ (r j)).eval (chebZ m (k j))) * f fun j => chebZ m (k j)

/-- **HM, (13.45)**, p. 783, on the tensor basis: for `s` with all `sⱼ < m` and `r` with all
`rⱼ < m`, the coefficient of `∏ⱼ T_{sⱼ}(zⱼ)` is `1` at `r = s` and `0` otherwise. -/
theorem eq_13_45_basis {d m : ℕ} (hm : 0 < m) {r s : Fin d → ℕ} (hr : ∀ j, r j < m)
    (hs : ∀ j, s j < m) :
    chebDCoef d m (fun z => ∏ j, (T ℝ (s j)).eval (z j)) r = if r = s then 1 else 0 := by
  unfold chebDCoef
  have hsum : ∑ k : Fin d → Fin m, (∏ j, (T ℝ (r j)).eval (chebZ m (k j))) *
      ∏ j, (T ℝ (s j)).eval (chebZ m (k j)) =
      ∏ j, ∑ k : Fin m, (T ℝ (r j)).eval (chebZ m k) * (T ℝ (s j)).eval (chebZ m k) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.prod_mul_distrib]
  rw [hsum]
  simp_rw [fun j => cheb_orth_fin (hr j) (hs j)]
  have hp : (m : ℝ) ^ d = ∏ _j : Fin d, (m : ℝ) := by simp
  rw [div_eq_mul_inv, hp, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  split_ifs with hrs
  · subst hrs
    refine Finset.prod_eq_one (fun j _ => ?_)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    rw [← div_eq_mul_inv]
    exact cheb_ck_norm hm
  · obtain ⟨j, hj⟩ : ∃ j, r j ≠ s j := by
      by_contra h; push Not at h; exact hrs (funext h)
    exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])

/-- **HM, (13.45)**, p. 783, exactness: if `f(z) = ∑_{s} α_s ∏ⱼ T_{sⱼ}(zⱼ)` over exponents
`sⱼ ≤ K`, `m ≥ K + 1`, then `γ_r = α_r` for every `r` with `rⱼ ≤ K`. -/
theorem eq_13_45_exact {d K m : ℕ} (hKm : K + 1 ≤ m) (α : (Fin d → Fin (K + 1)) → ℝ)
    (r : Fin d → Fin (K + 1)) :
    chebDCoef d m (fun z => ∑ s, α s * ∏ j, (T ℝ (s j : ℕ)).eval (z j))
      (fun j => (r j : ℕ)) = α r := by
  have hlin : chebDCoef d m (fun z => ∑ s, α s * ∏ j, (T ℝ (s j : ℕ)).eval (z j))
      (fun j => (r j : ℕ)) = ∑ s, α s *
        chebDCoef d m (fun z => ∏ j, (T ℝ (s j : ℕ)).eval (z j)) (fun j => (r j : ℕ)) := by
    unfold chebDCoef
    dsimp only
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  rw [hlin, Finset.sum_eq_single r]
  · rw [eq_13_45_basis (by omega) (fun j => by omega) (fun j => by omega)]; simp
  · intro s _ hs
    rw [eq_13_45_basis (by omega) (fun j => by omega) (fun j => by omega)]
    have : (fun j => (r j : ℕ)) ≠ fun j => (s j : ℕ) := by
      intro h; apply hs; funext j; exact Fin.ext (congrFun h j).symm
    simp [this]
  · intro h; exact absurd (mem_univ r) h

end HM.FunctionApproximation
