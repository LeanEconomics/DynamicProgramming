/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferentiationIntegration.GaussRemainder
import HMFunctionApproximation.Chebyshev
import NumericalMethods.NQChebyshev

/-!
# Gauss–Chebyshev quadrature

HM, §14.3.2, pp. 799–800: Theorem 14.3.1, its use for (13.32), the remainder, and the
Gauss–Lobatto rule (14.20). The weight is `w(z) = (1 − z²)^{−1/2}` on `[−1, 1]`, written
`(√(1 − z²))⁻¹`; integrals are over `[−1, 1]` (the endpoints are null).

* `theorem_14_3_1`: with the zeros `z⁰ₖ` of `T_K` and weights `π/K` the rule is exact for every
  polynomial of degree `≤ 2K − 1` (Miao's `nq_chebyshev_exact`, with the nodes identified as the
  zeros of `T_K`).
* `eq_13_32_gauss`: hence the discrete sum (13.32) equals the integral (13.31) when `i + j < 2K`.
* `gc_T_eq_prod`: `T_K = 2^{K−1} ∏ₖ (X − z⁰ₖ)`.
* `theorem_14_3_1_remainder`: for `f ∈ C²ᴷ`,
  `I − I_K = π f⁽²ᴷ⁾(ξ)/(2^{2K−1}(2K)!)` for some `ξ ∈ [−1, 1]` (from `gr_remainder`).
* `gc_exact_of_T`: a rule that is exact on `T₀, …, T_{N−1}` (in the `θ`-form) is exact on all
  polynomials of degree `< N`.
* (14.20): the Gauss–Lobatto rule on the extrema `z̄ₖ = cos(kπ/K)` (`gcLobatto`), its printed form
  (`eq_14_20`), and its exactness for degree `≤ 2K − 1` (`eq_14_20_exact`).

**Departures.** The book's remainder is written `I − Iₙ` and `f^{2K}`; we read `I − I_K` and the
`2K`-th derivative, and require `f ∈ C²ᴷ` on `ℝ`. The book's sum in (14.19) runs over `i`; it is
`k`. The book gives no exactness degree for (14.20); it is `2K − 1`.
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset Real
open Polynomial.Chebyshev (T)

/-- HM, (14.19), p. 799: the Gauss–Chebyshev nodes `z⁰ₖ = cos((2k − 1)π/(2K))`, `k = 1, …, K`
(0-based: Miao's `nqChebNode`), are the zeros of `T_K`. -/
theorem gc_node_zero (K : ℕ) (k : Fin K) :
    (T ℝ K).eval (Miao.NumericalMethods.nqChebNode K k) = 0 := by
  rw [HM.FunctionApproximation.eq_13_29]
  refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [Miao.NumericalMethods.nqChebNode]
  congr 1
  push_cast
  ring

/-- **Theorem 14.3.1** (HM, p. 799): let `z⁰ₖ` be the zeros of `T_K` and `ωₖ = π/K`. The
approximation `∫₋₁¹ w(z) f(z) dz ≃ ∑ₖ ωₖ f(z⁰ₖ)` is exact for all polynomials of degree `2K − 1`
or less. -/
theorem theorem_14_3_1 {K : ℕ} (hK : 0 < K) {p : ℝ[X]} (hp : p.natDegree < 2 * K) :
    (∀ k : Fin K, (T ℝ K).eval (Miao.NumericalMethods.nqChebNode K k) = 0) ∧
      ∫ z in Set.Icc (-1) 1, p.eval z * (√(1 - z ^ 2))⁻¹ =
        ∑ k : Fin K, π / K * p.eval (Miao.NumericalMethods.nqChebNode K k) :=
  ⟨gc_node_zero K, Miao.NumericalMethods.nq_chebyshev_exact hK hp⟩

/-- HM, p. 799: since `deg(TᵢTⱼ) = i + j`, Theorem 14.3.1 implies that the discrete sum (13.32)
equals the integral (13.31) whenever `i + j < 2K`. -/
theorem eq_13_32_gauss {K i j : ℕ} (hK : 0 < K) (hij : i + j < 2 * K) :
    ∫ z in Set.Icc (-1) 1, (T ℝ i).eval z * (T ℝ j).eval z * (√(1 - z ^ 2))⁻¹ =
      π / K * ∑ k : Fin K, (T ℝ i).eval (Miao.NumericalMethods.nqChebNode K k) *
        (T ℝ j).eval (Miao.NumericalMethods.nqChebNode K k) := by
  have hd : (T ℝ i * T ℝ j).natDegree < 2 * K := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [Polynomial.Chebyshev.natDegree_T, Polynomial.Chebyshev.natDegree_T]
    simpa using hij
  have h := (theorem_14_3_1 hK hd).2
  simp only [eval_mul] at h
  rw [h, Finset.mul_sum]

/-- `T_K = 2^{K−1} ∏ₖ (X − z⁰ₖ)` for `K ≥ 1`. -/
theorem gc_T_eq_prod {K : ℕ} (hK : 0 < K) :
    T ℝ K =
      C ((2 : ℝ) ^ (K - 1)) * ∏ k : Fin K, (X - C (Miao.NumericalMethods.nqChebNode K k)) := by
  set Q : ℝ[X] := ∏ k : Fin K, (X - C (Miao.NumericalMethods.nqChebNode K k)) with hQ
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hQd : Q.natDegree = K := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have hTd : (T ℝ K).natDegree = K := by rw [Polynomial.Chebyshev.natDegree_T]; simp
  have hTl : (T ℝ K).leadingCoeff = 2 ^ (K - 1) := by
    rw [Polynomial.Chebyshev.leadingCoeff_T]; simp
  have hinj : Function.Injective (Miao.NumericalMethods.nqChebNode K) := by
    intro a b hab
    have ha : (2 * (a : ℝ) + 1) * π / (2 * K) ∈ Set.Icc 0 π := by
      have : (a : ℝ) + 1 ≤ K := by exact_mod_cast a.isLt
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    have hb : (2 * (b : ℝ) + 1) * π / (2 * K) ∈ Set.Icc 0 π := by
      have : (b : ℝ) + 1 ≤ K := by exact_mod_cast b.isLt
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    have e := Real.injOn_cos ha hb hab
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    field_simp at e
    have : (a : ℝ) = b := by nlinarith [pi_pos]
    exact Fin.ext (by exact_mod_cast this)
  set D : ℝ[X] := T ℝ K - C ((2 : ℝ) ^ (K - 1)) * Q with hD
  have hD0 : D = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero D hinj (fun k => ?_) ?_
    · simp only [hD, eval_sub, eval_mul, eval_C, gc_node_zero K k, hQ, eval_prod, eval_X]
      rw [Finset.prod_eq_zero (mem_univ k) (sub_self _)]
      ring
    · rw [Fintype.card_fin]
      by_cases hD0 : D = 0
      · rw [hD0, natDegree_zero]; exact hK
      · have hdeg : (C ((2 : ℝ) ^ (K - 1)) * Q).degree = (T ℝ K).degree := by
          rw [degree_C_mul (by positivity), degree_eq_natDegree hQm.ne_zero,
            degree_eq_natDegree (fun h => by rw [h] at hTd; simp at hTd; omega), hQd, hTd]
        have hlc : (T ℝ K).leadingCoeff = (C ((2 : ℝ) ^ (K - 1)) * Q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, hQm.leadingCoeff, mul_one, hTl]
        have hlt := degree_sub_lt_left hdeg.symm
          (fun h => by rw [h] at hTd; simp at hTd; omega) hlc
        rw [← hTd]
        exact natDegree_lt_natDegree hD0 hlt
  rw [hD, sub_eq_zero] at hD0
  exact hD0

/-- The Chebyshev weight has finite moments on `[−1, 1]`. -/
theorem gc_moments (k : ℕ) :
    Integrable (fun y => y ^ k * (√(1 - y ^ 2))⁻¹) (volume.restrict (Set.Icc (-1) 1)) :=
  Miao.NumericalMethods.nq_chebyshev_integrableOn
    ((continuous_pow k).comp Real.continuous_cos).integrableOn_Icc

/-- The Chebyshev moment functional is positive. -/
theorem gc_positive :
    gqPositive (volume.restrict (Set.Icc (-1) 1)) (fun y => (√(1 - y ^ 2))⁻¹) := by
  refine gq_positive_of_Ioo gc_moments (fun y => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (by norm_num : (-1 : ℝ) < 1) (fun y hy => ?_) (fun A => ?_)
  · have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    exact inv_pos.mpr (Real.sqrt_pos.mpr this)
  · exact (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Icc_self)).trans
      (Measure.le_restrict_apply _ _)

/-- HM, p. 800 (Chawla; Judd (7.2.4)): for `f ∈ C²ᴷ` (`K ≥ 1`) the Gauss–Chebyshev error is
`I − I_K = π f⁽²ᴷ⁾(ξ)/(2^{2K−1}(2K)!)` for some `ξ ∈ [−1, 1]`. -/
theorem theorem_14_3_1_remainder {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * n + 2) f) :
    ∃ ξ ∈ Set.Icc (-1 : ℝ) 1,
      (∫ z in Set.Icc (-1) 1, f z * (√(1 - z ^ 2))⁻¹) -
          ∑ k : Fin (n + 1), π / (n + 1 : ℕ) * f (Miao.NumericalMethods.nqChebNode (n + 1) k) =
        π * iteratedDeriv (2 * n + 2) f ξ / (2 ^ (2 * n + 1) * (2 * n + 2).factorial) := by
  have hK : 0 < n + 1 := Nat.succ_pos n
  have hinj : Function.Injective (Miao.NumericalMethods.nqChebNode (n + 1)) := by
    intro a b hab
    by_contra hne
    have ha : (2 * (a : ℝ) + 1) * π / (2 * (n + 1 : ℕ)) ∈ Set.Icc 0 π := by
      have : (a : ℝ) + 1 ≤ (n + 1 : ℕ) := by exact_mod_cast a.isLt
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    have hb : (2 * (b : ℝ) + 1) * π / (2 * (n + 1 : ℕ)) ∈ Set.Icc 0 π := by
      have : (b : ℝ) + 1 ≤ (n + 1 : ℕ) := by exact_mod_cast b.isLt
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    have e := Real.injOn_cos ha hb hab
    field_simp at e
    have : (a : ℝ) = b := by nlinarith [pi_pos]
    exact hne (Fin.ext (by exact_mod_cast this))
  have hfi : Integrable (fun y => f y * (√(1 - y ^ 2))⁻¹) (volume.restrict (Set.Icc (-1) 1)) :=
    Miao.NumericalMethods.nq_chebyshev_integrableOn
      ((hf.continuous.comp Real.continuous_cos).integrableOn_Icc)
  obtain ⟨ξ, hξ, e⟩ := gr_remainder gc_moments (fun y => inv_nonneg.mpr (Real.sqrt_nonneg _))
    gc_positive hinj (Miao.NumericalMethods.nq_chebyshev_isGaussRule hK) Set.ordConnected_Icc
    (fun k => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (ae_restrict_mem measurableSet_Icc)
    hf hfi
  refine ⟨ξ, hξ, ?_⟩
  rw [e]
  -- the constant `∫ ∏ₖ (y − z⁰ₖ)² w = π/2^{2K−1}`
  have hprod : ∀ y, ∏ k, (y - Miao.NumericalMethods.nqChebNode (n + 1) k) =
      (T ℝ (n + 1 : ℕ)).eval y / 2 ^ n := by
    intro y
    rw [gc_T_eq_prod hK, eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C, Nat.add_sub_cancel]
    field_simp
  have hT2 : ∫ z in Set.Icc (-1 : ℝ) 1, (T ℝ (n + 1 : ℕ)).eval z ^ 2 * (√(1 - z ^ 2))⁻¹ =
      π / 2 := by
    have h := HM.FunctionApproximation.eq_13_31 (n + 1) (n + 1)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_one_ne_zero] at h
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at h
    rw [← h]
    congr 1
    funext z
    rw [div_eq_mul_inv, sq]
  have hK2 : ∫ y in Set.Icc (-1 : ℝ) 1,
      (∏ k, (y - Miao.NumericalMethods.nqChebNode (n + 1) k)) ^ 2 * (√(1 - y ^ 2))⁻¹ =
      π / 2 ^ (2 * n + 1) := by
    simp_rw [hprod]
    have e2 : ∀ z : ℝ, ((T ℝ (n + 1 : ℕ)).eval z / 2 ^ n) ^ 2 * (√(1 - z ^ 2))⁻¹ =
        (4 ^ n)⁻¹ * ((T ℝ (n + 1 : ℕ)).eval z ^ 2 * (√(1 - z ^ 2))⁻¹) := by
      intro z
      rw [div_pow, ← pow_mul, show (4 : ℝ) ^ n = 2 ^ (n * 2) by rw [pow_mul']; norm_num]
      ring
    simp_rw [e2]
    rw [integral_const_mul, hT2, pow_succ, pow_mul]
    norm_num
    ring
  rw [hK2]
  field_simp

/-- A rule `∑ⱼ cⱼ p(yⱼ)` that reproduces `∫₀^π Tₖ(cos θ) dθ` for `k < N` reproduces
`∫₀^π p(cos θ) dθ` for every polynomial of degree `< N` (expansion in the Chebyshev basis). -/
theorem gc_exact_of_T {ι : Type*} (s : Finset ι) (c y : ι → ℝ) {N : ℕ}
    (hT : ∀ k < N, ∫ θ in (0 : ℝ)..π, (T ℝ k).eval (Real.cos θ) =
      ∑ j ∈ s, c j * (T ℝ k).eval (y j)) :
    ∀ d, ∀ p : ℝ[X], p.natDegree = d → d < N →
      ∫ θ in (0 : ℝ)..π, p.eval (Real.cos θ) = ∑ j ∈ s, c j * p.eval (y j) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hpd hd
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have h0 := hT 0 hd
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, eval_one, mul_one] at h0
    rw [eq_C_of_natDegree_eq_zero hpd]
    simp only [eval_C, intervalIntegral.integral_const, smul_eq_mul]
    rw [← Finset.sum_mul, ← h0]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  · have hp0 : p ≠ 0 := by rintro rfl; simp at hpd; omega
    set T' : ℝ[X] := T ℝ (d : ℤ)
    have hTd : T'.natDegree = d := by simp [T']
    have hTl : T'.leadingCoeff = 2 ^ (d - 1) := by simp [T']
    have hT0 : T' ≠ 0 := by intro h; rw [h] at hTd; simp at hTd; omega
    set a : ℝ := p.leadingCoeff / 2 ^ (d - 1)
    have ha : a ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp0) (by positivity)
    set q : ℝ[X] := p - C a * T'
    have hdegCT : (C a * T').degree = p.degree := by
      rw [degree_C_mul ha, degree_eq_natDegree hT0, degree_eq_natDegree hp0, hTd, hpd]
    have hlcCT : p.leadingCoeff = (C a * T').leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C, hTl]
      simp only [a]
      field_simp
    have hqlt : q.degree < p.degree := degree_sub_lt_left hdegCT.symm hp0 hlcCT
    have hqd : q.natDegree < d := by
      by_cases hq0 : q = 0
      · rw [hq0, natDegree_zero]; exact hd1
      · rw [← hpd]; exact natDegree_lt_natDegree hq0 hqlt
    have hIq := ih q.natDegree hqd q rfl (by omega)
    have hIT := hT d hd
    have hpq : p = q + C a * T' := by simp [q]
    rw [hpq]
    simp only [eval_add, eval_mul, eval_C]
    have i1 : IntervalIntegrable (fun θ => q.eval (Real.cos θ)) volume 0 π :=
      (q.continuous.comp Real.continuous_cos).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => a * T'.eval (Real.cos θ)) volume 0 π :=
      (continuous_const.mul (T'.continuous.comp Real.continuous_cos)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, hIq, hIT,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- HM, (14.20), p. 800: the Gauss–Chebyshev formula on the extrema `z̄ₖ = cos(kπ/K)` of `T_K`,
`(π/K) ∑ₖ f(z̄ₖ)/cₖ` with `c₀ = c_K = 2` and `cₖ = 1` otherwise. -/
noncomputable def gcLobatto (K : ℕ) (f : ℝ → ℝ) : ℝ :=
  π / K * ∑ k ∈ range (K + 1), f (Real.cos (k * π / K)) / HM.FunctionApproximation.chebLobC K k

/-- HM, (14.20), p. 800, the printed form: for `K ≥ 1`,
`I_K = (π/K)[½ f(z̄₀) + f(z̄₁) + ⋯ + f(z̄_{K−1}) + ½ f(z̄_K)]`. -/
theorem eq_14_20 {K : ℕ} (hK : 0 < K) (f : ℝ → ℝ) :
    gcLobatto K f = π / K * (f (Real.cos (0 * π / K)) / 2 +
      ∑ k ∈ range (K - 1), f (Real.cos ((k + 1 : ℕ) * π / K)) + f (Real.cos (K * π / K)) / 2) := by
  obtain ⟨N, rfl⟩ : ∃ N, K = N + 1 := ⟨K - 1, by omega⟩
  rw [gcLobatto, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [HM.FunctionApproximation.chebLobC, Nat.cast_zero, true_or, ↓reduceIte, or_true,
    Nat.add_sub_cancel]
  have hmid : ∀ k ∈ range N, f (Real.cos (((k + 1 : ℕ) : ℝ) * π / ((N + 1 : ℕ) : ℝ))) /
      (if k + 1 = 0 ∨ k + 1 = N + 1 then (2 : ℝ) else 1) =
      f (Real.cos (((k + 1 : ℕ) : ℝ) * π / ((N + 1 : ℕ) : ℝ))) := by
    intro k hk
    have : ¬ (k + 1 = 0 ∨ k + 1 = N + 1) := by
      have := Finset.mem_range.mp hk; omega
    simp only [this, ↓reduceIte, div_one]
  rw [Finset.sum_congr rfl hmid]
  push_cast
  ring

/-- HM, (14.20), p. 800: the Gauss–Lobatto–Chebyshev rule is exact for every polynomial of degree
`≤ 2K − 1` (`K ≥ 1`). -/
theorem eq_14_20_exact {K : ℕ} (hK : 0 < K) {p : ℝ[X]} (hp : p.natDegree < 2 * K) :
    ∫ z in Set.Icc (-1) 1, p.eval z * (√(1 - z ^ 2))⁻¹ = gcLobatto K p.eval := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [Miao.NumericalMethods.nq_chebyshev_substitution]
  have hT : ∀ k < 2 * K, ∫ θ in (0 : ℝ)..π, (T ℝ k).eval (Real.cos θ) =
      ∑ j ∈ range (K + 1), (π / K / HM.FunctionApproximation.chebLobC K j) *
        (T ℝ k).eval (Real.cos (j * π / K)) := by
    intro k hk
    simp only [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
    rw [Miao.NumericalMethods.nq_integral_cos_nat_mul]
    have e : ∀ j ∈ range (K + 1), π / K / HM.FunctionApproximation.chebLobC K j *
        Real.cos (k * (j * π / K)) =
        π / K * (Real.cos ((k : ℝ) * (j * π / K)) / HM.FunctionApproximation.chebLobC K j) := by
      intro j _; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [HM.FunctionApproximation.cheb_lobatto_cos_sum_zero hK 0 (Or.inl rfl)]
      simp only [↓reduceIte]
      field_simp
    · rw [HM.FunctionApproximation.cheb_lobatto_cos_sum hk1 hk]
      simp [hk1.ne']
  rw [gc_exact_of_T (range (K + 1)) _ _ hT p.natDegree p rfl hp, gcLobatto, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end HM.DifferentiationIntegration
