/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Sort
import NumericalMethods.NIRunge

/-!
# Lagrange interpolation

HM, §13.5, pp. 753–758.

* **Theorem 13.5.1** (Weierstrass, `theorem_13_5_1`): a continuous function on `[a, b]` is the
  uniform limit of a sequence of polynomials.
* (13.14)–(13.15): for distinct nodes the Vandermonde system `X c = y` has the unique solution
  `c = X⁻¹ y` (`eq_13_15`), and the polynomial with these coefficients interpolates
  (`eq_13_14_interpolates`).
* (13.16): the line through `(x₀, y₀)`, `(x₁, y₁)`: its coefficients (`eq_13_16_coeffs`) and the
  Lagrange form `y₀ L₁,₀ + y₁ L₁,₁` (`eq_13_16`); it is monotone for increasing data and concave
  (affine) (`eq_13_16_shape`).
* (13.17)–(13.18): the Lagrange polynomials as products (`eq_13_17`), `L_{n,k}(x_i) = δ_{ik}`
  (`eq_13_17_nodes`), the Lagrange form interpolates and has degree `≤ n` (`eq_13_18`), and it is
  the same polynomial as the Vandermonde solution (`eq_13_18_eq_vandermonde`).
* The interpolation error, HM p. 756 (`lagrange_error`):
  `f(x) − pₙ(x) = f⁽ⁿ⁺¹⁾(ξ)/(n + 1)! · ∏ᵢ (x − xᵢ)` with `ξ ∈ (a, b)`, for any `x ∈ [a, b]` and
  any interpolating polynomial of degree `≤ n`, proved by the generalised Rolle theorem
  (`lagrange_rolle_iter`).
* Runge's phenomenon, p. 756: interpolation on equally spaced nodes need not converge uniformly
  (`lagrange_equispaced_not_convergent`, from Miao's `NumericalMethods`).

Departures. The error formula assumes `f` of class `Cⁿ⁺¹` on `ℝ` (the book: on `[a, b]`) and
`a < b`. The 2 × 2 system printed on p. 754 has `y₁ = c₀ + c₂x₁`; it is `c₀ + c₁x₁`.
-/

namespace HM.FunctionApproximation

open Polynomial Finset Nat

/-- **Theorem 13.5.1** (Weierstrass Approximation Theorem, HM, p. 753): a continuous `f` on
`[a, b]` is uniformly approximated by polynomials: there are polynomials `pₙ` such that for every
`ε > 0` some `N` has `|f(x) − pₙ(x)| < ε` for all `n ≥ N` and `x ∈ [a, b]`. -/
theorem theorem_13_5_1 {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ p : ℕ → ℝ[X], ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Set.Icc a b, |f x - (p n).eval x| < ε := by
  have h : ∀ n : ℕ, ∃ q : ℝ[X], ∀ x ∈ Set.Icc a b, |q.eval x - f x| < 1 / (n + 1) :=
    fun n => exists_polynomial_near_of_continuousOn a b f hf _ (by positivity)
  choose p hp using h
  refine ⟨p, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn x hx => ?_⟩
  rw [abs_sub_comm]
  calc |(p n).eval x - f x| < 1 / (n + 1) := hp n x hx
    _ ≤ 1 / (N + 1) := by gcongr
    _ < ε := hN

/-- HM, (13.14)–(13.15), p. 754: for distinct nodes `x₀, …, xₙ` the Vandermonde system
`X c = y`, `X_{ij} = x_iʲ`, has exactly one solution, `c = X⁻¹ y`. -/
theorem eq_13_15 {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (y : Fin (n + 1) → ℝ) :
    ∃! c, Matrix.mulVec (Matrix.vandermonde x) c = y ∧
      c = Matrix.mulVec (Matrix.vandermonde x)⁻¹ y := by
  have hdet : IsUnit (Matrix.vandermonde x).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  refine ⟨Matrix.mulVec (Matrix.vandermonde x)⁻¹ y, ⟨?_, rfl⟩, fun c hc => hc.2⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- HM, (13.14), p. 754: the polynomial `pₙ(x) = ∑ⱼ cⱼ xʲ` with coefficients solving `X c = y`
passes through the data: `pₙ(xᵢ) = yᵢ`. -/
theorem eq_13_14_interpolates {n : ℕ} (x c y : Fin (n + 1) → ℝ)
    (hc : Matrix.mulVec (Matrix.vandermonde x) c = y) (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), C (c j) * X ^ (j : ℕ)).eval (x i) = y i := by
  rw [← hc]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Matrix.mulVec, dotProduct,
    Matrix.vandermonde_apply]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- HM, p. 754–755: for `x₀ ≠ x₁` the system `y₀ = c₀ + c₁x₀`, `y₁ = c₀ + c₁x₁` holds exactly
when `c₁ = (y₁ − y₀)/(x₁ − x₀)` and `c₀ = y₀ − c₁x₀`. -/
theorem eq_13_16_coeffs {x₀ x₁ y₀ y₁ : ℝ} (h : x₀ ≠ x₁) (c₀ c₁ : ℝ) :
    (y₀ = c₀ + c₁ * x₀ ∧ y₁ = c₀ + c₁ * x₁) ↔
      (c₁ = (y₁ - y₀) / (x₁ - x₀) ∧ c₀ = y₀ - (y₁ - y₀) / (x₁ - x₀) * x₀) := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  constructor
  · rintro ⟨h0, h1⟩
    have hc1 : c₁ = (y₁ - y₀) / (x₁ - x₀) := by
      rw [eq_div_iff hne]; rw [h0, h1]; ring
    exact ⟨hc1, by rw [← hc1]; linarith⟩
  · rintro ⟨h1, h0⟩
    rw [h0, h1]
    constructor
    · ring
    · field_simp; ring

/-- **HM, (13.16)**, p. 755: the linear interpolant
`f̂(x) = f(x₀) + (f(x₁) − f(x₀))/(x₁ − x₀)·(x − x₀)`
`= y₀ (x₁ − x)/(x₁ − x₀) + y₁ (x − x₀)/(x₁ − x₀)`,
with `L₁,₀(x₀) = L₁,₁(x₁) = 1` and `L₁,₀(x₁) = L₁,₁(x₀) = 0`. -/
theorem eq_13_16 {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) (y₀ y₁ x : ℝ) :
    y₀ + (y₁ - y₀) / (x₁ - x₀) * (x - x₀) =
      y₀ * ((x₁ - x) / (x₁ - x₀)) + y₁ * ((x - x₀) / (x₁ - x₀)) ∧
    (x₁ - x₀) / (x₁ - x₀) = 1 ∧ (x₁ - x₁) / (x₁ - x₀) = 0 ∧ (x₀ - x₀) / (x₁ - x₀) = 0 := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨by field_simp; ring, div_self hne, by simp, by simp⟩

/-- HM, p. 755, shape preservation of (13.16): if `x₀ < x₁` and `y₀ ≤ y₁` (e.g. data of an
increasing `f`), the linear interpolant is monotone; it is affine, hence concave. -/
theorem eq_13_16_shape {x₀ x₁ y₀ y₁ : ℝ} (h : x₀ < x₁) (hy : y₀ ≤ y₁) :
    Monotone (fun x => y₀ + (y₁ - y₀) / (x₁ - x₀) * (x - x₀)) ∧
      ConcaveOn ℝ Set.univ (fun x => y₀ + (y₁ - y₀) / (x₁ - x₀) * (x - x₀)) := by
  have hs : 0 ≤ (y₁ - y₀) / (x₁ - x₀) := div_nonneg (by linarith) (by linarith)
  refine ⟨fun u v huv => by simp only; nlinarith, ?_⟩
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this
  nlinarith

/-- **HM, (13.17)**, p. 755: the `k`-th Lagrange polynomial evaluates as
`L_{n,k}(x) = ∏_{i ≠ k} (x − xᵢ)/(x_k − xᵢ)`. -/
theorem eq_13_17 {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (t : ℝ) :
    (Lagrange.basis univ x k).eval t = ∏ i ∈ univ.erase k, (t - x i) / (x k - x i) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
    eval_X]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [div_eq_inv_mul]

/-- HM, p. 756: for distinct nodes, `L_{n,k}(x_k) = 1` and `L_{n,k}(x_i) = 0` for `i ≠ k`. -/
theorem eq_13_17_nodes {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (k i : Fin (n + 1)) : (Lagrange.basis univ x k).eval (x i) = if i = k then 1 else 0 := by
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self (hx.injOn) (mem_univ _)
  · exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_univ _)

/-- **HM, (13.18)**, p. 756: `pₙ = ∑ₖ L_{n,k} yₖ` passes through the `n + 1` points `(xᵢ, yᵢ)` and
has degree at most `n`. -/
theorem eq_13_18 {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (y : Fin (n + 1) → ℝ) :
    (∀ i, (∑ k, C (y k) * Lagrange.basis univ x k).eval (x i) = y i) ∧
      (∑ k, C (y k) * Lagrange.basis univ x k).degree < (n + 1 : ℕ) := by
  have he : (∑ k, C (y k) * Lagrange.basis univ x k) = Lagrange.interpolate univ x y := by
    rw [Lagrange.interpolate_apply]
  rw [he]
  refine ⟨fun i => Lagrange.eval_interpolate_at_node y hx.injOn (mem_univ i), ?_⟩
  have := Lagrange.degree_interpolate_lt (s := univ) (r := y) hx.injOn
  simpa using this

/-- HM, p. 756: the monomial form (13.13) with coefficients (13.15) and the Lagrange form (13.18)
are the same polynomial. -/
theorem eq_13_18_eq_vandermonde {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (y : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1), C (Matrix.mulVec (Matrix.vandermonde x)⁻¹ y j) * X ^ (j : ℕ)) =
      ∑ k, C (y k) * Lagrange.basis univ x k := by
  rw [show (∑ k, C (y k) * Lagrange.basis univ x k) = Lagrange.interpolate univ x y by
    rw [Lagrange.interpolate_apply]]
  apply Lagrange.eq_interpolate_of_eval_eq _ hx.injOn
  · rw [Finset.card_univ, Fintype.card_fin]; exact degree_sum_fin_lt _
  · intro i _
    obtain ⟨c, ⟨hc1, hc2⟩, -⟩ := eq_13_15 hx y
    subst hc2
    exact eq_13_14_interpolates x _ y hc1 i

/-- The iterated derivatives of a polynomial function are those of the polynomial. -/
theorem lagrange_iteratedDeriv_eval (q : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x => q.eval x) = fun x => (derivative^[k] q).eval x := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun x => q.eval x) = fun x => q.derivative.eval x from
      funext fun x => q.deriv, ih, Function.iterate_succ_apply]

/-- Polynomial functions are smooth. -/
theorem lagrange_contDiff_eval (q : ℝ[X]) (k : ℕ) : ContDiff ℝ k (fun x => q.eval x) := by
  simpa using q.contDiff_aeval (𝕜 := ℝ) k

/-- The `(n + 1)`-th derivative of the node polynomial `∏ᵢ (X − xᵢ)` (`n + 1` factors) is the
constant `(n + 1)!`. -/
theorem lagrange_nodePoly_iterate {n : ℕ} (x : Fin (n + 1) → ℝ) :
    derivative^[n + 1] (∏ i, (X - C (x i))) = C ((n + 1)! : ℝ) := by
  set ω : ℝ[X] := ∏ i, (X - C (x i)) with hω
  have hm : ω.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))
  have hd : ω.natDegree = n + 1 := by
    rw [hω, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))]
    simp
  have hq : (derivative^[n + 1] ω).natDegree ≤ 0 := by
    have := natDegree_iterate_derivative ω (n + 1)
    omega
  rw [eq_C_of_natDegree_le_zero hq, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    ← hd, hm.coeff_natDegree, nsmul_eq_mul, mul_one]

/-- The generalised Rolle theorem: if `G` is `Cᵐ⁺¹` and vanishes at `m + 2` increasing points
`z₀ < ⋯ < z_{m+1}`, then `G⁽ᵐ⁺¹⁾` vanishes at some `ξ ∈ (z₀, z_{m+1})`. -/
theorem lagrange_rolle_iter : ∀ (m : ℕ) {G : ℝ → ℝ}, ContDiff ℝ (m + 1) G →
    ∀ z : Fin (m + 2) → ℝ, StrictMono z → (∀ i, G (z i) = 0) →
      ∃ ξ ∈ Set.Ioo (z 0) (z (Fin.last (m + 1))), iteratedDeriv (m + 1) G ξ = 0 := by
  intro m
  induction m with
  | zero =>
    intro G hG z hz hzero
    have hlt : z 0 < z (Fin.last 1) := hz (by decide)
    obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero hlt hG.continuous.continuousOn
      (by rw [hzero, hzero])
    exact ⟨c, hc, by rw [iteratedDeriv_one]; exact hd⟩
  | succ m ih =>
    intro G hG z hz hzero
    have hdiff : Differentiable ℝ G := hG.differentiable (by simp)
    have hG' : ContDiff ℝ (m + 1) (deriv G) := by
      have h2 : ContDiff ℝ ((m + 1 : ℕ) + 1) G := by exact_mod_cast hG
      exact_mod_cast (contDiff_succ_iff_deriv.mp h2).2.2
    have hroll : ∀ i : Fin (m + 2), ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv G c = 0 :=
      fun i => exists_deriv_eq_zero (hz Fin.castSucc_lt_succ) hdiff.continuous.continuousOn
        (by rw [hzero, hzero])
    choose w hw hw0 using hroll
    have hwmono : StrictMono w := by
      refine Fin.strictMono_iff_lt_succ.mpr (fun i => ?_)
      have h1 := (hw i.castSucc).2
      have h2 := (hw i.succ).1
      rw [Fin.succ_castSucc] at h1
      exact h1.trans h2
    obtain ⟨ξ, hξ, hξ0⟩ := ih hG' w hwmono hw0
    refine ⟨ξ, ⟨?_, ?_⟩, ?_⟩
    · have := (hw 0).1
      simp only [Fin.castSucc_zero] at this
      exact this.trans hξ.1
    · have := (hw (Fin.last (m + 1))).2
      simp only [Fin.succ_last] at this
      exact hξ.2.trans this
    · rw [iteratedDeriv_succ']; exact hξ0

/-- **HM, p. 756**, the interpolation error. Let `f` be `n + 1` times continuously differentiable,
`a < b`, `x₀, …, xₙ ∈ [a, b]` distinct, and `p` a polynomial of degree `≤ n` with `p(xᵢ) = f(xᵢ)`.
Then for every `x ∈ [a, b]` there is `ξ ∈ (a, b)` with
`f(x) − p(x) = f⁽ⁿ⁺¹⁾(ξ)/(n + 1)! · ∏ᵢ (x − xᵢ)`. -/
theorem lagrange_error {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) {a b : ℝ} (hab : a < b)
    {x : Fin (n + 1) → ℝ} (hx : Function.Injective x) (hxab : ∀ i, x i ∈ Set.Icc a b)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (hpi : ∀ i, p.eval (x i) = f (x i)) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Ioo a b, f t - p.eval t = iteratedDeriv (n + 1) f ξ / (n + 1)! * ∏ i, (t - x i) := by
  set ω : ℝ[X] := ∏ i, (X - C (x i)) with hω
  have hωe : ∀ s, ω.eval s = ∏ i, (s - x i) := fun s => by simp [hω, eval_prod]
  by_cases htn : ∃ i, t = x i
  · obtain ⟨i, rfl⟩ := htn
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hpi, sub_self, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
  push Not at htn
  have hω0 : ω.eval t ≠ 0 := by
    rw [hωe]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (htn i))
  set c := (f t - p.eval t) / ω.eval t with hc
  set G : ℝ → ℝ := fun s => (f s - p.eval s) - c * ω.eval s with hG
  set S : Finset ℝ := insert t (univ.image x) with hS
  have hcard : S.card = n + 2 := by
    rw [hS, card_insert_of_notMem, card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
    simp only [mem_image, mem_univ, true_and, not_exists]
    exact fun i h => htn i h.symm
  set z := S.orderEmbOfFin hcard with hz
  have hzS : ∀ i, z i ∈ S := fun i => S.orderEmbOfFin_mem hcard i
  have hSab : ∀ s ∈ S, s ∈ Set.Icc a b := by
    intro s hs
    rw [hS, mem_insert, mem_image] at hs
    rcases hs with rfl | ⟨i, -, rfl⟩
    · exact ht
    · exact hxab i
  have hzero : ∀ i, G (z i) = 0 := by
    intro i
    have := hzS i
    rw [hS, mem_insert, mem_image] at this
    rcases this with h | ⟨j, -, h⟩
    · rw [hG]; simp only; rw [h, hc]; field_simp; ring
    · rw [hG]; simp only
      rw [← h, hpi, hωe, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)]
      ring
  have hGc : ContDiff ℝ (n + 1) G :=
    (hf.sub (lagrange_contDiff_eval p (n + 1))).sub
      (contDiff_const.mul (lagrange_contDiff_eval ω (n + 1)))
  obtain ⟨ξ, hξ, hξ0⟩ := lagrange_rolle_iter n hGc z z.strictMono hzero
  refine ⟨ξ, ⟨lt_of_le_of_lt (hSab _ (hzS 0)).1 hξ.1,
    lt_of_lt_of_le hξ.2 (hSab _ (hzS _)).2⟩, ?_⟩
  have hfA : ContDiffAt ℝ (n + 1 : ℕ) f ξ := by exact_mod_cast hf.contDiffAt
  have hpA : ContDiffAt ℝ (n + 1 : ℕ) (fun s => p.eval s) ξ :=
    (lagrange_contDiff_eval p (n + 1)).contDiffAt
  have hωA : ContDiffAt ℝ (n + 1 : ℕ) (fun s => c * ω.eval s) ξ :=
    (contDiff_const.mul (lagrange_contDiff_eval ω (n + 1))).contDiffAt
  have hdG : iteratedDeriv (n + 1) G ξ =
      iteratedDeriv (n + 1) f ξ - c * (n + 1)! := by
    rw [hG, iteratedDeriv_fun_sub (hfA.sub hpA) hωA, iteratedDeriv_fun_sub hfA hpA,
      iteratedDeriv_const_mul_field, lagrange_iteratedDeriv_eval, lagrange_iteratedDeriv_eval,
      iterate_derivative_eq_zero (by omega), hω, lagrange_nodePoly_iterate]
    simp
  rw [hdG] at hξ0
  have hcv : c = iteratedDeriv (n + 1) f ξ / (n + 1)! := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [← hcv, ← hωe, hc]
  field_simp

/-- HM, p. 756 (Runge's phenomenon): interpolation at equally spaced nodes need not converge;
some continuous `f` on `[−1, 1]` is not the uniform limit of its interpolants at the nodes
`xₖ = −1 + 2k/N`. -/
theorem lagrange_equispaced_not_convergent :
    ∃ f : C(Set.Icc (-1 : ℝ) 1, ℝ), ¬ Filter.Tendsto
      (fun n : ℕ => Miao.NumericalMethods.ni_uniformInterp (n + 1) f) Filter.atTop (nhds f) :=
  Miao.NumericalMethods.ni_uniform_interp_not_convergent

end HM.FunctionApproximation
