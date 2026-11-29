/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Function approximation by an exponential family (Algorithm 8.4.5)

Heer and Maußner (HM), §8.4.4, pp. 453–456. The wealth distribution is approximated by
`F(ε, a) = ρ₀ ∫_{−∞}^{a} exp(ρ₁x + ⋯ + ρₙxⁿ) dx` (8.45), and the coefficients are found from
the first `n` moments (8.46). The book computes the integrals by Gauss–Chebyshev quadrature
(p. 455), i.e. on finitely many nodes `x_k` with positive weights `w_k`; this is the setting
here: `p_θ(k) = w_k exp(Σᵢθᵢxₖ^{i+1})/Z(θ)`. Proved here:

* Gibbs' inequality and its equality case (`gibbs_le`, `gibbs_eq`);
* "for the exponential family, the first `n` moments capture the same information as the
  `n + 1` coefficients" (p. 454): two members with the same moments `Σp T` of the statistics are
  the same distribution (`expFamily_moments_inj`); with at least `n + 1` distinct nodes the
  distribution determines `θ` (`expFamily_coeff_inj`, a root count of a degree-`n` polynomial),
  and `ρ₀` is then fixed by the mass (8.46a); hence equal moments give equal coefficients
  (`moments_determine_coefficients`).
* the initialisation of p. 455, `ρ₁ = ρ₂ = 0`, `ρ₀ = 1/(a_max − a_min)`, does not fit (8.46a),
  whose integral runs from `−∞`: a nonzero constant is not integrable on `(−∞, a_max]`
  (`eq_8_46a_divergent`); it is the uniform density on `[a_min, a_max]`
  (`uniform_init_mass`).

The book makes no convergence claim for Algorithm 8.4.5; none is formalised.
-/

namespace HM.StationaryDistributions

open Finset Real Polynomial

variable {ι : Type*} [Fintype ι]

/-- Gibbs' inequality: for positive `p`, `q` with `Σp = Σq`,
`Σ pₖ log(qₖ/pₖ) ≤ 0`. -/
theorem gibbs_le {p q : ι → ℝ} (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k)
    (hs : ∑ k, p k = ∑ k, q k) : ∑ k, p k * Real.log (q k / p k) ≤ 0 := by
  have h : ∀ k, p k * Real.log (q k / p k) ≤ q k - p k := fun k => by
    have := Real.log_le_sub_one_of_pos (div_pos (hq k) (hp k))
    have e : p k * (q k / p k - 1) = q k - p k := by field_simp [(hp k).ne']
    nlinarith [hp k]
  calc ∑ k, p k * Real.log (q k / p k) ≤ ∑ k, (q k - p k) := sum_le_sum fun k _ => h k
    _ = 0 := by rw [sum_sub_distrib, hs, sub_self]

/-- Equality in Gibbs' inequality forces `p = q`. -/
theorem gibbs_eq {p q : ι → ℝ} (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k)
    (hs : ∑ k, p k = ∑ k, q k) (h0 : ∑ k, p k * Real.log (q k / p k) = 0) : p = q := by
  have hterm : ∀ k, 0 ≤ (q k - p k) - p k * Real.log (q k / p k) := fun k => by
    have := Real.log_le_sub_one_of_pos (div_pos (hq k) (hp k))
    have e : p k * (q k / p k - 1) = q k - p k := by field_simp [(hp k).ne']
    nlinarith [hp k]
  have hsum : ∑ k, ((q k - p k) - p k * Real.log (q k / p k)) = 0 := by
    rw [sum_sub_distrib, sum_sub_distrib, hs, h0]; ring
  funext k
  have hk := (sum_eq_zero_iff_of_nonneg fun k _ => hterm k).1 hsum k (mem_univ k)
  by_contra hne
  have hne' : q k / p k ≠ 1 := fun h => hne ((div_eq_one_iff_eq (hp k).ne').1 h).symm
  have := Real.log_lt_sub_one_of_pos (div_pos (hq k) (hp k)) hne'
  have e : p k * (q k / p k - 1) = q k - p k := by field_simp [(hp k).ne']
  nlinarith [hp k]

/-- HM, (8.45), p. 453, on quadrature nodes: the exponential-family weights
`p_θ(k) = w_k exp(Σᵢ θᵢ Tₖᵢ)/Z(θ)` with statistics `Tₖᵢ` (moments: `Tₖᵢ = xₖ^{i+1}`). -/
noncomputable def expFamily {n : ℕ} (w : ι → ℝ) (T : ι → Fin n → ℝ) (θ : Fin n → ℝ) (k : ι) :
    ℝ :=
  w k * Real.exp (∑ i, θ i * T k i) / ∑ j, w j * Real.exp (∑ i, θ i * T j i)

theorem expFamily_pos [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    (T : ι → Fin n → ℝ) (θ : Fin n → ℝ) (k : ι) : 0 < expFamily w T θ k := by
  have hZ : 0 < ∑ j, w j * Real.exp (∑ i, θ i * T j i) :=
    sum_pos (fun j _ => mul_pos (hw j) (Real.exp_pos _)) univ_nonempty
  exact div_pos (mul_pos (hw k) (Real.exp_pos _)) hZ

theorem expFamily_sum [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    (T : ι → Fin n → ℝ) (θ : Fin n → ℝ) : ∑ k, expFamily w T θ k = 1 := by
  have hZ : 0 < ∑ j, w j * Real.exp (∑ i, θ i * T j i) :=
    sum_pos (fun j _ => mul_pos (hw j) (Real.exp_pos _)) univ_nonempty
  simp only [expFamily, ← sum_div]
  exact div_self hZ.ne'

/-- The log-likelihood ratio of two members is affine in the statistics:
`log(p_{θ'}(k)/p_θ(k)) = Σᵢ(θ'ᵢ − θᵢ)Tₖᵢ + log Z(θ) − log Z(θ')`. -/
theorem expFamily_log_ratio [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    (T : ι → Fin n → ℝ) (θ θ' : Fin n → ℝ) (k : ι) :
    Real.log (expFamily w T θ' k / expFamily w T θ k) =
      ∑ i, (θ' i - θ i) * T k i + (Real.log (∑ j, w j * Real.exp (∑ i, θ i * T j i)) -
        Real.log (∑ j, w j * Real.exp (∑ i, θ' i * T j i))) := by
  have hZ : ∀ θ : Fin n → ℝ, 0 < ∑ j, w j * Real.exp (∑ i, θ i * T j i) := fun θ =>
    sum_pos (fun j _ => mul_pos (hw j) (Real.exp_pos _)) univ_nonempty
  have hwk := hw k
  rw [expFamily, expFamily, Real.log_div (by have := hZ θ'; positivity)
    (by have := hZ θ; positivity), Real.log_div (by positivity) (hZ θ').ne',
    Real.log_div (by positivity) (hZ θ).ne', Real.log_mul hwk.ne' (Real.exp_pos _).ne',
    Real.log_mul hwk.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  simp only [sub_mul, sum_sub_distrib]
  ring

/-- HM, p. 454: **for the exponential family, the moments determine the distribution**: if
`p_θ` and `p_{θ'}` have the same expectations of every statistic `Tᵢ`, they are equal. -/
theorem expFamily_moments_inj [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    (T : ι → Fin n → ℝ) {θ θ' : Fin n → ℝ}
    (hm : ∀ i, ∑ k, expFamily w T θ k * T k i = ∑ k, expFamily w T θ' k * T k i) :
    expFamily w T θ = expFamily w T θ' := by
  set p := expFamily w T θ with hpdef
  set q := expFamily w T θ' with hqdef
  have hp := expFamily_pos hw T θ
  have hq := expFamily_pos hw T θ'
  have hs : ∑ k, p k = ∑ k, q k := by rw [expFamily_sum hw, expFamily_sum hw]
  set c := Real.log (∑ j, w j * Real.exp (∑ i, θ i * T j i)) -
    Real.log (∑ j, w j * Real.exp (∑ i, θ' i * T j i))
  have hl : ∀ k, Real.log (q k / p k) = ∑ i, (θ' i - θ i) * T k i + c := fun k =>
    expFamily_log_ratio hw T θ θ' k
  have hl' : ∀ k, Real.log (p k / q k) = -(∑ i, (θ' i - θ i) * T k i + c) := fun k => by
    rw [← hl k, ← Real.log_inv, inv_div]
  have hlin : ∑ k, p k * (∑ i, (θ' i - θ i) * T k i) =
      ∑ k, q k * (∑ i, (θ' i - θ i) * T k i) := by
    simp only [mul_sum]
    rw [sum_comm, sum_comm (f := fun k i => q k * ((θ' i - θ i) * T k i))]
    refine sum_congr rfl fun i _ => ?_
    have := hm i
    calc ∑ k, p k * ((θ' i - θ i) * T k i) = (θ' i - θ i) * ∑ k, p k * T k i := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ = (θ' i - θ i) * ∑ k, q k * T k i := by rw [this]
      _ = ∑ k, q k * ((θ' i - θ i) * T k i) := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  have h1 := gibbs_le hp hq hs
  have h2 := gibbs_le hq hp hs.symm
  have hsum : ∑ k, p k * Real.log (q k / p k) + ∑ k, q k * Real.log (p k / q k) = 0 := by
    simp only [hl, hl', mul_add, mul_neg, sum_add_distrib, sum_neg_distrib, ← sum_mul, hs]
    rw [hlin]; ring
  exact gibbs_eq hp hq hs (by linarith)

/-- HM, p. 454: with at least `n + 1` distinct nodes and moment statistics `Tₖᵢ = xₖ^{i+1}`,
the distribution determines the coefficients `θ = (ρ₁, …, ρₙ)`. -/
theorem expFamily_coeff_inj [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k) {x : ι → ℝ}
    (hx : Function.Injective x) (hN : n < Fintype.card ι) {θ θ' : Fin n → ℝ}
    (h : expFamily w (fun k i => x k ^ ((i : ℕ) + 1)) θ =
      expFamily w (fun k i => x k ^ ((i : ℕ) + 1)) θ') : θ = θ' := by
  set T : ι → Fin n → ℝ := fun k i => x k ^ ((i : ℕ) + 1) with hT
  set c := Real.log (∑ j, w j * Real.exp (∑ i, θ i * T j i)) -
    Real.log (∑ j, w j * Real.exp (∑ i, θ' i * T j i))
  have hroot : ∀ k, ∑ i, (θ' i - θ i) * T k i + c = 0 := fun k => by
    rw [← expFamily_log_ratio hw T θ θ' k, h, div_self (expFamily_pos hw T θ' k).ne',
      Real.log_one]
  set P : ℝ[X] := ∑ i : Fin n, C (θ' i - θ i) * X ^ ((i : ℕ) + 1) + C c with hP
  have hdeg : P.natDegree ≤ n := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hP0 : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx (fun k => ?_) (by omega)
    rw [← hroot k, hP, eval_add, eval_finsetSum, eval_C]
    simp only [eval_mul, eval_C, eval_pow, eval_X, hT]
  funext j
  have hc := congrArg (fun Q : ℝ[X] => Q.coeff ((j : ℕ) + 1)) hP0
  simp only [hP, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C, coeff_zero,
    Nat.succ_ne_zero, ↓reduceIte, add_zero] at hc
  rw [sum_eq_single j (fun i _ hij => by
    have : ((j : ℕ) + 1) ≠ (i : ℕ) + 1 := fun h => hij (Fin.ext (by omega))
    exact ite_eq_right_of_eq_false _ _ (eq_false this)) (by simp)] at hc
  simp only [↓reduceIte] at hc
  linarith

/-- HM, p. 454: **the first `n` moments determine the `n` exponents** (and `ρ₀` is then
fixed by the mass (8.46a)): on at least `n + 1` distinct nodes, equal moments
`Σₖ p(k)xₖ^{i+1}`, `i < n`, give equal coefficients. -/
theorem moments_determine_coefficients [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    {x : ι → ℝ} (hx : Function.Injective x) (hN : n < Fintype.card ι) {θ θ' : Fin n → ℝ}
    (hm : ∀ i : Fin n,
      ∑ k, expFamily w (fun k i => x k ^ ((i : ℕ) + 1)) θ k * x k ^ ((i : ℕ) + 1) =
        ∑ k, expFamily w (fun k i => x k ^ ((i : ℕ) + 1)) θ' k * x k ^ ((i : ℕ) + 1)) :
    θ = θ' :=
  expFamily_coeff_inj hw hx hN (expFamily_moments_inj hw _ hm)

/-- HM, (8.46a), p. 454 and p. 455: with `ρ₁ = ρ₂ = 0` and `ρ₀ ≠ 0` the integrand of (8.46a)
is the constant `ρ₀`, which is not integrable on `(−∞, a_max]`: the initialisation
`ρ₀ = 1/(a_max − a_min)` is inconsistent with integrals from `−∞`. -/
theorem eq_8_46a_divergent {ρ₀ amax : ℝ} (h : ρ₀ ≠ 0) :
    ¬ MeasureTheory.IntegrableOn (fun _ : ℝ => ρ₀) (Set.Iic amax) := by
  rw [MeasureTheory.integrableOn_const_iff]
  simp [h, Real.volume_Iic]

/-- HM, p. 455: the initialisation `ρ₀ = 1/(a_max − a_min)` is the uniform density on
`[a_min, a_max]`, whose mass is one. -/
theorem uniform_init_mass {amin amax : ℝ} (h : amin < amax) :
    (amax - amin) * (1 / (amax - amin)) = 1 := by
  have : amax - amin ≠ 0 := by linarith
  field_simp

end HM.StationaryDistributions
