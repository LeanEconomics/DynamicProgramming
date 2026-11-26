/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Function.L1Space.Integrable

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
