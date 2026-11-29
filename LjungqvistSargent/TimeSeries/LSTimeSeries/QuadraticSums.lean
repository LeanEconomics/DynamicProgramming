/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.LinearStateSpace

/-!
# Geometric sums of quadratic forms, asset pricing and policy evaluation

Ljungqvist and Sargent (LS), §2.4.5, pp. 50–53.

The shock `w` is a square-integrable random vector with `Ew = 0` and `Eww' = I` (Assumption A3
at one date).

* The expectation of a quadratic form in `a + Cw` (`qs_mom_affine`, `qs_quad_expect`):
  `E(a + Cw)'ν(a + Cw) = a'νa + tr(νCC')`, the computation of footnote 8 (`qs_fn8`).
* The guess-and-verify step (2.4.19)–(2.4.20) (`eq_2_4_19_20`): if `ν = Y + βA'νA` and
  `σ = βσ + β tr(νCC')`, then `α(x) = x'νx + σ` satisfies `α(x) = x'Yx + βEα(Ax + Cw)`;
  `σ = β(1 − β)⁻¹ tr(νCC')` (`qs_sigma`), and the Lyapunov equation for `ν` has a unique solution
  when `√β A'` is stable (`qs_nu_unique`).
* Asset pricing (2.4.21) (`qs_asset_pricing`): `z_ty_t = x_t'(H'G)x_t`, and the risk premium `σ`
  vanishes when `C = 0` (`qs_risk_premium_zero`).
* Evaluation of a fixed rule (2.4.22)–(2.4.26) (`eq_2_4_23`, `eq_2_4_25`).
* The one-period deviation (2.4.27)–(2.4.29): completing the square (`qs_complete_square`),
  `u₀ = −F₁x₀` maximises (2.4.27) when `Q + βB'P₀B` is positive definite (`eq_2_4_28`).
* Howard's iteration (2.4.30) and the Riccati iteration (2.4.31) (`qs_howard_step`,
  `qs_riccati_step`): at a fixed point of (2.4.30) the rule is not improved by a one-period
  deviation (`qs_howard_no_deviation`) and `P` solves the algebraic Riccati equation
  (`qs_howard_fixed_riccati`), which is also the fixed-point equation of (2.4.31)
  (`qs_riccati_fixed`).

**Departures.** The book's `ν` solves the Lyapunov equation `ν = Y + βA'νA` "by one of several
algorithms"; existence and uniqueness are proved here when `√βA'` is stable. The claim of
footnote 10 that a rule with no profitable one-period deviation is optimal is Chapter 4's policy
improvement theorem and is not proved here.
-/

namespace LS.TimeSeries

open Matrix MeasureTheory
open Miao.PartialInformation

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-! ### The expectation of a quadratic form -/

omit [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] in
/-- `u'(M'v) = (Mu)'v`. -/
theorem qs_dot_transpose {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) (u : q → ℝ)
    (v : p → ℝ) : u ⬝ᵥ (Mᵀ *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq n] in
omit [Fintype n] in
/-- The second moments of `a + Cw` for a white-noise vector `w` (`Ew = 0`, `Eww' = I`):
`E(a + Cw)(a + Cw)' = aa' + CC'`. -/
theorem qs_mom_affine [IsProbabilityMeasure μ] {w : Ω → k → ℝ} (hw : kf_L2 μ w)
    (hmean : kf_mean μ w = 0) (hvar : var_mom μ w w = 1) (a : n → ℝ) (C : Matrix n k ℝ) :
    var_mom μ (fun ω => a + C *ᵥ w ω) (fun ω => a + C *ᵥ w ω) = vecMulVec a a + C * Cᵀ := by
  have ha : kf_L2 μ (fun _ : Ω => a) := kf_L2_const a
  have hCw : kf_L2 μ (kf_app C w) := kf_L2_app hw C
  have e : (fun ω => a + C *ᵥ w ω) = (fun _ : Ω => a) + kf_app C w := rfl
  have hwa : var_mom μ (fun _ : Ω => a) w = 0 := by
    rw [kf_mom_const_left, hmean]
    ext i j; simp
  have haa : var_mom μ (fun _ : Ω => a) (fun _ => a) = vecMulVec a a := by
    rw [kf_mom_const_left, kf_mean_const]
    ext i j; simp [vecMulVec]
  rw [e, kf_mom_add_left ha hCw (kf_L2_add ha hCw), kf_mom_add_right ha hCw ha,
    kf_mom_add_right ha hCw hCw, kf_mom_app_left hw ha C, kf_mom_app_left hw hCw C,
    kf_mom_app_right hw hw C, kf_mom_app_right hw ha C, hvar, hwa,
    kf_mom_transpose (fun _ : Ω => a) w, hwa, haa]
  simp

omit [DecidableEq n] in
/-- LS, (2.4.19)–(2.4.20) and footnote 8, p. 50: `E(a + Cw)'ν(a + Cw) = a'νa + tr(νCC')` for a
white-noise vector `w`. -/
theorem qs_quad_expect [IsProbabilityMeasure μ] {w : Ω → k → ℝ} (hw : kf_L2 μ w)
    (hmean : kf_mean μ w = 0) (hvar : var_mom μ w w = 1) (a : n → ℝ) (C : Matrix n k ℝ)
    (ν : Matrix n n ℝ) :
    ∫ ω, (a + C *ᵥ w ω) ⬝ᵥ (ν *ᵥ (a + C *ᵥ w ω)) ∂μ = a ⬝ᵥ (ν *ᵥ a) + trace (ν * (C * Cᵀ)) := by
  have hz : kf_L2 μ (fun ω => a + C *ᵥ w ω) := kf_L2_add (kf_L2_const a) (kf_L2_app hw C)
  have hij : ∀ i j, Integrable (fun ω => (a + C *ᵥ w ω) i * (a + C *ᵥ w ω) j) μ :=
    fun i j => (hz i).integrable_mul (hz j)
  have hM := qs_mom_affine hw hmean hvar a C
  have hexp : (fun ω => (a + C *ᵥ w ω) ⬝ᵥ (ν *ᵥ (a + C *ᵥ w ω))) =
      fun ω => ∑ i, ∑ j, ν i j * ((a + C *ᵥ w ω) i * (a + C *ᵥ w ω) j) := by
    funext ω
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ i, ∫ ω, ∑ j, ν i j * ((a + C *ᵥ w ω) i * (a + C *ᵥ w ω) j) ∂μ =
      ∑ j, ν i j * (vecMulVec a a + C * Cᵀ) i j := by
    intro i
    rw [integral_finsetSum _ fun j _ => (hij i j).const_mul (ν i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← hM]
    rfl
  rw [hexp, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hij i j).const_mul (ν i j)]
  simp only [hi]
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, trace, diag, mul_apply,
    vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum, transpose_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq n] [DecidableEq k] in
/-- LS, footnote 8, p. 50: the quadratic form is a trace, `x'νx = tr(νxx')`; with `x = Cw` and
`trace AB = trace BA`, `E(w'C'νCw) = tr(νC(Eww')C')`. -/
theorem qs_fn8 (ν : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (ν *ᵥ x) = trace (ν * vecMulVec x x) := by
  simp only [trace, diag, mul_apply, dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### (2.4.19)–(2.4.20) -/

omit [DecidableEq n] in
/-- LS, (2.4.19)–(2.4.20), p. 50 (guess and verify): if `ν = Y + βA'νA` and
`σ = βσ + β tr(νCC')`, then `α(x) = x'νx + σ` satisfies `α(x) = x'Yx + βEα(Ax + Cw)`, the
recursion that defines `α_t = E_t Σⱼ βʲx'_{t+j}Yx_{t+j}`. -/
theorem eq_2_4_19_20 [IsProbabilityMeasure μ] {w : Ω → k → ℝ} (hw : kf_L2 μ w)
    (hmean : kf_mean μ w = 0) (hvar : var_mom μ w w = 1) {A Y ν : Matrix n n ℝ}
    {C : Matrix n k ℝ} {β σ : ℝ} (hν : ν = Y + β • (Aᵀ * ν * A))
    (hσ : σ = β * σ + β * trace (ν * (C * Cᵀ))) (x : n → ℝ) :
    x ⬝ᵥ (ν *ᵥ x) + σ = x ⬝ᵥ (Y *ᵥ x) +
      β * ∫ ω, ((A *ᵥ x + C *ᵥ w ω) ⬝ᵥ (ν *ᵥ (A *ᵥ x + C *ᵥ w ω)) + σ) ∂μ := by
  have hz : kf_L2 μ (fun ω => A *ᵥ x + C *ᵥ w ω) := kf_L2_add (kf_L2_const _) (kf_L2_app hw C)
  have hint : Integrable (fun ω => (A *ᵥ x + C *ᵥ w ω) ⬝ᵥ (ν *ᵥ (A *ᵥ x + C *ᵥ w ω))) μ := by
    have : (fun ω => (A *ᵥ x + C *ᵥ w ω) ⬝ᵥ (ν *ᵥ (A *ᵥ x + C *ᵥ w ω))) =
        fun ω => ∑ i, ∑ j, ν i j * ((A *ᵥ x + C *ᵥ w ω) i * (A *ᵥ x + C *ᵥ w ω) j) := by
      funext ω
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hz i).integrable_mul (hz j)).const_mul _
  rw [integral_add hint (integrable_const σ), qs_quad_expect hw hmean hvar, integral_const]
  simp only [probReal_univ, one_smul]
  have hq : (A *ᵥ x) ⬝ᵥ (ν *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * ν * A) *ᵥ x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, qs_dot_transpose]
  conv_lhs => rw [hν, hσ]
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, hq, smul_eq_mul]
  ring

/-- LS, (2.4.20), p. 50: the second equation gives `σ = β(1 − β)⁻¹ tr(νCC')`. -/
theorem qs_sigma {β σ τ : ℝ} (hβ : β < 1) (hσ : σ = β * σ + β * τ) : σ = β / (1 - β) * τ := by
  have h1 : 1 - β ≠ 0 := by linarith
  field_simp
  linarith

omit [DecidableEq k] in
/-- LS, (2.4.20), p. 50: if `√β A'` is stable, the discrete Lyapunov equation `ν = Y + βA'νA`
has exactly one solution. -/
theorem qs_nu_unique {A Y : Matrix n n ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hA : lss_IsStable (Real.sqrt β • Aᵀ)) :
    ∃! ν : Matrix n n ℝ, ν = Y + β • (Aᵀ * ν * A) := by
  have key : ∀ ν : Matrix n n ℝ, var_lyapMap (Real.sqrt β • Aᵀ) Y ν = β • (Aᵀ * ν * A) + Y := by
    intro ν
    simp only [var_lyapMap, transpose_smul, transpose_transpose, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    rw [← sq, Real.sq_sqrt hβ]
  refine ⟨var_lyapSol (Real.sqrt β • Aᵀ) Y, ?_, fun ν hν => ?_⟩
  · change var_lyapSol _ Y = Y + β • (Aᵀ * var_lyapSol _ Y * A)
    have := lyap_fixed _ hA Y
    rw [key] at this
    rw [add_comm]; exact this.symm
  · exact lyap_unique _ hA Y ν (by rw [key, add_comm]; exact hν.symm)

/-! ### Asset pricing (§2.4.5.1) -/

omit [Fintype n] [DecidableEq n] in
/-- LS, (2.4.21), p. 51: with payout `y_t = Gx_t` and discount factor `z_t = Hx_t`,
`z_ty_t = x_t'(H'G)x_t`, so the price is (2.4.19) with `Y = H'G`. -/
theorem qs_asset_pricing [Fintype n] (h g x : n → ℝ) :
    (h ⬝ᵥ x) * (g ⬝ᵥ x) = x ⬝ᵥ (vecMulVec h g *ᵥ x) := by
  simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype n] [DecidableEq n] [DecidableEq k] in
/-- LS, p. 51: the term `σ` (a risk premium) is zero when `C = 0`. -/
theorem qs_risk_premium_zero [Fintype n] {ν : Matrix n n ℝ} {β σ : ℝ} (hβ : β < 1)
    (hσ : σ = β * σ + β * trace (ν * ((0 : Matrix n k ℝ) * (0 : Matrix n k ℝ)ᵀ))) : σ = 0 := by
  simp only [Matrix.zero_mul, trace_zero, mul_zero, add_zero] at hσ
  have : (1 - β) * σ = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (by linarith)

/-! ### Evaluation of a decision rule (§2.4.5.2) -/

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
/-- LS, (2.4.22)–(2.4.23), p. 51: under `u_t = −F₀x_t`, `x_{t+1} = A°x_t + Cw_{t+1}` with
`A° = A − BF₀`, and the period payoff is `x'(R + F₀'QF₀)x`. -/
theorem eq_2_4_23 (A : Matrix n n ℝ) (B : Matrix n m ℝ) (F0 : Matrix m n ℝ) (R : Matrix n n ℝ)
    (Q : Matrix m m ℝ) (x : n → ℝ) :
    A *ᵥ x + B *ᵥ (-(F0 *ᵥ x)) = (A - B * F0) *ᵥ x ∧
      x ⬝ᵥ (R *ᵥ x) + (-(F0 *ᵥ x)) ⬝ᵥ (Q *ᵥ (-(F0 *ᵥ x))) =
        x ⬝ᵥ ((R + F0ᵀ * Q * F0) *ᵥ x) := by
  constructor
  · rw [mulVec_neg, sub_mulVec, ← mulVec_mulVec]; abel
  · rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, add_mulVec, dotProduct_add,
      ← mulVec_mulVec, ← mulVec_mulVec, qs_dot_transpose]

omit [DecidableEq n] [DecidableEq m] in
/-- LS, (2.4.24)–(2.4.26), p. 52: if `P₀ = R + F₀'QF₀ + β(A − BF₀)'P₀(A − BF₀)` (2.4.25) and
`σ = βσ + β tr(P₀CC')`, then `v(x) = −x'P₀x − σ` satisfies
`v(x) = −(x'Rx + u'Qu) + βEv(Ax + Bu + Cw)` with `u = −F₀x`: `v` is the value of following
`u_t = −F₀x_t` forever. -/
theorem eq_2_4_25 [IsProbabilityMeasure μ] {w : Ω → k → ℝ} (hw : kf_L2 μ w)
    (hmean : kf_mean μ w = 0) (hvar : var_mom μ w w = 1) {A R P0 : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix m m ℝ} {F0 : Matrix m n ℝ} {C : Matrix n k ℝ} {β σ : ℝ}
    (hP : P0 = R + F0ᵀ * Q * F0 + β • ((A - B * F0)ᵀ * P0 * (A - B * F0)))
    (hσ : σ = β * σ + β * trace (P0 * (C * Cᵀ))) (x : n → ℝ) :
    -(x ⬝ᵥ (P0 *ᵥ x)) - σ =
      -(x ⬝ᵥ (R *ᵥ x) + (-(F0 *ᵥ x)) ⬝ᵥ (Q *ᵥ (-(F0 *ᵥ x)))) + β * ∫ ω,
        (-((A *ᵥ x + B *ᵥ (-(F0 *ᵥ x)) + C *ᵥ w ω) ⬝ᵥ
          (P0 *ᵥ (A *ᵥ x + B *ᵥ (-(F0 *ᵥ x)) + C *ᵥ w ω))) - σ) ∂μ := by
  have h := eq_2_4_19_20 hw hmean hvar (A := A - B * F0) (Y := R + F0ᵀ * Q * F0) (ν := P0)
    (C := C) (β := β) (σ := σ) hP hσ x
  obtain ⟨h1, h2⟩ := eq_2_4_23 A B F0 R Q x
  rw [h1, h2]
  have hint : Integrable (fun ω => ((A - B * F0) *ᵥ x + C *ᵥ w ω) ⬝ᵥ
      (P0 *ᵥ ((A - B * F0) *ᵥ x + C *ᵥ w ω)) + σ) μ := by
    by_contra hni
    rw [integral_undef hni, mul_zero, add_zero] at h
    have hz : kf_L2 μ (fun ω => (A - B * F0) *ᵥ x + C *ᵥ w ω) :=
      kf_L2_add (kf_L2_const _) (kf_L2_app hw C)
    apply hni
    have : (fun ω => ((A - B * F0) *ᵥ x + C *ᵥ w ω) ⬝ᵥ
        (P0 *ᵥ ((A - B * F0) *ᵥ x + C *ᵥ w ω)) + σ) =
        fun ω => (∑ i, ∑ j, P0 i j * (((A - B * F0) *ᵥ x + C *ᵥ w ω) i *
          ((A - B * F0) *ᵥ x + C *ᵥ w ω) j)) + σ := by
      funext ω
      simp only [dotProduct, mulVec, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hz i).integrable_mul (hz j)).const_mul _).add (integrable_const σ)
  have hneg : (fun ω => -(((A - B * F0) *ᵥ x + C *ᵥ w ω) ⬝ᵥ
      (P0 *ᵥ ((A - B * F0) *ᵥ x + C *ᵥ w ω))) - σ) =
      fun ω => -((((A - B * F0) *ᵥ x + C *ᵥ w ω) ⬝ᵥ
        (P0 *ᵥ ((A - B * F0) *ᵥ x + C *ᵥ w ω))) + σ) := by
    funext ω; ring
  rw [hneg, integral_neg]
  linarith

/-! ### The one-period deviation (2.4.27)–(2.4.29) -/

omit [DecidableEq m] in
/-- Completing the square: for symmetric invertible `M`, `f(u) = u'Mu + 2u'b` satisfies
`f(u) − f(−M⁻¹b) = (u + M⁻¹b)'M(u + M⁻¹b)`. -/
theorem qs_complete_square [DecidableEq m] {M : Matrix m m ℝ} (hMs : Mᵀ = M)
    (hM : IsUnit M.det) (b u : m → ℝ) :
    u ⬝ᵥ (M *ᵥ u) + 2 * (u ⬝ᵥ b) -
        ((-(M⁻¹ *ᵥ b)) ⬝ᵥ (M *ᵥ (-(M⁻¹ *ᵥ b))) + 2 * ((-(M⁻¹ *ᵥ b)) ⬝ᵥ b)) =
      (u + M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (u + M⁻¹ *ᵥ b)) := by
  have hMs' : M *ᵥ (M⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, one_mulVec]
  have hsym : ∀ v z : m → ℝ, v ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ (M *ᵥ v) := by
    intro v z
    rw [dotProduct_mulVec, ← mulVec_transpose, hMs, dotProduct_comm]
  set s := M⁻¹ *ᵥ b
  have e1 : u ⬝ᵥ (M *ᵥ s) = u ⬝ᵥ b := by rw [hMs']
  have e2 : s ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ b := by rw [← hsym, e1]
  have e3 : s ⬝ᵥ (M *ᵥ s) = s ⬝ᵥ b := by rw [hMs']
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, e1, e2, e3, mulVec_neg,
    dotProduct_neg, neg_dotProduct, neg_neg, neg_dotProduct, hMs', dotProduct_comm s b]
  ring

omit [DecidableEq n] in
/-- LS, (2.4.27)–(2.4.29), p. 52: if `P₀` and `Q` are symmetric and `M = Q + βB'P₀B` is positive
definite, then `u₀ = −F₁x₀` with `F₁ = β(Q + βB'P₀B)⁻¹B'P₀A` minimises
`u'Qu + β(Ax₀ + Bu)'P₀(Ax₀ + Bu)`, i.e. maximises the criterion (2.4.27), whose remaining terms
`x₀'Rx₀ + β tr(P₀CC') + βσ` do not depend on `u`. -/
theorem eq_2_4_28 {A P0 : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ} {β : ℝ}
    (hP0 : P0ᵀ = P0) (hQ : Qᵀ = Q) (hM : (Q + β • (Bᵀ * P0 * B)).PosDef)
    (x0 : n → ℝ) (v : m → ℝ) :
    let F1 := β • ((Q + β • (Bᵀ * P0 * B))⁻¹ * Bᵀ * P0 * A)
    (-(F1 *ᵥ x0)) ⬝ᵥ (Q *ᵥ (-(F1 *ᵥ x0))) +
        β * ((A *ᵥ x0 + B *ᵥ (-(F1 *ᵥ x0))) ⬝ᵥ (P0 *ᵥ (A *ᵥ x0 + B *ᵥ (-(F1 *ᵥ x0))))) ≤
      v ⬝ᵥ (Q *ᵥ v) + β * ((A *ᵥ x0 + B *ᵥ v) ⬝ᵥ (P0 *ᵥ (A *ᵥ x0 + B *ᵥ v))) := by
  intro F1
  set M := Q + β • (Bᵀ * P0 * B) with hMdef
  set b := β • (Bᵀ *ᵥ (P0 *ᵥ (A *ᵥ x0))) with hb
  have hMs : Mᵀ = M := by
    simp only [hMdef, transpose_add, transpose_smul, transpose_mul, transpose_transpose, hQ,
      hP0, Matrix.mul_assoc]
  have hdet : IsUnit M.det := hM.isUnit.map Matrix.detMonoidHom
  have hF1 : F1 *ᵥ x0 = M⁻¹ *ᵥ b := by
    simp only [F1, hb, hMdef, smul_mulVec, mulVec_smul, ← mulVec_mulVec]
  -- the objective as `f(u) + const`
  have hobj : ∀ u : m → ℝ, u ⬝ᵥ (Q *ᵥ u) + β * ((A *ᵥ x0 + B *ᵥ u) ⬝ᵥ
      (P0 *ᵥ (A *ᵥ x0 + B *ᵥ u))) = u ⬝ᵥ (M *ᵥ u) + 2 * (u ⬝ᵥ b) +
        β * ((A *ᵥ x0) ⬝ᵥ (P0 *ᵥ (A *ᵥ x0))) := by
    intro u
    have hs : (A *ᵥ x0) ⬝ᵥ (P0 *ᵥ (B *ᵥ u)) = (B *ᵥ u) ⬝ᵥ (P0 *ᵥ (A *ᵥ x0)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hP0, dotProduct_comm]
    have hBu : (B *ᵥ u) ⬝ᵥ (P0 *ᵥ (B *ᵥ u)) = u ⬝ᵥ ((Bᵀ * P0 * B) *ᵥ u) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, qs_dot_transpose]
    have hBu2 : (B *ᵥ u) ⬝ᵥ (P0 *ᵥ (A *ᵥ x0)) = u ⬝ᵥ (Bᵀ *ᵥ (P0 *ᵥ (A *ᵥ x0))) := by
      rw [qs_dot_transpose]
    simp only [hMdef, hb, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, mulVec_add,
      add_dotProduct, hs, hBu, hBu2, smul_eq_mul]
    ring
  rw [hobj, hobj, hF1]
  have hsq := qs_complete_square hMs hdet b v
  have hpos : 0 ≤ (v + M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (v + M⁻¹ *ᵥ b)) :=
    hM.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-! ### Howard's iteration (2.4.30) and the Riccati iteration (2.4.31) -/

/-- One step of Howard's iteration (2.4.30) (LS, p. 52): the new rule
`F' = β(Q + βB'PB)⁻¹B'PA`. -/
noncomputable def qs_howard_step (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ)
    (β : ℝ) (P : Matrix n n ℝ) : Matrix m n ℝ :=
  β • ((Q + β • (Bᵀ * P * B))⁻¹ * Bᵀ * P * A)

/-- The Riccati iteration (2.4.31) (LS, p. 53): `P_{j+1} = R + F_j'QF_j +
β(A − BF_j)'P_j(A − BF_j)` with `F_j = β(Q + βB'P_jB)⁻¹B'P_jA`. -/
noncomputable def qs_riccati_step (A R : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ)
    (β : ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  R + (qs_howard_step A B Q β P)ᵀ * Q * qs_howard_step A B Q β P +
    β • ((A - B * qs_howard_step A B Q β P)ᵀ * P * (A - B * qs_howard_step A B Q β P))

omit [DecidableEq n] in
/-- LS, p. 53: at a fixed point of Howard's iteration (2.4.30), `F = β(Q + βB'PB)⁻¹B'PA`: there
is no value-increasing one-period deviation from `u_t = −Fx_t` (by (2.4.28), the best
one-period deviation is `F₁ = F`). -/
theorem qs_howard_no_deviation {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ}
    {β : ℝ} {P : Matrix n n ℝ} {F : Matrix m n ℝ} (hF : F = qs_howard_step A B Q β P) :
    β • ((Q + β • (Bᵀ * P * B))⁻¹ * Bᵀ * P * A) = F :=
  hF.symm

omit [DecidableEq n] in
omit [DecidableEq m] in
/-- LS, (2.4.30)–(2.4.31), p. 53: if `(Q + βB'PB)F = βB'PA`, then
`R + F'QF + β(A − BF)'P(A − BF) = R + βA'PA − βA'PBF`. -/
theorem qs_lyap_at_gain {A R P : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ}
    {β : ℝ} {F : Matrix m n ℝ} (hF : (Q + β • (Bᵀ * P * B)) * F = β • (Bᵀ * P * A)) :
    R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F)) =
      R + β • (Aᵀ * P * A) - β • (Aᵀ * P * B * F) := by
  have h2 : Fᵀ * ((Q + β • (Bᵀ * P * B)) * F) = Fᵀ * (β • (Bᵀ * P * A)) := by rw [hF]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul] at h2
  simp only [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, smul_sub,
    Matrix.mul_assoc] at h2 ⊢
  have e : Fᵀ * (Q * F) = β • (Fᵀ * (Bᵀ * (P * A))) - β • (Fᵀ * (Bᵀ * (P * (B * F)))) := by
    rw [← h2]; abel
  rw [e]
  abel

omit [DecidableEq n] in
/-- LS, p. 53: at a fixed point `(P, F)` of Howard's iteration (2.4.30), with `Q + βB'PB`
invertible, `P` solves the algebraic Riccati equation
`P = R + βA'PA − β²A'PB(Q + βB'PB)⁻¹B'PA`. -/
theorem qs_howard_fixed_riccati {A R P : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix m m ℝ}
    {β : ℝ} {F : Matrix m n ℝ} (hinv : IsUnit (Q + β • (Bᵀ * P * B)).det)
    (hF : F = qs_howard_step A B Q β P)
    (hP : P = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F))) :
    P = R + β • (Aᵀ * P * A) -
      β ^ 2 • (Aᵀ * P * B * (Q + β • (Bᵀ * P * B))⁻¹ * Bᵀ * P * A) := by
  have hMF : (Q + β • (Bᵀ * P * B)) * F = β • (Bᵀ * P * A) := by
    rw [hF, qs_howard_step, Matrix.mul_smul]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.one_mul]
  rw [qs_lyap_at_gain hMF] at hP
  conv_lhs => rw [hP]
  rw [hF, qs_howard_step]
  simp only [Matrix.mul_smul, smul_smul, Matrix.mul_assoc, sq]

end LS.TimeSeries
