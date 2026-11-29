/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSLinearQuadraticDP.Regulator
import LSTimeSeries.KalmanFilter

/-!
# The Kalman filter again

Ljungqvist and Sargent (LS), §5.6, pp. 142–143.

The filter of Chapter 2 (`LS.TimeSeries`: `kal_gain`, `kal_joseph`, `kal_Sigma`, and the
stacked system `kal_sys` with `R = DD'`) is restated in the notation of §5.6 and matched with the
regulator's Riccati recursion (5.2.7).

* (5.6.2) and (5.6.4): `x̂_{t+1} = (A − K_tG)x̂_t + K_ty_t = Ax̂_t + K_ta_t`, `y_t = Gx̂_t + a_t`
  (`eq_5_6_2`, `eq_5_6_4`).
* (5.6.3): the gain and the Riccati equation for `Σ_t` (`eq_5_6_3a`, `eq_5_6_3b`); the
  innovation `a_t = G(x_t − x̂_t) + v_t` (`eq_5_6_innov`) and its covariance (5.6.5)
  `Ea_ta_t' = GΣ_tG' + R` (`eq_5_6_5`).
* Duality (p. 143): (5.6.3b) is the regulator recursion (5.2.7a) with
  `(A, B, R, Q) ↦ (A', G', CC', R)`, and the Kalman gain is the transposed regulator gain
  (`kalman_dual`); hence `Σ_t = ric_{A',G',CC',R}ᵗ(Σ₀)` (`kalman_dual_iterate`).

**Corrections.** (5.6.3b) prints the last factor as `GΣ_tA`; it is `GΣ_tA'` (the printed form is
not even conformable unless `n = m`, and then it is a different matrix:
`eq_5_6_3b_printed_false`).
-/

namespace LS.LinearQuadraticDP

open Matrix MeasureTheory
open Miao.PartialInformation LS.TimeSeries

variable {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Ω : Type*}

omit [DecidableEq p] [DecidableEq q] in
/-- LS, (5.6.2) and (5.6.4a), p. 142: the filter `x̂_{t+1} = E[x_{t+1} | yᵗ]` of the stacked
system satisfies `x̂_{t+1} = (A − K_tG)x̂_t + K_ty_t` with the gain (5.6.3a). -/
theorem eq_5_6_2 (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ) (D : Matrix m q ℝ)
    (xh0 : n → ℝ) {S0 : Matrix n n ℝ} (hS0 : S0.PosSemidef) (hR : (D * Dᵀ).PosDef)
    (y : ℕ → Ω → m → ℝ) (u : ℕ → Ω → Empty → ℝ) (t : ℕ) (ω : Ω) :
    (kal_sys A C G D xh0 S0).xpred y 0 u (t + 1) ω =
      (A - kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t) * G) *ᵥ
          (kal_sys A C G D xh0 S0).xpred y 0 u t ω +
        kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t) *ᵥ y t ω := by
  obtain ⟨h1, h2⟩ := eq_2_8_1 A C G D xh0 hS0 hR y u t
  have e1 := congrFun h1 ω
  have e2 := congrFun h2 ω
  simp only [kf_app, Pi.add_apply] at e1 e2
  rw [e1, e2, sub_mulVec, mulVec_add, ← mulVec_mulVec]
  abel

omit [DecidableEq p] [DecidableEq q] in
/-- LS, (5.6.4), p. 143: the innovation representation `x̂_{t+1} = Ax̂_t + K_ta_t`,
`y_t = Gx̂_t + a_t`, with `a_t = y_t − Gx̂_t`. -/
theorem eq_5_6_4 (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ) (D : Matrix m q ℝ)
    (xh0 : n → ℝ) {S0 : Matrix n n ℝ} (hS0 : S0.PosSemidef) (hR : (D * Dᵀ).PosDef)
    (y : ℕ → Ω → m → ℝ) (u : ℕ → Ω → Empty → ℝ) (t : ℕ) :
    (kal_sys A C G D xh0 S0).xpred y 0 u (t + 1) =
        kf_app A ((kal_sys A C G D xh0 S0).xpred y 0 u t) +
          kf_app (kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t))
            ((kal_sys A C G D xh0 S0).innov y 0 u t) ∧
      y t = kf_app G ((kal_sys A C G D xh0 S0).xpred y 0 u t) +
        (kal_sys A C G D xh0 S0).innov y 0 u t :=
  eq_2_8_1 A C G D xh0 hS0 hR y u t

omit [DecidableEq n] in
/-- LS, (5.6.3a), p. 143: the Kalman gain `K_t = AΣ_tG'(GΣ_tG' + R)⁻¹`. -/
theorem eq_5_6_3a (A : Matrix n n ℝ) (G : Matrix m n ℝ) (R S : Matrix _ _ ℝ) :
    kal_gain A G R S = A * S * Gᵀ * (G * S * Gᵀ + R)⁻¹ := rfl

omit [DecidableEq n] [DecidableEq p] [DecidableEq q] in
/-- LS, (5.6.3b), p. 143 (corrected): at the Kalman gain the covariance recursion is the Riccati
equation `Σ_{t+1} = AΣ_tA' + CC' − AΣ_tG'(GΣ_tG' + R)⁻¹GΣ_tA'`, for `R` positive definite and
`Σ₀` positive semidefinite. -/
theorem eq_5_6_3b (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    {R S0 : Matrix _ _ ℝ} (hS0 : S0.PosSemidef) (hR : R.PosDef) (t : ℕ) :
    kal_Sigma A C G R S0 (t + 1) =
      A * kal_Sigma A C G R S0 t * Aᵀ + C * Cᵀ -
        A * kal_Sigma A C G R S0 t * Gᵀ * (G * kal_Sigma A C G R S0 t * Gᵀ + R)⁻¹ * G *
          kal_Sigma A C G R S0 t * Aᵀ := by
  have hS := kal_Sigma_posSemidef A C G hS0 hR.posSemidef t
  have hSs : (kal_Sigma A C G R S0 t)ᵀ = kal_Sigma A C G R S0 t := by
    exact (Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hS).1
  have hRs : Rᵀ = R :=
    (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hR).1
  have hOm := (isUnit_iff_isUnit_det _).1 (kal_Om_posDef A C G hS0 hR t).isUnit
  exact eq_2_7_15 hSs hRs hOm

/-- LS, (5.6.3b), p. 143: the printed last factor `GΣ_tA` (in place of `GΣ_tA'`) is wrong even
when it is conformable: for `n = m = 2`, `A = [[0, 1], [0, 0]]`, `Σ = G = I`, `R = 0`, the
printed correction term `AΣG'(GΣG' + R)⁻¹GΣA = A²` differs from `AΣG'(GΣG' + R)⁻¹GΣA' = AA'`. -/
theorem eq_5_6_3b_printed_false :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 0
    A * S * Gᵀ * (G * S * Gᵀ + R)⁻¹ * G * S * A ≠ A * S * Gᵀ * (G * S * Gᵀ + R)⁻¹ * G * S * Aᵀ := by
  intro A S G R
  simp only [A, S, G, R, transpose_one, Matrix.mul_one, add_zero, inv_one]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- LS, p. 143: subtracting (5.6.4b) from (5.6.1b), `a_t = y_t − Gx̂_t = G(x_t − x̂_t) + v_t`. -/
theorem eq_5_6_innov (G : Matrix m n ℝ) (x xh : n → ℝ) (v : m → ℝ) :
    (G *ᵥ x + v) - G *ᵥ xh = G *ᵥ (x - xh) + v := by
  rw [mulVec_sub]
  abel

/-- LS, (5.6.5), p. 143: under the assumptions of §5.6 (second-moment form: `x₀` has mean `x̂₀`
and covariance `Σ₀`, the shocks `(w_t, ṽ_t)` are white noise uncorrelated with `x₀`,
`R = DD' ≻ 0`), the innovation covariance is `Ea_ta_t' = GΣ_tG' + R`. -/
theorem eq_5_6_5 {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix n n ℝ} {C : Matrix n p ℝ} {G : Matrix m n ℝ} {D : Matrix m q ℝ} {xh0 : n → ℝ}
    {S0 : Matrix n n ℝ} {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ} {ε : ℕ → Ω → p ⊕ q → ℝ}
    (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr)
    (hL0 : kf_L2 μ (x 0)) (hLε : ∀ t, kf_L2 μ (ε t)) (hm0 : kf_mean μ (x 0) = xh0)
    (hmε : ∀ t, kf_mean μ (ε t) = 0)
    (hSx : var_mom μ (x 0 - fun _ => xh0) (x 0 - fun _ => xh0) = S0)
    (hεε : ∀ s t, var_mom μ (ε s) (ε t) = if s = t then 1 else 0)
    (h0ε : ∀ t, var_mom μ (x 0 - fun _ => xh0) (ε t) = 0) (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) (t : ℕ) :
    var_mom μ ((kal_sys A C G D xh0 S0).innov y 0 u t) ((kal_sys A C G D xh0 S0).innov y 0 u t) =
      G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ :=
  (kal_innov_orth u hx hy hL0 hLε hm0 hmε hSx hεε h0ε hS0 hR).2 t

omit [DecidableEq n] [DecidableEq p] [DecidableEq q] in
/-- **Duality** (LS, p. 143): with the transposition `(A, B, R, Q) ↦ (A', G', CC', R)` the
Riccati recursion (5.6.3b) is the regulator recursion (5.2.7a):
`AΣA' + CC' − AΣG'(GΣG' + R)⁻¹GΣA' = ric_{A',G',CC',R}(Σ)`, and for symmetric `Σ`, `R` the
Kalman gain (5.6.3a) is the transposed regulator gain, `K = (F_{A',G',R}(Σ))'`. -/
theorem kalman_dual (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    {R S : Matrix _ _ ℝ} (hS : Sᵀ = S) (hR : Rᵀ = R) :
    A * S * Aᵀ + C * Cᵀ - A * S * Gᵀ * (G * S * Gᵀ + R)⁻¹ * G * S * Aᵀ =
        ric 1 Aᵀ Gᵀ (C * Cᵀ) R S ∧
      kal_gain A G R S = (gainF 1 Aᵀ Gᵀ R S)ᵀ := by
  have hadd : R + G * S * Gᵀ = G * S * Gᵀ + R := add_comm _ _
  refine ⟨?_, ?_⟩
  · simp only [ric, one_smul, one_pow, transpose_transpose, hadd]
    abel
  · simp only [gainF, one_smul, transpose_transpose, transpose_mul, transpose_nonsing_inv,
      transpose_add, hS, hR, Matrix.mul_assoc]
    rw [kal_gain, add_comm R]
    simp only [Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq p] [DecidableEq q] in
/-- LS, p. 143 ("with the judicious use of matrix transposition"): for `R ≻ 0` and `Σ₀ ⪰ 0`
the filter covariances are the regulator iterates of the dual problem:
`Σ_t = (ric_{A',G',CC',R})ᵗ(Σ₀)`. -/
theorem kalman_dual_iterate (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    {R S0 : Matrix _ _ ℝ} (hS0 : S0.PosSemidef) (hR : R.PosDef) (t : ℕ) :
    kal_Sigma A C G R S0 t = (ric 1 Aᵀ Gᵀ (C * Cᵀ) R)^[t] S0 := by
  have hRs : Rᵀ = R :=
    (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hR).1
  induction t with
  | zero => rfl
  | succ t ih =>
    have hS := kal_Sigma_posSemidef A C G hS0 hR.posSemidef t
    have hSs : (kal_Sigma A C G R S0 t)ᵀ = kal_Sigma A C G R S0 t := by
      exact (Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hS).1
    rw [Function.iterate_succ_apply', ← ih, eq_5_6_3b A C G hS0 hR t,
      (kalman_dual A C G hSs hRs).1]

end LS.LinearQuadraticDP
