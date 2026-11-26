/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.Likelihood

/-!
# The Kalman filter

Ljungqvist and Sargent (LS), §2.7–§2.8, pp. 57–62.

The state-space system (2.7.1)–(2.7.2) is `x_{t+1} = Ax_t + Cw_{t+1}`, `y_t = Gx_t + v_t`, with
`v_t = Dṽ_t` so that `Ev_tv_t' = R = DD'`. Random vectors are square integrable on a probability
space and moments are `var_mom` (`EXY'`), as in Miao's Chapter 10 (`Miao.PartialInformation`).

* One step by regression (§2.7, pp. 58–59): `L₀` from the least-squares orthogonality conditions
  (2.7.6)–(2.7.7) (`eq_2_7_7`, `kal_regression`), the innovation moments
  `Ea₀a₀' = GΣ₀G' + R`, `E(x₀ − x̂₀)a₀' = Σ₀G'` (`kal_innov_moments`), `K₀ = AL₀` (2.7.10)
  (`eq_2_7_10`), the error recursion (2.7.11) (`eq_2_7_11`) and the covariance (2.7.12)
  (`eq_2_7_12`).
* The Kalman filter (2.7.13)–(2.7.14) (`kal_gain`, `kal_joseph`, `kal_Sigma`), the Riccati form
  (2.7.15) (`eq_2_7_15`), and the optimality of the gain: for every gain `K'`, the covariance of
  (2.7.14d) exceeds that at the Kalman gain by `(K' − K)Ω(K' − K)'` (`kal_joseph_complete`,
  `kal_gain_optimal`).
* The covariances stay symmetric positive semidefinite and `Ω_t = GΣ_tG' + R` positive definite
  when `R` is (`kal_Sigma_posSemidef`, `kal_Om_posDef`).
* The bridge to Miao's filter (`kal_sys`: the shocks `(w_t, ṽ_t)` are stacked, with
  `C̃ = [C 0]`, `D̃ = [0 D]`, so `C̃D̃' = 0`): `Σ_t` is Miao's predicted covariance
  (`kal_Sigma_eq_Spred`); hence (2.7.14c) and (2.8.1) (`eq_2_8_1`), the Gram–Schmidt property
  that the innovations are serially uncorrelated (`kal_innov_orth`, §2.7.0.1), and
  `Ea_ta_t' = GΣ_tG' + R` (`kal_innov_cov`), and the distribution of `y₀` (2.7.4)
  (`eq_2_7_4`).

**Departures.** The filter is the linear-projection (second-moment) version, as in Miao: no
Gaussianity is used; `x̂_t` is the best linear predictor (Miao's `eq_10_12`), which equals the
conditional mean in the Gaussian case. `R = DD'` is written through a square root `D`.
-/

namespace LS.TimeSeries

open Matrix MeasureTheory
open Miao.PartialInformation

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### The filter and its covariance algebra -/

/-- LS, (2.7.14b), p. 59: the Kalman gain `K = AΣG'(GΣG' + R)⁻¹`. -/
noncomputable def kal_gain (A : Matrix n n ℝ) (G : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Matrix n m ℝ :=
  A * P * Gᵀ * (G * P * Gᵀ + R)⁻¹

/-- LS, (2.7.14d), p. 59: `CC' + KRK' + (A − KG)Σ(A − KG)'` for a gain `K`. -/
def kal_joseph {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (K : Matrix n m ℝ) : Matrix n n ℝ :=
  C * Cᵀ + K * R * Kᵀ + (A - K * G) * P * (A - K * G)ᵀ

/-- LS, (2.7.14), p. 59: the covariances `Σ_t` of the Kalman filter from `Σ₀`. -/
noncomputable def kal_Sigma {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) (R : Matrix m m ℝ) (S0 : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => S0
  | t + 1 => kal_joseph A C G R (kal_Sigma A C G R S0 t) (kal_gain A G R (kal_Sigma A C G R S0 t))

omit [DecidableEq n] in
omit [Fintype n] in
/-- LS, (2.7.7), p. 58: the orthogonality conditions `Σ₀G' = L₀(GΣ₀G' + R)` hold iff
`L₀ = Σ₀G'(GΣ₀G' + R)⁻¹`. -/
theorem eq_2_7_7 {Om : Matrix m m ℝ} (hOm : IsUnit Om.det) (M L : Matrix n m ℝ) :
    M = L * Om ↔ L = M * Om⁻¹ := by
  constructor
  · rintro rfl
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hOm, Matrix.mul_one]
  · rintro rfl
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hOm, Matrix.mul_one]

omit [DecidableEq n] in
/-- LS, (2.7.10), p. 58: `K₀ = AL₀ = AΣ₀G'(GΣ₀G' + R)⁻¹`. -/
theorem eq_2_7_10 (A : Matrix n n ℝ) (G : Matrix m n ℝ) (R P : Matrix _ _ ℝ) :
    kal_gain A G R P = A * (P * Gᵀ * (G * P * Gᵀ + R)⁻¹) := by
  simp only [kal_gain, Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq m] in
/-- LS, (2.7.11), p. 59: with `x₁ = Ax₀ + Cw₁`, `y₀ = Gx₀ + v₀` and `x̂₁ = Ax̂₀ + K₀(y₀ − Gx̂₀)`,
`x₁ − x̂₁ = A(x₀ − x̂₀) + Cw₁ − K₀(y₀ − Gx̂₀) = (A − K₀G)(x₀ − x̂₀) + Cw₁ − K₀v₀`. -/
theorem eq_2_7_11 {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) (K : Matrix n m ℝ) (x0 xh0 : n → ℝ) (w1 : p → ℝ) (v0 : m → ℝ) :
    (A *ᵥ x0 + C *ᵥ w1) - (A *ᵥ xh0 + K *ᵥ ((G *ᵥ x0 + v0) - G *ᵥ xh0)) =
      (A - K * G) *ᵥ (x0 - xh0) + C *ᵥ w1 - K *ᵥ v0 := by
  simp only [sub_mulVec, mulVec_sub, mulVec_add, ← mulVec_mulVec]
  abel

omit [DecidableEq n] [DecidableEq m] in
omit [Fintype m] in
/-- LS, p. 58 and (2.7.12)–(2.7.13), the moments of one step. Let `e = x₀ − x̂₀`, `w = w₁` and
`v = v₀` be square integrable and mutually uncorrelated with `Eee' = Σ₀`, `Eww' = I`,
`Evv' = R`. The innovation `a = Ge + v` has `Eaa' = GΣ₀G' + R` and `Eea' = Σ₀G'`. -/
theorem kal_innov_moments {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {e : Ω → n → ℝ} {v : Ω → m → ℝ} (he : kf_L2 μ e) (hv : kf_L2 μ v) (G : Matrix m n ℝ)
    {S R : Matrix _ _ ℝ} (hee : var_mom μ e e = S) (hvv : var_mom μ v v = R)
    (hev : var_mom μ e v = 0) :
    var_mom μ (kf_app G e + v) (kf_app G e + v) = G * S * Gᵀ + R ∧
      var_mom μ e (kf_app G e + v) = S * Gᵀ := by
  have hGe := kf_L2_app he G
  have hve : var_mom μ v e = 0 := by rw [kf_mom_transpose, hev, transpose_zero]
  constructor
  · rw [kf_mom_add_left hGe hv (kf_L2_add hGe hv), kf_mom_add_right hGe hv hGe,
      kf_mom_add_right hGe hv hv, kf_mom_app_left he hGe, kf_mom_app_right he he,
      kf_mom_app_left he hv, kf_mom_app_right he hv, hee, hvv, hev, hve]
    simp [Matrix.mul_assoc]
  · rw [kf_mom_add_right hGe hv he, kf_mom_app_right he he, hee, hev, add_zero]

omit [DecidableEq n] in
/-- LS, (2.7.6)–(2.7.7), p. 58: regressing `x₀ − x̂₀` on the innovation `a₀ = y₀ − Gx̂₀`: the
residual `η = (x₀ − x̂₀) − L₀a₀` is orthogonal to `a₀` iff `L₀ = Σ₀G'(GΣ₀G' + R)⁻¹`. -/
theorem kal_regression {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {e : Ω → n → ℝ} {v : Ω → m → ℝ} (he : kf_L2 μ e) (hv : kf_L2 μ v) (G : Matrix m n ℝ)
    {S R : Matrix _ _ ℝ} (hee : var_mom μ e e = S) (hvv : var_mom μ v v = R)
    (hev : var_mom μ e v = 0) (hOm : IsUnit (G * S * Gᵀ + R).det) (L : Matrix n m ℝ) :
    var_mom μ (e - kf_app L (kf_app G e + v)) (kf_app G e + v) = 0 ↔
      L = S * Gᵀ * (G * S * Gᵀ + R)⁻¹ := by
  have ha : kf_L2 μ (kf_app G e + v) := kf_L2_add (kf_L2_app he G) hv
  obtain ⟨haa, hea⟩ := kal_innov_moments he hv G hee hvv hev
  rw [kf_mom_lin_sub he ha ha, haa, hea, sub_eq_zero]
  exact eq_2_7_7 hOm _ L

omit [DecidableEq n] [DecidableEq m] in
/-- LS, (2.7.12), p. 59: if `e = x₀ − x̂₀`, `w₁` and `v₀` are square integrable and mutually
uncorrelated with `Eee' = Σ₀`, `Ew₁w₁' = I`, `Ev₀v₀' = R`, then the error (2.7.11) has covariance
`(A − KG)Σ₀(A − KG)' + CC' + KRK'`, for any gain `K`. -/
theorem eq_2_7_12 {p : Type*} [Fintype p] [DecidableEq p] {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω}
    {e : Ω → n → ℝ} {w : Ω → p → ℝ} {v : Ω → m → ℝ} (he : kf_L2 μ e) (hw : kf_L2 μ w)
    (hv : kf_L2 μ v) {S R : Matrix _ _ ℝ} (hee : var_mom μ e e = S) (hww : var_mom μ w w = 1)
    (hvv : var_mom μ v v = R) (hew : var_mom μ e w = 0) (hev : var_mom μ e v = 0)
    (hwv : var_mom μ w v = 0) (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    (K : Matrix n m ℝ) :
    var_mom μ (kf_app (A - K * G) e + kf_app C w - kf_app K v)
        (kf_app (A - K * G) e + kf_app C w - kf_app K v) = kal_joseph A C G R S K := by
  have h1 := kf_L2_app he (A - K * G)
  have h2 := kf_L2_app hw C
  have h3 := kf_L2_app hv K
  have hwe : var_mom μ w e = 0 := by rw [kf_mom_transpose, hew, transpose_zero]
  have hve : var_mom μ v e = 0 := by rw [kf_mom_transpose, hev, transpose_zero]
  have hvw : var_mom μ v w = 0 := by rw [kf_mom_transpose, hwv, transpose_zero]
  have h12 := kf_L2_add h1 h2
  have hz := kf_L2_sub h12 h3
  rw [kf_mom_sub_left h12 h3 hz, kf_mom_add_left h1 h2 hz, kf_mom_sub_right h12 h3 h1,
    kf_mom_sub_right h12 h3 h2, kf_mom_sub_right h12 h3 h3, kf_mom_add_right h1 h2 h1,
    kf_mom_add_right h1 h2 h2, kf_mom_add_right h1 h2 h3, kf_mom_app_left he h1,
    kf_mom_app_left he h2, kf_mom_app_left he h3, kf_mom_app_left hw h1, kf_mom_app_left hw h2,
    kf_mom_app_left hw h3, kf_mom_app_left hv h1, kf_mom_app_left hv h2, kf_mom_app_left hv h3,
    kf_mom_app_right he he, kf_mom_app_right hw he, kf_mom_app_right hv he,
    kf_mom_app_right he hw, kf_mom_app_right hw hw, kf_mom_app_right hv hw,
    kf_mom_app_right he hv, kf_mom_app_right hw hv, kf_mom_app_right hv hv, hee, hww, hvv, hew,
    hev, hwv, hwe, hve, hvw]
  simp only [kal_joseph, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, sub_zero,
    Matrix.one_mul, Matrix.mul_assoc, zero_sub, sub_neg_eq_add]
  abel

omit [DecidableEq n] in
/-- Completing the square in (2.7.14d): with `Ω = GΣG' + R` and `K* = AΣG'Ω⁻¹` (`Σ`, `R`
symmetric, `Ω` invertible), for every gain `K`,
`CC' + KRK' + (A − KG)Σ(A − KG)' = AΣA' + CC' − K*ΩK*' + (K − K*)Ω(K − K*)'`. -/
theorem kal_joseph_complete {p : Type*} [Fintype p] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {R P : Matrix _ _ ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hOm : IsUnit (G * P * Gᵀ + R).det) (K : Matrix n m ℝ) :
    kal_joseph A C G R P K = A * P * Aᵀ + C * Cᵀ -
      kal_gain A G R P * (G * P * Gᵀ + R) * (kal_gain A G R P)ᵀ +
      (K - kal_gain A G R P) * (G * P * Gᵀ + R) * (K - kal_gain A G R P)ᵀ := by
  set Om := G * P * Gᵀ + R with hOmdef
  have hOms : Omᵀ = Om := by
    simp only [hOmdef, transpose_add, transpose_mul, transpose_transpose, hP, hR,
      Matrix.mul_assoc]
  have hKOm : kal_gain A G R P * Om = A * P * Gᵀ := by
    rw [kal_gain, ← hOmdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hOm, Matrix.mul_one]
  have hOmK : Om * (kal_gain A G R P)ᵀ = G * P * Aᵀ := by
    have := congrArg Matrix.transpose hKOm
    rw [transpose_mul, hOms] at this
    rw [this]
    simp only [transpose_mul, transpose_transpose, hP, Matrix.mul_assoc]
  set Ks := kal_gain A G R P
  have e1 : (K - Ks) * Om * (K - Ks)ᵀ =
      K * Om * Kᵀ - K * (Om * Ksᵀ) - Ks * Om * Kᵀ + Ks * Om * Ksᵀ := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [e1, hOmK, hKOm]
  simp only [kal_joseph, hOmdef, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

omit [DecidableEq n] in
/-- LS, (2.7.15), p. 59: at the Kalman gain (2.7.14b), (2.7.14d) becomes the matrix Riccati
difference equation `Σ_{t+1} = AΣ_tA' + CC' − AΣ_tG'(GΣ_tG' + R)⁻¹GΣ_tA'`. -/
theorem eq_2_7_15 {p : Type*} [Fintype p] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {R P : Matrix _ _ ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hOm : IsUnit (G * P * Gᵀ + R).det) :
    kal_joseph A C G R P (kal_gain A G R P) =
      A * P * Aᵀ + C * Cᵀ - A * P * Gᵀ * (G * P * Gᵀ + R)⁻¹ * G * P * Aᵀ := by
  rw [kal_joseph_complete hP hR hOm]
  simp only [sub_self, Matrix.zero_mul, transpose_zero, Matrix.mul_zero, add_zero]
  have hinvT : ((G * (P * Gᵀ) + R)⁻¹)ᵀ = (G * (P * Gᵀ) + R)⁻¹ := by
    rw [transpose_nonsing_inv]
    simp only [transpose_add, transpose_mul, transpose_transpose, hP, hR, Matrix.mul_assoc]
  have hdet' : IsUnit (G * (P * Gᵀ) + R).det := by rwa [← Matrix.mul_assoc]
  congr 1
  simp only [kal_gain, transpose_mul, transpose_transpose, hP, Matrix.mul_assoc]
  rw [hinvT, ← Matrix.mul_assoc (G * (P * Gᵀ) + R) (G * (P * Gᵀ) + R)⁻¹,
    Matrix.mul_nonsing_inv _ hdet', Matrix.one_mul]

omit [DecidableEq n] in
/-- LS, p. 59: the Kalman gain minimises the covariance (2.7.14d) in the positive semidefinite
order: `(CC' + K'RK' + (A − K'G)Σ(A − K'G)') − (CC' + KRK' + (A − KG)Σ(A − KG)')` is positive
semidefinite for every gain `K'` when `Ω = GΣG' + R` is. -/
theorem kal_gain_optimal {p : Type*} [Fintype p] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {R P : Matrix _ _ ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hOm : IsUnit (G * P * Gᵀ + R).det) (hpsd : (G * P * Gᵀ + R).PosSemidef)
    (K : Matrix n m ℝ) :
    (kal_joseph A C G R P K - kal_joseph A C G R P (kal_gain A G R P)).PosSemidef := by
  rw [kal_joseph_complete hP hR hOm K, kal_joseph_complete hP hR hOm (kal_gain A G R P)]
  simp only [sub_self, Matrix.zero_mul, transpose_zero, Matrix.mul_zero, add_zero,
    add_sub_cancel_left]
  have := hpsd.mul_mul_conjTranspose_same (K - kal_gain A G R P)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

omit [DecidableEq n] [DecidableEq m] in
/-- The covariance (2.7.14d) is symmetric positive semidefinite when `Σ` and `R` are. -/
theorem kal_joseph_posSemidef {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) {R P : Matrix _ _ ℝ} (hP : P.PosSemidef) (hR : R.PosSemidef)
    (K : Matrix n m ℝ) : (kal_joseph A C G R P K).PosSemidef := by
  have h1 := Matrix.posSemidef_self_mul_conjTranspose C
  have h2 := hR.mul_mul_conjTranspose_same K
  have h3 := hP.mul_mul_conjTranspose_same (A - K * G)
  rw [conjTranspose_eq_transpose_of_trivial] at h1 h2 h3
  exact (h1.add h2).add h3

omit [DecidableEq n] in
/-- LS, p. 59: the covariances `Σ_t` of the filter are positive semidefinite when `Σ₀` and `R`
are. -/
theorem kal_Sigma_posSemidef {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) {R S0 : Matrix _ _ ℝ} (hS0 : S0.PosSemidef) (hR : R.PosSemidef) (t : ℕ) :
    (kal_Sigma A C G R S0 t).PosSemidef := by
  induction t with
  | zero => exact hS0
  | succ t ih => exact kal_joseph_posSemidef A C G ih hR _

omit [DecidableEq n] in
/-- LS, p. 60: `Ω_t = GΣ_tG' + R = Ea_ta_t'` is positive definite (hence invertible) when `R`
is positive definite and `Σ₀` positive semidefinite. -/
theorem kal_Om_posDef {p : Type*} [Fintype p] (A : Matrix n n ℝ) (C : Matrix n p ℝ)
    (G : Matrix m n ℝ) {R S0 : Matrix _ _ ℝ} (hS0 : S0.PosSemidef) (hR : R.PosDef) (t : ℕ) :
    (G * kal_Sigma A C G R S0 t * Gᵀ + R).PosDef := by
  have h := (kal_Sigma_posSemidef A C G hS0 hR.posSemidef t).mul_mul_conjTranspose_same G
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact Matrix.PosDef.posSemidef_add h hR

/-! ### The bridge to Miao's Kalman filter -/

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- The LS system (2.7.1)–(2.7.3) as Miao's `KFSystem`, with stacked shocks
`ε_t = (w_t, ṽ_t)`, `C̃ = [C 0]`, `D̃ = [0 D]` (so `v_t = Dṽ_t`), no controls. -/
def kal_sys (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ) (D : Matrix m q ℝ)
    (xh0 : n → ℝ) (S0 : Matrix n n ℝ) : KFSystem n Empty m (p ⊕ q) where
  A _ := A
  B _ := 0
  C _ := Matrix.fromCols C 0
  G _ := G
  H _ := 0
  D _ := Matrix.fromCols 0 D
  xbar0 := xh0
  S0 := S0

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [DecidableEq p] [DecidableEq q] in
/-- The cross products of the stacked loadings vanish: `C̃D̃' = 0` and `D̃C̃' = 0`. -/
theorem kal_cross_zero (C : Matrix n p ℝ) (D : Matrix m q ℝ) :
    Matrix.fromCols C (0 : Matrix n q ℝ) * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ = 0 ∧
      Matrix.fromCols (0 : Matrix m p ℝ) D * (Matrix.fromCols C (0 : Matrix n q ℝ))ᵀ = 0 := by
  constructor <;> simp [transpose_fromCols, fromCols_mul_fromRows]

omit [DecidableEq p] [DecidableEq q] in
/-- LS, (2.7.14)–(2.7.15) and Miao, p. 333: the covariances `Σ_t` of (2.7.14) are Miao's predicted
covariances `Σ_{t|t−1}` for the stacked system. -/
theorem kal_Sigma_eq_Spred (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ)
    (D : Matrix m q ℝ) (xh0 : n → ℝ) {S0 : Matrix n n ℝ} (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) (t : ℕ) :
    kal_Sigma A C G (D * Dᵀ) S0 t = (kal_sys A C G D xh0 S0).Spred t := by
  have hcl : ∀ t, (kal_sys A C G D xh0 S0).Cl t * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ = 0 ∧
      Matrix.fromCols (0 : Matrix m p ℝ) D * ((kal_sys A C G D xh0 S0).Cl t)ᵀ = 0 := by
    intro t
    cases t with
    | zero => simp [KFSystem.Cl]
    | succ t => exact kal_cross_zero C D
  have hDD : Matrix.fromCols (0 : Matrix m p ℝ) D * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ =
      D * Dᵀ := by simp [transpose_fromCols, fromCols_mul_fromRows]
  have hCC : Matrix.fromCols C (0 : Matrix n q ℝ) * (Matrix.fromCols C (0 : Matrix n q ℝ))ᵀ =
      C * Cᵀ := by simp [transpose_fromCols, fromCols_mul_fromRows]
  induction t with
  | zero => rfl
  | succ t ih =>
    have hP := kal_Sigma_posSemidef A C G hS0 hR.posSemidef t
    have hOm := kal_Om_posDef A C G hS0 hR t
    have hPs : (kal_Sigma A C G (D * Dᵀ) S0 t)ᵀ = kal_Sigma A C G (D * Dᵀ) S0 t := by
      have := hP.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have hRs : (D * Dᵀ)ᵀ = D * Dᵀ := by rw [transpose_mul, transpose_transpose]
    have hdet : IsUnit (G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 hOm.isUnit
    change kal_joseph A C G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t)
      (kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t)) =
      A * kf_filtCov G (Matrix.fromCols 0 D) ((kal_sys A C G D xh0 S0).Cl t)
        ((kal_sys A C G D xh0 S0).Spred t) * Aᵀ +
        Matrix.fromCols C 0 * (Matrix.fromCols C 0)ᵀ
    rw [eq_2_7_15 hPs hRs hdet, ← ih, hCC]
    simp only [kf_filtCov, kf_gain, kf_Mx, kf_Om, (hcl t).1, (hcl t).2, hDD, add_zero,
      Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel

omit [DecidableEq p] [DecidableEq q] in
/-- Miao's gain at the stacked system: `A K_t^{Miao} = AΣ_tG'(GΣ_tG' + R)⁻¹`, the LS gain. -/
theorem kal_gain_eq (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ) (D : Matrix m q ℝ)
    (xh0 : n → ℝ) {S0 : Matrix n n ℝ} (hS0 : S0.PosSemidef) (hR : (D * Dᵀ).PosDef) (t : ℕ) :
    A * (kal_sys A C G D xh0 S0).K t = kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t) ∧
      (kal_sys A C G D xh0 S0).Om t = G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ := by
  have hcl : (kal_sys A C G D xh0 S0).Cl t * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ = 0 ∧
      Matrix.fromCols (0 : Matrix m p ℝ) D * ((kal_sys A C G D xh0 S0).Cl t)ᵀ = 0 := by
    cases t with
    | zero => simp [KFSystem.Cl]
    | succ t => exact kal_cross_zero C D
  have hDD : Matrix.fromCols (0 : Matrix m p ℝ) D * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ =
      D * Dᵀ := by simp [transpose_fromCols, fromCols_mul_fromRows]
  have hOm : (kal_sys A C G D xh0 S0).Om t = G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ := by
    change kf_Om G (Matrix.fromCols 0 D) _ ((kal_sys A C G D xh0 S0).Spred t) = _
    rw [← kal_Sigma_eq_Spred A C G D xh0 hS0 hR t]
    have h1 : G * ((kal_sys A C G D xh0 S0).Cl t * (Matrix.fromCols (0 : Matrix m p ℝ) D)ᵀ) = 0 :=
      by rw [hcl.1, Matrix.mul_zero]
    have h2 : Matrix.fromCols (0 : Matrix m p ℝ) D * (((kal_sys A C G D xh0 S0).Cl t)ᵀ * Gᵀ) =
      0 := by rw [← Matrix.mul_assoc, hcl.2, Matrix.zero_mul]
    simp only [kf_Om, Matrix.mul_assoc, h1, h2, hDD, add_zero]
  refine ⟨?_, hOm⟩
  change A * kf_gain G (Matrix.fromCols (0 : Matrix m p ℝ) D) _
    ((kal_sys A C G D xh0 S0).Spred t) = _
  rw [kf_gain, ← kal_Sigma_eq_Spred A C G D xh0 hS0 hR t]
  have hOm' : kf_Om G (Matrix.fromCols (0 : Matrix m p ℝ) D) ((kal_sys A C G D xh0 S0).Cl t)
      (kal_Sigma A C G (D * Dᵀ) S0 t) = G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ := by
    conv_lhs => rw [kal_Sigma_eq_Spred A C G D xh0 hS0 hR t]
    exact hOm
  rw [hOm', kf_Mx, hcl.1, add_zero, kal_gain]
  simp only [Matrix.mul_assoc]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

omit [DecidableEq p] [DecidableEq q] in
/-- LS, (2.7.14a), (2.7.14c) and (2.8.1), pp. 59 and 61: the innovations representation
`x̂_{t+1} = Ax̂_t + K_ta_t`, `y_t = Gx̂_t + a_t`, with `a_t = y_t − Gx̂_t` and the LS gain
`K_t = AΣ_tG'(GΣ_tG' + R)⁻¹`. -/
theorem eq_2_8_1 (A : Matrix n n ℝ) (C : Matrix n p ℝ) (G : Matrix m n ℝ) (D : Matrix m q ℝ)
    (xh0 : n → ℝ) {S0 : Matrix n n ℝ} (hS0 : S0.PosSemidef) (hR : (D * Dᵀ).PosDef)
    (y : ℕ → Ω → m → ℝ) (u : ℕ → Ω → Empty → ℝ) (t : ℕ) :
    (kal_sys A C G D xh0 S0).xpred y 0 u (t + 1) =
        kf_app A ((kal_sys A C G D xh0 S0).xpred y 0 u t) +
          kf_app (kal_gain A G (D * Dᵀ) (kal_Sigma A C G (D * Dᵀ) S0 t))
            ((kal_sys A C G D xh0 S0).innov y 0 u t) ∧
      y t = kf_app G ((kal_sys A C G D xh0 S0).xpred y 0 u t) +
        (kal_sys A C G D xh0 S0).innov y 0 u t := by
  constructor
  · rw [KFSystem.kf_pred_recursive]
    change kf_app A _ + kf_app 0 (u t) + kf_app (A * (kal_sys A C G D xh0 S0).K t) _ = _
    rw [(kal_gain_eq A C G D xh0 hS0 hR t).1, kf_app_zero_mat, add_zero]
  · rw [KFSystem.innov, Pi.zero_apply, sub_zero]
    change y t = kf_app G _ + (y t - kf_app G _)
    abel

omit [DecidableEq n] [Fintype m] [DecidableEq m] [DecidableEq p] [DecidableEq q] in
/-- The LS model `x_{t+1} = Ax_t + Cw_{t+1}`, `y_t = Gx_t + Dṽ_t` with `ε_t = (w_t, ṽ_t)` is Miao's
system (10.1)–(10.2) for `kal_sys`. -/
theorem kal_model {A : Matrix n n ℝ} {C : Matrix n p ℝ} {G : Matrix m n ℝ} {D : Matrix m q ℝ}
    {xh0 : n → ℝ} {S0 : Matrix n n ℝ} {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ}
    {ε : ℕ → Ω → p ⊕ q → ℝ} (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr) :
    (∀ t, x (t + 1) = kf_app ((kal_sys A C G D xh0 S0).A t) (x t) +
      kf_app ((kal_sys A C G D xh0 S0).B t) (u t) +
        kf_app ((kal_sys A C G D xh0 S0).C t) (ε (t + 1))) ∧
    ∀ t, y t = kf_app ((kal_sys A C G D xh0 S0).G t) (x t) + (0 : ℕ → Ω → m → ℝ) t +
      kf_app ((kal_sys A C G D xh0 S0).D t) (ε t) := by
  classical
  constructor
  · intro t
    change _ = kf_app A (x t) + kf_app 0 (u t) + kf_app (Matrix.fromCols C 0) (ε (t + 1))
    rw [kf_app_zero_mat, add_zero, hx t]
    congr 1
    funext ω
    simp [kf_app, fromCols_mulVec]
  · intro t
    change _ = kf_app G (x t) + (0 : ℕ → Ω → m → ℝ) t + kf_app (Matrix.fromCols 0 D) (ε t)
    rw [Pi.zero_apply, add_zero, hy t]
    congr 1
    funext ω
    simp [kf_app, fromCols_mulVec]

/-- LS, §2.7.0.1, p. 60 (the Gram–Schmidt property): if `x₀` has mean `x̂₀` and covariance `Σ₀`,
the stacked shocks `ε_t = (w_t, ṽ_t)` are a white noise with identity covariance uncorrelated with
`x₀`, and `R = DD'` is positive definite, then the innovations `a_t = y_t − Gx̂_t` of the Kalman
filter are serially uncorrelated, `Ea_ta_s' = 0` for `s < t`, and `Ea_ta_t' = GΣ_tG' + R`. -/
theorem kal_innov_orth [IsProbabilityMeasure μ] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m q ℝ} {xh0 : n → ℝ} {S0 : Matrix n n ℝ}
    {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ} {ε : ℕ → Ω → p ⊕ q → ℝ} (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr)
    (hL0 : kf_L2 μ (x 0)) (hLε : ∀ t, kf_L2 μ (ε t)) (hm0 : kf_mean μ (x 0) = xh0)
    (hmε : ∀ t, kf_mean μ (ε t) = 0)
    (hSx : var_mom μ (x 0 - fun _ => xh0) (x 0 - fun _ => xh0) = S0)
    (hεε : ∀ s t, var_mom μ (ε s) (ε t) = if s = t then 1 else 0)
    (h0ε : ∀ t, var_mom μ (x 0 - fun _ => xh0) (ε t) = 0) (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) :
    (∀ s t, s < t → var_mom μ ((kal_sys A C G D xh0 S0).innov y 0 u t)
        ((kal_sys A C G D xh0 S0).innov y 0 u s) = 0) ∧
      ∀ t, var_mom μ ((kal_sys A C G D xh0 S0).innov y 0 u t)
        ((kal_sys A C G D xh0 S0).innov y 0 u t) =
          G * kal_Sigma A C G (D * Dᵀ) S0 t * Gᵀ + D * Dᵀ := by
  obtain ⟨hx', hy'⟩ := kal_model (xh0 := xh0) (S0 := S0) u hx hy
  have hΩ : ∀ t, IsUnit ((kal_sys A C G D xh0 S0).Om t).det := fun t => by
    rw [(kal_gain_eq A C G D xh0 hS0 hR t).2]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (kal_Om_posDef A C G hS0 hR t).isUnit
  refine ⟨fun s t hst => KFSystem.kf_innov_orth _ μ hx' hy' hL0 hLε hm0 hmε hSx hεε h0ε hΩ s t
    hst, fun t => ?_⟩
  rw [(KFSystem.eq_10_8 _ μ hx' hy' hL0 hLε hm0 hmε hSx hεε h0ε hΩ t).1,
    (kal_gain_eq A C G D xh0 hS0 hR t).2]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- LS, (2.7.4), p. 57: `y₀` has mean `Gx̂₀` and covariance `GΣ₀G' + R`. -/
theorem eq_2_7_4 [Finite m] [IsProbabilityMeasure μ] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m q ℝ} {xh0 : n → ℝ} {S0 : Matrix n n ℝ}
    {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ} {ε : ℕ → Ω → p ⊕ q → ℝ} (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr)
    (hL0 : kf_L2 μ (x 0)) (hLε : ∀ t, kf_L2 μ (ε t)) (hm0 : kf_mean μ (x 0) = xh0)
    (hmε : ∀ t, kf_mean μ (ε t) = 0)
    (hSx : var_mom μ (x 0 - fun _ => xh0) (x 0 - fun _ => xh0) = S0)
    (hεε : ∀ s t, var_mom μ (ε s) (ε t) = if s = t then 1 else 0)
    (h0ε : ∀ t, var_mom μ (x 0 - fun _ => xh0) (ε t) = 0) (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) :
    kf_mean μ (y 0) = G *ᵥ xh0 ∧
      var_mom μ (y 0 - fun _ => G *ᵥ xh0) (y 0 - fun _ => G *ᵥ xh0) = G * S0 * Gᵀ + D * Dᵀ := by
  classical
  have := Fintype.ofFinite m
  have hv : kf_L2 μ (fun ω => ε 0 ω ∘ Sum.inr) := fun j => hLε 0 (Sum.inr j)
  have hvm : kf_mean μ (fun ω => ε 0 ω ∘ Sum.inr) = 0 := by
    funext j; exact congrFun (hmε 0) (Sum.inr j)
  constructor
  · rw [hy 0, kf_mean_add (kf_L2_app hL0 G) (kf_L2_app hv D), kf_mean_app hL0, kf_mean_app hv,
      hm0, hvm, mulVec_zero, add_zero]
  · have h := (kal_innov_orth u hx hy hL0 hLε hm0 hmε hSx hεε h0ε hS0 hR).2 0
    have he : (kal_sys A C G D xh0 S0).innov y 0 u 0 = y 0 - fun _ => G *ᵥ xh0 := by
      funext ω
      simp [KFSystem.innov, KFSystem.xpred, kal_sys, kf_app]
    rw [he] at h
    exact h

end LS.TimeSeries
