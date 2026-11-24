/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import RationalExpectations.VARMoments
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Vector autoregressions and the AR(1) and AR(2) processes

HM, §16.3.3, (16.11), p. 859, and §16.4.1, (16.12)–(16.13), (16.16), pp. 859–860 and 864.

* **(16.11)** `Y_t = a + AY_{t−1} + ε_t` with every eigenvalue of `A` inside the unit circle:
  `I − A` is invertible (`var_one_sub_isUnit`), `µ = (I − A)⁻¹a` is the unique fixed point
  `µ = a + Aµ` (`var_mean_fixed`, `var_mean_unique`), the mean recursion `m_t = a + Am_{t−1}`
  converges to `µ` from any start (`var_mean_tendsto`), and the process is covariance stationary
  when `Y₀` has the stationary first and second moments, with `Γ₀` the unique solution of the
  Lyapunov equation `Γ₀ = AΓ₀Aᵀ + Σ` and `Γ_j = AʲΓ₀` (`eq_16_11_covStationary`). The book's
  claim "this process is covariance stationary if all eigenvalues of `A` are within the unit
  circle" needs this initial condition (from an arbitrary `Y₀` the moments only converge to the
  stationary ones). The probabilistic part reuses Miao's `var_stationary_of_initial`, with
  innovations `ε_t = Sη_t`, `η` a martingale difference with identity covariance, so
  `Σ_ε = SSᵀ`.
* **(16.12)** the AR(1) process: given `Y_t = y`, `Y_{t+1} ~ N((1 − ρ)Ȳ + ρy, σ²)`
  (`eq_16_12_cond_law`), with conditional mean and variance (`eq_16_12_cond_mean`,
  `eq_16_12_cond_var`).
* **(16.16)**: `σ_Y² = σ²/(1 − ρ²)` is the only variance with `σ_Y² = ρ²σ_Y² + σ²`
  (`eq_16_16`), and `N(0, σ_Y²)` is the stationary law: if `Y ~ N(0, σ_Y²)` and `ε ~ N(0, σ²)`
  independently then `ρY + ε ~ N(0, σ_Y²)` (`eq_16_16_stationary_law`).
* **(16.13)** the AR(2) process in companion form, `A = [ρ₁ ρ₂; 1 0]` (`eq_16_13_companion`);
  its characteristic polynomial is `λ² − ρ₁λ − ρ₂` (`ar2_charpoly`), so the AR(2) process is a
  stationary VAR(1) iff both roots lie inside the unit circle (`ar2_stable_iff`).
-/

namespace HM.DifferenceEquations

open Filter Topology Matrix MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- HM, p. 859: if every eigenvalue of `A` lies inside the unit circle, `I − A` is invertible
(one is not an eigenvalue). -/
theorem var_one_sub_isUnit (A : Matrix n n ℝ)
    (hA : ∀ μ : ℂ, (A.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) :
    IsUnit (1 - A) := by
  have hs := (Miao.RationalExpectations.isStableMatrix_iff_tendsto A).1
    ((Miao.RationalExpectations.isStableMatrix_iff_roots A).2 hA)
  refine Matrix.mulVec_injective_iff_isUnit.1 fun v w hvw => ?_
  set u := v - w
  have hu : A *ᵥ u = u := by
    have : (1 - A) *ᵥ u = 0 := by rw [mulVec_sub, hvw, sub_self]
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact this.symm
  have hpow : ∀ t : ℕ, (A ^ t) *ᵥ u = u := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← mulVec_mulVec, hu, ih]
  have hlim := hs u
  simp only [hpow] at hlim
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- HM, (16.11), p. 859: the stationary mean `µ = (I − A)⁻¹a` solves `µ = a + Aµ`. -/
theorem var_mean_fixed (A : Matrix n n ℝ) (a : n → ℝ)
    (hA : ∀ μ : ℂ, (A.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) :
    (1 - A)⁻¹ *ᵥ a = a + A *ᵥ ((1 - A)⁻¹ *ᵥ a) := by
  have hu := var_one_sub_isUnit A hA
  have h1 : (1 - A) *ᵥ ((1 - A)⁻¹ *ᵥ a) = a := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]
  rw [sub_mulVec, one_mulVec] at h1
  have := congrArg (· + A *ᵥ ((1 - A)⁻¹ *ᵥ a)) h1
  simp only [sub_add_cancel] at this
  exact this

/-- HM, (16.11): the stationary mean is the only fixed point of `m ↦ a + Am`. -/
theorem var_mean_unique (A : Matrix n n ℝ) (a : n → ℝ)
    (hA : ∀ μ : ℂ, (A.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) (m : n → ℝ)
    (hm : m = a + A *ᵥ m) : m = (1 - A)⁻¹ *ᵥ a := by
  have hu := var_one_sub_isUnit A hA
  have h1 : (1 - A) *ᵥ m = a := by
    rw [sub_mulVec, one_mulVec]
    nth_rewrite 1 [hm]
    abel
  rw [← h1, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]

/-- HM, (16.11): the mean recursion `m_t = a + Am_{t−1}` converges to `µ = (I − A)⁻¹a` from any
initial mean. -/
theorem var_mean_tendsto (A : Matrix n n ℝ) (a : n → ℝ)
    (hA : ∀ μ : ℂ, (A.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) (m : ℕ → n → ℝ)
    (hm : ∀ t, m (t + 1) = a + A *ᵥ m t) :
    Tendsto m atTop (𝓝 ((1 - A)⁻¹ *ᵥ a)) := by
  set μ₀ := (1 - A)⁻¹ *ᵥ a
  have hfix : μ₀ = a + A *ᵥ μ₀ := var_mean_fixed A a hA
  have hdev : ∀ t, m t - μ₀ = (A ^ t) *ᵥ (m 0 - μ₀) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hm t, pow_succ', ← mulVec_mulVec, ← ih, mulVec_sub]
      nth_rewrite 1 [hfix]
      abel
  have hs := (Miao.RationalExpectations.isStableMatrix_iff_tendsto A).1
    ((Miao.RationalExpectations.isStableMatrix_iff_roots A).2 hA) (m 0 - μ₀)
  have := hs.add_const μ₀
  rw [zero_add] at this
  refine this.congr fun t => ?_
  rw [← hdev, sub_add_cancel]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {k : Type*} [Fintype k] [DecidableEq k]

/-- **(16.11)** (HM, p. 859): the VAR(1) `Y_t = a + AY_{t−1} + Sη_t`, with every eigenvalue of
`A` inside the unit circle and `η` a martingale difference sequence with identity conditional
covariance (so `Σ_ε = SSᵀ`), is covariance stationary when `Y₀` has the stationary moments
`EY₀ = µ = (I − A)⁻¹a` and `E(Y₀ − µ)(Y₀ − µ)ᵀ = Γ₀`, the unique solution of
`Γ₀ = AΓ₀Aᵀ + SSᵀ`; then `E(Y_{t+j} − µ)(Y_t − µ)ᵀ = AʲΓ₀`. -/
theorem eq_16_11_covStationary {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    (A : Matrix n n ℝ) (a : n → ℝ) (S : Matrix n k ℝ) (Y : ℕ → Ω → n → ℝ)
    (η : ℕ → Ω → k → ℝ)
    (hA : ∀ μ : ℂ, (A.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1)
    (hrec : ∀ t ω, Y (t + 1) ω = a + A *ᵥ Y t ω + S *ᵥ η (t + 1) ω)
    (h0L : ∀ i, MemLp (fun ω => Y 0 ω i) 2 μ) (h0m : ∀ i, Measurable[ℱ 0] fun ω => Y 0 ω i)
    (hη : Miao.RationalExpectations.var_ShockMDS μ ℱ η)
    (hmean : Miao.RationalExpectations.var_mean μ (Y 0) = (1 - A)⁻¹ *ᵥ a)
    (hcov : Miao.RationalExpectations.var_mom μ (fun ω => Y 0 ω - (1 - A)⁻¹ *ᵥ a)
      (fun ω => Y 0 ω - (1 - A)⁻¹ *ᵥ a) = Miao.RationalExpectations.var_lyapSol A (S * Sᵀ)) :
    Miao.RationalExpectations.var_IsCovStationary μ Y ∧ ∀ t j,
      Miao.RationalExpectations.var_mom μ (fun ω => Y (t + j) ω - (1 - A)⁻¹ *ᵥ a)
        (fun ω => Y t ω - (1 - A)⁻¹ *ᵥ a) =
        A ^ j * Miao.RationalExpectations.var_lyapSol A (S * Sᵀ) := by
  set c := (1 - A)⁻¹ *ᵥ a
  have hfix : c = a + A *ᵥ c := var_mean_fixed A a hA
  set z : ℕ → Ω → n → ℝ := fun t ω => Y t ω - c
  have hmodel : Miao.RationalExpectations.var_Model n μ ℱ A S z η := by
    refine ⟨fun t ω => ?_, fun i => ?_, fun i => ?_, hη⟩
    · simp only [z]
      rw [hrec, mulVec_sub]
      nth_rewrite 1 [hfix]
      abel
    · exact (h0L i).sub (memLp_const (c i))
    · exact (h0m i).sub_const (c i)
  have hs := (Miao.RationalExpectations.isStableMatrix_iff_roots A).2 hA
  have hz0 : Miao.RationalExpectations.var_mean μ (z 0) = 0 := by
    funext i
    simp only [Miao.RationalExpectations.var_mean, z, Pi.sub_apply, Pi.zero_apply]
    rw [integral_sub ((h0L i).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    have := congrFun hmean i
    simp only [Miao.RationalExpectations.var_mean] at this
    rw [this, sub_self]
  obtain ⟨⟨hzL, m', Γ, hm', hΓ⟩, hauto⟩ :=
    Miao.RationalExpectations.var_stationary_of_initial hmodel hs hz0 hcov
  have hm0 : m' = 0 := (hm' 0).symm.trans hz0
  subst hm0
  refine ⟨⟨fun t i => ?_, c, Γ, fun t => ?_, fun t j => ?_⟩, hauto⟩
  · convert (hzL t i).add (memLp_const (c i)) using 1
    funext ω
    simp [z]
  · funext i
    have := congrFun (hm' t) i
    simp only [Miao.RationalExpectations.var_mean, z, Pi.sub_apply, Pi.zero_apply] at this ⊢
    rw [integral_sub ((hmodel.z_memLp t i).integrable one_le_two |>.add (integrable_const (c i))
      |>.congr (Filter.Eventually.of_forall fun ω => by simp [z])) (integrable_const _),
      integral_const, probReal_univ, one_smul] at this
    linarith
  · have := hΓ t j
    simpa [z] using this

/-! ### The AR(1) process -/

/-- HM, (16.12), p. 860: given `Y_t = y`, `Y_{t+1} = (1 − ρ)Ȳ + ρy + ε` with `ε ~ N(0, σ²)` is
normal with mean `(1 − ρ)Ȳ + ρy` and variance `σ²`. -/
theorem eq_16_12_cond_law (ρ Ybar y : ℝ) (σ2 : ℝ≥0) :
    (gaussianReal 0 σ2).map (fun e => (1 - ρ) * Ybar + ρ * y + e) =
      gaussianReal ((1 - ρ) * Ybar + ρ * y) σ2 := by
  have := gaussianReal_map_const_add (μ := 0) (v := σ2) ((1 - ρ) * Ybar + ρ * y)
  rw [zero_add] at this
  exact this

/-- HM, p. 860: `E(Y_{t+1} | Y_t = y) = (1 − ρ)Ȳ + ρy`. -/
theorem eq_16_12_cond_mean (ρ Ybar y : ℝ) (σ2 : ℝ≥0) :
    ∫ x, x ∂(gaussianReal 0 σ2).map (fun e => (1 - ρ) * Ybar + ρ * y + e) =
      (1 - ρ) * Ybar + ρ * y := by
  rw [eq_16_12_cond_law, integral_id_gaussianReal]

/-- HM, p. 860: `var(Y_{t+1} | Y_t = y) = σ²`. -/
theorem eq_16_12_cond_var (ρ Ybar y : ℝ) (σ2 : ℝ≥0) :
    Var[fun x => x; (gaussianReal 0 σ2).map (fun e => (1 - ρ) * Ybar + ρ * y + e)] = σ2 := by
  rw [eq_16_12_cond_law, variance_fun_id_gaussianReal]

/-- HM, (16.16), p. 864: for `|ρ| < 1`, `σ_Y² = σ²/(1 − ρ²)` is the unique solution of
`σ_Y² = ρ²σ_Y² + σ²`. -/
theorem eq_16_16 {ρ : ℝ} (hρ : |ρ| < 1) (σ2 v : ℝ) :
    v = ρ ^ 2 * v + σ2 ↔ v = σ2 / (1 - ρ ^ 2) := by
  have h : 0 < 1 - ρ ^ 2 := by
    have := abs_lt.1 hρ
    nlinarith
  rw [eq_div_iff h.ne']
  constructor <;> intro hv <;> linarith

/-- HM, (16.16), p. 864: `N(0, σ_Y²)` with `σ_Y² = σ²/(1 − ρ²)` is the stationary law of the
AR(1): if `Y ~ N(0, σ_Y²)` and `ε ~ N(0, σ²)` are independent then `ρY + ε ~ N(0, σ_Y²)`
(the law of `ρY + ε` is the convolution of the laws of `ρY` and `ε`). -/
theorem eq_16_16_stationary_law {ρ : ℝ} (hρ : |ρ| < 1) (σ2 : ℝ≥0) :
    let vY : ℝ≥0 := ⟨σ2 / (1 - ρ ^ 2), div_nonneg σ2.2 (by nlinarith [abs_lt.1 hρ])⟩
    (gaussianReal 0 vY).map (ρ * ·) ∗ gaussianReal 0 σ2 = gaussianReal 0 vY := by
  intro vY
  rw [gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, mul_zero, zero_add]
  congr 1
  ext
  change ρ ^ 2 * (σ2 / (1 - ρ ^ 2)) + σ2 = σ2 / (1 - ρ ^ 2)
  have := (eq_16_16 hρ σ2 (σ2 / (1 - ρ ^ 2))).2 rfl
  linarith

/-! ### The AR(2) process -/

/-- HM, (16.13), p. 860: with `X_t = Y_{t−1}`, the AR(2) `Y_{t+1} = ρ₁Y_t + ρ₂Y_{t−1} + ε_{t+1}`
is the VAR(1) `(Y_{t+1}, X_{t+1}) = A(Y_t, X_t) + (ε_{t+1}, 0)` with `A = [ρ₁ ρ₂; 1 0]`. -/
theorem eq_16_13_companion (ρ1 ρ2 : ℝ) (Y e : ℕ → ℝ)
    (h : ∀ t, Y (t + 2) = ρ1 * Y (t + 1) + ρ2 * Y t + e (t + 2)) (t : ℕ) :
    ![Y (t + 2), Y (t + 1)] = !![ρ1, ρ2; 1, 0] *ᵥ ![Y (t + 1), Y t] + ![e (t + 2), 0] := by
  ext i
  fin_cases i
  · simp [h t]
    ring
  · simp

/-- HM, p. 860: the characteristic polynomial of the companion matrix is `λ² − ρ₁λ − ρ₂`. -/
theorem ar2_charpoly (ρ1 ρ2 : ℝ) :
    (!![ρ1, ρ2; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ρ1 * Polynomial.X - Polynomial.C ρ2 := by
  rw [charpoly_fin_two, trace_fin_two, det_fin_two]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Fin.isValue, add_zero, mul_zero, zero_sub, mul_one,
    Polynomial.C_neg]
  ring

/-- HM, p. 860: the AR(2) process is a stable VAR(1) (every orbit of the companion matrix
converges to zero) iff both roots of `λ² − ρ₁λ − ρ₂` lie inside the unit circle. -/
theorem ar2_stable_iff (ρ1 ρ2 : ℝ) :
    (∀ v : Fin 2 → ℝ, Tendsto (fun t : ℕ => ((!![ρ1, ρ2; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ t)
      *ᵥ v) atTop (𝓝 0)) ↔
      ∀ μ : ℂ, μ ^ 2 - ρ1 * μ - ρ2 = 0 → ‖μ‖ < 1 := by
  rw [← Miao.RationalExpectations.isStableMatrix_iff_tendsto,
    Miao.RationalExpectations.isStableMatrix_iff_roots, ar2_charpoly]
  refine forall_congr' fun μ => ?_
  simp [Polynomial.IsRoot]

end HM.DifferenceEquations
