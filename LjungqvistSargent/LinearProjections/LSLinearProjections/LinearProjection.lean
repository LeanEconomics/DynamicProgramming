/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Group.Pi.Units

/-!
# Linear least-squares projections

Ljungqvist and Sargent, Appendix B, §B.1, pp. 1385–1386. `Y : Ω → ι → ℝ` is an `n`-vector and
`X : Ω → κ → ℝ` an `h`-vector of square-integrable random variables on a probability space, for
any finite index types `ι`, `κ`. `μ_Y = EY` is `lp_mean μ Y`, `Σ_yx = E(Y − μ_Y)(X − μ_X)′` is
`lp_cov μ Y X`, and the mean squared error `E trace{(Y − AX − a₀)(Y − AX − a₀)′}` of the affine
estimator `AX + a₀` is `lp_mse μ Y X A a₀`. Definition B.1.1 (`lp_IsLinearProjection`): `AX + a₀`
is the linear projection `Ê[Y | X]` if it minimises the mean squared error over all affine
functions of `X`. The candidate of (B.1.1) is `lp_proj μ Y X = μ_Y + Σ_yx Σ_xx⁻¹ (X − μ_X)`, with
coefficient `lp_coef μ Y X = Σ_yx Σ_xx⁻¹` and error `lp_err μ Y X = Y − lp_proj μ Y X`.

Throughout, `Σ_xx` is assumed invertible (`IsUnit (lp_cov μ X X)`); the book leaves this
unstated.

* Completing the square (proof of Theorem B.1.1): for every `A, a₀`, the mean squared error is the
  error of the candidate plus `E Σᵢ dᵢ²`, where `d = (Σ_yxΣ_xx⁻¹ − A)(X − μ_X) + (μ_Y − Aμ_X − a₀)`
  (`lp_mse_decomp`); `E Σᵢ dᵢ² = 0` forces `A = Σ_yxΣ_xx⁻¹` and `a₀ = μ_Y − Aμ_X`
  (`lp_gap_eq_zero`).
* Theorem B.1.1: `AX + a₀` is the linear projection iff `A = Σ_yxΣ_xx⁻¹` and
  `a₀ = μ_Y − Σ_yxΣ_xx⁻¹μ_X` (`theorem_B_1_1`), so it exists (`lp_isLinearProjection_proj`) and
  equals `μ_Y + Σ_yxΣ_xx⁻¹(X − μ_X)` at every outcome (`eq_B_1_1`).
* Theorem B.1.2: the normal equations `E[(Y − Ê[Y | X]) X′] = 0` and `E[Y − Ê[Y | X]] = 0`
  (`theorem_B_1_2`); the projection of the error on `X` is zero (`theorem_B_1_2_proj`).
* Theorem B.1.3 (orthogonality principle): `E[(Y − Ê[Y | X]) x′] = 0` with `x = X − EX`
  (`theorem_B_1_3`), from Theorem B.1.2; projecting on `x` and on `X` is the same
  (`lp_proj_centered`).
* Theorem B.1.4 (orthogonal regressors): if `E(Xᵢ − μᵢ)(Xⱼ − μⱼ) = 0` for `i ≠ j`, then
  `Ê[Y | x₁, …, x_h, 1] = Σᵢ Ê[Y | xᵢ, 1] − (h − 1)μ_Y` (`theorem_B_1_4`), and each
  `Ê[Y | xᵢ, 1]` is a linear projection on one regressor with nonzero variance
  (`lp_scalar_isUnit`, `theorem_B_1_4_summands`).
* An affine `Y = CX + c` is its own linear projection (`lp_isLinearProjection_of_affine`,
  `lp_proj_of_affine`).

Departures. Theorem B.1.1 needs `Σ_xx` invertible (assumed here). The proof of Theorem B.1.3 cites
a nonexistent "Theorem 21.3"; it follows from Theorem B.1.2. In Theorem B.1.4 the regressors run
to `x_h` and the constant is `(h − 1)μ_y`; the book writes `x_n` and `(n − 1)μ_y` with `n` the
dimension of `Y`.
-/

namespace LS.LinearProjections

open MeasureTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {ι κ : Type*}

/-- LS, §B.1, p. 1385: the mean vector `EY = μ_Y`. -/
noncomputable def lp_mean (μ : Measure Ω) (Y : Ω → ι → ℝ) : ι → ℝ :=
  fun i => ∫ ω, Y ω i ∂μ

/-- LS, §B.1, p. 1385: the covariance matrix `Σ_yx = E(Y − μ_Y)(X − μ_X)′`. -/
noncomputable def lp_cov (μ : Measure Ω) (Y : Ω → ι → ℝ) (X : Ω → κ → ℝ) : Matrix ι κ ℝ :=
  fun i j => ∫ ω, (Y ω i - lp_mean μ Y i) * (X ω j - lp_mean μ X j) ∂μ

/-- LS, Definition B.1.1, p. 1385: the mean squared error
`E trace{(Y − Ŷ)(Y − Ŷ)′}` of the affine estimator `Ŷ = AX + a₀`. -/
noncomputable def lp_mse [Fintype ι] [Fintype κ] (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (X : Ω → κ → ℝ) (A : Matrix ι κ ℝ) (a0 : ι → ℝ) : ℝ :=
  ∫ ω, trace (vecMulVec (Y ω - (A *ᵥ X ω + a0)) (Y ω - (A *ᵥ X ω + a0))) ∂μ

/-- LS, Definition B.1.1, p. 1385: `AX + a₀` is the linear projection `Ê[Y | X]` of `Y` on `X`
if it minimises the mean squared error over all affine functions `A′X + a₀′` of `X`. -/
def lp_IsLinearProjection [Fintype ι] [Fintype κ] (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (X : Ω → κ → ℝ) (A : Matrix ι κ ℝ) (a0 : ι → ℝ) : Prop :=
  ∀ (A' : Matrix ι κ ℝ) (a0' : ι → ℝ), lp_mse μ Y X A a0 ≤ lp_mse μ Y X A' a0'

/-- LS, (B.1.1), p. 1385: the coefficient `Σ_yx Σ_xx⁻¹`. -/
noncomputable def lp_coef [Fintype κ] [DecidableEq κ] (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (X : Ω → κ → ℝ) : Matrix ι κ ℝ :=
  lp_cov μ Y X * (lp_cov μ X X)⁻¹

/-- LS, (B.1.1), p. 1385: `μ_Y + Σ_yx Σ_xx⁻¹ (X − μ_X)`. -/
noncomputable def lp_proj [Fintype κ] [DecidableEq κ] (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (X : Ω → κ → ℝ) : Ω → ι → ℝ :=
  fun ω => lp_mean μ Y + lp_coef μ Y X *ᵥ (X ω - lp_mean μ X)

/-- LS, Theorem B.1.2, p. 1386: the projection error `Y − Ê[Y | X]`. -/
noncomputable def lp_err [Fintype κ] [DecidableEq κ] (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (X : Ω → κ → ℝ) : Ω → ι → ℝ :=
  fun ω => Y ω - lp_proj μ Y X ω

/-- The gap `(Σ_yxΣ_xx⁻¹ − A)(X − μ_X) + (μ_Y − Aμ_X − a₀)` between the candidate (B.1.1) and an
affine estimator `AX + a₀`. -/
noncomputable def lp_gap [Fintype κ] [DecidableEq κ] (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (X : Ω → κ → ℝ) (A : Matrix ι κ ℝ) (a0 : ι → ℝ) : Ω → ι → ℝ :=
  fun ω => (lp_coef μ Y X - A) *ᵥ (X ω - lp_mean μ X) + (lp_mean μ Y - A *ᵥ lp_mean μ X - a0)

/-- `trace(v v′) = Σᵢ vᵢ²`. -/
theorem lp_trace_outer [Fintype ι] (v : ι → ℝ) : trace (vecMulVec v v) = ∑ i, v i * v i := by
  simp [trace, vecMulVec_apply]

/-- Components of an affine function `BZ + c` of a square-integrable vector are square
integrable. -/
theorem lp_memLp_affine [Fintype κ] {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → κ → ℝ}
    (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ) (B : Matrix ι κ ℝ) (c : ι → ℝ) (i : ι) :
    MemLp (fun ω => (B *ᵥ Z ω) i + c i) 2 μ := by
  simp only [mulVec, dotProduct]
  exact (memLp_finsetSum _ (fun j _ => (hZ j).const_mul (B i j))).add (memLp_const _)

/-- `E[(BZ + c)ᵢ] = Σⱼ Bᵢⱼ EZⱼ + cᵢ` on a probability space. -/
theorem lp_integral_affine [Fintype κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → κ → ℝ} (hZ : ∀ j, Integrable (fun ω => Z ω j) μ) (B : Matrix ι κ ℝ) (c : ι → ℝ)
    (i : ι) : ∫ ω, ((B *ᵥ Z ω) i + c i) ∂μ = ∑ j, B i j * ∫ ω, Z ω j ∂μ + c i := by
  simp only [mulVec, dotProduct]
  rw [integral_add (integrable_finsetSum _ (fun j _ => (hZ j).const_mul (B i j)))
    (integrable_const _), integral_finsetSum _ (fun j _ => (hZ j).const_mul (B i j))]
  simp [integral_const_mul]

/-- `E[f (BZ + c)ᵢ] = Σⱼ Bᵢⱼ E[f Zⱼ] + cᵢ Ef` for square-integrable `f` and `Z`. -/
theorem lp_integral_mul_affine [Fintype κ] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    {Z : Ω → κ → ℝ} (hf : MemLp f 2 μ) (hZ : ∀ j, MemLp (fun ω => Z ω j) 2 μ)
    (B : Matrix ι κ ℝ) (c : ι → ℝ) (i : ι) :
    ∫ ω, f ω * ((B *ᵥ Z ω) i + c i) ∂μ =
      ∑ j, B i j * ∫ ω, f ω * Z ω j ∂μ + c i * ∫ ω, f ω ∂μ := by
  have h1 : ∀ j, Integrable (fun ω => f ω * Z ω j) μ := fun j => hf.integrable_mul (hZ j)
  have e : (fun ω => f ω * ((B *ᵥ Z ω) i + c i)) =
      fun ω => ∑ j, B i j * (f ω * Z ω j) + c i * f ω := by
    funext ω
    simp only [mulVec, dotProduct, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun j _ => by ring)
    · ring
  rw [e, integral_add (integrable_finsetSum _ (fun j _ => (h1 j).const_mul (B i j)))
    ((hf.integrable one_le_two).const_mul (c i)),
    integral_finsetSum _ (fun j _ => (h1 j).const_mul (B i j))]
  simp [integral_const_mul]

/-- The centred regressors `x = X − EX` are square integrable. -/
theorem lp_memLp_centered {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (j : κ) :
    MemLp (fun ω => (X ω - lp_mean μ X) j) 2 μ :=
  (hX j).sub (memLp_const _)

/-- `E x = 0` for `x = X − EX`. -/
theorem lp_integral_centered {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (j : κ) :
    ∫ ω, (X ω - lp_mean μ X) j ∂μ = 0 := by
  simp only [Pi.sub_apply]
  rw [integral_sub ((hX j).integrable one_le_two) (integrable_const _)]
  simp [lp_mean]

/-- `E[xₖ xⱼ] = (Σ_xx)ⱼₖ`. -/
theorem lp_integral_centered_mul (μ : Measure Ω) (X : Ω → κ → ℝ) (j k : κ) :
    ∫ ω, (X ω - lp_mean μ X) k * (X ω - lp_mean μ X) j ∂μ = lp_cov μ X X j k := by
  unfold lp_cov
  congr 1
  funext ω
  simp only [Pi.sub_apply]
  ring

/-- The components of the projection error: `eᵢ = (Yᵢ − μ_{Y,i}) − (Σ_yxΣ_xx⁻¹(X − μ_X))ᵢ`. -/
theorem lp_err_apply [Fintype κ] [DecidableEq κ] (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (X : Ω → κ → ℝ) (ω : Ω) (i : ι) :
    lp_err μ Y X ω i = (Y ω i - lp_mean μ Y i) -
      ((lp_coef μ Y X *ᵥ (X ω - lp_mean μ X)) i + (0 : ι → ℝ) i) := by
  simp only [lp_err, lp_proj, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, add_zero]
  ring

/-- The projection error is square integrable. -/
theorem lp_err_memLp [Fintype κ] [DecidableEq κ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ} (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (i : ι) :
    MemLp (fun ω => lp_err μ Y X ω i) 2 μ := by
  simp only [lp_err_apply]
  exact ((hY i).sub (memLp_const _)).sub (lp_memLp_affine (lp_memLp_centered hX) _ _ i)

/-- The projection error has mean zero: `E[Y − Ê[Y | X]] = 0`. -/
theorem lp_err_mean [Fintype κ] [DecidableEq κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ} (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (i : ι) :
    ∫ ω, lp_err μ Y X ω i ∂μ = 0 := by
  simp only [lp_err_apply]
  have hxc := lp_memLp_centered hX
  have h1 : Integrable (fun ω => Y ω i - lp_mean μ Y i) μ :=
    ((hY i).sub (memLp_const _)).integrable one_le_two
  rw [integral_sub h1 ((lp_memLp_affine hxc _ _ i).integrable one_le_two),
    lp_integral_affine (fun j => (hxc j).integrable one_le_two),
    integral_sub ((hY i).integrable one_le_two) (integrable_const _)]
  simp only [lp_integral_centered hX, mul_zero, Finset.sum_const_zero, Pi.zero_apply, add_zero]
  simp [lp_mean]

/-- The projection error is uncorrelated with the centred regressors when `Σ_xx` is
invertible: `E[eᵢ xₖ] = (Σ_yx − Σ_yxΣ_xx⁻¹Σ_xx)ᵢₖ = 0`. -/
theorem lp_err_cross [Fintype κ] [DecidableEq κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ} (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (hS : IsUnit (lp_cov μ X X)) (i : ι) (k : κ) :
    ∫ ω, lp_err μ Y X ω i * (X ω k - lp_mean μ X k) ∂μ = 0 := by
  have hxc := lp_memLp_centered hX
  have e : (fun ω => lp_err μ Y X ω i * (X ω k - lp_mean μ X k)) = fun ω =>
      (Y ω i - lp_mean μ Y i) * (X ω k - lp_mean μ X k) - (X ω - lp_mean μ X) k *
        ((lp_coef μ Y X *ᵥ (X ω - lp_mean μ X)) i + (0 : ι → ℝ) i) := by
    funext ω
    rw [lp_err_apply]
    simp only [Pi.sub_apply]
    ring
  have h1 : Integrable (fun ω => (Y ω i - lp_mean μ Y i) * (X ω k - lp_mean μ X k)) μ :=
    ((hY i).sub (memLp_const _)).integrable_mul (hxc k)
  have h2 : Integrable (fun ω => (X ω - lp_mean μ X) k *
      ((lp_coef μ Y X *ᵥ (X ω - lp_mean μ X)) i + (0 : ι → ℝ) i)) μ :=
    (hxc k).integrable_mul (lp_memLp_affine hxc _ _ i)
  rw [e, integral_sub h1 h2,
    lp_integral_mul_affine (hxc k) hxc]
  simp only [lp_integral_centered_mul, Pi.zero_apply, zero_mul, add_zero]
  have hG : lp_coef μ Y X * lp_cov μ X X = lp_cov μ Y X :=
    nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hS)
  have := congrFun (congrFun hG i) k
  rw [mul_apply] at this
  rw [this]
  simp [lp_cov]

/-- The decomposition `Y − (AX + a₀) = (Y − Ê[Y | X]) + d`, with `d` the gap. -/
theorem lp_err_add_gap [Fintype κ] [DecidableEq κ] (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (X : Ω → κ → ℝ) (A : Matrix ι κ ℝ) (a0 : ι → ℝ) (ω : Ω) :
    Y ω - (A *ᵥ X ω + a0) = lp_err μ Y X ω + lp_gap μ Y X A a0 ω := by
  simp only [lp_err, lp_proj, lp_gap, sub_mulVec, mulVec_sub]
  abel

/-- The candidate (B.1.1) as an affine function: `Σ_yxΣ_xx⁻¹X + (μ_Y − Σ_yxΣ_xx⁻¹μ_X)`. -/
theorem lp_proj_affine [Fintype κ] [DecidableEq κ] (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (X : Ω → κ → ℝ) (ω : Ω) :
    lp_coef μ Y X *ᵥ X ω + (lp_mean μ Y - lp_coef μ Y X *ᵥ lp_mean μ X) = lp_proj μ Y X ω := by
  simp only [lp_proj, mulVec_sub]
  abel

/-- LS, proof of Theorem B.1.1, p. 1386 (completing the square): for every affine estimator,
`E trace{(Y − AX − a₀)(Y − AX − a₀)′}` is the error of the candidate (B.1.1) plus `E Σᵢ dᵢ²`. -/
theorem lp_mse_decomp [Fintype ι] [Fintype κ] [DecidableEq κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ}
    (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ)
    (hS : IsUnit (lp_cov μ X X)) (A : Matrix ι κ ℝ) (a0 : ι → ℝ) :
    lp_mse μ Y X A a0 = lp_mse μ Y X (lp_coef μ Y X) (lp_mean μ Y - lp_coef μ Y X *ᵥ lp_mean μ X)
      + ∫ ω, ∑ i, lp_gap μ Y X A a0 ω i * lp_gap μ Y X A a0 ω i ∂μ := by
  have hxc := lp_memLp_centered hX
  have he := lp_err_memLp hY hX
  have hd : ∀ i, MemLp (fun ω => lp_gap μ Y X A a0 ω i) 2 μ :=
    fun i => lp_memLp_affine hxc _ _ i
  have hed : ∀ i, ∫ ω, lp_err μ Y X ω i * lp_gap μ Y X A a0 ω i ∂μ = 0 := by
    intro i
    simp only [lp_gap, Pi.add_apply]
    rw [lp_integral_mul_affine (he i) hxc]
    simp [lp_err_cross hY hX hS, lp_err_mean hY hX]
  have hcand : lp_mse μ Y X (lp_coef μ Y X) (lp_mean μ Y - lp_coef μ Y X *ᵥ lp_mean μ X) =
      ∫ ω, ∑ i, lp_err μ Y X ω i * lp_err μ Y X ω i ∂μ := by
    unfold lp_mse
    simp only [lp_proj_affine, lp_trace_outer]
    rfl
  rw [hcand]
  unfold lp_mse
  simp only [lp_trace_outer, lp_err_add_gap μ Y X A a0]
  have e : (fun ω => ∑ i, (lp_err μ Y X ω + lp_gap μ Y X A a0 ω) i *
      (lp_err μ Y X ω + lp_gap μ Y X A a0 ω) i) = fun ω =>
      (∑ i, lp_err μ Y X ω i * lp_err μ Y X ω i +
        ∑ i, lp_gap μ Y X A a0 ω i * lp_gap μ Y X A a0 ω i) +
        ∑ i, 2 * (lp_err μ Y X ω i * lp_gap μ Y X A a0 ω i) := by
    funext ω
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hee : Integrable (fun ω => ∑ i, lp_err μ Y X ω i * lp_err μ Y X ω i) μ :=
    integrable_finsetSum _ (fun i _ => (he i).integrable_mul (he i))
  have hdd : Integrable (fun ω => ∑ i, lp_gap μ Y X A a0 ω i * lp_gap μ Y X A a0 ω i) μ :=
    integrable_finsetSum _ (fun i _ => (hd i).integrable_mul (hd i))
  have hed' : ∀ i, Integrable (fun ω => 2 * (lp_err μ Y X ω i * lp_gap μ Y X A a0 ω i)) μ :=
    fun i => ((he i).integrable_mul (hd i)).const_mul 2
  have hsum : Integrable (fun ω => ∑ i, lp_err μ Y X ω i * lp_err μ Y X ω i +
      ∑ i, lp_gap μ Y X A a0 ω i * lp_gap μ Y X A a0 ω i) μ := hee.add hdd
  rw [e, integral_add hsum (integrable_finsetSum _ (fun i _ => hed' i)),
    integral_add hee hdd, integral_finsetSum _ (fun i _ => hed' i)]
  simp only [integral_const_mul, hed, mul_zero, Finset.sum_const_zero, add_zero]

/-- LS, proof of Theorem B.1.1, p. 1386: if `E Σᵢ dᵢ² = 0` then `A = Σ_yxΣ_xx⁻¹` and
`a₀ = μ_Y − Aμ_X` (here `Σ_xx` invertible is used: `d = 0` a.s. gives
`(Σ_yxΣ_xx⁻¹ − A)Σ_xx = 0`). -/
theorem lp_gap_eq_zero [Fintype ι] [Fintype κ] [DecidableEq κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (hS : IsUnit (lp_cov μ X X)) (A : Matrix ι κ ℝ)
    (a0 : ι → ℝ) (h : ∫ ω, ∑ i, lp_gap μ Y X A a0 ω i * lp_gap μ Y X A a0 ω i ∂μ = 0) :
    lp_coef μ Y X - A = 0 ∧ lp_mean μ Y - A *ᵥ lp_mean μ X - a0 = 0 := by
  have hxc := lp_memLp_centered hX
  have hd : ∀ i, MemLp (fun ω => lp_gap μ Y X A a0 ω i) 2 μ :=
    fun i => lp_memLp_affine hxc _ _ i
  have hint : Integrable (fun ω => ∑ i, lp_gap μ Y X A a0 ω i * lp_gap μ Y X A a0 ω i) μ :=
    integrable_finsetSum _ (fun i _ => (hd i).integrable_mul (hd i))
  have hnn : 0 ≤ fun ω => ∑ i, lp_gap μ Y X A a0 ω i * lp_gap μ Y X A a0 ω i :=
    fun ω => Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp h
  have hzero : ∀ i, ∀ᵐ ω ∂μ, lp_gap μ Y X A a0 ω i = 0 := by
    intro i
    filter_upwards [hae] with ω hω
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_self_nonneg (lp_gap μ Y X A a0 ω i))).mp hω i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp this
  have hc : lp_mean μ Y - A *ᵥ lp_mean μ X - a0 = 0 := by
    funext i
    have h1 : ∫ ω, lp_gap μ Y X A a0 ω i ∂μ = 0 := integral_eq_zero_of_ae (hzero i)
    simp only [lp_gap, Pi.add_apply] at h1
    rw [lp_integral_affine (fun j => (hxc j).integrable one_le_two)] at h1
    simp only [lp_integral_centered hX, mul_zero, Finset.sum_const_zero, zero_add] at h1
    exact h1
  refine ⟨?_, hc⟩
  have hB : (lp_coef μ Y X - A) * lp_cov μ X X = 0 := by
    ext i k
    have h1 : ∫ ω, (X ω - lp_mean μ X) k * lp_gap μ Y X A a0 ω i ∂μ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hzero i] with ω hω
      simp [hω]
    simp only [lp_gap, Pi.add_apply] at h1
    rw [lp_integral_mul_affine (hxc k) hxc] at h1
    simp only [lp_integral_centered_mul, lp_integral_centered hX, mul_zero, add_zero] at h1
    rw [mul_apply]
    simpa using h1
  have := congrArg (· * (lp_cov μ X X)⁻¹) hB
  simpa [mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hS)] using this

/-- `E Σᵢ dᵢ² ≥ 0`. -/
theorem lp_gap_sq_nonneg [Fintype ι] [Fintype κ] [DecidableEq κ] (μ : Measure Ω)
    (Y : Ω → ι → ℝ) (X : Ω → κ → ℝ) (A : Matrix ι κ ℝ) (a0 : ι → ℝ) :
    0 ≤ ∫ ω, ∑ i, lp_gap μ Y X A a0 ω i * lp_gap μ Y X A a0 ω i ∂μ :=
  integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

/-- **Theorem B.1.1** (LS, p. 1385), with `Σ_xx` invertible: `AX + a₀` is the linear projection
`Ê[Y | X]` (Definition B.1.1) if and only if `A = Σ_yxΣ_xx⁻¹` and `a₀ = μ_Y − Σ_yxΣ_xx⁻¹μ_X`;
so the linear projection exists and is unique. -/
theorem theorem_B_1_1 [Fintype ι] [Fintype κ] [DecidableEq κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ}
    (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ)
    (hS : IsUnit (lp_cov μ X X)) (A : Matrix ι κ ℝ) (a0 : ι → ℝ) :
    lp_IsLinearProjection μ Y X A a0 ↔
      A = lp_coef μ Y X ∧ a0 = lp_mean μ Y - lp_coef μ Y X *ᵥ lp_mean μ X := by
  constructor
  · intro h
    have h1 := h (lp_coef μ Y X) (lp_mean μ Y - lp_coef μ Y X *ᵥ lp_mean μ X)
    rw [lp_mse_decomp hY hX hS A a0] at h1
    have hnn := lp_gap_sq_nonneg μ Y X A a0
    obtain ⟨hA, hc⟩ := lp_gap_eq_zero hX hS A a0 (by linarith)
    have hA' : A = lp_coef μ Y X := (sub_eq_zero.mp hA).symm
    refine ⟨hA', ?_⟩
    rw [hA'] at hc
    exact (sub_eq_zero.mp hc).symm
  · rintro ⟨rfl, rfl⟩ A' a0'
    rw [lp_mse_decomp hY hX hS A' a0']
    have hnn := lp_gap_sq_nonneg μ Y X A' a0'
    linarith

/-- LS, Theorem B.1.1, p. 1385: the linear projection exists; it is (B.1.1). -/
theorem lp_isLinearProjection_proj [Fintype ι] [Fintype κ] [DecidableEq κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ}
    (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ)
    (hS : IsUnit (lp_cov μ X X)) :
    lp_IsLinearProjection μ Y X (lp_coef μ Y X) (lp_mean μ Y - lp_coef μ Y X *ᵥ lp_mean μ X) :=
  (theorem_B_1_1 hY hX hS _ _).mpr ⟨rfl, rfl⟩

/-- LS, (B.1.1), p. 1385: `Ê[Y | X] = μ_Y + Σ_yxΣ_xx⁻¹(X − μ_X)` at every outcome. -/
theorem eq_B_1_1 [Fintype ι] [Fintype κ] [DecidableEq κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ}
    (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ)
    (hS : IsUnit (lp_cov μ X X)) (A : Matrix ι κ ℝ) (a0 : ι → ℝ)
    (h : lp_IsLinearProjection μ Y X A a0) (ω : Ω) :
    A *ᵥ X ω + a0 = lp_mean μ Y + lp_coef μ Y X *ᵥ (X ω - lp_mean μ X) := by
  obtain ⟨rfl, rfl⟩ := (theorem_B_1_1 hY hX hS A a0).mp h
  exact lp_proj_affine μ Y X ω

/-- **Theorem B.1.2** (LS, p. 1386): the normal equations. The projection errors are orthogonal
to each variable in `X`, `E[(Y − Ê[Y | X]) X′] = 0`, and to the constant,
`E[Y − Ê[Y | X]] = 0`. -/
theorem theorem_B_1_2 [Fintype κ] [DecidableEq κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ} (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (hS : IsUnit (lp_cov μ X X)) (i : ι) (k : κ) :
    ∫ ω, lp_err μ Y X ω i * X ω k ∂μ = 0 ∧ ∫ ω, lp_err μ Y X ω i ∂μ = 0 := by
  have he := lp_err_memLp hY hX i
  have hm := lp_err_mean hY hX i
  refine ⟨?_, hm⟩
  have e : (fun ω => lp_err μ Y X ω i * X ω k) = fun ω =>
      lp_err μ Y X ω i * (X ω k - lp_mean μ X k) + lp_mean μ X k * lp_err μ Y X ω i := by
    funext ω; ring
  have h1 : Integrable (fun ω => lp_err μ Y X ω i * (X ω k - lp_mean μ X k)) μ :=
    he.integrable_mul (lp_memLp_centered hX k)
  rw [e, integral_add h1 ((he.integrable one_le_two).const_mul _), integral_const_mul, hm,
    lp_err_cross hY hX hS i k]
  simp

/-- LS, Theorem B.1.2, p. 1386, as printed: `Ê[Y − Ê[Y | X] | X] = 0`. The linear projection of
the error on `X` is zero: its formula (B.1.1) vanishes, and the zero function is the linear
projection of the error. -/
theorem theorem_B_1_2_proj [Fintype ι] [Fintype κ] [DecidableEq κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ}
    (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ)
    (hS : IsUnit (lp_cov μ X X)) :
    lp_proj μ (lp_err μ Y X) X = 0 ∧ lp_IsLinearProjection μ (lp_err μ Y X) X 0 0 := by
  have hm : lp_mean μ (lp_err μ Y X) = 0 := funext (lp_err_mean hY hX)
  have hc : lp_cov μ (lp_err μ Y X) X = 0 := by
    ext i k
    simp only [lp_cov, hm, Pi.zero_apply, sub_zero]
    exact lp_err_cross hY hX hS i k
  have hcoef : lp_coef μ (lp_err μ Y X) X = 0 := by
    simp [lp_coef, hc]
  refine ⟨?_, ?_⟩
  · funext ω
    simp [lp_proj, hcoef, hm]
  · refine (theorem_B_1_1 (lp_err_memLp hY hX) hX hS 0 0).mpr ⟨hcoef.symm, ?_⟩
    simp [hm, hcoef]

/-- **Theorem B.1.3** (LS, p. 1386, orthogonality principle): `E[(Y − Ê[Y | x]) x′] = 0` with
`x = X − EX`. The book's proof cites a "Theorem 21.3"; it follows from Theorem B.1.2. -/
theorem theorem_B_1_3 [Fintype κ] [DecidableEq κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ} (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ)
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (hS : IsUnit (lp_cov μ X X)) (i : ι) (k : κ) :
    ∫ ω, lp_err μ Y X ω i * (X ω k - lp_mean μ X k) ∂μ = 0 := by
  obtain ⟨h1, h2⟩ := theorem_B_1_2 hY hX hS i k
  have he := lp_err_memLp hY hX i
  have e : (fun ω => lp_err μ Y X ω i * (X ω k - lp_mean μ X k)) = fun ω =>
      lp_err μ Y X ω i * X ω k - lp_mean μ X k * lp_err μ Y X ω i := by
    funext ω; ring
  have h3 : Integrable (fun ω => lp_err μ Y X ω i * X ω k) μ := he.integrable_mul (hX k)
  rw [e, integral_sub h3 ((he.integrable one_le_two).const_mul _), integral_const_mul, h1, h2]
  simp

/-- LS, §B.1, p. 1385: `Ê[Y | x, 1] = Ê[Y | X]`: projecting on the centred `x = X − EX` (with a
constant) gives the same function as projecting on `X`. -/
theorem lp_proj_centered [Fintype κ] [DecidableEq κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Ω → ι → ℝ) {X : Ω → κ → ℝ} (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) :
    lp_proj μ Y (fun ω => X ω - lp_mean μ X) = lp_proj μ Y X := by
  have hm : lp_mean μ (fun ω => X ω - lp_mean μ X) = 0 := funext (lp_integral_centered hX)
  have hcY : lp_cov μ Y (fun ω => X ω - lp_mean μ X) = lp_cov μ Y X := by
    ext i j
    simp only [lp_cov, hm, Pi.zero_apply, sub_zero, Pi.sub_apply]
  have hcX : lp_cov μ (fun ω => X ω - lp_mean μ X) (fun ω => X ω - lp_mean μ X) =
      lp_cov μ X X := by
    ext i j
    simp only [lp_cov, hm, Pi.zero_apply, sub_zero, Pi.sub_apply]
  funext ω
  simp only [lp_proj, lp_coef, hcY, hcX, hm, sub_zero]

/-- The covariance matrix of orthogonal regressors is diagonal:
`Σ_xx = diag(σ₁₁, …, σ_hh)`. -/
theorem lp_cov_diagonal [DecidableEq κ] (μ : Measure Ω) (X : Ω → κ → ℝ)
    (hdiag : ∀ j k, j ≠ k → lp_cov μ X X j k = 0) :
    lp_cov μ X X = diagonal (fun k => lp_cov μ X X k k) := by
  ext j k
  by_cases h : j = k
  · subst h; simp
  · simp [diagonal_apply_ne _ h, hdiag j k h]

/-- **Theorem B.1.4** (LS, p. 1386, orthogonal regressors), corrected: if
`E(Xᵢ − μᵢ)(Xⱼ − μⱼ) = 0` for `i ≠ j`, then
`Ê[Y | x₁, …, x_h, 1] = Ê[Y | x₁, 1] + ⋯ + Ê[Y | x_h, 1] − (h − 1)μ_Y`, with `h` the number of
regressors (the book writes `x_n` and `(n − 1)μ_y`, `n` the dimension of `Y`), and `Σ_xx`
invertible (all `σₖₖ ≠ 0`). Each `Ê[Y | xₖ, 1]` is (B.1.1) for the single regressor `Xₖ`. -/
theorem theorem_B_1_4 [Fintype κ] [DecidableEq κ] (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (X : Ω → κ → ℝ) (hdiag : ∀ j k, j ≠ k → lp_cov μ X X j k = 0)
    (hS : IsUnit (lp_cov μ X X)) (ω : Ω) :
    lp_proj μ Y X ω = ∑ k, lp_proj μ Y (fun ω (_ : Unit) => X ω k) ω -
      ((Fintype.card κ : ℝ) - 1) • lp_mean μ Y := by
  obtain ⟨σ, hD⟩ : ∃ σ, lp_cov μ X X = diagonal σ := ⟨_, lp_cov_diagonal μ X hdiag⟩
  have hk : ∀ k, lp_cov μ (fun ω (_ : Unit) => X ω k) (fun ω (_ : Unit) => X ω k) =
      diagonal (fun _ => σ k) := by
    intro k; ext ⟨⟩ ⟨⟩
    rw [diagonal_apply_eq, ← diagonal_apply_eq σ k, ← hD]
    rfl
  have hyk : ∀ k, lp_cov μ Y (fun ω (_ : Unit) => X ω k) = of fun i _ => lp_cov μ Y X i k :=
    fun k => rfl
  have hmk : ∀ k, lp_mean μ (fun ω (_ : Unit) => X ω k) = fun _ => lp_mean μ X k :=
    fun k => rfl
  rw [hD, isUnit_diagonal, Pi.isUnit_iff] at hS
  have hσ : ∀ k, σ k ≠ 0 := fun k => (hS k).ne_zero
  have hinv : (diagonal σ)⁻¹ = diagonal (fun k => (σ k)⁻¹) := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hσ a)
  have hinvU : ∀ k, (diagonal (fun _ : Unit => σ k))⁻¹ = diagonal (fun _ => (σ k)⁻¹) := by
    intro k
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hσ k)
  funext i
  simp only [lp_proj, lp_coef, hD, hk, hyk, hmk, hinv, hinvU,
    mul_diagonal, mulVec, dotProduct, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.natCast_apply, of_apply, Fintype.card_unit,
    Nat.cast_one, one_mul]
  ring

/-- LS, Theorem B.1.4, p. 1386: with orthogonal regressors and `Σ_xx` invertible, each regressor
has nonzero variance, so each `Ê[Y | xₖ, 1]` is a linear projection in the sense of
Definition B.1.1 (Theorem B.1.1 with one regressor). -/
theorem lp_scalar_isUnit [Fintype κ] [DecidableEq κ] (μ : Measure Ω) (X : Ω → κ → ℝ)
    (hdiag : ∀ j k, j ≠ k → lp_cov μ X X j k = 0) (hS : IsUnit (lp_cov μ X X)) (k : κ) :
    IsUnit (lp_cov μ (fun ω (_ : Unit) => X ω k) (fun ω (_ : Unit) => X ω k)) := by
  rw [lp_cov_diagonal μ X hdiag, isUnit_diagonal, Pi.isUnit_iff] at hS
  have hk : lp_cov μ (fun ω (_ : Unit) => X ω k) (fun ω (_ : Unit) => X ω k) =
      diagonal (fun _ => lp_cov μ X X k k) := by
    ext ⟨⟩ ⟨⟩; simp only [diagonal_apply_eq]; rfl
  rw [hk, isUnit_diagonal, Pi.isUnit_iff]
  exact fun _ => hS k

/-- LS, Theorem B.1.4, p. 1386: under its hypotheses and `Σ_xx` invertible, every summand
`Ê[Y | xₖ, 1]` of (B.1.2) is the linear projection of `Y` on `Xₖ` (Definition B.1.1). -/
theorem theorem_B_1_4_summands [Fintype ι] [Fintype κ] [DecidableEq κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ}
    (hY : ∀ i, MemLp (fun ω => Y ω i) 2 μ) (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ)
    (hdiag : ∀ j k, j ≠ k → lp_cov μ X X j k = 0) (hS : IsUnit (lp_cov μ X X)) (k : κ) :
    lp_IsLinearProjection μ Y (fun ω (_ : Unit) => X ω k)
      (lp_coef μ Y (fun ω (_ : Unit) => X ω k))
      (lp_mean μ Y - lp_coef μ Y (fun ω (_ : Unit) => X ω k) *ᵥ
        lp_mean μ (fun ω (_ : Unit) => X ω k)) :=
  lp_isLinearProjection_proj hY (fun _ => hX k) (lp_scalar_isUnit μ X hdiag hS k)

/-- LS, Definition B.1.1, p. 1385: if `Y = CX + c` is itself affine in `X`, then `CX + c` has zero
mean squared error and is the linear projection of `Y` on `X`. -/
theorem lp_isLinearProjection_of_affine [Fintype ι] [Fintype κ] (μ : Measure Ω)
    (Y : Ω → ι → ℝ) (X : Ω → κ → ℝ) (C : Matrix ι κ ℝ) (c : ι → ℝ)
    (hY : ∀ ω, Y ω = C *ᵥ X ω + c) : lp_IsLinearProjection μ Y X C c := by
  intro A' a0'
  have h0 : lp_mse μ Y X C c = 0 := by
    unfold lp_mse
    simp [hY]
  rw [h0]
  unfold lp_mse
  exact integral_nonneg (fun _ => by
    rw [lp_trace_outer]
    exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

/-- LS, Theorem B.1.1, p. 1385: with `Σ_xx` invertible, the projection of an affine function
`Y = CX + c` of `X` has coefficient `Σ_yxΣ_xx⁻¹ = C` and reproduces `Y`. -/
theorem lp_proj_of_affine [Finite ι] [Fintype κ] [DecidableEq κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ι → ℝ} {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (hS : IsUnit (lp_cov μ X X)) (C : Matrix ι κ ℝ)
    (c : ι → ℝ) (hY : ∀ ω, Y ω = C *ᵥ X ω + c) :
    lp_coef μ Y X = C ∧ lp_proj μ Y X = Y := by
  have : Fintype ι := Fintype.ofFinite ι
  have hY2 : ∀ i, MemLp (fun ω => Y ω i) 2 μ := by
    intro i
    simp only [hY, Pi.add_apply]
    exact lp_memLp_affine hX C c i
  obtain ⟨hC, hc⟩ := (theorem_B_1_1 hY2 hX hS C c).mp
    (lp_isLinearProjection_of_affine μ Y X C c hY)
  refine ⟨hC.symm, ?_⟩
  funext ω
  rw [← lp_proj_affine, ← hC, hY ω]
  congr 1
  rw [hc, hC]

end LS.LinearProjections
