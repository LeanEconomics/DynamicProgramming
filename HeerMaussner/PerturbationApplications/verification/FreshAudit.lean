import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.Trace
import RationalExpectations.VARMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Algebra.Field.GeomSum
import RationalExpectations.LinearSystems
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import AKMMRealBusinessCycles.Spectral
import AKMMRealBusinessCycles.Gains
import RationalExpectations.DeterministicBasics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Probability.StrongLaw
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import HMDifferenceEquations.Filters
import Mathlib.Tactic.NormNum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import AKMMNominalFrictions.Environment
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytic second moments and unconditional means

HM, §4.2.1–§4.2.2, pp. 156–159. The first-order solution of the canonical DSGE model is the
VAR(1) process (4.3) `w̄_{t+1} = H w̄_t + ν_{t+1}` in the stacked state `w̄ = [x − x; z]`, with
the block matrix `H = [Hxx Hzx; 0 R]` and the shock vector `ν = [0; Ωε]` of (4.1)–(4.2).

* `eq_4_1`, `eq_4_2`, `eq_4_3`: the shock vector, its covariance `[0 0; 0 ΩΩᵀ]` and the stacked
  VAR form of the solution.
* `eq_4_5`: the covariance matrix of a covariance-stationary solution is the unique solution of
  the discrete Lyapunov equation `Γ₀ = HΓ₀Hᵀ + Σν` (Miao's VAR moment theory); `eq_4_6`: its vec
  form `(I − H ⊗ H) vec Γ₀ = vec Σν`, and `eq_4_6_isUnit`: `I − H ⊗ H` is invertible when the
  eigenvalues of `H` lie inside the unit circle.
* `mom_mulVec`, `eq_4_7`, `eq_4_8`, `eq_4_8_neg`, `eq_4_8_rescaled`: the moments of
  `s̄ = M w̄` (and of the relative deviations `ŝ = DM w̄`), `Γ_k = M H^k Γ₀ Mᵀ`, `Γ_{−k} = Γ_kᵀ`.
* `fn_13_sigma_z`: footnote 13 (p. 177), `σ_z = σ_ε/√(1 − ρ²)`.
* `eq_4_10_trace`, `eq_4_10`, `eq_4_10_pruned`, `eq_4_11`: the unconditional means of the
  second-order solution. The book uses the first-order covariance `Γ₀` in (4.10); the identity
  is exact with `Γ₀` the second-moment matrix `E w̄w̄ᵀ` of the variable that enters the
  quadratic term, so it is exact for the pruned system (4.24c), whose quadratic term is in the
  first-order component (`eq_4_10_pruned`).
-/

namespace HM.PerturbationApplications

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- HM, (4.3), p. 156: the transition matrix `H^w_w = [Hxx Hzx; 0 R]` of the stacked state. -/
def hwMat (Hxx : Matrix ι ι ℝ) (Hzx : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks Hxx Hzx 0 R

/-- HM, (4.1), p. 156: the loading of the innovations on the stacked state, `[0; Ω]`. -/
def nuLoad (Om : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) κ ℝ := fromRows 0 Om

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- HM, (4.1), p. 156: the driving force `ν_{t+1} = [0; Ωε_{t+1}]`. -/
theorem eq_4_1 (Om : Matrix κ κ ℝ) (e : κ → ℝ) :
    (nuLoad (ι := ι) Om) *ᵥ e = Sum.elim (0 : ι → ℝ) (Om *ᵥ e) := by
  ext i
  rcases i with i | i <;> simp [nuLoad, mulVec, dotProduct, fromRows_apply_inl, fromRows_apply_inr]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- HM, (4.2), p. 156: with `E εεᵀ = I`, the covariance of `ν` is `[0 0; 0 ΩΩᵀ]`. -/
theorem eq_4_2 (Om : Matrix κ κ ℝ) :
    nuLoad (ι := ι) Om * (nuLoad (ι := ι) Om)ᵀ = fromBlocks 0 0 0 (Om * Omᵀ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [nuLoad, mul_apply, fromRows_apply_inl, fromRows_apply_inr, fromBlocks]

omit [DecidableEq ι] [DecidableEq κ] in
/-- HM, (4.3), p. 156: if `x_{t+1} − x = Hxx(x_t − x) + Hzx z_t` and `z_{t+1} = Rz_t + Ωε_{t+1}`,
then the stacked `w̄_t = [x_t − x; z_t]` follows `w̄_{t+1} = H^w_w w̄_t + ν_{t+1}`. -/
theorem eq_4_3 (Hxx : Matrix ι ι ℝ) (Hzx : Matrix ι κ ℝ) (R Om : Matrix κ κ ℝ)
    (x0 x1 : ι → ℝ) (z0 z1 e : κ → ℝ) (hx : x1 = Hxx *ᵥ x0 + Hzx *ᵥ z0)
    (hz : z1 = R *ᵥ z0 + Om *ᵥ e) :
    Sum.elim x1 z1 = hwMat Hxx Hzx R *ᵥ Sum.elim x0 z0 + nuLoad Om *ᵥ e := by
  rw [hwMat, fromBlocks_mulVec, eq_4_1]
  ext i
  rcases i with i | i <;> simp [hx, hz]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- HM, (4.5), p. 157: if the first-order solution `w̄_{t+1} = Hw̄_t + ν_{t+1}` (with the
innovations of (4.1)) is covariance stationary and the eigenvalues of `H` lie inside the unit
circle, its covariance matrix `Γ₀ = E w̄_tw̄_tᵀ` solves the Lyapunov equation
`Γ₀ = HΓ₀Hᵀ + Σν`, `Σν = [0 0; 0 ΩΩᵀ]`, and is its only solution. -/
theorem eq_4_5 {H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} {Om : Matrix κ κ ℝ}
    {w : ℕ → Ω → ι ⊕ κ → ℝ} {e : ℕ → Ω → κ → ℝ}
    (h : Miao.RationalExpectations.var_Model (ι ⊕ κ) μ ℱ H (nuLoad Om) w e)
    (hH : Miao.RationalExpectations.IsStableMatrix (H.map Complex.ofRealHom))
    (hs : Miao.RationalExpectations.var_IsCovStationary μ w) (t : ℕ) :
    let Γ0 := Miao.RationalExpectations.var_mom μ (w t) (w t)
    Γ0 = H * Γ0 * Hᵀ + fromBlocks 0 0 0 (Om * Omᵀ) ∧
      ∀ C : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ, C = H * C * Hᵀ + fromBlocks 0 0 0 (Om * Omᵀ) → C = Γ0 := by
  intro Γ0
  obtain ⟨Γ, -, hΓ, h0, -⟩ := Miao.RationalExpectations.var_stationary_moments h hH hs
  have hG : Γ0 = Miao.RationalExpectations.var_lyapSol H (nuLoad Om * (nuLoad Om)ᵀ) := by
    rw [← h0, ← hΓ t 0, Nat.add_zero]
  rw [← eq_4_2]
  refine ⟨?_, fun C hC => ?_⟩
  · rw [hG]
    exact (Miao.RationalExpectations.lyap_fixed H hH _).symm
  · rw [hG]
    exact Miao.RationalExpectations.lyap_unique H hH _ C hC.symm

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- HM, (4.6), p. 157: by the vec rule (12.21c), `Γ` solves the Lyapunov equation
`Γ = HΓHᵀ + Σ` iff `(I − H ⊗ H) vec Γ = vec Σ`. -/
theorem eq_4_6 {n : Type*} [Fintype n] [DecidableEq n] (H Γ Sg : Matrix n n ℝ) :
    (1 - H ⊗ₖ H) *ᵥ vec Γ = vec Sg ↔ Γ = H * Γ * Hᵀ + Sg := by
  rw [sub_mulVec, one_mulVec, kronecker_mulVec_vec, sub_eq_iff_eq_add, ← vec_add, vec_inj,
    add_comm]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- HM, (4.6), p. 157: when all eigenvalues of `H` lie inside the unit circle, the matrix
`I − H ⊗ H` is invertible, so (4.6) determines `vec Γ₀` uniquely. -/
theorem eq_4_6_isUnit {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (hH : Miao.RationalExpectations.IsStableMatrix (H.map Complex.ofRealHom)) :
    IsUnit (1 - H ⊗ₖ H) := by
  rw [← mulVec_injective_iff_isUnit]
  intro u v huv
  have hsub : (1 - H ⊗ₖ H) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  set Γ : Matrix n n ℝ := Matrix.of fun i j => (u - v) (j, i) with hΓ
  have hvec : vec Γ = u - v := by ext ⟨j, i⟩; rfl
  rw [← hvec, ← vec_zero, eq_4_6, add_zero] at hsub
  have h0 : Γ = Miao.RationalExpectations.var_lyapSol H 0 :=
    Miao.RationalExpectations.lyap_unique H hH 0 Γ (by
      rw [Miao.RationalExpectations.var_lyapMap, add_zero]; exact hsub.symm)
  have hz : Miao.RationalExpectations.var_lyapSol H 0 = 0 := by
    ext i j
    simp [Miao.RationalExpectations.var_lyapSol]
  rw [hz] at h0
  have : u - v = 0 := by rw [← hvec, h0, vec_zero]
  exact sub_eq_zero.mp this

omit [IsProbabilityMeasure μ] in
/-- The second moments of linear transformations: `E(MX)(NY)ᵀ = M (E XYᵀ) Nᵀ` for square
integrable `X, Y`. -/
theorem mom_mulVec {n p q r : Type*} [Fintype n] [Fintype p] (M : Matrix q n ℝ)
    (N : Matrix r p ℝ) {X : Ω → n → ℝ} {Y : Ω → p → ℝ} (hX : ∀ a, MemLp (fun ω => X ω a) 2 μ)
    (hY : ∀ b, MemLp (fun ω => Y ω b) 2 μ) :
    Miao.RationalExpectations.var_mom μ (fun ω => M *ᵥ X ω) (fun ω => N *ᵥ Y ω) =
      M * Miao.RationalExpectations.var_mom μ X Y * Nᵀ := by
  ext i j
  have hI : ∀ a b, Integrable (fun ω => M i a * N j b * (X ω a * Y ω b)) μ := fun a b =>
    ((hX a).integrable_mul (hY b)).const_mul (M i a * N j b)
  have hpt : ∀ ω, (M *ᵥ X ω) i * (N *ᵥ Y ω) j =
      ∑ a, ∑ b, M i a * N j b * (X ω a * Y ω b) := fun ω => by
    simp only [mulVec, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [Miao.RationalExpectations.var_mom, of_apply, hpt]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b]
  simp only [mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hI a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  simp only [of_apply]
  ring

omit [IsProbabilityMeasure μ] in
/-- HM, (4.7), p. 157: the covariance matrix of `s̄_t = Mw̄_t` is `Γ^s_0 = MΓ^w_0Mᵀ`. -/
theorem eq_4_7 {n q : Type*} [Fintype n] (M : Matrix q n ℝ) {w : Ω → n → ℝ}
    (hw : ∀ a, MemLp (fun ω => w ω a) 2 μ) :
    Miao.RationalExpectations.var_mom μ (fun ω => M *ᵥ w ω) (fun ω => M *ᵥ w ω) =
      M * Miao.RationalExpectations.var_mom μ w w * Mᵀ :=
  mom_mulVec M M hw hw

/-- HM, (4.8), p. 157: for the first-order solution, `E s̄_{t+k}s̄_tᵀ = M H^k Γ₀ Mᵀ` (the book's
`Γ^s_k`, Lütkepohl's (2.1.31)). -/
theorem eq_4_8 {n k q : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {H : Matrix n n ℝ} {Sg : Matrix n k ℝ} {w : ℕ → Ω → n → ℝ} {e : ℕ → Ω → k → ℝ}
    (h : Miao.RationalExpectations.var_Model n μ ℱ H Sg w e) (M : Matrix q n ℝ) (t j : ℕ) :
    Miao.RationalExpectations.var_mom μ (fun ω => M *ᵥ w (t + j) ω) (fun ω => M *ᵥ w t ω) =
      M * (H ^ j * Miao.RationalExpectations.var_mom μ (w t) (w t)) * Mᵀ := by
  rw [mom_mulVec M M (h.z_memLp (t + j)) (h.z_memLp t),
    Miao.RationalExpectations.var_autocov h t j]

omit [IsProbabilityMeasure μ] in
/-- HM, p. 157: `Γ_{−k} = Γ_kᵀ`: `E s̄_ts̄_{t+k}ᵀ = (E s̄_{t+k}s̄_tᵀ)ᵀ`. -/
theorem eq_4_8_neg {n : Type*} (X Y : Ω → n → ℝ) :
    Miao.RationalExpectations.var_mom μ Y X = (Miao.RationalExpectations.var_mom μ X Y)ᵀ := by
  ext i j
  simp only [Miao.RationalExpectations.var_mom, of_apply, transpose_apply, mul_comm]

/-- HM, p. 158: the relative deviations `ŝ_t = Ds̄_t = DMw̄_t`: `M` is replaced by `M̃ = DM` in
(4.8), `E ŝ_{t+k}ŝ_tᵀ = (DM)H^kΓ₀(DM)ᵀ`. -/
theorem eq_4_8_rescaled {n k q : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype q] {H : Matrix n n ℝ} {Sg : Matrix n k ℝ} {w : ℕ → Ω → n → ℝ}
    {e : ℕ → Ω → k → ℝ} (h : Miao.RationalExpectations.var_Model n μ ℱ H Sg w e)
    (M : Matrix q n ℝ) (D : Matrix q q ℝ) (t j : ℕ) :
    Miao.RationalExpectations.var_mom μ (fun ω => D *ᵥ (M *ᵥ w (t + j) ω))
        (fun ω => D *ᵥ (M *ᵥ w t ω)) =
      (D * M) * (H ^ j * Miao.RationalExpectations.var_mom μ (w t) (w t)) * (D * M)ᵀ := by
  simp only [mulVec_mulVec]
  exact eq_4_8 h (D * M) t j

/-- HM, footnote 13, p. 177: for the scalar AR(1) `z_{t+1} = ρz_t + ε_{t+1}`, the Lyapunov
equation (4.5) is `σ_z² = ρ²σ_z² + σ_ε²`, so `σ_z = σ_ε/√(1 − ρ²)`. -/
theorem fn_13_sigma_z {ρ σe σz : ℝ} (hρ : |ρ| < 1) (hσz : 0 ≤ σz)
    (h : σz ^ 2 = ρ ^ 2 * σz ^ 2 + σe ^ 2) : σz = |σe| / Real.sqrt (1 - ρ ^ 2) := by
  have h1 : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ρ]
    linarith
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1
  rw [eq_div_iff hs.ne']
  have hsq : (σz * Real.sqrt (1 - ρ ^ 2)) ^ 2 = σe ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1.le]; linarith
  have h2 : 0 ≤ σz * Real.sqrt (1 - ρ ^ 2) := mul_nonneg hσz hs.le
  rw [← Real.sqrt_sq h2, hsq, Real.sqrt_sq_eq_abs]

omit [IsProbabilityMeasure μ] in
/-- HM, p. 159 (the trace step, property (12.17b)): for a square-integrable random vector `w`,
`E[wᵀAw] = tr(A E[wwᵀ])`. -/
theorem eq_4_10_trace {n : Type*} [Fintype n] (A : Matrix n n ℝ) {w : Ω → n → ℝ}
    (hw : ∀ a, MemLp (fun ω => w ω a) 2 μ) :
    ∫ ω, w ω ⬝ᵥ (A *ᵥ w ω) ∂μ = trace (A * Miao.RationalExpectations.var_mom μ w w) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, trace, diag, mul_apply,
    Miao.RationalExpectations.var_mom, of_apply]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (((hw a).integrable_mul (hw b)).const_mul (A a b)).congr
      (Filter.Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ =>
    (((hw a).integrable_mul (hw b)).const_mul (A a b)).congr
      (Filter.Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext ω
  ring

/-- The quadratic term `(I ⊗ w̄ᵀ)H_ww w̄` of (4.9): its `i`-th entry is `w̄ᵀH^iw̄`. -/
def quadTerm {n m : Type*} [Fintype n] (Hq : m → Matrix n n ℝ) (w : n → ℝ) : m → ℝ :=
  fun i => w ⬝ᵥ (Hq i *ᵥ w)

/-- HM, (4.10), p. 159: take unconditional expectations of the second-order solution (4.9)
`w̄_{t+1} = Hw̄_t + ν_{t+1} + ½(I ⊗ w̄_tᵀ)H_ww w̄_t + ½H_σσ`. If `E w̄_{t+1} = E w̄_t`
(covariance stationarity) and `E ν_{t+1} = 0`, then
`(I − H)E w̄_t = ½[tr(H^iΓ)]_i + ½H_σσ` with `Γ = E w̄_tw̄_tᵀ`. -/
theorem eq_4_10 {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (Hq : n → Matrix n n ℝ) (hσ : n → ℝ) {w0 w1 ν : Ω → n → ℝ}
    (hw0 : ∀ a, MemLp (fun ω => w0 ω a) 2 μ) (hν : ∀ a, Integrable (fun ω => ν ω a) μ)
    (hrec : ∀ ω, w1 ω = H *ᵥ w0 ω + ν ω + (1 / 2 : ℝ) • quadTerm Hq (w0 ω) + (1 / 2 : ℝ) • hσ)
    (hstat : Miao.RationalExpectations.var_mean μ w1 = Miao.RationalExpectations.var_mean μ w0)
    (hν0 : Miao.RationalExpectations.var_mean μ ν = 0) :
    (1 - H) *ᵥ Miao.RationalExpectations.var_mean μ w0 =
      (1 / 2 : ℝ) • (fun i => trace (Hq i * Miao.RationalExpectations.var_mom μ w0 w0)) +
        (1 / 2 : ℝ) • hσ := by
  have hint : ∀ a, Integrable (fun ω => w0 ω a) μ := fun a => (hw0 a).integrable one_le_two
  have hq : ∀ i, Integrable (fun ω => quadTerm Hq (w0 ω) i) μ := fun i => by
    simp only [quadTerm, dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (((hw0 a).integrable_mul (hw0 b)).const_mul (Hq i a b)).congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
  have hHw : ∀ i, ∫ ω, (H *ᵥ w0 ω) i ∂μ = (H *ᵥ Miao.RationalExpectations.var_mean μ w0) i :=
    fun i => by
      simp only [mulVec, dotProduct, Miao.RationalExpectations.var_mean]
      rw [integral_finsetSum _ fun a _ => (hint a).const_mul (H i a)]
      exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  ext i
  have hi := congrFun hstat i
  simp only [Miao.RationalExpectations.var_mean] at hi
  rw [show (fun ω => w1 ω i) = fun ω => (H *ᵥ w0 ω) i + ν ω i +
      (1 / 2 : ℝ) * quadTerm Hq (w0 ω) i + (1 / 2 : ℝ) * hσ i from
    funext fun ω => by rw [hrec ω]; simp] at hi
  have hHi : Integrable (fun ω => (H *ᵥ w0 ω) i) μ := by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun a _ => (hint a).const_mul (H i a)
  have h12 : Integrable (fun ω => (H *ᵥ w0 ω) i + ν ω i) μ := hHi.add (hν i)
  have h123 : Integrable (fun ω => (H *ᵥ w0 ω) i + ν ω i +
      (1 / 2 : ℝ) * quadTerm Hq (w0 ω) i) μ := h12.add ((hq i).const_mul _)
  rw [integral_add h123 (integrable_const _),
    integral_add h12 ((hq i).const_mul _), integral_add hHi (hν i),
    integral_const_mul, integral_const, hHw i] at hi
  have hν' := congrFun hν0 i
  simp only [Miao.RationalExpectations.var_mean, Pi.zero_apply] at hν'
  have htr := eq_4_10_trace (Hq i) hw0
  simp only [quadTerm] at hi
  rw [hν', htr] at hi
  simp only [probReal_univ, smul_eq_mul, one_mul, add_zero] at hi
  simp only [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Miao.RationalExpectations.var_mean]
  linarith

/-- HM, (4.10) and (4.24c), p. 159 and p. 168, exact for the pruned second-order system: if the
second-order component follows `x̄ˢ_{t+1} = h x̄ˢ_t + ½(I ⊗ w̄^{fᵀ}_t)h_ww w̄^f_t + ½h_σσ` and
its mean is stationary, then `(I − h)E x̄ˢ = ½[tr(h^iΓ₀)]_i + ½h_σσ`, where
`Γ₀ = E w̄^f w̄^{fᵀ}` is the second-moment matrix of the first-order component, the matrix of the
Lyapunov equation (4.5). -/
theorem eq_4_10_pruned {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (h : Matrix m m ℝ) (Hq : m → Matrix n n ℝ) (hσ : m → ℝ) {wf : Ω → n → ℝ} {xs0 xs1 : Ω → m → ℝ}
    (hwf : ∀ a, MemLp (fun ω => wf ω a) 2 μ) (hxs : ∀ a, Integrable (fun ω => xs0 ω a) μ)
    (hrec : ∀ ω, xs1 ω = h *ᵥ xs0 ω + (1 / 2 : ℝ) • quadTerm Hq (wf ω) + (1 / 2 : ℝ) • hσ)
    (hstat : Miao.RationalExpectations.var_mean μ xs1 =
      Miao.RationalExpectations.var_mean μ xs0) :
    (1 - h) *ᵥ Miao.RationalExpectations.var_mean μ xs0 =
      (1 / 2 : ℝ) • (fun i => trace (Hq i * Miao.RationalExpectations.var_mom μ wf wf)) +
        (1 / 2 : ℝ) • hσ := by
  have hq : ∀ i, Integrable (fun ω => quadTerm Hq (wf ω) i) μ := fun i => by
    simp only [quadTerm, dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (((hwf a).integrable_mul (hwf b)).const_mul (Hq i a b)).congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
  ext i
  have hi := congrFun hstat i
  simp only [Miao.RationalExpectations.var_mean] at hi
  rw [show (fun ω => xs1 ω i) = fun ω => (h *ᵥ xs0 ω) i +
      (1 / 2 : ℝ) * quadTerm Hq (wf ω) i + (1 / 2 : ℝ) * hσ i from
    funext fun ω => by rw [hrec ω]; simp] at hi
  have hHi : Integrable (fun ω => (h *ᵥ xs0 ω) i) μ := by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun a _ => (hxs a).const_mul (h i a)
  have hHw : ∫ ω, (h *ᵥ xs0 ω) i ∂μ = (h *ᵥ Miao.RationalExpectations.var_mean μ xs0) i := by
    simp only [mulVec, dotProduct, Miao.RationalExpectations.var_mean]
    rw [integral_finsetSum _ fun a _ => (hxs a).const_mul (h i a)]
    exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  have h12 : Integrable (fun ω => (h *ᵥ xs0 ω) i + (1 / 2 : ℝ) * quadTerm Hq (wf ω) i) μ :=
    hHi.add ((hq i).const_mul _)
  rw [integral_add h12 (integrable_const _),
    integral_add hHi ((hq i).const_mul _), integral_const_mul, integral_const, hHw] at hi
  have htr := eq_4_10_trace (Hq i) hwf
  simp only [quadTerm] at hi
  rw [htr] at hi
  simp only [probReal_univ, smul_eq_mul, one_mul] at hi
  simp only [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Miao.RationalExpectations.var_mean]
  linarith

/-- HM, (4.11), p. 159: for the jump variables `ȳ_t = H^y_w w̄_t + ½(I ⊗ w̄_tᵀ)H^y_ww w̄_t +
½H^y_σσ`, `E ȳ_t = H^y_w E w̄_t + ½[tr(H^{y_i}_wwΓ)]_i + ½H^y_σσ` with `Γ = E w̄_tw̄_tᵀ`. -/
theorem eq_4_11 {n m : Type*} [Fintype n] (Hy : Matrix m n ℝ) (Hq : m → Matrix n n ℝ)
    (hσ : m → ℝ) {w : Ω → n → ℝ} {yv : Ω → m → ℝ} (hw : ∀ a, MemLp (fun ω => w ω a) 2 μ)
    (hy : ∀ ω, yv ω = Hy *ᵥ w ω + (1 / 2 : ℝ) • quadTerm Hq (w ω) + (1 / 2 : ℝ) • hσ) :
    Miao.RationalExpectations.var_mean μ yv =
      Hy *ᵥ Miao.RationalExpectations.var_mean μ w +
        (1 / 2 : ℝ) • (fun i => trace (Hq i * Miao.RationalExpectations.var_mom μ w w)) +
          (1 / 2 : ℝ) • hσ := by
  have hint : ∀ a, Integrable (fun ω => w ω a) μ := fun a => (hw a).integrable one_le_two
  ext i
  have hq : Integrable (fun ω => quadTerm Hq (w ω) i) μ := by
    simp only [quadTerm, dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (((hw a).integrable_mul (hw b)).const_mul (Hq i a b)).congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
  have hHi : Integrable (fun ω => (Hy *ᵥ w ω) i) μ := by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun a _ => (hint a).const_mul (Hy i a)
  have hHw : ∫ ω, (Hy *ᵥ w ω) i ∂μ = (Hy *ᵥ Miao.RationalExpectations.var_mean μ w) i := by
    simp only [mulVec, dotProduct, Miao.RationalExpectations.var_mean]
    rw [integral_finsetSum _ fun a _ => (hint a).const_mul (Hy i a)]
    exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  simp only [Miao.RationalExpectations.var_mean]
  rw [show (fun ω => yv ω i) = fun ω => (Hy *ᵥ w ω) i +
      (1 / 2 : ℝ) * quadTerm Hq (w ω) i + (1 / 2 : ℝ) * hσ i from
    funext fun ω => by rw [hy ω]; simp]
  have h12 : Integrable (fun ω => (Hy *ᵥ w ω) i + (1 / 2 : ℝ) * quadTerm Hq (w ω) i) μ :=
    hHi.add (hq.const_mul _)
  rw [integral_add h12 (integrable_const _),
    integral_add hHi (hq.const_mul _), integral_const_mul, integral_const]
  have htr : ∫ ω, quadTerm Hq (w ω) i ∂μ =
      trace (Hq i * Miao.RationalExpectations.var_mom μ w w) := eq_4_10_trace (Hq i) hw
  rw [htr, hHw]
  simp only [probReal_univ, smul_eq_mul, one_mul, Pi.add_apply, Pi.smul_apply]

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Pruning: stability of the pruned second- and third-order systems

HM, §4.2.4 ("Pruning: inducing stationarity"), pp. 166–169, after Andreasen, Fernández-Villaverde
and Rubio-Ramírez (2018). The state is split into first-, second- and third-order components;
each obeys a linear recursion `x_{t+1} = h x_t + u_t` with the stable matrix `h = h^x_x` (or the
stable `H^w_w`), driven by inputs built from the lower-order components:
`u^s_t = ½(I ⊗ w̄^{fᵀ}_t)h_ww w̄^f_t + ½h_σσ` (4.24c) and
`u^r_t = (I ⊗ w̄^{fᵀ}_t)h_wwx w̄ˢ_t + (1/6)(I ⊗ w̄^{fᵀ} ⊗ w̄^{fᵀ})h_www w̄^f_t + ½(I ⊗ w̄^{fᵀ})h_σσw
+ (1/6)h_σσσ` (4.24e).

The book's claim ("`x̄ˢ` cannot diverge", "the processes … are stable") is proved here as
boundedness of all moments of the given order (mean-square stability for `p = 2`), which is the
precise content of the argument (the strict stationarity of the pruned process needs its
starting distribution and is not claimed).

* `pruned_iterate`: `x_t = h^tx_0 + Σ_{s<t}h^{t−1−s}u_s`.
* `pruned_linear_bounded`: if `‖h^kz‖ ≤ Ka^k‖z‖` (`a < 1`, which holds for every matrix with
  eigenvalues inside the unit circle, Miao's `hasGeomDecay_of_isStableMatrix`) and the inputs
  are bounded in `L^p`, the solution is bounded in `L^p`: `‖x_t‖_p ≤ K‖x_0‖_p + KB/(1 − a)`. It
  covers the first-order system (4.24a)–(4.24b) (inputs: the shocks).
* `fn_8_symm`, `fn_9_cross`: the symmetric-Hessian identities of footnotes 8 and 9.
* `quadTerm_norm_le`, `quad_input_bounded`, `eq_4_24c_bounded`: the second-order input is
  bounded in `L^p` when `w̄^f` is bounded in `L^{2p}`, hence `x̄ˢ` is bounded in `L^p`.
* `cubicInput`, `cubicInput_norm_le`, `cubic_input_bounded`, `eq_4_24e_bounded`: the
  third-order input is bounded in `L^p` when `w̄^f` is bounded in `L^{3p}` (and `L^{2p}`, `L^p`) and
  `w̄ˢ` in `L^{2p}`, hence `x̄^r` is bounded in `L^p`.
-/

namespace HM.PerturbationApplications

open MeasureTheory Matrix Finset
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- HM, (4.24c)/(4.24e), p. 168: the solution of `x_{t+1} = hx_t + u_t` is
`x_t = h^tx_0 + Σ_{s<t}h^{t−1−s}u_s`. -/
theorem pruned_iterate (h : Matrix ι ι ℝ) (x u : ℕ → ι → ℝ)
    (hrec : ∀ t, x (t + 1) = h *ᵥ x t + u t) (t : ℕ) :
    x t = (h ^ t) *ᵥ x 0 + ∑ s ∈ range t, (h ^ (t - 1 - s)) *ᵥ u s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hrec t, ih, mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_sum, sum_range_succ,
      show t + 1 - 1 - t = 0 by omega, pow_zero, one_mulVec, add_assoc]
    congr 2
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [mulVec_mulVec, ← pow_succ']
    congr 2
    omega

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [DecidableEq ι] in
theorem aesm_mulVec (A : Matrix ι ι ℝ) {v : Ω → ι → ℝ} (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun ω => A *ᵥ v ω) μ :=
  (Continuous.matrix_mulVec continuous_const continuous_id).comp_aestronglyMeasurable hv

/-- HM, p. 168 ("the system … constitutes a stable first-order stochastic difference
equation", "`x̄ˢ_t` cannot diverge"): if `‖h^kz‖ ≤ Ka^k‖z‖` with `0 ≤ a < 1` and the inputs `u_t`
are bounded in `L^p` (`p ≥ 1`) by `b`, the solution of `x_{t+1} = hx_t + u_t` is bounded in
`L^p`: `‖x_t‖_p ≤ Kb₀ + Kb/(1 − a)`. -/
theorem pruned_linear_bounded {p : ℝ≥0∞} (hp : 1 ≤ p) (h : Matrix ι ι ℝ) {K a : ℝ}
    (hdec : Miao.RationalExpectations.HasGeomDecay h K a) (x u : ℕ → Ω → ι → ℝ)
    (hrec : ∀ t ω, x (t + 1) ω = h *ᵥ x t ω + u t ω) (hx0 : AEStronglyMeasurable (x 0) μ)
    (hu : ∀ t, AEStronglyMeasurable (u t) μ) {b0 b : ℝ} (hb0 : 0 ≤ b0) (hb : 0 ≤ b)
    (hB0 : eLpNorm (x 0) p μ ≤ ENNReal.ofReal b0) (hB : ∀ t, eLpNorm (u t) p μ ≤ ENNReal.ofReal b)
    (t : ℕ) : eLpNorm (x t) p μ ≤ ENNReal.ofReal (K * b0 + K * b / (1 - a)) := by
  obtain ⟨ha0, ha1, hK0, hk⟩ := hdec
  have hx : x t = (fun ω => (h ^ t) *ᵥ x 0 ω) + ∑ s ∈ range t, fun ω => (h ^ (t - 1 - s)) *ᵥ u s ω
      := by
    funext ω
    rw [pruned_iterate h (fun t => x t ω) (fun t => u t ω) (fun t => hrec t ω) t]
    simp [Finset.sum_apply]
  have hterm : ∀ (m : ℕ) (v : Ω → ι → ℝ) (c : ℝ), AEStronglyMeasurable v μ →
      eLpNorm v p μ ≤ ENNReal.ofReal c →
        eLpNorm (fun ω => (h ^ m) *ᵥ v ω) p μ ≤ ENNReal.ofReal (K * a ^ m * c) := by
    intro m v c hv hc
    have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aesm_mulVec (h ^ m) hv)
      (Filter.Eventually.of_forall fun ω => hk m (v ω)) p
    refine h1.trans ?_
    have hKa : 0 ≤ K * a ^ m := mul_nonneg hK0 (pow_nonneg ha0 m)
    rw [ENNReal.ofReal_mul hKa]
    exact mul_le_mul_right hc _
  have hsum : ∑ s ∈ range t, a ^ (t - 1 - s) ≤ 1 / (1 - a) := by
    rw [sum_range_reflect (fun j => a ^ j) t, geom_sum_eq (ne_of_lt ha1) t]
    have e : (a ^ t - 1) / (a - 1) = (1 - a ^ t) / (1 - a) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg ha0 t]) (by linarith)
  rw [hx]
  refine (eLpNorm_add_le hp).trans ?_
  refine (add_le_add (hterm t _ b0 hx0 hB0) ((eLpNorm_sum_le hp).trans
    (sum_le_sum fun s _ => hterm _ _ b (hu s) (hB s)))).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg (mul_nonneg hK0 (pow_nonneg ha0 _)) hb,
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hK0 (pow_nonneg ha0 _)) hb0)
      (sum_nonneg fun s _ => mul_nonneg (mul_nonneg hK0 (pow_nonneg ha0 _)) hb)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∑ s ∈ range t, K * a ^ (t - 1 - s) * b = K * b * ∑ s ∈ range t, a ^ (t - 1 - s) := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  rw [e]
  have h1 : K * a ^ t * b0 ≤ K * b0 := by
    have := pow_le_one₀ ha0 ha1.le (n := t)
    nlinarith [mul_nonneg hK0 hb0]
  have h2 : K * b * ∑ s ∈ range t, a ^ (t - 1 - s) ≤ K * b * (1 / (1 - a)) :=
    mul_le_mul_of_nonneg_left hsum (mul_nonneg hK0 hb)
  have h3 : K * b * (1 / (1 - a)) = K * b / (1 - a) := by ring
  linarith

omit [DecidableEq ι] in
/-- HM, footnote 8, p. 168: for symmetric `H`,
`½w_fᵀHwₛ + ½wₛᵀHw_f = w_fᵀHwₛ`. -/
theorem fn_8_symm (H : Matrix ι ι ℝ) (hH : Hᵀ = H) (wf ws : ι → ℝ) :
    (1 / 2 : ℝ) * (wf ⬝ᵥ (H *ᵥ ws)) + (1 / 2 : ℝ) * (ws ⬝ᵥ (H *ᵥ wf)) = wf ⬝ᵥ (H *ᵥ ws) := by
  have : ws ⬝ᵥ (H *ᵥ wf) = wf ⬝ᵥ (H *ᵥ ws) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  rw [this]; ring

omit [DecidableEq ι] in
/-- HM, footnote 9, p. 169: for symmetric `H`, the part of
`(w_f + wₛ)ᵀH(w_f + wₛ)` of order less than four is `w_fᵀHw_f + 2w_fᵀHwₛ` (the remainder
`wₛᵀHwₛ` is of fourth order). -/
theorem fn_9_cross (H : Matrix ι ι ℝ) (hH : Hᵀ = H) (wf ws : ι → ℝ) :
    (wf + ws) ⬝ᵥ (H *ᵥ (wf + ws)) =
      wf ⬝ᵥ (H *ᵥ wf) + 2 * (wf ⬝ᵥ (H *ᵥ ws)) + ws ⬝ᵥ (H *ᵥ ws) := by
  have : ws ⬝ᵥ (H *ᵥ wf) = wf ⬝ᵥ (H *ᵥ ws) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, this]
  ring

omit [DecidableEq ι] in
/-- The sup-norm bound `|Σ_{a,b}H_{ab}v_av_b| ≤ (Σ_{a,b}|H_{ab}|)‖v‖²`. -/
theorem quadForm_abs_le (H : Matrix ι ι ℝ) (v : ι → ℝ) :
    |v ⬝ᵥ (H *ᵥ v)| ≤ (∑ a, ∑ b, |H a b|) * ‖v‖ ^ 2 := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have ha := norm_le_pi_norm v a
  have hb := norm_le_pi_norm v b
  rw [Real.norm_eq_abs] at ha hb
  have : |v a| * |v b| ≤ ‖v‖ ^ 2 := by
    rw [sq]; exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
  nlinarith [abs_nonneg (H a b), abs_nonneg (v a), abs_nonneg (v b)]

omit [DecidableEq ι] in
/-- The second-order input `½(I ⊗ wᵀ)h_ww w + ½h_σσ` of (4.24c) is bounded by `C‖w‖² + c`. -/
theorem quadTerm_norm_le {κ : Type*} [Fintype κ] (Hq : κ → Matrix ι ι ℝ) (hσ : κ → ℝ)
    (v : ι → ℝ) :
    ‖(1 / 2 : ℝ) • quadTerm Hq v + (1 / 2 : ℝ) • hσ‖ ≤
      (1 / 2) * (∑ i, ∑ a, ∑ b, |Hq i a b|) * ‖v‖ ^ 2 + (1 / 2) * ‖hσ‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hq : ‖quadTerm Hq v‖ ≤ (∑ i, ∑ a, ∑ b, |Hq i a b|) * ‖v‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine (quadForm_abs_le (Hq i) v).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact single_le_sum (f := fun i => ∑ a, ∑ b, |Hq i a b|)
      (fun j _ => by positivity) (mem_univ i)
  nlinarith

omit [DecidableEq ι] in
/-- An `L^p` bound for inputs dominated by `C‖w‖² + c`: `‖u‖_p ≤ C‖w‖_{2p}² + c` (on a
probability space, `1 ≤ p`). -/
theorem quad_input_bounded [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {E : Type*} [NormedAddCommGroup E] {u : Ω → E} {w : Ω → ι → ℝ} (hu : AEStronglyMeasurable u μ)
    (hw : AEStronglyMeasurable w μ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hpt' : ∀ ω, ‖u ω‖ ≤ C * ‖w ω‖ ^ 2 + c) :
    eLpNorm u p μ ≤ ENNReal.ofReal C * eLpNorm w (p * 2) μ ^ (2 : ℝ) + ENNReal.ofReal c := by
  have h1 : eLpNorm u p μ ≤ eLpNorm (fun ω => C * ‖w ω‖ ^ (2 : ℝ) + c) p μ :=
    eLpNorm_mono_ae_real hu (Filter.Eventually.of_forall fun ω => by
      rw [Real.rpow_two]; exact hpt' ω)
  refine h1.trans ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_))
  · have h2 : eLpNorm (fun ω => C * ‖w ω‖ ^ (2 : ℝ)) p μ ≤
        ENNReal.ofReal C * eLpNorm (fun ω => ‖w ω‖ ^ (2 : ℝ)) p μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hw.norm.pow 2).congr (Filter.Eventually.of_forall
        fun ω => by simp only [Pi.pow_apply, Real.rpow_two]) |>.const_mul C)
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]) p
    rw [eLpNorm_norm_rpow w hw (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] at h2
    exact h2
  · rw [eLpNorm_const _ (by positivity) (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_eq_ofReal hc]

/-- HM, (4.24c), p. 168, **mean-square stability of the pruned second-order system**: if
`‖h^kz‖ ≤ Ka^k‖z‖` (`a < 1`), the first-order component `w̄^f_t` is bounded in `L^{2p}` and
`x̄ˢ_{t+1} = hx̄ˢ_t + ½(I ⊗ w̄^{fᵀ}_t)h_ww w̄^f_t + ½h_σσ` with `x̄ˢ_0 ∈ L^p`, then `x̄ˢ_t` is
bounded in `L^p` (`1 ≤ p`; `p = 2`: bounded second moments). -/
theorem eq_4_24c_bounded [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : Matrix ι ι ℝ) {K a : ℝ}
    (hdec : Miao.RationalExpectations.HasGeomDecay h K a) (Hq : ι → Matrix κ κ ℝ) (hσ : ι → ℝ)
    (wf : ℕ → Ω → κ → ℝ) (xs : ℕ → Ω → ι → ℝ) (hwf : ∀ t, AEStronglyMeasurable (wf t) μ)
    (hx0 : AEStronglyMeasurable (xs 0) μ) {W b0 : ℝ} (hW : 0 ≤ W) (hb0 : 0 ≤ b0)
    (hWb : ∀ t, eLpNorm (wf t) (p * 2) μ ≤ ENNReal.ofReal W)
    (hB0 : eLpNorm (xs 0) p μ ≤ ENNReal.ofReal b0)
    (hrec : ∀ t ω, xs (t + 1) ω =
      h *ᵥ xs t ω + ((1 / 2 : ℝ) • quadTerm Hq (wf t ω) + (1 / 2 : ℝ) • hσ)) :
    ∃ M : ℝ, ∀ t, eLpNorm (xs t) p μ ≤ ENNReal.ofReal M := by
  set C := (1 / 2) * (∑ i, ∑ a, ∑ b, |Hq i a b|) with hCdef
  set c := (1 / 2) * ‖hσ‖ with hcdef
  have hC : 0 ≤ C := by positivity
  have hc : 0 ≤ c := by positivity
  have hmeas : ∀ t, AEStronglyMeasurable
      (fun ω => (1 / 2 : ℝ) • quadTerm Hq (wf t ω) + (1 / 2 : ℝ) • hσ) μ := fun t => by
    have hq : Continuous (fun v : κ → ℝ => (1 / 2 : ℝ) • quadTerm Hq v + (1 / 2 : ℝ) • hσ) := by
      unfold quadTerm; fun_prop
    exact hq.comp_aestronglyMeasurable (hwf t)
  have hb : ∀ t, eLpNorm (fun ω => (1 / 2 : ℝ) • quadTerm Hq (wf t ω) + (1 / 2 : ℝ) • hσ) p μ ≤
      ENNReal.ofReal (C * W ^ 2 + c) := fun t => by
    refine (quad_input_bounded hp (hmeas t) (hwf t) hC hc
      fun ω => quadTerm_norm_le Hq hσ (wf t ω)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_mul hC]
    gcongr
    calc eLpNorm (wf t) (p * 2) μ ^ (2 : ℝ) ≤ ENNReal.ofReal W ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (hWb t) (by norm_num)
      _ = ENNReal.ofReal (W ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hW (by norm_num), Real.rpow_two]
  exact ⟨_, pruned_linear_bounded hp h hdec xs _ hrec hx0 hmeas hb0 (by positivity) hB0 hb⟩

/-- The third-order input of (4.24e): its `i`-th entry is
`w_fᵀH^iwₛ + (1/6)Σ_{a,b,c}T^i_{abc}w_{f,a}w_{f,b}w_{f,c} + ½Σ_aG^i_aw_{f,a} + (1/6)h^i_σσσ`, i.e.
`(I ⊗ w_fᵀ)h_wwx wₛ + (1/6)(I ⊗ w_fᵀ ⊗ w_fᵀ)h_www w_f + ½(I ⊗ w_fᵀ)h_σσw + (1/6)h_σσσ`. -/
noncomputable def cubicInput {κ : Type*} [Fintype κ] (Hx : ι → Matrix κ κ ℝ) (T : ι → κ → κ → κ → ℝ)
    (G : ι → κ → ℝ) (h3 : ι → ℝ) (wf ws : κ → ℝ) : ι → ℝ :=
  fun i => wf ⬝ᵥ (Hx i *ᵥ ws) + (1 / 6) * ∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c +
    (1 / 2) * ∑ a, G i a * wf a + (1 / 6) * h3 i

omit [DecidableEq ι] in
/-- The third-order input is bounded by `C₁‖w_f‖‖wₛ‖ + C₂‖w_f‖³ + C₃‖w_f‖ + C₄`. -/
theorem cubicInput_norm_le {κ : Type*} [Fintype κ] (Hx : ι → Matrix κ κ ℝ)
    (T : ι → κ → κ → κ → ℝ) (G : ι → κ → ℝ) (h3 : ι → ℝ) (wf ws : κ → ℝ) :
    ‖cubicInput Hx T G h3 wf ws‖ ≤ (∑ i, ∑ a, ∑ b, |Hx i a b|) * (‖wf‖ * ‖ws‖) +
      (1 / 6) * (∑ i, ∑ a, ∑ b, ∑ c, |T i a b c|) * ‖wf‖ ^ 3 +
        (1 / 2) * (∑ i, ∑ a, |G i a|) * ‖wf‖ + (1 / 6) * ‖h3‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hfa : ∀ a, |wf a| ≤ ‖wf‖ := fun a => by
    have := norm_le_pi_norm wf a; rwa [Real.norm_eq_abs] at this
  have hsb : ∀ b, |ws b| ≤ ‖ws‖ := fun b => by
    have := norm_le_pi_norm ws b; rwa [Real.norm_eq_abs] at this
  have hsum : ∀ (f : ι → ℝ), (∀ j, 0 ≤ f j) → f i ≤ ∑ j, f j := fun f hf =>
    single_le_sum (fun j _ => hf j) (mem_univ i)
  have t1 : |wf ⬝ᵥ (Hx i *ᵥ ws)| ≤ (∑ a, ∑ b, |Hx i a b|) * (‖wf‖ * ‖ws‖) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]
    have : |wf a| * |ws b| ≤ ‖wf‖ * ‖ws‖ :=
      mul_le_mul (hfa a) (hsb b) (abs_nonneg _) (norm_nonneg _)
    nlinarith [abs_nonneg (Hx i a b), abs_nonneg (wf a), abs_nonneg (ws b)]
  have t2 : |∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c| ≤
      (∑ a, ∑ b, ∑ c, |T i a b c|) * ‖wf‖ ^ 3 := by
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    rw [abs_mul, abs_mul, abs_mul]
    have h2 : |wf a| * |wf b| ≤ ‖wf‖ * ‖wf‖ :=
      mul_le_mul (hfa a) (hfa b) (abs_nonneg _) (norm_nonneg _)
    have h3' : |wf a| * |wf b| * |wf c| ≤ ‖wf‖ ^ 3 := by
      rw [pow_three, ← mul_assoc]
      exact mul_le_mul h2 (hfa c) (abs_nonneg _) (by positivity)
    nlinarith [abs_nonneg (T i a b c), mul_nonneg (mul_nonneg (abs_nonneg (wf a))
      (abs_nonneg (wf b))) (abs_nonneg (wf c))]
  have t3 : |∑ a, G i a * wf a| ≤ (∑ a, |G i a|) * ‖wf‖ := by
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfa a) (abs_nonneg _)
  have t4 : |h3 i| ≤ ‖h3‖ := by
    have := norm_le_pi_norm h3 i; rwa [Real.norm_eq_abs] at this
  have s1 := hsum (fun j => ∑ a, ∑ b, |Hx j a b|) fun j => by positivity
  have s2 := hsum (fun j => ∑ a, ∑ b, ∑ c, |T j a b c|) fun j => by positivity
  have s3 := hsum (fun j => ∑ a, |G j a|) fun j => by positivity
  rw [Real.norm_eq_abs]
  unfold cubicInput
  have hn1 : 0 ≤ ‖wf‖ * ‖ws‖ := by positivity
  have hn3 : 0 ≤ ‖wf‖ ^ 3 := by positivity
  calc |wf ⬝ᵥ (Hx i *ᵥ ws) + (1 / 6) * ∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c +
        (1 / 2) * ∑ a, G i a * wf a + (1 / 6) * h3 i|
      ≤ |wf ⬝ᵥ (Hx i *ᵥ ws)| + (1 / 6) * |∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c| +
        (1 / 2) * |∑ a, G i a * wf a| + (1 / 6) * |h3 i| := by
        have e1 := abs_add_le (wf ⬝ᵥ (Hx i *ᵥ ws) +
          (1 / 6) * ∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c +
          (1 / 2) * ∑ a, G i a * wf a) ((1 / 6) * h3 i)
        have e2 := abs_add_le (wf ⬝ᵥ (Hx i *ᵥ ws) +
          (1 / 6) * ∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c) ((1 / 2) * ∑ a, G i a * wf a)
        have e3 := abs_add_le (wf ⬝ᵥ (Hx i *ᵥ ws))
          ((1 / 6) * ∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c)
        have c6 : ∀ y : ℝ, |(1 / 6 : ℝ) * y| = (1 / 6) * |y| := fun y => by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
        have c2 : ∀ y : ℝ, |(1 / 2 : ℝ) * y| = (1 / 2) * |y| := fun y => by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        rw [c6] at e1 e3
        rw [c2] at e2
        linarith
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right s1 hn1
        have := mul_le_mul_of_nonneg_right s2 hn3
        have := mul_le_mul_of_nonneg_right s3 (norm_nonneg wf)
        nlinarith

/-- An `L^p` bound for inputs dominated by `C₁‖f‖‖g‖ + C₂‖f‖³ + C₃‖f‖ + C₄`, by Hölder's
inequality: `‖u‖_p ≤ C₁‖f‖_{2p}‖g‖_{2p} + C₂‖f‖_{3p}³ + C₃‖f‖_p + C₄`. -/
theorem cubic_input_bounded [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {u : Ω → E} {f : Ω → F} {g : Ω → G} (hu : AEStronglyMeasurable u μ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {C1 C2 C3 C4 : ℝ}
    (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) (h3 : 0 ≤ C3) (h4 : 0 ≤ C4)
    (hpt' : ∀ ω, ‖u ω‖ ≤ C1 * (‖f ω‖ * ‖g ω‖) + C2 * ‖f ω‖ ^ 3 + C3 * ‖f ω‖ + C4) :
    eLpNorm u p μ ≤ ENNReal.ofReal C1 * (eLpNorm f (2 * p) μ * eLpNorm g (2 * p) μ) +
      ENNReal.ofReal C2 * eLpNorm f (p * 3) μ ^ (3 : ℝ) + ENNReal.ofReal C3 * eLpNorm f p μ +
        ENNReal.ofReal C4 := by
  have hm1 : AEStronglyMeasurable (fun ω => ‖f ω‖ * ‖g ω‖) μ := hf.norm.mul hg.norm
  have hm2 : AEStronglyMeasurable (fun ω => ‖f ω‖ ^ (3 : ℝ)) μ :=
    hf.norm.pow 3 |>.congr (Filter.Eventually.of_forall fun ω => by
      simp)
  have hle : eLpNorm u p μ ≤ eLpNorm (fun ω => C1 * (‖f ω‖ * ‖g ω‖) + C2 * ‖f ω‖ ^ (3 : ℝ) +
      C3 * ‖f ω‖ + C4) p μ :=
    eLpNorm_mono_ae_real hu (Filter.Eventually.of_forall fun ω => by
      have := hpt' ω
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact this)
  refine hle.trans ((eLpNorm_add_le hp).trans (add_le_add ((eLpNorm_add_le hp).trans
    (add_le_add ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_)) ?_)) ?_))
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun ω => ‖f ω‖ * ‖g ω‖) (c := C1)
      (hm1.const_mul C1) (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs C1, abs_of_nonneg h1]) p).trans ?_
    gcongr
    have hT : ENNReal.HolderTriple (2 * p) (2 * p) p := by
      constructor
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (μ := μ) (p := 2 * p) (q := 2 * p) (r := p)
      (fun x y : ℝ => x * y) 1 (by fun_prop) hf.norm hg.norm
      (Filter.Eventually.of_forall fun ω => by rw [nnnorm_mul, one_mul])
    rw [ENNReal.coe_one, one_mul, eLpNorm_norm f hf, eLpNorm_norm g hg] at this
    exact this
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun ω => ‖f ω‖ ^ (3 : ℝ)) (c := C2)
      (hm2.const_mul C2) (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs C2, abs_of_nonneg h2]) p).trans ?_
    rw [eLpNorm_norm_rpow f hf (by norm_num : (0 : ℝ) < 3),
      show ENNReal.ofReal 3 = 3 by norm_num]
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun ω => ‖f ω‖) (c := C3)
      (hf.norm.const_mul C3) (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs C3, abs_of_nonneg h3]) p).trans ?_
    rw [eLpNorm_norm f hf]
  · rw [eLpNorm_const _ (by positivity) (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_eq_ofReal h4]

/-- HM, (4.24e), p. 168, **mean-square stability of the pruned third-order system**: with
`‖h^kz‖ ≤ Ka^k‖z‖` (`a < 1`), `w̄^f` bounded in `L^p`, `L^{2p}` and `L^{3p}`, the second-order
component `w̄ˢ` bounded in `L^{2p}` (by `eq_4_24c_bounded` at `2p`, from `w̄^f` bounded in
`L^{4p}`), and `x̄^r_0 ∈ L^p`, the third-order component `x̄^r_t` is bounded in `L^p`. -/
theorem eq_4_24e_bounded [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : Matrix ι ι ℝ) {K a : ℝ}
    (hdec : Miao.RationalExpectations.HasGeomDecay h K a) (Hx : ι → Matrix κ κ ℝ)
    (T : ι → κ → κ → κ → ℝ) (G : ι → κ → ℝ) (h3 : ι → ℝ) (wf ws : ℕ → Ω → κ → ℝ)
    (xr : ℕ → Ω → ι → ℝ) (hwf : ∀ t, AEStronglyMeasurable (wf t) μ)
    (hws : ∀ t, AEStronglyMeasurable (ws t) μ) (hx0 : AEStronglyMeasurable (xr 0) μ)
    {W1 W2 W3 S b0 : ℝ} (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2) (hW3 : 0 ≤ W3) (hS : 0 ≤ S)
    (hb0 : 0 ≤ b0) (hf1 : ∀ t, eLpNorm (wf t) p μ ≤ ENNReal.ofReal W1)
    (hf2 : ∀ t, eLpNorm (wf t) (2 * p) μ ≤ ENNReal.ofReal W2)
    (hf3 : ∀ t, eLpNorm (wf t) (p * 3) μ ≤ ENNReal.ofReal W3)
    (hs2 : ∀ t, eLpNorm (ws t) (2 * p) μ ≤ ENNReal.ofReal S)
    (hB0 : eLpNorm (xr 0) p μ ≤ ENNReal.ofReal b0)
    (hrec : ∀ t ω, xr (t + 1) ω = h *ᵥ xr t ω + cubicInput Hx T G h3 (wf t ω) (ws t ω)) :
    ∃ M : ℝ, ∀ t, eLpNorm (xr t) p μ ≤ ENNReal.ofReal M := by
  set C1 := ∑ i, ∑ a, ∑ b, |Hx i a b|
  set C2 := (1 / 6) * (∑ i, ∑ a, ∑ b, ∑ c, |T i a b c|)
  set C3 := (1 / 2) * (∑ i, ∑ a, |G i a|)
  set C4 := (1 / 6) * ‖h3‖
  have h1 : 0 ≤ C1 := by positivity
  have h2 : 0 ≤ C2 := by positivity
  have h3' : 0 ≤ C3 := by positivity
  have h4 : 0 ≤ C4 := by positivity
  have hmeas : ∀ t, AEStronglyMeasurable (fun ω => cubicInput Hx T G h3 (wf t ω) (ws t ω)) μ :=
    fun t => by
      have hq : Continuous (Function.uncurry (cubicInput Hx T G h3)) := by
        unfold cubicInput Function.uncurry; fun_prop
      exact hq.comp_aestronglyMeasurable₂ (hwf t) (hws t)
  have hb : ∀ t, eLpNorm (fun ω => cubicInput Hx T G h3 (wf t ω) (ws t ω)) p μ ≤
      ENNReal.ofReal (C1 * (W2 * S) + C2 * W3 ^ 3 + C3 * W1 + C4) := fun t => by
    refine (cubic_input_bounded hp (hmeas t) (hwf t) (hws t) h1 h2 h3' h4
      fun ω => cubicInput_norm_le Hx T G h3 (wf t ω) (ws t ω)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) h4, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul h1,
      ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h3', ENNReal.ofReal_mul hW2]
    gcongr
    · exact hf2 t
    · exact hs2 t
    · calc eLpNorm (wf t) (p * 3) μ ^ (3 : ℝ) ≤ ENNReal.ofReal W3 ^ (3 : ℝ) :=
            ENNReal.rpow_le_rpow (hf3 t) (by norm_num)
        _ = ENNReal.ofReal (W3 ^ 3) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hW3 (by norm_num),
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · exact hf1 t
  exact ⟨_, pruned_linear_bounded hp h hdec xr _ hrec hx0 hmeas hb0 (by positivity) hB0 hb⟩

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytic second moments in the frequency domain

HM, §4.2.3, pp. 159–165. The population spectrum is AKMM's `specC`
(`s(ω) = (1/2π)Σₖγₖe^{−iωk}`, (4.13)), its inversion and the filter rule are AKMM's
`appx_inversion` and `appx_filtered_spectrum`.

* `eq_4_13_real`: for `γ₋ₖ = γₖ` the spectrum is real, `(1/2π)(γ₀ + 2Σ_{k≥1}γₖcos ωk)`;
  `eq_4_13_inversion`: `γₖ = ∫_{−π}^{π}s(ω)e^{iωk}dω`.
* `eq_4_14_filter`: the filter rule `s_X = |h(e^{−iω})|²s_Y` for `x_t = h(L)y_t` (finite filters).
  **Correction**: the book (p. 162) prints `s_Y = |h(e^{−iω})|²s_X`; `eq_4_14_printed_false` is a
  counterexample (the filter `x_t = 2y_t` of white noise).
* `specMat`, `eq_4_16`, `eq_4_17`: the spectral matrix of a vector process and its inversion;
  `spec_white_noise`: `S_ε = Σ/(2π)`; `eq_4_18`: `S_X = H(e^{−iω})S_YH(e^{iω})ᵀ`.
* `resolvent_isUnit`: `I − He^{−iω}` is invertible when the eigenvalues of `H` lie inside the
  unit circle; `eq_4_19_inv`, `eq_4_19_inv_transpose`, `eq_4_19`: the partitioned inverses and
  the spectrum of the first-order solution.
* `eq_4_20`, `eq_4_20_bounds`: the gain of the HP filter (AKMM's `hpGain`); `eq_4_21` names the
  filtered spectral matrix.
* `spec_periodic`, `eq_4_22_period`, `dft_orth`, `eq_4_22_exact`: the spectrum has period `2π`,
  so the integral over `[−π, π]` equals the integral over `[0, 2π]`; the left Riemann sum
  `(2π/N)Σⱼs(ωⱼ)e^{iωⱼk}` is the inverse DFT, and it is exact for a trigonometric polynomial of
  degree `M` when `N > 2M`.
-/

namespace HM.PerturbationApplications

open Complex Matrix MeasureTheory

/-- **(4.13)** (HM, p. 160), real form (p. 161): for a symmetric (`γ₋ₖ = γₖ`), absolutely
summable autocovariance sequence the spectrum is `(1/2π)(γ₀ + 2Σ_{k≥1}γₖcos(ωk))`. -/
theorem eq_4_13_real (γ : ℤ → ℝ) (hγ : Summable fun n => |γ n|) (hsym : ∀ n, γ (-n) = γ n)
    (ω : ℝ) :
    AKMM.RealBusinessCycles.specC γ ω =
      ((1 / (2 * Real.pi) * (γ 0 + 2 * ∑' k : ℕ, γ (k + 1) * Real.cos ((k + 1) * ω)) : ℝ) : ℂ) := by
  set f : ℤ → ℂ := fun n => (γ n : ℂ) * Complex.exp (((-(n * ω) : ℝ) : ℂ) * I) with hf
  have hfs : Summable f := by
    refine Summable.of_norm_bounded hγ fun n => le_of_eq ?_
    rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpair : ∀ n : ℕ, f n + f (-n) = ((2 * γ n * Real.cos (n * ω) : ℝ) : ℂ) := fun n => by
    simp only [hf, Int.cast_neg, Int.cast_natCast, hsym]
    rw [show (-(-(n : ℝ) * ω)) = n * ω by ring]
    have h1 := Complex.exp_mul_I ((-(n * ω) : ℝ) : ℂ)
    have h2 := Complex.exp_mul_I (((n * ω) : ℝ) : ℂ)
    rw [h1, h2]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hsn : Summable fun n : ℕ => 2 * γ n * Real.cos (n * ω) := by
    have : Summable fun n : ℕ => |γ n| := hγ.comp_injective Nat.cast_injective
    refine Summable.of_norm_bounded (this.mul_left 2) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    have := Real.abs_cos_le_one (n * ω)
    nlinarith [abs_nonneg (γ n)]
  have key := tsum_nat_add_neg hfs
  simp only [hpair] at key
  rw [← Complex.ofReal_tsum] at key
  unfold AKMM.RealBusinessCycles.specC
  change (1 / (2 * Real.pi) : ℂ) * ∑' n : ℤ, f n = _
  rw [show (∑' n : ℤ, f n) = ((∑' n : ℕ, 2 * γ n * Real.cos (n * ω) : ℝ) : ℂ) -
      f 0 from by rw [key]; ring]
  rw [hsn.tsum_eq_zero_add]
  simp only [hf, Int.cast_zero, zero_mul, neg_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, Nat.cast_zero, Real.cos_zero, Nat.cast_add, Nat.cast_one]
  rw [show (∑' b : ℕ, 2 * γ ((b : ℤ) + 1) * Real.cos (((b : ℝ) + 1) * ω)) =
      2 * ∑' k : ℕ, γ (k + 1) * Real.cos ((k + 1) * ω) from by
    rw [← tsum_mul_left]; congr 1; funext k; ring]
  push_cast
  ring

/-- HM, p. 161 (inversion, Hamilton Prop. 6.1): `γₖ = ∫_{−π}^{π}s(ω)e^{iωk}dω`. -/
theorem eq_4_13_inversion (γ : ℤ → ℝ) (hγ : Summable fun n => |γ n|) (k : ℤ) :
    ∫ ω in (-Real.pi)..Real.pi,
      AKMM.RealBusinessCycles.specC γ ω * Complex.exp ((((k : ℝ) * ω : ℝ) : ℂ) * I) = γ k :=
  AKMM.RealBusinessCycles.appx_inversion γ hγ k

/-- HM, p. 161–162, the filter rule, **corrected**: for the filtered process `x_t = h(L)y_t`
(a finite filter on the lags `J`), `s_X(ω) = h(e^{−iω})s_Y(ω)h(e^{iω}) = |h(e^{−iω})|²s_Y(ω)`.
The book's last display on p. 162 reverses the roles of `X` and `Y`. -/
theorem eq_4_14_filter (J : Finset ℤ) (c γ : ℤ → ℝ) (hγ : Summable fun n => |γ n|) (ω : ℝ) :
    AKMM.RealBusinessCycles.specC (AKMM.RealBusinessCycles.filtAutocov J c γ) ω =
      (Complex.normSq (AKMM.RealBusinessCycles.transferFn J c ω) : ℂ) *
        AKMM.RealBusinessCycles.specC γ ω := by
  rw [AKMM.RealBusinessCycles.appx_filtered_spectrum J c γ hγ ω,
    AKMM.RealBusinessCycles.appx_transfer_normSq]

/-- The autocovariances of white noise with variance `1`. -/
def whiteAutocov (n : ℤ) : ℝ := if n = 0 then 1 else 0

/-- The spectrum of unit white noise is `1/(2π)`. -/
theorem spec_white (ω : ℝ) : AKMM.RealBusinessCycles.specC whiteAutocov ω = 1 / (2 * Real.pi) := by
  unfold AKMM.RealBusinessCycles.specC
  rw [tsum_eq_single 0 fun n hn => by simp [whiteAutocov, hn]]
  simp [whiteAutocov]

/-- HM, p. 162, **the printed filter rule is false**: for `y` unit white noise and the filter
`x_t = 2y_t`, `s_X = 4s_Y = 2/π`, while the printed `s_Y = |h(e^{−iω})|²s_X` would require
`s_Y = 4s_X`, i.e. `s_Y = 16s_Y`, impossible since `s_Y = 1/(2π) ≠ 0`. -/
theorem eq_4_14_printed_false (ω : ℝ) :
    AKMM.RealBusinessCycles.specC whiteAutocov ω ≠
      (Complex.normSq (AKMM.RealBusinessCycles.transferFn {0} (fun _ => 2) ω) : ℂ) *
        AKMM.RealBusinessCycles.specC (AKMM.RealBusinessCycles.filtAutocov {0} (fun _ => 2)
          whiteAutocov) ω := by
  have hs : Summable fun n => |whiteAutocov n| := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [whiteAutocov, hn]
  rw [eq_4_14_filter _ _ _ hs, spec_white]
  have hT : AKMM.RealBusinessCycles.transferFn {0} (fun _ => 2) ω = 2 := by
    simp [AKMM.RealBusinessCycles.transferFn]
  rw [hT]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  norm_num [Complex.normSq_ofNat]
  field_simp
  norm_num

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **(4.16)** (HM, p. 162): the spectral matrix `S_Y(ω) = (1/2π)Σₖ Γₖe^{−iωk}` of a vector
process with autocovariance matrices `Γₖ`, entry by entry. -/
noncomputable def specMat (Γ : ℤ → Matrix n n ℝ) (ω : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => AKMM.RealBusinessCycles.specC (fun k => Γ k i j) ω

omit [Fintype n] [DecidableEq n] in
/-- **(4.16)** (HM, p. 162): the entries of the spectral matrix. -/
theorem eq_4_16 (Γ : ℤ → Matrix n n ℝ) (ω : ℝ) (i j : n) :
    specMat Γ ω i j = (1 / (2 * Real.pi) : ℂ) *
      ∑' k : ℤ, (Γ k i j : ℂ) * Complex.exp (((-(k * ω) : ℝ) : ℂ) * I) := rfl

omit [Fintype n] [DecidableEq n] in
/-- **(4.17)** (HM, p. 162): with absolutely summable entries, `Γₖ = ∫_{−π}^{π}S_Y(ω)e^{iωk}dω`
(entrywise). -/
theorem eq_4_17 (Γ : ℤ → Matrix n n ℝ) (hΓ : ∀ i j, Summable fun k => |Γ k i j|) (k : ℤ)
    (i j : n) :
    ∫ ω in (-Real.pi)..Real.pi, specMat Γ ω i j * Complex.exp ((((k : ℝ) * ω : ℝ) : ℂ) * I) =
      Γ k i j :=
  AKMM.RealBusinessCycles.appx_inversion (fun k => Γ k i j) (hΓ i j) k

/-- HM, p. 162: the autocovariances of vector white noise with covariance `Σ`. -/
def whiteMat (Sg : Matrix n n ℝ) (k : ℤ) : Matrix n n ℝ := if k = 0 then Sg else 0

omit [Fintype n] [DecidableEq n] in
/-- HM, p. 162: the spectral matrix of vector white noise is `S_ε = Σ/(2π)`. -/
theorem spec_white_noise (Sg : Matrix n n ℝ) (ω : ℝ) :
    specMat (whiteMat Sg) ω = (1 / (2 * Real.pi) : ℂ) • Sg.map (fun x => (x : ℂ)) := by
  ext i j
  simp only [specMat, of_apply, AKMM.RealBusinessCycles.specC, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  rw [tsum_eq_single 0 fun k hk => by simp [whiteMat, hk]]
  simp [whiteMat]

/-- The transfer matrix `H(e^{−iω}) = Σ_{j∈J}H_je^{−iωj}` of a finite matrix filter. -/
noncomputable def transferMat (J : Finset ℤ) (Hf : ℤ → Matrix n n ℝ) (ω : ℝ) : Matrix n n ℂ :=
  ∑ j ∈ J, Complex.exp (((-(j * ω) : ℝ) : ℂ) * I) • (Hf j).map (fun x => (x : ℂ))

/-- The autocovariances `Γˣₖ = Σ_{p,q∈J}H_pΓ_{k−p+q}H_qᵀ` of `x_t = Σ_{j∈J}H_jy_{t−j}`. -/
def filtAutocovMat (J : Finset ℤ) (Hf : ℤ → Matrix n n ℝ) (Γ : ℤ → Matrix n n ℝ) (k : ℤ) :
    Matrix n n ℝ :=
  ∑ p ∈ J, ∑ q ∈ J, Hf p * Γ (k - p + q) * (Hf q)ᵀ

omit [DecidableEq n] in
/-- **(4.18)** (HM, p. 163, Hamilton [10.4.43]): for `x_t = H(L)y_t` with a finite matrix
filter, `S_X(ω) = H(e^{−iω})S_Y(ω)H(e^{iω})ᵀ`. -/
theorem eq_4_18 (J : Finset ℤ) (Hf : ℤ → Matrix n n ℝ) (Γ : ℤ → Matrix n n ℝ)
    (hΓ : ∀ a b, Summable fun k => |Γ k a b|) (ω : ℝ) :
    specMat (filtAutocovMat J Hf Γ) ω =
      transferMat J Hf ω * specMat Γ ω * (transferMat J Hf (-ω))ᵀ := by
  set E : ℤ → ℂ := fun m => Complex.exp (((-(m * ω) : ℝ) : ℂ) * I) with hE
  have hEadd : ∀ m j l : ℤ, E (m + (j - l)) = E m * E j * E (-l) := fun m j l => by
    simp only [hE, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum1 : ∀ (p q : ℤ) (a b : n) (c : ℝ),
      Summable fun k : ℤ => ((c * Γ (k - p + q) a b : ℝ) : ℂ) * E k := fun p q a b c => by
    have hs : Summable fun k : ℤ => |c| * |Γ (k + (q - p)) a b| :=
      ((hΓ a b).comp_injective (add_left_injective (q - p))).mul_left _
    refine Summable.of_norm_bounded hs fun k => le_of_eq ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, show k - p + q = k + (q - p) by ring]
  have inner : ∀ (p q : ℤ) (a b : n) (c : ℝ),
      ∑' k : ℤ, ((c * Γ (k - p + q) a b : ℝ) : ℂ) * E k =
        (c : ℂ) * E p * E (-q) * ∑' m : ℤ, (Γ m a b : ℂ) * E m := fun p q a b c => by
    rw [← (Equiv.addRight (p - q)).tsum_eq, ← tsum_mul_left]
    congr 1
    funext m
    simp only [Equiv.coe_addRight, hEadd]
    rw [show m + (p - q) - p + q = m by ring]
    push_cast
    ring
  have hT : ∀ (ω' : ℝ) (a b : n), transferMat J Hf ω' a b =
      ∑ p ∈ J, Complex.exp (((-(p * ω') : ℝ) : ℂ) * I) * (Hf p a b : ℂ) := fun ω' a b => by
    rw [transferMat, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hF : ∀ (k : ℤ) (i j : n), filtAutocovMat J Hf Γ k i j =
      ∑ p ∈ J, ∑ q ∈ J, ∑ a, ∑ b, Hf p i a * Hf q j b * Γ (k - p + q) a b := fun k i j => by
    simp only [filtAutocovMat, Matrix.sum_apply, mul_apply, transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  ext i j
  rw [mul_apply]
  simp only [specMat, of_apply, AKMM.RealBusinessCycles.specC, hF, mul_apply, transpose_apply,
    hT]
  have e1 : ∀ k : ℤ, ((∑ p ∈ J, ∑ q ∈ J, ∑ a, ∑ b, Hf p i a * Hf q j b * Γ (k - p + q) a b :
      ℝ) : ℂ) * E k = ∑ p ∈ J, ∑ q ∈ J, ∑ a, ∑ b,
        ((Hf p i a * Hf q j b * Γ (k - p + q) a b : ℝ) : ℂ) * E k := fun k => by
    push_cast
    simp only [Finset.sum_mul]
  simp only [show ∀ k : ℤ, Complex.exp (((-(k * ω) : ℝ) : ℂ) * I) = E k from fun _ => rfl]
  simp only [e1]
  have hswap : (∑' k : ℤ, ∑ p ∈ J, ∑ q ∈ J, ∑ a, ∑ b,
      ((Hf p i a * Hf q j b * Γ (k - p + q) a b : ℝ) : ℂ) * E k) =
      ∑ p ∈ J, ∑ q ∈ J, ∑ a, ∑ b,
        ∑' k : ℤ, ((Hf p i a * Hf q j b * Γ (k - p + q) a b : ℝ) : ℂ) * E k := by
    rw [Summable.tsum_finsetSum fun p _ => summable_sum fun q _ => summable_sum fun a _ =>
      summable_sum fun b _ => hsum1 p q a b _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Summable.tsum_finsetSum fun q _ => summable_sum fun a _ =>
      summable_sum fun b _ => hsum1 p q a b _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => hsum1 p q a b _]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Summable.tsum_finsetSum fun b _ => hsum1 p q a b _
  rw [hswap]
  simp only [inner]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, q, 2, p]; rw [Finset.sum_comm]
  conv_lhs => enter [2, q]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, b, 2, q]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [hE, neg_neg, Int.cast_neg, neg_mul, mul_neg]
  push_cast
  ring_nf

/-- HM, p. 163: `I − He^{−iω}` is invertible when all eigenvalues of `H` lie inside the unit
circle (an eigenvector `v = e^{−iω}Hv` would give the eigenvalue `e^{iω}` of modulus one). -/
theorem resolvent_isUnit (H : Matrix n n ℝ)
    (hH : Miao.RationalExpectations.IsStableMatrix (H.map Complex.ofRealHom)) (ω : ℝ) :
    IsUnit (1 - Complex.exp (((-ω : ℝ) : ℂ) * I) • H.map Complex.ofRealHom) := by
  rw [← mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra hne
  set e := Complex.exp (((-ω : ℝ) : ℂ) * I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hd : u - v ≠ 0 := sub_ne_zero.mpr hne
  have h0 : (1 - e • H.map Complex.ofRealHom) *ᵥ (u - v) = 0 := by
    rw [mulVec_sub, huv, sub_self]
  rw [sub_mulVec, one_mulVec, sub_eq_zero, smul_mulVec] at h0
  have hev : Module.End.HasEigenvalue (Matrix.toLin' (H.map Complex.ofRealHom)) e⁻¹ := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := u - v) ⟨?_, hd⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    have : H.map Complex.ofRealHom *ᵥ (u - v) = e⁻¹ • (e • H.map Complex.ofRealHom *ᵥ (u - v)) :=
      by rw [smul_smul, inv_mul_cancel₀ he0, one_smul]
    rw [this, ← h0]
  have hn := hH _ hev
  rw [norm_inv, he, Complex.norm_exp_ofReal_mul_I, inv_one] at hn
  exact lt_irrefl _ hn

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **(4.19)** (HM, p. 163, the partitioned inverse (12.14)): with
`A₁₁ = (I − Hxxe^{−iω})⁻¹` and `A₂₂ = (I − Re^{−iω})⁻¹`,
`[I − Hxxe^{−iω}, −Hzxe^{−iω}; 0, I − Re^{−iω}]⁻¹ = [A₁₁, A₁₁Hzxe^{−iω}A₂₂; 0, A₂₂]`. -/
theorem eq_4_19_inv (Hxx : Matrix n n ℂ) (Hzx : Matrix n m ℂ) (R : Matrix m m ℂ) (e : ℂ)
    (h1 : IsUnit (1 - e • Hxx)) (h2 : IsUnit (1 - e • R)) :
    (fromBlocks (1 - e • Hxx) (-(e • Hzx)) 0 (1 - e • R))⁻¹ =
      fromBlocks (1 - e • Hxx)⁻¹ ((1 - e • Hxx)⁻¹ * (e • Hzx) * (1 - e • R)⁻¹) 0
        (1 - e • R)⁻¹ := by
  have h1' : IsUnit (1 - e • Hxx).det := (isUnit_iff_isUnit_det _).mp h1
  have h2' : IsUnit (1 - e • R).det := (isUnit_iff_isUnit_det _).mp h2
  refine Matrix.inv_eq_right_inv ?_
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · simp [mul_nonsing_inv _ h1']
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ h1', Matrix.one_mul,
      Matrix.neg_mul, add_neg_cancel]
  · simp
  · simp [mul_nonsing_inv _ h2']

/-- HM, p. 164: the inverse of the transposed (lower block-triangular) matrix,
`[I − Hxxᵀe^{iω}, 0; −Hzxᵀe^{iω}, I − Rᵀe^{iω}]⁻¹ = [Ā₁₁, 0; Ā₂₂Hzxᵀe^{iω}Ā₁₁, Ā₂₂]`. -/
theorem eq_4_19_inv_transpose (Hxx : Matrix n n ℂ) (Hzx : Matrix n m ℂ) (R : Matrix m m ℂ)
    (e : ℂ) (h1 : IsUnit (1 - e • Hxxᵀ)) (h2 : IsUnit (1 - e • Rᵀ)) :
    (fromBlocks (1 - e • Hxxᵀ) 0 (-(e • Hzxᵀ)) (1 - e • Rᵀ))⁻¹ =
      fromBlocks (1 - e • Hxxᵀ)⁻¹ 0 ((1 - e • Rᵀ)⁻¹ * (e • Hzxᵀ) * (1 - e • Hxxᵀ)⁻¹)
        (1 - e • Rᵀ)⁻¹ := by
  have h1' : IsUnit (1 - e • Hxxᵀ).det := (isUnit_iff_isUnit_det _).mp h1
  have h2' : IsUnit (1 - e • Rᵀ).det := (isUnit_iff_isUnit_det _).mp h2
  refine Matrix.inv_eq_right_inv ?_
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · simp [mul_nonsing_inv _ h1']
  · simp
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ h2', Matrix.one_mul,
      Matrix.neg_mul, neg_add_cancel]
  · simp [mul_nonsing_inv _ h2']

omit [DecidableEq n] [DecidableEq m] in
/-- **(4.19)** (HM, p. 164): since `Σν` has only the lower-right block `Σ`, the spectrum
`(1/2π)H(e^{−iω})ΣνH(e^{iω})ᵀ` of the first-order solution is `(1/2π)[A₁₂; A₂₂]Σ[Ā₂₁ Ā₂₂]`. -/
theorem eq_4_19 (A11 : Matrix n n ℂ) (A12 : Matrix n m ℂ) (A22 : Matrix m m ℂ)
    (B11 : Matrix n n ℂ) (B21 : Matrix m n ℂ) (B22 : Matrix m m ℂ) (Sg : Matrix m m ℂ) :
    fromBlocks A11 A12 0 A22 * fromBlocks 0 0 0 Sg * fromBlocks B11 0 B21 B22 =
      fromBlocks (A12 * Sg * B21) (A12 * Sg * B22) (A22 * Sg * B21) (A22 * Sg * B22) := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- **(4.20)** (HM, p. 164, King and Rebelo): the frequency response of the HP cyclical filter,
`λx/(1 + λx)` with `x = (1 − e^{−iω})²(1 − e^{iω})²`, is the real number
`|B(ω)| = 4λ[1 − cos ω]²/(1 + 4λ[1 − cos ω]²)` (AKMM's `hpGain`). -/
theorem eq_4_20 (lam ω : ℝ) :
    lam * ((1 - Complex.exp (-ω * I)) ^ 2 * (1 - Complex.exp (ω * I)) ^ 2) /
      (1 + lam * ((1 - Complex.exp (-ω * I)) ^ 2 * (1 - Complex.exp (ω * I)) ^ 2)) =
      (AKMM.RealBusinessCycles.hpGain lam ω : ℂ) :=
  AKMM.RealBusinessCycles.appx_hp_gain_eq lam ω

/-- HM, (4.20), p. 164: for `λ ≥ 0` the HP gain lies in `[0, 1)`. -/
theorem eq_4_20_bounds {lam : ℝ} (hlam : 0 ≤ lam) (ω : ℝ) :
    0 ≤ AKMM.RealBusinessCycles.hpGain lam ω ∧ AKMM.RealBusinessCycles.hpGain lam ω < 1 :=
  AKMM.RealBusinessCycles.appx_hp_gain_bounds hlam ω

/-- **(4.21)** (HM, p. 164): the spectral matrix of the HP-filtered process,
`S^{HP}_w(ω) = |B(ω)|²S_w(ω)`. -/
noncomputable def eq_4_21 (lam : ℝ) (Sw : ℝ → Matrix n n ℂ) (ω : ℝ) : Matrix n n ℂ :=
  ((AKMM.RealBusinessCycles.hpGain lam ω ^ 2 : ℝ) : ℂ) • Sw ω

/-- HM, p. 164: the spectrum is periodic with period `2π`. -/
theorem spec_periodic (γ : ℤ → ℝ) :
    Function.Periodic (AKMM.RealBusinessCycles.specC γ) (2 * Real.pi) := by
  intro ω
  unfold AKMM.RealBusinessCycles.specC
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  rw [show (-(k * (ω + 2 * Real.pi)) : ℝ) = -(k * ω) + (-k : ℤ) * (2 * Real.pi) by push_cast; ring]
  push_cast
  rw [add_mul, Complex.exp_add, show (-(k : ℂ) * (2 * Real.pi) * I) = ((-k : ℤ) : ℂ) *
      (2 * Real.pi * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- HM, p. 165: by periodicity, `∫_{−π}^{π}s(ω)e^{iωk}dω = ∫_0^{2π}s(ω)e^{iωk}dω`. -/
theorem eq_4_22_period (γ : ℤ → ℝ) (k : ℤ) :
    ∫ ω in (-Real.pi)..Real.pi,
        AKMM.RealBusinessCycles.specC γ ω * Complex.exp ((((k : ℝ) * ω : ℝ) : ℂ) * I) =
      ∫ ω in (0 : ℝ)..(2 * Real.pi),
        AKMM.RealBusinessCycles.specC γ ω * Complex.exp ((((k : ℝ) * ω : ℝ) : ℂ) * I) := by
  have hper : Function.Periodic (fun ω => AKMM.RealBusinessCycles.specC γ ω *
      Complex.exp ((((k : ℝ) * ω : ℝ) : ℂ) * I)) (2 * Real.pi) := by
    intro ω
    simp only
    rw [spec_periodic γ ω]
    congr 1
    rw [show ((k : ℝ) * (ω + 2 * Real.pi) : ℝ) = k * ω + (k : ℤ) * (2 * Real.pi) by ring]
    push_cast
    rw [add_mul, Complex.exp_add, show ((k : ℂ) * (2 * Real.pi) * I) = (k : ℂ) *
        (2 * Real.pi * I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at this
  exact this

/-- HM, p. 165, the discrete orthogonality behind the inverse DFT: with `ωⱼ = 2πj/N`,
`Σ_{j<N}e^{iωⱼr} = N` if `N ∣ r` and `0` otherwise. -/
theorem dft_orth {N : ℕ} (hN : N ≠ 0) (r : ℤ) :
    ∑ j ∈ Finset.range N, Complex.exp (2 * Real.pi * I * j * r / N) =
      if (N : ℤ) ∣ r then (N : ℂ) else 0 := by
  have hz := Complex.isPrimitiveRoot_exp N hN
  set ζ := Complex.exp (2 * Real.pi * I / N) with hζ
  have hterm : ∀ j : ℕ, Complex.exp (2 * Real.pi * I * j * r / N) = (ζ ^ r) ^ j := fun j => by
    rw [hζ, ← zpow_natCast, ← _root_.zpow_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  simp only [hterm]
  split_ifs with hd
  · rw [(hz.zpow_eq_one_iff_dvd r).mpr hd]
    simp
  · have hne : ζ ^ r ≠ 1 := fun h => hd ((hz.zpow_eq_one_iff_dvd r).mp h)
    rw [geom_sum_eq hne, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
      show ζ ^ (N : ℤ) = 1 from by rw [zpow_natCast]; exact hz.pow_eq_one]
    simp

/-- A trigonometric polynomial spectrum `(1/2π)Σ_{|m|≤M}γ_me^{−iωm}`. -/
noncomputable def trigSpec (M : ℕ) (γ : ℤ → ℝ) (ω : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
    (γ m : ℂ) * Complex.exp (((-(m * ω) : ℝ) : ℂ) * I)

/-- **(4.22)** (HM, p. 164–165), exactness of the inverse DFT: if the spectrum is a
trigonometric polynomial of degree `M` and `N > 2M`, the left Riemann sum
`(2π/N)Σ_{j<N}s(ωⱼ)e^{iωⱼk}` recovers `γₖ` exactly for `|k| ≤ M`. -/
theorem eq_4_22_exact (M N : ℕ) (hN : 2 * M < N) (γ : ℤ → ℝ) (k : ℤ) (hk : |k| ≤ M) :
    (2 * Real.pi / N : ℂ) * ∑ j ∈ Finset.range N,
      trigSpec M γ (2 * Real.pi * j / N) * Complex.exp ((((k : ℝ) * (2 * Real.pi * j / N) : ℝ) :
        ℂ) * I) = γ k := by
  have hN0 : N ≠ 0 := by omega
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hprod : ∀ (j : ℕ) (m : ℤ), Complex.exp (((-(m * (2 * Real.pi * j / N)) : ℝ) : ℂ) * I) *
      Complex.exp ((((k : ℝ) * (2 * Real.pi * j / N) : ℝ) : ℂ) * I) =
      Complex.exp (2 * Real.pi * I * j * (k - m) / N) := fun j m => by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  unfold trigSpec
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, ∑ j ∈ Finset.range N,
      (2 * Real.pi / N : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ((γ m : ℂ) *
        Complex.exp (((-(m * (2 * Real.pi * j / N)) : ℝ) : ℂ) * I)) *
          Complex.exp ((((k : ℝ) * (2 * Real.pi * j / N) : ℝ) : ℂ) * I)) =
      if m = k then (γ k : ℂ) else 0 := fun m hm => by
    have : ∀ j : ℕ, (2 * Real.pi / N : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ((γ m : ℂ) *
        Complex.exp (((-(m * (2 * Real.pi * j / N)) : ℝ) : ℂ) * I)) *
          Complex.exp ((((k : ℝ) * (2 * Real.pi * j / N) : ℝ) : ℂ) * I)) =
        ((γ m : ℂ) / N) * Complex.exp (2 * Real.pi * I * j * ((k - m : ℤ) : ℂ) / N) := fun j => by
      rw [mul_assoc, mul_assoc, hprod]
      push_cast
      field_simp
    simp only [this, ← Finset.mul_sum, dft_orth hN0]
    rw [Finset.mem_Icc] at hm
    rw [abs_le] at hk
    by_cases hmk : m = k
    · subst hmk; simp [hNc]
    · have hnd : ¬ (N : ℤ) ∣ (k - m) := by
        rintro ⟨c, hc⟩
        have hne : c ≠ 0 := by rintro rfl; apply hmk; linarith
        rcases lt_or_gt_of_ne hne with hc0 | hc0
        · nlinarith
        · nlinarith
      simp [hnd, hmk]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  rw [abs_le] at hk
  simp [Finset.mem_Icc, hk.1, hk.2]

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The third-order policy function of the Ramsey model (Figure 4.1)

HM, §4.2.4, pp. 166–167. With `Y = K^α`, log utility and full depreciation the policy function
is `K_{t+1} = g(K_t) = αβK_t^α` (1.20), with stationary point `K = (αβ)^{1/(1−α)}`. Its
third-order Taylor polynomial at `K` is
`ĥ(K_t) = K + a₁(K_t − K) + (a₂/2)(K_t − K)² + (a₃/6)(K_t − K)³`.

* `ramsey_fixed`, `ramsey_deriv1`–`ramsey_deriv3`, `ramsey_a1`–`ramsey_a3`: the printed
  coefficients `a₁ = α²βK^{α−1}`, `a₂ = (α − 1)α²βK^{α−2}`, `a₃ = (α − 2)(α − 1)α²βK^{α−3}` are
  the derivatives of `g` at `K`, and `a₁ = α`, `a₂ = α(α − 1)/K`, `a₃ = α(α − 1)(α − 2)/K²`.
* `hhat_strictMono`: `ĥ` is strictly increasing (its derivative has negative discriminant).
* `hhat_sub_self`, `hhat_K2`, `hhat_fixed_iff`: `ĥ(x) − x = (α − 1)(x − K)r((x − K)/K)` with a
  concave quadratic `r`; besides `K` there is exactly one further positive fixed point
  `K₂ > K` (and one negative one).
* `hhat_converges`: from every start in `(0, K₂)` the iterates of `ĥ` converge to `K`;
  `hhat_diverges`: from every start to the right of `K₂` they diverge to `+∞` (the book's
  claims about Figure 4.1, proved for all `α ∈ (0, 1)`, `β > 0`).
-/

namespace HM.PerturbationApplications

open Filter Topology Set

/-- The stationary capital stock `K = (αβ)^{1/(1−α)}` of the Ramsey model with `g(K) = αβK^α`. -/
noncomputable def ramseyK (α β : ℝ) : ℝ := (α * β) ^ (1 / (1 - α))

variable {α β : ℝ}

theorem ramseyK_pos (hα : 0 < α) (hβ : 0 < β) : 0 < ramseyK α β :=
  Real.rpow_pos_of_pos (mul_pos hα hβ) _

/-- `K^{α−1} = 1/(αβ)`. -/
theorem ramseyK_rpow (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    ramseyK α β ^ (α - 1) = (α * β)⁻¹ := by
  unfold ramseyK
  have h1 : (1 : ℝ) - α ≠ 0 := by linarith
  rw [← Real.rpow_mul (mul_pos hα hβ).le, show 1 / (1 - α) * (α - 1) = -1 by
    field_simp; ring, Real.rpow_neg_one]

/-- HM, p. 166: `K = (αβ)^{1/(1−α)}` is the stationary solution, `αβK^α = K`. -/
theorem ramsey_fixed (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    α * β * ramseyK α β ^ α = ramseyK α β := by
  have hK := ramseyK_pos hα hβ
  have h := ramseyK_rpow hα hα1 hβ
  rw [Real.rpow_sub hK, Real.rpow_one] at h
  have hαβ : α * β ≠ 0 := (mul_pos hα hβ).ne'
  field_simp at h
  linarith

/-- The first derivative of `g(x) = αβx^α`: `α²βx^{α−1}`. -/
theorem ramsey_deriv1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => α * β * y ^ α) (α ^ 2 * β * x ^ (α - 1)) x := by
  have := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).const_mul (α * β)
  convert this using 1
  ring

/-- The second derivative: `(α − 1)α²βx^{α−2}`. -/
theorem ramsey_deriv2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => α ^ 2 * β * y ^ (α - 1)) ((α - 1) * α ^ 2 * β * x ^ (α - 2)) x := by
  have := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')).const_mul (α ^ 2 * β)
  convert this using 1
  rw [show α - 1 - 1 = α - 2 by ring]
  ring

/-- The third derivative: `(α − 2)(α − 1)α²βx^{α−3}`. -/
theorem ramsey_deriv3 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => (α - 1) * α ^ 2 * β * y ^ (α - 2))
      ((α - 2) * (α - 1) * α ^ 2 * β * x ^ (α - 3)) x := by
  have := (Real.hasDerivAt_rpow_const (p := α - 2) (Or.inl hx.ne')).const_mul
    ((α - 1) * α ^ 2 * β)
  convert this using 1
  rw [show α - 2 - 1 = α - 3 by ring]
  ring

/-- HM, p. 166: `a₁ = α²βK^{α−1} = α`. -/
theorem ramsey_a1 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    α ^ 2 * β * ramseyK α β ^ (α - 1) = α := by
  rw [ramseyK_rpow hα hα1 hβ]
  field_simp

/-- HM, p. 166: `a₂ = (α − 1)α²βK^{α−2} = α(α − 1)/K`. -/
theorem ramsey_a2 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    (α - 1) * α ^ 2 * β * ramseyK α β ^ (α - 2) = α * (α - 1) / ramseyK α β := by
  have hK := ramseyK_pos hα hβ
  rw [show α - 2 = (α - 1) - 1 by ring, Real.rpow_sub hK, Real.rpow_one,
    ramseyK_rpow hα hα1 hβ]
  field_simp

/-- HM, p. 166: `a₃ = (α − 2)(α − 1)α²βK^{α−3} = α(α − 1)(α − 2)/K²`. -/
theorem ramsey_a3 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    (α - 2) * (α - 1) * α ^ 2 * β * ramseyK α β ^ (α - 3) =
      α * (α - 1) * (α - 2) / ramseyK α β ^ 2 := by
  have hK := ramseyK_pos hα hβ
  rw [show α - 3 = (α - 1) - 2 by ring, Real.rpow_sub hK, ramseyK_rpow hα hα1 hβ,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- HM, p. 166: the third-order approximate policy function
`ĥ(x) = K + α(x − K) + (a₂/2)(x − K)² + (a₃/6)(x − K)³`, with `a₂ = α(α − 1)/K`,
`a₃ = α(α − 1)(α − 2)/K²`, written in terms of `K` and `α`. -/
noncomputable def hhat (α K x : ℝ) : ℝ :=
  K + α * (x - K) + α * (α - 1) / K / 2 * (x - K) ^ 2 +
    α * (α - 1) * (α - 2) / K ^ 2 / 6 * (x - K) ^ 3

/-- The quadratic `r(u) = 1 + (α/2)u + (α(α − 2)/6)u²` that governs the fixed points. -/
noncomputable def hhatR (α u : ℝ) : ℝ := 1 + α / 2 * u + α * (α - 2) / 6 * u ^ 2

/-- `ĥ(x) − x = (α − 1)(x − K)r((x − K)/K)`. -/
theorem hhat_sub_self {K : ℝ} (hK : 0 < K) (x : ℝ) :
    hhat α K x - x = (α - 1) * (x - K) * hhatR α ((x - K) / K) := by
  unfold hhat hhatR
  field_simp
  ring

/-- The positive root `u₂ = (α/2 + √(α²/4 + 4c))/(2c)`, `c = α(2 − α)/6`, of `r`. -/
noncomputable def hhatU2 (α : ℝ) : ℝ :=
  (α / 2 + Real.sqrt (α ^ 2 / 4 + 4 * (α * (2 - α) / 6))) / (2 * (α * (2 - α) / 6))

theorem hhatU2_pos (hα : 0 < α) (hα1 : α < 1) : 0 < hhatU2 α := by
  unfold hhatU2
  have hc : 0 < α * (2 - α) / 6 := by nlinarith
  positivity

theorem hhatR_U2 (hα : 0 < α) (hα1 : α < 1) : hhatR α (hhatU2 α) = 0 := by
  have hc : 0 < α * (2 - α) / 6 := by nlinarith
  set c := α * (2 - α) / 6 with hcdef
  set s := Real.sqrt (α ^ 2 / 4 + 4 * c) with hs
  have hs2 : s ^ 2 = α ^ 2 / 4 + 4 * c := Real.sq_sqrt (by positivity)
  have hr : hhatR α (hhatU2 α) = 1 + α / 2 * hhatU2 α - c * hhatU2 α ^ 2 := by
    unfold hhatR; rw [hcdef]; ring
  rw [hr]
  unfold hhatU2
  rw [← hcdef, ← hs]
  field_simp
  nlinarith [hs2]

/-- `r(u) > 0` strictly between the roots: on `[−1, u₂)`. -/
theorem hhatR_pos {u : ℝ} (hα : 0 < α) (hα1 : α < 1) (hu1 : -1 ≤ u) (hu2 : u < hhatU2 α) :
    0 < hhatR α u := by
  have h2 := hhatR_U2 hα hα1
  have hU := hhatU2_pos hα hα1
  unfold hhatR at h2 ⊢
  have hm1 : 0 < 1 + α / 2 * (-1) + α * (α - 2) / 6 * (-1) ^ 2 := by nlinarith
  have hcon : α * (α - 2) / 6 < 0 := by nlinarith
  set v := hhatU2 α
  have key : (1 + α / 2 * u + α * (α - 2) / 6 * u ^ 2) * (v + 1) =
      α * (α - 2) / 6 * (u + 1) * (u - v) * (v + 1) +
        (1 + α / 2 * (-1) + α * (α - 2) / 6 * (-1) ^ 2) * (v - u) +
          (1 + α / 2 * v + α * (α - 2) / 6 * v ^ 2) * (u + 1) := by ring
  rw [h2, zero_mul, add_zero] at key
  have t1 : 0 ≤ α * (α - 2) / 6 * (u + 1) * (u - v) * (v + 1) := by
    have : 0 ≤ α * (α - 2) / 6 * (u + 1) * (u - v) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hcon.le (by linarith))
        (by linarith)
    exact mul_nonneg this (by linarith)
  have t2 : 0 < (1 + α / 2 * (-1) + α * (α - 2) / 6 * (-1) ^ 2) * (v - u) :=
    mul_pos hm1 (by linarith)
  have hpos : 0 < (1 + α / 2 * u + α * (α - 2) / 6 * u ^ 2) * (v + 1) := by linarith
  exact pos_of_mul_pos_left hpos (by linarith)

/-- `r(u) < 0` to the right of `u₂`. -/
theorem hhatR_neg {u : ℝ} (hα : 0 < α) (hα1 : α < 1) (hu : hhatU2 α < u) : hhatR α u < 0 := by
  have h2 := hhatR_U2 hα hα1
  have hU := hhatU2_pos hα hα1
  unfold hhatR at h2 ⊢
  have hcon : α * (α - 2) / 6 < 0 := by nlinarith
  set v := hhatU2 α
  have key : (1 + α / 2 * u + α * (α - 2) / 6 * u ^ 2) * v =
      α * (α - 2) / 6 * u * (u - v) * v + (1 + α / 2 * 0 + α * (α - 2) / 6 * 0 ^ 2) * (v - u) +
        (1 + α / 2 * v + α * (α - 2) / 6 * v ^ 2) * u := by ring
  rw [h2, zero_mul, add_zero] at key
  have t1 : α * (α - 2) / 6 * u * (u - v) * v < 0 := by
    have : α * (α - 2) / 6 * u < 0 := mul_neg_of_neg_of_pos hcon (by linarith)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this (by linarith)) hU
  have t2 : (1 + α / 2 * 0 + α * (α - 2) / 6 * 0 ^ 2) * (v - u) < 0 := by
    norm_num; linarith
  have hneg : (1 + α / 2 * u + α * (α - 2) / 6 * u ^ 2) * v < 0 := by linarith
  by_contra hc
  push Not at hc
  exact absurd hneg (not_lt.mpr (mul_nonneg hc hU.le))

/-- HM, p. 166: the second fixed point `K₂ = K(1 + u₂) > K` of the cubic `ĥ`. -/
noncomputable def hhatK2 (α K : ℝ) : ℝ := K * (1 + hhatU2 α)

/-- HM, p. 166: `K₂ > K` and `ĥ(K₂) = K₂`. -/
theorem hhat_K2 {K : ℝ} (hK : 0 < K) (hα : 0 < α) (hα1 : α < 1) :
    K < hhatK2 α K ∧ hhat α K (hhatK2 α K) = hhatK2 α K := by
  have hU := hhatU2_pos hα hα1
  refine ⟨by unfold hhatK2; nlinarith, ?_⟩
  have h := hhat_sub_self (α := α) hK (hhatK2 α K)
  rw [show (hhatK2 α K - K) / K = hhatU2 α by unfold hhatK2; field_simp; ring,
    hhatR_U2 hα hα1, mul_zero] at h
  linarith

/-- HM, p. 166: on the positive axis the fixed points of `ĥ` are exactly `K` and `K₂`. -/
theorem hhat_fixed_iff {K x : ℝ} (hK : 0 < K) (hα : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    hhat α K x = x ↔ x = K ∨ x = hhatK2 α K := by
  have h := hhat_sub_self (α := α) hK x
  constructor
  · intro hfix
    rw [hfix, sub_self] at h
    rcases lt_trichotomy x K with hlt | heq | hgt
    · have hr : 0 < hhatR α ((x - K) / K) := hhatR_pos hα hα1
        (by rw [le_div_iff₀ hK]; linarith) (by
          have := hhatU2_pos hα hα1
          rw [div_lt_iff₀ hK]; nlinarith)
      have : (α - 1) * (x - K) * hhatR α ((x - K) / K) ≠ 0 := by
        apply mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hr.ne'
      exact absurd h.symm this
    · exact Or.inl heq
    · right
      rcases lt_trichotomy ((x - K) / K) (hhatU2 α) with h1 | h1 | h1
      · have hr := hhatR_pos hα hα1 (u := (x - K) / K)
          (by rw [le_div_iff₀ hK]; linarith) h1
        have : (α - 1) * (x - K) * hhatR α ((x - K) / K) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hr.ne'
        exact absurd h.symm this
      · unfold hhatK2; rw [← h1]; field_simp; ring
      · have hr := hhatR_neg hα hα1 h1
        have : (α - 1) * (x - K) * hhatR α ((x - K) / K) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hr.ne
        exact absurd h.symm this
  · rintro (rfl | rfl)
    · unfold hhat; ring
    · exact (hhat_K2 hK hα hα1).2

/-- The derivative of `ĥ`. -/
theorem hhat_hasDerivAt (K x : ℝ) :
    HasDerivAt (hhat α K) (α + α * (α - 1) / K * (x - K) +
      α * (α - 1) * (α - 2) / K ^ 2 / 2 * (x - K) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => y - K) 1 x := (hasDerivAt_id x).sub_const K
  have := (((h1.const_mul α).const_add K).add ((h1.pow 2).const_mul (α * (α - 1) / K / 2))).add
    ((h1.pow 3).const_mul (α * (α - 1) * (α - 2) / K ^ 2 / 6))
  convert this using 1
  · funext y; simp only [Pi.add_apply, Pi.pow_apply]; unfold hhat; ring
  · push_cast; ring

/-- HM, p. 166 (implicit in Figure 4.1): `ĥ` is strictly increasing, since
`ĥ'(x) = α[1 + (α − 1)u + ((α − 1)(α − 2)/2)u²]`, `u = (x − K)/K`, has negative discriminant
`(α − 1)(3 − α) < 0`. -/
theorem hhat_strictMono {K : ℝ} (hK : 0 < K) (hα : 0 < α) (hα1 : α < 1) :
    StrictMono (hhat α K) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(hhat_hasDerivAt K x).deriv]
  set u := (x - K) / K with hu
  have hxK : x - K = u * K := by rw [hu]; field_simp
  rw [hxK]
  have e : α + α * (α - 1) / K * (u * K) + α * (α - 1) * (α - 2) / K ^ 2 / 2 * (u * K) ^ 2 =
      α * (1 + (α - 1) * u + (α - 1) * (α - 2) / 2 * u ^ 2) := by field_simp
  rw [e]
  apply mul_pos hα
  have hc : 0 < (α - 1) * (α - 2) / 2 := by nlinarith
  nlinarith [sq_nonneg (2 * ((α - 1) * (α - 2) / 2) * u + (α - 1)),
    mul_pos_of_neg_of_neg (show α - 1 < 0 by linarith) (show α - 3 < 0 by linarith)]

/-- Iterates of a monotone continuous map that moves points of `[x₀, K)` up and fixes `K`
converge to `K`. -/
theorem iter_tendsto_of_up {f : ℝ → ℝ} (hmono : Monotone f) (hcont : Continuous f) {K x0 : ℝ}
    (hx0 : x0 ≤ K) (hK : f K = K) (hup : ∀ y, x0 ≤ y → y < K → y < f y) :
    Tendsto (fun n => f^[n] x0) atTop (𝓝 K) := by
  have hle : ∀ y, x0 ≤ y → y ≤ K → y ≤ f y := fun y h1 h2 => by
    rcases h2.lt_or_eq with h | h
    · exact (hup y h1 h).le
    · rw [h, hK]
  have hbd : ∀ n, x0 ≤ f^[n] x0 ∧ f^[n] x0 ≤ K := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hx0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans (hle _ ih.1 ih.2), hK ▸ hmono ih.2⟩
  have hm : Monotone fun n => f^[n] x0 := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']; exact hle _ (hbd n).1 (hbd n).2
  have hB : BddAbove (range fun n => f^[n] x0) := ⟨K, by rintro _ ⟨n, rfl⟩; exact (hbd n).2⟩
  have hlim := tendsto_atTop_ciSup hm hB
  set L := ⨆ n, f^[n] x0 with hL
  have hLK : L ≤ K := ciSup_le fun n => (hbd n).2
  have hx0L : x0 ≤ L := (hbd 0).1.trans (le_ciSup hB 0)
  have hfix : f L = L := by
    have h1 : Tendsto (fun n => f^[n + 1] x0) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => f^[n + 1] x0) atTop (𝓝 (f L)) := by
      simp only [Function.iterate_succ_apply']
      exact (hcont.tendsto L).comp hlim
    exact tendsto_nhds_unique h2 h1
  rcases hLK.lt_or_eq with h | h
  · exact absurd hfix (hup L hx0L h).ne'
  · rwa [h] at hlim

/-- The mirror image: iterates of a monotone continuous map that moves points of `(K, x₀]` down
and fixes `K` converge to `K`. -/
theorem iter_tendsto_of_down {f : ℝ → ℝ} (hmono : Monotone f) (hcont : Continuous f) {K x0 : ℝ}
    (hx0 : K ≤ x0) (hK : f K = K) (hdn : ∀ y, K < y → y ≤ x0 → f y < y) :
    Tendsto (fun n => f^[n] x0) atTop (𝓝 K) := by
  have hle : ∀ y, K ≤ y → y ≤ x0 → f y ≤ y := fun y h1 h2 => by
    rcases h1.lt_or_eq with h | h
    · exact (hdn y h h2).le
    · rw [← h, hK]
  have hbd : ∀ n, K ≤ f^[n] x0 ∧ f^[n] x0 ≤ x0 := by
    intro n
    induction n with
    | zero => exact ⟨hx0, le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hK ▸ hmono ih.1, (hle _ ih.1 ih.2).trans ih.2⟩
  have hm : Antitone fun n => f^[n] x0 := antitone_nat_of_succ_le fun n => by
    rw [Function.iterate_succ_apply']; exact hle _ (hbd n).1 (hbd n).2
  have hB : BddBelow (range fun n => f^[n] x0) := ⟨K, by rintro _ ⟨n, rfl⟩; exact (hbd n).1⟩
  have hlim := tendsto_atTop_ciInf hm hB
  set L := ⨅ n, f^[n] x0 with hL
  have hLK : K ≤ L := le_ciInf fun n => (hbd n).1
  have hx0L : L ≤ x0 := (ciInf_le hB 0).trans (hbd 0).2
  have hfix : f L = L := by
    have h1 : Tendsto (fun n => f^[n + 1] x0) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => f^[n + 1] x0) atTop (𝓝 (f L)) := by
      simp only [Function.iterate_succ_apply']
      exact (hcont.tendsto L).comp hlim
    exact tendsto_nhds_unique h2 h1
  rcases hLK.lt_or_eq with h | h
  · exact absurd hfix (hdn L h hx0L).ne
  · rwa [← h] at hlim

theorem hhat_continuous (K : ℝ) : Continuous (hhat α K) := by
  unfold hhat; fun_prop

/-- HM, p. 166: time paths computed with `ĥ` that start in `(0, K₂)` converge to the true
stationary solution `K`. -/
theorem hhat_converges {K x0 : ℝ} (hK : 0 < K) (hα : 0 < α) (hα1 : α < 1) (hx0 : 0 < x0)
    (hx2 : x0 < hhatK2 α K) :
    Tendsto (fun n => (hhat α K)^[n] x0) atTop (𝓝 K) := by
  have hmono := (hhat_strictMono hK hα hα1).monotone
  have hcont := hhat_continuous (α := α) K
  have hKfix : hhat α K K = K := by unfold hhat; ring
  rcases le_total x0 K with h | h
  · refine iter_tendsto_of_up hmono hcont h hKfix fun y hy1 hy2 => ?_
    have e := hhat_sub_self (α := α) hK y
    have hr : 0 < hhatR α ((y - K) / K) := hhatR_pos hα hα1
      (by rw [le_div_iff₀ hK]; linarith) (by
        have := hhatU2_pos hα hα1
        rw [div_lt_iff₀ hK]; nlinarith)
    have : 0 < (α - 1) * (y - K) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    nlinarith
  · refine iter_tendsto_of_down hmono hcont h hKfix fun y hy1 hy2 => ?_
    have e := hhat_sub_self (α := α) hK y
    have hy2' : (y - K) / K < hhatU2 α := by
      rw [div_lt_iff₀ hK]; unfold hhatK2 at hx2; nlinarith
    have hr := hhatR_pos hα hα1 (u := (y - K) / K) (by rw [le_div_iff₀ hK]; linarith) hy2'
    have : (α - 1) * (y - K) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith

/-- HM, p. 166: paths starting to the right of `K₂` diverge (to `+∞`): an artefact of the
third-order approximation, since the exact policy converges from every `K₀ > 0`. -/
theorem hhat_diverges {K x0 : ℝ} (hK : 0 < K) (hα : 0 < α) (hα1 : α < 1)
    (hx2 : hhatK2 α K < x0) :
    Tendsto (fun n => (hhat α K)^[n] x0) atTop atTop := by
  have hmono := (hhat_strictMono hK hα hα1).monotone
  have hcont := hhat_continuous (α := α) K
  have hK2 := (hhat_K2 hK hα hα1).1
  have hup : ∀ y, hhatK2 α K < y → y < hhat α K y := fun y hy => by
    have e := hhat_sub_self (α := α) hK y
    have hr := hhatR_neg hα hα1 (u := (y - K) / K) (by
      rw [lt_div_iff₀ hK]; unfold hhatK2 at hy; nlinarith)
    have : (α - 1) * (y - K) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith
  have hbd : ∀ n, x0 ≤ (hhat α K)^[n] x0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hup _ (hx2.trans_le ih)).le
  have hm : Monotone fun n => (hhat α K)^[n] x0 := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']; exact (hup _ (hx2.trans_le (hbd n))).le
  refine tendsto_atTop_atTop_of_monotone' hm fun hB => ?_
  have hlim := tendsto_atTop_ciSup hm hB
  set L := ⨆ n, (hhat α K)^[n] x0
  have hx0L : x0 ≤ L := (hbd 0).trans (le_ciSup hB 0)
  have hfix : hhat α K L = L := by
    have h1 : Tendsto (fun n => (hhat α K)^[n + 1] x0) atTop (𝓝 L) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => (hhat α K)^[n + 1] x0) atTop (𝓝 (hhat α K L)) := by
      simp only [Function.iterate_succ_apply']
      exact (hcont.tendsto L).comp hlim
    exact tendsto_nhds_unique h2 h1
  exact absurd hfix (hup L (hx2.trans_le hx0L)).ne'

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Averages of short-sample covariances (consistency)

HM, §4.2.4 ("Consistency"), pp. 169–171. For one simulated sample `x_t, y_t`, `t = 1, …, T`, and
lag `k`, write `n = T − k` (the number of products). The book's estimators (4.25a)–(4.25c) are,
with the indices shifted to start at `0`, `x̄ = (1/n)Σ_{i<n}x_{i+k}`, `ȳ = (1/n)Σ_{i<n}y_i` and
`c_k = (1/(n − 1))Σ_{i<n}(x_{i+k} − x̄)(y_i − ȳ)`.

* `eq_4_26`: `c_k = (1/(n − 1))Σᵢx_{i+k}y_i − (1/(n(n − 1)))ΣᵢΣⱼx_{i+k}y_j`.
* `double_sum_diff`: `ΣᵢΣⱼf(i − j) = nf(0) + Σ_{s=1}^{n−1}(n − s)(f(s) + f(−s))`.
* `eq_4_27`, **corrected**: if `E x_ty_u = γ_{t−u} + μ_xμ_y` (covariance stationarity), then
  `E c_k = γ_k − Σ_{s=1}^{n−1}(n − s)(γ_{k+s} + γ_{k−s})/(n(n − 1))`. The book's (4.27) puts the
  weight `n − 1` on `γ_{k−s}` and no weight on `γ_{k+s}` (its own previous display has the
  right weight `T − s − k`); `eq_4_27_printed_false` shows the two differ for the AR(1)
  covariances `γ_m = (1/2)^{|m|}/(3/4)`, `T = 3`, `k = 0`, and `eq_4_27_biased` that `E c_k ≠ γ_k`
  there.
* `eq_4_27_plim`: by the strong law, the average `(1/N)Σᵢc_kⁱ` over iid simulations converges
  almost surely to `E c_k` (the book writes `Σᵢ plim c_kⁱ` for `plim (1/N)Σᵢc_kⁱ`).
* `grand_cov_identity`, `grand_cov_limit`, **corrected**: replacing `x̄ⁱ, ȳⁱ` by the grand means
  over all simulations, the estimator with divisor `d` converges almost surely to `nγ_k/d`;
  with the book's divisor `d = n − 1 = T − 1 − k` the limit is `(T − k)/(T − 1 − k)·γ_k`, not
  `γ_k` as the book claims; the divisor must be `T − k` (`grand_cov_consistent`).
-/

namespace HM.PerturbationApplications

open Finset Filter Topology MeasureTheory ProbabilityTheory

/-- HM, (4.25a), p. 169: `x̄ = (1/n)Σ_{i<n}x_{i+k}` (`n = T − k`). -/
noncomputable def xbarK (n k : ℕ) (x : ℕ → ℝ) : ℝ := (∑ i ∈ range n, x (i + k)) / n

/-- HM, (4.25b), p. 169: `ȳ = (1/n)Σ_{i<n}y_i`. -/
noncomputable def ybarK (n : ℕ) (y : ℕ → ℝ) : ℝ := (∑ i ∈ range n, y i) / n

/-- HM, (4.25c), p. 169: `c_k = (1/(n − 1))Σ_{i<n}(x_{i+k} − x̄)(y_i − ȳ)`. -/
noncomputable def sampCov (n k : ℕ) (x y : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range n, (x (i + k) - xbarK n k x) * (y i - ybarK n y)) / (n - 1)

/-- HM, p. 170: `c_k = (1/(n − 1))Σᵢx_{i+k}y_i − (1/(n(n − 1)))ΣᵢΣⱼx_{i+k}y_j`. -/
theorem eq_4_26 {n : ℕ} (hn : n ≠ 0) (k : ℕ) (x y : ℕ → ℝ) :
    sampCov n k x y = (∑ i ∈ range n, x (i + k) * y i) / (n - 1) -
      (∑ i ∈ range n, ∑ j ∈ range n, x (i + k) * y j) / (n * (n - 1)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold sampCov xbarK ybarK
  have e : ∑ i ∈ range n, (x (i + k) - (∑ i ∈ range n, x (i + k)) / n) *
      (y i - (∑ i ∈ range n, y i) / n) = ∑ i ∈ range n, x (i + k) * y i -
        (∑ i ∈ range n, ∑ j ∈ range n, x (i + k) * y j) / n := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul]
    field_simp
    ring
  rw [e, sub_div, div_div]

/-- `ΣᵢΣⱼf(i − j) = nf(0) + Σ_{s<n}(n − s − 1)(f(s + 1) + f(−(s + 1)))` (the double sum of a
function of the difference of the indices, grouped by the lag `s + 1`). -/
theorem double_sum_diff (f : ℤ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, f ((i : ℤ) - j) =
      n * f 0 + ∑ s ∈ range n, ((n : ℝ) - s - 1) * (f (s + 1) + f (-(s + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), f ((i : ℤ) - j) =
        ∑ i ∈ range n, ∑ j ∈ range n, f ((i : ℤ) - j) + ∑ i ∈ range n, f ((i : ℤ) - n) +
          (∑ j ∈ range n, f ((n : ℤ) - j) + f 0) := by
      rw [sum_range_succ]
      simp only [sum_range_succ, sub_self, sum_add_distrib]
    have h2 : ∑ j ∈ range n, f ((n : ℤ) - j) = ∑ s ∈ range n, f (s + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      congr 1
      omega
    have h3 : ∑ i ∈ range n, f ((i : ℤ) - n) = ∑ s ∈ range n, f (-(s + 1)) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      congr 1
      omega
    rw [h1, ih, h2, h3, sum_range_succ]
    push_cast
    have e : ∑ s ∈ range n, ((n : ℝ) + 1 - s - 1) * (f (s + 1) + f (-(s + 1))) =
        ∑ s ∈ range n, ((n : ℝ) - s - 1) * (f (s + 1) + f (-(s + 1))) +
          ∑ s ∈ range n, (f (s + 1) + f (-(s + 1))) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [e, sum_add_distrib]
    ring

/-- HM, (4.27), p. 171, **corrected**: the expected sample covariance
`E c_k = γ_k − Σ_{s=1}^{n−1}(n − s)(γ_{k+s} + γ_{k−s})/(n(n − 1))`, `n = T − k`, under
`E x_ty_u = γ_{t−u} + μ_xμ_y`. -/
noncomputable def eq_4_27_rhs (n k : ℕ) (γ : ℤ → ℝ) : ℝ :=
  γ k - (∑ s ∈ range n, ((n : ℝ) - s - 1) * (γ (k + (s + 1)) + γ (k + -(s + 1)))) /
    (n * (n - 1))

/-- **(4.27)** (HM, p. 171), **corrected**: for one covariance-stationary simulated sample, with
`E x_ty_u = γ_{t−u} + μ_xμ_y` and integrable products,
`E c_k = γ_k − Σ_{s=1}^{n−1}(n − s)(γ_{k+s} + γ_{k−s})/(n(n − 1))`. -/
theorem eq_4_27 {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (X Y : ℕ → Ω → ℝ) (γ : ℤ → ℝ) (μx μy : ℝ)
    (hint : ∀ t u, Integrable (fun ω => X t ω * Y u ω) μ)
    (hmom : ∀ t u : ℕ, ∫ ω, X t ω * Y u ω ∂μ = γ ((t : ℤ) - u) + μx * μy) :
    ∫ ω, sampCov n k (fun t => X t ω) (fun t => Y t ω) ∂μ = eq_4_27_rhs n k γ := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [eq_4_26 hn0]
  rw [integral_sub ((integrable_finsetSum _ fun i _ => hint _ _).div_const _)
      ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint _ _).div_const _),
    integral_div, integral_div, integral_finsetSum _ fun i _ => hint _ _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint _ _]
  rw [sum_congr rfl fun i _ => integral_finsetSum (range n) fun j _ => hint (i + k) j]
  simp only [hmom]
  have hd := double_sum_diff (fun m => γ (k + m)) n
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, (γ (((i + k : ℕ) : ℤ) - (j : ℤ)) + μx * μy) =
      ∑ i ∈ range n, ∑ j ∈ range n, γ (k + ((i : ℤ) - j)) + n * n * (μx * μy) := by
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    congr 1
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      congr 1; push_cast; ring
    · ring
  have e2 : ∑ i ∈ range n, (γ (((i + k : ℕ) : ℤ) - (i : ℤ)) + μx * μy) =
      n * (γ k + μx * μy) := by
    have h : ∀ i : ℕ, γ (((i + k : ℕ) : ℤ) - (i : ℤ)) = γ k := fun i => by
      congr 1; push_cast; ring
    simp only [h, sum_const, card_range, nsmul_eq_mul]
  rw [e1, e2, hd]
  unfold eq_4_27_rhs
  simp only [add_zero]
  field_simp
  ring

/-- The book's printed right-hand side of (4.27) (p. 171), in the same indexing:
`γ_k − Σ_{s=1}^{n−1}(n − 1)γ_{k−s}/(n(n − 1)) − Σ_{s=1}^{n−1}γ_{k+s}/(n(n − 1))`. -/
noncomputable def eq_4_27_printed (n k : ℕ) (γ : ℤ → ℝ) : ℝ :=
  γ k - (∑ s ∈ range (n - 1), ((n : ℝ) - 1) * γ (k + -(s + 1))) / (n * (n - 1)) -
    (∑ s ∈ range (n - 1), γ (k + (s + 1))) / (n * (n - 1))

/-- The autocovariances `γ_m = (1/2)^{|m|}/(3/4)` of the AR(1) process `y_t = y_{t−1}/2 + ε_t`
with unit innovation variance. -/
noncomputable def ar1Half (m : ℤ) : ℝ := (1 / 2 : ℝ) ^ m.natAbs / (3 / 4)

/-- HM, (4.27), p. 171, **the printed formula is wrong**: for the AR(1) covariances
`γ_m = (1/2)^{|m|}/(3/4)`, `T = 3` and `k = 0` the correct expectation is `7/9` and the printed
formula gives `5/6`. -/
theorem eq_4_27_printed_false :
    eq_4_27_rhs 3 0 ar1Half = 7 / 9 ∧ eq_4_27_printed 3 0 ar1Half = 5 / 6 := by
  constructor
  · simp [eq_4_27_rhs, ar1Half, sum_range_succ]
    norm_num
  · simp [eq_4_27_printed, ar1Half, sum_range_succ]
    norm_num

/-- HM, p. 171: the average of short-sample covariances is biased: in the AR(1) example
`E c_0 = 7/9 ≠ γ_0 = 4/3`. -/
theorem eq_4_27_biased : eq_4_27_rhs 3 0 ar1Half ≠ ar1Half 0 := by
  rw [eq_4_27_printed_false.1]
  simp [ar1Half]
  norm_num

/-- HM, p. 170–171 (Khinchine/strong law): for iid simulations `i = 1, …, N` the average
`(1/N)Σᵢc_kⁱ` converges almost surely to `E c_k¹`, which by `eq_4_27` is not `γ_k` in general. -/
theorem eq_4_27_plim {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C : ℕ → Ω → ℝ) (hint : Integrable (C 0) μ)
    (hindep : Pairwise (Function.onFun (fun f g => IndepFun f g μ) C))
    (hident : ∀ i, IdentDistrib (C i) (C 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (∑ i ∈ range N, C i ω) / N) atTop (𝓝 (∫ ω, C 0 ω ∂μ)) :=
  strong_law_ae_real C hint hindep hident

/-- HM, p. 171: the covariance estimator with the grand means `x̄ = (1/(Nn))ΣᵢΣₜx^i_{t+k}`,
`ȳ = (1/(Nn))ΣᵢΣₜy^i_t` and divisor `d`. -/
noncomputable def grandCov (N n k : ℕ) (d : ℝ) (x y : ℕ → ℕ → ℝ) : ℝ :=
  let xb := (∑ i ∈ range N, ∑ t ∈ range n, x i (t + k)) / (N * n)
  let yb := (∑ i ∈ range N, ∑ t ∈ range n, y i t) / (N * n)
  (∑ i ∈ range N, ∑ t ∈ range n, (x i (t + k) - xb) * (y i t - yb)) / (N * d)

/-- The grand-mean estimator in terms of the per-period averages over simulations:
`(1/d)[Σₜ Āₜ − n x̄ ȳ]`, `Āₜ = (1/N)Σᵢx^i_{t+k}y^i_t`. -/
theorem grand_cov_identity {N n : ℕ} (hN : N ≠ 0) (hn : n ≠ 0) (k : ℕ) (d : ℝ)
    (x y : ℕ → ℕ → ℝ) :
    grandCov N n k d x y = (∑ t ∈ range n, (∑ i ∈ range N, x i (t + k) * y i t) / N -
      n * ((∑ t ∈ range n, (∑ i ∈ range N, x i (t + k)) / N) / n) *
        ((∑ t ∈ range n, (∑ i ∈ range N, y i t) / N) / n)) / d := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold grandCov
  simp only []
  set Sxy := ∑ i ∈ range N, ∑ t ∈ range n, x i (t + k) * y i t with hSxy
  set Sx := ∑ i ∈ range N, ∑ t ∈ range n, x i (t + k) with hSx
  set Sy := ∑ i ∈ range N, ∑ t ∈ range n, y i t with hSy
  have h1 : ∑ t ∈ range n, (∑ i ∈ range N, x i (t + k) * y i t) / N = Sxy / N := by
    rw [← sum_div, sum_comm]
  have h2 : ∑ t ∈ range n, (∑ i ∈ range N, x i (t + k)) / N = Sx / N := by
    rw [← sum_div, sum_comm]
  have h3 : ∑ t ∈ range n, (∑ i ∈ range N, y i t) / N = Sy / N := by
    rw [← sum_div, sum_comm]
  have h4 : ∑ i ∈ range N, ∑ t ∈ range n, (x i (t + k) - Sx / (N * n)) * (y i t - Sy / (N * n))
      = Sxy - Sy / (N * n) * Sx - Sx / (N * n) * Sy + N * n * (Sx / (N * n)) * (Sy / (N * n)) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range,
      nsmul_eq_mul]
    ring
  rw [h1, h2, h3, h4]
  field_simp
  ring

/-- HM, p. 171, **corrected**: if, for each `t`, the per-simulation sequences `x^i_{t+k}`,
`y^i_t` and `x^i_{t+k}y^i_t` are iid across simulations `i` with means `μ_x`, `μ_y` and
`γ_k + μ_xμ_y`, the grand-mean estimator with divisor `d ≠ 0` converges almost surely (as
`N → ∞`) to `nγ_k/d`. -/
theorem grand_cov_limit {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0) (k : ℕ) {d : ℝ} (hd : d ≠ 0)
    (X Y : ℕ → ℕ → Ω → ℝ) (γk μx μy : ℝ)
    (hP : ∀ t, Integrable (fun ω => X 0 (t + k) ω * Y 0 t ω) μ ∧
      Pairwise (Function.onFun (fun f g => IndepFun f g μ)
        fun i ω => X i (t + k) ω * Y i t ω) ∧
      (∀ i, IdentDistrib (fun ω => X i (t + k) ω * Y i t ω) (fun ω => X 0 (t + k) ω * Y 0 t ω)
        μ μ) ∧ ∫ ω, X 0 (t + k) ω * Y 0 t ω ∂μ = γk + μx * μy)
    (hX : ∀ t, Integrable (X 0 (t + k)) μ ∧ Pairwise (Function.onFun (fun f g => IndepFun f g μ)
      fun i => X i (t + k)) ∧
      (∀ i, IdentDistrib (X i (t + k)) (X 0 (t + k)) μ μ) ∧ ∫ ω, X 0 (t + k) ω ∂μ = μx)
    (hY : ∀ t, Integrable (Y 0 t) μ ∧ Pairwise (Function.onFun (fun f g => IndepFun f g μ)
      fun i => Y i t) ∧
      (∀ i, IdentDistrib (Y i t) (Y 0 t) μ μ) ∧ ∫ ω, Y 0 t ω ∂μ = μy) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => grandCov N n k d (fun i t => X i t ω) (fun i t => Y i t ω))
      atTop (𝓝 (n * γk / d)) := by
  have hPa : ∀ᵐ ω ∂μ, ∀ t, Tendsto (fun N : ℕ => (∑ i ∈ range N, X i (t + k) ω * Y i t ω) / N)
      atTop (𝓝 (γk + μx * μy)) := by
    rw [ae_all_iff]
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hP t
    have := strong_law_ae_real (fun i ω => X i (t + k) ω * Y i t ω) h1 h2 h3
    rw [h4] at this
    exact this
  have hXa : ∀ᵐ ω ∂μ, ∀ t, Tendsto (fun N : ℕ => (∑ i ∈ range N, X i (t + k) ω) / N)
      atTop (𝓝 μx) := by
    rw [ae_all_iff]
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hX t
    have := strong_law_ae_real (fun i => X i (t + k)) h1 h2 h3
    rw [h4] at this
    exact this
  have hYa : ∀ᵐ ω ∂μ, ∀ t, Tendsto (fun N : ℕ => (∑ i ∈ range N, Y i t ω) / N)
      atTop (𝓝 μy) := by
    rw [ae_all_iff]
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hY t
    have := strong_law_ae_real (fun i => Y i t) h1 h2 h3
    rw [h4] at this
    exact this
  filter_upwards [hPa, hXa, hYa] with ω hp hx hy
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hlim : Tendsto (fun N : ℕ => (∑ t ∈ range n, (∑ i ∈ range N, X i (t + k) ω * Y i t ω) / N -
      n * ((∑ t ∈ range n, (∑ i ∈ range N, X i (t + k) ω) / N) / n) *
        ((∑ t ∈ range n, (∑ i ∈ range N, Y i t ω) / N) / n)) / d) atTop
      (𝓝 ((∑ _t ∈ range n, (γk + μx * μy) - n * ((∑ _t ∈ range n, μx) / n) *
        ((∑ _t ∈ range n, μy) / n)) / d)) := by
    refine Tendsto.div_const (Tendsto.sub (tendsto_finsetSum _ fun t _ => hp t)
      ((tendsto_const_nhds.mul ((tendsto_finsetSum _ fun t _ => hx t).div_const _)).mul
        ((tendsto_finsetSum _ fun t _ => hy t).div_const _))) _
  have hval : (∑ _t ∈ range n, (γk + μx * μy) - n * ((∑ _t ∈ range n, μx) / n) *
      ((∑ _t ∈ range n, μy) / n)) / d = n * γk / d := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [grand_cov_identity (N := N) (by omega) hn k d]

/-- HM, p. 171, **correction**: with the book's divisor `T − 1 − k = n − 1` the grand-mean
estimator is not consistent: its limit `nγ_k/(n − 1)` differs from `γ_k` whenever `γ_k ≠ 0`;
with the divisor `T − k = n` it is consistent. -/
theorem grand_cov_consistent {n : ℕ} (hn : 2 ≤ n) (γk : ℝ) :
    (n * γk / (n - 1) = γk ↔ γk = 0) ∧ n * γk / n = γk := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨⟨fun h => ?_, fun h => by simp [h]⟩, by field_simp⟩
  rw [div_eq_iff hn1] at h
  linarith

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Models with trends and impulse responses

HM, §4.2.4 ("Models with trends"), pp. 172–173, and §4.3, pp. 174–176. A growing variable is
`V_t = A_t^ξ v_t` with `v_t` stationary.

* `eq_4_28_log`: with a deterministic trend `A_t = a^tA₀`,
  `ln V_t = (ξ ln A₀ + ln v) + (ξ ln a)t + ln(v_t/v)`; `eq_4_28_hp`: hence the HP cyclical
  component of `ln V_t` equals that of `ln(v_t/v)` (the HP cycle is invariant to a linear
  trend, `hp_cycle_linear_invariant`).
* `eq_4_29_log`: with a stochastic or endogenous growth factor, `V_t = (a₁⋯a_tA₀)^ξv_t` and
  `ln V_t = (ξ ln A₀ + ln v) + (ξ ln a)t + ξΣᵢln(aᵢ/a) + ln(v_t/v)`.
* `hp_cycle_eq_zero_iff`, `eq_4_30`: for `λ > 0` the HP cycle of a series vanishes iff its second
  differences vanish; hence the HP cycle of `ln V_t` equals that of `ln(v_t/v)` iff the second
  differences of the sum `ξΣᵢln(aᵢ/a)` (4.30) vanish: the moments computed from `ln(v_t/v)`
  alone ignore (4.30).
* `irf_det`, `irf_endog`: the impulse responses of the levels, `V_t/V^{trend}_t = v_t/v`, and
  `100 ln(V_t/V^{trend}_t) = 100[ξΣᵢln(aᵢ/a) + ln(v_t/v)]` (p. 176).
* `fn_12_deriv`, `fn_12_bounds`: footnote 12, `ln(v_t/v) ≈ (v_t − v)/v` (the derivative at
  `v_t = v` is `1/v`; `(v_t − v)/v_t ≤ ln(v_t/v) ≤ (v_t − v)/v`).
* `eq_4_31_linear`: impulse responses computed from the linear solution return to the
  stationary solution when the eigenvalues of `H^w_w` lie inside the unit circle (p. 175).
-/

namespace HM.PerturbationApplications

open Matrix Filter Topology

/-- **(4.28)** (HM, p. 173): with `A_t = a^tA₀` and `V_t = (a^tA₀)^ξv_t`,
`ln V_t = (ξ ln A₀ + ln v) + (ξ ln a)t + ln(v_t/v)`. -/
theorem eq_4_28_log {a A0 v vt ξ : ℝ} (ha : 0 < a) (hA : 0 < A0) (hv : 0 < v) (hvt : 0 < vt)
    (t : ℕ) :
    Real.log ((a ^ t * A0) ^ ξ * vt) =
      (ξ * Real.log A0 + Real.log v) + ξ * Real.log a * t + Real.log (vt / v) := by
  have h1 : 0 < a ^ t * A0 := mul_pos (pow_pos ha t) hA
  rw [Real.log_mul (Real.rpow_pos_of_pos h1 ξ).ne' hvt.ne', Real.log_rpow h1,
    Real.log_mul (pow_pos ha t).ne' hA.ne', Real.log_pow, Real.log_div hvt.ne' hv.ne']
  ring

/-- HM, p. 173: with a deterministic trend, passing `ln V_t` and `ln(v_t/v)` through the HP filter
delivers identical cyclical components (`c = (I − A⁻¹)y`, `A = I + λKᵀK`). -/
theorem eq_4_28_hp (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {a A0 v ξ : ℝ} (ha : 0 < a)
    (hA : 0 < A0) (hv : 0 < v) (vt : Fin T → ℝ) (hvt : ∀ t, 0 < vt t) :
    (1 - (HM.DifferenceEquations.hmA T lam)⁻¹) *ᵥ
        (fun t : Fin T => Real.log ((a ^ t.val * A0) ^ ξ * vt t)) =
      (1 - (HM.DifferenceEquations.hmA T lam)⁻¹) *ᵥ (fun t => Real.log (vt t / v)) := by
  have e : (fun t : Fin T => Real.log ((a ^ t.val * A0) ^ ξ * vt t)) =
      (fun t => Real.log (vt t / v)) +
        fun t : Fin T => (ξ * Real.log A0 + Real.log v) + ξ * Real.log a * t.val := by
    funext t
    rw [Pi.add_apply, eq_4_28_log ha hA hv (hvt t)]
    ring
  rw [e, HM.DifferenceEquations.hp_cycle_linear_invariant T hlam]

/-- **(4.29)** (HM, p. 173): with growth factors `aᵢ` and `V_t = (a₀a₁⋯a_{t−1}A₀)^ξv_t`,
`ln V_t = (ξ ln A₀ + ln v) + (ξ ln a)t + ξΣ_{i<t}ln(aᵢ/a) + ln(v_t/v)`. -/
theorem eq_4_29_log {a A0 v vt ξ : ℝ} (ha : 0 < a) (hA : 0 < A0) (hv : 0 < v) (hvt : 0 < vt)
    (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (t : ℕ) :
    Real.log (((∏ i ∈ Finset.range t, g i) * A0) ^ ξ * vt) =
      (ξ * Real.log A0 + Real.log v) + ξ * Real.log a * t +
        ξ * ∑ i ∈ Finset.range t, Real.log (g i / a) + Real.log (vt / v) := by
  have hP : 0 < ∏ i ∈ Finset.range t, g i := Finset.prod_pos fun i _ => hg i
  rw [Real.log_mul (Real.rpow_pos_of_pos (mul_pos hP hA) ξ).ne' hvt.ne',
    Real.log_rpow (mul_pos hP hA), Real.log_mul hP.ne' hA.ne',
    Real.log_prod fun i _ => (hg i).ne', Real.log_div hvt.ne' hv.ne']
  have : ∑ i ∈ Finset.range t, Real.log (g i / a) =
      ∑ i ∈ Finset.range t, Real.log (g i) - t * Real.log a := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div (hg i).ne' ha.ne', Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [this]
  ring

/-- HM, §16.5.2 (used on p. 173): for `λ > 0` the HP cyclical component of a series vanishes iff
its second differences `Ky` vanish (`(I − A⁻¹)y = λA⁻¹KᵀKy` and `yᵀKᵀKy = ‖Ky‖²`). -/
theorem hp_cycle_eq_zero_iff (T : ℕ) {lam : ℝ} (hlam : 0 < lam) (y : Fin T → ℝ) :
    (1 - (HM.DifferenceEquations.hmA T lam)⁻¹) *ᵥ y = 0 ↔
      HM.DifferenceEquations.hmK T *ᵥ y = 0 := by
  rw [HM.DifferenceEquations.fn_13 T hlam.le]
  constructor
  · intro h
    have hd := (isUnit_iff_isUnit_det _).1 (HM.DifferenceEquations.hmA_posDef T hlam.le).isUnit
    have h1 : (HM.DifferenceEquations.hmA T lam)⁻¹ *ᵥ ((HM.DifferenceEquations.hmK T)ᵀ *ᵥ
        (HM.DifferenceEquations.hmK T *ᵥ y)) = 0 := by
      have := congrArg (fun z => lam⁻¹ • z) h
      simpa [smul_smul, inv_mul_cancel₀ hlam.ne'] using this
    have h2 : (HM.DifferenceEquations.hmK T)ᵀ *ᵥ (HM.DifferenceEquations.hmK T *ᵥ y) = 0 := by
      have := congrArg (fun z => HM.DifferenceEquations.hmA T lam *ᵥ z) h1
      rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec, mulVec_zero] at this
      exact this
    have h3 : (HM.DifferenceEquations.hmK T *ᵥ y) ⬝ᵥ (HM.DifferenceEquations.hmK T *ᵥ y) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, h2, zero_dotProduct]
    exact dotProduct_self_eq_zero.mp h3
  · intro h
    rw [h, mulVec_zero, mulVec_zero, smul_zero]

/-- HM, (4.30), p. 173: with an endogenous or stochastic growth factor,
`ln V_t = (linear trend) + S_t + ln(v_t/v)` with `S_t = ξΣ_{i<t}ln(aᵢ/a)`; for `λ > 0` the HP cycle
of `ln V_t` equals the HP cycle of `ln(v_t/v)` iff the second differences of the sum (4.30)
vanish. Second moments built from the solution for `v_t` alone ignore (4.30). -/
theorem eq_4_30 (T : ℕ) {lam : ℝ} (hlam : 0 < lam) (u S : Fin T → ℝ) (c1 c2 : ℝ) :
    (1 - (HM.DifferenceEquations.hmA T lam)⁻¹) *ᵥ (S + u + fun t => c1 + c2 * t.val) =
        (1 - (HM.DifferenceEquations.hmA T lam)⁻¹) *ᵥ u ↔
      HM.DifferenceEquations.hmK T *ᵥ S = 0 := by
  rw [HM.DifferenceEquations.hp_cycle_linear_invariant T hlam.le, mulVec_add,
    add_eq_right, hp_cycle_eq_zero_iff T hlam]

/-- HM, p. 175–176, deterministic trend: the shocked path `V_t = (a^tA₀)^ξv_t` relative to the
trend path `V^{trend}_t = (a^tA₀)^ξv` is `v_t/v`. -/
theorem irf_det {a A0 v vt ξ : ℝ} (ha : 0 < a) (hA : 0 < A0) (hv : 0 < v) (t : ℕ) :
    (a ^ t * A0) ^ ξ * vt / ((a ^ t * A0) ^ ξ * v) = vt / v := by
  have h1 : 0 < (a ^ t * A0) ^ ξ := Real.rpow_pos_of_pos (mul_pos (pow_pos ha t) hA) ξ
  field_simp

/-- HM, p. 176, endogenous growth: with `V_t = (a₀⋯a_{t−1}A₀)^ξv_t` and
`V^{trend}_t = (a^tA₀)^ξv`, `100 ln(V_t/V^{trend}_t) = 100[ξΣ_{i<t}ln(aᵢ/a) + ln(v_t/v)]`. -/
theorem irf_endog {a A0 v vt ξ : ℝ} (ha : 0 < a) (hA : 0 < A0) (hv : 0 < v) (hvt : 0 < vt)
    (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (t : ℕ) :
    100 * Real.log (((∏ i ∈ Finset.range t, g i) * A0) ^ ξ * vt / ((a ^ t * A0) ^ ξ * v)) =
      100 * (ξ * ∑ i ∈ Finset.range t, Real.log (g i / a) + Real.log (vt / v)) := by
  have hP : 0 < (∏ i ∈ Finset.range t, g i) * A0 :=
    mul_pos (Finset.prod_pos fun i _ => hg i) hA
  have hT : 0 < a ^ t * A0 := mul_pos (pow_pos ha t) hA
  rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hP ξ) hvt).ne'
      (mul_pos (Real.rpow_pos_of_pos hT ξ) hv).ne',
    Real.log_mul (Real.rpow_pos_of_pos hP ξ).ne' hvt.ne',
    Real.log_mul (Real.rpow_pos_of_pos hT ξ).ne' hv.ne', Real.log_rpow hP, Real.log_rpow hT,
    Real.log_mul (Finset.prod_pos fun i _ => hg i).ne' hA.ne',
    Real.log_prod fun i _ => (hg i).ne', Real.log_mul (pow_pos ha t).ne' hA.ne', Real.log_pow,
    Real.log_div hvt.ne' hv.ne',
    Finset.sum_congr rfl fun i _ => Real.log_div (hg i).ne' ha.ne', Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- HM, footnote 12, p. 176: `ln(v_t/v)` has derivative `1/v` at `v_t = v`, so
`ln(v_t/v) ≈ (v_t − v)/v` to first order. -/
theorem fn_12_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x => Real.log (x / v)) (1 / v) v := by
  have h := ((hasDerivAt_id v).div_const v).log (by rw [id, div_self hv.ne']; exact one_ne_zero)
  convert h using 1
  · rfl
  · rw [show id v / v = 1 from div_self hv.ne', div_one]

/-- HM, footnote 12, p. 176: `(v_t − v)/v_t ≤ ln(v_t/v) ≤ (v_t − v)/v`. -/
theorem fn_12_bounds {v vt : ℝ} (hv : 0 < v) (hvt : 0 < vt) :
    (vt - v) / vt ≤ Real.log (vt / v) ∧ Real.log (vt / v) ≤ (vt - v) / v := by
  have hq : 0 < vt / v := div_pos hvt hv
  refine ⟨?_, ?_⟩
  · have := Real.one_sub_inv_le_log_of_pos hq
    rw [inv_div] at this
    calc (vt - v) / vt = 1 - v / vt := by field_simp
      _ ≤ _ := this
  · have := Real.log_le_sub_one_of_pos hq
    calc Real.log (vt / v) ≤ vt / v - 1 := this
      _ = (vt - v) / v := by field_simp

/-- HM, (4.31) and p. 175: after the one-time shock the linear solution follows
`w̄_{t+1} = H^w_w w̄_t`; if all eigenvalues of `H^w_w` lie inside the unit circle the impulse
response converges to the stationary solution (`w̄_t → 0`). -/
theorem eq_4_31_linear {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (hH : Miao.RationalExpectations.IsStableMatrix (H.map Complex.ofRealHom)) (w : ℕ → n → ℝ)
    (hw : ∀ t, w (t + 1) = H *ᵥ w t) : Tendsto w atTop (𝓝 0) := by
  have hpow : ∀ t, w t = (H ^ t) *ᵥ w 0 := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hw t, ih, mulVec_mulVec, ← pow_succ']
  have := Miao.RationalExpectations.tendsto_of_isStableMatrix H hH (w 0)
  exact this.congr fun t => (hpow t).symm

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The benchmark business cycle model: Euler equation residuals

HM, §4.4, pp. 176–181. The Euler equation residual of a perturbation solution at a grid point
`(kᵢ, zⱼ)` is the relative change `c^h/ĥ^c(kᵢ, zⱼ) − 1` in consumption that solves the Euler
equation (1.64h): `rhs = c^{−η}(1 − L)^{θ(1−η)}` with the right-hand side `rhs` computed from the
solution.

* `euler_ch`, `euler_ch_unique`: the hypothetical consumption `c^h = (rhs/(1 − L)^{θ(1−η)})^{−1/η}`
  solves `rhs = c^{−η}(1 − L)^{θ(1−η)}`, uniquely among positive values.
* `euler_residual_zero_iff`: the residual vanishes iff the policy function satisfies the Euler
  equation.
* `table_4_1_ratios`, `table_4_1_percent`: the text's arithmetic on Table 4.1 (the first-order
  residual is about 24 times the second-order one, which is about 18 times the third-order one;
  0.13 and 0.42 percent; less than 0.0042 percent), from the printed entries.
* `table_4_1_grid_label`: **correction**: the printed grid label `[0.05k, 1.05k]` is not the
  interval of `±5` percent around `k` described in the text (it is `[0.95k, 1.05k]`).

Tables 4.2–4.3 (German data and model moments) and the distance scores are numerical and not
formalised.
-/

namespace HM.PerturbationApplications

/-- HM, p. 177: the hypothetical consumption `c^h` that meets the Euler equation (1.64h),
`rhs = c^{−η}(1 − L)^{θ(1−η)}`. -/
noncomputable def eulerCh (η θ L rhs : ℝ) : ℝ := (rhs / (1 - L) ^ (θ * (1 - η))) ^ (-1 / η)

/-- HM, p. 177: `c^h` solves `rhs = (c^h)^{−η}(1 − L)^{θ(1−η)}`. -/
theorem euler_ch {η θ L rhs : ℝ} (hη : 0 < η) (hL : L < 1) (hr : 0 < rhs) :
    0 < eulerCh η θ L rhs ∧ eulerCh η θ L rhs ^ (-η) * (1 - L) ^ (θ * (1 - η)) = rhs := by
  have h1 : 0 < (1 - L) ^ (θ * (1 - η)) := Real.rpow_pos_of_pos (by linarith) _
  have hq : 0 < rhs / (1 - L) ^ (θ * (1 - η)) := div_pos hr h1
  refine ⟨Real.rpow_pos_of_pos hq _, ?_⟩
  unfold eulerCh
  rw [← Real.rpow_mul hq.le, show -1 / η * -η = 1 by field_simp, Real.rpow_one]
  field_simp

/-- HM, p. 177: `c^h` is the only positive solution of `rhs = c^{−η}(1 − L)^{θ(1−η)}`. -/
theorem euler_ch_unique {η θ L rhs c : ℝ} (hη : 0 < η) (hL : L < 1) (hc : 0 < c)
    (h : c ^ (-η) * (1 - L) ^ (θ * (1 - η)) = rhs) : c = eulerCh η θ L rhs := by
  have h1 : 0 < (1 - L) ^ (θ * (1 - η)) := Real.rpow_pos_of_pos (by linarith) _
  unfold eulerCh
  rw [← h, mul_div_cancel_right₀ _ h1.ne', ← Real.rpow_mul hc.le,
    show -η * (-1 / η) = 1 by field_simp, Real.rpow_one]

/-- HM, p. 177: the Euler equation residual `c^h/ĥ^c − 1` vanishes iff the policy value `ĥ^c`
satisfies the Euler equation. -/
theorem euler_residual_zero_iff {η θ L rhs c : ℝ} (hη : 0 < η) (hL : L < 1) (hr : 0 < rhs)
    (hc : 0 < c) :
    eulerCh η θ L rhs / c - 1 = 0 ↔ c ^ (-η) * (1 - L) ^ (θ * (1 - η)) = rhs := by
  rw [sub_eq_zero, div_eq_one_iff_eq hc.ne']
  constructor
  · intro h; rw [← h]; exact (euler_ch hη hL hr).2
  · intro h; exact (euler_ch_unique hη hL hc h).symm

/-- HM, p. 178: on the smallest grid the first-order residual is "approximately 24 times" the
second-order one, which is "approximately 18 times" the third-order one (Table 4.1). -/
theorem table_4_1_ratios :
    (23.9 : ℝ) < 1.265e-3 / 5.279e-5 ∧ (1.265e-3 / 5.279e-5 : ℝ) < 24 ∧
      (17.8 : ℝ) < 5.279e-5 / 2.960e-6 ∧ (5.279e-5 / 2.960e-6 : ℝ) < 17.9 := by
  norm_num

/-- HM, p. 178: the residuals in percent: about `0.13` (first order, smallest grid), about `0.42`
(first order, largest grid), and less than `0.0042` percent (third order, largest grid). -/
theorem table_4_1_percent :
    |100 * (1.265e-3 : ℝ) - 0.13| < 0.005 ∧ |100 * (4.228e-3 : ℝ) - 0.42| < 0.005 ∧
      100 * (4.181e-5 : ℝ) < 0.0042 := by
  norm_num [abs_lt]

/-- HM, Table 4.1, p. 178, **correction**: the grid labelled `[0.05k, 1.05k]` is not the interval
"between `±5` percent of the stationary capital `k`" (`[0.95k, 1.05k]`): its lower end differs. -/
theorem table_4_1_grid_label {k : ℝ} (hk : 0 < k) : 0.05 * k ≠ 0.95 * k := by
  intro h; linarith

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The time-to-build model

HM, §4.5, pp. 181–186 (Kydland and Prescott, 1982). New projects `S_{4t}` take four quarters;
the investment outlays are `I_t = Σᵢωᵢ S_{it}` (4.32), the pipeline is `S_{i,t+1} = S_{i+1,t}`
(4.33) and `K_{t+1} = (1 − δ)K_t + S_{1t}` (4.34).

* `eq_4_32_weights`: the Kydland–Prescott (`ωᵢ = 1/4`) and Christiano–Todd
  (`0.01, 0.33, 0.33, 0.33`) weights sum to one.
* `ttb_discount`, `ttb_scaling`: with `A_{t+s} = a^sA_t`, `β^sA_{t+s}^{1−η} = A_t^{1−η}β̃^s`,
  `β̃ = βa^{1−η}`, and the constraints scale by `A_t` (the scaled Lagrangian, p. 182).
* `eq_4_35a`, `eq_4_35b`: the first-order conditions for `c_t` and `L_t` (marginal utility of
  consumption, and `θc/(1 − L)` as the marginal rate of substitution).
* `eq_4_35e`: (4.35c) and (4.35d) imply the Euler equation (4.35e) (stated for realised paths).
* `eq_4_36`: the linear law of motion `x_{t+1} = Ax_t + Bu_t + [0, …, 0, ε]ᵀ` of the LQ problem.
* `eq_4_37`, `ttb_s1`, `ttb_pipeline_ss`, `ttb_ik`, `ttb_kL`, `ttb_L`: the stationary
  solution, `y/k = (a − β̃(1 − δ))/(αβ̃)·(ω₁ + (a/β̃)ω₂ + (a/β̃)²ω₃ + (a/β̃)³ω₄)`,
  `s₁ = (a + δ − 1)k`, `sᵢ = a^{i−1}s₁`, `i/k = (a + δ − 1)Σᵢa^{i−1}ωᵢ`, `k/L = (y/k)^{1/(α−1)}`,
  and hours from the stationary (4.35b).
-/

namespace HM.PerturbationApplications

open Matrix

/-- HM, (4.32), p. 181 and p. 186: the two weight vectors used in the text sum to one. -/
theorem eq_4_32_weights :
    (1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 : ℝ) = 1 ∧ (0.01 + 0.33 + 0.33 + 0.33 : ℝ) = 1 := by
  norm_num

/-- HM, p. 182: with `A_{t+s} = a^sA_t`, `β^sA_{t+s}^{1−η} = A_t^{1−η}(βa^{1−η})^s`. -/
theorem ttb_discount {a A β η : ℝ} (ha : 0 < a) (hA : 0 < A) (s : ℕ) :
    β ^ s * (a ^ s * A) ^ (1 - η) = A ^ (1 - η) * (β * a ^ (1 - η)) ^ s := by
  rw [Real.mul_rpow (pow_pos ha s).le hA.le, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_natCast (a ^ (1 - η)), ← Real.rpow_mul ha.le, ← Real.rpow_natCast a s,
    ← Real.rpow_mul ha.le, mul_comm (s : ℝ) (1 - η)]
  ring

/-- HM, p. 182: the resource and capital constraints in levels are `A_t` times their scaled
versions: `ZK^α(AL)^{1−α} − C − ΣωᵢSᵢ = A(Zk^αL^{1−α} − c − Σωᵢsᵢ)` and
`K' − (1 − δ)K − S₁ = A(ak' − (1 − δ)k − s₁)` with `K' = aAk'`. -/
theorem ttb_scaling {A Z k L c α δ a k' : ℝ} (hA : 0 < A) (hk : 0 < k) (hL : 0 < L)
    (ω s : Fin 4 → ℝ) :
    Z * (A * k) ^ α * (A * L) ^ (1 - α) - A * c - ∑ i, ω i * (A * s i) =
        A * (Z * k ^ α * L ^ (1 - α) - c - ∑ i, ω i * s i) ∧
      a * A * k' - (1 - δ) * (A * k) - A * s 0 = A * (a * k' - (1 - δ) * k - s 0) := by
  refine ⟨?_, by ring⟩
  rw [Real.mul_rpow hA.le hk.le, Real.mul_rpow hA.le hL.le]
  have : A ^ α * A ^ (1 - α) = A := by
    rw [← Real.rpow_add hA, add_sub_cancel, Real.rpow_one]
  have e : ∑ i, ω i * (A * s i) = A * ∑ i, ω i * s i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  linear_combination (Z * k ^ α * L ^ (1 - α)) * this

/-- The period utility `u(c, L) = c^{1−η}(1 − L)^{θ(1−η)}/(1 − η)` of the time-to-build model. -/
noncomputable def ttbU (η θ c L : ℝ) : ℝ := c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η)

/-- **(4.35a)** (HM, p. 183): `λ_t = ∂u/∂c = c^{−η}(1 − L)^{θ(1−η)}`. -/
theorem eq_4_35a {η θ c L : ℝ} (hη : η ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun x => ttbU η θ x L) (c ^ (-η) * (1 - L) ^ (θ * (1 - η))) c := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hc.ne')).mul_const
    ((1 - L) ^ (θ * (1 - η)))).div_const (1 - η)
  convert this using 1
  · rfl
  · rw [show 1 - η - 1 = -η by ring]
    field_simp

/-- **(4.35b)** (HM, p. 183): the marginal disutility of work relative to the marginal utility of
consumption is `θc/(1 − L)`; with the real wage `(1 − α)Zk^αL^{−α}` this is (4.35b). -/
theorem eq_4_35b {η θ c L : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hL : L < 1) :
    HasDerivAt (fun l => ttbU η θ c l)
      (-(θ * c / (1 - L)) * (c ^ (-η) * (1 - L) ^ (θ * (1 - η)))) L := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h1L : 0 < 1 - L := by linarith
  have hd : HasDerivAt (fun l : ℝ => 1 - l) (-1) L := by
    simpa using (hasDerivAt_id L).const_sub 1
  have := ((hd.rpow_const (p := θ * (1 - η)) (Or.inl h1L.ne')).const_mul
    (c ^ (1 - η))).div_const (1 - η)
  convert this using 1
  · rfl
  · rw [Real.rpow_sub_one h1L.ne', show c ^ (1 - η) = c * c ^ (-η) by
      rw [show 1 - η = 1 + -η by ring, Real.rpow_add hc, Real.rpow_one]]
    field_simp

/-- **(4.35e)** (HM, p. 183): conditions (4.35c) at `t` and `t + 1` and (4.35d) at `t` imply the
Euler equation in the shadow price of capital (for realised paths; `b = β̃/a`, `m_t` the
marginal product `αZ_tk_t^{α−1}L_t^{1−α}`). -/
theorem eq_4_35e {b δ : ℝ} (ω : Fin 4 → ℝ) (lam gam m : ℕ → ℝ) (t : ℕ)
    (hc : ∀ s, 0 = -ω 3 * lam s - b * ω 2 * lam (s + 1) - b ^ 2 * ω 1 * lam (s + 2) -
      b ^ 3 * ω 0 * lam (s + 3) + b ^ 3 * gam (s + 3))
    (hd : 0 = -b ^ 3 * gam (t + 3) + b ^ 4 * (1 - δ) * gam (t + 4) +
      b ^ 4 * lam (t + 4) * m (t + 4)) :
    0 = ω 3 * (b * (1 - δ) * lam (t + 1) - lam t) +
      ω 2 * b * (b * (1 - δ) * lam (t + 2) - lam (t + 1)) +
      ω 1 * b ^ 2 * (b * (1 - δ) * lam (t + 3) - lam (t + 2)) +
      ω 0 * b ^ 3 * (b * (1 - δ) * lam (t + 4) - lam (t + 3)) +
        b ^ 4 * lam (t + 4) * m (t + 4) := by
  have h0 := hc t
  have h1 := hc (t + 1)
  simp only [show t + 1 + 1 = t + 2 by ring, show t + 1 + 2 = t + 3 by ring,
    show t + 1 + 3 = t + 4 by ring] at h1
  linear_combination h0 + hd - (1 - δ) * b * h1

/-- **(4.36)** (HM, p. 184): the transition matrix `A` of the LQ problem in the state
`x = [1, k, s₁, s₂, s₃, ln Z]`. -/
noncomputable def ttbA (a δ ρ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
    0, (1 - δ) / a, 1 / a, 0, 0, 0;
    0, 0, 0, 1 / a, 0, 0;
    0, 0, 0, 0, 1 / a, 0;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, ρ]

/-- **(4.36)** (HM, p. 184): the control matrix `B` for `u = [s₄, L]`. -/
noncomputable def ttbB (a : ℝ) : Matrix (Fin 6) (Fin 2) ℝ :=
  !![0, 0; 0, 0; 0, 0; 0, 0; 1 / a, 0; 0, 0]

/-- **(4.36)** (HM, p. 184): `x_{t+1} = Ax_t + Bu_t + [0, …, 0, ε]ᵀ` reproduces (4.33)–(4.34) in
scaled variables (`ak_{t+1} = (1 − δ)k_t + s_{1t}`, `as_{i,t+1} = s_{i+1,t}`) and the AR(1)
for `ln Z`. -/
theorem eq_4_36 (a δ ρ k s1 s2 s3 s4 lnZ L ε : ℝ) :
    ttbA a δ ρ *ᵥ ![1, k, s1, s2, s3, lnZ] + ttbB a *ᵥ ![s4, L] + ![0, 0, 0, 0, 0, ε] =
      ![1, ((1 - δ) * k + s1) / a, s2 / a, s3 / a, s4 / a, ρ * lnZ + ε] := by
  ext i
  fin_cases i <;>
    simp [ttbA, ttbB] <;> ring

/-- **(4.37)** (HM, p. 184): in the deterministic stationary equilibrium (`Z = 1`, `λ_t = λ > 0`,
`γ_t = γ`), conditions (4.35c) and (4.35d), with the marginal product `αy/k`, give
`y/k = (a − β̃(1 − δ))/(αβ̃)·(ω₁ + (a/β̃)ω₂ + (a/β̃)²ω₃ + (a/β̃)³ω₄)`. -/
theorem eq_4_37 {a bt δ α lam gam yk : ℝ} (ha : 0 < a) (hb : 0 < bt) (hα : 0 < α)
    (hlam : 0 < lam) (ω : Fin 4 → ℝ)
    (hc : 0 = -ω 3 * lam - bt / a * ω 2 * lam - (bt / a) ^ 2 * ω 1 * lam -
      (bt / a) ^ 3 * ω 0 * lam + (bt / a) ^ 3 * gam)
    (hd : 0 = -(bt / a) ^ 3 * gam + (bt / a) ^ 4 * (1 - δ) * gam +
      (bt / a) ^ 4 * lam * (α * yk)) :
    yk = (a - bt * (1 - δ)) / (α * bt) *
      (ω 0 + a / bt * ω 1 + (a / bt) ^ 2 * ω 2 + (a / bt) ^ 3 * ω 3) := by
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hg : gam * (a - bt * (1 - δ)) = bt * lam * α * yk := by
    have h0 : (bt / a) ^ 3 * (gam - bt / a * (1 - δ) * gam - bt / a * lam * (α * yk)) = 0 := by
      linear_combination hd
    have h3 : (bt / a) ^ 3 ≠ 0 := pow_ne_zero 3 (div_ne_zero hb' ha')
    have h4 := (mul_eq_zero.mp h0).resolve_left h3
    field_simp at h4
    linarith
  have hl : gam * bt ^ 3 = lam * (ω 3 * a ^ 3 + bt * ω 2 * a ^ 2 + bt ^ 2 * ω 1 * a +
      bt ^ 3 * ω 0) := by
    field_simp at hc
    linarith
  have key : α * bt ^ 4 * lam * yk = (a - bt * (1 - δ)) * lam *
      (ω 3 * a ^ 3 + bt * ω 2 * a ^ 2 + bt ^ 2 * ω 1 * a + bt ^ 3 * ω 0) := by
    linear_combination (-bt ^ 3) * hg + (a - bt * (1 - δ)) * hl
  have hyk : yk = (a - bt * (1 - δ)) * lam *
      (ω 3 * a ^ 3 + bt * ω 2 * a ^ 2 + bt ^ 2 * ω 1 * a + bt ^ 3 * ω 0) /
        (α * bt ^ 4 * lam) := by
    rw [eq_div_iff (by positivity)]
    linear_combination key
  rw [hyk]
  field_simp
  ring

/-- HM, p. 184: from `(1 − δ)k + s₁ = ak`, new projects are `s₁ = (a + δ − 1)k`. -/
theorem ttb_s1 {a δ k s1 : ℝ} (h : (1 - δ) * k + s1 = a * k) : s1 = (a + δ - 1) * k := by
  linarith

/-- HM, (4.33), p. 182, in the stationary scaled solution: `as_{i,t+1} = s_{i+1,t}` gives
`s₂ = as₁`, `s₃ = a²s₁`, `s₄ = a³s₁`. -/
theorem ttb_pipeline_ss {a s1 s2 s3 s4 : ℝ} (h1 : a * s1 = s2) (h2 : a * s2 = s3)
    (h3 : a * s3 = s4) : s2 = a * s1 ∧ s3 = a ^ 2 * s1 ∧ s4 = a ^ 3 * s1 := by
  refine ⟨h1.symm, ?_, ?_⟩
  · rw [← h2, ← h1]; ring
  · rw [← h3, ← h2, ← h1]; ring

/-- HM, p. 184: total investment per unit of capital,
`i/k = (1/k)Σωᵢsᵢ = (a + δ − 1)Σᵢa^{i−1}ωᵢ`. -/
theorem ttb_ik {a δ k : ℝ} (hk : k ≠ 0) (ω : Fin 4 → ℝ) :
    (ω 0 * ((a + δ - 1) * k) + ω 1 * (a * ((a + δ - 1) * k)) +
        ω 2 * (a ^ 2 * ((a + δ - 1) * k)) + ω 3 * (a ^ 3 * ((a + δ - 1) * k))) / k =
      (a + δ - 1) * ∑ i : Fin 4, a ^ (i : ℕ) * ω i := by
  rw [Fin.sum_univ_four, div_eq_iff hk]
  change _ = (a + δ - 1) * (a ^ 0 * ω 0 + a ^ 1 * ω 1 + a ^ 2 * ω 2 + a ^ 3 * ω 3) * k
  ring

/-- HM, p. 184: with `Z = 1`, `y = k^αL^{1−α}` gives `k = L(y/k)^{1/(α−1)}`. -/
theorem ttb_kL {α k L : ℝ} (hα : α < 1) (hk : 0 < k) (hL : 0 < L) :
    k = L * (k ^ α * L ^ (1 - α) / k) ^ (1 / (α - 1)) := by
  have h1 : (α - 1) ≠ 0 := by linarith
  have e : k ^ α * L ^ (1 - α) / k = (k / L) ^ (α - 1) := by
    rw [Real.div_rpow hk.le hL.le, Real.rpow_sub_one hk.ne', show 1 - α = -(α - 1) by ring,
      Real.rpow_neg hL.le]
    field_simp
  rw [e, ← Real.rpow_mul (div_pos hk hL).le, mul_one_div_cancel h1, Real.rpow_one]
  field_simp

/-- HM, p. 184: the stationary (4.35b) `θc/(1 − L) = (1 − α)y/L` determines hours,
`L = (1 − α)(y/c)/(θ + (1 − α)(y/c))`. -/
theorem ttb_L {θ α c y L : ℝ} (hc : 0 < c) (hL0 : 0 < L) (hL1 : L < 1) (hθ : 0 < θ)
    (h : θ * c / (1 - L) = (1 - α) * y / L) :
    L = (1 - α) * (y / c) / (θ + (1 - α) * (y / c)) := by
  have h1 : (1 - L) ≠ 0 := by linarith
  field_simp at h
  have hden : θ + (1 - α) * (y / c) ≠ 0 := by
    have : (1 - α) * y = θ * c * L / (1 - L) := by field_simp; linarith
    have hpos : 0 < (1 - α) * (y / c) := by
      rw [← mul_div_assoc, this]; positivity
    linarith
  rw [eq_div_iff hden]
  field_simp
  linarith

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The monopolistically competitive economy

HM, §4.6.1, pp. 187–199, and Appendix A.7, pp. 217–218. The final good is the CES aggregate
(4.38) of intermediate goods with markup parameter `θ_Y > 0`, i.e. elasticity
`ε = (1 + θ_Y)/θ_Y`; labour services are bundled in the same way (4.42) with `θ_L`.

* `nk_eps`, `eq_4_38`, `eq_4_40`: the book's exponents in terms of `ε`; the CES aggregate and the
  price index are Galí's `cesAgg` and `priceIndex` with `ε = (1 + θ)/θ`.
* `eq_4_39_41`: on the continuum `[0, 1]`, the demand (4.39) `Y(j) = (P(j)/P)^{−(1+θ)/θ}Y`
  produces `Y`, costs `PY` (zero profit, (4.41)) and is cost minimising (AKMM's `env_ces`); the
  same theorem with `θ_L` gives the labour demand (4.43) and wage index (4.44).
* `appx_7_foc`: Appendix A.7, the pointwise first-order condition
  `PY^{θ/(1+θ)}Y(j)^{−θ/(1+θ)} = P(j)` is equivalent to the demand function (4.39).
* `markup_optimal`, `eq_4_45`, `eq_4_52`: by Bernoulli's inequality the profit
  `(x − m)x^{−(1+θ)/θ}` is maximised at the markup price `x = (1 + θ)m`: the union's wage markup
  (4.45) and the producers' price markup (4.52).
* `eq_4_49_kappa`, `eq_4_50`, `nk_ac_eq_mc`, `eq_4_53`: common capital–labour ratio,
  aggregation, average cost equals marginal cost, and sector profits.
* `eq_4_60a`, `eq_4_60b`, `nk_labour_supply`: the household's first-order conditions for the
  utility (4.59) and the labour supply condition `W/P = L^νC`.
* `nk_resource`: budgets (4.54), (4.57) and profits (4.46), (4.53) give `Y = C + I + G`.
* `eq_4_61a`, `eq_4_61b`, `eq_4_61d`, `eq_4_61i`: the scaled system.
* `eq_4_62a`–`eq_4_62h`: the deterministic stationary equilibrium.
* `eq_4_62h_antitone`, `nk_mpk_strictMono`, `nk_mpl_strictAnti`, **correction** (p. 198): the
  capital–labour ratio is a strictly *decreasing* function of the price markup `θ_Y` (the book
  says increasing); the marginal product of capital increases, that of labour decreases (the
  book says both increase).
* `nk_neutrality`: the Taylor rule (4.61h) and the bond Euler equation (4.61j) are the only
  equations containing `R`, `π` and `ε_R`; for every real path and every path of interest-rate
  shocks they have a solution, so the shocks have no real effects (the neutrality of Figure 4.4).
  Stated for perfect-foresight paths.
-/

namespace HM.PerturbationApplications

open MeasureTheory

/-- HM, (4.38)–(4.40): with `ε = (1 + θ)/θ`, `ε > 1`, `(ε − 1)/ε = 1/(1 + θ)`, `1 − ε = −1/θ`,
`(1 − ε)⁻¹ = −θ`. -/
theorem nk_eps {θ : ℝ} (hθ : 0 < θ) :
    1 < (1 + θ) / θ ∧ ((1 + θ) / θ - 1) / ((1 + θ) / θ) = 1 / (1 + θ) ∧
      1 - (1 + θ) / θ = -(1 / θ) ∧ (1 - (1 + θ) / θ)⁻¹ = -θ := by
  have h1 : (1 : ℝ) + θ ≠ 0 := by linarith
  refine ⟨by rw [lt_div_iff₀ hθ]; linarith, by field_simp; ring, by field_simp; ring, ?_⟩
  rw [show 1 - (1 + θ) / θ = -(1 / θ) by field_simp; ring, inv_neg, one_div, inv_inv]

/-- **(4.38)** (HM, p. 188): the CES aggregate `(∫Y(j)^{1/(1+θ)})^{1+θ}` is Galí's `cesAgg` with
`ε = (1 + θ)/θ`. -/
theorem eq_4_38 {J : Type*} [MeasurableSpace J] (μ : Measure J) {θ : ℝ} (hθ : 0 < θ)
    (y : J → ℝ) :
    Gali.BasicNewKeynesianModel.CES.cesAgg μ ((1 + θ) / θ) y =
      (∫ j, y j ^ (1 / (1 + θ)) ∂μ) ^ (1 + θ) := by
  unfold Gali.BasicNewKeynesianModel.CES.cesAgg
  rw [(nk_eps hθ).2.1, one_div, inv_inv]

/-- **(4.40)** (HM, p. 189): the price index `(∫P(j)^{−1/θ})^{−θ}` is Galí's `priceIndex`. -/
theorem eq_4_40 {J : Type*} [MeasurableSpace J] (μ : Measure J) {θ : ℝ} (hθ : 0 < θ)
    (P : J → ℝ) :
    Gali.BasicNewKeynesianModel.CES.priceIndex μ ((1 + θ) / θ) P =
      (∫ j, P j ^ (-(1 / θ)) ∂μ) ^ (-θ) := by
  unfold Gali.BasicNewKeynesianModel.CES.priceIndex
  rw [(nk_eps hθ).2.2.1, (nk_eps hθ).2.2.2.symm, (nk_eps hθ).2.2.1]

/-- **(4.39)–(4.41)** (HM, p. 189 and Appendix A.7): on `[0, 1]`, with positive prices, every
bundle costs at least `PY` (`Y` its CES aggregate), it costs exactly `PY` iff it is the demand
(4.39) almost everywhere, the demand schedule produces `Y`, and it costs `PY`: the final-good
producer earns no profit (4.41). (AKMM's `env_ces` with `ε = (1 + θ)/θ`; with `θ_L` this is
(4.43)–(4.44).) -/
theorem eq_4_39_41 {θ : ℝ} (hθ : 0 < θ) {Pj : ℝ → ℝ} (hP : ∀ j, 0 < Pj j)
    (hPi : IntegrableOn (fun j => Pj j ^ (1 - (1 + θ) / θ)) (Set.Icc 0 1)) {y : ℝ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hPy : IntegrableOn (fun j => Pj j * y j) (Set.Icc 0 1)) :
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    Gali.BasicNewKeynesianModel.CES.priceIndex μ ((1 + θ) / θ) Pj *
        Gali.BasicNewKeynesianModel.CES.cesAgg μ ((1 + θ) / θ) y ≤ ∫ j in Set.Icc 0 1, Pj j * y j ∧
      (∀ Y : ℝ, 0 ≤ Y → Gali.BasicNewKeynesianModel.CES.cesAgg μ ((1 + θ) / θ)
        (Gali.BasicNewKeynesianModel.CES.demand μ ((1 + θ) / θ) Pj Y) = Y) ∧
      ∀ Y : ℝ, ∫ j in Set.Icc 0 1,
        Pj j * Gali.BasicNewKeynesianModel.CES.demand μ ((1 + θ) / θ) Pj Y j =
          Gali.BasicNewKeynesianModel.CES.priceIndex μ ((1 + θ) / θ) Pj * Y := by
  obtain ⟨h1, -, h3, h4⟩ := AKMM.NominalFrictions.env_ces (nk_eps hθ).1 hP hPi hy hPy
  exact ⟨h1, h3, h4⟩

/-- Appendix A.7 (HM, p. 217): the bracket of the variational first-order condition vanishes,
`PY^{θ/(1+θ)}Y(j)^{−θ/(1+θ)} = P(j)`, iff `Y(j) = (P(j)/P)^{−(1+θ)/θ}Y` (4.39). (The book writes
`θ_N` for `θ_Y` here.) -/
theorem appx_7_foc {θ P Pj Y Yj : ℝ} (hθ : 0 < θ) (hP : 0 < P) (hPj : 0 < Pj) (hY : 0 < Y)
    (hYj : 0 < Yj) :
    P * Y ^ (θ / (1 + θ)) * Yj ^ (-(θ / (1 + θ))) = Pj ↔
      Yj = (Pj / P) ^ (-((1 + θ) / θ)) * Y := by
  have h1 : (1 : ℝ) + θ ≠ 0 := by linarith
  have hθ' := hθ.ne'
  have hr : P * Y ^ (θ / (1 + θ)) * Yj ^ (-(θ / (1 + θ))) = P * (Yj / Y) ^ (-(θ / (1 + θ))) := by
    rw [Real.div_rpow hYj.le hY.le, Real.rpow_neg hY.le, div_inv_eq_mul]; ring
  rw [hr]
  constructor
  · intro h
    have hq : (Yj / Y) ^ (-(θ / (1 + θ))) = Pj / P := by
      rw [← h]; field_simp
    have : Yj / Y = (Pj / P) ^ (-((1 + θ) / θ)) := by
      rw [← hq, ← Real.rpow_mul (div_pos hYj hY).le,
        show -(θ / (1 + θ)) * -((1 + θ) / θ) = 1 by field_simp, Real.rpow_one]
    rw [← this]; field_simp
  · intro h
    have : Yj / Y = (Pj / P) ^ (-((1 + θ) / θ)) := by rw [h]; field_simp
    rw [this, ← Real.rpow_mul (div_pos hPj hP).le,
      show -((1 + θ) / θ) * -(θ / (1 + θ)) = 1 by field_simp, Real.rpow_one]
    field_simp

/-- The markup lemma behind (4.45) and (4.52): for `θ > 0`, `m > 0`, the profit
`(x − m)x^{−(1+θ)/θ}` over prices `x > 0` is maximised at `x = (1 + θ)m` (Bernoulli's inequality
`s^ε ≥ 1 + ε(s − 1)` for `ε = (1 + θ)/θ ≥ 1`). -/
theorem markup_optimal {θ m x : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hx : 0 < x) :
    (x - m) * x ^ (-((1 + θ) / θ)) ≤ ((1 + θ) * m - m) * ((1 + θ) * m) ^ (-((1 + θ) / θ)) := by
  set ε := (1 + θ) / θ with hε
  set xs := (1 + θ) * m with hxs
  have hxs0 : 0 < xs := by positivity
  set s := x / xs with hs
  have hs0 : 0 < s := div_pos hx hxs0
  have hxeq : x = s * xs := by rw [hs]; field_simp
  have hε1 : 1 ≤ ε := (nk_eps hθ).1.le
  have hbern := one_add_mul_self_le_rpow_one_add (s := s - 1) (by linarith) hε1
  rw [add_sub_cancel] at hbern
  have hpow : x ^ (-ε) = s ^ (-ε) * xs ^ (-ε) := by
    rw [hxeq, Real.mul_rpow hs0.le hxs0.le]
  rw [hpow]
  have hxsp : 0 < xs ^ (-ε) := Real.rpow_pos_of_pos hxs0 _
  have hsp : 0 < s ^ ε := Real.rpow_pos_of_pos hs0 _
  have hsn : s ^ (-ε) = (s ^ ε)⁻¹ := Real.rpow_neg hs0.le ε
  rw [hsn]
  have key : (x - m) * (s ^ ε)⁻¹ ≤ xs - m := by
    rw [mul_inv_le_iff₀ hsp]
    -- x − m = m((1 + θ)s − 1) ≤ θm s^ε  ⟺  1 + ε(s − 1) ≤ s^ε
    have e1 : x - m = m * ((1 + θ) * s - 1) := by rw [hxeq, hxs]; ring
    have e2 : xs - m = θ * m := by rw [hxs]; ring
    have e3 : (1 + θ) * s - 1 = θ * (1 + ε * (s - 1)) := by rw [hε]; field_simp; ring
    rw [e1, e2, e3]
    have := mul_le_mul_of_nonneg_left hbern (mul_nonneg hm.le hθ.le)
    nlinarith [this]
  calc (x - m) * ((s ^ ε)⁻¹ * xs ^ (-ε)) = ((x - m) * (s ^ ε)⁻¹) * xs ^ (-ε) := by ring
    _ ≤ (xs - m) * xs ^ (-ε) := mul_le_mul_of_nonneg_right key hxsp.le

/-- **(4.45)** (HM, p. 190): the union's profit `(W(h) − W)(W(h)/W̃)^{−(1+θ_L)/θ_L}L̃` is
maximised by the wage markup `W(h) = (1 + θ_L)W`. -/
theorem eq_4_45 {θL W Wt Lt Wh : ℝ} (hθ : 0 < θL) (hW : 0 < W) (hWt : 0 < Wt) (hLt : 0 ≤ Lt)
    (hWh : 0 < Wh) :
    (Wh - W) * (Wh / Wt) ^ (-((1 + θL) / θL)) * Lt ≤
      ((1 + θL) * W - W) * ((1 + θL) * W / Wt) ^ (-((1 + θL) / θL)) * Lt := by
  rw [Real.div_rpow hWh.le hWt.le, Real.div_rpow (by positivity) hWt.le]
  have h := markup_optimal hθ hW hWh
  have hc : 0 ≤ (Wt ^ (-((1 + θL) / θL)))⁻¹ * Lt :=
    mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hWt.le _)) hLt
  calc (Wh - W) * (Wh ^ (-((1 + θL) / θL)) / Wt ^ (-((1 + θL) / θL))) * Lt =
      ((Wh - W) * Wh ^ (-((1 + θL) / θL))) * ((Wt ^ (-((1 + θL) / θL)))⁻¹ * Lt) := by ring
    _ ≤ (((1 + θL) * W - W) * ((1 + θL) * W) ^ (-((1 + θL) / θL))) *
        ((Wt ^ (-((1 + θL) / θL)))⁻¹ * Lt) := mul_le_mul_of_nonneg_right h hc
    _ = _ := by ring

/-- **(4.52)** (HM, p. 192): substituting the demand (4.39) into the profit (4.51), the variable
part `(p − mc)p^{−(1+θ_Y)/θ_Y}Y` is maximised by the relative price `p = (1 + θ_Y)mc`. -/
theorem eq_4_52 {θY mc Y p : ℝ} (hθ : 0 < θY) (hmc : 0 < mc) (hY : 0 ≤ Y) (hp : 0 < p) :
    (p - mc) * p ^ (-((1 + θY) / θY)) * Y ≤
      ((1 + θY) * mc - mc) * ((1 + θY) * mc) ^ (-((1 + θY) / θY)) * Y :=
  mul_le_mul_of_nonneg_right (markup_optimal hθ hmc hp) hY

/-- HM, (4.49), p. 191: dividing the cost-minimising conditions, every producer chooses the
capital–labour ratio `κ = K(j)/(AL̃(j)) = (w̃/r)·α/(1 − α)`. -/
theorem eq_4_49_kappa {mc Z α κ wt r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (hmc : 0 < mc) (hZ : 0 < Z) (ha : wt = mc * (1 - α) * Z * κ ^ α)
    (hb : r = mc * α * Z * κ ^ (α - 1)) : κ = wt / r * (α / (1 - α)) := by
  have h1 : (1 : ℝ) - α ≠ 0 := by linarith
  rw [ha, hb, Real.rpow_sub_one hκ.ne']
  have : 0 < κ ^ α := Real.rpow_pos_of_pos hκ α
  field_simp

/-- **(4.50)** (HM, p. 191): with the common ratio `κ = K/(AL̃)`, aggregate output of the
intermediate sector is `AZκ^αL̃ − AF = ZK^α(AL̃)^{1−α} − AF`. -/
theorem eq_4_50 {Z κ A Lt F α : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hL : 0 < Lt) :
    A * Z * κ ^ α * Lt - A * F = Z * (κ * (A * Lt)) ^ α * (A * Lt) ^ (1 - α) - A * F := by
  rw [Real.mul_rpow hκ.le (mul_pos hA hL).le]
  have h : (A * Lt) ^ α * (A * Lt) ^ (1 - α) = A * Lt := by
    rw [← Real.rpow_add (mul_pos hA hL), add_sub_cancel, Real.rpow_one]
  linear_combination (-(Z * κ ^ α)) * h

/-- HM, (4.50), p. 191, the integral form: `∫(AL̃(j))Zκ^α dj − AF = AZκ^α∫L̃(j)dj − AF`. -/
theorem eq_4_50_integral {Z κ A F α : ℝ} (L : ℝ → ℝ) (hL : IntegrableOn L (Set.Icc (0 : ℝ) 1)) :
    ∫ j in Set.Icc (0 : ℝ) 1, (A * L j * Z * κ ^ α - A * F) =
      A * Z * κ ^ α * (∫ j in Set.Icc (0 : ℝ) 1, L j) - A * F := by
  have h1 : IntegrableOn (fun j => A * L j * Z * κ ^ α) (Set.Icc (0 : ℝ) 1) :=
    ((hL.const_mul A).mul_const Z).mul_const _
  rw [integral_sub h1 (integrable_const _), integral_const, integral_mul_const,
    integral_mul_const, integral_const_mul]
  simp only [measureReal_restrict_apply_univ, Real.volume_real_Icc, sub_zero,
    max_eq_left zero_le_one, smul_eq_mul, one_mul]
  ring

/-- HM, p. 191: with output `Y(j) + F = ZK(j)^α(AL(j))^{1−α}` and the cost-minimising conditions
(4.49), average cost `(w̃AL + rK)/(Y + F)` equals marginal cost. -/
theorem nk_ac_eq_mc {mc Z α K AL wt r : ℝ} (hK : 0 < K) (hAL : 0 < AL) (hZ : 0 < Z)
    (ha : wt = mc * (1 - α) * Z * K ^ α * AL ^ (-α))
    (hb : r = mc * α * Z * K ^ (α - 1) * AL ^ (1 - α)) :
    (wt * AL + r * K) / (Z * K ^ α * AL ^ (1 - α)) = mc := by
  have hY : 0 < Z * K ^ α * AL ^ (1 - α) := by positivity
  rw [div_eq_iff hY.ne', ha, hb]
  have e1 : AL ^ (-α) * AL = AL ^ (1 - α) := by
    rw [show 1 - α = -α + 1 by ring, Real.rpow_add_one hAL.ne']
  have e2 : K ^ (α - 1) * K = K ^ α := by
    rw [Real.rpow_sub_one hK.ne']; field_simp
  linear_combination (mc * (1 - α) * Z * K ^ α) * e1 + (mc * α * Z * AL ^ (1 - α)) * e2

/-- **(4.53)** (HM, p. 192): in the symmetric equilibrium (`P(j) = P`) the profits of the
intermediate sector are `D^Y = Y − mc·ZK^α(AL̃)^{1−α}`, since `w̃AL̃ + rK = mc·ZK^α(AL̃)^{1−α}`. -/
theorem eq_4_53 {Y mc Z α K AL wt r : ℝ} (hK : 0 < K) (hAL : 0 < AL) (hZ : 0 < Z)
    (ha : wt = mc * (1 - α) * Z * K ^ α * AL ^ (-α))
    (hb : r = mc * α * Z * K ^ (α - 1) * AL ^ (1 - α)) :
    Y - (wt * AL + r * K) = Y - mc * (Z * K ^ α * AL ^ (1 - α)) := by
  have hY : 0 < Z * K ^ α * AL ^ (1 - α) := by positivity
  have := nk_ac_eq_mc hK hAL hZ ha hb
  rw [div_eq_iff hY.ne'] at this
  rw [this]

/-- The household's period utility (4.59), `C^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))/(1 − η)`. -/
noncomputable def nkU (η ν C L : ℝ) : ℝ :=
  C ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) / (1 - η)

/-- **(4.60a)** (HM, p. 194): `Λ = ∂u/∂C = C^{−η}exp((η − 1)L^{1+ν}/(1 + ν))`. -/
theorem eq_4_60a {η ν C L : ℝ} (hη : η ≠ 1) (hC : 0 < C) :
    HasDerivAt (fun x => nkU η ν x L) (C ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)))
      C := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hC.ne')).mul_const
    (Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)))).div_const (1 - η)
  convert this using 1
  · rfl
  · rw [show 1 - η - 1 = -η by ring]; field_simp

/-- **(4.60b)** (HM, p. 194): `∂u/∂L = −C^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))L^ν` (for `L > 0`). -/
theorem eq_4_60b {η ν C L : ℝ} (hη : η ≠ 1) (hν : -1 < ν) (hL : 0 < L) :
    HasDerivAt (fun l => nkU η ν C l)
      (-(C ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * L ^ ν)) L := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h2 : (1 : ℝ) + ν ≠ 0 := by linarith
  have hp := ((Real.hasDerivAt_rpow_const (p := 1 + ν) (Or.inl hL.ne')).const_mul
    (η - 1)).div_const (1 + ν)
  have := ((hp.exp).const_mul (C ^ (1 - η))).div_const (1 - η)
  convert this using 1
  · funext l; unfold nkU; ring
  · rw [show 1 + ν - 1 = ν by ring]
    field_simp
    ring

/-- HM, p. 194: (4.60a) and (4.60b) combine into the labour supply condition `W/P = L^νC`. -/
theorem nk_labour_supply {η ν C L Λ w : ℝ} (hC : 0 < C)
    (ha : Λ = C ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)))
    (hb : 0 = -(C ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * L ^ ν) + Λ * w) :
    w = L ^ ν * C := by
  have hE : 0 < Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) := Real.exp_pos _
  have hc1 : C ^ (1 - η) = C * C ^ (-η) := by
    rw [show 1 - η = 1 + -η by ring, Real.rpow_add hC, Real.rpow_one]
  have hCη : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  rw [ha, hc1] at hb
  have : C ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * (w - L ^ ν * C) = 0 := by
    linear_combination -hb
  have := (mul_eq_zero.mp this).resolve_left (by positivity)
  linarith

/-- HM, p. 195: inserting the union's profit (4.46), the intermediate sector's profit
`D^Y = Y − (W̃/P)L̃ − rK` and the government budget (4.54) into the household's budget (4.57)
(with equality) gives the resource constraint `Y = C + I + G` (with `L = L̃`). -/
theorem nk_resource {C I G Y w wt L rK DL DY Bn B R T P : ℝ}
    (hDL : DL = wt * L - w * L) (hDY : DY = Y - wt * L - rK)
    (hgov : (Bn - B) / P = G + (R - 1) * B / P - T)
    (hhh : C + I + (Bn - B) / P = w * L + DL + rK + DY + (R - 1) * B / P - T) :
    Y = C + I + G := by
  rw [hgov, hDL, hDY] at hhh
  linarith

/-- **(4.61a)** (HM, p. 195): with `C = Ac` and `λ = A^ηΛ`, (4.60a) becomes
`λ = c^{−η}exp((η − 1)L^{1+ν}/(1 + ν))`. -/
theorem eq_4_61a {η ν A c L : ℝ} (hA : 0 < A) (hc : 0 < c) :
    A ^ η * ((A * c) ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν))) =
      c ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) := by
  rw [Real.mul_rpow hA.le hc.le, Real.rpow_neg hA.le]
  have : 0 < A ^ η := Real.rpow_pos_of_pos hA η
  field_simp

/-- **(4.61b)** (HM, p. 195): with `w = W/(AP)`, `C = Ac`, `W/P = L^νC` becomes `w = cL^ν`. -/
theorem eq_4_61b {A c L ν WP : ℝ} (hA : 0 < A) (h : WP = L ^ ν * (A * c)) :
    WP / A = c * L ^ ν := by
  rw [h]; field_simp

/-- **(4.61d)** (HM, p. 195): with `W̃ = (1 + θ_L)W`, `mc = 1/(1 + θ_Y)`, `K = Ak` and `L̃ = L`,
(4.49a) becomes `(1 + θ_L)w = (1 − α)/(1 + θ_Y)·Zk^αL^{−α}`. -/
theorem eq_4_61d {θL θY α Z A k L w : ℝ} (hA : 0 < A) (hk : 0 < k) (hL : 0 < L)
    (h : (1 + θL) * w = 1 / (1 + θY) * (1 - α) * Z * (A * k) ^ α * (A * L) ^ (-α)) :
    (1 + θL) * w = (1 - α) / (1 + θY) * Z * k ^ α * L ^ (-α) := by
  rw [h, Real.mul_rpow hA.le hk.le, Real.mul_rpow hA.le hL.le, Real.rpow_neg hA.le,
    Real.rpow_neg hL.le]
  have : 0 < A ^ α := Real.rpow_pos_of_pos hA α
  field_simp

/-- **(4.61i)** (HM, p. 195): with `λ_t = A_t^ηΛ_t` and `A_{t+1} = aA_t`, the Euler equation
`Λ_t = βΛ_{t+1}(1 − δ + r_{t+1})` becomes `λ_t = βa^{−η}λ_{t+1}(1 − δ + r_{t+1})` (for realised
paths). -/
theorem eq_4_61i {β δ r a A η Λ0 Λ1 : ℝ} (ha : 0 < a) (hA : 0 < A)
    (h : Λ0 = β * Λ1 * (1 - δ + r)) :
    A ^ η * Λ0 = β * a ^ (-η) * ((a * A) ^ η * Λ1) * (1 - δ + r) := by
  rw [h, Real.mul_rpow ha.le hA.le, Real.rpow_neg ha.le]
  have : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  field_simp

/-- **(4.62a)–(4.62b)** (HM, p. 196): zero profits in the intermediate sector,
`F = (1 − mc)k^αL^{1−α}`, make output `y = k^αL^{1−α} − F = mc·k^αL^{1−α}`. -/
theorem eq_4_62ab {mc kL F y : ℝ} (hF : F = (1 - mc) * kL) (hy : y = kL - F) : y = mc * kL := by
  rw [hy, hF]; ring

/-- **(4.62c)** (HM, p. 196): with `y = mc·k^αL^{1−α}`, (4.61e) `r = α·mc·k^{α−1}L^{1−α}` gives
`r = αy/k`. -/
theorem eq_4_62c {mc α k L y r : ℝ} (hk : 0 < k) (hy : y = mc * (k ^ α * L ^ (1 - α)))
    (hr : r = α * mc * k ^ (α - 1) * L ^ (1 - α)) : r = α * (y / k) := by
  rw [hr, hy, Real.rpow_sub_one hk.ne']
  field_simp

/-- **(4.62d)** (HM, p. 197): the stationary Euler equation `1 = βa^{−η}(1 − δ + αy/k)` gives
`y/k = (a^η − β(1 − δ))/(αβ)`. -/
theorem eq_4_62d {β a η δ α yk : ℝ} (hβ : 0 < β) (ha : 0 < a) (hα : 0 < α)
    (h : 1 = β * a ^ (-η) * (1 - δ + α * yk)) : yk = (a ^ η - β * (1 - δ)) / (α * β) := by
  rw [Real.rpow_neg ha.le] at h
  have : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  field_simp at h
  rw [eq_div_iff (by positivity)]
  linarith

/-- **(4.62e)–(4.62f)** (HM, p. 197): `ak = (1 − δ)k + i` gives `i/k = a − 1 + δ`, and
`y = c + i + γy` gives `c/k = (1 − γ)y/k − i/k`. -/
theorem eq_4_62ef {a δ γ k y c i : ℝ} (hk : k ≠ 0) (hg : a * k = (1 - δ) * k + i)
    (hf : y = c + i + γ * y) : i / k = a - 1 + δ ∧ c / k = (1 - γ) * (y / k) - i / k := by
  constructor
  · rw [div_eq_iff hk]; linarith
  · field_simp; linarith

/-- **(4.62g)** (HM, p. 197): combining (4.61b), (4.61d) and (4.62b),
`(1 + θ_L)cL^ν = (1 − α)y/L`, so `L = [(y/k)/(c/k)·(1 − α)/(1 + θ_L)]^{1/(1+ν)}`. -/
theorem eq_4_62g {θL α ν c y k L : ℝ} (hθ : 0 < θL) (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hν : 0 ≤ ν) (h : (1 + θL) * (c * L ^ ν) = (1 - α) * y / L) :
    L = ((y / k) / (c / k) * ((1 - α) / (1 + θL))) ^ (1 / (1 + ν)) := by
  have h1 : 0 < 1 + θL := by linarith
  have hLp : L ^ (1 + ν) = (y / k) / (c / k) * ((1 - α) / (1 + θL)) := by
    rw [Real.rpow_add hL, Real.rpow_one]
    field_simp
    field_simp at h
    linarith
  rw [← hLp, ← Real.rpow_mul hL.le, mul_one_div_cancel (by linarith), Real.rpow_one]

/-- **(4.62h)** (HM, p. 197): `y/k = mc·(k/L)^{α−1}` gives `k/L = ((y/k)/mc)^{1/(α−1)}`. -/
theorem eq_4_62h {mc α k L : ℝ} (hα : α < 1) (hmc : 0 < mc) (hk : 0 < k) (hL : 0 < L) :
    k / L = ((mc * (k / L) ^ (α - 1)) / mc) ^ (1 / (α - 1)) := by
  rw [mul_div_cancel_left₀ _ hmc.ne', ← Real.rpow_mul (div_pos hk hL).le,
    mul_one_div_cancel (by linarith), Real.rpow_one]

/-- HM, p. 198, **correction**: with `y/k` independent of `θ_Y` (4.62d) and `mc = 1/(1 + θ_Y)`,
the capital–labour ratio `k/L = ((y/k)(1 + θ_Y))^{1/(α−1)}` is a strictly *decreasing* function
of the price markup (the book: "an increasing function"). -/
theorem eq_4_62h_antitone {α yk : ℝ} (hα : α < 1) (hyk : 0 < yk) :
    StrictAntiOn (fun θY : ℝ => (yk * (1 + θY)) ^ (1 / (α - 1))) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  exact Real.rpow_lt_rpow_of_neg (by positivity) (by nlinarith)
    (div_neg_of_pos_of_neg one_pos (by linarith))

/-- HM, p. 198, **correction**: the marginal product of capital at the steady state,
`α(k/L)^{α−1} = α(y/k)(1 + θ_Y)`, is strictly increasing in `θ_Y`. -/
theorem nk_mpk_strictMono {α yk : ℝ} (hα0 : 0 < α) (hα : α < 1) (hyk : 0 < yk) :
    StrictMonoOn (fun θY : ℝ => α * ((yk * (1 + θY)) ^ (1 / (α - 1))) ^ (α - 1))
      (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have h1 : (α - 1) ≠ 0 := by linarith
  simp only
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1, Real.rpow_one,
    ← Real.rpow_mul (by positivity), one_div_mul_cancel h1, Real.rpow_one]
  nlinarith [mul_pos (mul_pos hα0 hyk) (sub_pos.mpr hxy)]

/-- HM, p. 198, **correction**: the marginal product of labour at the steady state,
`(1 − α)(k/L)^α`, is strictly *decreasing* in `θ_Y` (the book: increasing). -/
theorem nk_mpl_strictAnti {α yk : ℝ} (hα0 : 0 < α) (hα : α < 1) (hyk : 0 < yk) :
    StrictAntiOn (fun θY : ℝ => (1 - α) * ((yk * (1 + θY)) ^ (1 / (α - 1))) ^ α)
      (Set.Ici 0) := by
  intro x hx y hy hxy
  have hk := eq_4_62h_antitone hα hyk hx hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only at hk ⊢
  have hb : 0 < yk * (1 + y) := mul_pos hyk (by linarith)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Real.rpow_pos_of_pos hb _).le hk hα0)
    (by linarith)

/-- HM, p. 199, **neutrality of interest-rate shocks** (Figure 4.4): in (4.61) only the Taylor rule
(4.61h) and the bond Euler equation (4.61j) contain `R`, `π` and `ε_R`. For every real path
(`λ_t > 0`, `y_t > 0`) and every path of shocks `ε_R`, and from any initial `R₀, π₀ > 0`, these
two equations have a solution `(R_t, π_t)` (perfect foresight). Hence the real allocation is the
same for every path of interest-rate shocks. -/
theorem nk_neutrality {R0 π0 Rbar πbar ybar β a η ϑ1 ϑ2 ϑ3 : ℝ} (hR0 : 0 < R0) (hπ0 : 0 < π0)
    (hRbar : 0 < Rbar) (hπbar : 0 < πbar) (hybar : 0 < ybar) (hβ : 0 < β) (ha : 0 < a)
    (lam y εR : ℕ → ℝ) (hlam : ∀ t, 0 < lam t) (hy : ∀ t, 0 < y t) :
    ∃ R π : ℕ → ℝ, R 0 = R0 ∧ π 0 = π0 ∧ ∀ t,
      R (t + 1) = Rbar ^ (1 - ϑ1) * R t ^ ϑ1 * (π t / πbar) ^ (ϑ2 * (1 - ϑ1)) *
        (y t / ybar) ^ (ϑ3 * (1 - ϑ1)) * Real.exp (εR t) ∧
      lam t = β * a ^ (-η) * lam (t + 1) * R (t + 1) / π (t + 1) := by
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun t x =>
    (Rbar ^ (1 - ϑ1) * x.1 ^ ϑ1 * (x.2 / πbar) ^ (ϑ2 * (1 - ϑ1)) *
      (y t / ybar) ^ (ϑ3 * (1 - ϑ1)) * Real.exp (εR t),
     β * a ^ (-η) * lam (t + 1) * (Rbar ^ (1 - ϑ1) * x.1 ^ ϑ1 *
      (x.2 / πbar) ^ (ϑ2 * (1 - ϑ1)) * (y t / ybar) ^ (ϑ3 * (1 - ϑ1)) * Real.exp (εR t)) /
        lam t)
  let seq : ℕ → ℝ × ℝ := fun t => Nat.rec (R0, π0) (fun t x => step t x) t
  have hs : ∀ t, seq (t + 1) = step t (seq t) := fun t => rfl
  have hpos : ∀ t, 0 < (seq t).1 ∧ 0 < (seq t).2 := by
    intro t
    induction t with
    | zero => exact ⟨hR0, hπ0⟩
    | succ t ih =>
      rw [hs t]
      have h1 := ih.1
      have h2 := ih.2
      have h3 := hy t
      have h4 := hlam t
      have h5 := hlam (t + 1)
      dsimp only [step]
      constructor <;> positivity
  refine ⟨fun t => (seq t).1, fun t => (seq t).2, rfl, rfl, fun t => ⟨rfl, ?_⟩⟩
  have hR := (hpos (t + 1)).1
  have hl := hlam t
  have hl1 := hlam (t + 1)
  simp only
  rw [hs t] at hR ⊢
  dsimp only [step] at hR ⊢
  have ha' : 0 < a ^ (-η) := Real.rpow_pos_of_pos ha _
  have h1 := (hpos t).1
  have h2 := (hpos t).2
  have h3 := hy t
  field_simp

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Price staggering and the price Phillips curve

HM, §4.6.2, pp. 199–201, and Appendix A.8, pp. 219–222. A fraction `1 − ϕ` of intermediate
producers re-optimises its price; the others index it, `P_t(j) = π_{t−1}^ιπ^{1−ι}P_{t−1}(j)`
(`ι = ι_Y`, `π` the target). Write `ε = (1 + θ)/θ` (so `1 − ε = −1/θ`).

* `xIdx`, `appx_8_2`, `eq_4_63`: `X_{t,s} = Π_{i=1}^{s}π_{t+i−1}^ιπ^{1−ι}/π_{t+i}`, the recursion
  (A.8.2), and `P_{t+s}(j)/P_{t+s} = X_{t,s}p_t` under the indexation rule.
* `eq_4_65_term`, `eq_4_66a`: the derivative of each profit term (p. 200) and the solution of the
  first-order condition (4.65), `p_t = (1 + θ)Ψ₁/Ψ₂`.
* `psi1`, `psi2`, `eq_4_66b`, `eq_4_66c`: the two infinite sums and their recursions (for
  perfect-foresight paths, with summable sums); `psi_scaling`: the discount factor becomes
  `βa^{1−η}ϕ` in the scaled variables `ψ = A^{η−1}Ψ`.
* `eq_4_66d`, `eq_4_66e`, `eq_4_66f`: the price index, aggregate output `Ỹ = s_YY` and the
  dispersion recursion. **Correction** (A.8, pp. 220–221): the printed recursions for `P̃_t` give
  the non-optimisers the weight `1 − ϕ`; it must be `ϕ` (as in (4.66f)) — `appx_8_printed_false`.
* `nk_price_ss_p`, `nk_price_ss_s`, `eq_4_68ab`, `eq_4_68c`: the stationary solution `p = 1`,
  `s_Y = 1`, (4.68a)–(4.68c).
* `loglin_two`, `exp_monomial`, `appx_8_4b`, `appx_8_4c`, `appx_8_4d`: the log-linearisation:
  the derivative of the log of a two-term sum is the share-weighted average of the log-derivatives,
  which gives (A.8.4b)–(A.8.4d) at the stationary solution.
* `appx_8_pc`, `appx_8_nkpc`: (A.8.4a)–(A.8.4d) imply the hybrid New Keynesian Phillips curve
  `π̂_t = (1 − ϕ)(1 − β̃ϕ)/(ϕ(1 + ιβ̃))·m̂c_t + ι/(1 + ιβ̃)·π̂_{t−1} + β̃/(1 + ιβ̃)·π̂_{t+1}`,
  `β̃ = βa^{1−η}`.
-/

namespace HM.PerturbationApplications

open Finset

/-- HM, (4.63), p. 199: `X_{t,s} = Π_{i=1}^{s}π_{t+i−1}^ιπ̄^{1−ι}/π_{t+i}` (`X_{t,0} = 1`). -/
noncomputable def xIdx (ι πbar : ℝ) (π : ℕ → ℝ) (t s : ℕ) : ℝ :=
  ∏ i ∈ range s, π (t + i) ^ ι * πbar ^ (1 - ι) / π (t + i + 1)

theorem xIdx_pos {ι πbar : ℝ} {π : ℕ → ℝ} (hπ : ∀ t, 0 < π t) (hb : 0 < πbar) (t s : ℕ) :
    0 < xIdx ι πbar π t s :=
  prod_pos fun _ _ => div_pos (mul_pos (Real.rpow_pos_of_pos (hπ _) _)
    (Real.rpow_pos_of_pos hb _)) (hπ _)

/-- **(A.8.2)** (HM, p. 219): `X_{t,s+1} = (π_t^ιπ̄^{1−ι}/π_{t+1})X_{t+1,s}`, i.e.
`X_{t+1,s} = (π_{t+1}/(π_t^ιπ̄^{1−ι}))X_{t,s+1}`. -/
theorem appx_8_2 (ι πbar : ℝ) (π : ℕ → ℝ) (t s : ℕ) :
    xIdx ι πbar π t (s + 1) = π t ^ ι * πbar ^ (1 - ι) / π (t + 1) * xIdx ι πbar π (t + 1) s := by
  unfold xIdx
  rw [prod_range_succ']
  simp only [add_zero, mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [show t + (i + 1) = t + 1 + i by ring]

/-- **(4.63)** (HM, p. 199): under the indexation rule `P_{u+1}(j) = π_u^ιπ̄^{1−ι}P_u(j)` from `t`
on
and `π_{u+1} = P_{u+1}/P_u`, the relative price is `P_{t+s}(j)/P_{t+s} = X_{t,s}p_t`. -/
theorem eq_4_63 {ι πbar : ℝ} (P Pj π : ℕ → ℝ) (hP : ∀ u, 0 < P u) (t : ℕ)
    (hrule : ∀ u, Pj (t + u + 1) = π (t + u) ^ ι * πbar ^ (1 - ι) * Pj (t + u))
    (hπ : ∀ u, π (u + 1) = P (u + 1) / P u) (s : ℕ) :
    Pj (t + s) / P (t + s) = xIdx ι πbar π t s * (Pj t / P t) := by
  induction s with
  | zero => simp [xIdx]
  | succ s ih =>
    have h1 := hP (t + s)
    have h2 := hP (t + s + 1)
    have e : xIdx ι πbar π t (s + 1) * (Pj t / P t) =
        (π (t + s) ^ ι * πbar ^ (1 - ι) / π (t + s + 1)) * (xIdx ι πbar π t s * (Pj t / P t)) := by
      unfold xIdx; rw [prod_range_succ]; ring
    rw [e, ← ih, show t + (s + 1) = t + s + 1 by ring, hrule s, hπ (t + s)]
    field_simp

/-- HM, p. 200: the profit `X^{1−ε}p^{1−ε}Y − mc(X^{−ε}p^{−ε}Y + AF)` of a producer with relative
price `p` has derivative `(Y(j)/(θp))((1 + θ)mc − pX)`, `Y(j) = X^{−ε}p^{−ε}Y`; summing the
discounted terms gives (4.65). -/
theorem eq_4_65_term {θ X mc Y AF p : ℝ} (hθ : 0 < θ) (hX : 0 < X) (hp : 0 < p) :
    HasDerivAt (fun q => X ^ (1 - (1 + θ) / θ) * q ^ (1 - (1 + θ) / θ) * Y -
        mc * (X ^ (-((1 + θ) / θ)) * q ^ (-((1 + θ) / θ)) * Y + AF))
      (X ^ (-((1 + θ) / θ)) * p ^ (-((1 + θ) / θ)) * Y / (θ * p) * ((1 + θ) * mc - p * X)) p := by
  have h1 := (Real.hasDerivAt_rpow_const (p := 1 - (1 + θ) / θ) (Or.inl hp.ne')).const_mul
    (X ^ (1 - (1 + θ) / θ)) |>.mul_const Y
  have h2 := ((Real.hasDerivAt_rpow_const (p := -((1 + θ) / θ)) (Or.inl hp.ne')).const_mul
    (X ^ (-((1 + θ) / θ))) |>.mul_const Y |>.add_const AF).const_mul mc
  convert h1.sub h2 using 1
  have hX1 : X ^ (1 - (1 + θ) / θ) = X * X ^ (-((1 + θ) / θ)) := by
    rw [show 1 - (1 + θ) / θ = 1 + -((1 + θ) / θ) by ring, Real.rpow_add hX, Real.rpow_one]
  have hp1 : p ^ (1 - (1 + θ) / θ - 1) = p ^ (-((1 + θ) / θ)) := by ring_nf
  have hp2 : p ^ (-((1 + θ) / θ) - 1) = p ^ (-((1 + θ) / θ)) / p := by
    rw [Real.rpow_sub_one hp.ne']
  rw [hX1, hp1, hp2]
  field_simp
  ring

/-- **(4.66a)** (HM, p. 200): if the discounted first-order condition (4.65)
`Σₛ(βϕ)^sΛ_{t+s}((1 + θ)mc_{t+s} − pX_{t,s})Y_{t+s}(j)/θ = 0` holds (summable terms), then
`p = (1 + θ)Ψ₁/Ψ₂` with `Ψ₁ = Σ(βϕ)^sΛmcY(j)`, `Ψ₂ = Σ(βϕ)^sΛXY(j)`. -/
theorem eq_4_66a {θ p : ℝ} (hθ : 0 < θ) (d Λ mc X Yj : ℕ → ℝ)
    (h1 : Summable fun s => d s * Λ s * mc s * Yj s) (h2 : Summable fun s => d s * Λ s * X s * Yj s)
    (hΨ2 : ∑' s, d s * Λ s * X s * Yj s ≠ 0)
    (hfoc : ∑' s, d s * Λ s * ((1 + θ) * mc s - p * X s) * Yj s / θ = 0) :
    p = (1 + θ) * (∑' s, d s * Λ s * mc s * Yj s) / ∑' s, d s * Λ s * X s * Yj s := by
  have e : (fun s => d s * Λ s * ((1 + θ) * mc s - p * X s) * Yj s / θ) =
      fun s => (1 + θ) / θ * (d s * Λ s * mc s * Yj s) - p / θ * (d s * Λ s * X s * Yj s) := by
    funext s; field_simp
  rw [e, (h1.mul_left _).tsum_sub (h2.mul_left _), tsum_mul_left, tsum_mul_left] at hfoc
  rw [eq_div_iff hΨ2]
  field_simp at hfoc
  linarith

/-- HM, (4.66a), p. 200: the sum `Ψ₁_t = Σₛ(βϕ)^sΛ_{t+s}mc_{t+s}X_{t,s}^{−ε}p_t^{−ε}Y_{t+s}`. -/
noncomputable def psi1 (θ ι πbar bϕ : ℝ) (π p Λ mc Y : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑' s, bϕ ^ s * Λ (t + s) * mc (t + s) *
    (xIdx ι πbar π t s * p t) ^ (-((1 + θ) / θ)) * Y (t + s)

/-- HM, (4.66a), p. 200: the sum `Ψ₂_t = Σₛ(βϕ)^sΛ_{t+s}X_{t,s}·X_{t,s}^{−ε}p_t^{−ε}Y_{t+s}`. -/
noncomputable def psi2 (θ ι πbar bϕ : ℝ) (π p Λ Y : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑' s, bϕ ^ s * Λ (t + s) * xIdx ι πbar π t s *
    (xIdx ι πbar π t s * p t) ^ (-((1 + θ) / θ)) * Y (t + s)

/-- **(4.66b)** (HM, pp. 200 and 219–220), in levels: `Ψ₁_t = Λ_tmc_tp_t^{−ε}Y_t +
βϕ(π_t^ιπ̄^{1−ι}p_t/(π_{t+1}p_{t+1}))^{−ε}Ψ₁_{t+1}` (perfect foresight, summable sum). -/
theorem eq_4_66b {θ ι πbar bϕ : ℝ} {π p Λ mc Y : ℕ → ℝ} (hπ : ∀ t, 0 < π t) (hb : 0 < πbar)
    (hp : ∀ t, 0 < p t) (t : ℕ)
    (hs : Summable fun s => bϕ ^ s * Λ (t + s) * mc (t + s) *
      (xIdx ι πbar π t s * p t) ^ (-((1 + θ) / θ)) * Y (t + s)) :
    psi1 θ ι πbar bϕ π p Λ mc Y t = Λ t * mc t * p t ^ (-((1 + θ) / θ)) * Y t +
      bϕ * (π t ^ ι * πbar ^ (1 - ι) * p t / (π (t + 1) * p (t + 1))) ^ (-((1 + θ) / θ)) *
        psi1 θ ι πbar bϕ π p Λ mc Y (t + 1) := by
  unfold psi1
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  have hx0 : xIdx ι πbar π t 0 = 1 := by simp [xIdx]
  simp only [pow_zero, one_mul, add_zero, hx0]
  congr 1
  refine tsum_congr fun s => ?_
  have hX := xIdx_pos (ι := ι) hπ hb (t + 1) s
  have hpt := hp t
  have hpt1 := hp (t + 1)
  have hπt := hπ t
  have hπt1 := hπ (t + 1)
  have e1 : xIdx ι πbar π t (s + 1) * p t =
      (π t ^ ι * πbar ^ (1 - ι) * p t / (π (t + 1) * p (t + 1))) *
        (xIdx ι πbar π (t + 1) s * p (t + 1)) := by
    rw [appx_8_2]; field_simp
  rw [e1, Real.mul_rpow (by positivity) (by positivity), show t + (s + 1) = t + 1 + s by ring,
    pow_succ]
  ring

/-- **(4.66c)** (HM, pp. 200 and 220–221), in levels: `Ψ₂_t = Λ_tp_t^{−ε}Y_t +
βϕ(π_t^ιπ̄^{1−ι}/π_{t+1})^{1−ε}(p_t/p_{t+1})^{−ε}Ψ₂_{t+1}` (`1 − ε = −1/θ`). -/
theorem eq_4_66c {θ ι πbar bϕ : ℝ} {π p Λ Y : ℕ → ℝ} (hπ : ∀ t, 0 < π t) (hb : 0 < πbar)
    (hp : ∀ t, 0 < p t) (t : ℕ)
    (hs : Summable fun s => bϕ ^ s * Λ (t + s) * xIdx ι πbar π t s *
      (xIdx ι πbar π t s * p t) ^ (-((1 + θ) / θ)) * Y (t + s)) :
    psi2 θ ι πbar bϕ π p Λ Y t = Λ t * p t ^ (-((1 + θ) / θ)) * Y t +
      bϕ * (π t ^ ι * πbar ^ (1 - ι) / π (t + 1)) ^ (1 - (1 + θ) / θ) *
        (p t / p (t + 1)) ^ (-((1 + θ) / θ)) * psi2 θ ι πbar bϕ π p Λ Y (t + 1) := by
  unfold psi2
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  have hx0 : xIdx ι πbar π t 0 = 1 := by simp [xIdx]
  simp only [pow_zero, one_mul, add_zero, hx0, mul_one]
  congr 1
  refine tsum_congr fun s => ?_
  set c := π t ^ ι * πbar ^ (1 - ι) / π (t + 1) with hcdef
  have hc : 0 < c :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (hπ t) _) (Real.rpow_pos_of_pos hb _)) (hπ _)
  have hX := xIdx_pos (ι := ι) hπ hb (t + 1) s
  have hpt := hp t
  have hpt1 := hp (t + 1)
  have e0 : xIdx ι πbar π t (s + 1) = c * xIdx ι πbar π (t + 1) s := appx_8_2 ι πbar π t s
  have e1 : xIdx ι πbar π t (s + 1) * p t =
      (c * (p t / p (t + 1))) * (xIdx ι πbar π (t + 1) s * p (t + 1)) := by
    rw [e0]; field_simp
  have hcε : c * c ^ (-((1 + θ) / θ)) = c ^ (1 - (1 + θ) / θ) := by
    rw [show 1 - (1 + θ) / θ = 1 + -((1 + θ) / θ) by ring, Real.rpow_add hc, Real.rpow_one]
  rw [e1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc.le (by positivity),
    e0, show t + (s + 1) = t + 1 + s by ring, pow_succ, ← hcε]
  ring

/-- HM, (4.66b)–(4.66c), p. 200: in the scaled variables `ψᵢ = A_t^{η−1}Ψᵢ` (with
`Λ_{t+s}Y_{t+s} = λ_{t+s}y_{t+s}A_{t+s}^{1−η}` and `A_{t+s} = a^sA_t`) each discounted term
`(βϕ)^sA_{t+s}^{1−η}` becomes `A_t^{1−η}(βa^{1−η}ϕ)^s`: the discount factor `βa^{1−η}ϕ`. -/
theorem psi_scaling {a A bϕ η : ℝ} (ha : 0 < a) (hA : 0 < A) (s : ℕ) :
    bϕ ^ s * (a ^ s * A) ^ (1 - η) = A ^ (1 - η) * (bϕ * a ^ (1 - η)) ^ s := by
  rw [Real.mul_rpow (pow_pos ha s).le hA.le, mul_pow, ← Real.rpow_natCast (a ^ (1 - η)),
    ← Real.rpow_mul ha.le, ← Real.rpow_natCast a s, ← Real.rpow_mul ha.le,
    mul_comm (s : ℝ) (1 - η)]
  ring

/-- **(4.66d)** (HM, pp. 201 and 221): with a mass `1 − ϕ` of optimisers at `P_t(A)` and a mass `ϕ`
of rule-of-thumb producers at `P_t(N) = π_{t−1}^ιπ̄^{1−ι}P_{t−1}`, the price index
`P_t^{−1/θ} = (1 − ϕ)P_t(A)^{−1/θ} + ϕP_t(N)^{−1/θ}` gives
`1 = (1 − ϕ)p_t^{−1/θ} + ϕ(π_{t−1}^ιπ̄^{1−ι}/π_t)^{−1/θ}` with `π_t = P_t/P_{t−1}`. -/
theorem eq_4_66d {θ ϕ ι πbar Pt Pm PA πm : ℝ} (hPt : 0 < Pt) (hPm : 0 < Pm) (hPA : 0 < PA)
    (hπm : 0 < πm) (hb : 0 < πbar)
    (h : Pt ^ (-(1 / θ)) = (1 - ϕ) * PA ^ (-(1 / θ)) +
      ϕ * (πm ^ ι * πbar ^ (1 - ι) * Pm) ^ (-(1 / θ))) :
    1 = (1 - ϕ) * (PA / Pt) ^ (-(1 / θ)) +
      ϕ * (πm ^ ι * πbar ^ (1 - ι) / (Pt / Pm)) ^ (-(1 / θ)) := by
  have hc : 0 < πm ^ ι * πbar ^ (1 - ι) :=
    mul_pos (Real.rpow_pos_of_pos hπm _) (Real.rpow_pos_of_pos hb _)
  have hq : πm ^ ι * πbar ^ (1 - ι) / (Pt / Pm) = πm ^ ι * πbar ^ (1 - ι) * Pm / Pt := by
    field_simp
  rw [hq, Real.div_rpow hPA.le hPt.le, Real.div_rpow (by positivity) hPt.le]
  have : 0 < Pt ^ (-(1 / θ)) := Real.rpow_pos_of_pos hPt _
  field_simp
  linarith

/-- **(4.66e)** (HM, pp. 201 and 221): with the demands (4.39),
`Ỹ = ∫Y(j)dj = (P̃/P)^{−ε}Y` where `P̃^{−ε} = ∫P(j)^{−ε}dj`: `Ỹ = s_YY`. -/
theorem eq_4_66e {ε P Y : ℝ} (hP : 0 < P) (Pj : ℝ → ℝ) (hPj : ∀ j, 0 < Pj j) :
    ∫ j in Set.Icc (0 : ℝ) 1, (Pj j / P) ^ (-ε) * Y =
      ((∫ j in Set.Icc (0 : ℝ) 1, Pj j ^ (-ε)) / P ^ (-ε)) * Y := by
  have e : (fun j => (Pj j / P) ^ (-ε) * Y) = fun j => Pj j ^ (-ε) * (Y / P ^ (-ε)) := by
    funext j
    rw [Real.div_rpow (hPj j).le hP.le]
    ring
  rw [e, MeasureTheory.integral_mul_const]
  ring

/-- **(4.66f)** (HM, pp. 201 and 221), **corrected weight**: with
`P̃_t^{−ε} = (1 − ϕ)P_t(A)^{−ε} + ϕ(π_{t−1}^ιπ̄^{1−ι}P̃_{t−1})^{−ε}` (weight `ϕ` on the
non-optimisers), the dispersion `s_{Y,t} = (P̃_t/P_t)^{−ε}` follows
`s_{Y,t} = (1 − ϕ)p_t^{−ε} + ϕ(π_{t−1}^ιπ̄^{1−ι}/π_t)^{−ε}s_{Y,t−1}`. -/
theorem eq_4_66f {ε ϕ ι πbar Pt Pm PA Ptil Ptilm πm : ℝ} (hPt : 0 < Pt) (hPm : 0 < Pm)
    (hPA : 0 < PA) (hπm : 0 < πm) (hb : 0 < πbar) (hPtm : 0 < Ptilm)
    (h : Ptil = (1 - ϕ) * PA ^ (-ε) + ϕ * (πm ^ ι * πbar ^ (1 - ι) * Ptilm) ^ (-ε)) :
    Ptil / Pt ^ (-ε) = (1 - ϕ) * (PA / Pt) ^ (-ε) +
      ϕ * (πm ^ ι * πbar ^ (1 - ι) / (Pt / Pm)) ^ (-ε) * (Ptilm / Pm) ^ (-ε) := by
  have hc : 0 < πm ^ ι * πbar ^ (1 - ι) :=
    mul_pos (Real.rpow_pos_of_pos hπm _) (Real.rpow_pos_of_pos hb _)
  rw [h, Real.div_rpow hPA.le hPt.le, Real.div_rpow hc.le (div_pos hPt hPm).le,
    Real.div_rpow hPt.le hPm.le, Real.div_rpow hPtm.le hPm.le,
    Real.mul_rpow hc.le hPtm.le]
  have h1 : 0 < Pt ^ (-ε) := Real.rpow_pos_of_pos hPt _
  have h2 : 0 < Pm ^ (-ε) := Real.rpow_pos_of_pos hPm _
  field_simp

/-- HM, Appendix A.8, pp. 220–221, **the printed recursion is wrong**: the printed
`P̃_t^{−ε} = (1 − ϕ)P_t(j)^{−ε} + (1 − ϕ)(π_{t−1}^ιπ̄^{1−ι}P̃_{t−1})^{−ε}` fails at the
zero-inflation stationary state with all prices equal to one (`π = π̄ = 1`) unless `ϕ = 1/2`,
while the corrected recursion (weight `ϕ`) holds there for every `ϕ`. -/
theorem appx_8_printed_false {ε ι ϕ : ℝ} (hϕ : ϕ ≠ 1 / 2) :
    (1 : ℝ) ^ (-ε) ≠ (1 - ϕ) * (1 : ℝ) ^ (-ε) + (1 - ϕ) * ((1 : ℝ) ^ ι * 1 ^ (1 - ι) * 1) ^ (-ε) ∧
      (1 : ℝ) ^ (-ε) = (1 - ϕ) * (1 : ℝ) ^ (-ε) + ϕ * ((1 : ℝ) ^ ι * 1 ^ (1 - ι) * 1) ^ (-ε) := by
  simp only [Real.one_rpow, mul_one]
  refine ⟨fun h => hϕ (by linarith), by ring⟩

/-- HM, p. 201: at `π_t = π_{t−1} = π̄`, (4.66d) `1 = (1 − ϕ)p^{−1/θ} + ϕ` gives `p = 1`. -/
theorem nk_price_ss_p {θ ϕ ι πbar p : ℝ} (hθ : 0 < θ) (hϕ : ϕ < 1) (hb : 0 < πbar) (hp : 0 < p)
    (h : 1 = (1 - ϕ) * p ^ (-(1 / θ)) + ϕ * (πbar ^ ι * πbar ^ (1 - ι) / πbar) ^ (-(1 / θ))) :
    p = 1 := by
  have hb1 : πbar ^ ι * πbar ^ (1 - ι) / πbar = 1 := by
    rw [← Real.rpow_add hb, add_sub_cancel, Real.rpow_one, div_self hb.ne']
  rw [hb1, Real.one_rpow, mul_one] at h
  have hpp : p ^ (-(1 / θ)) = 1 := by
    have : (1 - ϕ) * (p ^ (-(1 / θ)) - 1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by linarith)
    linarith
  have := congrArg (fun z => z ^ (-θ)) hpp
  simp only [Real.one_rpow] at this
  rwa [← Real.rpow_mul hp.le, show -(1 / θ) * -θ = 1 by field_simp, Real.rpow_one] at this

/-- HM, p. 201: with `p = 1` and `π_t = π_{t−1} = π̄`, (4.66f) `s = (1 − ϕ) + ϕs` gives
`s_Y = 1`. -/
theorem nk_price_ss_s {ϕ s : ℝ} (hϕ : ϕ < 1) (h : s = (1 - ϕ) * 1 + ϕ * 1 * s) : s = 1 := by
  have : (1 - ϕ) * (s - 1) = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left (by linarith)
  linarith

/-- **(4.68a)–(4.68b)** (HM, p. 201): at the stationary solution (`p = 1`, constant inflation)
the recursions (4.66b)–(4.66c) are `ψ = λymc + bψ` and `ψ = λy + bψ` (`b = βa^{1−η}ϕ < 1`), so
`ψ₁ = λymc/(1 − b)` and `ψ₂ = λy/(1 − b)`. -/
theorem eq_4_68ab {b lam y mc ψ1 ψ2 : ℝ} (hb : b < 1) (h1 : ψ1 = lam * mc * y + b * ψ1)
    (h2 : ψ2 = lam * y + b * ψ2) : ψ1 = lam * y * mc / (1 - b) ∧ ψ2 = lam * y / (1 - b) := by
  have hb' : (1 : ℝ) - b ≠ 0 := by linarith
  constructor <;> rw [eq_div_iff hb'] <;> linarith

/-- **(4.68c)** (HM, p. 201): with `p = 1`, (4.66a) `p = (1 + θ)ψ₁/ψ₂` gives `mc = 1/(1 + θ)`. -/
theorem eq_4_68c {θ b lam y mc : ℝ} (hθ : 0 < θ) (hb : b < 1) (hl : 0 < lam) (hy : 0 < y)
    (h : 1 = (1 + θ) * (lam * y * mc / (1 - b)) / (lam * y / (1 - b))) : mc = 1 / (1 + θ) := by
  have hb' : (1 : ℝ) - b ≠ 0 := by linarith
  have h1 : (1 : ℝ) + θ ≠ 0 := by linarith
  have : (1 + θ) * (lam * y * mc / (1 - b)) / (lam * y / (1 - b)) = (1 + θ) * mc := by
    field_simp
  rw [this] at h
  field_simp
  linarith

/-- The log-linearisation lemma: for `A, B > 0`, `τ ↦ log(Ae^{τu} + Be^{τv})` has derivative
`(Au + Bv)/(A + B)` at `0`, the share-weighted average of the log-derivatives. -/
theorem loglin_two {A B u v : ℝ} (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (fun τ => Real.log (A * Real.exp (τ * u) + B * Real.exp (τ * v)))
      ((A * u + B * v) / (A + B)) 0 := by
  have hu : HasDerivAt (fun τ => τ * u) u 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const u
  have hv : HasDerivAt (fun τ => τ * v) v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const v
  have hs := (hu.exp.const_mul A).add (hv.exp.const_mul B)
  have := hs.log (by simp only [Pi.add_apply, zero_mul, Real.exp_zero, mul_one]; positivity)
  convert this using 1
  simp only [Pi.add_apply, zero_mul, Real.exp_zero, one_mul, mul_one]

/-- Along the path `x_k e^{τ x̂_k}` a monomial `Π x_k^{e_k}` is `Π x_k^{e_k}·exp(τΣe_kx̂_k)`
(the reason each term of (4.66b)–(4.66d) is an exponential in `τ`). -/
theorem exp_monomial {x e xh τ : ℝ} (hx : 0 < x) :
    (x * Real.exp (τ * xh)) ^ e = x ^ e * Real.exp (τ * (e * xh)) := by
  rw [Real.mul_rpow hx.le (Real.exp_pos _).le, ← Real.exp_mul]
  ring_nf

/-- **(A.8.4b)** (HM, p. 222): at the stationary solution the two terms of (4.66b) are the
shares `1 − b` and `b` of `ψ₁` (`b = βϕa^{1−η}`); along a direction of log-deviations the first
term moves with `λ̂ + m̂c − εp̂ + ŷ` and the second with `−ε(ιπ̂ + p̂) + ε(p̂' + π̂') + ψ̂₁'`, so
the
log-derivative of the right-hand side is the printed (A.8.4b). -/
theorem appx_8_4b {b ψ ε ι lh mch ph yh πh ph' πh' ψh' : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hψ : 0 < ψ) :
    HasDerivAt (fun τ => Real.log ((1 - b) * ψ * Real.exp (τ * (lh + mch - ε * ph + yh)) +
        b * ψ * Real.exp (τ * (-ε * (ι * πh + ph) + ε * (ph' + πh') + ψh'))))
      ((1 - b) * (-ε * ph + yh + mch + lh) - ε * b * (ι * πh + ph) +
        ε * b * (ph' + πh') + b * ψh') 0 := by
  have := loglin_two (A := (1 - b) * ψ) (B := b * ψ) (u := lh + mch - ε * ph + yh)
    (v := -ε * (ι * πh + ph) + ε * (ph' + πh') + ψh') (by nlinarith) (by positivity)
  convert this using 1
  field_simp
  ring

/-- **(A.8.4c)** (HM, p. 222): likewise for (4.66c), whose second term moves with
`(1 − ε)(ιπ̂ − π̂') − ε(p̂ − p̂') + ψ̂₂'` (`1 − ε = −1/θ`). -/
theorem appx_8_4c {b ψ θ ι lh ph yh πh ph' πh' ψh' : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hψ : 0 < ψ) (hθ : 0 < θ) :
    HasDerivAt (fun τ => Real.log ((1 - b) * ψ *
        Real.exp (τ * (lh - (1 + θ) / θ * ph + yh)) +
        b * ψ * Real.exp (τ * (-(1 / θ) * (ι * πh - πh') - (1 + θ) / θ * (ph - ph') + ψh'))))
      ((1 - b) * (-((1 + θ) / θ) * ph + yh + lh) - (1 + θ) / θ * b * (ph - ph') -
        1 / θ * b * (ι * πh - πh') + b * ψh') 0 := by
  have := loglin_two (A := (1 - b) * ψ) (B := b * ψ) (u := lh - (1 + θ) / θ * ph + yh)
    (v := -(1 / θ) * (ι * πh - πh') - (1 + θ) / θ * (ph - ph') + ψh') (by nlinarith)
    (by positivity)
  convert this using 1
  field_simp
  ring

/-- **(A.8.4d)** (HM, p. 222): the log of the right-hand side of (4.66d),
`(1 − ϕ)p^{−1/θ} + ϕ(π_{t−1}^ιπ̄^{1−ι}/π_t)^{−1/θ}`, has derivative
`−(1/θ)[(1 − ϕ)p̂ + ϕ(ιπ̂_{t−1} − π̂_t)]`; since the left-hand side is constant it vanishes, giving
`p̂_t = ϕ/(1 − ϕ)·(π̂_t − ιπ̂_{t−1})`. -/
theorem appx_8_4d {ϕ θ ι ph πh πmh : ℝ} (hϕ0 : 0 < ϕ) (hϕ1 : ϕ < 1) (hθ : 0 < θ)
    (h : ((1 - ϕ) * (-(1 / θ) * ph) + ϕ * (-(1 / θ) * (ι * πmh - πh))) / ((1 - ϕ) + ϕ) = 0) :
    HasDerivAt (fun τ => Real.log ((1 - ϕ) * Real.exp (τ * (-(1 / θ) * ph)) +
        ϕ * Real.exp (τ * (-(1 / θ) * (ι * πmh - πh)))))
      (((1 - ϕ) * (-(1 / θ) * ph) + ϕ * (-(1 / θ) * (ι * πmh - πh))) / ((1 - ϕ) + ϕ)) 0 ∧
      ph = ϕ / (1 - ϕ) * (πh - ι * πmh) := by
  refine ⟨loglin_two (by linarith) hϕ0, ?_⟩
  have h1 : (1 : ℝ) - ϕ ≠ 0 := by linarith
  rw [show (1 - ϕ) + ϕ = 1 by ring, div_one] at h
  field_simp at h ⊢
  linarith

/-- HM, p. 222: subtracting (A.8.4c) from (A.8.4b) and using (A.8.4a) `p̂ = ψ̂₁ − ψ̂₂`,
`p̂_t = (1 − b)m̂c_t − ιbπ̂_t + bπ̂_{t+1} + bp̂_{t+1}` (`b = βϕa^{1−η}`). -/
theorem appx_8_pc {b θ ι ph ψ1 ψ2 yh mch lh πh ph' πh' ψ1' ψ2' : ℝ} (hθ : 0 < θ)
    (ha : ph = ψ1 - ψ2) (ha' : ph' = ψ1' - ψ2')
    (hb : ψ1 = (1 - b) * (-((1 + θ) / θ) * ph + yh + mch + lh) -
      (1 + θ) / θ * b * (ι * πh + ph) + (1 + θ) / θ * b * (ph' + πh') + b * ψ1')
    (hc : ψ2 = (1 - b) * (-((1 + θ) / θ) * ph + yh + lh) - (1 + θ) / θ * b * (ph - ph') -
      1 / θ * b * (ι * πh - πh') + b * ψ2') :
    ph = (1 - b) * mch - ι * b * πh + b * πh' + b * ph' := by
  have hε : (1 + θ) / θ - 1 / θ = 1 := by field_simp; ring
  rw [ha, hb, hc]
  linear_combination (-b) * ha' + (b * πh' - ι * b * πh) * hε

/-- HM, p. 222, **the hybrid New Keynesian Phillips curve**: from `p̂_t = (1 − b)m̂c_t − ιbπ̂_t +
bπ̂_{t+1} + bp̂_{t+1}` and (A.8.4d) at `t` and `t + 1`, with `b = ϕβ̃`, `β̃ = βa^{1−η}`:
`π̂_t = (1 − ϕ)(1 − β̃ϕ)/(ϕ(1 + ιβ̃))·m̂c_t + ι/(1 + ιβ̃)·π̂_{t−1} + β̃/(1 + ιβ̃)·π̂_{t+1}`. -/
theorem appx_8_nkpc {ϕ bt ι mch πh πm πp ph ph' : ℝ} (hϕ0 : 0 < ϕ) (hϕ1 : ϕ < 1)
    (hbt : 0 < bt) (hι : 0 ≤ ι)
    (hpc : ph = (1 - ϕ * bt) * mch - ι * (ϕ * bt) * πh + ϕ * bt * πp + ϕ * bt * ph')
    (hd : ph = ϕ / (1 - ϕ) * (πh - ι * πm)) (hd' : ph' = ϕ / (1 - ϕ) * (πp - ι * πh)) :
    πh = (1 - ϕ) * (1 - bt * ϕ) / (ϕ * (1 + ι * bt)) * mch + ι / (1 + ι * bt) * πm +
      bt / (1 + ι * bt) * πp := by
  have h1 : (1 : ℝ) - ϕ ≠ 0 := by linarith
  have h2 : 0 < 1 + ι * bt := by positivity
  rw [hd, hd'] at hpc
  field_simp at hpc ⊢
  linear_combination hpc

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Wage staggering and the wage block

HM, §4.6.3–§4.6.4, pp. 202–206, and Appendix A.9, pp. 223–224. The union re-optimises the wage of
a fraction `1 − ϕ_L` of labour services; the others are indexed,
`W_t(h) = aπ_{t−1}^{ι_L}π̄^{1−ι_L}W_{t−1}(h)` (4.69). Write `ε = (1 + θ_L)/θ_L`.

* `eq_4_70`: the real wage per efficiency unit of a union that last re-optimised at `t` is
  `W_{t+s}(h)/(A_{t+s}P_{t+s}) = X^L_{t,s}w^o_t` with the same `X_{t,s}` as (4.63) (the factor `a`
  cancels against `A_{t+s} = aA_{t+s−1}`). (The book's (4.70) writes "`1` for `s = 1`" for `s = 0`.)
* `eq_4_71_term`: the derivative of each term of the union's objective is
  `(1/θ_L)[−X + (1 + θ_L)w_{t+s}/w^o]L_{t+s}(h)`, which gives (4.71); `eq_4_72a`: its solution
  `w^o = (1 + θ_L)Ξ₁/Ξ₂`.
* `appx_9_xi1`, `appx_9_xi2`: the sums `Ξ₁`, `Ξ₂` of (A.9.1)–(A.9.2) are the price-block sums
  `psi1`, `psi2` with `mc := w`, `p := w^o` and `Y := w̃^εL̃`, so their recursions (4.72b)–(4.72c)
  in
  levels follow from `eq_4_66b`, `eq_4_66c`.
* `wage_discount_corrected`, `union_real_profit`, **correction** (moderate confidence, §4.6.3 and
  A.9): the union's real profits in final-good units are `A_{t+s}(X^Lw^o − w_{t+s})L`, not the
  book's `(X^Lw^o − w_{t+s})L`; with `Λ_{t+s} = λ_{t+s}A_{t+s}^{−η}` the scaled discount factor is
  then `βa^{1−η}ϕ_L` (as in the price block), not the printed `βa^{−η}ϕ_L` of (4.72b), (4.72c),
  (4.74a), (4.74b), (4.78v), (4.78w). The stationary solution is unaffected (`eq_4_74`).
* `eq_4_72d`, `eq_4_72e`, `eq_4_72f`: the wage index, `L = s_LL̃` and the wage-dispersion
  recursion.
* `eq_4_74`, `eq_4_74c`, `nk_wage_ss_w`: the stationary solution `w^o = w̃`, `s_L = 1`, `L = L̃`,
  `ξ₁ = λwL̃/(1 − b)`, `ξ₂ = λL̃/(1 − b)` (for any discount factor `b < 1`) and
  `w^o = w̃ = (1 + θ_L)w`; §4.6.4: `w = w̃/(1 + θ_L)`.
-/

namespace HM.PerturbationApplications

open Finset

/-- **(4.70)** (HM, p. 202): under (4.69) from `t` on, `A_{u+1} = aA_u` and `π_{u+1} = P_{u+1}/P_u`,
the real wage per efficiency unit is `W_{t+s}(h)/(A_{t+s}P_{t+s}) = X^L_{t,s}w^o_t`. -/
theorem eq_4_70 {ι πbar a : ℝ} (ha : 0 < a) (P A Wh π : ℕ → ℝ) (hP : ∀ u, 0 < P u)
    (hA : ∀ u, 0 < A u) (t : ℕ) (hAg : ∀ u, A (u + 1) = a * A u)
    (hrule : ∀ u, Wh (t + u + 1) = a * π (t + u) ^ ι * πbar ^ (1 - ι) * Wh (t + u))
    (hπ : ∀ u, π (u + 1) = P (u + 1) / P u) (s : ℕ) :
    Wh (t + s) / (A (t + s) * P (t + s)) = xIdx ι πbar π t s * (Wh t / (A t * P t)) := by
  induction s with
  | zero => simp [xIdx]
  | succ s ih =>
    have h1 := hP (t + s)
    have h2 := hP (t + s + 1)
    have h3 := hA (t + s)
    have e : xIdx ι πbar π t (s + 1) * (Wh t / (A t * P t)) =
        (π (t + s) ^ ι * πbar ^ (1 - ι) / π (t + s + 1)) *
          (xIdx ι πbar π t s * (Wh t / (A t * P t))) := by
      unfold xIdx; rw [prod_range_succ]; ring
    rw [e, ← ih, show t + (s + 1) = t + s + 1 by ring, hrule s, hπ (t + s), hAg (t + s)]
    field_simp

/-- HM, (4.71), p. 202: the term `(Xw − c)(Xw/w̃)^{−ε}L̃` of the union's objective has derivative
`(1/θ)[−X + (1 + θ)c/w]·(Xw/w̃)^{−ε}L̃` in `w = w^o_t` (`c = w_{t+s}`, `ε = (1 + θ)/θ`). -/
theorem eq_4_71_term {θ X c wt Lt w : ℝ} (hθ : 0 < θ) (hX : 0 < X) (hwt : 0 < wt) (hw : 0 < w) :
    HasDerivAt (fun v => (X * v - c) * (X * v / wt) ^ (-((1 + θ) / θ)) * Lt)
      (1 / θ * (-X + (1 + θ) * c / w) * ((X * w / wt) ^ (-((1 + θ) / θ)) * Lt)) w := by
  have hk : ∀ v, 0 < v → (X * v / wt) ^ (-((1 + θ) / θ)) =
      (X / wt) ^ (-((1 + θ) / θ)) * v ^ (-((1 + θ) / θ)) := fun v hv => by
    rw [show X * v / wt = X / wt * v by ring, Real.mul_rpow (div_pos hX hwt).le hv.le]
  have h1 := ((((hasDerivAt_id w).const_mul X).sub_const c).mul
    ((Real.hasDerivAt_rpow_const (p := -((1 + θ) / θ)) (Or.inl hw.ne')).const_mul
      ((X / wt) ^ (-((1 + θ) / θ))))).mul_const Lt
  have hev : (fun v => (X * v - c) * (X * v / wt) ^ (-((1 + θ) / θ)) * Lt) =ᶠ[nhds w]
      fun v => (X * id v - c) * ((X / wt) ^ (-((1 + θ) / θ)) * v ^ (-((1 + θ) / θ))) * Lt := by
    filter_upwards [lt_mem_nhds hw] with v hv
    rw [hk v hv]; rfl
  refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hk w hw, Real.rpow_sub_one hw.ne']
  simp only [id, mul_one]
  field_simp
  ring

/-- **(4.72a)** (HM, p. 203): if the first-order condition (4.71)
`Σₛdₛ(−Xₛ + (1 + θ)cₛ/w)Lₛ = 0` holds (summable terms), `w = (1 + θ)Ξ₁/Ξ₂` with
`Ξ₁ = ΣdₛcₛLₛ`, `Ξ₂ = ΣdₛXₛLₛ`. -/
theorem eq_4_72a {θ w : ℝ} (hw : 0 < w) (d c X L : ℕ → ℝ) (h1 : Summable fun s => d s * c s * L s)
    (h2 : Summable fun s => d s * X s * L s) (hΞ2 : ∑' s, d s * X s * L s ≠ 0)
    (hfoc : ∑' s, d s * (-X s + (1 + θ) * c s / w) * L s = 0) :
    w = (1 + θ) * (∑' s, d s * c s * L s) / ∑' s, d s * X s * L s := by
  have e : (fun s => d s * (-X s + (1 + θ) * c s / w) * L s) =
      fun s => (1 + θ) / w * (d s * c s * L s) - d s * X s * L s := by
    funext s; field_simp; ring
  rw [e, (h1.mul_left _).tsum_sub h2, tsum_mul_left] at hfoc
  rw [eq_div_iff hΞ2]
  field_simp at hfoc
  linarith

/-- **(A.9.1)**, **(4.72b)** in levels (HM, pp. 203 and 223–224): `Ξ₁` is the price-block sum `psi1`
with `mc := w`, `p := w^o` and `Y := w̃^εL̃`, since `(Xw^o/w̃)^{−ε} = (Xw^o)^{−ε}w̃^ε`; its
recursion
is `eq_4_66b`. -/
theorem appx_9_xi1 {θ ι πbar bϕ : ℝ} {π wo Λ w wt Lt : ℕ → ℝ} (hπ : ∀ t, 0 < π t)
    (hb : 0 < πbar) (hwo : ∀ t, 0 < wo t) (hwt : ∀ t, 0 < wt t) (t : ℕ) :
    (∑' s, bϕ ^ s * Λ (t + s) * w (t + s) *
      (xIdx ι πbar π t s * wo t / wt (t + s)) ^ (-((1 + θ) / θ)) * Lt (t + s)) =
      psi1 θ ι πbar bϕ π wo Λ w (fun u => wt u ^ ((1 + θ) / θ) * Lt u) t := by
  unfold psi1
  refine tsum_congr fun s => ?_
  have hX := xIdx_pos (ι := ι) hπ hb t s
  have h1 := hwo t
  have h2 := hwt (t + s)
  rw [Real.div_rpow (by positivity) h2.le, Real.rpow_neg h2.le ((1 + θ) / θ)]
  field_simp

/-- **(A.9.2)**, **(4.72c)** in levels (HM, pp. 203 and 224): `Ξ₂` is the price-block sum `psi2`
with the same substitutions; its recursion is `eq_4_66c`. -/
theorem appx_9_xi2 {θ ι πbar bϕ : ℝ} {π wo Λ wt Lt : ℕ → ℝ} (hπ : ∀ t, 0 < π t)
    (hb : 0 < πbar) (hwo : ∀ t, 0 < wo t) (hwt : ∀ t, 0 < wt t) (t : ℕ) :
    (∑' s, bϕ ^ s * Λ (t + s) * xIdx ι πbar π t s *
      (xIdx ι πbar π t s * wo t / wt (t + s)) ^ (-((1 + θ) / θ)) * Lt (t + s)) =
      psi2 θ ι πbar bϕ π wo Λ (fun u => wt u ^ ((1 + θ) / θ) * Lt u) t := by
  unfold psi2
  refine tsum_congr fun s => ?_
  have hX := xIdx_pos (ι := ι) hπ hb t s
  have h1 := hwo t
  have h2 := hwt (t + s)
  rw [Real.div_rpow (by positivity) h2.le, Real.rpow_neg h2.le ((1 + θ) / θ)]
  field_simp

/-- HM, §4.6.3, **correction**: the union's real profit from selling `L` at the nominal wage
`W(h)` and buying it at `W` is `(W(h) − W)L/P = A·(W(h)/(AP) − W/(AP))L`, i.e. `A_{t+s}` times the
book's per-efficiency-unit expression `(X^Lw^o − w_{t+s})L`. -/
theorem union_real_profit {Wh W L P A : ℝ} (hP : 0 < P) (hA : 0 < A) :
    (Wh - W) * L / P = A * (Wh / (A * P) - W / (A * P)) * L := by
  field_simp

/-- HM, (4.72b)–(4.72c), **correction**: with the real profits `A_{t+s}(…)`, `A_{t+s} = a^sA_t` and
`Λ_{t+s} = λ_{t+s}A_{t+s}^{−η}`, the discounted weight `(βϕ_L)^sΛ_{t+s}A_{t+s}` is
`A_t^{1−η}(βa^{1−η}ϕ_L)^sλ_{t+s}`: the scaled discount factor is `βa^{1−η}ϕ_L`. Dropping the factor
`A_{t+s}` (as the book does) gives `A_t^{−η}(βa^{−η}ϕ_L)^sλ_{t+s}`, the printed `βa^{−η}ϕ_L`. -/
theorem wage_discount_corrected {a At bϕ η lam : ℝ} (ha : 0 < a) (hA : 0 < At) (s : ℕ) :
    bϕ ^ s * (lam * (a ^ s * At) ^ (-η)) * (a ^ s * At) =
        At ^ (1 - η) * (bϕ * a ^ (1 - η)) ^ s * lam ∧
      bϕ ^ s * (lam * (a ^ s * At) ^ (-η)) = At ^ (-η) * (bϕ * a ^ (-η)) ^ s * lam := by
  have hx : 0 < a ^ s * At := mul_pos (pow_pos ha s) hA
  constructor
  · have := psi_scaling (bϕ := bϕ) (η := η) ha hA s
    rw [← this, show (1 - η) = -η + 1 by ring, Real.rpow_add_one hx.ne']
    ring
  · rw [Real.mul_rpow (pow_pos ha s).le hA.le, mul_pow, ← Real.rpow_natCast (a ^ (-η)),
      ← Real.rpow_mul ha.le, ← Real.rpow_natCast a s, ← Real.rpow_mul ha.le,
      mul_comm (s : ℝ) (-η)]
    ring

/-- **(4.72d)** (HM, p. 203): the wage index `W̃_t^{−1/θ} = (1 − ϕ)(W^o_t)^{−1/θ} +
ϕ(aπ_{t−1}^ιπ̄^{1−ι}W̃_{t−1})^{−1/θ}`, divided by `(A_tP_t)^{−1/θ}` with `A_t = aA_{t−1}` and
`π_t = P_t/P_{t−1}`, gives `1 = (1 − ϕ)(w^o/w̃)^{−1/θ} +
ϕ(π_{t−1}^ιπ̄^{1−ι}w̃_{t−1}/(π_tw̃_t))^{−1/θ}`. -/
theorem eq_4_72d {θ ϕ ι πbar a Wt Wm Wo Am Pt Pm πm : ℝ} (ha : 0 < a) (hWt : 0 < Wt)
    (hWm : 0 < Wm) (hWo : 0 < Wo) (hAm : 0 < Am) (hPt : 0 < Pt) (hPm : 0 < Pm) (hπm : 0 < πm)
    (hb : 0 < πbar)
    (h : Wt ^ (-(1 / θ)) = (1 - ϕ) * Wo ^ (-(1 / θ)) +
      ϕ * (a * πm ^ ι * πbar ^ (1 - ι) * Wm) ^ (-(1 / θ))) :
    1 = (1 - ϕ) * ((Wo / (a * Am * Pt)) / (Wt / (a * Am * Pt))) ^ (-(1 / θ)) +
      ϕ * (πm ^ ι * πbar ^ (1 - ι) * (Wt / Wt * (Wm / (Am * Pm))) /
        ((Pt / Pm) * (Wt / (a * Am * Pt)))) ^ (-(1 / θ)) := by
  have hc : 0 < πm ^ ι * πbar ^ (1 - ι) :=
    mul_pos (Real.rpow_pos_of_pos hπm _) (Real.rpow_pos_of_pos hb _)
  have e1 : (Wo / (a * Am * Pt)) / (Wt / (a * Am * Pt)) = Wo / Wt := by field_simp
  have e2 : πm ^ ι * πbar ^ (1 - ι) * (Wt / Wt * (Wm / (Am * Pm))) /
      ((Pt / Pm) * (Wt / (a * Am * Pt))) = a * πm ^ ι * πbar ^ (1 - ι) * Wm / Wt := by
    field_simp
  rw [e1, e2, Real.div_rpow hWo.le hWt.le, Real.div_rpow (by positivity) hWt.le]
  have : 0 < Wt ^ (-(1 / θ)) := Real.rpow_pos_of_pos hWt _
  field_simp
  linarith

/-- **(4.72e)** (HM, p. 203): labour supplied by the household is
`L = ∫L(h)dh = ∫(W(h)/W̃)^{−ε}L̃ = s_LL̃` with `s_L = (∫W(h)^{−ε}dh)/W̃^{−ε}` (`eq_4_66e`). -/
theorem eq_4_72e {ε Wt Lt : ℝ} (hWt : 0 < Wt) (Wh : ℝ → ℝ) (hWh : ∀ h, 0 < Wh h) :
    ∫ h in Set.Icc (0 : ℝ) 1, (Wh h / Wt) ^ (-ε) * Lt =
      ((∫ h in Set.Icc (0 : ℝ) 1, Wh h ^ (-ε)) / Wt ^ (-ε)) * Lt :=
  eq_4_66e hWt Wh hWh

/-- **(4.72f)** (HM, p. 203): with
`W̄_t^{−ε} = (1 − ϕ)(W^o_t)^{−ε} + ϕ(aπ_{t−1}^ιπ̄^{1−ι}W̄_{t−1})^{−ε}`
(`W̄^{−ε} = ∫W(h)^{−ε}`), `s_{L,t} = (W̄_t/W̃_t)^{−ε}` follows
`s_{L,t} = (1 − ϕ)(w^o/w̃)^{−ε} + ϕ(aπ_{t−1}^ιπ̄^{1−ι}W̃_{t−1}/W̃_t)^{−ε}s_{L,t−1}`, and
`aπ_{t−1}^ιπ̄^{1−ι}W̃_{t−1}/W̃_t = π_{t−1}^ιπ̄^{1−ι}w̃_{t−1}/(π_tw̃_t)`. -/
theorem eq_4_72f {ε ϕ ι πbar a Wt Wm Wo Wbar Wbarm πm : ℝ} (ha : 0 < a) (hWt : 0 < Wt)
    (hWm : 0 < Wm) (hWo : 0 < Wo) (hπm : 0 < πm) (hb : 0 < πbar) (hWbm : 0 < Wbarm)
    (h : Wbar = (1 - ϕ) * Wo ^ (-ε) + ϕ * (a * πm ^ ι * πbar ^ (1 - ι) * Wbarm) ^ (-ε)) :
    Wbar / Wt ^ (-ε) = (1 - ϕ) * (Wo / Wt) ^ (-ε) +
      ϕ * (a * πm ^ ι * πbar ^ (1 - ι) * Wm / Wt) ^ (-ε) * (Wbarm / Wm) ^ (-ε) := by
  have hc : 0 < a * πm ^ ι * πbar ^ (1 - ι) :=
    mul_pos (mul_pos ha (Real.rpow_pos_of_pos hπm _)) (Real.rpow_pos_of_pos hb _)
  rw [h, Real.div_rpow hWo.le hWt.le, Real.div_rpow (by positivity) hWt.le,
    Real.div_rpow hWbm.le hWm.le, Real.mul_rpow hc.le hWbm.le, Real.mul_rpow hc.le hWm.le]
  have h1 : 0 < Wt ^ (-ε) := Real.rpow_pos_of_pos hWt _
  have h2 : 0 < Wm ^ (-ε) := Real.rpow_pos_of_pos hWm _
  field_simp

/-- HM, (4.70) with `π_{t+i} = π̄`: `π̄^ιπ̄^{1−ι}/π̄ = 1`, so `X^L_{t,s} = 1` at the stationary
solution. -/
theorem nk_wage_ss_w {ι πbar : ℝ} (hb : 0 < πbar) :
    πbar ^ ι * πbar ^ (1 - ι) / πbar = 1 := by
  rw [← Real.rpow_add hb, add_sub_cancel, Real.rpow_one, div_self hb.ne']

/-- **(4.74)** (HM, p. 204): at the stationary solution (4.72d) gives `w^o = w̃` (`nk_price_ss_p`
with `p = w^o/w̃`), (4.72f) gives `s_L = 1`, (4.72e) `L = L̃`, and the recursions give
`ξ₁ = λwL̃/(1 − b)` and `ξ₂ = λL̃/(1 − b)` for any discount factor `b < 1` (the printed
`βa^{−η}ϕ_L` or the corrected `βa^{1−η}ϕ_L`). -/
theorem eq_4_74 {θ ϕ ι πbar wo wt sL L Lt b lam w ξ1 ξ2 : ℝ} (hθ : 0 < θ) (hϕ : ϕ < 1)
    (hb0 : 0 < πbar) (hwo : 0 < wo) (hwt : 0 < wt) (hb : b < 1)
    (hd : 1 = (1 - ϕ) * (wo / wt) ^ (-(1 / θ)) +
      ϕ * (πbar ^ ι * πbar ^ (1 - ι) / πbar) ^ (-(1 / θ)))
    (hf : sL = (1 - ϕ) * 1 + ϕ * 1 * sL) (he : L = sL * Lt)
    (h1 : ξ1 = lam * w * Lt + b * ξ1) (h2 : ξ2 = lam * Lt + b * ξ2) :
    wo = wt ∧ sL = 1 ∧ L = Lt ∧ ξ1 = lam * w * Lt / (1 - b) ∧ ξ2 = lam * Lt / (1 - b) := by
  have hp := nk_price_ss_p hθ hϕ hb0 (div_pos hwo hwt) hd
  have hs := nk_price_ss_s hϕ hf
  have hb' : (1 : ℝ) - b ≠ 0 := by linarith
  refine ⟨by field_simp at hp; linarith, hs, by rw [he, hs, one_mul], ?_, ?_⟩ <;>
    rw [eq_div_iff hb'] <;> linarith

/-- **(4.74c)** (HM, p. 204) and §4.6.4 (p. 204): with (4.72a) `w^o = (1 + θ_L)ξ₁/ξ₂` and the
stationary `ξ₁, ξ₂`, `w^o = w̃ = (1 + θ_L)w`, i.e. `w = w̃/(1 + θ_L)`. (The book writes `θ` for
`θ_L` in (4.74c).) -/
theorem eq_4_74c {θL b lam w Lt wo wt : ℝ} (hθ : 0 < θL) (hb : b < 1) (hl : 0 < lam)
    (hL : 0 < Lt) (hwo : wo = wt)
    (ha : wo = (1 + θL) * (lam * w * Lt / (1 - b)) / (lam * Lt / (1 - b))) :
    wo = (1 + θL) * w ∧ wt = (1 + θL) * w ∧ w = wt / (1 + θL) := by
  have hb' : (1 : ℝ) - b ≠ 0 := by linarith
  have e : (1 + θL) * (lam * w * Lt / (1 - b)) / (lam * Lt / (1 - b)) = (1 + θL) * w := by
    field_simp
  rw [e] at ha
  refine ⟨ha, hwo ▸ ha, ?_⟩
  rw [← hwo, ha]
  field_simp

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Habits, investment adjustment costs and capacity utilisation

HM, §4.6.5, pp. 206–213. Utility `(C_t − χC_{t−1})^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))/(1 − η)`,
capital accumulation `K_{t+1} = (1 − δ)K_t + (1 − (κ/2)(I_t/I_{t−1} − a)²)I_t` (4.75) and
utilisation costs `ω(u) = ω₁(u − 1) + (ω₂/2)(u − 1)²` (4.76).

* `eq_4_77a`, `eq_4_77b`: the first-order conditions for `C_t` and `L_t`. **Correction** (p. 207):
  the printed (4.77b) `ΛW/P = (C − χC_{−1})^{1−η}L^ν` omits the factor
  `exp((η − 1)L^{1+ν}/(1 + ν))`;
  `eq_4_78b` derives (4.78b) from the correct pair, `eq_4_77b_printed_false` shows the printed pair
  does not give (4.78b).
* `eq_4_77c`: `ω'(u) = ω₁ + ω₂(u − 1)`, so the utilisation condition is `r = ω₁ + ω₂(u − 1)`.
* `eq_4_77d`: the derivative of the investment terms of the Lagrangian, with an
  investment-specific shock `x_t` (Problem 4.1; `x = 1` is the book's (4.77d)).
* `eq_4_78a`, `eq_4_78p`, `eq_4_78x`: scaling: `C_t − χC_{t−1} = A_t(c_t − (χ/a)c_{t−1})`,
  `I_t/I_{t−1} = ai_t/i_{t−1}`. **Correction** (p. 209): in (4.78x) the last factor must be
  `(ai_{t+1}/i_t)²`, not `(i_{t+1}/i_t)²` (`eq_4_78x_printed_false`).
* `eq_4_78q_printed_false`, **correction** (p. 209): the printed Taylor rule (4.78q) lacks
  `R^{1−ϑ₁}`; at the stationary solution it would force `R = 1`.
* `nk_full_ss_q`, `nk_full_ss_u`, `nk_full_ss_L`, `nk_full_omega2`: the stationary solution
  `q = 1`, `ω(1) = 0`, `ω₁ = r`, hours with habit
  `L = [(y/k)/(c/k)·(1 − α)/(1 + θ_L)·1/(1 − χ/a)]^{1/(1+ν)}`,
  and the calibration `û = (r/ω₂)r̂ ≡ ((1 − Ψ)/Ψ)r̂ ⟺ ω₂ = rΨ/(1 − Ψ)`.
-/

namespace HM.PerturbationApplications

/-- The period utility with habit, `(C − χC_H)^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))/(1 − η)`. -/
noncomputable def habitU (η ν χ CH C L : ℝ) : ℝ :=
  (C - χ * CH) ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) / (1 - η)

/-- **(4.77a)** (HM, p. 207): `Λ = ∂u/∂C = (C − χC_H)^{−η}exp((η − 1)L^{1+ν}/(1 + ν))`. -/
theorem eq_4_77a {η ν χ CH C L : ℝ} (hη : η ≠ 1) (hC : 0 < C - χ * CH) :
    HasDerivAt (fun x => habitU η ν χ CH x L)
      ((C - χ * CH) ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν))) C := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have hd : HasDerivAt (fun x : ℝ => x - χ * CH) 1 C := (hasDerivAt_id C).sub_const _
  have := ((hd.rpow_const (p := 1 - η) (Or.inl hC.ne')).mul_const
    (Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)))).div_const (1 - η)
  convert this using 1
  · rfl
  · rw [show 1 - η - 1 = -η by ring]; field_simp

/-- **(4.77b)** (HM, p. 207), **corrected**:
`∂u/∂L = −(C − χC_H)^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))L^ν`,
so the first-order condition is `ΛW/P = (C − χC_H)^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))L^ν`. -/
theorem eq_4_77b {η ν χ CH C L : ℝ} (hη : η ≠ 1) (hν : -1 < ν) (hL : 0 < L) :
    HasDerivAt (fun l => habitU η ν χ CH C l)
      (-((C - χ * CH) ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * L ^ ν)) L := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h2 : (1 : ℝ) + ν ≠ 0 := by linarith
  have hp := ((Real.hasDerivAt_rpow_const (p := 1 + ν) (Or.inl hL.ne')).const_mul
    (η - 1)).div_const (1 + ν)
  have := ((hp.exp).const_mul ((C - χ * CH) ^ (1 - η))).div_const (1 - η)
  convert this using 1
  · funext l; unfold habitU; ring
  · rw [show 1 + ν - 1 = ν by ring]
    field_simp
    ring

/-- **(4.78b)** (HM, p. 208): (4.77a) and the corrected (4.77b) give `W/P = (C − χC_{−1})L^ν`;
in scaled variables `w = (c − (χ/a)c_{−1})L^ν`. -/
theorem eq_4_78b {η ν D L Λ wP : ℝ} (hD : 0 < D)
    (ha : Λ = D ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)))
    (hb : Λ * wP = D ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * L ^ ν) :
    wP = D * L ^ ν := by
  have hD1 : D ^ (1 - η) = D * D ^ (-η) := by
    rw [show 1 - η = 1 + -η by ring, Real.rpow_add hD, Real.rpow_one]
  have hE : 0 < D ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) := by positivity
  rw [ha, hD1] at hb
  have : D ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * (wP - D * L ^ ν) = 0 := by
    linear_combination hb
  have := (mul_eq_zero.mp this).resolve_left hE.ne'
  linarith

/-- HM, (4.77b), p. 207, **the printed condition is wrong**: with `C − χC_{−1} = 1`, `η = 2`,
`ν = 0`, `L = 1`, (4.77a) and the printed `ΛW/P = (C − χC_{−1})^{1−η}L^ν` give `W/P = e^{−1}`,
not the `W/P = (C − χC_{−1})L^ν = 1` of (4.78b). -/
theorem eq_4_77b_printed_false :
    let Λ := (1 : ℝ) ^ (-(2 : ℝ)) * Real.exp ((2 - 1) * (1 : ℝ) ^ (1 + (0 : ℝ)) / (1 + 0))
    (1 : ℝ) ^ (1 - (2 : ℝ)) * (1 : ℝ) ^ (0 : ℝ) / Λ ≠ 1 * (1 : ℝ) ^ (0 : ℝ) := by
  intro Λ
  simp only [Λ, Real.one_rpow, one_mul, add_zero, div_one]
  norm_num

/-- **(4.77c)** (HM, p. 207): `ω'(u) = ω₁ + ω₂(u − 1)`; with `∂/∂u(r uK − ω(u)K) = 0` the
utilisation condition is `r = ω₁ + ω₂(u − 1)`, and `ω(1) = 0`. -/
theorem eq_4_77c (ω1 ω2 u : ℝ) :
    HasDerivAt (fun v => ω1 * (v - 1) + ω2 / 2 * (v - 1) ^ 2) (ω1 + ω2 * (u - 1)) u ∧
      ω1 * (1 - 1) + ω2 / 2 * (1 - 1) ^ 2 = 0 := by
  refine ⟨?_, by ring⟩
  have h1 : HasDerivAt (fun v : ℝ => v - 1) 1 u := (hasDerivAt_id u).sub_const 1
  have := (h1.const_mul ω1).add ((h1.pow 2).const_mul (ω2 / 2))
  convert this using 1
  push_cast; ring

/-- **(4.77d)** (HM, p. 207; with the investment-specific shock `x_t` of Problem 4.1, `x ≡ 1` in the
book): the investment terms of the Lagrangian,
`q_tΛ_t(1 − (κ/2)(I/I_{−1} − a)²)x_tI − Λ_tI`
`+ βq_{t+1}Λ_{t+1}(1 − (κ/2)(I_{+1}/I − a)²)x_{t+1}I_{+1}`,
have derivative in `I`
`q_tΛ_tx_t[1 − (κ/2)(g − a)² − κ(g − a)g] − Λ_t + κβq_{t+1}Λ_{t+1}x_{t+1}(g' − a)g'²`,
`g = I/I_{−1}`, `g' = I_{+1}/I`; setting it to zero is (4.77d). -/
theorem eq_4_77d {q Λ x q' Λ' x' β κ a Im I Ip : ℝ} (hI : 0 < I) (hIm : 0 < Im) :
    HasDerivAt (fun J => q * Λ * (1 - κ / 2 * (J / Im - a) ^ 2) * x * J - Λ * J +
        β * q' * Λ' * (1 - κ / 2 * (Ip / J - a) ^ 2) * x' * Ip)
      (q * Λ * x * (1 - κ / 2 * (I / Im - a) ^ 2 - κ * (I / Im - a) * (I / Im)) - Λ +
        κ * β * q' * Λ' * x' * (Ip / I - a) * (Ip / I) ^ 2) I := by
  have hg : HasDerivAt (fun J : ℝ => J / Im - a) (1 / Im) I := by
    simpa using ((hasDerivAt_id I).div_const Im).sub_const a
  have hg' : HasDerivAt (fun J : ℝ => Ip / J - a) (-(Ip / I ^ 2)) I := by
    have := ((hasDerivAt_inv hI.ne').const_mul Ip).sub_const a
    convert this using 1
    · funext J; simp [div_eq_mul_inv]
    · field_simp
  have h1 := ((((hg.pow 2).const_mul (κ / 2)).const_sub 1).const_mul (q * Λ)).mul_const x
    |>.mul (hasDerivAt_id I)
  have h2 := (hasDerivAt_id I).const_mul Λ
  have h3 := ((((hg'.pow 2).const_mul (κ / 2)).const_sub 1).const_mul (β * q' * Λ')).mul_const x'
    |>.mul_const Ip
  have := (h1.sub h2).add h3
  convert this using 1
  · funext J
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id]
  · simp only [Pi.pow_apply, id, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    have hI' := hI.ne'
    have hIm' := hIm.ne'
    field_simp
    ring

/-- **(4.78a)** (HM, p. 208): with `C_t = A_tc_t` and `A_t = aA_{t−1}`,
`C_t − χC_{t−1} = A_t(c_t − (χ/a)c_{t−1})`. -/
theorem eq_4_78a {a Am c cm χ : ℝ} (ha : 0 < a) :
    a * Am * c - χ * (Am * cm) = (a * Am) * (c - χ / a * cm) := by
  field_simp

/-- **(4.78p)** (HM, p. 209): with `I_t = A_ti_t`, `K_t = A_tk_t` and `A_{t+1} = aA_t`,
`I_t/I_{t−1} = ai_t/i_{t−1}` and (4.75) becomes
`ak_{t+1} = (1 − δ)k_t + (1 − (κ/2)(ai_t/i_{t−1} − a)²)i_t`. -/
theorem eq_4_78p {a Am i im k k' δ κ : ℝ} (ha : 0 < a) (hAm : 0 < Am) (him : 0 < im)
    (h : a * (a * Am) * k' = (1 - δ) * (a * Am * k) +
      (1 - κ / 2 * (a * Am * i / (Am * im) - a) ^ 2) * (a * Am * i)) :
    a * k' = (1 - δ) * k + (1 - κ / 2 * (a * i / im - a) ^ 2) * i := by
  have e : a * Am * i / (Am * im) = a * i / im := by field_simp
  rw [e] at h
  have hA : 0 < a * Am := mul_pos ha hAm
  have : (a * Am) * (a * k' - ((1 - δ) * k + (1 - κ / 2 * (a * i / im - a) ^ 2) * i)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp this).resolve_left hA.ne'
  linarith

/-- **(4.78x)** (HM, p. 209), **corrected**: with `I_{t+1}/I_t = ai_{t+1}/i_t` the last factor of
(4.77d) scales to `(ai_{t+1}/i_t − a)(ai_{t+1}/i_t)²`. -/
theorem eq_4_78x {a A i i' : ℝ} (hA : 0 < A) (hi : 0 < i) :
    (a * A * i' / (A * i) - a) * (a * A * i' / (A * i)) ^ 2 =
      (a * i' / i - a) * (a * i' / i) ^ 2 := by
  have e : a * A * i' / (A * i) = a * i' / i := by field_simp
  rw [e]

/-- HM, (4.78x), p. 209, **the printed factor is wrong**: the printed `(ai'/i − a)(i'/i)²` differs
from the correct `(ai'/i − a)(ai'/i)²` whenever `a² ≠ 1` and `i' ≠ i` (e.g. `a = 2`, `i = 1`,
`i' = 2`: `8` versus `32`). -/
theorem eq_4_78x_printed_false :
    ((2 : ℝ) * 2 / 1 - 2) * (2 / 1) ^ 2 ≠ (2 * 2 / 1 - 2) * (2 * 2 / 1) ^ 2 := by
  norm_num

/-- HM, (4.78q), p. 209, **the printed Taylor rule is wrong**: without the factor `R^{1−ϑ₁}` the
stationary version of `R_{t+1} = R_t^{ϑ₁}(π_t/π)^{ϑ₂(1−ϑ₁)}(y_t/y)^{ϑ₃(1−ϑ₁)}e^{ε_R}` is
`R = R^{ϑ₁}`, which forces `R = 1` (for `ϑ₁ < 1`), contradicting the stationary bond Euler
equation `R = πa^η/β` unless `πa^η = β`. -/
theorem eq_4_78q_printed_false {R πbar ybar ϑ1 ϑ2 ϑ3 : ℝ} (hR : 0 < R) (hπ : 0 < πbar)
    (hy : 0 < ybar) (hϑ : ϑ1 < 1)
    (h : R = R ^ ϑ1 * (πbar / πbar) ^ (ϑ2 * (1 - ϑ1)) * (ybar / ybar) ^ (ϑ3 * (1 - ϑ1)) *
      Real.exp 0) : R = 1 := by
  rw [div_self hπ.ne', div_self hy.ne', Real.one_rpow, Real.one_rpow, Real.exp_zero,
    mul_one, mul_one, mul_one] at h
  have h1 : R ^ (1 - ϑ1) = 1 := by
    rw [Real.rpow_sub hR, Real.rpow_one, ← h, div_self hR.ne']
  have := congrArg (fun z => z ^ (1 / (1 - ϑ1))) h1
  simp only [Real.one_rpow] at this
  rwa [← Real.rpow_mul hR.le, mul_one_div_cancel (by linarith), Real.rpow_one] at this

/-- HM, p. 210: at `i_t = i` the stationary (4.78x), `1 = q(1 − (κ/2)(a − a)² − κ(a − a)a) +
κβa^{−η}q(a − a)a²`, gives `q = 1`. -/
theorem nk_full_ss_q {q κ β a η : ℝ}
    (h : 1 = q * (1 - κ / 2 * (a * 1 - a) ^ 2 - κ * (a * 1 - a) * (a * 1)) +
      κ * β * a ^ (-η) * q * (a * 1 - a) * (a * 1) ^ 2) : q = 1 := by
  simp only [mul_one, sub_self] at h
  linarith

/-- HM, p. 210: for `u = 1` the utilisation costs vanish, `ω(1) = 0`, and (4.78f) gives `ω₁ = r`. -/
theorem nk_full_ss_u {ω1 ω2 r : ℝ} (h : r = ω1 + ω2 * (1 - 1)) :
    ω1 * (1 - 1) + ω2 / 2 * (1 - 1) ^ 2 = 0 ∧ ω1 = r := by
  constructor <;> [ring; linarith]

/-- HM, p. 210: for `c_t = c_{t−1}`, (4.78b) `w = c(1 − χ/a)L^ν` with `(1 + θ_L)w = (1 − α)y/L`
gives `L = [(y/k)/(c/k)·(1 − α)/(1 + θ_L)·1/(1 − χ/a)]^{1/(1+ν)}`. -/
theorem nk_full_ss_L {θL α ν c y k L χ a : ℝ} (hθ : 0 < θL) (hc : 0 < c) (hk : 0 < k)
    (hL : 0 < L) (hν : 0 ≤ ν) (hχ : χ / a < 1)
    (h : (1 + θL) * ((c - χ / a * c) * L ^ ν) = (1 - α) * y / L) :
    L = ((y / k) / (c / k) * ((1 - α) / (1 + θL)) * (1 / (1 - χ / a))) ^ (1 / (1 + ν)) := by
  have h1 : 0 < 1 - χ / a := by linarith
  have hLp : L ^ (1 + ν) = (y / k) / (c / k) * ((1 - α) / (1 + θL)) * (1 / (1 - χ / a)) := by
    rw [Real.rpow_add hL, Real.rpow_one]
    have e : c - χ / a * c = c * (1 - χ / a) := by ring
    rw [e] at h
    field_simp
    field_simp at h
    linarith
  rw [← hLp, ← Real.rpow_mul hL.le, mul_one_div_cancel (by linarith), Real.rpow_one]

/-- HM, p. 210: linearising (4.78f) `r(u) = ω₁ + ω₂(u − 1)` at `u = 1`, `r = ω₁`: the elasticity
`d ln r/d ln u = ω₂/r`, so `û = (r/ω₂)r̂`; matching `û = ((1 − Ψ)/Ψ)r̂` gives `ω₂ = rΨ/(1 − Ψ)`. -/
theorem nk_full_omega2 {ω1 ω2 Ψ : ℝ} (hr : 0 < ω1) (hω : 0 < ω2) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ < 1) :
    HasDerivAt (fun v => Real.log ((ω1 + ω2 * (Real.exp v - 1)) / ω1)) (ω2 / ω1) 0 ∧
      (ω1 / ω2 = (1 - Ψ) / Ψ ↔ ω2 = ω1 * Ψ / (1 - Ψ)) := by
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun v => (ω1 + ω2 * (Real.exp v - 1)) / ω1) (ω2 * Real.exp 0 / ω1) 0 :=
      (((Real.hasDerivAt_exp 0).sub_const 1).const_mul ω2 |>.const_add ω1).div_const ω1
    have := h1.log (by simp [hr.ne'])
    convert this using 1
    simp [hr.ne']
  · have h1 : (1 : ℝ) - Ψ ≠ 0 := by linarith
    constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

end HM.PerturbationApplications

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems of Chapter 4

HM, Problems 4.1–4.4, pp. 225–230: the analytic parts (first-order conditions, scaling and
stationary solutions). Simulations, impulse responses, second moments and multipliers are
computational and not formalised.

* Problem 4.1: `problem_4_1_investment_foc` (the investment condition (4.77d) with the
  investment-specific shock `x_t`), `problem_4_1_capital` (scaled accumulation with `x_t`),
  `problem_4_1_risk_premium` (the scaled bond Euler equation with the risk-premium shock `s_t`),
  `problem_4_1_ss_q` (`q = 1` at the stationary solution with `x = 1`).
* Problem 4.2: `problem_4_2_ces_homogeneous` (the CES index of private and public consumption is
  homogeneous of degree one, so it scales with `A_t`), `problem_4_2_ces_deriv`
  (`∂C/∂C_p = (C/C_p)^{1/ω}`), `problem_4_2_yk` (the stationary output–capital ratio).
* Problem 4.3: `problem_4_3_mpk`, `problem_4_3_mpl`, `problem_4_3_zero_profit` (the firms'
  first-order conditions: marginal products `αY/K`, `(1 − α)Y/(AL)·A` and zero profits),
  `problem_4_3_growth` (the growth factor of `A_t`, `a = 1 − δ_A + i₂`).
* Problem 4.4: `problem_4_4_zero_profit` (`F = (1 − mc)k^αL^{1−α}k_I^ξ` gives
  `y = mc·k^αL^{1−α}k_I^ξ`),
  `problem_4_4_kI` (stationary infrastructure capital `k_I = g_I/(a − 1 + δ_I)`).
* **Corrections**: Problems 4.2 and 4.3 print the budget constraints as `0 ≥ income − spending`
  (it must be `≤`); Problem 4.4 writes `k_{It}`, `ki_t` and `k_{Gt}` for the same stock.
-/

namespace HM.PerturbationApplications

/-- **Problem 4.1** (HM, p. 225): with the investment-specific shock, the investment terms of the
Lagrangian have the derivative of `eq_4_77d` with `x_t`, `x_{t+1}`; the first-order condition is
`Λ_t = q_tΛ_tx_t[1 − (κ/2)(g − a)² − κ(g − a)g] + κβq_{t+1}Λ_{t+1}x_{t+1}(g' − a)g'²`. -/
theorem problem_4_1_investment_foc {q Λ x q' Λ' x' β κ a Im I Ip : ℝ} (hI : 0 < I)
    (hIm : 0 < Im)
    (hfoc : q * Λ * x * (1 - κ / 2 * (I / Im - a) ^ 2 - κ * (I / Im - a) * (I / Im)) - Λ +
      κ * β * q' * Λ' * x' * (Ip / I - a) * (Ip / I) ^ 2 = 0) :
    HasDerivAt (fun J => q * Λ * (1 - κ / 2 * (J / Im - a) ^ 2) * x * J - Λ * J +
        β * q' * Λ' * (1 - κ / 2 * (Ip / J - a) ^ 2) * x' * Ip) 0 I ∧
      Λ = q * Λ * x * (1 - κ / 2 * (I / Im - a) ^ 2 - κ * (I / Im - a) * (I / Im)) +
        κ * β * q' * Λ' * x' * (Ip / I - a) * (Ip / I) ^ 2 := by
  refine ⟨hfoc ▸ eq_4_77d hI hIm, by linarith⟩

/-- **Problem 4.1** (HM, p. 225): `K_{t+1} = (1 − δ)K_t + (1 − (κ/2)(I_t/I_{t−1} − a)²)x_tI_t` in
scaled variables is `ak_{t+1} = (1 − δ)k_t + (1 − (κ/2)(ai_t/i_{t−1} − a)²)x_ti_t`. -/
theorem problem_4_1_capital {a Am i im k k' δ κ x : ℝ} (ha : 0 < a) (hAm : 0 < Am) (him : 0 < im)
    (h : a * (a * Am) * k' = (1 - δ) * (a * Am * k) +
      (1 - κ / 2 * (a * Am * i / (Am * im) - a) ^ 2) * x * (a * Am * i)) :
    a * k' = (1 - δ) * k + (1 - κ / 2 * (a * i / im - a) ^ 2) * x * i := by
  have e : a * Am * i / (Am * im) = a * i / im := by field_simp
  rw [e] at h
  have hA : 0 < a * Am := mul_pos ha hAm
  have : (a * Am) * (a * k' - ((1 - δ) * k + (1 - κ / 2 * (a * i / im - a) ^ 2) * x * i)) = 0 :=
    by
    linear_combination h
  have := (mul_eq_zero.mp this).resolve_left hA.ne'
  linarith

/-- **Problem 4.1** (HM, p. 225): the modified bond condition `Λ_t = βs_tΛ_{t+1}R_{t+1}/π_{t+1}`
becomes `λ_t = βs_ta^{−η}λ_{t+1}R_{t+1}/π_{t+1}` with `λ = A^ηΛ`, `A_{t+1} = aA_t` (realised
paths). -/
theorem problem_4_1_risk_premium {β s a A η Λ0 Λ1 R π : ℝ} (ha : 0 < a) (hA : 0 < A)
    (h : Λ0 = β * s * Λ1 * R / π) :
    A ^ η * Λ0 = β * s * a ^ (-η) * ((a * A) ^ η * Λ1) * R / π := by
  rw [h, Real.mul_rpow ha.le hA.le, Real.rpow_neg ha.le]
  have : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  field_simp

/-- **Problem 4.1** (HM, p. 225): with `x = 1` at the stationary solution the shadow price of
capital is still `q = 1` (`nk_full_ss_q`). -/
theorem problem_4_1_ss_q {q κ β a η : ℝ}
    (h : 1 = q * 1 * (1 - κ / 2 * (a * 1 - a) ^ 2 - κ * (a * 1 - a) * (a * 1)) +
      κ * β * a ^ (-η) * q * 1 * (a * 1 - a) * (a * 1) ^ 2) : q = 1 := by
  simp only [mul_one, sub_self] at h
  linarith

/-- The CES index `C = [C_p^{(ω−1)/ω} + κG^{(ω−1)/ω}]^{ω/(ω−1)}` of Problem 4.2. -/
noncomputable def cesC (ω κ Cp G : ℝ) : ℝ :=
  (Cp ^ ((ω - 1) / ω) + κ * G ^ ((ω - 1) / ω)) ^ (ω / (ω - 1))

/-- **Problem 4.2**, part 3 (HM, p. 226): the CES index is homogeneous of degree one, so with
`C_p = Ac_p` and `G = Ag` it equals `A·C(c_p, g)` and the stationary system is in scaled
variables. -/
theorem problem_4_2_ces_homogeneous {ω κ A cp g : ℝ} (hω : 0 < ω) (hω1 : ω ≠ 1) (hA : 0 < A)
    (hcp : 0 < cp) (hg : 0 < g) (hκ : 0 ≤ κ) :
    cesC ω κ (A * cp) (A * g) = A * cesC ω κ cp g := by
  unfold cesC
  have h1 : ω - 1 ≠ 0 := sub_ne_zero.mpr hω1
  have hs : 0 < cp ^ ((ω - 1) / ω) + κ * g ^ ((ω - 1) / ω) := by positivity
  rw [Real.mul_rpow hA.le hcp.le, Real.mul_rpow hA.le hg.le,
    show A ^ ((ω - 1) / ω) * cp ^ ((ω - 1) / ω) + κ * (A ^ ((ω - 1) / ω) * g ^ ((ω - 1) / ω)) =
      A ^ ((ω - 1) / ω) * (cp ^ ((ω - 1) / ω) + κ * g ^ ((ω - 1) / ω)) by ring,
    Real.mul_rpow (Real.rpow_pos_of_pos hA _).le hs.le, ← Real.rpow_mul hA.le,
    show (ω - 1) / ω * (ω / (ω - 1)) = 1 by field_simp, Real.rpow_one]

/-- **Problem 4.2**, part 1 (HM, p. 226): the marginal contribution of private consumption,
`∂C/∂C_p = C^{1/ω}C_p^{−1/ω} = (C/C_p)^{1/ω}`. -/
theorem problem_4_2_ces_deriv {ω κ Cp G : ℝ} (hω : 1 < ω) (hcp : 0 < Cp) (hg : 0 < G)
    (hκ : 0 ≤ κ) :
    HasDerivAt (fun c => cesC ω κ c G)
      ((cesC ω κ Cp G / Cp) ^ (1 / ω)) Cp := by
  have hω0 : 0 < ω := by linarith
  have h1 : ω - 1 ≠ 0 := by linarith
  set S := Cp ^ ((ω - 1) / ω) + κ * G ^ ((ω - 1) / ω) with hS
  have hs : 0 < S := by positivity
  have hd : HasDerivAt (fun c => c ^ ((ω - 1) / ω) + κ * G ^ ((ω - 1) / ω))
      ((ω - 1) / ω * Cp ^ ((ω - 1) / ω - 1)) Cp :=
    (Real.hasDerivAt_rpow_const (Or.inl hcp.ne')).add_const _
  have := hd.rpow_const (p := ω / (ω - 1)) (Or.inl hs.ne')
  convert this using 1
  · rfl
  · unfold cesC
    rw [← hS, Real.div_rpow (Real.rpow_pos_of_pos hs _).le hcp.le, ← Real.rpow_mul hs.le,
      show ω / (ω - 1) * (1 / ω) = ω / (ω - 1) - 1 by field_simp; ring,
      show (ω - 1) / ω - 1 = -(1 / ω) by field_simp; ring, Real.rpow_neg hcp.le]
    field_simp

/-- **Problem 4.2**, part 4 (HM, p. 226): the stationary Euler equation
`1 = βa^{−η}(1 − δ + αy/k)` gives `y/k = (a^η − β(1 − δ))/(αβ)` (`eq_4_62d`). -/
theorem problem_4_2_yk {β a η δ α yk : ℝ} (hβ : 0 < β) (ha : 0 < a) (hα : 0 < α)
    (h : 1 = β * a ^ (-η) * (1 - δ + α * yk)) : yk = (a ^ η - β * (1 - δ)) / (α * β) :=
  eq_4_62d hβ ha hα h

/-- **Problem 4.3**, part 1 (HM, p. 227): the marginal product of capital of
`Y = ZK^α(AL)^{1−α}` is `αY/K` (`r = αY/K` for the sector-1 firm, `r = pαY/K` for sector 2). -/
theorem problem_4_3_mpk {Z α AL K : ℝ} (hK : 0 < K) :
    HasDerivAt (fun k => Z * k ^ α * AL ^ (1 - α)) (α * (Z * K ^ α * AL ^ (1 - α)) / K) K := by
  have := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul Z).mul_const
    (AL ^ (1 - α))
  convert this using 1
  rw [Real.rpow_sub_one hK.ne']
  field_simp

/-- **Problem 4.3**, part 1 (HM, p. 227): the marginal product of labour of `Y = ZK^α(AL)^{1−α}`
is `(1 − α)Y/L` (`wA = (1 − α)Y/L`). -/
theorem problem_4_3_mpl {Z α A K L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    HasDerivAt (fun l => Z * K ^ α * (A * l) ^ (1 - α))
      ((1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) / L) L := by
  have hd : HasDerivAt (fun l : ℝ => A * l) A L := by
    simpa using (hasDerivAt_id L).const_mul A
  have := (hd.rpow_const (p := 1 - α) (Or.inl (mul_pos hA hL).ne')).const_mul (Z * K ^ α)
  convert this using 1
  rw [Real.rpow_sub_one (mul_pos hA hL).ne']
  field_simp

/-- **Problem 4.3**, part 1 (HM, p. 227): with factor prices equal to marginal products the
firms make zero profits: `Y − (1 − α)Y − αY = 0` (constant returns). -/
theorem problem_4_3_zero_profit {α Y K L : ℝ} (hK : K ≠ 0) (hL : L ≠ 0) :
    Y - (1 - α) * Y / L * L - α * Y / K * K = 0 := by
  field_simp; ring

/-- **Problem 4.3**, parts 3–5 (HM, p. 228): `A_{t+1} = (1 − δ_A)A_t + I_{2t}` gives the growth
factor `A_{t+1}/A_t = 1 − δ_A + i_{2t}`, `i₂ = I₂/A`; at the stationary solution
`i₂ = a − 1 + δ_A`. -/
theorem problem_4_3_growth {δA A A' I2 a : ℝ} (hA : 0 < A) (h : A' = (1 - δA) * A + I2)
    (ha : A' = a * A) : A' / A = 1 - δA + I2 / A ∧ I2 / A = a - 1 + δA := by
  constructor
  · rw [h]; field_simp
  · rw [h] at ha
    field_simp
    linarith

/-- **Problem 4.4**, part 1 (HM, p. 229): with infrastructure capital in production, zero profits
require `F = (1 − mc)k^αL^{1−α}k_I^ξ`, and then `ỹ = k^αL^{1−α}k_I^ξ − F = mc·k^αL^{1−α}k_I^ξ`. -/
theorem problem_4_4_zero_profit {mc kLkI F y : ℝ} (hF : F = (1 - mc) * kLkI)
    (hy : y = kLkI - F) : y = mc * kLkI :=
  eq_4_62ab hF hy

/-- **Problem 4.4**, part 1 (HM, p. 229): the stationary (P.4.4.1), `ak_I = (1 − δ_I)k_I + g_I`,
gives `k_I = g_I/(a − 1 + δ_I)`. -/
theorem problem_4_4_kI {a δI kI gI : ℝ} (hd : 0 < a - 1 + δI) (h : a * kI = (1 - δI) * kI + gI) :
    kI = gI / (a - 1 + δI) := by
  rw [eq_div_iff hd.ne']
  linarith

end HM.PerturbationApplications

set_option linter.style.longLine false
#print axioms HM.PerturbationApplications.hwMat
#print axioms HM.PerturbationApplications.nuLoad
#print axioms HM.PerturbationApplications.eq_4_1
#print axioms HM.PerturbationApplications.eq_4_2
#print axioms HM.PerturbationApplications.eq_4_3
#print axioms HM.PerturbationApplications.eq_4_5
#print axioms HM.PerturbationApplications.eq_4_6
#print axioms HM.PerturbationApplications.eq_4_6_isUnit
#print axioms HM.PerturbationApplications.mom_mulVec
#print axioms HM.PerturbationApplications.eq_4_7
#print axioms HM.PerturbationApplications.eq_4_8
#print axioms HM.PerturbationApplications.eq_4_8_neg
#print axioms HM.PerturbationApplications.eq_4_8_rescaled
#print axioms HM.PerturbationApplications.fn_13_sigma_z
#print axioms HM.PerturbationApplications.eq_4_10_trace
#print axioms HM.PerturbationApplications.quadTerm
#print axioms HM.PerturbationApplications.eq_4_10
#print axioms HM.PerturbationApplications.eq_4_10_pruned
#print axioms HM.PerturbationApplications.eq_4_11
#print axioms HM.PerturbationApplications.pruned_iterate
#print axioms HM.PerturbationApplications.aesm_mulVec
#print axioms HM.PerturbationApplications.pruned_linear_bounded
#print axioms HM.PerturbationApplications.fn_8_symm
#print axioms HM.PerturbationApplications.fn_9_cross
#print axioms HM.PerturbationApplications.quadForm_abs_le
#print axioms HM.PerturbationApplications.quadTerm_norm_le
#print axioms HM.PerturbationApplications.quad_input_bounded
#print axioms HM.PerturbationApplications.eq_4_24c_bounded
#print axioms HM.PerturbationApplications.cubicInput
#print axioms HM.PerturbationApplications.cubicInput_norm_le
#print axioms HM.PerturbationApplications.cubic_input_bounded
#print axioms HM.PerturbationApplications.eq_4_24e_bounded
#print axioms HM.PerturbationApplications.eq_4_13_real
#print axioms HM.PerturbationApplications.eq_4_13_inversion
#print axioms HM.PerturbationApplications.eq_4_14_filter
#print axioms HM.PerturbationApplications.whiteAutocov
#print axioms HM.PerturbationApplications.spec_white
#print axioms HM.PerturbationApplications.eq_4_14_printed_false
#print axioms HM.PerturbationApplications.specMat
#print axioms HM.PerturbationApplications.eq_4_16
#print axioms HM.PerturbationApplications.eq_4_17
#print axioms HM.PerturbationApplications.whiteMat
#print axioms HM.PerturbationApplications.spec_white_noise
#print axioms HM.PerturbationApplications.transferMat
#print axioms HM.PerturbationApplications.filtAutocovMat
#print axioms HM.PerturbationApplications.eq_4_18
#print axioms HM.PerturbationApplications.resolvent_isUnit
#print axioms HM.PerturbationApplications.eq_4_19_inv
#print axioms HM.PerturbationApplications.eq_4_19_inv_transpose
#print axioms HM.PerturbationApplications.eq_4_19
#print axioms HM.PerturbationApplications.eq_4_20
#print axioms HM.PerturbationApplications.eq_4_20_bounds
#print axioms HM.PerturbationApplications.eq_4_21
#print axioms HM.PerturbationApplications.spec_periodic
#print axioms HM.PerturbationApplications.eq_4_22_period
#print axioms HM.PerturbationApplications.dft_orth
#print axioms HM.PerturbationApplications.trigSpec
#print axioms HM.PerturbationApplications.eq_4_22_exact
#print axioms HM.PerturbationApplications.ramseyK
#print axioms HM.PerturbationApplications.ramseyK_pos
#print axioms HM.PerturbationApplications.ramseyK_rpow
#print axioms HM.PerturbationApplications.ramsey_fixed
#print axioms HM.PerturbationApplications.ramsey_deriv1
#print axioms HM.PerturbationApplications.ramsey_deriv2
#print axioms HM.PerturbationApplications.ramsey_deriv3
#print axioms HM.PerturbationApplications.ramsey_a1
#print axioms HM.PerturbationApplications.ramsey_a2
#print axioms HM.PerturbationApplications.ramsey_a3
#print axioms HM.PerturbationApplications.hhat
#print axioms HM.PerturbationApplications.hhatR
#print axioms HM.PerturbationApplications.hhat_sub_self
#print axioms HM.PerturbationApplications.hhatU2
#print axioms HM.PerturbationApplications.hhatU2_pos
#print axioms HM.PerturbationApplications.hhatR_U2
#print axioms HM.PerturbationApplications.hhatR_pos
#print axioms HM.PerturbationApplications.hhatR_neg
#print axioms HM.PerturbationApplications.hhatK2
#print axioms HM.PerturbationApplications.hhat_K2
#print axioms HM.PerturbationApplications.hhat_fixed_iff
#print axioms HM.PerturbationApplications.hhat_hasDerivAt
#print axioms HM.PerturbationApplications.hhat_strictMono
#print axioms HM.PerturbationApplications.iter_tendsto_of_up
#print axioms HM.PerturbationApplications.iter_tendsto_of_down
#print axioms HM.PerturbationApplications.hhat_continuous
#print axioms HM.PerturbationApplications.hhat_converges
#print axioms HM.PerturbationApplications.hhat_diverges
#print axioms HM.PerturbationApplications.xbarK
#print axioms HM.PerturbationApplications.ybarK
#print axioms HM.PerturbationApplications.sampCov
#print axioms HM.PerturbationApplications.eq_4_26
#print axioms HM.PerturbationApplications.double_sum_diff
#print axioms HM.PerturbationApplications.eq_4_27_rhs
#print axioms HM.PerturbationApplications.eq_4_27
#print axioms HM.PerturbationApplications.eq_4_27_printed
#print axioms HM.PerturbationApplications.ar1Half
#print axioms HM.PerturbationApplications.eq_4_27_printed_false
#print axioms HM.PerturbationApplications.eq_4_27_biased
#print axioms HM.PerturbationApplications.eq_4_27_plim
#print axioms HM.PerturbationApplications.grandCov
#print axioms HM.PerturbationApplications.grand_cov_identity
#print axioms HM.PerturbationApplications.grand_cov_limit
#print axioms HM.PerturbationApplications.grand_cov_consistent
#print axioms HM.PerturbationApplications.eq_4_28_log
#print axioms HM.PerturbationApplications.eq_4_28_hp
#print axioms HM.PerturbationApplications.eq_4_29_log
#print axioms HM.PerturbationApplications.hp_cycle_eq_zero_iff
#print axioms HM.PerturbationApplications.eq_4_30
#print axioms HM.PerturbationApplications.irf_det
#print axioms HM.PerturbationApplications.irf_endog
#print axioms HM.PerturbationApplications.fn_12_deriv
#print axioms HM.PerturbationApplications.fn_12_bounds
#print axioms HM.PerturbationApplications.eq_4_31_linear
#print axioms HM.PerturbationApplications.eulerCh
#print axioms HM.PerturbationApplications.euler_ch
#print axioms HM.PerturbationApplications.euler_ch_unique
#print axioms HM.PerturbationApplications.euler_residual_zero_iff
#print axioms HM.PerturbationApplications.table_4_1_ratios
#print axioms HM.PerturbationApplications.table_4_1_percent
#print axioms HM.PerturbationApplications.table_4_1_grid_label
#print axioms HM.PerturbationApplications.eq_4_32_weights
#print axioms HM.PerturbationApplications.ttb_discount
#print axioms HM.PerturbationApplications.ttb_scaling
#print axioms HM.PerturbationApplications.ttbU
#print axioms HM.PerturbationApplications.eq_4_35a
#print axioms HM.PerturbationApplications.eq_4_35b
#print axioms HM.PerturbationApplications.eq_4_35e
#print axioms HM.PerturbationApplications.ttbA
#print axioms HM.PerturbationApplications.ttbB
#print axioms HM.PerturbationApplications.eq_4_36
#print axioms HM.PerturbationApplications.eq_4_37
#print axioms HM.PerturbationApplications.ttb_s1
#print axioms HM.PerturbationApplications.ttb_pipeline_ss
#print axioms HM.PerturbationApplications.ttb_ik
#print axioms HM.PerturbationApplications.ttb_kL
#print axioms HM.PerturbationApplications.ttb_L
#print axioms HM.PerturbationApplications.nk_eps
#print axioms HM.PerturbationApplications.eq_4_38
#print axioms HM.PerturbationApplications.eq_4_40
#print axioms HM.PerturbationApplications.eq_4_39_41
#print axioms HM.PerturbationApplications.appx_7_foc
#print axioms HM.PerturbationApplications.markup_optimal
#print axioms HM.PerturbationApplications.eq_4_45
#print axioms HM.PerturbationApplications.eq_4_52
#print axioms HM.PerturbationApplications.eq_4_49_kappa
#print axioms HM.PerturbationApplications.eq_4_50
#print axioms HM.PerturbationApplications.eq_4_50_integral
#print axioms HM.PerturbationApplications.nk_ac_eq_mc
#print axioms HM.PerturbationApplications.eq_4_53
#print axioms HM.PerturbationApplications.nkU
#print axioms HM.PerturbationApplications.eq_4_60a
#print axioms HM.PerturbationApplications.eq_4_60b
#print axioms HM.PerturbationApplications.nk_labour_supply
#print axioms HM.PerturbationApplications.nk_resource
#print axioms HM.PerturbationApplications.eq_4_61a
#print axioms HM.PerturbationApplications.eq_4_61b
#print axioms HM.PerturbationApplications.eq_4_61d
#print axioms HM.PerturbationApplications.eq_4_61i
#print axioms HM.PerturbationApplications.eq_4_62ab
#print axioms HM.PerturbationApplications.eq_4_62c
#print axioms HM.PerturbationApplications.eq_4_62d
#print axioms HM.PerturbationApplications.eq_4_62ef
#print axioms HM.PerturbationApplications.eq_4_62g
#print axioms HM.PerturbationApplications.eq_4_62h
#print axioms HM.PerturbationApplications.eq_4_62h_antitone
#print axioms HM.PerturbationApplications.nk_mpk_strictMono
#print axioms HM.PerturbationApplications.nk_mpl_strictAnti
#print axioms HM.PerturbationApplications.nk_neutrality
#print axioms HM.PerturbationApplications.xIdx
#print axioms HM.PerturbationApplications.xIdx_pos
#print axioms HM.PerturbationApplications.appx_8_2
#print axioms HM.PerturbationApplications.eq_4_63
#print axioms HM.PerturbationApplications.eq_4_65_term
#print axioms HM.PerturbationApplications.eq_4_66a
#print axioms HM.PerturbationApplications.psi1
#print axioms HM.PerturbationApplications.psi2
#print axioms HM.PerturbationApplications.eq_4_66b
#print axioms HM.PerturbationApplications.eq_4_66c
#print axioms HM.PerturbationApplications.psi_scaling
#print axioms HM.PerturbationApplications.eq_4_66d
#print axioms HM.PerturbationApplications.eq_4_66e
#print axioms HM.PerturbationApplications.eq_4_66f
#print axioms HM.PerturbationApplications.appx_8_printed_false
#print axioms HM.PerturbationApplications.nk_price_ss_p
#print axioms HM.PerturbationApplications.nk_price_ss_s
#print axioms HM.PerturbationApplications.eq_4_68ab
#print axioms HM.PerturbationApplications.eq_4_68c
#print axioms HM.PerturbationApplications.loglin_two
#print axioms HM.PerturbationApplications.exp_monomial
#print axioms HM.PerturbationApplications.appx_8_4b
#print axioms HM.PerturbationApplications.appx_8_4c
#print axioms HM.PerturbationApplications.appx_8_4d
#print axioms HM.PerturbationApplications.appx_8_pc
#print axioms HM.PerturbationApplications.appx_8_nkpc
#print axioms HM.PerturbationApplications.eq_4_70
#print axioms HM.PerturbationApplications.eq_4_71_term
#print axioms HM.PerturbationApplications.eq_4_72a
#print axioms HM.PerturbationApplications.appx_9_xi1
#print axioms HM.PerturbationApplications.appx_9_xi2
#print axioms HM.PerturbationApplications.union_real_profit
#print axioms HM.PerturbationApplications.wage_discount_corrected
#print axioms HM.PerturbationApplications.eq_4_72d
#print axioms HM.PerturbationApplications.eq_4_72e
#print axioms HM.PerturbationApplications.eq_4_72f
#print axioms HM.PerturbationApplications.nk_wage_ss_w
#print axioms HM.PerturbationApplications.eq_4_74
#print axioms HM.PerturbationApplications.eq_4_74c
#print axioms HM.PerturbationApplications.habitU
#print axioms HM.PerturbationApplications.eq_4_77a
#print axioms HM.PerturbationApplications.eq_4_77b
#print axioms HM.PerturbationApplications.eq_4_78b
#print axioms HM.PerturbationApplications.eq_4_77b_printed_false
#print axioms HM.PerturbationApplications.eq_4_77c
#print axioms HM.PerturbationApplications.eq_4_77d
#print axioms HM.PerturbationApplications.eq_4_78a
#print axioms HM.PerturbationApplications.eq_4_78p
#print axioms HM.PerturbationApplications.eq_4_78x
#print axioms HM.PerturbationApplications.eq_4_78x_printed_false
#print axioms HM.PerturbationApplications.eq_4_78q_printed_false
#print axioms HM.PerturbationApplications.nk_full_ss_q
#print axioms HM.PerturbationApplications.nk_full_ss_u
#print axioms HM.PerturbationApplications.nk_full_ss_L
#print axioms HM.PerturbationApplications.nk_full_omega2
#print axioms HM.PerturbationApplications.problem_4_1_investment_foc
#print axioms HM.PerturbationApplications.problem_4_1_capital
#print axioms HM.PerturbationApplications.problem_4_1_risk_premium
#print axioms HM.PerturbationApplications.problem_4_1_ss_q
#print axioms HM.PerturbationApplications.cesC
#print axioms HM.PerturbationApplications.problem_4_2_ces_homogeneous
#print axioms HM.PerturbationApplications.problem_4_2_ces_deriv
#print axioms HM.PerturbationApplications.problem_4_2_yk
#print axioms HM.PerturbationApplications.problem_4_3_mpk
#print axioms HM.PerturbationApplications.problem_4_3_mpl
#print axioms HM.PerturbationApplications.problem_4_3_zero_profit
#print axioms HM.PerturbationApplications.problem_4_3_growth
#print axioms HM.PerturbationApplications.problem_4_4_zero_profit
#print axioms HM.PerturbationApplications.problem_4_4_kI
