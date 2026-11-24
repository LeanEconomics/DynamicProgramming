/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.Trace
import RationalExpectations.VARMoments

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
