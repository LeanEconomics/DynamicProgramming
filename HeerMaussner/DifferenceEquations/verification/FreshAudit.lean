import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import DifferenceEquations.LinearSystems
import DifferenceEquations.RealSplitting
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.LinearAlgebra.Matrix.Defs
import ErgodicTheory.ErgodicTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import RationalExpectations.VARMoments
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import MarkovProcesses.ChainStationary
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MarkovDynamics.Tauchen
import AKMMComputationalTools.Rouwenhorst
import Mathlib.Probability.CDF
import AKMMRealBusinessCycles.HPFilter
import AKMMRealBusinessCycles.HPLimit
import AKMMRealBusinessCycles.Gains
import Mathlib.Topology.Algebra.InfiniteSum.Real
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Differences and the scalar linear difference equation

HM, §16.2.1, pp. 848–849.

* `bdiff`: the first (backward) difference `Δx_t = x_t − x_{t−1}` of a sequence `x : ℤ → ℝ`;
  `bdiff_two`, `bdiff_three`: the printed expansions of `Δ²x_t` and `Δ³x_t`;
  `bdiff_iter_eq_sum`: the general expansion `Δⁿx_t = Σ_{k=0}^n (−1)ᵏ C(n,k) x_{t−k}` (the book
  only displays `n ≤ 3` and the recursion `Δⁿ = Δ(Δⁿ⁻¹)`).
* `eq_16_1`: a solution of `Δx_t = a x_{t−1}` (16.1) is `x_t = λᵗx₀` with `λ = 1 + a`, over
  any field (the book also notes the complex case).
* `eq_16_1_stable_iff`: `x_t → 0` for every initial `x₀` iff `|λ| < 1` (asymptotic stability), in
  any normed field, in particular `ℝ` and `ℂ` (`eq_16_1_stable_iff_real`,
  `eq_16_1_stable_iff_complex`).
-/

namespace HM.DifferenceEquations

open Filter Topology Finset

/-- HM, p. 848: the first difference `Δx_t := x_t − x_{t−1}`. -/
def bdiff (x : ℤ → ℝ) : ℤ → ℝ := fun t => x t - x (t - 1)

/-- HM, p. 848: `Δ²x_t = Δx_t − Δx_{t−1} = x_t − 2x_{t−1} + x_{t−2}`. -/
theorem bdiff_two (x : ℤ → ℝ) (t : ℤ) :
    bdiff (bdiff x) t = x t - 2 * x (t - 1) + x (t - 2) := by
  simp only [bdiff, show t - 1 - 1 = t - 2 by ring]
  ring

/-- HM, p. 848: `Δ³x_t = Δ²x_t − Δ²x_{t−1} = x_t − 3x_{t−1} + 3x_{t−2} − x_{t−3}`. -/
theorem bdiff_three (x : ℤ → ℝ) (t : ℤ) :
    bdiff (bdiff (bdiff x)) t = x t - 3 * x (t - 1) + 3 * x (t - 2) - x (t - 3) := by
  simp only [bdiff, show t - 1 - 1 = t - 2 by ring, show t - 2 - 1 = t - 3 by ring]
  ring

/-- The backward difference iterated `n` times is the forward difference iterated `n` times,
evaluated `n` periods earlier. -/
theorem bdiff_iter_eq_fwdDiff (x : ℤ → ℝ) (n : ℕ) (t : ℤ) :
    bdiff^[n] x t = (fwdDiff 1)^[n] x (t - n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change bdiff^[n] x t - bdiff^[n] x (t - 1) = _
    rw [ih, ih]
    simp only [fwdDiff]
    push_cast
    rw [show t - 1 - (n : ℤ) = t - ((n : ℤ) + 1) by ring,
      show t - ((n : ℤ) + 1) + 1 = t - n by ring]

/-- HM, p. 848, `Δⁿx_t := Δⁿ⁻¹x_t − Δⁿ⁻¹x_{t−1}`, in closed form:
`Δⁿx_t = Σ_{k=0}^n (−1)ᵏ C(n,k) x_{t−k}`. -/
theorem bdiff_iter_eq_sum (x : ℤ → ℝ) (n : ℕ) (t : ℤ) :
    bdiff^[n] x t = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * x (t - k) := by
  rw [bdiff_iter_eq_fwdDiff, fwdDiff_iter_eq_sum_shift]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hk', Nat.choose_symm hk', zsmul_eq_mul,
    nsmul_eq_mul, mul_one]
  push_cast
  rw [Nat.cast_sub hk', show t - (n : ℤ) + ((n : ℤ) - k) = t - k by ring]

/-- **(16.1)** (HM, p. 849): a solution of `x_t − x_{t−1} = a x_{t−1}` is `x_t = λᵗx₀`,
`λ = 1 + a`, for real or complex `a` and `x₀`. -/
theorem eq_16_1 {𝕜 : Type*} [Field 𝕜] (a : 𝕜) (x : ℕ → 𝕜) (h : ∀ t, x (t + 1) - x t = a * x t)
    (t : ℕ) : x t = (1 + a) ^ t * x 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := h t
    rw [pow_succ, show x (t + 1) = (1 + a) * x t by linear_combination this, ih]
    ring

/-- HM, p. 849: "`x` approaches zero for every initial `x₀` if and only if `|λ| < 1`"
(asymptotic stability of (16.1)), in any normed field. -/
theorem eq_16_1_stable_iff {𝕜 : Type*} [NormedField 𝕜] (lam : 𝕜) :
    (∀ x₀ : 𝕜, Tendsto (fun t : ℕ => lam ^ t * x₀) atTop (𝓝 0)) ↔ ‖lam‖ < 1 := by
  constructor
  · intro h
    have := h 1
    simp only [mul_one] at this
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 this
  · intro h x₀
    have := (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.2 h).mul_const x₀
    simpa using this

/-- HM, p. 849, the real case: `λᵗx₀ → 0` for every `x₀ ∈ ℝ` iff `|λ| < 1`. -/
theorem eq_16_1_stable_iff_real (lam : ℝ) :
    (∀ x₀ : ℝ, Tendsto (fun t : ℕ => lam ^ t * x₀) atTop (𝓝 0)) ↔ |lam| < 1 := by
  rw [eq_16_1_stable_iff, Real.norm_eq_abs]

/-- HM, p. 849: "this result also applies to complex numbers `a, x₀ ∈ ℂ`". -/
theorem eq_16_1_stable_iff_complex (lam : ℂ) :
    (∀ x₀ : ℂ, Tendsto (fun t : ℕ => lam ^ t * x₀) atTop (𝓝 0)) ↔ ‖lam‖ < 1 :=
  eq_16_1_stable_iff lam

/-- HM, p. 849: the solutions of (16.1) are asymptotically stable iff `|1 + a| < 1`. -/
theorem eq_16_1_solutions_stable_iff {𝕜 : Type*} [NormedField 𝕜] (a : 𝕜) :
    (∀ x : ℕ → 𝕜, (∀ t, x (t + 1) - x t = a * x t) → Tendsto x atTop (𝓝 0)) ↔ ‖1 + a‖ < 1 := by
  rw [← eq_16_1_stable_iff]
  constructor
  · intro h x₀
    refine h (fun t => (1 + a) ^ t * x₀) fun t => ?_
    rw [pow_succ]
    ring
  · intro h x hx
    exact (h (x 0)).congr fun t => (eq_16_1 a x hx t).symm

end HM.DifferenceEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Linear systems of difference equations

HM, §16.2.1, pp. 849–851, for the system `x_t = Ax_{t−1}` (16.2).

* `eq_16_2_sol`: the solutions of (16.2) are `x_t = Aᵗx₀`.
* **Theorem 16.2.1** (`theorem_16_2_1`): for a real `n × n` matrix `A`, every solution of (16.2)
  converges to `0` iff every eigenvalue of `A` (every complex root of its characteristic
  polynomial) has modulus less than one. Proved from Miao's spectral decomposition
  (`Miao.DifferenceEquations.isStableMatrix_iff_tendsto`), which covers the general case with
  repeated eigenvalues (the book's footnote 2 cites Murata).
* **(16.3)** (`eq_16_3`): for invertible `M`, `y_t = M⁻¹x_t` solves `y_t = (M⁻¹AM)y_{t−1}`, and
  `x_t → 0` iff `y_t → 0` (`similar_tendsto_iff`).
* **The diagonal case** (p. 850): for `A = MΛM⁻¹` with `Λ = diag(λ₁, …, λₙ)` (over `ℝ` or `ℂ`),
  `Aᵗx₀ → 0` iff the coordinates `(M⁻¹x₀)ᵢ` vanish for every `|λᵢ| ≥ 1`
  (`diag_similar_tendsto_iff`); in particular the system is asymptotically stable iff all
  `|λᵢ| < 1` (`diag_similar_stable_iff`).
* **The saddle case** (p. 851): with `J = diag(P, Q)`, `P` stable and every eigenvalue of `Q` of
  modulus at least one, `Jᵗ(y₁, y₂) → 0` iff `y₂ = 0` (`saddle_block_tendsto_iff`); for general `A`
  the starting points with `Aᵗx₀ → 0` are exactly the stable eigenspace `Eˢ`
  (`saddle_tendsto_iff_mem_stable`), of dimension `n₁`, the number of stable roots
  (`saddle_finrank_stable`).
-/

namespace HM.DifferenceEquations

open Filter Topology Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- HM, (16.2), p. 849: the solutions of `x_t = Ax_{t−1}` are `x_t = Aᵗx₀`. -/
theorem eq_16_2_sol {R : Type*} [CommRing R] (A : Matrix ι ι R) (x : ℕ → ι → R)
    (h : ∀ t, x (t + 1) = A *ᵥ x t) (t : ℕ) : x t = (A ^ t) *ᵥ x 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [h t, ih, mulVec_mulVec, pow_succ']

/-- **Theorem 16.2.1** (HM, p. 850). The linear system `x_t = Ax_{t−1}` (16.2) is asymptotically
stable (`x_t → 0` for every solution) iff every eigenvalue of `A` is less than unity in
modulus. -/
theorem theorem_16_2_1 (A : Matrix ι ι ℝ) :
    (∀ x : ℕ → ι → ℝ, (∀ t, x (t + 1) = A *ᵥ x t) → Tendsto x atTop (𝓝 0)) ↔
      ∀ μ : ℂ, (A.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1 := by
  rw [← Miao.DifferenceEquations.isStableMatrix_iff_roots,
    Miao.DifferenceEquations.isStableMatrix_iff_tendsto]
  constructor
  · intro h v
    refine h (fun t => (A ^ t) *ᵥ v) fun t => ?_
    rw [mulVec_mulVec, pow_succ']
  · intro h x hx
    exact (h (x 0)).congr fun t => (eq_16_2_sol A x hx t).symm

/-- **(16.3)** (HM, p. 849): with `y_t = M⁻¹x_t`, a solution of `x_t = Ax_{t−1}` gives
`y_t = (M⁻¹AM)y_{t−1}` and `x_t = My_t`, for invertible `M`. -/
theorem eq_16_3 {K : Type*} [Field K] (A M : Matrix ι ι K) (hM : IsUnit M.det)
    (x : ℕ → ι → K) (h : ∀ t, x (t + 1) = A *ᵥ x t) (t : ℕ) :
    M⁻¹ *ᵥ x (t + 1) = (M⁻¹ * A * M) *ᵥ (M⁻¹ *ᵥ x t) ∧ x t = M *ᵥ (M⁻¹ *ᵥ x t) := by
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M hM
  refine ⟨?_, ?_⟩
  · rw [h t, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (M⁻¹ * A), hMM, Matrix.mul_one]
  · rw [mulVec_mulVec, hMM, one_mulVec]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

omit [DecidableEq ι] in
/-- Multiplication by a fixed matrix is continuous, so it preserves convergence to zero. -/
theorem mulVec_tendsto_zero (M : Matrix ι ι 𝕜) {y : ℕ → ι → 𝕜}
    (hy : Tendsto y atTop (𝓝 0)) : Tendsto (fun t => M *ᵥ y t) atTop (𝓝 0) := by
  have hc : Continuous fun v : ι → 𝕜 => M *ᵥ v :=
    (Matrix.mulVecLin M).continuous_of_finiteDimensional
  have := (hc.tendsto 0).comp hy
  simpa [Function.comp_def] using this

/-- HM, p. 850: "if `y_t` converges toward the zero vector, then so does `x_t = My_t`", and
conversely: for invertible `M`, `x_t → 0` iff `y_t = M⁻¹x_t → 0`. -/
theorem similar_tendsto_iff (M : Matrix ι ι 𝕜) (hM : IsUnit M.det) (x : ℕ → ι → 𝕜) :
    Tendsto x atTop (𝓝 0) ↔ Tendsto (fun t => M⁻¹ *ᵥ x t) atTop (𝓝 0) := by
  refine ⟨mulVec_tendsto_zero M⁻¹, fun h => ?_⟩
  have := mulVec_tendsto_zero M h
  refine this.congr fun t => ?_
  rw [mulVec_mulVec, mul_nonsing_inv M hM, one_mulVec]

omit [CompleteSpace 𝕜] in
/-- HM, p. 850: the decoupled system `y_{it} = λᵢy_{i,t−1}`: `Λᵗy → 0` iff `yᵢ = 0` for every
`|λᵢ| ≥ 1`. -/
theorem diag_pow_tendsto_iff (d : ι → 𝕜) (y : ι → 𝕜) :
    Tendsto (fun t : ℕ => (diagonal d ^ t) *ᵥ y) atTop (𝓝 0) ↔ ∀ i, 1 ≤ ‖d i‖ → y i = 0 := by
  simp only [diagonal_pow, tendsto_pi_nhds, mulVec_diagonal, Pi.pow_apply, Pi.zero_apply]
  refine forall_congr' fun i => ?_
  constructor
  · intro h hd
    by_contra hy
    have h2 := h.mul_const (y i)⁻¹
    simp only [mul_assoc, mul_inv_cancel₀ hy, mul_one, zero_mul] at h2
    exact (not_lt.2 hd) (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 h2)
  · intro h
    by_cases hd : 1 ≤ ‖d i‖
    · simp [h hd]
    · have := (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.2 (not_le.1 hd)).mul_const (y i)
      simpa using this

/-- HM, p. 850, the case of `n` distinct eigenvalues: if `A = MΛM⁻¹` with `Λ = diag(λᵢ)`, then
`Aᵗx₀ → 0` iff `(M⁻¹x₀)ᵢ = 0` for every `|λᵢ| ≥ 1`. -/
theorem diag_similar_tendsto_iff (M : Matrix ι ι 𝕜) (hM : IsUnit M.det) (d : ι → 𝕜)
    (x₀ : ι → 𝕜) :
    Tendsto (fun t : ℕ => ((M * diagonal d * M⁻¹) ^ t) *ᵥ x₀) atTop (𝓝 0) ↔
      ∀ i, 1 ≤ ‖d i‖ → (M⁻¹ *ᵥ x₀) i = 0 := by
  rw [similar_tendsto_iff M hM, ← diag_pow_tendsto_iff]
  have hpow : ∀ t : ℕ, (M * diagonal d * M⁻¹) ^ t = M * diagonal d ^ t * M⁻¹ := fun t => by
    induction t with
    | zero => simp [mul_nonsing_inv M hM]
    | succ t ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul M hM, Matrix.one_mul]
  refine tendsto_congr fun t => ?_
  rw [hpow, mulVec_mulVec, mulVec_mulVec]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul M hM, Matrix.one_mul]

/-- HM, p. 850: "the transformed system is asymptotically stable if the absolute value of all
eigenvalues is less than unity", and only then: for diagonalisable `A = MΛM⁻¹`, `Aᵗx₀ → 0` for
every `x₀` iff every `|λᵢ| < 1`. -/
theorem diag_similar_stable_iff (M : Matrix ι ι 𝕜) (hM : IsUnit M.det) (d : ι → 𝕜) :
    (∀ x₀, Tendsto (fun t : ℕ => ((M * diagonal d * M⁻¹) ^ t) *ᵥ x₀) atTop (𝓝 0)) ↔
      ∀ i, ‖d i‖ < 1 := by
  simp only [diag_similar_tendsto_iff M hM]
  constructor
  · intro h i
    by_contra hi
    have := h (M *ᵥ Pi.single i 1) i (not_lt.1 hi)
    rw [mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec] at this
    simp at this
  · intro h x₀ i hi
    exact absurd (h i) (not_lt.2 hi)

/-! ### The saddle case -/

omit [DecidableEq ι] in
/-- Powers of a block-diagonal matrix are block diagonal. -/
theorem fromBlocks_diag_pow {κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (Q : Matrix κ κ ℝ) (t : ℕ) :
    fromBlocks P 0 0 Q ^ t = fromBlocks (P ^ t) 0 0 (Q ^ t) := by
  induction t with
  | zero => simp [fromBlocks_one]
  | succ t ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [pow_succ]

/-- If every eigenvalue of `Q` has modulus at least one, only `y = 0` has `Qᵗy → 0`. -/
theorem tendsto_zero_of_unstable (Q : Matrix ι ι ℝ)
    (hQ : ∀ μ : ℂ, (Q.charpoly.map Complex.ofRealHom).IsRoot μ → 1 ≤ ‖μ‖) (y : ι → ℝ)
    (h : Tendsto (fun t : ℕ => (Q ^ t) *ᵥ y) atTop (𝓝 0)) : y = 0 := by
  have hmem := (Miao.DifferenceEquations.mem_stableR_iff Q y).2 h
  have hdim := Miao.DifferenceEquations.finrank_stableR Q
  have hzero : ((Q.charpoly.map Complex.ofRealHom).roots.filter fun μ => ‖μ‖ < 1).card = 0 := by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro μ hμ
    have hne : Q.charpoly.map Complex.ofRealHom ≠ 0 :=
      (Q.charpoly_monic.map Complex.ofRealHom).ne_zero
    exact not_lt.2 (hQ μ ((Polynomial.mem_roots hne).1 hμ))
  rw [hzero, Submodule.finrank_eq_zero] at hdim
  rw [hdim] at hmem
  exact (Submodule.mem_bot ℝ).1 hmem

/-- HM, p. 851: with `J = diag(P, Q)`, `P` stable and every eigenvalue of `Q` of modulus at
least one (the book: exceeding unity), `Jᵗ(y₁₀, y₂₀) → 0` iff `y₂₀ = 0`: choosing
`y₀ = (y₁₀, 0)` restricts the system to the stable eigenspace. -/
theorem saddle_block_tendsto_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (P : Matrix ι ι ℝ)
    (Q : Matrix κ κ ℝ)
    (hP : ∀ μ : ℂ, (P.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1)
    (hQ : ∀ μ : ℂ, (Q.charpoly.map Complex.ofRealHom).IsRoot μ → 1 ≤ ‖μ‖) (y : ι ⊕ κ → ℝ) :
    Tendsto (fun t : ℕ => (fromBlocks P 0 0 Q ^ t) *ᵥ y) atTop (𝓝 0) ↔
      y ∘ Sum.inr = 0 := by
  have hPs := (Miao.DifferenceEquations.isStableMatrix_iff_tendsto P).1
    ((Miao.DifferenceEquations.isStableMatrix_iff_roots P).2 hP)
  have heq : ∀ t : ℕ, (fromBlocks P 0 0 Q ^ t) *ᵥ y =
      Sum.elim ((P ^ t) *ᵥ (y ∘ Sum.inl)) ((Q ^ t) *ᵥ (y ∘ Sum.inr)) := fun t => by
    rw [fromBlocks_diag_pow, fromBlocks_mulVec]
    simp
  simp only [heq]
  constructor
  · intro h
    refine tendsto_zero_of_unstable Q hQ _ ?_
    rw [tendsto_pi_nhds] at h ⊢
    intro k
    simpa using h (Sum.inr k)
  · intro h
    rw [tendsto_pi_nhds]
    rintro (i | k)
    · simpa using (tendsto_pi_nhds.1 (hPs (y ∘ Sum.inl))) i
    · simp [h]

/-- HM, p. 851 and footnote 3: for a general real `A`, the initial points `x₀` with `Aᵗx₀ → 0`
are exactly the stable eigenspace `Eˢ` (spanned by the generalised eigenvectors of the
eigenvalues inside the unit circle). -/
theorem saddle_tendsto_iff_mem_stable (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    Tendsto (fun t : ℕ => (A ^ t) *ᵥ x₀) atTop (𝓝 0) ↔
      x₀ ∈ Miao.DifferenceEquations.stableR A :=
  (Miao.DifferenceEquations.mem_stableR_iff A x₀).symm

/-- HM, p. 850: the stable eigenspace has dimension `n₁`, the number of eigenvalues (counted
with algebraic multiplicity) inside the unit circle. -/
theorem saddle_finrank_stable (A : Matrix ι ι ℝ) :
    Module.finrank ℝ (Miao.DifferenceEquations.stableR A) =
      ((A.charpoly.map Complex.ofRealHom).roots.filter fun μ => ‖μ‖ < 1).card :=
  Miao.DifferenceEquations.finrank_stableR A

end HM.DifferenceEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonlinear difference equations: local asymptotic stability

HM, §16.2.2, pp. 851–854, for `x_t = f(x_{t−1})` (16.4) on `ℝⁿ` with a fixed point `x* = f(x*)`.

* `IsFixedPoint`, `IsHyperbolic` (no eigenvalue of the Jacobian on the unit circle),
  `IsLocAsympStable`, the basin `basinOf`, and the local stable and unstable manifolds
  `wsLoc` and `wuLoc` (pp. 852–853, with `f⁻¹` given as a map `g`).
* **(16.5)** (`eq_16_5`): the linear approximation `f(x* + h) = x* + J(x*)h + o(‖h‖)`.
* **Local asymptotic stability** (p. 852, the consequence the book draws from Theorem 16.2.2):
  if `f` is differentiable at `x*` with Jacobian `J` and every eigenvalue of `J` lies inside the
  unit circle, then for every `ε > 0` there is `δ > 0` such that every orbit starting within `δ`
  of `x*` stays within `ε` and converges to `x*` (`local_stable_of_jacobian`); so `x*` is locally
  asymptotically stable (`isLocAsympStable_of_jacobian`) and the local stable manifold of any
  ball around `x*` contains a smaller ball (`ball_subset_wsLoc`). This is proved directly (an
  iterate `f^m` contracts near `x*`), without Hartman–Grobman, and needs neither a `C¹` map nor
  a diffeomorphism.
* `wuLoc_eq_wsLoc_inv`: the local unstable manifold of `f` is the local stable manifold of `f⁻¹`.

Theorem 16.2.2 (Hartman–Grobman) and Theorem 16.2.3 (the stable manifold theorem) are beyond the
text and deferred.
-/

namespace HM.DifferenceEquations

open Filter Topology Matrix Metric
open scoped Matrix

variable {X : Type*} [MetricSpace X]

/-- A sequence converges if each of its `m` residue-class subsequences converges to the same
limit. -/
theorem tendsto_of_residues {u : ℕ → X} {L : X} {m : ℕ} (hm : 0 < m)
    (h : ∀ r < m, Tendsto (fun q => u (m * q + r)) atTop (𝓝 L)) : Tendsto u atTop (𝓝 L) := by
  rw [tendsto_def]
  intro s hs
  have hall : ∀ᶠ q in atTop, ∀ r : Fin m, u (m * q + r) ∈ s :=
    eventually_all.2 fun r => h r r.2 hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  rw [mem_atTop_sets]
  refine ⟨m * N, fun n hn => ?_⟩
  have hq : N ≤ n / m := (Nat.le_div_iff_mul_le hm).2 (by rw [mul_comm]; exact hn)
  have := hN (n / m) hq ⟨n % m, Nat.mod_lt n hm⟩
  rw [Nat.div_add_mod] at this
  exact this

/-- HM, p. 851: `x*` is a fixed point (rest point, stationary equilibrium) of `f`. -/
def IsFixedPoint (f : X → X) (xs : X) : Prop := f xs = xs

/-- HM, p. 852: the fixed point `x*` is **locally asymptotically stable**: for all `x₀`
sufficiently close to `x*`, `f^t(x₀) → x*`. -/
def IsLocAsympStable (f : X → X) (xs : X) : Prop :=
  ∃ δ > 0, ∀ x, dist x xs < δ → Tendsto (fun t => f^[t] x) atTop (𝓝 xs)

/-- HM, p. 855: the **basin** of `x*`, the initial points whose orbits converge to `x*` (the book
writes the set of orbits, `{x_t | lim x_t = x*}`). -/
def basinOf (f : X → X) (xs : X) : Set X := {x | Tendsto (fun t => f^[t] x) atTop (𝓝 xs)}

/-- HM, p. 853: the **local stable manifold** `Wˢ_loc(x*)` relative to `U`: the points of `U`
whose orbits stay in `U` and converge to `x*`. -/
def wsLoc (f : X → X) (U : Set X) (xs : X) : Set X :=
  {x | x ∈ U ∧ Tendsto (fun t => f^[t] x) atTop (𝓝 xs) ∧ ∀ t, f^[t] x ∈ U}

/-- HM, p. 853: the **local unstable manifold** `Wᵘ_loc(x*)` relative to `U`, for an invertible
`f` with inverse `g`: the points of `U` whose backward orbits `f^{−t}(x) = gᵗ(x)` stay in `U` and
converge to `x*`. -/
def wuLoc (g : X → X) (U : Set X) (xs : X) : Set X :=
  {x | x ∈ U ∧ Tendsto (fun t => g^[t] x) atTop (𝓝 xs) ∧ ∀ t, g^[t] x ∈ U}

/-- HM, p. 853: the local unstable manifold of `f` is the local stable manifold of `f⁻¹`. -/
theorem wuLoc_eq_wsLoc_inv (g : X → X) (U : Set X) (xs : X) : wuLoc g U xs = wsLoc g U xs :=
  rfl

/-- The fixed point lies on its local stable manifold whenever `x* ∈ U`. -/
theorem fixed_mem_wsLoc {f : X → X} {U : Set X} {xs : X} (hfix : IsFixedPoint f xs)
    (hU : xs ∈ U) : xs ∈ wsLoc f U xs := by
  have : ∀ t, f^[t] xs = xs := fun t => Function.iterate_fixed hfix t
  refine ⟨hU, ?_, fun t => by rw [this]; exact hU⟩
  simp only [this]
  exact tendsto_const_nhds

/-- The local stable manifold lies in the basin. -/
theorem wsLoc_subset_basin (f : X → X) (U : Set X) (xs : X) : wsLoc f U xs ⊆ basinOf f xs :=
  fun _ hx => hx.2.1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- HM, p. 852: `x*` is a **hyperbolic** fixed point if the Jacobian `J(x*)` has no eigenvalue on
the unit circle. -/
def IsHyperbolic (J : Matrix ι ι ℝ) : Prop :=
  ∀ μ : ℂ, (J.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ ≠ 1

/-- A matrix whose eigenvalues all lie inside the unit circle is hyperbolic. -/
theorem isHyperbolic_of_stable (J : Matrix ι ι ℝ)
    (hJ : ∀ μ : ℂ, (J.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) : IsHyperbolic J :=
  fun μ hμ => (hJ μ hμ).ne

omit [DecidableEq ι] in
/-- **(16.5)** (HM, p. 852): the linear approximation of `f` at the fixed point,
`f(x* + h) = x* + J(x*)h + o(‖h‖)`, when `f` is differentiable at `x*` with Jacobian `J`. -/
theorem eq_16_5 (f : (ι → ℝ) → ι → ℝ) (xs : ι → ℝ) (hfix : f xs = xs)
    (L : (ι → ℝ) →L[ℝ] ι → ℝ) (J : Matrix ι ι ℝ) (hL : ∀ v, L v = J *ᵥ v)
    (hf : HasFDerivAt f L xs) :
    (fun h => f (xs + h) - xs - J *ᵥ h) =o[𝓝 0] fun h => h := by
  have h1 := hf.isLittleO
  have hc : Tendsto (fun h : ι → ℝ => xs + h) (𝓝 0) (𝓝 xs) := by
    simpa using (tendsto_const_nhds (x := xs)).add (tendsto_id (x := 𝓝 (0 : ι → ℝ)))
  have h2 := h1.comp_tendsto hc
  refine h2.congr (fun h => ?_) (fun h => ?_)
  · simp [hfix, hL]
  · simp

/-- The `m`-th power of the derivative acts as `Jᵐ`. -/
theorem clm_pow_apply (L : (ι → ℝ) →L[ℝ] ι → ℝ) (J : Matrix ι ι ℝ) (hL : ∀ v, L v = J *ᵥ v)
    (m : ℕ) (v : ι → ℝ) : (L ^ m) v = (J ^ m) *ᵥ v := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    change (L ^ m) (L v) = _
    rw [ih, hL, mulVec_mulVec, pow_succ]

/-- HM, p. 852: **local asymptotic stability from the eigenvalues of the Jacobian.** If `f` is
differentiable at the fixed point `x*` with Jacobian `J` whose eigenvalues all lie inside the unit
circle, then for every `ε > 0` there is `δ ∈ (0, ε]` such that every orbit starting within `δ` of
`x*` stays within `ε` of `x*` and converges to `x*`. -/
theorem local_stable_of_jacobian (f : (ι → ℝ) → ι → ℝ) (xs : ι → ℝ) (hfix : f xs = xs)
    (L : (ι → ℝ) →L[ℝ] ι → ℝ) (J : Matrix ι ι ℝ) (hL : ∀ v, L v = J *ᵥ v)
    (hf : HasFDerivAt f L xs)
    (hJ : ∀ μ : ℂ, (J.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ x, dist x xs < δ →
      (∀ t, f^[t] x ∈ ball xs ε) ∧ Tendsto (fun t => f^[t] x) atTop (𝓝 xs) := by
  -- geometric decay of `Jᵏ`
  obtain ⟨K, a, ha0, ha1, hK0, hK⟩ := Miao.DifferenceEquations.hasGeomDecay_of_isStableMatrix J
    ((Miao.DifferenceEquations.isStableMatrix_iff_roots J).2 hJ)
  -- an `m ≥ 1` with `K aᵐ ≤ 1/4`
  have hlim : Tendsto (fun m : ℕ => K * a ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul K
  obtain ⟨m, hm, hm1⟩ := ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
    (eventually_ge_atTop 1)).exists
  have hmpos : 0 < m := hm1
  have hfixm : ∀ r, f^[r] xs = xs := fun r => Function.iterate_fixed hfix r
  -- `f^m` has derivative `Jᵐ` at `x*`
  have hfm := hf.iterate hfix m
  have hlo := hfm.isLittleO.def (show (0 : ℝ) < 1 / 4 by norm_num)
  have hcontr : ∀ᶠ x in 𝓝 xs, ‖f^[m] x - xs‖ ≤ 1 / 2 * ‖x - xs‖ := by
    filter_upwards [hlo] with x hx
    rw [hfixm m, clm_pow_apply L J hL] at hx
    have hJm := hK m (x - xs)
    have hKm : K * a ^ m * ‖x - xs‖ ≤ 1 / 4 * ‖x - xs‖ :=
      mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)
    calc ‖f^[m] x - xs‖ = ‖(f^[m] x - xs - (J ^ m) *ᵥ (x - xs)) + (J ^ m) *ᵥ (x - xs)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖f^[m] x - xs - (J ^ m) *ᵥ (x - xs)‖ + ‖(J ^ m) *ᵥ (x - xs)‖ := norm_add_le _ _
      _ ≤ 1 / 2 * ‖x - xs‖ := by linarith
  -- the first `m` iterates stay in the `ε`-ball near `x*`
  have hiter : ∀ᶠ x in 𝓝 xs, ∀ r : Fin m, f^[r] x ∈ ball xs ε := eventually_all.2 fun r => by
    have hc := (hf.continuousAt.iterate hfix r).tendsto
    rw [hfixm r] at hc
    exact hc.eventually (ball_mem_nhds xs hε)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 (hcontr.and hiter)
  set δ := min δ₀ ε with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hε
  refine ⟨δ, hδ, min_le_right _ _, fun x hx => ?_⟩
  -- the iterates of `f^m` stay in the `δ`-ball and contract geometrically
  have hgeo : ∀ q : ℕ, dist (f^[m * q] x) xs ≤ (1 / 2) ^ q * dist x xs := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hin : dist (f^[m * q] x) xs < δ₀ := by
        have : (1 / 2 : ℝ) ^ q * dist x xs ≤ dist x xs :=
          mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (by norm_num) (by norm_num))
        linarith [min_le_left δ₀ ε]
      have hc := (hball hin).1
      rw [show m * (q + 1) = m + m * q by ring, Function.iterate_add_apply]
      simp only [dist_eq_norm] at ih ⊢
      calc ‖f^[m] (f^[m * q] x) - xs‖ ≤ 1 / 2 * ‖f^[m * q] x - xs‖ := hc
        _ ≤ 1 / 2 * ((1 / 2) ^ q * ‖x - xs‖) := by linarith
        _ = (1 / 2) ^ (q + 1) * ‖x - xs‖ := by ring
  have hin : ∀ q, dist (f^[m * q] x) xs < δ₀ := fun q => by
    have : (1 / 2 : ℝ) ^ q * dist x xs ≤ dist x xs :=
      mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (by norm_num) (by norm_num))
    linarith [hgeo q, min_le_left δ₀ ε]
  refine ⟨fun t => ?_, ?_⟩
  · rw [← Nat.div_add_mod t m, add_comm, Function.iterate_add_apply]
    exact (hball (hin (t / m))).2 ⟨t % m, Nat.mod_lt t hmpos⟩
  · have hq : Tendsto (fun q => f^[m * q] x) atTop (𝓝 xs) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hgeo ?_)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const (dist x xs)
    refine tendsto_of_residues hmpos fun r _ => ?_
    have hcr := (hf.continuousAt.iterate hfix r).tendsto
    rw [hfixm r] at hcr
    refine (hcr.comp hq).congr fun q => ?_
    rw [Function.comp_apply, add_comm, Function.iterate_add_apply]

/-- HM, p. 852: if all eigenvalues of `J(x*)` are inside the unit circle, `x*` is locally
asymptotically stable. -/
theorem isLocAsympStable_of_jacobian (f : (ι → ℝ) → ι → ℝ) (xs : ι → ℝ) (hfix : f xs = xs)
    (L : (ι → ℝ) →L[ℝ] ι → ℝ) (J : Matrix ι ι ℝ) (hL : ∀ v, L v = J *ᵥ v)
    (hf : HasFDerivAt f L xs)
    (hJ : ∀ μ : ℂ, (J.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) :
    IsLocAsympStable f xs := by
  obtain ⟨δ, hδ, -, h⟩ := local_stable_of_jacobian f xs hfix L J hL hf hJ one_pos
  exact ⟨δ, hδ, fun x hx => (h x hx).2⟩

/-- HM, p. 853: with all eigenvalues of `J(x*)` inside the unit circle, the local stable manifold
of every ball `U` around `x*` contains a ball around `x*`. -/
theorem ball_subset_wsLoc (f : (ι → ℝ) → ι → ℝ) (xs : ι → ℝ) (hfix : f xs = xs)
    (L : (ι → ℝ) →L[ℝ] ι → ℝ) (J : Matrix ι ι ℝ) (hL : ∀ v, L v = J *ᵥ v)
    (hf : HasFDerivAt f L xs)
    (hJ : ∀ μ : ℂ, (J.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ball xs δ ⊆ wsLoc f (ball xs ε) xs := by
  obtain ⟨δ, hδ, hδε, h⟩ := local_stable_of_jacobian f xs hfix L J hL hf hJ hε
  refine ⟨δ, hδ, fun x hx => ⟨?_, (h x hx).2, (h x hx).1⟩⟩
  exact mem_ball.2 (lt_of_lt_of_le (mem_ball.1 hx) hδε)

end HM.DifferenceEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Boundary value problems and shooting

HM, §16.2.3, pp. 854–856.

**The example `x'' + x = 0`.** In the book's first-order form `z′ = [0 1; −1 0]z`, `z = (x, y)`,
`y = x′` (`IsOscSol`):
* `sin` and `cos` solve the equation (`isOscSol_sin`, `isOscSol_cos`), every solution is
  `x(t) = x(0)cos t + x′(0)sin t` (`oscSol_eq`), so solutions are determined by `z(0)`
  (`oscSol_unique`) and `sin` is the only solution with `x(0) = 0`, `x′(0) = 1` (`ivp_sin`).
* **Correction.** The book's boundary value problem `x(0) = 1`, `x(π) = −1` does not determine
  `cos`: every `cos t + c sin t` solves it (`bvp_printed_not_unique`). Its system version
  `z₁(0) = 0`, `z₁(π) = −1` has no solution at all (`bvp_printed_system_no_solution`). A boundary
  value problem that does determine `cos` is `x(0) = 1`, `x(π/2) = 0` (`bvp_cos_unique`).

**Shooting** for `x_t = f(x_{t−1})` (16.4):
* forward shooting: `x₀` meets the terminal condition iff the residual `fᵀ(x₀) − x_T` vanishes
  (`shoot_residual_eq_zero_iff`);
* backward iteration with an inverse `g = f⁻¹` from `x_T` gives a path of (16.4) ending at `x_T`
  (`backward_path_solves`, `backward_path_terminal`), and cannot start at the fixed point, where
  it stays put (`backward_from_fixed`);
* **reverse shooting along the saddle path** (p. 856): for a `2 × 2` system `A = MΛM⁻¹` with
  `|λ₁| < 1 ≤ |λ₂|` and `T⁻¹ = M⁻¹ = (tᵢⱼ)`, the perturbation `(dK, dC)` converges to zero iff
  `t₂₁dK + t₂₂dC = 0` (`saddle_2x2_tendsto_iff`), i.e. `dC = −(t₂₁/t₂₂)dK` (`saddle_slope`).
-/

namespace HM.DifferenceEquations

open Filter Topology Matrix Real
open scoped Matrix

/-! ### The example `x'' + x = 0` -/

/-- HM, p. 855: `(x, y)` solves the first-order system `x′ = y`, `y′ = −x` (that is,
`x'' + x = 0` with `y = x′`). -/
def IsOscSol (x y : ℝ → ℝ) : Prop := ∀ t, HasDerivAt x (y t) t ∧ HasDerivAt y (-x t) t

/-- HM, p. 855: `sin` satisfies `x'' + x = 0`. -/
theorem isOscSol_sin : IsOscSol sin cos := fun t => ⟨hasDerivAt_sin t, hasDerivAt_cos t⟩

/-- HM, p. 855: `cos` satisfies `x'' + x = 0`. -/
theorem isOscSol_cos : IsOscSol cos (fun t => -sin t) := fun t =>
  ⟨hasDerivAt_cos t, (hasDerivAt_sin t).neg⟩

/-- Solutions with zero initial values vanish (the energy `x² + y²` is constant). -/
theorem oscSol_zero {x y : ℝ → ℝ} (h : IsOscSol x y) (hx : x 0 = 0) (hy : y 0 = 0) :
    ∀ t, x t = 0 ∧ y t = 0 := by
  have hE : ∀ t, HasDerivAt (fun s => x s ^ 2 + y s ^ 2) 0 t := fun t => by
    have := ((h t).1.pow 2).add ((h t).2.pow 2)
    convert this using 1
    simp only [Nat.cast_ofNat]
    ring
  have hconst : ∀ t, x t ^ 2 + y t ^ 2 = x 0 ^ 2 + y 0 ^ 2 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0
  intro t
  have := hconst t
  rw [hx, hy] at this
  constructor <;> nlinarith [sq_nonneg (x t), sq_nonneg (y t)]

/-- HM, p. 855: every solution of `x'' + x = 0` is `x(t) = x(0)cos t + x′(0)sin t`. -/
theorem oscSol_eq {x y : ℝ → ℝ} (h : IsOscSol x y) (t : ℝ) :
    x t = x 0 * cos t + y 0 * sin t ∧ y t = -x 0 * sin t + y 0 * cos t := by
  set u := fun s => x s - (x 0 * cos s + y 0 * sin s)
  set v := fun s => y s - (-x 0 * sin s + y 0 * cos s)
  have huv : IsOscSol u v := fun s => by
    refine ⟨((h s).1.sub (((hasDerivAt_cos s).const_mul (x 0)).add
      ((hasDerivAt_sin s).const_mul (y 0)))).congr_deriv (by simp only [v]; ring),
      ((h s).2.sub ((((hasDerivAt_sin s).const_mul (-x 0))).add
      ((hasDerivAt_cos s).const_mul (y 0)))).congr_deriv (by simp only [u]; ring)⟩
  have h0 := oscSol_zero huv (by simp [u]) (by simp [v])
  constructor
  · have := (h0 t).1; simp only [u] at this; linarith
  · have := (h0 t).2; simp only [v] at this; linarith

/-- HM, p. 855: a solution is determined by its initial value `z(0) = (x(0), x′(0))`. -/
theorem oscSol_unique {x y x' y' : ℝ → ℝ} (h : IsOscSol x y) (h' : IsOscSol x' y')
    (hx : x 0 = x' 0) (hy : y 0 = y' 0) : x = x' ∧ y = y' := by
  refine ⟨funext fun t => ?_, funext fun t => ?_⟩
  · rw [(oscSol_eq h t).1, (oscSol_eq h' t).1, hx, hy]
  · rw [(oscSol_eq h t).2, (oscSol_eq h' t).2, hx, hy]

/-- HM, p. 855: "`sin(t)` is the only function that satisfies the initial conditions `x(0) = 0`
and `x′(0) = 1`" (initial condition `z(0) = (0, 1)′`). -/
theorem ivp_sin {x y : ℝ → ℝ} (h : IsOscSol x y) (hx : x 0 = 0) (hy : y 0 = 1) : x = sin :=
  (oscSol_unique h isOscSol_sin (by simp [hx]) (by simp [hy])).1

/-- HM, p. 855, **correction**: the boundary value problem `x(0) = 1`, `x(π) = −1` does not
single out `cos`: every `cos t + c sin t` solves `x'' + x = 0` and satisfies both boundary
conditions, and `cos + sin ≠ cos`. -/
theorem bvp_printed_not_unique (c : ℝ) :
    IsOscSol (fun t => cos t + c * sin t) (fun t => -sin t + c * cos t) ∧
      cos 0 + c * sin 0 = 1 ∧ cos π + c * sin π = -1 ∧
      (fun t => cos t + 1 * sin t) ≠ cos := by
  refine ⟨fun t => ⟨((hasDerivAt_cos t).add ((hasDerivAt_sin t).const_mul c)).congr_deriv
      (by ring), ((hasDerivAt_sin t).neg.add ((hasDerivAt_cos t).const_mul c)).congr_deriv
      (by ring)⟩, by simp, by simp, fun hc => ?_⟩
  have := congrFun hc (π / 2)
  simp at this

/-- HM, p. 855, **correction**: the printed system boundary condition `z₁(0) = 0`, `z₁(π) = −1`
has no solution (`x(0) = 0` forces `x = x′(0) sin`, so `x(π) = 0`). -/
theorem bvp_printed_system_no_solution {x y : ℝ → ℝ} (h : IsOscSol x y) (hx : x 0 = 0) :
    x π ≠ -1 := by
  rw [(oscSol_eq h π).1, hx]
  simp

/-- A boundary value problem that does determine `cos`: `x(0) = 1`, `x(π/2) = 0`. -/
theorem bvp_cos_unique {x y : ℝ → ℝ} (h : IsOscSol x y) (h0 : x 0 = 1) (h1 : x (π / 2) = 0) :
    x = cos := by
  have hy : y 0 = 0 := by
    have := (oscSol_eq h (π / 2)).1
    rw [h1, h0] at this
    simpa using this.symm
  funext t
  rw [(oscSol_eq h t).1, h0, hy]
  ring

/-! ### Forward and backward shooting -/

variable {E : Type*}

/-- HM, p. 855: the forward-shooting residual `fᵀ(x₀) − x_T`. -/
def shootResidual [AddGroup E] (f : E → E) (T : ℕ) (xT x₀ : E) : E := f^[T] x₀ - xT

/-- HM, p. 855: the initial value `x₀` meets the terminal condition iff the forward-shooting
residual is zero. -/
theorem shoot_residual_eq_zero_iff [AddGroup E] (f : E → E) (T : ℕ) (xT x₀ : E) :
    shootResidual f T xT x₀ = 0 ↔ f^[T] x₀ = xT := sub_eq_zero

/-- HM, p. 855: backward iteration `x_t = f⁻¹(x_{t+1})` from `x_T`: the path
`x_t = g^{T−t}(x_T)` (`g = f⁻¹`) solves `x_{t+1} = f(x_t)` for `t < T`. -/
theorem backward_path_solves (f g : E → E) (hfg : ∀ x, f (g x) = x) (T : ℕ) (xT : E) {t : ℕ}
    (ht : t < T) : f (g^[T - t] xT) = g^[T - (t + 1)] xT := by
  rw [show T - t = (T - (t + 1)) + 1 by omega, Function.iterate_succ_apply', hfg]

/-- The backward path ends at the terminal value. -/
theorem backward_path_terminal (g : E → E) (T : ℕ) (xT : E) : g^[T - T] xT = xT := by simp

/-- HM, p. 856: "backward iterations cannot start at the fixed point `x*` since
`x* = f⁻¹(x*)`": started at `x*` they stay there. -/
theorem backward_from_fixed (f g : E → E) (hgf : ∀ x, g (f x) = x) {xs : E} (hfix : f xs = xs)
    (t : ℕ) : g^[t] xs = xs := by
  have hg : g xs = xs := by
    have := hgf xs
    rwa [hfix] at this
  exact Function.iterate_fixed hg t

/-! ### Reverse shooting along the saddle path -/

/-- HM, p. 856: for a `2 × 2` saddle `A = MΛM⁻¹`, `Λ = diag(λ₁, λ₂)`, `|λ₁| < 1 ≤ |λ₂|`, with
`M⁻¹ = (tᵢⱼ)`, a perturbation `(dK, dC)` of the stationary point converges to zero under `A` iff
`t₂₁dK + t₂₂dC = 0`. -/
theorem saddle_2x2_tendsto_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : IsUnit M.det) (l1 l2 : ℝ)
    (h1 : |l1| < 1) (h2 : 1 ≤ |l2|) (dK dC : ℝ) :
    Tendsto (fun t : ℕ => ((M * diagonal ![l1, l2] * M⁻¹) ^ t) *ᵥ ![dK, dC]) atTop (𝓝 0) ↔
      M⁻¹ 1 0 * dK + M⁻¹ 1 1 * dC = 0 := by
  rw [diag_similar_tendsto_iff M hM]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro h
    exact h.2 h2
  · intro h
    exact ⟨fun h' => absurd h' (not_le.2 h1), fun _ => h⟩

/-- HM, p. 856: the tangent to the saddle path is `dC = −(t₂₁/t₂₂)dK`, when `t₂₂ ≠ 0`. -/
theorem saddle_slope (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : IsUnit M.det) (l1 l2 : ℝ)
    (h1 : |l1| < 1) (h2 : 1 ≤ |l2|) (ht : M⁻¹ 1 1 ≠ 0) (dK dC : ℝ) :
    Tendsto (fun t : ℕ => ((M * diagonal ![l1, l2] * M⁻¹) ^ t) *ᵥ ![dK, dC]) atTop (𝓝 0) ↔
      dC = -(M⁻¹ 1 0 / M⁻¹ 1 1) * dK := by
  rw [saddle_2x2_tendsto_iff M hM l1 l2 h1 h2]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

end HM.DifferenceEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Stationary stochastic processes

HM, §16.3.1 and §16.3.3, pp. 856–859, for a process `(Y_t)_{t ∈ ι}` on a probability space
`(Ω, μ)` (`ι = ℤ` in the book).

* `IsStrictlyStationary`: the joint law of `(Y_{t+j₁}, …, Y_{t+jₙ})` does not depend on `t`.
* `IsIID`: independent and identically distributed. **"Obviously, iid processes are
  stationary"** (`iid_isStrictlyStationary`): the joint law of a finite family of distinct
  dates is the product of the common marginal law, whatever the starting date.
* `IsCovStationary`: constant mean `µ` and autocovariances `γ_k = E(Y_t − µ)(Y_{t−k} − µ)`
  depending only on `k`. `IsStrictlyStationary` with finite second moments implies it
  (`covStationary_of_strictlyStationary`), so covariance stationarity is "less demanding";
  `γ_{−k} = γ_k` (`covStationary_gamma_neg`).
* §16.3.3: for a vector process, `Γ_k = E(Y_t − µ)(Y_{t−k} − µ)ᵀ` (`autocovMat`), and for a
  covariance-stationary vector process `Γ(k) = Γ(−k)ᵀ` (`gamma_neg_eq_transpose`).
-/

namespace HM.DifferenceEquations

open MeasureTheory ProbabilityTheory
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} {E : Type*} [MeasurableSpace E]

/-- HM, p. 857: the process is **(strictly) stationary**: the joint law of
`(Y_{t+j₁}, …, Y_{t+jₙ})` depends only on `(j₁, …, jₙ)`, not on `t`. -/
def IsStrictlyStationary [AddZeroClass ι] (μ : Measure Ω) (Y : ι → Ω → E) : Prop :=
  ∀ (n : ℕ) (j : Fin n → ι) (t : ι),
    μ.map (fun ω k => Y (t + j k) ω) = μ.map (fun ω k => Y (j k) ω)

/-- HM, p. 857: the process is **iid**: the `Y_t` are independent and share one law. -/
def IsIID (μ : Measure Ω) (Y : ι → Ω → E) : Prop :=
  iIndepFun Y μ ∧ ∀ s t, IdentDistrib (Y s) (Y t) μ μ

/-- HM, p. 857: **"iid processes are stationary"**. -/
theorem iid_isStrictlyStationary [AddCommGroup ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ι → Ω → E) (hY : ∀ t, Measurable (Y t)) (h : IsIID μ Y) :
    IsStrictlyStationary μ Y := by
  classical
  intro n j t
  set J : Finset ι := Finset.image j Finset.univ
  -- the family of distinct dates `s ∈ J`, shifted by `t`
  have hlaw : ∀ c : ι, μ.map (fun ω (s : J) => Y (c + s) ω) =
      Measure.pi (fun _ : J => μ.map (Y 0)) := by
    intro c
    have hind : iIndepFun (fun s : J => Y (c + s)) μ :=
      Kernel.iIndepFun.precomp (g := fun s : J => c + (s : ι))
        (fun a b hab => Subtype.ext (add_left_cancel hab)) h.1
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun s => (hY _).aemeasurable).1 hind]
    congr 1
    funext s
    exact (h.2 (c + s) 0).map_eq
  have hmem : ∀ k, j k ∈ J := fun k => Finset.mem_image_of_mem j (Finset.mem_univ k)
  set g : (J → E) → Fin n → E := fun z k => z ⟨j k, hmem k⟩
  have hg : Measurable g := measurable_pi_iff.2 fun k => measurable_pi_apply _
  have hZ : ∀ c : ι, Measurable fun ω (s : J) => Y (c + s) ω := fun c =>
    measurable_pi_iff.2 fun s => hY _
  have hcomp : ∀ c : ι, (fun ω k => Y (c + j k) ω) = g ∘ fun ω (s : J) => Y (c + s) ω :=
    fun c => rfl
  have h0 : (fun ω k => Y (j k) ω) = fun ω k => Y (0 + j k) ω := by simp
  rw [h0, hcomp, hcomp, ← Measure.map_map hg (hZ t), ← Measure.map_map hg (hZ 0), hlaw, hlaw]

/-- HM, p. 857: the process is **covariance stationary**: square integrable, with constant mean
`µ` and autocovariances `γ_k = E(Y_t − µ)(Y_{t−k} − µ)` depending only on `k`. -/
def IsCovStationary (μ : Measure Ω) (Y : ℤ → Ω → ℝ) (m : ℝ) (γ : ℤ → ℝ) : Prop :=
  (∀ t, MemLp (Y t) 2 μ) ∧ (∀ t, ∫ ω, Y t ω ∂μ = m) ∧
    ∀ t k, ∫ ω, (Y t ω - m) * (Y (t - k) ω - m) ∂μ = γ k

/-- The integral of a measurable function of `(Y_{t+j₁}, …, Y_{t+jₙ})` does not depend on `t`
for a strictly stationary process. -/
theorem integral_stationary {μ : Measure Ω} {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (h : IsStrictlyStationary μ Y) {n : ℕ} (j : Fin n → ℤ) (g : (Fin n → ℝ) → ℝ)
    (hg : Measurable g) (t : ℤ) :
    ∫ ω, g (fun k => Y (t + j k) ω) ∂μ = ∫ ω, g (fun k => Y (j k) ω) ∂μ := by
  have hm : ∀ c : ℤ, Measurable fun ω (k : Fin n) => Y (c + j k) ω := fun c =>
    measurable_pi_iff.2 fun k => hY _
  have h0 : (fun ω k => Y (j k) ω) = fun ω (k : Fin n) => Y (0 + j k) ω := by simp
  have e1 := integral_map (μ := μ) (hm t).aemeasurable hg.aestronglyMeasurable
  have e0 := integral_map (μ := μ) (hm 0).aemeasurable hg.aestronglyMeasurable
  have hst := h n j t
  rw [h0] at hst
  simp only [zero_add] at e0 hst
  rw [← e0, ← hst, e1]

/-- HM, p. 857: "a less demanding assumption than stationarity is covariance stationarity": a
strictly stationary process with finite second moments is covariance stationary, with
`µ = EY₀` and `γ_k = E(Y₀ − µ)(Y_{−k} − µ)`. -/
theorem covStationary_of_strictlyStationary {μ : Measure Ω} {Y : ℤ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (h : IsStrictlyStationary μ Y) (h2 : ∀ t, MemLp (Y t) 2 μ) :
    IsCovStationary μ Y (∫ ω, Y 0 ω ∂μ)
      (fun k => ∫ ω, (Y 0 ω - ∫ ω, Y 0 ω ∂μ) * (Y (-k) ω - ∫ ω, Y 0 ω ∂μ) ∂μ) := by
  set m := ∫ ω, Y 0 ω ∂μ
  refine ⟨h2, fun t => ?_, fun t k => ?_⟩
  · have := integral_stationary hY h (fun _ : Fin 1 => (0 : ℤ)) (fun v => v 0)
      (measurable_pi_apply 0) t
    simpa using this
  · have := integral_stationary hY h ![0, -k] (fun v => (v 0 - m) * (v 1 - m))
      (by fun_prop) t
    simpa [sub_eq_add_neg] using this

/-- HM, p. 857: for a covariance-stationary scalar process `γ_{−k} = γ_k`. -/
theorem covStationary_gamma_neg {μ : Measure Ω} {Y : ℤ → Ω → ℝ} {m : ℝ} {γ : ℤ → ℝ}
    (h : IsCovStationary μ Y m γ) (k : ℤ) : γ (-k) = γ k := by
  rw [← h.2.2 0 (-k), ← h.2.2 k k]
  simp only [sub_neg_eq_add, zero_add, sub_self]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

variable {n : Type*}

/-- HM, p. 859: the autocovariance matrix `Γ_k = E(Y_t − µ)(Y_{t−k} − µ)ᵀ` at date `t`. -/
noncomputable def autocovMat (μ : Measure Ω) (Y : ℤ → Ω → n → ℝ) (m : n → ℝ) (t k : ℤ) :
    Matrix n n ℝ :=
  fun i j => ∫ ω, (Y t ω i - m i) * (Y (t - k) ω j - m j) ∂μ

/-- HM, p. 859: a covariance-stationary vector process: constant mean `µ` and `Γ_k` independent
of `t`. -/
def IsCovStationaryVec (μ : Measure Ω) (Y : ℤ → Ω → n → ℝ) (m : n → ℝ)
    (Γ : ℤ → Matrix n n ℝ) : Prop :=
  (∀ t i, MemLp (fun ω => Y t ω i) 2 μ) ∧ (∀ t i, ∫ ω, Y t ω i ∂μ = m i) ∧
    ∀ t k, autocovMat μ Y m t k = Γ k

/-- HM, p. 859: **`Γ(k) = Γ(−k)ᵀ`** for a covariance-stationary vector process. -/
theorem gamma_neg_eq_transpose {μ : Measure Ω} {Y : ℤ → Ω → n → ℝ} {m : n → ℝ}
    {Γ : ℤ → Matrix n n ℝ} (h : IsCovStationaryVec μ Y m Γ) (k : ℤ) : Γ k = (Γ (-k))ᵀ := by
  ext i j
  rw [← h.2.2 k k, ← h.2.2 0 (-k)]
  simp only [autocovMat, Matrix.transpose_apply, sub_neg_eq_add, zero_add, sub_self]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

end HM.DifferenceEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sample moments and their consistency

HM, §16.3.1, (16.6)–(16.10), pp. 857–858. A time series is indexed `t = 0, …, T − 1` (the book's
`t = 1, …, T`).

* `sampleMean` (16.6), `sampleCov` (16.9) with `sampleAutocov` (16.7) as the case `x = y`,
  `sampleAutocorr` (16.8) and `sampleCorr` (16.10); `sampleAutocov_zero_nonneg`: `c₀ ≥ 0` (the
  sample variance).
* The book gives no definition of ergodicity. We use the standard one: the process is
  `Y_t = f(θᵗω)` for an ergodic measure-preserving `θ` (Miao, §4.1). Then, for square-integrable
  `f` and `h` (`X_t = h(θᵗω)`):
  - `sampleMean_consistent`: `ȳ → EY₀` almost surely (16.6);
  - `sampleCov_consistent`: `c^{xy}_k → E Y_k X₀ − EY₀ EX₀` a.s. (16.9), so
    `sampleAutocov_consistent`: `c_k → γ_k` (16.7), `sampleAutocorr_consistent`: `r_k → γ_k/γ₀`
    (16.8), and `sampleCorr_consistent` (16.10);
  - the processes are strictly stationary (`ergodic_process_stationary`).
* For an iid process the mean is consistent by the strong law of large numbers
  (`sampleMean_iid_consistent`).
-/

namespace HM.DifferenceEquations

open Filter Topology MeasureTheory ProbabilityTheory Finset

/-- HM, (16.6), p. 857: the time-series mean `ȳ = (1/T)Σ_t y_t`. -/
noncomputable def sampleMean (y : ℕ → ℝ) (T : ℕ) : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ range T, y t

/-- HM, (16.9), p. 858: the sample covariance at lag `k`,
`c^{xy}_k = (1/T)Σ_{t=k+1}^T (y_t − ȳ)(x_{t−k} − x̄)`. -/
noncomputable def sampleCov (y x : ℕ → ℝ) (T k : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Ico k T, (y t - sampleMean y T) * (x (t - k) - sampleMean x T)

/-- HM, (16.7), p. 857: the sample autocovariance
`c_k = (1/T)Σ_{t=k+1}^T (y_t − ȳ)(y_{t−k} − ȳ)`. -/
noncomputable def sampleAutocov (y : ℕ → ℝ) (T k : ℕ) : ℝ := sampleCov y y T k

/-- HM, (16.8), p. 857: the sample autocorrelation `r_k = c_k / c₀`. -/
noncomputable def sampleAutocorr (y : ℕ → ℝ) (T k : ℕ) : ℝ :=
  sampleAutocov y T k / sampleAutocov y T 0

/-- HM, (16.10), p. 858: the sample correlation `r^{xy}_k = c^{xy}_k / √(c^x₀ c^y₀)`. -/
noncomputable def sampleCorr (y x : ℕ → ℝ) (T k : ℕ) : ℝ :=
  sampleCov y x T k / Real.sqrt (sampleAutocov x T 0 * sampleAutocov y T 0)

/-- HM, p. 857: `c₀` is the sample variance `(1/T)Σ(y_t − ȳ)² ≥ 0`. -/
theorem sampleAutocov_zero_nonneg (y : ℕ → ℝ) (T : ℕ) : 0 ≤ sampleAutocov y T 0 := by
  unfold sampleAutocov sampleCov
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg T)) (sum_nonneg fun t _ => ?_)
  rw [Nat.sub_zero]
  exact mul_self_nonneg _

/-! ### Averages -/

/-- Dropping the last `k` terms does not change the limit of a Cesàro mean. -/
theorem cesaro_drop_last {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, a n) atTop (𝓝 L)) (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range (N - k), a n) atTop (𝓝 L) := by
  have h1 := h.comp (tendsto_sub_atTop_nat k)
  have h2 : Tendsto (fun N : ℕ => ((N - k : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have : Tendsto (fun N : ℕ => (1 : ℝ) - k * (N : ℝ)⁻¹) atTop (𝓝 (1 - k * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        |>.const_mul _)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_sub (by omega)]
    field_simp
  have := h2.mul h1
  rw [one_mul] at this
  refine this.congr fun N => ?_
  simp only [Function.comp_apply]
  by_cases hNk : N - k = 0
  · simp [hNk]
  · have : ((N - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hNk
    field_simp

/-- Dropping the first `k` terms does not change the limit of a Cesàro mean. -/
theorem cesaro_drop_first {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, a n) atTop (𝓝 L)) (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Ico k N, a n) atTop (𝓝 L) := by
  have h0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range k, a n) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (∑ n ∈ range k, a n)
  have := h.sub h0
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  rw [← mul_sub, sum_Ico_eq_sub _ hN]

/-! ### Ergodic processes -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → Ω}

/-- HM, (16.6), p. 857, **consistency of the time-series mean**: for an ergodic process
`Y_t = f(θᵗω)` with `E|f| < ∞`, `ȳ → EY₀` almost surely. -/
theorem sampleMean_consistent (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f : Ω → ℝ} (hfm : Measurable f)
    (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleMean (fun t => f (θ^[t] ω)) T) atTop (𝓝 (∫ ω, f ω ∂μ)) :=
  Miao.ErgodicTheory.theorem_4_1_1_ergodic hθ herg hfm hf

/-- HM, (16.9), p. 858, **consistency of the sample covariance**: for ergodic processes
`Y_t = f(θᵗω)`, `X_t = h(θᵗω)` with `f, h ∈ L²`, `c^{xy}_k → E Y_kX₀ − EY₀EX₀`, the covariance
between `Y_t` and `X_{t−k}`, almost surely. -/
theorem sampleCov_consistent (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f h : Ω → ℝ} (hfm : Measurable f)
    (hhm : Measurable h) (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) (k : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleCov (fun t => f (θ^[t] ω)) (fun t => h (θ^[t] ω)) T k)
      atTop (𝓝 (∫ ω, f (θ^[k] ω) * h ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, h ω ∂μ)) := by
  have hθk := hθ.iterate k
  set g : Ω → ℝ := fun ω => f (θ^[k] ω) * h ω
  have hgm : Measurable g := (hfm.comp hθk.measurable).mul hhm
  have hgi : Integrable g μ := (hf.comp_measurePreserving hθk).integrable_mul hh
  have hfi := hf.integrable one_le_two
  have hhi := hh.integrable one_le_two
  filter_upwards [sampleMean_consistent hθ herg hfm hfi, sampleMean_consistent hθ herg hhm hhi,
    Miao.ErgodicTheory.theorem_4_1_1_ergodic hθ herg hgm hgi] with ω hyf hxh hgo
  set y : ℕ → ℝ := fun t => f (θ^[t] ω)
  set x : ℕ → ℝ := fun t => h (θ^[t] ω)
  -- the four averages
  have hA : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Ico k T, y t * x (t - k)) atTop
      (𝓝 (∫ ω, g ω ∂μ)) := by
    refine (cesaro_drop_last hgo k).congr fun T => ?_
    congr 1
    rw [sum_Ico_eq_sum_range]
    refine sum_congr rfl fun s _ => ?_
    simp only [y, x, g, Nat.add_sub_cancel_left]
    rw [Function.iterate_add_apply]
  have hB : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Ico k T, y t) atTop
      (𝓝 (∫ ω, f ω ∂μ)) := cesaro_drop_first hyf k
  have hC : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Ico k T, x (t - k)) atTop
      (𝓝 (∫ ω, h ω ∂μ)) := by
    refine (cesaro_drop_last hxh k).congr fun T => ?_
    congr 1
    rw [sum_Ico_eq_sum_range]
    refine sum_congr rfl fun s _ => ?_
    simp only [x, Nat.add_sub_cancel_left]
  have hD : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ _t ∈ Ico k T, (1 : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ _n ∈ range N, (1 : ℝ)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by positivity
      simp [this]
    exact cesaro_drop_first h1 k
  have hlim := ((hA.sub (hxh.mul hB)).sub (hyf.mul hC)).add ((hyf.mul hxh).mul hD)
  have hval : ∫ ω, g ω ∂μ - (∫ ω, h ω ∂μ) * (∫ ω, f ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, h ω ∂μ) +
      (∫ ω, f ω ∂μ) * (∫ ω, h ω ∂μ) * 1 = ∫ ω, g ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, h ω ∂μ := by ring
  rw [hval] at hlim
  refine hlim.congr fun T => ?_
  simp only [sampleCov]
  have : ∀ t ∈ Ico k T, (y t - sampleMean y T) * (x (t - k) - sampleMean x T) =
      y t * x (t - k) - sampleMean x T * y t - sampleMean y T * x (t - k) +
        sampleMean y T * sampleMean x T * 1 := fun t _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum]
  simp only [sampleMean]
  ring

/-- HM, (16.7), p. 857, **consistency of the sample autocovariance**: `c_k → γ_k =
EY_kY₀ − (EY₀)²` almost surely, for an ergodic `Y_t = f(θᵗω)` with `f ∈ L²`. -/
theorem sampleAutocov_consistent (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f : Ω → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 μ) (k : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleAutocov (fun t => f (θ^[t] ω)) T k)
      atTop (𝓝 (∫ ω, f (θ^[k] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ)) :=
  sampleCov_consistent hθ herg hfm hfm hf hf k

/-- HM, (16.8), p. 857: the sample autocorrelation is consistent, `r_k → γ_k/γ₀`, when
`γ₀ ≠ 0`. -/
theorem sampleAutocorr_consistent (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f : Ω → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 μ) (k : ℕ)
    (h0 : ∫ ω, f (θ^[0] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleAutocorr (fun t => f (θ^[t] ω)) T k) atTop
      (𝓝 ((∫ ω, f (θ^[k] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ) /
        (∫ ω, f (θ^[0] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ))) := by
  filter_upwards [sampleAutocov_consistent hθ herg hfm hf k,
    sampleAutocov_consistent hθ herg hfm hf 0] with ω hk h0'
  exact hk.div h0' h0

/-- HM, (16.10), p. 858: the sample correlation is consistent, `r^{xy}_k → γ^{xy}_k/√(γ^x₀γ^y₀)`,
when `γ^x₀γ^y₀ ≠ 0`. -/
theorem sampleCorr_consistent (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f h : Ω → ℝ} (hfm : Measurable f)
    (hhm : Measurable h) (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) (k : ℕ)
    (h0 : Real.sqrt ((∫ ω, h (θ^[0] ω) * h ω ∂μ - (∫ ω, h ω ∂μ) * ∫ ω, h ω ∂μ) *
      (∫ ω, f (θ^[0] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ)) ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleCorr (fun t => f (θ^[t] ω)) (fun t => h (θ^[t] ω)) T k)
      atTop (𝓝 ((∫ ω, f (θ^[k] ω) * h ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, h ω ∂μ) /
        Real.sqrt ((∫ ω, h (θ^[0] ω) * h ω ∂μ - (∫ ω, h ω ∂μ) * ∫ ω, h ω ∂μ) *
          (∫ ω, f (θ^[0] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ)))) := by
  filter_upwards [sampleCov_consistent hθ herg hfm hhm hf hh k,
    sampleAutocov_consistent hθ herg hhm hh 0, sampleAutocov_consistent hθ herg hfm hf 0]
    with ω hk hx hy
  exact hk.div (hx.mul hy).sqrt h0

omit [IsProbabilityMeasure μ] in
/-- The ergodic processes `Y_t = f(θᵗω)` are strictly stationary: the law of
`(Y_{t+j₁}, …, Y_{t+jₙ})` equals that of `(Y_{j₁}, …, Y_{jₙ})`. -/
theorem ergodic_process_stationary (hθ : MeasurePreserving θ μ μ) {E : Type*}
    [MeasurableSpace E] {f : Ω → E} (hfm : Measurable f) {n : ℕ} (j : Fin n → ℕ) (t : ℕ) :
    μ.map (fun ω k => f (θ^[t + j k] ω)) = μ.map (fun ω k => f (θ^[j k] ω)) := by
  have hg : Measurable fun ω (k : Fin n) => f (θ^[j k] ω) :=
    measurable_pi_iff.2 fun k => hfm.comp (hθ.iterate (j k)).measurable
  have : (fun ω k => f (θ^[t + j k] ω)) = (fun ω k => f (θ^[j k] ω)) ∘ θ^[t] := by
    funext ω k
    rw [Function.comp_apply, add_comm, Function.iterate_add_apply]
  rw [this, ← Measure.map_map hg (hθ.iterate t).measurable, (hθ.iterate t).map_eq]

omit [IsProbabilityMeasure μ] in
/-- HM, p. 857: for an iid process with `E|Y₀| < ∞` the time-series mean is consistent (the
strong law of large numbers). -/
theorem sampleMean_iid_consistent {Y : ℕ → Ω → ℝ} (hint : Integrable (Y 0) μ)
    (hindep : Pairwise fun i j => IndepFun (Y i) (Y j) μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleMean (fun t => Y t ω) T) atTop (𝓝 (∫ ω, Y 0 ω ∂μ)) := by
  filter_upwards [strong_law_ae Y hint hindep hident] with ω hω
  simpa [sampleMean, smul_eq_mul] using hω

end HM.DifferenceEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Markov chains and their ergodic distribution

HM, §16.4.2, pp. 860–863, for a chain on a finite state space `S` with transition matrix `P`
(nonnegative, unit row sums: Mathlib's `rowStochastic`).

* Conditional moments (p. 861): `condMean`, `condVar`, and `condVar_eq`
  (`var = Σ pᵢⱼyⱼ² − (pᵢ′y)²`).
* **(16.14)**: `π′_t = π′₀Pᵗ` (`eq_16_14`), a distribution for every `t` (`eq_16_14_dist`).
* **(16.15)**: `π′ = π′P ⇔ (I − P′)π = 0` (`eq_16_15`), i.e. `π` is an eigenvector of `P′` for
  the eigenvalue one.
* **Existence, uniqueness, convergence** (p. 861): if `Pᵏ > 0` for some `k ≥ 1`, there is a
  unique stationary distribution, it is strictly positive, and `π′₀Pᵗ → π′` for every initial
  distribution (`markov_ergodic`, via Miao's Theorem 3.1.3); moreover every signed solution of
  `v′ = v′P` is a multiple of `π` (`stationary_signed_unique`).
* **The linear system** (p. 863): replace the column `l` of `P − I` by ones (`statSystem`);
  `π′M = e_l′` iff `π′ = π′P` and `Σπᵢ = 1` (`statSystem_iff`); under `Pᵏ > 0`, `M` is
  invertible (`statSystem_isUnit`) and `π′ = e_l′M⁻¹` (`statSystem_solution`); and
  `rank(I − P′) = n − 1` (`rank_one_sub_transpose`).
* **Corrections.** "`I − P′` has rank `n − 1` (given that `P′` has rank `n`)": the rank of `P` is
  irrelevant; `P = I` has rank `n`, yet `I − P′ = 0` and the system matrix is singular
  (`rank_printed_counterexample`). "`π` is an eigenvector to the eigenvalue one of `−P′`": it is
  an eigenvector of `P′` (for `−P′` the eigenvalue is `−1`, `eigvec_neg_transpose`). "Reach each
  state `j` in at least `k` steps" must be "in exactly `k` steps" (`Pᵏ > 0`): with a `k` that may
  depend on `(i, j)` the distribution need not converge (`reach_counterexample`).
* Examples: the matrix `[0 1; 0.9 0.1]` has `P² = [0.9 0.1; 0.09 0.91] > 0`
  (`example_P_sq`, `example_P_sq_pos`); the two-state chain `[1 − a, a; b, 1 − b]` has
  stationary distribution `(b, a)/(a + b)` (`twoState_stationary`) and the closed form
  `π_{t,1} = π₁ + (π_{0,1} − π₁)(1 − a − b)ᵗ` (`twoState_iterate`); for the employment chain
  `π_u = 0.0435/0.5435 ∈ (0.08003, 0.08004)` (`employment_stationary`) and every entry of
  Table 16.1 is the iterate rounded to six decimals (`table_16_1_u`, `table_16_1_e`).
-/

namespace HM.DifferenceEquations

open Filter Topology Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- HM, p. 861: the conditional expectation `E(Y_{t+1} | Y_t = yᵢ) = Σⱼ pᵢⱼyⱼ`. -/
def condMean (P : Matrix S S ℝ) (y : S → ℝ) (i : S) : ℝ := ∑ j, P i j * y j

/-- HM, p. 861: the conditional variance `var(Y_{t+1} | Y_t = yᵢ) = Σⱼ pᵢⱼ(yⱼ − pᵢ′y)²`. -/
def condVar (P : Matrix S S ℝ) (y : S → ℝ) (i : S) : ℝ :=
  ∑ j, P i j * (y j - condMean P y i) ^ 2

/-- The conditional variance is `Σⱼ pᵢⱼyⱼ² − (pᵢ′y)²` for a stochastic row. -/
theorem condVar_eq (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (y : S → ℝ) (i : S) :
    condVar P y i = ∑ j, P i j * y j ^ 2 - condMean P y i ^ 2 := by
  have h1 := sum_row_of_mem_rowStochastic hP i
  unfold condVar
  have : ∀ j, P i j * (y j - condMean P y i) ^ 2 =
      P i j * y j ^ 2 - 2 * condMean P y i * (P i j * y j) + condMean P y i ^ 2 * P i j :=
    fun j => by ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1]
  unfold condMean
  ring

/-- HM, (16.14), p. 861: `π′_{t+1} = π′_tP` gives `π′_t = π′₀Pᵗ`. -/
theorem eq_16_14 (P : Matrix S S ℝ) (π : ℕ → S → ℝ) (h : ∀ t, π (t + 1) = π t ᵥ* P) (t : ℕ) :
    π t = π 0 ᵥ* (P ^ t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [h t, ih, vecMul_vecMul, pow_succ]

/-- HM, (16.14): each `π′₀Pᵗ` is a probability distribution. -/
theorem eq_16_14_dist (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (π₀ : S → ℝ)
    (h0 : ∀ i, 0 ≤ π₀ i) (h1 : ∑ i, π₀ i = 1) (t : ℕ) :
    (∀ j, 0 ≤ (π₀ ᵥ* (P ^ t)) j) ∧ ∑ j, (π₀ ᵥ* (P ^ t)) j = 1 := by
  have hPt := Miao.MarkovProcesses.mc_pow_mem hP t
  refine ⟨fun j => sum_nonneg fun i _ => mul_nonneg (h0 i) (nonneg_of_mem_rowStochastic hPt),
    ?_⟩
  simp only [vecMul, dotProduct]
  rw [sum_comm]
  simp only [← mul_sum, sum_row_of_mem_rowStochastic hPt, mul_one, h1]

/-- HM, (16.15), p. 861: `π′ = π′P ⇔ (I − P′)π = 0`. -/
theorem eq_16_15 (P : Matrix S S ℝ) (π : S → ℝ) : π ᵥ* P = π ↔ (1 - Pᵀ) *ᵥ π = 0 := by
  rw [sub_mulVec, one_mulVec, mulVec_transpose, sub_eq_zero, eq_comm]

omit [DecidableEq S] in
/-- HM, p. 863: `π` is an eigenvector of `P′` for the eigenvalue one. -/
theorem stationary_iff_eigvec (P : Matrix S S ℝ) (π : S → ℝ) : π ᵥ* P = π ↔ Pᵀ *ᵥ π = π := by
  rw [mulVec_transpose]

omit [DecidableEq S] in
/-- HM, p. 863, **correction**: for `−P′` (as printed) a stationary `π ≠ 0` is an eigenvector for
the eigenvalue `−1`, not one. -/
theorem eigvec_neg_transpose (P : Matrix S S ℝ) (π : S → ℝ) (hπ : π ᵥ* P = π) (h0 : π ≠ 0) :
    (-Pᵀ) *ᵥ π = (-1 : ℝ) • π ∧ (-Pᵀ) *ᵥ π ≠ π := by
  have h : (-Pᵀ) *ᵥ π = -π := by rw [neg_mulVec, mulVec_transpose, hπ]
  refine ⟨by rw [h, neg_one_smul], fun h' => h0 ?_⟩
  rw [h] at h'
  have : (2 : ℝ) • π = 0 := by rw [two_smul]; nth_rewrite 1 [← h']; exact neg_add_cancel π
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- A signed vector with `v′ = v′P` satisfies `v′ = v′Pᵗ`. -/
theorem vecMul_pow_of_stationary (P : Matrix S S ℝ) (v : S → ℝ) (hv : v ᵥ* P = v) (t : ℕ) :
    v ᵥ* (P ^ t) = v := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ← vecMul_vecMul, ih, hv]

/-- HM, p. 861 (Ljungqvist–Sargent, Theorems 2.2.1–2.2.2): **if `Pᵏ > 0` for some `k ≥ 1`, the
chain has a unique stationary distribution `π`, every `πⱼ > 0`, and `π′₀Pᵗ → π′` for every
initial distribution `π₀`.** -/
theorem markov_ergodic [Nonempty S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hk : ∃ k, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) :
    ∃ π : S → ℝ, Miao.MarkovProcesses.mc_IsStationary P π ∧ (∀ j, 0 < π j) ∧
      (∀ ν, Miao.MarkovProcesses.mc_IsStationary P ν → ν = π) ∧
      ∀ π₀ : S → ℝ, ∑ i, π₀ i = 1 → Tendsto (fun t : ℕ => π₀ ᵥ* (P ^ t)) atTop (𝓝 π) := by
  obtain ⟨π, hst, hpos, hlim, huniq⟩ := Miao.MarkovProcesses.theorem_3_1_3 hP hk
  refine ⟨π, hst, hpos, huniq, fun π₀ h1 => ?_⟩
  rw [tendsto_pi_nhds]
  intro j
  have := tendsto_finsetSum univ fun i _ => (hlim i j).const_mul (π₀ i)
  rw [← sum_mul, h1, one_mul] at this
  exact this

/-- HM, p. 863: under `Pᵏ > 0`, every signed solution of `v′ = v′P` is `(Σvᵢ)π`. -/
theorem stationary_signed_unique [Nonempty S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hk : ∃ k, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) (π : S → ℝ)
    (hπ : Miao.MarkovProcesses.mc_IsStationary P π) (v : S → ℝ) (hv : v ᵥ* P = v) :
    v = (∑ i, v i) • π := by
  obtain ⟨π', hst, -, hlim, huniq⟩ := Miao.MarkovProcesses.theorem_3_1_3 hP hk
  have hππ : π = π' := huniq π hπ
  subst hππ
  funext j
  have hconst : ∀ t : ℕ, (v ᵥ* (P ^ t)) j = v j := fun t => by
    rw [vecMul_pow_of_stationary P v hv t]
  have := tendsto_finsetSum univ fun i _ => (hlim i j).const_mul (v i)
  have h2 : Tendsto (fun t : ℕ => (v ᵥ* (P ^ t)) j) atTop (𝓝 ((∑ i, v i) * π j)) := by
    rw [sum_mul]; exact this
  simp only [hconst] at h2
  rw [Pi.smul_apply, smul_eq_mul]
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-! ### The linear system for `π` -/

/-- HM, p. 863: the matrix of the linear system for `π`: `P − I` with its column `l` replaced by
ones (the book takes `l = n`). -/
def statSystem (P : Matrix S S ℝ) (l : S) : Matrix S S ℝ :=
  fun i j => if j = l then 1 else P i j - (1 : Matrix S S ℝ) i j

/-- The entries of `v′M`. -/
theorem vecMul_statSystem (P : Matrix S S ℝ) (l : S) (v : S → ℝ) (j : S) :
    (v ᵥ* statSystem P l) j = if j = l then ∑ i, v i else (v ᵥ* P) j - v j := by
  simp only [vecMul, dotProduct, statSystem]
  split_ifs with hj
  · simp
  · simp only [mul_sub, sum_sub_distrib, one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq']
    simp

/-- The entries of `v′P` sum to `Σvᵢ` for a stochastic `P`. -/
theorem sum_vecMul_stoch (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (v : S → ℝ) :
    ∑ j, (v ᵥ* P) j = ∑ i, v i := by
  simp only [vecMul, dotProduct]
  rw [sum_comm]
  simp only [← mul_sum, sum_row_of_mem_rowStochastic hP, mul_one]

/-- `v′M = 0` (or `e_l′`) forces `v′ = v′P`: the column `l` of `v′(P − I)` is recovered from
the other columns and the row sums. -/
theorem stationary_of_statSystem (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (l : S)
    (v : S → ℝ) (c : ℝ) (h : v ᵥ* statSystem P l = Pi.single l c) :
    v ᵥ* P = v ∧ ∑ i, v i = c := by
  have hj : ∀ j, j ≠ l → (v ᵥ* P) j = v j := fun j hjl => by
    have := congrFun h j
    simp only [vecMul_statSystem, hjl, Pi.single_apply, ↓reduceIte] at this
    linarith
  have hl : ∑ i, v i = c := by
    have := congrFun h l
    simpa only [vecMul_statSystem, ↓reduceIte, Pi.single_eq_same] using this
  refine ⟨funext fun j => ?_, hl⟩
  by_cases hjl : j = l
  · rw [hjl]
    have hs := sum_vecMul_stoch P hP v
    rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase _ _ (mem_univ l)] at hs
    have hrest : ∑ x ∈ univ.erase l, (v ᵥ* P) x = ∑ x ∈ univ.erase l, v x :=
      sum_congr rfl fun x hx => hj x (ne_of_mem_erase hx)
    linarith
  · exact hj j hjl

/-- HM, p. 863: **`π′M = (0, …, 0, 1)` iff `π′ = π′P` and `Σπᵢ = 1`.** -/
theorem statSystem_iff (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) (l : S) (π : S → ℝ) :
    π ᵥ* statSystem P l = Pi.single l 1 ↔ π ᵥ* P = π ∧ ∑ i, π i = 1 := by
  refine ⟨stationary_of_statSystem P hP l π 1, fun ⟨hst, h1⟩ => funext fun j => ?_⟩
  rw [vecMul_statSystem, Pi.single_apply]
  split_ifs with hj
  · exact h1
  · rw [hst, sub_self]

/-- HM, p. 863: under `Pᵏ > 0` the system matrix is invertible. -/
theorem statSystem_isUnit [Nonempty S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hk : ∃ k, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) (l : S) : IsUnit (statSystem P l) := by
  obtain ⟨π, hst, -, -, -⟩ := Miao.MarkovProcesses.theorem_3_1_3 hP hk
  refine vecMul_injective_iff_isUnit.1 fun v w hvw => ?_
  have hvw' : v ᵥ* statSystem P l = w ᵥ* statSystem P l := hvw
  have h0 : (v - w) ᵥ* statSystem P l = Pi.single l 0 := by
    rw [sub_vecMul, hvw', sub_self, Pi.single_zero]
  obtain ⟨hs, hsum⟩ := stationary_of_statSystem P hP l (v - w) 0 h0
  have := stationary_signed_unique P hP hk π hst (v - w) hs
  rw [hsum, zero_smul] at this
  exact sub_eq_zero.1 this

/-- HM, p. 863: under `Pᵏ > 0` the stationary distribution is `π′ = e_l′M⁻¹`. -/
theorem statSystem_solution [Nonempty S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hk : ∃ k, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) (l : S) (π : S → ℝ)
    (hπ : Miao.MarkovProcesses.mc_IsStationary P π) :
    π = Pi.single l 1 ᵥ* (statSystem P l)⁻¹ := by
  have hu := statSystem_isUnit P hP hk l
  have h := (statSystem_iff P hP l π).2 ⟨hπ.2.2, hπ.2.1⟩
  rw [← h, vecMul_vecMul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), vecMul_one]

/-- HM, p. 863 (corrected): under `Pᵏ > 0`, `rank(I − P′) = n − 1`, because the solutions of
`(I − P′)π = 0` form the line spanned by the stationary distribution. -/
theorem rank_one_sub_transpose [Nonempty S] (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hk : ∃ k, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) :
    (1 - Pᵀ).rank = Fintype.card S - 1 := by
  obtain ⟨π, hst, -, -, -⟩ := Miao.MarkovProcesses.theorem_3_1_3 hP hk
  have hπ0 : π ≠ 0 := fun h => by
    have := hst.2.1
    simp [h] at this
  have hker : LinearMap.ker (1 - Pᵀ).mulVecLin = Submodule.span ℝ {π} := by
    refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · rw [LinearMap.mem_ker, mulVecLin_apply, ← eq_16_15] at hv
      rw [stationary_signed_unique P hP hk π hst v hv]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self π)
    · rw [LinearMap.mem_ker, mulVecLin_apply, ← eq_16_15]
      exact hst.2.2
  have hrn := LinearMap.finrank_range_add_finrank_ker (1 - Pᵀ).mulVecLin
  rw [hker, finrank_span_singleton hπ0, Module.finrank_fintype_fun_eq_card] at hrn
  unfold Matrix.rank
  omega

/-- HM, p. 863, **counterexample**: "`I − P′` has rank `n − 1` (given that `P′` has rank `n`)".
For `P = I` (`n = 2`), `P` has rank `2`, but `I − P′ = 0` has rank `0`, the system matrix is
singular, and both unit vectors are stationary distributions. -/
theorem rank_printed_counterexample :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 ∧
      (1 - (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).rank = 0 ∧
      (statSystem (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).det = 0 ∧
      Pi.single 0 1 ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ) = Pi.single 0 1 ∧
      Pi.single 1 1 ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ) = Pi.single 1 1 := by
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  rw [det_fin_two]
  simp [statSystem]

/-- HM, p. 861, **counterexample** to "reach each state `j` in at least `k` steps": for the swap
`[0 1; 1 0]` every state is reached from every state in some number of steps, but `p⁽ᵗ⁾₀₀`
alternates and does not converge (Miao's Theorem 3.1.3 counterexample). -/
theorem reach_counterexample :
    (∀ i j, ∃ k, 0 < k ∧ 0 < (Miao.MarkovProcesses.mc_swap ^ k) i j) ∧
      ¬ (∃ L, Tendsto (fun t => (Miao.MarkovProcesses.mc_swap ^ t) 0 0) atTop (𝓝 L)) :=
  ⟨Miao.MarkovProcesses.theorem_3_1_3_counterexample.1,
    Miao.MarkovProcesses.theorem_3_1_3_counterexample.2.1⟩

/-! ### Examples -/

/-- HM, p. 861: the example `P = [0 1; 0.9 0.1]`. -/
noncomputable def exampleP : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 9 / 10, 1 / 10]

/-- HM, p. 861: `P² = [0.90 0.10; 0.09 0.91]`. -/
theorem example_P_sq : exampleP ^ 2 = !![9 / 10, 1 / 10; 9 / 100, 91 / 100] := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [exampleP, mul_apply, Fin.sum_univ_two]

/-- HM, p. 861: `P` has a zero entry but `P² > 0`, so the theorem applies with `k = 2`. -/
theorem example_P_sq_pos : exampleP 0 0 = 0 ∧ ∀ i j, 0 < (exampleP ^ 2) i j := by
  refine ⟨by simp [exampleP], fun i j => ?_⟩
  rw [example_P_sq]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The two-state chain `[1 − a, a; b, 1 − b]`. -/
noncomputable def twoState (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - a, a; b, 1 - b]

/-- The two-state chain is stationary at `(b, a)/(a + b)`. -/
theorem twoState_stationary {a b : ℝ} (hab : a + b ≠ 0) :
    ![b / (a + b), a / (a + b)] ᵥ* twoState a b = ![b / (a + b), a / (a + b)] := by
  ext j
  fin_cases j <;> simp [twoState, vecMul, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- HM, Table 16.1, p. 862: iterating (16.14) for the two-state chain,
`π_{t,1} = π₁ + (π_{0,1} − π₁)(1 − a − b)ᵗ` with `π₁ = b/(a + b)`, for any initial distribution
`(p, 1 − p)`. -/
theorem twoState_iterate {a b : ℝ} (hab : a + b ≠ 0) (p : ℝ) (t : ℕ) :
    ![p, 1 - p] ᵥ* (twoState a b ^ t) =
      ![b / (a + b) + (p - b / (a + b)) * (1 - a - b) ^ t,
        a / (a + b) - (p - b / (a + b)) * (1 - a - b) ^ t] := by
  induction t with
  | zero =>
    ext j
    fin_cases j
    · simp
    · simp
      field_simp
      ring
  | succ t ih =>
    rw [pow_succ, ← vecMul_vecMul, ih]
    ext j
    fin_cases j <;> simp [twoState, vecMul, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- HM, p. 862: the employment chain `P = [0.5 0.5; 0.0435 0.9565]` (states `u`, `e`) has the
stationary distribution `π_u = 0.0435/0.5435 ∈ (0.08003, 0.08004)`, `π_e = 1 − π_u`. -/
theorem employment_stationary :
    ![87 / 1087, 1000 / 1087] ᵥ* twoState (1 / 2) (435 / 10000) = ![87 / 1087, 1000 / 1087] ∧
      twoState (1 / 2) (435 / 10000) = !![5000 / 10000, 5000 / 10000; 435 / 10000, 9565 / 10000]
      ∧ (0.08003 : ℝ) < 87 / 1087 ∧ (87 / 1087 : ℝ) < 0.08004 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · have := twoState_stationary (a := 1 / 2) (b := 435 / 10000) (by norm_num)
    norm_num at this ⊢
    exact this
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [twoState]

/-- The `u`-probability after `t` iterations from `(0.5, 0.5)` for the employment chain. -/
noncomputable def employmentU (t : ℕ) : ℝ :=
  (![1 / 2, 1 - 1 / 2] ᵥ* (twoState (1 / 2) (435 / 10000) ^ t)) 0

/-- The closed form of `employmentU`. -/
theorem employmentU_eq (t : ℕ) :
    employmentU t = 87 / 1087 + (1 / 2 - 87 / 1087) * (9130 / 20000) ^ t := by
  unfold employmentU
  rw [twoState_iterate (by norm_num)]
  norm_num

/-- HM, Table 16.1, p. 862, column `π_u`: the printed values are the iterates rounded to six
decimals (iterations 1–5, 10, 20). -/
theorem table_16_1_u :
    |employmentU 1 - 0.271750| ≤ 5e-7 ∧ |employmentU 2 - 0.167554| ≤ 5e-7 ∧
      |employmentU 3 - 0.119988| ≤ 5e-7 ∧ |employmentU 4 - 0.098275| ≤ 5e-7 ∧
      |employmentU 5 - 0.088362| ≤ 5e-7 ∧ |employmentU 10 - 0.080202| ≤ 5e-7 ∧
      |employmentU 20 - 0.080037| ≤ 5e-7 := by
  simp only [employmentU_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- HM, Table 16.1, column `π_e = 1 − π_u` (the iterates are distributions). -/
theorem table_16_1_e :
    |(1 - employmentU 1) - 0.728250| ≤ 5e-7 ∧ |(1 - employmentU 2) - 0.832446| ≤ 5e-7 ∧
      |(1 - employmentU 3) - 0.880012| ≤ 5e-7 ∧ |(1 - employmentU 4) - 0.901725| ≤ 5e-7 ∧
      |(1 - employmentU 5) - 0.911638| ≤ 5e-7 ∧ |(1 - employmentU 10) - 0.919798| ≤ 5e-7 ∧
      |(1 - employmentU 20) - 0.919963| ≤ 5e-7 := by
  simp only [employmentU_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

end HM.DifferenceEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Markov-chain approximations of the AR(1) process: Tauchen and Rouwenhorst

HM, §16.4.2, Algorithms 16.4.1 and 16.4.2, pp. 864–866, for `Y_{t+1} = ρY_t + ε_t`,
`ε ~ N(0, σ²)`, `|ρ| < 1`, `σ_Y = σ/√(1 − ρ²)` (16.16). Grid points are indexed `0, …, n − 1`.

**Tauchen (Algorithm 16.4.1).** `hmTauchen` instantiates Sargent–Stachurski's Tauchen chain
(`SargentStachurski.MarkovDynamics.Tauchen`) with the book's grid `y₁ = −λσ_Y`,
`step = −2y₁/(n − 1)` and `F(x) = Φ(x/σ)`, `Φ` the standard normal distribution function.
* The grid runs from `−λσ_Y` to `λσ_Y` and is symmetric (`algorithm_16_4_1_grid`).
* The transition probabilities are Step 2's formulas (`algorithm_16_4_1_first`,
  `algorithm_16_4_1_mid`), with `p_in = 1 − Σ_{j<n} p_ij` (`algorithm_16_4_1_last`).
* `P` is a Markov matrix (`algorithm_16_4_1_markov`) and, for `ρ ≥ 0`, monotone
  (`algorithm_16_4_1_monotone`).

**Rouwenhorst (Algorithm 16.4.2).** `hmRouwenhorst p q` is Step 2's recursion with general
`p, q`; for `p = q` it is AKMM's corrected recursion (`hmRouwenhorst_eq`). With `n + 1` states,
`p = (1 + ρ)/2` and the grid on `√n[−σ_Y, σ_Y]` (the text before the algorithm):
* rows are distributions, the invariant law is binomial with mean `0` and variance `σ_Y²`, the
  conditional mean is `ρyᵢ`, the first autocovariance is `ρσ_Y²` (`algorithm_16_4_2_matches`,
  for every `ρ ∈ (−1, 1)`, extending AKMM's `ρ ≥ 0`), and the conditional variance is `σ²` in
  every state (`algorithm_16_4_2_cond_var`): Kopecky and Suen's claim that the method matches
  the conditional and unconditional mean and variance.
* **Correction.** Step 1 prints `y₁ = −σ/√(1 − ρ²) = −σ_Y`, dropping the factor `√(n − 1)`. On
  that grid the stationary variance is `σ_Y²/(n − 1)` (`n − 1 = 2, 4, 8` give half, a quarter,
  an eighth of `σ_Y²`), not `σ_Y²` (`algorithm_16_4_2_printed_grid_var`,
  `algorithm_16_4_2_printed_grid_wrong`).
-/

namespace HM.DifferenceEquations

open Finset Polynomial ProbabilityTheory
open scoped NNReal

/-! ### Tauchen -/

/-- The standard normal distribution function `Φ`. -/
noncomputable def stdNormalCdf : ℝ → ℝ := cdf (gaussianReal 0 1)

/-- HM, (16.16), p. 864: the unconditional standard deviation `σ_Y = σ/√(1 − ρ²)`. -/
noncomputable def sigmaY (ρ σ : ℝ) : ℝ := σ / Real.sqrt (1 - ρ ^ 2)

theorem sigmaY_pos {ρ σ : ℝ} (hρ : |ρ| < 1) (hσ : 0 < σ) : 0 < sigmaY ρ σ := by
  have : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  exact div_pos hσ (Real.sqrt_pos.2 this)

/-- HM, Algorithm 16.4.1, Step 1: the step `−2y₁/(n − 1)` with `y₁ = −λσ_Y`. -/
noncomputable def tauchenStep (ρ σ lam : ℝ) (n : ℕ) : ℝ := 2 * (lam * sigmaY ρ σ) / ((n : ℝ) - 1)

/-- HM, Algorithm 16.4.1: the Tauchen chain with `n` grid points, as a Sargent–Stachurski
`Tauchen` structure (grid `y₁ + j·step`, `F(x) = Φ(x/σ)`). -/
noncomputable def hmTauchen (ρ σ lam : ℝ) (n : ℕ) (hn : 2 ≤ n) (hρ : |ρ| < 1) (hσ : 0 < σ)
    (hlam : 0 < lam) : SargentStachurski.MarkovDynamics.Tauchen where
  n := n
  two_le_n := hn
  ρ := ρ
  x₁ := -(lam * sigmaY ρ σ)
  s := tauchenStep ρ σ lam n
  s_pos := by
    have h1 : (1 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (by have := sigmaY_pos hρ hσ; positivity) (by linarith)
  F := fun x => stdNormalCdf (x / σ)
  F_mono := fun _ _ h => monotone_cdf _ (div_le_div_of_nonneg_right h hσ.le)
  F_nonneg := fun _ => cdf_nonneg _ _
  F_le_one := fun _ => cdf_le_one _ _

variable {ρ σ lam : ℝ} {n : ℕ} {hn : 2 ≤ n} {hρ : |ρ| < 1} {hσ : 0 < σ} {hlam : 0 < lam}

/-- HM, Algorithm 16.4.1, Step 1, and p. 864: the grid runs from `y₁ = −λσ_Y` to the upper end
point `λσ_Y` (the book writes `y_m`) and is symmetric about zero. -/
theorem algorithm_16_4_1_grid :
    (hmTauchen ρ σ lam n hn hρ hσ hlam).x 0 = -(lam * sigmaY ρ σ) ∧
      (hmTauchen ρ σ lam n hn hρ hσ hlam).x (n - 1) = lam * sigmaY ρ σ ∧
      ∀ j ≤ n - 1, (hmTauchen ρ σ lam n hn hρ hσ hlam).x j +
        (hmTauchen ρ σ lam n hn hρ hσ hlam).x (n - 1 - j) = 0 := by
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  simp only [SargentStachurski.MarkovDynamics.Tauchen.x, hmTauchen, tauchenStep]
  refine ⟨by simp, ?_, fun j hj => ?_⟩
  · rw [h1]
    field_simp
    ring
  · rw [Nat.cast_sub hj, h1]
    field_simp
    ring

/-- HM, Algorithm 16.4.1, Step 2: `p_{i1} = Φ((y₁ − ρyᵢ)/σ + step/(2σ))`. -/
theorem algorithm_16_4_1_first (i : ℕ) :
    (hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat i 0 =
      stdNormalCdf (((hmTauchen ρ σ lam n hn hρ hσ hlam).x 0 -
        ρ * (hmTauchen ρ σ lam n hn hρ hσ hlam).x i) / σ +
          tauchenStep ρ σ lam n / (2 * σ)) := by
  rw [SargentStachurski.MarkovDynamics.Tauchen.Pnat_zero]
  simp only [hmTauchen]
  congr 1
  field_simp

/-- HM, Algorithm 16.4.1, Step 2: for `j = 2, …, n − 1`,
`p_ij = Φ((y_j − ρyᵢ)/σ + step/(2σ)) − Φ((y_j − ρyᵢ)/σ − step/(2σ))`. -/
theorem algorithm_16_4_1_mid (i j : ℕ) (hj0 : j ≠ 0) (hjn : j ≠ n - 1) :
    (hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat i j =
      stdNormalCdf (((hmTauchen ρ σ lam n hn hρ hσ hlam).x j -
        ρ * (hmTauchen ρ σ lam n hn hρ hσ hlam).x i) / σ + tauchenStep ρ σ lam n / (2 * σ)) -
      stdNormalCdf (((hmTauchen ρ σ lam n hn hρ hσ hlam).x j -
        ρ * (hmTauchen ρ σ lam n hn hρ hσ hlam).x i) / σ - tauchenStep ρ σ lam n / (2 * σ)) := by
  rw [SargentStachurski.MarkovDynamics.Tauchen.Pnat_mid _ i j hj0 hjn]
  simp only [hmTauchen]
  congr 2 <;> field_simp

/-- HM, Algorithm 16.4.1, Step 2: `p_in = 1 − Σ_{j=1}^{n−1} p_ij`. -/
theorem algorithm_16_4_1_last (i : ℕ) :
    (hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat i (n - 1) =
      1 - ∑ j ∈ range (n - 1), (hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat i j := by
  have h := (hmTauchen ρ σ lam n hn hρ hσ hlam).sum_Pnat i
  have hn' : (hmTauchen ρ σ lam n hn hρ hσ hlam).n = n - 1 + 1 := by
    simp only [hmTauchen]; omega
  rw [hn', sum_range_succ] at h
  have : (hmTauchen ρ σ lam n hn hρ hσ hlam).n - 1 = n - 1 := by simp [hmTauchen]
  linarith

/-- HM, Algorithm 16.4.1: the Tauchen matrix is a Markov matrix. -/
theorem algorithm_16_4_1_markov :
    SargentStachurski.MarkovDynamics.IsMarkov (hmTauchen ρ σ lam n hn hρ hσ hlam).P :=
  (hmTauchen ρ σ lam n hn hρ hσ hlam).isMarkov_P

/-- For `ρ ≥ 0` the Tauchen matrix is monotone (a higher state gives a stochastically higher
next state). -/
theorem algorithm_16_4_1_monotone (hρ0 : 0 ≤ ρ) :
    SargentStachurski.MarkovDynamics.MonotoneIncreasing
      (hmTauchen ρ σ lam n hn hρ hσ hlam).P :=
  (hmTauchen ρ σ lam n hn hρ hσ hlam).monotoneIncreasing_P hρ0

/-! ### Rouwenhorst -/

/-- HM, Algorithm 16.4.2, Step 2: the recursion
`P_s = p[P_{s−1} 0; 0′ 0] + (1 − p)[0 P_{s−1}; 0 0′]`
`+ q[0 0′; 0 P_{s−1}] + (1 − q)[0′ 0; P_{s−1} 0]`
with all but the first and last rows halved, started from the `1 × 1` matrix `[1]` (one step
gives `P₂ = [p 1 − p; 1 − q q]`). `hmRouwenhorst p q n` has `n + 1` states. -/
noncomputable def hmRouwenhorst (p q : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun i j => if i = 0 ∧ j = 0 then 1 else 0
  | n + 1 => fun i j =>
      if n + 1 < i then 0 else
      (p * hmRouwenhorst p q n i j
        + (1 - p) * (if j = 0 then 0 else hmRouwenhorst p q n i (j - 1))
        + (1 - q) * (if i = 0 then 0 else hmRouwenhorst p q n (i - 1) j)
        + q * (if i = 0 ∨ j = 0 then 0 else hmRouwenhorst p q n (i - 1) (j - 1)))
      / (if i = 0 ∨ i = n + 1 then 1 else 2)

/-- HM, Algorithm 16.4.2, Step 2: `P₂ = [p 1 − p; 1 − q q]`. -/
theorem algorithm_16_4_2_P2 (p q : ℝ) :
    hmRouwenhorst p q 1 0 0 = p ∧ hmRouwenhorst p q 1 0 1 = 1 - p ∧
      hmRouwenhorst p q 1 1 0 = 1 - q ∧ hmRouwenhorst p q 1 1 1 = q := by
  simp [hmRouwenhorst]

/-- With `p = q` (the book's choice) the recursion is AKMM's (corrected) Rouwenhorst recursion. -/
theorem hmRouwenhorst_eq (p : ℝ) (n : ℕ) :
    hmRouwenhorst p p n = AKMM.ComputationalTools.rouwenhorst p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i j
    simp only [hmRouwenhorst, AKMM.ComputationalTools.rouwenhorst, ih]

/-- HM, p. 865 and Algorithm 16.4.2, Step 1 (corrected): `n + 1` evenly spaced points on
`√n[−σ_Y, σ_Y]`, `y_j = y₁ + j·step`, `y₁ = −√n σ_Y`, `step = −2y₁/n`. -/
noncomputable def rwGridHM (ρ σ : ℝ) (n j : ℕ) : ℝ :=
  -(Real.sqrt n * sigmaY ρ σ) + j * (2 * (Real.sqrt n * sigmaY ρ σ) / n)

/-- The book's grid is AKMM's grid `ψ(j − n/2)` with `ψ = 2√n σ_Y/n`. -/
theorem rwGridHM_eq (ρ σ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    rwGridHM ρ σ n j = AKMM.ComputationalTools.rwGrid (2 * Real.sqrt n * sigmaY ρ σ / n) n j := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold rwGridHM AKMM.ComputationalTools.rwGrid
  field_simp
  ring

/-- HM, p. 865 (Kopecky–Suen): **the Rouwenhorst chain matches the AR(1)**, for every
`ρ ∈ (−1, 1)`: with `p = (1 + ρ)/2` and `n + 1 ≥ 2` states on `√n[−σ_Y, σ_Y]`, the rows are
distributions, the binomial law is invariant with mean `0` and variance `σ_Y²`, the conditional
mean is `ρyᵢ`, and the first-order autocovariance is `ρσ_Y²`. -/
theorem algorithm_16_4_2_matches (hρ : |ρ| < 1) (σ : ℝ) {n : ℕ} (hn : 0 < n) :
    let p := (1 + ρ) / 2
    (∀ i j, 0 ≤ hmRouwenhorst p p n i j) ∧
    (∀ i ≤ n, ∑ j ∈ range (n + 1), hmRouwenhorst p p n i j = 1) ∧
    rwGridHM ρ σ n 0 = -(Real.sqrt n * sigmaY ρ σ) ∧
    rwGridHM ρ σ n n = Real.sqrt n * sigmaY ρ σ ∧
    (∀ j, ∑ i ∈ range (n + 1), (n.choose i : ℝ) / 2 ^ n * hmRouwenhorst p p n i j =
      (n.choose j : ℝ) / 2 ^ n) ∧
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) / 2 ^ n * rwGridHM ρ σ n j = 0 ∧
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) / 2 ^ n * rwGridHM ρ σ n j ^ 2 = sigmaY ρ σ ^ 2 ∧
    (∀ i ≤ n, ∑ j ∈ range (n + 1), hmRouwenhorst p p n i j * rwGridHM ρ σ n j =
      ρ * rwGridHM ρ σ n i) ∧
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) / 2 ^ n * rwGridHM ρ σ n i *
        ∑ j ∈ range (n + 1), hmRouwenhorst p p n i j * rwGridHM ρ σ n j =
      ρ * sigmaY ρ σ ^ 2 := by
  intro p
  obtain ⟨hl, hu⟩ := abs_lt.1 hρ
  have hp0 : 0 ≤ p := by simp only [p]; linarith
  have hp1 : p ≤ 1 := by simp only [p]; linarith
  have hρp : 2 * p - 1 = ρ := by simp only [p]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set ψ := 2 * Real.sqrt n * sigmaY ρ σ / n
  have hvar : ψ ^ 2 * n / 4 = sigmaY ρ σ ^ 2 := by
    simp only [ψ]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn'.le]
    field_simp
    ring
  have hg : ∀ j, rwGridHM ρ σ n j = AKMM.ComputationalTools.rwGrid ψ n j :=
    rwGridHM_eq ρ σ hn
  simp only [hg, hmRouwenhorst_eq]
  obtain ⟨he0, he1⟩ := AKMM.ComputationalTools.rwGrid_ends hn (Real.sqrt n) (sigmaY ρ σ)
  refine ⟨AKMM.ComputationalTools.rouwenhorst_nonneg hp0 hp1 n,
    fun i hi => AKMM.ComputationalTools.rouwenhorst_row_sum p hi, ?_, ?_,
    AKMM.ComputationalTools.rouwenhorst_invariant p n,
    AKMM.ComputationalTools.rouwenhorst_stationary_mean ψ n, ?_, fun i hi => ?_, ?_⟩
  · exact he0
  · exact he1
  · rw [AKMM.ComputationalTools.rouwenhorst_stationary_var, hvar]
  · rw [AKMM.ComputationalTools.rouwenhorst_cond_mean p ψ hi, hρp]
  · rw [AKMM.ComputationalTools.rouwenhorst_stationary_autocov, hvar, hρp]

/-! ### The conditional variance of the Rouwenhorst chain -/

/-- Moments at `1` of a power of a linear polynomial `A` with `A(1) = 1`: `(Aᵃ)(1) = 1`,
`(Aᵃ)′(1) = ac` and `(Aᵃ)″(1) = a(a − 1)c²`, `c = A′(1)`. -/
theorem rw_pow_moments (A : ℝ[X]) (hA1 : A.eval 1 = 1) (hA2 : derivative (derivative A) = 0)
    (a : ℕ) : (A ^ a).eval 1 = 1 ∧
      (derivative (A ^ a)).eval 1 = a * (derivative A).eval 1 ∧
      (derivative (derivative (A ^ a))).eval 1 = a * (a - 1) * (derivative A).eval 1 ^ 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [pow_succ]
    simp only [derivative_mul, derivative_add, eval_add, eval_mul, h0, h1, h2, hA1, hA2,
      eval_zero]
    push_cast
    refine ⟨by ring, by ring, by ring⟩

/-- `Σⱼ Q_j j² = Q′(1) + Q″(1)` for a polynomial of degree at most `n`. -/
theorem rw_sum_coeff_mul_sq {Q : ℝ[X]} {n : ℕ} (hQ : Q.natDegree ≤ n) :
    ∑ j ∈ range (n + 1), Q.coeff j * (j : ℝ) ^ 2 =
      (derivative Q).eval 1 + (derivative (derivative Q)).eval 1 := by
  set R := X * derivative Q
  have hR : R.natDegree ≤ n + 1 := by
    refine natDegree_mul_le.trans ?_
    have := natDegree_derivative_le Q
    have hX : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  have hcoeff : ∀ j, R.coeff j = Q.coeff j * j := fun j => by
    cases j with
    | zero => simp [R]
    | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have h := AKMM.ComputationalTools.rw_sum_coeff_mul_index hR
  rw [sum_range_succ, hcoeff, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_mul,
    add_zero] at h
  simp only [hcoeff] at h
  have hD : (derivative R).eval 1 =
      (derivative Q).eval 1 + (derivative (derivative Q)).eval 1 := by
    simp [R, derivative_mul]
  rw [← hD, ← h]
  refine sum_congr rfl fun j _ => by ring

/-- HM, p. 865 (Kopecky–Suen): **the conditional variance of the Rouwenhorst chain is `σ²` in
every state**: `Σⱼ πᵢⱼ(yⱼ − ρyᵢ)² = (1 − ρ²)σ_Y² = σ²`. -/
theorem algorithm_16_4_2_cond_var (hρ : |ρ| < 1) (σ : ℝ) {n : ℕ} (hn : 0 < n) {i : ℕ}
    (hi : i ≤ n) :
    ∑ j ∈ range (n + 1), hmRouwenhorst ((1 + ρ) / 2) ((1 + ρ) / 2) n i j *
      (rwGridHM ρ σ n j - ρ * rwGridHM ρ σ n i) ^ 2 = σ ^ 2 := by
  set p := (1 + ρ) / 2
  have hρp : 2 * p - 1 = ρ := by simp only [p]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  set ψ := 2 * Real.sqrt n * sigmaY ρ σ / n
  have hvar : ψ ^ 2 * n / 4 = sigmaY ρ σ ^ 2 := by
    simp only [ψ]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn'.le]
    field_simp
    ring
  have hsY : sigmaY ρ σ ^ 2 * (1 - ρ ^ 2) = σ ^ 2 := by
    simp only [sigmaY]
    rw [div_pow, Real.sq_sqrt h1ρ.le]
    field_simp
  simp only [rwGridHM_eq ρ σ hn, hmRouwenhorst_eq, AKMM.ComputationalTools.rwGrid]
  -- the row moments of the index
  set a : ℝ := ((n - i : ℕ) : ℝ)
  have hab : a + i = n := by simp only [a]; push_cast [hi]; ring
  have hQ := AKMM.ComputationalTools.rwRow_natDegree_le p hi
  have hrow : ∀ j ∈ range (n + 1), AKMM.ComputationalTools.rouwenhorst p n i j =
      (AKMM.ComputationalTools.rwRow p n i).coeff j :=
    fun j _ => AKMM.ComputationalTools.rouwenhorst_eq_coeff p n hi j
  have hS0 := AKMM.ComputationalTools.rouwenhorst_row_sum p hi
  have hS1 := AKMM.ComputationalTools.rouwenhorst_cond_mean_index p hi
  have hS2 : ∑ j ∈ range (n + 1), AKMM.ComputationalTools.rouwenhorst p n i j * (j : ℝ) ^ 2 =
      a * (1 - p) + i * p + (a * (a - 1) * (1 - p) ^ 2 + 2 * (a * (1 - p)) * (i * p) +
        i * (i - 1) * p ^ 2) := by
    rw [sum_congr rfl fun j hj => by rw [hrow j hj], rw_sum_coeff_mul_sq hQ]
    have hL1 : (AKMM.ComputationalTools.rwLow p).eval 1 = 1 := by
      simp [AKMM.ComputationalTools.rwLow]
    have hH1 : (AKMM.ComputationalTools.rwHigh p).eval 1 = 1 := by
      simp [AKMM.ComputationalTools.rwHigh]
    have hL2 : derivative (derivative (AKMM.ComputationalTools.rwLow p)) = 0 := by
      simp [AKMM.ComputationalTools.rwLow]
    have hH2 : derivative (derivative (AKMM.ComputationalTools.rwHigh p)) = 0 := by
      simp [AKMM.ComputationalTools.rwHigh]
    have hLd : (derivative (AKMM.ComputationalTools.rwLow p)).eval 1 = 1 - p := by
      simp [AKMM.ComputationalTools.rwLow]
    have hHd : (derivative (AKMM.ComputationalTools.rwHigh p)).eval 1 = p := by
      simp [AKMM.ComputationalTools.rwHigh]
    obtain ⟨l0, l1, l2⟩ := rw_pow_moments _ hL1 hL2 (n - i)
    obtain ⟨h0, h1, h2⟩ := rw_pow_moments _ hH1 hH2 i
    rw [hLd] at l1 l2
    rw [hHd] at h1 h2
    simp only [AKMM.ComputationalTools.rwRow, derivative_mul, derivative_add, eval_add, eval_mul,
      l0, l1, l2, h0, h1, h2, a]
    ring
  have hS1' : ∑ j ∈ range (n + 1), AKMM.ComputationalTools.rouwenhorst p n i j * (j : ℝ) =
      a * (1 - p) + i * p := hS1
  -- expand the square
  have hexp : ∀ j ∈ range (n + 1), AKMM.ComputationalTools.rouwenhorst p n i j *
      (ψ * ((j : ℝ) - n / 2) - ρ * (ψ * ((i : ℝ) - n / 2))) ^ 2 =
      ψ ^ 2 * (AKMM.ComputationalTools.rouwenhorst p n i j * (j : ℝ) ^ 2) -
        2 * ψ ^ 2 * (n / 2 + ρ * ((i : ℝ) - n / 2)) *
          (AKMM.ComputationalTools.rouwenhorst p n i j * j) +
        ψ ^ 2 * (n / 2 + ρ * ((i : ℝ) - n / 2)) ^ 2 *
          AKMM.ComputationalTools.rouwenhorst p n i j := fun j _ => by ring
  rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    hS2, hS1', hS0]
  have hi' : (i : ℝ) = n - a := by linarith
  rw [← hsY, ← hvar, hi', ← hρp]
  ring

/-- HM, Algorithm 16.4.2, Step 1 **as printed**: `y₁ = −σ_Y`, `step = −2y₁/n` (`n + 1` states).
-/
noncomputable def rwGridPrinted (ρ σ : ℝ) (n j : ℕ) : ℝ :=
  -sigmaY ρ σ + j * (2 * sigmaY ρ σ / n)

/-- HM, Algorithm 16.4.2, Step 1 as printed: the stationary variance on the printed grid is
`σ_Y²/n` (`n + 1` states). -/
theorem algorithm_16_4_2_printed_grid_var (ρ σ : ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) / 2 ^ n * rwGridPrinted ρ σ n j ^ 2 =
      sigmaY ρ σ ^ 2 / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hg : ∀ j, rwGridPrinted ρ σ n j =
      AKMM.ComputationalTools.rwGrid (2 * sigmaY ρ σ / n) n j := fun j => by
    unfold rwGridPrinted AKMM.ComputationalTools.rwGrid
    field_simp
    ring
  simp only [hg]
  rw [AKMM.ComputationalTools.rouwenhorst_stationary_var]
  field_simp
  ring

/-- HM, Algorithm 16.4.2, **correction**: with three or more states (`n ≥ 2`) the printed grid
gives the chain a stationary variance different from `σ_Y²`, for every `σ > 0`. -/
theorem algorithm_16_4_2_printed_grid_wrong (hρ : |ρ| < 1) (hσ : 0 < σ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) / 2 ^ n * rwGridPrinted ρ σ n j ^ 2 <
      sigmaY ρ σ ^ 2 := by
  rw [algorithm_16_4_2_printed_grid_var ρ σ (by omega)]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := pow_pos (sigmaY_pos hρ hσ) 2
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end HM.DifferenceEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Linear filters and the Hodrick–Prescott filter

HM, §16.5, pp. 866–869. Observations are indexed `0, …, T − 1` (the book's `1, …, T`).

**Linear filters (16.17).** `linFilter ψ Y t = Σ_s ψ_s Y_{t−s}`: for absolutely summable weights
and a bounded series the sum converges (`linFilter_summable`) and is bounded by
`sup|Y| · Σ|ψ_s|` (`linFilter_bound`); the filter is linear (`linFilter_add`,
`linFilter_smul`); a one-sided filter (`ψ_s = 0` for `s < 0`) uses only current and past values
(`linFilter_oneSided`).

**The HP filter (16.18)–(16.19).** Reusing AKMM's HP filter (`AKMM.RealBusinessCycles`):
* `hmK`: the `(T − 2) × T` second-difference matrix `K` with rows `(1, −2, 1)` (`hmK_apply`), and
  `KᵀK = DᵀD` (AKMM's padded matrix, `hmK_gram`), so `A = I + λKᵀK` (`hmA`).
* `hmHPObj`: the objective (16.18); it equals AKMM's (`eq_16_18`), and its penalty is `‖Kg‖²`
  (footnote 12, `hm_pen_eq`).
* **(16.19)**: `g` minimises (16.18) iff `Ag = y` (`eq_16_19`); `A` is positive definite
  (`hmA_posDef`), so the trend is unique and equals `A⁻¹y` (`hp_trend_unique`).
* `λ = 0` gives `g = y` (`hp_lambda_zero`); as `λ → ∞` the trend tends to the OLS linear trend
  (`hp_lambda_infty`), which has a constant growth rate (`hp_ols_constant_growth`).
* **Linear-trend invariance** (p. 869 and footnote 13): `(I − A⁻¹)a = λA⁻¹Kᵀ(Ka)` and `Ka = 0`
  for a linear trend `a`, so the cyclical component of `y + a` equals that of `y`
  (`fn_13`, `hp_cycle_linear_invariant`).
* **Corrections.** `A` is pentadiagonal, not tridiagonal: `A_{ij} = 0` for `|i − j| > 2`
  (`hmA_pentadiagonal`) but `A_{13} = λ ≠ 0` (`hmA_not_tridiagonal`). The penalty term is the
  change in the growth rate of the *trend*, not the growth rate of the original series
  (`hp_penalty_not_series_growth`). The filter does not "remove all cycles longer than 32
  quarters, leaving shorter cycles unchanged": the gain of the cyclical filter lies strictly
  between `0` and `1` at every frequency `ω ∈ (0, π]` (`hp_gain_strict`).
-/

namespace HM.DifferenceEquations

open Matrix Finset Filter Topology
open scoped Matrix

/-! ### Linear filters -/

/-- HM, (16.17), p. 867: the linear filter `X_t = Σ_s ψ_s Y_{t−s}`. -/
noncomputable def linFilter (ψ Y : ℤ → ℝ) (t : ℤ) : ℝ := ∑' s, ψ s * Y (t - s)

/-- HM, (16.17): with `Σ|ψ_s| < ∞` and `|Y_t| ≤ M`, the sum defining `X_t` converges. -/
theorem linFilter_summable {ψ Y : ℤ → ℝ} (hψ : Summable fun s => |ψ s|) {M : ℝ}
    (hY : ∀ t, |Y t| ≤ M) (t : ℤ) : Summable fun s => ψ s * Y (t - s) := by
  refine Summable.of_norm_bounded (hψ.mul_right M) fun s => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hY _) (abs_nonneg _)

/-- HM, (16.17): `|X_t| ≤ M Σ|ψ_s|`; the filtered series is bounded. -/
theorem linFilter_bound {ψ Y : ℤ → ℝ} (hψ : Summable fun s => |ψ s|) {M : ℝ}
    (hY : ∀ t, |Y t| ≤ M) (t : ℤ) : |linFilter ψ Y t| ≤ M * ∑' s, |ψ s| := by
  have hs := linFilter_summable hψ hY t
  have hb : ∀ s, |ψ s * Y (t - s)| ≤ M * |ψ s| := fun s => by
    rw [abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hY _) (abs_nonneg _)
  calc |linFilter ψ Y t| ≤ ∑' s, |ψ s * Y (t - s)| := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hs.norm).trans_eq ?_
        simp only [Real.norm_eq_abs]
    _ ≤ ∑' s, M * |ψ s| := hs.abs.tsum_le_tsum hb (hψ.mul_left M)
    _ = M * ∑' s, |ψ s| := tsum_mul_left

/-- HM, (16.17): the filter is additive in the input series. -/
theorem linFilter_add {ψ Y Z : ℤ → ℝ} (hψ : Summable fun s => |ψ s|) {M N : ℝ}
    (hY : ∀ t, |Y t| ≤ M) (hZ : ∀ t, |Z t| ≤ N) (t : ℤ) :
    linFilter ψ (Y + Z) t = linFilter ψ Y t + linFilter ψ Z t := by
  unfold linFilter
  rw [← (linFilter_summable hψ hY t).tsum_add (linFilter_summable hψ hZ t)]
  simp only [Pi.add_apply, mul_add]

/-- HM, (16.17): the filter is homogeneous in the input series. -/
theorem linFilter_smul (ψ Y : ℤ → ℝ) (c : ℝ) (t : ℤ) :
    linFilter ψ (c • Y) t = c * linFilter ψ Y t := by
  unfold linFilter
  rw [← tsum_mul_left]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  funext s
  ring

/-- HM, p. 867: a **one-sided** filter (`ψ_s = 0` for `s < 0`) uses only current and past
values: series that agree up to `t` have the same filtered value at `t`. -/
theorem linFilter_oneSided {ψ Y Y' : ℤ → ℝ} (hψ : ∀ s, s < 0 → ψ s = 0) (t : ℤ)
    (hY : ∀ u, u ≤ t → Y u = Y' u) : linFilter ψ Y t = linFilter ψ Y' t := by
  unfold linFilter
  congr 1
  funext s
  rcases lt_or_ge s 0 with hs | hs
  · rw [hψ s hs, zero_mul, zero_mul]
  · rw [hY (t - s) (by omega)]

/-! ### The HP filter -/

/-- HM, p. 868: the `(T − 2) × T` matrix `K`, row `k` equal to `(…, 1, −2, 1, …)` in columns
`k, k + 1, k + 2` (row `k + 1` of AKMM's padded second-difference matrix). -/
def hmK (T : ℕ) : Matrix (Fin (T - 2)) (Fin T) ℝ := fun k j =>
  AKMM.RealBusinessCycles.hpD T ⟨k.val + 1, by omega⟩ j

/-- HM, p. 868: the entries of `K`. -/
theorem hmK_apply {T : ℕ} (k : Fin (T - 2)) (j : Fin T) :
    hmK T k j = (if j.val = k.val then 1 else 0) + (if j.val = k.val + 1 then -2 else 0) +
      (if j.val = k.val + 2 then 1 else 0) := by
  have hk := k.isLt
  have hc : 1 ≤ k.val + 1 ∧ k.val + 1 + 1 < T := ⟨by omega, by omega⟩
  simp only [hmK, AKMM.RealBusinessCycles.hpD, hc, and_self, ↓reduceIte,
    Nat.add_right_cancel_iff, show k.val + 1 + 1 = k.val + 2 by ring]

/-- `D` has zero rows outside `1 ≤ k ≤ T − 2` and zero entries more than one column away from
the diagonal. -/
theorem hpD_eq_zero {T : ℕ} (k j : Fin T)
    (h : ¬(1 ≤ k.val ∧ k.val + 1 < T) ∨ k.val + 1 < j.val ∨ j.val + 1 < k.val) :
    AKMM.RealBusinessCycles.hpD T k j = 0 := by
  unfold AKMM.RealBusinessCycles.hpD
  split_ifs <;> first | omega | norm_num

/-- HM, p. 868, footnote 11: **`KᵀK = DᵀD`**, so AKMM's `A = DᵀD` is the book's `K′K`. -/
theorem hmK_gram (T : ℕ) : (hmK T)ᵀ * hmK T = AKMM.RealBusinessCycles.hpA T := by
  ext i j
  simp only [AKMM.RealBusinessCycles.hpA, mul_apply, transpose_apply, hmK]
  set g : ℕ → ℝ := fun k => if h : k < T then
    AKMM.RealBusinessCycles.hpD T ⟨k, h⟩ i * AKMM.RealBusinessCycles.hpD T ⟨k, h⟩ j else 0
  have hR : ∑ k : Fin T, AKMM.RealBusinessCycles.hpD T k i * AKMM.RealBusinessCycles.hpD T k j =
      ∑ k ∈ range T, g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    simp [g, k.isLt]
  have hL : ∑ k : Fin (T - 2), AKMM.RealBusinessCycles.hpD T ⟨k.val + 1, by omega⟩ i *
      AKMM.RealBusinessCycles.hpD T ⟨k.val + 1, by omega⟩ j = ∑ k ∈ range (T - 2), g (k + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (k + 1))]
    refine sum_congr rfl fun k _ => ?_
    have : k.val + 1 < T := by omega
    simp [g, this]
  rw [hR, hL]
  rcases lt_or_ge T 2 with hT | hT
  · rw [show T - 2 = 0 by omega, sum_range_zero]
    refine (sum_eq_zero fun k hk => ?_).symm
    have hkT := mem_range.1 hk
    simp only [g, hkT, ↓reduceDIte]
    rw [hpD_eq_zero _ _ (Or.inl (by simp only; omega)), zero_mul]
  · obtain ⟨m, rfl⟩ : ∃ m, T = m + 2 := ⟨T - 2, by omega⟩
    rw [show m + 2 - 2 = m by omega, sum_range_succ', sum_range_succ]
    have h0 : g 0 = 0 := by
      simp only [g, show 0 < m + 2 by omega, ↓reduceDIte]
      rw [hpD_eq_zero _ _ (Or.inl (by simp only; omega)), zero_mul]
    have h1 : g (m + 1) = 0 := by
      simp only [g, show m + 1 < m + 2 by omega, ↓reduceDIte]
      rw [hpD_eq_zero _ _ (Or.inl (by simp only; omega)), zero_mul]
    rw [h0, h1, add_zero, add_zero]

/-- HM, p. 868: `A = I + λK′K`. -/
def hmA (T : ℕ) (lam : ℝ) : Matrix (Fin T) (Fin T) ℝ := 1 + lam • ((hmK T)ᵀ * hmK T)

/-- `A` is AKMM's `I + λDᵀD`. -/
theorem hmA_eq (T : ℕ) (lam : ℝ) : hmA T lam = 1 + lam • AKMM.RealBusinessCycles.hpA T := by
  rw [hmA, hmK_gram]

/-- HM, (16.18), p. 867: the HP objective
`Σ_t (y_t − g_t)² + λ Σ_{t=2}^{T−1} [(g_{t+1} − g_t) − (g_t − g_{t−1})]²`. -/
def hmHPObj (T : ℕ) (lam : ℝ) (y g : Fin T → ℝ) : ℝ :=
  ∑ t, (y t - g t) ^ 2 + lam * ∑ k : Fin (T - 2),
    ((g ⟨k.val + 2, by omega⟩ - g ⟨k.val + 1, by omega⟩) -
      (g ⟨k.val + 1, by omega⟩ - g ⟨k.val, by omega⟩)) ^ 2

/-- `(Kg)_k = g_k − 2g_{k+1} + g_{k+2}`. -/
theorem hmK_mulVec {T : ℕ} (g : Fin T → ℝ) (k : Fin (T - 2)) :
    (hmK T *ᵥ g) k = g ⟨k.val, by omega⟩ - 2 * g ⟨k.val + 1, by omega⟩ +
      g ⟨k.val + 2, by omega⟩ := by
  simp only [mulVec, dotProduct, hmK_apply, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  have e : ∀ c : ℕ, ∀ hc : c < T, ∀ a : ℝ,
      ∑ x : Fin T, (if x.val = c then a * g x else 0) = a * g ⟨c, hc⟩ := fun c hc a => by
    rw [sum_eq_single (⟨c, hc⟩ : Fin T)]
    · simp
    · intro b _ hb
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h) hb
    · simp
  have e1 := e k.val (by omega) 1
  have e2 := e (k.val + 1) (by omega) (-2)
  have e3 := e (k.val + 2) (by omega) 1
  simp only [one_mul] at e1 e3
  rw [e1, e3, e2]
  ring

/-- HM, footnote 12, p. 868: the penalty is `‖Kg‖² = Σ zᵢ²`, `z = Kg`, and it equals AKMM's. -/
theorem hm_pen_eq {T : ℕ} (g : Fin T → ℝ) :
    AKMM.RealBusinessCycles.hpPen T g = ∑ k, (hmK T *ᵥ g) k ^ 2 := by
  rw [AKMM.RealBusinessCycles.hp_pen_eq, ← hmK_gram, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  simp only [dotProduct, sq]

/-- HM, (16.18): the book's objective is AKMM's HP objective. -/
theorem eq_16_18 (T : ℕ) (lam : ℝ) (y g : Fin T → ℝ) :
    hmHPObj T lam y g = AKMM.RealBusinessCycles.hpObj T lam y g := by
  unfold hmHPObj AKMM.RealBusinessCycles.hpObj AKMM.RealBusinessCycles.hpFit
  rw [hm_pen_eq]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [hmK_mulVec]
  ring

/-- **(16.19)** (HM, p. 868): for `λ ≥ 0`, `g` minimises (16.18) iff `Ag = y`,
`A = I + λK′K`. -/
theorem eq_16_19 (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (y g : Fin T → ℝ) :
    (∀ g', hmHPObj T lam y g ≤ hmHPObj T lam y g') ↔ hmA T lam *ᵥ g = y := by
  simp only [eq_16_18, hmA_eq]
  exact AKMM.RealBusinessCycles.eq_14_1 hlam y g

/-- HM, p. 868 and footnote 12: `A = I + λK′K` is positive definite (`λ ≥ 0`). -/
theorem hmA_posDef (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) : (hmA T lam).PosDef := by
  rw [hmA_eq]
  exact AKMM.RealBusinessCycles.hp_posDef T hlam

/-- HM, p. 868: the trend exists, is unique, and is `g = A⁻¹y`. -/
theorem hp_trend_unique (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (y g : Fin T → ℝ) :
    (∀ g', hmHPObj T lam y g ≤ hmHPObj T lam y g') ↔ g = (hmA T lam)⁻¹ *ᵥ y := by
  rw [eq_16_19 T hlam]
  have hu := (hmA_posDef T hlam).isUnit
  have hd := (isUnit_iff_isUnit_det _).1 hu
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]

/-- HM, p. 867: "if `λ` is equal to zero, the obvious solution to (16.18) is `g_t = y_t`". -/
theorem hp_lambda_zero (T : ℕ) (y g : Fin T → ℝ) :
    (∀ g', hmHPObj T 0 y g ≤ hmHPObj T 0 y g') ↔ g = y := by
  rw [eq_16_19 T le_rfl]
  simp [hmA]

/-- HM, p. 868: as `λ → ∞` the trend `A⁻¹y` tends to a linear trend, the OLS line (`T ≥ 2`). -/
theorem hp_lambda_infty {T : ℕ} (hT : 2 ≤ T) (y : Fin T → ℝ) :
    Tendsto (fun lam : ℝ => (hmA T lam)⁻¹ *ᵥ y) atTop
      (𝓝 (AKMM.RealBusinessCycles.hpOLS y)) := by
  simp only [hmA_eq]
  exact AKMM.RealBusinessCycles.hp_limit_ols hT y

/-- HM, p. 868: the limit has a constant growth rate `g_{t+1} − g_t`. -/
theorem hp_ols_constant_growth {T : ℕ} (y : Fin T → ℝ) (t : Fin T) (ht : t.val + 1 < T) :
    AKMM.RealBusinessCycles.hpOLS y ⟨t.val + 1, ht⟩ - AKMM.RealBusinessCycles.hpOLS y t =
      AKMM.RealBusinessCycles.hpOLSb y := by
  simp only [AKMM.RealBusinessCycles.hpOLS]
  push_cast
  ring

/-- A linear trend `a_t = a₁ + a₂t` satisfies `Ka = 0`. -/
theorem hmK_linear {T : ℕ} (a1 a2 : ℝ) :
    hmK T *ᵥ (fun t : Fin T => a1 + a2 * t.val) = 0 := by
  funext k
  rw [hmK_mulVec]
  push_cast
  simp only [Pi.zero_apply]
  ring

/-- HM, footnote 13, p. 869: `(I − A⁻¹)a = A⁻¹(A − I)a = λA⁻¹K′(Ka)`. -/
theorem fn_13 (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (a : Fin T → ℝ) :
    (1 - (hmA T lam)⁻¹) *ᵥ a = lam • ((hmA T lam)⁻¹ *ᵥ ((hmK T)ᵀ *ᵥ (hmK T *ᵥ a))) := by
  have hd := (isUnit_iff_isUnit_det _).1 (hmA_posDef T hlam).isUnit
  have h1 : (1 - (hmA T lam)⁻¹) = (hmA T lam)⁻¹ * (hmA T lam - 1) := by
    rw [mul_sub, nonsing_inv_mul _ hd, mul_one]
  rw [h1, hmA, add_sub_cancel_left, ← mulVec_mulVec, smul_mulVec, ← mulVec_mulVec,
    mulVec_smul]

/-- HM, pp. 858 and 869: **the cyclical component `c = (I − A⁻¹)y` does not change when a linear
trend `a_t = a₁ + a₂t` is added to the series.** -/
theorem hp_cycle_linear_invariant (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (y : Fin T → ℝ)
    (a1 a2 : ℝ) :
    (1 - (hmA T lam)⁻¹) *ᵥ (y + fun t => a1 + a2 * t.val) = (1 - (hmA T lam)⁻¹) *ᵥ y := by
  rw [mulVec_add, fn_13 T hlam (fun t => a1 + a2 * t.val), hmK_linear, mulVec_zero, mulVec_zero,
    smul_zero, add_zero]

/-- HM, p. 868, **correction**: `A` is pentadiagonal: `A_{ij} = 0` whenever `|i − j| > 2`. -/
theorem hmA_pentadiagonal (T : ℕ) (lam : ℝ) (i j : Fin T) (h : i.val + 2 < j.val) :
    hmA T lam i j = 0 ∧ hmA T lam j i = 0 := by
  have hne : i ≠ j := fun e => by rw [e] at h; omega
  have hA : ∀ u v : Fin T, (u.val + 2 < v.val ∨ v.val + 2 < u.val) →
      AKMM.RealBusinessCycles.hpA T u v = 0 := fun u v huv => by
    simp only [AKMM.RealBusinessCycles.hpA, mul_apply, transpose_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : k.val + 1 < u.val ∨ u.val + 1 < k.val
    · rw [hpD_eq_zero _ _ (Or.inr hk), zero_mul]
    · rw [hpD_eq_zero k v (Or.inr (by omega)), mul_zero]
  rw [hmA_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    Matrix.one_apply_ne hne.symm, smul_eq_mul, zero_add]
  rw [hA i j (Or.inl h), hA j i (Or.inr h), mul_zero]
  exact ⟨rfl, rfl⟩

/-- HM, p. 868: for `T ≥ 3` the entry `A_{13}` (zero-based `(0, 2)`) is `λ`. -/
theorem hmA_entry_02 {T : ℕ} (hT : 3 ≤ T) (lam : ℝ) :
    hmA T lam ⟨0, by omega⟩ ⟨2, by omega⟩ = lam := by
  have hrow := AKMM.RealBusinessCycles.hp_A_row0 (Pi.single (⟨2, by omega⟩ : Fin T) (1 : ℝ))
    ⟨0, by omega⟩ rfl hT
  rw [mulVec_single_one] at hrow
  have e : ∀ m, AKMM.RealBusinessCycles.hpExt (Pi.single (⟨2, by omega⟩ : Fin T) (1 : ℝ)) m =
      if m = 2 then 1 else 0 := fun m => by
    unfold AKMM.RealBusinessCycles.hpExt
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [Pi.single_apply, ite_eq_right_iff]
      intro h3
      exact absurd (congrArg Fin.val h3) h2
    · omega
    · rfl
  rw [e, e, e] at hrow
  simp only [col_apply] at hrow
  rw [hmA_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by simp [Fin.ext_iff]),
    hrow]
  norm_num

/-- HM, p. 868, **counterexample** to "A is the tridiagonal matrix": for `T ≥ 3` and `λ ≠ 0`,
`A_{13} = λ ≠ 0`, two places off the diagonal. -/
theorem hmA_not_tridiagonal {T : ℕ} (hT : 3 ≤ T) {lam : ℝ} (hlam : lam ≠ 0) :
    hmA T lam ⟨0, by omega⟩ ⟨2, by omega⟩ ≠ 0 := by
  rw [hmA_entry_02 hT]
  exact hlam

/-- HM, p. 867, **correction**: the penalty term `(g_{t+1} − g_t) − (g_t − g_{t−1})` is the
change in the growth rate of the trend `g`; it is not the growth rate of the original series:
for `y = 0` and `g = (0, 0, 1)` the term is `1` while `y` does not grow. -/
theorem hp_penalty_not_series_growth :
    let y : Fin 3 → ℝ := 0
    let g : Fin 3 → ℝ := ![0, 0, 1]
    (g 2 - g 1) - (g 1 - g 0) = 1 ∧ y 2 - y 1 = 0 := by
  simp

/-- HM, p. 869, **correction** to "removes all cycles longer than 32 quarters leaving shorter
cycles unchanged": for `λ > 0` the gain `4λ(1 − cos ω)²/(1 + 4λ(1 − cos ω)²)` of the cyclical
filter lies strictly between `0` and `1` at every frequency `ω ∈ (0, π]`, so no cycle is removed
completely and none is left unchanged. -/
theorem hp_gain_strict {lam : ℝ} (hlam : 0 < lam) {ω : ℝ} (h0 : 0 < ω) (h1 : ω ≤ Real.pi) :
    0 < AKMM.RealBusinessCycles.hpGain lam ω ∧ AKMM.RealBusinessCycles.hpGain lam ω < 1 := by
  have hc := AKMM.RealBusinessCycles.appx_cos_lt_one h0 h1
  refine ⟨?_, (AKMM.RealBusinessCycles.appx_hp_gain_bounds hlam.le ω).2⟩
  unfold AKMM.RealBusinessCycles.hpGain
  positivity

end HM.DifferenceEquations

set_option linter.style.longLine false
#print axioms HM.DifferenceEquations.bdiff
#print axioms HM.DifferenceEquations.bdiff_two
#print axioms HM.DifferenceEquations.bdiff_three
#print axioms HM.DifferenceEquations.bdiff_iter_eq_fwdDiff
#print axioms HM.DifferenceEquations.bdiff_iter_eq_sum
#print axioms HM.DifferenceEquations.eq_16_1
#print axioms HM.DifferenceEquations.eq_16_1_stable_iff
#print axioms HM.DifferenceEquations.eq_16_1_stable_iff_real
#print axioms HM.DifferenceEquations.eq_16_1_stable_iff_complex
#print axioms HM.DifferenceEquations.eq_16_1_solutions_stable_iff
#print axioms HM.DifferenceEquations.eq_16_2_sol
#print axioms HM.DifferenceEquations.theorem_16_2_1
#print axioms HM.DifferenceEquations.eq_16_3
#print axioms HM.DifferenceEquations.mulVec_tendsto_zero
#print axioms HM.DifferenceEquations.similar_tendsto_iff
#print axioms HM.DifferenceEquations.diag_pow_tendsto_iff
#print axioms HM.DifferenceEquations.diag_similar_tendsto_iff
#print axioms HM.DifferenceEquations.diag_similar_stable_iff
#print axioms HM.DifferenceEquations.fromBlocks_diag_pow
#print axioms HM.DifferenceEquations.tendsto_zero_of_unstable
#print axioms HM.DifferenceEquations.saddle_block_tendsto_iff
#print axioms HM.DifferenceEquations.saddle_tendsto_iff_mem_stable
#print axioms HM.DifferenceEquations.saddle_finrank_stable
#print axioms HM.DifferenceEquations.tendsto_of_residues
#print axioms HM.DifferenceEquations.IsFixedPoint
#print axioms HM.DifferenceEquations.IsLocAsympStable
#print axioms HM.DifferenceEquations.basinOf
#print axioms HM.DifferenceEquations.wsLoc
#print axioms HM.DifferenceEquations.wuLoc
#print axioms HM.DifferenceEquations.wuLoc_eq_wsLoc_inv
#print axioms HM.DifferenceEquations.fixed_mem_wsLoc
#print axioms HM.DifferenceEquations.wsLoc_subset_basin
#print axioms HM.DifferenceEquations.IsHyperbolic
#print axioms HM.DifferenceEquations.isHyperbolic_of_stable
#print axioms HM.DifferenceEquations.eq_16_5
#print axioms HM.DifferenceEquations.clm_pow_apply
#print axioms HM.DifferenceEquations.local_stable_of_jacobian
#print axioms HM.DifferenceEquations.isLocAsympStable_of_jacobian
#print axioms HM.DifferenceEquations.ball_subset_wsLoc
#print axioms HM.DifferenceEquations.IsOscSol
#print axioms HM.DifferenceEquations.isOscSol_sin
#print axioms HM.DifferenceEquations.isOscSol_cos
#print axioms HM.DifferenceEquations.oscSol_zero
#print axioms HM.DifferenceEquations.oscSol_eq
#print axioms HM.DifferenceEquations.oscSol_unique
#print axioms HM.DifferenceEquations.ivp_sin
#print axioms HM.DifferenceEquations.bvp_printed_not_unique
#print axioms HM.DifferenceEquations.bvp_printed_system_no_solution
#print axioms HM.DifferenceEquations.bvp_cos_unique
#print axioms HM.DifferenceEquations.shootResidual
#print axioms HM.DifferenceEquations.shoot_residual_eq_zero_iff
#print axioms HM.DifferenceEquations.backward_path_solves
#print axioms HM.DifferenceEquations.backward_path_terminal
#print axioms HM.DifferenceEquations.backward_from_fixed
#print axioms HM.DifferenceEquations.saddle_2x2_tendsto_iff
#print axioms HM.DifferenceEquations.saddle_slope
#print axioms HM.DifferenceEquations.IsStrictlyStationary
#print axioms HM.DifferenceEquations.IsIID
#print axioms HM.DifferenceEquations.iid_isStrictlyStationary
#print axioms HM.DifferenceEquations.IsCovStationary
#print axioms HM.DifferenceEquations.integral_stationary
#print axioms HM.DifferenceEquations.covStationary_of_strictlyStationary
#print axioms HM.DifferenceEquations.covStationary_gamma_neg
#print axioms HM.DifferenceEquations.autocovMat
#print axioms HM.DifferenceEquations.IsCovStationaryVec
#print axioms HM.DifferenceEquations.gamma_neg_eq_transpose
#print axioms HM.DifferenceEquations.sampleMean
#print axioms HM.DifferenceEquations.sampleCov
#print axioms HM.DifferenceEquations.sampleAutocov
#print axioms HM.DifferenceEquations.sampleAutocorr
#print axioms HM.DifferenceEquations.sampleCorr
#print axioms HM.DifferenceEquations.sampleAutocov_zero_nonneg
#print axioms HM.DifferenceEquations.cesaro_drop_last
#print axioms HM.DifferenceEquations.cesaro_drop_first
#print axioms HM.DifferenceEquations.sampleMean_consistent
#print axioms HM.DifferenceEquations.sampleCov_consistent
#print axioms HM.DifferenceEquations.sampleAutocov_consistent
#print axioms HM.DifferenceEquations.sampleAutocorr_consistent
#print axioms HM.DifferenceEquations.sampleCorr_consistent
#print axioms HM.DifferenceEquations.ergodic_process_stationary
#print axioms HM.DifferenceEquations.sampleMean_iid_consistent
#print axioms HM.DifferenceEquations.var_one_sub_isUnit
#print axioms HM.DifferenceEquations.var_mean_fixed
#print axioms HM.DifferenceEquations.var_mean_unique
#print axioms HM.DifferenceEquations.var_mean_tendsto
#print axioms HM.DifferenceEquations.eq_16_11_covStationary
#print axioms HM.DifferenceEquations.eq_16_12_cond_law
#print axioms HM.DifferenceEquations.eq_16_12_cond_mean
#print axioms HM.DifferenceEquations.eq_16_12_cond_var
#print axioms HM.DifferenceEquations.eq_16_16
#print axioms HM.DifferenceEquations.eq_16_16_stationary_law
#print axioms HM.DifferenceEquations.eq_16_13_companion
#print axioms HM.DifferenceEquations.ar2_charpoly
#print axioms HM.DifferenceEquations.ar2_stable_iff
#print axioms HM.DifferenceEquations.condMean
#print axioms HM.DifferenceEquations.condVar
#print axioms HM.DifferenceEquations.condVar_eq
#print axioms HM.DifferenceEquations.eq_16_14
#print axioms HM.DifferenceEquations.eq_16_14_dist
#print axioms HM.DifferenceEquations.eq_16_15
#print axioms HM.DifferenceEquations.stationary_iff_eigvec
#print axioms HM.DifferenceEquations.eigvec_neg_transpose
#print axioms HM.DifferenceEquations.vecMul_pow_of_stationary
#print axioms HM.DifferenceEquations.markov_ergodic
#print axioms HM.DifferenceEquations.stationary_signed_unique
#print axioms HM.DifferenceEquations.statSystem
#print axioms HM.DifferenceEquations.vecMul_statSystem
#print axioms HM.DifferenceEquations.sum_vecMul_stoch
#print axioms HM.DifferenceEquations.stationary_of_statSystem
#print axioms HM.DifferenceEquations.statSystem_iff
#print axioms HM.DifferenceEquations.statSystem_isUnit
#print axioms HM.DifferenceEquations.statSystem_solution
#print axioms HM.DifferenceEquations.rank_one_sub_transpose
#print axioms HM.DifferenceEquations.rank_printed_counterexample
#print axioms HM.DifferenceEquations.reach_counterexample
#print axioms HM.DifferenceEquations.exampleP
#print axioms HM.DifferenceEquations.example_P_sq
#print axioms HM.DifferenceEquations.example_P_sq_pos
#print axioms HM.DifferenceEquations.twoState
#print axioms HM.DifferenceEquations.twoState_stationary
#print axioms HM.DifferenceEquations.twoState_iterate
#print axioms HM.DifferenceEquations.employment_stationary
#print axioms HM.DifferenceEquations.employmentU
#print axioms HM.DifferenceEquations.employmentU_eq
#print axioms HM.DifferenceEquations.table_16_1_u
#print axioms HM.DifferenceEquations.table_16_1_e
#print axioms HM.DifferenceEquations.stdNormalCdf
#print axioms HM.DifferenceEquations.sigmaY
#print axioms HM.DifferenceEquations.sigmaY_pos
#print axioms HM.DifferenceEquations.tauchenStep
#print axioms HM.DifferenceEquations.hmTauchen
#print axioms HM.DifferenceEquations.algorithm_16_4_1_grid
#print axioms HM.DifferenceEquations.algorithm_16_4_1_first
#print axioms HM.DifferenceEquations.algorithm_16_4_1_mid
#print axioms HM.DifferenceEquations.algorithm_16_4_1_last
#print axioms HM.DifferenceEquations.algorithm_16_4_1_markov
#print axioms HM.DifferenceEquations.algorithm_16_4_1_monotone
#print axioms HM.DifferenceEquations.hmRouwenhorst
#print axioms HM.DifferenceEquations.algorithm_16_4_2_P2
#print axioms HM.DifferenceEquations.hmRouwenhorst_eq
#print axioms HM.DifferenceEquations.rwGridHM
#print axioms HM.DifferenceEquations.rwGridHM_eq
#print axioms HM.DifferenceEquations.algorithm_16_4_2_matches
#print axioms HM.DifferenceEquations.rw_pow_moments
#print axioms HM.DifferenceEquations.rw_sum_coeff_mul_sq
#print axioms HM.DifferenceEquations.algorithm_16_4_2_cond_var
#print axioms HM.DifferenceEquations.rwGridPrinted
#print axioms HM.DifferenceEquations.algorithm_16_4_2_printed_grid_var
#print axioms HM.DifferenceEquations.algorithm_16_4_2_printed_grid_wrong
#print axioms HM.DifferenceEquations.linFilter
#print axioms HM.DifferenceEquations.linFilter_summable
#print axioms HM.DifferenceEquations.linFilter_bound
#print axioms HM.DifferenceEquations.linFilter_add
#print axioms HM.DifferenceEquations.linFilter_smul
#print axioms HM.DifferenceEquations.linFilter_oneSided
#print axioms HM.DifferenceEquations.hmK
#print axioms HM.DifferenceEquations.hmK_apply
#print axioms HM.DifferenceEquations.hpD_eq_zero
#print axioms HM.DifferenceEquations.hmK_gram
#print axioms HM.DifferenceEquations.hmA
#print axioms HM.DifferenceEquations.hmA_eq
#print axioms HM.DifferenceEquations.hmHPObj
#print axioms HM.DifferenceEquations.hmK_mulVec
#print axioms HM.DifferenceEquations.hm_pen_eq
#print axioms HM.DifferenceEquations.eq_16_18
#print axioms HM.DifferenceEquations.eq_16_19
#print axioms HM.DifferenceEquations.hmA_posDef
#print axioms HM.DifferenceEquations.hp_trend_unique
#print axioms HM.DifferenceEquations.hp_lambda_zero
#print axioms HM.DifferenceEquations.hp_lambda_infty
#print axioms HM.DifferenceEquations.hp_ols_constant_growth
#print axioms HM.DifferenceEquations.hmK_linear
#print axioms HM.DifferenceEquations.fn_13
#print axioms HM.DifferenceEquations.hp_cycle_linear_invariant
#print axioms HM.DifferenceEquations.hmA_pentadiagonal
#print axioms HM.DifferenceEquations.hmA_entry_02
#print axioms HM.DifferenceEquations.hmA_not_tridiagonal
#print axioms HM.DifferenceEquations.hp_penalty_not_series_growth
#print axioms HM.DifferenceEquations.hp_gain_strict
