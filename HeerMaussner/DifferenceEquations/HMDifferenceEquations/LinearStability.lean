/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import DifferenceEquations.LinearSystems
import DifferenceEquations.RealSplitting
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Algebra.Module.FiniteDimension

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
