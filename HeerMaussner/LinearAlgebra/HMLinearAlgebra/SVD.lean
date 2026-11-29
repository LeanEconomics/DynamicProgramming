/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMLinearAlgebra.Jordan

/-!
# The singular value decomposition and least squares

HM, §12.9.6, (12.39)–(12.40), pp. 743–744, for `X ∈ ℝ^{N×K}`, `N ≥ K`.

The existence of the full SVD (12.39) for an arbitrary matrix is beyond the text and deferred
(Mathlib has no matrix SVD). What the book derives from it is proved here, for an SVD supplied as
data, and the *thin* SVD of a full-column-rank `X` is constructed from the spectral theorem
(`svd_thin_exists`), so the hypotheses are met.

* `svdD σ`: the `N × K` matrix `D = [Σ; 0]`; `svd_full_to_thin`: `X = UDVᵀ` gives
  `X = U₁ΣVᵀ` with `U₁` the first `K` columns of `U` and `U₁ᵀU₁ = I`.
* `svd_thin_exists`: a full-column-rank `X` is `U₁ΣVᵀ` with `U₁ᵀU₁ = I`, `V` orthogonal and
  `σᵢ > 0`, where `σᵢ²` are the eigenvalues of `XᵀX`.
* `svd_gram`: `XᵀX = VΣᵀΣVᵀ = V diag(σᵢ²) Vᵀ`; `svd_eigen`: the columns of `V` are eigenvectors
  of `XᵀX` for `σᵢ²`; `svd_eigen_only`: every eigenvalue of `XᵀX` is some `σᵢ²`;
  `svd_sigma_sqrt`: `σᵢ = √(σᵢ²)`, the nonnegative square roots of the eigenvalues.
* `svd_ls`: the least squares solution `b = (XᵀX)⁻¹Xᵀy = VΣ⁻¹U₁ᵀy`.
* `svd_principal_components`: `Z = XV = U₁Σ`, so `zᵢⱼ = σⱼuᵢⱼ`; `svd_trunc_gram`: the first `r`
  columns satisfy `Z_rᵀZ_r = diag(σ₁², …, σ_r²)`; `eq_12_40`: the truncated estimator
  `b_r = VΣ_r⁻¹U₁ᵀy` is `V[d_r; 0]` with `d_r` the least squares coefficients of `y` on `Z_r`
  (`Z_rᵀZ_r d_r = Z_rᵀy`); `eq_12_40_full`: `r = K` gives `b`.
* `svd_cond_gram`: for `σ₁ ≥ ⋯ ≥ σ_K > 0` the eigenvalues of `XᵀX` lie in `[σ_K², σ₁²]` and both
  ends are attained, so the ratio of the largest to the smallest is `(σ₁/σ_K)²`.

**Corrections.** (i) The text measures the condition of `XᵀX` by `σ₁/σ_K`; that is the condition
number of `X`, while for `XᵀX` the ratio is `(σ₁/σ_K)²` (`svd_cond_printed_false`:
`X = diag(2, 1)` gives `4`, not `2`). (ii) "The entries of `Σ` are the positive square roots of
the eigenvalues of `AᵀA`": they are the nonnegative roots; a rank-deficient `A` has zero singular
values (`svd_zero_sigma`). (iii) "Using (12.9.6)" refers to equation (12.39).
-/

namespace HM.LinearAlgebra

open Matrix

/-- HM, (12.39), p. 743: the `N × K` matrix `D = [Σ; 0]` with `Σ = diag(σ₁, …, σ_K)`. -/
def svdD {N K : ℕ} (σ : Fin K → ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  of fun i j => if i.val = j.val then σ j else 0

/-- The first `K` columns `U₁` of `U`. -/
def svdU1 {N K : ℕ} (hKN : K ≤ N) (U : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  U.submatrix id (Fin.castLE hKN)

/-- `UD = U₁Σ`. -/
theorem svd_UD {N K : ℕ} (hKN : K ≤ N) (U : Matrix (Fin N) (Fin N) ℝ) (σ : Fin K → ℝ) :
    U * svdD σ = svdU1 hKN U * diagonal σ := by
  ext r j
  rw [mul_apply, mul_diagonal, Finset.sum_eq_single (Fin.castLE hKN j)]
  · simp [svdD, svdU1]
  · intro i _ hi
    have : i.val ≠ j.val := fun h => hi (Fin.ext h)
    simp [svdD, this]
  · simp

/-- HM, p. 743: a full SVD `X = UDVᵀ` (`UᵀU = I`) gives the thin form `X = U₁ΣVᵀ` with
`U₁ᵀU₁ = I`. -/
theorem svd_full_to_thin {N K : ℕ} (hKN : K ≤ N) {X : Matrix (Fin N) (Fin K) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin K) (Fin K) ℝ} {σ : Fin K → ℝ}
    (hU : Uᵀ * U = 1) (hX : X = U * svdD σ * Vᵀ) :
    X = svdU1 hKN U * diagonal σ * Vᵀ ∧ (svdU1 hKN U)ᵀ * svdU1 hKN U = 1 := by
  refine ⟨by rw [hX, svd_UD hKN], ?_⟩
  ext j k
  have := congrFun (congrFun hU (Fin.castLE hKN j)) (Fin.castLE hKN k)
  simp only [mul_apply, transpose_apply, svdU1, submatrix_apply, id] at this ⊢
  rw [this]
  simp [one_apply, Fin.ext_iff]

/-- HM, p. 743: `XᵀX = VΣᵀΣVᵀ = V diag(σᵢ²) Vᵀ`. -/
theorem svd_gram {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hX : X = U₁ * diagonal σ * Vᵀ) :
    Xᵀ * X = V * diagonal (fun j => σ j ^ 2) * Vᵀ := by
  rw [hX]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U₁ᵀ, hU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal σ),
    diagonal_mul_diagonal]
  congr 3
  funext j; ring

/-- HM, p. 743: the columns `vⱼ` of `V` are eigenvectors of `XᵀX` for `σⱼ²`. -/
theorem svd_eigen {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1) (hX : X = U₁ * diagonal σ * Vᵀ)
    (j : Fin K) : (Xᵀ * X) *ᵥ V.col j = (σ j ^ 2) • V.col j := by
  rw [svd_gram hU hX]
  have h : V * diagonal (fun j => σ j ^ 2) * Vᵀ * V = V * diagonal (fun j => σ j ^ 2) := by
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hc : (V * diagonal (fun j => σ j ^ 2) * Vᵀ) *ᵥ V.col j =
      ((V * diagonal (fun j => σ j ^ 2) * Vᵀ) * V).col j := by
    funext r; simp [mulVec, dotProduct, mul_apply, col_apply]
  rw [hc, h]
  funext r
  simp [col_apply, mul_diagonal, mul_comm]

/-- HM, p. 743: every eigenvalue of `XᵀX` is one of the `σⱼ²`. -/
theorem svd_eigen_only {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1) (hX : X = U₁ * diagonal σ * Vᵀ)
    {μ : ℝ} {v : Fin K → ℝ} (hv0 : v ≠ 0) (hv : (Xᵀ * X) *ᵥ v = μ • v) : ∃ j, μ = σ j ^ 2 := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  set w := Vᵀ *ᵥ v
  have hw0 : w ≠ 0 := fun h => hv0 (by
    have : V *ᵥ w = v := by simp only [w, mulVec_mulVec, hV', one_mulVec]
    rw [← this, h, mulVec_zero])
  have hdw : diagonal (fun j => σ j ^ 2) *ᵥ w = μ • w := by
    have h1 := congrArg (Vᵀ *ᵥ ·) hv
    simp only [svd_gram hU hX, mulVec_mulVec, mulVec_smul] at h1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul] at h1
    rw [← h1, mulVec_mulVec]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
  refine ⟨j, ?_⟩
  have := congrFun hdw j
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_right_cancel₀ hj this).symm

/-- HM, p. 743: the `σⱼ ≥ 0` are the nonnegative square roots of the eigenvalues `σⱼ²`. -/
theorem svd_sigma_sqrt (s : ℝ) (hs : 0 ≤ s) : s = Real.sqrt (s ^ 2) :=
  (Real.sqrt_sq hs).symm

/-- HM, p. 743: the singular values need not be positive: in any SVD of the zero matrix, `Σ = 0`. -/
theorem svd_zero_sigma {N K : ℕ} (hKN : K ≤ N) {U : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin K) (Fin K) ℝ} {σ : Fin K → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : (0 : Matrix (Fin N) (Fin K) ℝ) = U * svdD σ * Vᵀ) (j : Fin K) : σ j = 0 := by
  have hD : (svdD σ : Matrix (Fin N) (Fin K) ℝ) =
      Uᵀ * (U * (svdD σ : Matrix (Fin N) (Fin K) ℝ) * Vᵀ) * V := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hV,
      Matrix.mul_one]
  rw [← hX, Matrix.mul_zero, Matrix.zero_mul] at hD
  have := congrFun (congrFun hD (Fin.castLE hKN j)) j
  simpa [svdD] using this

/-- **Thin SVD** of a full-column-rank `X`: `X = U₁ΣVᵀ` with `U₁ᵀU₁ = I`, `VᵀV = VVᵀ = I`, and
`σⱼ > 0` the square roots of the eigenvalues of `XᵀX` (spectral theorem for `XᵀX`). -/
theorem svd_thin_exists {N K : ℕ} (X : Matrix (Fin N) (Fin K) ℝ)
    (hX : ∀ x, X *ᵥ x = 0 → x = 0) :
    ∃ (U₁ : Matrix (Fin N) (Fin K) ℝ) (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ),
      U₁ᵀ * U₁ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ (∀ j, 0 < σ j) ∧ X = U₁ * diagonal σ * Vᵀ := by
  have hsym : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hpd : IsPDQ (Xᵀ * X) := (btb_pd_iff X).1.2 hX
  have hP : (Xᵀ * X).PosDef := ((qf_pd_iff_posDef _ hsym).1).1 hpd
  have hH : (Xᵀ * X).IsHermitian := hP.1
  set V : Matrix (Fin K) (Fin K) ℝ := (hH.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
  set μ := hH.eigenvalues
  have hstar : star V = Vᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h1 : V * Vᵀ = 1 := by rw [← hstar]; exact Unitary.coe_mul_star_self _
  have h2 : Vᵀ * V = 1 := by rw [← hstar]; exact Unitary.coe_star_mul_self _
  have hspec : Xᵀ * X = V * diagonal μ * Vᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← hstar]
    convert this using 3
    simp [μ]
  have hpos : ∀ j, 0 < μ j := fun j => hP.eigenvalues_pos j
  set σ : Fin K → ℝ := fun j => Real.sqrt (μ j)
  have hσ : ∀ j, 0 < σ j := fun j => Real.sqrt_pos.2 (hpos j)
  set U₁ := X * V * diagonal (fun j => (σ j)⁻¹)
  refine ⟨U₁, V, σ, ?_, h2, h1, hσ, ?_⟩
  · have hVXXV : Vᵀ * (Xᵀ * X) * V = diagonal μ := by
      rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc,
        h2, Matrix.mul_one]
    simp only [U₁, transpose_mul, diagonal_transpose]
    calc diagonal (fun j => (σ j)⁻¹) * (Vᵀ * Xᵀ) * (X * V * diagonal fun j => (σ j)⁻¹)
        = diagonal (fun j => (σ j)⁻¹) * (Vᵀ * (Xᵀ * X) * V) * diagonal (fun j => (σ j)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hVXXV, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
          congr 1
          funext j
          have hs : σ j * σ j = μ j := Real.mul_self_sqrt (hpos j).le
          field_simp [(hσ j).ne']
          rw [← hs]; ring
  · simp only [U₁, Matrix.mul_assoc, diagonal_mul_diagonal]
    rw [show (fun j => (σ j)⁻¹ * σ j) = fun _ => (1 : ℝ) from
      funext fun j => inv_mul_cancel₀ (hσ j).ne', diagonal_one, Matrix.one_mul, h1,
      Matrix.mul_one]

/-- HM, p. 743: the least squares solution through the SVD, `b = (XᵀX)⁻¹Xᵀy = VΣ⁻¹U₁ᵀy`
(all `σⱼ ≠ 0`). -/
theorem svd_ls {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1) (hX : X = U₁ * diagonal σ * Vᵀ)
    (hσ : ∀ j, σ j ≠ 0) : (Xᵀ * X)⁻¹ * Xᵀ = V * diagonal (fun j => (σ j)⁻¹) * U₁ᵀ := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  set H := V * diagonal (fun j => ((σ j) ^ 2)⁻¹) * Vᵀ
  have hGH : (Xᵀ * X) * H = 1 := by
    rw [svd_gram hU hX]
    calc V * diagonal (fun j => σ j ^ 2) * Vᵀ * (V * diagonal (fun j => (σ j ^ 2)⁻¹) * Vᵀ)
        = V * (diagonal (fun j => σ j ^ 2) * (Vᵀ * V) * diagonal (fun j => (σ j ^ 2)⁻¹)) * Vᵀ :=
          by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hV, Matrix.mul_one, diagonal_mul_diagonal]
          rw [show (fun j => σ j ^ 2 * (σ j ^ 2)⁻¹) = fun _ => (1 : ℝ) from
            funext fun j => mul_inv_cancel₀ (pow_ne_zero 2 (hσ j)), diagonal_one,
            Matrix.mul_one, hV']
  rw [inv_eq_right_inv hGH, hX]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, H, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  congr 3
  funext j
  field_simp [hσ j]

/-- HM, p. 744: the principal components `Z = XV = U₁Σ`, so `zᵢⱼ = σⱼuᵢⱼ`. -/
theorem svd_principal_components {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ}
    {V : Matrix (Fin K) (Fin K) ℝ} {σ : Fin K → ℝ} (hV : Vᵀ * V = 1)
    (hX : X = U₁ * diagonal σ * Vᵀ) :
    X * V = U₁ * diagonal σ ∧ ∀ i j, (X * V) i j = σ j * U₁ i j := by
  have h : X * V = U₁ * diagonal σ := by rw [hX, Matrix.mul_assoc, hV, Matrix.mul_one]
  refine ⟨h, fun i j => ?_⟩
  rw [h, mul_diagonal, mul_comm]

/-- HM, p. 744: the first `r` principal components `Z_r` satisfy
`Z_rᵀZ_r = diag(σ₁², …, σ_r²)`, so `Z_r` has the singular values `σ₁, …, σ_r` (condition number
`σ₁/σ_r`). -/
theorem svd_trunc_gram {N K r : ℕ} (hr : r ≤ K) {X U₁ : Matrix (Fin N) (Fin K) ℝ}
    {V : Matrix (Fin K) (Fin K) ℝ} {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1)
    (hX : X = U₁ * diagonal σ * Vᵀ) :
    ((X * V).submatrix id (Fin.castLE hr))ᵀ * (X * V).submatrix id (Fin.castLE hr) =
      diagonal (fun k => σ (Fin.castLE hr k) ^ 2) := by
  have hZ := (svd_principal_components hV hX).2
  ext k l
  have hu := congrFun (congrFun hU (Fin.castLE hr k)) (Fin.castLE hr l)
  simp only [mul_apply, transpose_apply] at hu
  rw [mul_apply]
  simp only [transpose_apply, submatrix_apply, id, hZ]
  have : ∑ i, σ (Fin.castLE hr k) * U₁ i (Fin.castLE hr k) * (σ (Fin.castLE hr l) *
      U₁ i (Fin.castLE hr l)) = σ (Fin.castLE hr k) * σ (Fin.castLE hr l) *
        ∑ i, U₁ i (Fin.castLE hr k) * U₁ i (Fin.castLE hr l) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, hu]
  by_cases hkl : k = l
  · subst hkl; simp; ring
  · have : Fin.castLE hr k ≠ Fin.castLE hr l := fun h => hkl (Fin.castLE_injective hr h)
    simp [one_apply_ne this, diagonal_apply_ne _ hkl]

/-- **(12.40)** (HM, p. 744): the truncated estimator `b_r = VΣ_r⁻¹U₁ᵀy`, with `Σ_r⁻¹` the
diagonal of `1/σ₁, …, 1/σ_r, 0, …, 0`, is `V[d_r; 0]` where `d_r` is the least squares
coefficient vector of `y` on the first `r` principal components: `Z_rᵀZ_r d_r = Z_rᵀy`. -/
theorem eq_12_40 {N K r : ℕ} (hr : r ≤ K) {X U₁ : Matrix (Fin N) (Fin K) ℝ}
    {V : Matrix (Fin K) (Fin K) ℝ} {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1)
    (hX : X = U₁ * diagonal σ * Vᵀ) (hσ : ∀ j, σ j ≠ 0) (y : Fin N → ℝ) :
    let dr : Fin r → ℝ := fun k => (U₁ᵀ *ᵥ y) (Fin.castLE hr k) / σ (Fin.castLE hr k)
    let Zr := (X * V).submatrix id (Fin.castLE hr)
    (Zrᵀ * Zr) *ᵥ dr = Zrᵀ *ᵥ y ∧
      (V * diagonal (fun j => if j.val < r then (σ j)⁻¹ else 0) * U₁ᵀ) *ᵥ y =
        V *ᵥ (fun j => if h : j.val < r then dr ⟨j.val, h⟩ else 0) := by
  intro dr Zr
  have hZ := (svd_principal_components hV hX).2
  refine ⟨?_, ?_⟩
  · funext k
    rw [svd_trunc_gram hr hU hV hX, mulVec_diagonal]
    simp only [dr, Zr, mulVec, dotProduct, transpose_apply, submatrix_apply, id, hZ]
    rw [show (fun x => σ (Fin.castLE hr k) * U₁ x (Fin.castLE hr k) * y x) =
      fun x => σ (Fin.castLE hr k) * (U₁ x (Fin.castLE hr k) * y x) from
        funext fun x => by ring, ← Finset.mul_sum]
    field_simp [hσ (Fin.castLE hr k)]
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    funext j
    rw [mulVec_diagonal]
    by_cases hj : j.val < r
    · simp only [hj, ↓reduceIte, ↓reduceDIte, dr]
      rw [div_eq_inv_mul]
      rfl
    · simp [hj]

/-- HM, p. 744: with `r = K` the truncated estimator is the least squares solution `b`. -/
theorem eq_12_40_full {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1) (hX : X = U₁ * diagonal σ * Vᵀ)
    (hσ : ∀ j, σ j ≠ 0) :
    V * diagonal (fun j : Fin K => if j.val < K then (σ j)⁻¹ else 0) * U₁ᵀ =
      (Xᵀ * X)⁻¹ * Xᵀ := by
  rw [svd_ls hU hV hX hσ]
  congr 3
  funext j
  simp [j.2]

/-- HM, p. 744, corrected: for `σ₁ ≥ ⋯ ≥ σ_K > 0` every eigenvalue of `XᵀX` lies in
`[σ_K², σ₁²]`, both ends are eigenvalues, and their ratio is `(σ₁/σ_K)²`, the square of the
book's `σ₁/σ_K`. -/
theorem svd_cond_gram {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin (K + 1)) ℝ}
    {V : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ} {σ : Fin (K + 1) → ℝ} (hU : U₁ᵀ * U₁ = 1)
    (hV : Vᵀ * V = 1) (hX : X = U₁ * diagonal σ * Vᵀ) (hanti : Antitone σ)
    (hpos : 0 < σ (Fin.last K)) :
    (∀ (μ : ℝ) (v : Fin (K + 1) → ℝ), v ≠ 0 → (Xᵀ * X) *ᵥ v = μ • v →
        σ (Fin.last K) ^ 2 ≤ μ ∧ μ ≤ σ 0 ^ 2) ∧
      (Xᵀ * X) *ᵥ V.col 0 = (σ 0 ^ 2) • V.col 0 ∧
      (Xᵀ * X) *ᵥ V.col (Fin.last K) = (σ (Fin.last K) ^ 2) • V.col (Fin.last K) ∧
      σ 0 ^ 2 / σ (Fin.last K) ^ 2 = (σ 0 / σ (Fin.last K)) ^ 2 := by
  refine ⟨fun μ v hv0 hv => ?_, svd_eigen hU hV hX 0, svd_eigen hU hV hX _, by ring⟩
  obtain ⟨j, rfl⟩ := svd_eigen_only hU hV hX hv0 hv
  have h1 : σ (Fin.last K) ≤ σ j := hanti (Fin.le_last j)
  have h2 : σ j ≤ σ 0 := hanti (Fin.zero_le j)
  have h3 : 0 ≤ σ j := hpos.le.trans h1
  exact ⟨pow_le_pow_left₀ hpos.le h1 2, pow_le_pow_left₀ h3 h2 2⟩

/-- HM, p. 744, as printed, the condition of `XᵀX` is not `σ₁/σ_K`: for `X = diag(2, 1)`
(`U₁ = V = I`, `σ = (2, 1)`) the eigenvalues of `XᵀX` are `4` and `1`, ratio `4 ≠ 2 = σ₁/σ₂`. -/
theorem svd_cond_printed_false :
    let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    (Xᵀ * X) *ᵥ ![1, 0] = (4 : ℝ) • ![1, 0] ∧ (Xᵀ * X) *ᵥ ![0, 1] = (1 : ℝ) • ![0, 1] ∧
      (4 : ℝ) / 1 ≠ 2 / 1 := by
  intro X
  refine ⟨?_, ?_, by norm_num⟩ <;>
  · funext i; fin_cases i <;>
      simp [X, mulVec, dotProduct, mul_apply, diagonal_apply] <;> norm_num

end HM.LinearAlgebra
