/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSLinearQuadraticDP.Stability
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The Lagrangian formulation, the symplectic matrix and `P = V₂₁V₁₁⁻¹`

Ljungqvist and Sargent (LS), §5.5, pp. 138–142.

* The first-order conditions (5.5.2) and the envelope condition `μ₀ = Rx₀ + A'μ₁` hold along the
  optimal path with `μ_t = Px_t` (`eq_5_5_2`); the Riccati equation reads
  `P = R + A'P(A − BF)` (`lag_ric_eq`).
* The system `L(x_{t+1}, μ_{t+1}) = N(x_t, μ_t)` (`eq_5_5_3_system`), `L` invertible iff `A` is
  (`lag_det_L`), and `M = L⁻¹N` is the displayed block matrix (5.5.4) (`eq_5_5_4`).
* `M` is symplectic, `MJM' = J` (5.5.5), with Mathlib's `J = [[0, −I], [I, 0]]` and
  `symplecticGroup` (`eq_5_5_5`); for every symplectic `M`: `J⁻¹ = J' = −J`, (5.5.6)
  `M' = J⁻¹M⁻¹J` (`eq_5_5_6`), `M` and `M⁻¹` have the same characteristic polynomial
  (`symp_det_inv`), and the eigenvalues come in reciprocal pairs (`symp_reciprocal`,
  `eq_5_5_reciprocal`).
* The triangularisation (5.5.8)–(5.5.9): `Mᵗ = VWᵗV⁻¹` (`eq_5_5_8`) and the powers of a block
  triangular `W` (`eq_5_5_9`), with the recursion for `W_{12,t}` corrected (`w12`,
  `eq_5_5_9_printed_false`).
* The invariant-subspace solution (beyond the text in the strength proved, decision 5): if
  `MV = VW` with `W` block upper triangular, every eigenvalue of `W₂₂` outside the unit circle and
  `V₁₁` invertible, and `M` maps the graph of `P` into itself with a stable restriction, then
  `P = V₂₁V₁₁⁻¹` and the stable set `{y₀ : Mᵗy₀ → 0}` is the graph of `P`
  (`lag_stable_graph`); the identity `−(V²²)⁻¹V²¹ = V₂₁V₁₁⁻¹` (`eq_5_5_12_identity`); for the
  regulator `M` maps the graph of the Riccati solution into itself with restriction `A − BF`
  (`lag_M_graph`), hence (5.5.13) `P = V₂₁V₁₁⁻¹` (`eq_5_5_13`).

**Corrections.** p. 140: the recursion `W_{12,t} = W₁₁^{t−1}W_{12,t−1} + W_{12,t−1}W₂₂^{t−1}` is
false for `t ≥ 3`; the correct one is `W_{12,t} = W₁₁W_{12,t−1} + W₁₂W₂₂^{t−1}`
(`eq_5_5_9_printed_false`, `eq_5_5_9`). p. 138: the envelope condition is the `t = 0` counterpart
of the second equation of (5.5.2), not of (5.5.1). The stability of `W₁₁` is not needed for
(5.5.13); only the instability of `W₂₂` and the invertibility of `V₁₁` are.
-/

namespace LS.LinearQuadraticDP

open Matrix Filter Topology
open Miao.LinearQuadratic

variable {X U : Type*} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]

/-! ### The first-order conditions (5.5.2) -/

omit [DecidableEq X] in
/-- LS, p. 138: at `F = (Q + B'PB)⁻¹B'PA` the Riccati operator (5.2.6) is
`R + A'P(A − BF)`. -/
theorem lag_ric_eq (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ) (Q : Matrix U U ℝ)
    (P : Matrix X X ℝ) : ric 1 A B R Q P = R + Aᵀ * P * (A - B * gainF 1 A B Q P) := by
  simp only [ric, gainF, one_smul, one_pow, Matrix.mul_sub, Matrix.mul_assoc]
  abel

omit [DecidableEq X] in
/-- LS, (5.5.2), p. 138, and the envelope condition: if `P = ric(P)` (undiscounted) with
`Q + B'PB` invertible, then along the optimal path `x_{t+1} = (A − BF)x_t`, `u_t = −Fx_t`, with
`μ_t = Px_t`, the first-order conditions `Qu_t + B'μ_{t+1} = 0` and `μ_t = Rx_t + A'μ_{t+1}` hold
(at `t = 0` the second is the envelope condition `μ₀ = Rx₀ + A'μ₁`). -/
theorem eq_5_5_2 (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ) (Q : Matrix U U ℝ)
    {P : Matrix X X ℝ} (hu : IsUnit (Q + (1 : ℝ) • (Bᵀ * P * B)).det)
    (hfix : ric 1 A B R Q P = P) (x : X → ℝ) :
    Q *ᵥ (-(gainF 1 A B Q P *ᵥ x)) + Bᵀ *ᵥ (P *ᵥ ((A - B * gainF 1 A B Q P) *ᵥ x)) = 0 ∧
      P *ᵥ x = R *ᵥ x + Aᵀ *ᵥ (P *ᵥ ((A - B * gainF 1 A B Q P) *ᵥ x)) := by
  have hstep : (A - B * gainF 1 A B Q P) *ᵥ x = A *ᵥ x + B *ᵥ (-(gainF 1 A B Q P *ᵥ x)) := by
    rw [sub_mulVec, mulVec_neg, ← mulVec_mulVec, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · have h := ((eq_5_4_1 A B Q hu x (-(gainF 1 A B Q P *ᵥ x))
      (P *ᵥ (A *ᵥ x + B *ᵥ (-(gainF 1 A B Q P *ᵥ x))))).2 ⟨rfl, rfl⟩).1
    rw [← smul_add, smul_eq_zero] at h
    rw [hstep]
    exact h.resolve_left two_ne_zero
  · conv_lhs => rw [← hfix, lag_ric_eq]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

/-! ### The matrices `L`, `N`, `M` -/

/-- LS, p. 139: `L = [[I, BQ⁻¹B'], [0, A']]`. -/
noncomputable def lagL (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ) :
    Matrix (X ⊕ X) (X ⊕ X) ℝ :=
  fromBlocks 1 (B * Q⁻¹ * Bᵀ) 0 Aᵀ

/-- LS, p. 139: `N = [[A, 0], [−R, I]]`. -/
def lagN (A R : Matrix X X ℝ) : Matrix (X ⊕ X) (X ⊕ X) ℝ :=
  fromBlocks A 0 (-R) 1

/-- LS, (5.5.4), p. 139:
`M = [[A + BQ⁻¹B'A'⁻¹R, −BQ⁻¹B'A'⁻¹], [−A'⁻¹R, A'⁻¹]]`. -/
noncomputable def lagM (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) : Matrix (X ⊕ X) (X ⊕ X) ℝ :=
  fromBlocks (A + B * Q⁻¹ * Bᵀ * (Aᵀ)⁻¹ * R) (-(B * Q⁻¹ * Bᵀ * (Aᵀ)⁻¹)) (-((Aᵀ)⁻¹ * R)) (Aᵀ)⁻¹

/-- LS, p. 138: with `Q` invertible, the first equation of (5.5.2) gives `u_t = −Q⁻¹B'μ_{t+1}`;
substituted into the transition, the system (5.5.2) becomes
`L(x_{t+1}, μ_{t+1}) = N(x_t, μ_t)`. -/
theorem eq_5_5_3_system (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    {Q : Matrix U U ℝ} (hQ : IsUnit Q.det) (x x' μ μ' : X → ℝ) (u : U → ℝ)
    (hx : x' = A *ᵥ x + B *ᵥ u) (hu : Q *ᵥ u + Bᵀ *ᵥ μ' = 0) (hμ : μ = R *ᵥ x + Aᵀ *ᵥ μ') :
    lagL A B Q *ᵥ Sum.elim x' μ' = lagN A R *ᵥ Sum.elim x μ := by
  have hu' : u = -((Q⁻¹ * Bᵀ) *ᵥ μ') := by
    have := congrArg (fun v => Q⁻¹ *ᵥ v) hu
    simp only [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hQ, one_mulVec, mulVec_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  simp only [lagL, lagN, fromBlocks_mulVec]
  congr 1
  · funext i
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, one_mulVec, zero_mulVec, add_zero]
    rw [hx, hu']
    simp only [mulVec_neg, ← mulVec_mulVec, Pi.add_apply, Pi.neg_apply]
    ring
  · funext i
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, one_mulVec, zero_mulVec, zero_add]
    rw [hμ]
    simp only [Pi.add_apply, neg_mulVec, Pi.neg_apply]
    ring

/-- LS, p. 139: `det L = det A`, so `L` has full rank iff `A` has. -/
theorem lag_det_L (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ) :
    (lagL A B Q).det = A.det := by
  rw [lagL, det_fromBlocks_zero₂₁, det_one, one_mul, det_transpose]

/-- LS, (5.5.4), p. 139: for invertible `A` and `Q`, `LM = N`, so `M = L⁻¹N`. -/
theorem eq_5_5_4 (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ) (Q : Matrix U U ℝ)
    (hA : IsUnit A.det) :
    lagL A B Q * lagM A B R Q = lagN A R ∧ lagM A B R Q = (lagL A B Q)⁻¹ * lagN A R := by
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  have hLM : lagL A B Q * lagM A B R Q = lagN A R := by
    simp only [lagL, lagM, lagN, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, zero_add,
      Matrix.mul_neg, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hAt,
      mul_nonsing_inv _ hAt, neg_zero]
    congr 1 <;> abel
  refine ⟨hLM, ?_⟩
  have hL : IsUnit (lagL A B Q).det := by rwa [lag_det_L]
  rw [← hLM, nonsing_inv_mul_cancel_left _ _ hL]

/-! ### Symplecticity (5.5.5)–(5.5.6) -/

omit [Fintype X] [DecidableEq X] in
/-- `BQ⁻¹B'` is symmetric when `Q` is. -/
theorem lag_S_symm (B : Matrix X U ℝ) {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) :
    (B * Q⁻¹ * Bᵀ)ᵀ = B * Q⁻¹ * Bᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, hQ,
    Matrix.mul_assoc]

/-- LS, (5.5.5), p. 139: for invertible `A`, invertible symmetric `Q` and symmetric `R`, the
matrix `M` of (5.5.4) is symplectic: `MJM' = J` with `J = [[0, −I], [I, 0]]`. -/
theorem eq_5_5_5 (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : Rᵀ = R)
    {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) (hA : IsUnit A.det) :
    lagM A B R Q ∈ symplecticGroup X ℝ := by
  rw [SymplecticGroup.mem_iff]
  have hS := lag_S_symm B hQ
  have hLJL : lagL A B Q * J X ℝ * (lagL A B Q)ᵀ = fromBlocks 0 (-A) Aᵀ 0 := by
    simp only [lagL, J, fromBlocks_transpose, fromBlocks_multiply, hS, transpose_one,
      transpose_zero, transpose_transpose, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, add_neg_cancel,
      neg_zero]
  have hNJN : lagN A R * J X ℝ * (lagN A R)ᵀ = fromBlocks 0 (-A) Aᵀ 0 := by
    simp only [lagN, J, fromBlocks_transpose, fromBlocks_multiply, hR, transpose_one,
      transpose_zero, transpose_neg, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_neg, neg_neg, add_zero, zero_add, neg_add_cancel, neg_zero]
  have hL : IsUnit (lagL A B Q).det := by rwa [lag_det_L]
  have hLt : IsUnit (lagL A B Q)ᵀ.det := by rwa [det_transpose]
  rw [(eq_5_5_4 A B R Q hA).2, transpose_mul, transpose_nonsing_inv]
  calc (lagL A B Q)⁻¹ * lagN A R * J X ℝ * ((lagN A R)ᵀ * ((lagL A B Q)ᵀ)⁻¹)
      = (lagL A B Q)⁻¹ * (lagN A R * J X ℝ * (lagN A R)ᵀ) * ((lagL A B Q)ᵀ)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (lagL A B Q)⁻¹ * (lagL A B Q * J X ℝ * (lagL A B Q)ᵀ) * ((lagL A B Q)ᵀ)⁻¹ := by
        rw [hNJN, hLJL]
    _ = J X ℝ := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv _ hLt, Matrix.mul_one]
        rw [nonsing_inv_mul_cancel_left _ _ hL]

variable {l K : Type*} [Fintype l] [DecidableEq l] [Field K]

omit [Fintype l] in
/-- LS, p. 139: `J⁻¹ = J' = −J`. -/
theorem symp_J_inv [Fintype l] : (J l K)⁻¹ = (J l K)ᵀ ∧ (J l K)ᵀ = -J l K :=
  ⟨by rw [J_inv, J_transpose], J_transpose l K⟩

/-- LS, (5.5.6), p. 139: for a symplectic `M`, `M' = J⁻¹M⁻¹J`. -/
theorem eq_5_5_6 {M : Matrix (l ⊕ l) (l ⊕ l) K} (hM : M ∈ symplecticGroup l K) :
    Mᵀ = (J l K)⁻¹ * M⁻¹ * J l K := by
  rw [SymplecticGroup.inv_eq_symplectic_inv M hM, J_inv]
  have hJ := J_squared l K
  calc Mᵀ = (J l K * J l K) * Mᵀ * (J l K * J l K) := by
        rw [hJ, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg]
    _ = -J l K * (-J l K * Mᵀ * J l K) * J l K := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- LS, p. 139 (`M'` is similar to `M⁻¹`): a symplectic `M` and its inverse have the same
characteristic polynomial, `det(μI − M⁻¹) = det(μI − M)` for every `μ`. -/
theorem symp_det_inv {M : Matrix (l ⊕ l) (l ⊕ l) K} (hM : M ∈ symplecticGroup l K) (μ : K) :
    (μ • (1 : Matrix (l ⊕ l) (l ⊕ l) K) - M⁻¹).det = (μ • 1 - M).det := by
  have hJ : IsUnit (J l K) := (isUnit_iff_isUnit_det _).2 (isUnit_det_J l K)
  have hJd : IsUnit (J l K).det := isUnit_det_J l K
  have hMi : M⁻¹ = J l K * Mᵀ * (J l K)⁻¹ := by
    rw [eq_5_5_6 hM]
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hJd, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hJd, Matrix.mul_one]
  have hconj : μ • (1 : Matrix (l ⊕ l) (l ⊕ l) K) - M⁻¹ =
      J l K * (μ • 1 - Mᵀ) * (J l K)⁻¹ := by
    rw [hMi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      mul_nonsing_inv _ hJd]
  rw [hconj, det_conj hJ, ← det_transpose, transpose_sub, transpose_transpose, transpose_smul,
    transpose_one]

/-- LS, p. 140: the eigenvalues of a symplectic matrix occur in reciprocal pairs: if
`det(λI − M) = 0` then `λ ≠ 0` and `det(λ⁻¹I − M) = 0`. -/
theorem symp_reciprocal {M : Matrix (l ⊕ l) (l ⊕ l) K} (hM : M ∈ symplecticGroup l K) {lam : K}
    (h : (lam • (1 : Matrix (l ⊕ l) (l ⊕ l) K) - M).det = 0) :
    lam ≠ 0 ∧ (lam⁻¹ • (1 : Matrix (l ⊕ l) (l ⊕ l) K) - M).det = 0 := by
  have hdet := SymplecticGroup.det_eq_one hM
  have hMd : IsUnit M.det := by rw [hdet]; exact isUnit_one
  have hl : lam ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_sub, det_neg, hdet, mul_one] at h
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h
  refine ⟨hl, ?_⟩
  rw [← symp_det_inv hM]
  have hfac : lam⁻¹ • (1 : Matrix (l ⊕ l) (l ⊕ l) K) - M⁻¹ =
      -(lam⁻¹ • M⁻¹) * (lam • 1 - M) := by
    rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, inv_mul_cancel₀ hl, one_smul, Matrix.smul_mul, nonsing_inv_mul _ hMd, neg_sub]
  rw [hfac, det_mul, h, mul_zero]

/-- LS, p. 140, for the regulator: with `A` invertible, `Q` invertible symmetric and `R`
symmetric, every (complex) eigenvalue `λ` of `M` is nonzero and `λ⁻¹` is an eigenvalue too. -/
theorem eq_5_5_reciprocal (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ}
    (hR : Rᵀ = R) {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) (hA : IsUnit A.det) {lam : ℂ}
    (h : (lam • (1 : Matrix (X ⊕ X) (X ⊕ X) ℂ) - (lagM A B R Q).map Complex.ofRealHom).det =
      0) :
    lam ≠ 0 ∧
      (lam⁻¹ • (1 : Matrix (X ⊕ X) (X ⊕ X) ℂ) - (lagM A B R Q).map Complex.ofRealHom).det = 0 :=
  symp_reciprocal (SymplecticGroup.map_mem (eq_5_5_5 A B hR hQ hA) Complex.ofRealHom) h

/-! ### Triangularisation (5.5.8)–(5.5.9) -/

omit [Fintype X] [DecidableEq X] in
/-- LS, (5.5.8), p. 140: if `V⁻¹MV = W`, i.e. `MV = VW`, then `MᵗV = VWᵗ`, so
`y_t = Mᵗy₀ = VWᵗV⁻¹y₀`. -/
theorem eq_5_5_8 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M V W : Matrix ι ι R} (hMV : M * V = V * W) (t : ℕ) : M ^ t * V = V * W ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Matrix.mul_assoc, hMV, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      pow_succ]

/-- LS, p. 140 (corrected): the upper-right blocks `W_{12,t}` of the powers of a block upper
triangular matrix: `W_{12,0} = 0`, `W_{12,t+1} = W₁₁W_{12,t} + W₁₂W₂₂ᵗ`. -/
def w12 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (W11 W12 W22 : Matrix ι ι R) :
    ℕ → Matrix ι ι R
  | 0 => 0
  | t + 1 => W11 * w12 W11 W12 W22 t + W12 * W22 ^ t

omit [Fintype X] [DecidableEq X] in
/-- LS, (5.5.9), p. 140: `[[W₁₁, W₁₂], [0, W₂₂]]ᵗ = [[W₁₁ᵗ, W_{12,t}], [0, W₂₂ᵗ]]`, with
`W_{12,1} = W₁₂` and `W_{12,t} = W₁₁W_{12,t−1} + W₁₂W₂₂^{t−1}`. -/
theorem eq_5_5_9 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (W11 W12 W22 : Matrix ι ι R) (t : ℕ) :
    (fromBlocks W11 W12 0 W22) ^ t = fromBlocks (W11 ^ t) (w12 W11 W12 W22 t) 0 (W22 ^ t) ∧
      w12 W11 W12 W22 1 = W12 := by
  refine ⟨?_, by simp [w12]⟩
  induction t with
  | zero => simp [w12, fromBlocks_one]
  | succ t ih =>
    rw [pow_succ', ih, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, w12, pow_succ']

/-- LS, p. 140: the printed recursion `W_{12,t} = W₁₁^{t−1}W_{12,t−1} + W_{12,t−1}W₂₂^{t−1}` is
false: for the scalar blocks `W₁₁ = 2`, `W₁₂ = 1`, `W₂₂ = 3` it gives `W_{12,3} = 65`, while the
upper-right entry of `W³` is `19`. -/
theorem eq_5_5_9_printed_false :
    let W11 : Matrix (Fin 1) (Fin 1) ℝ := 2
    let W12 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W22 : Matrix (Fin 1) (Fin 1) ℝ := 3
    let b2 := W11 ^ 1 * W12 + W12 * W22 ^ 1
    let b3 := W11 ^ 2 * b2 + b2 * W22 ^ 2
    w12 W11 W12 W22 3 = 19 ∧ b3 = 65 ∧ b3 ≠ w12 W11 W12 W22 3 := by
  intro W11 W12 W22 b2 b3
  have h1 : w12 W11 W12 W22 3 = 19 := by
    simp only [w12, W11, W12, W22]
    norm_num
  have h2 : b3 = 65 := by
    simp only [b3, b2, W11, W12, W22]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.ofNat_apply] at this

/-! ### The invariant-subspace solution (5.5.10)–(5.5.13) -/

omit [DecidableEq X] in
/-- Powers of an unstable block: if `W₂₂⁻¹` is stable and `W₂₂ᵗz_t → 0`... the constant vector
`z` with `W₂₂ᵗz → 0` is zero (an unstable block forces its coordinate to vanish). -/
theorem lag_unstable_zero [DecidableEq X] {W22 : Matrix X X ℝ} (hW : IsUnit W22.det)
    (hWs : ls_Stable W22⁻¹) {z : X → ℝ} (hz : Tendsto (fun t => (W22 ^ t) *ᵥ z) atTop (𝓝 0)) :
    z = 0 := by
  obtain ⟨K, a, ha0, ha1, -, hK⟩ := hasGeomDecay_of_isStableMatrix _ hWs
  have hpow : ∀ t, (W22⁻¹) ^ t * W22 ^ t = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc W22⁻¹, nonsing_inv_mul _ hW,
        Matrix.one_mul, ih]
  have hz' : ∀ t, z = ((W22⁻¹) ^ t) *ᵥ ((W22 ^ t) *ᵥ z) := fun t => by
    rw [mulVec_mulVec, hpow, one_mulVec]
  have hlim : Tendsto (fun t => ((W22⁻¹) ^ t) *ᵥ ((W22 ^ t) *ᵥ z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => hK t _) ?_
    have h1 : Tendsto (fun t : ℕ => K * a ^ t) atTop (𝓝 (K * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul K
    have h2 : Tendsto (fun t => ‖(W22 ^ t) *ᵥ z‖) atTop (𝓝 0) := by
      simpa using hz.norm
    simpa using h1.mul h2
  have hc : Tendsto (fun _ : ℕ => z) atTop (𝓝 0) := hlim.congr fun t => (hz' t).symm
  exact tendsto_nhds_unique tendsto_const_nhds hc

omit [DecidableEq X] in
/-- LS, pp. 140–141, the stability argument: let `MV = VW` with `V = [[V₁₁, V₁₂], [V₂₁, V₂₂]]`
invertible, `W = [[W₁₁, W₁₂], [0, W₂₂]]` and every eigenvalue of `W₂₂` greater than one in
modulus. If `Mᵗy₀ → 0`, then `y*₂₀ = (V⁻¹y₀)₂ = 0`, so `y₀ = [V₁₁; V₂₁]y*₁₀` lies in the column
space of `[V₁₁; V₂₁]`. -/
theorem lag_stable_coord [DecidableEq X] {M : Matrix (X ⊕ X) (X ⊕ X) ℝ}
    {V11 V12 V21 V22 W11 W12 W22 : Matrix X X ℝ}
    (hV : IsUnit (fromBlocks V11 V12 V21 V22).det)
    (hMV : M * fromBlocks V11 V12 V21 V22 =
      fromBlocks V11 V12 V21 V22 * fromBlocks W11 W12 0 W22)
    (hW22 : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (W22.map Complex.ofRealHom)) μ →
      1 < ‖μ‖)
    {y : X ⊕ X → ℝ} (hy : Tendsto (fun t => (M ^ t) *ᵥ y) atTop (𝓝 0)) :
    ∃ z : X → ℝ, y = Sum.elim (V11 *ᵥ z) (V21 *ᵥ z) := by
  set V := fromBlocks V11 V12 V21 V22
  obtain ⟨hWu, hWs⟩ := isStableMatrix_inv W22 hW22
  set zs := V⁻¹ *ᵥ y
  have hconj : ∀ t, V⁻¹ * M ^ t = (fromBlocks W11 W12 0 W22) ^ t * V⁻¹ := by
    intro t
    have h := eq_5_5_8 hMV t
    calc V⁻¹ * M ^ t = V⁻¹ * (M ^ t * V) * V⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hV, Matrix.mul_one]
      _ = (fromBlocks W11 W12 0 W22) ^ t * V⁻¹ := by
          rw [h, nonsing_inv_mul_cancel_left _ _ hV]
  have hcomp : ∀ t, (V⁻¹ *ᵥ ((M ^ t) *ᵥ y)) ∘ Sum.inr = (W22 ^ t) *ᵥ (zs ∘ Sum.inr) := by
    intro t
    rw [mulVec_mulVec, hconj t, ← mulVec_mulVec, (eq_5_5_9 W11 W12 W22 t).1, fromBlocks_mulVec]
    simp only [zero_mulVec, zero_add, Sum.elim_comp_inr]
    rfl
  have hlim : Tendsto (fun t => (V⁻¹ *ᵥ ((M ^ t) *ᵥ y)) ∘ Sum.inr) atTop (𝓝 0) := by
    have h := ls_tendsto_mulVec_zero V⁻¹ hy
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 h (Sum.inr i)
  simp only [hcomp] at hlim
  have h0 := lag_unstable_zero hWu hWs hlim
  refine ⟨zs ∘ Sum.inl, ?_⟩
  have hy' : y = V *ᵥ zs := by rw [mulVec_mulVec, mul_nonsing_inv _ hV, one_mulVec]
  rw [hy', fromBlocks_mulVec, h0]
  simp only [mulVec_zero, add_zero]

omit [DecidableEq X] in
/-- **The invariant-subspace solution** (LS, pp. 140–141, (5.5.10)–(5.5.13); beyond the text in
the strength proved, decision 5). Let `MV = VW` with `V` invertible, `W` block upper
triangular, every eigenvalue of `W₂₂` greater than one in modulus, and `V₁₁` invertible. If `M`
maps the graph of `P` into itself, `M(x, Px) = (Γx, PΓx)` with `Γ` stable, then
`P = V₂₁V₁₁⁻¹`, and the stable set `{y₀ : Mᵗy₀ → 0}` is exactly the graph `{(x, Px)}`. -/
theorem lag_stable_graph [DecidableEq X] {M : Matrix (X ⊕ X) (X ⊕ X) ℝ}
    {V11 V12 V21 V22 W11 W12 W22 : Matrix X X ℝ}
    (hV : IsUnit (fromBlocks V11 V12 V21 V22).det)
    (hMV : M * fromBlocks V11 V12 V21 V22 =
      fromBlocks V11 V12 V21 V22 * fromBlocks W11 W12 0 W22)
    (hW22 : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (W22.map Complex.ofRealHom)) μ →
      1 < ‖μ‖)
    (hV11 : IsUnit V11.det) {P Γ : Matrix X X ℝ} (hΓ : ls_Stable Γ)
    (hinv : ∀ x, M *ᵥ Sum.elim x (P *ᵥ x) = Sum.elim (Γ *ᵥ x) (P *ᵥ (Γ *ᵥ x))) :
    P = V21 * V11⁻¹ ∧ ∀ y : X ⊕ X → ℝ,
      Tendsto (fun t => (M ^ t) *ᵥ y) atTop (𝓝 0) ↔ ∃ x, y = Sum.elim x (P *ᵥ x) := by
  have hpath : ∀ x t, (M ^ t) *ᵥ Sum.elim x (P *ᵥ x) =
      Sum.elim ((Γ ^ t) *ᵥ x) (P *ᵥ ((Γ ^ t) *ᵥ x)) := by
    intro x t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← mulVec_mulVec, ih, hinv, mulVec_mulVec, ← pow_succ']
  have hgraph : ∀ x, Tendsto (fun t => (M ^ t) *ᵥ Sum.elim x (P *ᵥ x)) atTop (𝓝 0) := by
    intro x
    simp only [hpath]
    have h1 := (ls_stable_iff_tendsto Γ).1 hΓ x
    have h2 := ls_tendsto_mulVec_zero P h1
    refine tendsto_pi_nhds.2 fun i => ?_
    cases i with
    | inl i => simpa using tendsto_pi_nhds.1 h1 i
    | inr i => simpa using tendsto_pi_nhds.1 h2 i
  have hP : P = V21 * V11⁻¹ := by
    have hx : ∀ x, P *ᵥ x = (V21 * V11⁻¹) *ᵥ x := by
      intro x
      obtain ⟨z, hz⟩ := lag_stable_coord hV hMV hW22 (hgraph x)
      have h1 : x = V11 *ᵥ z := funext fun i => by simpa using congrFun hz (Sum.inl i)
      have h2 : P *ᵥ x = V21 *ᵥ z := by
        have := congrFun hz
        exact funext fun i => by simpa using this (Sum.inr i)
      rw [h2, h1, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hV11, Matrix.mul_one]
    ext i j
    have := congrFun (hx (Pi.single j 1)) i
    simpa [mulVec_single_one] using this
  refine ⟨hP, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := lag_stable_coord hV hMV hW22 hy
    refine ⟨V11 *ᵥ z, ?_⟩
    rw [hP, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hV11, Matrix.mul_one]
  · rintro ⟨x, rfl⟩
    exact hgraph x

omit [DecidableEq X] in
/-- LS, (5.5.10)–(5.5.12), p. 141: write `V⁻¹ = [[V¹¹, V¹²], [V²¹, V²²]]`. Since
`V²¹V₁₁ + V²²V₂₁ = 0` (the second row block of `V⁻¹V = I`), for invertible `V²²` and `V₁₁`:
`−(V²²)⁻¹V²¹ = V₂₁V₁₁⁻¹`, and `y*₂₀ = V²¹x₀ + V²²μ₀ = 0` iff `μ₀ = V₂₁V₁₁⁻¹x₀`. -/
theorem eq_5_5_12_identity [DecidableEq X] {V11 V12 V21 V22 Vi11 Vi12 Vi21 Vi22 : Matrix X X ℝ}
    (hVV : fromBlocks Vi11 Vi12 Vi21 Vi22 * fromBlocks V11 V12 V21 V22 = 1)
    (hV11 : IsUnit V11.det) (hVi22 : IsUnit Vi22.det) :
    -(Vi22⁻¹ * Vi21) = V21 * V11⁻¹ ∧
      ∀ x μ : X → ℝ, Vi21 *ᵥ x + Vi22 *ᵥ μ = 0 ↔ μ = (V21 * V11⁻¹) *ᵥ x := by
  have h21 : Vi21 * V11 + Vi22 * V21 = 0 := by
    have := congrArg Matrix.toBlocks₂₁ hVV
    rwa [fromBlocks_multiply, toBlocks_fromBlocks₂₁, ← fromBlocks_one, toBlocks_fromBlocks₂₁]
      at this
  have hid : -(Vi22⁻¹ * Vi21) = V21 * V11⁻¹ := by
    have e : Vi21 = -(Vi22 * V21) * V11⁻¹ := by
      rw [← eq_neg_of_add_eq_zero_left h21, Matrix.mul_assoc, mul_nonsing_inv _ hV11,
        Matrix.mul_one]
    rw [e, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hVi22, Matrix.one_mul]
  refine ⟨hid, fun x μ => ?_⟩
  rw [← hid]
  constructor
  · intro h
    have := congrArg (fun v => Vi22⁻¹ *ᵥ v) h
    simp only [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hVi22, one_mulVec,
      mulVec_zero] at this
    rw [neg_mulVec]
    exact eq_neg_of_add_eq_zero_right this
  · intro h
    rw [h, mulVec_mulVec, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv _ hVi22,
      Matrix.one_mul, neg_mulVec, add_neg_cancel]

/-- LS, p. 141, for the regulator: if `P = ric(P)` (undiscounted) with `Q ≻ 0`, `P ⪰ 0` and `A`
invertible, `M` maps the graph of `P` into itself with restriction the optimal closed loop:
`M(x, Px) = ((A − BF)x, P(A − BF)x)`. -/
theorem lag_M_graph (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    {Q : Matrix U U ℝ} (hQ : Q.PosDef) {P : Matrix X X ℝ} (hP : P.PosSemidef)
    (hA : IsUnit A.det) (hfix : ric 1 A B R Q P = P) (x : X → ℝ) :
    lagM A B R Q *ᵥ Sum.elim x (P *ᵥ x) =
      Sum.elim ((A - B * gainF 1 A B Q P) *ᵥ x) (P *ᵥ ((A - B * gainF 1 A B Q P) *ᵥ x)) := by
  set F := gainF 1 A B Q P
  have hQu : IsUnit Q.det := (isUnit_iff_isUnit_det _).1 hQ.isUnit
  have hG : IsUnit (Q + (1 : ℝ) • (Bᵀ * P * B)).det := by
    have := (lqp 1 A B (0 : Matrix X Unit ℝ) R Q).G_posDef hQ hP zero_le_one
    exact (isUnit_iff_isUnit_det _).1 this.isUnit
  have hG1 : IsUnit (Q + Bᵀ * P * B).det := by simpa only [one_smul] using hG
  have hGF : (Q + (1 : ℝ) • (Bᵀ * P * B)) * F = Bᵀ * P * A := by
    simp only [F, gainF, one_smul]
    rw [show (Q + Bᵀ * P * B)⁻¹ * Bᵀ * P * A = (Q + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) by
      simp only [Matrix.mul_assoc], mul_nonsing_inv_cancel_left _ _ hG1]
  have hBPA : Bᵀ * P * A = Q * F + Bᵀ * P * B * F := by
    rw [← hGF, one_smul, Matrix.add_mul]
  have hfirst : (A - B * F) + B * Q⁻¹ * Bᵀ * P * (A - B * F) = A := by
    have e : B * Q⁻¹ * Bᵀ * P * (A - B * F) = B * F := by
      rw [Matrix.mul_sub]
      have : B * Q⁻¹ * Bᵀ * P * A = B * F + B * Q⁻¹ * Bᵀ * P * B * F := by
        rw [show B * Q⁻¹ * Bᵀ * P * A = B * Q⁻¹ * (Bᵀ * P * A) by simp only [Matrix.mul_assoc],
          hBPA, Matrix.mul_add, ← Matrix.mul_assoc (B * Q⁻¹) Q, Matrix.mul_assoc B Q⁻¹ Q,
          nonsing_inv_mul _ hQu, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      rw [this]
      simp only [Matrix.mul_assoc]
      abel
    rw [e]
    abel
  have hsecond : Aᵀ * P * (A - B * F) = P - R := by
    have h := lag_ric_eq A B R Q P
    rw [hfix] at h
    rw [eq_sub_iff_add_eq, add_comm]
    exact h.symm
  have hLy : lagL A B Q *ᵥ Sum.elim ((A - B * F) *ᵥ x) (P *ᵥ ((A - B * F) *ᵥ x)) =
      lagN A R *ᵥ Sum.elim x (P *ᵥ x) := by
    simp only [lagL, lagN, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      one_mulVec, zero_mulVec, zero_add, add_zero]
    congr 1
    · rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hfirst]
    · rw [mulVec_mulVec, mulVec_mulVec, hsecond, sub_mulVec, neg_mulVec]
      abel
  have hL : IsUnit (lagL A B Q).det := by rwa [lag_det_L]
  calc lagM A B R Q *ᵥ Sum.elim x (P *ᵥ x)
      = ((lagL A B Q)⁻¹ * lagN A R) *ᵥ Sum.elim x (P *ᵥ x) := by
        rw [← (eq_5_5_4 A B R Q hA).2]
    _ = (lagL A B Q)⁻¹ *ᵥ (lagL A B Q *ᵥ
          Sum.elim ((A - B * F) *ᵥ x) (P *ᵥ ((A - B * F) *ᵥ x))) := by
        rw [← mulVec_mulVec, hLy]
    _ = _ := by rw [mulVec_mulVec, nonsing_inv_mul _ hL, one_mulVec]

/-- LS, (5.5.13), p. 141: for the undiscounted regulator with `A` invertible, `R ≻ 0`, `Q ≻ 0`
and `(A, B)` stabilizable, let `MV = VW` be a triangularisation of `M` with `W` block upper
triangular, every eigenvalue of `W₂₂` outside the unit circle and `V₁₁` invertible (the Schur
or eigenvalue decompositions). Then the unique positive semidefinite solution of the Riccati
equation (5.2.6) is `P = V₂₁V₁₁⁻¹`, and the stable solutions of (5.5.3) are exactly those with
`μ_t = Px_t`. -/
theorem eq_5_5_13 [Nonempty X] (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ}
    (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef) (hA : IsUnit A.det)
    (hstab : ls_Stabilizable A B) {V11 V12 V21 V22 W11 W12 W22 : Matrix X X ℝ}
    (hV : IsUnit (fromBlocks V11 V12 V21 V22).det)
    (hMV : lagM A B R Q * fromBlocks V11 V12 V21 V22 =
      fromBlocks V11 V12 V21 V22 * fromBlocks W11 W12 0 W22)
    (hW22 : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (W22.map Complex.ofRealHom)) μ →
      1 < ‖μ‖)
    (hV11 : IsUnit V11.det) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric 1 A B R Q P = P ∧
      (∀ P' : Matrix X X ℝ, P'.PosSemidef → ric 1 A B R Q P' = P' → P' = P) ∧
      P = V21 * V11⁻¹ ∧ ∀ y : X ⊕ X → ℝ,
        Tendsto (fun t => (lagM A B R Q ^ t) *ᵥ y) atTop (𝓝 0) ↔
          ∃ x, y = Sum.elim x (P *ᵥ x) := by
  obtain ⟨P, hP, hfix, huniq, -, -, hst⟩ := eq_5_2_7 A B hR hQ hstab
  obtain ⟨hPV, hset⟩ := lag_stable_graph hV hMV hW22 hV11 hst
    (lag_M_graph A B R hQ hP hA hfix)
  exact ⟨P, hP, hfix, huniq, hPV, hset⟩

/-- A `1 × 1` real matrix `c • 1` has the single eigenvalue `c` (complexified). -/
theorem lag_eigen_scalar {c : ℝ} {μ : ℂ}
    (h : Module.End.HasEigenvalue (Matrix.toLin'
      ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofRealHom)) μ) : μ = c := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hv.2
    funext i
    fin_cases i
    exact h0
  have := congrFun (Module.End.mem_eigenspace_iff.1 hv.1) 0
  simp [Matrix.toLin'_apply, mulVec, dotProduct] at this
  exact (this.resolve_right hv0).symm

/-- **The scalar instance** of (5.5.13) (LS, §5.5): for `A = B = Q = R = 1` (`n = k = 1`),
`M = [[2, −1], [−1, 1]]`, its eigenvalues are `φ⁻²` and `φ²` (`φ` the golden ratio), and with
`V = [[1, 1], [φ, −φ⁻¹]]`, `W₁₁ = 2 − φ = φ⁻²`, `W₂₂ = φ + 1 = φ²`, every hypothesis of
`eq_5_5_13` holds; the Riccati solution is `P = V₂₁V₁₁⁻¹ = φ`. -/
theorem lag_example :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsUnit (fromBlocks I1 I1 (φ • I1) (-(φ⁻¹) • I1)).det ∧
      lagM I1 I1 I1 I1 * fromBlocks I1 I1 (φ • I1) (-(φ⁻¹) • I1) =
        fromBlocks I1 I1 (φ • I1) (-(φ⁻¹) • I1) * fromBlocks ((2 - φ) • I1) 0 0 ((φ + 1) • I1) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' (((φ + 1) • I1).map Complex.ofRealHom)) μ → 1 < ‖μ‖) ∧
      ls_Stabilizable I1 I1 ∧ ric 1 I1 I1 I1 I1 (φ • I1) = φ • I1 := by
  intro φ I1
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ : φ ^ 2 = φ + 1 := by simp only [φ]; nlinarith
  have hφ1 : 1 < φ := by simp only [φ]; linarith
  have hφ0 : φ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero, det_fromBlocks_one₁₁]
    simp [I1]
    field_simp
    nlinarith
  · simp only [lagM, I1, transpose_one, inv_one, fromBlocks_multiply]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> nlinarith
  · intro μ hμ
    rw [lag_eigen_scalar hμ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  · refine ⟨-1, ?_⟩
    rw [ls_Stable]
    intro μ hμ
    have h0 : (I1 + I1 * -1) = (0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [I1]
    rw [h0] at hμ
    rw [lag_eigen_scalar hμ]
    simp
  · simp only [ric, I1, one_smul, one_pow, transpose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    fin_cases i
    fin_cases j
    have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + φ • 1)⁻¹ = (1 + φ)⁻¹ • 1 := by
      apply Matrix.inv_eq_left_inv
      ext i j
      fin_cases i
      fin_cases j
      simp
      field_simp
    simp [hinv]
    field_simp
    nlinarith

end LS.LinearQuadraticDP
