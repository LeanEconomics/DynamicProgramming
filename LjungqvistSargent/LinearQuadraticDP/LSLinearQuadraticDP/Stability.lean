/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSLinearQuadraticDP.Stochastic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# Shadow prices and stability of the linear regulator

Ljungqvist and Sargent (LS), §5.4–§5.4.1, pp. 135–137.

* Shadow prices (5.4.1): the first-order conditions of the Lagrangian with multiplier `2μ_{t+1}`
  (`shadowLag`, whose first variations are computed exactly in `eq_5_4_1_variation`) are
  `Qu + B'μ = 0`, `Px_{t+1} = μ`; with the transition they hold iff `u = −(Q + B'PB)⁻¹B'PAx` and
  `μ_{t+1} = Px_{t+1}` (`eq_5_4_1`).
* The closed loop: `x_t = (A − BF)ᵗx₀` (`stab_closed_loop`); with an eigenvalue decomposition
  `A − BF = DΛD⁻¹`, `x_t = DΛᵗD⁻¹x₀` (`stab_eigen_solution`), and the system is stable for all
  `x₀` iff every eigenvalue is less than one in modulus (`stab_eigen_stable_iff`).
* Proposition 1 (assumption A.1, `R ≻ 0`): a path of finite cost converges to zero
  (`proposition_5_1`); in particular the optimal closed loop is stable whenever the Riccati
  equation has a positive semidefinite solution (`proposition_5_1_closed_loop`).
* Assumption A.2 (`R ⪰ 0`): `R = T'R*T` with `T` orthogonal and `R*` diagonal with nonnegative
  entries (`assumption_A2`), and Proposition 2: along a path of finite cost the coordinates
  `x*_{it} = (Tx_t)_i` with `R*_{ii} > 0` converge to zero (`proposition_5_2`).
* The definition of stabilizability in LS form (`definition_5_4_stabilizable`) and the stability
  theorem: `(A, B)` stabilizable and `R ≻ 0` make `A − BF` stable (`theorem_5_4`).

**Corrections.** p. 137: under A.2 "`R` is similar to a triangular matrix `R*`" — the displayed
`R = T'R*T` with `T` nonsingular is a congruence, and `R*` is block diagonal; with `T`
orthogonal (the spectral theorem) it is also a similarity (`assumption_A2`). Proposition 1's
"if a solution exists" is read as "along a path of finite cost".
-/

namespace LS.LinearQuadraticDP

open Matrix Filter Topology
open Miao.LinearQuadratic

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq U]

/-! ### Shadow prices (5.4.1) -/

omit [DecidableEq U] in
/-- LS, p. 135: the bracket of the Lagrangian of the Bellman equation, with multiplier
`2μ` on the transition: `x'Rx + u'Qu + y'Py + 2μ'(Ax + Bu − y)` (`y = x_{t+1}`). -/
noncomputable def shadowLag (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (P : Matrix X X ℝ) (x : X → ℝ) (u : U → ℝ) (y μ : X → ℝ) : ℝ :=
  x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) + y ⬝ᵥ (P *ᵥ y) + 2 * (μ ⬝ᵥ (A *ᵥ x + B *ᵥ u - y))

omit [DecidableEq U] in
/-- LS, (5.4.1), p. 135, the first variations of the Lagrangian: for symmetric `Q`, `P`,
`ℒ(u + h) − ℒ(u) = 2h'(Qu + B'μ) + h'Qh` and `ℒ(y + k) − ℒ(y) = 2k'(Py − μ) + k'Pk`; so the
gradients are `2Qu + 2B'μ` and `2Py − 2μ`. -/
theorem eq_5_4_1_variation (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    {Q : Matrix U U ℝ} (hQ : Qᵀ = Q) {P : Matrix X X ℝ} (hP : Pᵀ = P) (x : X → ℝ)
    (u h : U → ℝ) (y k μ : X → ℝ) :
    shadowLag A B R Q P x (u + h) y μ - shadowLag A B R Q P x u y μ =
        2 * (h ⬝ᵥ (Q *ᵥ u + Bᵀ *ᵥ μ)) + h ⬝ᵥ (Q *ᵥ h) ∧
      shadowLag A B R Q P x u (y + k) μ - shadowLag A B R Q P x u y μ =
        2 * (k ⬝ᵥ (P *ᵥ y - μ)) + k ⬝ᵥ (P *ᵥ k) := by
  have hQq := SS.LQProblem.quad_add hQ u h
  have hPq := SS.LQProblem.quad_add hP y k
  have hB : μ ⬝ᵥ (B *ᵥ h) = h ⬝ᵥ (Bᵀ *ᵥ μ) := by
    rw [dotProduct_comm, SS.LQProblem.mulVec_dotProduct]
  have hQs : h ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ h) :=
    SS.LQProblem.dotProduct_mulVec_comm_of_symm hQ h u
  have hPs : k ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ k) :=
    SS.LQProblem.dotProduct_mulVec_comm_of_symm hP k y
  have hB' : μ ⬝ᵥ (A *ᵥ x + B *ᵥ (u + h) - y) =
      μ ⬝ᵥ (A *ᵥ x + B *ᵥ u - y) + μ ⬝ᵥ (B *ᵥ h) := by
    rw [mulVec_add, ← dotProduct_add]
    congr 1
    abel
  have hy' : μ ⬝ᵥ (A *ᵥ x + B *ᵥ u - (y + k)) = μ ⬝ᵥ (A *ᵥ x + B *ᵥ u - y) - μ ⬝ᵥ k := by
    rw [← dotProduct_sub]
    congr 1
    abel
  have hd1 : h ⬝ᵥ (Q *ᵥ u + Bᵀ *ᵥ μ) = h ⬝ᵥ (Q *ᵥ u) + h ⬝ᵥ (Bᵀ *ᵥ μ) := dotProduct_add _ _ _
  have hd2 : k ⬝ᵥ (P *ᵥ y - μ) = k ⬝ᵥ (P *ᵥ y) - k ⬝ᵥ μ := dotProduct_sub _ _ _
  have hc : μ ⬝ᵥ k = k ⬝ᵥ μ := dotProduct_comm μ k
  refine ⟨?_, ?_⟩
  · simp only [shadowLag]
    rw [hQq, hB', hd1]
    linarith
  · simp only [shadowLag]
    rw [hPq, hy', hd2]
    linarith

/-- LS, (5.4.1), p. 135: with `x_{t+1} = Ax_t + Bu_t`, the first-order conditions
`2Qu_t + 2B'μ_{t+1} = 0` and `2Px_{t+1} − 2μ_{t+1} = 0` hold iff
`u_t = −(Q + B'PB)⁻¹B'PAx_t` and `μ_{t+1} = Px_{t+1}` (for `Q + B'PB` invertible). -/
theorem eq_5_4_1 (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ) {P : Matrix X X ℝ}
    (hu : IsUnit (Q + (1 : ℝ) • (Bᵀ * P * B)).det) (x : X → ℝ) (u : U → ℝ) (μ : X → ℝ) :
    ((2 : ℝ) • (Q *ᵥ u) + (2 : ℝ) • (Bᵀ *ᵥ μ) = 0 ∧
        (2 : ℝ) • (P *ᵥ (A *ᵥ x + B *ᵥ u)) - (2 : ℝ) • μ = 0) ↔
      (u = -(gainF 1 A B Q P *ᵥ x) ∧ μ = P *ᵥ (A *ᵥ x + B *ᵥ u)) := by
  have hfoc := eq_5_2_3 1 A B Q hu x u
  have hexp : Q *ᵥ u + Bᵀ *ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) =
      (Q + (1 : ℝ) • (Bᵀ * P * B)) *ᵥ u + ((1 : ℝ) • (Bᵀ * P * A)) *ᵥ x := by
    simp only [one_smul, add_mulVec, mulVec_add, ← mulVec_mulVec]
    abel
  have h2' : (2 : ℝ) • (P *ᵥ (A *ᵥ x + B *ᵥ u)) - (2 : ℝ) • μ = 0 ↔
      μ = P *ᵥ (A *ᵥ x + B *ᵥ u) := by
    rw [← smul_sub, smul_eq_zero, sub_eq_zero]
    exact ⟨fun h => (h.resolve_left two_ne_zero).symm, fun h => Or.inr h.symm⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hμ := h2'.1 h2
    subst hμ
    refine ⟨hfoc.1 ?_, rfl⟩
    rw [← smul_add, smul_eq_zero] at h1
    have h1' := h1.resolve_left two_ne_zero
    rw [hexp] at h1'
    exact eq_neg_of_add_eq_zero_left h1'
  · rintro ⟨hu', hμ⟩
    subst hμ
    refine ⟨?_, h2'.2 rfl⟩
    rw [← smul_add, hexp, hfoc.2 hu', neg_add_cancel, smul_zero]

/-! ### The closed loop -/

omit [DecidableEq U] in
/-- LS, p. 136: under `u_t = −Fx_t` the closed loop `x_{t+1} = (A − BF)x_t` has the solution
`x_t = (A − BF)ᵗx₀`. -/
theorem stab_closed_loop [DecidableEq X] (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (F : Matrix U X ℝ) {x : ℕ → X → ℝ} (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (-(F *ᵥ x t)))
    (t : ℕ) : x t = ((A - B * F) ^ t) *ᵥ x 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hx, ih, pow_succ', ← mulVec_mulVec, sub_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel

/-- LS, p. 136: if `M = DΛD⁻¹` with `D` invertible and `Λ` diagonal, then `Mᵗ = DΛᵗD⁻¹`, so the
closed loop `x_{t+1} = Mx_t` has the solution `x_t = DΛᵗD⁻¹x₀`. -/
theorem stab_eigen_solution {𝕜 : Type*} [Field 𝕜] [DecidableEq X] {D : Matrix X X 𝕜}
    (hD : IsUnit D.det) (lam : X → 𝕜) (t : ℕ) :
    (D * diagonal lam * D⁻¹) ^ t = D * diagonal (fun i => lam i ^ t) * D⁻¹ := by
  induction t with
  | zero => simp [mul_nonsing_inv _ hD]
  | succ t ih =>
    rw [pow_succ, ih]
    have : D * diagonal (fun i => lam i ^ t) * D⁻¹ * (D * diagonal lam * D⁻¹) =
        D * (diagonal (fun i => lam i ^ t) * (D⁻¹ * D) * diagonal lam) * D⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [this, nonsing_inv_mul _ hD, Matrix.mul_one, diagonal_mul_diagonal]
    simp only [pow_succ]

/-- LS, p. 136: for `M = DΛD⁻¹` (`D` invertible, `Λ = diag(λ)`, complex), `Mᵗ → 0` (equivalently
`Mᵗx₀ → 0` for every `x₀`) iff every eigenvalue satisfies `|λᵢ| < 1`. -/
theorem stab_eigen_stable_iff [DecidableEq X] {D : Matrix X X ℂ} (hD : IsUnit D.det)
    (lam : X → ℂ) :
    Tendsto (fun t : ℕ => (D * diagonal lam * D⁻¹) ^ t) atTop (𝓝 0) ↔ ∀ i, ‖lam i‖ < 1 := by
  simp only [stab_eigen_solution hD]
  have hconj : ∀ N : Matrix X X ℂ, D⁻¹ * (D * N * D⁻¹) * D = N := fun N => by
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hD, Matrix.one_mul]
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hD, Matrix.mul_one]
  have hcont : ∀ (S T : Matrix X X ℂ), Continuous fun N : Matrix X X ℂ => S * N * T :=
    fun S T => (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hdiag : Tendsto (fun t : ℕ => diagonal fun i => lam i ^ t) atTop (𝓝 0) ↔
      ∀ i, ‖lam i‖ < 1 := by
    constructor
    · intro h i
      have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) i
      simp only [diagonal_apply_eq, Matrix.zero_apply] at this
      exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 this
    · intro h
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      by_cases hij : i = j
      · subst hij
        simpa using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.2 (h i)
      · simp [diagonal_apply_ne _ hij]
  rw [← hdiag]
  constructor
  · intro h
    have := ((hcont D⁻¹ D).tendsto 0).comp h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    exact this.congr fun t => hconj _
  · intro h
    have := ((hcont D D⁻¹).tendsto 0).comp h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    exact this

/-! ### Propositions 1 and 2 -/

omit [DecidableEq U] in
/-- **Proposition 1** (LS, p. 136). Under assumption A.1 (`R ≻ 0`) and `Q ⪰ 0`, a path with
finite cost `∑ (x_t'Rx_t + u_t'Qu_t) < ∞` satisfies `x_t → 0` ("if `x_t ↛ 0` then
`∑ x_t'Rx_t = ∞`"). -/
theorem proposition_5_1 {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ}
    (hQ : Q.PosSemidef) {x : ℕ → X → ℝ} {u : ℕ → U → ℝ}
    (hs : Summable fun t => x t ⬝ᵥ (R *ᵥ x t) + u t ⬝ᵥ (Q *ᵥ u t)) :
    Tendsto x atTop (𝓝 0) := by
  have hRq := (SS.LQProblem.posSemidef_iff_real.1 hR.posSemidef).2
  have hQq := (SS.LQProblem.posSemidef_iff_real.1 hQ).2
  refine ls_tendsto_zero_of_quad_posDef hR ?_
  exact squeeze_zero (fun t => hRq _) (fun t => le_add_of_nonneg_right (hQq _))
    hs.tendsto_atTop_zero

/-- **Proposition 1** for the optimal closed loop (LS, p. 136): under A.1 (`R ≻ 0`) and `Q ≻ 0`,
if `P ⪰ 0` solves the algebraic Riccati equation (5.2.6), the optimal closed loop
`x_{t+1} = (A − BF)x_t` converges to zero from every `x₀`: `A − BF` is stable. -/
theorem proposition_5_1_closed_loop [Nonempty X] [DecidableEq X] (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    {P : Matrix X X ℝ} (hP : P.PosSemidef) (hfix : ric 1 A B R Q P = P) :
    ls_Stable (A - B * gainF 1 A B Q P) := by
  set L := (lqp 1 A B (0 : Matrix X Unit ℝ) R Q).toSS hR.posSemidef hQ
  have hfix' : L.riccati P = P := by
    rw [reg_toSS_riccati 1 zero_le_one A B _ hR.posSemidef hQ]; exact hfix
  have hst := ls_stable_of_fixed L hP hfix' (ls_detects_of_posDef L hR _)
  have h := ls_stable_of_specRad hst
  rw [pi_toSS_gain 1 zero_le_one A B hR.posSemidef hQ, pi_toSS_closedLoop] at h
  simpa using h

/-- **Assumption A.2** (LS, p. 137): a positive semidefinite `R` is `R = T'R*T` with `T`
orthogonal (so this is both a congruence and a similarity, `T' = T⁻¹`) and `R* = diag(d)`,
`dᵢ ≥ 0`; grouping the positive `dᵢ` first gives the book's block form `diag(R*₁₁, 0)` with
`R*₁₁ ≻ 0`. -/
theorem assumption_A2 [DecidableEq X] {R : Matrix X X ℝ} (hR : R.PosSemidef) :
    ∃ (T : Matrix X X ℝ) (d : X → ℝ), Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ (∀ i, 0 ≤ d i) ∧
      R = Tᵀ * diagonal d * T := by
  set Uu := hR.isHermitian.eigenvectorUnitary
  have hs : star (Uu : Matrix X X ℝ) = (Uu : Matrix X X ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨(Uu : Matrix X X ℝ)ᵀ, hR.isHermitian.eigenvalues, ?_, ?_, hR.eigenvalues_nonneg, ?_⟩
  · rw [transpose_transpose, ← hs]
    exact Unitary.coe_mul_star_self Uu
  · rw [transpose_transpose, ← hs]
    exact Unitary.coe_star_mul_self Uu
  · have h := hR.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [transpose_transpose, ← hs]
    convert h using 3
    ext i j
    simp [diagonal_apply]

omit [DecidableEq U] in
/-- **Proposition 2** (LS, p. 137). Under assumption A.2, write `R = T'diag(d)T`. Along a path of
finite cost `∑ (x_t'Rx_t + u_t'Qu_t) < ∞` with `Q ⪰ 0`, every coordinate
`x*_{it} = (Tx_t)_i` with `dᵢ > 0` converges to zero: `x*₁ₜ → 0`. -/
theorem proposition_5_2 [DecidableEq X] {T : Matrix X X ℝ} {d : X → ℝ} (hd : ∀ i, 0 ≤ d i)
    {Q : Matrix U U ℝ} (hQ : Q.PosSemidef) {x : ℕ → X → ℝ} {u : ℕ → U → ℝ}
    (hs : Summable fun t => x t ⬝ᵥ ((Tᵀ * diagonal d * T) *ᵥ x t) + u t ⬝ᵥ (Q *ᵥ u t))
    (i : X) (hi : 0 < d i) : Tendsto (fun t => (T *ᵥ x t) i) atTop (𝓝 0) := by
  have hQq := (SS.LQProblem.posSemidef_iff_real.1 hQ).2
  have hexp : ∀ t, x t ⬝ᵥ ((Tᵀ * diagonal d * T) *ᵥ x t) = ∑ j, d j * (T *ᵥ x t) j ^ 2 := by
    intro t
    rw [SS.LQProblem.dotProduct_transpose_mul_mul]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hle : ∀ t, d i * (T *ᵥ x t) i ^ 2 ≤
      x t ⬝ᵥ ((Tᵀ * diagonal d * T) *ᵥ x t) + u t ⬝ᵥ (Q *ᵥ u t) := by
    intro t
    rw [hexp]
    refine le_add_of_le_of_nonneg ?_ (hQq _)
    exact Finset.single_le_sum (f := fun j => d j * (T *ᵥ x t) j ^ 2)
      (fun j _ => mul_nonneg (hd j) (sq_nonneg _)) (Finset.mem_univ i)
  have h0 : Tendsto (fun t => d i * (T *ᵥ x t) i ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun t => mul_nonneg (hd i) (sq_nonneg _)) hle hs.tendsto_atTop_zero
  have h1 : Tendsto (fun t => (T *ᵥ x t) i ^ 2) atTop (𝓝 0) := by
    have := h0.const_mul (d i)⁻¹
    simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hi.ne', one_mul] at this
    exact this
  have h2 : Tendsto (fun t => |(T *ᵥ x t) i|) atTop (𝓝 0) := by
    have := h1.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
    exact this
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2

/-! ### Stabilizability and the stability theorem -/

omit [DecidableEq U] in
/-- **Definition** (LS, p. 137): `(A, B)` is stabilizable iff `A − BF` is stable for some `F`
(Miao's form `A + BH` with `H = −F`). -/
theorem definition_5_4_stabilizable [DecidableEq X] (A : Matrix X X ℝ) (B : Matrix X U ℝ) :
    ls_Stabilizable A B ↔ ∃ F : Matrix U X ℝ, ls_Stable (A - B * F) := by
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨-H, by rwa [Matrix.mul_neg, sub_neg_eq_add]⟩
  · rintro ⟨F, hF⟩
    exact ⟨-F, by rwa [Matrix.mul_neg, ← sub_eq_add_neg]⟩

/-- **Theorem** (LS, p. 137): if `(A, B)` is stabilizable and `R` is positive definite (and
`Q ≻ 0`), then under the optimal rule `F` (the gain of the unique positive semidefinite solution
of (5.2.6)) `A − BF` is a stable matrix. -/
theorem theorem_5_4 [Nonempty X] [DecidableEq X] (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (hstab : ∃ F : Matrix U X ℝ, ls_Stable (A - B * F)) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric 1 A B R Q P = P ∧
      (∀ P' : Matrix X X ℝ, P'.PosSemidef → ric 1 A B R Q P' = P' → P' = P) ∧
      ls_Stable (A - B * gainF 1 A B Q P) := by
  obtain ⟨P, hP, hfix, huniq, -, -, hst⟩ :=
    eq_5_2_7 A B hR hQ ((definition_5_4_stabilizable A B).2 hstab)
  exact ⟨P, hP, hfix, huniq, hst⟩

end LS.LinearQuadraticDP
