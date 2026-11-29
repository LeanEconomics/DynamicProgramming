/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSLinearQuadraticDP.Stochastic

/-!
# Exercises of Chapter 5

Ljungqvist and Sargent (LS), Exercises 5.1–5.14, pp. 145–155: the analytic parts. The Matlab
parts (5.1b, 5.3b, 5.4b–c, 5.5a–b, 5.7a, 5.11b, 5.12b, 5.13b–d, 5.14b–d) and the econometric
parts (5.8c–e, 5.9 Part II) are listed in the source map.

* 5.1: the regulator with a cross term `2u'Hx`: the Bellman maximum, the policy
  `u = −(Q + βB'PB)⁻¹(βB'PA + H)x` and the Riccati equation (1) (`exercise_5_1_a`,
  `exercise_5_1_a_riccati`).
* 5.2: (5.2.10)–(5.2.11) is Howard's policy improvement (`exercise_5_2`).
* 5.3, 5.4: the household problems as linear regulators (`exercise_5_3_a`, `exercise_5_4_a`).
* 5.5: the ARMA(2,1) state, the forecast decomposition and
  `∑ βʲE_ty_{t+j} = [(I − βA)⁻¹x_t]₁` (`exercise_5_5_state`, `exercise_5_5_decomp`,
  `exercise_5_5`).
* 5.6: the state `(1, d_t, d_{t−1})`, the recursion for `v₀` (a Lyapunov equation and a constant)
  and the finiteness condition on the roots (`exercise_5_6_state`, `exq_bellman`,
  `exercise_5_6_a`, `exercise_5_6_b`).
* 5.7 (dynamic Laffer curves), 5.8–5.14: below.
-/

namespace LS.LinearQuadraticDP

open Matrix Filter Topology MeasureTheory
open Miao.LinearQuadratic
open scoped MatrixOrder

variable {X U E : Type*} [Fintype X] [Fintype U] [DecidableEq U]

/-! ### Exercise 5.1: the cross term -/

/-- LS, Exercise 5.1, p. 145: the regulator with cross term as Miao's `LSProblem` (`S = H'`). -/
def lqpH (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ) (Q : Matrix U U ℝ)
    (H : Matrix U X ℝ) : LSProblem X U Unit where
  A := A
  B := B
  C := 0
  Q := R
  R := Q
  S := Hᵀ
  β := β

/-- LS, Exercise 5.1 (1), p. 145: the Riccati operator with cross term,
`R + βA'PA − (βA'PB + H')(Q + βB'PB)⁻¹(βB'PA + H)`. -/
noncomputable def ricH (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (H : Matrix U X ℝ) (P : Matrix X X ℝ) : Matrix X X ℝ :=
  R + β • (Aᵀ * P * A) - (β • (Aᵀ * P * B) + Hᵀ) * (Q + β • (Bᵀ * P * B))⁻¹ *
    (β • (Bᵀ * P * A) + H)

/-- LS, Exercise 5.1, p. 145: the gain `(Q + βB'PB)⁻¹(βB'PA + H)`. -/
noncomputable def gainH (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (Q : Matrix U U ℝ)
    (H : Matrix U X ℝ) (P : Matrix X X ℝ) : Matrix U X ℝ :=
  (Q + β • (Bᵀ * P * B))⁻¹ * (β • (Bᵀ * P * A) + H)

theorem exq_T_eq (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (H : Matrix U X ℝ) (P : Matrix X X ℝ) :
    (lqpH β A B R Q H).T P = ricH β A B R Q H P := by
  simp only [LSProblem.T, LSProblem.G, LSProblem.N, lqpH, ricH, transpose_transpose,
    add_comm Hᵀ, add_comm H]

theorem exq_F_eq (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (H : Matrix U X ℝ) (P : Matrix X X ℝ) :
    (lqpH β A B R Q H).F P = gainH β A B Q H P := by
  simp only [LSProblem.F, LSProblem.G, LSProblem.N, lqpH, gainH, transpose_transpose,
    add_comm H]

omit [DecidableEq U] in
theorem exq_loss_eq (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (H : Matrix U X ℝ) (x : X → ℝ) (u : U → ℝ) :
    (lqpH β A B R Q H).loss x u = x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) + 2 * (u ⬝ᵥ (H *ᵥ x)) := by
  simp only [LSProblem.loss, lqpH]
  rw [show x ⬝ᵥ (Hᵀ *ᵥ u) = u ⬝ᵥ (H *ᵥ x) by
    rw [← SS.LQProblem.mulVec_dotProduct, dotProduct_comm]]

/-- **Exercise 5.1(a)** (LS, p. 145): for `Q ≻ 0`, `P ⪰ 0` and `β ≥ 0`,
`max_u {−(x'Rx + u'Qu + 2u'Hx) − β(Ax + Bu)'P(Ax + Bu)} = −x' ricH(P) x`, attained exactly at
`u = −(Q + βB'PB)⁻¹(βB'PA + H)x`. -/
theorem exercise_5_1_a (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (R : Matrix X X ℝ) {Q : Matrix U U ℝ} (hQ : Q.PosDef) (H : Matrix U X ℝ) {P : Matrix X X ℝ}
    (hP : P.PosSemidef) (x : X → ℝ) :
    IsGreatest (Set.range fun u : U → ℝ => -(x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) +
        2 * (u ⬝ᵥ (H *ᵥ x))) - β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))))
        (-(x ⬝ᵥ (ricH β A B R Q H P *ᵥ x))) ∧
      ∀ u : U → ℝ, -(x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) + 2 * (u ⬝ᵥ (H *ᵥ x))) -
          β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) =
          -(x ⬝ᵥ (ricH β A B R Q H P *ᵥ x)) ↔ u = -(gainH β A B Q H P *ᵥ x) := by
  set L := lqpH β A B R Q H
  have hPs := (SS.LQProblem.posSemidef_iff_real.1 hP).1
  have hQs := (SS.LQProblem.posDef_iff_real.1 hQ).1
  have hG : (L.G P).PosDef := L.G_posDef hQ hP hβ
  have hu := (isUnit_iff_isUnit_det _).1 hG.isUnit
  have hG' := SS.LQProblem.posDef_iff_real.1 hG
  have hq : ∀ v, 0 ≤ v ⬝ᵥ (L.G P *ᵥ v) := (SS.LQProblem.posSemidef_iff_real.1 hG.posSemidef).2
  have key : ∀ u : U → ℝ, -(x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) + 2 * (u ⬝ᵥ (H *ᵥ x))) -
      β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) =
      -(x ⬝ᵥ (ricH β A B R Q H P *ᵥ x)) -
        (u + gainH β A B Q H P *ᵥ x) ⬝ᵥ (L.G P *ᵥ (u + gainH β A B Q H P *ᵥ x)) := by
    intro u
    have h := L.loss_add_cont hQs hPs hu x u
    rw [exq_loss_eq, exq_T_eq, exq_F_eq] at h
    change _ + β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) = _ at h
    linarith
  refine ⟨⟨⟨-(gainH β A B Q H P *ᵥ x), ?_⟩, ?_⟩, fun u => ?_⟩
  · simp only
    rw [key, neg_add_cancel, mulVec_zero, dotProduct_zero, sub_zero]
  · rintro _ ⟨u, rfl⟩
    simp only
    rw [key]
    linarith [hq (u + gainH β A B Q H P *ᵥ x)]
  · rw [key, sub_eq_self]
    constructor
    · intro h
      by_contra hne
      have : u + gainH β A B Q H P *ᵥ x ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_left h0)
      linarith [hG'.2 this]
    · rintro rfl
      rw [neg_add_cancel, mulVec_zero, dotProduct_zero]

/-- **Exercise 5.1(a)** (LS, p. 145): for symmetric `R`, `Q ≻ 0`, `P ⪰ 0`, `β ≥ 0`, the value
function `−x'Px` solves the Bellman equation of the cross-term problem iff `P` solves the
Riccati equation (1), `P = R + βA'PA − (βA'PB + H')(Q + βB'PB)⁻¹(βB'PA + H)`; the optimal
policy is then `u = −(Q + βB'PB)⁻¹(βB'PA + H)x`. -/
theorem exercise_5_1_a_riccati (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : Rᵀ = R) {Q : Matrix U U ℝ} (hQ : Q.PosDef) (H : Matrix U X ℝ)
    {P : Matrix X X ℝ} (hP : P.PosSemidef) :
    (∀ x, IsGreatest (Set.range fun u : U → ℝ => -(x ⬝ᵥ (R *ᵥ x) + u ⬝ᵥ (Q *ᵥ u) +
        2 * (u ⬝ᵥ (H *ᵥ x))) - β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))))
        (-(x ⬝ᵥ (P *ᵥ x)))) ↔ P = ricH β A B R Q H P := by
  have hPs := (SS.LQProblem.posSemidef_iff_real.1 hP).1
  have hQs := (SS.LQProblem.posDef_iff_real.1 hQ).1
  have hsym : (ricH β A B R Q H P)ᵀ = ricH β A B R Q H P := by
    rw [← exq_T_eq]
    exact LSProblem.T_transpose _ hR hQs hPs
  constructor
  · intro h
    refine reg_eq_of_quad hPs hsym fun x => ?_
    have := (h x).unique (exercise_5_1_a β hβ A B R hQ H hP x).1
    linarith
  · intro h x
    have := (exercise_5_1_a β hβ A B R hQ H hP x).1
    rwa [← h] at this

/-! ### Exercise 5.2 -/

/-- **Exercise 5.2** (LS, p. 145): (5.2.10)–(5.2.11) implement the policy improvement algorithm.
For `R ≻ 0`, `Q ≻ 0`, `β ≥ 0` and `√β(A − BF)` stable: `P_F` solves (5.2.10) and is the value
of using `F` forever; `F' = β(Q + βB'P_FB)⁻¹B'P_FA` is greedy for `P_F` (it solves the
two-period problem); `F'` is again admissible (`√β(A − BF')` stable) and improves on `F`,
`P_{F'} ⪯ P_F`. -/
theorem exercise_5_2 [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    {F : Matrix U X ℝ} (hst : ls_Stable (Real.sqrt β • (A - B * F))) :
    pval β A B R Q F = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * pval β A B R Q F * (A - B * F)) ∧
      (∀ x : ℕ → X → ℝ, (∀ t, x (t + 1) = (A - B * F) *ᵥ x t) →
        HasSum (fun t => β ^ t * (x t ⬝ᵥ (R *ᵥ x t) + (-(F *ᵥ x t)) ⬝ᵥ (Q *ᵥ (-(F *ᵥ x t)))))
          (x 0 ⬝ᵥ (pval β A B R Q F *ᵥ x 0))) ∧
      (∀ (x : X → ℝ) (u : U → ℝ),
        (-(gainF β A B Q (pval β A B R Q F) *ᵥ x)) ⬝ᵥ
            (Q *ᵥ (-(gainF β A B Q (pval β A B R Q F) *ᵥ x))) +
          β * ((A *ᵥ x + B *ᵥ (-(gainF β A B Q (pval β A B R Q F) *ᵥ x))) ⬝ᵥ
            (pval β A B R Q F *ᵥ (A *ᵥ x + B *ᵥ (-(gainF β A B Q (pval β A B R Q F) *ᵥ x))))) ≤
        u ⬝ᵥ (Q *ᵥ u) + β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (pval β A B R Q F *ᵥ (A *ᵥ x + B *ᵥ u)))) ∧
      ls_Stable (Real.sqrt β • (A - B * gainF β A B Q (pval β A B R Q F))) ∧
      pval β A B R Q (gainF β A B Q (pval β A B R Q F)) ≤ pval β A B R Q F := by
  obtain ⟨-, -, -, -, hstj, hmono, -, -, -⟩ := policy_iteration β hβ A B hR hQ hst
  have hP : (pval β A B R Q F).PosSemidef := by
    rw [pval_eq_PF β hβ A B hR.posSemidef hQ]
    have hst' : ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR.posSemidef hQ).IsStable (-F) := by
      rw [SS.LQProblem.IsStable, pi_toSS_closedLoop β A B hR.posSemidef hQ F]
      exact ls_specRad_lt_of_stable hst
    exact hst'.PF_posSemidef
  exact ⟨(eq_5_2_10 β hβ A B hR.posSemidef hQ hst).1,
    fun x hx => eq_5_2_10_value β hβ A B hR.posSemidef hQ hst hx,
    fun x u => (eq_5_2_11 β hβ A B hQ hP x).1 u, hstj 1, hmono 0⟩

/-! ### Exercises 5.3 and 5.4: household problems as regulators -/

/-- LS, Exercise 5.3(a): the transition matrix on the state `(a_t, y_t, y_{t−1}, 1)`. -/
def ex53A (ρ1 ρ2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, ρ1, ρ2, 0; 0, 1, 0, 0; 0, 0, 0, 1]

/-- LS, Exercise 5.3(a): the control matrix for the control `i_t`. -/
def ex53B : Matrix (Fin 4) (Fin 1) ℝ := !![1; 0; 0; 0]

/-- LS, Exercise 5.3(a): `c_t − b = h'x_t − i_t` with `h = (r, 1, 0, −b)`. -/
def ex53h (r b : ℝ) : Fin 4 → ℝ := ![r, 1, 0, -b]

/-- **Exercise 5.3(a)** (LS, p. 145): with state `x_t = (a_t, y_t, y_{t−1}, 1)` and control
`u_t = i_t`, the constraints are `x_{t+1} = Ax_t + Bu_t` and the period loss
`(c_t − b)² + γi_t²` (with `c_t = ra_t + y_t − i_t`) is `x'Rx + u'Qu + 2u'Hx` with `R = hh'`,
`Q = 1 + γ`, `H = −h'`: a regulator with a cross term (Exercise 5.1). -/
theorem exercise_5_3_a (r b γ ρ1 ρ2 a y y1 i : ℝ) :
    ex53A ρ1 ρ2 *ᵥ ![a, y, y1, 1] + ex53B *ᵥ ![i] = ![a + i, ρ1 * y + ρ2 * y1, y, 1] ∧
      (r * a + y - i - b) ^ 2 + γ * i ^ 2 =
        ![a, y, y1, 1] ⬝ᵥ (vecMulVec (ex53h r b) (ex53h r b) *ᵥ ![a, y, y1, 1]) +
          ![i] ⬝ᵥ (((1 + γ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![i]) +
          2 * (![i] ⬝ᵥ ((Matrix.of fun _ j => -ex53h r b j) *ᵥ ![a, y, y1, 1])) := by
  constructor
  · ext k
    fin_cases k <;> simp [ex53A, ex53B]
    all_goals ring
  · simp [ex53h, mulVec, dotProduct, Fin.sum_univ_four, vecMulVec_apply]
    ring

/-- LS, Exercise 5.4(a): the transition on `(a_t, y_t, y_{t−1}, h_t, 1)`,
`h_{t+1} = δh_t + θc_t`. -/
def ex54A (r ρ1 ρ2 δ θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, ρ1, ρ2, 0, 0; 0, 1, 0, 0, 0; θ * r, θ, 0, δ, 0; 0, 0, 0, 0, 1]

/-- LS, Exercise 5.4(a): the control matrix for `i_t`. -/
def ex54B (θ : ℝ) : Matrix (Fin 5) (Fin 1) ℝ := !![1; 0; 0; -θ; 0]

/-- LS, Exercise 5.4(a): `s_t − b = g'x_t − πi_t` with `g = (πr, π, 0, λ, −b)`. -/
def ex54g (r lam ps b : ℝ) : Fin 5 → ℝ := ![ps * r, ps, 0, lam, -b]

/-- **Exercise 5.4(a)** (LS, p. 146): with the durable/habit stock `h_t` in the state
`x_t = (a_t, y_t, y_{t−1}, h_t, 1)`, `s_t = λh_t + πc_t`, `h_{t+1} = δh_t + θc_t`, the problem is a
regulator: `x_{t+1} = Ax_t + Bi_t` and `(s_t − b)² + γi_t² = x'gg'x + (π² + γ)i_t² − 2πi_tg'x`
(here `ps` is the book's `π`). -/
theorem exercise_5_4_a (r b γ ρ1 ρ2 lam ps δ θ a y y1 h i : ℝ) :
    ex54A r ρ1 ρ2 δ θ *ᵥ ![a, y, y1, h, 1] + ex54B θ *ᵥ ![i] =
        ![a + i, ρ1 * y + ρ2 * y1, y, δ * h + θ * (r * a + y - i), 1] ∧
      (lam * h + ps * (r * a + y - i) - b) ^ 2 + γ * i ^ 2 =
        ![a, y, y1, h, 1] ⬝ᵥ (vecMulVec (ex54g r lam ps b) (ex54g r lam ps b) *ᵥ
          ![a, y, y1, h, 1]) +
          ![i] ⬝ᵥ (((ps ^ 2 + γ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![i]) +
          2 * (![i] ⬝ᵥ ((Matrix.of fun _ j => -ps * ex54g r lam ps b j) *ᵥ
            ![a, y, y1, h, 1])) := by
  constructor
  · ext k
    fin_cases k <;> simp [ex54A, ex54B]
    all_goals ring
  · simp [ex54g, mulVec, dotProduct, Fin.sum_univ_five, vecMulVec_apply]
    ring

/-! ### Exercise 5.5 -/

/-- LS, Exercise 5.5: the transition of the state `x_t = (y_t, y_{t−1}, w_t)`. -/
def ex55A (ρ1 ρ2 γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![ρ1, ρ2, γ; 1, 0, 0; 0, 0, 0]

/-- LS, Exercise 5.5: the loading of `w_{t+1}`. -/
def ex55C : Fin 3 → ℝ := ![1, 0, 1]

/-- LS, Exercise 5.5, p. 146: `y_{t+1} = ρ₁y_t + ρ₂y_{t−1} + w_{t+1} + γw_t` is
`x_{t+1} = Ax_t + Cw_{t+1}` on `x_t = (y_t, y_{t−1}, w_t)`. -/
theorem exercise_5_5_state (ρ1 ρ2 γ y y1 w w' : ℝ) :
    ex55A ρ1 ρ2 γ *ᵥ ![y, y1, w] + w' • ex55C = ![ρ1 * y + ρ2 * y1 + w' + γ * w, y, w'] := by
  ext k
  fin_cases k <;> simp [ex55A, ex55C]
  all_goals ring

omit [Fintype U] [DecidableEq U] in
/-- LS, Exercise 5.5: along `x_{s+1} = Ax_s + w_{s+1}C`,
`x_{t+j} = Aʲx_t + ∑_{k<j} w_{t+k+1}A^{j−1−k}C`; since `w` is a martingale difference sequence,
`E[x_{t+j} | yᵗ, wᵗ] = Aʲx_t`. -/
theorem exercise_5_5_decomp [DecidableEq X] (A : Matrix X X ℝ) (C : X → ℝ) {x : ℕ → X → ℝ}
    {w : ℕ → ℝ} (hx : ∀ s, x (s + 1) = A *ᵥ x s + w (s + 1) • C) (t j : ℕ) :
    x (t + j) = (A ^ j) *ᵥ x t +
      ∑ k ∈ Finset.range j, w (t + k + 1) • ((A ^ (j - 1 - k)) *ᵥ C) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, hx, ih, mulVec_add, mulVec_sum, Finset.sum_range_succ, pow_succ',
      ← mulVec_mulVec]
    simp only [mulVec_smul, mulVec_mulVec, ← pow_succ']
    rw [show j + 1 - 1 - j = 0 by omega, pow_zero, one_mulVec, ← add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show j + 1 - 1 - k = j - 1 - k + 1 by omega]

/-- **Exercise 5.5** (LS, pp. 146–147): if `ρ(βA) < 1`, then with `E_tx_{t+j} = Aʲx_t`,
`E[∑ βʲy_{t+j} | yᵗ, wᵗ] = ∑ βʲ(Aʲx_t)₁ = [(I − βA)⁻¹x_t]₁`. -/
theorem exercise_5_5 [Nonempty X] [DecidableEq X] (A : Matrix X X ℝ) (β : ℝ)
    (hρ : SS.specRad (β • A) < 1) (x : X → ℝ) (i : X) :
    HasSum (fun j : ℕ => β ^ j * ((A ^ j) *ᵥ x) i) (((1 - β • A)⁻¹ *ᵥ x) i) := by
  obtain ⟨-, hinv⟩ := SS.neumann_series (β • A) hρ
  have hs := (SS.summable_pow (β • A) hρ).hasSum
  rw [← hinv] at hs
  have hent : ∀ a b, HasSum (fun k : ℕ => ((β • A) ^ k) a b) ((1 - β • A)⁻¹ a b) := fun a b =>
    (Pi.hasSum.1 ((Pi.hasSum.1 hs) a)) b
  have h := hasSum_sum (s := Finset.univ) fun b (_ : b ∈ Finset.univ) =>
    (hent i b).mul_right (x b)
  refine h.congr_fun fun j => ?_
  simp only [mulVec, dotProduct, smul_pow, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-! ### Exercise 5.6: finding the state -/

omit [Fintype U] [DecidableEq U] in
/-- The recursion for the value of a quadratic payoff of a linear stochastic system (LS,
Exercise 5.6(a) and Exercise 5.10(a)): if `V = H + βA'VA` with `V` symmetric and `β ≠ 1`, then
`v(z) = z'Vz + β(1 − β)⁻¹tr(VCC')` satisfies `v(z) = z'Hz + βE v(Az + Cε)`. -/
theorem exq_bellman [Fintype E] [DecidableEq E] {ν : Measure (E → ℝ)} (hν : LSShockLaw ν)
    (β : ℝ) (hβ : β ≠ 1) (A : Matrix X X ℝ) (C : Matrix X E ℝ) (H : Matrix X X ℝ)
    {V : Matrix X X ℝ} (hfix : V = H + β • (Aᵀ * V * A)) (z : X → ℝ) :
    z ⬝ᵥ (V *ᵥ z) + β * (1 - β)⁻¹ * trace (V * C * Cᵀ) =
      z ⬝ᵥ (H *ᵥ z) + β * ∫ e, ((A *ᵥ z + C *ᵥ e) ⬝ᵥ (V *ᵥ (A *ᵥ z + C *ᵥ e)) +
        β * (1 - β)⁻¹ * trace (V * C * Cᵀ)) ∂ν := by
  have := hν.prob
  obtain ⟨hint, heq⟩ := ls_integral_quad hν (A *ᵥ z) C V
  rw [integral_add hint (integrable_const _), heq, integral_const, probReal_univ, one_smul]
  have h1 : z ⬝ᵥ (V *ᵥ z) = z ⬝ᵥ (H *ᵥ z) + β * ((A *ᵥ z) ⬝ᵥ (V *ᵥ (A *ᵥ z))) := by
    conv_lhs => rw [hfix]
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
      SS.LQProblem.dotProduct_transpose_mul_mul]
  have h2 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [h1]
  field_simp
  ring

/-- LS, Exercise 5.6: the transition on `z_t = (1, d_t, d_{t−1})`. -/
def ex56A (ρ0 ρ1 ρ2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; ρ0, ρ1, ρ2; 0, 1, 0]

/-- LS, Exercise 5.6: the shock loading. -/
def ex56C (σ : ℝ) : Matrix (Fin 3) (Fin 1) ℝ := !![0; σ; 0]

/-- LS, Exercise 5.6: the payoff matrix, `z'Hz = (b₀ − b₁d)d`. -/
noncomputable def ex56H (b0 b1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, b0 / 2, 0; b0 / 2, -b1, 0; 0, 0, 0]

/-- LS, Exercise 5.6, p. 147 ("finding the state is an art"): on `z_t = (1, d_t, d_{t−1})` the
endowment process is `z_{t+1} = Az_t + Cε_{t+1}`, and `s_td_t = βᵗ(b₀ − b₁d_t)d_t = βᵗz_t'Hz_t`. -/
theorem exercise_5_6_state (ρ0 ρ1 ρ2 σ b0 b1 d d1 e : ℝ) :
    ex56A ρ0 ρ1 ρ2 *ᵥ ![1, d, d1] + ex56C σ *ᵥ ![e] = ![1, ρ0 + ρ1 * d + ρ2 * d1 + σ * e, d] ∧
      ![1, d, d1] ⬝ᵥ (ex56H b0 b1 *ᵥ ![1, d, d1]) = (b0 - b1 * d) * d := by
  constructor
  · ext k
    fin_cases k <;> simp [ex56A, ex56C]
    all_goals ring
  · simp [ex56H, mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- **Exercise 5.6(a)** (LS, p. 147): a recursive algorithm for `v₀`. If `√βA` is stable, the
Lyapunov equation `V = H + βA'VA` has a unique solution `V`, and `v(z) = z'Vz + d` with
`d = β(1 − β)⁻¹tr(VCC')` solves the recursion `v(z) = z'Hz + βE v(Az + Cε)`, so
`v₀ = v(z₀)`. -/
theorem exercise_5_6_a {ν : Measure (Fin 1 → ℝ)} (hν : LSShockLaw ν) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (ρ0 ρ1 ρ2 σ b0 b1 : ℝ) (hst : ls_Stable (Real.sqrt β • ex56A ρ0 ρ1 ρ2)) :
    ∃ V : Matrix (Fin 3) (Fin 3) ℝ, V = ex56H b0 b1 + β • ((ex56A ρ0 ρ1 ρ2)ᵀ * V * ex56A ρ0 ρ1 ρ2) ∧
      (∀ V', V' = ex56H b0 b1 + β • ((ex56A ρ0 ρ1 ρ2)ᵀ * V' * ex56A ρ0 ρ1 ρ2) → V' = V) ∧
      ∀ z, z ⬝ᵥ (V *ᵥ z) + β * (1 - β)⁻¹ * trace (V * ex56C σ * (ex56C σ)ᵀ) =
        z ⬝ᵥ (ex56H b0 b1 *ᵥ z) + β * ∫ e, ((ex56A ρ0 ρ1 ρ2 *ᵥ z + ex56C σ *ᵥ e) ⬝ᵥ
          (V *ᵥ (ex56A ρ0 ρ1 ρ2 *ᵥ z + ex56C σ *ᵥ e)) +
            β * (1 - β)⁻¹ * trace (V * ex56C σ * (ex56C σ)ᵀ)) ∂ν := by
  set L : LSProblem (Fin 3) (Fin 1) (Fin 1) :=
    ⟨ex56A ρ0 ρ1 ρ2, 0, ex56C σ, ex56H b0 b1, 0, 0, β⟩
  obtain ⟨V, hV, huniq⟩ := L.ls_policy_lyapunov hβ0 0 (by simpa [L] using hst)
  simp only [L, Matrix.mul_zero, sub_zero, add_zero, transpose_zero]
    at hV huniq
  refine ⟨V, hV, huniq, fun z => ?_⟩
  exact exq_bellman hν β hβ1.ne (ex56A ρ0 ρ1 ρ2) (ex56C σ) (ex56H b0 b1) hV z

/-- **Exercise 5.6(b)** (LS, p. 147): a sufficient condition for `v₀ < ∞`. If `0 < β < 1` and
every root `μ` of `μ² − √βρ₁μ − βρ₂ = 0` has `|μ| < 1` (equivalently the roots of
`1 − ρ₁z − ρ₂z² = 0` exceed `√β` in modulus), then `√βA` is stable (its eigenvalues are `√β` and
those roots), so the Lyapunov series of Exercise 5.6(a) converges. -/
theorem exercise_5_6_b (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (ρ0 ρ1 ρ2 : ℝ)
    (hroots : ∀ μ : ℂ, μ ^ 2 - (Real.sqrt β * ρ1 : ℝ) * μ - (β * ρ2 : ℝ) = 0 → ‖μ‖ < 1) :
    ls_Stable (Real.sqrt β • ex56A ρ0 ρ1 ρ2) := by
  rw [ls_Stable, isStableMatrix_iff_roots]
  intro μ hμ
  rw [← charpoly_map, Polynomial.IsRoot, eval_charpoly] at hμ
  have hdet : (Matrix.scalar (Fin 3) μ - (Real.sqrt β • ex56A ρ0 ρ1 ρ2).map Complex.ofRealHom).det =
      (μ - (Real.sqrt β : ℝ)) *
        (μ ^ 2 - (Real.sqrt β * ρ1 : ℝ) * μ - ((Real.sqrt β : ℝ) : ℂ) ^ 2 * (ρ2 : ℂ)) := by
    rw [det_fin_three]
    simp [ex56A, Matrix.scalar_apply, Matrix.sub_apply, Matrix.map_apply]
    ring
  have hβc : ((β * ρ2 : ℝ) : ℂ) = ((Real.sqrt β : ℝ) : ℂ) ^ 2 * (ρ2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hβ0.le, Complex.ofReal_mul]
  rw [hdet, mul_eq_zero] at hμ
  rcases hμ with h | h
  · rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_lt' one_pos).2 (by simpa using hβ1)
  · exact hroots μ (by rw [hβc]; exact h)

/-! ### Exercise 5.7: dynamic Laffer curves -/

/-- LS, Exercise 5.7, p. 147: an equilibrium of the Cagan economy: positive `p_t`, `M_t` with
`M_t/p_t = γ₁ − γ₂p_{t+1}/p_t` (1) and `(M_t − M_{t−1})/p_t = g` (2), `M_{−1} = M₀` given. -/
def caganEq (γ1 γ2 g M0 : ℝ) (p M : ℕ → ℝ) : Prop :=
  (∀ t, 0 < p t) ∧ (∀ t, 0 < M t) ∧ (∀ t, M t / p t = γ1 - γ2 * (p (t + 1) / p t)) ∧
    (M 0 - M0) / p 0 = g ∧ ∀ t, (M (t + 1) - M t) / p (t + 1) = g

/-- The discriminant `(γ₁ + γ₂ − g)² − 4γ₁γ₂` of the stationary-inflation quadratic. -/
def caganDisc (γ1 γ2 g : ℝ) : ℝ := (γ1 + γ2 - g) ^ 2 - 4 * γ1 * γ2

/-- The lower stationary gross inflation rate (the smaller root of
`γ₂π² − (γ₁ + γ₂ − g)π + γ₁ = 0`). -/
noncomputable def caganLo (γ1 γ2 g : ℝ) : ℝ :=
  (γ1 + γ2 - g - Real.sqrt (caganDisc γ1 γ2 g)) / (2 * γ2)

/-- The higher stationary gross inflation rate (the larger root). -/
noncomputable def caganHi (γ1 γ2 g : ℝ) : ℝ :=
  (γ1 + γ2 - g + Real.sqrt (caganDisc γ1 γ2 g)) / (2 * γ2)

/-- **Exercise 5.7(c)–(d)** (LS, p. 148), the stationary rates: a path with constant gross
inflation `π > 0`, `p_t = p₀πᵗ`, and money `M_t = (γ₁ − γ₂π)p_t` satisfies the budget constraint
(2) for `t ≥ 1` iff `γ₂π² − (γ₁ + γ₂ − g)π + γ₁ = 0`. -/
theorem exercise_5_7_stationary (γ1 γ2 g p0 π' : ℝ) (hp0 : 0 < p0) (hπ : 0 < π') :
    (∀ t : ℕ, ((γ1 - γ2 * π') * (p0 * π' ^ (t + 1)) - (γ1 - γ2 * π') * (p0 * π' ^ t)) /
        (p0 * π' ^ (t + 1)) = g) ↔ γ2 * π' ^ 2 - (γ1 + γ2 - g) * π' + γ1 = 0 := by
  have hk : ∀ t : ℕ, ((γ1 - γ2 * π') * (p0 * π' ^ (t + 1)) - (γ1 - γ2 * π') * (p0 * π' ^ t)) /
      (p0 * π' ^ (t + 1)) = (γ1 - γ2 * π') * (π' - 1) / π' := by
    intro t
    have h1 : p0 * π' ^ t ≠ 0 := (mul_pos hp0 (pow_pos hπ t)).ne'
    rw [pow_succ]
    field_simp
  simp only [hk]
  constructor
  · intro h
    have := h 0
    field_simp at this
    linarith
  · intro h _
    field_simp
    linarith

/-- The roots: `γ₂λ² − (γ₁ + γ₂ − g)λ + γ₁ = 0` for `λ = caganLo, caganHi`; their sum is
`(γ₁ + γ₂ − g)/γ₂` and their product `γ₁/γ₂`; and under `0 < γ₂`, `0 < g`, `γ₂ + g < γ₁` and a
positive discriminant, `1 < λ₁ < λ₂ < γ₁/γ₂`. -/
theorem cagan_roots {γ1 γ2 g : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) :
    γ2 * caganLo γ1 γ2 g ^ 2 - (γ1 + γ2 - g) * caganLo γ1 γ2 g + γ1 = 0 ∧
      γ2 * caganHi γ1 γ2 g ^ 2 - (γ1 + γ2 - g) * caganHi γ1 γ2 g + γ1 = 0 ∧
      caganLo γ1 γ2 g + caganHi γ1 γ2 g = (γ1 + γ2 - g) / γ2 ∧
      caganLo γ1 γ2 g * caganHi γ1 γ2 g = γ1 / γ2 ∧
      1 < caganLo γ1 γ2 g ∧ caganLo γ1 γ2 g < caganHi γ1 γ2 g ∧
      caganHi γ1 γ2 g < γ1 / γ2 := by
  set D := caganDisc γ1 γ2 g
  set r := Real.sqrt D
  have hr : r ^ 2 = D := Real.sq_sqrt hD.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hD
  have hDe : D = (γ1 + γ2 - g) ^ 2 - 4 * γ1 * γ2 := rfl
  have hγ2' : γ2 ≠ 0 := hγ2.ne'
  have hlo : caganLo γ1 γ2 g = (γ1 + γ2 - g - r) / (2 * γ2) := rfl
  have hhi : caganHi γ1 γ2 g = (γ1 + γ2 - g + r) / (2 * γ2) := rfl
  have hr1 : r < γ1 + γ2 - g - 2 * γ2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hsum : caganLo γ1 γ2 g + caganHi γ1 γ2 g = (γ1 + γ2 - g) / γ2 := by
    rw [hlo, hhi]; field_simp; ring
  have hprod : caganLo γ1 γ2 g * caganHi γ1 γ2 g = γ1 / γ2 := by
    rw [hlo, hhi]; field_simp; nlinarith
  have hlo1 : 1 < caganLo γ1 γ2 g := by
    rw [hlo, lt_div_iff₀ (by linarith)]; linarith
  have hlohi : caganLo γ1 γ2 g < caganHi γ1 γ2 g := by
    rw [hlo, hhi]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
  refine ⟨?_, ?_, hsum, hprod, hlo1, hlohi, ?_⟩
  · rw [hlo]; field_simp; nlinarith
  · rw [hhi]; field_simp; nlinarith
  · rw [← hprod]
    have hpos : 0 < caganHi γ1 γ2 g := by linarith
    nlinarith

/-- Each `c₁λ₁ᵗ + c₂λ₂ᵗ` solves the price recursion
`γ₂p_{t+2} = (γ₁ + γ₂ − g)p_{t+1} − γ₁p_t`. -/
theorem cagan_char {γ1 γ2 g : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) (c1 c2 : ℝ) (t : ℕ) :
    γ2 * (c1 * caganLo γ1 γ2 g ^ (t + 2) + c2 * caganHi γ1 γ2 g ^ (t + 2)) =
      (γ1 + γ2 - g) * (c1 * caganLo γ1 γ2 g ^ (t + 1) + c2 * caganHi γ1 γ2 g ^ (t + 1)) -
        γ1 * (c1 * caganLo γ1 γ2 g ^ t + c2 * caganHi γ1 γ2 g ^ t) := by
  obtain ⟨hlo, hhi, -⟩ := cagan_roots hγ2 hg hgap hD
  simp only [pow_succ]
  linear_combination (c1 * caganLo γ1 γ2 g ^ t) * hlo + (c2 * caganHi γ1 γ2 g ^ t) * hhi

/-- The constants of the general solution `p_t = c₁λ₁ᵗ + c₂λ₂ᵗ` given `p₀`:
`c₂ = ((λ₂ − 1)p₀ − M₀/γ₂)/(λ₂ − λ₁)`. -/
noncomputable def caganC2 (γ1 γ2 g M0 p0 : ℝ) : ℝ :=
  ((caganHi γ1 γ2 g - 1) * p0 - M0 / γ2) / (caganHi γ1 γ2 g - caganLo γ1 γ2 g)

/-- The candidate price path `p_t = (p₀ − c₂)λ₁ᵗ + c₂λ₂ᵗ`. -/
noncomputable def caganP (γ1 γ2 g M0 p0 : ℝ) (t : ℕ) : ℝ :=
  (p0 - caganC2 γ1 γ2 g M0 p0) * caganLo γ1 γ2 g ^ t + caganC2 γ1 γ2 g M0 p0 * caganHi γ1 γ2 g ^ t

/-- LS, Exercise 5.7(b) (hint: the method of §5.5): in any equilibrium
`M_t = γ₁p_t − γ₂p_{t+1}`, the price level obeys
`γ₂p_{t+2} = (γ₁ + γ₂ − g)p_{t+1} − γ₁p_t`, `γ₂p₁ = (γ₁ − g)p₀ − M₀`, and therefore
`p_t = (p₀ − c₂)λ₁ᵗ + c₂λ₂ᵗ`. -/
theorem exercise_5_7_solution {γ1 γ2 g M0 : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) {p M : ℕ → ℝ} (he : caganEq γ1 γ2 g M0 p M) :
    (∀ t, M t = γ1 * p t - γ2 * p (t + 1)) ∧
      (∀ t, γ2 * p (t + 2) = (γ1 + γ2 - g) * p (t + 1) - γ1 * p t) ∧
      γ2 * p 1 = (γ1 - g) * p 0 - M0 ∧ ∀ t, p t = caganP γ1 γ2 g M0 (p 0) t := by
  obtain ⟨hp, -, h1, h20, h2⟩ := he
  obtain ⟨hlo, hhi, hsum, -, hlo1, hlohi, -⟩ := cagan_roots hγ2 hg hgap hD
  have hM : ∀ t, M t = γ1 * p t - γ2 * p (t + 1) := by
    intro t
    have := h1 t
    have hpt := (hp t).ne'
    field_simp at this
    linarith
  have hrec : ∀ t, γ2 * p (t + 2) = (γ1 + γ2 - g) * p (t + 1) - γ1 * p t := by
    intro t
    have := h2 t
    have hpt := (hp (t + 1)).ne'
    field_simp at this
    rw [hM, hM] at this
    linarith
  have hp1 : γ2 * p 1 = (γ1 - g) * p 0 - M0 := by
    have := h20
    have hpt := (hp 0).ne'
    field_simp at this
    rw [hM] at this
    linarith
  refine ⟨hM, hrec, hp1, ?_⟩
  set l1 := caganLo γ1 γ2 g
  set l2 := caganHi γ1 γ2 g
  set c2 := caganC2 γ1 γ2 g M0 (p 0)
  have hd : l2 - l1 ≠ 0 := by linarith
  have hc2 : c2 * (l2 - l1) = (l2 - 1) * p 0 - M0 / γ2 := div_mul_cancel₀ _ hd
  have hp1' : p 1 = ((γ1 - g) * p 0 - M0) / γ2 := by rw [eq_div_iff hγ2.ne']; linarith
  have e2 : p 1 = p 0 * (l1 + l2 - 1) - M0 / γ2 := by
    rw [hp1', hsum]; field_simp; ring
  have key : ∀ t, p t = caganP γ1 γ2 g M0 (p 0) t ∧
      p (t + 1) = caganP γ1 γ2 g M0 (p 0) (t + 1) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp [caganP], ?_⟩
      change p 1 = (p 0 - c2) * l1 ^ 1 + c2 * l2 ^ 1
      rw [pow_one, pow_one, e2]
      linear_combination -hc2
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      have h1 : γ2 * p (t + 2) = (γ1 + γ2 - g) * caganP γ1 γ2 g M0 (p 0) (t + 1) -
          γ1 * caganP γ1 γ2 g M0 (p 0) t := by rw [← ih.1, ← ih.2]; exact hrec t
      have h2 := cagan_char hγ2 hg hgap hD (p 0 - c2) c2 t
      exact mul_left_cancel₀ hγ2.ne' (h1.trans h2.symm)
  exact fun t => (key t).1

/-- **Exercise 5.7(b)** (LS, p. 148): there is a continuum of equilibria, one for each initial
price level `p₀ ≥ p₀_min = M₀/(γ₂(λ₂ − 1))`, and none with `p₀ < p₀_min`; `p₀_min > 0` is the
lowest initial price level of an equilibrium (`0 < γ₂`, `0 < g`, `γ₂ + g < γ₁`, `M₀ > 0`, positive
discriminant). -/
theorem exercise_5_7_b {γ1 γ2 g M0 : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) (hM0 : 0 < M0) (p0 : ℝ) (hp0 : 0 < p0) :
    (∃ p M : ℕ → ℝ, p 0 = p0 ∧ caganEq γ1 γ2 g M0 p M) ↔
      M0 / (γ2 * (caganHi γ1 γ2 g - 1)) ≤ p0 := by
  obtain ⟨hlo, hhi, hsum, -, hlo1, hlohi, -⟩ := cagan_roots hγ2 hg hgap hD
  set l1 := caganLo γ1 γ2 g
  set l2 := caganHi γ1 γ2 g
  have hd : 0 < l2 - l1 := by linarith
  have hl2 : 0 < l2 - 1 := by linarith
  have hc2iff : 0 ≤ caganC2 γ1 γ2 g M0 p0 ↔ M0 / (γ2 * (l2 - 1)) ≤ p0 := by
    rw [caganC2, div_nonneg_iff, div_le_iff₀ (mul_pos hγ2 hl2)]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · rw [sub_nonneg, div_le_iff₀ hγ2] at h; linarith
      · linarith
    · intro h
      left
      refine ⟨?_, hd.le⟩
      rw [sub_nonneg, div_le_iff₀ hγ2]; linarith
  rw [← hc2iff]
  constructor
  · rintro ⟨p, M, rfl, he⟩
    by_contra hneg0
    have hneg := lt_of_not_ge hneg0
    obtain ⟨-, -, -, hcl⟩ := exercise_5_7_solution hγ2 hg hgap hD he
    set c2 := caganC2 γ1 γ2 g M0 (p 0)
    have hr0 : 0 < l1 / l2 := div_pos (by linarith) (by linarith)
    have hr1 : l1 / l2 < 1 := (div_lt_one (by linarith)).2 hlohi
    have hlim : Tendsto (fun t : ℕ => (p 0 - c2) * (l1 / l2) ^ t + c2) atTop (𝓝 c2) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (p 0 - c2)).add_const
        c2
      simpa using this
    have hev := (hlim.eventually (gt_mem_nhds hneg))
    obtain ⟨t, ht⟩ := hev.exists
    have hpt := (he.1 t)
    rw [hcl t, caganP] at hpt
    have hl2t : 0 < l2 ^ t := pow_pos (by linarith) t
    have hfac : (p 0 - c2) * l1 ^ t + c2 * l2 ^ t = l2 ^ t * ((p 0 - c2) * (l1 / l2) ^ t + c2) := by
      rw [div_pow]; field_simp
    rw [hfac] at hpt
    nlinarith
  · intro hc2
    set c2 := caganC2 γ1 γ2 g M0 p0
    set p := caganP γ1 γ2 g M0 p0
    have hppos : ∀ t, 0 < p t := by
      intro t
      have h1 : l1 ^ t ≤ l2 ^ t := pow_le_pow_left₀ (by linarith) hlohi.le t
      have h2 : 0 < l1 ^ t := pow_pos (by linarith) t
      have : p0 * l1 ^ t ≤ p t := by
        simp only [p, caganP]; nlinarith
      nlinarith [mul_pos hp0 h2]
    have hchar : ∀ t, γ2 * p (t + 2) = (γ1 + γ2 - g) * p (t + 1) - γ1 * p t :=
      fun t => cagan_char hγ2 hg hgap hD (p0 - c2) c2 t
    have hp1 : γ2 * p 1 = (γ1 - g) * p 0 - M0 := by
      have hc : c2 * (l2 - l1) = (l2 - 1) * p0 - M0 / γ2 := div_mul_cancel₀ _ hd.ne'
      have e1 : p 1 = p0 * (l1 + l2 - 1) - M0 / γ2 := by
        change (p0 - c2) * l1 ^ 1 + c2 * l2 ^ 1 = _
        rw [pow_one, pow_one]
        linear_combination hc
      have e0 : p 0 = p0 := by simp [p, caganP]
      rw [e1, e0, hsum]
      field_simp
      ring
    set M : ℕ → ℝ := fun t => γ1 * p t - γ2 * p (t + 1)
    have hbud : ∀ t, M (t + 1) - M t = g * p (t + 1) := by
      intro t; simp only [M]; linarith [hchar t]
    have hbud0 : M 0 - M0 = g * p 0 := by simp only [M]; linarith
    have hMpos : ∀ t, 0 < M t := by
      intro t
      induction t with
      | zero => nlinarith [hppos 0]
      | succ t ih => nlinarith [hbud t, hppos (t + 1)]
    refine ⟨p, M, by simp [p, caganP], hppos, hMpos, fun t => ?_, ?_, fun t => ?_⟩
    · have := (hppos t).ne'
      simp only [M]
      field_simp
    · rw [hbud0, mul_div_assoc, div_self (hppos 0).ne', mul_one]
    · rw [hbud t, mul_div_assoc, div_self (hppos (t + 1)).ne', mul_one]

/-- **Exercise 5.7(c)** (LS, p. 148): in every equilibrium other than the one with the minimal
`p₀`, the gross inflation rate `p_{t+1}/p_t` and the gross money growth rate `M_{t+1}/M_t` both
converge to the higher stationary rate `λ₂`. -/
theorem exercise_5_7_c {γ1 γ2 g M0 : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) {p M : ℕ → ℝ} (he : caganEq γ1 γ2 g M0 p M)
    (hmin : M0 / (γ2 * (caganHi γ1 γ2 g - 1)) < p 0) :
    Tendsto (fun t => p (t + 1) / p t) atTop (𝓝 (caganHi γ1 γ2 g)) ∧
      Tendsto (fun t => M (t + 1) / M t) atTop (𝓝 (caganHi γ1 γ2 g)) := by
  obtain ⟨hM, -, -, hcl⟩ := exercise_5_7_solution hγ2 hg hgap hD he
  obtain ⟨-, -, -, -, hlo1, hlohi, hhig⟩ := cagan_roots hγ2 hg hgap hD
  set l1 := caganLo γ1 γ2 g
  set l2 := caganHi γ1 γ2 g
  set c2 := caganC2 γ1 γ2 g M0 (p 0)
  have hd : 0 < l2 - l1 := by linarith
  have hl2 : 0 < l2 - 1 := by linarith
  have hc2 : 0 < c2 := by
    simp only [c2, caganC2]
    refine div_pos ?_ hd
    rw [div_lt_iff₀ (mul_pos hγ2 hl2)] at hmin
    rw [sub_pos, div_lt_iff₀ hγ2]; linarith
  have hr0 : 0 < l1 / l2 := div_pos (by linarith) (by linarith)
  have hr1 : l1 / l2 < 1 := (div_lt_one (by linarith)).2 hlohi
  have hrt := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  have hπ : ∀ t, p (t + 1) / p t =
      ((p 0 - c2) * l1 * (l1 / l2) ^ t + c2 * l2) / ((p 0 - c2) * (l1 / l2) ^ t + c2) := by
    intro t
    rw [hcl (t + 1), hcl t, caganP, caganP]
    have hl2t : l2 ^ t ≠ 0 := pow_ne_zero _ (by linarith)
    have hl2' : l2 ≠ 0 := by linarith
    rw [div_pow, pow_succ, pow_succ]
    field_simp
    ring
  have hlimπ : Tendsto (fun t => p (t + 1) / p t) atTop (𝓝 l2) := by
    simp only [hπ]
    have hnum : Tendsto (fun t : ℕ => (p 0 - c2) * l1 * (l1 / l2) ^ t + c2 * l2) atTop
        (𝓝 (c2 * l2)) := by simpa using (hrt.const_mul ((p 0 - c2) * l1)).add_const (c2 * l2)
    have hden : Tendsto (fun t : ℕ => (p 0 - c2) * (l1 / l2) ^ t + c2) atTop (𝓝 c2) := by
      simpa using (hrt.const_mul (p 0 - c2)).add_const c2
    have := hnum.div hden hc2.ne'
    rwa [mul_div_cancel_left₀ _ hc2.ne'] at this
  refine ⟨hlimπ, ?_⟩
  have hp := he.1
  have hgr : γ1 - γ2 * l2 ≠ 0 := by
    have := (lt_div_iff₀ hγ2).1 hhig
    linarith
  have hMg : ∀ t, M (t + 1) / M t =
      (p (t + 1) / p t) * ((γ1 - γ2 * (p (t + 2) / p (t + 1))) /
        (γ1 - γ2 * (p (t + 1) / p t))) := by
    intro t
    rw [hM, hM]
    have h0 := (hp t).ne'
    have h1 := (hp (t + 1)).ne'
    have hMt : γ1 * p t - γ2 * p (t + 1) ≠ 0 := by rw [← hM]; exact (he.2.1 t).ne'
    have hMt' : γ1 - γ2 * (p (t + 1) / p t) ≠ 0 := by
      intro h; apply hMt; field_simp at h; linarith
    field_simp
  simp only [hMg]
  have h2 : Tendsto (fun t => p (t + 2) / p (t + 1)) atTop (𝓝 l2) :=
    (tendsto_add_atTop_iff_nat 1).2 hlimπ
  have hA : Tendsto (fun t => γ1 - γ2 * (p (t + 2) / p (t + 1))) atTop (𝓝 (γ1 - γ2 * l2)) :=
    tendsto_const_nhds.sub (h2.const_mul γ2)
  have hB : Tendsto (fun t => γ1 - γ2 * (p (t + 1) / p t)) atTop (𝓝 (γ1 - γ2 * l2)) :=
    tendsto_const_nhds.sub (hlimπ.const_mul γ2)
  have := hlimπ.mul (hA.div hB hgr)
  rwa [div_self hgr, mul_one] at this

/-- **Exercise 5.7(b), (d)** (LS, p. 148): the equilibrium with the minimal initial price level
`p₀ = M₀/(γ₂(λ₂ − 1))` has constant gross inflation (and money growth) equal to the lower
stationary rate `λ₁`; it is the unique equilibrium whose inflation rate converges to a limit
below `λ₂` (the book's "lower than the one you computed in part b" means part c). -/
theorem exercise_5_7_d {γ1 γ2 g M0 : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgap : γ2 + g < γ1)
    (hD : 0 < caganDisc γ1 γ2 g) (hM0 : 0 < M0) {p M : ℕ → ℝ} (he : caganEq γ1 γ2 g M0 p M) :
    (p 0 = M0 / (γ2 * (caganHi γ1 γ2 g - 1)) → ∀ t, p (t + 1) / p t = caganLo γ1 γ2 g) ∧
      ∀ π' : ℝ, Tendsto (fun t => p (t + 1) / p t) atTop (𝓝 π') → π' < caganHi γ1 γ2 g →
        p 0 = M0 / (γ2 * (caganHi γ1 γ2 g - 1)) ∧ π' = caganLo γ1 γ2 g := by
  obtain ⟨-, -, -, hcl⟩ := exercise_5_7_solution hγ2 hg hgap hD he
  obtain ⟨-, -, -, -, hlo1, hlohi, -⟩ := cagan_roots hγ2 hg hgap hD
  have hl2 : 0 < caganHi γ1 γ2 g - 1 := by linarith
  have hd : caganHi γ1 γ2 g - caganLo γ1 γ2 g ≠ 0 := by linarith
  have hmin_iff : p 0 = M0 / (γ2 * (caganHi γ1 γ2 g - 1)) ↔ caganC2 γ1 γ2 g M0 (p 0) = 0 := by
    rw [caganC2, div_eq_zero_iff, or_iff_left hd, sub_eq_zero, eq_div_iff hγ2.ne',
      eq_div_iff (mul_pos hγ2 hl2).ne']
    constructor <;> intro h <;> linarith
  have hlow : p 0 = M0 / (γ2 * (caganHi γ1 γ2 g - 1)) → ∀ t, p (t + 1) / p t = caganLo γ1 γ2 g := by
    intro h t
    have hc := hmin_iff.1 h
    rw [hcl (t + 1), hcl t, caganP, caganP, hc]
    have hp0 := (he.1 0).ne'
    have hl : caganLo γ1 γ2 g ^ t ≠ 0 := pow_ne_zero _ (by linarith)
    simp only [sub_zero, zero_mul, add_zero, pow_succ]
    field_simp
  refine ⟨hlow, fun π' hπ hlt => ?_⟩
  have hmin : p 0 = M0 / (γ2 * (caganHi γ1 γ2 g - 1)) := by
    rcases lt_trichotomy (p 0) (M0 / (γ2 * (caganHi γ1 γ2 g - 1))) with h | h | h
    · exact absurd ((exercise_5_7_b hγ2 hg hgap hD hM0 (p 0) (he.1 0)).1 ⟨p, M, rfl, he⟩)
        (not_le.2 h)
    · exact h
    · have := tendsto_nhds_unique hπ (exercise_5_7_c hγ2 hg hgap hD he h).1
      linarith
  refine ⟨hmin, ?_⟩
  have hc : Tendsto (fun t => p (t + 1) / p t) atTop (𝓝 (caganLo γ1 γ2 g)) := by
    simp only [hlow hmin]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hπ hc

/-- **Exercise 5.7(e)–(f)** (LS, p. 148): comparative statics in the deficit `g` (for admissible
`g < g'`): a larger permanent deficit lowers the higher stationary inflation rate and raises the
lower one; so the "larger permanent deficits cause larger inflation rates" view holds only at
the low-inflation equilibrium (the high one is on the wrong side of the Laffer curve). -/
theorem exercise_5_7_e {γ1 γ2 g g' : ℝ} (hγ2 : 0 < γ2) (hg : 0 < g) (hgg : g < g')
    (hgap : γ2 + g' < γ1) (hD' : 0 < caganDisc γ1 γ2 g') :
    caganHi γ1 γ2 g' < caganHi γ1 γ2 g ∧ caganLo γ1 γ2 g < caganLo γ1 γ2 g' := by
  have hD : caganDisc γ1 γ2 g' < caganDisc γ1 γ2 g := by
    simp only [caganDisc]; nlinarith
  have hDg : 0 < caganDisc γ1 γ2 g := hD'.trans hD
  have hsq : Real.sqrt (caganDisc γ1 γ2 g') < Real.sqrt (caganDisc γ1 γ2 g) :=
    Real.sqrt_lt_sqrt hD'.le hD
  have hhi : caganHi γ1 γ2 g' < caganHi γ1 γ2 g := by
    simp only [caganHi]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  refine ⟨hhi, ?_⟩
  obtain ⟨-, -, -, hp, -, -, -⟩ := cagan_roots hγ2 hg (by linarith) hDg
  obtain ⟨-, -, -, hp', -, -, -⟩ := cagan_roots hγ2 (hg.trans hgg) hgap hD'
  obtain ⟨-, -, -, -, h1, h2, -⟩ := cagan_roots hγ2 (hg.trans hgg) hgap hD'
  have hpos : 0 < caganHi γ1 γ2 g' := by linarith
  have hpos2 : 0 < caganHi γ1 γ2 g := hpos.trans hhi
  have e1 : caganLo γ1 γ2 g = γ1 / γ2 / caganHi γ1 γ2 g := by
    rw [← hp, mul_div_cancel_right₀ _ hpos2.ne']
  have e2 : caganLo γ1 γ2 g' = γ1 / γ2 / caganHi γ1 γ2 g' := by
    rw [← hp', mul_div_cancel_right₀ _ hpos.ne']
  rw [e1, e2]
  exact div_lt_div_of_pos_left (div_pos (by linarith) hγ2) hpos hhi

/-- **Exercise 5.7(a)–(e)** (LS, p. 148) at the book's numbers `γ₁ = 100`, `γ₂ = 50`,
`g = 0.05`: the assumptions hold, the stationary rates are `1.001 < λ₁ < 1.0011` and
`1.9979 < λ₂ < 1.9981`; with `g = 0.075` the assumptions still hold. -/
theorem exercise_5_7_numbers :
    caganDisc 100 50 0.05 = 2485.0025 ∧ 1.001 < caganLo 100 50 0.05 ∧
      caganLo 100 50 0.05 < 1.0011 ∧ 1.9979 < caganHi 100 50 0.05 ∧
      caganHi 100 50 0.05 < 1.9981 ∧ 0 < caganDisc 100 50 0.075 := by
  have hD : caganDisc 100 50 0.05 = 2485.0025 := by norm_num [caganDisc]
  have hs1 : (49.84 : ℝ) < Real.sqrt 2485.0025 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2485.0025 < 49.85 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨hD, ?_, ?_, ?_, ?_, by norm_num [caganDisc]⟩
  · rw [caganLo, hD, lt_div_iff₀ (by norm_num)]; linarith
  · rw [caganLo, hD, div_lt_iff₀ (by norm_num)]; linarith
  · rw [caganHi, hD, lt_div_iff₀ (by norm_num)]; linarith
  · rw [caganHi, hD, div_lt_iff₀ (by norm_num)]; linarith

/-! ### Certainty equivalence for a general LQ problem (Exercises 5.8, 5.9) -/

omit [Fintype U] [DecidableEq U] in
/-- Certainty equivalence for a general LQ problem (with cross term), used in Exercises 5.8(a)
and 5.9(b): if `P ⪰ 0` solves the Riccati equation, then for any two shock loadings `C`, `C'`
the stochastic Bellman equations with `v_C(z) = −z'Pz − β(1 − β)⁻¹tr(PCC')` have the same
maximisers, `u = −Fx` with `F` independent of the loading. -/
theorem exq_certainty [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
    {ν : Measure (E → ℝ)} (hν : LSShockLaw ν) (L : LSProblem X U E) (C' : Matrix X E ℝ)
    (hR : L.R.PosDef) (hβ0 : 0 ≤ L.β) (hβ1 : L.β < 1) {P : Matrix X X ℝ} (hP : P.PosSemidef)
    (hfix : L.T P = P) (x : X → ℝ) (u : U → ℝ) :
    (L.bellObj ν (fun z => -(z ⬝ᵥ (P *ᵥ z)) - (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ))) x u =
        -(x ⬝ᵥ (P *ᵥ x)) - (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ)) ↔ u = -(L.F P *ᵥ x)) ∧
      (({ L with C := C' } : LSProblem X U E).bellObj ν (fun z => -(z ⬝ᵥ (P *ᵥ z)) -
          (1 - L.β)⁻¹ * (L.β * trace (P * C' * C'ᵀ))) x u =
        -(x ⬝ᵥ (P *ᵥ x)) - (1 - L.β)⁻¹ * (L.β * trace (P * C' * C'ᵀ)) ↔ u = -(L.F P *ᵥ x)) :=
  ⟨(L.eq_9_16_9_17 hν hR hβ0 hβ1 hP hfix x).2 u,
    (({ L with C := C' } : LSProblem X U E).eq_9_16_9_17 hν hR hβ0 hβ1 hP hfix x).2 u⟩

/-! ### Exercise 5.8: tax smoothing -/

/-- LS, Exercise 5.8(a): the transition on `x_t = (b_t, g_{Pt}, g_{Tt}, 1)` with control
`u_t = b_{t+1}`. -/
def ex58A (ρ μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, ρ, (1 - ρ) * μ; 0, 0, 0, 1]

/-- LS, Exercise 5.8(a): the control matrix. -/
def ex58B : Matrix (Fin 4) (Fin 1) ℝ := !![1; 0; 0; 0]

/-- LS, Exercise 5.8(a): the shock loadings of `(ε₁, ε₂)`. -/
def ex58C (c1 c2 : ℝ) : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; c1, 0; 0, c2; 0, 0]

/-- **Exercise 5.8(a)** (LS, p. 149): with state `x_t = (b_t, g_{Pt}, g_{Tt}, 1)` and control
`u_t = b_{t+1}`, the laws of motion (2) are `x_{t+1} = Ax_t + Bu_t + Cε_{t+1}`, the budget (4)
gives `T_t = h'x_t + qu_t` with `h = (−1, 1, 1, 0)`, and the loss
`W(T_t) = w₁T_t + w₂T_t²/2` is the quadratic form `x'Rx + u'Qu + 2u'Hx` with
`R = (w₂/2)hh' + (w₁/2)(he' + eh')`, `Q = w₂q²/2`, `H = q((w₂/2)h + (w₁/2)e)'`, `e = (0, 0, 0, 1)`;
so the problem is an LQ problem (with cross term) whose value function is quadratic and whose
decision rule is linear (Exercise 5.1, `exq_certainty`). -/
theorem exercise_5_8_a (ρ μ c1 c2 q w1 w2 b gP gT b' e1 e2 : ℝ) :
    ex58A ρ μ *ᵥ ![b, gP, gT, 1] + ex58B *ᵥ ![b'] + ex58C c1 c2 *ᵥ ![e1, e2] =
        ![b', gP + c1 * e1, (1 - ρ) * μ + ρ * gT + c2 * e2, 1] ∧
      w1 * (gT + gP + q * b' - b) + w2 / 2 * (gT + gP + q * b' - b) ^ 2 =
        ![b, gP, gT, 1] ⬝ᵥ (((w2 / 2) • vecMulVec ![-1, 1, 1, 0] ![-1, 1, 1, 0] +
            (w1 / 2) • (vecMulVec ![-1, 1, 1, 0] ![0, 0, 0, 1] +
              vecMulVec ![0, 0, 0, 1] ![-1, 1, 1, 0])) *ᵥ ![b, gP, gT, 1]) +
          ![b'] ⬝ᵥ ((w2 / 2 * q ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![b']) +
          2 * (![b'] ⬝ᵥ ((Matrix.of fun _ j => q * (w2 / 2 * ![-1, 1, 1, 0] j +
            w1 / 2 * ![0, 0, 0, 1] j)) *ᵥ ![b, gP, gT, 1])) := by
  constructor
  · ext k
    fin_cases k <;> simp [ex58A, ex58B, ex58C]
    all_goals ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- **Exercise 5.8(b)** (LS, p. 150): under a linear tax rule, i.e. the decision rule
`b_{t+1} = −Fx_t`, the joint law of motion is the linear state-space system
`x_{t+1} = (A − BF)x_t + Cε_{t+1}`, with taxes `T_t = (h − qF')'x_t` linear in the state. -/
theorem exercise_5_8_b (ρ μ c1 c2 q : ℝ) (F : Matrix (Fin 1) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (ε : Fin 2 → ℝ) :
    ex58A ρ μ *ᵥ x + ex58B *ᵥ (-(F *ᵥ x)) + ex58C c1 c2 *ᵥ ε =
        (ex58A ρ μ - ex58B * F) *ᵥ x + ex58C c1 c2 *ᵥ ε ∧
      ![-1, 1, 1, 0] ⬝ᵥ x + q * (-(F *ᵥ x)) 0 = (![-1, 1, 1, 0] - q • fun j => F 0 j) ⬝ᵥ x := by
  constructor
  · rw [sub_mulVec, mulVec_neg, ← mulVec_mulVec, sub_eq_add_neg]
  · simp [dotProduct, mulVec, Fin.sum_univ_four]
    ring

/-! ### Exercise 5.9: a permanent income planner -/

/-- LS, Exercise 5.9 Part I(a): the transition on `x_t = (k_t, b_t, d_t, 1)` with control `c_t`
(`k_{t+1} = (γ + 1 − δ)k_t + d_t − c_t`). -/
def ex59A (γ δ ρb ρd μb μd : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![γ + 1 - δ, 0, 1, 0; 0, ρb, 0, μb * (1 - ρb); 0, 0, ρd, μd * (1 - ρd); 0, 0, 0, 1]

/-- LS, Exercise 5.9: the control matrix. -/
def ex59B : Matrix (Fin 4) (Fin 1) ℝ := !![-1; 0; 0; 0]

/-- LS, Exercise 5.9: the shock loadings `(σ_b, σ_d)`. -/
def ex59C (σb σd : ℝ) : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; σb, 0; 0, σd; 0, 0]

/-- **Exercise 5.9 Part I(a)** (LS, pp. 150–151): with state `x_t = (k_t, b_t, d_t, 1)` and
control `c_t` (so `i_t = γk_t + d_t − c_t`), the technology and shock processes are
`x_{t+1} = Ax_t + Bc_t + Cε_{t+1}`, and the loss `.5[(c_t − b_t)² + ei_t²]` is
`x'Rx + c'Qc + 2c'Hx` with `R = .5(mm' + enn')`, `Q = .5(1 + e)`, `H = .5(m − en)'`,
`m = (0, −1, 0, 0)`, `n = (γ, 0, 1, 0)`. -/
theorem exercise_5_9_a (γ δ ρb ρd μb μd σb σd e k b d c eb ed : ℝ) :
    ex59A γ δ ρb ρd μb μd *ᵥ ![k, b, d, 1] + ex59B *ᵥ ![c] + ex59C σb σd *ᵥ ![eb, ed] =
        ![(1 - δ) * k + (γ * k + d - c), μb * (1 - ρb) + ρb * b + σb * eb,
          μd * (1 - ρd) + ρd * d + σd * ed, 1] ∧
      (1 / 2 : ℝ) * ((c - b) ^ 2 + e * (γ * k + d - c) ^ 2) =
        ![k, b, d, 1] ⬝ᵥ (((1 / 2 : ℝ) • (vecMulVec ![0, -1, 0, 0] ![0, -1, 0, 0] +
            e • vecMulVec ![γ, 0, 1, 0] ![γ, 0, 1, 0])) *ᵥ ![k, b, d, 1]) +
          ![c] ⬝ᵥ (((1 + e) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![c]) +
          2 * (![c] ⬝ᵥ ((Matrix.of fun _ j => (1 / 2 : ℝ) * (![0, -1, 0, 0] j -
            e * ![γ, 0, 1, 0] j)) *ᵥ ![k, b, d, 1])) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex59A, ex59B, ex59C]
    all_goals ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- **Exercise 5.9 Part I(b)** (LS, p. 151): by certainty equivalence the decision rule does not
depend on `σ_b`, `σ_d`: the stochastic Bellman equations for the problem's loading
`C = C(σ_b, σ_d)` and any other `C(σ_b', σ_d')` have the same maximisers `c = −Fx` (`F` is the
same matrix for every `σ`'s). -/
theorem exercise_5_9_b {ν : Measure (Fin 2 → ℝ)} (hν : LSShockLaw ν) (L : LSProblem (Fin 4)
    (Fin 1) (Fin 2)) (σb' σd' : ℝ) (hR : L.R.PosDef)
    (hβ0 : 0 ≤ L.β) (hβ1 : L.β < 1) {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.PosSemidef)
    (hfix : L.T P = P) (x : Fin 4 → ℝ) (u : Fin 1 → ℝ) :
    (L.bellObj ν (fun z => -(z ⬝ᵥ (P *ᵥ z)) - (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ))) x u =
        -(x ⬝ᵥ (P *ᵥ x)) - (1 - L.β)⁻¹ * (L.β * trace (P * L.C * L.Cᵀ))) ↔
      (({ L with C := ex59C σb' σd' } : LSProblem (Fin 4) (Fin 1) (Fin 2)).bellObj ν
          (fun z => -(z ⬝ᵥ (P *ᵥ z)) -
            (1 - L.β)⁻¹ * (L.β * trace (P * ex59C σb' σd' * (ex59C σb' σd')ᵀ))) x u =
        -(x ⬝ᵥ (P *ᵥ x)) - (1 - L.β)⁻¹ * (L.β * trace (P * ex59C σb' σd' * (ex59C σb' σd')ᵀ))) := by
  have h := exq_certainty hν L (ex59C σb' σd') hR hβ0 hβ1 hP hfix x u
  rw [h.1, h.2]

/-- LS, Exercise 5.9, p. 151 (correction): the gross return on capital is `γ + 1 − δ` (one unit
of consumption forgone at `t` raises `k_{t+1}` by one and the resources of `t + 1` by
`γ + 1 − δ`), so the Hall–Friedman condition is `β(γ + 1 − δ) = 1`; the printed `βγ(1 − δ) = 1`
is a different condition: at `β = δ = 1/2`, `γ = 4` it holds while `β(γ + 1 − δ) = 9/4`. -/
theorem exercise_5_9_return (γ δ ρb ρd μb μd : ℝ) :
    ex59A γ δ ρb ρd μb μd 0 0 = γ + 1 - δ ∧
      ((1 / 2 : ℝ) * 4 * (1 - 1 / 2) = 1 ∧ (1 / 2 : ℝ) * (4 + 1 - 1 / 2) ≠ 1) := by
  refine ⟨by simp [ex59A], by norm_num, by norm_num⟩

/-! ### Exercise 5.10: evaluating and improving a fixed rule -/

/-- LS, Exercise 5.10(a): the closed loop on `x_t = (k_t, y_t, y_{t−1}, 1)` under
`c_t = αy_t + (R − 1)k_t`. -/
def ex510A (Rr α ρ1 ρ2 μy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Rr * (2 - Rr), Rr * (1 - α), 0, 0; 0, ρ1, ρ2, μy * (1 - ρ1 - ρ2); 0, 1, 0, 0; 0, 0, 0, 1]

/-- LS, Exercise 5.10: the shock loading. -/
def ex510C (σ : ℝ) : Matrix (Fin 4) (Fin 1) ℝ := !![0; σ; 0; 0]

/-- **Exercise 5.10(a)** (LS, p. 152): under the rule `c_t = αy_t + (R − 1)k_t` the state
`x_t = (k_t, y_t, y_{t−1}, 1)` follows `x_{t+1} = A_cx_t + Cε_{t+1}` and
`(c_t − b)² = x_t'hh'x_t`, `h = (R − 1, α, 0, −b)`; so the value is `−.5(x'Vx + d)` with
`V = hh' + βA_c'VA_c` and `d = β(1 − β)⁻¹tr(VCC')` (`exq_bellman`). -/
theorem exercise_5_10_a (Rr α ρ1 ρ2 μy σ b k y y1 e : ℝ) :
    ex510A Rr α ρ1 ρ2 μy *ᵥ ![k, y, y1, 1] + ex510C σ *ᵥ ![e] =
        ![Rr * (k + y - (α * y + (Rr - 1) * k)),
          μy * (1 - ρ1 - ρ2) + ρ1 * y + ρ2 * y1 + σ * e, y, 1] ∧
      (α * y + (Rr - 1) * k - b) ^ 2 =
        ![k, y, y1, 1] ⬝ᵥ (vecMulVec ![Rr - 1, α, 0, -b] ![Rr - 1, α, 0, -b] *ᵥ
          ![k, y, y1, 1]) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex510A, ex510C]
    all_goals ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four, vecMulVec_apply]
    ring

/-- LS, Exercise 5.10(b): the controlled transition, `k_{t+1} = R(k_t + y_t − c_t)`. -/
def ex510Au (Rr ρ1 ρ2 μy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Rr, Rr, 0, 0; 0, ρ1, ρ2, μy * (1 - ρ1 - ρ2); 0, 1, 0, 0; 0, 0, 0, 1]

/-- **Exercise 5.10(b)** (LS, p. 152): for the Howard improvement step, the consumer's problem
with control `c_t` is `x_{t+1} = Ax_t + Bc_t + Cε_{t+1}`, `B = (−R, 0, 0, 0)'`, with loss
`(c − b)² = x'Rx + c'Qc + 2c'Hx`, `R = b²ee'`, `Q = 1`, `H = −be'`, `e = (0, 0, 0, 1)`; the improved
rule is the maximiser of Exercise 5.1 at the value matrix `V` of the old rule
(`exercise_5_1_a`). -/
theorem exercise_5_10_b (Rr ρ1 ρ2 μy σ b k y y1 c e : ℝ) :
    ex510Au Rr ρ1 ρ2 μy *ᵥ ![k, y, y1, 1] + !![-Rr; 0; 0; 0] *ᵥ ![c] + ex510C σ *ᵥ ![e] =
        ![Rr * (k + y - c), μy * (1 - ρ1 - ρ2) + ρ1 * y + ρ2 * y1 + σ * e, y, 1] ∧
      (c - b) ^ 2 = ![k, y, y1, 1] ⬝ᵥ ((b ^ 2 • vecMulVec ![0, 0, 0, 1] ![0, 0, 0, 1]) *ᵥ
          ![k, y, y1, 1]) + ![c] ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![c]) +
        2 * (![c] ⬝ᵥ ((Matrix.of fun _ j => -b * ![0, 0, 0, 1] j) *ᵥ ![k, y, y1, 1])) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex510Au, ex510C]
    all_goals ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-! ### Exercises 5.11–5.14 -/

/-- LS, Exercise 5.11(a): the transition on `x_t = (y_t, Y_t, 1)` with control
`v_t = y_{t+1} − y_t`. -/
def ex511A (H0 H1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, H1, H0; 0, 0, 1]

/-- LS, Exercise 5.11(a): the return matrix, `(A₀ − A₁Y)y = −x'Rx`. -/
noncomputable def ex511R (A0 A1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, A1 / 2, -A0 / 2; A1 / 2, 0, 0; -A0 / 2, 0, 0]

/-- **Exercise 5.11(a)** (LS, pp. 152–153): the firm's Bellman equation
`v(y, Y) = max_v {(A₀ − A₁Y)y − .5dv² + βv(y + v, H₀ + H₁Y)}` is that of a regulator on
`x = (y, Y, 1)`: `x' = Ax + Bv` and `R_t = −(x'Rx + v'Qv)` with `Q = d/2`. -/
theorem exercise_5_11_a (A0 A1 H0 H1 d y Y v : ℝ) :
    ex511A H0 H1 *ᵥ ![y, Y, 1] + !![1; 0; 0] *ᵥ ![v] = ![y + v, H0 + H1 * Y, 1] ∧
      (A0 - A1 * Y) * y - d / 2 * v ^ 2 =
        -(![y, Y, 1] ⬝ᵥ (ex511R A0 A1 *ᵥ ![y, Y, 1]) +
          ![v] ⬝ᵥ ((d / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![v])) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex511A]
    all_goals ring
  · simp [ex511R, mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- LS, Exercise 5.12(a): the transition on `x_t = (y_t, Y_t, 1, u_t)`. -/
def ex512A (H0 H1 H2 ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, H1, H0, H2; 0, 0, 1, 0; 0, 0, 0, ρ]

/-- LS, Exercise 5.12(a): the return matrix, `(A₀ − A₁Y + u)y = −x'Rx`. -/
noncomputable def ex512R (A0 A1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, A1 / 2, -A0 / 2, -1 / 2; A1 / 2, 0, 0, 0; -A0 / 2, 0, 0, 0; -1 / 2, 0, 0, 0]

/-- **Exercise 5.12(a)** (LS, pp. 153–154): with the demand shock in the state
`x = (y, Y, 1, u)`, `x' = Ax + Bv + Cε` and `p_ty_t − .5dv_t² = −(x'Rx + v'Qv)`. -/
theorem exercise_5_12_a (A0 A1 H0 H1 H2 ρ σu d y Y u v e : ℝ) :
    ex512A H0 H1 H2 ρ *ᵥ ![y, Y, 1, u] + !![1; 0; 0; 0] *ᵥ ![v] + !![0; 0; 0; σu] *ᵥ ![e] =
        ![y + v, H0 + H1 * Y + H2 * u, 1, ρ * u + σu * e] ∧
      (A0 - A1 * Y + u) * y - d / 2 * v ^ 2 =
        -(![y, Y, 1, u] ⬝ᵥ (ex512R A0 A1 *ᵥ ![y, Y, 1, u]) +
          ![v] ⬝ᵥ ((d / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![v])) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex512A]
    all_goals ring
  · simp [ex512R, mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- LS, Exercise 5.13(a): the transition on `x_t = (a_t, y_t, y_{t−1}, 1)`. -/
def ex513A (Rr ρ1 ρ2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Rr, 1, 0, 0; 0, ρ1, ρ2, 1 - ρ1 - ρ2; 0, 1, 0, 0; 0, 0, 0, 1]

/-- **Exercise 5.13(a)** (LS, p. 154): the household's Bellman equation is that of a stochastic
regulator on `x = (a, y, y_{−1}, 1)` with control `c`: `x' = Ax + Bc + Cε` and
`.5(c − b)² + .5εa² = x'Rx + c'Qc + 2c'Hx` with `R = .5(b²e₄e₄' + εe₁e₁')`, `Q = .5`,
`H = −.5be₄'` (`ε` the asset penalty, here `pen`). -/
theorem exercise_5_13_a (Rr ρ1 ρ2 σy b pen a y y1 c e : ℝ) :
    ex513A Rr ρ1 ρ2 *ᵥ ![a, y, y1, 1] + !![-1; 0; 0; 0] *ᵥ ![c] + !![0; σy; 0; 0] *ᵥ ![e] =
        ![Rr * a + y - c, (1 - ρ1 - ρ2) + ρ1 * y + ρ2 * y1 + σy * e, y, 1] ∧
      (1 / 2 : ℝ) * (c - b) ^ 2 + (1 / 2 : ℝ) * pen * a ^ 2 =
        ![a, y, y1, 1] ⬝ᵥ (((1 / 2 : ℝ) • (b ^ 2 • vecMulVec ![0, 0, 0, 1] ![0, 0, 0, 1] +
            pen • vecMulVec ![1, 0, 0, 0] ![1, 0, 0, 0])) *ᵥ ![a, y, y1, 1]) +
          ![c] ⬝ᵥ ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![c]) +
          2 * (![c] ⬝ᵥ ((Matrix.of fun _ j => -(1 / 2 : ℝ) * b * ![0, 0, 0, 1] j) *ᵥ
            ![a, y, y1, 1])) := by
  constructor
  · ext i
    fin_cases i <;> simp [ex513A]
    all_goals ring
  · simp [mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- LS, Exercise 5.14(a): the transition on `x_t = (a_t, y_t, y_{t−1}, y_{t−2}, y_{t−3}, 1)`. -/
def ex514A (Rr ρ1 ρ2 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![Rr, 1, 0, 0, 0, 0; 0, ρ1, 0, 0, ρ2, 1 - ρ1 - ρ2; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1]

/-- **Exercise 5.14(a)** (LS, pp. 154–155): with `y_{t+1} = (1 − ρ₁ − ρ₂) + ρ₁y_t + ρ₂y_{t−3}`
the state is `x = (a, y, y_{−1}, y_{−2}, y_{−3}, 1)` and `x' = Ax + Bc + Cε`; the loss is as in
Exercise 5.13 (`exercise_5_13_a`). -/
theorem exercise_5_14_a (Rr ρ1 ρ2 σy a y y1 y2 y3 c e : ℝ) :
    ex514A Rr ρ1 ρ2 *ᵥ ![a, y, y1, y2, y3, 1] + !![-1; 0; 0; 0; 0; 0] *ᵥ ![c] +
        !![0; σy; 0; 0; 0; 0] *ᵥ ![e] =
      ![Rr * a + y - c, (1 - ρ1 - ρ2) + ρ1 * y + ρ2 * y3 + σy * e, y, y1, y2, 1] := by
  ext i
  fin_cases i <;> simp [ex514A]
  all_goals ring

end LS.LinearQuadraticDP
