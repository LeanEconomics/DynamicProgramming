/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LinearQuadratic.LSFiniteHorizon
import LinearQuadratic.LSHall

/-!
# Linear Markov perfect equilibria: stacked Riccati equations

Ljungqvist and Sargent (LS), §7.7, pp. 240–242, equations (7.7.1)–(7.7.7).

Two players move a state by `x_{t+1} = A_tx_t + B_{1t}u_{1t} + B_{2t}u_{2t}` (7.7.1) over the
horizon `t = 0, …, T − 1` (the book's `t₀ = 0`, `t₁ = T`). Player 1 minimises
`∑ βᵗ(x_t'R₁x_t + u_{1t}'Q₁u_{1t} + u_{2t}'S₁u_{2t})` (7.7.2) and player 2 the analogue (7.7.3);
the book's game is undiscounted, `β = 1`. Players use linear rules `u_{jt} = −F_{jt}x_t`.

* `LQGame.Best1`, `LQGame.Best2`, `LQGame.IsMPE`: the definition of p. 241: each player's rule
  is optimal among all control sequences, given the other's rule.
* **Each best response is an optimal linear regulator** (p. 241): given `F₂`, player 1 faces the
  regulator with transition `A_t − B_{2t}F_{2t}` and state cost `R₁ + F₂'S₁F₂` (`prob1`,
  `lq_loss1`, `lq_path1`), solved by Miao's finite-horizon Proposition 9.2.1
  (`ls_finite_seq_optimal`): the Riccati gain is a best response (`lq_best1`, `lq_best2`).
* The recursions (7.7.4)–(7.7.7) with `P_{jT} = 0`, for `β = 1` (`eq_7_7_4`, `eq_7_7_5`,
  `eq_7_7_6`, `eq_7_7_7`); a solution of the coupled recursions is a Markov perfect equilibrium
  (`lq_mpe`).
* p. 242: given `P_{1,t+1}`, `P_{2,t+1}`, (7.7.4) and (7.7.6) are the linear system
  `(B₁'P₁B₁ + Q₁)F₁ + B₁'P₁B₂F₂ = B₁'P₁A`, `B₂'P₂B₁F₁ + (B₂'P₂B₂ + Q₂)F₂ = B₂'P₂A`
  (`eq_7_7_linear`).
* A proved instance: when player 2's controls do not move the state (`B₂ = 0`), player 1's
  regulator rule with `F₂ = 0` is a Markov perfect equilibrium (`lq_mpe_exists_B2_zero`).
-/

namespace LS.RecursiveEquilibriumI

open Matrix

/-- The two-player linear quadratic game of LS §7.7. -/
structure LQGame (X U1 U2 : Type*) where
  /-- `A_t` -/
  A : ℕ → Matrix X X ℝ
  /-- `B_{1t}` -/
  B1 : ℕ → Matrix X U1 ℝ
  /-- `B_{2t}` -/
  B2 : ℕ → Matrix X U2 ℝ
  /-- player 1's state cost `R₁` -/
  R1 : Matrix X X ℝ
  /-- player 1's own-control cost `Q₁` -/
  Q1 : Matrix U1 U1 ℝ
  /-- player 1's cost of player 2's control `S₁` -/
  S1 : Matrix U2 U2 ℝ
  /-- player 2's state cost `R₂` -/
  R2 : Matrix X X ℝ
  /-- player 2's own-control cost `Q₂` -/
  Q2 : Matrix U2 U2 ℝ
  /-- player 2's cost of player 1's control `S₂` -/
  S2 : Matrix U1 U1 ℝ
  /-- the discount factor (`1` in the book) -/
  β : ℝ
  /-- the horizon `T = t₁ − t₀` -/
  hor : ℕ

namespace LQGame

variable {X U1 U2 : Type*} [Fintype X] [Fintype U1] [Fintype U2] (G : LQGame X U1 U2)

/-- LS, (7.7.2), p. 240: player 1's loss `∑_{t<T} βᵗ(x'R₁x + u₁'Q₁u₁ + u₂'S₁u₂)`. -/
noncomputable def loss1 (x : ℕ → X → ℝ) (u1 : ℕ → U1 → ℝ) (u2 : ℕ → U2 → ℝ) : ℝ :=
  ∑ t ∈ Finset.range G.hor, G.β ^ t * (x t ⬝ᵥ (G.R1 *ᵥ x t) + u1 t ⬝ᵥ (G.Q1 *ᵥ u1 t) +
    u2 t ⬝ᵥ (G.S1 *ᵥ u2 t))

/-- LS, (7.7.3), p. 240: player 2's loss `∑_{t<T} βᵗ(x'R₂x + u₂'Q₂u₂ + u₁'S₂u₁)`. -/
noncomputable def loss2 (x : ℕ → X → ℝ) (u1 : ℕ → U1 → ℝ) (u2 : ℕ → U2 → ℝ) : ℝ :=
  ∑ t ∈ Finset.range G.hor, G.β ^ t * (x t ⬝ᵥ (G.R2 *ᵥ x t) + u2 t ⬝ᵥ (G.Q2 *ᵥ u2 t) +
    u1 t ⬝ᵥ (G.S2 *ᵥ u1 t))

/-- LS, (7.7.1), p. 240: `x_{t+1} = A_tx_t + B_{1t}u_{1t} + B_{2t}u_{2t}` for `t < T`. -/
def IsPath (x : ℕ → X → ℝ) (u1 : ℕ → U1 → ℝ) (u2 : ℕ → U2 → ℝ) : Prop :=
  ∀ t < G.hor, x (t + 1) = G.A t *ᵥ x t + G.B1 t *ᵥ u1 t + G.B2 t *ᵥ u2 t

/-- Player 1's rule `F₁` is a best response to `F₂`: along (7.7.1) with `u₂ = −F₂x`, no control
sequence `u₁` gives player 1 a lower loss than `u₁ = −F₁x` from the same `x₀`. -/
def Best1 (F1 : ℕ → Matrix U1 X ℝ) (F2 : ℕ → Matrix U2 X ℝ) : Prop :=
  ∀ (x : ℕ → X → ℝ) (u1 : ℕ → U1 → ℝ) (xs : ℕ → X → ℝ),
    G.IsPath x u1 (fun t => -(F2 t *ᵥ x t)) →
    G.IsPath xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) → xs 0 = x 0 →
    G.loss1 xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) ≤
      G.loss1 x u1 (fun t => -(F2 t *ᵥ x t))

/-- Player 2's rule `F₂` is a best response to `F₁`. -/
def Best2 (F1 : ℕ → Matrix U1 X ℝ) (F2 : ℕ → Matrix U2 X ℝ) : Prop :=
  ∀ (x : ℕ → X → ℝ) (u2 : ℕ → U2 → ℝ) (xs : ℕ → X → ℝ),
    G.IsPath x (fun t => -(F1 t *ᵥ x t)) u2 →
    G.IsPath xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) → xs 0 = x 0 →
    G.loss2 xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) ≤
      G.loss2 x (fun t => -(F1 t *ᵥ x t)) u2

/-- LS, p. 241: a Markov perfect equilibrium is a pair of sequences `{F₁ₜ, F₂ₜ}` such that each
solves its player's problem given the other. -/
def IsMPE (F1 : ℕ → Matrix U1 X ℝ) (F2 : ℕ → Matrix U2 X ℝ) : Prop :=
  G.Best1 F1 F2 ∧ G.Best2 F1 F2

/-- LS, p. 241: player 1's problem given `F₂` as a finite-horizon regulator (Miao's
`LSFinProblem`): transition `A_t − B_{2t}F_{2t}`, control matrix `B_{1t}`, state cost
`R₁ + F₂'S₁F₂`, control cost `Q₁`, terminal `P_{1T} = 0`. -/
noncomputable def prob1 (F2 : ℕ → Matrix U2 X ℝ) : Miao.LinearQuadratic.LSFinProblem X U1 Unit where
  A := fun t => G.A t - G.B2 t * F2 t
  B := G.B1
  C := fun _ => 0
  Q := fun t => G.R1 + (F2 t)ᵀ * G.S1 * F2 t
  R := fun _ => G.Q1
  S := fun _ => 0
  β := G.β
  hor := G.hor
  PT := 0

/-- Player 2's problem given `F₁`. -/
noncomputable def prob2 (F1 : ℕ → Matrix U1 X ℝ) : Miao.LinearQuadratic.LSFinProblem X U2 Unit where
  A := fun t => G.A t - G.B1 t * F1 t
  B := G.B2
  C := fun _ => 0
  Q := fun t => G.R2 + (F1 t)ᵀ * G.S2 * F1 t
  R := fun _ => G.Q2
  S := fun _ => 0
  β := G.β
  hor := G.hor
  PT := 0

/-- `(−Fx)'S(−Fx) = x'(F'SF)x`. -/
theorem lq_quad_neg {U : Type*} [Fintype U] (F : Matrix U X ℝ) (S : Matrix U U ℝ) (x : X → ℝ) :
    (-(F *ᵥ x)) ⬝ᵥ (S *ᵥ -(F *ᵥ x)) = x ⬝ᵥ ((Fᵀ * S * F) *ᵥ x) := by
  rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Fᵀ, vecMul_transpose]

/-- LS, p. 241: with `u₂ = −F₂x`, player 1's loss is the regulator loss of `prob1 F₂`. -/
theorem lq_loss1 (F2 : ℕ → Matrix U2 X ℝ) (x : ℕ → X → ℝ) (u1 : ℕ → U1 → ℝ) :
    G.loss1 x u1 (fun t => -(F2 t *ᵥ x t)) = ∑ t ∈ Finset.range (G.prob1 F2).hor,
      (G.prob1 F2).β ^ t * ((G.prob1 F2).stage t).loss (x t) (u1 t) := by
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Miao.LinearQuadratic.LSProblem.loss, Miao.LinearQuadratic.LSFinProblem.stage, prob1,
    zero_mulVec, dotProduct_zero, mul_zero, add_zero, add_mulVec, dotProduct_add, lq_quad_neg]
  ring

/-- LS, p. 241: with `u₁ = −F₁x`, player 2's loss is the regulator loss of `prob2 F₁`. -/
theorem lq_loss2 (F1 : ℕ → Matrix U1 X ℝ) (x : ℕ → X → ℝ) (u2 : ℕ → U2 → ℝ) :
    G.loss2 x (fun t => -(F1 t *ᵥ x t)) u2 = ∑ t ∈ Finset.range (G.prob2 F1).hor,
      (G.prob2 F1).β ^ t * ((G.prob2 F1).stage t).loss (x t) (u2 t) := by
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Miao.LinearQuadratic.LSProblem.loss, Miao.LinearQuadratic.LSFinProblem.stage, prob2,
    zero_mulVec, dotProduct_zero, mul_zero, add_zero, add_mulVec, dotProduct_add, lq_quad_neg]
  ring

/-- LS, p. 241: with `u₂ = −F₂x`, (7.7.1) is `x_{t+1} = (A_t − B_{2t}F_{2t})x_t + B_{1t}u_{1t}`. -/
theorem lq_path1 (F2 : ℕ → Matrix U2 X ℝ) {x : ℕ → X → ℝ} {u1 : ℕ → U1 → ℝ}
    (h : G.IsPath x u1 (fun t => -(F2 t *ᵥ x t))) :
    ∀ t < (G.prob1 F2).hor,
      x (t + 1) = (G.prob1 F2).A t *ᵥ x t + (G.prob1 F2).B t *ᵥ u1 t := by
  intro t ht
  rw [h t ht]
  simp only [prob1, sub_mulVec, mulVec_neg, mulVec_mulVec]
  abel

/-- With `u₁ = −F₁x`, (7.7.1) is `x_{t+1} = (A_t − B_{1t}F_{1t})x_t + B_{2t}u_{2t}`. -/
theorem lq_path2 (F1 : ℕ → Matrix U1 X ℝ) {x : ℕ → X → ℝ} {u2 : ℕ → U2 → ℝ}
    (h : G.IsPath x (fun t => -(F1 t *ᵥ x t)) u2) :
    ∀ t < (G.prob2 F1).hor,
      x (t + 1) = (G.prob2 F1).A t *ᵥ x t + (G.prob2 F1).B t *ᵥ u2 t := by
  intro t ht
  rw [h t ht]
  simp only [prob2, sub_mulVec, mulVec_neg, mulVec_mulVec]
  abel

variable [DecidableEq U1] [DecidableEq U2]

omit [DecidableEq U2] in
/-- LS, p. 241: **player 1's Riccati rule is a best response.** If `F₁ₜ` is the gain of
player 1's regulator given `F₂` for `t < T`, then `F₁` is a best response to `F₂`. -/
theorem lq_best1 (hR1 : G.R1.PosSemidef) (hS1 : G.S1.PosSemidef) (hQ1 : G.Q1.PosDef)
    (hβ : 0 < G.β) {F1 : ℕ → Matrix U1 X ℝ} {F2 : ℕ → Matrix U2 X ℝ}
    (hF : ∀ t < G.hor, F1 t = (G.prob1 F2).Fg t) : G.Best1 F1 F2 := by
  intro x u1 xs hx hxs h0
  have hxs' : G.IsPath xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) := hxs
  have hJ : ∀ t < (G.prob1 F2).hor, ((G.prob1 F2).stage t).JointPSD := by
    intro t _
    have hQ := Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1
      (hR1.add (Miao.LinearQuadratic.SS.LQProblem.posSemidef_transpose_mul_mul hS1 (F2 t)))
    have hR := Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hQ1.posSemidef
    refine Miao.LinearQuadratic.ls_jointPSD_of_loss _ hQ.1 hR.1 fun x u => ?_
    simp only [Miao.LinearQuadratic.LSProblem.loss, Miao.LinearQuadratic.LSFinProblem.stage,
      prob1, zero_mulVec, dotProduct_zero, mul_zero, add_zero]
    exact add_nonneg (hQ.2 x) (hR.2 u)
  have hR : ∀ t < (G.prob1 F2).hor, ((G.prob1 F2).R t).PosDef := fun _ _ => hQ1
  have hPT : (G.prob1 F2).PT.PosSemidef := PosSemidef.zero
  have o1 := (G.prob1 F2).ls_finite_seq_optimal hJ hR hPT hβ x u1 (G.lq_path1 F2 hx)
  have o2 := (G.prob1 F2).ls_finite_seq_optimal hJ hR hPT hβ xs _ (G.lq_path1 F2 hxs')
  have heq := o2.2.2 fun t ht => by rw [hF t ht]
  have hz : ∀ y : X → ℝ, y ⬝ᵥ ((G.prob1 F2).PT *ᵥ y) = 0 := fun y => by
    simp [prob1]
  rw [hz, mul_zero, add_zero] at heq o1
  rw [lq_loss1, lq_loss1]
  rw [h0] at heq
  have := o1.1
  linarith

omit [DecidableEq U1] in
/-- Player 2's Riccati rule is a best response to `F₁`. -/
theorem lq_best2 (hR2 : G.R2.PosSemidef) (hS2 : G.S2.PosSemidef) (hQ2 : G.Q2.PosDef)
    (hβ : 0 < G.β) {F1 : ℕ → Matrix U1 X ℝ} {F2 : ℕ → Matrix U2 X ℝ}
    (hF : ∀ t < G.hor, F2 t = (G.prob2 F1).Fg t) : G.Best2 F1 F2 := by
  intro x u2 xs hx hxs h0
  have hxs' : G.IsPath xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) := hxs
  have hJ : ∀ t < (G.prob2 F1).hor, ((G.prob2 F1).stage t).JointPSD := by
    intro t _
    have hQ := Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1
      (hR2.add (Miao.LinearQuadratic.SS.LQProblem.posSemidef_transpose_mul_mul hS2 (F1 t)))
    have hR := Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hQ2.posSemidef
    refine Miao.LinearQuadratic.ls_jointPSD_of_loss _ hQ.1 hR.1 fun x u => ?_
    simp only [Miao.LinearQuadratic.LSProblem.loss, Miao.LinearQuadratic.LSFinProblem.stage,
      prob2, zero_mulVec, dotProduct_zero, mul_zero, add_zero]
    exact add_nonneg (hQ.2 x) (hR.2 u)
  have hR : ∀ t < (G.prob2 F1).hor, ((G.prob2 F1).R t).PosDef := fun _ _ => hQ2
  have hPT : (G.prob2 F1).PT.PosSemidef := PosSemidef.zero
  have o1 := (G.prob2 F1).ls_finite_seq_optimal hJ hR hPT hβ x u2 (G.lq_path2 F1 hx)
  have o2 := (G.prob2 F1).ls_finite_seq_optimal hJ hR hPT hβ xs _ (G.lq_path2 F1 hxs')
  have heq := o2.2.2 fun t ht => by rw [hF t ht]
  have hz : ∀ y : X → ℝ, y ⬝ᵥ ((G.prob2 F1).PT *ᵥ y) = 0 := fun y => by
    simp [prob2]
  rw [hz, mul_zero, add_zero] at heq o1
  rw [lq_loss2, lq_loss2]
  rw [h0] at heq
  have := o1.1
  linarith

/-- LS, p. 242: **a solution of the coupled Riccati recursions (7.7.4)–(7.7.7) is a Markov
perfect equilibrium.** -/
theorem lq_mpe (hR1 : G.R1.PosSemidef) (hS1 : G.S1.PosSemidef) (hQ1 : G.Q1.PosDef)
    (hR2 : G.R2.PosSemidef) (hS2 : G.S2.PosSemidef) (hQ2 : G.Q2.PosDef) (hβ : 0 < G.β)
    {F1 : ℕ → Matrix U1 X ℝ} {F2 : ℕ → Matrix U2 X ℝ}
    (hF1 : ∀ t < G.hor, F1 t = (G.prob1 F2).Fg t) (hF2 : ∀ t < G.hor, F2 t = (G.prob2 F1).Fg t) :
    G.IsMPE F1 F2 :=
  ⟨G.lq_best1 hR1 hS1 hQ1 hβ hF1, G.lq_best2 hR2 hS2 hQ2 hβ hF2⟩

omit [DecidableEq U2] in
/-- LS, (7.7.4), p. 241 (`β = 1`): player 1's gain
`F₁ₜ = (B₁'P₁,ₜ₊₁B₁ + Q₁)⁻¹B₁'P₁,ₜ₊₁(A − B₂F₂)`. -/
theorem eq_7_7_4 (hβ : G.β = 1) (F2 : ℕ → Matrix U2 X ℝ) (t : ℕ) :
    (G.prob1 F2).Fg t = ((G.B1 t)ᵀ * (G.prob1 F2).P (t + 1) * G.B1 t + G.Q1)⁻¹ *
      ((G.B1 t)ᵀ * (G.prob1 F2).P (t + 1) * (G.A t - G.B2 t * F2 t)) := by
  simp only [Miao.LinearQuadratic.LSFinProblem.Fg, Miao.LinearQuadratic.LSProblem.F,
    Miao.LinearQuadratic.LSProblem.G, Miao.LinearQuadratic.LSProblem.N,
    Miao.LinearQuadratic.LSFinProblem.stage]
  simp only [prob1, hβ, one_smul, transpose_zero, zero_add]
  rw [add_comm G.Q1]

omit [DecidableEq U2] in
/-- LS, (7.7.5), p. 241 (`β = 1`): `P₁ₜ = (A − B₂F₂)'P₁,ₜ₊₁(A − B₂F₂) + R₁ + F₂'S₁F₂ −
(A − B₂F₂)'P₁,ₜ₊₁B₁(B₁'P₁,ₜ₊₁B₁ + Q₁)⁻¹B₁'P₁,ₜ₊₁(A − B₂F₂)` for `t < T`, and `P₁_T = 0`. -/
theorem eq_7_7_5 (hβ : G.β = 1) (F2 : ℕ → Matrix U2 X ℝ) :
    (G.prob1 F2).P G.hor = 0 ∧ ∀ t < G.hor, (G.prob1 F2).P t =
      (G.A t - G.B2 t * F2 t)ᵀ * (G.prob1 F2).P (t + 1) * (G.A t - G.B2 t * F2 t) +
        (G.R1 + (F2 t)ᵀ * G.S1 * F2 t) -
      (G.A t - G.B2 t * F2 t)ᵀ * (G.prob1 F2).P (t + 1) * G.B1 t *
        ((G.B1 t)ᵀ * (G.prob1 F2).P (t + 1) * G.B1 t + G.Q1)⁻¹ *
        ((G.B1 t)ᵀ * (G.prob1 F2).P (t + 1) * (G.A t - G.B2 t * F2 t)) := by
  refine ⟨(G.prob1 F2).P_hor, fun t ht => ?_⟩
  rw [(G.prob1 F2).P_succ ht]
  simp only [Miao.LinearQuadratic.LSProblem.T, Miao.LinearQuadratic.LSProblem.G,
    Miao.LinearQuadratic.LSProblem.N, Miao.LinearQuadratic.LSFinProblem.stage]
  simp only [prob1, hβ, one_smul, transpose_zero, zero_add]
  rw [add_comm G.Q1]
  simp only [Matrix.mul_assoc]
  abel

omit [DecidableEq U1] in
/-- LS, (7.7.6), p. 241 (`β = 1`): player 2's gain
`F₂ₜ = (B₂'P₂,ₜ₊₁B₂ + Q₂)⁻¹B₂'P₂,ₜ₊₁(A − B₁F₁)`. -/
theorem eq_7_7_6 (hβ : G.β = 1) (F1 : ℕ → Matrix U1 X ℝ) (t : ℕ) :
    (G.prob2 F1).Fg t = ((G.B2 t)ᵀ * (G.prob2 F1).P (t + 1) * G.B2 t + G.Q2)⁻¹ *
      ((G.B2 t)ᵀ * (G.prob2 F1).P (t + 1) * (G.A t - G.B1 t * F1 t)) := by
  simp only [Miao.LinearQuadratic.LSFinProblem.Fg, Miao.LinearQuadratic.LSProblem.F,
    Miao.LinearQuadratic.LSProblem.G, Miao.LinearQuadratic.LSProblem.N,
    Miao.LinearQuadratic.LSFinProblem.stage]
  simp only [prob2, hβ, one_smul, transpose_zero, zero_add]
  rw [add_comm G.Q2]

omit [DecidableEq U1] in
/-- LS, (7.7.7), p. 241 (`β = 1`): player 2's Riccati recursion, with `P₂_T = 0`. -/
theorem eq_7_7_7 (hβ : G.β = 1) (F1 : ℕ → Matrix U1 X ℝ) :
    (G.prob2 F1).P G.hor = 0 ∧ ∀ t < G.hor, (G.prob2 F1).P t =
      (G.A t - G.B1 t * F1 t)ᵀ * (G.prob2 F1).P (t + 1) * (G.A t - G.B1 t * F1 t) +
        (G.R2 + (F1 t)ᵀ * G.S2 * F1 t) -
      (G.A t - G.B1 t * F1 t)ᵀ * (G.prob2 F1).P (t + 1) * G.B2 t *
        ((G.B2 t)ᵀ * (G.prob2 F1).P (t + 1) * G.B2 t + G.Q2)⁻¹ *
        ((G.B2 t)ᵀ * (G.prob2 F1).P (t + 1) * (G.A t - G.B1 t * F1 t)) := by
  refine ⟨(G.prob2 F1).P_hor, fun t ht => ?_⟩
  rw [(G.prob2 F1).P_succ ht]
  simp only [Miao.LinearQuadratic.LSProblem.T, Miao.LinearQuadratic.LSProblem.G,
    Miao.LinearQuadratic.LSProblem.N, Miao.LinearQuadratic.LSFinProblem.stage]
  simp only [prob2, hβ, one_smul, transpose_zero, zero_add]
  rw [add_comm G.Q2]
  simp only [Matrix.mul_assoc]
  abel

omit [DecidableEq U2] in
/-- A proved instance (`B₂ = 0`): player 2 cannot move the state, so `F₂ = 0` and player 1's
regulator rule form a Markov perfect equilibrium. -/
theorem lq_mpe_exists_B2_zero (hR1 : G.R1.PosSemidef) (hS1 : G.S1.PosSemidef)
    (hQ1 : G.Q1.PosDef) (hR2 : G.R2.PosSemidef) (hS2 : G.S2.PosSemidef) (hQ2 : G.Q2.PosDef)
    (hβ : 0 < G.β) (hB2 : ∀ t, G.B2 t = 0) :
    G.IsMPE (fun t => (G.prob1 fun _ => 0).Fg t) fun _ => 0 := by
  classical
  refine G.lq_mpe hR1 hS1 hQ1 hR2 hS2 hQ2 hβ (fun t _ => rfl) fun t _ => ?_
  simp only [Miao.LinearQuadratic.LSFinProblem.Fg, Miao.LinearQuadratic.LSProblem.F,
    Miao.LinearQuadratic.LSProblem.N, Miao.LinearQuadratic.LSFinProblem.stage]
  simp [prob2, hB2]

end LQGame

/-- `F = M⁻¹N ↔ MF = N` for invertible `M`. -/
theorem lq_inv_mul_iff {U V : Type*} [Fintype U] [DecidableEq U] (M : Matrix U U ℝ)
    (hM : IsUnit M.det) (F N : Matrix U V ℝ) : F = M⁻¹ * N ↔ M * F = N :=
  ⟨fun h => by rw [h, mul_nonsing_inv_cancel_left _ _ hM],
    fun h => by rw [← h, nonsing_inv_mul_cancel_left _ _ hM]⟩

/-- LS, p. 242: given `P₁`, `P₂` (and invertible `B₁'P₁B₁ + Q₁`, `B₂'P₂B₂ + Q₂`), the gains
(7.7.4) and (7.7.6) are the solutions of the linear system
`(B₁'P₁B₁ + Q₁)F₁ + B₁'P₁B₂F₂ = B₁'P₁A`, `B₂'P₂B₁F₁ + (B₂'P₂B₂ + Q₂)F₂ = B₂'P₂A`. -/
theorem eq_7_7_linear {X U1 U2 : Type*} [Fintype X] [Fintype U1] [Fintype U2]
    [DecidableEq U1] [DecidableEq U2] {A : Matrix X X ℝ}
    {B1 : Matrix X U1 ℝ} {B2 : Matrix X U2 ℝ} {P1 P2 : Matrix X X ℝ} {Q1 : Matrix U1 U1 ℝ}
    {Q2 : Matrix U2 U2 ℝ} (h1 : IsUnit (B1ᵀ * P1 * B1 + Q1).det)
    (h2 : IsUnit (B2ᵀ * P2 * B2 + Q2).det) (F1 : Matrix U1 X ℝ) (F2 : Matrix U2 X ℝ) :
    (F1 = (B1ᵀ * P1 * B1 + Q1)⁻¹ * (B1ᵀ * P1 * (A - B2 * F2)) ∧
        F2 = (B2ᵀ * P2 * B2 + Q2)⁻¹ * (B2ᵀ * P2 * (A - B1 * F1))) ↔
      ((B1ᵀ * P1 * B1 + Q1) * F1 + B1ᵀ * P1 * B2 * F2 = B1ᵀ * P1 * A ∧
        B2ᵀ * P2 * B1 * F1 + (B2ᵀ * P2 * B2 + Q2) * F2 = B2ᵀ * P2 * A) := by
  rw [lq_inv_mul_iff _ h1, lq_inv_mul_iff _ h2, Matrix.mul_sub, Matrix.mul_sub]
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [e1, Matrix.mul_assoc (B1ᵀ * P1)]; abel
    · rw [e2, Matrix.mul_assoc (B2ᵀ * P2)]; abel
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [← Matrix.mul_assoc (B1ᵀ * P1), ← e1]; abel
    · rw [← Matrix.mul_assoc (B2ᵀ * P2), ← e2]; abel

end LS.RecursiveEquilibriumI
