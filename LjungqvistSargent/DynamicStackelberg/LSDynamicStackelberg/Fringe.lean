/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSDynamicStackelberg.Recursive
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A large firm facing a competitive fringe

Ljungqvist and Sargent (LS), §19.5, pp. 847–851.

* (19.5.4): the fringe firm's first-order condition in `q_{t+1}`. The two periods' profits that
  involve `q_{t+1} = s` form a strictly concave quadratic `J(s)` whose derivative is
  `D(s) = −βᵗc(s − q_t) + βᵗ⁺¹(p_{t+1} − d − hs + c(q_{t+2} − s))` (`fringe_deriv`,
  `fringe_quadratic`); `D = 0` is (19.5.4) (`eq_19_5_4`), and then `s` maximises `J`
  (`eq_19_5_4_max`).
* (19.5.5): substituting the inverse demand curve (19.5.1) into (19.5.4) (`eq_19_5_5`).
* (19.5.6)–(19.5.7): the transition law of the large firm, with the implementability constraint
  as its last row (`eq_19_5_6`, `eq_19_5_6_row`), solved explicitly as `y_{t+1} = Ay_t + Bu_t`
  (`eq_19_5_7`).
* (19.5.8)–(19.5.9): the large firm's period return is `−(y'Ry + u'Qu)` with the printed `R` and
  `Q = c/2` (`eq_19_5_9`). This `R` is indefinite when `A₀ ≠ e` (`fringe_R_not_posSemidef`), so
  LS Chapter 5's assumption `R ⪰ 0` fails; the Bellman/Riccati steps (19.4.3)–(19.4.7) of
  `Recursive` need only `Q + βB'PB ≻ 0`.
* The fringe's forward solution (p. 848): the characteristic polynomial
  `βcλ² − (c(1 + β) + β(h + A₁))λ + c` has exactly one root `λ ∈ (0, 1)`, the other root being
  `1/(βλ) > 1/β` (`fringe_lambda_exists`, `fringe_root_reciprocal`, `fringe_lambda_unique`);
  then every bounded solution of (19.5.5) satisfies
  `q̄_{t+1} = λq̄_t + k₀ + k₁∑ⱼ(βλ)ʲQ_{t+j+1} + k₂∑ⱼ(βλ)ʲv_{t+j+1}` with
  `k₀ = βλ(A₀ − d)/(c(1 − βλ))`, `k₁ = −βλA₁/c`, `k₂ = βλ/c` (`fringe_forward`).

The book leaves `λ` and the `kᵢ` unspecified ("constants that are functions of demand and cost
parameters"); they are given above. The demand shock is deterministic, `v_{t+1} = ρv_t`, as the
book does by certainty equivalence. The numerical example of §19.5.3 is computational.
-/

namespace LS.DynamicStackelberg

open Matrix Filter Topology

/-! ### The fringe's first-order condition -/

/-- LS, (19.5.3), p. 848: the two terms of the fringe firm's objective that involve
`q_{t+1} = s`, `βᵗ(p_tq_t − σ_t) + βᵗ⁺¹(p_{t+1}s − σ_{t+1})` with
`σ_t = dq_t + h q_t²/2 + c(q_{t+1} − q_t)²/2`. -/
noncomputable def fringeJ (β c d h p0 p1 q0 q2 : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  β ^ t * (p0 * q0 - (d * q0 + h / 2 * q0 ^ 2 + c / 2 * (s - q0) ^ 2)) +
    β ^ (t + 1) * (p1 * s - (d * s + h / 2 * s ^ 2 + c / 2 * (q2 - s) ^ 2))

/-- The derivative of `fringeJ` in `s`. -/
def fringeD (β c d h q0 p1 q2 : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  -(β ^ t * (c * (s - q0))) + β ^ (t + 1) * (p1 - d - h * s + c * (q2 - s))

/-- LS, (19.5.4), p. 848: `fringeD` is the derivative of the fringe's objective in
`q_{t+1}`. -/
theorem fringe_deriv (β c d h p0 p1 q0 q2 : ℝ) (t : ℕ) (s : ℝ) :
    HasDerivAt (fringeJ β c d h p0 p1 q0 q2 t) (fringeD β c d h q0 p1 q2 t s) s := by
  have hp := ((((hasDerivAt_pow 2 s).const_mul
    (-(β ^ t * c / 2) - β ^ (t + 1) * (h / 2 + c / 2))).add
    ((hasDerivAt_id' s).const_mul (β ^ t * c * q0 + β ^ (t + 1) * (p1 - d + c * q2)))).add_const
    (β ^ t * (p0 * q0 - d * q0 - h / 2 * q0 ^ 2 - c / 2 * q0 ^ 2) +
      β ^ (t + 1) * (-(c / 2 * q2 ^ 2))))
  convert hp using 1
  · funext s
    simp only [fringeJ, Pi.add_apply]
    ring
  · simp only [fringeD]
    push_cast
    ring

/-- LS, (19.5.4), p. 848: the objective is a strictly concave quadratic in `q_{t+1} = s`:
`J(s') = J(s) + D(s)(s' − s) − ½βᵗ(c + β(h + c))(s' − s)²`. -/
theorem fringe_quadratic (β c d h p0 p1 q0 q2 : ℝ) (t : ℕ) (s s' : ℝ) :
    fringeJ β c d h p0 p1 q0 q2 t s' = fringeJ β c d h p0 p1 q0 q2 t s +
      fringeD β c d h q0 p1 q2 t s * (s' - s) - β ^ t * (c + β * (h + c)) / 2 * (s' - s) ^ 2 := by
  simp only [fringeJ, fringeD, pow_succ]
  ring

/-- LS, (19.5.4), p. 848: for `c > 0`, `β > 0`, with `i_t = q_{t+1} − q_t`, the first-order
condition `D(q_{t+1}) = 0` is `i_t = βi_{t+1} − c⁻¹βhq_{t+1} + c⁻¹β(p_{t+1} − d)`. -/
theorem eq_19_5_4 {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (d h q0 q1 q2 p1 : ℝ) (t : ℕ) :
    fringeD β c d h q0 p1 q2 t q1 = 0 ↔
      q1 - q0 = β * (q2 - q1) - c⁻¹ * β * h * q1 + c⁻¹ * β * (p1 - d) := by
  have hβt : 0 < β ^ t := pow_pos hβ t
  have e : fringeD β c d h q0 p1 q2 t q1 = β ^ t * c *
      (β * (q2 - q1) - c⁻¹ * β * h * q1 + c⁻¹ * β * (p1 - d) - (q1 - q0)) := by
    simp only [fringeD, pow_succ]
    field_simp
    ring
  rw [e, mul_eq_zero, sub_eq_zero, or_iff_right (mul_pos hβt hc).ne', eq_comm]

/-- LS, (19.5.4), p. 848: for `c, h > 0`, `β > 0`, the first-order condition (19.5.4) makes
`q_{t+1}` maximise the fringe's objective. -/
theorem eq_19_5_4_max {β c h : ℝ} (hβ : 0 < β) (hc : 0 < c) (hh : 0 < h) (d p0 p1 q0 q1 q2 : ℝ)
    (t : ℕ) (hfoc : q1 - q0 = β * (q2 - q1) - c⁻¹ * β * h * q1 + c⁻¹ * β * (p1 - d))
    (s : ℝ) : fringeJ β c d h p0 p1 q0 q2 t s ≤ fringeJ β c d h p0 p1 q0 q2 t q1 := by
  rw [fringe_quadratic β c d h p0 p1 q0 q2 t q1 s, (eq_19_5_4 hβ hc d h q0 q1 q2 p1 t).2 hfoc]
  have : 0 ≤ β ^ t * (c + β * (h + c)) / 2 * (s - q1) ^ 2 := by positivity
  linarith

/-- LS, (19.5.5), p. 848: substituting the inverse demand curve
`p_{t+1} = A₀ − A₁(Q_{t+1} + q̄_{t+1}) + v_{t+1}` (19.5.1) into (19.5.4) with `q = q̄`. -/
theorem eq_19_5_5 (β c d h A0 A1 i1 q1 Q1 v1 : ℝ) :
    β * i1 - c⁻¹ * β * h * q1 + c⁻¹ * β * ((A0 - A1 * (Q1 + q1) + v1) - d) =
      β * i1 - c⁻¹ * β * h * q1 + c⁻¹ * β * (A0 - d) - c⁻¹ * β * A1 * q1 -
        c⁻¹ * β * A1 * Q1 + c⁻¹ * β * v1 := by
  ring

/-! ### The large firm's transition law -/

/-- LS, (19.5.6), p. 849: the left matrix, whose last row carries the implementability
constraint. -/
def fringeL (A0 A1 c d h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; A0 - d, 1, -A1, -A1 - h, c]

/-- LS, (19.5.6), p. 849: the right matrix. -/
noncomputable def fringeAhat (β c ρ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, ρ, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, c / β]

/-- LS, (19.5.6), p. 849: the control loading, `u_t = Q_{t+1} − Q_t`. -/
def fringeBhat : Matrix (Fin 5) (Fin 1) ℝ :=
  !![0; 0; 1; 0; 0]

/-- LS, (19.5.6), p. 849: with `y = (1, v, Q, q̄, i)`, system (19.5.6) says
`v' = ρv`, `Q' = Q + u`, `q̄' = q̄ + i` and the last row
`(A₀ − d) + v' − A₁Q' − (A₁ + h)q̄' + ci' = (c/β)i`. -/
theorem eq_19_5_6 (A0 A1 c d h β ρ v Q q i v' Q' q' i' u : ℝ) :
    fringeL A0 A1 c d h *ᵥ ![1, v', Q', q', i'] =
        fringeAhat β c ρ *ᵥ ![1, v, Q, q, i] + fringeBhat *ᵥ ![u] ↔
      v' = ρ * v ∧ Q' = Q + u ∧ q' = q + i ∧
        (A0 - d) + v' - A1 * Q' - (A1 + h) * q' + c * i' = c / β * i := by
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, fringeL, fringeAhat, fringeBhat]
  simp only [mulVec, dotProduct, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
    cons_val_zero, Fin.sum_univ_five, mul_one, cons_val_one, zero_mul, add_zero, cons_val,
    mulVec_cons, Nat.succ_eq_add_one, Nat.reduceAdd, one_smul, mulVec_empty, Pi.add_apply,
    Function.comp_apply, head_cons, Pi.smul_apply, tail_cons, smul_eq_mul, mul_zero,
    Fin.succ_zero_eq_one, one_mul, zero_add, Fin.succ_one_eq_two, Fin.reduceSucc, neg_mul,
    and_true, true_and]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- LS, (19.5.5)–(19.5.6), p. 849: "the last row portrays the implementability constraints":
for `c ≠ 0`, `β ≠ 0` it is (19.5.5) multiplied by `c/β`. -/
theorem eq_19_5_6_row {β c : ℝ} (hβ : β ≠ 0) (hc : c ≠ 0) (A0 A1 d h i i' q' Q' v' : ℝ) :
    (A0 - d) + v' - A1 * Q' - (A1 + h) * q' + c * i' = c / β * i ↔
      i = β * i' - c⁻¹ * β * h * q' + c⁻¹ * β * (A0 - d) - c⁻¹ * β * A1 * q' -
        c⁻¹ * β * A1 * Q' + c⁻¹ * β * v' := by
  constructor
  · intro h1
    field_simp
    field_simp at h1
    linarith
  · intro h1
    rw [h1]
    field_simp
    ring

/-- LS, (19.5.7), p. 849: the transition matrix `A = L⁻¹Â`, written out. -/
noncomputable def fringeA (A0 A1 c d h β ρ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, ρ, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 1;
    -(A0 - d) / c, -ρ / c, A1 / c, (A1 + h) / c, 1 / β + (A1 + h) / c]

/-- LS, (19.5.7), p. 849: the control matrix `B = L⁻¹B̂`, written out. -/
noncomputable def fringeB (A1 c : ℝ) : Matrix (Fin 5) (Fin 1) ℝ :=
  !![0; 0; 1; 0; A1 / c]

/-- LS, (19.5.6)–(19.5.7), p. 849: for `c ≠ 0`, `β ≠ 0`, (19.5.6) is equivalent to
`y_{t+1} = Ay_t + Bu_t` with the explicit `A`, `B` of `fringeA`, `fringeB`. -/
theorem eq_19_5_7 {β c : ℝ} (hβ : β ≠ 0) (hc : c ≠ 0) (A0 A1 d h ρ v Q q i v' Q' q' i' u : ℝ) :
    fringeL A0 A1 c d h *ᵥ ![1, v', Q', q', i'] =
        fringeAhat β c ρ *ᵥ ![1, v, Q, q, i] + fringeBhat *ᵥ ![u] ↔
      ![1, v', Q', q', i'] =
        fringeA A0 A1 c d h β ρ *ᵥ ![1, v, Q, q, i] + fringeB A1 c *ᵥ ![u] := by
  rw [eq_19_5_6]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, fringeA, neg_sub, one_div, mulVec_cons, one_smul,
    mulVec_empty, add_zero, fringeB, funext_iff, Pi.add_apply, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul, Fin.forall_fin_succ, Fin.isValue, cons_val_zero, head_cons, tail_cons, mul_zero,
    cons_val_succ, zero_add, mul_one, cons_val_fin_one, forall_const, true_and]
  constructor
  · rintro ⟨rfl, rfl, rfl, h4⟩
    refine ⟨by ring, by ring, by ring, ?_⟩
    field_simp
    field_simp at h4
    linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    subst h1 h2 h3
    rw [h4]
    field_simp
    ring

/-! ### The large firm's objective -/

/-- LS, (19.5.9), p. 850: the printed `R`. -/
noncomputable def fringeR (A0 A1 e g : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  -!![0, 0, (A0 - e) / 2, 0, 0; 0, 0, 1 / 2, 0, 0; (A0 - e) / 2, 1 / 2, -A1 - g / 2, -A1 / 2, 0;
    0, 0, -A1 / 2, 0, 0; 0, 0, 0, 0, 0]

/-- LS, (19.5.8)–(19.5.9), p. 850: the large firm's period return
`(A₀ − A₁(q̄_t + Q_t) + v_t)Q_t − eQ_t − ½gQ_t² − ½cu_t²` equals `−(y_t'Ry_t + u_t'Qu_t)` with the
printed `R` and `Q = c/2`. -/
theorem eq_19_5_9 (A0 A1 c e g v Q q i u : ℝ) :
    (A0 - A1 * (q + Q) + v) * Q - e * Q - g / 2 * Q ^ 2 - c / 2 * u ^ 2 =
      -(![1, v, Q, q, i] ⬝ᵥ (fringeR A0 A1 e g *ᵥ ![1, v, Q, q, i]) +
        ![u] ⬝ᵥ (!![c / 2] *ᵥ ![u])) := by
  simp [fringeR, mulVec, dotProduct, Fin.sum_univ_five]
  ring

/-- LS, (19.5.9), p. 850: the printed `R` is indefinite when `A₀ ≠ e`: some `y` has
`y'Ry < 0`. So LS Chapter 5's assumption `R ⪰ 0` fails for the large firm's problem. -/
theorem fringe_R_not_posSemidef {A0 e : ℝ} (hA : A0 ≠ e) (A1 g : ℝ) :
    ∃ y : Fin 5 → ℝ, y ⬝ᵥ (fringeR A0 A1 e g *ᵥ y) < 0 ∧ ¬ (fringeR A0 A1 e g).PosSemidef := by
  have hA' : A0 - e ≠ 0 := sub_ne_zero.2 hA
  have hy : ![(A1 + g / 2 + 1) / (A0 - e), 0, 1, 0, 0] ⬝ᵥ
      (fringeR A0 A1 e g *ᵥ ![(A1 + g / 2 + 1) / (A0 - e), 0, 1, 0, 0]) = -1 := by
    simp [fringeR, mulVec, dotProduct, Fin.sum_univ_five]
    field_simp
    ring
  refine ⟨_, by rw [hy]; norm_num, fun hR => ?_⟩
  have := (Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hR).2
    ![(A1 + g / 2 + 1) / (A0 - e), 0, 1, 0, 0]
  rw [hy] at this
  norm_num at this

/-! ### The fringe's forward solution -/

/-- LS, p. 848: the characteristic polynomial of the second-order difference equation obtained
from (19.5.5) and `i_t = q̄_{t+1} − q̄_t`. -/
def fringeChar (β c h A1 lam : ℝ) : ℝ :=
  β * c * lam ^ 2 - (c * (1 + β) + β * (h + A1)) * lam + c

/-- LS, p. 848: (19.5.5) with `i_t = q̄_{t+1} − q̄_t` is the second-order difference equation
`βc q̄_{t+2} − (c(1 + β) + β(h + A₁))q̄_{t+1} + c q̄_t = −β(A₀ − d − A₁Q_{t+1} + v_{t+1})`. -/
theorem fringe_second_order {β c : ℝ} (hc : c ≠ 0) (A0 A1 d h q0 q1 q2 Q1 v1 : ℝ)
    (hE : q1 - q0 = β * (q2 - q1) - c⁻¹ * β * h * q1 + c⁻¹ * β * (A0 - d) -
      c⁻¹ * β * A1 * q1 - c⁻¹ * β * A1 * Q1 + c⁻¹ * β * v1) :
    β * c * q2 - (c * (1 + β) + β * (h + A1)) * q1 + c * q0 =
      -(β * (A0 - d - A1 * Q1 + v1)) := by
  field_simp at hE
  linarith

/-- LS, p. 848: the characteristic polynomial has a root `λ ∈ (0, 1)` (for `c > 0`, `β > 0`,
`h + A₁ > 0`): it is `c > 0` at `0` and `−β(h + A₁) < 0` at `1`. -/
theorem fringe_lambda_exists {β c h A1 : ℝ} (hβ : 0 < β) (hc : 0 < c) (hk : 0 < h + A1) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ fringeChar β c h A1 lam = 0 := by
  have hcont : ContinuousOn (fringeChar β c h A1) (Set.Icc 0 1) := by
    unfold fringeChar
    fun_prop
  have h0 : fringeChar β c h A1 0 = c := by simp [fringeChar]
  have h1 : fringeChar β c h A1 1 = -(β * (h + A1)) := by simp [fringeChar]; ring
  obtain ⟨lam, ⟨hl0, hl1⟩, hl⟩ := intermediate_value_Icc' zero_le_one hcont
    (show (0 : ℝ) ∈ Set.Icc (fringeChar β c h A1 1) (fringeChar β c h A1 0) by
      rw [h0, h1]
      constructor <;> nlinarith)
  refine ⟨lam, lt_of_le_of_ne hl0 ?_, lt_of_le_of_ne hl1 ?_, hl⟩
  · rintro rfl
    rw [h0] at hl
    linarith
  · rintro rfl
    rw [h1] at hl
    nlinarith

/-- LS, p. 848: the roots come in pairs `λ`, `1/(βλ)`: `fringeChar(1/(βλ)) = fringeChar(λ)/(βλ²)`.
-/
theorem fringe_root_reciprocal {β c h A1 lam : ℝ} (hβ : β ≠ 0) (hl : lam ≠ 0) :
    fringeChar β c h A1 (1 / (β * lam)) = fringeChar β c h A1 lam / (β * lam ^ 2) := by
  simp only [fringeChar]
  field_simp
  ring

/-- LS, p. 848: the root in `(0, 1)` is unique (for `β ∈ (0, 1]`, `c > 0`): two roots `λ₁ ∈ (0, 1)`,
`λ₂ < 1` coincide, since distinct roots have product `1/β ≥ 1`. -/
theorem fringe_lambda_unique {β c h A1 : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c)
    {l1 l2 : ℝ} (h1 : 0 < l1) (h1' : l1 < 1) (h2' : l2 < 1)
    (e1 : fringeChar β c h A1 l1 = 0) (e2 : fringeChar β c h A1 l2 = 0) : l1 = l2 := by
  by_contra hne
  have hsub : β * c * (l1 + l2) - (c * (1 + β) + β * (h + A1)) = 0 := by
    have : (l1 - l2) * (β * c * (l1 + l2) - (c * (1 + β) + β * (h + A1))) = 0 := by
      unfold fringeChar at e1 e2
      linear_combination e1 - e2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · exact h
  -- Vieta: l1 * l2 = 1/β ≥ 1, impossible for l1, l2 ∈ (0, 1).
  have hprod : β * c * (l1 * l2) = c := by
    unfold fringeChar at e1
    have : (c * (1 + β) + β * (h + A1)) = β * c * (l1 + l2) := by linarith
    rw [this] at e1
    linarith
  have hl : l1 * l2 < 1 := by nlinarith
  have : β * c * (l1 * l2) < c := by
    have := mul_lt_mul_of_pos_left hl (mul_pos hβ0 hc)
    nlinarith
  linarith

/-- The scalar operator `x ↦ ax` as a continuous linear map on `ℝ`. -/
theorem fringe_pow_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    ((a • (1 : ℝ →L[ℝ] ℝ)) ^ n) x = a ^ n * x := by
  rw [smul_pow, one_pow, _root_.smul_apply, one_apply_eq_self, smul_eq_mul]

/-- LS, p. 848, the fringe's forward solution. Let `c > 0`, `β > 0`, `λ ∈ (0, 1)` a root of the
characteristic polynomial, and let bounded sequences `q̄`, `Q`, `v` satisfy (19.5.5) with
`i_t = q̄_{t+1} − q̄_t` for all `t`. Then
`q̄_{t+1} = λq̄_t + k₀ + k₁∑ⱼ(βλ)ʲQ_{t+j+1} + k₂∑ⱼ(βλ)ʲv_{t+j+1}` with
`k₀ = βλ(A₀ − d)/(c(1 − βλ))`, `k₁ = −βλA₁/c`, `k₂ = βλ/c`. -/
theorem fringe_forward {β c lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hl0 : 0 < lam)
    (hl1 : lam < 1) {h A0 A1 d : ℝ} (hroot : fringeChar β c h A1 lam = 0)
    {q Q v : ℕ → ℝ} {C : ℝ} (hq : ∀ t, |q t| ≤ C) (hQ : ∀ t, |Q t| ≤ C) (hv : ∀ t, |v t| ≤ C)
    (hE : ∀ t, q (t + 1) - q t = β * (q (t + 2) - q (t + 1)) - c⁻¹ * β * h * q (t + 1) +
      c⁻¹ * β * (A0 - d) - c⁻¹ * β * A1 * q (t + 1) - c⁻¹ * β * A1 * Q (t + 1) +
      c⁻¹ * β * v (t + 1)) (t : ℕ) :
    q (t + 1) = lam * q t + β * lam * (A0 - d) / (c * (1 - β * lam)) +
      (-(β * lam * A1 / c)) * ∑' j, (β * lam) ^ j * Q (t + j + 1) +
      β * lam / c * ∑' j, (β * lam) ^ j * v (t + j + 1) := by
  set a := β * lam with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by
    have : β * lam < 1 * 1 := mul_lt_mul'' hβ1 hl1 hβ0.le hl0.le
    simpa using this
  have hc' : c ≠ 0 := hc.ne'
  set g : ℕ → ℝ := fun t => A0 - d - A1 * Q (t + 1) + v (t + 1)
  set e : ℕ → ℝ := fun t => q (t + 1) - lam * q t
  set w : ℕ → ℝ := fun t => a / c * g t
  have hrec : ∀ t, e t = w t + (a • (1 : ℝ →L[ℝ] ℝ)) (e (t + 1)) := fun t => by
    have h2 := fringe_second_order hc' A0 A1 d h (q t) (q (t + 1)) (q (t + 2)) (Q (t + 1))
      (v (t + 1)) (hE t)
    simp only [e, w, g, ha, _root_.smul_apply, one_apply_eq_self, smul_eq_mul]
    unfold fringeChar at hroot
    field_simp
    linear_combination (-lam) * h2 + (q (t + 1)) * hroot
  have hC : 0 ≤ C := (abs_nonneg _).trans (hq 0)
  have hT : ∀ n x, ‖((a • (1 : ℝ →L[ℝ] ℝ)) ^ n) x‖ ≤ 1 * a ^ n * ‖x‖ := fun n x => by
    rw [fringe_pow_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha0 n)]
    simp
  have hab : a * 1 < 1 := by simpa using ha1
  have hgb : ∀ t, |g t| ≤ |A0 - d| + |A1| * C + C := fun t => by
    calc |g t| ≤ |A0 - d| + |A1 * Q (t + 1)| + |v (t + 1)| := by
          simp only [g]
          exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _) |>.trans (by
            rw [add_assoc])
      _ ≤ |A0 - d| + |A1| * C + C := by
          rw [abs_mul]
          gcongr
          · exact hQ _
          · exact hv _
  have hw : ∀ t, ‖w t‖ ≤ (a / c * (|A0 - d| + |A1| * C + C)) * 1 ^ t := fun t => by
    rw [one_pow, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hgb t) (by positivity)
  have he : ∀ t, ‖e t‖ ≤ (C + lam * C) * 1 ^ t := fun t => by
    rw [one_pow, mul_one, Real.norm_eq_abs]
    calc |q (t + 1) - lam * q t| ≤ |q (t + 1)| + |lam * q t| := abs_sub _ _
      _ ≤ C + lam * C := by
          rw [abs_mul, abs_of_pos hl0]
          gcongr
          · exact hq _
          · exact hq _
  have hs := fwd_hasSum (a • (1 : ℝ →L[ℝ] ℝ)) zero_le_one ha0 zero_le_one hab hT hw he hrec t
  simp only [fringe_pow_apply] at hs
  -- split the forward sum into its constant, `Q` and `v` parts
  have hgeo := (hasSum_geometric_of_lt_one ha0 ha1).mul_left (a / c * (A0 - d))
  have hsQ : Summable fun j => a ^ j * Q (t + j + 1) := by
    refine Summable.of_norm_bounded (g := fun j => C * a ^ j)
      ((summable_geometric_of_lt_one ha0 ha1).mul_left C) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha0 j), mul_comm]
    exact mul_le_mul_of_nonneg_right (hQ _) (pow_nonneg ha0 j)
  have hsv : Summable fun j => a ^ j * v (t + j + 1) := by
    refine Summable.of_norm_bounded (g := fun j => C * a ^ j)
      ((summable_geometric_of_lt_one ha0 ha1).mul_left C) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha0 j), mul_comm]
    exact mul_le_mul_of_nonneg_right (hv _) (pow_nonneg ha0 j)
  have hsum := (hgeo.add ((hsQ.hasSum).mul_left (-(a * A1 / c)))).add
    ((hsv.hasSum).mul_left (a / c))
  have hfun : (fun j => a ^ j * w (t + j)) = fun j => a / c * (A0 - d) * a ^ j +
      -(a * A1 / c) * (a ^ j * Q (t + j + 1)) + a / c * (a ^ j * v (t + j + 1)) := by
    funext j
    simp only [w, g, show t + j + 1 = t + (j + 1) by ring]
    ring
  rw [hfun] at hs
  have huniq := hs.unique hsum
  simp only [e] at huniq
  have h1a : (1 - a) ≠ 0 := by linarith
  rw [show β * lam * (A0 - d) / (c * (1 - β * lam)) = a / c * (A0 - d) * (1 - a)⁻¹ by
    rw [← ha]; field_simp]
  linarith

end LS.DynamicStackelberg
