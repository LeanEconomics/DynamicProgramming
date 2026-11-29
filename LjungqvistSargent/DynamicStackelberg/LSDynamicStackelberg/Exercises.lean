/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSDynamicStackelberg.Fringe

/-!
# Exercises 19.1–19.3

Ljungqvist and Sargent (LS), Chapter 19, Exercises, pp. 852–855.

**Exercise 19.1** (Cagan money demand, a Stackelberg monetary authority).
* (a) `m_t − p_t = −α(p_{t+1} − p_t)` iff `p_t = (1 − λ)m_t + λp_{t+1}`, `λ = α/(1 + α) ∈ (0, 1)`
  (`exercise_19_1_a`); for square-summable `m`, every bounded solution is
  `p_t = (1 − λ)∑ⱼλʲm_{t+j}` (`exercise_19_1_a_forward`).
* (b) the "technical" term `.00001m_t²` makes `R` positive definite, which LS Chapter 5's theorems
  need (`exercise_19_1_b`).
* (c) the problem as §19.4 with `z = m`, `x = p`: transition (`exercise_19_1_c`), loss
  (`exercise_19_1_c_loss`), stabilizability (`exercise_19_1_stabilizable`).
* (e), (g) the recursive representation: the Riccati solution `P` is positive definite and
  `p₀ = −P₂₂⁻¹P₂₁m₀`, `u_t = −Fy_t` is the optimal plan (`exercise_19_1_e`); along it the price
  is the forward sum `p_t = (1 − λ)∑ⱼλʲm_{t+j}` when `λ < β^{1/2}` (`exercise_19_1_forward`).
* (f) "A continuation of an optimal plan is an optimal plan" is false: for `m₀ ≠ 0` the
  multiplier `μ_{p1} ≠ 0`, so the continuation from date 1 is not optimal (`exercise_19_1_f`).

**Exercise 19.2** (Markov perfect policy makers).
* (a) `h = (1 − λ)/(1 − λ(1 + g))` solves `p_t = (1 − λ)m_t + λp_{t+1}` (`exercise_19_2_a`).
* (b) `w(m) = −Wm²` with `W = (h² + g² + ε)/(1 − β(1 + g)²)` (`exercise_19_2_b`).
* (c) the price belief `p₀ = λh(m₀ + u₀) + (1 − λ)m₀` (`exercise_19_2_c_price`) and the unique
  maximiser `u₀ = Γm₀` of the right side of (3) (`exercise_19_2_c`).
* (d) a Markov perfect equilibrium is a fixed point `g = Γ(g)`; one exists in `(−1, 0)`
  (`exercise_19_2_d`).
* (f) a continuation of a Markov perfect equilibrium is one (`exercise_19_2_f`).

**Exercise 19.3** (duopoly).
* (a) the follower's Euler equation; unlike (19.5.4) the follower internalises its effect on the
  price, so the coefficient on its own output is `2A₁ + g` (`exercise_19_3_a`,
  `exercise_19_3_a_max`).
* (b) the leader's transition law is (19.5.6) with `(d, h) = (e, g + A₁)` (`exercise_19_3_b`);
  its return is (19.5.9) (`eq_19_5_9`).
* (c) the merged monopolist's return as a regulator loss (`exercise_19_3_c`).

The numerical parts (19.1(g), 19.2(e), 19.3(c)'s numbers) are computational.
-/

namespace LS.DynamicStackelberg

open Matrix Filter Topology
open Miao.LinearQuadratic

/-! ### Exercise 19.1 -/

/-- LS, Exercise 19.1(a), p. 852: for `α > 0`, `m_t − p_t = −α(p_{t+1} − p_t)` iff
`p_t = (1 − λ)m_t + λp_{t+1}` with `λ = α/(1 + α)`, and `λ ∈ (0, 1)`. -/
theorem exercise_19_1_a {α : ℝ} (hα : 0 < α) (m p p' : ℝ) :
    (m - p = -α * (p' - p) ↔ p = (1 - α / (1 + α)) * m + α / (1 + α) * p') ∧
      0 < α / (1 + α) ∧ α / (1 + α) < 1 := by
  have h1 : (1 + α) ≠ 0 := by linarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  · field_simp
    linarith
  · field_simp at h
    linarith

/-- LS, Exercise 19.1(a), p. 852, solved forward: if `∑ m_t² < ∞`, `λ ∈ (0, 1)`, and a bounded
`p` satisfies `p_t = (1 − λ)m_t + λp_{t+1}` for all `t`, then `p_t = ∑ⱼ (1 − λ)λʲm_{t+j}`. -/
theorem exercise_19_1_a_forward {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {m p : ℕ → ℝ}
    (hm : Summable fun t => m t ^ 2) {C : ℝ} (hp : ∀ t, |p t| ≤ C)
    (heq : ∀ t, p t = (1 - lam) * m t + lam * p (t + 1)) (t : ℕ) :
    HasSum (fun j => (1 - lam) * lam ^ j * m (t + j)) (p t) := by
  have hmb : ∀ t, |m t| ≤ Real.sqrt (∑' s, m s ^ 2) := fun t =>
    Real.abs_le_sqrt (hm.le_tsum t fun s _ => sq_nonneg (m s))
  have hT : ∀ n x, ‖((lam • (1 : ℝ →L[ℝ] ℝ)) ^ n) x‖ ≤ 1 * lam ^ n * ‖x‖ := fun n x => by
    rw [fringe_pow_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl0.le n)]
    simp
  have hw : ∀ t, ‖(1 - lam) * m t‖ ≤ ((1 - lam) * Real.sqrt (∑' s, m s ^ 2)) * 1 ^ t :=
    fun t => by
      rw [one_pow, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_left (hmb t) (by linarith)
  have h := fwd_hasSum (lam • (1 : ℝ →L[ℝ] ℝ)) zero_le_one hl0.le zero_le_one
    (by simpa using hl1) hT hw (Cx := C) (fun t => by rw [one_pow, mul_one]; exact hp t)
    (fun t => by
      rw [_root_.smul_apply, one_apply_eq_self, smul_eq_mul]
      exact heq t) t
  simp only [fringe_pow_apply] at h
  convert h using 2 with j
  ring

/-- Exercise 19.1: the state `y = (m, p)` on `Fin 1 ⊕ Fin 1`. -/
def cagY (m p : ℝ) : Fin 1 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun _ => m) (fun _ => p)

/-- Exercise 19.1(c): the transition matrix on `(m, p)`, from `m_{t+1} = m_t + u_t` and
`p_{t+1} = (p_t − (1 − λ)m_t)/λ`. -/
noncomputable def cagA (lam : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks 1 0 (of fun _ _ => -(1 - lam) / lam) (of fun _ _ => 1 / lam)

/-- Exercise 19.1(c): the control matrix. -/
def cagB : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
  of fun i _ => Sum.elim (fun _ => 1) (fun _ => 0) i

/-- Exercise 19.1(b)–(c): the loss matrix `R = diag(ε, 1)` (the book has `ε = .00001`). -/
def cagR (ε : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks (of fun _ _ => ε) 0 0 1

/-- The transition of Exercise 19.1 applied to `(m, p)` and `u`. -/
theorem cag_step (lam m p : ℝ) (u : Fin 1 → ℝ) :
    cagA lam *ᵥ cagY m p + cagB *ᵥ u = cagY (m + u 0) (-(1 - lam) / lam * m + 1 / lam * p) := by
  funext i
  rcases i with i | i <;>
    simp [cagA, cagB, cagY, fromBlocks_mulVec, mulVec, dotProduct, Fin.fin_one_eq_zero i]

/-- LS, Exercise 19.1(c), p. 852: for `λ ≠ 0`, `y_{t+1} = Ay_t + Bu_t` on `y = (m, p)` iff
`m_{t+1} = m_t + u_t` (equation (1)) and `p_t = (1 − λ)m_t + λp_{t+1}` (equation (2), the
implementability constraint). -/
theorem exercise_19_1_c {lam : ℝ} (hl : lam ≠ 0) (m p m' p' : ℝ) (u : Fin 1 → ℝ) :
    cagY m' p' = cagA lam *ᵥ cagY m p + cagB *ᵥ u ↔
      m' = m + u 0 ∧ p = (1 - lam) * m + lam * p' := by
  rw [cag_step]
  constructor
  · intro h
    have h1 := congrFun h (Sum.inl 0)
    have h2 := congrFun h (Sum.inr 0)
    simp only [cagY, Sum.elim_inl, Sum.elim_inr] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2]
    field_simp
    ring
  · rintro ⟨h1, h2⟩
    funext i
    rcases i with i | i
    · simp [cagY, h1]
    · simp only [cagY, Sum.elim_inr, h2]
      field_simp
      ring

/-- LS, Exercise 19.1(b)–(c), p. 852: the authority's period loss `p_t² + u_t² + εm_t²` is
`y'Ry + u'Qu` with `R = diag(ε, 1)` and `Q = 1`. -/
theorem exercise_19_1_c_loss (ε m p : ℝ) (u : Fin 1 → ℝ) :
    cagY m p ⬝ᵥ (cagR ε *ᵥ cagY m p) + u ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u) =
      p ^ 2 + u 0 ^ 2 + ε * m ^ 2 := by
  simp [cagR, cagY, mulVec, dotProduct, Fintype.sum_sum_type]
  ring

/-- LS, Exercise 19.1(b), p. 852, the "technical reasons" for `.00001m_t²`: `R = diag(ε, 1)` is
positive definite iff `ε > 0`, which is LS Chapter 5's assumption A.1 (`R ≻ 0`); with `ε = 0`
it fails. -/
theorem exercise_19_1_b (ε : ℝ) : (cagR ε).PosDef ↔ 0 < ε := by
  have hq : ∀ y : Fin 1 ⊕ Fin 1 → ℝ, y ⬝ᵥ (cagR ε *ᵥ y) =
      ε * y (Sum.inl 0) ^ 2 + y (Sum.inr 0) ^ 2 := fun y => by
    simp [cagR, mulVec, dotProduct, Fintype.sum_sum_type]
    ring
  have hs : (cagR ε)ᵀ = cagR ε := by
    rw [cagR, fromBlocks_transpose]
    simp only [transpose_zero, transpose_one]
    congr 1
  rw [SS.LQProblem.posDef_iff_real]
  constructor
  · rintro ⟨-, h⟩
    have := h (x := cagY 1 0) (fun h0 => by simpa [cagY] using congrFun h0 (Sum.inl 0))
    rw [hq] at this
    simpa [cagY] using this
  · intro hε
    refine ⟨hs, fun y hy => ?_⟩
    rw [hq]
    by_cases h1 : y (Sum.inl 0) = 0
    · have h2 : y (Sum.inr 0) ≠ 0 := by
        intro h2
        apply hy
        funext i
        rcases i with i | i <;> simp [Fin.fin_one_eq_zero i, h1, h2]
      positivity
    · positivity

/-- LS, Exercise 19.1(c), p. 852: for `λ ∈ (0, 1)` the pair `(√βA, √βB)` is stabilizable:
the feedback `u = Hy`, `H = (−1 − 1/λ, 1/(λ(1 − λ)))`, makes `A + BH` nilpotent. -/
theorem exercise_19_1_stabilizable {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (β : ℝ) :
    ls_Stabilizable (Real.sqrt β • cagA lam) (Real.sqrt β • cagB) := by
  have hl : lam ≠ 0 := hl0.ne'
  have h1l : 1 - lam ≠ 0 := by linarith
  set H : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    of fun _ j => Sum.elim (fun _ => -1 - 1 / lam) (fun _ => 1 / (lam * (1 - lam))) j
  refine ⟨H, ?_⟩
  set N := Real.sqrt β • cagA lam + Real.sqrt β • cagB * H
  have hN : N * N = 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [N, H, cagA, cagB, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks,
        Fin.fin_one_eq_zero] <;> field_simp <;> ring
  rw [ls_stable_iff_tendsto]
  intro v
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  rw [pow_add, sq, hN, Matrix.mul_zero, zero_mulVec]

/-- LS, Exercise 19.1(c), (e), (g), pp. 852–853: for `β > 0`, `λ ∈ (0, 1)` and `ε > 0` (the book
has `β = .95`, `ε = .00001`), the Riccati equation (19.4.5) has a positive definite solution `P`,
and the recursive plan `p₀ = −P₂₂⁻¹P₂₁m₀`, `u_t = −Fy_t` is optimal: every feasible path from
`m₀` with any `p₀` loses at least `m₀'(P₁₁ − P₁₂P₂₂⁻¹P₂₁)m₀`, which the plan attains. -/
theorem exercise_19_1_e {β lam ε : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hl1 : lam < 1) (hε : 0 < ε) :
    ∃ P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, P.PosDef ∧
      LinearQuadraticDP.ric β (cagA lam) cagB (cagR ε) 1 P = P ∧ ∀ z0 : Fin 1 → ℝ,
      (∀ (x0 : Fin 1 → ℝ) (y : ℕ → Fin 1 ⊕ Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ),
          y 0 = Sum.elim z0 x0 → (∀ t, y (t + 1) = cagA lam *ᵥ y t + cagB *ᵥ u t) →
          Summable (stackLoss β (cagR ε) 1 y u) →
          z0 ⬝ᵥ (stackSchur P *ᵥ z0) ≤ ∑' t, stackLoss β (cagR ε) 1 y u t) ∧
        ∀ y : ℕ → Fin 1 ⊕ Fin 1 → ℝ, y 0 = Sum.elim z0 (stackX0 P z0) →
          (∀ t, y (t + 1) = (cagA lam - cagB * LinearQuadraticDP.gainF β (cagA lam) cagB 1 P) *ᵥ
            y t) →
          HasSum (stackLoss β (cagR ε) 1 y
            fun t => -(LinearQuadraticDP.gainF β (cagA lam) cagB 1 P *ᵥ y t))
            (z0 ⬝ᵥ (stackSchur P *ᵥ z0)) := by
  have hR := (exercise_19_1_b ε).2 hε
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hstab := exercise_19_1_stabilizable hl0 hl1 β
  obtain ⟨P, hP, hfix, -⟩ := LinearQuadraticDP.eq_5_2_9 β hβ.le _ _ hR hQ hstab
  exact ⟨P, stack_P_posDef hβ.le _ _ hR hQ hP hfix, hfix,
    stackelberg_plan hβ _ _ hR hQ hstab hP hfix⟩

/-- LS, Exercise 19.1(f), p. 853: "a continuation of an optimal plan is an optimal plan" is
false. Let `P` solve the Riccati equation, let `y` follow the optimal plan from `m₀ ≠ 0`
(`p₀ = −P₂₂⁻¹P₂₁m₀`, `y_{t+1} = (A − BF)y_t`). Then `μ_{p1} ≠ 0`, and the continuation from
date 1 is not optimal for a leader starting at `m₁`. The proof: the shadow prices satisfy
`μ_{p0} = p₀ + (β/λ)μ_{p1}` and `μ_{p0} = 0`; if `μ_{p1} = 0` then `p₀ = 0`, so `P₂₁ = 0`, so
`p₁ = 0`, and the money demand equation forces `m₀ = 0`. -/
theorem exercise_19_1_f {β lam ε : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hl1 : lam < 1) (hε : 0 < ε)
    {P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hP : P.PosSemidef)
    (hfix : LinearQuadraticDP.ric β (cagA lam) cagB (cagR ε) 1 P = P) {m0 : ℝ} (hm : m0 ≠ 0)
    {y : ℕ → Fin 1 ⊕ Fin 1 → ℝ} (h0 : y 0 = Sum.elim (fun _ => m0) (stackX0 P fun _ => m0))
    (hy : ∀ t, y (t + 1) =
      (cagA lam - cagB * LinearQuadraticDP.gainF β (cagA lam) cagB 1 P) *ᵥ y t) :
    (fun i => (P *ᵥ y 1) (Sum.inr i)) ≠ 0 ∧
      ¬ (∀ (x' : Fin 1 → ℝ) (y' : ℕ → Fin 1 ⊕ Fin 1 → ℝ) (u' : ℕ → Fin 1 → ℝ),
          y' 0 = Sum.elim (fun i => y 1 (Sum.inl i)) x' →
          (∀ s, y' (s + 1) = cagA lam *ᵥ y' s + cagB *ᵥ u' s) →
          Summable (stackLoss β (cagR ε) 1 y' u') →
          y 1 ⬝ᵥ (P *ᵥ y 1) ≤ ∑' s, stackLoss β (cagR ε) 1 y' u' s) := by
  have hl : lam ≠ 0 := hl0.ne'
  have hR := (exercise_19_1_b ε).2 hε
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hstab := exercise_19_1_stabilizable hl0 hl1 β
  have hPD := stack_P_posDef hβ.le _ _ hR hQ hP hfix
  have h22 := stack_P22_posDef hPD
  have hu22 := (isUnit_iff_isUnit_det _).1 h22.isUnit
  set F := LinearQuadraticDP.gainF β (cagA lam) cagB 1 P
  set p0 := stackX0 P (fun _ => m0) 0
  have hy0 : y 0 = cagY m0 p0 := by
    rw [h0]
    funext i
    rcases i with i | i <;> simp [cagY, p0, Fin.fin_one_eq_zero i]
  -- `μ_{x0} = 0`
  have hmu0 := (eq_19_4_11 hu22 (fun _ => m0) (stackX0 P fun _ => m0)).1 rfl
  have hmu0' : P (Sum.inr 0) (Sum.inl 0) * m0 + P (Sum.inr 0) (Sum.inr 0) * p0 = 0 := by
    have := congrFun hmu0 0
    rw [← h0, hy0] at this
    simpa [cagY, mulVec, dotProduct, Fintype.sum_sum_type] using this
  -- `y₁ = Ay₀ + Bu₀`
  set u0 : Fin 1 → ℝ := -(F *ᵥ y 0)
  have hy1 : y 1 = cagY (m0 + u0 0) (-(1 - lam) / lam * m0 + 1 / lam * p0) := by
    rw [hy 0, stack_closed_loop_feasible, hy0, cag_step]
    simp only [u0, hy0]
  -- the costate at date 0
  have hG : IsUnit (1 + β • (cagBᵀ * P * cagB)).det :=
    (isUnit_iff_isUnit_det _).1
      ((LinearQuadraticDP.lqp β (cagA lam) cagB (0 : Matrix _ Unit ℝ) (cagR ε) 1).G_posDef hQ
        hP hβ.le).isUnit
  have hcs := (stack_costate_path (cagA lam) cagB (cagR ε) 1 hG hfix (y 0)).1
  rw [← hy 0] at hcs
  have hcs' := congrFun hcs (Sum.inr 0)
  set μ1 := P *ᵥ y 1
  have hmu1 : μ1 (Sum.inr 0) = P (Sum.inr 0) (Sum.inl 0) * (m0 + u0 0) +
      P (Sum.inr 0) (Sum.inr 0) * (-(1 - lam) / lam * m0 + 1 / lam * p0) := by
    simp [μ1, hy1, cagY, mulVec, dotProduct, Fintype.sum_sum_type]
  have hkey : 0 = p0 + β / lam * μ1 (Sum.inr 0) := by
    rw [hy0] at hcs'
    have e1 : (P *ᵥ cagY m0 p0) (Sum.inr 0) = 0 := by
      simpa [cagY, mulVec, dotProduct, Fintype.sum_sum_type] using hmu0'
    rw [e1] at hcs'
    simp only [cagR, fromBlocks, Fin.fin_one_eq_zero, Fin.isValue, cagY, cagA, neg_sub, one_div,
      Pi.add_apply, mulVec, dotProduct, of_apply, Sum.elim_inr, Fintype.sum_sum_type,
      Finset.univ_unique, Sum.elim_inl, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      one_apply_eq, one_mul, Finset.sum_const, Finset.card_singleton, one_smul, zero_add,
      Pi.smul_apply, transpose_apply, smul_eq_mul] at hcs'
    rw [hcs']
    field_simp
  have hpd := (SS.LQProblem.posDef_iff_real.1 hPD).2
    (x := Pi.single (Sum.inr 0) 1) (by simp)
  have hP22 : 0 < P (Sum.inr 0) (Sum.inr 0) := by
    simpa [mulVec, dotProduct, Pi.single_apply] using hpd
  have hne : (fun i => (P *ᵥ y 1) (Sum.inr i)) ≠ 0 := by
    intro hz
    have hz0 : μ1 (Sum.inr 0) = 0 := congrFun hz 0
    have hp0 : p0 = 0 := by rw [hz0, mul_zero, add_zero] at hkey; exact hkey.symm
    rw [hp0, mul_zero, add_zero] at hmu0'
    have hP21 : P (Sum.inr 0) (Sum.inl 0) = 0 := by
      rcases mul_eq_zero.1 hmu0' with h | h
      · exact h
      · exact absurd h hm
    have hz1 : P (Sum.inr 0) (Sum.inr 0) * ((1 - lam) * m0) = 0 := by
      have e := hmu1
      rw [hz0, hP21, hp0] at e
      field_simp at e
      linarith
    rcases mul_eq_zero.1 hz1 with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h' | h'
      · linarith
      · exact hm h'
  refine ⟨hne, fun hopt => hne ?_⟩
  exact ((time_inconsistency hβ _ _ hR hQ hstab hP hfix hy 1).2).1 hopt

/-- LS, Exercise 19.1(a), (e), with (19.2.7): along the optimal plan the price is the forward sum
`p_t = ∑ⱼ λʲ(1 − λ)m_{t+j}`, provided `λ < β^{1/2}` (the plan's closed loop is only
`√β`-stable; see the correction of footnote 6). -/
theorem exercise_19_1_forward {β lam ε : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hlβ : lam < Real.sqrt β) (hε : 0 < ε)
    {P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hP : P.PosSemidef)
    (hfix : LinearQuadraticDP.ric β (cagA lam) cagB (cagR ε) 1 P = P)
    {y : ℕ → Fin 1 ⊕ Fin 1 → ℝ}
    (hy : ∀ t, y (t + 1) =
      (cagA lam - cagB * LinearQuadraticDP.gainF β (cagA lam) cagB 1 P) *ᵥ y t) (t : ℕ) :
    HasSum (fun j => ((lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ j) *ᵥ
        (((1 - lam) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (fun i => y (t + j) (Sum.inl i)) +
          (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun i => y (t + j + 1) (Sum.inl i)) +
          (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
            (-(LinearQuadraticDP.gainF β (cagA lam) cagB 1 P *ᵥ y (t + j)))))
      (fun i => y t (Sum.inr i)) := by
  have hl : lam ≠ 0 := hl0.ne'
  have hR := (exercise_19_1_b ε).2 hε
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hstab := exercise_19_1_stabilizable hl0 hl1 β
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hA : ls_Stable ((Real.sqrt β)⁻¹ • lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [ls_stable_iff_tendsto]
    intro v
    have hr0 : 0 ≤ (Real.sqrt β)⁻¹ * lam := by positivity
    have hr1 : (Real.sqrt β)⁻¹ * lam < 1 := by
      rw [inv_mul_lt_iff₀ hs, mul_one]
      exact hlβ
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).smul_const v
    rw [zero_smul] at h
    refine h.congr fun n => ?_
    rw [smul_smul, smul_pow, one_pow, smul_mulVec, one_mulVec]
  refine stack_forward hβ (cagA lam) cagB hR hQ hstab hP hfix hA
    ((1 - lam) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 hy (fun s => ?_) t
  have h1 := hy s
  rw [stack_closed_loop_feasible] at h1
  have hys : y s = cagY (y s (Sum.inl 0)) (y s (Sum.inr 0)) := by
    funext i
    rcases i with i | i <;> simp [cagY, Fin.fin_one_eq_zero i]
  have hys1 : y (s + 1) = cagY (y (s + 1) (Sum.inl 0)) (y (s + 1) (Sum.inr 0)) := by
    funext i
    rcases i with i | i <;> simp [cagY, Fin.fin_one_eq_zero i]
  rw [hys, hys1] at h1
  have h2 := ((exercise_19_1_c hl _ _ _ _ _).1 h1).2
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp only [Pi.add_apply, zero_mulVec, add_zero, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul]
  exact h2


/-! ### Exercise 19.2 -/

/-- LS, Exercise 19.2(a), p. 854: if `λ(1 + g) ≠ 1` and `h = (1 − λ)/(1 − λ(1 + g))`, then
`p_t = hm_t` with `m_{t+1} = (1 + g)m_t` solves `p_t = (1 − λ)m_t + λp_{t+1}`. -/
theorem exercise_19_2_a {lam g : ℝ} (hg : 1 - lam * (1 + g) ≠ 0) (m : ℝ) :
    (1 - lam) / (1 - lam * (1 + g)) * m =
      (1 - lam) * m + lam * ((1 - lam) / (1 - lam * (1 + g)) * ((1 + g) * m)) := by
  field_simp
  ring

/-- LS, Exercise 19.2(b), p. 854: under the rules `u = gm`, `p = hm`, the money supply is
`m_j = (1 + g)ʲm` and, if `β(1 + g)² < 1`,
`∑ⱼ βʲ(p_j² + u_j² + εm_j²) = (h² + g² + ε)m²/(1 − β(1 + g)²)`, so `w(m) = −Wm²`. -/
theorem exercise_19_2_b {β g : ℝ} (hβ : 0 ≤ β) (hg : β * (1 + g) ^ 2 < 1) (h ε m : ℝ) :
    HasSum (fun j : ℕ => β ^ j * ((h * ((1 + g) ^ j * m)) ^ 2 + (g * ((1 + g) ^ j * m)) ^ 2 +
        ε * ((1 + g) ^ j * m) ^ 2))
      ((h ^ 2 + g ^ 2 + ε) / (1 - β * (1 + g) ^ 2) * m ^ 2) := by
  have hr : 0 ≤ β * (1 + g) ^ 2 := by positivity
  have h1 := (hasSum_geometric_of_lt_one hr hg).mul_left ((h ^ 2 + g ^ 2 + ε) * m ^ 2)
  convert h1 using 1
  · funext j
    have e : ((1 + g) ^ 2) ^ j = ((1 + g) ^ j) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [mul_pow β, e]
    ring
  · rw [div_eq_mul_inv]
    ring

/-- LS, Exercise 19.2(c), p. 854: the money holders' belief `p₀ = λh(m₀ + u₀) + (1 − λ)m₀` is
the money demand equation `p₀ = (1 − λ)m₀ + λp₁` with `p₁ = hm₁`, `m₁ = m₀ + u₀`. -/
theorem exercise_19_2_c_price (lam h m0 u0 : ℝ) :
    lam * h * (m0 + u0) + (1 - lam) * m0 = (1 - lam) * m0 + lam * (h * (m0 + u0)) := by
  ring

/-- Exercise 19.2(c): the right side of (3), `−L(p₀, m₀, u₀) + βw(m₁)` with `w(m) = −Wm²`. -/
def mpeObj (β lam h W ε m0 u : ℝ) : ℝ :=
  -((lam * h * (m0 + u) + (1 - lam) * m0) ^ 2 + u ^ 2 + ε * m0 ^ 2) - β * W * (m0 + u) ^ 2

/-- Exercise 19.2(c)–(d): the best-response coefficient
`Γ = −(λh(λh + 1 − λ) + βW)/(λ²h² + 1 + βW)`. -/
noncomputable def mpeGamma (β lam h W : ℝ) : ℝ :=
  -(lam * h * (lam * h + 1 - lam) + β * W) / (lam ^ 2 * h ^ 2 + 1 + β * W)

/-- LS, Exercise 19.2(c), p. 854: if `βW ≥ 0`, the right side of (3) is a strictly concave
quadratic in `u₀`, uniquely maximised at `u₀ = Γm₀`. -/
theorem exercise_19_2_c {β lam h W : ℝ} (hW : 0 ≤ β * W) (ε m0 : ℝ) :
    (∀ u, mpeObj β lam h W ε m0 u ≤ mpeObj β lam h W ε m0 (mpeGamma β lam h W * m0)) ∧
      ∀ u, mpeObj β lam h W ε m0 u = mpeObj β lam h W ε m0 (mpeGamma β lam h W * m0) ↔
        u = mpeGamma β lam h W * m0 := by
  set κ := lam ^ 2 * h ^ 2 + 1 + β * W with hκ
  have hκ0 : 0 < κ := by positivity
  have key : ∀ u, mpeObj β lam h W ε m0 u =
      mpeObj β lam h W ε m0 (mpeGamma β lam h W * m0) - κ * (u - mpeGamma β lam h W * m0) ^ 2 :=
    fun u => by
      simp only [mpeObj, mpeGamma, ← hκ]
      field_simp
      ring
  refine ⟨fun u => ?_, fun u => ?_⟩
  · rw [key u]
    nlinarith [sq_nonneg (u - mpeGamma β lam h W * m0)]
  · rw [key u]
    constructor
    · intro he
      have : κ * (u - mpeGamma β lam h W * m0) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    · intro he
      rw [he, sub_self]
      ring

/-- Exercise 19.2(d): the map `g ↦ Γ(g)` whose fixed points are the Markov perfect equilibria,
with `h(g) = (1 − λ)/(1 − λ(1 + g))` and `W(g) = (h² + g² + ε)/(1 − β(1 + g)²)`. -/
noncomputable def mpeMap (β lam ε g : ℝ) : ℝ :=
  mpeGamma β lam ((1 - lam) / (1 - lam * (1 + g)))
    ((((1 - lam) / (1 - lam * (1 + g))) ^ 2 + g ^ 2 + ε) / (1 - β * (1 + g) ^ 2))

/-- LS, Exercise 19.2(d), p. 854: a Markov perfect equilibrium is a `g` with `Γ(g) = g` (the
time-0 authority's best response to successors using `u = gm` and money holders using `p = hm`
is again `u = gm`). For `β, λ ∈ (0, 1)` and `ε > 0` one exists in `(−1, 0)`: the map
`g ↦ Γ(g) − g` is continuous on `[−1, 0]`, positive at `−1` (it equals
`(1 − λ(1 − λ)²)/(λ²(1 − λ)² + 1 + βW) > 0`) and negative at `0`. -/
theorem exercise_19_2_d {β lam ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hl0 : 0 < lam)
    (hl1 : lam < 1) (hε : 0 < ε) :
    ∃ g : ℝ, -1 < g ∧ g < 0 ∧ mpeMap β lam ε g = g := by
  have hd1 : ∀ g ∈ Set.Icc (-1 : ℝ) 0, 1 - lam * (1 + g) ≠ 0 := fun g hg => by
    have : lam * (1 + g) ≤ lam * 1 := mul_le_mul_of_nonneg_left (by linarith [hg.2]) hl0.le
    linarith
  have hd2 : ∀ g ∈ Set.Icc (-1 : ℝ) 0, 1 - β * (1 + g) ^ 2 ≠ 0 := fun g hg => by
    have h0 : 0 ≤ 1 + g := by linarith [hg.1]
    have : (1 + g) ^ 2 ≤ 1 := by nlinarith [hg.2]
    have : β * (1 + g) ^ 2 ≤ β := by nlinarith
    linarith
  have hpos : ∀ g ∈ Set.Icc (-1 : ℝ) 0,
      0 < 1 - lam * (1 + g) ∧ 0 < 1 - β * (1 + g) ^ 2 := fun g hg => by
    have h0 : 0 ≤ 1 + g := by linarith [hg.1]
    have h1 : lam * (1 + g) ≤ lam * 1 := mul_le_mul_of_nonneg_left (by linarith [hg.2]) hl0.le
    have : (1 + g) ^ 2 ≤ 1 := by nlinarith [hg.2]
    have : β * (1 + g) ^ 2 ≤ β := by nlinarith
    constructor <;> linarith
  have hden : ∀ g ∈ Set.Icc (-1 : ℝ) 0, (lam ^ 2 * ((1 - lam) / (1 - lam * (1 + g))) ^ 2 + 1 +
      β * ((((1 - lam) / (1 - lam * (1 + g))) ^ 2 + g ^ 2 + ε) / (1 - β * (1 + g) ^ 2))) ≠ 0 :=
    fun g hg => by
      have := hpos g hg
      have : 0 ≤ β * ((((1 - lam) / (1 - lam * (1 + g))) ^ 2 + g ^ 2 + ε) /
          (1 - β * (1 + g) ^ 2)) := by
        have : 0 ≤ (((1 - lam) / (1 - lam * (1 + g))) ^ 2 + g ^ 2 + ε) /
            (1 - β * (1 + g) ^ 2) := div_nonneg (by positivity) this.2.le
        positivity
      positivity
  have hcont : ContinuousOn (fun g => mpeMap β lam ε g - g) (Set.Icc (-1) 0) := by
    unfold mpeMap mpeGamma
    refine ContinuousOn.sub (ContinuousOn.div (by fun_prop (disch := assumption)) ?_ hden)
      continuousOn_id
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul continuousOn_const ?_)
    exact ContinuousOn.div (by
      refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.pow
        (ContinuousOn.div continuousOn_const (by fun_prop) hd1) 2) (by fun_prop))
        continuousOn_const) (by fun_prop) hd2
  have h1l : 1 - lam ≠ 0 := by linarith
  have hm1 : 0 < mpeMap β lam ε (-1) - (-1) := by
    have e : mpeMap β lam ε (-1) = mpeGamma β lam (1 - lam) ((1 - lam) ^ 2 + 1 + ε) := by
      simp [mpeMap]
    have hD : 0 < lam ^ 2 * (1 - lam) ^ 2 + 1 + β * ((1 - lam) ^ 2 + 1 + ε) := by positivity
    rw [e, mpeGamma, sub_neg_eq_add, neg_div, neg_add_eq_sub, sub_pos,
      div_lt_one hD]
    have h3 : lam * (1 - lam) ^ 2 < 1 := by
      have : (1 - lam) ^ 2 < 1 := by nlinarith
      nlinarith
    nlinarith
  have h0 : mpeMap β lam ε 0 - 0 < 0 := by
    have e : mpeMap β lam ε 0 = mpeGamma β lam 1 ((1 + ε) / (1 - β)) := by
      simp only [mpeMap, add_zero, mul_one, div_self h1l, one_pow, zero_pow two_ne_zero]
    have hW : 0 < (1 + ε) / (1 - β) := div_pos (by linarith) (by linarith)
    rw [e, mpeGamma, sub_zero, neg_div]
    have hN : 0 < lam * 1 * (lam * 1 + 1 - lam) + β * ((1 + ε) / (1 - β)) := by
      have e2 : lam * 1 * (lam * 1 + 1 - lam) = lam := by ring
      rw [e2]
      positivity
    exact neg_neg_of_pos (div_pos hN (by positivity))
  obtain ⟨g, ⟨hg1, hg2⟩, hg⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hcont
    ⟨h0.le, hm1.le⟩
  refine ⟨g, lt_of_le_of_ne hg1 ?_, lt_of_le_of_ne hg2 ?_, by linarith [hg]⟩
  · rintro rfl
    simp only at hg
    linarith
  · rintro rfl
    simp only at hg
    linarith

/-- LS, Exercise 19.2(f), p. 855: a continuation of a Markov perfect equilibrium is a Markov
perfect equilibrium: if `Γ(g) = g` (with `βW ≥ 0`), then along the equilibrium path
`m_{t+1} = (1 + g)m_t`, at every date `t` the rule `u_t = gm_t` is the unique best response of
the authority in office, facing the same successors and money holders. -/
theorem exercise_19_2_f {β lam h W g : ℝ} (hW : 0 ≤ β * W) (hfix : mpeGamma β lam h W = g)
    (ε : ℝ) (m : ℕ → ℝ) (t : ℕ) :
    (∀ u, mpeObj β lam h W ε (m t) u ≤ mpeObj β lam h W ε (m t) (g * m t)) ∧
      ∀ u, mpeObj β lam h W ε (m t) u = mpeObj β lam h W ε (m t) (g * m t) ↔ u = g * m t := by
  rw [← hfix]
  exact exercise_19_2_c hW ε (m t)

/-! ### Exercise 19.3 -/

/-- LS, Exercise 19.3(a), p. 855: the two terms of the follower's (firm 2's) profit that involve
`Q_{2,t+1} = s`, with the price `p = A₀ − A₁(Q₁ + Q₂) + v` depending on `s`. -/
noncomputable def duoJ (β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  β ^ t * ((A0 - A1 * (Q1t + Q2t) + vt) * Q2t -
      (e * Q2t + g / 2 * Q2t ^ 2 + c / 2 * (s - Q2t) ^ 2)) +
    β ^ (t + 1) * ((A0 - A1 * (Q1t1 + s) + vt1) * s -
      (e * s + g / 2 * s ^ 2 + c / 2 * (Q2t2 - s) ^ 2))

/-- LS, Exercise 19.3(a), p. 855: the follower's objective is the fringe objective of (19.5.3)
with cost slope `e`, curvature `g + 2A₁` and prices `A₀ − A₁Q₁ + v`. -/
theorem duo_eq_fringe (β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 : ℝ) (t : ℕ) (s : ℝ) :
    duoJ β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 t s =
      fringeJ β c e (g + 2 * A1) (A0 - A1 * Q1t + vt) (A0 - A1 * Q1t1 + vt1) Q2t Q2t2 t s := by
  simp only [duoJ, fringeJ]
  ring

/-- LS, Exercise 19.3(a), p. 855: the follower's Euler equation. For `c > 0`, `β > 0`, with
`i₂ₜ = Q_{2,t+1} − Q_{2t}`, the first-order condition in `Q_{2,t+1}` is
`i₂ₜ = βi₂,ₜ₊₁ − c⁻¹β(g + 2A₁)Q_{2,t+1} + c⁻¹β(A₀ − e − A₁Q_{1,t+1} + v_{t+1})`. The coefficient
`2A₁ + g` (not `A₁ + h` as in (19.5.5)) reflects that the follower is not a price taker. -/
theorem exercise_19_3_a {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (e g A0 A1 Q1t Q2t Q2t1 vt Q1t1 vt1
    Q2t2 : ℝ) (t : ℕ) :
    HasDerivAt (duoJ β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 t)
        (fringeD β c e (g + 2 * A1) Q2t (A0 - A1 * Q1t1 + vt1) Q2t2 t Q2t1) Q2t1 ∧
      (fringeD β c e (g + 2 * A1) Q2t (A0 - A1 * Q1t1 + vt1) Q2t2 t Q2t1 = 0 ↔
        Q2t1 - Q2t = β * (Q2t2 - Q2t1) - c⁻¹ * β * (g + 2 * A1) * Q2t1 +
          c⁻¹ * β * (A0 - e - A1 * Q1t1 + vt1)) := by
  refine ⟨?_, ?_⟩
  · have := fringe_deriv β c e (g + 2 * A1) (A0 - A1 * Q1t + vt) (A0 - A1 * Q1t1 + vt1) Q2t
      Q2t2 t Q2t1
    convert this using 1
    funext s
    exact duo_eq_fringe β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 t s
  · rw [eq_19_5_4 hβ hc]
    constructor <;> intro h <;> linarith

/-- LS, Exercise 19.3(a), p. 855: for `g + 2A₁ > 0` the Euler equation makes `Q_{2,t+1}` the
follower's best choice. -/
theorem exercise_19_3_a_max {β c g A1 : ℝ} (hβ : 0 < β) (hc : 0 < c) (hg : 0 < g + 2 * A1)
    (e A0 Q1t Q2t Q2t1 vt Q1t1 vt1 Q2t2 : ℝ) (t : ℕ)
    (hfoc : Q2t1 - Q2t = β * (Q2t2 - Q2t1) - c⁻¹ * β * (g + 2 * A1) * Q2t1 +
      c⁻¹ * β * (A0 - e - A1 * Q1t1 + vt1)) (s : ℝ) :
    duoJ β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 t s ≤
      duoJ β c e g A0 A1 Q1t Q2t vt Q1t1 vt1 Q2t2 t Q2t1 := by
  rw [duo_eq_fringe, duo_eq_fringe]
  exact eq_19_5_4_max hβ hc hg e _ _ Q2t Q2t1 Q2t2 t (by linarith) s

/-- LS, Exercise 19.3(b), p. 855: the leader's transition law is (19.5.6) with `d = e` and
`h = g + A₁`: with `y = (1, v, Q₁, Q₂, i₂)` it says `v' = ρv`, `Q₁' = Q₁ + u`, `Q₂' = Q₂ + i₂` and
the follower's Euler equation of `exercise_19_3_a` (for `c, β ≠ 0`). -/
theorem exercise_19_3_b {β c : ℝ} (hβ : β ≠ 0) (hc : c ≠ 0) (A0 A1 e g ρ v Q1 Q2 i v' Q1' Q2' i'
    u : ℝ) :
    fringeL A0 A1 c e (g + A1) *ᵥ ![1, v', Q1', Q2', i'] =
        fringeAhat β c ρ *ᵥ ![1, v, Q1, Q2, i] + fringeBhat *ᵥ ![u] ↔
      v' = ρ * v ∧ Q1' = Q1 + u ∧ Q2' = Q2 + i ∧
        i = β * i' - c⁻¹ * β * (g + 2 * A1) * Q2' + c⁻¹ * β * (A0 - e - A1 * Q1' + v') := by
  rw [eq_19_5_6, eq_19_5_6_row hβ hc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [h4]; ring⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [h4]; ring⟩

/-- LS, Exercise 19.3(c), p. 855: the loss matrix of the merged monopolist on
`y = (1, v, Q₁, Q₂)`. -/
noncomputable def duoRm (A0 A1 e g : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  -!![0, 0, (A0 - e) / 2, (A0 - e) / 2; 0, 0, 1 / 2, 1 / 2;
    (A0 - e) / 2, 1 / 2, -A1 - g / 2, -A1; (A0 - e) / 2, 1 / 2, -A1, -A1 - g / 2]

/-- LS, Exercise 19.3(c), p. 855: if firm 2 buys firm 1 and acts as a monopolist, its period
return `p(Q₁ + Q₂) − C₁ − C₂` is `−(y'R_my + u'Q_mu)` with `y = (1, v, Q₁, Q₂)`, `u = (u₁, u₂)`,
the matrix `R_m` of `duoRm` and `Q_m = (c/2)I`; the monopolist solves an ordinary regulator, and
the price firm 2 would pay is the monopoly value minus its follower value at `(Q₁₀, Q₂₀)`. -/
theorem exercise_19_3_c (A0 A1 c e g v Q1 Q2 u1 u2 : ℝ) :
    (A0 - A1 * (Q1 + Q2) + v) * (Q1 + Q2) - (e * Q1 + g / 2 * Q1 ^ 2 + c / 2 * u1 ^ 2) -
        (e * Q2 + g / 2 * Q2 ^ 2 + c / 2 * u2 ^ 2) =
      -(![1, v, Q1, Q2] ⬝ᵥ (duoRm A0 A1 e g *ᵥ ![1, v, Q1, Q2]) +
        ![u1, u2] ⬝ᵥ ((c / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u1, u2])) := by
  simp [duoRm, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

end LS.DynamicStackelberg
