/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumII.Technology
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The planner and the Arrow–Debreu equilibrium on the event tree

Ljungqvist and Sargent (LS), §12.2–§12.4.4, pp. 472–479.

Histories follow `LS.CompleteMarkets` (Chapter 8): a history `sᵗ = [s₀, …, s_t]` with `s₀` given
is the list `[s_t, …, s₁]` of later events, newest first; the root `s⁰` is `[]`, the date of a
node is its length, and the successors of `h` are `s :: h`. Capital `k_{t+1}(sᵗ)` chosen at
node `h` is `K h`; the capital in use at node `h` is `kin k₀ K h` (`k₀` at the root and the
parent's choice elsewhere), which records that capital is chosen one period ahead.

* The planner's first-order conditions (12.3.1) as stationarity of the Lagrangian with respect
  to `c_t(sᵗ)`, `n_t(sᵗ)` and `k_{t+1}(sᵗ)` (`eq_12_3_1a`, `eq_12_3_1b`, `eq_12_3_1c`).
* The Arrow–Debreu conditions: household (12.4.3), type I firm (12.4.9), type II firm (12.4.13)
  (the latter from the linear-profit lemma, `eq_12_4_13a`, `eq_12_4_13b`).
* (12.4.14) and the matching of Arrow–Debreu and planner conditions (`eq_12_4_14a`,
  `eq_12_4_14b`, `ad_implies_planner`), and conversely the prices read off a planner allocation
  satisfy every Arrow–Debreu condition (`ad_of_planner`), with the normalisations `η = 1` and
  `q₀⁰ = 1` (`ad_normalise`).

The book's argument is by first-order conditions, and so is ours: the conditions here are the
ones the text derives and matches.
-/

namespace LS.RecursiveEquilibriumII

/-- LS, §12.2, pp. 472–473: the primitives of the stochastic growth model on the event tree:
discount factor `β`, depreciation `δ`, history probabilities `π_t(sᵗ)`, technology `A_t(sᵗ)`,
marginal utilities `u_c(c, ℓ)`, `u_ℓ(c, ℓ)`, and production `F(k, n)` with partial derivatives
`F_k`, `F_n`. -/
structure TreeEconomy (S : Type*) where
  /-- The discount factor. -/
  β : ℝ
  /-- The depreciation rate. -/
  δ : ℝ
  /-- The probability `π_t(sᵗ)` of a history. -/
  pr : List S → ℝ
  /-- The technology level `A_t(sᵗ)`. -/
  A : List S → ℝ
  /-- Marginal utility of consumption `u_c(c, ℓ)`. -/
  uc : ℝ → ℝ → ℝ
  /-- Marginal utility of leisure `u_ℓ(c, ℓ)`. -/
  ul : ℝ → ℝ → ℝ
  /-- The production function `F(k, n)`. -/
  F : ℝ → ℝ → ℝ
  /-- Its partial derivative `F_k(k, n)`. -/
  Fk : ℝ → ℝ → ℝ
  /-- Its partial derivative `F_n(k, n)`. -/
  Fn : ℝ → ℝ → ℝ

variable {S : Type*}

/-- LS, (12.2.3), p. 473: the capital in use at node `h`: the initial stock `k₀` at the root and
the parent's choice `k_t(s^{t−1})` elsewhere. -/
def kin (k0 : ℝ) (K : List S → ℝ) : List S → ℝ
  | [] => k0
  | _ :: h => K h

@[simp] theorem kin_nil (k0 : ℝ) (K : List S → ℝ) : kin k0 K [] = k0 := rfl

@[simp] theorem kin_cons (k0 : ℝ) (K : List S → ℝ) (s : S) (h : List S) :
    kin k0 K (s :: h) = K h := rfl

namespace TreeEconomy

variable (E : TreeEconomy S)

/-- LS, (12.3.1): `u_c` along an allocation, `u_c(c_t(sᵗ), 1 − n_t(sᵗ))`. -/
def Uc (c n : List S → ℝ) (h : List S) : ℝ := E.uc (c h) (1 - n h)

/-- LS, (12.3.1): `u_ℓ` along an allocation. -/
def Ul (c n : List S → ℝ) (h : List S) : ℝ := E.ul (c h) (1 - n h)

/-- LS, (12.2.3), p. 473: the resource constraint with investment eliminated,
`c_t + k_{t+1} = A_t F(k_t, n_t) + (1 − δ) k_t`, at every node. -/
def Feasible (k0 : ℝ) (c n K : List S → ℝ) : Prop :=
  ∀ h, c h + K h = E.A h * E.F (kin k0 K h) (n h) + (1 - E.δ) * kin k0 K h

/-- LS, (12.3.1b), p. 474: `u_ℓ = u_c A_t F_n` at every node. -/
def PlannerLabour (k0 : ℝ) (c n K : List S → ℝ) : Prop :=
  ∀ h, E.Ul c n h = E.Uc c n h * E.A h * E.Fn (kin k0 K h) (n h)

/-- LS, (12.3.1c), p. 474: `u_c(sᵗ) π_t(sᵗ) = β Σ_{s_{t+1}} u_c(s^{t+1}) π_{t+1}(s^{t+1})
[A_{t+1} F_k(s^{t+1}) + 1 − δ]` at every node. -/
def PlannerEuler [Fintype S] (c n K : List S → ℝ) : Prop :=
  ∀ h, E.Uc c n h * E.pr h = E.β * ∑ s, E.Uc c n (s :: h) * E.pr (s :: h) *
    (E.A (s :: h) * E.Fk (K h) (n (s :: h)) + (1 - E.δ))

/-- LS, (12.3.1), p. 474: the planner's first-order conditions (12.3.1b, c); (12.3.1a)
identifies the multiplier `μ_t(sᵗ)` with `u_c`. -/
def PlannerFOC [Fintype S] (k0 : ℝ) (c n K : List S → ℝ) : Prop :=
  E.PlannerLabour k0 c n K ∧ E.PlannerEuler c n K

/-- LS, (12.4.3), (12.4.9), (12.4.13), pp. 475–478: the Arrow–Debreu equilibrium conditions for
prices `q⁰, w⁰, r⁰, p_{k0}` and the household's multiplier `η`. -/
def ADConditions [Fintype S] (k0 : ℝ) (c n K q w r : List S → ℝ) (pk0 η : ℝ) : Prop :=
  (∀ h, E.β ^ h.length * E.Uc c n h * E.pr h = η * q h) ∧
  (∀ h, E.β ^ h.length * E.Ul c n h * E.pr h = η * w h) ∧
  (∀ h, q h * E.A h * E.Fk (kin k0 K h) (n h) = r h) ∧
  (∀ h, q h * E.A h * E.Fn (kin k0 K h) (n h) = w h) ∧
  pk0 = r [] + q [] * (1 - E.δ) ∧
  (∀ h, q h = ∑ s, (r (s :: h) + q (s :: h) * (1 - E.δ)))

/-! ## The planner's Lagrangian (12.3.1) -/

/-- LS, (12.3.1a), p. 474: the derivative of the node-`sᵗ` term of the Lagrangian with respect
to `c_t(sᵗ)` is `βᵗπ_t(u_c − μ_t)`, which vanishes iff `u_c = μ_t`. -/
theorem eq_12_3_1a {u : ℝ → ℝ → ℝ} {β p μ c ℓ uc Y : ℝ} (t : ℕ) (hβ : β ≠ 0) (hp : p ≠ 0)
    (hu : HasDerivAt (fun x => u x ℓ) uc c) :
    HasDerivAt (fun x => β ^ t * p * (u x ℓ + μ * (Y - x))) (β ^ t * p * (uc - μ)) c ∧
      (β ^ t * p * (uc - μ) = 0 ↔ uc = μ) := by
  constructor
  · have h := (hu.add ((hasDerivAt_id c).const_sub Y |>.const_mul μ)).const_mul (β ^ t * p)
    exact h.congr_deriv (by ring)
  · have hne : β ^ t * p ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) hp
    rw [mul_eq_zero, sub_eq_zero]
    simp [hne]

/-- LS, (12.3.1b), p. 474: the derivative of the node-`sᵗ` term of the Lagrangian with respect
to `n_t(sᵗ)` is `βᵗπ_t(−u_ℓ + μ_t A_t F_n)`; it vanishes iff `u_ℓ = μ_t A_t F_n`, which with
(12.3.1a) is `u_ℓ = u_c A_t F_n`. -/
theorem eq_12_3_1b {u : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {β p μ c n k A ul Fn R : ℝ} (t : ℕ)
    (hβ : β ≠ 0) (hp : p ≠ 0) (hu : HasDerivAt (fun ℓ => u c ℓ) ul (1 - n))
    (hF : HasDerivAt (fun y => F k y) Fn n) :
    HasDerivAt (fun y => β ^ t * p * (u c (1 - y) + μ * (A * F k y + R)))
        (β ^ t * p * (-ul + μ * A * Fn)) n ∧
      (β ^ t * p * (-ul + μ * A * Fn) = 0 ↔ ul = μ * A * Fn) := by
  constructor
  · have h1 : HasDerivAt (fun y => u c (1 - y)) (ul * (-1)) n :=
      hu.comp n ((hasDerivAt_id n).const_sub 1)
    have h := (h1.add (((hF.const_mul A).add_const R).const_mul μ)).const_mul (β ^ t * p)
    exact h.congr_deriv (by ring)
  · have hne : β ^ t * p ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) hp
    rw [mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hne
      · linarith
    · intro h
      right
      linarith

/-- LS, (12.3.1c), p. 474: `k_{t+1}(sᵗ)` enters the node-`sᵗ` constraint with coefficient
`−μ_t` and each successor's constraint through `A_{t+1}F(k, n_{t+1}) + (1 − δ)k`. The
derivative of the Lagrangian terms containing it is
`−βᵗπ_tμ_t + Σ βᵗ⁺¹π_{t+1}μ_{t+1}[A_{t+1}F_k + 1 − δ]`; it vanishes iff
`μ_tπ_t = β Σ μ_{t+1}π_{t+1}[A_{t+1}F_k + 1 − δ]`, which with `μ = u_c` is (12.3.1c). -/
theorem eq_12_3_1c [Fintype S] {F : ℝ → ℝ → ℝ} {β δ p μ K : ℝ} (t : ℕ) (hβ : β ≠ 0)
    (p' μ' A' n' Fk' R' : S → ℝ) (hF : ∀ s, HasDerivAt (fun x => F x (n' s)) (Fk' s) K) :
    HasDerivAt (fun x => β ^ t * p * (-(μ * x)) +
        ∑ s, β ^ (t + 1) * p' s * (μ' s * (A' s * F x (n' s) + (1 - δ) * x + R' s)))
        (-(β ^ t * p * μ) +
          ∑ s, β ^ (t + 1) * p' s * (μ' s * (A' s * Fk' s + (1 - δ)))) K ∧
      (-(β ^ t * p * μ) + ∑ s, β ^ (t + 1) * p' s * (μ' s * (A' s * Fk' s + (1 - δ))) = 0 ↔
        μ * p = β * ∑ s, μ' s * p' s * (A' s * Fk' s + (1 - δ))) := by
  constructor
  · have h0 : HasDerivAt (fun x => β ^ t * p * (-(μ * x))) (β ^ t * p * (-(μ * 1))) K :=
      ((hasDerivAt_id K).const_mul μ).neg.const_mul _
    have hs : ∀ s ∈ (Finset.univ : Finset S), HasDerivAt
        (fun x => β ^ (t + 1) * p' s * (μ' s * (A' s * F x (n' s) + (1 - δ) * x + R' s)))
        (β ^ (t + 1) * p' s * (μ' s * (A' s * Fk' s + (1 - δ) * 1))) K := by
      intro s _
      exact (((((hF s).const_mul (A' s)).add ((hasDerivAt_id K).const_mul (1 - δ))).add_const
        (R' s)).const_mul (μ' s)).const_mul _
    have h := h0.add (HasDerivAt.fun_sum hs)
    exact h.congr_deriv (by simp only [mul_one]; ring)
  · have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ
    have hsum : ∑ s, β ^ (t + 1) * p' s * (μ' s * (A' s * Fk' s + (1 - δ))) =
        β ^ t * (β * ∑ s, μ' s * p' s * (A' s * Fk' s + (1 - δ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hsum]
    constructor
    · intro h
      have h' : β ^ t * (β * ∑ s, μ' s * p' s * (A' s * Fk' s + (1 - δ)) - μ * p) = 0 := by
        linarith
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hb
      · linarith
    · intro h
      rw [← h]
      ring

/-! ## The household (12.4.3) -/

/-- LS, (12.4.3), p. 475: the derivatives of the household's Lagrangian term at `sᵗ`,
`βᵗu(c, 1 − n)π_t − η q_t⁰c + η w_t⁰n`, with respect to `c_t(sᵗ)` and `n_t(sᵗ)` are
`βᵗu_cπ_t − ηq_t⁰` and `−βᵗu_ℓπ_t + ηw_t⁰`; their vanishing is (12.4.3a, b). -/
theorem eq_12_4_3 {u : ℝ → ℝ → ℝ} {β p η q w c n uc ul : ℝ} (t : ℕ)
    (huc : HasDerivAt (fun x => u x (1 - n)) uc c)
    (hul : HasDerivAt (fun ℓ => u c ℓ) ul (1 - n)) :
    HasDerivAt (fun x => β ^ t * u x (1 - n) * p - η * q * x + η * w * n)
        (β ^ t * uc * p - η * q) c ∧
      HasDerivAt (fun y => β ^ t * u c (1 - y) * p - η * q * c + η * w * y)
        (-(β ^ t * ul * p) + η * w) n := by
  constructor
  · have h := (((huc.const_mul (β ^ t)).mul_const p).sub
      ((hasDerivAt_id c).const_mul (η * q))).add_const (η * w * n)
    exact h.congr_deriv (by ring)
  · have h1 : HasDerivAt (fun y => u c (1 - y)) (ul * (-1)) n :=
      hul.comp n ((hasDerivAt_id n).const_sub 1)
    have h := (((h1.const_mul (β ^ t)).mul_const p).sub_const (η * q * c)).add
      ((hasDerivAt_id n).const_mul (η * w))
    exact h.congr_deriv (by ring)

/-! ## The type II firm (12.4.12)–(12.4.13) -/

/-- LS, (12.4.13a), p. 478: if the type II firm's optimal purchase `k₀^{II}` of initial capital
is positive and finite, the coefficient `−p_{k0} + r₀⁰ + q₀⁰(1 − δ)` in (12.4.12) vanishes. -/
theorem eq_12_4_13a {pk0 r0 q0 δ : ℝ}
    (hopt : ∃ x > 0, ∀ y ≥ 0, (-pk0 + r0 + q0 * (1 - δ)) * y ≤ (-pk0 + r0 + q0 * (1 - δ)) * x) :
    pk0 = r0 + q0 * (1 - δ) := by
  have := tech_linear_profit_iff.mp hopt
  linarith

/-- LS, (12.4.13b), p. 478: if the type II firm's optimal `k_{t+1}^{II}(sᵗ)` is positive and
finite, its coefficient in (12.4.12) vanishes:
`q_t⁰(sᵗ) = Σ_{s_{t+1}} [r_{t+1}⁰(s^{t+1}) + q_{t+1}⁰(s^{t+1})(1 − δ)]`. -/
theorem eq_12_4_13b [Fintype S] {q r : List S → ℝ} {δ : ℝ} (h : List S)
    (hopt : ∃ x > 0, ∀ y ≥ 0,
      (-q h + ∑ s, (r (s :: h) + q (s :: h) * (1 - δ))) * y ≤
        (-q h + ∑ s, (r (s :: h) + q (s :: h) * (1 - δ))) * x) :
    q h = ∑ s, (r (s :: h) + q (s :: h) * (1 - δ)) := by
  have := tech_linear_profit_iff.mp hopt
  linarith

/-! ## Equilibrium prices and quantities (§12.4.4) -/

/-- LS, (12.4.14a), p. 478: `βᵗ u_ℓ π_t = η q_t⁰ A_t F_n`. -/
theorem eq_12_4_14a [Fintype S] {k0 : ℝ} {c n K q w r : List S → ℝ} {pk0 η : ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (h : List S) :
    E.β ^ h.length * E.Ul c n h * E.pr h = η * (q h * E.A h * E.Fn (kin k0 K h) (n h)) := by
  rw [hAD.2.1 h, hAD.2.2.2.1 h]

/-- LS, (12.4.14b), p. 479: `βᵗ u_c π_t = η Σ q_{t+1}⁰ [A_{t+1} F_k + 1 − δ]`. -/
theorem eq_12_4_14b [Fintype S] {k0 : ℝ} {c n K q w r : List S → ℝ} {pk0 η : ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (h : List S) :
    E.β ^ h.length * E.Uc c n h * E.pr h =
      η * ∑ s, q (s :: h) * (E.A (s :: h) * E.Fk (K h) (n (s :: h)) + (1 - E.δ)) := by
  rw [hAD.1 h, hAD.2.2.2.2.2 h]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hAD.2.2.1 (s :: h)]
  simp only [kin_cons]
  ring

/-- LS, §12.4.4, p. 479: the allocation of an Arrow–Debreu equilibrium satisfies the planner's
first-order conditions (12.3.1b, c), when `β, η ≠ 0` and every history has positive
probability. -/
theorem ad_implies_planner [Fintype S] {k0 : ℝ} {c n K q w r : List S → ℝ} {pk0 η : ℝ}
    (hβ : E.β ≠ 0) (hη : η ≠ 0) (hpr : ∀ h, E.pr h ≠ 0)
    (hAD : E.ADConditions k0 c n K q w r pk0 η) : E.PlannerFOC k0 c n K := by
  have hq : ∀ h, q h = E.β ^ h.length * E.Uc c n h * E.pr h / η := fun h => by
    rw [hAD.1 h]
    field_simp
  constructor
  · intro h
    have h1 := eq_12_4_14a E hAD h
    rw [hq h] at h1
    have hne : E.β ^ h.length * E.pr h ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) (hpr h)
    apply mul_left_cancel₀ hne
    calc E.β ^ h.length * E.pr h * E.Ul c n h = E.β ^ h.length * E.Ul c n h * E.pr h := by ring
      _ = _ := h1
      _ = _ := by field_simp
  · intro h
    have h1 := eq_12_4_14b E hAD h
    have hne : E.β ^ h.length ≠ 0 := pow_ne_zero _ hβ
    apply mul_left_cancel₀ hne
    calc E.β ^ h.length * (E.Uc c n h * E.pr h) = E.β ^ h.length * E.Uc c n h * E.pr h := by
          ring
      _ = _ := h1
      _ = η * ∑ s, E.β ^ (h.length + 1) * E.Uc c n (s :: h) * E.pr (s :: h) / η *
            (E.A (s :: h) * E.Fk (K h) (n (s :: h)) + (1 - E.δ)) := by
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hq (s :: h)]
          rfl
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          field_simp
          ring

/-- LS, §12.4.4, p. 479: conversely, prices read off a planner allocation satisfying (12.3.1)
— `q_t⁰ = βᵗu_cπ_t/η` from (12.4.3a), `w_t⁰ = βᵗu_ℓπ_t/η` from (12.4.3b), `r_t⁰ = q_t⁰A_tF_k`
from (12.4.9a), `p_{k0} = r₀⁰ + q₀⁰(1 − δ)` from (12.4.13a) — satisfy every Arrow–Debreu
condition. -/
theorem ad_of_planner [Fintype S] {k0 η : ℝ} {c n K : List S → ℝ} (hη : η ≠ 0)
    (hP : E.PlannerFOC k0 c n K) :
    let q := fun h : List S => E.β ^ h.length * E.Uc c n h * E.pr h / η
    let w := fun h : List S => E.β ^ h.length * E.Ul c n h * E.pr h / η
    let r := fun h : List S => q h * E.A h * E.Fk (kin k0 K h) (n h)
    E.ADConditions k0 c n K q w r (r [] + q [] * (1 - E.δ)) η := by
  intro q w r
  refine ⟨fun h => ?_, fun h => ?_, fun h => rfl, fun h => ?_, rfl, fun h => ?_⟩
  · simp only [q]
    field_simp
  · simp only [w]
    field_simp
  · simp only [q, w]
    rw [hP.1 h]
    field_simp
  · simp only [r, q, kin_cons, List.length_cons]
    have he := hP.2 h
    calc E.β ^ h.length * E.Uc c n h * E.pr h / η
        = E.β ^ h.length * (E.Uc c n h * E.pr h) / η := by ring
      _ = E.β ^ h.length * (E.β * ∑ s, E.Uc c n (s :: h) * E.pr (s :: h) *
            (E.A (s :: h) * E.Fk (K h) (n (s :: h)) + (1 - E.δ))) / η := by rw [he]
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [pow_succ]
          field_simp

/-- LS, p. 479: the normalisation `η = u_c(s⁰)` sets `q₀⁰(s⁰) = 1` when `π₀(s⁰) = 1`. -/
theorem ad_normalise {c n : List S → ℝ} (hpr : E.pr [] = 1) (hU : E.Uc c n [] ≠ 0) :
    E.β ^ ([] : List S).length * E.Uc c n [] * E.pr [] / E.Uc c n [] = 1 := by
  rw [hpr]
  simp only [List.length_nil, pow_zero, one_mul, mul_one]
  exact div_self hU

end TreeEconomy

end LS.RecursiveEquilibriumII
