import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import LSOptimalTaxation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Lucas–Stokey economy: the state variable and time inconsistency (LS §20.2, pp. 857–864)

Ljungqvist and Sargent (LS), Chapter 20, §20.2: the Lucas–Stokey (1983) economy of §16.12 with a
finite Markov state `s`, transition matrix `Π(s′|s)` (here `pc s′ = Π(s′|sₜ)` at a node) and
government purchases `g(s)`.

* **(20.2.8)** (`eq_20_2_8`): substituting the household's first-order conditions (20.2.5),
  (20.2.6) and feasibility (20.2.2) into its budget (20.2.4), the scaled debt `x = u_c b`
  satisfies `x = u_c(n − g) − u_ℓn + β∑Π(s′|s)x′(s′)`; the proof reuses the Chapter 16 node
  budget `LS.OptimalTaxation.eq_16_12_11`. The same identity at the root with `x₀ = u_c(s₀)b₀`
  is the time-0 implementability condition (20.2.13) (`eq_20_2_13`).
* **§20.2.6–20.2.8** (pp. 862–864): the extra term `−Φ₀(u_cc − u_cℓ)b₀` of the time-0
  first-order condition (20.2.19) vanishes exactly in the three special cases (a)–(c)
  (`lr_special_cases`); outside them the time-0 labour supply differs from the time-`t ≥ 1`
  one at the same Markov state (`lr_time0_differs`); for `t ≥ 1` the allocation is a
  time-invariant function of the state when the first-order condition has one root
  (`lr_time_invariant`, which applies the Chapter 16 uniqueness argument
  `LS.OptimalTaxation.lu_history_independent` in Markov form); and the one-period Arrow prices
  are the same function of `(sₜ₊₁, sₜ)` for `t ≥ 1` but differ at `t = 0` unless
  `u_c(s₀)` takes its `t ≥ 1` value (`lr_arrow_prices`, `lr_arrow_price0_iff`).
* The recursive conditions (20.2.16) and (20.2.19) agree with the sequence conditions (16.12.4)
  and (16.12.5) of Chapter 16 (`lr_agrees_16_12_4`, `lr_agrees_16_12_5`). Given `Φ₀`, the
  degenerate state vector solves (16.12.14) (`lr_x_resolvent`).
-/

namespace LS.RamseyRevisited

variable {S : Type*} [Fintype S]

/-- **(20.2.8)** (LS, p. 859): with the budget (20.2.4) `c + ∑ p(s′)b′(s′) = (1 − τⁿ)n + b`, the
labour first-order condition (20.2.5) `1 − τⁿ = u_ℓ/u_c`, the Arrow prices (20.2.6)
`p(s′) = βΠ(s′|s)u_c(s′)/u_c`, feasibility (20.2.2) `c + g = n`, and the scaled debts
`x = u_c b`, `x′(s′) = u_c(s′)b′(s′)`, one has `x = u_c(n − g) − u_ℓn + β∑Π(s′|s)x′(s′)`. -/
theorem eq_20_2_8 {β uc ul c n g τ b x : ℝ} {pc ucs bs p xs : S → ℝ} (huc : uc ≠ 0)
    (h204 : c + ∑ s, p s * bs s = (1 - τ) * n + b) (h205 : 1 - τ = ul / uc)
    (h206 : ∀ s, p s = β * pc s * ucs s / uc) (h202 : c + g = n) (hx : x = uc * b)
    (hxs : ∀ s, xs s = ucs s * bs s) :
    x = uc * (n - g) - ul * n + β * ∑ s, pc s * xs s := by
  have h5a : ul = uc * (1 - τ) := by rw [h205]; field_simp
  have e := LS.OptimalTaxation.eq_16_12_11 huc h204 h202 h206 h5a
  simp only [hxs, hx]
  linear_combination -e

/-- **(20.2.13)** (LS, p. 861): at time 0 the same substitution gives the time-0
implementability condition `u_c b₀ = u_c(n₀ − g₀) − u_ℓn₀ + β∑Π(s₁|s₀)x′(s₁)`, in which the
time-0 planner faces `b₀` (not `x₀ = u_c b₀`) as its state. -/
theorem eq_20_2_13 {β uc ul c n g τ b0 : ℝ} {pc ucs bs p xs : S → ℝ} (huc : uc ≠ 0)
    (h204 : c + ∑ s, p s * bs s = (1 - τ) * n + b0) (h205 : 1 - τ = ul / uc)
    (h206 : ∀ s, p s = β * pc s * ucs s / uc) (h202 : c + g = n)
    (hxs : ∀ s, xs s = ucs s * bs s) :
    uc * b0 = uc * (n - g) - ul * n + β * ∑ s, pc s * xs s :=
  eq_20_2_8 huc h204 h205 h206 h202 rfl hxs

/-- LS, p. 862, cases (a)–(c): the extra term `Φ₀(u_cc − u_cℓ)b₀` of (20.2.19) is zero exactly
when (a) `b₀ = 0`, or (b) `u_cc = u_cℓ` (quasi-linear preferences have `u_cc = u_cℓ = 0`), or
(c) `Φ₀ = 0`. -/
theorem lr_special_cases (Φ0 ucc ucl b0 : ℝ) :
    Φ0 * (ucc - ucl) * b0 = 0 ↔ b0 = 0 ∨ ucc - ucl = 0 ∨ Φ0 = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  · rintro (h | h | h) <;> simp [h]

/-- LS, pp. 862–863: comparing (20.2.16) and (20.2.19). Write `D(n)` for the left side of the
time-`t ≥ 1` condition (20.2.16) at the Markov state `s₀` (with `Φ = Φ₀`, the partial
derivatives being functions of `n`). If `n₁` solves `D(n₁) = 0` and the time-0 labour supply
`n₀` solves (20.2.19) `D(n₀) − Φ₀(u_cc(n₀) − u_cℓ(n₀))b₀ = 0`, and the extra term is non-zero at
`n₁` (none of the special cases (a)–(c)), then `n₀ ≠ n₁`: the allocation and the labour tax at
`t = 0` differ from their values at later dates with the same state. -/
theorem lr_time0_differs {Φ0 g b0 n0 n1 : ℝ} {uc ul ucc ucl ulc ull : ℝ → ℝ}
    (h16 : (1 + Φ0) * (uc n1 - ul n1) +
      Φ0 * (n1 * (ull n1 - ulc n1) + (n1 - g) * (ucc n1 - ucl n1)) = 0)
    (h19 : (1 + Φ0) * (uc n0 - ul n0) +
      Φ0 * (n0 * (ull n0 - ulc n0) + (n0 - g) * (ucc n0 - ucl n0)) -
        Φ0 * (ucc n0 - ucl n0) * b0 = 0)
    (hne : Φ0 * (ucc n1 - ucl n1) * b0 ≠ 0) : n0 ≠ n1 := by
  rintro rfl
  exact hne (by linear_combination h16 - h19)

omit [Fintype S] in
/-- LS, p. 864: for `t ≥ 1` the allocation is a time-invariant function of the Markov state.
If, given `Φ`, the residual `D(n, g)` of (20.2.16) has at most one root in `n` for each `g`,
and the labour supply `nₜ` solves `D(nₜ, g(sₜ)) = 0` at every `t ≥ 1`, then `nₜ = nₜ′` whenever
`sₜ = sₜ′` (`t, t′ ≥ 1`), and so are `cₜ = nₜ − g(sₜ)` and `u_c(sₜ)`. -/
theorem lr_time_invariant {D : ℝ → ℝ → ℝ} (huniq : ∀ g n n', D n g = 0 → D n' g = 0 → n = n')
    {g : S → ℝ} {s : ℕ → S} {n : ℕ → ℝ} (hD : ∀ t, 1 ≤ t → D (n t) (g (s t)) = 0) {t t' : ℕ}
    (ht : 1 ≤ t) (ht' : 1 ≤ t') (hs : s t = s t') :
    n t = n t' ∧ n t - g (s t) = n t' - g (s t') := by
  have hn : n t = n t' := huniq _ _ _ (hD t ht) (hs ▸ hD t' ht')
  exact ⟨hn, by rw [hn, hs]⟩

omit [Fintype S] in
/-- LS, p. 864: if `u_c(sₜ) = U(sₜ)` for `t ≥ 1`, the Arrow prices (20.2.6)
`pₜ₊₁(sₜ₊₁|sᵗ) = βΠ(sₜ₊₁|sₜ)u_c(sₜ₊₁)/u_c(sₜ)` are, for `t ≥ 1`, the time-invariant function
`p(s′|s) = βΠ(s′|s)U(s′)/U(s)`. -/
theorem lr_arrow_prices {β : ℝ} {P : S → S → ℝ} {U : S → ℝ} {s : ℕ → S} {uc : ℕ → ℝ}
    (hU : ∀ t, 1 ≤ t → uc t = U (s t)) (t : ℕ) (ht : 1 ≤ t) :
    β * P (s t) (s (t + 1)) * uc (t + 1) / uc t =
      β * P (s t) (s (t + 1)) * U (s (t + 1)) / U (s t) := by
  rw [hU t ht, hU (t + 1) (by omega)]

/-- LS, p. 864: the time-0 Arrow price `p₀(s₁|s₀) = βΠ(s₁|s₀)U(s₁)/u_c(s₀)` equals the
time-invariant `p(s₁|s₀) = βΠ(s₁|s₀)U(s₁)/U(s₀)` iff `u_c(s₀) = U(s₀)` (with `βΠ(s₁|s₀)U(s₁) ≠ 0`
and both marginal utilities non-zero): the time-0 prices differ except when the date-0
allocation coincides with the `t ≥ 1` allocation at `s₀` (for instance `b₀ = 0`). -/
theorem lr_arrow_price0_iff {β Pr U1 U0 uc0 : ℝ} (hn : β * Pr * U1 ≠ 0) (hU0 : U0 ≠ 0)
    (huc0 : uc0 ≠ 0) : β * Pr * U1 / uc0 = β * Pr * U1 / U0 ↔ uc0 = U0 := by
  constructor
  · intro h
    rw [div_eq_div_iff huc0 hU0] at h
    exact mul_left_cancel₀ hn h.symm
  · rintro rfl
    rfl

omit [Fintype S] in
/-- LS, p. 863: the recursive condition (20.2.16) agrees with the sequence condition (16.12.4) of
Chapter 16. With `n = c + g` and `u_ℓc = u_cℓ`, (20.2.16) is the residual of
`LS.OptimalTaxation.eq_16_12_4` moved to one side. -/
theorem lr_agrees_16_12_4 (Φ uc ul ucc ucl ull c g : ℝ) :
    (1 + Φ) * (uc - ul) + Φ * ((c + g) * (ull - ucl) + ((c + g) - g) * (ucc - ucl)) =
      ((1 + Φ) * uc + Φ * (c * ucc - (c + g) * ucl)) -
        ((1 + Φ) * ul + Φ * (c * ucl - (c + g) * ull)) := by
  ring

omit [Fintype S] in
/-- LS, p. 863: the time-0 condition (20.2.19) agrees with (16.12.5)
(`LS.OptimalTaxation.eq_16_12_5`). The extra term `−Φ₀(u_cc − u_cℓ)b₀` is the difference of the
two `b₀` terms of (16.12.5). -/
theorem lr_agrees_16_12_5 (Φ uc ul ucc ucl ull c0 g0 b0 : ℝ) :
    (1 + Φ) * (uc - ul) + Φ * ((c0 + g0) * (ull - ucl) + ((c0 + g0) - g0) * (ucc - ucl)) -
        Φ * (ucc - ucl) * b0 =
      ((1 + Φ) * uc + Φ * (c0 * ucc - (c0 + g0) * ucl) - Φ * ucc * b0) -
        ((1 + Φ) * ul + Φ * (c0 * ucl - (c0 + g0) * ull) - Φ * ucl * b0) := by
  ring

/-- LS, p. 863: given `Φ₀`, the degenerate state `x(s)` for `t ≥ 1` solves (16.12.14). If the
time-invariant allocation gives `v(s) = u_c(n(s) − g(s)) − u_ℓn(s)` and the promises obey (20.2.10)
`x(s) = v(s) + β∑Π(s′|s)x(s′)`, then `x = (I − βΠ)⁻¹v`, by
`LS.OptimalTaxation.eq_16_12_14`. -/
theorem lr_x_resolvent [DecidableEq S] {β : ℝ} {P : S → S → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1) {v x : S → ℝ}
    (h2010 : ∀ s, x s = v s + β * ∑ s', P s s' * x s') :
    x = (1 - β • Matrix.of P)⁻¹.mulVec v := by
  refine (LS.OptimalTaxation.eq_16_12_14 (Pm := Matrix.of P) hβ0 hβ1 (fun i j => hP0 i j)
    (fun i => hP1 i) v x).1 ?_
  funext s
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  rw [h2010 s, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s' _ => by ring

end LS.RamseyRevisited

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Continuation Ramsey planners: first-order conditions and degeneracy (LS §20.2.3–§20.2.7)

Ljungqvist and Sargent (LS), §20.2.3–§20.2.7, pp. 860–863. The continuation Ramsey planner's
Bellman equation (20.2.9) maximises `u(n − g(s), 1 − n) + β∑Π(s′|s)V(x′(s′), s′)` over
`n ∈ N(s)` and promises `x′(s′) ∈ D(s′)`, subject to the implementability condition (20.2.10)
`x = u_c(n − g) − u_ℓn + β∑Π(s′|s)x′(s′)`; the time-0 planner's equation (20.2.12) has the
constraint (20.2.13) with `u_c b₀` on the left. Here `ret n s = u(n − g(s), 1 − n)` and
`imp n s = u_c(n − g(s)) − u_ℓ n`. A constraint is written `cons n + β∑Π x′ = 0`, with
`cons n = imp n s − x` (continuation) or `cons n = imp n s − u_c(n) b₀` (time 0). The
predicate `crUB` says that `M` bounds the right side of the Bellman equation over the feasible
choices; `crAttains` says that a feasible choice attains `M`.

**Method.** The first-order and envelope conditions are derived by perturbation, with no
Lagrange multiplier theorem: shifting one promise `x′(s₁)` and compensating with the state, the
labour choice or a second promise keeps the constraint, so a one-variable function has a local
extremum at zero and its derivative vanishes (`cr_core_dir`, `cr_core_n`). The book's
regularity assumption is replaced by explicit hypotheses: the choice sets are open and `V(·, s)`
is differentiable at the points used. A closed-form instance satisfying all of them is in
`LSRamseyRevisited.QuadraticInstance`.

* **(20.2.15), (20.2.17), corrected** (`eq_20_2_15`, `eq_20_2_17`): `V_x(x′(s′), s′) = V_x(x, s)`
  for every `s′` with `Π(s′|s) > 0`. With the multiplier `Φ₁` of the convention of (20.2.16),
  the envelope condition is `V_x(x, s) = −Φ₁`, not `+Φ₁` as printed.
* **(20.2.16)** (`cr_foc_n`, `eq_20_2_16`): `(1 + Φ₁)(u_c − u_ℓ) + Φ₁[n(u_ℓℓ − u_ℓc) +
  (n − g)(u_cc − u_cℓ)] = 0` with `Φ₁ = −V_x(x′(s′), s′)`, computed from a differentiable `u` by
  the chain rule (`cr_deriv_ret`, `cr_deriv_imp`).
* **(20.2.18), corrected** (`cr_foc_pair`, `eq_20_2_18`): all promises of the time-0 planner have
  the same `V_x(x′(s₁), s₁) = −Φ₀`; **(20.2.19)** (`eq_20_2_19`) with the extra term
  `−Φ₀(u_cc − u_cℓ)b₀`.
* **(20.2.20) and state-variable degeneracy** (`eq_20_2_20`, `cr_degenerate`): along a Ramsey
  plan `V_x(xₜ, sₜ) = −Φ₀` for all `t ≥ 1` (so `Φ₀ = Φ₁`); if `V_x(·, s)` is injective, which
  holds when `V(·, s)` is strictly concave (`cr_strictConcave_injOn`), then `xₜ` is a
  time-invariant function of `sₜ`. Concavity alone is not enough (`cr_concave_not_injective`).
* **Remark, p. 862** (`cr_value_along_plan`, `cr_remark_value`): `V(x, s)` is the expected
  discounted utility along the plan generated by the policy functions (20.2.11).
-/

namespace LS.RamseyRevisited

open Filter Topology

variable {S : Type*} [Fintype S]

/-- The right side of the Bellman equations (20.2.9) and (20.2.12) at state `s` for the choice
`(n, x′)`: `ret n s + β∑Π(s′|s)V(x′(s′), s′)`. -/
noncomputable def crObj (β : ℝ) (P : S → S → ℝ) (ret V : ℝ → S → ℝ) (s : S) (n : ℝ)
    (x' : S → ℝ) : ℝ :=
  ret n s + β * ∑ s', P s s' * V (x' s') s'

/-- `M` bounds the right side of the Bellman equation at `s` over all choices `n ∈ N(s)`,
`x′(s′) ∈ D(s′)` satisfying the constraint `cons n + β∑Π(s′|s)x′(s′) = 0`. -/
def crUB (β : ℝ) (P : S → S → ℝ) (ret V : ℝ → S → ℝ) (D N : S → Set ℝ) (s : S)
    (cons : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ n ∈ N s, ∀ x' : S → ℝ, (∀ s', x' s' ∈ D s') → cons n + β * ∑ s', P s s' * x' s' = 0 →
    crObj β P ret V s n x' ≤ M

/-- The choice `(n, x′)` is feasible at `s` for the constraint `cons` and attains the value `M`. -/
def crAttains (β : ℝ) (P : S → S → ℝ) (ret V : ℝ → S → ℝ) (D N : S → Set ℝ) (s : S)
    (cons : ℝ → ℝ) (M n : ℝ) (x' : S → ℝ) : Prop :=
  n ∈ N s ∧ (∀ s', x' s' ∈ D s') ∧ cons n + β * ∑ s', P s s' * x' s' = 0 ∧
    crObj β P ret V s n x' = M

/-- The continuation Bellman inequality, half of (20.2.9)–(20.2.10): at every `(x, s)`, `V(x, s)`
bounds the right side over the choices satisfying `x = imp n s + β∑Π(s′|s)x′(s′)`. -/
def crBellmanUB (β : ℝ) (P : S → S → ℝ) (ret imp V : ℝ → S → ℝ) (D N : S → Set ℝ) : Prop :=
  ∀ s x, crUB β P ret V D N s (fun n => imp n s - x) (V x s)

/-- The core perturbation lemma. Suppose that for every small `δ` the number `M δ` bounds the
right side under the shifted constraint `cons n − δκ + β∑Πx′ = 0`, that `(n, x′)` attains
`M 0`, and that the direction `e` satisfies `β∑Π(s′|s)e(s′) = κ`. Then
`M′(0) = β∑Π(s′|s)V_x(x′(s′), s′)e(s′)` (the promises move along `x′ + δe`). -/
theorem cr_core_dir {β κ m M0 n : ℝ} {P : S → S → ℝ} {ret V : ℝ → S → ℝ} {D N : S → Set ℝ}
    {s : S} {cons : ℝ → ℝ} {M : ℝ → ℝ} {x' e dV : S → ℝ} (hD : ∀ s', IsOpen (D s'))
    (hUB : ∀ᶠ δ in 𝓝 0, crUB β P ret V D N s (fun n => cons n - δ * κ) (M δ))
    (hatt : crAttains β P ret V D N s cons M0 n x') (hM0 : M 0 = M0)
    (he : β * ∑ s', P s s' * e s' = κ)
    (hdV : ∀ s', e s' ≠ 0 → HasDerivAt (fun y => V y s') (dV s') (x' s'))
    (hM : HasDerivAt M m 0) : m = β * ∑ s', P s s' * (dV s' * e s') := by
  obtain ⟨hn, hx', hc, hval⟩ := hatt
  have hin : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s', x' s' + δ * e s' ∈ D s' := by
    refine Filter.eventually_all.2 fun s' => ?_
    have hcont : Continuous fun δ : ℝ => x' s' + δ * e s' := by fun_prop
    have h0 : (fun δ : ℝ => x' s' + δ * e s') 0 ∈ D s' := by simpa using hx' s'
    exact hcont.continuousAt.preimage_mem_nhds ((hD s').mem_nhds h0)
  set f : ℝ → ℝ := fun δ => M δ - crObj β P ret V s n (fun s' => x' s' + δ * e s') with hf
  have hmin : IsLocalMin f 0 := by
    have hf0 : f 0 = 0 := by
      simp only [hf, zero_mul, add_zero, hM0]
      rw [← hval]
      simp [crObj]
    filter_upwards [hUB, hin] with δ hδ hδin
    rw [hf0]
    have hcons : cons n - δ * κ + β * ∑ s', P s s' * (x' s' + δ * e s') = 0 := by
      have e1 : β * ∑ s', P s s' * (x' s' + δ * e s') =
          β * ∑ s', P s s' * x' s' + δ * (β * ∑ s', P s s' * e s') := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun s' _ => by ring
      rw [e1, he]
      linear_combination hc
    have := hδ n hn _ hδin hcons
    simp only [hf]
    linarith
  have hterm : ∀ s' ∈ Finset.univ, HasDerivAt (fun δ => P s s' * V (x' s' + δ * e s') s')
      (P s s' * (dV s' * e s')) 0 := by
    intro s' _
    by_cases h0 : e s' = 0
    · simp only [h0, mul_zero, add_zero]
      exact hasDerivAt_const _ _
    · have hin' : HasDerivAt (fun δ : ℝ => x' s' + δ * e s') (e s') 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e s')).const_add (x' s')
      have hV' : HasDerivAt (fun y => V y s') (dV s') (x' s' + 0 * e s') := by
        simpa using hdV s' h0
      exact (hV'.comp (0 : ℝ) hin').const_mul (P s s')
  have hobj : HasDerivAt (fun δ => crObj β P ret V s n (fun s' => x' s' + δ * e s'))
      (β * ∑ s', P s s' * (dV s' * e s')) 0 := by
    have := (HasDerivAt.fun_sum hterm).const_mul β
    simpa [crObj] using this.const_add (ret n s)
  have hder := hmin.hasDerivAt_eq_zero (hM.sub hobj)
  linarith

/-- The core labour perturbation. If `M` bounds the right side under the constraint `cons`,
`(n, x′)` attains it, `ret(·, s)` and `cons` have derivatives `r′`, `k` at `n`, and
`V(·, s₁)` has derivative `d₁` at `x′(s₁)` with `βΠ(s₁|s) ≠ 0`, then `r′ − d₁k = 0` (perturb `n`
and compensate with the promise `x′(s₁)`). -/
theorem cr_core_n {β r' k d1 M n : ℝ} {P : S → S → ℝ} {ret V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {s s1 : S} {cons : ℝ → ℝ} {x' : S → ℝ} (hD : ∀ s', IsOpen (D s'))
    (hN : IsOpen (N s)) (hUB : crUB β P ret V D N s cons M)
    (hatt : crAttains β P ret V D N s cons M n x') (hP : β * P s s1 ≠ 0)
    (hr : HasDerivAt (fun m => ret m s) r' n) (hk : HasDerivAt cons k n)
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x' s1)) : r' - d1 * k = 0 := by
  classical
  obtain ⟨hn, hx', hc, hval⟩ := hatt
  set a : ℝ → ℝ := fun ε => -(cons (n + ε) - cons n) / (β * P s s1) with ha
  have hβ : β ≠ 0 := left_ne_zero_of_mul hP
  have hP' : P s s1 ≠ 0 := right_ne_zero_of_mul hP
  have hk0 : HasDerivAt (fun ε => cons (n + ε)) k 0 :=
    HasDerivAt.comp_const_add n 0 (by simpa using hk)
  have hadiff : HasDerivAt a (-k / (β * P s s1)) 0 := by
    have := ((hk0.sub_const (cons n)).neg).div_const (β * P s s1)
    simpa [ha] using this
  have ha0 : a 0 = 0 := by simp [ha]
  set xe : ℝ → S → ℝ := fun ε s' => x' s' + (if s' = s1 then a ε else 0) with hxe
  have hin : ∀ᶠ ε in 𝓝 (0 : ℝ), n + ε ∈ N s ∧ ∀ s', xe ε s' ∈ D s' := by
    refine Filter.Eventually.and ?_ (Filter.eventually_all.2 fun s' => ?_)
    · have hcont : Continuous fun ε : ℝ => n + ε := by fun_prop
      exact hcont.continuousAt.preimage_mem_nhds (hN.mem_nhds (by simpa using hn))
    · have hcont : ContinuousAt (fun ε => xe ε s') 0 := by
        simp only [hxe]
        by_cases h : s' = s1
        · simp only [h, ↓reduceIte]
          exact continuousAt_const.add hadiff.continuousAt
        · simp only [h, ↓reduceIte, add_zero]
          exact continuousAt_const
      have h0 : xe 0 s' ∈ D s' := by
        simp only [hxe, ha0, ite_self, add_zero]
        exact hx' s'
      exact hcont.preimage_mem_nhds ((hD s').mem_nhds h0)
  set f : ℝ → ℝ := fun ε => crObj β P ret V s (n + ε) (xe ε) with hf
  have hmax : IsLocalMax f 0 := by
    have hf0 : f 0 = M := by
      simp only [hf, hxe, ha0, ite_self, add_zero]
      exact hval
    filter_upwards [hin] with ε ⟨hnε, hxε⟩
    rw [hf0]
    refine hUB _ hnε _ hxε ?_
    have e1 : ∑ s', P s s' * xe ε s' = ∑ s', P s s' * x' s' + P s s1 * a ε := by
      simp only [hxe, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [e1, mul_add]
    have e2 : β * (P s s1 * a ε) = -(cons (n + ε) - cons n) := by
      simp only [ha]
      field_simp
    rw [e2]
    linear_combination hc
  have hterm : ∀ s' ∈ Finset.univ, HasDerivAt (fun ε => P s s' * V (xe ε s') s')
      (if s' = s1 then P s s1 * (d1 * (-k / (β * P s s1))) else 0) 0 := by
    intro s' _
    by_cases h : s' = s1
    · subst h
      simp only [hxe, ↓reduceIte]
      have hin' : HasDerivAt (fun ε => x' s' + a ε) (-k / (β * P s s')) 0 :=
        hadiff.const_add _
      have hd1' : HasDerivAt (fun y => V y s') d1 (x' s' + a 0) := by
        rw [ha0, add_zero]
        exact hd1
      exact (hd1'.comp (0 : ℝ) hin').const_mul (P s s')
    · simp only [hxe, h, ↓reduceIte, add_zero]
      exact hasDerivAt_const _ _
  have hobj : HasDerivAt f (r' + β * (P s s1 * (d1 * (-k / (β * P s s1))))) 0 := by
    have hsum := (HasDerivAt.fun_sum hterm).const_mul β
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    have hr0 : HasDerivAt (fun ε => ret (n + ε) s) r' 0 :=
      HasDerivAt.comp_const_add n 0 (f := fun m => ret m s) (by simpa using hr)
    exact hr0.add hsum
  have hder := hmax.hasDerivAt_eq_zero hobj
  have e3 : β * (P s s1 * (d1 * (-k / (β * P s s1)))) = -(d1 * k) := by
    field_simp
  linarith

/-- **(20.2.17), corrected** (LS, p. 862): for the continuation planner at `(x, s)`, if
`V(·, s)` has derivative `d` at `x` and `V(·, s₁)` has derivative `d₁` at the promise `x′(s₁)`
with `βΠ(s₁|s) ≠ 0`, then `d₁ = d`: `V_x(x′(s′), s′) = V_x(x, s)`. -/
theorem eq_20_2_17 {β x d d1 n : ℝ} {P : S → S → ℝ} {ret imp V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {s s1 : S} {x' : S → ℝ} (hD : ∀ s', IsOpen (D s'))
    (hV : crBellmanUB β P ret imp V D N)
    (hatt : crAttains β P ret V D N s (fun m => imp m s - x) (V x s) n x')
    (hP : β * P s s1 ≠ 0) (hd : HasDerivAt (fun y => V y s) d x)
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x' s1)) : d1 = d := by
  classical
  have hβ : β ≠ 0 := left_ne_zero_of_mul hP
  have hP' : P s s1 ≠ 0 := right_ne_zero_of_mul hP
  set e : S → ℝ := fun s' => if s' = s1 then 1 / (β * P s s1) else 0 with he
  have hκ : β * ∑ s', P s s' * e s' = 1 := by
    simp only [he, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp
  have hUB : ∀ᶠ δ in 𝓝 (0 : ℝ), crUB β P ret V D N s (fun m => (imp m s - x) - δ * 1)
      (V (x + δ) s) := by
    refine Filter.Eventually.of_forall fun δ => ?_
    have h := hV s (x + δ)
    have e1 : (fun m => imp m s - (x + δ)) = fun m => (imp m s - x) - δ * 1 := by
      funext m; ring
    rwa [e1] at h
  have hM : HasDerivAt (fun δ => V (x + δ) s) d 0 :=
    HasDerivAt.comp_const_add x 0 (f := fun y => V y s) (by simpa using hd)
  have hdV : ∀ s', e s' ≠ 0 → HasDerivAt (fun y => V y s') ((fun s'' => if s'' = s1 then d1
      else 0) s') (x' s') := by
    intro s' hs'
    by_cases h : s' = s1
    · subst h; simpa using hd1
    · exact absurd (by simp [he, h]) hs'
  have := cr_core_dir hD hUB hatt (by simp) hκ hdV hM
  rw [this]
  simp only [he, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  field_simp

/-- **(20.2.15), corrected** (LS, p. 862): with `Φ₁ = −V_x(x, s)` (the multiplier of the
convention of (20.2.16), see `eq_20_2_16`), the first-order condition for the promise
`x′(s′)` is `βΠ(s′|s)V_x(x′(s′), s′) + βΠ(s′|s)Φ₁ = 0`; the book prints `− βΠΦ₁`. -/
theorem eq_20_2_15 {β x d d1 n : ℝ} {P : S → S → ℝ} {ret imp V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {s s1 : S} {x' : S → ℝ} (hD : ∀ s', IsOpen (D s'))
    (hV : crBellmanUB β P ret imp V D N)
    (hatt : crAttains β P ret V D N s (fun m => imp m s - x) (V x s) n x')
    (hP : β * P s s1 ≠ 0) (hd : HasDerivAt (fun y => V y s) d x)
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x' s1)) :
    β * P s s1 * d1 + β * P s s1 * (-d) = 0 := by
  classical
  rw [eq_20_2_17 hD hV hatt hP hd hd1]
  ring

/-- LS, p. 862: the labour first-order condition in abstract form. At an optimum `(n, x′)` of
the continuation problem at `(x, s)`, with `r′ = ∂ret/∂n` and `h′ = ∂imp/∂n`, and
`Φ₁ = −V_x(x′(s₁), s₁)` for a state with `βΠ(s₁|s) ≠ 0`: `r′ + Φ₁h′ = 0`. -/
theorem cr_foc_n {β x r' h' d1 n : ℝ} {P : S → S → ℝ} {ret imp V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {s s1 : S} {x' : S → ℝ} (hD : ∀ s', IsOpen (D s')) (hN : IsOpen (N s))
    (hV : crBellmanUB β P ret imp V D N)
    (hatt : crAttains β P ret V D N s (fun m => imp m s - x) (V x s) n x')
    (hP : β * P s s1 ≠ 0) (hr : HasDerivAt (fun m => ret m s) r' n)
    (hh : HasDerivAt (fun m => imp m s) h' n)
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x' s1)) : r' + (-d1) * h' = 0 := by
  classical
  have := cr_core_n hD hN (hV s x) hatt hP hr (hh.sub_const x) hd1
  linarith

/-- The chain rule for the period return: if `u` has Fréchet derivative `(a, b) ↦ u_c a + u_ℓ b`
at `(n − g, 1 − n)`, then `n ↦ u(n − g, 1 − n)` has derivative `u_c − u_ℓ` at `n`. -/
theorem cr_deriv_ret {u : ℝ × ℝ → ℝ} {uc ul g n : ℝ}
    (hu : HasFDerivAt u (uc • ContinuousLinearMap.fst ℝ ℝ ℝ + ul • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (n - g, 1 - n)) :
    HasDerivAt (fun m => u (m - g, 1 - m)) (uc - ul) n := by
  have hp : HasDerivAt (fun m : ℝ => (m - g, 1 - m)) ((1 : ℝ), (-1 : ℝ)) n := by
    have h1 : HasDerivAt (fun m : ℝ => m - g) 1 n := (hasDerivAt_id n).sub_const g
    have h2 : HasDerivAt (fun m : ℝ => 1 - m) (-1) n := by
      simpa using (hasDerivAt_id n).const_sub 1
    exact h1.prodMk h2
  refine (hu.comp_hasDerivAt n hp).congr_deriv ?_
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- The chain rule for the implementability term: if `U_c` and `U_ℓ` (the marginal utilities as
functions of `(c, ℓ)`) have derivatives `(u_cc, u_cℓ)` and `(u_ℓc, u_ℓℓ)` at `(n − g, 1 − n)`,
with values `u_c`, `u_ℓ`, then `n ↦ U_c(n − g)·(n − g) − U_ℓ·n` has derivative
`(u_c − u_ℓ) + n(u_ℓℓ − u_ℓc) + (n − g)(u_cc − u_cℓ)`. -/
theorem cr_deriv_imp {Uc Ul : ℝ × ℝ → ℝ} {ucc ucl ulc ull g n : ℝ}
    (hc : HasFDerivAt Uc (ucc • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ucl • ContinuousLinearMap.snd ℝ ℝ ℝ) (n - g, 1 - n))
    (hl : HasFDerivAt Ul (ulc • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ull • ContinuousLinearMap.snd ℝ ℝ ℝ) (n - g, 1 - n)) :
    HasDerivAt (fun m => Uc (m - g, 1 - m) * (m - g) - Ul (m - g, 1 - m) * m)
      ((Uc (n - g, 1 - n) - Ul (n - g, 1 - n)) + n * (ull - ulc) + (n - g) * (ucc - ucl)) n := by
  have hp : HasDerivAt (fun m : ℝ => (m - g, 1 - m)) ((1 : ℝ), (-1 : ℝ)) n := by
    have h1 : HasDerivAt (fun m : ℝ => m - g) 1 n := (hasDerivAt_id n).sub_const g
    have h2 : HasDerivAt (fun m : ℝ => 1 - m) (-1) n := by
      simpa using (hasDerivAt_id n).const_sub 1
    exact h1.prodMk h2
  have hC : HasDerivAt (fun m => Uc (m - g, 1 - m)) (ucc - ucl) n := by
    refine (hc.comp_hasDerivAt n hp).congr_deriv ?_
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hL : HasDerivAt (fun m => Ul (m - g, 1 - m)) (ulc - ull) n := by
    refine (hl.comp_hasDerivAt n hp).congr_deriv ?_
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have h1 : HasDerivAt (fun m : ℝ => m - g) 1 n := (hasDerivAt_id n).sub_const g
  refine ((hC.mul h1).sub (hL.mul (hasDerivAt_id n))).congr_deriv ?_
  simp only [id]
  ring

/-- **(20.2.16)** (LS, p. 862): at an optimum of the continuation problem, with a differentiable
`u` and marginal utilities, and `Φ₁ = −V_x(x′(s₁), s₁)` (`= −V_x(x, s)` by `eq_20_2_17`),
`(1 + Φ₁)(u_c − u_ℓ) + Φ₁[n(u_ℓℓ − u_ℓc) + (n − g(s))(u_cc − u_cℓ)] = 0`. -/
theorem eq_20_2_16 {β x d1 n ucc ucl ulc ull : ℝ} {P : S → S → ℝ}
    {g : S → ℝ} {u Uc Ul : ℝ × ℝ → ℝ} {V : ℝ → S → ℝ} {D N : S → Set ℝ} {s s1 : S}
    {x' : S → ℝ} (hD : ∀ s', IsOpen (D s')) (hN : IsOpen (N s))
    (hV : crBellmanUB β P (fun m s => u (m - g s, 1 - m))
      (fun m s => Uc (m - g s, 1 - m) * (m - g s) - Ul (m - g s, 1 - m) * m) V D N)
    (hatt : crAttains β P (fun m s => u (m - g s, 1 - m)) V D N s
      (fun m => Uc (m - g s, 1 - m) * (m - g s) - Ul (m - g s, 1 - m) * m - x) (V x s) n x')
    (hP : β * P s s1 ≠ 0)
    (hu : HasFDerivAt u (Uc (n - g s, 1 - n) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Ul (n - g s, 1 - n) • ContinuousLinearMap.snd ℝ ℝ ℝ) (n - g s, 1 - n))
    (hc : HasFDerivAt Uc (ucc • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ucl • ContinuousLinearMap.snd ℝ ℝ ℝ) (n - g s, 1 - n))
    (hl : HasFDerivAt Ul (ulc • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ull • ContinuousLinearMap.snd ℝ ℝ ℝ) (n - g s, 1 - n))
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x' s1)) :
    (1 + -d1) * (Uc (n - g s, 1 - n) - Ul (n - g s, 1 - n)) +
      -d1 * (n * (ull - ulc) + (n - g s) * (ucc - ucl)) = 0 := by
  classical
  have h := cr_foc_n hD hN hV hatt hP (cr_deriv_ret hu) (cr_deriv_imp hc hl) hd1
  linear_combination h

/-- LS, p. 862: two promises of an optimum have the same marginal value. If `M` bounds the right
side under the constraint `cons`, `(n, x′)` attains `M`, and `s₁ ≠ s₂` both have `βΠ(sᵢ|s) ≠ 0`,
then `V_x(x′(s₁), s₁) = V_x(x′(s₂), s₂)` (shift `x′(s₁)` up and `x′(s₂)` down). This holds for
the time-0 planner and for every continuation planner. -/
theorem cr_foc_pair {β M n d1 d2 : ℝ} {P : S → S → ℝ} {ret V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {s s1 s2 : S} {cons : ℝ → ℝ} {x' : S → ℝ} (hD : ∀ s', IsOpen (D s'))
    (hUB : crUB β P ret V D N s cons M) (hatt : crAttains β P ret V D N s cons M n x')
    (h12 : s1 ≠ s2) (hP1 : β * P s s1 ≠ 0) (hP2 : β * P s s2 ≠ 0)
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x' s1))
    (hd2 : HasDerivAt (fun y => V y s2) d2 (x' s2)) : d1 = d2 := by
  classical
  have hβ : β ≠ 0 := left_ne_zero_of_mul hP1
  have hP1' : P s s1 ≠ 0 := right_ne_zero_of_mul hP1
  have hP2' : P s s2 ≠ 0 := right_ne_zero_of_mul hP2
  set e : S → ℝ := fun s' => (if s' = s1 then 1 / (β * P s s1) else 0) -
    (if s' = s2 then 1 / (β * P s s2) else 0) with he
  have hκ : β * ∑ s', P s s' * e s' = 0 := by
    simp only [he, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    field_simp
    ring
  have hUB' : ∀ᶠ δ in 𝓝 (0 : ℝ), crUB β P ret V D N s (fun m => cons m - δ * 0)
      ((fun _ => M) δ) := by
    refine Filter.Eventually.of_forall fun δ => ?_
    simpa using hUB
  set dV : S → ℝ := fun s' => if s' = s1 then d1 else d2 with hdVdef
  have hdV : ∀ s', e s' ≠ 0 → HasDerivAt (fun y => V y s') (dV s') (x' s') := by
    intro s' hs'
    by_cases h1 : s' = s1
    · subst h1; simpa [hdVdef] using hd1
    · by_cases h2 : s' = s2
      · subst h2; simpa [hdVdef, h1] using hd2
      · exact absurd (by simp [he, h1, h2]) hs'
  have := cr_core_dir hD hUB' hatt rfl hκ hdV (hasDerivAt_const (0 : ℝ) M)
  have e2 : ∀ s', P s s' * (dV s' * e s') = (if s' = s1 then P s s1 * d1 / (β * P s s1) else 0)
      - (if s' = s2 then P s s2 * d2 / (β * P s s2) else 0) := by
    intro s'
    by_cases h1 : s' = s1
    · subst h1; simp [hdVdef, he, h12]; ring
    · by_cases h2 : s' = s2
      · subst h2; simp [hdVdef, he, h1]; ring
      · simp [hdVdef, he, h1, h2]
  simp only [e2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
  have hb1 : β * (P s s1 * d1 / (β * P s s1)) = d1 := by field_simp
  have hb2 : β * (P s s2 * d2 / (β * P s s2)) = d2 := by field_simp
  rw [mul_sub, hb1, hb2] at this
  linarith

/-- **(20.2.18), corrected** (LS, p. 862): the time-0 planner at `(b₀, s₀)` solves
(20.2.12)–(20.2.13), i.e. its constraint is `cons n = imp n s₀ − U_c(n)b₀`. All its promises
with positive probability have the same marginal value, `V_x(x′(s₁), s₁) = −Φ₀` with
`Φ₀ = −V_x(x′(s₁′), s₁′)` for any one of them; the book prints `+Φ₀`. -/
theorem eq_20_2_18 {β b0 n d1 d2 : ℝ} {P : S → S → ℝ} {ret imp V W : ℝ → S → ℝ}
    {ucf : ℝ → S → ℝ} {D N : S → Set ℝ} {s0 s1 s1' : S} {x' : S → ℝ}
    (hD : ∀ s', IsOpen (D s'))
    (hW : crUB β P ret V D N s0 (fun m => imp m s0 - ucf m s0 * b0) (W b0 s0))
    (hatt : crAttains β P ret V D N s0 (fun m => imp m s0 - ucf m s0 * b0) (W b0 s0) n x')
    (hP1 : β * P s0 s1 ≠ 0) (hP2 : β * P s0 s1' ≠ 0)
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x' s1))
    (hd2 : HasDerivAt (fun y => V y s1') d2 (x' s1')) : d1 = -(-d2) := by
  classical
  rw [neg_neg]
  by_cases h : s1 = s1'
  · subst h
    exact hd1.unique hd2
  · exact cr_foc_pair hD hW hatt h hP1 hP2 hd1 hd2

/-- **(20.2.19)** (LS, p. 862): the time-0 labour condition. With `U_c(n) = U_c(n − g₀, 1 − n)`
and `Φ₀ = −V_x(x′(s₁), s₁)`, `(1 + Φ₀)(u_c − u_ℓ) + Φ₀[n₀(u_ℓℓ − u_ℓc) + (n₀ − g₀)(u_cc − u_cℓ)]
− Φ₀(u_cc − u_cℓ)b₀ = 0`. -/
theorem eq_20_2_19 {β b0 d1 n ucc ucl ulc ull : ℝ} {P : S → S → ℝ}
    {g : S → ℝ} {u Uc Ul : ℝ × ℝ → ℝ} {V W : ℝ → S → ℝ} {D N : S → Set ℝ} {s0 s1 : S}
    {x' : S → ℝ} (hD : ∀ s', IsOpen (D s')) (hN : IsOpen (N s0))
    (hW : crUB β P (fun m s => u (m - g s, 1 - m)) V D N s0
      (fun m => Uc (m - g s0, 1 - m) * (m - g s0) - Ul (m - g s0, 1 - m) * m -
        Uc (m - g s0, 1 - m) * b0) (W b0 s0))
    (hatt : crAttains β P (fun m s => u (m - g s, 1 - m)) V D N s0
      (fun m => Uc (m - g s0, 1 - m) * (m - g s0) - Ul (m - g s0, 1 - m) * m -
        Uc (m - g s0, 1 - m) * b0) (W b0 s0) n x')
    (hP : β * P s0 s1 ≠ 0)
    (hu : HasFDerivAt u (Uc (n - g s0, 1 - n) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Ul (n - g s0, 1 - n) • ContinuousLinearMap.snd ℝ ℝ ℝ) (n - g s0, 1 - n))
    (hc : HasFDerivAt Uc (ucc • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ucl • ContinuousLinearMap.snd ℝ ℝ ℝ) (n - g s0, 1 - n))
    (hl : HasFDerivAt Ul (ulc • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ull • ContinuousLinearMap.snd ℝ ℝ ℝ) (n - g s0, 1 - n))
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x' s1)) :
    (1 + -d1) * (Uc (n - g s0, 1 - n) - Ul (n - g s0, 1 - n)) +
      -d1 * (n * (ull - ulc) + (n - g s0) * (ucc - ucl)) - -d1 * (ucc - ucl) * b0 = 0 := by
  classical
  have hp : HasDerivAt (fun m : ℝ => (m - g s0, 1 - m)) ((1 : ℝ), (-1 : ℝ)) n := by
    have h1 : HasDerivAt (fun m : ℝ => m - g s0) 1 n := (hasDerivAt_id n).sub_const _
    have h2 : HasDerivAt (fun m : ℝ => 1 - m) (-1) n := by
      simpa using (hasDerivAt_id n).const_sub 1
    exact h1.prodMk h2
  have hC : HasDerivAt (fun m => Uc (m - g s0, 1 - m)) (ucc - ucl) n := by
    refine (hc.comp_hasDerivAt n hp).congr_deriv ?_
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hk := (cr_deriv_imp hc hl).sub (hC.mul_const b0)
  have := cr_core_n hD hN hW hatt hP (cr_deriv_ret hu) hk hd1
  linear_combination this

/-- **(20.2.20)** (LS, p. 863): along a Ramsey plan `V_x(xₜ, sₜ) = −Φ₀` for all `t ≥ 1`, where
`Φ₀ = −V_x(x₁, s₁)` is the time-0 multiplier of `eq_20_2_18`; in particular `Φ₁ = Φ₀` at every
continuation date. The plan: `(nₜ, x′ₜ)` attains the continuation optimum at `(xₜ, sₜ)` for
`t ≥ 1`, `xₜ₊₁ = x′ₜ(sₜ₊₁)`, every transition has `βΠ(sₜ₊₁|sₜ) ≠ 0`, and `V(·, sₜ)` is
differentiable at `xₜ`. -/
theorem eq_20_2_20 {β : ℝ} {P : S → S → ℝ} {ret imp V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {s : ℕ → S} {x n : ℕ → ℝ} {xn : ℕ → S → ℝ} (hD : ∀ s', IsOpen (D s'))
    (hV : crBellmanUB β P ret imp V D N)
    (hatt : ∀ t, 1 ≤ t →
      crAttains β P ret V D N (s t) (fun m => imp m (s t) - x t) (V (x t) (s t)) (n t) (xn t))
    (hx : ∀ t, x (t + 1) = xn t (s (t + 1))) (hP : ∀ t, β * P (s t) (s (t + 1)) ≠ 0)
    (hdiff : ∀ t, 1 ≤ t → DifferentiableAt ℝ (fun y => V y (s t)) (x t)) :
    ∀ t, 1 ≤ t → deriv (fun y => V y (s t)) (x t) = -(-deriv (fun y => V y (s 1)) (x 1)) := by
  classical
  intro t ht
  rw [neg_neg]
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [← ih, hx t]
    have h1 := (hdiff (t + 1) (by omega)).hasDerivAt
    rw [hx t] at h1
    exact eq_20_2_17 hD hV (hatt t ht) (hP t) (hdiff t ht).hasDerivAt h1

/-- LS, p. 863, state-variable degeneracy: under the hypotheses of `eq_20_2_20`, if `V_x(·, s)`
is injective on `D(s)` for each `s` and the promises lie in `D`, then for `t, t′ ≥ 1`,
`sₜ = sₜ′` implies `xₜ = xₜ′`: `xₜ` is a time-invariant function of `sₜ`. -/
theorem cr_degenerate {β : ℝ} {P : S → S → ℝ} {ret imp V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {s : ℕ → S} {x n : ℕ → ℝ} {xn : ℕ → S → ℝ} (hD : ∀ s', IsOpen (D s'))
    (hV : crBellmanUB β P ret imp V D N)
    (hatt : ∀ t, 1 ≤ t →
      crAttains β P ret V D N (s t) (fun m => imp m (s t) - x t) (V (x t) (s t)) (n t) (xn t))
    (hx : ∀ t, x (t + 1) = xn t (s (t + 1))) (hP : ∀ t, β * P (s t) (s (t + 1)) ≠ 0)
    (hdiff : ∀ t, 1 ≤ t → DifferentiableAt ℝ (fun y => V y (s t)) (x t))
    (hinj : ∀ s', Set.InjOn (deriv fun y => V y s') (D s')) (hxD : ∀ t, 1 ≤ t → x t ∈ D (s t))
    {t t' : ℕ} (ht : 1 ≤ t) (ht' : 1 ≤ t') (hs : s t = s t') : x t = x t' := by
  classical
  have h := eq_20_2_20 hD hV hatt hx hP hdiff
  have e1 := h t ht
  have e2 := h t' ht'
  rw [hs] at e1
  have hD' := hxD t ht
  rw [hs] at hD'
  exact hinj (s t') hD' (hxD t' ht') (e1.trans e2.symm)

/-- LS, p. 863: strict concavity of `V(·, s)` on a convex `D(s)` (with differentiability) makes
`V_x(·, s)` injective there, as `cr_degenerate` needs. -/
theorem cr_strictConcave_injOn {f : ℝ → ℝ} {A : Set ℝ} (hf : StrictConcaveOn ℝ A f)
    (hd : ∀ y ∈ A, DifferentiableAt ℝ f y) : Set.InjOn (deriv f) A :=
  (hf.strictAntiOn_deriv hd).injOn

/-- LS, p. 863: "When `V` is concave in `x`" is not enough for degeneracy: the concave function
`V(x) = −Φx` has `V_x = −Φ` at every `x`, so `V_x(xₜ, sₜ) = −Φ₀` does not pin down `xₜ`. -/
theorem cr_concave_not_injective (Φ : ℝ) :
    ConcaveOn ℝ Set.univ (fun y : ℝ => -Φ * y) ∧ deriv (fun y : ℝ => -Φ * y) 0 = -Φ ∧
      deriv (fun y : ℝ => -Φ * y) 1 = -Φ ∧ (0 : ℝ) ≠ 1 := by
  refine ⟨(LinearMap.mulLeft ℝ (-Φ)).concaveOn convex_univ, ?_, ?_, zero_ne_one⟩ <;>
  · rw [deriv_const_mul_field']
    simp

/-- The expected discounted utility of the first `T` periods along the plan generated by the
policy functions (20.2.11) `n = f(x, s)`, `x′(s′) = h(s′; x, s)`. -/
noncomputable def crPlanU (β : ℝ) (P : S → S → ℝ) (ret : ℝ → S → ℝ) (f : ℝ → S → ℝ)
    (h : S → ℝ → S → ℝ) : ℕ → ℝ → S → ℝ
  | 0 => fun _ _ => 0
  | T + 1 => fun x s => ret (f x s) s + β * ∑ s', P s s' * crPlanU β P ret f h T (h s' x s) s'

/-- The expected continuation value `E V(x_T, s_T)` after `T` periods along the plan. -/
noncomputable def crPlanTail (P : S → S → ℝ) (V : ℝ → S → ℝ) (h : S → ℝ → S → ℝ) :
    ℕ → ℝ → S → ℝ
  | 0 => V
  | T + 1 => fun x s => ∑ s', P s s' * crPlanTail P V h T (h s' x s) s'

/-- LS, p. 862, Remark: if the policy functions attain the Bellman equation on a set `R` of
states that the plan does not leave, then for every horizon `T`,
`V(x, s) = E∑_{t<T} βᵗu(cₜ, ℓₜ) + β^T E V(x_T, s_T)`. -/
theorem cr_value_along_plan {β : ℝ} {P : S → S → ℝ} {ret V f : ℝ → S → ℝ} {h : S → ℝ → S → ℝ}
    {R : ℝ → S → Prop}
    (hB : ∀ x s, R x s → V x s = ret (f x s) s + β * ∑ s', P s s' * V (h s' x s) s')
    (hR : ∀ x s, R x s → ∀ s', R (h s' x s) s') (T : ℕ) :
    ∀ x s, R x s → V x s = crPlanU β P ret f h T x s + β ^ T * crPlanTail P V h T x s := by
  induction T with
  | zero => intro x s _; simp [crPlanU, crPlanTail]
  | succ T ih =>
    intro x s hxs
    rw [hB x s hxs]
    have e : ∀ s', V (h s' x s) s' = crPlanU β P ret f h T (h s' x s) s' +
        β ^ T * crPlanTail P V h T (h s' x s) s' := fun s' => ih _ _ (hR x s hxs s')
    simp only [e]
    have e2 : ∑ i, P s i * (crPlanU β P ret f h T (h i x s) i +
        β ^ T * crPlanTail P V h T (h i x s) i) = ∑ i, P s i * crPlanU β P ret f h T (h i x s) i +
          β ^ T * ∑ i, P s i * crPlanTail P V h T (h i x s) i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2]
    simp only [crPlanU, crPlanTail]
    ring

/-- LS, p. 862, Remark: with a stochastic matrix `Π`, `0 ≤ β < 1` and `|V| ≤ B` on `R`, the
`T`-period expected discounted utility along the plan converges to `V(x, s)`: the value of the
continuation Ramsey plan is `E∑ βᵗu(cₜ, ℓₜ)` along the plan. -/
theorem cr_remark_value {β B : ℝ} {P : S → S → ℝ} {ret V f : ℝ → S → ℝ} {h : S → ℝ → S → ℝ}
    {R : ℝ → S → Prop} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hP0 : ∀ s s', 0 ≤ P s s')
    (hP1 : ∀ s, ∑ s', P s s' = 1)
    (hB : ∀ x s, R x s → V x s = ret (f x s) s + β * ∑ s', P s s' * V (h s' x s) s')
    (hR : ∀ x s, R x s → ∀ s', R (h s' x s) s') (hbd : ∀ x s, R x s → |V x s| ≤ B) {x : ℝ}
    {s : S} (hxs : R x s) :
    Tendsto (fun T => crPlanU β P ret f h T x s) atTop (𝓝 (V x s)) := by
  have htail : ∀ T, ∀ x s, R x s → |crPlanTail P V h T x s| ≤ B := by
    intro T
    induction T with
    | zero => exact hbd
    | succ T ih =>
      intro x s hxs
      calc |∑ s', P s s' * crPlanTail P V h T (h s' x s) s'|
          ≤ ∑ s', |P s s' * crPlanTail P V h T (h s' x s) s'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s', P s s' * B := Finset.sum_le_sum fun s' _ => by
            rw [abs_mul, abs_of_nonneg (hP0 s s')]
            exact mul_le_mul_of_nonneg_left (ih _ _ (hR x s hxs s')) (hP0 s s')
        _ = B := by rw [← Finset.sum_mul, hP1, one_mul]
  have hpow : Tendsto (fun T : ℕ => β ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
  have hrem : Tendsto (fun T => β ^ T * crPlanTail P V h T x s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun T : ℕ => β ^ T * B) atTop (𝓝 0) := by
      simpa using hpow.mul_const B
    refine squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_) hlim
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hβ0 T)]
    exact mul_le_mul_of_nonneg_left (htail T x s hxs) (pow_nonneg hβ0 T)
  have e : (fun T => crPlanU β P ret f h T x s) =
      fun T => V x s - β ^ T * crPlanTail P V h T x s := by
    funext T
    rw [cr_value_along_plan hB hR T x s hxs]
    ring
  rw [e]
  simpa using (tendsto_const_nhds (x := V x s)).sub hrem

end LS.RamseyRevisited

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A closed-form continuation Ramsey problem (LS §20.2.4–§20.2.7, pp. 860–863)

Ljungqvist and Sargent (LS) assume that the continuation value function `V(x, s)` of (20.2.9)
exists and is concave and differentiable in `x`. This module gives an instance in which all of
this is proved, so the hypotheses of `LSRamseyRevisited.ContinuationRamsey` are not vacuous, and
in which the sign of the envelope condition can be read off.

Preferences are quasi-linear, `u(c, ℓ) = c − (1 − ℓ)²/2`. Then `u(n − g, 1 − n) = n − g − n²/2`,
`u_c = 1`, `u_ℓ = n`, and the implementability term is `n − n² − g` (`qi_primitives`). Let
`G = (I − βΠ)⁻¹g` be the expected present value of purchases (`qi_G_exists`, from
`LS.OptimalTaxation.eq_16_12_14`). With `φ(r) = (1 + √(1 − 4r))/4 + r/2`, the function
`V(x, s) = φ((1 − β)(x + G(s)))/(1 − β) − G(s)` on `D(s) = {x : (1 − β)(x + G(s)) < 1/4}`:

* satisfies the continuation Bellman equation (20.2.9)–(20.2.10) (`qi_bellmanUB`,
  `qi_attains`). The upper bound uses a tangent-line inequality for `φ` (`qi_phi_ge`,
  `qi_phi_tangent`). The policy is `n = (1 + q)/2` with `q = √(1 − 4(1 − β)(x + G(s)))`, and
  `x′(s′) = x + G(s) − G(s′)`, which is (20.2.11);
* is differentiable, with `V_x(x, s) = 1/2 − 1/(2q)` (`qi_hasDerivAt`). `V_x` is strictly
  decreasing, hence injective (`qi_deriv_injOn`). The multiplier `Φ = 1/(2q) − 1/2` solves
  (20.2.16) at the optimal `n` (`qi_eq_20_2_16`), and `V_x = −Φ` (`qi_envelope`);
* has the time-0 problem equal to the continuation problem at `x = b₀`, since `u_c = 1`: this
  is special case (b) (`qi_time0`). The plan keeps `x + G(s)` constant, so `xₜ` is an exact
  function of `sₜ` (`qi_degenerate`). `V` is the expected discounted utility along the plan
  (`qi_remark`).

**The printed sign is wrong** (`qi_printed_sign_false`). In the one-state case with `β = 1/2`,
`g = 0` and `x = 3/8`, the only multiplier satisfying (20.2.16) is `Φ = 1/2`. The value function
has `V_x = −1/2`, so `V_x = +Φ₁` in (20.2.15) and (20.2.17) fails.
-/

namespace LS.RamseyRevisited

open Filter Topology

variable {S : Type*} [Fintype S]

/-- `φ(r) = (1 + √(1 − 4r))/4 + r/2`: the largest one-period utility `n − n²/2` at revenue
`n − n² = r` (for `r ≤ 1/4`). -/
noncomputable def qiPhi (r : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * r)) / 4 + r / 2

/-- The closed-form continuation value `V(x, s) = φ((1 − β)(x + G(s)))/(1 − β) − G(s)`. -/
noncomputable def qiV (β : ℝ) (G : S → ℝ) (x : ℝ) (s : S) : ℝ :=
  qiPhi ((1 - β) * (x + G s)) / (1 - β) - G s

/-- The period return `u(n − g(s), 1 − n) = n − g(s) − n²/2`. -/
noncomputable def qiRet (g : S → ℝ) (n : ℝ) (s : S) : ℝ := n - g s - n ^ 2 / 2

/-- The implementability term `u_c(n − g) − u_ℓn = n − n² − g(s)`. -/
def qiImp (g : S → ℝ) (n : ℝ) (s : S) : ℝ := n - n ^ 2 - g s

/-- The domain `D(s) = {x : (1 − β)(x + G(s)) < 1/4}` of promised values. -/
def qiD (β : ℝ) (G : S → ℝ) (s : S) : Set ℝ := {x | (1 - β) * (x + G s) < 1 / 4}

/-- The optimal labour supply `(1 + √(1 − 4(1 − β)(x + G(s))))/2` at `(x, s)`. -/
noncomputable def qiN (β : ℝ) (G : S → ℝ) (x : ℝ) (s : S) : ℝ :=
  (1 + Real.sqrt (1 - 4 * ((1 - β) * (x + G s)))) / 2

/-- The optimal promises `x′(s′) = x + G(s) − G(s′)`. -/
def qiX (G : S → ℝ) (x : ℝ) (s s' : S) : ℝ := x + G s - G s'

omit [Fintype S] in
/-- LS, (20.2.9)–(20.2.10) primitives: with `u(c, ℓ) = c − (1 − ℓ)²/2`, `u_c = 1` and
`u_ℓ = 1 − ℓ`, the return is `u(n − g, 1 − n)` and the implementability term is
`u_c(n − g) − u_ℓn`. -/
theorem qi_primitives (g : S → ℝ) (n : ℝ) (s : S) :
    qiRet g n s = (n - g s) - (1 - (1 - n)) ^ 2 / 2 ∧
      qiImp g n s = 1 * (n - g s) - (1 - (1 - n)) * n := by
  constructor <;> · simp only [qiRet, qiImp]; ring

/-- LS, (16.12.13)–(16.12.14), reused: for a stochastic matrix and `0 ≤ β < 1` the expected
present value of purchases `G = g + βΠG` exists. -/
theorem qi_G_exists {β : ℝ} {P : S → S → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1) (g : S → ℝ) :
    ∃ G : S → ℝ, ∀ s, G s = g s + β * ∑ s', P s s' * G s' := by
  classical
  refine ⟨(1 - β • Matrix.of P)⁻¹.mulVec g, fun s => ?_⟩
  have h := (LS.OptimalTaxation.eq_16_12_14 (Pm := Matrix.of P) hβ0 hβ1 (fun i j => hP0 i j)
    (fun i => hP1 i) g ((1 - β • Matrix.of P)⁻¹.mulVec g)).2 rfl
  have hs := congrFun h s
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hs
  rw [Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  rw [← hs]
  congr 1
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-- `n − n²/2 ≤ φ(n − n²)` for every `n`. -/
theorem qi_phi_ge (n : ℝ) : n - n ^ 2 / 2 ≤ qiPhi (n - n ^ 2) := by
  unfold qiPhi
  have e : 1 - 4 * (n - n ^ 2) = (2 * n - 1) ^ 2 := by ring
  rw [e, Real.sqrt_sq_eq_abs]
  have := le_abs_self (2 * n - 1)
  linarith

/-- The tangent-line inequality for the concave `φ`: for `r₀ < 1/4` and `r ≤ 1/4`,
`φ(r) ≤ φ(r₀) + φ′(r₀)(r − r₀)` with `φ′(r₀) = 1/2 − 1/(2√(1 − 4r₀))`. -/
theorem qi_phi_tangent {r0 r : ℝ} (h0 : r0 < 1 / 4) (h : r ≤ 1 / 4) :
    qiPhi r ≤ qiPhi r0 + (1 / 2 - 1 / (2 * Real.sqrt (1 - 4 * r0))) * (r - r0) := by
  unfold qiPhi
  have ha : 0 ≤ 1 - 4 * r := by linarith
  have ha0 : 0 < 1 - 4 * r0 := by linarith
  set p := Real.sqrt (1 - 4 * r) with hp
  set q := Real.sqrt (1 - 4 * r0) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 ha0
  have hp2 : p ^ 2 = 1 - 4 * r := Real.sq_sqrt ha
  have hq2 : q ^ 2 = 1 - 4 * r0 := Real.sq_sqrt ha0.le
  set w := (r - r0) / (2 * q) with hw
  have hw2 : w * (2 * q) = r - r0 := by rw [hw]; field_simp
  have e : (1 / 2 - 1 / (2 * q)) * (r - r0) = (r - r0) / 2 - w := by
    rw [hw]; field_simp
  rw [e]
  have k : 2 * q * p ≤ (1 - 4 * r) + (1 - 4 * r0) := by
    nlinarith [sq_nonneg (p - q)]
  have h3 : q * (p / 4) ≤ q * (q / 4 - w) := by nlinarith
  have h4 : p / 4 ≤ q / 4 - w := le_of_mul_le_mul_left h3 hq0
  linarith

/-- **(20.2.9)–(20.2.10)**, upper bound (LS, p. 860): the closed-form `V` bounds the right side
of the continuation Bellman equation over every feasible choice. -/
theorem qi_bellmanUB {β : ℝ} {P : S → S → ℝ} {g G : S → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    (hG : ∀ s, G s = g s + β * ∑ s', P s s' * G s') :
    crBellmanUB β P (qiRet g) (qiImp g) (qiV β G) (qiD β G) (fun _ => Set.univ) := by
  intro s x n _ x' hx' hcons
  simp only [qiImp] at hcons
  set y' : S → ℝ := fun s' => x' s' + G s' with hy'
  set y := x + G s with hydef
  have hsum : ∑ s', P s s' * y' s' = ∑ s', P s s' * x' s' + ∑ s', P s s' * G s' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s' _ => by rw [hy']; ring
  have hy : y = (n - n ^ 2) + β * ∑ s', P s s' * y' s' := by
    rw [hsum, hydef, hG s]
    linear_combination (-1 : ℝ) * hcons
  have hr' : ∀ s', (1 - β) * y' s' < 1 / 4 := fun s' => hx' s'
  have hb1 : 0 < 1 - β := by linarith
  have hnn : n - n ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * n - 1)]
  obtain ⟨s1, hs1⟩ : ∃ s1, 0 < P s s1 := by
    by_contra hcon
    push Not at hcon
    have : ∑ s', P s s' ≤ 0 := Finset.sum_nonpos fun s' _ => hcon s'
    linarith [hP1 s]
  have hlt : ∑ s', P s s' * ((1 - β) * y' s') < ∑ s', P s s' * (1 / 4) :=
    Finset.sum_lt_sum (fun s' _ => mul_le_mul_of_nonneg_left (hr' s').le (hP0 s s'))
      ⟨s1, Finset.mem_univ _, mul_lt_mul_of_pos_left (hr' s1) hs1⟩
  rw [← Finset.sum_mul, hP1, one_mul] at hlt
  have hsy : ∑ s', P s s' * ((1 - β) * y' s') = (1 - β) * ∑ s', P s s' * y' s' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  set r0 := (1 - β) * y with hr0
  have hr0lt : r0 < 1 / 4 := by
    have h1 : (1 - β) * (n - n ^ 2) ≤ (1 - β) * (1 / 4) := mul_le_mul_of_nonneg_left hnn hb1.le
    have h2 : β * ((1 - β) * ∑ s', P s s' * y' s') < β * (1 / 4) := by
      rw [← hsy]; exact mul_lt_mul_of_pos_left hlt hβ0
    rw [hr0, hy]
    nlinarith
  set c := 1 / 2 - 1 / (2 * Real.sqrt (1 - 4 * r0)) with hc
  have hA : (1 - β) * (n - n ^ 2 / 2) ≤ (1 - β) * (qiPhi r0 + c * (n - n ^ 2 - r0)) :=
    mul_le_mul_of_nonneg_left ((qi_phi_ge n).trans (qi_phi_tangent hr0lt hnn)) hb1.le
  have hB1 : ∑ s', P s s' * qiPhi ((1 - β) * y' s') ≤
      ∑ s', P s s' * (qiPhi r0 + c * ((1 - β) * y' s' - r0)) :=
    Finset.sum_le_sum fun s' _ =>
      mul_le_mul_of_nonneg_left (qi_phi_tangent hr0lt (hr' s').le) (hP0 s s')
  have hB2 : ∑ s', P s s' * (qiPhi r0 + c * ((1 - β) * y' s' - r0)) =
      qiPhi r0 + c * ((1 - β) * ∑ s', P s s' * y' s' - r0) := by
    have e1 : ∀ s', P s s' * (qiPhi r0 + c * ((1 - β) * y' s' - r0)) =
        P s s' * (qiPhi r0 - c * r0) + c * (1 - β) * (P s s' * y' s') := fun s' => by ring
    rw [Finset.sum_congr rfl fun s' _ => e1 s', Finset.sum_add_distrib, ← Finset.sum_mul,
      hP1, ← Finset.mul_sum]
    ring
  have hB : β * ∑ s', P s s' * qiPhi ((1 - β) * y' s') ≤
      β * (qiPhi r0 + c * ((1 - β) * ∑ s', P s s' * y' s' - r0)) := by
    rw [← hB2]; exact mul_le_mul_of_nonneg_left hB1 hβ0.le
  have hid : (1 - β) * (qiPhi r0 + c * (n - n ^ 2 - r0)) +
      β * (qiPhi r0 + c * ((1 - β) * ∑ s', P s s' * y' s' - r0)) = qiPhi r0 := by
    rw [hr0]
    linear_combination (-(c * (1 - β))) * hy
  have key : (1 - β) * (n - n ^ 2 / 2) + β * ∑ s', P s s' * qiPhi ((1 - β) * y' s') ≤
      qiPhi r0 := by linarith
  have hV' : ∀ s', qiV β G (x' s') s' = qiPhi ((1 - β) * y' s') / (1 - β) - G s' := fun s' => rfl
  simp only [crObj, qiRet, hV']
  have e2 : ∑ s', P s s' * (qiPhi ((1 - β) * y' s') / (1 - β) - G s') =
      (∑ s', P s s' * qiPhi ((1 - β) * y' s')) / (1 - β) - ∑ s', P s s' * G s' := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [e2, qiV, ← hydef, hG s]
  have hb1' : (1 - β) ≠ 0 := hb1.ne'
  have e3 : n - g s - n ^ 2 / 2 +
      β * ((∑ s', P s s' * qiPhi ((1 - β) * y' s')) / (1 - β) - ∑ s', P s s' * G s') =
      ((1 - β) * (n - n ^ 2 / 2) + β * ∑ s', P s s' * qiPhi ((1 - β) * y' s')) / (1 - β) -
        (g s + β * ∑ s', P s s' * G s') := by
    field_simp
    ring
  rw [e3]
  have := div_le_div_of_nonneg_right key hb1.le
  linarith

/-- **(20.2.9)–(20.2.11)** (LS, pp. 860–861): at `x ∈ D(s)` the policy `n = qiN`,
`x′ = qiX` is feasible and attains `V(x, s)`. -/
theorem qi_attains {β x : ℝ} {P : S → S → ℝ} {g G : S → ℝ} {s : S} (hβ1 : β < 1)
    (hP1 : ∀ s, ∑ s', P s s' = 1) (hG : ∀ s, G s = g s + β * ∑ s', P s s' * G s')
    (hx : x ∈ qiD β G s) :
    crAttains β P (qiRet g) (qiV β G) (qiD β G) (fun _ => Set.univ) s
      (fun m => qiImp g m s - x) (qiV β G x s) (qiN β G x s) (qiX G x s) := by
  have hb1 : 0 < 1 - β := by linarith
  set r0 := (1 - β) * (x + G s) with hr0
  have hr0lt : r0 < 1 / 4 := hx
  set q := Real.sqrt (1 - 4 * r0) with hq
  have hq2 : q ^ 2 = 1 - 4 * r0 := Real.sq_sqrt (by linarith)
  have hN : qiN β G x s = (1 + q) / 2 := rfl
  have hXv : ∀ s', qiV β G (qiX G x s s') s' = qiPhi r0 / (1 - β) - G s' := by
    intro s'
    simp only [qiV, qiX, hr0]
    ring_nf
  have hXs : ∑ s', P s s' * qiX G x s s' = x + G s - ∑ s', P s s' * G s' := by
    simp only [qiX, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hP1, one_mul]
  refine ⟨Set.mem_univ _, fun s' => ?_, ?_, ?_⟩
  · change (1 - β) * (x + G s - G s' + G s') < 1 / 4
    have : x + G s - G s' + G s' = x + G s := by ring
    rw [this]; exact hr0lt
  · simp only [qiImp, hN, hXs]
    linear_combination (-1 / 4 : ℝ) * hq2 + hr0 + hG s
  · simp only [crObj, qiRet, hN, hXv]
    have e1 : ∑ s', P s s' * (qiPhi r0 / (1 - β) - G s') =
        qiPhi r0 / (1 - β) - ∑ s', P s s' * G s' := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, one_mul]
    rw [e1, qiV, ← hr0]
    have hφ : qiPhi r0 = (1 + q) / 4 + r0 / 2 := by unfold qiPhi; rw [← hq]
    have e2 : qiPhi r0 / (1 - β) - β * (qiPhi r0 / (1 - β)) = qiPhi r0 := by
      field_simp
    linear_combination (-1 / 8 : ℝ) * hq2 - e2 + hG s - hφ

omit [Fintype S] in
/-- LS, p. 862, the envelope derivative: for `x ∈ D(s)`, `V(·, s)` is differentiable at `x`
with `V_x(x, s) = 1/2 − 1/(2√(1 − 4(1 − β)(x + G(s))))`. -/
theorem qi_hasDerivAt {β x : ℝ} {G : S → ℝ} {s : S} (hβ1 : β < 1) (hx : x ∈ qiD β G s) :
    HasDerivAt (fun y => qiV β G y s)
      (1 / 2 - 1 / (2 * Real.sqrt (1 - 4 * ((1 - β) * (x + G s))))) x := by
  have hb1 : (1 - β) ≠ 0 := by linarith
  have ha : 0 < 1 - 4 * ((1 - β) * (x + G s)) := by
    have : (1 - β) * (x + G s) < 1 / 4 := hx
    linarith
  have hin : HasDerivAt (fun y => 1 - 4 * ((1 - β) * (y + G s))) (-(4 * (1 - β))) x := by
    have h1 := (((hasDerivAt_id x).add_const (G s)).const_mul (1 - β)).const_mul 4
    simpa using h1.const_sub 1
  have hsq := (Real.hasDerivAt_sqrt ha.ne').comp x hin
  have hlin : HasDerivAt (fun y => (1 - β) * (y + G s) / 2) ((1 - β) / 2) x := by
    simpa using (((hasDerivAt_id x).add_const (G s)).const_mul (1 - β)).div_const 2
  have hall := ((((hsq.const_add 1).div_const 4).add hlin).div_const (1 - β)).sub_const (G s)
  refine hall.congr_deriv ?_
  have hs : 0 < Real.sqrt (1 - 4 * ((1 - β) * (x + G s))) := Real.sqrt_pos.2 ha
  field_simp
  ring

omit [Fintype S] in
/-- LS, p. 863: in the instance `V_x(·, s)` is injective on `D(s)` (it is strictly
decreasing), as `cr_degenerate` requires. -/
theorem qi_deriv_injOn {β : ℝ} {G : S → ℝ} (hβ1 : β < 1) (s : S) :
    Set.InjOn (deriv fun y => qiV β G y s) (qiD β G s) := by
  intro x hx x' hx' h
  rw [(qi_hasDerivAt hβ1 hx).deriv, (qi_hasDerivAt hβ1 hx').deriv] at h
  have hb1 : 0 < 1 - β := by linarith
  have ha : 0 < 1 - 4 * ((1 - β) * (x + G s)) := by
    have : (1 - β) * (x + G s) < 1 / 4 := hx
    linarith
  have ha' : 0 < 1 - 4 * ((1 - β) * (x' + G s)) := by
    have : (1 - β) * (x' + G s) < 1 / 4 := hx'
    linarith
  have hs := Real.sqrt_pos.2 ha
  have hs' := Real.sqrt_pos.2 ha'
  have e : Real.sqrt (1 - 4 * ((1 - β) * (x + G s))) =
      Real.sqrt (1 - 4 * ((1 - β) * (x' + G s))) := by
    have h2 : (2 * Real.sqrt (1 - 4 * ((1 - β) * (x + G s))))⁻¹ =
        (2 * Real.sqrt (1 - 4 * ((1 - β) * (x' + G s))))⁻¹ := by
      rw [← one_div, ← one_div]; linarith
    have h3 := inv_injective h2
    linarith
  have e2 := congrArg (fun z => z ^ 2) e
  simp only [Real.sq_sqrt ha.le, Real.sq_sqrt ha'.le] at e2
  have : (1 - β) * (x - x') = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- **(20.2.16)** in the instance (LS, p. 862): with `u_c = 1`, `u_ℓ = n`, `u_cc = u_cℓ = u_ℓc = 0`
and `u_ℓℓ = −1`, the multiplier `Φ = 1/(2q) − 1/2` satisfies
`(1 + Φ)(u_c − u_ℓ) + Φ[n(u_ℓℓ − u_ℓc) + (n − g)(u_cc − u_cℓ)] = 0` at the optimal
`n = (1 + q)/2`, for any `q > 0`. -/
theorem qi_eq_20_2_16 {q g : ℝ} (hq : 0 < q) :
    (1 + (1 / (2 * q) - 1 / 2)) * (1 - (1 + q) / 2) +
      (1 / (2 * q) - 1 / 2) * ((1 + q) / 2 * (-1 - 0) + ((1 + q) / 2 - g) * (0 - 0)) = 0 := by
  field_simp
  ring

omit [Fintype S] in
/-- **(20.2.17), corrected, in the instance** (LS, p. 862): `V_x(x, s) = −Φ` with
`Φ = 1/(2q) − 1/2` the multiplier of `qi_eq_20_2_16`. -/
theorem qi_envelope {β x : ℝ} {G : S → ℝ} {s : S} (hβ1 : β < 1) (hx : x ∈ qiD β G s) :
    deriv (fun y => qiV β G y s) x =
      -(1 / (2 * Real.sqrt (1 - 4 * ((1 - β) * (x + G s)))) - 1 / 2) := by
  rw [(qi_hasDerivAt hβ1 hx).deriv]
  ring

/-- LS, p. 862, special case (b): with `u_c = 1` the time-0 constraint (20.2.13)
`u_c b₀ = imp + β∑Πx′` is the continuation constraint at `x = b₀`, so `W(b₀, s) = V(b₀, s)`
solves the time-0 Bellman equation (20.2.12), attained by the same policy. -/
theorem qi_time0 {β b0 : ℝ} {P : S → S → ℝ} {g G : S → ℝ} {s : S} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    (hG : ∀ s, G s = g s + β * ∑ s', P s s' * G s') (hb0 : b0 ∈ qiD β G s) :
    crUB β P (qiRet g) (qiV β G) (qiD β G) (fun _ => Set.univ) s
        (fun m => qiImp g m s - (fun _ _ => (1 : ℝ)) m s * b0) (qiV β G b0 s) ∧
      crAttains β P (qiRet g) (qiV β G) (qiD β G) (fun _ => Set.univ) s
        (fun m => qiImp g m s - (fun _ _ => (1 : ℝ)) m s * b0) (qiV β G b0 s)
        (qiN β G b0 s) (qiX G b0 s) := by
  simp only [one_mul]
  exact ⟨qi_bellmanUB hβ0 hβ1 hP0 hP1 hG s b0, qi_attains hβ1 hP1 hG hb0⟩

omit [Fintype S] in
/-- LS, p. 863, state-variable degeneracy in the instance: along the plan
`xₜ₊₁ = xₜ + G(sₜ) − G(sₜ₊₁)` (`qiX`) one has `xₜ = x₀ + G(s₀) − G(sₜ)`, an exact function of
`sₜ` given the initial condition; it is the vector `x = (I − βΠ)⁻¹(n − n² − g)` of (16.12.14)
with `n` constant. -/
theorem qi_degenerate {G : S → ℝ} {s : ℕ → S} {x : ℕ → ℝ}
    (hx : ∀ t, x (t + 1) = qiX G (x t) (s t) (s (t + 1))) (t : ℕ) :
    x t = x 0 + G (s 0) - G (s t) := by
  induction t with
  | zero => ring
  | succ t ih => rw [hx t, qiX, ih]; ring

/-- LS, p. 862, Remark, in the instance: `V(x, s)` is the limit of the expected discounted
utility along the plan `(qiN, qiX)`, starting from `x ∈ D(s)`. -/
theorem qi_remark {β x : ℝ} {P : S → S → ℝ} {g G : S → ℝ} {s : S} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    (hG : ∀ s, G s = g s + β * ∑ s', P s s' * G s') (hx : x ∈ qiD β G s) :
    Tendsto (fun T => crPlanU β P (qiRet g) (qiN β G) (fun s' x s => qiX G x s s') T x s)
      atTop (𝓝 (qiV β G x s)) := by
  set y0 := x + G s
  set R : ℝ → S → Prop := fun x' s' => x' + G s' = y0 with hR
  have hRD : ∀ x' s', R x' s' → x' ∈ qiD β G s' := by
    intro x' s' h
    change (1 - β) * (x' + G s') < 1 / 4
    rw [h]; exact hx
  refine cr_remark_value hβ0.le hβ1 hP0 hP1 (R := R) (B := |qiPhi ((1 - β) * y0) / (1 - β)| +
    ∑ s', |G s'|) ?_ ?_ ?_ (rfl : R x s)
  · intro x' s' h
    have := (qi_attains hβ1 hP1 hG (hRD x' s' h)).2.2.2
    simp only [crObj] at this
    exact this.symm
  · intro x' s' h s''
    simp only [hR, qiX] at h ⊢
    linarith
  · intro x' s' h
    simp only [qiV, hR] at h ⊢
    rw [h]
    calc |qiPhi ((1 - β) * y0) / (1 - β) - G s'|
        ≤ |qiPhi ((1 - β) * y0) / (1 - β)| + |G s'| := abs_sub _ _
      _ ≤ |qiPhi ((1 - β) * y0) / (1 - β)| + ∑ s'', |G s''| := by
        gcongr
        exact Finset.single_le_sum (f := fun s'' => |G s''|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s')

/-- **Counterexample to the printed (20.2.15), (20.2.17)** (LS, p. 862): one state, `β = 1/2`,
`Π = 1`, `g = 0` (so `G = 0`), `x = 3/8`. The optimal labour is `n = 3/4`, the unique
multiplier solving (20.2.16) there is `Φ₁ = 1/2`, but `V_x(3/8) = −1/2 ≠ Φ₁`. -/
theorem qi_printed_sign_false :
    crAttains (1 / 2) (fun _ _ => 1) (qiRet fun _ : Unit => 0) (qiV (1 / 2) fun _ => 0)
        (qiD (1 / 2) fun _ => 0) (fun _ => Set.univ) ()
        (fun m => qiImp (fun _ => 0) m () - 3 / 8) (qiV (1 / 2) (fun _ => 0) (3 / 8) ())
        (3 / 4) (qiX (fun _ => 0) (3 / 8) ()) ∧
      (∀ Φ : ℝ, (1 + Φ) * (1 - 3 / 4) + Φ * (3 / 4 * (-1 - 0) + (3 / 4 - 0) * (0 - 0)) = 0 ↔
        Φ = 1 / 2) ∧
      HasDerivAt (fun y => qiV (1 / 2) (fun _ : Unit => (0 : ℝ)) y ()) (-1 / 2) (3 / 8) ∧
      (-1 / 2 : ℝ) ≠ 1 / 2 := by
  have hx : (3 / 8 : ℝ) ∈ qiD (1 / 2) (fun _ : Unit => (0 : ℝ)) () := by
    change (1 - 1 / 2) * (3 / 8 + 0) < (1 : ℝ) / 4
    norm_num
  have hs : Real.sqrt (1 - 4 * ((1 - 1 / 2) * (3 / 8 + 0))) = 1 / 2 := by
    rw [show (1 : ℝ) - 4 * ((1 - 1 / 2) * (3 / 8 + 0)) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hG : ∀ s : Unit, (fun _ : Unit => (0 : ℝ)) s = (fun _ : Unit => (0 : ℝ)) s +
      1 / 2 * ∑ s' : Unit, (fun _ _ => (1 : ℝ)) s s' * (fun _ : Unit => (0 : ℝ)) s' := by
    intro s; simp
  have hatt := qi_attains (P := fun _ _ => (1 : ℝ)) (g := fun _ => 0) (by norm_num)
    (fun _ => by simp) hG hx
  have hN : qiN (1 / 2) (fun _ : Unit => (0 : ℝ)) (3 / 8) () = 3 / 4 := by
    simp only [qiN]; rw [hs]; norm_num
  rw [hN] at hatt
  refine ⟨hatt, fun Φ => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩, ?_, by norm_num⟩
  have hd := qi_hasDerivAt (G := fun _ : Unit => (0 : ℝ)) (s := ()) (by norm_num) hx
  rw [hs] at hd
  convert hd using 1
  norm_num

end LS.RamseyRevisited

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Recursive formulation of the AMSS model (LS §20.3, pp. 864–868)

Ljungqvist and Sargent (LS), §20.3: the Aiyagari–Marcet–Sargent–Seppälä economy, in which only a
one-period risk-free bond is traded. At a node with current state `s₋ = sₜ₋₁` the successors are
`s ∈ S` with probabilities `Π(s|s₋)`.

* **(20.3.1)–(20.3.6)** (`eq_20_3_2`, `eq_20_3_3`, `eq_20_3_4`, `eq_20_3_5`, `eq_20_3_6`,
  `eq_20_3_8`). The Euler equation `u_c = βR E u_c′` and `(1 − τⁿ)u_c = u_ℓ` remove `R` and `τⁿ`
  from the budget (20.3.1). Then `xₜ = βbₜ₊₁Eₜu_c(sₜ₊₁) = u_c bₜ₊₁/Rₜ`, and (20.3.5) is
  `u_c x₋/(βEₜ₋₁u_c) = u_c c − u_ℓ n + x`. The measurability constraint: when (20.3.2) holds
  at every successor with the same `bₜ`, the right side of (20.3.6) is the same at all of them
  (`ar_measurability`).
* **The Bellman equation (20.3.7)–(20.3.8)** (`arObj`, `arUB`, `arAttains`) and the time-0
  problem (20.3.9)–(20.3.10) (`arTime0UB`).
* **(20.3.11)–(20.3.13)** (`eq_20_3_12`, `eq_20_3_13`): `V_x(x₋, s₋) = ∑ Π̌(s|s₋)V_x(x(s), s)`.
  This is proved by perturbing `x₋` and every `x(s)` together, as in
  `LSRamseyRevisited.ContinuationRamsey`. With `μ(s) = −βV_x(x(s), s)` (20.3.11) the envelope
  condition (20.3.12) follows. The twisted matrix `Π̌` is stochastic (footnote 4,
  `ar_twist_nonneg`, `ar_twist_sum`).
* **Quasi-linear preferences** (p. 868): `u = c + H(ℓ)` gives the first-order condition
  `(1 + μ(s))(1 − u_ℓ(s)) + μ(s)n(s)u_ℓℓ(s) = 0` (`ar_foc_n_ql`, `ar_eq_ql`). Here `μ(s) =
  −βV_x(x(s), s)`; the book's `V_x(x(s), x)` is a typo. If `μ → 0` with `n u_ℓℓ` bounded, then
  `u_ℓ → 1` and the labour tax tends to zero (`ar_tax_limit`).
-/

namespace LS.RamseyRevisited

open Filter Topology

variable {S : Type*} [Fintype S]

/-- **(20.3.2)** (LS, p. 865): from the budget (20.3.1) `b + (1 − τ)n = c + bₙ/R`, the Euler
equation `u_c = βR∑Π u_c′` and `(1 − τ)u_c = u_ℓ`,
`b + (u_ℓ/u_c)n = c + β(∑Π u_c′)bₙ/u_c`. -/
theorem eq_20_3_2 {β uc ul c n τ R b bn : ℝ} {pc ucs : S → ℝ} (huc : uc ≠ 0) (hR : R ≠ 0)
    (h201 : b + (1 - τ) * n = c + bn / R) (heul : uc = β * R * ∑ s, pc s * ucs s)
    (hl : (1 - τ) * uc = ul) :
    b + ul / uc * n = c + β * (∑ s, pc s * ucs s) * bn / uc := by
  have e1 : ul / uc = 1 - τ := by rw [← hl]; field_simp
  have hbS : β * ∑ s, pc s * ucs s ≠ 0 := by
    intro h; apply huc; rw [heul]; linear_combination R * h
  have e2 : bn / R = β * (∑ s, pc s * ucs s) * bn / uc := by
    rw [heul]
    field_simp
    rw [mul_assoc, mul_div_cancel_right₀ _ hbS]
  rw [e1, ← e2]
  exact h201

/-- **(20.3.3)** (LS, p. 865): multiplying (20.3.2) by `u_c`,
`u_c b + u_ℓ n = u_c c + β∑Π u_c′ bₙ`. -/
theorem eq_20_3_3 {β uc ul c n τ R b bn : ℝ} {pc ucs : S → ℝ} (huc : uc ≠ 0) (hR : R ≠ 0)
    (h201 : b + (1 - τ) * n = c + bn / R) (heul : uc = β * R * ∑ s, pc s * ucs s)
    (hl : (1 - τ) * uc = ul) :
    uc * b + ul * n = uc * c + β * ∑ s, pc s * ucs s * bn := by
  have h := eq_20_3_2 huc hR h201 heul hl
  have e : β * ∑ s, pc s * ucs s * bn = β * (∑ s, pc s * ucs s) * bn := by
    rw [← Finset.sum_mul]; ring
  rw [e]
  field_simp at h
  linear_combination h

/-- **(20.3.4)** (LS, p. 865): with the Euler equation, `x = βbₙ∑Π u_c′ = u_c bₙ/R`. -/
theorem eq_20_3_4 {β uc R bn : ℝ} {pc ucs : S → ℝ} (hR : R ≠ 0)
    (heul : uc = β * R * ∑ s, pc s * ucs s) :
    β * bn * ∑ s, pc s * ucs s = uc * bn / R := by
  rw [heul]; field_simp

/-- **(20.3.5)** (LS, p. 865): for `t ≥ 1`, with `x₋ = βbₜ∑Π(s̃|s₋)u_c(s̃)` (20.3.4 at `t − 1`)
and (20.3.3) at `t`, `u_c x₋/(β∑Π(s̃|s₋)u_c(s̃)) = u_c c − u_ℓ n + x`, where
`x = βbₜ₊₁∑Π u_c′`. -/
theorem eq_20_3_5 {β uc ul c n b bn xm x : ℝ} {pc ucs pcm ucsm : S → ℝ}
    (hE : β * ∑ s, pcm s * ucsm s ≠ 0) (hxm : xm = β * b * ∑ s, pcm s * ucsm s)
    (h203 : uc * b + ul * n = uc * c + β * ∑ s, pc s * ucs s * bn)
    (hx : x = β * bn * ∑ s, pc s * ucs s) :
    uc * xm / (β * ∑ s, pcm s * ucsm s) = uc * c - ul * n + x := by
  have hb : b = xm / (β * ∑ s, pcm s * ucsm s) := by
    rw [hxm, mul_right_comm, mul_div_cancel_left₀ _ hE]
  have e : β * ∑ s, pc s * ucs s * bn = x := by
    rw [hx, ← Finset.sum_mul]; ring
  rw [mul_div_assoc, ← hb]
  linear_combination h203 + e

/-- **(20.3.8)** (LS, p. 866): with feasibility `c = n − g`, (20.3.5) is the implementability
constraint `u_c(s)x₋/(β∑Π(s̃|s₋)u_c(s̃)) = u_c(s)(n(s) − g(s)) − u_ℓ(s)n(s) + x(s)`. -/
theorem eq_20_3_8 {β uc ul c n g b bn xm x : ℝ} {pc ucs pcm ucsm : S → ℝ}
    (hE : β * ∑ s, pcm s * ucsm s ≠ 0) (hxm : xm = β * b * ∑ s, pcm s * ucsm s)
    (h203 : uc * b + ul * n = uc * c + β * ∑ s, pc s * ucs s * bn)
    (hx : x = β * bn * ∑ s, pc s * ucs s) (hfeas : c = n - g) :
    uc * xm / (β * ∑ s, pcm s * ucsm s) = uc * (n - g) - ul * n + x := by
  rw [← hfeas]
  exact eq_20_3_5 hE hxm h203 hx

/-- **(20.3.6)** (LS, p. 866): (20.3.2) rearranged,
`b = c − (u_ℓ/u_c)n + β(∑Π u_c′)bₙ/u_c`. -/
theorem eq_20_3_6 {β uc ul c n τ R b bn : ℝ} {pc ucs : S → ℝ} (huc : uc ≠ 0) (hR : R ≠ 0)
    (h201 : b + (1 - τ) * n = c + bn / R) (heul : uc = β * R * ∑ s, pc s * ucs s)
    (hl : (1 - τ) * uc = ul) :
    b = c - ul / uc * n + β * (∑ s, pc s * ucs s) * bn / uc := by
  have := eq_20_3_2 huc hR h201 heul hl
  linarith

omit [Fintype S] in
/-- LS, p. 866, the measurability constraints: if (20.3.6) holds at every successor `s` of
`sₜ₋₁` with the same debt `bₜ(sᵗ⁻¹)`, the right side of (20.3.6), each of whose terms is
`sᵗ`-measurable, takes the same value at all successors. -/
theorem ar_measurability {b : ℝ} {rhs : S → ℝ} (h : ∀ s, b = rhs s) (s1 s2 : S) :
    rhs s1 = rhs s2 :=
  (h s1).symm.trans (h s2)

/-- The right side of the AMSS continuation Bellman equation (20.3.7) at `s₋` for the plan
`(n(s), x(s))_{s∈S}`: `∑ Π(s|s₋)[ret(n(s), s) + βV(x(s), s)]`. -/
noncomputable def arObj (β : ℝ) (P : S → S → ℝ) (ret V : ℝ → S → ℝ) (sm : S) (n x : S → ℝ) :
    ℝ :=
  ∑ s, P sm s * (ret (n s) s + β * V (x s) s)

/-- The constraints (20.3.8) for the plan `(n, x)` at `(x₋, s₋)`, with `ucf n s = u_c(s)` and
`imp n s = u_c(n − g) − u_ℓ n`, and the choice sets `N`, `D`. -/
def arFeasible (β : ℝ) (P : S → S → ℝ) (imp ucf : ℝ → S → ℝ) (D N : S → Set ℝ) (sm : S)
    (xm : ℝ) (n x : S → ℝ) : Prop :=
  (∀ s, n s ∈ N s) ∧ (∀ s, x s ∈ D s) ∧
    ∀ s, ucf (n s) s * xm / (β * ∑ s', P sm s' * ucf (n s') s') = imp (n s) s + x s

/-- The AMSS continuation Bellman inequality, half of (20.3.7)–(20.3.8): `V(x₋, s₋)` bounds the
right side over every feasible plan. -/
def arUB (β : ℝ) (P : S → S → ℝ) (ret imp ucf V : ℝ → S → ℝ) (D N : S → Set ℝ) : Prop :=
  ∀ sm xm (n x : S → ℝ), arFeasible β P imp ucf D N sm xm n x → arObj β P ret V sm n x ≤ V xm sm

/-- The plan `(n, x)` is feasible at `(x₋, s₋)` and attains `V(x₋, s₋)` in (20.3.7). -/
def arAttains (β : ℝ) (P : S → S → ℝ) (ret imp ucf V : ℝ → S → ℝ) (D N : S → Set ℝ) (sm : S)
    (xm : ℝ) (n x : S → ℝ) : Prop :=
  arFeasible β P imp ucf D N sm xm n x ∧ arObj β P ret V sm n x = V xm sm

/-- The time-0 Bellman inequality (20.3.9)–(20.3.10): `W(b₀, s₀)` bounds
`ret(n₀, s₀) + βV(x₀, s₀)` over `n₀ ∈ N(s₀)`, `x₀ ∈ D(s₀)` with
`u_c(s₀)b₀ = imp(n₀, s₀) + x₀`. -/
def arTime0UB (β : ℝ) (ret imp ucf V W : ℝ → S → ℝ) (D N : S → Set ℝ) : Prop :=
  ∀ s0 b0 n0 x0, n0 ∈ N s0 → x0 ∈ D s0 → ucf n0 s0 * b0 = imp n0 s0 + x0 →
    ret n0 s0 + β * V x0 s0 ≤ W b0 s0

/-- The twisted transition matrix `Π̌(s|s₋) = Π(s|s₋)u_c(s)/∑Π(s̃|s₋)u_c(s̃)` of (20.3.13). -/
noncomputable def arTwist (P : S → S → ℝ) (uc : S → ℝ) (sm s : S) : ℝ :=
  P sm s * uc s / ∑ s', P sm s' * uc s'

/-- LS, p. 867, footnote 4: with `Π ≥ 0` and `u_c > 0`, the twisted probabilities are
nonnegative. -/
theorem ar_twist_nonneg {P : S → S → ℝ} {uc : S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s')
    (huc : ∀ s, 0 < uc s) (sm s : S) : 0 ≤ arTwist P uc sm s :=
  div_nonneg (mul_nonneg (hP0 sm s) (huc s).le)
    (Finset.sum_nonneg fun s' _ => mul_nonneg (hP0 sm s') (huc s').le)

/-- LS, p. 867, footnote 4: with `Π` stochastic and `u_c > 0`, each row of `Π̌` sums to one, so
`Π̌` is a legitimate Markov transition matrix. -/
theorem ar_twist_sum {P : S → S → ℝ} {uc : S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s')
    (hP1 : ∀ s, ∑ s', P s s' = 1) (huc : ∀ s, 0 < uc s) (sm : S) :
    ∑ s, arTwist P uc sm s = 1 := by
  have hpos : 0 < ∑ s', P sm s' * uc s' := by
    obtain ⟨s1, hs1⟩ : ∃ s1, 0 < P sm s1 := by
      by_contra hcon
      push Not at hcon
      have : ∑ s', P sm s' ≤ 0 := Finset.sum_nonpos fun s' _ => hcon s'
      linarith [hP1 sm]
    exact Finset.sum_pos' (fun s' _ => mul_nonneg (hP0 sm s') (huc s').le)
      ⟨s1, Finset.mem_univ _, mul_pos hs1 (huc s1)⟩
  simp only [arTwist]
  rw [← Finset.sum_div]
  exact div_self hpos.ne'

/-- **(20.3.13)** (LS, p. 867): at an optimum `(n, x)` of (20.3.7) at `(x₋, s₋)`, with `D` open,
`κ = β∑Π(s̃|s₋)u_c(s̃) ≠ 0`, `V(·, s₋)` differentiable at `x₋` and `V(·, s)` differentiable at
every `x(s)`: `V_x(x₋, s₋) = ∑ Π̌(s|s₋)V_x(x(s), s)`, a martingale under the twisted kernel. The
proof perturbs `x₋` by `δ` and every `x(s)` by `u_c(s)δ/κ`, which keeps all constraints. -/
theorem eq_20_3_13 {β xm d : ℝ} {P : S → S → ℝ} {ret imp ucf V : ℝ → S → ℝ} {D N : S → Set ℝ}
    {sm : S} {n x dV : S → ℝ} (hD : ∀ s, IsOpen (D s)) (hV : arUB β P ret imp ucf V D N)
    (hatt : arAttains β P ret imp ucf V D N sm xm n x)
    (hκ : β * ∑ s', P sm s' * ucf (n s') s' ≠ 0) (hd : HasDerivAt (fun y => V y sm) d xm)
    (hdV : ∀ s, HasDerivAt (fun y => V y s) (dV s) (x s)) :
    d = ∑ s, arTwist P (fun s => ucf (n s) s) sm s * dV s := by
  obtain ⟨⟨hn, hx, hc⟩, hval⟩ := hatt
  set κ := β * ∑ s', P sm s' * ucf (n s') s' with hκdef
  have hβ : β ≠ 0 := left_ne_zero_of_mul hκ
  have hS0 : ∑ s', P sm s' * ucf (n s') s' ≠ 0 := right_ne_zero_of_mul hκ
  set e : S → ℝ := fun s => ucf (n s) s / κ with he
  have hin : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s, x s + δ * e s ∈ D s := by
    refine Filter.eventually_all.2 fun s => ?_
    have hcont : Continuous fun δ : ℝ => x s + δ * e s := by fun_prop
    have h0 : (fun δ : ℝ => x s + δ * e s) 0 ∈ D s := by simpa using hx s
    exact hcont.continuousAt.preimage_mem_nhds ((hD s).mem_nhds h0)
  set f : ℝ → ℝ := fun δ => V (xm + δ) sm - arObj β P ret V sm n (fun s => x s + δ * e s)
    with hf
  have hmin : IsLocalMin f 0 := by
    have hf0 : f 0 = 0 := by
      simp only [hf, zero_mul, add_zero]
      rw [← hval]
      simp [arObj]
    filter_upwards [hin] with δ hδ
    rw [hf0]
    have hfeas : arFeasible β P imp ucf D N sm (xm + δ) n (fun s => x s + δ * e s) := by
      refine ⟨hn, hδ, fun s => ?_⟩
      have h1 := hc s
      change ucf (n s) s * (xm + δ) / κ = imp (n s) s + (x s + δ * e s)
      simp only [he]
      rw [mul_add, add_div, h1]
      ring
    have := hV sm (xm + δ) n _ hfeas
    simp only [hf]
    linarith
  have hterm : ∀ s ∈ Finset.univ, HasDerivAt
      (fun δ => P sm s * (ret (n s) s + β * V (x s + δ * e s) s))
      (P sm s * (β * (dV s * e s))) 0 := by
    intro s _
    have hin' : HasDerivAt (fun δ : ℝ => x s + δ * e s) (e s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e s)).const_add (x s)
    have hV' : HasDerivAt (fun y => V y s) (dV s) (x s + 0 * e s) := by
      simpa using hdV s
    exact (((hV'.comp (0 : ℝ) hin').const_mul β).const_add (ret (n s) s)).const_mul (P sm s)
  have hobj := HasDerivAt.fun_sum hterm
  have hM : HasDerivAt (fun δ => V (xm + δ) sm) d 0 :=
    HasDerivAt.comp_const_add xm 0 (f := fun y => V y sm) (by simpa using hd)
  have hder := hmin.hasDerivAt_eq_zero (hM.sub hobj)
  have e2 : ∀ s, P sm s * (β * (dV s * e s)) = arTwist P (fun s => ucf (n s) s) sm s * dV s := by
    intro s
    simp only [he, arTwist, hκdef]
    field_simp
  simp only [e2] at hder
  linarith

/-- **(20.3.11)–(20.3.12)** (LS, p. 867): with the multipliers `μ(s) = −βV_x(x(s), s)` of the
first-order condition (20.3.11), the envelope condition is
`V_x(x₋, s₋) = −∑ Π(s|s₋)μ(s)u_c(s)/(β∑Π(s̃|s₋)u_c(s̃))`. -/
theorem eq_20_3_12 {β xm d : ℝ} {P : S → S → ℝ} {ret imp ucf V : ℝ → S → ℝ} {D N : S → Set ℝ}
    {sm : S} {n x dV : S → ℝ} (hD : ∀ s, IsOpen (D s)) (hV : arUB β P ret imp ucf V D N)
    (hatt : arAttains β P ret imp ucf V D N sm xm n x)
    (hκ : β * ∑ s', P sm s' * ucf (n s') s' ≠ 0) (hd : HasDerivAt (fun y => V y sm) d xm)
    (hdV : ∀ s, HasDerivAt (fun y => V y s) (dV s) (x s)) :
    d = -∑ s, P sm s * (-β * dV s) *
      (ucf (n s) s / (β * ∑ s', P sm s' * ucf (n s') s')) := by
  rw [eq_20_3_13 hD hV hatt hκ hd hdV, ← Finset.sum_neg_distrib]
  have hβ : β ≠ 0 := left_ne_zero_of_mul hκ
  have hS0 : ∑ s', P sm s' * ucf (n s') s' ≠ 0 := right_ne_zero_of_mul hκ
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [arTwist]
  field_simp

/-- LS, p. 868, the labour first-order condition with quasi-linear preferences in abstract
form: with `u_c ≡ 1` (so `κ = β`), at an optimum of (20.3.7), for a successor `s₁` with
`Π(s₁|s₋) > 0`, `ret′ + μ(s₁)imp′ = 0` with `μ(s₁) = −βV_x(x(s₁), s₁)` (perturb `n(s₁)` and
compensate with `x(s₁)`). -/
theorem ar_foc_n_ql {β xm r' k d1 : ℝ} {P : S → S → ℝ} {ret imp V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {sm s1 : S} {n x : S → ℝ} (hD : ∀ s, IsOpen (D s)) (hN : ∀ s, IsOpen (N s))
    (hV : arUB β P ret imp (fun _ _ => 1) V D N)
    (hatt : arAttains β P ret imp (fun _ _ => 1) V D N sm xm n x) (hP : 0 < P sm s1)
    (hr : HasDerivAt (fun m => ret m s1) r' (n s1)) (hk : HasDerivAt (fun m => imp m s1) k (n s1))
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x s1)) : r' + (-β * d1) * k = 0 := by
  classical
  obtain ⟨⟨hn, hx, hc⟩, hval⟩ := hatt
  set a : ℝ → ℝ := fun ε => -(imp (n s1 + ε) s1 - imp (n s1) s1) with ha
  have hk0 : HasDerivAt (fun ε => imp (n s1 + ε) s1) k 0 :=
    HasDerivAt.comp_const_add (n s1) 0 (f := fun m => imp m s1) (by simpa using hk)
  have hadiff : HasDerivAt a (-k) 0 := (hk0.sub_const (imp (n s1) s1)).neg
  have ha0 : a 0 = 0 := by simp [ha]
  set ne : ℝ → S → ℝ := fun ε s => n s + (if s = s1 then ε else 0) with hne
  set xe : ℝ → S → ℝ := fun ε s => x s + (if s = s1 then a ε else 0) with hxe
  have hin : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ s, ne ε s ∈ N s) ∧ ∀ s, xe ε s ∈ D s := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun s => ?_)
      (Filter.eventually_all.2 fun s => ?_)
    · have hcont : ContinuousAt (fun ε => ne ε s) 0 := by
        simp only [hne]
        by_cases h : s = s1
        · simp only [h, ↓reduceIte]; fun_prop
        · simp only [h, ↓reduceIte, add_zero]; exact continuousAt_const
      have h0 : ne 0 s ∈ N s := by simpa [hne] using hn s
      exact hcont.preimage_mem_nhds ((hN s).mem_nhds h0)
    · have hcont : ContinuousAt (fun ε => xe ε s) 0 := by
        simp only [hxe]
        by_cases h : s = s1
        · simp only [h, ↓reduceIte]
          exact continuousAt_const.add hadiff.continuousAt
        · simp only [h, ↓reduceIte, add_zero]; exact continuousAt_const
      have h0 : xe 0 s ∈ D s := by simpa [hxe, ha0] using hx s
      exact hcont.preimage_mem_nhds ((hD s).mem_nhds h0)
  set f : ℝ → ℝ := fun ε => arObj β P ret V sm (ne ε) (xe ε) with hf
  have hmax : IsLocalMax f 0 := by
    have hf0 : f 0 = V xm sm := by
      simp only [hf, hne, hxe, ha0, ite_self, add_zero]
      exact hval
    filter_upwards [hin] with ε ⟨hnε, hxε⟩
    rw [hf0]
    refine hV sm xm (ne ε) (xe ε) ⟨hnε, hxε, fun s => ?_⟩
    have h1 := hc s
    by_cases h : s = s1
    · subst h
      simp only [hne, hxe, ↓reduceIte, ha] at h1 ⊢
      linarith
    · simp only [hne, hxe, h, ↓reduceIte, add_zero] at h1 ⊢
      exact h1
  have hterm : ∀ s ∈ Finset.univ, HasDerivAt
      (fun ε => P sm s * (ret (ne ε s) s + β * V (xe ε s) s))
      (if s = s1 then P sm s1 * (r' + β * (d1 * -k)) else 0) 0 := by
    intro s _
    by_cases h : s = s1
    · subst h
      simp only [hne, hxe, ↓reduceIte]
      have hr0 : HasDerivAt (fun ε => ret (n s + ε) s) r' 0 :=
        HasDerivAt.comp_const_add (n s) 0 (f := fun m => ret m s) (by simpa using hr)
      have hin' : HasDerivAt (fun ε => x s + a ε) (-k) 0 := hadiff.const_add _
      have hd1' : HasDerivAt (fun y => V y s) d1 (x s + a 0) := by
        rw [ha0, add_zero]; exact hd1
      exact (hr0.add ((hd1'.comp (0 : ℝ) hin').const_mul β)).const_mul (P sm s)
    · simp only [hne, hxe, h, ↓reduceIte, add_zero]
      exact hasDerivAt_const _ _
  have hobj := HasDerivAt.fun_sum hterm
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hobj
  have hder := hmax.hasDerivAt_eq_zero hobj
  rcases mul_eq_zero.1 hder with h | h
  · exact absurd h hP.ne'
  · linarith

/-- LS, p. 868: for `u(c, ℓ) = c + H(ℓ)` (so `u_c = 1`, `u_ℓ = H′(ℓ)`, `u_ℓℓ = H″(ℓ)`), at an
optimum of (20.3.7) with `Π(s₁|s₋) > 0` and `μ(s₁) = −βV_x(x(s₁), s₁)`:
`(1 + μ)(1 − u_ℓ) + μ n u_ℓℓ = 0` at `s₁`. -/
theorem ar_eq_ql {β xm d1 Hll : ℝ} {P : S → S → ℝ} {g : S → ℝ} {H Hl : ℝ → ℝ} {V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {sm s1 : S} {n x : S → ℝ} (hD : ∀ s, IsOpen (D s)) (hN : ∀ s, IsOpen (N s))
    (hV : arUB β P (fun m s => m - g s + H (1 - m)) (fun m s => (m - g s) - Hl (1 - m) * m)
      (fun _ _ => 1) V D N)
    (hatt : arAttains β P (fun m s => m - g s + H (1 - m)) (fun m s => (m - g s) - Hl (1 - m) * m)
      (fun _ _ => 1) V D N sm xm n x) (hP : 0 < P sm s1)
    (hH : HasDerivAt H (Hl (1 - n s1)) (1 - n s1)) (hHl : HasDerivAt Hl Hll (1 - n s1))
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x s1)) :
    (1 + -β * d1) * (1 - Hl (1 - n s1)) + -β * d1 * n s1 * Hll = 0 := by
  have hl : HasDerivAt (fun m : ℝ => 1 - m) (-1) (n s1) := by
    simpa using (hasDerivAt_id (n s1)).const_sub 1
  have hr : HasDerivAt (fun m => m - g s1 + H (1 - m)) (1 - Hl (1 - n s1)) (n s1) := by
    have := ((hasDerivAt_id (n s1)).sub_const (g s1)).add (hH.comp (n s1) hl)
    refine this.congr_deriv ?_
    ring
  have hk : HasDerivAt (fun m => (m - g s1) - Hl (1 - m) * m)
      (1 - Hl (1 - n s1) + n s1 * Hll) (n s1) := by
    have := ((hasDerivAt_id (n s1)).sub_const (g s1)).sub
      ((hHl.comp (n s1) hl).mul (hasDerivAt_id (n s1)))
    refine this.congr_deriv ?_
    simp only [id, Function.comp_apply]
    ring
  have := ar_foc_n_ql hD hN hV hatt hP hr hk hd1
  linear_combination this

/-- LS, p. 868: if the multipliers `μₜ → 0` and `nₜu_ℓℓ,ₜ` stays bounded, the quasi-linear
first-order condition `(1 + μ)(1 − u_ℓ) + μ n u_ℓℓ = 0` forces `u_ℓ → 1 = u_c`, so the labour tax
`τ = 1 − u_ℓ/u_c = 1 − u_ℓ` tends to zero. -/
theorem ar_tax_limit {μ ul nul : ℕ → ℝ} {B : ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    (hB : ∀ t, |nul t| ≤ B) (hfoc : ∀ t, (1 + μ t) * (1 - ul t) + μ t * nul t = 0) :
    Tendsto (fun t => 1 - ul t / 1) atTop (𝓝 0) := by
  have hnum : Tendsto (fun t => -(μ t * nul t)) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl : Tendsto (fun t => |μ t| * B) atTop (𝓝 0) := by
      simpa using (hμ.abs).mul_const B
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hl
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB t) (abs_nonneg _)
  have hden : Tendsto (fun t => 1 + μ t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hμ
  have hq := hnum.div hden one_ne_zero
  rw [zero_div] at hq
  have hev : ∀ᶠ t in atTop, 1 + μ t ≠ 0 :=
    hden.eventually (isOpen_ne.mem_nhds one_ne_zero)
  refine hq.congr' ?_
  filter_upwards [hev] with t ht
  simp only [Pi.div_apply, div_one]
  rw [div_eq_iff ht]
  linear_combination -(hfoc t)

end LS.RamseyRevisited

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The risk-adjusted martingale on the path space (LS §20.3.4, pp. 867–868)

Ljungqvist and Sargent (LS), §20.3.4. Equation (20.3.13) says that `V_x(xₜ, sₜ)` is a
martingale under the twisted transition probabilities `Π̌`. Under quasi-linear preferences
`V_x ≤ 0`, so by the martingale convergence theorem `V_x` converges almost surely (p. 868,
footnote 5). This module puts these statements on the path space `S^ℕ`.

* The path measure is the Ionescu-Tulcea measure `ProbabilityTheory.Kernel.trajMeasure μ₀ κ`. The
  kernel `κ n` gives the law of `sₙ₊₁` given the history `(s₀, …, sₙ)`. It may depend on the
  whole history, as the twisted kernel `Π̌` does, because `u_c` depends on `n(sᵗ)`.
* **The one-step identity is a martingale** (`tm_martingale`). Suppose a function
  `mₙ(s₀, …, sₙ)` of histories satisfies `mₙ(h) = ∫ mₙ₊₁(h, s) κₙ(h, ds)`. Then
  `Mₙ(ω) = mₙ(ω₀, …, ωₙ)` is a martingale for the natural filtration. For a kernel with finite
  weights `q` the identity is `mₙ(h) = ∑ₛ q(s|h)mₙ₊₁(h, s)` (`tm_integral_eq_sum`). This is
  the identity that `eq_20_3_13` gives along a plan.
* Kernels with given finite weights exist (`tmKernel`, `tm_isMarkov`, `tm_tmKernel_real`), so
  the hypotheses can be met, for instance by the twisted matrix `arTwist`.
* **Almost-sure convergence** (`tm_converges`). If the weights `q` satisfy (20.3.13) along the
  plan and `V_x ≤ 0`, as in the quasi-linear remark, then `V_x(xₜ, sₜ)` converges almost
  surely. The proof applies Doob's theorem, in the form `LS.OptimalTaxation.am_doob`, to
  `−V_x ≥ 0`.

The further claim that the limit is zero when `gₜ` is perpetually random is the AMSS `Ψ → 0`
argument, which is beyond the text and deferred (see the source map).
-/

namespace LS.RamseyRevisited

open MeasureTheory ProbabilityTheory Filter Topology

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The history `(s₀, …, sₙ, s)`: the history `h` up to date `n` extended by the state `s`. -/
def tmExt {n : ℕ} (h : Π _ : Finset.Iic n, S) (s : S) : Π _ : Finset.Iic (n + 1), S :=
  fun j => if hj : j.1 ≤ n then h ⟨j.1, Finset.mem_Iic.2 hj⟩ else s

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The restriction of a path to dates `≤ n + 1` is its restriction to dates `≤ n` extended by
`ωₙ₊₁`. -/
theorem tm_frestrictLe_succ (n : ℕ) (ω : ℕ → S) :
    Preorder.frestrictLe (π := fun _ => S) (n + 1) ω =
      tmExt (Preorder.frestrictLe (π := fun _ => S) n ω) (ω (n + 1)) := by
  funext j
  simp only [tmExt, Preorder.frestrictLe_apply]
  split_ifs with hj
  · rfl
  · have h1 : j.1 = n + 1 := by have := Finset.mem_Iic.1 j.2; omega
    rw [h1]

omit [Fintype S] in
/-- **The one-step identity is a martingale** (LS, (20.3.13), p. 867). If
`mₙ(h) = ∫ mₙ₊₁(h, s) κₙ(h, ds)` for every history `h`, the process
`Mₙ(ω) = mₙ(ω₀, …, ωₙ)` is a martingale for the natural filtration under the path measure
`trajMeasure μ₀ κ`. -/
theorem tm_martingale [Finite S] {κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, S) S}
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (m : (n : ℕ) → (Π _ : Finset.Iic n, S) → ℝ)
    (hm : ∀ n h, m n h = ∫ s, m (n + 1) (tmExt h s) ∂(κ n h)) :
    Martingale (fun n ω => m n (Preorder.frestrictLe (π := fun _ => S) n ω))
      Filtration.piLE (Kernel.trajMeasure (X := fun _ => S) μ₀ κ) := by
  have : Fintype S := Fintype.ofFinite S
  set μ := Kernel.trajMeasure (X := fun _ => S) μ₀ κ with hμ
  have hmm : ∀ n, Measurable (m n) := fun n => measurable_of_countable _
  have hfr : ∀ n, Measurable[Filtration.piLE (X := fun _ : ℕ => S) n]
      (Preorder.frestrictLe (π := fun _ => S) n) := by
    intro n
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact comap_measurable _
  have hadp : StronglyAdapted Filtration.piLE
      (fun n ω => m n (Preorder.frestrictLe (π := fun _ => S) n ω)) :=
    fun n => ((hmm n).comp (hfr n)).stronglyMeasurable
  have hint : ∀ n, Integrable (fun ω => m n (Preorder.frestrictLe (π := fun _ => S) n ω)) μ := by
    intro n
    refine Integrable.of_bound ((hmm n).comp
      (Preorder.measurable_frestrictLe n)).aestronglyMeasurable (∑ h, |m n h|)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun h => |m n h|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)
  refine martingale_nat hadp hint fun i => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le i) (hint (i + 1))
    (fun _ _ _ => (hint i).integrableOn) ?_ (hadp i).aestronglyMeasurable
  intro A hA _
  rw [Filtration.piLE_eq_comap_frestrictLe] at hA
  obtain ⟨T, hT, rfl⟩ := hA
  set Φ : (ℕ → S) → (Π _ : Finset.Iic i, S) × S :=
    fun ω => (Preorder.frestrictLe (π := fun _ => S) i ω, ω (i + 1)) with hΦ
  have hΦm : Measurable Φ := (Preorder.measurable_frestrictLe i).prodMk (measurable_pi_apply _)
  set F : (Π _ : Finset.Iic i, S) × S → ℝ := fun p => m (i + 1) (tmExt p.1 p.2) with hF
  have hFm : Measurable F := measurable_of_countable _
  have hpre : (Preorder.frestrictLe (π := fun _ => S) i ⁻¹' T : Set (ℕ → S)) =
      Φ ⁻¹' (T ×ˢ Set.univ) := by
    ext ω; simp [hΦ]
  have hM1 : (fun ω => m (i + 1) (Preorder.frestrictLe (π := fun _ => S) (i + 1) ω)) =
      fun ω => F (Φ ω) := by
    funext ω
    rw [tm_frestrictLe_succ]
  have hc := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => S) (μ₀ := μ₀) (κ := κ) (a := i)
  have hmap := Preorder.measurable_frestrictLe (X := fun _ : ℕ => S) i
  calc ∫ ω in Preorder.frestrictLe i ⁻¹' T, m i (Preorder.frestrictLe i ω) ∂μ
      = ∫ h in T, m i h ∂(μ.map (Preorder.frestrictLe (π := fun _ => S) i)) := by
        rw [setIntegral_map hT (hmm i).aestronglyMeasurable hmap.aemeasurable]
    _ = ∫ h in T, ∫ s, F (h, s) ∂(κ i h) ∂(μ.map (Preorder.frestrictLe (π := fun _ => S) i)) := by
        refine setIntegral_congr_fun hT fun h _ => ?_
        simp only [hF]
        exact hm i h
    _ = ∫ p in T ×ˢ Set.univ, F p ∂((μ.map (Preorder.frestrictLe (π := fun _ => S) i)) ⊗ₘ κ i) := by
        rw [Measure.setIntegral_compProd hT MeasurableSet.univ Integrable.of_finite.integrableOn]
        simp only [Measure.restrict_univ]
    _ = ∫ p in T ×ˢ Set.univ, F p ∂(μ.map Φ) := by rw [hμ, hc]
    _ = ∫ ω in Preorder.frestrictLe i ⁻¹' T,
          m (i + 1) (Preorder.frestrictLe (π := fun _ => S) (i + 1) ω) ∂μ := by
        rw [setIntegral_map (hT.prod MeasurableSet.univ) hFm.aestronglyMeasurable
          hΦm.aemeasurable, ← hpre, hM1]

/-- For a Markov kernel on the finite state space with singleton masses `q(s|h)`, the integral
in `tm_martingale` is the finite sum `∑ₛ q(s|h) f(s)`. -/
theorem tm_integral_eq_sum {α : Type*} [MeasurableSpace α] {κ : Kernel α S} [IsMarkovKernel κ]
    {q : α → S → ℝ} (hq : ∀ a s, (κ a).real {s} = q a s) (f : S → ℝ) (a : α) :
    ∫ s, f s ∂(κ a) = ∑ s, q a s * f s := by
  rw [integral_fintype Integrable.of_finite]
  simp only [hq, smul_eq_mul]

/-- The measure on the finite state space with weights `q(s)`: `∑ₛ q(s)δₛ`. -/
noncomputable def tmMeasure (q : S → ℝ) : Measure S :=
  ∑ s, ENNReal.ofReal (q s) • Measure.dirac s

/-- The kernel of the history-dependent weights `q(·|h)` at date `n`. -/
noncomputable def tmKernel (q : (n : ℕ) → (Π _ : Finset.Iic n, S) → S → ℝ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, S) S :=
  Kernel.ofFunOfCountable fun h => tmMeasure (q n h)

/-- The mass of a singleton under the Dirac sum. -/
theorem tm_measure_singleton (q : S → ℝ) (s : S) :
    tmMeasure q {s} = ENNReal.ofReal (q s) := by
  classical
  simp only [tmMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton s), smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    have hb' : b ∉ ({s} : Set S) := hb
    simp [hb']
  · simp

/-- Weights that are nonnegative and sum to one define a Markov kernel (LS, p. 867, footnote 4:
`Π̌` is a legitimate transition matrix). -/
theorem tm_isMarkov {q : (n : ℕ) → (Π _ : Finset.Iic n, S) → S → ℝ}
    (hq0 : ∀ n h s, 0 ≤ q n h s) (hq1 : ∀ n h, ∑ s, q n h s = 1) (n : ℕ) :
    IsMarkovKernel (tmKernel q n) := by
  classical
  refine ⟨fun h => ⟨?_⟩⟩
  change tmMeasure (q n h) Set.univ = 1
  have : (Set.univ : Set S) = ⋃ s ∈ (Finset.univ : Finset S), {s} := by ext; simp
  rw [this, measure_biUnion_finset (fun a _ b _ hab => by simpa using hab)
    (fun s _ => MeasurableSet.singleton s)]
  simp only [tm_measure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hq0 n h s), hq1, ENNReal.ofReal_one]

/-- The kernel `tmKernel q n` has singleton masses `q(s|h)`. -/
theorem tm_tmKernel_real {q : (n : ℕ) → (Π _ : Finset.Iic n, S) → S → ℝ}
    (hq0 : ∀ n h s, 0 ≤ q n h s) (n : ℕ) (h : Π _ : Finset.Iic n, S) (s : S) :
    (tmKernel q n h).real {s} = q n h s := by
  classical
  simp only [measureReal_def, tmKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]
  rw [tm_measure_singleton, ENNReal.toReal_ofReal (hq0 n h s)]

/-- For any nonnegative weights summing to one (for instance the twisted `Π̌` of `arTwist`
along a plan) there is a family of Markov kernels with exactly these singleton masses, so the
hypotheses of `tm_converges` can be met. -/
theorem tm_kernel_exists {q : (n : ℕ) → (Π _ : Finset.Iic n, S) → S → ℝ}
    (hq0 : ∀ n h s, 0 ≤ q n h s) (hq1 : ∀ n h, ∑ s, q n h s = 1) :
    ∃ κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, S) S,
      (∀ n, IsMarkovKernel (κ n)) ∧ ∀ n h s, (κ n h).real {s} = q n h s :=
  ⟨tmKernel q, tm_isMarkov hq0 hq1, tm_tmKernel_real hq0⟩

/-- **Martingale convergence for `V_x`** (LS, p. 868, footnote 5). Let the history-dependent
weights `q(s|h)` be nonnegative and sum to one (the twisted kernel `Π̌` along the plan). Let
`mₙ(h) = V_x(xₙ(h), sₙ)` satisfy the risk-adjusted martingale identity (20.3.13)
`mₙ(h) = ∑ₛ q(s|h)mₙ₊₁(h, s)` and be nonpositive, as in the quasi-linear remark. Then, almost
surely under the path measure, `V_x(xₜ, sₜ)` converges. -/
theorem tm_converges {κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, S) S}
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    {q : (n : ℕ) → (Π _ : Finset.Iic n, S) → S → ℝ} (hq : ∀ n h s, (κ n h).real {s} = q n h s)
    (m : (n : ℕ) → (Π _ : Finset.Iic n, S) → ℝ)
    (h2013 : ∀ n h, m n h = ∑ s, q n h s * m (n + 1) (tmExt h s)) (hneg : ∀ n h, m n h ≤ 0) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ => S) μ₀ κ), ∃ c,
      Tendsto (fun n => m n (Preorder.frestrictLe (π := fun _ => S) n ω)) atTop (𝓝 c) := by
  have hmart := tm_martingale μ₀ (fun n h => -m n h) fun n h => by
    rw [tm_integral_eq_sum (hq n) _ h, h2013 n h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hconv := LS.OptimalTaxation.am_doob hmart fun n ω => by
    simpa using hneg n (Preorder.frestrictLe (π := fun _ => S) n ω)
  filter_upwards [hconv] with ω ⟨c, hc⟩
  exact ⟨-c, by simpa using hc.neg⟩

end LS.RamseyRevisited

set_option linter.style.longLine false
#print axioms LS.RamseyRevisited.eq_20_2_8
#print axioms LS.RamseyRevisited.eq_20_2_13
#print axioms LS.RamseyRevisited.lr_special_cases
#print axioms LS.RamseyRevisited.lr_time0_differs
#print axioms LS.RamseyRevisited.lr_time_invariant
#print axioms LS.RamseyRevisited.lr_arrow_prices
#print axioms LS.RamseyRevisited.lr_arrow_price0_iff
#print axioms LS.RamseyRevisited.lr_agrees_16_12_4
#print axioms LS.RamseyRevisited.lr_agrees_16_12_5
#print axioms LS.RamseyRevisited.lr_x_resolvent
#print axioms LS.RamseyRevisited.crObj
#print axioms LS.RamseyRevisited.crUB
#print axioms LS.RamseyRevisited.crAttains
#print axioms LS.RamseyRevisited.crBellmanUB
#print axioms LS.RamseyRevisited.cr_core_dir
#print axioms LS.RamseyRevisited.cr_core_n
#print axioms LS.RamseyRevisited.eq_20_2_17
#print axioms LS.RamseyRevisited.eq_20_2_15
#print axioms LS.RamseyRevisited.cr_foc_n
#print axioms LS.RamseyRevisited.cr_deriv_ret
#print axioms LS.RamseyRevisited.cr_deriv_imp
#print axioms LS.RamseyRevisited.eq_20_2_16
#print axioms LS.RamseyRevisited.cr_foc_pair
#print axioms LS.RamseyRevisited.eq_20_2_18
#print axioms LS.RamseyRevisited.eq_20_2_19
#print axioms LS.RamseyRevisited.eq_20_2_20
#print axioms LS.RamseyRevisited.cr_degenerate
#print axioms LS.RamseyRevisited.cr_strictConcave_injOn
#print axioms LS.RamseyRevisited.cr_concave_not_injective
#print axioms LS.RamseyRevisited.crPlanU
#print axioms LS.RamseyRevisited.crPlanTail
#print axioms LS.RamseyRevisited.cr_value_along_plan
#print axioms LS.RamseyRevisited.cr_remark_value
#print axioms LS.RamseyRevisited.qiPhi
#print axioms LS.RamseyRevisited.qiV
#print axioms LS.RamseyRevisited.qiRet
#print axioms LS.RamseyRevisited.qiImp
#print axioms LS.RamseyRevisited.qiD
#print axioms LS.RamseyRevisited.qiN
#print axioms LS.RamseyRevisited.qiX
#print axioms LS.RamseyRevisited.qi_primitives
#print axioms LS.RamseyRevisited.qi_G_exists
#print axioms LS.RamseyRevisited.qi_phi_ge
#print axioms LS.RamseyRevisited.qi_phi_tangent
#print axioms LS.RamseyRevisited.qi_bellmanUB
#print axioms LS.RamseyRevisited.qi_attains
#print axioms LS.RamseyRevisited.qi_hasDerivAt
#print axioms LS.RamseyRevisited.qi_deriv_injOn
#print axioms LS.RamseyRevisited.qi_eq_20_2_16
#print axioms LS.RamseyRevisited.qi_envelope
#print axioms LS.RamseyRevisited.qi_time0
#print axioms LS.RamseyRevisited.qi_degenerate
#print axioms LS.RamseyRevisited.qi_remark
#print axioms LS.RamseyRevisited.qi_printed_sign_false
#print axioms LS.RamseyRevisited.eq_20_3_2
#print axioms LS.RamseyRevisited.eq_20_3_3
#print axioms LS.RamseyRevisited.eq_20_3_4
#print axioms LS.RamseyRevisited.eq_20_3_5
#print axioms LS.RamseyRevisited.eq_20_3_8
#print axioms LS.RamseyRevisited.eq_20_3_6
#print axioms LS.RamseyRevisited.ar_measurability
#print axioms LS.RamseyRevisited.arObj
#print axioms LS.RamseyRevisited.arFeasible
#print axioms LS.RamseyRevisited.arUB
#print axioms LS.RamseyRevisited.arAttains
#print axioms LS.RamseyRevisited.arTime0UB
#print axioms LS.RamseyRevisited.arTwist
#print axioms LS.RamseyRevisited.ar_twist_nonneg
#print axioms LS.RamseyRevisited.ar_twist_sum
#print axioms LS.RamseyRevisited.eq_20_3_13
#print axioms LS.RamseyRevisited.eq_20_3_12
#print axioms LS.RamseyRevisited.ar_foc_n_ql
#print axioms LS.RamseyRevisited.ar_eq_ql
#print axioms LS.RamseyRevisited.ar_tax_limit
#print axioms LS.RamseyRevisited.tmExt
#print axioms LS.RamseyRevisited.tm_frestrictLe_succ
#print axioms LS.RamseyRevisited.tm_martingale
#print axioms LS.RamseyRevisited.tm_integral_eq_sum
#print axioms LS.RamseyRevisited.tmMeasure
#print axioms LS.RamseyRevisited.tmKernel
#print axioms LS.RamseyRevisited.tm_measure_singleton
#print axioms LS.RamseyRevisited.tm_isMarkov
#print axioms LS.RamseyRevisited.tm_tmKernel_real
#print axioms LS.RamseyRevisited.tm_kernel_exists
#print axioms LS.RamseyRevisited.tm_converges
