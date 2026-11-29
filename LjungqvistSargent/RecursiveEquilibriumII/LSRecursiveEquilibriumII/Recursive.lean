/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumII.Technology
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Recursive competitive equilibrium with Arrow securities

Ljungqvist and Sargent (LS), §12.6–§12.9, pp. 486–496.

The exogenous event `s` follows a Markov chain on a finite set `S` with transition
probabilities `P s s'`, and technology is `A_t = s_t A_{t−1}` where the event `s` acts through
its value `sv s` (`rec_techLevel`, `eq_12_6_A`). The aggregate state is `X = [K, A, s]`, an
element of `ℝ × ℝ × S` (`X.1 = K`, `X.2.1 = A` last period's technology, `X.2.2 = s`); from `X`
and a choice `K'` the next state is `X' = [K', As, s']` (`RecEconomy.next`), so the induced
transition `Π(X'|X)` charges the states `next X K' s'` with probabilities `P s s'` and sums over
`X'` are sums over `s'`.

* The planner (§12.7): feasibility (12.7.2), the first-order conditions (12.7.5) derived from
  the first-order conditions of (12.7.1) and the envelope condition of footnote 4
  (`eq_12_7_5a`, `eq_12_7_5b`), and the envelope condition itself by the Benveniste–Scheinkman
  argument (`footnote_12_4`).
* Firms (§12.8.4–§12.8.5): zero profits (12.8.9) are (12.4.9) with `q = 1`; (12.8.11) from the
  linear-profit lemma (`eq_12_8_11`).
* The definition of a recursive competitive equilibrium with Arrow securities (p. 495,
  `RecEconomy.IsRCE`), the market-clearing law of motion (12.9.1)–(12.9.5) (`eq_12_9_3`), and
  the verification of §12.9.2: the planner's policy and the prices read off it, with the
  household's rules (12.9.7), form a recursive competitive equilibrium (`theorem_12_9_2`).

Corrections (all in `docs/corrections.md`):
* item b of the definition and (12.9.6a, b) omit the current event `s`: the type I firm's
  zero-profit conditions (12.8.9) are `r = AsF_k`, `w = AsF_n` (`rce_printed_12_9_6ab_false`);
* (12.9.6c) carries a spurious factor `[A′s′F_K(X′) + 1 − δ]`: the Arrow price is
  `Q(X′|X) = βΠ(X′|X)U_c(X′)/U_c(X)`, as (12.8.6b) and (12.5.3b) require; with the printed
  factor (12.8.11) fails (`rce_printed_12_9_6c_false`).

Departure: item a (the household's Bellman equation (12.8.2)) is checked, as §12.9.2 says,
through the household's first-order conditions (12.8.6) and its budget constraint (12.8.3) at
the equilibrium wealth `a = [r(X) + 1 − δ]K` of (12.9.1b); the definition is stated on a set
`D` of states (e.g. `K, A > 0`) where the first-order conditions are meaningful.
-/

namespace LS.RecursiveEquilibriumII

variable {S : Type*}

/-- LS, §12.6.1, p. 487: the technology level `A_t(sᵗ) = s_t A_{t−1}(s^{t−1})` along a history
(newest event first, `s₀` given), starting from `A₀ = s₀A₋₁`. -/
noncomputable def rec_techLevel (sv : S → ℝ) (Aneg1 : ℝ) (s0 : S) : List S → ℝ
  | [] => sv s0 * Aneg1
  | s :: h => sv s * rec_techLevel sv Aneg1 s0 h

/-- LS, §12.6.1, p. 487: `A_t(sᵗ) = s₀s₁⋯s_t A₋₁`. -/
theorem eq_12_6_A (sv : S → ℝ) (Aneg1 : ℝ) (s0 : S) (h : List S) :
    rec_techLevel sv Aneg1 s0 h = (h.map sv).prod * sv s0 * Aneg1 := by
  induction h with
  | nil => simp [rec_techLevel]
  | cons s h ih =>
    simp only [rec_techLevel, ih, List.map_cons, List.prod_cons]
    ring

/-- LS, §12.6–§12.9, pp. 486–496: the primitives of the recursive stochastic growth model:
discount factor, depreciation, the value `sv s` of the event `s`, Markov transition
probabilities `P s s'`, marginal utilities and production with its partial derivatives. -/
structure RecEconomy (S : Type*) where
  /-- The discount factor. -/
  β : ℝ
  /-- The depreciation rate. -/
  δ : ℝ
  /-- The value of the event `s` multiplying technology, `A_t = s_t A_{t−1}`. -/
  sv : S → ℝ
  /-- Markov transition probabilities `π(s'|s)`. -/
  P : S → S → ℝ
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

namespace RecEconomy

variable (M : RecEconomy S)

/-- LS, (12.7.2b), p. 488: the next state `X' = [K', As, s']`. -/
def next (X : ℝ × ℝ × S) (K' : ℝ) (s' : S) : ℝ × ℝ × S := (K', X.2.1 * M.sv X.2.2, s')

/-- Current technology `As` at the state `X = [K, A, s]`. -/
def tfp (X : ℝ × ℝ × S) : ℝ := X.2.1 * M.sv X.2.2

/-- LS, (12.7.4a), p. 488: `U_c(X) = u_c(Ω^C(X), 1 − Ω^N(X))`. -/
def PUc (OC ON : ℝ × ℝ × S → ℝ) (X : ℝ × ℝ × S) : ℝ := M.uc (OC X) (1 - ON X)

/-- LS, (12.7.4b), p. 488: `U_ℓ(X) = u_ℓ(Ω^C(X), 1 − Ω^N(X))`. -/
def PUl (OC ON : ℝ × ℝ × S → ℝ) (X : ℝ × ℝ × S) : ℝ := M.ul (OC X) (1 - ON X)

/-- LS, (12.7.2a), (12.7.5a), (12.7.5b), pp. 488–489: the planner's policies
`Ω^C, Ω^N, Ω^K` satisfy feasibility with equality and the first-order conditions at every
state of `D`. -/
def PlannerRec [Fintype S] (D : Set (ℝ × ℝ × S)) (OC ON OK : ℝ × ℝ × S → ℝ) : Prop :=
  (∀ X ∈ D, OK X + OC X = M.tfp X * M.F X.1 (ON X) + (1 - M.δ) * X.1) ∧
  (∀ X ∈ D, M.PUl OC ON X = M.PUc OC ON X * M.tfp X * M.Fn X.1 (ON X)) ∧
  (∀ X ∈ D, 1 = M.β * ∑ s', M.P X.2.2 s' *
    (M.PUc OC ON (M.next X (OK X) s') / M.PUc OC ON X) *
    (M.tfp (M.next X (OK X) s') * M.Fk (OK X) (ON (M.next X (OK X) s')) + (1 - M.δ)))

/-! ## The planner (§12.7) -/

/-- LS, (12.7.5a), p. 489: the first-order conditions of (12.7.1) for `C` and `N`,
`u_c = λ` and `u_ℓ = λAsF_n` (with `λ` the multiplier on (12.7.2a)), give
`U_ℓ(X) = U_c(X)AsF_n(X)`. -/
theorem eq_12_7_5a {uc ul lam As Fn : ℝ} (hC : uc = lam) (hN : ul = lam * As * Fn) :
    ul = uc * As * Fn := by
  rw [hN, hC]

/-- LS, (12.7.5b) and footnote 4, p. 489: the first-order condition of (12.7.1) for `K'`,
`U_c(X) = β Σ π(s'|s) v_K(X')`, and the envelope condition
`v_K(X') = U_c(X')[A's'F_k(X') + 1 − δ]` give
`1 = β Σ Π(X'|X) [U_c(X')/U_c(X)] [A's'F_K(X') + 1 − δ]`. -/
theorem eq_12_7_5b [Fintype S] {β δ Uc : ℝ} {P vK Uc' R' : S → ℝ} (hU : Uc ≠ 0)
    (hK : Uc = β * ∑ s', P s' * vK s') (henv : ∀ s', vK s' = Uc' s' * (R' s' + (1 - δ))) :
    1 = β * ∑ s', P s' * (Uc' s' / Uc) * (R' s' + (1 - δ)) := by
  have h : β * ∑ s', P s' * (Uc' s' / Uc) * (R' s' + (1 - δ)) =
      (β * ∑ s', P s' * vK s') / Uc := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [henv s]
    field_simp
  rw [h, ← hK, div_self hU]

/-- LS, footnote 4, p. 489 (the envelope condition, by the Benveniste–Scheinkman argument):
let `v` be the value function and `W(K̃) = u(ÃsF(K̃, N) + (1 − δ)K̃ − K', 1 − N) + β(…)` the value
of keeping the optimal `N, K'` at the state `K̃` while consumption absorbs the change. If
`W ≤ v` near `K`, `W(K) = v(K)` and both are differentiable, then
`v_K(K, A, s) = U_c(X)[AsF_k(X) + 1 − δ]`. -/
theorem footnote_12_4 {u : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {K N K' As δ cont uc Fk dv : ℝ}
    (hu : HasDerivAt (fun x => u x (1 - N)) uc (As * F K N + (1 - δ) * K - K'))
    (hF : HasDerivAt (fun x => F x N) Fk K) (hv : HasDerivAt v dv K)
    (hle : ∀ᶠ x in nhds K, u (As * F x N + (1 - δ) * x - K') (1 - N) + cont ≤ v x)
    (heq : u (As * F K N + (1 - δ) * K - K') (1 - N) + cont = v K) :
    dv = uc * (As * Fk + (1 - δ)) := by
  have hc : HasDerivAt (fun x => As * F x N + (1 - δ) * x - K') (As * Fk + (1 - δ) * 1) K :=
    ((hF.const_mul As).add ((hasDerivAt_id K).const_mul (1 - δ))).sub_const K'
  have hW : HasDerivAt (fun x => u (As * F x N + (1 - δ) * x - K') (1 - N) + cont)
      (uc * (As * Fk + (1 - δ) * 1)) K := by
    have h := hu.comp K hc
    exact h.add_const cont
  have hmin : IsLocalMin (fun x => v x - (u (As * F x N + (1 - δ) * x - K') (1 - N) + cont)) K := by
    filter_upwards [hle] with x hx
    simp only [heq, sub_self]
    linarith
  have h0 := hmin.hasDerivAt_eq_zero (hv.sub hW)
  rw [mul_one] at h0
  linarith

/-! ## Firms (§12.8.4–§12.8.5) -/

/-- LS, (12.8.10)–(12.8.11), p. 492: the type II firm's problem
`max_{k'} k'{−1 + Σ Q(X'|X)[r(X') + 1 − δ]}` has a positive finite solution iff
`1 = Σ Q(X'|X)[r(X') + 1 − δ]`. -/
theorem eq_12_8_11 [Fintype S] {δ : ℝ} {Q r' : S → ℝ} :
    (∃ x > 0, ∀ y ≥ 0, (-1 + ∑ s', Q s' * (r' s' + (1 - δ))) * y ≤
        (-1 + ∑ s', Q s' * (r' s' + (1 - δ))) * x) ↔
      1 = ∑ s', Q s' * (r' s' + (1 - δ)) := by
  rw [tech_linear_profit_iff]
  constructor <;> intro h <;> linarith

/-! ## Recursive competitive equilibrium (§12.9) -/

/-- LS, (12.9.1b), p. 493: the equilibrium wealth `a = [r(X) + 1 − δ]K` at the state `X`. -/
def abar (r : ℝ × ℝ × S → ℝ) (X : ℝ × ℝ × S) : ℝ := (r X + (1 - M.δ)) * X.1

/-- LS, Definition, p. 495 (corrected in item b): a recursive competitive equilibrium with
Arrow securities on a set of states `D`: prices `r, w, Q`, a perceived law of motion `G` (with
`π̂ = π`, item e, built in), and household rules `σ^c, σ^n, σ^a` such that at every `X ∈ D`,
at the equilibrium wealth `a = [r(X) + 1 − δ]K`,
(a) the household's first-order conditions (12.8.6a, b), its budget (12.8.3) with equality, and
asset-market clearing (12.9.1a) hold;
(b) `r(X) = AsF_k(K, σ^n)`, `w(X) = AsF_n(K, σ^n)`;
(c) (12.8.11) holds;
(d) `G` satisfies (12.9.5). -/
def IsRCE [Fintype S] (D : Set (ℝ × ℝ × S)) (r w : ℝ × ℝ × S → ℝ) (Q : ℝ × ℝ × S → S → ℝ)
    (G : ℝ × ℝ × S → ℝ) (σc σn : ℝ → ℝ × ℝ × S → ℝ) (σa : ℝ → ℝ × ℝ × S → S → ℝ) : Prop :=
  ∀ X ∈ D,
    M.ul (σc (M.abar r X) X) (1 - σn (M.abar r X) X) =
      M.uc (σc (M.abar r X) X) (1 - σn (M.abar r X) X) * w X ∧
    (∀ s', Q X s' = M.β * (M.uc (σc (σa (M.abar r X) X s') (M.next X (G X) s'))
        (1 - σn (σa (M.abar r X) X s') (M.next X (G X) s')) /
          M.uc (σc (M.abar r X) X) (1 - σn (M.abar r X) X)) * M.P X.2.2 s') ∧
    σc (M.abar r X) X + ∑ s', Q X s' * σa (M.abar r X) X s' =
      w X * σn (M.abar r X) X + M.abar r X ∧
    (∀ s', σa (M.abar r X) X s' = M.abar r (M.next X (G X) s')) ∧
    r X = M.tfp X * M.Fk X.1 (σn (M.abar r X) X) ∧
    w X = M.tfp X * M.Fn X.1 (σn (M.abar r X) X) ∧
    1 = ∑ s', Q X s' * (r (M.next X (G X) s') + (1 - M.δ)) ∧
    G X = M.tfp X * M.F X.1 (σn (M.abar r X) X) + (1 - M.δ) * X.1 - σc (M.abar r X) X

/-- LS, (12.9.2)–(12.9.4), pp. 493–494: market clearing. If the household's budget holds with
equality at `a = [r(X) + 1 − δ]K` with the portfolio `a(X') = [r(X') + 1 − δ]K'` (12.9.1), the
type II firm breaks even (12.8.11) and factors are paid their marginal products (12.8.9), then
by Euler's theorem the law of motion is `K' = AsF(K, σ^n) + (1 − δ)K − σ^c`. -/
theorem eq_12_9_3 [Fintype S] {r w : ℝ × ℝ × S → ℝ} {Q : ℝ × ℝ × S → S → ℝ} {X : ℝ × ℝ × S}
    {K' c n : ℝ} (hbud : c + ∑ s', Q X s' * ((r (M.next X K' s') + (1 - M.δ)) * K') =
      w X * n + M.abar r X)
    (hc : 1 = ∑ s', Q X s' * (r (M.next X K' s') + (1 - M.δ)))
    (hr : r X = M.tfp X * M.Fk X.1 n) (hw : w X = M.tfp X * M.Fn X.1 n)
    (heuler : M.F X.1 n = M.Fk X.1 n * X.1 + M.Fn X.1 n * n) :
    K' = M.tfp X * M.F X.1 n + (1 - M.δ) * X.1 - c := by
  have h1 : ∑ s', Q X s' * ((r (M.next X K' s') + (1 - M.δ)) * K') = K' := by
    calc ∑ s', Q X s' * ((r (M.next X K' s') + (1 - M.δ)) * K')
        = (∑ s', Q X s' * (r (M.next X K' s') + (1 - M.δ))) * K' := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = K' := by rw [← hc, one_mul]
  rw [h1] at hbud
  rw [heuler]
  simp only [abar, hr, hw] at hbud
  linarith

/-- LS, (12.9.6)–(12.9.7) and §12.9.2, pp. 495–496 (with (12.9.6) corrected): the theorem the
text leaves as an exercise. If the planner's policies satisfy (12.7.2a) and (12.7.5) on a set
`D` of states and the technology satisfies Euler's theorem on `D`, then `G = Ω^K`, the prices
`r(X) = AsF_k(X)`, `w(X) = AsF_n(X)`,
`Q(X'|X) = βπ(s'|s)U_c(X')/U_c(X)`, the household rules `σ^c = Ω^C`, `σ^n = Ω^N` (12.9.7) and
the portfolio `σ^a(a, X; X') = [r(X') + 1 − δ]Ω^K(X)` form a recursive competitive
equilibrium. -/
theorem theorem_12_9_2 [Fintype S] {D : Set (ℝ × ℝ × S)} {OC ON OK : ℝ × ℝ × S → ℝ}
    (hP : M.PlannerRec D OC ON OK)
    (heuler : ∀ X ∈ D, M.F X.1 (ON X) = M.Fk X.1 (ON X) * X.1 + M.Fn X.1 (ON X) * ON X) :
    let r : ℝ × ℝ × S → ℝ := fun X => M.tfp X * M.Fk X.1 (ON X)
    let w : ℝ × ℝ × S → ℝ := fun X => M.tfp X * M.Fn X.1 (ON X)
    let Q : ℝ × ℝ × S → S → ℝ := fun X s' =>
      M.β * (M.PUc OC ON (M.next X (OK X) s') / M.PUc OC ON X) * M.P X.2.2 s'
    M.IsRCE D r w Q OK (fun _ X => OC X) (fun _ X => ON X)
      (fun _ X s' => M.abar r (M.next X (OK X) s')) := by
  intro r w Q X hX
  have hc : 1 = ∑ s', Q X s' * (r (M.next X (OK X) s') + (1 - M.δ)) := by
    refine (hP.2.2 X hX).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Q, r, next]
    ring
  refine ⟨?_, fun s' => rfl, ?_, fun s' => rfl, rfl, rfl, hc, ?_⟩
  · exact hP.2.1 X hX |>.trans (by simp only [PUc, w]; ring)
  · have h1 : ∑ s', Q X s' * M.abar r (M.next X (OK X) s') = OK X := by
      calc ∑ s', Q X s' * M.abar r (M.next X (OK X) s')
          = (∑ s', Q X s' * (r (M.next X (OK X) s') + (1 - M.δ))) * OK X := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ => by simp only [abar, next]; ring
        _ = OK X := by rw [← hc, one_mul]
    rw [h1]
    have hf := hP.1 X hX
    rw [heuler X hX] at hf
    simp only [abar, w, r]
    linarith
  · have hf := hP.1 X hX
    linarith

/-- LS, Definition item b and (12.9.6a, b), p. 495 (printed error): the printed prices
`r(X) = AF_k`, `w(X) = AF_n` omit the current event `s`. Whenever `s ≠ 1` and `AF_k ≠ 0`
(resp. `AF_n ≠ 0`) they violate the type I firm's zero-profit conditions (12.8.9)
`r = AsF_k`, `w = AsF_n`. -/
theorem rce_printed_12_9_6ab_false {A s Fk Fn : ℝ} (hs : s ≠ 1) :
    (A * Fk ≠ 0 → A * Fk ≠ A * s * Fk) ∧ (A * Fn ≠ 0 → A * Fn ≠ A * s * Fn) := by
  constructor
  · intro h he
    apply hs
    have : A * Fk * (s - 1) = 0 := by linear_combination -he
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 h
    · linarith
  · intro h he
    apply hs
    have : A * Fn * (s - 1) = 0 := by linear_combination -he
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 h
    · linarith

/-- LS, (12.9.6c), p. 495 (printed error): the printed Arrow price
`Q(X'|X) = βΠ(X'|X)[U_c(X')/U_c(X)][A's'F_K(X') + 1 − δ]` violates the type II firm's
zero-profit condition (12.8.11). In a deterministic steady state (one event, `Π = 1`,
`U_c(X') = U_c(X)`) with gross return `R = A's'F_K + 1 − δ` and `βR = 1` — which is
(12.7.5b) — the printed price makes `Σ Q[r' + 1 − δ] = R ≠ 1` whenever `β ≠ 1`; the corrected
price `βU_c(X')/U_c(X)` gives `1`. -/
theorem rce_printed_12_9_6c_false {β R U : ℝ} (hU : U ≠ 0) (hβ1 : β ≠ 1) (hR : β * R = 1) :
    β * 1 * (U / U) * R * R ≠ 1 ∧ β * 1 * (U / U) * R = 1 := by
  rw [div_self hU]
  constructor
  · intro h
    apply hβ1
    have hR1 : R = 1 := by linear_combination h - R * hR
    rw [hR1, mul_one] at hR
    exact hR
  · linear_combination hR

end RecEconomy

end LS.RecursiveEquilibriumII
