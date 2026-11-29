/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import LSOptimalTaxation.Exercises5

/-!
# Exercise 16.11: a Lucas–Stokey economy with a consumption tax (LS, pp. 750–752)

Ljungqvist and Sargent (LS), Exercise 16.11: `u = c + H(l)`, `y = n = 1 − l`, a consumption tax
`τ^c` and history-contingent debt; `g = .1` except at `t = 2`, where `g = .2` or `.1` with
probability `.5` each. States `1, …, 5` = `(0, g_L), (1, g_L), (2, g_L), (2, g_H), (t ≥ 3, g_L)` are
`Fin 5` values `0, …, 4`.

* (a) The chain: `π₀ = e₁`, `P(1,2) = 1`, `P(2,3) = P(2,4) = 1/2`, `P(3,5) = P(4,5) = P(5,5) = 1`
  (`exercise_16_11_a`). (b) The probability of a history: `Π_1 = 1` on `(1, 2)`, and for `t ≥ 2`
  exactly the histories `(1, 2, 3, 5, …, 5)` and `(1, 2, 4, 5, …, 5)` have probability `1/2`, all
  others `0` (`exercise_16_11_b1`, `exercise_16_11_b`).
* The printed conditions `H(0) > 1, H(1) > 0` do not give an interior labour supply: a concave
  increasing `H` satisfying them can have `H' > 1` on `[0, 1]`, so that `H'(l) = 1/(1 + τ)` has no
  solution for any `τ ≥ 0` (`exercise_16_11_H_printed`); what is needed is
  `H'(1) < 1/(1 + τ) < H'(0)`, which gives a unique interior root (`exercise_16_11_H_interior`).
* (c–e) With `u_c = 1` the household's conditions give `H'(l_t) = 1/(1 + τ_t)` and the Arrow
  prices `p(s'|sᵗ) = βP(s, s')(1 + τ_t)/(1 + τ_{t+1})` (`exercise_16_11_e`).
* (f) Rolling over `b₀`: `τc = g + b₀(1 − ∑p)` and, where the tax is the same next period,
  `τc = g + (1 − β)b₀` (`exercise_16_11_f`).
* (g, h) A constant tax `τ̄`: the expected purchases have present value
  `.1/(1 − β) + β²/20`, and the budget (2) is
  `b₀ = τ̄n/(1 − β) − (1 + τ̄)(.1/(1 − β) + β²/20)` (`exercise_16_11_g`); the state-contingent
  debt satisfies `b₃ = b₅` and `b₄ = b₃ − (1 + τ̄)(g_H − g_L) < b₃`: the securities pay less after
  the history `(1, 2, 4, 5, …)` than after `(1, 2, 3, 5, …)`, only at `t = 2`
  (`exercise_16_11_h`).
* (i–k) The implementability condition is `∑βᵗΠ[c − H'(l)n] = H'(l₀)b₀`
  (`exercise_16_11_i_impl`); the node conditions at `t ≥ 1` are those of `exercise_16_10_a`
  (independent of `g`, so `l` and `τ` are constant for `t ≥ 1`), and at `t = 0` the term
  `−ΦH''(l₀)b₀` is added (`exercise_16_11_i_zero`). A continuation of the Ramsey plan is not a
  Ramsey plan for an inherited debt `b ≠ 0` (`exercise_16_11_k`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, Exercise 16.11(a), p. 751: the transition matrix on the states
`(0, g_L), (1, g_L), (2, g_L), (2, g_H), (t ≥ 3, g_L)`. -/
noncomputable def exercise_16_11_P (i j : Fin 5) : ℝ :=
  if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ (j.val = 2 ∨ j.val = 3) then 1 / 2
  else if 2 ≤ i.val ∧ j.val = 4 then 1 else 0

/-- LS, Exercise 16.11(a), p. 751: the initial distribution, concentrated on `(0, g_L)`. -/
noncomputable def exercise_16_11_pi0 (i : Fin 5) : ℝ := if i.val = 0 then 1 else 0

/-- LS, Exercise 16.11(b), p. 751: the probability `Π_t` of the history `s_0, …, s_t`. -/
noncomputable def exercise_16_11_prob (s : ℕ → Fin 5) (t : ℕ) : ℝ :=
  exercise_16_11_pi0 (s 0) * ∏ i ∈ Finset.range t, exercise_16_11_P (s i) (s (i + 1))

/-- LS, Exercise 16.11(a), p. 751: `P` is a stochastic matrix and `π₀` a distribution. -/
theorem exercise_16_11_a :
    (∀ i j, 0 ≤ exercise_16_11_P i j) ∧ (∀ i, ∑ j, exercise_16_11_P i j = 1) ∧
      (∀ i, 0 ≤ exercise_16_11_pi0 i) ∧ ∑ i, exercise_16_11_pi0 i = 1 := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · unfold exercise_16_11_P; split_ifs <;> norm_num
  · rw [Fin.sum_univ_five]; fin_cases i <;> norm_num [exercise_16_11_P]
  · unfold exercise_16_11_pi0; split_ifs <;> norm_num
  · rw [Fin.sum_univ_five]; norm_num [exercise_16_11_pi0]

/-- LS, Exercise 16.11(b), p. 751: `Π_1(s_0, s_1) = 1` if `(s_0, s_1) = (1, 2)` and `0`
otherwise. -/
theorem exercise_16_11_b1 (s : ℕ → Fin 5) :
    exercise_16_11_prob s 1 = if (s 0).val = 0 ∧ (s 1).val = 1 then 1 else 0 := by
  unfold exercise_16_11_prob
  rw [Finset.prod_range_one]
  generalize s 0 = a
  generalize s 1 = b
  fin_cases a <;> fin_cases b <;> norm_num [exercise_16_11_P, exercise_16_11_pi0]

/-- LS, Exercise 16.11(b), p. 751: for `t ≥ 2`, `Π_t = 1/2` on the histories
`(1, 2, 3, 5, …, 5)` and `(1, 2, 4, 5, …, 5)` and `0` on every other history. -/
theorem exercise_16_11_b (s : ℕ → Fin 5) (t : ℕ) (ht : 2 ≤ t) :
    exercise_16_11_prob s t = if (s 0).val = 0 ∧ (s 1).val = 1 ∧
      ((s 2).val = 2 ∨ (s 2).val = 3) ∧ ∀ i, 3 ≤ i → i ≤ t → (s i).val = 4 then 1 / 2 else 0 := by
  have h4 : ∀ x y : Fin 5, 2 ≤ x.val → exercise_16_11_P x y = if y.val = 4 then 1 else 0 := by
    intro x y hx
    fin_cases x <;> fin_cases y <;> simp_all [exercise_16_11_P]
  induction t, ht using Nat.le_induction with
  | base =>
    have e : exercise_16_11_prob s 2 = exercise_16_11_pi0 (s 0) *
        exercise_16_11_P (s 0) (s 1) * exercise_16_11_P (s 1) (s 2) := by
      unfold exercise_16_11_prob
      rw [Finset.prod_range_succ, Finset.prod_range_one]; ring
    rw [e]
    have hv : ∀ i, 3 ≤ i → i ≤ 2 → (s i).val = 4 := fun i h1 h2 => by omega
    have hiff : ((s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
        ∀ i, 3 ≤ i → i ≤ 2 → (s i).val = 4) ↔
        ((s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3)) :=
      ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, hv⟩⟩
    simp only [hiff]
    generalize s 0 = a
    generalize s 1 = b
    generalize s 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      norm_num [exercise_16_11_P, exercise_16_11_pi0]
  | succ t ht ih =>
    have e : exercise_16_11_prob s (t + 1) =
        exercise_16_11_prob s t * exercise_16_11_P (s t) (s (t + 1)) := by
      unfold exercise_16_11_prob
      rw [Finset.prod_range_succ]; ring
    rw [e, ih]
    by_cases hc : (s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
        ∀ i, 3 ≤ i → i ≤ t → (s i).val = 4
    · have hst : 2 ≤ (s t).val := by
        rcases Nat.lt_or_ge t 3 with h | h
        · have : t = 2 := by omega
          subst this; rcases hc.2.2.1 with h' | h' <;> omega
        · have := hc.2.2.2 t h le_rfl; omega
      rw [h4 _ _ hst]
      by_cases hl : (s (t + 1)).val = 4
      · have hc' : (s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
            ∀ i, 3 ≤ i → i ≤ t + 1 → (s i).val = 4 := by
          refine ⟨hc.1, hc.2.1, hc.2.2.1, fun i h1 h2 => ?_⟩
          rcases Nat.lt_or_ge i (t + 1) with h | h
          · exact hc.2.2.2 i h1 (by omega)
          · rwa [show i = t + 1 by omega]
        rw [ite_eq_left hc, ite_eq_left hc',
          ite_eq_left hl]
        norm_num
      · have hc' : ¬ ((s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
            ∀ i, 3 ≤ i → i ≤ t + 1 → (s i).val = 4) := fun h =>
          hl (h.2.2.2 (t + 1) (by omega) le_rfl)
        rw [ite_eq_right hl, mul_zero, ite_eq_right hc']
    · have hc' : ¬ ((s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
          ∀ i, 3 ≤ i → i ≤ t + 1 → (s i).val = 4) := fun h =>
        hc ⟨h.1, h.2.1, h.2.2.1, fun i h1 h2 => h.2.2.2 i h1 (by omega)⟩
      rw [ite_eq_right hc, ite_eq_right hc', zero_mul]

/-- LS, Exercise 16.11, p. 751: the printed conditions on `H` do not deliver an interior labour
supply. `H(l) = 2 + 2l − l²/4` has `H' > 0`, `H'' < 0`, `H(0) > 1`, `H(1) > 0`, yet
`H'(l) = 2 − l/2 > 1 ≥ 1/(1 + τ)` on `[0, 1]` for every `τ ≥ 0`, so the household's condition
`H'(l) = 1/(1 + τ)` has no solution. -/
theorem exercise_16_11_H_printed :
    (∀ l : ℝ, HasDerivAt (fun x : ℝ => 2 + 2 * x - x ^ 2 / 4) (2 - l / 2) l) ∧
      (∀ l : ℝ, HasDerivAt (fun x : ℝ => 2 - x / 2) (-1 / 2) l) ∧
      (2 + 2 * 0 - (0 : ℝ) ^ 2 / 4 > 1) ∧ (2 + 2 * 1 - (1 : ℝ) ^ 2 / 4 > 0) ∧
      ∀ l τ : ℝ, 0 ≤ l → l ≤ 1 → 0 ≤ τ → 0 < 2 - l / 2 ∧ 2 - l / 2 ≠ 1 / (1 + τ) := by
  refine ⟨fun l => ?_, fun l => ?_, by norm_num, by norm_num, fun l τ h0 h1 hτ => ?_⟩
  · have := (((hasDerivAt_id' l).const_mul 2).const_add 2).sub ((hasDerivAt_pow 2 l).div_const 4)
    convert this using 1; push_cast; ring
  · have := ((hasDerivAt_id' l).div_const 2).const_sub 2
    convert this using 1; ring
  · refine ⟨by linarith, fun h => ?_⟩
    have : 1 / (1 + τ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

/-- LS, Exercise 16.11, p. 751: if `H'` is continuous and strictly decreasing on `[0, 1]` and
`H'(1) < a < H'(0)`, the household's condition `H'(l) = a` (`a = 1/(1 + τ)`) has exactly one
solution, and it lies in `(0, 1)`. -/
theorem exercise_16_11_H_interior {Hp : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn Hp (Set.Icc 0 1))
    (hd : StrictAntiOn Hp (Set.Icc 0 1)) (h1 : Hp 1 < a) (h0 : a < Hp 0) :
    ∃ l ∈ Set.Ioo (0 : ℝ) 1, Hp l = a ∧ ∀ l' ∈ Set.Icc (0 : ℝ) 1, Hp l' = a → l' = l := by
  obtain ⟨l, hl, hla⟩ := intermediate_value_Ioo' zero_le_one hc ⟨h1, h0⟩
  refine ⟨l, hl, hla, fun l' hl' h' => ?_⟩
  exact hd.injOn hl' (Set.Ioo_subset_Icc_self hl) (h'.trans hla.symm)

/-- LS, Exercise 16.11(c–e), p. 751: with `u_c = 1` and a consumption tax the household's
Arrow–Debreu conditions are `βᵗΠ_t = λq_t(1 + τ_t)` and `βᵗΠ_t H'(l_t) = λq_t` (wage one), so
`H'(l_t) = 1/(1 + τ_t)`; with `Π_{t+1} = Π_t P(s, s')` the Arrow price is
`p(s'|sᵗ) = q_{t+1}/q_t = βP(s, s')(1 + τ_t)/(1 + τ_{t+1})`. -/
theorem exercise_16_11_e {β lam pr Pss q q1 τ τ1 Hp : ℝ} (t : ℕ) (hβ : β ≠ 0)
    (hpr : pr ≠ 0) (hlam : lam ≠ 0) (h1 : 1 + τ ≠ 0) (h11 : 1 + τ1 ≠ 0)
    (hc : β ^ t * pr = lam * q * (1 + τ)) (hn : β ^ t * pr * Hp = lam * q)
    (hc1 : β ^ (t + 1) * (pr * Pss) = lam * q1 * (1 + τ1)) :
    Hp = 1 / (1 + τ) ∧ q1 / q = β * Pss * (1 + τ) / (1 + τ1) := by
  have hb : β ^ t * pr ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) hpr
  have hq : q ≠ 0 := by
    intro h; rw [h, mul_zero, zero_mul] at hc; exact hb hc
  constructor
  · rw [eq_div_iff h1]
    have : β ^ t * pr * (Hp * (1 + τ) - 1) = 0 := by
      linear_combination (1 + τ) * hn - hc
    linarith [(mul_eq_zero.1 this).resolve_left hb]
  · rw [div_eq_div_iff hq h11]
    have e : q1 * (1 + τ1) = β * Pss * q * (1 + τ) := by
      have : lam * (q1 * (1 + τ1) - β * Pss * q * (1 + τ)) = 0 := by
        rw [pow_succ] at hc1; linear_combination β * Pss * hc - hc1
      linarith [(mul_eq_zero.1 this).resolve_left hlam]
    linarith

/-- LS, Exercise 16.11(f), p. 752: rolling over `b₀`: the node budget
`g + b₀ = τc + ∑_{s'} p(s')b₀` gives `τc = g + b₀(1 − ∑p)` (the gross return on the debt is
`1/∑p`); where the tax is the same next period, `p = βP` and `∑p = β`, so `τc = g + (1 − β)b₀`,
increasing in `b₀`. -/
theorem exercise_16_11_f {S : Type*} [Fintype S] {β g b0 τc : ℝ} {p Pm : S → ℝ}
    (hbud : g + b0 = τc + ∑ s, p s * b0) :
    τc = g + b0 * (1 - ∑ s, p s) ∧
      ((∀ s, p s = β * Pm s) → ∑ s, Pm s = 1 → τc = g + (1 - β) * b0) := by
  have e : ∑ s, p s * b0 = b0 * ∑ s, p s := by rw [Finset.mul_sum]; simp [mul_comm]
  have h1 : τc = g + b0 * (1 - ∑ s, p s) := by rw [e] at hbud; linarith
  refine ⟨h1, fun hp hP => ?_⟩
  have : ∑ s, p s = β := by simp_rw [hp, ← Finset.mul_sum, hP, mul_one]
  rw [h1, this]; ring

/-- LS, Exercise 16.11(g), p. 752: under a constant tax `τ̄`, `p = βP`, `l` is constant
(`H'(l) = 1/(1 + τ̄)`), `c_t = n − g_t` and `q_t = βᵗΠ_t`. Expected purchases are `.1` except
`.15` at `t = 2`, with present value `.1/(1 − β) + β²/20`; the budget (2),
`∑βᵗE[τ̄n − (1 + τ̄)g_t] = b₀`, is `b₀ = τ̄n/(1 − β) − (1 + τ̄)(.1/(1 − β) + β²/20)`. -/
theorem exercise_16_11_g {β τ n b0 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hbud : HasSum (fun t : ℕ => β ^ t * (τ * n - (1 + τ) *
      (1 / 10 + if t = 2 then 1 / 20 else 0))) b0) :
    HasSum (fun t : ℕ => β ^ t * (1 / 10 + if t = 2 then 1 / 20 else 0))
        (1 / 10 / (1 - β) + β ^ 2 / 20) ∧
      b0 = τ * n / (1 - β) - (1 + τ) * (1 / 10 / (1 - β) + β ^ 2 / 20) := by
  have hg := hasSum_geometric_of_lt_one hβ0 hβ1
  have hpv : HasSum (fun t : ℕ => β ^ t * (1 / 10 + if t = 2 then 1 / 20 else 0))
      (1 / 10 / (1 - β) + β ^ 2 / 20) := by
    have h2 := (hg.mul_right (1 / 10)).add (hasSum_ite_eq 2 (β ^ 2 / 20))
    convert h2 using 1
    · funext t
      by_cases ht : t = 2
      · subst ht; simp; ring
      · simp [ht]
    · rw [div_eq_mul_inv]; ring
  refine ⟨hpv, ?_⟩
  have h3 := (hg.mul_right (τ * n)).sub (hpv.mul_left (1 + τ))
  have e := hbud.unique (by convert h3 using 1; funext t; ring)
  rw [e]; rw [div_eq_mul_inv]; ring

/-- LS, Exercise 16.11(g, h), p. 752: under the constant tax the government's state-contingent
debt is the value of its future surpluses `σ(g) = τ̄n − (1 + τ̄)g`:
`b₅ = σ_L + βb₅`, `b₃ = σ_L + βb₅`, `b₄ = σ_H + βb₅`. Then `b₃ = b₅` and
`b₄ = b₃ − (1 + τ̄)(g_H − g_L) < b₃`: along `(1, 2, 4, 5, …)` the securities pay less at
`t = 2` than along `(1, 2, 3, 5, …)`, and the same at every other date. -/
theorem exercise_16_11_h {β τ n gL gH b3 b4 b5 : ℝ} (h1 : 0 < 1 + τ) (hg : gL < gH)
    (h5 : b5 = τ * n - (1 + τ) * gL + β * b5) (h3 : b3 = τ * n - (1 + τ) * gL + β * b5)
    (h4 : b4 = τ * n - (1 + τ) * gH + β * b5) :
    b3 = b5 ∧ b4 = b3 - (1 + τ) * (gH - gL) ∧ b4 < b3 := by
  refine ⟨by linarith, by linarith, ?_⟩
  have : 0 < (1 + τ) * (gH - gL) := mul_pos h1 (by linarith)
  linarith

/-- LS, Exercise 16.11(i), p. 752: with `q(1 + τ) = βᵗΠ/λ` and `q = βᵗΠH'(l)/λ`, each term of the
household's budget `∑q[(1 + τ)c − n] = b₀` is `βᵗΠ[c − H'(l)n]/λ`, so the budget is the
implementability condition `∑βᵗΠ[c − H'(l)n] = λb₀`, and `q₀ = 1` gives `λ = H'(l₀)`. -/
theorem exercise_16_11_i_impl {ι : Type*} {lam b0 : ℝ} {w q τ c n Hp : ι → ℝ} (hlam : lam ≠ 0)
    (hc : ∀ i, q i * (1 + τ i) = w i / lam) (hn : ∀ i, q i = w i * Hp i / lam) :
    HasSum (fun i => q i * ((1 + τ i) * c i - n i)) b0 ↔
      HasSum (fun i => w i * (c i - Hp i * n i)) (lam * b0) := by
  have e : ∀ i, w i * (c i - Hp i * n i) = lam * (q i * ((1 + τ i) * c i - n i)) := by
    intro i
    have h1 : q i * ((1 + τ i) * c i - n i) = q i * (1 + τ i) * c i - q i * n i := by ring
    rw [h1, hc i, hn i]; field_simp
  simp_rw [e]
  exact (hasSum_mul_left_iff hlam).symm

/-- LS, Exercise 16.11(i), p. 752: the date-0 term of the Ramsey Lagrangian adds `−ΦH'(l₀)b₀`
to the node term of `exercise_16_10_a`, so its derivative is
`(1 + Φ)(H'(l₀) − 1) − ΦH''(l₀)(1 − l₀) − ΦH''(l₀)b₀`. -/
theorem exercise_16_11_i_zero {Φ g b0 l Hp Hpp : ℝ} {H H' : ℝ → ℝ} (hH : HasDerivAt H Hp l)
    (hH' : HasDerivAt H' Hpp l) (hHp : H' l = Hp) :
    HasDerivAt (fun y => 1 - y - g + H y + Φ * (1 - y - g - H' y * (1 - y)) - Φ * H' y * b0)
      ((1 + Φ) * (Hp - 1) - Φ * Hpp * (1 - l) - Φ * Hpp * b0) l := by
  have h := (exercise_16_10_a (Φ := Φ) (g := g) hH hH' hHp).sub
    ((hH'.const_mul Φ).mul_const b0)
  convert h using 1

/-- LS, Exercise 16.11(k), p. 752: a continuation of the Ramsey plan is not a Ramsey plan. The
continuation leisure `l` satisfies the date-`t ≥ 1` condition; a Ramsey planner starting at `t`
with inherited debt `b` would impose the date-0 condition with `b`. Both hold only if
`ΦH''(l)b = 0`, so with `Φ ≠ 0`, `H''(l) ≠ 0` only if `b = 0`. -/
theorem exercise_16_11_k {Φ Φ' b Hp Hpp l : ℝ} (hΦ' : Φ' ≠ 0) (hH : Hpp ≠ 0)
    (h1 : (1 + Φ) * (Hp - 1) - Φ * Hpp * (1 - l) = 0)
    (h0 : (1 + Φ') * (Hp - 1) - Φ' * Hpp * (1 - l) - Φ' * Hpp * b = 0) (hΦ : Φ' = Φ) :
    b = 0 := by
  subst hΦ
  have : Φ' * Hpp * b = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hΦ' hH)

end LS.OptimalTaxation
