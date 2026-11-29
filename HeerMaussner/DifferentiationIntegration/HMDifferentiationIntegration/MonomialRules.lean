/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Fully symmetric monomial rules

HM, §14.3.3, pp. 801–803 and §14.4.3, pp. 806–809: Stroud's monomial rules. All six rules of the
chapter, (14.25), (14.26), (14.34), (14.36), (14.38) and (14.40), are of the form

`A₀ g(0) + A₁ ∑ᵢ [g(r eᵢ) + g(−r eᵢ)] + A₂ ∑_{v ∈ V} g(t v) + A₃ ∑_{s ∈ S} g(s)`

with `V = {−1, 1}ⁿ` (the `2ⁿ` vertices) and `S` the `2n(n − 1)` points with two nonzero
coordinates `±s` (`msRule`). A rule has degree `d` (HM, p. 802, after Stroud) if it is exact for all
monomials `z^α = ∏ₖ zₖ^{αₖ}` with `|α| ≤ d` and not for some monomial of degree `d + 1`
(`msHasDegree`). For a product weight whose one-dimensional moments `G(k)` vanish for odd `k`,
the integral of `z^α` is `∏ₖ G(αₖ)`.

* `ms_rule_odd`: the rule vanishes on every monomial with an odd exponent;
* `ms_rule_zero`, `ms_rule_single`, `ms_rule_pair22`: its values on `1`, `z_p^a` (`a` even) and
  `z_p² z_q²`;
* `ms_even_classify`: an even `α` with `|α| ≤ 5` is `0`, `2e_p`, `4e_p` or `2e_p + 2e_q`;
* `ms_exact3`, `ms_exact5`: two (respectively four) scalar moment conditions make the rule exact
  for every monomial of degree `≤ 3` (respectively `≤ 5`);
* `ms_pairSum_card`: `S` has `2n(n − 1)` points, as the book states.
-/

namespace HM.DifferentiationIntegration

open Finset

/-- HM, p. 802: the monomial `z^α = z₁^{α₁} ⋯ zₙ^{αₙ}`. -/
def msMono {n : ℕ} (α : Fin n → ℕ) (z : Fin n → ℝ) : ℝ := ∏ k, z k ^ α k

/-- The sign `+1` or `−1` attached to a Boolean. -/
def msSgn (b : Bool) : ℝ := if b then 1 else -1

/-- The axis sum `∑ᵢ [g(r eᵢ) + g(−r eᵢ)]`. -/
def msAxisSum {n : ℕ} (r : ℝ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ i, (g (Pi.single i r) + g (Pi.single i (-r)))

/-- The vertex `t v` of `t · {−1, 1}ⁿ` indexed by `σ`. -/
def msVertex {n : ℕ} (t : ℝ) (σ : Fin n → Bool) : Fin n → ℝ := fun k => t * msSgn (σ k)

/-- The vertex sum `∑_{v ∈ V} g(t v)`, `V = {−1, 1}ⁿ` (HM, p. 803). -/
def msVertexSum {n : ℕ} (t : ℝ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ σ : Fin n → Bool, g (msVertex t σ)

/-- The point of `S` with `±s` in coordinates `i < j` (HM, p. 807). -/
def msPairNode {n : ℕ} (s : ℝ) (i j : Fin n) (b : Bool × Bool) : Fin n → ℝ :=
  Pi.single i (s * msSgn b.1) + Pi.single j (s * msSgn b.2)

/-- HM, p. 807: the sum over `S`, the points obtained by replacing two coordinates `i < j` of the
zero vector by `(±s, ±s)`. -/
def msPairSum {n : ℕ} (s : ℝ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, ∑ b : Bool × Bool, g (msPairNode s i j b)

/-- The fully symmetric rule
`A₀ g(0) + A₁ ∑ᵢ [g(reᵢ) + g(−reᵢ)] + A₂ ∑_{v ∈ V} g(tv) + A₃ ∑_{s ∈ S} g(s)`. -/
def msRule {n : ℕ} (A₀ A₁ r A₂ t A₃ s : ℝ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  A₀ * g 0 + A₁ * msAxisSum r g + A₂ * msVertexSum t g + A₃ * msPairSum s g

/-- HM, p. 802 (Stroud): a rule `R` has degree `d` for the integral `I` if it is exact for all
monomials of degree `≤ d` and not exact for some monomial of degree `d + 1`. -/
def msHasDegree {n : ℕ} (R I : (Fin n → ℕ) → ℝ) (d : ℕ) : Prop :=
  (∀ α : Fin n → ℕ, ∑ k, α k ≤ d → R α = I α) ∧ ∃ α : Fin n → ℕ, ∑ k, α k = d + 1 ∧ R α ≠ I α

/-- `∑_b (c · sgn b)^a = cᵃ (1 + (−1)ᵃ)`. -/
theorem ms_sgn_pow_sum (c : ℝ) (a : ℕ) :
    ∑ b : Bool, (c * msSgn b) ^ a = c ^ a * (1 + (-1) ^ a) := by
  rw [Fintype.sum_bool]
  simp only [msSgn, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg, neg_pow c]
  ring

/-- Flipping the sign of coordinate `k` multiplies `z^α` by `(−1)^{αₖ}`. -/
theorem ms_mono_flip {n : ℕ} (α : Fin n → ℕ) (z : Fin n → ℝ) (k : Fin n) :
    msMono α (Function.update z k (-z k)) = (-1) ^ α k * msMono α z := by
  unfold msMono
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), ← Finset.mul_prod_erase univ _ (mem_univ k),
    Function.update_self]
  rw [Finset.prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]]
  rw [neg_pow]
  ring

/-- `z^α = 0` when `zₖ = 0` and `αₖ ≠ 0`. -/
theorem ms_mono_eq_zero {n : ℕ} {α : Fin n → ℕ} {z : Fin n → ℝ} {k : Fin n} (hz : z k = 0)
    (hα : α k ≠ 0) : msMono α z = 0 :=
  Finset.prod_eq_zero (mem_univ k) (by rw [hz]; exact zero_pow hα)

/-- `z^α` for `α = a e_p` is `z_pᵃ`. -/
theorem ms_mono_single {n : ℕ} (p : Fin n) (a : ℕ) (z : Fin n → ℝ) :
    msMono (Pi.single p a) z = z p ^ a := by
  unfold msMono
  rw [Finset.prod_eq_single p (fun k _ hk => by rw [Pi.single_eq_of_ne hk, pow_zero])
    (fun h => absurd (mem_univ p) h), Pi.single_eq_same]

/-- `z^α` for `α = a e_p + b e_q` is `z_pᵃ z_qᵇ`. -/
theorem ms_mono_two {n : ℕ} (p q : Fin n) (a b : ℕ) (z : Fin n → ℝ) :
    msMono (Pi.single p a + Pi.single q b) z = z p ^ a * z q ^ b := by
  have : msMono (Pi.single p a + Pi.single q b) z =
      msMono (Pi.single p a) z * msMono (Pi.single q b) z := by
    unfold msMono
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by rw [Pi.add_apply, pow_add]
  rw [this, ms_mono_single, ms_mono_single]

/-- The vertex sum of a monomial: `∑_{v ∈ V} (tv)^α = t^{|α|} ∏ₖ (1 + (−1)^{αₖ})`. -/
theorem ms_vertexSum_mono {n : ℕ} (α : Fin n → ℕ) (t : ℝ) :
    msVertexSum t (msMono α) = t ^ (∑ k, α k) * ∏ k, (1 + (-1) ^ α k) := by
  unfold msVertexSum msMono msVertex
  have h := Finset.prod_univ_sum (t := fun _ : Fin n => (univ : Finset Bool))
    (fun (k : Fin n) (b : Bool) => (t * msSgn b) ^ α k)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp_rw [ms_sgn_pow_sum]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- The number of points of `S`: `∑ᵢ #{j > i} = n(n − 1)/2`, so `S` has `2n(n − 1)` points. -/
theorem ms_pairSum_card (n : ℕ) : 2 * ∑ i : Fin n, #(Ioi i) = n * (n - 1) := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n]
  have h : ∑ j ∈ range n, (n - 1 - j) = ∑ j ∈ range n, j := Finset.sum_range_reflect (fun i => i) n
  rw [h, mul_comm, Finset.sum_range_id_mul_two]

/-- HM, p. 807: the set `S` has `2n(n − 1)` elements (counting the sum's terms). -/
theorem ms_pairSum_one (n : ℕ) (s : ℝ) :
    msPairSum (n := n) s (fun _ => 1) = 2 * n * (n - 1 : ℕ) := by
  have h' : (2 : ℝ) * ∑ i : Fin n, (#(Ioi i) : ℝ) = n * (n - 1 : ℕ) := by
    exact_mod_cast ms_pairSum_card n
  unfold msPairSum
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_mul]
  push_cast
  linear_combination 2 * h'

/-- `∑ᵢ ∑_{j > i} ([p = i] + [p = j]) = n − 1`: the points of `S` with a nonzero `p`-th coordinate
come from `n − 1` pairs. -/
theorem ms_pair_count {n : ℕ} (p : Fin n) :
    ∑ i : Fin n, ∑ j ∈ Ioi i, ((if p = i then 1 else 0) + (if p = j then 1 else 0) : ℝ) =
      (n - 1 : ℕ) := by
  simp_rw [Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ _j ∈ Ioi i, (if p = i then (1 : ℝ) else 0) = #(Ioi p) := by
    simp only [sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have h2 : ∑ i : Fin n, ∑ j ∈ Ioi i, (if p = j then (1 : ℝ) else 0) = #(Iio p) := by
    simp_rw [Finset.sum_ite_eq, Finset.mem_Ioi]
    rw [Finset.sum_boole]
    congr 2
    ext i
    simp
  rw [h1, h2, Fin.card_Ioi, Fin.card_Iio]
  have := p.isLt
  rw [← Nat.cast_add]
  congr 1
  omega

/-- On a monomial with an odd exponent the rule vanishes. -/
theorem ms_rule_odd {n : ℕ} (A₀ A₁ r A₂ t A₃ s : ℝ) {α : Fin n → ℕ} {k : Fin n}
    (hk : Odd (α k)) : msRule A₀ A₁ r A₂ t A₃ s (msMono α) = 0 := by
  have hk0 : α k ≠ 0 := fun h => by rw [h] at hk; exact Nat.not_odd_zero hk
  have hneg : (-1 : ℝ) ^ α k = -1 := hk.neg_one_pow
  -- the origin
  have h0 : msMono α 0 = 0 := ms_mono_eq_zero (k := k) rfl hk0
  -- the axis sum
  have hax : msAxisSum r (msMono α) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = k
    · subst hi
      have e : (Pi.single i (-r) : Fin n → ℝ) = Function.update (Pi.single i r) i
          (-(Pi.single i r : Fin n → ℝ) i) := by
        rw [Pi.single_eq_same]; ext l; by_cases hl : l = i <;> simp [hl]
      rw [e, ms_mono_flip, hneg]; ring
    · rw [ms_mono_eq_zero (k := k) (Pi.single_eq_of_ne (Ne.symm hi) _) hk0,
        ms_mono_eq_zero (k := k) (Pi.single_eq_of_ne (Ne.symm hi) _) hk0, add_zero]
  -- the vertex sum
  have hv : msVertexSum t (msMono α) = 0 := by
    rw [ms_vertexSum_mono]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ k) ?_)
    rw [hneg]; ring
  -- the pair sum
  have hp : msPairSum s (msMono α) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    rw [Fintype.sum_prod_type]
    by_cases hki : k = i
    · subst hki
      rw [Fintype.sum_bool]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      have e : msPairNode s k j (false, b) = Function.update (msPairNode s k j (true, b)) k
          (-(msPairNode s k j (true, b)) k) := by
        ext l
        by_cases hl : l = k
        · subst hl; simp [msPairNode, msSgn, Pi.single_eq_of_ne hij]
        · simp [msPairNode, Function.update_of_ne hl, Pi.single_eq_of_ne hl]
      rw [e, ms_mono_flip, hneg]; ring
    · by_cases hkj : k = j
      · subst hkj
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Fintype.sum_bool]
        have e : msPairNode s i k (a, false) = Function.update (msPairNode s i k (a, true)) k
            (-(msPairNode s i k (a, true)) k) := by
          ext l
          by_cases hl : l = k
          · subst hl; simp [msPairNode, msSgn, Pi.single_eq_of_ne (Ne.symm hij)]
          · simp [msPairNode, Function.update_of_ne hl, Pi.single_eq_of_ne hl]
        rw [e, ms_mono_flip, hneg]; ring
      · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        refine ms_mono_eq_zero ?_ hk0
        simp [msPairNode, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  rw [msRule, h0, hax, hv, hp]
  ring

/-- The rule on the constant `1`: `A₀ + 2nA₁ + 2ⁿA₂ + 2n(n − 1)A₃`. -/
theorem ms_rule_zero {n : ℕ} (A₀ A₁ r A₂ t A₃ s : ℝ) :
    msRule A₀ A₁ r A₂ t A₃ s (msMono (0 : Fin n → ℕ)) =
      A₀ + 2 * n * A₁ + 2 ^ n * A₂ + 2 * n * (n - 1 : ℕ) * A₃ := by
  have h1 : msMono (0 : Fin n → ℕ) = fun _ => 1 := by
    funext z; simp [msMono]
  rw [msRule, h1, ms_pairSum_one]
  simp only [msAxisSum, msVertexSum, sum_const, card_univ, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_bool, prod_const, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The rule on `z_pᵃ`, `a > 0` even: `2rᵃA₁ + 2ⁿtᵃA₂ + 4(n − 1)sᵃA₃`. -/
theorem ms_rule_single {n : ℕ} (A₀ A₁ r A₂ t A₃ s : ℝ) (p : Fin n) {a : ℕ} (ha : 0 < a)
    (hae : Even a) :
    msRule A₀ A₁ r A₂ t A₃ s (msMono (Pi.single p a)) =
      2 * r ^ a * A₁ + 2 ^ n * t ^ a * A₂ + 4 * (n - 1 : ℕ) * s ^ a * A₃ := by
  have hpow : ∀ c : ℝ, (-c) ^ a = c ^ a := fun c => hae.neg_pow c
  have h0 : msMono (Pi.single p a) (0 : Fin n → ℝ) = 0 := by
    rw [ms_mono_single]; simp [zero_pow ha.ne']
  have hax : msAxisSum r (msMono (Pi.single p a)) = 2 * r ^ a := by
    unfold msAxisSum
    simp_rw [ms_mono_single]
    rw [Finset.sum_eq_single p]
    · rw [Pi.single_eq_same, Pi.single_eq_same, hpow]; ring
    · intro i _ hi
      rw [Pi.single_eq_of_ne (Ne.symm hi), Pi.single_eq_of_ne (Ne.symm hi), zero_pow ha.ne']
      ring
    · intro h; exact absurd (mem_univ p) h
  have hv : msVertexSum t (msMono (Pi.single p a)) = 2 ^ n * t ^ a := by
    rw [ms_vertexSum_mono]
    have hs : ∑ k, (Pi.single p a : Fin n → ℕ) k = a := by
      rw [Finset.sum_eq_single p (fun k _ hk => Pi.single_eq_of_ne hk _)
        (fun h => absurd (mem_univ p) h), Pi.single_eq_same]
    have hprod : ∏ k, (1 + (-1 : ℝ) ^ (Pi.single p a : Fin n → ℕ) k) = 2 ^ n := by
      rw [Finset.prod_eq_pow_card (b := 2) fun k _ => ?_]
      · simp
      · by_cases hk : k = p
        · subst hk; rw [Pi.single_eq_same, hae.neg_one_pow]; norm_num
        · rw [Pi.single_eq_of_ne hk]; norm_num
    rw [hs, hprod]; ring
  have hp : msPairSum s (msMono (Pi.single p a)) = 4 * (n - 1 : ℕ) * s ^ a := by
    unfold msPairSum
    simp_rw [ms_mono_single]
    have hterm : ∀ i, ∀ j ∈ Ioi i, ∑ b : Bool × Bool, (msPairNode s i j b p) ^ a =
        4 * s ^ a * ((if p = i then 1 else 0) + (if p = j then 1 else 0)) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
      rw [Fintype.sum_prod_type]
      by_cases hpi : p = i
      · subst hpi
        simp only [msPairNode, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero,
          ↓reduceIte, hij, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
        rw [← Finset.mul_sum, ms_sgn_pow_sum, hae.neg_one_pow]
        push_cast; ring
      · by_cases hpj : p = j
        · subst hpj
          simp only [msPairNode, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpi, zero_add,
            ↓reduceIte, hpi]
          simp_rw [ms_sgn_pow_sum, hae.neg_one_pow]
          simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
        · simp only [msPairNode, Pi.add_apply, Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hpj,
            add_zero, zero_pow ha.ne', sum_const_zero, hpi, hpj, ↓reduceIte]
          ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hterm i)]
    simp_rw [← Finset.mul_sum]
    rw [ms_pair_count]
    ring
  rw [msRule, h0, hax, hv, hp]
  ring

/-- The rule on `z_p² z_q²`, `p ≠ q`: `2ⁿt⁴A₂ + 4s⁴A₃`. -/
theorem ms_rule_pair22 {n : ℕ} (A₀ A₁ r A₂ t A₃ s : ℝ) {p q : Fin n} (hpq : p ≠ q) :
    msRule A₀ A₁ r A₂ t A₃ s (msMono (Pi.single p 2 + Pi.single q 2)) =
      2 ^ n * t ^ 4 * A₂ + 4 * s ^ 4 * A₃ := by
  have h0 : msMono (Pi.single p 2 + Pi.single q 2) (0 : Fin n → ℝ) = 0 := by
    rw [ms_mono_two]; simp
  have hax : msAxisSum r (msMono (Pi.single p 2 + Pi.single q 2)) = 0 := by
    unfold msAxisSum
    simp_rw [ms_mono_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = p
    · subst hi
      rw [Pi.single_eq_of_ne (Ne.symm hpq), Pi.single_eq_of_ne (Ne.symm hpq)]; ring
    · rw [Pi.single_eq_of_ne (Ne.symm hi), Pi.single_eq_of_ne (Ne.symm hi)]; ring
  have hv : msVertexSum t (msMono (Pi.single p 2 + Pi.single q 2)) = 2 ^ n * t ^ 4 := by
    rw [ms_vertexSum_mono]
    have hs : ∑ k, (Pi.single p 2 + Pi.single q 2 : Fin n → ℕ) k = 4 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [Finset.sum_pi_single', Finset.sum_pi_single']
      simp
    have hprod : ∏ k, (1 + (-1 : ℝ) ^ (Pi.single p 2 + Pi.single q 2 : Fin n → ℕ) k) = 2 ^ n := by
      rw [Finset.prod_eq_pow_card (b := 2) fun k _ => ?_]
      · simp
      · have he : Even ((Pi.single p 2 + Pi.single q 2 : Fin n → ℕ) k) := by
          simp only [Pi.add_apply]
          refine Even.add ?_ ?_ <;>
          · rw [Pi.single_apply]; split_ifs <;> simp
        rw [he.neg_one_pow]; norm_num
    rw [hs, hprod]; ring
  have hp : msPairSum s (msMono (Pi.single p 2 + Pi.single q 2)) = 4 * s ^ 4 := by
    unfold msPairSum
    simp_rw [ms_mono_two]
    have hterm : ∀ i, ∀ j ∈ Ioi i, ∑ b : Bool × Bool,
        (msPairNode s i j b p) ^ 2 * (msPairNode s i j b q) ^ 2 =
        if (p = i ∧ q = j) ∨ (q = i ∧ p = j) then 4 * s ^ 4 else 0 := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
      have hsq : ∀ b : Bool, (s * msSgn b) ^ 2 = s ^ 2 := by
        intro b; cases b <;> simp [msSgn]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [msPairNode, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
            Pi.single_eq_of_ne (Ne.symm hij), add_zero, zero_add, hsq]
          simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
        · simp only [msPairNode, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
            Pi.single_eq_of_ne (Ne.symm hij), add_zero, zero_add, hsq]
          simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
      · push Not at h
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hpi : p = i
        · have hqj : q ≠ j := h.1 hpi
          have hqi : q ≠ i := fun e => hpq (hpi.trans e.symm)
          simp [msPairNode, Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqj]
        · by_cases hpj : p = j
          · have hqi : q ≠ i := fun e => h.2 e hpj
            have hqj : q ≠ j := fun e => hpq (hpj.trans e.symm)
            simp [msPairNode, Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqj]
          · simp [msPairNode, Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hpj]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hterm i)]
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro j _ hj; simp [Ne.symm hj, Ne.symm hpq]
        · intro h; exact absurd (Finset.mem_Ioi.mpr hlt) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij := Finset.mem_Ioi.mp hj
        have : ¬ ((p = i ∧ q = j) ∨ (q = i ∧ p = j)) := by
          rintro (⟨h1, -⟩ | ⟨rfl, rfl⟩)
          · exact hi h1.symm
          · exact absurd (hlt.trans hij) (lt_irrefl _)
        simp [this]
      · intro h; exact absurd (mem_univ p) h
    · rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro j _ hj; simp [Ne.symm hj, hpq]
        · intro h; exact absurd (Finset.mem_Ioi.mpr hlt) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij := Finset.mem_Ioi.mp hj
        have : ¬ ((p = i ∧ q = j) ∨ (q = i ∧ p = j)) := by
          rintro (⟨rfl, rfl⟩ | ⟨h1, -⟩)
          · exact absurd (hlt.trans hij) (lt_irrefl _)
          · exact hi h1.symm
        simp [this]
      · intro h; exact absurd (mem_univ q) h
  rw [msRule, h0, hax, hv, hp]
  ring

/-- `∏ₖ G((a e_p)ₖ) = G(a) G(0)^{n−1}`. -/
theorem ms_prod_single {n : ℕ} (G : ℕ → ℝ) (p : Fin n) (a : ℕ) :
    ∏ k, G ((Pi.single p a : Fin n → ℕ) k) = G a * G 0 ^ (n - 1) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ p), Pi.single_eq_same]
  rw [Finset.prod_congr rfl fun k hk => by rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)],
    Finset.prod_const, Finset.card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]

/-- `∏ₖ G((2e_p + 2e_q)ₖ) = G(2)² G(0)^{n−2}` for `p ≠ q`. -/
theorem ms_prod_pair {n : ℕ} (G : ℕ → ℝ) {p q : Fin n} (hpq : p ≠ q) :
    ∏ k, G ((Pi.single p 2 + Pi.single q 2 : Fin n → ℕ) k) = G 2 * G 2 * G 0 ^ (n - 2) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ p),
    ← Finset.mul_prod_erase (univ.erase p) _ (Finset.mem_erase.mpr ⟨Ne.symm hpq, mem_univ q⟩)]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq,
    Pi.single_eq_of_ne (Ne.symm hpq), add_zero, zero_add]
  rw [Finset.prod_congr rfl fun k hk => by
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)),
      Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero],
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hpq, mem_univ q⟩),
    Finset.card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin,
    show n - 1 - 1 = n - 2 by omega]
  ring

/-- An exponent vector with all entries even and `|α| ≤ 5` is `0`, `2e_p`, `4e_p` or
`2e_p + 2e_q` with `p ≠ q`. -/
theorem ms_even_classify {n : ℕ} {α : Fin n → ℕ} (he : ∀ k, Even (α k)) (hd : ∑ k, α k ≤ 5) :
    α = 0 ∨ (∃ p, α = Pi.single p 2) ∨ (∃ p, α = Pi.single p 4) ∨
      ∃ p q, p ≠ q ∧ α = Pi.single p 2 + Pi.single q 2 := by
  classical
  set S := univ.filter (fun k => α k ≠ 0) with hS
  have hsum : ∑ k, α k = ∑ k ∈ S, α k := (Finset.sum_filter_ne_zero _).symm
  have h2 : ∀ k ∈ S, 2 ≤ α k := by
    intro k hk
    have := (Finset.mem_filter.mp hk).2
    obtain ⟨m, hm⟩ := he k
    omega
  have hcard : S.card * 2 ≤ ∑ k ∈ S, α k := by
    have := Finset.card_nsmul_le_sum S α 2 h2
    rwa [smul_eq_mul] at this
  have hzero : ∀ k, k ∉ S → α k = 0 := fun k hk => by simpa [hS] using hk
  obtain hc | hc | hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · left
    funext k
    exact hzero k (by rw [Finset.card_eq_zero.mp hc]; exact Finset.notMem_empty k)
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hsp : ∑ k, α k = α p := by rw [hsum, hp, Finset.sum_singleton]
    have hfun : α = Pi.single p (α p) := by
      funext k
      by_cases hk : k = p
      · subst hk; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hk]
        exact hzero k (by rw [hp]; simpa using hk)
    have hpS : p ∈ S := by rw [hp]; exact Finset.mem_singleton_self p
    have h2p := h2 p hpS
    obtain ⟨m, hm⟩ := he p
    rcases (by omega : α p = 2 ∨ α p = 4) with h | h
    · exact Or.inr (Or.inl ⟨p, by rw [hfun, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, by rw [hfun, h]⟩))
  · obtain ⟨p, q, hpq, hpqS⟩ := Finset.card_eq_two.mp hc
    have hsp : ∑ k, α k = α p + α q := by rw [hsum, hpqS, Finset.sum_pair hpq]
    have hpS : p ∈ S := by rw [hpqS]; simp
    have hqS : q ∈ S := by rw [hpqS]; simp
    have hp2 := h2 p hpS
    have hq2 := h2 q hqS
    obtain ⟨m₁, hm₁⟩ := he p
    obtain ⟨m₂, hm₂⟩ := he q
    have hap : α p = 2 := by omega
    have haq : α q = 2 := by omega
    refine Or.inr (Or.inr (Or.inr ⟨p, q, hpq, ?_⟩))
    funext k
    simp only [Pi.add_apply]
    by_cases hk : k = p
    · subst hk; rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq, hap]; rfl
    · by_cases hk' : k = q
      · subst hk'; rw [Pi.single_eq_same, Pi.single_eq_of_ne hk, haq]
      · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk']
        exact hzero k (by rw [hpqS]; simp [hk, hk'])

/-- Exactness to degree 3: if the one-dimensional moments `G` vanish at odd orders and the rule
matches the integrals of `1` and `z₁²`, it is exact for every monomial of degree `≤ 3`. -/
theorem ms_exact3 {n : ℕ} {A₀ A₁ r A₂ t A₃ s : ℝ} (G : ℕ → ℝ) (hG : ∀ k, Odd k → G k = 0)
    (C0 : A₀ + 2 * n * A₁ + 2 ^ n * A₂ + 2 * n * (n - 1 : ℕ) * A₃ = G 0 ^ n)
    (C2 : 2 * r ^ 2 * A₁ + 2 ^ n * t ^ 2 * A₂ + 4 * (n - 1 : ℕ) * s ^ 2 * A₃ =
      G 2 * G 0 ^ (n - 1)) :
    ∀ α : Fin n → ℕ, ∑ k, α k ≤ 3 → msRule A₀ A₁ r A₂ t A₃ s (msMono α) = ∏ k, G (α k) := by
  intro α hα
  by_cases hodd : ∃ k, Odd (α k)
  · obtain ⟨k, hk⟩ := hodd
    rw [ms_rule_odd _ _ _ _ _ _ _ hk]
    exact (Finset.prod_eq_zero (mem_univ k) (hG _ hk)).symm
  push Not at hodd
  have he : ∀ k, Even (α k) := fun k => Nat.not_odd_iff_even.mp (hodd k)
  rcases ms_even_classify he (by omega) with h | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, q, hpq, h⟩
  · subst h
    rw [ms_rule_zero, C0]
    simp
  · subst h
    rw [ms_rule_single _ _ _ _ _ _ _ p (by norm_num) even_two, ms_prod_single, ← C2]
  · subst h
    rw [Finset.sum_eq_single p (fun k _ hk => Pi.single_eq_of_ne hk _)
      (fun h => absurd (mem_univ p) h), Pi.single_eq_same] at hα
    omega
  · subst h
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hα
    rw [Finset.sum_pi_single', Finset.sum_pi_single'] at hα
    simp at hα

/-- Exactness to degree 5: with the further conditions on `z₁⁴` and `z₁²z₂²`, the rule is exact
for every monomial of degree `≤ 5`. -/
theorem ms_exact5 {n : ℕ} {A₀ A₁ r A₂ t A₃ s : ℝ} (G : ℕ → ℝ) (hG : ∀ k, Odd k → G k = 0)
    (C0 : A₀ + 2 * n * A₁ + 2 ^ n * A₂ + 2 * n * (n - 1 : ℕ) * A₃ = G 0 ^ n)
    (C2 : 2 * r ^ 2 * A₁ + 2 ^ n * t ^ 2 * A₂ + 4 * (n - 1 : ℕ) * s ^ 2 * A₃ =
      G 2 * G 0 ^ (n - 1))
    (C4 : 2 * r ^ 4 * A₁ + 2 ^ n * t ^ 4 * A₂ + 4 * (n - 1 : ℕ) * s ^ 4 * A₃ =
      G 4 * G 0 ^ (n - 1))
    (C22 : 2 ≤ n → 2 ^ n * t ^ 4 * A₂ + 4 * s ^ 4 * A₃ = G 2 * G 2 * G 0 ^ (n - 2)) :
    ∀ α : Fin n → ℕ, ∑ k, α k ≤ 5 → msRule A₀ A₁ r A₂ t A₃ s (msMono α) = ∏ k, G (α k) := by
  intro α hα
  by_cases hodd : ∃ k, Odd (α k)
  · obtain ⟨k, hk⟩ := hodd
    rw [ms_rule_odd _ _ _ _ _ _ _ hk]
    exact (Finset.prod_eq_zero (mem_univ k) (hG _ hk)).symm
  push Not at hodd
  have he : ∀ k, Even (α k) := fun k => Nat.not_odd_iff_even.mp (hodd k)
  rcases ms_even_classify he hα with h | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, q, hpq, h⟩
  · subst h
    rw [ms_rule_zero, C0]
    simp
  · subst h
    rw [ms_rule_single _ _ _ _ _ _ _ p (by norm_num) even_two, ms_prod_single, ← C2]
  · subst h
    rw [ms_rule_single _ _ _ _ _ _ _ p (by norm_num) (by decide), ms_prod_single, ← C4]
  · subst h
    have hn : 2 ≤ n := by
      have h1 : (p : ℕ) < n := p.isLt
      have h2 : (q : ℕ) < n := q.isLt
      have h3 : (p : ℕ) ≠ q := fun e => hpq (Fin.ext e)
      omega
    rw [ms_rule_pair22 _ _ _ _ _ _ _ hpq, ms_prod_pair G hpq, C22 hn]

end HM.DifferentiationIntegration
