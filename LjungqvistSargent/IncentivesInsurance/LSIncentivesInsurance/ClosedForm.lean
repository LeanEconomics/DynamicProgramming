/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination

/-!
# The environment and the closed-form optimal contract (LS §21.2, §21.3.1, §21.3.3)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.2 (pp. 872–875),
§21.3.1 (p. 876) and §21.3.3 (pp. 883–886).

Endowment states are `s = 1, …, S` (sums over `Finset.Ioc 0 S`), with probabilities `p s`
(the book's `Πₛ`; `Π` is a reserved token) and utilities `Y s = u(yₛ)`. The cumulative
probability of the `j` lowest states is `F j = Σ_{k ≤ j} Πₖ` (`os_cum`).

Proved here:
* the pooling and autarky values (21.2.2), (21.3.2) as discounted sums;
* the backward recursion (21.3.21)–(21.3.22) and its solution: (21.3.24) for `wⱼ` and the
  closed form (21.3.25) `u(cⱼ) = u(yⱼ) − β Σ_{k ≤ j} Πₖ (u(yⱼ) − u(yₖ))`; conversely the closed
  forms `os_uc`, `os_w` solve the recursion; `wⱼ = v_aut + Σ_{k ≤ j} Πₖ (u(yⱼ) − u(yₖ))`;
* (21.3.23) `v₀ = v_aut`; `u(c₁) = u(y₁)`, `w₁ = v_aut`, `u(cⱼ) < u(yⱼ)` for `j ≥ 2`;
  `wⱼ` and `u(cⱼ)` are strictly increasing in `j`;
* contracts with `v₀ ∈ [w_{k−1}, w_k)`: (21.3.26) has the unique solution `Φₖ(v₀)` (21.3.32),
  `Φₖ(w_k) = Φ_{k+1}(w_k) = u(c_k)` (21.3.36), the low states' participation constraints hold;
  for `v₀ ≥ w_S` the constant contract satisfies all participation constraints;
* the summary (21.3.27): promised values and consumption depend on the record endowment.

The piece index of the book's `Φₖ` is shifted: `os_Phi m` is `Φ_{m+1}`, with `m` the number of
low states that receive the constant consumption `c̃`.
-/

namespace LS.IncentivesInsurance

open Finset

/-- The cumulative probability `F j = Σ_{k=1}^{j} Πₖ`. -/
def os_cum (p : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ Ioc 0 j, p k

/-- LS, (21.2.2), p. 872: `v_pool = u(Σ Πₛ yₛ)/(1 − β)`. -/
noncomputable def os_vpool (β : ℝ) (p y : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) : ℝ :=
  u (∑ s ∈ Ioc 0 S, p s * y s) / (1 - β)

/-- LS, (21.3.2), p. 876: `v_aut = Σ Πₛ u(yₛ)/(1 − β)`. -/
noncomputable def os_vaut (β : ℝ) (p y : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) : ℝ :=
  (∑ s ∈ Ioc 0 S, p s * u (y s)) / (1 - β)

/-- A constant per-period value `x` has discounted sum `x/(1 − β)`. -/
theorem os_tsum_const {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : ℝ) :
    ∑' t : ℕ, β ^ t * x = x / (1 - β) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]

/-- LS, (21.2.2), p. 872: with full insurance every household consumes the mean endowment in
every period, and its lifetime utility is `Σ βᵗ u(Σ Πₛ yₛ) = v_pool`. -/
theorem eq_21_2_2 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p y : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) :
    ∑' t : ℕ, β ^ t * u (∑ s ∈ Ioc 0 S, p s * y s) = os_vpool β p y u S :=
  os_tsum_const hβ0 hβ1 _

/-- LS, (21.3.2), p. 876: with i.i.d. endowments the expected utility of date `t` in autarky
is `Σ Πₛ u(yₛ)`, so the autarky value is `Σ βᵗ Σ Πₛ u(yₛ) = v_aut`. -/
theorem eq_21_3_2 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p y : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) :
    ∑' t : ℕ, β ^ t * ∑ s ∈ Ioc 0 S, p s * u (y s) = os_vaut β p y u S :=
  os_tsum_const hβ0 hβ1 _

/-- `(1 − β) v_aut = Σ Πₛ u(yₛ)`. -/
theorem os_vaut_spec {β : ℝ} (hβ1 : β < 1) (p y : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) :
    (1 - β) * os_vaut β p y u S = ∑ s ∈ Ioc 0 S, p s * u (y s) := by
  unfold os_vaut
  field_simp [show (1 - β) ≠ 0 by linarith]

/-- LS, (21.3.25), p. 884: the closed form `u(cⱼ) = Yⱼ − β Σ_{k ≤ j} Πₖ (Yⱼ − Yₖ)`, where
`Y = u ∘ y`. -/
def os_uc (β : ℝ) (p Y : ℕ → ℝ) (j : ℕ) : ℝ := Y j - β * ∑ k ∈ Ioc 0 j, p k * (Y j - Y k)

/-- The continuation value of the record-`j` contract: `wⱼ = v_aut + Σ_{k ≤ j} Πₖ (Yⱼ − Yₖ)`. -/
def os_w (p Y : ℕ → ℝ) (vaut : ℝ) (j : ℕ) : ℝ := vaut + ∑ k ∈ Ioc 0 j, p k * (Y j - Y k)

/-- Splitting the sum over the states `1, …, S` at `j`. -/
theorem os_split (f : ℕ → ℝ) {j S : ℕ} (hjS : j ≤ S) :
    ∑ k ∈ Ioc 0 S, f k = ∑ k ∈ Ioc 0 j, f k + ∑ k ∈ Ioc j S, f k :=
  (sum_Ioc_consecutive f (Nat.zero_le j) hjS).symm

/-- `Σ_{k ≤ j} Πₖ (Yⱼ − Yₖ) = F j · Yⱼ − Σ_{k ≤ j} Πₖ Yₖ`. -/
theorem os_sum_diff (p Y : ℕ → ℝ) (j : ℕ) :
    ∑ k ∈ Ioc 0 j, p k * (Y j - Y k) = os_cum p j * Y j - ∑ k ∈ Ioc 0 j, p k * Y k := by
  simp only [os_cum, mul_sub, sum_sub_distrib, sum_mul]

/-- LS, (21.3.22a), p. 884 (and (21.3.21a)): the participation constraint binds,
`u(cⱼ) + βwⱼ = u(yⱼ) + βv_aut`. -/
theorem eq_21_3_22a (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) (j : ℕ) :
    os_uc β p Y j + β * os_w p Y vaut j = Y j + β * vaut := by
  unfold os_uc os_w
  ring

/-- The record-`j` continuation value in the form used by (21.3.22b):
`wⱼ = (Yⱼ + βv_aut) F j + Σ_{k > j} Πₖ (Yₖ + βv_aut)`. -/
theorem os_w_eq {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S : ℕ} (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hv : (1 - β) * vaut = ∑ k ∈ Ioc 0 S, p k * Y k) {j : ℕ} (hjS : j ≤ S) :
    os_w p Y vaut j = (Y j + β * vaut) * os_cum p j + ∑ k ∈ Ioc j S, p k * (Y k + β * vaut) := by
  have h1 := os_split p hjS
  have h2 := os_split (fun k => p k * Y k) hjS
  unfold os_w
  rw [os_sum_diff]
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  unfold os_cum at *
  have : ∑ k ∈ Ioc j S, p k = 1 - ∑ k ∈ Ioc 0 j, p k := by linarith
  rw [this]
  nlinarith

/-- LS, (21.3.22b), p. 884 (with (21.3.21b) as the case `j = S`): the closed forms solve the
recursion `wⱼ = [u(cⱼ) + βwⱼ] Σ_{k ≤ j} Πₖ + Σ_{k > j} Πₖ [u(cₖ) + βwₖ]`. -/
theorem eq_21_3_22b {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S : ℕ} (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hv : (1 - β) * vaut = ∑ k ∈ Ioc 0 S, p k * Y k) {j : ℕ} (hjS : j ≤ S) :
    os_w p Y vaut j = (os_uc β p Y j + β * os_w p Y vaut j) * os_cum p j +
      ∑ k ∈ Ioc j S, p k * (os_uc β p Y k + β * os_w p Y vaut k) := by
  simp only [eq_21_3_22a]
  exact os_w_eq hsum hv hjS

/-- LS, (21.3.21b), p. 883: `w_S = u(c_S)/(1 − β)`. -/
theorem eq_21_3_21b {β : ℝ} (hβ1 : β < 1) {p Y : ℕ → ℝ} {vaut : ℝ} {S : ℕ}
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hv : (1 - β) * vaut = ∑ k ∈ Ioc 0 S, p k * Y k) :
    os_w p Y vaut S = os_uc β p Y S / (1 - β) := by
  have h := eq_21_3_22b (β := β) hsum hv le_rfl
  rw [Ioc_self, sum_empty, add_zero] at h
  change os_w p Y vaut S = _ * ∑ k ∈ Ioc 0 S, p k at h
  rw [hsum, mul_one] at h
  rw [eq_div_iff (by linarith)]
  linarith

/-- LS, (21.3.24), p. 884: any solution of (21.3.22a) (for the states above `j`) and (21.3.22b)
at `j` has `wⱼ = [u(cⱼ) F j + Σ_{k > j} Πₖ (Yₖ + βv_aut)]/(1 − β F j)`. -/
theorem eq_21_3_24 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p Y U w : ℕ → ℝ} {vaut : ℝ} {S j : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 ≤ p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hjS : j ≤ S)
    (ha : ∀ k ∈ Ioc j S, U k + β * w k = Y k + β * vaut)
    (hb : w j = (U j + β * w j) * os_cum p j + ∑ k ∈ Ioc j S, p k * (U k + β * w k)) :
    w j = (U j * os_cum p j + ∑ k ∈ Ioc j S, p k * (Y k + β * vaut)) /
      (1 - β * os_cum p j) := by
  have hF : os_cum p j ≤ 1 := by
    rw [← hsum, os_split p hjS]
    have : 0 ≤ ∑ k ∈ Ioc j S, p k :=
      sum_nonneg fun k hk => hp k (Ioc_subset_Ioc_left (Nat.zero_le j) hk)
    unfold os_cum
    linarith
  have hpos : 0 < 1 - β * os_cum p j := by nlinarith
  have hs : ∑ k ∈ Ioc j S, p k * (U k + β * w k) = ∑ k ∈ Ioc j S, p k * (Y k + β * vaut) :=
    sum_congr rfl fun k hk => by rw [ha k hk]
  rw [eq_div_iff hpos.ne', ← hs]
  linarith

/-- LS, (21.3.25), p. 884: any solution of the backward recursion (21.3.22a)–(21.3.22b) has
`u(cⱼ) = u(yⱼ) − β Σ_{k ≤ j} Πₖ (u(yⱼ) − u(yₖ))` and `wⱼ = v_aut + Σ_{k ≤ j} Πₖ (Yⱼ − Yₖ)`. -/
theorem eq_21_3_25 {β : ℝ} {p Y U w : ℕ → ℝ} {vaut : ℝ} {S j : ℕ}
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hv : (1 - β) * vaut = ∑ k ∈ Ioc 0 S, p k * Y k)
    (hjS : j ≤ S) (ha : ∀ k ∈ Icc j S, U k + β * w k = Y k + β * vaut)
    (hb : w j = (U j + β * w j) * os_cum p j + ∑ k ∈ Ioc j S, p k * (U k + β * w k)) :
    U j = os_uc β p Y j ∧ w j = os_w p Y vaut j := by
  have haj := ha j (mem_Icc.mpr ⟨le_rfl, hjS⟩)
  have hw : w j = os_w p Y vaut j := by
    rw [os_w_eq hsum hv hjS, hb, haj]
    congr 1
    exact sum_congr rfl fun k hk => by
      rw [ha k (mem_Icc.mpr ⟨(mem_Ioc.mp hk).1.le, (mem_Ioc.mp hk).2⟩)]
  refine ⟨?_, hw⟩
  have := eq_21_3_22a β p Y vaut j
  rw [hw] at haj
  linarith

/-- LS, (21.3.23), p. 884: the contract delivers `v₀ = Σ Πₖ [u(cₖ) + βwₖ] = v_aut`. -/
theorem eq_21_3_23 {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S : ℕ} (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hv : (1 - β) * vaut = ∑ k ∈ Ioc 0 S, p k * Y k) :
    ∑ k ∈ Ioc 0 S, p k * (os_uc β p Y k + β * os_w p Y vaut k) = vaut := by
  simp only [eq_21_3_22a, mul_add, sum_add_distrib, ← sum_mul, hsum]
  linarith

/-- LS, p. 884: `u(c₁) = u(y₁)` and `w₁ = v_aut`: the lowest-endowment household keeps its
endowment and is promised its autarky value. -/
theorem os_state_one (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) :
    os_uc β p Y 1 = Y 1 ∧ os_w p Y vaut 1 = vaut := by
  simp [os_uc, os_w]

/-- `Σ_{k ≤ j} Πₖ (Yⱼ − Yₖ) > 0` for `j ≥ 2` when the probabilities are positive and `Y` is
strictly increasing on the states. -/
theorem os_gap_pos {p Y : ℕ → ℝ} {S j : ℕ} (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hY : StrictMonoOn Y (Set.Icc 1 S)) (hj : 2 ≤ j) (hjS : j ≤ S) :
    0 < ∑ k ∈ Ioc 0 j, p k * (Y j - Y k) := by
  have hmem : ∀ k ∈ Ioc 0 j, k ∈ Set.Icc 1 S := fun k hk =>
    ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans hjS⟩
  have hjm : j ∈ Set.Icc 1 S := ⟨by omega, hjS⟩
  have hnn : ∀ k ∈ Ioc 0 j, 0 ≤ p k * (Y j - Y k) := fun k hk =>
    mul_nonneg (hp k (Ioc_subset_Ioc_right hjS hk)).le
      (sub_nonneg.mpr (hY.monotoneOn (hmem k hk) hjm (mem_Ioc.mp hk).2))
  have h1 : (1 : ℕ) ∈ Ioc 0 j := mem_Ioc.mpr ⟨by omega, by omega⟩
  have hlt : 0 < p 1 * (Y j - Y 1) :=
    mul_pos (hp 1 (Ioc_subset_Ioc_right hjS h1))
      (sub_pos.mpr (hY (hmem 1 h1) hjm (by omega)))
  exact hlt.trans_le (single_le_sum hnn h1)

/-- LS, p. 884: `u(cⱼ) < u(yⱼ)` for `j ≥ 2`: a household with a record endowment above `y₁`
surrenders part of it. -/
theorem os_uc_lt {β : ℝ} (hβ : 0 < β) {p Y : ℕ → ℝ} {S j : ℕ} (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hY : StrictMonoOn Y (Set.Icc 1 S)) (hj : 2 ≤ j) (hjS : j ≤ S) : os_uc β p Y j < Y j := by
  have := mul_pos hβ (os_gap_pos hp hY hj hjS)
  unfold os_uc
  linarith

/-- LS, p. 885: the promised values `wⱼ` strictly increase with the record state `j`:
`w_{j+1} − wⱼ = F j (Y_{j+1} − Yⱼ)`. -/
theorem os_w_succ (p Y : ℕ → ℝ) (vaut : ℝ) (j : ℕ) :
    os_w p Y vaut (j + 1) - os_w p Y vaut j = os_cum p j * (Y (j + 1) - Y j) := by
  unfold os_w os_cum
  rw [sum_Ioc_succ_top (Nat.zero_le j)]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- `u(c_{j+1}) − u(cⱼ) = (1 − β F j)(Y_{j+1} − Yⱼ)`. -/
theorem os_uc_succ (β : ℝ) (p Y : ℕ → ℝ) (j : ℕ) :
    os_uc β p Y (j + 1) - os_uc β p Y j = (1 - β * os_cum p j) * (Y (j + 1) - Y j) := by
  unfold os_uc os_cum
  rw [sum_Ioc_succ_top (Nat.zero_le j)]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- `F` is monotone and `F j ≤ 1` on the states. -/
theorem os_cum_le_one {p : ℕ → ℝ} {S j : ℕ} (hp : ∀ k ∈ Ioc 0 S, 0 ≤ p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hjS : j ≤ S) : os_cum p j ≤ 1 := by
  rw [← hsum, os_split p hjS]
  have : 0 ≤ ∑ k ∈ Ioc j S, p k :=
    sum_nonneg fun k hk => hp k (Ioc_subset_Ioc_left (Nat.zero_le j) hk)
  unfold os_cum
  linarith

/-- `F j > 0` for `j ≥ 1`. -/
theorem os_cum_pos {p : ℕ → ℝ} {S j : ℕ} (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hj : 1 ≤ j)
    (hjS : j ≤ S) : 0 < os_cum p j := by
  have h1 : (1 : ℕ) ∈ Ioc 0 j := mem_Ioc.mpr ⟨by omega, hj⟩
  exact (hp 1 (Ioc_subset_Ioc_right hjS h1)).trans_le (single_le_sum (fun k hk =>
    (hp k (Ioc_subset_Ioc_right hjS hk)).le) h1)

/-- LS, pp. 884–885: `w₁ < w₂ < ⋯ < w_S` and `u(c₁) < ⋯ < u(c_S)`: both increase strictly with
the record state. -/
theorem os_strictMono {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p Y : ℕ → ℝ} {vaut : ℝ} {S : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hY : StrictMonoOn Y (Set.Icc 1 S)) :
    StrictMonoOn (os_w p Y vaut) (Set.Icc 1 S) ∧ StrictMonoOn (os_uc β p Y) (Set.Icc 1 S) := by
  have step : ∀ j, 1 ≤ j → j + 1 ≤ S →
      os_w p Y vaut j < os_w p Y vaut (j + 1) ∧ os_uc β p Y j < os_uc β p Y (j + 1) := by
    intro j hj hjS
    have hF := os_cum_pos hp hj (by omega)
    have hF1 := os_cum_le_one (fun k hk => (hp k hk).le) hsum (show j ≤ S by omega)
    have hd : 0 < Y (j + 1) - Y j :=
      sub_pos.mpr (hY ⟨hj, by omega⟩ ⟨by omega, hjS⟩ (by omega))
    have h1 := os_w_succ p Y vaut j
    have h2 := os_uc_succ β p Y j
    have hb : 0 < 1 - β * os_cum p j := by nlinarith
    exact ⟨by nlinarith [mul_pos hF hd], by nlinarith [mul_pos hb hd]⟩
  have key : ∀ (f : ℕ → ℝ), (∀ j, 1 ≤ j → j + 1 ≤ S → f j < f (j + 1)) →
      StrictMonoOn f (Set.Icc 1 S) := by
    intro f hf a ha b hb hab
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction n with
    | zero => exact hf a ha.1 (by have := hb.2; omega)
    | succ n ih =>
      have hb' : a + n + 1 ∈ Set.Icc 1 S := ⟨by omega, by have := hb.2; omega⟩
      exact (ih hb' (by omega)).trans (hf _ (by omega) (by have := hb.2; omega))
  exact ⟨key _ fun j hj hjS => (step j hj hjS).1, key _ fun j hj hjS => (step j hj hjS).2⟩

/-- LS, (21.3.32), p. 889: `Φ` for the piece on which the `m` lowest states receive `c̃`:
`Φ(v₀) = [(1 − β F m) v₀ − Σ_{j > m} Πⱼ (Yⱼ + βv_aut)]/F m` (the book's `Φ_{m+1}`). -/
noncomputable def os_Phi (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) (v : ℝ) : ℝ :=
  ((1 - β * os_cum p m) * v - ∑ j ∈ Ioc m S, p j * (Y j + β * vaut)) / os_cum p m

/-- LS, (21.3.26) and (21.3.32), pp. 885 and 889: with `F m > 0`, `ũ = u(c̃)` solves
`v₀ = F m [ũ + βv₀] + Σ_{j > m} Πⱼ [u(cⱼ) + βwⱼ]` if and only if `ũ = Φ(v₀)`. -/
theorem eq_21_3_26 (β : ℝ) {p Y : ℕ → ℝ} (vaut : ℝ) (S m : ℕ) (hF : 0 < os_cum p m)
    (v ut : ℝ) :
    v = os_cum p m * (ut + β * v) +
        ∑ j ∈ Ioc m S, p j * (os_uc β p Y j + β * os_w p Y vaut j) ↔
      ut = os_Phi β p Y vaut S m v := by
  simp only [eq_21_3_22a]
  unfold os_Phi
  rw [eq_div_iff hF.ne']
  constructor <;> intro h <;> linarith

/-- LS, (21.3.36), p. 890: `Φₖ(wₖ) = Φ_{k+1}(wₖ) = u(cₖ)`; in the shifted indexing,
`os_Phi (k − 1) (wₖ) = os_Phi k (wₖ) = u(cₖ)` for `2 ≤ k ≤ S` (the first needs `F(k − 1) > 0`).
This is the continuity of `c̃(v₀)` at the kinks `wₖ`. -/
theorem eq_21_3_36 {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S k : ℕ}
    (hsum : ∑ j ∈ Ioc 0 S, p j = 1) (hv : (1 - β) * vaut = ∑ j ∈ Ioc 0 S, p j * Y j)
    (hk : 1 ≤ k) (hkS : k ≤ S) (hF0 : 0 < os_cum p (k - 1)) (hF1 : 0 < os_cum p k) :
    os_Phi β p Y vaut S (k - 1) (os_w p Y vaut k) = os_uc β p Y k ∧
      os_Phi β p Y vaut S k (os_w p Y vaut k) = os_uc β p Y k := by
  have hw := os_w_eq (β := β) hsum hv hkS
  have ha := eq_21_3_22a β p Y vaut k
  have hk' : k - 1 + 1 = k := by omega
  have hcum : os_cum p k = os_cum p (k - 1) + p k := by
    unfold os_cum
    conv_lhs => rw [← hk']
    rw [sum_Ioc_succ_top (Nat.zero_le _), hk']
  have hsplit : ∑ j ∈ Ioc (k - 1) S, p j * (Y j + β * vaut) =
      p k * (Y k + β * vaut) + ∑ j ∈ Ioc k S, p j * (Y j + β * vaut) := by
    rw [← sum_Ioc_consecutive _ (show k - 1 ≤ k by omega) hkS]
    congr 1
    rw [show Ioc (k - 1) k = {k} by
      ext x; simp only [mem_Ioc, mem_singleton]; omega, sum_singleton]
  constructor
  · unfold os_Phi
    rw [div_eq_iff hF0.ne', hsplit]
    linear_combination hw + (Y k + β * vaut) * hcum - os_cum p (k - 1) * ha
  · unfold os_Phi
    rw [div_eq_iff hF1.ne']
    linear_combination hw - os_cum p k * ha

/-- LS, p. 885: for `v₀ ∈ [w_{k−1}, w_k)` the contract that awards `(c̃, v₀)` to the `k − 1`
lowest record states satisfies their participation constraints: if `u(c̃) ≥ u(c_{k−1})` and
`v₀ ≥ w_{k−1}` then `u(c̃) + βv₀ ≥ u(yⱼ) + βv_aut` for every `j ≤ k − 1`. -/
theorem os_low_states_PC {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p Y : ℕ → ℝ} {vaut : ℝ}
    {S m : ℕ} (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hY : StrictMonoOn Y (Set.Icc 1 S)) (hm : 1 ≤ m) (hmS : m ≤ S) {ut v : ℝ}
    (hu : os_uc β p Y m ≤ ut) (hv : os_w p Y vaut m ≤ v) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    Y j + β * vaut ≤ ut + β * v := by
  have hmono := os_strictMono (vaut := vaut) hβ0 hβ1 hp hsum hY
  have h1 : os_uc β p Y j ≤ os_uc β p Y m :=
    hmono.2.monotoneOn ⟨hj, by omega⟩ ⟨hm, hmS⟩ hjm
  have h2 : os_w p Y vaut j ≤ os_w p Y vaut m :=
    hmono.1.monotoneOn ⟨hj, by omega⟩ ⟨hm, hmS⟩ hjm
  rw [← eq_21_3_22a β p Y vaut j]
  nlinarith

/-- LS, pp. 885–886: for `v₀ ≥ w_S` the constant contract with `u(c̃) = (1 − β) v₀` delivers
`v₀` and satisfies every participation constraint `u(c̃) + βv₀ ≥ u(yⱼ) + βv_aut`. -/
theorem os_constant_contract {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p Y : ℕ → ℝ} {vaut : ℝ}
    {S : ℕ} (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hv : (1 - β) * vaut = ∑ k ∈ Ioc 0 S, p k * Y k) (hY : StrictMonoOn Y (Set.Icc 1 S))
    {v₀ : ℝ} (hv₀ : os_w p Y vaut S ≤ v₀) {j : ℕ} (hj : 1 ≤ j) (hjS : j ≤ S) :
    ∑ k ∈ Ioc 0 S, p k * ((1 - β) * v₀ + β * v₀) = v₀ ∧
      Y j + β * vaut ≤ (1 - β) * v₀ + β * v₀ := by
  refine ⟨by simp only [← sum_mul, hsum]; ring, ?_⟩
  have hS : 1 ≤ S := hj.trans hjS
  have hwS := eq_21_3_21b hβ1 hsum hv
  rw [eq_div_iff (by linarith)] at hwS
  have h := os_low_states_PC (vaut := vaut) hβ0 hβ1 hp hsum hY hS le_rfl
    (ut := (1 - β) * v₀) (v := v₀) (by nlinarith) hv₀ hj hjS
  exact h

/-- The record state `s(t) = max{s₀, …, s_t}`. -/
def os_record (s : ℕ → ℕ) (t : ℕ) : ℕ := (range (t + 1)).sup s

/-- `s(t + 1) = max{s(t), s_{t+1}}`. -/
theorem os_record_succ (s : ℕ → ℕ) (t : ℕ) :
    os_record s (t + 1) = max (os_record s t) (s (t + 1)) := by
  unfold os_record
  rw [range_add_one, sup_insert, max_comm]

/-- LS, (21.3.27b), p. 886: if promised values follow `v_{t+1} = max{ℓ₁(y_t), v_t}` (21.3.19)
with `ℓ₁(yₛ) = wₛ` increasing in `s`, then `v_{t+1} = max{v₀, w_{s(t)}}`, with `s(t)` the
record state. -/
theorem eq_21_3_27b {w : ℕ → ℝ} (hw : Monotone w) (s : ℕ → ℕ) (v : ℕ → ℝ)
    (hv : ∀ t, v (t + 1) = max (w (s t)) (v t)) (t : ℕ) :
    v (t + 1) = max (v 0) (w (os_record s t)) := by
  induction t with
  | zero => rw [hv 0, max_comm]; simp [os_record]
  | succ t ih =>
    rw [hv (t + 1), ih, os_record_succ, hw.map_max]
    rw [max_comm (w (os_record s t)), ← max_assoc, max_comm (w (s (t + 1))), max_assoc]

/-- LS, (21.3.27a), p. 886, in utility terms: if `u(c_t) = max{u(g₁(y_t)), G(v_t)}` (21.3.18),
where `G(v) = u(g₂(v))` is increasing with `G(v₀) = u(c̃)` and `G(wₛ) = u(cₛ) = u(g₁(yₛ))`,
then `u(c_t) = max{u(c̃), u(c_{s(t)})}`. -/
theorem eq_21_3_27a {w U : ℕ → ℝ} (hw : Monotone w) (hU : Monotone U) {G : ℝ → ℝ}
    (hG : Monotone G) (hGw : ∀ j, G (w j) = U j) (s : ℕ → ℕ) (v uc : ℕ → ℝ)
    (hv : ∀ t, v (t + 1) = max (w (s t)) (v t))
    (hc : ∀ t, uc t = max (U (s t)) (G (v t))) (t : ℕ) :
    uc t = max (G (v 0)) (U (os_record s t)) := by
  cases t with
  | zero => rw [hc 0, max_comm]; simp [os_record]
  | succ t =>
    rw [hc, eq_21_3_27b hw s v hv t, hG.map_max, hGw, os_record_succ, hU.map_max]
    rw [max_comm (U (os_record s t)), ← max_assoc, max_comm (U (s (t + 1))), max_assoc]

end LS.IncentivesInsurance
