import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import RecursiveContracts.LCLagrangian
import RecursiveContracts.HIOptimal
import RecursiveContracts.HIConcavity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.Field.Basic
import RecursiveContracts.HIBasics
import Mathlib.Analysis.Convex.Basic
import RecursiveContracts.LCAutarky
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Profits of the optimal contract (LS §21.3.4)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.3.4, pp. 886–888.

With `cⱼ` the record-`j` consumption of the closed form (21.3.25), `Aⱼ = Σ_{k ≤ j} Πₖ yₖ` and
`F j = Σ_{k ≤ j} Πₖ`, we prove:
* the upper bound (21.3.29) `cⱼ ≤ ĉⱼ = (1 − βF j) yⱼ + β Aⱼ` by Jensen's inequality, strict
  for `j ≥ 2`, and the bounds (21.3.30)–(21.3.31) on the first-period and later profits of the
  "limited obligation" of record `j`;
* the value of the limited obligation `Lⱼ = (yⱼ − cⱼ) + β(Aⱼ − F j cⱼ)/(1 − βF j)` equals
  `(ĉⱼ − cⱼ)/(1 − βF j) ≥ 0`, with `L₁ = 0`;
* the profit recursion (21.3.28) is solved by the explicit profits `pr_P` (backward induction);
* `P(v_aut) = Σᵢ Πᵢ Lᵢ/(1 − βF(i − 1))`: the optimal contract at `v_aut` is the constellation of
  limited obligations, each weighted by the expected discounted number of first arrivals of
  record `i`; hence **`P(v_aut) > 0`** whenever `S ≥ 2`;
* the zero-profit condition, the sign of `P(w_S)` against `c_S − E y`, and `v_pool > w_S` when
  `P(w_S) > 0`;
* the existence of the consumption numbers `cⱼ` (intermediate value theorem) and a concrete
  instance with `u = log`.
-/

namespace LS.IncentivesInsurance

open Finset

/-- `Aⱼ = Σ_{k ≤ j} Πₖ yₖ`. -/
def pr_A (p y : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ Ioc 0 j, p k * y k

/-- LS, (21.3.29), p. 887: the upper bound `ĉⱼ = (1 − β F j) yⱼ + β Aⱼ`. -/
def pr_chat (β : ℝ) (p y : ℕ → ℝ) (j : ℕ) : ℝ := (1 - β * os_cum p j) * y j + β * pr_A p y j

/-- LS, p. 887: the expected discounted profit of the limited obligation of record `j`:
`(yⱼ − cⱼ) + β (Aⱼ − F j cⱼ)/(1 − β F j)`. -/
noncomputable def pr_L (β : ℝ) (p y c : ℕ → ℝ) (j : ℕ) : ℝ :=
  (y j - c j) + β * (pr_A p y j - os_cum p j * c j) / (1 - β * os_cum p j)

/-- The tail `Kₖ = Σ_{i > k} Πᵢ Lᵢ/(1 − β F(i − 1))`. -/
noncomputable def pr_K (β : ℝ) (p y c : ℕ → ℝ) (S k : ℕ) : ℝ :=
  ∑ i ∈ Ioc k S, p i * pr_L β p y c i / (1 - β * os_cum p (i - 1))

/-- The moneylender's profit `P(wₖ)` from a household entering with record `k`. -/
noncomputable def pr_P (β : ℝ) (p y c : ℕ → ℝ) (S k : ℕ) : ℝ :=
  (pr_A p y k - os_cum p k * c k) / (1 - β * os_cum p k) + pr_K β p y c S k

/-- `1 − β F j > 0` on the states. -/
theorem pr_denom_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p : ℕ → ℝ} {S j : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 ≤ p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hjS : j ≤ S) :
    0 < 1 - β * os_cum p j := by
  have := os_cum_le_one hp hsum hjS
  nlinarith

/-- Peeling off the lowest state above `k`. -/
theorem pr_sum_Ioc_bot (f : ℕ → ℝ) {k S : ℕ} (h : k < S) :
    ∑ i ∈ Ioc k S, f i = f (k + 1) + ∑ i ∈ Ioc (k + 1) S, f i := by
  rw [← sum_Ioc_consecutive f (Nat.le_succ k) h, Nat.Ioc_succ_singleton, sum_singleton]

/-- `F(k + 1) = F k + Π_{k+1}`. -/
theorem pr_cum_succ (p : ℕ → ℝ) (k : ℕ) : os_cum p (k + 1) = os_cum p k + p (k + 1) := by
  unfold os_cum
  rw [sum_Ioc_succ_top (Nat.zero_le k)]

/-- The limited obligation in closed form: `Lⱼ = (ĉⱼ − cⱼ)/(1 − β F j)`. -/
theorem pr_L_eq {β : ℝ} {p y c : ℕ → ℝ} {j : ℕ} (hd : 0 < 1 - β * os_cum p j) :
    pr_L β p y c j = (pr_chat β p y j - c j) / (1 - β * os_cum p j) := by
  unfold pr_L pr_chat
  field_simp
  ring

/-- LS, (21.3.29), p. 887: by Jensen's inequality, `u(cⱼ) = (1 − βF j) u(yⱼ) + β Σ_{k ≤ j} Πₖ u(yₖ)`
is at most `u(ĉⱼ)`, so `cⱼ ≤ ĉⱼ`; the inequality is strict for `j ≥ 2`. Here `u` is strictly
concave and strictly increasing on a convex set `D` containing the endowments. -/
theorem eq_21_3_29 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p y : ℕ → ℝ} {u : ℝ → ℝ} {D : Set ℝ}
    {S j : ℕ} (hD : Convex ℝ D) (hu : StrictConcaveOn ℝ D u) (hum : StrictMonoOn u D)
    (hyD : ∀ k ∈ Ioc 0 S, y k ∈ D) (hy : StrictMonoOn y (Set.Icc 1 S))
    (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hj : 1 ≤ j) (hjS : j ≤ S)
    {cj : ℝ} (hcD : cj ∈ D) (hc : u cj = os_uc β p (fun k => u (y k)) j) :
    cj ≤ pr_chat β p y j ∧ (2 ≤ j → cj < pr_chat β p y j) := by
  set F := os_cum p j with hFdef
  have hF : 0 < F := os_cum_pos hp hj hjS
  have hF1 : F ≤ 1 := os_cum_le_one (fun k hk => (hp k hk).le) hsum hjS
  have hsub : ∀ k ∈ Ioc 0 j, k ∈ Ioc 0 S := fun k hk => Ioc_subset_Ioc_right hjS hk
  set wt : ℕ → ℝ := fun k => p k / F with hwt
  have hw0 : ∀ k ∈ Ioc 0 j, 0 < wt k := fun k hk => div_pos (hp k (hsub k hk)) hF
  have hw1 : ∑ k ∈ Ioc 0 j, wt k = 1 := by
    simp only [hwt, ← Finset.sum_div]
    change F / F = 1
    exact div_self hF.ne'
  have hmem : ∀ k ∈ Ioc 0 j, y k ∈ D := fun k hk => hyD k (hsub k hk)
  set ab := ∑ k ∈ Ioc 0 j, wt k • y k with hab
  have habD : ab ∈ D := hD.sum_mem (fun k hk => (hw0 k hk).le) hw1 hmem
  have hab_eq : ab = pr_A p y j / F := by
    simp only [hab, hwt, smul_eq_mul, pr_A, Finset.sum_div]
    exact sum_congr rfl fun k _ => by ring
  have hyj : y j ∈ D := hyD j (mem_Ioc.mpr ⟨by omega, hjS⟩)
  have ha : 0 < 1 - β * F := by nlinarith
  have hb : 0 < β * F := mul_pos hβ0 hF
  have hchat : pr_chat β p y j = (1 - β * F) • y j + (β * F) • ab := by
    rw [hab_eq, smul_eq_mul, smul_eq_mul, pr_chat, ← hFdef]
    field_simp
  have hchatD : pr_chat β p y j ∈ D := hchat ▸ hD hyj habD ha.le hb.le (by ring)
  have h2 := hu.concaveOn.2 hyj habD ha.le hb.le (by ring)
  rw [← hchat] at h2
  have hsd := os_sum_diff p (fun k => u (y k)) j
  have hw2 : β * F * ∑ k ∈ Ioc 0 j, wt k • u (y k) = β * ∑ k ∈ Ioc 0 j, p k * u (y k) := by
    simp only [hwt, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun k _ => by field_simp [hF.ne']
  have hUc : u cj = (1 - β * F) * u (y j) + (β * F) * ∑ k ∈ Ioc 0 j, wt k • u (y k) := by
    rw [hw2, hc, os_uc, hsd, ← hFdef]
    ring
  have hJ : ∑ k ∈ Ioc 0 j, wt k * u (y k) ≤ u ab := by
    have h := hu.concaveOn.le_map_sum (fun k hk => (hw0 k hk).le) hw1 hmem
    simp only [smul_eq_mul] at h
    rw [hab]; simpa only [smul_eq_mul] using h
  simp only [smul_eq_mul] at hUc h2
  have hle : u cj ≤ u (pr_chat β p y j) := by
    rw [hUc]; nlinarith [mul_le_mul_of_nonneg_left hJ hb.le]
  refine ⟨(hum.le_iff_le hcD hchatD).mp hle, fun hj2 => ?_⟩
  have hJs : ∑ k ∈ Ioc 0 j, wt k * u (y k) < u ab := by
    have h := hu.lt_map_sum (fun k hk => hw0 k hk) hw1 hmem
      ⟨1, mem_Ioc.mpr ⟨by omega, hj⟩, j, mem_Ioc.mpr ⟨by omega, le_rfl⟩, by
        have := hy ⟨le_rfl, by omega⟩ ⟨hj, hjS⟩ (by omega : 1 < j); exact this.ne⟩
    rw [hab]; simpa only [smul_eq_mul] using h
  have hlt : u cj < u (pr_chat β p y j) := by
    rw [hUc]; nlinarith [mul_lt_mul_of_pos_left hJs hb]
  exact (hum.lt_iff_lt hcD hchatD).mp hlt

/-- LS, (21.3.30), p. 887: in the first period the limited obligation earns
`yⱼ − cⱼ ≥ β Σ_{k ≤ j} Πₖ (yⱼ − yₖ)`. -/
theorem eq_21_3_30 {β : ℝ} {p y : ℕ → ℝ} {j : ℕ} {cj : ℝ} (hc : cj ≤ pr_chat β p y j) :
    β * ∑ k ∈ Ioc 0 j, p k * (y j - y k) ≤ y j - cj := by
  have : y j - pr_chat β p y j = β * ∑ k ∈ Ioc 0 j, p k * (y j - y k) := by
    rw [os_sum_diff, pr_chat, pr_A]
    ring
  linarith

/-- LS, (21.3.31), p. 887: the later periods of the limited obligation earn
`Σ_{t ≥ 1} βᵗ (F j)ᵗ [Aⱼ/F j − cⱼ] = β (Aⱼ − F j cⱼ)/(1 − β F j) ≥ −β Σ_{k ≤ j} Πₖ (yⱼ − yₖ)`. -/
theorem eq_21_3_31 {β : ℝ} (hβ0 : 0 ≤ β) {p y : ℕ → ℝ} {j : ℕ} (hF : 0 < os_cum p j)
    (hd : 0 < 1 - β * os_cum p j) {cj : ℝ} (hc : cj ≤ pr_chat β p y j) :
    ∑' t : ℕ, (β * os_cum p j) ^ (t + 1) * (pr_A p y j / os_cum p j - cj) =
        β * (pr_A p y j - os_cum p j * cj) / (1 - β * os_cum p j) ∧
      -(β * ∑ k ∈ Ioc 0 j, p k * (y j - y k)) ≤
        β * (pr_A p y j - os_cum p j * cj) / (1 - β * os_cum p j) := by
  set F := os_cum p j
  have hq0 : 0 ≤ β * F := mul_nonneg hβ0 hF.le
  have hq1 : β * F < 1 := by linarith
  constructor
  · simp_rw [pow_succ, mul_assoc]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
    field_simp
  · rw [le_div_iff₀ hd, os_sum_diff]
    have hcc : β * F * cj ≤ β * F * pr_chat β p y j := mul_le_mul_of_nonneg_left hc hq0
    unfold pr_chat at hcc
    change -(β * (F * y j - pr_A p y j)) * (1 - β * F) ≤ β * (pr_A p y j - F * cj)
    nlinarith

/-- LS, p. 888: the limited obligation at least breaks even, `Lⱼ ≥ 0`, strictly if
`cⱼ < ĉⱼ`. -/
theorem pr_L_nonneg {β : ℝ} {p y c : ℕ → ℝ} {j : ℕ} (hd : 0 < 1 - β * os_cum p j)
    (hc : c j ≤ pr_chat β p y j) :
    0 ≤ pr_L β p y c j ∧ (c j < pr_chat β p y j → 0 < pr_L β p y c j) := by
  rw [pr_L_eq hd]
  exact ⟨div_nonneg (by linarith) hd.le, fun h => div_pos (by linarith) hd⟩

/-- LS, p. 887: for `y₁` the limited obligation has zero profit, since `ĉ₁ = c₁ = y₁`. -/
theorem pr_L_one {β : ℝ} {p y c : ℕ → ℝ} (hd : 0 < 1 - β * os_cum p 1) (hc : c 1 = y 1) :
    pr_L β p y c 1 = 0 := by
  rw [pr_L_eq hd, pr_chat, pr_A, os_cum, hc]
  simp only [Nat.Ioc_succ_singleton, zero_add, sum_singleton]
  ring

/-- The backward-induction identity: `Σ_{j > k} Πⱼ (yⱼ − cⱼ + βP(wⱼ)) = (1 − β F k) Kₖ`. -/
theorem pr_tail_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {S : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 ≤ p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1) :
    ∀ k ≤ S, ∑ j ∈ Ioc k S, p j * (y j - c j + β * pr_P β p y c S j) =
      (1 - β * os_cum p k) * pr_K β p y c S k := by
  have hL : ∀ j, y j - c j + β * pr_P β p y c S j =
      pr_L β p y c j + β * pr_K β p y c S j := fun j => by
    unfold pr_P pr_L; ring
  simp_rw [hL]
  have key : ∀ d k, k + d = S → ∑ j ∈ Ioc k S, p j * (pr_L β p y c j + β * pr_K β p y c S j) =
      (1 - β * os_cum p k) * pr_K β p y c S k := by
    intro d
    induction d with
    | zero => intro k hk; subst hk; simp [pr_K]
    | succ d ih =>
      intro k hk
      have hkS : k < S := by omega
      have hk1 := ih (k + 1) (by omega)
      have hdk := pr_denom_pos hβ0 hβ1 hp hsum hkS.le
      rw [pr_sum_Ioc_bot _ hkS, hk1]
      have hK : pr_K β p y c S k = p (k + 1) * pr_L β p y c (k + 1) /
          (1 - β * os_cum p k) + pr_K β p y c S (k + 1) := by
        unfold pr_K
        rw [pr_sum_Ioc_bot _ hkS, Nat.add_sub_cancel]
      rw [hK, pr_cum_succ]
      field_simp
      ring
  exact fun k hk => key (S - k) k (by omega)

/-- LS, (21.3.28b), p. 886: the profits `P(wₖ)` satisfy
`P(wₖ) = Σ_{j ≤ k} Πⱼ (yⱼ − cₖ) + Σ_{j > k} Πⱼ (yⱼ − cⱼ)
+ β [Σ_{j ≤ k} Πⱼ P(wₖ) + Σ_{j > k} Πⱼ P(wⱼ)]`.
-/
theorem eq_21_3_28b {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {S : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 ≤ p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1) {k : ℕ} (hkS : k ≤ S) :
    pr_P β p y c S k = ∑ j ∈ Ioc 0 k, p j * (y j - c k) + ∑ j ∈ Ioc k S, p j * (y j - c j) +
      β * (∑ j ∈ Ioc 0 k, p j * pr_P β p y c S k + ∑ j ∈ Ioc k S, p j * pr_P β p y c S j) := by
  have ht := pr_tail_eq (y := y) (c := c) hβ0 hβ1 hp hsum k hkS
  have hd := pr_denom_pos hβ0 hβ1 hp hsum hkS
  have h1 : ∑ j ∈ Ioc 0 k, p j * (y j - c k) = pr_A p y k - os_cum p k * c k := by
    simp only [pr_A, os_cum, mul_sub, sum_sub_distrib, ← sum_mul]
  have h2 : ∑ j ∈ Ioc 0 k, p j * pr_P β p y c S k = os_cum p k * pr_P β p y c S k := by
    rw [← sum_mul]; rfl
  have h3 : ∑ j ∈ Ioc k S, p j * (y j - c j + β * pr_P β p y c S j) =
      ∑ j ∈ Ioc k S, p j * (y j - c j) + β * ∑ j ∈ Ioc k S, p j * pr_P β p y c S j := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  have hPk : pr_P β p y c S k * (1 - β * os_cum p k) = pr_A p y k - os_cum p k * c k +
      (1 - β * os_cum p k) * pr_K β p y c S k := by
    unfold pr_P
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    ring
  rw [h1, h2]
  have h4 := h3.symm.trans ht
  linear_combination hPk - h4

/-- LS, (21.3.28a), p. 886: `P(w_S) = Σⱼ Πⱼ (yⱼ − c_S)/(1 − β)`. -/
theorem eq_21_3_28a {β : ℝ} {p y c : ℕ → ℝ} {S : ℕ} (hsum : ∑ k ∈ Ioc 0 S, p k = 1) :
    pr_P β p y c S S = ∑ j ∈ Ioc 0 S, p j * (y j - c S) / (1 - β) := by
  have hF : os_cum p S = 1 := hsum
  simp only [pr_P, pr_K, Ioc_self, sum_empty, add_zero, hF, mul_one, ← Finset.sum_div]
  simp only [pr_A, mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]

/-- The profit of the contract that starts at `v₀ = v_aut`: by (21.3.4) it is
`Σⱼ Πⱼ [(yⱼ − cⱼ) + β P(wⱼ)]`. -/
noncomputable def pr_Pvaut (β : ℝ) (p y c : ℕ → ℝ) (S : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 S, p j * (y j - c j + β * pr_P β p y c S j)

/-- LS, p. 888: "the optimal contract with an initial promised value of `v_aut` can be viewed as
a particular constellation of all of the described limited obligations":
`P(v_aut) = Σᵢ Πᵢ Lᵢ/(1 − β F(i − 1))`. The weight `Πᵢ/(1 − β F(i − 1)) = Σₜ βᵗ F(i − 1)ᵗ Πᵢ`
is the expected discounted number of dates at which the record first reaches `i`. -/
theorem pr_Pvaut_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {S : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 ≤ p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1) :
    pr_Pvaut β p y c S = ∑ i ∈ Ioc 0 S, p i * pr_L β p y c i / (1 - β * os_cum p (i - 1)) := by
  have h := pr_tail_eq (y := y) (c := c) hβ0 hβ1 hp hsum 0 (Nat.zero_le S)
  simp only [os_cum, Ioc_self, sum_empty, mul_zero, sub_zero, one_mul] at h
  exact h

/-- LS, p. 885: since `v₀ = v_aut = w₁`, `P(v_aut) = P(w₁)` when `c₁ = y₁`. -/
theorem pr_Pvaut_eq_P_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {S : ℕ}
    (hS : 1 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 ≤ p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hc : c 1 = y 1) : pr_Pvaut β p y c S = pr_P β p y c S 1 := by
  have hd1 := pr_denom_pos hβ0 hβ1 hp hsum hS
  rw [pr_Pvaut_eq hβ0 hβ1 hp hsum, pr_P, ← pr_K, pr_K, pr_sum_Ioc_bot _ (by omega : 0 < S)]
  rw [pr_L_one hd1 hc]
  have : pr_A p y 1 - os_cum p 1 * c 1 = 0 := by
    simp [pr_A, os_cum, hc]
  rw [this, zero_div, zero_add, mul_zero, zero_div, zero_add, zero_add]
  rfl

/-- LS, p. 888, **`P(v_aut) > 0`**: with at least two endowment states, a contract that offers
the initial promised value `v_aut` earns strictly positive expected profits. The numbers `cⱼ`
are the closed form (21.3.25), `u(cⱼ) = os_uc`. -/
theorem pr_Pvaut_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {u : ℝ → ℝ}
    {D : Set ℝ} {S : ℕ} (hS : 2 ≤ S) (hD : Convex ℝ D) (hu : StrictConcaveOn ℝ D u)
    (hum : StrictMonoOn u D) (hyD : ∀ k ∈ Ioc 0 S, y k ∈ D) (hy : StrictMonoOn y (Set.Icc 1 S))
    (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hcD : ∀ j ∈ Ioc 0 S, c j ∈ D)
    (hc : ∀ j ∈ Ioc 0 S, u (c j) = os_uc β p (fun k => u (y k)) j) :
    0 < pr_Pvaut β p y c S := by
  have hp0 : ∀ k ∈ Ioc 0 S, 0 ≤ p k := fun k hk => (hp k hk).le
  rw [pr_Pvaut_eq hβ0.le hβ1 hp0 hsum]
  have hbd : ∀ i ∈ Ioc 0 S, c i ≤ pr_chat β p y i ∧ (2 ≤ i → c i < pr_chat β p y i) :=
    fun i hi => eq_21_3_29 hβ0 hβ1 hD hu hum hyD hy hp hsum (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2
      (hcD i hi) (hc i hi)
  have hterm : ∀ i ∈ Ioc 0 S, 0 ≤ p i * pr_L β p y c i / (1 - β * os_cum p (i - 1)) ∧
      (2 ≤ i → 0 < p i * pr_L β p y c i / (1 - β * os_cum p (i - 1))) := by
    intro i hi
    have hiS := (mem_Ioc.mp hi).2
    have hd := pr_denom_pos hβ0.le hβ1 hp0 hsum hiS
    have hd' := pr_denom_pos hβ0.le hβ1 hp0 hsum (show i - 1 ≤ S by omega)
    have hL := pr_L_nonneg hd (hbd i hi).1
    exact ⟨div_nonneg (mul_nonneg (hp i hi).le hL.1) hd'.le, fun h2 =>
      div_pos (mul_pos (hp i hi) (hL.2 ((hbd i hi).2 h2))) hd'⟩
  exact sum_pos' (fun i hi => (hterm i hi).1)
    ⟨S, mem_Ioc.mpr ⟨by omega, le_rfl⟩, (hterm S (mem_Ioc.mpr ⟨by omega, le_rfl⟩)).2 hS⟩

/-- LS, p. 888, "Contracts with `P(v₀) = 0`": for the piece on which the `m` lowest states
receive `(c̃, v₀)` (with `F m < 1/β`), the profit
`P(v₀) = Σ_{j ≤ m} Πⱼ (yⱼ − c̃ + βP(v₀)) + Σ_{j > m} Πⱼ (yⱼ − cⱼ +
βP(wⱼ))` vanishes if and only if `c̃` satisfies the zero-profit condition, i.e.
`c̃ = [Aₘ + Σ_{j > m} Πⱼ (yⱼ − cⱼ + βP(wⱼ))]/F m`. -/
theorem pr_zero_profit {β : ℝ} {p y c : ℕ → ℝ} {S m : ℕ} (hd : 0 < 1 - β * os_cum p m)
    {ct P0 : ℝ}
    (hP : P0 = ∑ j ∈ Ioc 0 m, p j * (y j - ct + β * P0) +
      ∑ j ∈ Ioc m S, p j * (y j - c j + β * pr_P β p y c S j)) :
    P0 = 0 ↔ 0 = ∑ j ∈ Ioc 0 m, p j * (y j - ct) +
      ∑ j ∈ Ioc m S, p j * (y j - c j + β * pr_P β p y c S j) := by
  have hs : ∑ j ∈ Ioc 0 m, p j * (y j - ct + β * P0) =
      ∑ j ∈ Ioc 0 m, p j * (y j - ct) + os_cum p m * β * P0 := by
    simp only [mul_add, sum_add_distrib, os_cum, sum_mul]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  rw [hs] at hP
  constructor
  · intro h0; rw [h0] at hP; linarith
  · intro h
    have h' : P0 * (1 - β * os_cum p m) = 0 := by linear_combination hP - h
    exact (mul_eq_zero.mp h').resolve_right hd.ne'

/-- LS, pp. 888 and 892: `P(w_S) > 0` if and only if `c_S < E y`; in that case the first-best
pooling value exceeds `w_S`, `v_pool > w_S`, and the constant contract `c = E y` breaks even. -/
theorem pr_P_S_pos_iff {β : ℝ} (hβ1 : β < 1) {p y c : ℕ → ℝ} {u : ℝ → ℝ}
    {S : ℕ} (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hum : StrictMono u)
    (hcS : u (c S) = os_uc β p (fun k => u (y k)) S) :
    (0 < pr_P β p y c S S ↔ c S < pr_A p y S) ∧
      (c S < pr_A p y S → os_w p (fun k => u (y k)) (os_vaut β p y u S) S < os_vpool β p y u S) ∧
      ∑ j ∈ Ioc 0 S, p j * (y j - pr_A p y S) / (1 - β) = 0 := by
  have h1 : 0 < 1 - β := by linarith
  have hP : pr_P β p y c S S = (pr_A p y S - c S) / (1 - β) := by
    rw [eq_21_3_28a hsum]
    simp only [← Finset.sum_div, pr_A, mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  refine ⟨by rw [hP, div_pos_iff_of_pos_right h1, sub_pos], fun hlt => ?_, ?_⟩
  · rw [eq_21_3_21b hβ1 hsum (os_vaut_spec hβ1 p y u S), ← hcS, os_vpool]
    exact div_lt_div_of_pos_right (hum hlt) h1
  · rw [← Finset.sum_div]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul, pr_A, sub_self, zero_div]

/-- LS, p. 892: if `P(w_S) ≤ 0` then `E y ≤ c_S`. -/
theorem pr_P_S_nonpos {β : ℝ} (hβ1 : β < 1) {p y c : ℕ → ℝ} {S : ℕ}
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (h : pr_P β p y c S S ≤ 0) : pr_A p y S ≤ c S := by
  have h1 : 0 < 1 - β := by linarith
  rw [eq_21_3_28a hsum, ← Finset.sum_div] at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul] at h
  have := (div_nonpos_iff.mp h)
  rcases this with ⟨_, h2⟩ | ⟨h2, _⟩
  · linarith
  · unfold pr_A; linarith

/-- The record-`j` utility lies between `u(y₁)` and `u(yⱼ)`. -/
theorem pr_uc_mem {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p Y : ℕ → ℝ} {S j : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 ≤ p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hY : MonotoneOn Y (Set.Icc 1 S)) (hj : 1 ≤ j) (hjS : j ≤ S) :
    os_uc β p Y j ∈ Set.Icc (Y 1) (Y j) := by
  have hmem : ∀ k ∈ Ioc 0 j, k ∈ Set.Icc 1 S := fun k hk =>
    ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans hjS⟩
  have hjm : j ∈ Set.Icc 1 S := ⟨hj, hjS⟩
  have hF1 := os_cum_le_one hp hsum hjS
  have hp' : ∀ k ∈ Ioc 0 j, 0 ≤ p k := fun k hk => hp k (Ioc_subset_Ioc_right hjS hk)
  have hlo : ∑ k ∈ Ioc 0 j, p k * (Y j - Y k) ≤ os_cum p j * (Y j - Y 1) := by
    unfold os_cum
    rw [sum_mul]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (by
      linarith [hY ⟨le_rfl, hj.trans hjS⟩ (hmem k hk) (mem_Ioc.mp hk).1]) (hp' k hk)
  have hhi : 0 ≤ ∑ k ∈ Ioc 0 j, p k * (Y j - Y k) := sum_nonneg fun k hk =>
    mul_nonneg (hp' k hk) (sub_nonneg.mpr (hY (hmem k hk) hjm (mem_Ioc.mp hk).2))
  have hY1 : Y 1 ≤ Y j := hY ⟨le_rfl, hj.trans hjS⟩ hjm hj
  unfold os_uc
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hlo hβ0]

/-- LS, §21.3.3: the consumption numbers `cⱼ` exist: if `u` is continuous and increasing on
`[y₁, y_S]`, there is `cⱼ ∈ [y₁, yⱼ]` with `u(cⱼ) = u(yⱼ) − β Σ_{k ≤ j} Πₖ (u(yⱼ) − u(yₖ))`. -/
theorem pr_exists_c {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p y : ℕ → ℝ} {u : ℝ → ℝ} {S : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 ≤ p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hy : MonotoneOn y (Set.Icc 1 S)) (hu : ContinuousOn u (Set.Icc (y 1) (y S)))
    (hum : MonotoneOn u (Set.Icc (y 1) (y S))) :
    ∃ c : ℕ → ℝ, ∀ j ∈ Ioc 0 S,
      c j ∈ Set.Icc (y 1) (y j) ∧ u (c j) = os_uc β p (fun k => u (y k)) j := by
  have hY : MonotoneOn (fun k => u (y k)) (Set.Icc 1 S) := by
    intro a ha b hb hab
    have hy1 : ∀ k ∈ Set.Icc 1 S, y k ∈ Set.Icc (y 1) (y S) := fun k hk =>
      ⟨hy ⟨le_rfl, hk.1.trans hk.2⟩ hk hk.1, hy hk ⟨hk.1.trans hk.2, le_rfl⟩ hk.2⟩
    exact hum (hy1 a ha) (hy1 b hb) (hy ha hb hab)
  have hex : ∀ j ∈ Ioc 0 S, ∃ x ∈ Set.Icc (y 1) (y j), u x = os_uc β p (fun k => u (y k)) j := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ioc.mp hj).1
    have hjS := (mem_Ioc.mp hj).2
    have hsub : Set.Icc (y 1) (y j) ⊆ Set.Icc (y 1) (y S) :=
      Set.Icc_subset_Icc le_rfl (hy ⟨hj1, hjS⟩ ⟨hj1.trans hjS, le_rfl⟩ hjS)
    have h1j : y 1 ≤ y j := hy ⟨le_rfl, hj1.trans hjS⟩ ⟨hj1, hjS⟩ hj1
    obtain ⟨x, hx, hux⟩ := intermediate_value_Icc h1j (hu.mono hsub)
      (pr_uc_mem hβ0 hβ1 hp hsum hY hj1 hjS)
    exact ⟨x, hx, hux⟩
  classical
  refine ⟨fun j => if h : j ∈ Ioc 0 S then (hex j h).choose else 0, fun j hj => ?_⟩
  simp only [hj, ↓reduceDIte]
  exact (hex j hj).choose_spec

/-- LS, p. 888: a concrete instance of `P(v_aut) > 0`: two equally likely endowments `1, 2`,
`u = log`, any `β ∈ (0, 1)`. -/
theorem pr_Pvaut_pos_log {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ c : ℕ → ℝ, (∀ j ∈ Ioc 0 2, Real.log (c j) =
        os_uc β (fun _ => 1 / 2) (fun k => Real.log ((k : ℝ))) j) ∧
      0 < pr_Pvaut β (fun _ => 1 / 2) (fun k => (k : ℝ)) c 2 := by
  have hsum : ∑ k ∈ Ioc 0 2, (fun _ : ℕ => (1 / 2 : ℝ)) k = 1 := by
    simp
  have hp : ∀ k ∈ Ioc 0 2, 0 < (fun _ : ℕ => (1 / 2 : ℝ)) k := fun _ _ => by norm_num
  have hy : StrictMonoOn (fun k : ℕ => (k : ℝ)) (Set.Icc 1 2) :=
    fun a _ b _ h => Nat.cast_lt.mpr h
  have hpos : ∀ x ∈ Set.Icc ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ), 0 < x := fun x hx => by
    have := hx.1; push_cast at this; linarith
  obtain ⟨c, hc⟩ := pr_exists_c (u := Real.log) hβ0.le hβ1 (fun k hk => (hp k hk).le) hsum
    hy.monotoneOn (Real.continuousOn_log.mono fun x hx => (hpos x hx).ne')
    (fun a ha b hb hab => Real.log_le_log (hpos a ha) hab)
  refine ⟨c, fun j hj => (hc j hj).2, ?_⟩
  refine pr_Pvaut_pos hβ0 hβ1 le_rfl (convex_Ioi 0) strictConcaveOn_log_Ioi
    Real.strictMonoOn_log (fun k hk => ?_) hy hp hsum (fun j hj => ?_) (fun j hj => (hc j hj).2)
  · have := (mem_Ioc.mp hk).1
    change (0 : ℝ) < (k : ℝ)
    exact_mod_cast this
  · have h1 := (hc j hj).1.1
    change (0 : ℝ) < c j
    have : ((1 : ℕ) : ℝ) = 1 := by norm_num
    linarith

end LS.IncentivesInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The recursive formulation with one-sided commitment (LS §21.3.2)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.3.2, pp. 877–883.

The moneylender's Bellman equation (21.3.4) maximises `Σₛ Πₛ [(yₛ − cₛ) + βP(wₛ)]` subject to
promise keeping (21.3.5), the participation constraints (21.3.6) and the bounds (21.3.7)–(21.3.8).
This module states the one-step problem and its Lagrangian (21.3.9) and proves:
* the first-order conditions (21.3.10)–(21.3.11) as derivatives of the Lagrangian, and their
  consequences (21.3.12)–(21.3.13);
* the binding case: `wₛ > v`, `cₛ < yₛ`, and amnesia (21.3.14)–(21.3.16) (the solution of
  (21.3.14)–(21.3.15) is unique, hence a function of `yₛ` alone);
* the slack case (21.3.17): `wₛ = v`, `cₛ = g₂(v)`;
* the optimal policy (21.3.18)–(21.3.19): `c = max{g₁(y), g₂(v)}`, `w = max{ℓ₁(y), v}`;
* the cutoff (21.3.20): `ȳ(v)` is increasing and the participation constraint is slack below it;
* sufficiency: a feasible plan satisfying the first-order and complementary slackness conditions,
  with `u` and `P` concave (supergradients), solves the one-step problem.

The book "proceeds under the assumption that `P` is differentiable"; here differentiability and
strict concavity of `P` enter as hypotheses on the derivative `dP` (`StrictAnti dP`, `dP < 0`).
Miao's Markov counterparts are `Miao.RecursiveContracts.lc_binding_case`, `lc_slack_case` and
`lc_optimal_contract`; the statements here are in Ljungqvist and Sargent's i.i.d. timing.
-/

namespace LS.IncentivesInsurance

open Finset

/-- LS, (21.3.5), p. 878: promise keeping `Σₛ Πₛ [u(cₛ) + βwₛ] ≥ v`. -/
def rc_PK (β : ℝ) (p : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) (v : ℝ) (c w : ℕ → ℝ) : Prop :=
  v ≤ ∑ s ∈ Ioc 0 S, p s * (u (c s) + β * w s)

/-- LS, (21.3.6), p. 878: the participation constraints `u(cₛ) + βwₛ ≥ u(yₛ) + βv_aut`. -/
def rc_PC (β : ℝ) (y : ℕ → ℝ) (u : ℝ → ℝ) (vaut : ℝ) (S : ℕ) (c w : ℕ → ℝ) : Prop :=
  ∀ s ∈ Ioc 0 S, u (y s) + β * vaut ≤ u (c s) + β * w s

/-- LS, (21.3.7)–(21.3.8), p. 878: `cₛ ∈ [c_min, c_max]`, `wₛ ∈ [v_aut, v̄]`. -/
def rc_bounds (cmin cmax vaut vbar : ℝ) (S : ℕ) (c w : ℕ → ℝ) : Prop :=
  ∀ s ∈ Ioc 0 S, c s ∈ Set.Icc cmin cmax ∧ w s ∈ Set.Icc vaut vbar

/-- The constraint set of (21.3.4): (21.3.5)–(21.3.8). -/
def rc_feasible (β : ℝ) (p y : ℕ → ℝ) (u : ℝ → ℝ) (cmin cmax vaut vbar : ℝ) (S : ℕ) (v : ℝ)
    (c w : ℕ → ℝ) : Prop :=
  rc_PK β p u S v c w ∧ rc_PC β y u vaut S c w ∧ rc_bounds cmin cmax vaut vbar S c w

/-- LS, (21.3.4), p. 878: the objective `Σₛ Πₛ [(yₛ − cₛ) + βP(wₛ)]`. -/
def rc_obj (β : ℝ) (p y : ℕ → ℝ) (P : ℝ → ℝ) (S : ℕ) (c w : ℕ → ℝ) : ℝ :=
  ∑ s ∈ Ioc 0 S, p s * ((y s - c s) + β * P (w s))

/-- LS, (21.3.9), p. 879: the Lagrangian. -/
def rc_lagr (β : ℝ) (p y : ℕ → ℝ) (u P : ℝ → ℝ) (vaut : ℝ) (S : ℕ) (v μ : ℝ) (lam c w : ℕ → ℝ) :
    ℝ :=
  rc_obj β p y P S c w + μ * (∑ s ∈ Ioc 0 S, p s * (u (c s) + β * w s) - v) +
    ∑ s ∈ Ioc 0 S, lam s * (u (c s) + β * w s - (u (y s) + β * vaut))

/-- The Lagrangian is separable: `L = Σₛ ℓₛ(cₛ, wₛ) − μv − Σₛ λₛ [u(yₛ) + βv_aut]` with
`ℓₛ(c, w) = Πₛ (yₛ − c) + Πₛ βP(w) + (λₛ + μΠₛ)(u(c) + βw)`. -/
theorem rc_lagr_eq (β : ℝ) (p y : ℕ → ℝ) (u P : ℝ → ℝ) (vaut : ℝ) (S : ℕ) (v μ : ℝ)
    (lam c w : ℕ → ℝ) :
    rc_lagr β p y u P vaut S v μ lam c w = ∑ s ∈ Ioc 0 S, (p s * (y s - c s) +
      p s * β * P (w s) + (lam s + μ * p s) * (u (c s) + β * w s)) - μ * v -
        ∑ s ∈ Ioc 0 S, lam s * (u (y s) + β * vaut) := by
  have h1 : ∑ s ∈ Ioc 0 S, (p s * (y s - c s) + p s * β * P (w s) +
      (lam s + μ * p s) * (u (c s) + β * w s)) =
      ∑ s ∈ Ioc 0 S, p s * ((y s - c s) + β * P (w s)) +
      μ * ∑ s ∈ Ioc 0 S, p s * (u (c s) + β * w s) +
      ∑ s ∈ Ioc 0 S, lam s * (u (c s) + β * w s) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  have h2 : ∑ s ∈ Ioc 0 S, lam s * (u (c s) + β * w s - (u (y s) + β * vaut)) =
      ∑ s ∈ Ioc 0 S, lam s * (u (c s) + β * w s) - ∑ s ∈ Ioc 0 S, lam s * (u (y s) + β * vaut) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  unfold rc_lagr rc_obj
  rw [h1, h2]
  ring

/-- LS, (21.3.10), p. 879: the derivative of the Lagrangian's `s`-th term in `cₛ` is
`−Πₛ + (λₛ + μΠₛ) u'(cₛ)`; it vanishes iff `(λₛ + μΠₛ) u'(cₛ) = Πₛ`. -/
theorem eq_21_3_10 {u : ℝ → ℝ} {c du : ℝ} (hu : HasDerivAt u du c) (ps ys m : ℝ) :
    HasDerivAt (fun x => ps * (ys - x) + m * u x) (-ps + m * du) c ∧
      (-ps + m * du = 0 ↔ m * du = ps) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  have h1 := ((hasDerivAt_id c).const_sub ys).const_mul ps
  exact (h1.add (hu.const_mul m)).congr_deriv (by ring)

/-- LS, (21.3.11), p. 879: the derivative in `wₛ` is `βΠₛP'(wₛ) + β(λₛ + μΠₛ)`; it vanishes
iff `λₛ + μΠₛ = −ΠₛP'(wₛ)` (for `β ≠ 0`). -/
theorem eq_21_3_11 {P : ℝ → ℝ} {w dP : ℝ} (hP : HasDerivAt P dP w) {β : ℝ} (hβ : β ≠ 0)
    (ps m : ℝ) :
    HasDerivAt (fun x => ps * β * P x + m * (β * x)) (ps * β * dP + m * β) w ∧
      (ps * β * dP + m * β = 0 ↔ m = -(ps * dP)) := by
  refine ⟨?_, ?_⟩
  · exact ((hP.const_mul (ps * β)).add
      (((hasDerivAt_id w).const_mul β).const_mul m)).congr_deriv (by ring)
  · constructor
    · intro h
      have : β * (m + ps * dP) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hβ
      · linarith
    · intro h; rw [h]; ring

/-- LS, (21.3.12), p. 879: (21.3.10) and (21.3.11) imply `u'(cₛ) = −P'(wₛ)⁻¹`. -/
theorem eq_21_3_12 {ps lam μ du dPw : ℝ} (hps : 0 < ps) (h10 : (lam + μ * ps) * du = ps)
    (h11 : lam + μ * ps = -(ps * dPw)) : du = -dPw⁻¹ := by
  rw [h11] at h10
  have hdPw : dPw ≠ 0 := by
    rintro rfl
    simp at h10
    linarith
  field_simp
  have : ps * (dPw * du + 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

/-- LS, (21.3.13), p. 879: with the envelope condition `P'(v) = −μ`, (21.3.11) reads
`P'(wₛ) = P'(v) − λₛ/Πₛ`. -/
theorem eq_21_3_13 {ps lam μ dPv dPw : ℝ} (hps : 0 < ps) (henv : dPv = -μ)
    (h11 : lam + μ * ps = -(ps * dPw)) : dPw = dPv - lam / ps := by
  rw [henv]
  field_simp
  linarith

/-- LS, p. 880, "States where `λₛ > 0`": with `P` strictly concave (`P'` strictly decreasing),
`P'(wₛ) < P'(v)` gives `wₛ > v`; the binding participation constraint and `v ≥ v_aut` then
give `cₛ < yₛ`. -/
theorem rc_binding {ps lam : ℝ} (hps : 0 < ps) (hlam : 0 < lam) {dP : ℝ → ℝ}
    (hdP : StrictAnti dP) {v ws : ℝ} (h13 : dP ws = dP v - lam / ps) {β : ℝ} (hβ : 0 < β)
    {u : ℝ → ℝ} (hu : StrictMono u) {cs ys vaut : ℝ} (hv : vaut ≤ v)
    (hbind : u cs + β * ws = u ys + β * vaut) : v < ws ∧ cs < ys := by
  have hlt : dP ws < dP v := by
    have := div_pos hlam hps
    linarith
  have hvw : v < ws := by
    rcases lt_or_ge v ws with h | h
    · exact h
    · rcases h.lt_or_eq with h' | h'
      · exact absurd (hdP h') (not_lt.mpr hlt.le)
      · rw [h'] at hlt; exact absurd hlt (lt_irrefl _)
  refine ⟨hvw, ?_⟩
  have : u cs < u ys := by nlinarith
  exact hu.lt_iff_lt.mp this

/-- Along the expansion path `u'(c) = −P'(w)⁻¹`, consumption increases strictly with `w`
(`u'` and `P'` strictly decreasing, `P' < 0`). -/
theorem rc_expansion_mono {du dP : ℝ → ℝ} {D : Set ℝ} (hdu : StrictAntiOn du D)
    (hdP : StrictAnti dP) (hneg : ∀ w, dP w < 0) {c₁ c₂ w₁ w₂ : ℝ} (hc₁ : c₁ ∈ D)
    (hc₂ : c₂ ∈ D) (h₁ : du c₁ = -(dP w₁)⁻¹) (h₂ : du c₂ = -(dP w₂)⁻¹) (hw : w₁ < w₂) :
    c₁ < c₂ := by
  have hd : dP w₂ < dP w₁ := hdP hw
  have hinv : -(dP w₂)⁻¹ < -(dP w₁)⁻¹ := by
    rw [neg_lt_neg_iff]
    have h1 := hneg w₁
    have h2 := hneg w₂
    rw [inv_lt_inv_of_neg h1 h2]
    exact hd
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with h | h
  · have := hdu hc₂ hc₁ h
    rw [h₁, h₂] at this
    linarith
  · rw [h] at h₂
    rw [h₂] at h₁
    linarith

/-- LS, (21.3.14)–(21.3.16), p. 881, amnesia: the system `u(c) + βw = u(yₛ) + βv_aut`,
`u'(c) = −P'(w)⁻¹` has at most one solution, so it defines `c = g₁(yₛ)`, `w = ℓ₁(yₛ)`
independently of the promised value `v`. -/
theorem eq_21_3_16 {β : ℝ} (hβ : 0 < β) {u du dP : ℝ → ℝ} {D : Set ℝ} (hu : StrictMono u)
    (hdu : StrictAntiOn du D) (hdP : StrictAnti dP) (hneg : ∀ w, dP w < 0) {ys vaut : ℝ}
    {c c' w w' : ℝ} (hc : c ∈ D) (hc' : c' ∈ D)
    (h14 : u c + β * w = u ys + β * vaut) (h15 : du c = -(dP w)⁻¹)
    (h14' : u c' + β * w' = u ys + β * vaut) (h15' : du c' = -(dP w')⁻¹) :
    c = c' ∧ w = w' := by
  have key : ∀ {a a' b b'}, a ∈ D → a' ∈ D → u a + β * b = u ys + β * vaut →
      du a = -(dP b)⁻¹ → u a' + β * b' = u ys + β * vaut → du a' = -(dP b')⁻¹ → ¬ b < b' := by
    intro a a' b b' ha ha' e1 e2 e3 e4 hlt
    have := rc_expansion_mono hdu hdP hneg ha ha' e2 e4 hlt
    have := hu this
    nlinarith
  have hw : w = w' := by
    rcases lt_trichotomy w w' with h | h | h
    · exact absurd h (key hc hc' h14 h15 h14' h15')
    · exact h
    · exact absurd h (key hc' hc h14' h15' h14 h15)
  refine ⟨?_, hw⟩
  rw [hw] at h14
  exact hu.injective (by linarith)

/-- LS, (21.3.17), p. 881, "States where `λₛ = 0`": then `P'(wₛ) = P'(v)`, so `wₛ = v`, and
`u'(cₛ) = −P'(v)⁻¹`, i.e. `cₛ = g₂(v)` depends on `v` but not on `yₛ`. -/
theorem eq_21_3_17 {ps : ℝ} {dP : ℝ → ℝ} (hdP : StrictAnti dP) {v ws du : ℝ}
    (h13 : dP ws = dP v - 0 / ps) (h12 : du = -(dP ws)⁻¹) : ws = v ∧ du = -(dP v)⁻¹ := by
  rw [zero_div, sub_zero] at h13
  have := hdP.injective h13
  exact ⟨this, by rw [h12, this]⟩

/-- LS, (21.3.18)–(21.3.19), p. 882: the optimal policy. Let `(cₛ, wₛ)` satisfy the participation
constraint, the first-order conditions (21.3.12)–(21.3.13) with `λₛ ≥ 0` and complementary
slackness; let `(g₁, ℓ₁)` solve (21.3.14)–(21.3.15) and `g₂(v)` solve `u'(g₂(v)) = −P'(v)⁻¹`.
Then `cₛ = max{g₁(yₛ), g₂(v)}` and `wₛ = max{ℓ₁(yₛ), v}`. -/
theorem eq_21_3_18_19 {β : ℝ} (hβ : 0 < β) {u du dP : ℝ → ℝ} {D : Set ℝ} (hu : StrictMono u)
    (hdu : StrictAntiOn du D) (hdP : StrictAnti dP) (hneg : ∀ w, dP w < 0) {ys vaut v : ℝ}
    {ps lam cs ws g1 l1 g2 : ℝ} (hps : 0 < ps) (hlam : 0 ≤ lam) (hcs : cs ∈ D) (hg1 : g1 ∈ D)
    (hg2 : g2 ∈ D) (hv : vaut ≤ v)
    (hPC : u ys + β * vaut ≤ u cs + β * ws)
    (hCS : lam * (u cs + β * ws - (u ys + β * vaut)) = 0)
    (h12 : du cs = -(dP ws)⁻¹) (h13 : dP ws = dP v - lam / ps)
    (h14 : u g1 + β * l1 = u ys + β * vaut) (h15 : du g1 = -(dP l1)⁻¹)
    (hg2v : du g2 = -(dP v)⁻¹) :
    cs = max g1 g2 ∧ ws = max l1 v := by
  rcases hlam.lt_or_eq with hpos | hzero
  · have hbind : u cs + β * ws = u ys + β * vaut := by
      rcases mul_eq_zero.mp hCS with h | h
      · linarith
      · linarith
    have hvw := (rc_binding hps hpos hdP h13 hβ hu hv hbind).1
    obtain ⟨hc, hw⟩ := eq_21_3_16 hβ hu hdu hdP hneg hcs hg1 hbind h12 h14 h15
    have hgc : g2 < cs := rc_expansion_mono hdu hdP hneg hg2 hcs hg2v h12 hvw
    rw [← hc, ← hw]
    exact ⟨(max_eq_left hgc.le).symm, (max_eq_left hvw.le).symm⟩
  · rw [← hzero] at h13
    obtain ⟨hwv, hdc⟩ := eq_21_3_17 hdP h13 h12
    have hcg : cs = g2 := hdu.injOn hcs hg2 (by rw [hdc, hg2v])
    have hl1 : l1 ≤ v := by
      by_contra hlt
      push Not at hlt
      have hgt : g2 < g1 := rc_expansion_mono hdu hdP hneg hg2 hg1 hg2v h15 hlt
      have := hu hgt
      rw [hcg, hwv] at hPC
      nlinarith
    have hg12 : g1 ≤ g2 := by
      rcases hl1.lt_or_eq with h | h
      · exact (rc_expansion_mono hdu hdP hneg hg1 hg2 h15 hg2v h).le
      · rw [h] at h15
        exact (hdu.injOn hg1 hg2 (by rw [h15, hg2v])).le
    rw [hcg, hwv]
    exact ⟨(max_eq_right hg12).symm, (max_eq_right hl1).symm⟩

/-- LS, (21.3.20), p. 882: the cutoff `ȳ(v)` defined by `u(ȳ(v)) = u(g₂(v)) + β(v − v_aut)` is
strictly increasing in `v`; and if `yₛ < ȳ(v)` the slack allocation `(g₂(v), v)` satisfies the
participation constraint strictly, so the constraint binds only for `yₛ ≥ ȳ(v)`. -/
theorem eq_21_3_20 {β : ℝ} (hβ : 0 < β) {u du dP : ℝ → ℝ} {D : Set ℝ} (hu : StrictMono u)
    (hdu : StrictAntiOn du D) (hdP : StrictAnti dP) (hneg : ∀ w, dP w < 0) {vaut : ℝ}
    {g2 ybar : ℝ → ℝ} (hg2D : ∀ v, g2 v ∈ D) (hg2 : ∀ v, du (g2 v) = -(dP v)⁻¹)
    (hybar : ∀ v, u (ybar v) = u (g2 v) + β * (v - vaut)) :
    StrictMono ybar ∧ ∀ v ys, ys < ybar v → u ys + β * vaut < u (g2 v) + β * v := by
  refine ⟨fun v v' h => ?_, fun v ys h => ?_⟩
  · have hg := rc_expansion_mono hdu hdP hneg (hg2D v) (hg2D v') (hg2 v) (hg2 v') h
    have h1 := hu hg
    have : u (ybar v) < u (ybar v') := by rw [hybar, hybar]; nlinarith
    exact hu.lt_iff_lt.mp this
  · have := hu h
    rw [hybar] at this
    linarith

/-- LS, p. 879, sufficiency of the first-order conditions: if `u` and `P`
have supergradients `u'ₛ`, `P'ₛ` at `c*ₛ`, `w*ₛ` (concavity), and there are multipliers `μ ≥ 0`,
`λₛ ≥ 0` satisfying (21.3.10)–(21.3.11) and complementary slackness, then no plan in the
constraint set (21.3.5)–(21.3.8) does better than `(c*, w*)`; a feasible such `(c*, w*)`
therefore attains the maximum on the right side of (21.3.4). -/
theorem rc_sufficiency {β : ℝ} (hβ : 0 ≤ β) {p y : ℕ → ℝ} {u P : ℝ → ℝ}
    {cmin cmax vaut vbar : ℝ} {S : ℕ} {v μ : ℝ} {lam c w du dP : ℕ → ℝ}
    (hp : ∀ s ∈ Ioc 0 S, 0 ≤ p s) (hμ : 0 ≤ μ) (hlam : ∀ s ∈ Ioc 0 S, 0 ≤ lam s)
    (hu : ∀ s ∈ Ioc 0 S, ∀ x ∈ Set.Icc cmin cmax, u x ≤ u (c s) + du s * (x - c s))
    (hP : ∀ s ∈ Ioc 0 S, ∀ x ∈ Set.Icc vaut vbar, P x ≤ P (w s) + dP s * (x - w s))
    (h10 : ∀ s ∈ Ioc 0 S, (lam s + μ * p s) * du s = p s)
    (h11 : ∀ s ∈ Ioc 0 S, lam s + μ * p s = -(p s * dP s))
    (hCSμ : μ * (∑ s ∈ Ioc 0 S, p s * (u (c s) + β * w s) - v) = 0)
    (hCSl : ∀ s ∈ Ioc 0 S, lam s * (u (c s) + β * w s - (u (y s) + β * vaut)) = 0)
    {c' w' : ℕ → ℝ} (hfeas' : rc_feasible β p y u cmin cmax vaut vbar S v c' w') :
    rc_obj β p y P S c' w' ≤ rc_obj β p y P S c w := by
  obtain ⟨hPK', hPC', hb'⟩ := hfeas'
  have h1 : rc_obj β p y P S c' w' ≤ rc_lagr β p y u P vaut S v μ lam c' w' := by
    unfold rc_lagr
    have ha : 0 ≤ ∑ s ∈ Ioc 0 S, lam s * (u (c' s) + β * w' s - (u (y s) + β * vaut)) :=
      sum_nonneg fun s hs => mul_nonneg (hlam s hs) (by linarith [hPC' s hs])
    have hb : 0 ≤ μ * (∑ s ∈ Ioc 0 S, p s * (u (c' s) + β * w' s) - v) :=
      mul_nonneg hμ (by unfold rc_PK at hPK'; linarith)
    linarith
  have h2 : rc_lagr β p y u P vaut S v μ lam c w = rc_obj β p y P S c w := by
    unfold rc_lagr
    rw [hCSμ, sum_eq_zero hCSl]
    ring
  have h3 : rc_lagr β p y u P vaut S v μ lam c' w' ≤ rc_lagr β p y u P vaut S v μ lam c w := by
    rw [rc_lagr_eq, rc_lagr_eq]
    have := sum_le_sum fun s (hs : s ∈ Ioc 0 S) => show
        p s * (y s - c' s) + p s * β * P (w' s) + (lam s + μ * p s) * (u (c' s) + β * w' s) ≤
          p s * (y s - c s) + p s * β * P (w s) + (lam s + μ * p s) * (u (c s) + β * w s) by
      have hm : 0 ≤ lam s + μ * p s := add_nonneg (hlam s hs) (mul_nonneg hμ (hp s hs))
      have hus := mul_le_mul_of_nonneg_left (hu s hs (c' s) (hb' s hs).1) hm
      have hPs := mul_le_mul_of_nonneg_left (hP s hs (w' s) (hb' s hs).2)
        (mul_nonneg (hp s hs) hβ)
      have e10 := h10 s hs
      have e11 := h11 s hs
      have key : p s * (y s - c s) + p s * β * P (w s) + (lam s + μ * p s) * (u (c s) + β * w s) -
          (p s * (y s - c' s) + p s * β * (P (w s) + dP s * (w' s - w s)) +
            (lam s + μ * p s) * (u (c s) + du s * (c' s - c s)) +
              (lam s + μ * p s) * (β * w' s)) = 0 := by
        linear_combination (-(c' s - c s)) * e10 + (-(β * (w' s - w s))) * e11
      nlinarith [hus, hPs, key]
    linarith
  linarith

end LS.IncentivesInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# `P(v)` is strictly concave and continuously differentiable (LS §21.3.5)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.3.5, pp. 889–890.

On the piece `v₀ ∈ [w_m, w_{m+1})` (the book's `[w_{k−1}, w_k)` with `m = k − 1`) the `m` lowest
record states receive `c̃(v₀) = u⁻¹(Φ(v₀))` (21.3.32)–(21.3.33), and the moneylender's profit is
`P(v₀) = [Aₘ − F m c̃(v₀) + Σ_{j > m} Πⱼ (yⱼ − cⱼ + βP(wⱼ))]/(1 − βF m)` (`cv_P`). With
`g = u⁻¹` strictly convex and differentiable (`u` strictly concave and increasing):
* (21.3.34): `c̃` has derivative `(1 − βF m)/F m · g'(Φ(v₀)) > 0` and is strictly convex;
* (21.3.35): `P` has derivative `−g'(Φ(v₀)) < 0` and is strictly concave on the piece;
* the piece formula solves the profit equation of (21.3.4) at the contract (`cv_P_spec`);
* (21.3.36) at the kinks: `c̃` is continuous, `P` is continuous (both piece formulas equal
  `P(w_k)` of (21.3.28)), and the one-sided derivatives agree, `−g'(u(c_k))`: `P` is `C¹`.

The book's statement that `c̃''` and `P''` have the signs (21.3.34b), (21.3.35b) is replaced by
strict convexity of `c̃` and strict concavity of `P` (no second derivative of `u⁻¹` is assumed).
-/

namespace LS.IncentivesInsurance

open Finset

/-- LS, (21.3.33), p. 889: `c̃(v₀) = u⁻¹[Φ(v₀)]`, with `g = u⁻¹`. -/
noncomputable def cv_ct (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  g (os_Phi β p Y vaut S m v)

/-- LS, p. 889: the profit on the piece where the `m` lowest states receive `c̃(v₀)`:
`P(v₀) = [Aₘ − F m c̃(v₀) + Σ_{j > m} Πⱼ (yⱼ − cⱼ + βP(wⱼ))]/(1 − βF m)`. -/
noncomputable def cv_P (β : ℝ) (p y c : ℕ → ℝ) (Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) (g : ℝ → ℝ)
    (v : ℝ) : ℝ :=
  (pr_A p y m - os_cum p m * cv_ct β p Y vaut S m g v +
    ∑ j ∈ Ioc m S, p j * (y j - c j + β * pr_P β p y c S j)) / (1 - β * os_cum p m)

/-- `Φ` is affine with slope `(1 − βF m)/F m`. -/
theorem cv_Phi_hasDerivAt (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) (v : ℝ) :
    HasDerivAt (os_Phi β p Y vaut S m) ((1 - β * os_cum p m) / os_cum p m) v := by
  unfold os_Phi
  have := (((hasDerivAt_id v).const_mul (1 - β * os_cum p m)).sub_const
    (∑ j ∈ Ioc m S, p j * (Y j + β * vaut))).div_const (os_cum p m)
  exact this.congr_deriv (by simp)

/-- `Φ(a x + b y) = a Φ(x) + b Φ(y)` for `a + b = 1`. -/
theorem cv_Phi_affine (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) {a b : ℝ} (hab : a + b = 1)
    (x z : ℝ) :
    os_Phi β p Y vaut S m (a * x + b * z) =
      a * os_Phi β p Y vaut S m x + b * os_Phi β p Y vaut S m z := by
  unfold os_Phi
  rw [show b = 1 - a by linarith]
  ring

/-- LS, (21.3.33), p. 889: `u(c̃(v₀)) = Φ(v₀)` when `g` is a right inverse of `u`. -/
theorem eq_21_3_33 {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {u g : ℝ → ℝ}
    (hug : ∀ x, u (g x) = x) (v : ℝ) :
    u (cv_ct β p Y vaut S m g v) = os_Phi β p Y vaut S m v := hug _

/-- LS, (21.3.34a), p. 889: `c̃'(v₀) = (1 − βF m)/F m · (u⁻¹)'(Φ(v₀)) > 0`. -/
theorem eq_21_3_34a {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g dg : ℝ → ℝ} {v : ℝ}
    (hg : HasDerivAt g (dg (os_Phi β p Y vaut S m v)) (os_Phi β p Y vaut S m v))
    (hF : 0 < os_cum p m) (hd : 0 < 1 - β * os_cum p m) (hdg : 0 < dg (os_Phi β p Y vaut S m v)) :
    HasDerivAt (cv_ct β p Y vaut S m g)
        ((1 - β * os_cum p m) / os_cum p m * dg (os_Phi β p Y vaut S m v)) v ∧
      0 < (1 - β * os_cum p m) / os_cum p m * dg (os_Phi β p Y vaut S m v) := by
  refine ⟨?_, mul_pos (div_pos hd hF) hdg⟩
  have := hg.comp v (cv_Phi_hasDerivAt β p Y vaut S m v)
  exact this.congr_deriv (by ring)

/-- LS, (21.3.34b), p. 889: `c̃` is strictly convex in `v₀` (on any set `I` of promised values
that `Φ` maps into a set `E` on which `u⁻¹` is strictly convex). -/
theorem eq_21_3_34b {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g : ℝ → ℝ} {I E : Set ℝ}
    (hI : Convex ℝ I) (hg : StrictConvexOn ℝ E g)
    (hmaps : ∀ v ∈ I, os_Phi β p Y vaut S m v ∈ E) (hF : 0 < os_cum p m)
    (hd : 0 < 1 - β * os_cum p m) : StrictConvexOn ℝ I (cv_ct β p Y vaut S m g) := by
  refine ⟨hI, fun x hx z hz hxz a b ha hb hab => ?_⟩
  have hne : os_Phi β p Y vaut S m x ≠ os_Phi β p Y vaut S m z := by
    intro h
    unfold os_Phi at h
    rw [div_left_inj' hF.ne'] at h
    exact hxz (mul_left_cancel₀ hd.ne' (by linarith))
  have := hg.2 (hmaps x hx) (hmaps z hz) hne ha hb hab
  simp only [smul_eq_mul] at this ⊢
  unfold cv_ct
  rw [cv_Phi_affine β p Y vaut S m hab]
  exact this

/-- LS, (21.3.35a), p. 889: `P'(v₀) = −F m/(1 − βF m) · c̃'(v₀) = −(u⁻¹)'(Φ(v₀)) < 0`. -/
theorem eq_21_3_35a {β : ℝ} {p y c Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g dg : ℝ → ℝ} {v : ℝ}
    (hg : HasDerivAt g (dg (os_Phi β p Y vaut S m v)) (os_Phi β p Y vaut S m v))
    (hF : 0 < os_cum p m) (hd : 0 < 1 - β * os_cum p m) (hdg : 0 < dg (os_Phi β p Y vaut S m v)) :
    HasDerivAt (cv_P β p y c Y vaut S m g) (-dg (os_Phi β p Y vaut S m v)) v ∧
      -dg (os_Phi β p Y vaut S m v) < 0 := by
  refine ⟨?_, by linarith⟩
  have hc := (eq_21_3_34a hg hF hd hdg).1
  have := (((hc.const_mul (os_cum p m)).const_sub (pr_A p y m)).add_const
    (∑ j ∈ Ioc m S, p j * (y j - c j + β * pr_P β p y c S j))).div_const (1 - β * os_cum p m)
  have hd' : 1 - os_cum p m * β ≠ 0 := by
    have : os_cum p m * β = β * os_cum p m := mul_comm _ _
    intro h; linarith
  refine this.congr_deriv ?_
  field_simp

/-- LS, (21.3.35b), p. 890: `P` is strictly concave on the piece. -/
theorem eq_21_3_35b {β : ℝ} {p y c Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g : ℝ → ℝ} {I E : Set ℝ}
    (hI : Convex ℝ I) (hg : StrictConvexOn ℝ E g)
    (hmaps : ∀ v ∈ I, os_Phi β p Y vaut S m v ∈ E) (hF : 0 < os_cum p m)
    (hd : 0 < 1 - β * os_cum p m) : StrictConcaveOn ℝ I (cv_P β p y c Y vaut S m g) := by
  have hc := eq_21_3_34b (p := p) (Y := Y) (vaut := vaut) (S := S) hI hg hmaps hF hd
  refine ⟨hI, fun x hx z hz hxz a b ha hb hab => ?_⟩
  have h := hc.2 hx hz hxz ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold cv_P
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  apply div_lt_div_of_pos_right _ hd
  have hFc := mul_lt_mul_of_pos_left h hF
  rw [show b = 1 - a by linarith] at hFc ⊢
  nlinarith [hFc]

/-- LS, p. 889: the piece formula is the profit (21.3.4) of the contract that awards
`(c̃(v₀), v₀)` to the `m` lowest states and `(cⱼ, wⱼ)` to the others:
`P(v₀) = Σ_{j ≤ m} Πⱼ (yⱼ − c̃(v₀) + βP(v₀)) + Σ_{j > m} Πⱼ (yⱼ − cⱼ + βP(wⱼ))`. -/
theorem cv_P_spec {β : ℝ} {p y c Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g : ℝ → ℝ}
    (hd : 0 < 1 - β * os_cum p m) (v : ℝ) :
    cv_P β p y c Y vaut S m g v = ∑ j ∈ Ioc 0 m, p j * (y j - cv_ct β p Y vaut S m g v +
      β * cv_P β p y c Y vaut S m g v) +
        ∑ j ∈ Ioc m S, p j * (y j - c j + β * pr_P β p y c S j) := by
  have hs : ∑ j ∈ Ioc 0 m, p j * (y j - cv_ct β p Y vaut S m g v +
      β * cv_P β p y c Y vaut S m g v) = pr_A p y m - os_cum p m * cv_ct β p Y vaut S m g v +
        os_cum p m * β * cv_P β p y c Y vaut S m g v := by
    simp only [pr_A, os_cum, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul]
    ring
  rw [hs]
  have : cv_P β p y c Y vaut S m g v * (1 - β * os_cum p m) =
      pr_A p y m - os_cum p m * cv_ct β p Y vaut S m g v +
        ∑ j ∈ Ioc m S, p j * (y j - c j + β * pr_P β p y c S j) := by
    unfold cv_P; rw [div_mul_cancel₀ _ hd.ne']
  linear_combination this

/-- LS, (21.3.36), p. 890: at the kink `w_k` (`2 ≤ k ≤ S`), `c̃` is continuous —
`c̃` of both adjacent pieces equals `c_k` — and so is `P`: both piece formulas equal the profit
`P(w_k)` of (21.3.28). The consumption numbers satisfy `c_k = u⁻¹(u(c_k))`. -/
theorem eq_21_3_36_value {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {u g : ℝ → ℝ}
    {S k : ℕ} (hp : ∀ j ∈ Ioc 0 S, 0 < p j) (hsum : ∑ j ∈ Ioc 0 S, p j = 1) (hk : 2 ≤ k)
    (hkS : k ≤ S) (hck : g (os_uc β p (fun j => u (y j)) k) = c k) :
    let Y := fun j => u (y j)
    let vaut := os_vaut β p y u S
    cv_ct β p Y vaut S (k - 1) g (os_w p Y vaut k) = c k ∧
      cv_ct β p Y vaut S k g (os_w p Y vaut k) = c k ∧
      cv_P β p y c Y vaut S (k - 1) g (os_w p Y vaut k) = pr_P β p y c S k ∧
      cv_P β p y c Y vaut S k g (os_w p Y vaut k) = pr_P β p y c S k := by
  intro Y vaut
  have hp0 : ∀ j ∈ Ioc 0 S, 0 ≤ p j := fun j hj => (hp j hj).le
  have hF0 : 0 < os_cum p (k - 1) := os_cum_pos hp (by omega) (by omega)
  have hF1 : 0 < os_cum p k := os_cum_pos hp (by omega) hkS
  obtain ⟨h36a, h36b⟩ := eq_21_3_36 (β := β) (Y := Y) (vaut := vaut) hsum
    (os_vaut_spec hβ1 p y u S) (by omega) hkS hF0 hF1
  have hc0 : cv_ct β p Y vaut S (k - 1) g (os_w p Y vaut k) = c k := by
    unfold cv_ct; rw [h36a]; exact hck
  have hc1 : cv_ct β p Y vaut S k g (os_w p Y vaut k) = c k := by
    unfold cv_ct; rw [h36b]; exact hck
  have hd0 := pr_denom_pos hβ0 hβ1 hp0 hsum (show k - 1 ≤ S by omega)
  have hd1 := pr_denom_pos hβ0 hβ1 hp0 hsum hkS
  have ht := pr_tail_eq (y := y) (c := c) hβ0 hβ1 hp0 hsum k hkS
  have hP1 : cv_P β p y c Y vaut S k g (os_w p Y vaut k) = pr_P β p y c S k := by
    unfold cv_P
    rw [hc1, ht]
    unfold pr_P
    rw [add_div, mul_div_cancel_left₀ _ hd1.ne']
  refine ⟨hc0, hc1, ?_, hP1⟩
  have hk' : k - 1 + 1 = k := by omega
  have hsplit := pr_sum_Ioc_bot (fun j => p j * (y j - c j + β * pr_P β p y c S j))
    (show k - 1 < S by omega)
  rw [hk'] at hsplit
  have hA : pr_A p y k = pr_A p y (k - 1) + p k * y k := by
    have := sum_Ioc_succ_top (Nat.zero_le (k - 1)) (fun j => p j * y j)
    rw [hk'] at this
    exact this
  have hFk : os_cum p k = os_cum p (k - 1) + p k := by
    have := pr_cum_succ p (k - 1)
    rw [hk'] at this
    exact this
  have hPk : pr_P β p y c S k * (1 - β * os_cum p k) = pr_A p y k - os_cum p k * c k +
      (1 - β * os_cum p k) * pr_K β p y c S k := by
    unfold pr_P; rw [add_mul, div_mul_cancel₀ _ hd1.ne']; ring
  unfold cv_P
  rw [hc0, hsplit, ht, div_eq_iff hd0.ne', hFk]
  rw [hA, hFk] at hPk
  linear_combination -hPk

/-- LS, p. 890: at the kink `w_k`, the derivatives of the two adjacent piece formulas agree:
both equal `−(u⁻¹)'(u(c_k))`. Hence `P` is continuously differentiable. -/
theorem eq_21_3_36_deriv {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {u g dg : ℝ → ℝ}
    {S k : ℕ} (hp : ∀ j ∈ Ioc 0 S, 0 < p j) (hsum : ∑ j ∈ Ioc 0 S, p j = 1) (hk : 2 ≤ k)
    (hkS : k ≤ S) (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : ∀ x, 0 < dg x) :
    let Y := fun j => u (y j)
    let vaut := os_vaut β p y u S
    HasDerivAt (cv_P β p y c Y vaut S (k - 1) g) (-dg (os_uc β p Y k)) (os_w p Y vaut k) ∧
      HasDerivAt (cv_P β p y c Y vaut S k g) (-dg (os_uc β p Y k)) (os_w p Y vaut k) := by
  intro Y vaut
  have hp0 : ∀ j ∈ Ioc 0 S, 0 ≤ p j := fun j hj => (hp j hj).le
  have hF0 : 0 < os_cum p (k - 1) := os_cum_pos hp (by omega) (by omega)
  have hF1 : 0 < os_cum p k := os_cum_pos hp (by omega) hkS
  obtain ⟨h36a, h36b⟩ := eq_21_3_36 (β := β) (Y := Y) (vaut := vaut) hsum
    (os_vaut_spec hβ1 p y u S) (by omega) hkS hF0 hF1
  have hd0 := pr_denom_pos hβ0 hβ1 hp0 hsum (show k - 1 ≤ S by omega)
  have hd1 := pr_denom_pos hβ0 hβ1 hp0 hsum hkS
  have e0 := (eq_21_3_35a (y := y) (c := c) (Y := Y) (vaut := vaut) (S := S)
    (v := os_w p Y vaut k) (hg _) hF0 hd0 (hdg _)).1
  have e1 := (eq_21_3_35a (y := y) (c := c) (Y := Y) (vaut := vaut) (S := S)
    (v := os_w p Y vaut k) (hg _) hF1 hd1 (hdg _)).1
  rw [h36a] at e0
  rw [h36b] at e1
  exact ⟨e0, e1⟩

end LS.IncentivesInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The global value function and optimality of the closed-form contract (LS §21.3.3–§21.3.5)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.3.3–§21.3.5,
pp. 883–890.

The pieces of `Concavity` are assembled into one function `gc_P` on `[v_aut, v̄]`: on
`[w_m, w_{m+1}]` (and on `[w_S, v̄]` for `m = S`, the constant-consumption piece) it is the piece
formula `cv_P m`. With `g = u⁻¹` strictly convex (strict tangent lines `g'`), proved here:
* a general gluing theorem: a function whose pieces have strict tangent lines, with derivatives
  decreasing on each piece and matching at the kinks, has a strict tangent line at every point of
  the whole interval (`gc_tangent`), hence is strictly concave (`gc_strictConcave_of_tangent`);
* **`P` is strictly concave on `[v_aut, v̄]`** (`gc_P_strictConcave`), with tangent slope
  `−(u⁻¹)'(Φ(v))` at every `v` (`gc_P_tangent`);
* **the closed-form contract solves the Bellman equation (21.3.4)**: for `v₀ ∈ [w_m, w_{m+1})`
  (or `v₀ ∈ [w_S, v̄]`), awarding `(c̃(v₀), v₀)` to the states `s ≤ m` and `(cₛ, wₛ)` to the states
  `s > m` keeps the promise (with equality), satisfies every participation constraint, keeps the
  continuation values in `[v_aut, v̄]`, earns `P(v₀)`, and no plan satisfying (21.3.5)–(21.3.8)
  earns more (`gc_contract_optimal`). The multipliers are `μ = (u⁻¹)'(Φ(v₀)) = −P'(v₀)` and
  `λₛ = Πₛ [(u⁻¹)'(u(cₛ)) − μ] ≥ 0` for the binding states.
-/

namespace LS.IncentivesInsurance

open Finset

/-- Breakpoints are nondecreasing. -/
theorem gc_b_mono {b : ℕ → ℝ} {n : ℕ} (hb : ∀ i < n, b i < b (i + 1)) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ n) : b j ≤ b k := by
  induction k with
  | zero => rw [Nat.le_zero.mp hjk]
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hb k (by omega)).le
    · rw [le_antisymm hjk h]

/-- Gluing: if `f` has strict tangent lines with slopes `dᵢ` on each piece `[bᵢ, b_{i+1}]`, the
slopes decrease on each piece and match at the kinks, then each of these tangent lines lies
strictly above `f` on the whole interval `[b₀, bₙ]`. -/
theorem gc_tangent {b : ℕ → ℝ} {n : ℕ} (hb : ∀ i < n, b i < b (i + 1)) {f : ℝ → ℝ}
    {d : ℕ → ℝ → ℝ}
    (htan : ∀ i < n, ∀ q ∈ Set.Icc (b i) (b (i + 1)), ∀ x ∈ Set.Icc (b i) (b (i + 1)), x ≠ q →
      f x < f q + d i q * (x - q))
    (hmono : ∀ i < n, ∀ q ∈ Set.Icc (b i) (b (i + 1)), d i (b (i + 1)) ≤ d i q ∧ d i q ≤ d i (b i))
    (hmatch : ∀ i, i + 1 < n → d i (b (i + 1)) = d (i + 1) (b (i + 1))) :
    ∀ i < n, ∀ q ∈ Set.Icc (b i) (b (i + 1)), ∀ x ∈ Set.Icc (b 0) (b n), x ≠ q →
      f x < f q + d i q * (x - q) := by
  have hle : ∀ i < n, ∀ q ∈ Set.Icc (b i) (b (i + 1)), ∀ x ∈ Set.Icc (b i) (b (i + 1)),
      f x ≤ f q + d i q * (x - q) := fun i hi q hq x hx => by
    rcases eq_or_ne x q with h | h
    · rw [h]; simp
    · exact (htan i hi q hq x hx h).le
  have hmem : ∀ i < n, b i ∈ Set.Icc (b i) (b (i + 1)) ∧ b (i + 1) ∈ Set.Icc (b i) (b (i + 1)) :=
    fun i hi => ⟨⟨le_rfl, (hb i hi).le⟩, ⟨(hb i hi).le, le_rfl⟩⟩
  -- tangent at the left end of piece `j`, to the right
  have right : ∀ k j, j + k + 1 = n → ∀ x, b j < x → x ≤ b n →
      f x < f (b j) + d j (b j) * (x - b j) := by
    intro k
    induction k with
    | zero =>
      intro j hj x h1 h2
      have h2' : x ≤ b (j + 1) := by rw [show j + 1 = n by omega]; exact h2
      exact htan j (by omega) _ (hmem j (by omega)).1 x ⟨h1.le, h2'⟩ h1.ne'
    | succ k ih =>
      intro j hj x h1 h2
      rcases le_or_gt x (b (j + 1)) with hx | hx
      · exact htan j (by omega) _ (hmem j (by omega)).1 x ⟨h1.le, hx⟩ h1.ne'
      · have e1 := ih (j + 1) (by omega) x hx h2
        have e2 := htan j (by omega) _ (hmem j (by omega)).1 _ (hmem j (by omega)).2
          (hb j (by omega)).ne'
        have e3 := hmatch j (by omega)
        have e4 := (hmono j (by omega) _ (hmem j (by omega)).1).1
        have e5 := mul_le_mul_of_nonneg_right e4 (show 0 ≤ x - b (j + 1) by linarith)
        rw [e3] at e5
        linarith
  -- tangent at the right end of piece `j`, to the left
  have left : ∀ j < n, ∀ x, b 0 ≤ x → x < b (j + 1) →
      f x < f (b (j + 1)) + d j (b (j + 1)) * (x - b (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro hj x h1 h2
      exact htan 0 hj _ (hmem 0 hj).2 x ⟨h1, h2.le⟩ h2.ne
    | succ j ih =>
      intro hj x h1 h2
      rcases le_or_gt (b (j + 1)) x with hx | hx
      · exact htan (j + 1) hj _ (hmem (j + 1) hj).2 x ⟨hx, h2.le⟩ h2.ne
      · have e1 := ih (by omega) x h1 hx
        have e2 := htan (j + 1) hj _ (hmem (j + 1) hj).2 _ (hmem (j + 1) hj).1
          (hb (j + 1) hj).ne
        have e3 := hmatch j hj
        have e4 := (hmono (j + 1) hj _ (hmem (j + 1) hj).1).1
        have e5 := mul_le_mul_of_nonpos_right e4 (show x - b (j + 1) ≤ 0 by linarith)
        rw [← e3] at e5
        linarith
  intro i hi q hq x hx hxq
  rcases le_or_gt x (b (i + 1)) with hx1 | hx1
  · rcases le_or_gt (b i) x with hx0 | hx0
    · exact htan i hi q hq x ⟨hx0, hx1⟩ hxq
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
        rcases i with _ | j
        · exact absurd hx.1 (not_le.mpr hx0)
        · exact ⟨j, rfl⟩
      have e1 := left j (by omega) x hx.1 hx0
      have e2 := hle (j + 1) hi q hq _ (hmem (j + 1) hi).1
      have e3 := hmatch j hi
      have e4 := (hmono (j + 1) hi q hq).2
      have e5 := mul_le_mul_of_nonpos_right e4 (show x - b (j + 1) ≤ 0 by linarith)
      rw [← e3] at e5
      linarith
  · have hin : i + 1 < n := by
      by_contra h
      have : b n ≤ b (i + 1) := gc_b_mono hb (by omega) (by omega)
      linarith [hx.2]
    have e1 := right (n - (i + 1) - 1) (i + 1) (by omega) x hx1 hx.2
    have e2 := hle i hi q hq _ (hmem i hi).2
    have e3 := hmatch i hin
    have e4 := (hmono i hi q hq).1
    have e5 := mul_le_mul_of_nonneg_right e4 (show 0 ≤ x - b (i + 1) by linarith)
    rw [e3] at e5
    linarith

/-- Every point of `[b₀, bₙ]` lies in some piece. -/
theorem gc_exists_piece {b : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hb : ∀ i < n, b i < b (i + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (b 0) (b n)) : ∃ i < n, x ∈ Set.Icc (b i) (b (i + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; exact ⟨0, by omega, hx⟩
    · rcases le_or_gt x (b n) with h | h
      · obtain ⟨i, hi, hxi⟩ := ih hpos (fun i hi => hb i (by omega)) ⟨hx.1, h⟩
        exact ⟨i, by omega, hxi⟩
      · exact ⟨n, by omega, h.le, hx.2⟩

/-- A function with a strict tangent line at every point of an interval is strictly concave
there. -/
theorem gc_strictConcave_of_tangent {f : ℝ → ℝ} {a c : ℝ}
    (h' : ∀ q ∈ Set.Icc a c, ∃ d : ℝ, ∀ x ∈ Set.Icc a c, x ≠ q → f x < f q + d * (x - q)) :
    StrictConcaveOn ℝ (Set.Icc a c) f := by
  classical
  have h : ∀ q ∈ Set.Icc a c, ∀ x ∈ Set.Icc a c, x ≠ q →
      f x < f q + (if hq : q ∈ Set.Icc a c then (h' q hq).choose else 0) * (x - q) := by
    intro q hq x hx hxq
    simp only [hq, ↓reduceDIte]
    exact (h' q hq).choose_spec x hx hxq
  set D : ℝ → ℝ := fun q => if hq : q ∈ Set.Icc a c then (h' q hq).choose else 0
  refine ⟨convex_Icc a c, fun x hx z hz hxz s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have hm : s * x + t * z ∈ Set.Icc a c := by
    have := (convex_Icc a c) hx hz hs.le ht.le hst
    simpa [smul_eq_mul] using this
  have hx' : x ≠ s * x + t * z := by
    intro h; apply hxz
    have : t * (x - z) = 0 := by rw [show t = 1 - s by linarith] at h ⊢; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have hz' : z ≠ s * x + t * z := by
    intro h; apply hxz
    have : s * (z - x) = 0 := by rw [show s = 1 - t by linarith] at h ⊢; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have e1 := mul_lt_mul_of_pos_left (h _ hm x hx hx') hs
  have e2 := mul_lt_mul_of_pos_left (h _ hm z hz hz') ht
  have e3 : s * (D (s * x + t * z) * (x - (s * x + t * z))) +
      t * (D (s * x + t * z) * (z - (s * x + t * z))) = 0 := by
    rw [show t = 1 - s by linarith]; ring
  have e4 : s * f (s * x + t * z) + t * f (s * x + t * z) = f (s * x + t * z) := by
    rw [← add_mul, hst, one_mul]
  linarith

/-- The piece index of `v`: the number of record states `k` with `wₖ ≤ v`. -/
noncomputable def gc_idx (p Y : ℕ → ℝ) (vaut : ℝ) (S : ℕ) (v : ℝ) : ℕ :=
  ((Ioc 0 S).filter (fun k => os_w p Y vaut k ≤ v)).card

/-- LS, §21.3.5: the moneylender's value function, the piece formula of the piece containing `v`.
-/
noncomputable def gc_P (β : ℝ) (p y c : ℕ → ℝ) (u g : ℝ → ℝ) (S : ℕ) (v : ℝ) : ℝ :=
  cv_P β p y c (fun j => u (y j)) (os_vaut β p y u S) S
    (gc_idx p (fun j => u (y j)) (os_vaut β p y u S) S v) g v

/-- The breakpoints `w₁ < ⋯ < w_S < v̄`, indexed from `0`. -/
noncomputable def gc_b (β : ℝ) (p y : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) (vbar : ℝ) (i : ℕ) : ℝ :=
  if i < S then os_w p (fun j => u (y j)) (os_vaut β p y u S) (i + 1) else vbar

/-- `Φₖ(wₖ) = u(cₖ)`. -/
theorem gc_Phi_self {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S k : ℕ} (hsum : ∑ j ∈ Ioc 0 S, p j = 1)
    (hv : (1 - β) * vaut = ∑ j ∈ Ioc 0 S, p j * Y j) (hkS : k ≤ S) (hF : 0 < os_cum p k) :
    os_Phi β p Y vaut S k (os_w p Y vaut k) = os_uc β p Y k := by
  have hw := os_w_eq (β := β) hsum hv hkS
  have ha := eq_21_3_22a β p Y vaut k
  unfold os_Phi
  rw [div_eq_iff hF.ne']
  linear_combination hw - os_cum p k * ha

/-- `F m (Φ(z) − Φ(x)) = (1 − βF m)(z − x)`. -/
theorem gc_Phi_diff (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) (hF : 0 < os_cum p m) (x z : ℝ) :
    os_cum p m * (os_Phi β p Y vaut S m z - os_Phi β p Y vaut S m x) =
      (1 - β * os_cum p m) * (z - x) := by
  unfold os_Phi
  field_simp
  ring

/-- The piece index of `v ∈ [w_m, w_{m+1})` (or `v ≥ w_S` for `m = S`) is `m`. -/
theorem gc_idx_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hY : StrictMonoOn Y (Set.Icc 1 S)) (hm : 1 ≤ m) (hmS : m ≤ S) {v : ℝ}
    (hv : os_w p Y vaut m ≤ v) (hv' : m < S → v < os_w p Y vaut (m + 1)) :
    gc_idx p Y vaut S v = m := by
  have hw := (os_strictMono (vaut := vaut) hβ0 hβ1 hp hsum hY).1
  have hf : (Ioc 0 S).filter (fun k => os_w p Y vaut k ≤ v) = Ioc 0 m := by
    ext k
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hk0, hkS⟩, hkv⟩
      refine ⟨hk0, ?_⟩
      by_contra hkm
      push Not at hkm
      have h1 : os_w p Y vaut (m + 1) ≤ os_w p Y vaut k :=
        hw.monotoneOn ⟨by omega, by omega⟩ ⟨hk0, hkS⟩ hkm
      linarith [hv' (by omega)]
    · rintro ⟨hk0, hkm⟩
      exact ⟨⟨hk0, hkm.trans hmS⟩, (hw.monotoneOn ⟨hk0, hkm.trans hmS⟩ ⟨hm, hmS⟩ hkm).trans hv⟩
  unfold gc_idx
  rw [hf, Nat.card_Ioc, Nat.sub_zero]

/-- On `[w_m, w_{m+1}]` (on `[w_S, ∞)` for `m = S`) the value function is the piece formula
`cv_P m`; at a kink both adjacent formulas agree (21.3.36). -/
theorem gc_P_piece {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {u g : ℝ → ℝ} {S m : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hY : StrictMonoOn (fun k => u (y k)) (Set.Icc 1 S))
    (hck : ∀ k ∈ Ioc 0 S, g (os_uc β p (fun j => u (y j)) k) = c k) (hm : 1 ≤ m) (hmS : m ≤ S)
    {x : ℝ} (hx : os_w p (fun j => u (y j)) (os_vaut β p y u S) m ≤ x)
    (hx' : m < S → x ≤ os_w p (fun j => u (y j)) (os_vaut β p y u S) (m + 1)) :
    gc_P β p y c u g S x =
      cv_P β p y c (fun j => u (y j)) (os_vaut β p y u S) S m g x := by
  have hw := (os_strictMono (vaut := os_vaut β p y u S) hβ0.le hβ1 hp hsum hY).1
  by_cases h : m < S ∧ x = os_w p (fun j => u (y j)) (os_vaut β p y u S) (m + 1)
  · obtain ⟨hmS', rfl⟩ := h
    have hi := gc_idx_eq (vaut := os_vaut β p y u S) hβ0.le hβ1 hp hsum hY (m := m + 1)
      (by omega) (by omega) le_rfl (fun h2 => hw ⟨by omega, by omega⟩ ⟨by omega, h2⟩ (by omega))
    obtain ⟨_, _, h0, h1⟩ := eq_21_3_36_value (u := u) (c := c) (g := g) hβ0.le hβ1 hp hsum
      (k := m + 1) (by omega) (by omega) (hck (m + 1) (mem_Ioc.mpr ⟨by omega, by omega⟩))
    rw [Nat.add_sub_cancel] at h0
    unfold gc_P
    rw [hi, h1, h0]
  · have hi := gc_idx_eq (vaut := os_vaut β p y u S) hβ0.le hβ1 hp hsum hY hm hmS hx
      (fun h2 => lt_of_le_of_ne (hx' h2) fun h3 => h ⟨h2, h3⟩)
    unfold gc_P
    rw [hi]

/-- Each piece formula lies strictly below its tangent lines, with slope `−(u⁻¹)'(Φ(q))`, when
`u⁻¹` has strict tangent lines with slope `g'`. -/
theorem gc_piece_tangent {β : ℝ} {p y c Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g dg : ℝ → ℝ}
    (hgt : ∀ a z, z ≠ a → g a + dg a * (z - a) < g z) (hF : 0 < os_cum p m)
    (hd : 0 < 1 - β * os_cum p m) {q x : ℝ} (hxq : x ≠ q) :
    cv_P β p y c Y vaut S m g x <
      cv_P β p y c Y vaut S m g q + -dg (os_Phi β p Y vaut S m q) * (x - q) := by
  have hdiff := gc_Phi_diff β p Y vaut S m hF q x
  have hne : os_Phi β p Y vaut S m x ≠ os_Phi β p Y vaut S m q := by
    intro h
    rw [h, sub_self, mul_zero] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with h' | h'
    · linarith
    · exact hxq (by linarith)
  have key := mul_lt_mul_of_pos_left (hgt _ _ hne) hF
  have h3 : dg (os_Phi β p Y vaut S m q) * (os_cum p m * (os_Phi β p Y vaut S m x -
      os_Phi β p Y vaut S m q)) = dg (os_Phi β p Y vaut S m q) * ((1 - β * os_cum p m) * (x - q)) :=
    by rw [hdiff]
  unfold cv_P cv_ct
  rw [div_add' _ _ _ hd.ne', div_lt_div_iff_of_pos_right hd]
  nlinarith

/-- `Φ` is nondecreasing on a piece with `F m > 0`, `1 − βF m > 0`. -/
theorem gc_Phi_mono {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} (hF : 0 < os_cum p m)
    (hd : 0 < 1 - β * os_cum p m) {x z : ℝ} (hxz : x ≤ z) :
    os_Phi β p Y vaut S m x ≤ os_Phi β p Y vaut S m z := by
  have := gc_Phi_diff β p Y vaut S m hF x z
  have h2 : 0 ≤ (1 - β * os_cum p m) * (z - x) := mul_nonneg hd.le (by linarith)
  by_contra h
  push Not at h
  have : os_cum p m * (os_Phi β p Y vaut S m z - os_Phi β p Y vaut S m x) < 0 :=
    mul_neg_of_pos_of_neg hF (by linarith)
  linarith

/-- LS, §21.3.5, the assembled tangent lines: for `q` in the `m`-th piece, `P` lies strictly
below the line through `(q, P(q))` with slope `P'(q) = −(u⁻¹)'(Φₘ(q))` on all of `[v_aut, v̄]`. -/
theorem gc_P_tangent {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {u g dg : ℝ → ℝ}
    {S : ℕ} {vbar : ℝ} (hS : 1 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hY : StrictMonoOn (fun k => u (y k)) (Set.Icc 1 S))
    (hck : ∀ k ∈ Ioc 0 S, g (os_uc β p (fun j => u (y j)) k) = c k)
    (hgt : ∀ a z, z ≠ a → g a + dg a * (z - a) < g z) (hdg : Monotone dg)
    (hvbar : os_w p (fun j => u (y j)) (os_vaut β p y u S) S < vbar) {m : ℕ} (hm : 1 ≤ m)
    (hmS : m ≤ S) {q : ℝ} (hq : os_w p (fun j => u (y j)) (os_vaut β p y u S) m ≤ q)
    (hq' : m < S → q ≤ os_w p (fun j => u (y j)) (os_vaut β p y u S) (m + 1)) (hqb : q ≤ vbar)
    {x : ℝ} (hx : x ∈ Set.Icc (os_vaut β p y u S) vbar) (hxq : x ≠ q) :
    gc_P β p y c u g S x < gc_P β p y c u g S q +
      -dg (os_Phi β p (fun j => u (y j)) (os_vaut β p y u S) S m q) * (x - q) := by
  set Y := fun j => u (y j) with hYdef
  set vaut := os_vaut β p y u S with hvautdef
  set b := gc_b β p y u S vbar with hbdef
  have hv := os_vaut_spec hβ1 p y u S
  have hp0 : ∀ k ∈ Ioc 0 S, 0 ≤ p k := fun k hk => (hp k hk).le
  have hw := (os_strictMono (vaut := vaut) hβ0.le hβ1 hp hsum hY).1
  have hbi : ∀ i, i < S → b i = os_w p Y vaut (i + 1) := fun i hi => by
    simp only [hbdef, gc_b, hi, ↓reduceIte]
    rfl
  have hbS : b S = vbar := by simp [hbdef, gc_b]
  have hb : ∀ i < S, b i < b (i + 1) := by
    intro i hi
    rw [hbi i hi]
    rcases Nat.lt_or_ge (i + 1) S with h | h
    · rw [hbi (i + 1) h]; exact hw ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    · rw [show i + 1 = S by omega, hbS]; exact hvbar
  have hFd : ∀ k, 1 ≤ k → k ≤ S → 0 < os_cum p k ∧ 0 < 1 - β * os_cum p k := fun k h1 h2 =>
    ⟨os_cum_pos hp h1 h2, pr_denom_pos hβ0.le hβ1 hp0 hsum h2⟩
  have hpiece : ∀ i < S, ∀ x ∈ Set.Icc (b i) (b (i + 1)),
      gc_P β p y c u g S x = cv_P β p y c Y vaut S (i + 1) g x := by
    intro i hi x hx
    refine gc_P_piece hβ0 hβ1 hp hsum hY hck (by omega) (by omega) ?_ fun h => ?_
    · rw [← hbi i hi]; exact hx.1
    · rw [← hbi (i + 1) h]; exact hx.2
  have key := gc_tangent (f := gc_P β p y c u g S)
    (d := fun i q => -dg (os_Phi β p Y vaut S (i + 1) q)) hb
    (fun i hi q hq x hx hxq => by
      rw [hpiece i hi x hx, hpiece i hi q hq]
      exact gc_piece_tangent hgt (hFd (i + 1) (by omega) (by omega)).1
        (hFd (i + 1) (by omega) (by omega)).2 hxq)
    (fun i hi q hq => by
      have h1 := (hFd (i + 1) (by omega) (by omega)).1
      have h2 := (hFd (i + 1) (by omega) (by omega)).2
      exact ⟨neg_le_neg (hdg (gc_Phi_mono h1 h2 hq.2)),
        neg_le_neg (hdg (gc_Phi_mono h1 h2 hq.1))⟩)
    (fun i hi => by
      show -dg (os_Phi β p Y vaut S (i + 1) (b (i + 1))) =
        -dg (os_Phi β p Y vaut S (i + 1 + 1) (b (i + 1)))
      rw [hbi (i + 1) hi]
      have hF0 := (hFd (i + 1) (by omega) (by omega)).1
      have hF1 := (hFd (i + 2) (by omega) (by omega)).1
      obtain ⟨e1, e2⟩ := eq_21_3_36 (β := β) (Y := Y) (vaut := vaut) hsum hv (k := i + 2)
        (by omega) (by omega) (by rw [show i + 2 - 1 = i + 1 by omega]; exact hF0) hF1
      rw [show i + 2 - 1 = i + 1 by omega] at e1
      rw [show i + 1 + 1 = i + 2 by omega, e1, e2])
  have hq1 : q ∈ Set.Icc (b (m - 1)) (b (m - 1 + 1)) := by
    rw [hbi (m - 1) (by omega), Nat.sub_add_cancel hm]
    refine ⟨hq, ?_⟩
    rcases Nat.lt_or_ge m S with h | h
    · rw [hbi m h]; exact hq' h
    · rw [show m = S by omega, hbS]; exact hqb
  have hx0 : x ∈ Set.Icc (b 0) (b S) := by
    rw [hbi 0 (by omega), hbS, (os_state_one β p Y vaut).2]; exact hx
  have := key (m - 1) (by omega) q hq1 x hx0 hxq
  simp only [Nat.sub_add_cancel hm] at this
  exact this

/-- LS, §21.3.5: **`P` is strictly concave** on `[v_aut, v̄]` (in particular on `[v_aut, w_S]`). -/
theorem gc_P_strictConcave {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p y c : ℕ → ℝ}
    {u g dg : ℝ → ℝ} {S : ℕ} {vbar : ℝ} (hS : 1 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hY : StrictMonoOn (fun k => u (y k)) (Set.Icc 1 S))
    (hck : ∀ k ∈ Ioc 0 S, g (os_uc β p (fun j => u (y j)) k) = c k)
    (hgt : ∀ a z, z ≠ a → g a + dg a * (z - a) < g z) (hdg : Monotone dg)
    (hvbar : os_w p (fun j => u (y j)) (os_vaut β p y u S) S < vbar) :
    StrictConcaveOn ℝ (Set.Icc (os_vaut β p y u S) vbar) (gc_P β p y c u g S) := by
  refine gc_strictConcave_of_tangent fun q hq => ?_
  set b := gc_b β p y u S vbar with hbdef
  have hw := (os_strictMono (vaut := os_vaut β p y u S) hβ0.le hβ1 hp hsum hY).1
  have hbi : ∀ i, i < S → b i = os_w p (fun j => u (y j)) (os_vaut β p y u S) (i + 1) :=
    fun i hi => by simp only [hbdef, gc_b, hi, ↓reduceIte]
  have hbS : b S = vbar := by simp [hbdef, gc_b]
  have hb : ∀ i < S, b i < b (i + 1) := by
    intro i hi
    rw [hbi i hi]
    rcases Nat.lt_or_ge (i + 1) S with h | h
    · rw [hbi (i + 1) h]; exact hw ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    · rw [show i + 1 = S by omega, hbS]; exact hvbar
  have hq0 : q ∈ Set.Icc (b 0) (b S) := by
    rw [hbi 0 (by omega), hbS, (os_state_one β p _ _).2]; exact hq
  obtain ⟨i, hi, hqi⟩ := gc_exists_piece hS hb hq0
  rw [hbi i hi] at hqi
  refine ⟨_, fun x hx hxq => gc_P_tangent hβ0 hβ1 hS hp hsum hY hck hgt hdg hvbar
    (m := i + 1) (by omega) (by omega) hqi.1 (fun h => ?_) ?_ hx hxq⟩
  · have := hqi.2; rw [hbi (i + 1) h] at this; exact this
  · exact hq.2

/-- LS, §21.3.3–§21.3.4 with (21.3.4): **the closed-form contract solves the Bellman equation**.
For `v₀ ∈ [w_m, w_{m+1})` (`v₀ ∈ [w_S, v̄]` if `m = S`) award `(c̃, v₀)`, `u(c̃) = Φₘ(v₀)`, to the
states `s ≤ m` and `(cₛ, wₛ)` to the states `s > m`. Then promise keeping holds with equality,
every participation constraint holds, the continuation values lie in `[v_aut, v̄]`, the profit
is `P(v₀)`, and no plan satisfying (21.3.5)–(21.3.8) earns more. Here `g = u⁻¹` with
`(u⁻¹)' = dg ≥ 0` increasing and strict tangent lines, `u` concave with derivative `du`. -/
theorem gc_contract_optimal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p y c : ℕ → ℝ}
    {u du g dg : ℝ → ℝ} {S : ℕ} {vbar : ℝ} (hS : 1 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hY : StrictMonoOn (fun k => u (y k)) (Set.Icc 1 S))
    (hck : ∀ k ∈ Ioc 0 S, g (os_uc β p (fun j => u (y j)) k) = c k)
    (hgt : ∀ a z, z ≠ a → g a + dg a * (z - a) < g z) (hdg : Monotone dg)
    (hdg0 : ∀ z, 0 ≤ dg z) (hug : ∀ z, u (g z) = z) (hut : ∀ a x, u x ≤ u a + du a * (x - a))
    (hinv : ∀ z, du (g z) * dg z = 1)
    (hvbar : os_w p (fun j => u (y j)) (os_vaut β p y u S) S < vbar) {m : ℕ} (hm : 1 ≤ m)
    (hmS : m ≤ S) {v₀ : ℝ} (hv₀ : os_w p (fun j => u (y j)) (os_vaut β p y u S) m ≤ v₀)
    (hv₀' : m < S → v₀ < os_w p (fun j => u (y j)) (os_vaut β p y u S) (m + 1))
    (hv₀b : v₀ ≤ vbar) :
    let Y := fun j => u (y j)
    let vaut := os_vaut β p y u S
    let cs := fun s => if s ≤ m then g (os_Phi β p Y vaut S m v₀) else c s
    let ws := fun s => if s ≤ m then v₀ else os_w p Y vaut s
    ∑ s ∈ Ioc 0 S, p s * (u (cs s) + β * ws s) = v₀ ∧ rc_PC β y u vaut S cs ws ∧
      (∀ s ∈ Ioc 0 S, ws s ∈ Set.Icc vaut vbar) ∧
      rc_obj β p y (gc_P β p y c u g S) S cs ws = gc_P β p y c u g S v₀ ∧
      ∀ cmin cmax c' w', rc_feasible β p y u cmin cmax vaut vbar S v₀ c' w' →
        rc_obj β p y (gc_P β p y c u g S) S c' w' ≤ gc_P β p y c u g S v₀ := by
  intro Y vaut cs ws
  have hv := os_vaut_spec hβ1 p y u S
  have hp0 : ∀ k ∈ Ioc 0 S, 0 ≤ p k := fun k hk => (hp k hk).le
  have hmono := os_strictMono (vaut := vaut) hβ0.le hβ1 hp hsum hY
  have hF : 0 < os_cum p m := os_cum_pos hp hm hmS
  have hd := pr_denom_pos hβ0.le hβ1 hp0 hsum hmS
  set Φ0 := os_Phi β p Y vaut S m v₀ with hΦ0
  have hlo : ∀ s ∈ Ioc 0 S, s ≤ m → cs s = g Φ0 ∧ ws s = v₀ := fun s _ h => by
    simp only [cs, ws, h, ↓reduceIte]
    exact ⟨rfl, trivial⟩
  have hhi : ∀ s ∈ Ioc 0 S, ¬ s ≤ m → cs s = c s ∧ ws s = os_w p Y vaut s := fun s _ h => by
    simp only [cs, ws, h, ↓reduceIte, and_self]
  have huc : ∀ s ∈ Ioc 0 S, u (c s) = os_uc β p Y s := fun s hs => by
    rw [← hck s hs, hug]
  have hsplit := fun (f : ℕ → ℝ) => os_split f hmS
  have hsubS : ∀ s ∈ Ioc m S, s ∈ Ioc 0 S := fun s hs => Ioc_subset_Ioc_left (Nat.zero_le m) hs
  have hsub0 : ∀ s ∈ Ioc 0 m, s ∈ Ioc 0 S := fun s hs => Ioc_subset_Ioc_right hmS hs
  have hgtm : ∀ s ∈ Ioc m S, ¬ s ≤ m := fun s hs => by have := (mem_Ioc.mp hs).1; omega
  -- promise keeping
  have hPK : ∑ s ∈ Ioc 0 S, p s * (u (cs s) + β * ws s) = v₀ := by
    rw [hsplit]
    have h1 : ∑ s ∈ Ioc 0 m, p s * (u (cs s) + β * ws s) = os_cum p m * (Φ0 + β * v₀) := by
      unfold os_cum
      rw [sum_mul]
      exact sum_congr rfl fun s hs => by
        rw [(hlo s (hsub0 s hs) (mem_Ioc.mp hs).2).1, (hlo s (hsub0 s hs) (mem_Ioc.mp hs).2).2,
          hug]
    have h2 : ∑ s ∈ Ioc m S, p s * (u (cs s) + β * ws s) =
        ∑ s ∈ Ioc m S, p s * (os_uc β p Y s + β * os_w p Y vaut s) :=
      sum_congr rfl fun s hs => by
        rw [(hhi s (hsubS s hs) (hgtm s hs)).1, (hhi s (hsubS s hs) (hgtm s hs)).2,
          huc s (hsubS s hs)]
    rw [h1, h2]
    exact ((eq_21_3_26 β vaut S m hF v₀ Φ0).mpr rfl).symm
  -- `Φ₀ ≥ u(cₘ)` and, for `s > m`, `Φ₀ ≤ u(cₛ)`
  have hΦlo : os_uc β p Y m ≤ Φ0 := by
    rw [← gc_Phi_self hsum hv hmS hF]; exact gc_Phi_mono hF hd hv₀
  have hΦhi : ∀ s ∈ Ioc m S, Φ0 ≤ os_uc β p Y s := by
    intro s hs
    have hmS' : m < S := by have := (mem_Ioc.mp hs).2; have := (mem_Ioc.mp hs).1; omega
    have hF1 := os_cum_pos hp (show 1 ≤ m + 1 by omega) (show m + 1 ≤ S by omega)
    obtain ⟨e1, _⟩ := eq_21_3_36 (β := β) (Y := Y) (vaut := vaut) hsum hv (k := m + 1)
      (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hF) hF1
    rw [Nat.add_sub_cancel] at e1
    calc Φ0 ≤ os_Phi β p Y vaut S m (os_w p Y vaut (m + 1)) := gc_Phi_mono hF hd (hv₀' hmS').le
      _ = os_uc β p Y (m + 1) := e1
      _ ≤ os_uc β p Y s := hmono.2.monotoneOn ⟨by omega, by omega⟩
          ⟨by have := (mem_Ioc.mp hs).1; omega, (mem_Ioc.mp hs).2⟩ (mem_Ioc.mp hs).1
  -- participation constraints
  have hPC : rc_PC β y u vaut S cs ws := by
    intro s hs
    by_cases h : s ≤ m
    · rw [(hlo s hs h).1, (hlo s hs h).2, hug]
      exact os_low_states_PC hβ0.le hβ1 hp hsum hY hm hmS hΦlo hv₀ (mem_Ioc.mp hs).1 h
    · rw [(hhi s hs h).1, (hhi s hs h).2, huc s hs, eq_21_3_22a]
  -- continuation values
  have hw1 : os_w p Y vaut 1 = vaut := (os_state_one β p Y vaut).2
  have hws : ∀ s ∈ Ioc 0 S, ws s ∈ Set.Icc vaut vbar := by
    intro s hs
    by_cases h : s ≤ m
    · rw [(hlo s hs h).2]
      refine ⟨?_, hv₀b⟩
      rw [← hw1]; exact (hmono.1.monotoneOn ⟨le_rfl, by omega⟩ ⟨hm, hmS⟩ hm).trans hv₀
    · rw [(hhi s hs h).2]
      have hs1 := (mem_Ioc.mp hs).1
      have hsS := (mem_Ioc.mp hs).2
      refine ⟨?_, (hmono.1.monotoneOn ⟨hs1, hsS⟩ ⟨by omega, le_rfl⟩ hsS).trans hvbar.le⟩
      have := hmono.1.monotoneOn ⟨le_rfl, by omega⟩ ⟨hs1, hsS⟩ hs1
      rw [hw1] at this
      exact this
  -- the value of the contract
  have hPv₀ : gc_P β p y c u g S v₀ = cv_P β p y c Y vaut S m g v₀ :=
    gc_P_piece hβ0 hβ1 hp hsum hY hck hm hmS hv₀ fun h => (hv₀' h).le
  have hPw : ∀ s ∈ Ioc m S, gc_P β p y c u g S (os_w p Y vaut s) = pr_P β p y c S s := by
    intro s hs
    have hs1 : 2 ≤ s := by have := (mem_Ioc.mp hs).1; omega
    have hsS := (mem_Ioc.mp hs).2
    rw [gc_P_piece hβ0 hβ1 hp hsum hY hck (m := s) (by omega) hsS le_rfl fun h =>
      (hmono.1 ⟨by omega, by omega⟩ ⟨by omega, h⟩ (by omega)).le]
    exact (eq_21_3_36_value (u := u) (c := c) (g := g) hβ0.le hβ1 hp hsum hs1 hsS
      (hck s (hsubS s hs))).2.2.2
  have hobj : rc_obj β p y (gc_P β p y c u g S) S cs ws = gc_P β p y c u g S v₀ := by
    unfold rc_obj
    rw [hsplit, hPv₀, cv_P_spec hd v₀]
    congr 1
    · exact sum_congr rfl fun s hs => by
        rw [(hlo s (hsub0 s hs) (mem_Ioc.mp hs).2).1, (hlo s (hsub0 s hs) (mem_Ioc.mp hs).2).2,
          hPv₀]
        rfl
    · exact sum_congr rfl fun s hs => by
        rw [(hhi s (hsubS s hs) (hgtm s hs)).1, (hhi s (hsubS s hs) (hgtm s hs)).2, hPw s hs]
  refine ⟨hPK, hPC, hws, hobj, fun cmin cmax c' w' hfeas' => ?_⟩
  -- optimality: the sufficiency theorem with explicit multipliers
  set μ := dg Φ0 with hμdef
  set lam : ℕ → ℝ := fun s => if s ≤ m then 0 else p s * (dg (os_uc β p Y s) - μ) with hlamdef
  set dP : ℕ → ℝ := fun s => if s ≤ m then -dg Φ0 else -dg (os_uc β p Y s) with hdPdef
  have hlam : ∀ s ∈ Ioc 0 S, 0 ≤ lam s := by
    intro s hs
    by_cases h : s ≤ m
    · simp [hlamdef, h]
    · simp only [hlamdef, h, ↓reduceIte]
      have hs' : s ∈ Ioc m S := mem_Ioc.mpr ⟨by omega, (mem_Ioc.mp hs).2⟩
      exact mul_nonneg (hp s hs).le (sub_nonneg.mpr (hdg (hΦhi s hs')))
  have hPsup : ∀ s ∈ Ioc 0 S, ∀ x ∈ Set.Icc vaut vbar,
      gc_P β p y c u g S x ≤ gc_P β p y c u g S (ws s) + dP s * (x - ws s) := by
    intro s hs x hx
    rcases eq_or_ne x (ws s) with hxq | hxq
    · rw [hxq]; simp
    by_cases h : s ≤ m
    · rw [(hlo s hs h).2] at hxq ⊢
      simp only [hdPdef, h, ↓reduceIte]
      exact (gc_P_tangent hβ0 hβ1 hS hp hsum hY hck hgt hdg hvbar hm hmS hv₀
        (fun h' => (hv₀' h').le) hv₀b hx hxq).le
    · rw [(hhi s hs h).2] at hxq ⊢
      simp only [hdPdef, h, ↓reduceIte]
      have hs1 := (mem_Ioc.mp hs).1
      have hsS := (mem_Ioc.mp hs).2
      have := gc_P_tangent (c := c) (g := g) hβ0 hβ1 hS hp hsum hY hck hgt hdg hvbar
        (m := s) hs1 hsS le_rfl
        (fun h' => (hmono.1 ⟨hs1, hsS⟩ ⟨by omega, h'⟩ (by omega)).le)
        (hmono.1.monotoneOn ⟨hs1, hsS⟩ ⟨by omega, le_rfl⟩ hsS |>.trans hvbar.le) hx hxq
      rw [gc_Phi_self hsum hv hsS (os_cum_pos hp hs1 hsS)] at this
      exact this.le
  have h10 : ∀ s ∈ Ioc 0 S, (lam s + μ * p s) * du (cs s) = p s := by
    intro s hs
    by_cases h : s ≤ m
    · simp only [hlamdef, h, ↓reduceIte]
      rw [(hlo s hs h).1]
      linear_combination p s * hinv Φ0
    · simp only [hlamdef, h, ↓reduceIte]
      rw [(hhi s hs h).1, ← hck s hs]
      linear_combination p s * hinv (os_uc β p Y s)
  have h11 : ∀ s ∈ Ioc 0 S, lam s + μ * p s = -(p s * dP s) := by
    intro s hs
    by_cases h : s ≤ m
    · simp only [hlamdef, hdPdef, h, ↓reduceIte]; ring
    · simp only [hlamdef, hdPdef, h, ↓reduceIte]; ring
  have hCSμ : μ * (∑ s ∈ Ioc 0 S, p s * (u (cs s) + β * ws s) - v₀) = 0 := by
    rw [hPK, sub_self, mul_zero]
  have hCSl : ∀ s ∈ Ioc 0 S, lam s * (u (cs s) + β * ws s - (u (y s) + β * vaut)) = 0 := by
    intro s hs
    by_cases h : s ≤ m
    · simp [hlamdef, h]
    · rw [(hhi s hs h).1, (hhi s hs h).2, huc s hs, eq_21_3_22a, sub_self, mul_zero]
  have := rc_sufficiency (du := fun s => du (cs s)) (dP := dP) hβ0.le hp0 (hdg0 Φ0) hlam
    (fun s _ x _ => hut (cs s) x) hPsup h10 h11 hCSμ hCSl hfeas'
  rw [hobj] at this
  exact this

end LS.IncentivesInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Many households and the moneylender's bank balance (LS §21.3.6)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.3.6, pp. 890–893.

* (21.3.37)–(21.3.38): with i.i.d. endowments the record state after `t + 1` draws is at most
  `j` with probability `(F j)^{t+1}` — the probability that every draw lies in `{1, …, j}`,
  computed as a sum over the `S^{t+1}` histories;
* the densities (21.3.39) sum to one, and `Prob(c_t = c_S) → 1`;
* (21.3.40): the bank balance `B_t = β⁻¹ B_{t−1} + fl_t` (with `fl_t = E y − Σⱼ f_{j,t} cⱼ` the
  cross-section average profit flow) satisfies `βᵗ B_t = Σ_{τ ≤ t} β^τ fl_τ`;
* (21.3.41): once consumption concentrates on `c_S`, `B_t − (1 + r) B_{t−1} → E y − c_S`;
* (21.3.42): with `P(v₀) = Σ βᵗ fl_t` the present value of the profit flow (the book's law of
  large numbers reading) and `R_t` the value of the remaining stream, `P(v₀) = βᵗ (B_t + βR_t)`,
  i.e. `(B_t + βR_t)/(1 + r)ᵗ`, and `R_t → P(w_S) = (E y − c_S)/(1 − β)`;
* hence `B_t → (c_S − E y)/r` when `P(v₀) = 0`, and `B_t → +∞` when `P(v₀) > 0`.

The book writes (21.3.42) with `βP(w_S)` "for `t` such that the distribution of `c` has
converged"; the distribution converges only in the limit, so the exact identity carries the
remaining value `R_t`, which tends to `P(w_S)`.
-/

namespace LS.IncentivesInsurance

open Finset Filter Topology

/-- LS, (21.3.38b), p. 891: after `t + 1` i.i.d. draws, the probability that every draw lies in
the `j` lowest states, i.e. that the record state is at most `j` (so `c_t ≤ cⱼ`), is
`(F j)^{t+1}`. (21.3.37) is the case `t = 0`, and (21.3.38a) the case `j = k − 1`. -/
theorem eq_21_3_38 (p : ℕ → ℝ) (j t : ℕ) :
    ∑ h ∈ Fintype.piFinset (fun _ : Fin (t + 1) => Ioc 0 j), ∏ i, p (h i) =
      os_cum p j ^ (t + 1) := by
  rw [← prod_univ_sum, prod_const, card_univ, Fintype.card_fin]
  rfl

/-- LS, (21.3.39), p. 891: the densities `f_{j,t} = F(j)^{t+1} − F(j − 1)^{t+1}` for the
record states `j > m`, with mass `F(m)^{t+1}` on `c̃`, sum to one. -/
theorem eq_21_3_39 {p : ℕ → ℝ} {S : ℕ} (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (m t : ℕ) (hm : m ≤ S) :
    os_cum p m ^ (t + 1) +
      ∑ j ∈ Ioc m S, (os_cum p j ^ (t + 1) - os_cum p (j - 1) ^ (t + 1)) = 1 := by
  have hS : os_cum p S = 1 := hsum
  have tele : ∀ d n, n + d = S → ∑ j ∈ Ioc n S, (os_cum p j ^ (t + 1) -
      os_cum p (j - 1) ^ (t + 1)) = os_cum p S ^ (t + 1) - os_cum p n ^ (t + 1) := by
    intro d
    induction d with
    | zero => intro n hn; subst hn; simp
    | succ d ih =>
      intro n hn
      rw [← sum_Ioc_consecutive _ (Nat.le_succ n) (show n + 1 ≤ S by omega),
        Nat.Ioc_succ_singleton, sum_singleton, ih (n + 1) (by omega), Nat.add_sub_cancel]
      ring
  rw [tele (S - m) m (by omega), hS, one_pow]
  ring

/-- `F(S − 1) + Π_S = 1`. -/
theorem bb_split_top {p : ℕ → ℝ} {S : ℕ} (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hS : 1 ≤ S) :
    os_cum p (S - 1) + p S = 1 := by
  have := sum_Ioc_succ_top (Nat.zero_le (S - 1)) p
  rw [Nat.sub_add_cancel hS] at this
  unfold os_cum
  linarith

/-- LS, p. 892: everyone is eventually perfectly insured: for `j < S` with `Π_S > 0`,
`F(j)^{t+1} → 0`, so `Prob(c_t = c_S) = 1 − F(S − 1)^{t+1} → 1`. -/
theorem bb_prob_cS_tendsto {p : ℕ → ℝ} {S : ℕ} (hS : 1 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) :
    Tendsto (fun t : ℕ => 1 - os_cum p (S - 1) ^ (t + 1)) atTop (𝓝 1) := by
  have hF0 : 0 ≤ os_cum p (S - 1) :=
    sum_nonneg fun k hk => (hp k (Ioc_subset_Ioc_right (by omega) hk)).le
  have hF1 : os_cum p (S - 1) < 1 := by
    have h := bb_split_top hsum hS
    have := hp S (mem_Ioc.mpr ⟨by omega, le_rfl⟩)
    linarith
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hF0 hF1).comp (tendsto_add_atTop_nat 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this

/-- LS, (21.3.40), p. 891: the bank balance, `B₀ = fl₀` (from `β⁻¹ B_{−1} = 0`) and
`B_t = β⁻¹ B_{t−1} + fl_t`. -/
noncomputable def bb_B (β : ℝ) (fl : ℕ → ℝ) : ℕ → ℝ
  | 0 => fl 0
  | t + 1 => β⁻¹ * bb_B β fl t + fl (t + 1)

/-- LS, (21.3.40), p. 891: the recursion `B_t = β⁻¹ B_{t−1} + fl_t`. -/
theorem eq_21_3_40 (β : ℝ) (fl : ℕ → ℝ) (t : ℕ) :
    bb_B β fl (t + 1) = β⁻¹ * bb_B β fl t + fl (t + 1) := rfl

/-- The discounted bank balance is the discounted sum of the profit flow:
`βᵗ B_t = Σ_{τ ≤ t} β^τ fl_τ`. -/
theorem bb_B_eq {β : ℝ} (hβ : β ≠ 0) (fl : ℕ → ℝ) (t : ℕ) :
    β ^ t * bb_B β fl t = ∑ τ ∈ range (t + 1), β ^ τ * fl τ := by
  induction t with
  | zero => simp [bb_B]
  | succ t ih =>
    rw [sum_range_succ, ← ih, eq_21_3_40, pow_succ]
    field_simp

/-- LS, (21.3.41), p. 891: once the profit flow has converged to `E y − c_S`, the balance obeys
`B_t = (1 + r) B_{t−1} + E y − c_S` asymptotically: `B_t − β⁻¹ B_{t−1} → E y − c_S`. -/
theorem eq_21_3_41 {β L : ℝ} {fl : ℕ → ℝ} (hfl : Tendsto fl atTop (𝓝 L)) :
    Tendsto (fun t => bb_B β fl (t + 1) - β⁻¹ * bb_B β fl t) atTop (𝓝 L) := by
  simp only [eq_21_3_40, add_sub_cancel_left]
  exact hfl.comp (tendsto_add_atTop_nat 1)

/-- A bounded flow has a summable discounted value. -/
theorem bb_summable {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {fl : ℕ → ℝ} (hM : ∀ t, |fl t| ≤ M)
    (n : ℕ) : Summable fun τ => β ^ τ * fl (n + τ) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M) ?_
  intro τ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 τ)]
  exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hβ0 τ)

/-- The value at `t + 1` of the remaining profit stream, `R_t = Σ_τ β^τ fl_{t+1+τ}`. -/
noncomputable def bb_R (β : ℝ) (fl : ℕ → ℝ) (t : ℕ) : ℝ := ∑' τ, β ^ τ * fl (t + 1 + τ)

/-- LS, (21.3.42), p. 892: with `P(v₀) = Σ_t βᵗ fl_t`, `P(v₀) = βᵗ (B_t + β R_t)`, i.e.
`P(v₀) = (B_t + βR_t)/(1 + r)ᵗ` with `1 + r = β⁻¹`. -/
theorem eq_21_3_42 {β M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {fl : ℕ → ℝ} (hM : ∀ t, |fl t| ≤ M)
    (t : ℕ) :
    ∑' τ, β ^ τ * fl τ = β ^ t * (bb_B β fl t + β * bb_R β fl t) := by
  have hs := bb_summable hβ0.le hβ1 hM 0
  simp only [zero_add] at hs
  rw [← hs.sum_add_tsum_nat_add (t + 1), mul_add, bb_B_eq hβ0.ne', bb_R]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun τ => by rw [add_comm τ (t + 1)]; ring

/-- LS, p. 892: the remaining value tends to `P(w_S) = L/(1 − β)` when the flow tends to
`L = E y − c_S`. -/
theorem bb_R_tendsto {β M L : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {fl : ℕ → ℝ}
    (hM : ∀ t, |fl t| ≤ M) (hfl : Tendsto fl atTop (𝓝 L)) :
    Tendsto (bb_R β fl) atTop (𝓝 (L / (1 - β))) := by
  rw [← os_tsum_const hβ0 hβ1 L]
  refine tendsto_tsum_of_dominated_convergence (bound := fun τ => β ^ τ * M)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M) (fun τ => ?_) ?_
  · exact (hfl.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat τ) |>.congr
      fun t => by simp [add_assoc, add_comm τ])).const_mul _
  · refine Eventually.of_forall fun t τ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 τ)]
    exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hβ0 τ)

/-- LS, p. 892: if `P(v₀) = 0`, the bank balance converges to `−βP(w_S) = (c_S − E y)/r`,
where `r = β⁻¹ − 1`. -/
theorem bb_B_tendsto_of_zero {β M L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {fl : ℕ → ℝ}
    (hM : ∀ t, |fl t| ≤ M) (hfl : Tendsto fl atTop (𝓝 L)) (hP : ∑' τ, β ^ τ * fl τ = 0) :
    Tendsto (bb_B β fl) atTop (𝓝 (-L / (β⁻¹ - 1))) := by
  have hR := (bb_R_tendsto hβ0.le hβ1 hM hfl).const_mul (-β)
  have heq : ∀ t, bb_B β fl t = -β * bb_R β fl t := by
    intro t
    have h := eq_21_3_42 hβ0 hβ1 hM t
    rw [hP] at h
    have hpow : β ^ t ≠ 0 := pow_ne_zero t hβ0.ne'
    have : bb_B β fl t + β * bb_R β fl t = 0 := by
      rcases mul_eq_zero.mp h.symm with h' | h'
      · exact absurd h' hpow
      · exact h'
    linarith
  have hlim : -β * (L / (1 - β)) = -L / (β⁻¹ - 1) := by
    have h1 : 1 - β ≠ 0 := by linarith
    have h2 : β⁻¹ - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact (one_lt_inv₀ hβ0 |>.mpr hβ1).ne'
    field_simp
  rw [← hlim]
  exact hR.congr fun t => (heq t).symm

/-- LS, p. 892: if `P(v₀) > 0`, the bank balance goes to `+∞` at an exponential rate. -/
theorem bb_B_tendsto_atTop {β M L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {fl : ℕ → ℝ}
    (hM : ∀ t, |fl t| ≤ M) (hfl : Tendsto fl atTop (𝓝 L)) (hP : 0 < ∑' τ, β ^ τ * fl τ) :
    Tendsto (bb_B β fl) atTop atTop := by
  have hR := (bb_R_tendsto hβ0.le hβ1 hM hfl).const_mul (-β)
  have hgrow : Tendsto (fun t : ℕ => (β⁻¹) ^ t * ∑' τ, β ^ τ * fl τ) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hβ0 |>.mpr hβ1)).atTop_mul_const hP
  refine (hgrow.atTop_add hR).congr fun t => ?_
  have h := eq_21_3_42 hβ0 hβ1 hM t
  rw [h, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero t hβ0.ne')]
  ring

/-- The cross-section average profit flow `fl_t = E y − [F(m)^{t+1} c̃ + Σ_{j > m} f_{j,t} cⱼ]`
converges to `E y − c_S` (every density except that of `c_S` vanishes in the limit). -/
theorem bb_flow_tendsto {p : ℕ → ℝ} {S m : ℕ} (hmS : m < S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (Ey ct : ℝ) (c : ℕ → ℝ) :
    Tendsto (fun t : ℕ => Ey - (os_cum p m ^ (t + 1) * ct +
      ∑ j ∈ Ioc m S, (os_cum p j ^ (t + 1) - os_cum p (j - 1) ^ (t + 1)) * c j)) atTop
      (𝓝 (Ey - c S)) := by
  have hlim : ∀ j, j < S → Tendsto (fun t : ℕ => os_cum p j ^ (t + 1)) atTop (𝓝 0) := by
    intro j hj
    have hF0 : 0 ≤ os_cum p j :=
      sum_nonneg fun k hk => (hp k (Ioc_subset_Ioc_right hj.le hk)).le
    have hF1 : os_cum p j < 1 := by
      have h1 := os_cum_le_one (fun k hk => (hp k hk).le) hsum (show S - 1 ≤ S by omega)
      have h2 := bb_split_top hsum (show 1 ≤ S by omega)
      have h3 : os_cum p j ≤ os_cum p (S - 1) := by
        unfold os_cum
        exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (by omega)) fun k hk _ =>
          (hp k (Ioc_subset_Ioc_right (by omega) hk)).le
      have := hp S (mem_Ioc.mpr ⟨by omega, le_rfl⟩)
      linarith
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hF0 hF1).comp (tendsto_add_atTop_nat 1)
  have hS1 : Tendsto (fun t : ℕ => os_cum p S ^ (t + 1)) atTop (𝓝 1) := by
    have : os_cum p S = 1 := hsum
    simp [this]
  have hsplit : ∀ t : ℕ, ∑ j ∈ Ioc m S, (os_cum p j ^ (t + 1) - os_cum p (j - 1) ^ (t + 1)) * c j =
      ∑ j ∈ Ioc m (S - 1), (os_cum p j ^ (t + 1) - os_cum p (j - 1) ^ (t + 1)) * c j +
        (os_cum p S ^ (t + 1) - os_cum p (S - 1) ^ (t + 1)) * c S := by
    intro t
    rw [← sum_Ioc_consecutive _ (show m ≤ S - 1 by omega) (show S - 1 ≤ S by omega),
      show Ioc (S - 1) S = {S} by ext x; simp only [mem_Ioc, mem_singleton]; omega, sum_singleton]
  have hA : Tendsto (fun t : ℕ => ∑ j ∈ Ioc m (S - 1),
      (os_cum p j ^ (t + 1) - os_cum p (j - 1) ^ (t + 1)) * c j) atTop
      (𝓝 (∑ j ∈ Ioc m (S - 1), (0 - 0) * c j)) :=
    tendsto_finsetSum _ fun j hj => ((hlim j (by have := (mem_Ioc.mp hj).2; omega)).sub
      (hlim (j - 1) (by have := (mem_Ioc.mp hj).2; omega))).mul_const (c j)
  have hB := (hS1.sub (hlim (S - 1) (by omega))).mul_const (c S)
  have hC := (hlim m hmS).mul_const ct
  have key := (tendsto_const_nhds (x := Ey)).sub (hC.add (hA.add hB))
  have hval : Ey - (0 * ct + (∑ j ∈ Ioc m (S - 1), (0 - 0) * c j + (1 - 0) * c S)) =
      Ey - c S := by simp
  rw [hval] at key
  refine key.congr fun t => ?_
  simp only [hsplit t]

end LS.IncentivesInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A Lagrangian method (LS §21.4)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.4, pp. 893–897.

Marcet and Marimon's Lagrangian (21.4.2) for the moneylender, along one endowment path:
* (21.4.3), Abel's partial summation `Σₜ βᵗ αₜ Σⱼ βʲ u(c_{t+j}) = Σₜ βᵗ μₜ u(cₜ)` with the
  cumulative multipliers (21.4.4) `μₜ = μ_{t−1} + αₜ`, `μ_{−1} = 0`: for a finite horizon as an
  identity, for the infinite horizon from Miao's `lc_lagrangian_rewrite`;
* the transformed Lagrangian (21.4.5) for a finite horizon;
* the first-order condition (21.4.6a) `u'(cₜ) = 1/(μₜ + φ)` (Miao's `lc_lagrangian_foc`), and
  `−(μₜ + φ) = P'(w)` from (21.3.12);
* consumption is nondecreasing, constant when `αₜ = 0` and rising when `αₜ > 0`.
-/

namespace LS.IncentivesInsurance

open Finset Miao.RecursiveContracts

/-- LS, (21.4.4), p. 896: the cumulative multipliers `μₜ = μ_{t−1} + αₜ`, `μ_{−1} = 0`
(Miao's `lc_cumMult`, (22.10)). -/
theorem eq_21_4_4 (α : ℕ → ℝ) :
    lc_cumMult α 0 = 0 + α 0 ∧ ∀ t, lc_cumMult α (t + 1) = lc_cumMult α t + α (t + 1) :=
  eq_22_10 α

/-- LS, (21.4.3), p. 895, over a horizon `T`: Abel's partial summation
`Σ_{t<T} βᵗ αₜ Σ_{t ≤ s < T} β^{s−t} xₛ = Σ_{s<T} βˢ μₛ xₛ`. -/
theorem eq_21_4_3_finite (β : ℝ) (α x : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, α t * ∑ s ∈ Ico t T, β ^ s * x s =
      ∑ s ∈ range T, β ^ s * lc_cumMult α s * x s := by
  rw [lc_triangle_swap α (fun s => β ^ s * x s) T]
  exact sum_congr rfl fun s _ => by ring

/-- LS, (21.4.3), p. 895, infinite horizon: for bounded utilities `xₜ = u(cₜ)`, nonnegative
multipliers and bounded cumulative multipliers,
`Σₜ βᵗ αₜ Σⱼ βʲ x_{t+j} = Σₜ βᵗ μₜ xₜ` (Miao's `lc_lagrangian_rewrite`). -/
theorem eq_21_4_3 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x : ℕ → ℝ} {M : ℝ}
    (hx : ∀ t, |x t| ≤ M) (α : ℕ → ℝ) (hα : ∀ t, 0 ≤ α t) {K : ℝ}
    (hK : ∀ t, lc_cumMult α t ≤ K) :
    ∑' t, β ^ t * α t * lc_detValue β x t = ∑' s, β ^ s * lc_cumMult α s * x s :=
  lc_lagrangian_rewrite hβ0 hβ1 hx α hα hK

/-- LS, (21.4.2) and (21.4.5), pp. 895–896, over a horizon `T` along an endowment path, with
`Kₜ = u(yₜ) + βv_aut` and `xₜ = u(cₜ)`: the Lagrangian
`Σₜ βᵗ {(yₜ − cₜ) + αₜ [Σ_{s ≥ t} β^{s−t} xₛ − Kₜ]} + φ [Σₜ βᵗ xₜ − v]` equals
`Σₜ βᵗ {(yₜ − cₜ) + (μₜ + φ) xₜ − (μₜ − μ_{t−1}) Kₜ} − φv`. -/
theorem eq_21_4_5 (β φ v : ℝ) (α y c x K : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, β ^ t * ((y t - c t) +
        α t * (∑ s ∈ Ico t T, β ^ (s - t) * x s - K t)) +
      φ * (∑ t ∈ range T, β ^ t * x t - v) =
    ∑ t ∈ range T, β ^ t * ((y t - c t) + (lc_cumMult α t + φ) * x t - α t * K t) - φ * v := by
  have hshift : ∀ t ∈ range T, β ^ t * (α t * ∑ s ∈ Ico t T, β ^ (s - t) * x s) =
      α t * ∑ s ∈ Ico t T, β ^ s * x s := by
    intro t _
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hts : t ≤ s := (mem_Ico.mp hs).1
    rw [show β ^ s = β ^ t * β ^ (s - t) by rw [← pow_add, Nat.add_sub_cancel' hts]]
    ring
  have h1 : ∑ t ∈ range T, β ^ t * ((y t - c t) +
      α t * (∑ s ∈ Ico t T, β ^ (s - t) * x s - K t)) =
      ∑ t ∈ range T, β ^ t * ((y t - c t) - α t * K t) +
        ∑ t ∈ range T, α t * ∑ s ∈ Ico t T, β ^ s * x s := by
    rw [← sum_congr rfl hshift, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [h1, eq_21_4_3_finite, mul_sub, mul_sum]
  have h2 : ∑ t ∈ range T, β ^ t * ((y t - c t) + (lc_cumMult α t + φ) * x t - α t * K t) =
      ∑ t ∈ range T, β ^ t * ((y t - c t) - α t * K t) +
        ∑ t ∈ range T, β ^ t * lc_cumMult α t * x t + ∑ t ∈ range T, φ * (β ^ t * x t) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [h2]
  ring

/-- LS, (21.4.6a), p. 896: the derivative of `(y − c) + (μₜ + φ) u(c)` in `c` is
`−1 + (μₜ + φ) u'(c)`, so the first-order condition is `u'(cₜ) = 1/(μₜ + φ)`
(Miao's `lc_lagrangian_foc`). -/
theorem eq_21_4_6a {u : ℝ → ℝ} {c du : ℝ} (hu : HasDerivAt u du c) (y m : ℝ) (hm : m ≠ 0) :
    HasDerivAt (fun c' => y - c' + m * u c') (-1 + m * du) c ∧
      (-1 + m * du = 0 ↔ du = 1 / m) :=
  lc_lagrangian_foc hu y m hm

/-- LS, p. 896: "`−(μₜ + φ)` equals `P'(w)`": (21.4.6a) together with (21.3.12)
`u'(c) = −P'(w)⁻¹` gives `P'(w) = −(μₜ + φ)`. -/
theorem lg_multiplier_eq_deriv {du dPw m : ℝ} (hm : m ≠ 0) (h6 : du = 1 / m)
    (h12 : du = -dPw⁻¹) : dPw = -m := by
  rw [h6] at h12
  have hd : dPw ≠ 0 := by
    rintro rfl
    rw [inv_zero, neg_zero, one_div] at h12
    exact hm (inv_eq_zero.mp h12)
  field_simp at h12
  linarith

/-- LS, pp. 896–897: since `αₜ ≥ 0`, `μₜ` is nondecreasing; with `u'(cₜ) = 1/(μₜ + φ)` and `u'`
strictly decreasing, consumption is nondecreasing, constant when `αₜ = 0` (the participation
constraint is slack) and strictly rising when `αₜ > 0`. -/
theorem lg_consumption_path {α c : ℕ → ℝ} {φ : ℝ} {du : ℝ → ℝ} {D : Set ℝ}
    (hdu : StrictAntiOn du D) (hcD : ∀ t, c t ∈ D) (hα : ∀ t, 0 ≤ α t) (hφ : 0 < φ)
    (hfoc : ∀ t, du (c t) = 1 / (lc_cumMult α t + φ)) (t : ℕ) :
    c t ≤ c (t + 1) ∧ (α (t + 1) = 0 → c (t + 1) = c t) ∧
      (0 < α (t + 1) → c t < c (t + 1)) := by
  have hμ : ∀ s, 0 ≤ lc_cumMult α s := fun s => sum_nonneg fun i _ => hα i
  have hstep := (eq_22_10 α).2 t
  have hpos : ∀ s, 0 < lc_cumMult α s + φ := fun s => by linarith [hμ s]
  have key : ∀ {a b : ℝ}, 0 < a → a < b → 1 / b < 1 / a := fun ha hab =>
    one_div_lt_one_div_of_lt ha hab
  have hlt : 0 < α (t + 1) → c t < c (t + 1) := by
    intro h
    have h1 := key (hpos t) (show lc_cumMult α t + φ < lc_cumMult α (t + 1) + φ by
      rw [hstep]; linarith)
    rw [← hfoc, ← hfoc] at h1
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h' | h'
    · exact absurd (hdu (hcD _) (hcD _) h') (not_lt.mpr h1.le)
    · rw [h'] at h1; exact lt_irrefl _ h1
  have heq : α (t + 1) = 0 → c (t + 1) = c t := by
    intro h
    have : du (c (t + 1)) = du (c t) := by rw [hfoc, hfoc, hstep, h, add_zero]
    exact hdu.injOn (hcD _) (hcD _) this
  refine ⟨?_, heq, hlt⟩
  rcases (hα (t + 1)).lt_or_eq with h | h
  · exact (hlt h).le
  · exact (heq h.symm).ge

end LS.IncentivesInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Insurance with asymmetric information (LS §21.5)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.5, pp. 897–908.

The Thomas–Worrall (1990) model of §21.5 is Miao's §22.3 model `Miao.RecursiveContracts.HIModel`
(LS's transfer `bₛ` is Miao's `cᵢ`; the incomes are `θ`). The restatements here are in LS's
numbering; the substantial proofs are Miao's:
* (21.5.1)–(21.5.5): the Bellman equation has a unique bounded solution, decreasing
  (`eq_21_5_1`, from `proposition_22_3_1`), which satisfies the bounds (21.5.6) (`eq_21_5_6`);
* §21.5.1 monotonicity `b_{s−1} ≥ bₛ`, `w_{s−1} ≤ wₛ`; §21.5.2 local constraints suffice;
* §21.5.3 the Proposition: `P` is concave under Condition A (`ai_proposition_concave`);
* §21.5.4 the local downward constraints can be taken binding (`hi_proposition_22_3_2_concave`),
  §21.5.5 coinsurance (`ai_coinsurance`), §21.5.8 `w₁ < v < w_S` (`lemma_22_3_3`), §21.5.9
  immiseration (`proposition_22_3_4`, instance `hi_poverty_example`).

New here:
* (21.5.14) from (21.5.12)–(21.5.13) by telescoping the multipliers (`eq_21_5_14`);
* §21.5.7: with all `μₛ = 0`, (21.5.11)–(21.5.12) give (21.3.12) (`ai_no_ic_binding`);
* the limits of `P'` at the ends of the domain (p. 899): `P'(v) → 0` as `v → −∞` when `P` is
  bounded there (Ljungqvist and Sargent's domain `u : (a, ∞) → ℝ`), and `P'(v) → −∞` as
  `v ↑ v_max` when `P → −∞` there, for concave differentiable `P` (`ai_deriv_tendsto_atBot`,
  `ai_deriv_tendsto_vmax`; instance `ai_deriv_tendsto_atBot_instance`);
* footnote 8: the Taylor expansion gives `P(w̄) + ½ε²P''(w̄)`, not the printed
  `P(w̄) + ε²P''(w̄)` (`ai_footnote_8`, `ai_footnote_8_printed_false`); the main text's spreading
  cost `−0.5ε²P''(w̄)` is right.
-/

namespace LS.IncentivesInsurance

open Finset Filter Topology Miao.RecursiveContracts

/-- LS, (21.5.1)–(21.5.5), p. 898: the Bellman equation has a solution `P` within the bounds
(21.5.6), unique there, and `P` is decreasing (Miao, Proposition 22.3.1). -/
theorem eq_21_5_1 (M : HIModel) :
    ∃ P : ℝ → ℝ, hi_InF M P ∧ (∀ v < hi_vmax M, hi_T M P v = P v) ∧
      (∀ Q : ℝ → ℝ, hi_InF M Q → (∀ v < hi_vmax M, hi_T M Q v = Q v) →
        ∀ v < hi_vmax M, Q v = P v) ∧ AntitoneOn P (Set.Iio (hi_vmax M)) :=
  proposition_22_3_1 M

/-- LS, (21.5.6), p. 899: `−b̄(v)/(1 − β) ≤ P(v) ≤ Σₛ Πₛ [yₛ − c̄(v)]/(1 − β)` for the value
function `P = hi_P M`. -/
theorem eq_21_5_6 (M : HIModel) : hi_InF M (hi_P M) := hi_P_InF M

/-- LS, §21.5.1, p. 900: incentive compatibility implies `b_{s−1} ≥ bₛ` and `w_{s−1} ≤ wₛ`. -/
theorem ai_monotone (M : HIModel) (b w : Fin (M.N + 1) → ℝ) (h : hi_IC M b w) :
    Antitone b ∧ Monotone w := lemma_22_3_1 M b w h

/-- LS, §21.5.2, p. 901: the local downward and upward constraints imply all constraints. -/
theorem ai_local_enough (M : HIModel) (b w : Fin (M.N + 1) → ℝ) (h : hi_LocalIC M b w) :
    hi_IC M b w := lemma_22_3_2 M b w h

/-- LS, §21.5.3, Proposition, p. 901: under Condition A (and Thomas and Worrall's assumptions on
`u`), the value function is concave. -/
theorem ai_proposition_concave (M : HIModel) {u' u'' : ℝ → ℝ}
    (hu : assumption_22_3_1 M.u u' u'') : ConcaveOn ℝ (Set.Iio (hi_vmax M)) (hi_P M) :=
  proposition_22_3_1_concave M hu

/-- LS, §21.5.5, (21.5.9)–(21.5.10), p. 903: coinsurance — the household's utility rises strictly
and the planner's profit weakly with the income realisation, at an optimal contract, under the
Assumption that `P` is strictly concave. -/
theorem ai_coinsurance (M : HIModel) {f : ℝ → ℝ} (hf : assumption_22_3_2 M f) {v : ℝ}
    {b w : Fin (M.N + 1) → ℝ} (hopt : hi_Optimal M f v b w) (i : Fin M.N) :
    M.u (M.θ i.castSucc + b i.castSucc) + M.β * w i.castSucc <
        M.u (M.θ i.succ + b i.succ) + M.β * w i.succ ∧
      -b i.castSucc + M.β * f (w i.castSucc) ≤ -b i.succ + M.β * f (w i.succ) :=
  proposition_22_3_3 M hf hopt i

/-- Telescoping: `Σ_{s=1}^{S} (μ_{s+1} − μₛ) = μ_{S+1} − μ₁`. -/
theorem ai_telescope (μ : ℕ → ℝ) (S : ℕ) :
    ∑ s ∈ Ioc 0 S, (μ (s + 1) - μ s) = μ (S + 1) - μ 1 := by
  induction S with
  | zero => simp
  | succ S ih => rw [sum_Ioc_succ_top (Nat.zero_le S), ih]; ring

/-- LS, (21.5.14), p. 904: summing (21.5.12) `Πₛ [P'(wₛ) + λ] = μ_{s+1} − μₛ` over `s` with
`μ₁ = μ_{S+1} = 0`, and using the envelope condition (21.5.13) `P'(v) = −λ`, gives
`Σₛ Πₛ P'(wₛ) = P'(v)`: `P'` is a martingale. -/
theorem eq_21_5_14 {p dPw μ : ℕ → ℝ} {S : ℕ} {lam dPv : ℝ} (hsum : ∑ s ∈ Ioc 0 S, p s = 1)
    (h12 : ∀ s ∈ Ioc 0 S, p s * (dPw s + lam) = μ (s + 1) - μ s) (h1 : μ 1 = 0)
    (hS : μ (S + 1) = 0) (h13 : dPv = -lam) : ∑ s ∈ Ioc 0 S, p s * dPw s = dPv := by
  have h := sum_congr rfl h12
  rw [ai_telescope, h1, hS, sub_zero] at h
  simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul] at h
  linarith

/-- LS, §21.5.7, p. 905: if the incentive constraints do not bind (`μₛ = μ_{s+1} = 0`), the
first-order conditions (21.5.11)–(21.5.12) give (21.3.12): `u'(yₛ + bₛ) = −P'(wₛ)⁻¹`. -/
theorem ai_no_ic_binding {ps lam du dPw : ℝ} (hps : 0 < ps)
    (h11 : ps * (1 - lam * du) = 0 * du - 0 * du) (h12 : ps * (dPw + lam) = 0 - 0) :
    du = -dPw⁻¹ := by
  have hl : lam * du = 1 := by
    have : ps * (1 - lam * du) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hw : dPw = -lam := by
    have : ps * (dPw + lam) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hlam : lam ≠ 0 := by rintro rfl; simp at hl
  rw [hw, inv_neg, neg_neg]
  field_simp
  linarith

/-- The mean value theorem in the form used below. -/
theorem ai_mvt {P dP : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt P (dP x) x) :
    ∃ ξ ∈ Set.Ioo a b, P b - P a = dP ξ * (b - a) := by
  have hc : ContinuousOn P (Set.Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope P dP hab hc fun x hx =>
    hd x (Set.Ioo_subset_Icc_self hx)
  refine ⟨ξ, hξ, ?_⟩
  rw [h]
  field_simp [(sub_pos.mpr hab).ne']

/-- LS, p. 899: "`lim_{v→−∞} P'(v) = 0`". If `P` is differentiable with `P'` decreasing (`P`
concave) and `P` is bounded on `(−∞, v₀]` — as in Ljungqvist and Sargent's setting, where
`u : (a, ∞) → ℝ` and the bounds (21.5.6) stay finite as `v → −∞` — then `P'(v) → 0`. -/
theorem ai_deriv_tendsto_atBot {P dP : ℝ → ℝ} {v₀ B : ℝ}
    (hd : ∀ x ≤ v₀, HasDerivAt P (dP x) x) (hanti : AntitoneOn dP (Set.Iic v₀))
    (hB : ∀ x ≤ v₀, |P x| ≤ B) : Tendsto dP atBot (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB v₀ le_rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set L := 2 * B / ε + 1 with hL
  have hLpos : 0 < L := by positivity
  have hεL : 2 * B < ε * L := by rw [hL]; field_simp; linarith
  -- upper bound everywhere on `(−∞, v₀]`
  have hup : ∀ v ≤ v₀, dP v < ε := by
    intro v hv
    by_contra hge
    push Not at hge
    obtain ⟨ξ, hξ, h⟩ := ai_mvt (show v - L < v by linarith) fun x hx => hd x (hx.2.trans hv)
    have hξd : ε ≤ dP ξ := hge.trans (hanti (show ξ ∈ Set.Iic v₀ from hξ.2.le.trans hv)
      (show v ∈ Set.Iic v₀ from hv) hξ.2.le)
    have h1 := hB v hv
    have h2 := hB (v - L) (by linarith)
    rw [abs_le] at h1 h2
    have : ε * L ≤ dP ξ * (v - (v - L)) := by
      rw [show v - (v - L) = L by ring]; exact mul_le_mul_of_nonneg_right hξd hLpos.le
    linarith
  -- lower bound below `v₀ − L`
  have hlow : -ε < dP (v₀ - L) := by
    by_contra hle
    push Not at hle
    obtain ⟨ξ, hξ, h⟩ := ai_mvt (show v₀ - L < v₀ by linarith) fun x hx => hd x hx.2
    have hξd : dP ξ ≤ -ε := (hanti (show v₀ - L ∈ Set.Iic v₀ by simp [hLpos.le])
      (show ξ ∈ Set.Iic v₀ from hξ.2.le) hξ.1.le).trans hle
    have h1 := hB v₀ le_rfl
    have h2 := hB (v₀ - L) (by linarith)
    rw [abs_le] at h1 h2
    have : dP ξ * (v₀ - (v₀ - L)) ≤ -ε * L := by
      rw [show v₀ - (v₀ - L) = L by ring]; exact mul_le_mul_of_nonneg_right hξd hLpos.le
    linarith
  rw [eventually_atBot]
  refine ⟨v₀ - L, fun v hv => ?_⟩
  have hv0 : v ≤ v₀ := by linarith
  have h1 := hup v hv0
  have h2 : dP (v₀ - L) ≤ dP v := hanti (show v ∈ Set.Iic v₀ from hv0)
    (show v₀ - L ∈ Set.Iic v₀ by simp [hLpos.le]) hv
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith, h1⟩

/-- LS, p. 899: "`lim_{v→v_max} P'(v) = −∞`". If `P` is differentiable on `[v₀, v_max)` with `P'`
decreasing (`P` concave) and `P(v) → −∞` as `v ↑ v_max` (which follows from the upper bound in
(21.5.6)), then `P'(v) → −∞`. -/
theorem ai_deriv_tendsto_vmax {P dP : ℝ → ℝ} {v₀ vmax : ℝ} (hv₀ : v₀ < vmax)
    (hd : ∀ x ∈ Set.Ico v₀ vmax, HasDerivAt P (dP x) x)
    (hanti : AntitoneOn dP (Set.Ico v₀ vmax)) (hP : Tendsto P (𝓝[<] vmax) atBot) :
    Tendsto dP (𝓝[<] vmax) atBot := by
  rw [tendsto_atBot]
  intro m
  set K := max (-m) 0 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKm : -K ≤ m := by have := le_max_left (-m) 0; linarith
  have hI : ∀ᶠ x in 𝓝[<] vmax, x ∈ Set.Ioo v₀ vmax := Ioo_mem_nhdsLT hv₀
  have hev : ∀ᶠ x in 𝓝[<] vmax, x ∈ Set.Ioo v₀ vmax ∧ P x < P v₀ - K * (vmax - v₀) :=
    hI.and (((tendsto_atBot.mp hP) (P v₀ - K * (vmax - v₀) - 1)).mono
      fun x hx => by linarith)
  obtain ⟨v₁, ⟨hv₁0, hv₁1⟩, hPv₁⟩ := hev.exists
  obtain ⟨ξ, hξ, h⟩ := ai_mvt hv₁0 fun x hx => hd x ⟨hx.1, hx.2.trans_lt hv₁1⟩
  have hdpos : 0 < v₁ - v₀ := by linarith
  have hξK : dP ξ < -K := by
    have h1 : dP ξ * (v₁ - v₀) < -K * (vmax - v₀) := by linarith
    have h2 : -K * (vmax - v₀) ≤ -K * (v₁ - v₀) := by nlinarith
    nlinarith
  have hξv : ξ < vmax := hξ.2.trans hv₁1
  filter_upwards [Ioo_mem_nhdsLT hξv] with x hx
  have : dP x ≤ dP ξ := hanti ⟨hξ.1.le, hξv⟩ ⟨(hξ.1.trans hx.1).le, hx.2⟩ hx.1.le
  linarith

/-- An instance of `ai_deriv_tendsto_atBot`: `P(v) = −eᵛ` (concave, decreasing, bounded on
`(−∞, 0]`) has `P'(v) = −eᵛ → 0`. -/
theorem ai_deriv_tendsto_atBot_instance :
    Tendsto (fun x => -Real.exp x) atBot (𝓝 0) :=
  ai_deriv_tendsto_atBot (P := fun x => -Real.exp x) (v₀ := 0) (B := 1)
    (fun x _ => (Real.hasDerivAt_exp x).neg)
    (fun a _ b _ hab => neg_le_neg (Real.exp_le_exp.mpr hab))
    (fun x hx => by
      rw [abs_neg, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_one_iff.mpr hx)

/-- LS, footnote 8, p. 907: the second-order Taylor expansion of `Σₛ ½ P(wₛ)` with
`w₁ = w̄ − ε`, `w₂ = w̄ + ε` is `P(w̄) + ½ε²P''(w̄)`; the cost of spreading is `−0.5ε²P''(w̄)` as
in the main text. -/
theorem ai_footnote_8 (P0 P1 P2 wbar ε : ℝ) :
    1 / 2 * (P0 + ((wbar - ε) - wbar) * P1 + ((wbar - ε) - wbar) ^ 2 / 2 * P2) +
        1 / 2 * (P0 + ((wbar + ε) - wbar) * P1 + ((wbar + ε) - wbar) ^ 2 / 2 * P2) =
      P0 + 1 / 2 * ε ^ 2 * P2 ∧
    P0 - (P0 + 1 / 2 * ε ^ 2 * P2) = -0.5 * ε ^ 2 * P2 := by
  constructor <;> ring

/-- LS, footnote 8, p. 907: the printed value `P(w̄) + ε²P''(w̄)` of the expansion is wrong
(it misses the factor `½`): with `P = P' = 0`, `P'' = 1`, `ε = 1` the expansion is `½`, not `1`. -/
theorem ai_footnote_8_printed_false :
    ∃ P0 P1 P2 wbar ε : ℝ,
      1 / 2 * (P0 + ((wbar - ε) - wbar) * P1 + ((wbar - ε) - wbar) ^ 2 / 2 * P2) +
        1 / 2 * (P0 + ((wbar + ε) - wbar) * P1 + ((wbar + ε) - wbar) ^ 2 / 2 * P2) ≠
      P0 + ε ^ 2 * P2 :=
  ⟨0, 0, 1, 0, 1, by norm_num⟩

end LS.IncentivesInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Insurance with unobservable storage: general horizon (LS §21.6.1–§21.6.3, §21.6.6)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.6, pp. 909–921.

Histories are a finite type `H` of complete histories `h_T` with probabilities `pw h ≥ 0`; a
date-`t` object is a function on `H` that is *adapted*: it agrees on histories that agree up to
`t` (the relation `ag t`). Sums over `t`-histories `h_t` weighted by `π(h_t)` are sums over complete
histories of adapted functions. Dates are `t = 1, …, T` (`Finset.Ioc 0 T`), and `k₀ = K₀ = 0`.

* (21.6.1)–(21.6.2) feasibility, (21.6.3) `Γ`, (21.6.4) incentive compatibility, with reporting
  strategies `rep : H → H` (the reported history) and storage strategies `k̂`;
* **Proposition 1**: an incentive-feasible allocation `(c, k, b, K)` can be replaced by the
  incentive-feasible allocation `(c, 0, bᵒ, Kᵒ)` of (21.6.5)–(21.6.6), with
  `Γ(y, 0; bᵒ) = Γ(y, k; b)` (`proposition_21_6_1`);
* the planner's balance `K*_t = −Σ_h π(h) Σ_{j ≤ t} R^{t−j} b*ⱼ(h)` makes (21.6.1) hold with
  equality and `K*_T = 0` when transfers have zero present value (`hs_Kstar_spec`); the printed
  exponent `R^{t−1}` is wrong (`hs_Kstar_printed_false`);
* the efficient allocation of Proposition 2 is incentive compatible with respect to all
  reporting and storage strategies, for every horizon `T` (`hs_cstar_IC`): with transfers
  `b* = c* − y` of zero present value, every deviation yields a consumption plan that satisfies
  the budget of (P2), so it cannot beat `c*`;
* the decentralisation (21.6.14)–(21.6.16): `a_T = 0` and the bond market clears
  (`eq_21_6_16`).
-/

namespace LS.IncentivesInsurance

open Finset

variable {H : Type*} [Fintype H]

/-- A date-indexed function on complete histories is adapted to the information `ag`. -/
def hs_adapted (ag : ℕ → H → H → Prop) (f : ℕ → H → ℝ) : Prop :=
  ∀ t h h', ag t h h' → f t h = f t h'

/-- LS, p. 911: the strategy set `Ω_T`: storage `k̂ ≥ 0`, `k̂₀ = 0`, adapted, and a reporting
strategy `rep` (the reported history) that only uses information available at each date. -/
def hs_Omega (ag : ℕ → H → H → Prop) (rep : H → H) (kh : ℕ → H → ℝ) : Prop :=
  (∀ t h, 0 ≤ kh t h) ∧ (∀ h, kh 0 h = 0) ∧ hs_adapted ag kh ∧
    ∀ t h h', ag t h h' → ag t (rep h) (rep h')

/-- LS, (21.6.3), p. 911: `Γ(ŷ, k̂; b) = Σₜ β^{t−1} Σ_h π(h) u(yₜ(h) + R k̂_{t−1}(h) + bₜ(ĥ(h)) −
k̂ₜ(h))`. -/
def hs_Gamma (pw : H → ℝ) (β R : ℝ) (u : ℝ → ℝ) (y b : ℕ → H → ℝ) (T : ℕ) (rep : H → H)
    (kh : ℕ → H → ℝ) : ℝ :=
  ∑ t ∈ Ioc 0 T, β ^ (t - 1) * ∑ h, pw h * u (y t h + R * kh (t - 1) h + b t (rep h) - kh t h)

/-- LS, (21.6.4), p. 911: incentive compatibility: truth telling with storage `k` is optimal. -/
def hs_IC (ag : ℕ → H → H → Prop) (pw : H → ℝ) (β R : ℝ) (u : ℝ → ℝ) (y b : ℕ → H → ℝ)
    (T : ℕ) (k : ℕ → H → ℝ) : Prop :=
  hs_Omega ag id k ∧ ∀ rep kh, hs_Omega ag rep kh →
    hs_Gamma pw β R u y b T rep kh ≤ hs_Gamma pw β R u y b T id k

/-- LS, (21.6.1)–(21.6.2), p. 910: physical feasibility of `(c, k, b, K)`. -/
def hs_feasible (pw : H → ℝ) (R : ℝ) (y c k b : ℕ → H → ℝ) (K : ℕ → ℝ) (T : ℕ) : Prop :=
  (∀ t ∈ Ioc 0 T, K t + ∑ h, pw h * b t h ≤ R * K (t - 1)) ∧
    (∀ t ∈ Ioc 0 T, ∀ h, c t h + k t h ≤ y t h + R * k (t - 1) h + b t h) ∧
    (∀ t h, 0 ≤ k t h) ∧ 0 ≤ K T ∧ K 0 = 0 ∧ ∀ h, k 0 h = 0

/-- LS, (21.6.5), p. 911: `bᵒₜ(h) = bₜ(h) − kₜ(h) + R k_{t−1}(h)`. -/
def hs_bo (R : ℝ) (k b : ℕ → H → ℝ) (t : ℕ) (h : H) : ℝ := b t h - k t h + R * k (t - 1) h

/-- LS, (21.6.6), p. 911: `Kᵒₜ = Σ_h π(h) kₜ(h) + Kₜ`. -/
def hs_Ko (pw : H → ℝ) (k : ℕ → H → ℝ) (K : ℕ → ℝ) (t : ℕ) : ℝ := ∑ h, pw h * k t h + K t

/-- LS, p. 911, Proposition 1: given an incentive-feasible allocation `(c, k, b, K)`, the
allocation `(c, 0, bᵒ, Kᵒ)` is incentive feasible, and `Γ(y, 0; bᵒ) = Γ(y, k; b)`. -/
theorem proposition_21_6_1 {ag : ℕ → H → H → Prop} {pw : H → ℝ} {β R : ℝ} {u : ℝ → ℝ}
    {y c k b : ℕ → H → ℝ} {K : ℕ → ℝ} {T : ℕ} (hpw : ∀ h, 0 ≤ pw h)
    (hfeas : hs_feasible pw R y c k b K T) (hIC : hs_IC ag pw β R u y b T k) :
    hs_feasible pw R y c (fun _ _ => 0) (hs_bo R k b) (hs_Ko pw k K) T ∧
      hs_IC ag pw β R u y (hs_bo R k b) T (fun _ _ => 0) ∧
      hs_Gamma pw β R u y (hs_bo R k b) T id (fun _ _ => 0) = hs_Gamma pw β R u y b T id k := by
  obtain ⟨h1, h2, hk, hKT, hK0, hk0⟩ := hfeas
  obtain ⟨⟨_, _, hkad, _⟩, hICb⟩ := hIC
  -- the key identity: `Γ(rep, k̂; bᵒ) = Γ(rep, k*; b)` with `k* = k̂ + k ∘ rep`
  have key : ∀ rep kh, hs_Gamma pw β R u y (hs_bo R k b) T rep kh =
      hs_Gamma pw β R u y b T rep (fun t h => kh t h + k t (rep h)) := by
    intro rep kh
    unfold hs_Gamma hs_bo
    exact sum_congr rfl fun t _ => congrArg _ (sum_congr rfl fun h _ => by ring_nf)
  refine ⟨⟨fun t ht => ?_, fun t ht h => ?_, fun _ _ => le_rfl, ?_, ?_, fun _ => rfl⟩,
    ⟨⟨fun _ _ => le_rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ h => h⟩, fun rep kh hΩ => ?_⟩,
    ?_⟩
  · have := h1 t ht
    unfold hs_Ko hs_bo
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum]
    have e : ∑ i, pw i * (R * k (t - 1) i) = ∑ i, R * (pw i * k (t - 1) i) :=
      sum_congr rfl fun i _ => by ring
    rw [e]
    linarith
  · have := h2 t ht h
    unfold hs_bo
    linarith
  · unfold hs_Ko
    exact add_nonneg (sum_nonneg fun h _ => mul_nonneg (hpw h) (hk T h)) hKT
  · unfold hs_Ko
    simp [hk0, hK0]
  · obtain ⟨hkh0, hkh00, hkhad, hrep⟩ := hΩ
    rw [key rep kh, key id (fun _ _ => 0)]
    have hΩ' : hs_Omega ag rep (fun t h => kh t h + k t (rep h)) :=
      ⟨fun t h => add_nonneg (hkh0 t h) (hk t _), fun h => by simp [hkh00, hk0],
        fun t h h' hh => by
          simp only
          rw [hkhad t h h' hh, hkad t _ _ (hrep t h h' hh)], hrep⟩
    have := hICb rep _ hΩ'
    simpa using this
  · rw [key id (fun _ _ => 0)]
    simp

/-- LS, p. 918, corrected: the planner's balance `K*ₜ = −Σ_h π(h) Σ_{j ≤ t} R^{t−j} b*ⱼ(h)`. -/
def hs_Kstar (pw : H → ℝ) (R : ℝ) (b : ℕ → H → ℝ) (t : ℕ) : ℝ :=
  -∑ h, pw h * ∑ j ∈ Ioc 0 t, R ^ (t - j) * b j h

/-- LS, p. 918: `K*` satisfies the planner's budget (21.6.1) with equality, `K*₀ = 0`, and, when
every history's transfers have zero present value `Σⱼ R^{T−j} b*ⱼ(h) = 0` ((21.6.9) times
`R^{T−1}`), solvency holds with `K*_T = 0`. -/
theorem hs_Kstar_spec (pw : H → ℝ) (R : ℝ) (b : ℕ → H → ℝ) (T : ℕ) :
    hs_Kstar pw R b 0 = 0 ∧
      (∀ t, hs_Kstar pw R b (t + 1) + ∑ h, pw h * b (t + 1) h = R * hs_Kstar pw R b t) ∧
      ((∀ h, ∑ j ∈ Ioc 0 T, R ^ (T - j) * b j h = 0) → hs_Kstar pw R b T = 0) := by
  refine ⟨by simp [hs_Kstar], fun t => ?_, fun h0 => by simp [hs_Kstar, h0]⟩
  unfold hs_Kstar
  have e : ∀ h, ∑ j ∈ Ioc 0 (t + 1), R ^ (t + 1 - j) * b j h =
      R * ∑ j ∈ Ioc 0 t, R ^ (t - j) * b j h + b (t + 1) h := by
    intro h
    rw [sum_Ioc_succ_top (Nat.zero_le t), Nat.sub_self, pow_zero, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [show t + 1 - j = t - j + 1 by have := (mem_Ioc.mp hj).2; omega, pow_succ]
    ring
  simp only [e, mul_add, sum_add_distrib, mul_sum]
  have e2 : ∀ h, pw h * (R * ∑ j ∈ Ioc 0 t, R ^ (t - j) * b j h) =
      R * (pw h * ∑ j ∈ Ioc 0 t, R ^ (t - j) * b j h) := fun h => by ring
  simp only [e2, ← mul_sum]
  ring

/-- LS, p. 918: the printed formula `K*ₜ = −Σ π(hₜ) Σ_{j ≤ t} R^{t−1} b*ⱼ` is wrong: with one
history, `R = 2`, `b*₁ = 1`, `b*₂ = −2` (zero present value), it gives `K₂ = 2`, so neither the
budget (21.6.1) at `t = 2` holds with equality (`K₂ + b₂ = 0 ≠ R K₁ = −2`) nor `K₂ = 0`, while
the corrected `K*` gives `K*₁ = −1`, `K*₂ = 0`. -/
theorem hs_Kstar_printed_false :
    let b : ℕ → ℝ := fun j => if j = 1 then 1 else -2
    let Kp : ℕ → ℝ := fun t => -∑ j ∈ Ioc 0 t, (2 : ℝ) ^ (t - 1) * b j
    let Kc : ℕ → ℝ := fun t => -∑ j ∈ Ioc 0 t, (2 : ℝ) ^ (t - j) * b j
    b 1 + b 2 / 2 = 0 ∧ Kp 2 + b 2 ≠ 2 * Kp 1 ∧ Kp 2 ≠ 0 ∧
      Kc 1 + b 1 = 2 * Kc 0 ∧ Kc 2 + b 2 = 2 * Kc 1 ∧ Kc 2 = 0 := by
  intro b Kp Kc
  simp only [b, Kp, Kc, show Ioc 0 2 = {1, 2} by decide, show Ioc 0 1 = {1} by decide,
    Ioc_self]
  norm_num

/-- Telescoping storage: `Σ_{t=1}^{T} R^{T−t} (k̂ₜ − R k̂_{t−1}) = k̂_T − R^T k̂₀`. -/
theorem hs_telescope (R : ℝ) (kh : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Ioc 0 T, R ^ (T - t) * (kh t - R * kh (t - 1)) = kh T - R ^ T * kh 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le T), Nat.sub_self, pow_zero, one_mul,
      Nat.add_sub_cancel]
    have e : ∑ t ∈ Ioc 0 T, R ^ (T + 1 - t) * (kh t - R * kh (t - 1)) =
        R * ∑ t ∈ Ioc 0 T, R ^ (T - t) * (kh t - R * kh (t - 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [show T + 1 - t = T - t + 1 by have := (mem_Ioc.mp ht).2; omega, pow_succ]
      ring
    rw [e, ih]
    ring

/-- The objective of (P1)/(P2): `Σₜ β^{t−1} Σ_h π(h) u(cₜ(h))`. -/
def hs_obj (pw : H → ℝ) (β : ℝ) (u : ℝ → ℝ) (c : ℕ → H → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Ioc 0 T, β ^ (t - 1) * ∑ h, pw h * u (c t h)

/-- LS, (P2), p. 913: `c` is adapted and satisfies every history's present-value budget
`Σₜ R^{T−t} [yₜ(h) − cₜ(h)] ≥ 0` (the book's `R^{1−t}` form times `R^{T−1}`). -/
def hs_P2feasible (ag : ℕ → H → H → Prop) (R : ℝ) (y c : ℕ → H → ℝ) (T : ℕ) : Prop :=
  hs_adapted ag c ∧ ∀ h, 0 ≤ ∑ t ∈ Ioc 0 T, R ^ (T - t) * (y t h - c t h)

/-- LS, p. 918 (and Proposition 2 for any horizon `T`): let `c*` solve (P2) and pay the transfers
`b* = c* − y`, which have zero present value for every history. Then `(c*, 0, b*)` is incentive
compatible with respect to the unrestricted strategy set: any reporting and storage strategy
produces a consumption plan that is feasible for (P2), so it yields at most `Γ(y, 0; b*)`. The
information structure is monotone (`ag (t + 1) ⊆ ag t`) and income is adapted. -/
theorem hs_cstar_IC {ag : ℕ → H → H → Prop} {pw : H → ℝ} {β R : ℝ} {u : ℝ → ℝ}
    {y c : ℕ → H → ℝ} {T : ℕ}
    (hag : ∀ t h h', ag (t + 1) h h' → ag t h h') (hy : hs_adapted ag y)
    (hc : hs_P2feasible ag R y c T)
    (hopt : ∀ c', hs_P2feasible ag R y c' T → hs_obj pw β u c' T ≤ hs_obj pw β u c T)
    (hpv : ∀ h, ∑ t ∈ Ioc 0 T, R ^ (T - t) * (y t h - c t h) = 0) :
    hs_IC ag pw β R u y (fun t h => c t h - y t h) T (fun _ _ => 0) := by
  refine ⟨⟨fun _ _ => le_rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ h => h⟩,
    fun rep kh hΩ => ?_⟩
  obtain ⟨hkh0, hkh00, hkhad, hrep⟩ := hΩ
  set c' : ℕ → H → ℝ := fun t h =>
    y t h + R * kh (t - 1) h + (c t (rep h) - y t (rep h)) - kh t h with hc'
  have hfeas : hs_P2feasible ag R y c' T := by
    refine ⟨fun t h h' hh => ?_, fun h => ?_⟩
    · have hprev : ag (t - 1) h h' := by
        rcases Nat.eq_zero_or_pos t with h0 | hpos
        · rw [h0] at hh ⊢; exact hh
        · exact hag (t - 1) h h' (by rw [Nat.sub_add_cancel hpos]; exact hh)
      simp only [hc', hy t h h' hh, hkhad t h h' hh, hkhad (t - 1) h h' hprev,
        hc.1 t _ _ (hrep t h h' hh), hy t _ _ (hrep t h h' hh)]
    · have e : ∑ t ∈ Ioc 0 T, R ^ (T - t) * (y t h - c' t h) =
          ∑ t ∈ Ioc 0 T, R ^ (T - t) * (kh t h - R * kh (t - 1) h) +
            ∑ t ∈ Ioc 0 T, R ^ (T - t) * (y t (rep h) - c t (rep h)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun t _ => by simp only [hc']; ring
      rw [e, hs_telescope R (fun t => kh t h) T, hpv (rep h), hkh00]
      simpa using hkh0 T h
  have h1 := hopt c' hfeas
  have hG : hs_Gamma pw β R u y (fun t h => c t h - y t h) T rep kh = hs_obj pw β u c' T := by
    unfold hs_Gamma hs_obj
    exact sum_congr rfl fun t _ => congrArg _ (sum_congr rfl fun h _ => by simp only [hc'])
  have hG0 : hs_Gamma pw β R u y (fun t h => c t h - y t h) T id (fun _ _ => 0) =
      hs_obj pw β u c T := by
    unfold hs_Gamma hs_obj
    exact sum_congr rfl fun t _ => congrArg _ (sum_congr rfl fun h _ => by
      simp only [id, mul_zero, add_zero, sub_zero, add_sub_cancel])
  rw [hG, hG0]
  exact h1

/-- LS, (21.6.16), p. 920: household bond holdings in the decentralisation,
`aₜ(h) = yₜ(h) − c*ₜ(h) − K*ₜ + R K*_{t−1} + R a_{t−1}(h)`, `a₀ = 0`, with storage `k^d_t = K*_t`
(21.6.15) and interest rate `rₜ = R − 1` (21.6.14). -/
def hs_bond (R : ℝ) (y c : ℕ → H → ℝ) (K : ℕ → ℝ) : ℕ → H → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun h => y (t + 1) h - c (t + 1) h - K (t + 1) + R * K t + R * hs_bond R y c K t h

/-- LS, pp. 920–921, (21.6.14)–(21.6.16): with `K₀ = K_T = 0` and zero present value of every
history's net transfers, households end with `a_T = 0`; if the planner's budget (21.6.1) holds
with equality at `b* = c* − y`, the bond market clears, `Σ_h π(h) aₜ(h) = 0` at every date. -/
theorem eq_21_6_16 {pw : H → ℝ} {R : ℝ} {y c : ℕ → H → ℝ} {K : ℕ → ℝ} {T : ℕ}
    (hpw1 : ∑ h, pw h = 1) (hK0 : K 0 = 0)
    (hKT : K T = 0) (hpv : ∀ h, ∑ t ∈ Ioc 0 T, R ^ (T - t) * (y t h - c t h) = 0)
    (hbud : ∀ t, K (t + 1) + ∑ h, pw h * (c (t + 1) h - y (t + 1) h) = R * K t) :
    (∀ h, hs_bond R y c K T h = 0) ∧ ∀ t, ∑ h, pw h * hs_bond R y c K t h = 0 := by
  have hcons : ∀ n h, hs_bond R y c K n h = ∑ t ∈ Ioc 0 n, R ^ (n - t) * (y t h - c t h) -
      K n + R ^ n * K 0 := by
    intro n h
    induction n with
    | zero => simp [hs_bond]
    | succ n ih =>
      have e : ∑ t ∈ Ioc 0 (n + 1), R ^ (n + 1 - t) * (y t h - c t h) =
          R * ∑ t ∈ Ioc 0 n, R ^ (n - t) * (y t h - c t h) + (y (n + 1) h - c (n + 1) h) := by
        rw [sum_Ioc_succ_top (Nat.zero_le n), Nat.sub_self, pow_zero, one_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun t ht => ?_
        rw [show n + 1 - t = n - t + 1 by have := (mem_Ioc.mp ht).2; omega, pow_succ]
        ring
      simp only [hs_bond]
      rw [ih, e, pow_succ]
      ring
  refine ⟨fun h => by rw [hcons, hpv, hKT, hK0]; ring, fun t => ?_⟩
  induction t with
  | zero => simp [hs_bond]
  | succ t ih =>
    simp only [hs_bond]
    have e : ∑ h, pw h * (y (t + 1) h - c (t + 1) h - K (t + 1) + R * K t +
        R * hs_bond R y c K t h) = -∑ h, pw h * (c (t + 1) h - y (t + 1) h) +
          (∑ h, pw h) * (R * K t - K (t + 1)) + R * ∑ h, pw h * hs_bond R y c K t h := by
      rw [sum_mul, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun h _ => by ring
    rw [e, ih, mul_zero, add_zero, hpw1, one_mul]
    linarith [hbud t]

end LS.IncentivesInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Unobservable storage: the two-period case (LS §21.6.3–§21.6.4)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.6.3–§21.6.4,
pp. 912–919. Income states are `1, …, S` (`Finset.Ioc 0 S`) with probabilities `p`; with
`T = 2`, consumption is `c₁(s)` and `c₂(s, j)`.

* (21.6.8)–(21.6.9) characterise (P2): for each first-period state, the Euler equation and the
  binding present-value budgets are sufficient for optimality with concave `u`, and the solution
  is unique with strictly concave `u` (`eq_21_6_8_9`, `hs_P2_unique`); summing over first-period
  states gives optimality in (P2) (`hs_P2_optimal`);
* (21.6.11)–(21.6.12) imply `δ > Rε` (`eq_21_6_12`), the higher implicit interest rate at which
  the household with income `yᵢ` is indifferent to the perturbation;
* the savings **Lemma** (p. 917): if `Z(m_a) = W(m_a)` and `m_b > m_a` then `Z(m_b) > W(m_b)`
  (`hs_lemma`). The proof here avoids the book's mean value theorem (which needs
  differentiable value functions and monotone policies): comparing the `Z`-maximiser at `m_a`
  and the `W`-maximiser at `m_b` with the strictly decreasing increments of `u` suffices.
-/

namespace LS.IncentivesInsurance

open Finset

/-- The second-period value `Σⱼ Πⱼ u(c₂ⱼ)`. -/
def hs_EU (p : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) (c₂ : ℕ → ℝ) : ℝ := ∑ j ∈ Ioc 0 S, p j * u (c₂ j)

/-- LS, (21.6.8)–(21.6.9), p. 913, for `T = 2` and first-period income `yₛ`: if
`u'(c₁) = βR Σⱼ Πⱼ u'(c₂ⱼ)` (21.6.8) and the budgets bind, `c₂ⱼ = yⱼ + R(yₛ − c₁)` (21.6.9),
then for concave `u` (supergradients `du₁`, `du₂ⱼ ≥ 0`) every plan satisfying the budgets
`c₂'ⱼ ≤ yⱼ + R(yₛ − c₁')` gives at most `u(c₁) + βΣⱼ Πⱼ u(c₂ⱼ)`. -/
theorem eq_21_6_8_9 {β R : ℝ} (hβ : 0 ≤ β) {p y : ℕ → ℝ} {u : ℝ → ℝ} {S : ℕ}
    (hp : ∀ j ∈ Ioc 0 S, 0 ≤ p j) {ys c₁ du₁ : ℝ} {c₂ du₂ : ℕ → ℝ}
    (hsup₁ : ∀ x, u x ≤ u c₁ + du₁ * (x - c₁))
    (hsup₂ : ∀ j ∈ Ioc 0 S, ∀ x, u x ≤ u (c₂ j) + du₂ j * (x - c₂ j))
    (hdu₂ : ∀ j ∈ Ioc 0 S, 0 ≤ du₂ j)
    (h8 : du₁ = β * R * ∑ j ∈ Ioc 0 S, p j * du₂ j)
    (h9 : ∀ j ∈ Ioc 0 S, c₂ j = y j + R * (ys - c₁))
    {c₁' : ℝ} {c₂' : ℕ → ℝ} (hb : ∀ j ∈ Ioc 0 S, c₂' j ≤ y j + R * (ys - c₁')) :
    u c₁' + β * hs_EU p u S c₂' ≤ u c₁ + β * hs_EU p u S c₂ := by
  have h2 : hs_EU p u S c₂' ≤ hs_EU p u S c₂ + ∑ j ∈ Ioc 0 S, p j * du₂ j * (-R * (c₁' - c₁)) := by
    unfold hs_EU
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have hx := hsup₂ j hj (c₂' j)
    have hd : c₂' j - c₂ j ≤ -R * (c₁' - c₁) := by
      have := hb j hj; rw [h9 j hj]; linarith
    have := mul_le_mul_of_nonneg_left hd (hdu₂ j hj)
    have := mul_le_mul_of_nonneg_left hx (hp j hj)
    nlinarith [mul_nonneg (hp j hj) (hdu₂ j hj)]
  have e : ∑ j ∈ Ioc 0 S, p j * du₂ j * (-R * (c₁' - c₁)) =
      -R * (c₁' - c₁) * ∑ j ∈ Ioc 0 S, p j * du₂ j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e] at h2
  have h1 := hsup₁ c₁'
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  have e2 : du₁ * (c₁' - c₁) + β * (-R * (c₁' - c₁) * ∑ j ∈ Ioc 0 S, p j * du₂ j) = 0 := by
    rw [h8]; ring
  linarith

/-- LS, p. 914: "the solution `c*` is unique": with strict supergradient inequalities (strictly
concave `u`), positive probabilities and `du₂ⱼ ≥ 0`, a budget-feasible plan that does as well
as the one satisfying (21.6.8)–(21.6.9) coincides with it. -/
theorem hs_P2_unique {β R : ℝ} (hβ : 0 < β) {p y : ℕ → ℝ} {u : ℝ → ℝ} {S : ℕ}
    (hp : ∀ j ∈ Ioc 0 S, 0 < p j) {ys c₁ du₁ : ℝ} {c₂ du₂ : ℕ → ℝ}
    (hsup₁ : ∀ x, x ≠ c₁ → u x < u c₁ + du₁ * (x - c₁))
    (hsup₂ : ∀ j ∈ Ioc 0 S, ∀ x, x ≠ c₂ j → u x < u (c₂ j) + du₂ j * (x - c₂ j))
    (hdu₂ : ∀ j ∈ Ioc 0 S, 0 ≤ du₂ j)
    (h8 : du₁ = β * R * ∑ j ∈ Ioc 0 S, p j * du₂ j)
    (h9 : ∀ j ∈ Ioc 0 S, c₂ j = y j + R * (ys - c₁))
    {c₁' : ℝ} {c₂' : ℕ → ℝ} (hb : ∀ j ∈ Ioc 0 S, c₂' j ≤ y j + R * (ys - c₁'))
    (heq : u c₁ + β * hs_EU p u S c₂ ≤ u c₁' + β * hs_EU p u S c₂') :
    c₁' = c₁ ∧ ∀ j ∈ Ioc 0 S, c₂' j = c₂ j := by
  have hle1 : ∀ x, u x ≤ u c₁ + du₁ * (x - c₁) := fun x => by
    rcases eq_or_ne x c₁ with h | h
    · rw [h]; simp
    · exact (hsup₁ x h).le
  have hle2 : ∀ j ∈ Ioc 0 S, ∀ x, u x ≤ u (c₂ j) + du₂ j * (x - c₂ j) := fun j hj x => by
    rcases eq_or_ne x (c₂ j) with h | h
    · rw [h]; simp
    · exact (hsup₂ j hj x h).le
  -- the per-state slack `gⱼ ≥ 0` must vanish
  set g : ℕ → ℝ := fun j => u (c₂ j) + du₂ j * (c₂' j - c₂ j) - u (c₂' j) with hg
  have hg0 : ∀ j ∈ Ioc 0 S, 0 ≤ g j := fun j hj => by
    simp only [hg]; linarith [hle2 j hj (c₂' j)]
  have hd : ∀ j ∈ Ioc 0 S, c₂' j - c₂ j ≤ -R * (c₁' - c₁) := fun j hj => by
    have := hb j hj; rw [h9 j hj]; linarith
  have hsum : hs_EU p u S c₂' = hs_EU p u S c₂ +
      ∑ j ∈ Ioc 0 S, p j * du₂ j * (c₂' j - c₂ j) - ∑ j ∈ Ioc 0 S, p j * g j := by
    unfold hs_EU
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [hg]; ring
  have hlin : ∑ j ∈ Ioc 0 S, p j * du₂ j * (c₂' j - c₂ j) ≤
      -R * (c₁' - c₁) * ∑ j ∈ Ioc 0 S, p j * du₂ j := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      have := mul_le_mul_of_nonneg_left (hd j hj) (mul_nonneg (hp j hj).le (hdu₂ j hj))
      linarith
  have hgs : 0 ≤ ∑ j ∈ Ioc 0 S, p j * g j :=
    sum_nonneg fun j hj => mul_nonneg (hp j hj).le (hg0 j hj)
  rw [hsum] at heq
  have hG : 0 ≤ β * ∑ j ∈ Ioc 0 S, p j * g j := mul_nonneg hβ.le hgs
  have hc1 : c₁' = c₁ := by
    by_contra hne
    have h1 := hsup₁ c₁' hne
    have h2 := mul_le_mul_of_nonneg_left hlin hβ.le
    have e2 : du₁ * (c₁' - c₁) + β * (-R * (c₁' - c₁) * ∑ j ∈ Ioc 0 S, p j * du₂ j) = 0 := by
      rw [h8]; ring
    linarith
  refine ⟨hc1, fun j hj => ?_⟩
  have hgz : ∑ j ∈ Ioc 0 S, p j * g j = 0 := by
    rw [hc1] at hlin heq
    simp only [sub_self, mul_zero, zero_mul] at hlin
    have h4 : β * ∑ j ∈ Ioc 0 S, p j * du₂ j * (c₂' j - c₂ j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ.le hlin
    have h5 : β * ∑ j ∈ Ioc 0 S, p j * g j ≤ 0 := by linarith
    exact le_antisymm (by nlinarith) hgs
  have hgj : p j * g j = 0 := (sum_eq_zero_iff_of_nonneg fun i hi =>
    mul_nonneg (hp i hi).le (hg0 i hi)).mp hgz j hj
  have hgj0 : g j = 0 := (mul_eq_zero.mp hgj).resolve_left (hp j hj).ne'
  by_contra hne
  have := hsup₂ j hj (c₂' j) hne
  simp only [hg] at hgj0
  linarith

/-- LS, (P2), p. 913, `T = 2`: summing over first-period states, a plan satisfying
(21.6.8)–(21.6.9) for every first-period state maximises `Σₛ Πₛ [u(c₁(s)) + βΣⱼ Πⱼ u(c₂(s, j))]`
over the plans that satisfy every history's budget. -/
theorem hs_P2_optimal {β R : ℝ} (hβ : 0 ≤ β) {p y : ℕ → ℝ} {u : ℝ → ℝ} {S : ℕ}
    (hp : ∀ j ∈ Ioc 0 S, 0 ≤ p j) {c₁ du₁ : ℕ → ℝ} {c₂ du₂ : ℕ → ℕ → ℝ}
    (hsup₁ : ∀ s ∈ Ioc 0 S, ∀ x, u x ≤ u (c₁ s) + du₁ s * (x - c₁ s))
    (hsup₂ : ∀ s ∈ Ioc 0 S, ∀ j ∈ Ioc 0 S, ∀ x, u x ≤ u (c₂ s j) + du₂ s j * (x - c₂ s j))
    (hdu₂ : ∀ s ∈ Ioc 0 S, ∀ j ∈ Ioc 0 S, 0 ≤ du₂ s j)
    (h8 : ∀ s ∈ Ioc 0 S, du₁ s = β * R * ∑ j ∈ Ioc 0 S, p j * du₂ s j)
    (h9 : ∀ s ∈ Ioc 0 S, ∀ j ∈ Ioc 0 S, c₂ s j = y j + R * (y s - c₁ s))
    {c₁' : ℕ → ℝ} {c₂' : ℕ → ℕ → ℝ}
    (hb : ∀ s ∈ Ioc 0 S, ∀ j ∈ Ioc 0 S, c₂' s j ≤ y j + R * (y s - c₁' s)) :
    ∑ s ∈ Ioc 0 S, p s * (u (c₁' s) + β * hs_EU p u S (c₂' s)) ≤
      ∑ s ∈ Ioc 0 S, p s * (u (c₁ s) + β * hs_EU p u S (c₂ s)) :=
  sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (eq_21_6_8_9 hβ hp (hsup₁ s hs)
    (hsup₂ s hs) (hdu₂ s hs) (h8 s hs) (h9 s hs) (hb s hs)) (hp s hs)

/-- LS, (21.6.11)–(21.6.12), p. 917: if raising first-period consumption by `ε > 0` and lowering
second-period consumption by `δ` leaves the household indifferent (21.6.11), and the household
does not want to store afterwards (21.6.12), then `δ > Rε`: the perturbation frees resources.
Here `u` has strict supergradients `du > 0` (strictly concave, increasing), `β, R > 0`. -/
theorem eq_21_6_12 {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) {p z : ℕ → ℝ} {u du : ℝ → ℝ} {S : ℕ}
    (hp : ∀ j ∈ Ioc 0 S, 0 ≤ p j) (hsup : ∀ a x, x ≠ a → u x < u a + du a * (x - a))
    (hdu : ∀ x, 0 < du x) {x ε δ : ℝ} (hε : 0 < ε)
    (h11 : u (x + ε) + β * ∑ s ∈ Ioc 0 S, p s * u (z s - δ) =
      u x + β * ∑ s ∈ Ioc 0 S, p s * u (z s))
    (h12 : β * R * ∑ s ∈ Ioc 0 S, p s * du (z s - δ) ≤ du (x + ε)) : R * ε < δ := by
  have hsupw : ∀ a x, u x ≤ u a + du a * (x - a) := fun a x => by
    rcases eq_or_ne x a with h | h
    · rw [h]; simp
    · exact (hsup a x h).le
  have hA : ε * du (x + ε) < u (x + ε) - u x := by
    have := hsup (x + ε) x (by linarith)
    linarith
  have hB : ∑ s ∈ Ioc 0 S, p s * u (z s) - ∑ s ∈ Ioc 0 S, p s * u (z s - δ) ≤
      δ * ∑ s ∈ Ioc 0 S, p s * du (z s - δ) := by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun s hs => by
      have := mul_le_mul_of_nonneg_left (hsupw (z s - δ) (z s)) (hp s hs)
      nlinarith
  have hD : 0 ≤ ∑ s ∈ Ioc 0 S, p s * du (z s - δ) :=
    sum_nonneg fun s hs => mul_nonneg (hp s hs) (hdu _).le
  have hεd := mul_pos hε (hdu (x + ε))
  have key : ε * du (x + ε) < β * (δ * ∑ s ∈ Ioc 0 S, p s * du (z s - δ)) := by
    have := mul_le_mul_of_nonneg_left hB hβ.le
    linarith
  have hδ : 0 < δ := by
    by_contra h
    push Not at h
    have : β * (δ * ∑ s ∈ Ioc 0 S, p s * du (z s - δ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ.le (mul_nonpos_of_nonpos_of_nonneg h hD)
    linarith
  have h12' : R * (β * (δ * ∑ s ∈ Ioc 0 S, p s * du (z s - δ))) ≤ δ * du (x + ε) := by
    have := mul_le_mul_of_nonneg_left h12 hδ.le
    nlinarith
  have : R * (ε * du (x + ε)) < δ * du (x + ε) := by nlinarith
  nlinarith [hdu (x + ε)]

/-- The savings problem `u(m − k) + βE u(y + Rk)` of the Lemma, p. 917. -/
def hs_Zobj (β R : ℝ) (p y : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) (m k : ℝ) : ℝ :=
  u (m - k) + β * ∑ s ∈ Ioc 0 S, p s * u (y s + R * k)

/-- The perturbed savings problem `u(m − k + ε) + βE u(y + Rk − δ)` of the Lemma, p. 917. -/
def hs_Wobj (β R : ℝ) (p y : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) (ε δ m k : ℝ) : ℝ :=
  u (m - k + ε) + β * ∑ s ∈ Ioc 0 S, p s * u (y s + R * k - δ)

/-- LS, p. 917, **Lemma**: let `ε > 0`, `δ > Rε`, `u` strictly increasing and strictly concave,
`Z(m) = max_{k ≥ 0} u(m − k) + βE u(y + Rk)` and
`W(m) = max_{k ≥ 0} u(m − k + ε) + βE u(y + Rk − δ)` (maxima attained). If `Z(m_a) = W(m_a)`
and `m_b > m_a`, then `Z(m_b) > W(m_b)`. (The proof uses only `δ > Rε`, not `ε > 0`.) -/
theorem hs_lemma {β R : ℝ} (hβ : 0 < β) {p y : ℕ → ℝ} {u : ℝ → ℝ} {S : ℕ}
    (hS : 1 ≤ S) (hp : ∀ j ∈ Ioc 0 S, 0 < p j) (hu : StrictMono u)
    (hconc : StrictConcaveOn ℝ Set.univ u) {ε δ : ℝ} (hδ : R * ε < δ)
    {ma mb za zb wb : ℝ} (hab : ma < mb)
    (hZa : IsGreatest {x | ∃ k, 0 ≤ k ∧ x = hs_Zobj β R p y u S ma k} za)
    (hWa : IsGreatest {x | ∃ k, 0 ≤ k ∧ x = hs_Wobj β R p y u S ε δ ma k} za)
    (hZb : IsGreatest {x | ∃ k, 0 ≤ k ∧ x = hs_Zobj β R p y u S mb k} zb)
    (hWb : IsGreatest {x | ∃ k, 0 ≤ k ∧ x = hs_Wobj β R p y u S ε δ mb k} wb) : wb < zb := by
  obtain ⟨kW, hkW, hwb⟩ := hWb.1
  rcases le_or_gt ε kW with hge | hlt
  · -- the `W`-saver at `m_b` stores at least `ε`: storing `kW − ε` in `Z` does strictly better
    have hmem : hs_Zobj β R p y u S mb (kW - ε) ∈
        {x | ∃ k, 0 ≤ k ∧ x = hs_Zobj β R p y u S mb k} := ⟨kW - ε, by linarith, rfl⟩
    have hle := hZb.2 hmem
    have hstrict : hs_Wobj β R p y u S ε δ mb kW < hs_Zobj β R p y u S mb (kW - ε) := by
      unfold hs_Wobj hs_Zobj
      rw [show mb - (kW - ε) = mb - kW + ε by ring]
      have hsum : ∑ s ∈ Ioc 0 S, p s * u (y s + R * kW - δ) <
          ∑ s ∈ Ioc 0 S, p s * u (y s + R * (kW - ε)) := by
        refine sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left (hu.monotone (by linarith))
          (hp s hs).le) ⟨1, mem_Ioc.mpr ⟨by omega, hS⟩, ?_⟩
        exact mul_lt_mul_of_pos_left (hu (by linarith)) (hp 1 (mem_Ioc.mpr ⟨by omega, hS⟩))
      have := mul_lt_mul_of_pos_left hsum hβ
      linarith
    rw [hwb]
    linarith
  · -- otherwise compare increments: `Z(m_b) − Z(m_a) > W(m_b) − W(m_a)`
    obtain ⟨kZ, hkZ, hza⟩ := hZa.1
    have hZb' := hZb.2 (⟨kZ, hkZ, rfl⟩ : hs_Zobj β R p y u S mb kZ ∈
      {x | ∃ k, 0 ≤ k ∧ x = hs_Zobj β R p y u S mb k})
    have hWa' := hWa.2 (⟨kW, hkW, rfl⟩ : hs_Wobj β R p y u S ε δ ma kW ∈
      {x | ∃ k, 0 ≤ k ∧ x = hs_Wobj β R p y u S ε δ ma k})
    have hinc := Miao.RecursiveContracts.hi_strict_decreasing_increments hconc
      (show ma - kZ < ma - kW + ε by linarith) (show 0 < mb - ma by linarith)
    unfold hs_Zobj at hza hZb'
    unfold hs_Wobj at hwb hWa'
    rw [show ma - kZ + (mb - ma) = mb - kZ by ring,
      show ma - kW + ε + (mb - ma) = mb - kW + ε by ring] at hinc
    linarith

end LS.IncentivesInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Spear–Srivastava and Phelan–Townsend (LS Appendix 21.A)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., Appendix 21.A, pp. 922–925.

With finite sets of actions `A`, outputs `Q`, consumption levels `C` and continuation values `W`:
* Spear and Srivastava's constraints (21.A.1)–(21.A.2) and objective (21.A.3) for a deterministic
  contract (finite-output version);
* Phelan and Townsend's lotteries `Π(a, q, c, w')`: the constraints (21.A.4)–(21.A.6) and the
  objective of (21.A.7). The incentive constraint (21.A.6) follows from the conditional form by
  the likelihood-ratio rewriting and multiplication by `P(a)` (`eq_21_A_6`);
* one step on the Bellman equation (21.A.7) is a linear program: the objective and every
  constraint are linear in `Π` (`pt_linear`), so the constraint set is a convex polyhedron
  (`pt_feasible_convex`).

Two printed slips: the intermediate display before (21.A.6) has `Π(c, w', q|â)` on the right,
which must be `Π(c, w', q|a)` (the deviating agent faces the lottery of the recommended action);
and (21.A.7) omits the summation over `A × Q × C × W`.
-/

namespace LS.IncentivesInsurance

open Finset

variable {A Q C W : Type*} [Fintype A] [Fintype Q] [Fintype C] [Fintype W]

/-- LS, (21.A.1), p. 923, finite outputs: promise keeping
`w = Σ_q P(q|a) [u(c(q), a) + β w̃(q)]`. -/
def pt_SS_PK (P : Q → A → ℝ) (u : ℝ → A → ℝ) (β w : ℝ) (a : A) (c wt : Q → ℝ) : Prop :=
  w = ∑ q, P q a * (u (c q) a + β * wt q)

/-- LS, (21.A.2), p. 923: the agent prefers the recommended action `a` to every `â`. -/
def pt_SS_IC (P : Q → A → ℝ) (u : ℝ → A → ℝ) (β : ℝ) (a : A) (c wt : Q → ℝ) : Prop :=
  ∀ ah, ∑ q, P q ah * (u (c q) ah + β * wt q) ≤ ∑ q, P q a * (u (c q) a + β * wt q)

/-- LS, (21.A.3), p. 923: the principal's objective `Σ_q P(q|a) [q − c(q) + β v(w̃(q))]`. -/
def pt_SS_obj (P : Q → A → ℝ) (qv : Q → ℝ) (v : ℝ → ℝ) (β : ℝ) (a : A) (c wt : Q → ℝ) : ℝ :=
  ∑ q, P q a * (qv q - c q + β * v (wt q))

/-- LS, (21.A.4a), p. 924: `Σ_{C×W} Π(ā, q̄, c, w') = P(q̄|ā) Σ_{Q×C×W} Π(ā, q, c, w')`. -/
def pt_A4a (P : Q → A → ℝ) (Pi : A → Q → C → W → ℝ) : Prop :=
  ∀ a q, ∑ c, ∑ w, Pi a q c w = P q a * ∑ q', ∑ c, ∑ w, Pi a q' c w

/-- LS, (21.A.4b)–(21.A.4c), p. 924: probabilities are probabilities. -/
def pt_A4bc (Pi : A → Q → C → W → ℝ) : Prop :=
  (∀ a q c w, 0 ≤ Pi a q c w) ∧ ∑ a, ∑ q, ∑ c, ∑ w, Pi a q c w = 1

/-- LS, (21.A.5), p. 924: promise keeping `w = Σ {u(c, a) + βw'} Π(a, q, c, w')`. -/
def pt_A5 (u : C → A → ℝ) (wv : W → ℝ) (β w0 : ℝ) (Pi : A → Q → C → W → ℝ) : Prop :=
  w0 = ∑ a, ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi a q c w

/-- LS, (21.A.6), p. 925: for all `a, â`,
`Σ {u(c, a) + βw'} Π(a, q, c, w') ≥ Σ {u(c, â) + βw'} P(q|â)/P(q|a) Π(a, q, c, w')`. -/
def pt_A6 (P : Q → A → ℝ) (u : C → A → ℝ) (wv : W → ℝ) (β : ℝ) (Pi : A → Q → C → W → ℝ) :
    Prop :=
  ∀ a ah, ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * (P q ah / P q a) * Pi a q c w ≤
    ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi a q c w

/-- The constraint set of one step on (21.A.7). -/
def pt_feasible (P : Q → A → ℝ) (u : C → A → ℝ) (wv : W → ℝ) (β w0 : ℝ)
    (Pi : A → Q → C → W → ℝ) : Prop :=
  pt_A4a P Pi ∧ pt_A4bc Pi ∧ pt_A5 u wv β w0 Pi ∧ pt_A6 P u wv β Pi

/-- LS, (21.A.7), p. 925: the objective `Σ {(q − c) + βv(w')} Π(a, q, c, w')`. -/
def pt_obj (qv : Q → ℝ) (cv : C → ℝ) (v : W → ℝ) (β : ℝ) (Pi : A → Q → C → W → ℝ) : ℝ :=
  ∑ a, ∑ q, ∑ c, ∑ w, ((qv q - cv c) + β * v w) * Pi a q c w

omit [Fintype A] in
/-- LS, p. 925, derivation of (21.A.6): if `Π(a, q, c, w') = Π(c, w'|q, a) P(q|a) P(a)` with
`P(q|a) > 0` and `P(a) ≥ 0`, the conditional incentive constraint
`Σ {u(c, â) + βw'} Π(c, w'|q, a) P(q|â) ≤ Σ {u(c, a) + βw'} Π(c, w'|q, a) P(q|a)`
implies (21.A.6) at `(a, â)`, using `Π(c, w'|q, a) P(q|â) = Π(c, w', q|a) P(q|â)/P(q|a)`. -/
theorem eq_21_A_6 {P : Q → A → ℝ} {u : C → A → ℝ} {wv : W → ℝ} {β : ℝ}
    {Pc : Q → A → C → W → ℝ} {Pa : A → ℝ} {a ah : A} (hPa : 0 ≤ Pa a)
    (hPq : ∀ q, 0 < P q a)
    (hcond : ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * Pc q a c w * P q ah ≤
      ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pc q a c w * P q a) :
    ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * (P q ah / P q a) * (Pc q a c w * P q a * Pa a) ≤
      ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * (Pc q a c w * P q a * Pa a) := by
  have e1 : ∀ q c w, (u c ah + β * wv w) * (P q ah / P q a) * (Pc q a c w * P q a * Pa a) =
      Pa a * ((u c ah + β * wv w) * Pc q a c w * P q ah) := fun q c w => by
    field_simp [(hPq q).ne']
  have e2 : ∀ q c w, (u c a + β * wv w) * (Pc q a c w * P q a * Pa a) =
      Pa a * ((u c a + β * wv w) * Pc q a c w * P q a) := fun q c w => by ring
  simp only [e1, e2, ← mul_sum]
  exact mul_le_mul_of_nonneg_left hcond hPa

/-- LS, p. 925: "the problem on the right side of (21.A.7) is a linear programming problem":
the objective and the left and right sides of (21.A.4a), (21.A.5) and (21.A.6) are linear in
`Π`: their value at `xΠ₁ + yΠ₂` is `x` times the value at `Π₁` plus `y` times that at `Π₂`. -/
theorem pt_linear (P : Q → A → ℝ) (u : C → A → ℝ) (qv : Q → ℝ) (cv : C → ℝ) (wv v : W → ℝ)
    (β : ℝ) (Pi₁ Pi₂ : A → Q → C → W → ℝ) (x y : ℝ) :
    let Pi := fun a q c w => x * Pi₁ a q c w + y * Pi₂ a q c w
    pt_obj qv cv v β Pi = x * pt_obj qv cv v β Pi₁ + y * pt_obj qv cv v β Pi₂ ∧
      (∑ a, ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi a q c w =
        x * ∑ a, ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi₁ a q c w +
          y * ∑ a, ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi₂ a q c w) ∧
      (∀ a ah, ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * (P q ah / P q a) * Pi a q c w =
        x * ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * (P q ah / P q a) * Pi₁ a q c w +
          y * ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * (P q ah / P q a) * Pi₂ a q c w) ∧
      (∀ a q, ∑ c, ∑ w, Pi a q c w = x * ∑ c, ∑ w, Pi₁ a q c w + y * ∑ c, ∑ w, Pi₂ a q c w) := by
  intro Pi
  refine ⟨?_, ?_, fun a ah => ?_, fun a q => ?_⟩
  all_goals try simp only [Pi, pt_obj, mul_sum, ← sum_add_distrib]
  all_goals refine sum_congr rfl fun _ _ => ?_
  all_goals try refine sum_congr rfl fun _ _ => ?_
  all_goals try refine sum_congr rfl fun _ _ => ?_
  all_goals try refine sum_congr rfl fun _ _ => ?_
  all_goals ring

/-- LS, p. 925: the constraint set (21.A.4)–(21.A.6) of one Bellman step is convex (an
intersection of half-spaces and hyperplanes in the probabilities `Π`). -/
theorem pt_feasible_convex (P : Q → A → ℝ) (u : C → A → ℝ) (wv : W → ℝ) (β w0 : ℝ) :
    Convex ℝ {Pi : A → Q → C → W → ℝ | pt_feasible P u wv β w0 Pi} := by
  intro Pi₁ h₁ Pi₂ h₂ x y hx hy hxy
  obtain ⟨a1, ⟨b1, s1⟩, c1, d1⟩ := h₁
  obtain ⟨a2, ⟨b2, s2⟩, c2, d2⟩ := h₂
  have hlin := pt_linear P u (fun _ => 0) (fun _ => 0) wv (fun _ => 0) β Pi₁ Pi₂ x y
  have hfun : x • Pi₁ + y • Pi₂ = fun a q c w => x * Pi₁ a q c w + y * Pi₂ a q c w := by
    funext a q c w; simp
  simp only [Set.mem_ofPred_eq, hfun]
  obtain ⟨_, h5, h6, h4⟩ := hlin
  refine ⟨fun a q => ?_, ⟨fun a q c w => ?_, ?_⟩, ?_, fun a ah => ?_⟩
  · rw [h4 a q, a1 a q, a2 a q]
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact add_nonneg (mul_nonneg hx (b1 a q c w)) (mul_nonneg hy (b2 a q c w))
  · simp only [sum_add_distrib, ← mul_sum, s1, s2, hxy, mul_one]
  · unfold pt_A5 at c1 c2 ⊢
    rw [h5, ← c1, ← c2, ← add_mul, hxy, one_mul]
  · rw [h6 a ah]
    have := d1 a ah
    have := d2 a ah
    have e : ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * (x * Pi₁ a q c w + y * Pi₂ a q c w) =
        x * ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi₁ a q c w +
          y * ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi₂ a q c w := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e]
    nlinarith

end LS.IncentivesInsurance

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 21.1–21.5 (LS pp. 926–932)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., Exercises 21.1–21.5.

* **21.1** (a)–(b): the insurer's cost function with enforcement,
  `C(v, i) = u⁻¹((1 − β)v)/(1 − β) − Aᵢ` with `Aᵢ = yᵢ + βΣⱼ Pᵢⱼ Aⱼ` the present value of the
  endowment, satisfies the Bellman equation: no feasible `(c, {wⱼ})` costs less, and constant
  consumption with `wⱼ = v` attains it (`exercise_21_1_ab`); (c) the autarky Bellman equation
  (`exercise_21_1_c`, from Miao's `lc_autarky_recursion`); (d) is Miao's `lc_BellmanAt`.
* **21.4** (a): one step on the Bellman equation (1)–(5) is a linear program (`exercise_21_4_a`);
  (b) the printed `b_min = 1 − y_max + .33` lies outside `(a − y_S, b]`; `a − y_max + .33` is
  meant (`exercise_21_4_b_bmin`); the planner can extract at most `y_S − a`, not `a − y_S`
  (`exercise_21_4_extract`).
* **21.5** (the IMF): (a) the IMF's problem is the moneylender's with `u(c) = −W(−c)`, `y = −g`
  (`exercise_21_5_a`); (c) the tax distortion `W(T_t)` is nonincreasing along a history
  (`exercise_21_5_c`); (d) the IMF earns strictly positive expected profits at `v_aut`
  (`exercise_21_5_d`).
* Exercises 21.2, 21.3 and 21.4(b)–(d) are computational (Matlab); their analytic content is the
  closed forms of §21.3.3–§21.3.6.
-/

namespace LS.IncentivesInsurance

open Finset

/-- LS, Exercise 21.1(a)–(b), p. 926: with enforceable transfers and Markov endowments, the cost
`C(v, i) = G(v) − Aᵢ`, `G(v) = g((1 − β)v)/(1 − β)` with `g = u⁻¹` convex and increasing and
`Aᵢ = yᵢ + β Σⱼ Pᵢⱼ Aⱼ`, solves the Bellman equation
`C(v, i) = min (c − yᵢ) + β Σⱼ Pᵢⱼ C(wⱼ, j)` s.t. `u(c) + β Σⱼ Pᵢⱼ wⱼ ≥ v`: every feasible
choice costs at least `C(v, i)`, and `c = g((1 − β)v)`, `wⱼ = v` (constant consumption, constant
promised value) attains it. -/
theorem exercise_21_1_ab {ι : Type*} [Fintype ι] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {P : ι → ι → ℝ} (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1) {u g : ℝ → ℝ}
    (hgu : ∀ c, g (u c) = c) (hug : ∀ x, u (g x) = x) (hg : ConvexOn ℝ Set.univ g)
    (hgm : Monotone g) {y A : ι → ℝ} (hA : ∀ i, A i = y i + β * ∑ j, P i j * A j)
    (i : ι) (v c : ℝ) (w : ι → ℝ) (hPK : v ≤ u c + β * ∑ j, P i j * w j) :
    let C : ℝ → ι → ℝ := fun x j => g ((1 - β) * x) / (1 - β) - A j
    C v i ≤ (c - y i) + β * ∑ j, P i j * C (w j) j ∧
      C v i = (g ((1 - β) * v) - y i) + β * ∑ j, P i j * C v j ∧
      u (g ((1 - β) * v)) + β * ∑ j, P i j * v = v := by
  intro C
  have h1 : 0 < 1 - β := by linarith
  have hsplit : ∀ x : ι → ℝ, β * ∑ j, P i j * (g ((1 - β) * x j) / (1 - β) - A j) =
      β / (1 - β) * ∑ j, P i j * g ((1 - β) * x j) - β * ∑ j, P i j * A j := by
    intro x
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by field_simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [C]
    rw [hsplit, hA i]
    -- Jensen over the transition probabilities, then two-point convexity
    have hJ := hg.map_sum_le (t := univ) (w := P i) (p := fun j => (1 - β) * w j)
      (fun j _ => hP0 i j) (hP1 i) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    have h2 := hg.2 (Set.mem_univ (u c)) (Set.mem_univ (∑ j, P i j * ((1 - β) * w j)))
      h1.le hβ0 (by ring)
    simp only [smul_eq_mul, hgu] at h2
    have hmono : g ((1 - β) * v) ≤
        g ((1 - β) * u c + β * ∑ j, P i j * ((1 - β) * w j)) := by
      apply hgm
      have : ∑ j, P i j * ((1 - β) * w j) = (1 - β) * ∑ j, P i j * w j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [this]
      nlinarith
    have hkey : g ((1 - β) * v) ≤ (1 - β) * c + β * ∑ j, P i j * g ((1 - β) * w j) := by
      linarith [mul_le_mul_of_nonneg_left hJ hβ0]
    have e1 : g ((1 - β) * v) / (1 - β) ≤ c + β / (1 - β) * ∑ j, P i j * g ((1 - β) * w j) := by
      rw [div_le_iff₀ h1]
      have : (c + β / (1 - β) * ∑ j, P i j * g ((1 - β) * w j)) * (1 - β) =
          (1 - β) * c + β * ∑ j, P i j * g ((1 - β) * w j) := by field_simp
      linarith
    linarith
  · simp only [C]
    rw [hsplit (fun _ => v), ← sum_mul, hP1 i, one_mul, hA i]
    field_simp
    ring
  · rw [hug, ← sum_mul, hP1 i]
    ring

/-- LS, Exercise 21.1(c), p. 926: the autarky values solve
`vᵃ(i) = u(yᵢ) + β Σⱼ Pᵢⱼ vᵃ(j)` (Miao's `lc_autarky_recursion`). -/
theorem exercise_21_1_c {ι : Type*} [Fintype ι] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {P : ι → ι → ℝ} (hP : Miao.RecursiveContracts.lc_IsStochastic P) (r : ι → ℝ) (i : ι) :
    Miao.RecursiveContracts.lc_autarky β P r i =
      r i + β * ∑ j, P i j * Miao.RecursiveContracts.lc_autarky β P r j :=
  Miao.RecursiveContracts.lc_autarky_recursion hβ0 hβ1 hP r i

/-- LS, Exercise 21.4(a), p. 930: one step on the Bellman equation (1) is a linear program in
the joint probabilities `X(b, w, y) = Π_v(b, w, y)`: with `Π_v(b, w|y) = X(b, w, y)/Π(y)`, the
constraints (2)–(5) are linear, so the constraint set is convex, and the objective is linear. -/
theorem exercise_21_4_a {B Wg Y : Type*} [Fintype B] [Fintype Wg] [Fintype Y]
    (pr : Y → ℝ) (U : B → Wg → Y → ℝ) (obj : B → Wg → Y → ℝ) (v : ℝ) :
    let feas := fun X : B → Wg → Y → ℝ =>
      v = ∑ b, ∑ w, ∑ y, U b w y * X b w y ∧
      (∀ y yt, ∑ b, ∑ w, U b w y * (X b w yt / pr yt) ≤ ∑ b, ∑ w, U b w y * (X b w y / pr y)) ∧
      (∀ b w y, 0 ≤ X b w y) ∧ ∑ b, ∑ w, ∑ y, X b w y = 1
    Convex ℝ {X | feas X} ∧ ∀ (X₁ X₂ : B → Wg → Y → ℝ) (s t : ℝ),
      ∑ b, ∑ w, ∑ y, obj b w y * (s * X₁ b w y + t * X₂ b w y) =
        s * ∑ b, ∑ w, ∑ y, obj b w y * X₁ b w y + t * ∑ b, ∑ w, ∑ y, obj b w y * X₂ b w y := by
  intro feas
  have lin3 : ∀ (F : B → Wg → Y → ℝ) (X₁ X₂ : B → Wg → Y → ℝ) (s t : ℝ),
      ∑ b, ∑ w, ∑ y, F b w y * (s * X₁ b w y + t * X₂ b w y) =
        s * ∑ b, ∑ w, ∑ y, F b w y * X₁ b w y + t * ∑ b, ∑ w, ∑ y, F b w y * X₂ b w y := by
    intro F X₁ X₂ s t
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have lin2 : ∀ (F : B → Wg → ℝ) (X₁ X₂ : B → Wg → ℝ) (s t : ℝ),
      ∑ b, ∑ w, F b w * (s * X₁ b w + t * X₂ b w) =
        s * ∑ b, ∑ w, F b w * X₁ b w + t * ∑ b, ∑ w, F b w * X₂ b w := by
    intro F X₁ X₂ s t
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨fun X₁ h₁ X₂ h₂ s t hs ht hst => ?_, lin3 obj⟩
  obtain ⟨a1, b1, c1, d1⟩ := h₁
  obtain ⟨a2, b2, c2, d2⟩ := h₂
  have hfun : s • X₁ + t • X₂ = fun b w y => s * X₁ b w y + t * X₂ b w y := by
    funext b w y; simp
  simp only [Set.mem_ofPred_eq, hfun, feas]
  refine ⟨?_, fun y yt => ?_, fun b w y => ?_, ?_⟩
  · rw [lin3, ← a1, ← a2, ← add_mul, hst, one_mul]
  · have e : ∀ z, ∑ b, ∑ w, U b w y * ((s * X₁ b w z + t * X₂ b w z) / pr z) =
        s * ∑ b, ∑ w, U b w y * (X₁ b w z / pr z) + t * ∑ b, ∑ w, U b w y * (X₂ b w z / pr z) := by
      intro z
      have := lin2 (fun b w => U b w y) (fun b w => X₁ b w z / pr z)
        (fun b w => X₂ b w z / pr z) s t
      rw [← this]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e, e]
    have := b1 y yt
    have := b2 y yt
    nlinarith
  · exact add_nonneg (mul_nonneg hs (c1 b w y)) (mul_nonneg ht (c2 b w y))
  · have := lin3 (fun _ _ _ => 1) X₁ X₂ s t
    simp only [one_mul] at this
    rw [this, d1, d2, mul_one, mul_one, hst]

/-- LS, Exercise 21.4(b), p. 930: the exercise requires `B ⊂ (a − y_S, b]`. With `a = 5`,
`y_max = 15`, the printed `b_min = 1 − y_max + .33 = −13.67` violates `b_min > a − y_S = −10`,
whereas the intended `b_min = a − y_max + .33 = −9.67` satisfies it. -/
theorem exercise_21_4_b_bmin :
    ¬ ((5 : ℝ) - 15 < 1 - 15 + 0.33) ∧ (5 : ℝ) - 15 < 5 - 15 + 0.33 := by
  constructor <;> norm_num

/-- LS, Exercise 21.4, p. 929: since consumption must exceed `a` (`u(c) = (1−γ)⁻¹(c − a)^{1−γ}`),
transfers satisfy `b > a − y`, so the planner extracts `−b < y − a ≤ y_S − a`: the bound is
`y_S − a`, not the printed `a − y_S`. -/
theorem exercise_21_4_extract {a y yS b : ℝ} (hy : y ≤ yS) (hb : a < y + b) : -b < yS - a := by
  linarith

/-- LS, Exercise 21.5(a), p. 931: the IMF's one-step objective `Σₛ πₛ [(Tₛ − gₛ) + βP(wₛ)]` is the
moneylender's (21.3.4) with endowment `y = −g` and "consumption" `c = −T`, and the country's
participation constraint `−W(Tₛ) + βwₛ ≥ −W(gₛ) + βv_aut` is (21.3.6) with `u(c) = −W(−c)`. -/
theorem exercise_21_5_a (β : ℝ) (p g T : ℕ → ℝ) (P W : ℝ → ℝ) (S : ℕ) (w : ℕ → ℝ) (vaut : ℝ) :
    ∑ s ∈ Ioc 0 S, p s * ((T s - g s) + β * P (w s)) =
        ∑ s ∈ Ioc 0 S, p s * (((-g s) - (-T s)) + β * P (w s)) ∧
      ∀ s, (-W (g s) + β * vaut ≤ -W (T s) + β * w s ↔
        (fun c => -W (-c)) (-g s) + β * vaut ≤ (fun c => -W (-c)) (-T s) + β * w s) := by
  refine ⟨sum_congr rfl fun s _ => by ring, fun s => by simp⟩

/-- The record state is nondecreasing in time. -/
theorem ex_record_mono (s : ℕ → ℕ) : Monotone (os_record s) :=
  monotone_nat_of_le_succ fun t => by rw [os_record_succ]; exact le_max_left _ _

/-- LS, Exercise 21.5(c), p. 932: along a history the distortion `W(T_t) = −u(c_t)` is
nonincreasing: by (21.3.27a), `u(c_t) = max{u(c̃), u(c_{s(t)})}` with the record `s(t)`
nondecreasing (taxes "ratchet down"); here `Uⱼ = u(cⱼ)` is increasing in the record state. -/
theorem exercise_21_5_c {U : ℕ → ℝ} (hU : Monotone U) (ut : ℝ) (s : ℕ → ℕ) (WT : ℕ → ℝ)
    (hWT : ∀ t, WT t = -max ut (U (os_record s t))) : Antitone WT := by
  intro t t' h
  rw [hWT, hWT, neg_le_neg_iff]
  exact max_le_max le_rfl (hU (ex_record_mono s h))

/-- LS, Exercise 21.5(d), p. 932: the IMF earns strictly positive expected profits from the
optimal sustainable contract that gives the country `v_aut`. States are labelled by decreasing
expenditure (`g₁ > ⋯ > g_S > 0`) so that `y = −g` increases; `W` is strictly increasing,
strictly convex and continuous on `(0, ∞)`; `S ≥ 2`. -/
theorem exercise_21_5_d {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p g : ℕ → ℝ} {W : ℝ → ℝ} {S : ℕ}
    (hS : 2 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hg : ∀ k ∈ Ioc 0 S, 0 < g k) (hganti : StrictAntiOn g (Set.Icc 1 S))
    (hWc : StrictConvexOn ℝ (Set.Ioi 0) W) (hWm : StrictMonoOn W (Set.Ioi 0))
    (hWcont : ContinuousOn W (Set.Ioi 0)) :
    ∃ c : ℕ → ℝ, (∀ j ∈ Ioc 0 S, -W (-c j) = os_uc β p (fun k => -W (-(-g k))) j) ∧
      0 < pr_Pvaut β p (fun k => -g k) c S := by
  set u : ℝ → ℝ := fun c => -W (-c) with hu
  have hD : Convex ℝ (Set.Iio (0 : ℝ)) := convex_Iio 0
  have huc : StrictConcaveOn ℝ (Set.Iio 0) u := by
    refine ⟨hD, fun x hx z hz hxz a b ha hb hab => ?_⟩
    have := hWc.2 (Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hx)))
      (Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hz))) (by intro h; exact hxz (neg_inj.mp h))
      ha hb hab
    simp only [smul_eq_mul, hu] at this ⊢
    rw [show -(a * x + b * z) = a * -x + b * -z by ring]
    linarith
  have hum : StrictMonoOn u (Set.Iio 0) := fun x hx z hz hxz => by
    simp only [hu, neg_lt_neg_iff]
    exact hWm (Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hz)))
      (Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hx))) (neg_lt_neg hxz)
  have hy : StrictMonoOn (fun k => -g k) (Set.Icc 1 S) := fun a ha b hb hab =>
    neg_lt_neg (hganti ha hb hab)
  have hyD : ∀ k ∈ Ioc 0 S, -g k ∈ Set.Iio (0 : ℝ) := fun k hk => neg_lt_zero.mpr (hg k hk)
  have hsub : Set.Icc (-g 1) (-g S) ⊆ Set.Iio 0 := fun x hx =>
    lt_of_le_of_lt hx.2 (hyD S (mem_Ioc.mpr ⟨by omega, le_rfl⟩))
  obtain ⟨c, hc⟩ := pr_exists_c (u := u) hβ0.le hβ1 (fun k hk => (hp k hk).le) hsum
    hy.monotoneOn
    (fun x hx => by
      have hx0 : -x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp (hsub hx)))
      have := (hWcont (-x) hx0).comp (continuous_neg.continuousWithinAt (x := x))
        (fun z hz => Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp (hsub hz))))
      exact this.neg)
    (hum.mono hsub).monotoneOn
  refine ⟨c, fun j hj => (hc j hj).2, ?_⟩
  exact pr_Pvaut_pos hβ0 hβ1 hS hD huc hum hyD hy hp hsum
    (fun j hj => hsub (Set.Icc_subset_Icc le_rfl
      (hy.monotoneOn ⟨(mem_Ioc.mp hj).1, (mem_Ioc.mp hj).2⟩ ⟨by omega, le_rfl⟩
        (mem_Ioc.mp hj).2) (hc j hj).1)) (fun j hj => (hc j hj).2)

end LS.IncentivesInsurance

set_option linter.style.longLine false
#print axioms LS.IncentivesInsurance.os_cum
#print axioms LS.IncentivesInsurance.os_vpool
#print axioms LS.IncentivesInsurance.os_vaut
#print axioms LS.IncentivesInsurance.os_tsum_const
#print axioms LS.IncentivesInsurance.eq_21_2_2
#print axioms LS.IncentivesInsurance.eq_21_3_2
#print axioms LS.IncentivesInsurance.os_vaut_spec
#print axioms LS.IncentivesInsurance.os_uc
#print axioms LS.IncentivesInsurance.os_w
#print axioms LS.IncentivesInsurance.os_split
#print axioms LS.IncentivesInsurance.os_sum_diff
#print axioms LS.IncentivesInsurance.eq_21_3_22a
#print axioms LS.IncentivesInsurance.os_w_eq
#print axioms LS.IncentivesInsurance.eq_21_3_22b
#print axioms LS.IncentivesInsurance.eq_21_3_21b
#print axioms LS.IncentivesInsurance.eq_21_3_24
#print axioms LS.IncentivesInsurance.eq_21_3_25
#print axioms LS.IncentivesInsurance.eq_21_3_23
#print axioms LS.IncentivesInsurance.os_state_one
#print axioms LS.IncentivesInsurance.os_gap_pos
#print axioms LS.IncentivesInsurance.os_uc_lt
#print axioms LS.IncentivesInsurance.os_w_succ
#print axioms LS.IncentivesInsurance.os_uc_succ
#print axioms LS.IncentivesInsurance.os_cum_le_one
#print axioms LS.IncentivesInsurance.os_cum_pos
#print axioms LS.IncentivesInsurance.os_strictMono
#print axioms LS.IncentivesInsurance.os_Phi
#print axioms LS.IncentivesInsurance.eq_21_3_26
#print axioms LS.IncentivesInsurance.eq_21_3_36
#print axioms LS.IncentivesInsurance.os_low_states_PC
#print axioms LS.IncentivesInsurance.os_constant_contract
#print axioms LS.IncentivesInsurance.os_record
#print axioms LS.IncentivesInsurance.os_record_succ
#print axioms LS.IncentivesInsurance.eq_21_3_27b
#print axioms LS.IncentivesInsurance.eq_21_3_27a
#print axioms LS.IncentivesInsurance.pr_A
#print axioms LS.IncentivesInsurance.pr_chat
#print axioms LS.IncentivesInsurance.pr_L
#print axioms LS.IncentivesInsurance.pr_K
#print axioms LS.IncentivesInsurance.pr_P
#print axioms LS.IncentivesInsurance.pr_denom_pos
#print axioms LS.IncentivesInsurance.pr_sum_Ioc_bot
#print axioms LS.IncentivesInsurance.pr_cum_succ
#print axioms LS.IncentivesInsurance.pr_L_eq
#print axioms LS.IncentivesInsurance.eq_21_3_29
#print axioms LS.IncentivesInsurance.eq_21_3_30
#print axioms LS.IncentivesInsurance.eq_21_3_31
#print axioms LS.IncentivesInsurance.pr_L_nonneg
#print axioms LS.IncentivesInsurance.pr_L_one
#print axioms LS.IncentivesInsurance.pr_tail_eq
#print axioms LS.IncentivesInsurance.eq_21_3_28b
#print axioms LS.IncentivesInsurance.eq_21_3_28a
#print axioms LS.IncentivesInsurance.pr_Pvaut
#print axioms LS.IncentivesInsurance.pr_Pvaut_eq
#print axioms LS.IncentivesInsurance.pr_Pvaut_eq_P_one
#print axioms LS.IncentivesInsurance.pr_Pvaut_pos
#print axioms LS.IncentivesInsurance.pr_zero_profit
#print axioms LS.IncentivesInsurance.pr_P_S_pos_iff
#print axioms LS.IncentivesInsurance.pr_P_S_nonpos
#print axioms LS.IncentivesInsurance.pr_uc_mem
#print axioms LS.IncentivesInsurance.pr_exists_c
#print axioms LS.IncentivesInsurance.pr_Pvaut_pos_log
#print axioms LS.IncentivesInsurance.rc_PK
#print axioms LS.IncentivesInsurance.rc_PC
#print axioms LS.IncentivesInsurance.rc_bounds
#print axioms LS.IncentivesInsurance.rc_feasible
#print axioms LS.IncentivesInsurance.rc_obj
#print axioms LS.IncentivesInsurance.rc_lagr
#print axioms LS.IncentivesInsurance.rc_lagr_eq
#print axioms LS.IncentivesInsurance.eq_21_3_10
#print axioms LS.IncentivesInsurance.eq_21_3_11
#print axioms LS.IncentivesInsurance.eq_21_3_12
#print axioms LS.IncentivesInsurance.eq_21_3_13
#print axioms LS.IncentivesInsurance.rc_binding
#print axioms LS.IncentivesInsurance.rc_expansion_mono
#print axioms LS.IncentivesInsurance.eq_21_3_16
#print axioms LS.IncentivesInsurance.eq_21_3_17
#print axioms LS.IncentivesInsurance.eq_21_3_18_19
#print axioms LS.IncentivesInsurance.eq_21_3_20
#print axioms LS.IncentivesInsurance.rc_sufficiency
#print axioms LS.IncentivesInsurance.cv_ct
#print axioms LS.IncentivesInsurance.cv_P
#print axioms LS.IncentivesInsurance.cv_Phi_hasDerivAt
#print axioms LS.IncentivesInsurance.cv_Phi_affine
#print axioms LS.IncentivesInsurance.eq_21_3_33
#print axioms LS.IncentivesInsurance.eq_21_3_34a
#print axioms LS.IncentivesInsurance.eq_21_3_34b
#print axioms LS.IncentivesInsurance.eq_21_3_35a
#print axioms LS.IncentivesInsurance.eq_21_3_35b
#print axioms LS.IncentivesInsurance.cv_P_spec
#print axioms LS.IncentivesInsurance.eq_21_3_36_value
#print axioms LS.IncentivesInsurance.eq_21_3_36_deriv
#print axioms LS.IncentivesInsurance.gc_b_mono
#print axioms LS.IncentivesInsurance.gc_tangent
#print axioms LS.IncentivesInsurance.gc_exists_piece
#print axioms LS.IncentivesInsurance.gc_strictConcave_of_tangent
#print axioms LS.IncentivesInsurance.gc_idx
#print axioms LS.IncentivesInsurance.gc_P
#print axioms LS.IncentivesInsurance.gc_b
#print axioms LS.IncentivesInsurance.gc_Phi_self
#print axioms LS.IncentivesInsurance.gc_Phi_diff
#print axioms LS.IncentivesInsurance.gc_idx_eq
#print axioms LS.IncentivesInsurance.gc_P_piece
#print axioms LS.IncentivesInsurance.gc_piece_tangent
#print axioms LS.IncentivesInsurance.gc_Phi_mono
#print axioms LS.IncentivesInsurance.gc_P_tangent
#print axioms LS.IncentivesInsurance.gc_P_strictConcave
#print axioms LS.IncentivesInsurance.gc_contract_optimal
#print axioms LS.IncentivesInsurance.eq_21_3_38
#print axioms LS.IncentivesInsurance.eq_21_3_39
#print axioms LS.IncentivesInsurance.bb_split_top
#print axioms LS.IncentivesInsurance.bb_prob_cS_tendsto
#print axioms LS.IncentivesInsurance.bb_B
#print axioms LS.IncentivesInsurance.eq_21_3_40
#print axioms LS.IncentivesInsurance.bb_B_eq
#print axioms LS.IncentivesInsurance.eq_21_3_41
#print axioms LS.IncentivesInsurance.bb_summable
#print axioms LS.IncentivesInsurance.bb_R
#print axioms LS.IncentivesInsurance.eq_21_3_42
#print axioms LS.IncentivesInsurance.bb_R_tendsto
#print axioms LS.IncentivesInsurance.bb_B_tendsto_of_zero
#print axioms LS.IncentivesInsurance.bb_B_tendsto_atTop
#print axioms LS.IncentivesInsurance.bb_flow_tendsto
#print axioms LS.IncentivesInsurance.eq_21_4_4
#print axioms LS.IncentivesInsurance.eq_21_4_3_finite
#print axioms LS.IncentivesInsurance.eq_21_4_3
#print axioms LS.IncentivesInsurance.eq_21_4_5
#print axioms LS.IncentivesInsurance.eq_21_4_6a
#print axioms LS.IncentivesInsurance.lg_multiplier_eq_deriv
#print axioms LS.IncentivesInsurance.lg_consumption_path
#print axioms LS.IncentivesInsurance.eq_21_5_1
#print axioms LS.IncentivesInsurance.eq_21_5_6
#print axioms LS.IncentivesInsurance.ai_monotone
#print axioms LS.IncentivesInsurance.ai_local_enough
#print axioms LS.IncentivesInsurance.ai_proposition_concave
#print axioms LS.IncentivesInsurance.ai_coinsurance
#print axioms LS.IncentivesInsurance.ai_telescope
#print axioms LS.IncentivesInsurance.eq_21_5_14
#print axioms LS.IncentivesInsurance.ai_no_ic_binding
#print axioms LS.IncentivesInsurance.ai_mvt
#print axioms LS.IncentivesInsurance.ai_deriv_tendsto_atBot
#print axioms LS.IncentivesInsurance.ai_deriv_tendsto_vmax
#print axioms LS.IncentivesInsurance.ai_deriv_tendsto_atBot_instance
#print axioms LS.IncentivesInsurance.ai_footnote_8
#print axioms LS.IncentivesInsurance.ai_footnote_8_printed_false
#print axioms LS.IncentivesInsurance.hs_adapted
#print axioms LS.IncentivesInsurance.hs_Omega
#print axioms LS.IncentivesInsurance.hs_Gamma
#print axioms LS.IncentivesInsurance.hs_IC
#print axioms LS.IncentivesInsurance.hs_feasible
#print axioms LS.IncentivesInsurance.hs_bo
#print axioms LS.IncentivesInsurance.hs_Ko
#print axioms LS.IncentivesInsurance.proposition_21_6_1
#print axioms LS.IncentivesInsurance.hs_Kstar
#print axioms LS.IncentivesInsurance.hs_Kstar_spec
#print axioms LS.IncentivesInsurance.hs_Kstar_printed_false
#print axioms LS.IncentivesInsurance.hs_telescope
#print axioms LS.IncentivesInsurance.hs_obj
#print axioms LS.IncentivesInsurance.hs_P2feasible
#print axioms LS.IncentivesInsurance.hs_cstar_IC
#print axioms LS.IncentivesInsurance.hs_bond
#print axioms LS.IncentivesInsurance.eq_21_6_16
#print axioms LS.IncentivesInsurance.hs_EU
#print axioms LS.IncentivesInsurance.eq_21_6_8_9
#print axioms LS.IncentivesInsurance.hs_P2_unique
#print axioms LS.IncentivesInsurance.hs_P2_optimal
#print axioms LS.IncentivesInsurance.eq_21_6_12
#print axioms LS.IncentivesInsurance.hs_Zobj
#print axioms LS.IncentivesInsurance.hs_Wobj
#print axioms LS.IncentivesInsurance.hs_lemma
#print axioms LS.IncentivesInsurance.pt_SS_PK
#print axioms LS.IncentivesInsurance.pt_SS_IC
#print axioms LS.IncentivesInsurance.pt_SS_obj
#print axioms LS.IncentivesInsurance.pt_A4a
#print axioms LS.IncentivesInsurance.pt_A4bc
#print axioms LS.IncentivesInsurance.pt_A5
#print axioms LS.IncentivesInsurance.pt_A6
#print axioms LS.IncentivesInsurance.pt_feasible
#print axioms LS.IncentivesInsurance.pt_obj
#print axioms LS.IncentivesInsurance.eq_21_A_6
#print axioms LS.IncentivesInsurance.pt_linear
#print axioms LS.IncentivesInsurance.pt_feasible_convex
#print axioms LS.IncentivesInsurance.exercise_21_1_ab
#print axioms LS.IncentivesInsurance.exercise_21_1_c
#print axioms LS.IncentivesInsurance.exercise_21_4_a
#print axioms LS.IncentivesInsurance.exercise_21_4_b_bmin
#print axioms LS.IncentivesInsurance.exercise_21_4_extract
#print axioms LS.IncentivesInsurance.exercise_21_5_a
#print axioms LS.IncentivesInsurance.ex_record_mono
#print axioms LS.IncentivesInsurance.exercise_21_5_c
#print axioms LS.IncentivesInsurance.exercise_21_5_d
