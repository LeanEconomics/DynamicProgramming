/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncentivesInsurance.ClosedForm
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue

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
