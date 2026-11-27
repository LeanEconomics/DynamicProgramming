/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import RecursiveContracts.HIBasics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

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
