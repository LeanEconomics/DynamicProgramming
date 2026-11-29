/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMValueFunctionIteration.GridSearch
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Binary search on a grid: Algorithm 7.2.1 (HM, §7.2, p. 375)

Algorithm 7.2.1 locates the maximum of a concave function on the grid `{x₁, …, xₙ}`:

* Step 1: `i_min = 1`, `i_max = n`;
* Step 2: `i_l = ⌊(i_min + i_max)/2⌋`, `i_u = i_l + 1`;
* Step 3: if `f(x_{i_u}) > f(x_{i_l})` set `i_min = i_l`, otherwise `i_max = i_u`;
* Step 4: if `i_max − i_min = 2` stop and choose the largest of `f(x_{i_min})`,
  `f(x_{i_min+1})`, `f(x_{i_max})`; otherwise return to Step 2.

We formalise Steps 2–3 as the map `bsStep` on index pairs and prove:

* **As printed, the algorithm never stops for `n = 2`, nor for `n = 3` when `f(x₃) > f(x₂)`**
  (`algorithm_7_2_1_printed_loops_two`, `algorithm_7_2_1_printed_loops_three`): the test of
  Step 4 comes after Step 3, and the interval then shrinks to two points and stays there. The
  case `n = 3`, `f(x₃) > f(x₂)` occurs for strictly concave `f`
  (`algorithm_7_2_1_printed_loops_three_concave`).
* For `n ≥ 4` the printed algorithm stops, after exactly `bsSteps` passes, and returns a
  maximiser of every function with a peak, in particular of every concave sequence
  (`algorithm_7_2_1_printed_correct`).
* The corrected algorithm `bsSearch` (test before Step 2; choose the best of the at most three
  remaining points) terminates for every `n ≥ 1` and returns a maximiser
  (`algorithm_7_2_1_correct`).
* The number of passes: at most `k` when `n − 2 ≤ 2ᵏ`, at least `k` when `2ᵏ ≤ n − 2`
  (`bsSteps_le`, `bsSteps_ge`). The sentence "Kremer (2001) proves that a search based on this
  principle needs at most `log₂(n)` steps" fails for `n = 7` (three passes,
  `log₂ 7 < 3`; `algorithm_7_2_1_kremer_counterexample`); the bound `⌈log₂ n⌉` holds. For
  `n = 1000` there are 9 or 10 passes with two function evaluations each, so "a binary search
  requires no more than 13 [function evaluations]" counts passes, not evaluations
  (`algorithm_7_2_1_thousand`).
-/

namespace HM.ValueFunctionIteration

/-- HM, Algorithm 7.2.1, Steps 2–3, p. 375: one pass on the index pair `(i_min, i_max)`. -/
noncomputable def bsStep (g : ℕ → ℝ) (q : ℕ × ℕ) : ℕ × ℕ :=
  if g ((q.1 + q.2) / 2) < g ((q.1 + q.2) / 2 + 1) then ((q.1 + q.2) / 2, q.2)
  else (q.1, (q.1 + q.2) / 2 + 1)

/-- The two possible outcomes of a pass. -/
theorem bsStep_cases (g : ℕ → ℝ) (a b : ℕ) :
    bsStep g (a, b) = ((a + b) / 2, b) ∨ bsStep g (a, b) = (a, (a + b) / 2 + 1) := by
  unfold bsStep
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A pass on an interval with `i_max − i_min ≥ 3` leaves an interval inside the old one with
`2 ≤ i_max − i_min`, of length at most the old one minus one; with `m = i_max − i_min − 1`,
the new `m′` satisfies `⌊m/2⌋ ≤ m′ ≤ ⌈m/2⌉`. -/
theorem bsStep_gap (g : ℕ → ℝ) {a b : ℕ} (h : a + 3 ≤ b) :
    a ≤ (bsStep g (a, b)).1 ∧ (bsStep g (a, b)).2 ≤ b ∧
      (bsStep g (a, b)).1 + 2 ≤ (bsStep g (a, b)).2 ∧
      (bsStep g (a, b)).2 - (bsStep g (a, b)).1 < b - a ∧
      (b - a - 1) / 2 ≤ (bsStep g (a, b)).2 - (bsStep g (a, b)).1 - 1 ∧
      (bsStep g (a, b)).2 - (bsStep g (a, b)).1 - 1 ≤ (b - a) / 2 := by
  rcases bsStep_cases g a b with e | e <;> rw [e] <;> dsimp only <;> omega

/-- The book's Step 3 keeps a peak inside the interval. -/
theorem bsStep_peak {g : ℕ → ℝ} {A B p a b : ℕ} (hp : HasPeak g A B p) (hAa : A ≤ a)
    (hbB : b ≤ B) (hab : a + 1 ≤ b) (hap : a ≤ p) (hpb : p ≤ b) :
    (bsStep g (a, b)).1 ≤ p ∧ p ≤ (bsStep g (a, b)).2 := by
  unfold bsStep
  dsimp only
  split_ifs with hlt
  · refine ⟨?_, hpb⟩
    by_contra hcon
    push Not at hcon
    have := hp.2.2.2 ((a + b) / 2) (by omega) (by omega)
    linarith
  · refine ⟨hap, ?_⟩
    by_contra hcon
    push Not at hcon
    have := hp.2.2.1 ((a + b) / 2) (by omega) (by omega)
    exact hlt this

/-- HM, Algorithm 7.2.1, Step 4, p. 375: the best of the three points `i, i + 1, i + 2`. -/
noncomputable def best3 (g : ℕ → ℝ) (a : ℕ) : ℕ :=
  if g (a + 1) ≤ g a ∧ g (a + 2) ≤ g a then a else if g (a + 2) ≤ g (a + 1) then a + 1 else a + 2

theorem best3_spec (g : ℕ → ℝ) (a : ℕ) :
    a ≤ best3 g a ∧ best3 g a ≤ a + 2 ∧ ∀ j, a ≤ j → j ≤ a + 2 → g j ≤ g (best3 g a) := by
  unfold best3
  split_ifs with h1 h2
  · refine ⟨le_rfl, by omega, fun j hj hj' => ?_⟩
    rcases (by omega : j = a ∨ j = a + 1 ∨ j = a + 2) with rfl | rfl | rfl
    · exact le_rfl
    · exact h1.1
    · exact h1.2
  · refine ⟨by omega, by omega, fun j hj hj' => ?_⟩
    rcases (by omega : j = a ∨ j = a + 1 ∨ j = a + 2) with rfl | rfl | rfl
    · by_contra hc
      push Not at hc
      exact h1 ⟨hc.le, by linarith⟩
    · exact le_rfl
    · exact h2
  · refine ⟨by omega, le_rfl, fun j hj hj' => ?_⟩
    push Not at h2
    rcases (by omega : j = a ∨ j = a + 1 ∨ j = a + 2) with rfl | rfl | rfl
    · by_contra hc
      push Not at hc
      exact h1 ⟨by linarith, by linarith⟩
    · exact h2.le
    · exact le_rfl

/-- The final choice among the at most three points `[a, b]`, `b ≤ a + 2`. -/
noncomputable def bestOf (g : ℕ → ℝ) (a b : ℕ) : ℕ :=
  if b ≤ a then a else if b = a + 1 then (if g a < g b then b else a) else best3 g a

theorem bestOf_spec (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ a + 2) :
    a ≤ bestOf g a b ∧ bestOf g a b ≤ b ∧ ∀ j, a ≤ j → j ≤ b → g j ≤ g (bestOf g a b) := by
  unfold bestOf
  split_ifs with h1 h2 h3
  · refine ⟨le_rfl, hab, fun j hj hj' => ?_⟩
    rw [show j = a by omega]
  · refine ⟨by omega, le_rfl, fun j hj hj' => ?_⟩
    rcases (by omega : j = a ∨ j = b) with rfl | rfl
    · exact h3.le
    · exact le_rfl
  · refine ⟨le_rfl, by omega, fun j hj hj' => ?_⟩
    push Not at h3
    rcases (by omega : j = a ∨ j = b) with rfl | rfl
    · exact le_rfl
    · exact h3
  · have hb2 : b = a + 2 := by omega
    subst hb2
    exact best3_spec g a

/-- HM, Algorithm 7.2.1, corrected: test the stopping condition before Step 2, and at the end
choose the best of the (at most three) remaining points. -/
noncomputable def bsSearch (g : ℕ → ℝ) (a b : ℕ) : ℕ :=
  if _h : b ≤ a + 2 then bestOf g a b else bsSearch g (bsStep g (a, b)).1 (bsStep g (a, b)).2
termination_by b - a
decreasing_by exact (bsStep_gap g (by omega)).2.2.2.1

/-- The number of passes (Steps 2–3) the search makes. -/
noncomputable def bsSteps (g : ℕ → ℝ) (a b : ℕ) : ℕ :=
  if h : b ≤ a + 2 then 0 else bsSteps g (bsStep g (a, b)).1 (bsStep g (a, b)).2 + 1
termination_by b - a
decreasing_by exact (bsStep_gap g (by omega)).2.2.2.1

/-- HM, Algorithm 7.2.1, corrected, p. 375: for `a ≤ b` inside `[A, B]` and a peak `p` of `g`
on `[A, B]` with `a ≤ p ≤ b`, the search returns an index of `[a, b]` at which `g` is maximal
on `[A, B]`. -/
theorem bsSearch_spec {g : ℕ → ℝ} {A B p : ℕ} (hp : HasPeak g A B p) :
    ∀ a b, A ≤ a → b ≤ B → a ≤ p → p ≤ b →
      a ≤ bsSearch g a b ∧ bsSearch g a b ≤ b ∧
        ∀ j, A ≤ j → j ≤ B → g j ≤ g (bsSearch g a b) := by
  intro a b
  induction _hd : b - a using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
  intro hAa hbB hap hpb
  rw [bsSearch]
  split_ifs with hb
  · obtain ⟨h1, h2, h3⟩ := bestOf_spec g (le_trans hap hpb) hb
    refine ⟨h1, h2, fun j hj hj' => le_trans (gridsearch_peak_max hp j hj hj') ?_⟩
    exact h3 p hap hpb
  · push Not at hb
    obtain ⟨g1, g2, g3, g4, -, -⟩ := bsStep_gap g (show a + 3 ≤ b by omega)
    obtain ⟨q1, q2⟩ := bsStep_peak hp hAa hbB (by omega) hap hpb
    obtain ⟨r1, r2, r3⟩ := ih _ (by omega) _ _ rfl (by omega) (by omega) q1 q2
    exact ⟨by omega, by omega, r3⟩

/-- **Algorithm 7.2.1, corrected** (HM, p. 375): on a grid of `n ≥ 1` points and for a sequence
`g` with a peak on `[1, n]` (for instance any concave sequence), the corrected binary search
terminates and returns a maximiser of `g` on `[1, n]`. -/
theorem algorithm_7_2_1_correct {g : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hg : IsConcaveSeq g 1 n) :
    1 ≤ bsSearch g 1 n ∧ bsSearch g 1 n ≤ n ∧
      ∀ j, 1 ≤ j → j ≤ n → g j ≤ g (bsSearch g 1 n) := by
  obtain ⟨p, hp⟩ := gridsearch_concave_hasPeak hn hg
  exact bsSearch_spec hp 1 n le_rfl le_rfl hp.1 hp.2.1

/-- Upper bound on the number of passes: if `b − a − 1 ≤ 2ᵏ` then at most `k` passes. -/
theorem bsSteps_le (g : ℕ → ℝ) (k : ℕ) : ∀ a b, b - a - 1 ≤ 2 ^ k → bsSteps g a b ≤ k := by
  induction k with
  | zero =>
    intro a b h
    have hb : b ≤ a + 2 := by simp at h; omega
    rw [bsSteps]
    simp only [hb, ↓reduceDIte, le_refl]
  | succ k ih =>
    intro a b h
    rw [bsSteps]
    split_ifs with hb
    · omega
    · push Not at hb
      obtain ⟨-, -, -, -, -, g6⟩ := bsStep_gap g (show a + 3 ≤ b by omega)
      have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have := ih (bsStep g (a, b)).1 (bsStep g (a, b)).2 (by omega)
      omega

/-- Lower bound on the number of passes: if `2ᵏ ≤ b − a − 1` then at least `k` passes. -/
theorem bsSteps_ge (g : ℕ → ℝ) (k : ℕ) : ∀ a b, 2 ^ k ≤ b - a - 1 → k ≤ bsSteps g a b := by
  induction k with
  | zero => intro a b _; exact Nat.zero_le _
  | succ k ih =>
    intro a b h
    have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hb : ¬ b ≤ a + 2 := by omega
    rw [bsSteps]
    simp only [hb, ↓reduceDIte]
    obtain ⟨-, -, -, -, g5, -⟩ := bsStep_gap g (show a + 3 ≤ b by omega)
    have := ih (bsStep g (a, b)).1 (bsStep g (a, b)).2 (by omega)
    omega

/-- The book's iteration (Step 4 after Step 3) from an interval with `i_max − i_min ≥ 3`
reaches `i_max − i_min = 2` for the first time after exactly `bsSteps` passes, and the
corrected search returns the best of the three final points. -/
theorem bsSteps_printed (g : ℕ → ℝ) :
    ∀ a b, a + 3 ≤ b →
      1 ≤ bsSteps g a b ∧
      ((bsStep g)^[bsSteps g a b] (a, b)).1 + 2 = ((bsStep g)^[bsSteps g a b] (a, b)).2 ∧
      (∀ j, j < bsSteps g a b →
        ((bsStep g)^[j] (a, b)).1 + 3 ≤ ((bsStep g)^[j] (a, b)).2) ∧
      bsSearch g a b = best3 g ((bsStep g)^[bsSteps g a b] (a, b)).1 := by
  intro a b
  induction _hd : b - a using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
  intro hab
  obtain ⟨g1, g2, g3, g4, -, -⟩ := bsStep_gap g hab
  set q := bsStep g (a, b) with hq
  have hb : ¬ b ≤ a + 2 := by omega
  have hS : bsSteps g a b = bsSteps g q.1 q.2 + 1 := by
    rw [bsSteps]
    simp only [hb, ↓reduceDIte, hq]
  have hR : bsSearch g a b = bsSearch g q.1 q.2 := by
    rw [bsSearch]
    simp only [hb, ↓reduceDIte, hq]
  have hit : ∀ j, (bsStep g)^[j + 1] (a, b) = (bsStep g)^[j] (q.1, q.2) := by
    intro j
    rw [Function.iterate_succ_apply]
  by_cases hq2 : q.2 ≤ q.1 + 2
  · -- the next interval already has `i_max − i_min = 2`
    have h0 : bsSteps g q.1 q.2 = 0 := by
      rw [bsSteps]
      simp only [hq2, ↓reduceDIte]
    have hbest : bsSearch g q.1 q.2 = best3 g q.1 := by
      have n1 : ¬ q.2 ≤ q.1 := by omega
      have n2 : ¬ q.2 = q.1 + 1 := by omega
      rw [bsSearch]
      simp only [hq2, ↓reduceDIte, bestOf, n1, n2, ↓reduceIte]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hS, h0, hit]; simp; omega
    · intro j hj
      rw [hS, h0] at hj
      rw [show j = 0 by omega]
      simpa using hab
    · rw [hR, hbest, hS, h0, hit]; rfl
  · push Not at hq2
    obtain ⟨i1, i2, i3, i4⟩ := ih _ (by omega) q.1 q.2 rfl (by omega)
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hS, hit]; exact i2
    · intro j hj
      rcases j with _ | j
      · simpa using hab
      · rw [hit]
        exact i3 j (by omega)
    · rw [hR, i4, hS, hit]

/-- **Algorithm 7.2.1 as printed, `n ≥ 4`** (HM, p. 375): the iteration stops (reaches
`i_max − i_min = 2` for the first time) after `k = bsSteps ≥ 1` passes, and the point chosen in
Step 4 maximises every concave sequence on `[1, n]`. -/
theorem algorithm_7_2_1_printed_correct {g : ℕ → ℝ} {n : ℕ} (hn : 4 ≤ n)
    (hg : IsConcaveSeq g 1 n) :
    ∃ k, 1 ≤ k ∧ ((bsStep g)^[k] (1, n)).1 + 2 = ((bsStep g)^[k] (1, n)).2 ∧
      (∀ j, 1 ≤ j → j < k → ((bsStep g)^[j] (1, n)).2 ≠ ((bsStep g)^[j] (1, n)).1 + 2) ∧
      ∀ i, 1 ≤ i → i ≤ n → g i ≤ g (best3 g ((bsStep g)^[k] (1, n)).1) := by
  obtain ⟨h1, h2, h3, h4⟩ := bsSteps_printed g 1 n (by omega)
  refine ⟨bsSteps g 1 n, h1, h2, fun j _ hj => ?_, ?_⟩
  · have := h3 j hj
    omega
  · rw [← h4]
    exact (algorithm_7_2_1_correct (by omega) hg).2.2

/-- **Algorithm 7.2.1 as printed never stops for `n = 2`** (HM, p. 375): every pass returns
`(i_min, i_max) = (1, 2)`, so `i_max − i_min = 2` never holds. -/
theorem algorithm_7_2_1_printed_loops_two (g : ℕ → ℝ) (k : ℕ) :
    (bsStep g)^[k] (1, 2) = (1, 2) := by
  have hfix : bsStep g (1, 2) = (1, 2) := by
    unfold bsStep
    split_ifs <;> rfl
  exact Function.iterate_fixed hfix k

/-- **Algorithm 7.2.1 as printed never stops for `n = 3` when `f(x₃) > f(x₂)`** (HM, p. 375):
after the first pass the interval is `(2, 3)` forever. -/
theorem algorithm_7_2_1_printed_loops_three {g : ℕ → ℝ} (h : g 2 < g 3) (k : ℕ) :
    (bsStep g)^[k + 1] (1, 3) = (2, 3) := by
  have h1 : bsStep g (1, 3) = (2, 3) := by
    unfold bsStep
    simp only [show (1 + 3) / 2 = 2 by rfl, show 2 + 1 = 3 by rfl, h, ↓reduceIte]
  have hfix : bsStep g (2, 3) = (2, 3) := by
    unfold bsStep
    simp only [show (2 + 3) / 2 = 2 by rfl, show 2 + 1 = 3 by rfl, h, ↓reduceIte]
  rw [Function.iterate_succ_apply, h1]
  exact Function.iterate_fixed hfix k

/-- The failing case `n = 3`, `f(x₃) > f(x₂)` occurs for strictly concave sequences, e.g.
`g(i) = −(i − 5)²`. -/
theorem algorithm_7_2_1_printed_loops_three_concave :
    ∃ g : ℕ → ℝ, (∀ i, g (i + 2) - g (i + 1) < g (i + 1) - g i) ∧ g 2 < g 3 ∧
      ∀ k, (bsStep g)^[k + 1] (1, 3) = (2, 3) := by
  refine ⟨fun i => -((i : ℝ) - 5) ^ 2, fun i => ?_, by norm_num, fun k => ?_⟩
  · push_cast; nlinarith
  · exact algorithm_7_2_1_printed_loops_three (by norm_num) k

/-- HM, p. 375, "at most `log₂(n)` steps" is false as stated: for `n = 7` and the concave
sequence `g(i) = −(i − 3)²` the search needs three passes, and `log₂ 7 < 3`. -/
theorem algorithm_7_2_1_kremer_counterexample :
    bsSteps (fun i => -((i : ℝ) - 3) ^ 2) 1 7 = 3 ∧ Real.logb 2 7 < 3 := by
  refine ⟨?_, ?_⟩
  · have s1 : bsStep (fun i => -((i : ℝ) - 3) ^ 2) (1, 7) = (1, 5) := by
      unfold bsStep; norm_num
    have s2 : bsStep (fun i => -((i : ℝ) - 3) ^ 2) (1, 5) = (1, 4) := by
      unfold bsStep; norm_num
    have s3 : bsStep (fun i => -((i : ℝ) - 3) ^ 2) (1, 4) = (2, 4) := by
      unfold bsStep; norm_num
    rw [bsSteps]
    simp only [show ¬ (7 ≤ 1 + 2) by norm_num, ↓reduceDIte, s1]
    rw [bsSteps]
    simp only [show ¬ (5 ≤ 1 + 2) by norm_num, ↓reduceDIte, s2]
    rw [bsSteps]
    simp only [show ¬ (4 ≤ 1 + 2) by norm_num, ↓reduceDIte, s3]
    rw [bsSteps]
    simp only [show (4 ≤ 2 + 2) by norm_num, ↓reduceDIte]
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num

/-- HM, p. 375, the number of passes is `⌈log₂ n⌉` at most: with `n − 2 ≤ 2ᵏ` the search makes
at most `k` passes. -/
theorem algorithm_7_2_1_log_bound (g : ℕ → ℝ) {n k : ℕ} (h : n - 2 ≤ 2 ^ k) :
    bsSteps g 1 n ≤ k :=
  bsSteps_le g k 1 n (by omega)

/-- HM, p. 375: "instead of 1000 function evaluations, a binary search requires no more than
13". For `n = 1000` the search makes 9 or 10 passes, each evaluating `f` at two points, so at
least 18 evaluations; the 13 bounds the passes, not the evaluations. -/
theorem algorithm_7_2_1_thousand (g : ℕ → ℝ) :
    9 ≤ bsSteps g 1 1000 ∧ bsSteps g 1 1000 ≤ 10 ∧ 13 < 2 * bsSteps g 1 1000 :=
  have h1 := bsSteps_ge g 9 1 1000 (by norm_num)
  have h2 := bsSteps_le g 10 1 1000 (by norm_num)
  ⟨h1, h2, by omega⟩

end HM.ValueFunctionIteration
