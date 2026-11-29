/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSNoCommitment.PathValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The consumption distribution

LS, §22.6, pp. 945–948. The states are `Fin (n + 1)` ordered by the endowment, the consumption
intervals `[lo s, hi s]` are ordered as in (22.4.4) (`lo`, `hi` monotone), and consumption follows
the interval rule `clampC`. Then `c_min = min_j c̄_j = hi 0` and `c_max = max_j c̲_j = lo S`.

Proved: (22.6.1) and the criterion for a first-best sustainable allocation, `c_min ≥ c_max`
(`eq_22_6_1`, `cd_first_best_iff`); the ranges (22.6.2a,b) (`eq_22_6_2a`, `eq_22_6_2b`); with
first-best allocations, monotone convergence (22.6.3a,b) (`eq_22_6_3a`, `eq_22_6_3b`), absorption
at `c_max` as soon as `y_S` is drawn (`cd_absorb`), and the probability of not yet being absorbed
after `t` periods is at most `(1 − Π_S)^t → 0` (`cd_not_absorbed`, `cd_absorb_prob`,
`cd_absorb_tendsto`); without first-best allocations, the ergodic set (22.6.4) is invariant
(`eq_22_6_4`), is entered from any initial consumption (`cd_enter`), and the state `S` resets
consumption to `c_max` from anywhere in it (`cd_last_const`), which makes the invariant
distribution of any such chain on a finite set **unique** (`cd_invariant_unique`); under autarky
the rule returns the endowment (`cd_autarky`).
-/

namespace LS.NoCommitment

open Finset

variable {n : ℕ}

/-- LS, (22.6.1a,b), p. 945: with ordered intervals, `c_min = min_j c̄_j = c̄_1` and
`c_max = max_j c̲_j = c̲_S`. -/
theorem eq_22_6_1 {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi) :
    (∀ s, hi 0 ≤ hi s) ∧ (∀ s, lo s ≤ lo (Fin.last n)) :=
  ⟨fun s => hhi (Fin.zero_le s), fun s => hlo (Fin.le_last s)⟩

/-- LS, §22.6.1, p. 945: a constant consumption level lies in every interval (a first-best
sustainable allocation exists) if and only if `c_min ≥ c_max`. -/
theorem cd_first_best_iff {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi) :
    (∃ c, ∀ s, c ∈ Set.Icc (lo s) (hi s)) ↔ lo (Fin.last n) ≤ hi 0 := by
  constructor
  · rintro ⟨c, hc⟩
    exact (hc (Fin.last n)).1.trans (hc 0).2
  · intro h
    exact ⟨lo (Fin.last n), fun s => ⟨hlo (Fin.le_last s), h.trans (hhi (Fin.zero_le s))⟩⟩

/-- LS, (22.6.2a), p. 946: if `c ≤ c_max` then `c' ∈ [min{c, c_min}, c_max]`. -/
theorem eq_22_6_2a {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi)
    {c : ℝ} (hc : c ≤ lo (Fin.last n)) (s : Fin (n + 1)) :
    clampC lo hi s c ∈ Set.Icc (min c (hi 0)) (lo (Fin.last n)) := by
  unfold clampC
  exact ⟨(min_le_min_left c (hhi (Fin.zero_le s))).trans (le_max_right _ _),
    max_le (hlo (Fin.le_last s)) ((min_le_left _ _).trans hc)⟩

/-- LS, (22.6.2b), p. 946: if `c ≥ c_min` then `c' ∈ [c_min, max{c, c_max}]`. -/
theorem eq_22_6_2b {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi)
    {c : ℝ} (hc : hi 0 ≤ c) (s : Fin (n + 1)) :
    clampC lo hi s c ∈ Set.Icc (hi 0) (max c (lo (Fin.last n))) := by
  unfold clampC
  exact ⟨(le_min hc (hhi (Fin.zero_le s))).trans (le_max_right _ _),
    max_le ((hlo (Fin.le_last s)).trans (le_max_right _ _))
      ((min_le_left _ _).trans (le_max_left _ _))⟩

/-- LS, (22.6.3a), p. 947: with first-best allocations (`c_min ≥ c_max`) and `c ≤ c_max`,
consumption weakly rises, `c' ∈ [c, c_max]`, and the draw `y_S` sends it to `c_max`. -/
theorem eq_22_6_3a {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi)
    (hlh : ∀ s, lo s ≤ hi s) (hfb : lo (Fin.last n) ≤ hi 0) {c : ℝ}
    (hc : c ≤ lo (Fin.last n)) :
    (∀ s, clampC lo hi s c ∈ Set.Icc c (lo (Fin.last n))) ∧
      clampC lo hi (Fin.last n) c = lo (Fin.last n) := by
  refine ⟨fun s => ⟨?_, (eq_22_6_2a hlo hhi hc s).2⟩, ?_⟩
  · unfold clampC
    rw [min_eq_left (hc.trans (hfb.trans (hhi (Fin.zero_le s))))]
    exact le_max_right _ _
  · unfold clampC
    rw [min_eq_left (hc.trans (hlh _)), max_eq_left hc]

/-- LS, (22.6.3b), p. 947: with first-best allocations and `c ≥ c_min`, consumption weakly falls,
`c' ∈ [c_min, c]`, and the draw `y_1` sends it to `c_min`. -/
theorem eq_22_6_3b {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi)
    (hlh : ∀ s, lo s ≤ hi s) (hfb : lo (Fin.last n) ≤ hi 0) {c : ℝ} (hc : hi 0 ≤ c) :
    (∀ s, clampC lo hi s c ∈ Set.Icc (hi 0) c) ∧ clampC lo hi 0 c = hi 0 := by
  refine ⟨fun s => ⟨(eq_22_6_2b hlo hhi hc s).1, ?_⟩, ?_⟩
  · unfold clampC
    exact max_le ((hlo (Fin.le_last s)).trans (hfb.trans hc)) (min_le_left _ _)
  · unfold clampC
    rw [min_eq_right hc, max_eq_right (hlh 0)]

/-- The consumption path driven by the state sequence `h` from the implicit level `c₀`. -/
def cpath (lo hi : Fin (n + 1) → ℝ) (h : ℕ → Fin (n + 1)) (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | t + 1 => clampC lo hi (h t) (cpath lo hi h c₀ t)

/-- LS, §22.6.2, p. 947: with first-best allocations and `c₀ ≤ c_max`, the path is nondecreasing
and bounded by `c_max`. -/
theorem cd_path_monotone {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi)
    (hlh : ∀ s, lo s ≤ hi s) (hfb : lo (Fin.last n) ≤ hi 0) (h : ℕ → Fin (n + 1)) {c₀ : ℝ}
    (hc : c₀ ≤ lo (Fin.last n)) :
    Monotone (cpath lo hi h c₀) ∧ ∀ t, cpath lo hi h c₀ t ≤ lo (Fin.last n) := by
  have hb : ∀ t, cpath lo hi h c₀ t ≤ lo (Fin.last n) := by
    intro t
    induction t with
    | zero => exact hc
    | succ t ih => exact ((eq_22_6_3a hlo hhi hlh hfb ih).1 (h t)).2
  refine ⟨monotone_nat_of_le_succ fun t => ((eq_22_6_3a hlo hhi hlh hfb (hb t)).1 (h t)).1, hb⟩

/-- LS, §22.6.2, p. 947: `c_max` is absorbing and is reached as soon as `y_S` is drawn. -/
theorem cd_absorb {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi)
    (hlh : ∀ s, lo s ≤ hi s) (hfb : lo (Fin.last n) ≤ hi 0) {h : ℕ → Fin (n + 1)} {c₀ : ℝ}
    (hc : c₀ ≤ lo (Fin.last n)) {τ : ℕ} (hτ : h τ = Fin.last n) :
    ∀ t, τ < t → cpath lo hi h c₀ t = lo (Fin.last n) := by
  intro t ht
  induction t with
  | zero => exact absurd ht (Nat.not_lt_zero _)
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h1 | h1
    · change clampC lo hi (h t) (cpath lo hi h c₀ t) = _
      rw [ih h1]
      unfold clampC
      rw [min_eq_left (hfb.trans (hhi (Fin.zero_le _))), max_eq_right (hlo (Fin.le_last _))]
    · subst h1
      change clampC lo hi (h τ) (cpath lo hi h c₀ τ) = _
      rw [hτ]
      exact (eq_22_6_3a hlo hhi hlh hfb ((cd_path_monotone hlo hhi hlh hfb h hc).2 τ)).2

/-- The probability that `y_S` has not been drawn in the first `t` i.i.d. periods is
`(1 − Π_S)^t`. -/
theorem cd_not_absorbed {p : Fin (n + 1) → ℝ} (hsum : ∑ s, p s = 1) (t : ℕ) :
    ∑ h : Fin t → Fin (n + 1), (∏ i, p (h i)) * (if ∀ i, h i ≠ Fin.last n then 1 else 0) =
      (1 - p (Fin.last n)) ^ t := by
  have h1 : ∀ h : Fin t → Fin (n + 1), (∏ i, p (h i)) *
      (if ∀ i, h i ≠ Fin.last n then (1 : ℝ) else 0) =
      ∏ i, (p (h i) * if h i ≠ Fin.last n then 1 else 0) := by
    intro h
    rw [prod_mul_distrib]
    congr 1
    split_ifs with hh
    · exact (prod_eq_one fun i _ => by simp [hh i]).symm
    · obtain ⟨i, hi⟩ := not_forall.mp hh
      exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  simp only [h1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    (fun _ s => p s * if s ≠ Fin.last n then (1 : ℝ) else 0)]
  rw [prod_const, card_univ, Fintype.card_fin]
  congr 1
  have hs : ∀ s, p s * (if s ≠ Fin.last n then (1 : ℝ) else 0) =
      p s - if s = Fin.last n then p s else 0 := by
    intro s
    by_cases h : s = Fin.last n <;> simp [h]
  rw [sum_congr rfl (fun s _ => hs s), sum_sub_distrib, sum_ite_eq', hsum]
  simp

/-- The state sequence extending a finite history by the first state. -/
def histExt {t : ℕ} (h : Fin t → Fin (n + 1)) : ℕ → Fin (n + 1) :=
  fun i => if hi : i < t then h ⟨i, hi⟩ else 0

/-- LS, §22.6.2, p. 947: with first-best allocations and `c₀ ≤ c_max`, the probability that
consumption at `t` differs from `c_max` is at most `(1 − Π_S)^t`. -/
theorem cd_absorb_prob {lo hi p : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi)
    (hlh : ∀ s, lo s ≤ hi s) (hfb : lo (Fin.last n) ≤ hi 0) (hp : ∀ s, 0 ≤ p s)
    (hsum : ∑ s, p s = 1) {c₀ : ℝ} (hc : c₀ ≤ lo (Fin.last n)) (t : ℕ) :
    ∑ h : Fin t → Fin (n + 1), (∏ i, p (h i)) *
      (if cpath lo hi (histExt h) c₀ t ≠ lo (Fin.last n) then 1 else 0) ≤
      (1 - p (Fin.last n)) ^ t := by
  rw [← cd_not_absorbed hsum t]
  refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hp _)
  by_cases hne : cpath lo hi (histExt h) c₀ t ≠ lo (Fin.last n)
  · have hall : ∀ i, h i ≠ Fin.last n := by
      intro i hi
      apply hne
      refine cd_absorb hlo hhi hlh hfb hc (τ := i.val) ?_ t i.isLt
      simp [histExt, i.isLt, hi]
    simp [hne, hall]
  · simp only [hne, ite_false]
    split_ifs <;> norm_num

/-- LS, §22.6.2, p. 947: the bound `(1 − Π_S)^t` tends to zero when `Π_S > 0`, so consumption
reaches `c_max` in finite time with probability one. -/
theorem cd_absorb_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Filter.Tendsto (fun t : ℕ => (1 - q) ^ t) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-- LS, (22.6.4), p. 948: without first-best allocations (`c_min ≤ c_max`), the interval
`[c_min, c_max]` and the ergodic set `[c_min, c_max] ∩ {c̲_j, c̄_j}` are invariant under the
interval rule. -/
theorem eq_22_6_4 {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi)
    {c : ℝ} (hc : c ∈ Set.Icc (hi 0) (lo (Fin.last n))) (s : Fin (n + 1)) :
    clampC lo hi s c ∈ Set.Icc (hi 0) (lo (Fin.last n)) ∧
      ((∃ j, c = lo j ∨ c = hi j) → ∃ j, clampC lo hi s c = lo j ∨ clampC lo hi s c = hi j) := by
  refine ⟨⟨(eq_22_6_2b hlo hhi hc.1 s).1, (eq_22_6_2a hlo hhi hc.2 s).2⟩, fun ⟨j, hj⟩ => ?_⟩
  unfold clampC
  rcases le_total (lo s) (min c (hi s)) with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total c (hi s) with h2 | h2
    · rw [min_eq_left h2]; exact ⟨j, hj⟩
    · rw [min_eq_right h2]; exact ⟨s, Or.inr rfl⟩
  · rw [max_eq_left h1]; exact ⟨s, Or.inl rfl⟩

/-- LS, §22.6.3, p. 948: from any consumption level, the draws `y_1` then `y_S` take consumption
to `c_max` in the ergodic set (when `c_min ≤ c_max`). -/
theorem cd_enter {lo hi : Fin (n + 1) → ℝ} (hlh : ∀ s, lo s ≤ hi s)
    (hnfb : hi 0 ≤ lo (Fin.last n)) (c : ℝ) :
    clampC lo hi (Fin.last n) (clampC lo hi 0 c) = lo (Fin.last n) := by
  have h1 : clampC lo hi 0 c ≤ lo (Fin.last n) := by
    unfold clampC
    exact (max_le (hlh 0) (min_le_right _ _)).trans hnfb
  unfold clampC at h1 ⊢
  rw [min_eq_left (h1.trans (hlh _)), max_eq_left h1]

/-- LS, §22.6.3, p. 948: on `c ≤ c_max` the state `S` sends every consumption level to `c_max`. -/
theorem cd_last_const {lo hi : Fin (n + 1) → ℝ} (hlh : ∀ s, lo s ≤ hi s) {c : ℝ}
    (hc : c ≤ lo (Fin.last n)) : clampC lo hi (Fin.last n) c = lo (Fin.last n) := by
  unfold clampC
  rw [min_eq_left (hc.trans (hlh _)), max_eq_left hc]

/-- LS, §22.6.3, p. 948: if autarky is the only sustainable allocation (`c̲_j = c̄_j = y_j`), the
interval rule returns the endowment, so the ergodic set is `{y_j}`. -/
theorem cd_autarky {lo hi y : Fin (n + 1) → ℝ} (hl : lo = y) (hh : hi = y) (s : Fin (n + 1))
    (c : ℝ) : clampC lo hi s c = y s := by
  subst hl hh
  unfold clampC
  exact max_eq_left (min_le_right _ _)

/-- The transition of a finite-state chain that applies the map `f s` with probability `p s`. -/
def pushK {m : ℕ} {E : Type*} [Fintype E] [DecidableEq E] (p : Fin m → ℝ)
    (f : Fin m → E → E) (μ : E → ℝ) : E → ℝ :=
  fun e => ∑ s, p s * ∑ x, if f s x = e then μ x else 0

/-- LS, §22.6.3, p. 948, "a unique asymptotic distribution": if some state `s₀` with
`Π_{s₀} > 0` sends every point to the same point (as `y_S` sends every point of the ergodic set to
`c_max`, `cd_last_const`), any two invariant distributions with the same mass coincide. -/
theorem cd_invariant_unique {m : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {p : Fin m → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {f : Fin m → E → E} {s₀ : Fin m}
    (hs₀ : 0 < p s₀) {e₀ : E} (hconst : ∀ x, f s₀ x = e₀) {μ ν : E → ℝ}
    (hμ : pushK p f μ = μ) (hν : pushK p f ν = ν) (hmass : ∑ e, μ e = ∑ e, ν e) : μ = ν := by
  set d : E → ℝ := fun e => μ e - ν e with hd
  have hdK : ∀ e, d e = ∑ s, p s * ∑ x, if f s x = e then d x else 0 := by
    intro e
    have h1 := congrFun hμ e
    have h2 := congrFun hν e
    unfold pushK at h1 h2
    simp only [hd]
    rw [← h1, ← h2, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hd0 : ∑ x, d x = 0 := by simp only [hd, sum_sub_distrib, hmass, sub_self]
  set N := ∑ e, |d e| with hN
  have hterm : ∀ s, ∑ e, |∑ x, if f s x = e then d x else 0| ≤ if s = s₀ then 0 else N := by
    intro s
    split_ifs with hs
    · subst hs
      refine le_of_eq (sum_eq_zero fun e _ => ?_)
      simp only [hconst]
      by_cases he : e₀ = e <;> simp [he, hd0]
    · calc ∑ e, |∑ x, if f s x = e then d x else 0|
          ≤ ∑ e, ∑ x, if f s x = e then |d x| else 0 := by
            refine sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine sum_congr rfl fun x _ => ?_
            split_ifs <;> simp
        _ = N := by
            rw [sum_comm]
            refine sum_congr rfl fun x _ => ?_
            rw [sum_ite_eq]
            simp
  have hle : N ≤ (1 - p s₀) * N := by
    calc N = ∑ e, |∑ s, p s * ∑ x, if f s x = e then d x else 0| := by
          rw [hN]; exact sum_congr rfl fun e _ => by rw [← hdK e]
      _ ≤ ∑ e, ∑ s, p s * |∑ x, if f s x = e then d x else 0| := by
          refine sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine sum_congr rfl fun s _ => ?_
          rw [abs_mul, abs_of_nonneg (hp s)]
      _ = ∑ s, p s * ∑ e, |∑ x, if f s x = e then d x else 0| := by
          rw [sum_comm]; exact sum_congr rfl fun s _ => by rw [mul_sum]
      _ ≤ ∑ s, p s * (if s = s₀ then 0 else N) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hterm s) (hp s)
      _ = (1 - p s₀) * N := by
          simp only [mul_ite, mul_zero]
          rw [sum_ite, sum_const_zero, zero_add, ← sum_mul]
          congr 1
          rw [← hsum, ← sum_filter_add_sum_filter_not univ (fun s => s = s₀)]
          simp [filter_eq']
  have hN0 : N = 0 := by
    have hNn : 0 ≤ N := sum_nonneg fun e _ => abs_nonneg _
    nlinarith
  funext e
  have : |d e| = 0 := by
    have := (sum_eq_zero_iff_of_nonneg fun e _ => abs_nonneg (d e)).mp hN0 e (mem_univ e)
    exact this
  have := abs_eq_zero.mp this
  simp only [hd] at this
  linarith

end LS.NoCommitment
