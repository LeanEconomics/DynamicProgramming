/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSNoCommitment.Environment
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Order.Filter.Finite

/-!
# Values along the efficient consumption dynamics

LS, §22.4.1, pp. 938–940, §22.5, pp. 944–945, and §22.8, pp. 950–954. An efficient contract
moves the consumption of a type 1 household by the interval rule (22.4.3): with consumption
intervals `[lo s, hi s]` (the book's `[c̲_s, c̄_s]`), next period's consumption in state `s` is
`clampC lo hi s c = max (lo s) (min c (hi s))`. Given an implicit consumption level `c△`, the
type 1 value is the expected discounted utility along these dynamics; the type 2 value is the
same object with period utility `u(1 − ·)`:
`pathVal β p lo hi f c = Σ_t β^t (M^{t+1} f)(c)`, `(M g)(c) = Σ_s p_s g(clampC s c)`.
Thus `v(c△) = pathVal u c△` and `P(v(c△)) = pathVal (u(1 − ·)) c△`.

Proved: the three-region form of the rule (`eq_22_4_3`) and (22.8.1a) (`eq_22_8_1a`); the
partition (22.8.2) (`eq_22_8_2`); the recursion (22.8.3) (`eq_22_8_3`) and its solved form (22.8.4)
(`eq_22_8_4`, which is (22.8.5) for `f = u(1 − ·)`); monotonicity (`pv_monotone`) and
**continuity in `c△`** for every `c△`, not only at the partition changes (22.8.6)–(22.8.7)
(`pv_continuous`); the derivative (22.8.8) wherever `S_o(c△)` is nonempty and `c△` is not an
interval endpoint (`pv_hasDerivAt`, `eq_22_8_8`); the flat stretch (22.8.9) (`eq_22_8_9`) and the
kink of the frontier there (`pv_kink`); the ex ante gains at the two endpoints of §22.5
(`eq_22_5_low`, `eq_22_5_high`) and the symmetry of the values (22.9.1d) (`eq_22_9_1d`).

Departure: the book proves continuity case by case at the endpoints of the intervals; here the
value is a uniformly convergent series of continuous functions, which gives continuity at every
`c△` at once. The intervals `[lo s, hi s]` are data; that they are the Thomas–Worrall intervals
is the content of `LSNoCommitment.FOC` and `LSNoCommitment.Intervals`.
-/

namespace LS.NoCommitment

open Finset Filter Topology

variable {S : ℕ}

/-- The interval rule (22.4.3): next period's consumption `max (lo s) (min c (hi s))`. -/
def clampC (lo hi : Fin S → ℝ) (s : Fin S) (c : ℝ) : ℝ := max (lo s) (min c (hi s))

/-- The one-period averaging operator along the interval rule. -/
def avgOp (p lo hi : Fin S → ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun c => ∑ s, p s * g (clampC lo hi s c)

/-- Unfolding `avgOp` once. -/
theorem avgOp_apply (p lo hi : Fin S → ℝ) (g : ℝ → ℝ) (c : ℝ) :
    avgOp p lo hi g c = ∑ s, p s * g (clampC lo hi s c) := rfl

/-- The value of an efficient contract with implicit consumption `c` for period utility `f`. -/
noncomputable def pathVal (β : ℝ) (p lo hi : Fin S → ℝ) (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∑' t : ℕ, β ^ t * (avgOp p lo hi)^[t + 1] f c

/-- LS, (22.4.3), p. 940: the three regions of the interval rule. -/
theorem eq_22_4_3 {lo hi : Fin S → ℝ} (s : Fin S) (h : lo s ≤ hi s) (c : ℝ) :
    (c < lo s → clampC lo hi s c = lo s) ∧ (c ∈ Set.Icc (lo s) (hi s) → clampC lo hi s c = c) ∧
      (hi s < c → clampC lo hi s c = hi s) := by
  unfold clampC
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · rw [min_eq_left (by linarith), max_eq_left hc.le]
  · rw [min_eq_left hc.2, max_eq_right hc.1]
  · rw [min_eq_right hc.le, max_eq_right h]

/-- LS, (22.8.1a), p. 950: `c_s = c△ + max{0, c̲_s − c△} − max{0, c△ − c̄_s}`. -/
theorem eq_22_8_1a {lo hi : Fin S → ℝ} (s : Fin S) (h : lo s ≤ hi s) (c : ℝ) :
    clampC lo hi s c = c + max 0 (lo s - c) - max 0 (c - hi s) := by
  unfold clampC
  rcases le_or_gt c (lo s) with h1 | h1
  · rw [min_eq_left (h1.trans h), max_eq_left h1, max_eq_right (by linarith),
      max_eq_left (by linarith)]
    ring
  rcases le_or_gt c (hi s) with h2 | h2
  · rw [min_eq_left h2, max_eq_right h1.le, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h2.le, max_eq_right h, max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- LS, (22.8.2), p. 950: with nondegenerate intervals, each state lies in exactly one of
`S_o(c△) = {c△ ∈ (c̲_s, c̄_s)}`, `S_−(c△) = {c△ ≥ c̄_s}` and `S_+(c△) = {c△ ≤ c̲_s}`. -/
theorem eq_22_8_2 {lo hi : Fin S → ℝ} (s : Fin S) (h : lo s < hi s) (c : ℝ) :
    ((lo s < c ∧ c < hi s) ∨ hi s ≤ c ∨ c ≤ lo s) ∧ ¬ ((lo s < c ∧ c < hi s) ∧ hi s ≤ c) ∧
      ¬ ((lo s < c ∧ c < hi s) ∧ c ≤ lo s) ∧ ¬ (hi s ≤ c ∧ c ≤ lo s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h1 : lo s < c
    · by_cases h2 : c < hi s
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl (not_lt.mp h2))
    · exact Or.inr (Or.inr (not_lt.mp h1))
  · rintro ⟨⟨_, h2⟩, h3⟩; linarith
  · rintro ⟨⟨h1, _⟩, h3⟩; linarith
  · rintro ⟨h1, h2⟩; linarith

/-- The interval rule maps into any interval `[a, b]` containing the consumption intervals. -/
theorem pv_clampC_mem {lo hi : Fin S → ℝ} {a b : ℝ} (hlo : ∀ s, a ≤ lo s)
    (hhi : ∀ s, hi s ≤ b) (hlh : ∀ s, lo s ≤ hi s) (s : Fin S) (c : ℝ) :
    clampC lo hi s c ∈ Set.Icc a b := by
  unfold clampC
  exact ⟨(hlo s).trans (le_max_left _ _), max_le ((hlh s).trans (hhi s))
    ((min_le_right _ _).trans (hhi s))⟩

/-- The interval rule is monotone in the incoming consumption. -/
theorem pv_clampC_mono (lo hi : Fin S → ℝ) (s : Fin S) : Monotone (clampC lo hi s) :=
  fun _ _ h => max_le_max le_rfl (min_le_min_right _ h)

/-- The interval rule is continuous in the incoming consumption. -/
theorem pv_clampC_continuous (lo hi : Fin S → ℝ) (s : Fin S) : Continuous (clampC lo hi s) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Averaging along the interval rule preserves a bound on the values taken at the rule's
outputs. -/
theorem pv_avg_bound {p lo hi : Fin S → ℝ} (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    {g : ℝ → ℝ} {B : ℝ} (hB : ∀ s c, |g (clampC lo hi s c)| ≤ B) (c : ℝ) :
    |avgOp p lo hi g c| ≤ B := by
  unfold avgOp
  calc |∑ s, p s * g (clampC lo hi s c)| ≤ ∑ s, |p s * g (clampC lo hi s c)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, p s * B := by
        refine sum_le_sum fun s _ => ?_
        rw [abs_mul, abs_of_nonneg (hp s)]
        exact mul_le_mul_of_nonneg_left (hB s c) (hp s)
    _ = B := by rw [← sum_mul, hsum, one_mul]

/-- The iterates `M^{n+1} f` are bounded by any bound of `f` on the rule's outputs. -/
theorem pv_iterate_bound {p lo hi : Fin S → ℝ} (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    {f : ℝ → ℝ} {B : ℝ} (hB : ∀ s c, |f (clampC lo hi s c)| ≤ B) (n : ℕ) (c : ℝ) :
    |(avgOp p lo hi)^[n + 1] f c| ≤ B := by
  induction n generalizing c with
  | zero => exact pv_avg_bound hp hsum hB c
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact pv_avg_bound hp hsum (fun s c' => ih _) c

/-- The series defining `pathVal` converges. -/
theorem pv_summable {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {f : ℝ → ℝ} {B : ℝ}
    (hB : ∀ s c, |f (clampC lo hi s c)| ≤ B) (c : ℝ) :
    Summable fun t : ℕ => β ^ t * (avgOp p lo hi)^[t + 1] f c := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_left B) ?_
  intro t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
  exact mul_le_mul_of_nonneg_right (pv_iterate_bound hp hsum hB t c) (pow_nonneg hβ0 t)

/-- LS, (22.8.3), p. 950: `v(c△) = Σ_s p_s [f(c_s) + β v(c_s)]` with `c_s` given by the interval
rule (22.8.1). -/
theorem eq_22_8_3 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {f : ℝ → ℝ} {B : ℝ}
    (hB : ∀ s c, |f (clampC lo hi s c)| ≤ B) (c : ℝ) :
    pathVal β p lo hi f c = ∑ s, p s * (f (clampC lo hi s c) +
      β * pathVal β p lo hi f (clampC lo hi s c)) := by
  have hs := pv_summable hβ0 hβ1 hp hsum hB
  unfold pathVal
  rw [(hs c).tsum_eq_zero_add]
  have hstep : ∀ t : ℕ, β ^ (t + 1) * (avgOp p lo hi)^[t + 1 + 1] f c =
      ∑ s, β * (p s * (β ^ t * (avgOp p lo hi)^[t + 1] f (clampC lo hi s c))) := by
    intro t
    rw [Function.iterate_succ_apply', avgOp_apply, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    ring
  simp only [hstep]
  rw [Summable.tsum_finsetSum (fun s _ => ((hs _).mul_left (p s)).mul_left β)]
  simp only [tsum_mul_left]
  simp only [pow_zero, one_mul, zero_add, Function.iterate_one]
  unfold avgOp
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  ring

/-- Averaging along the interval rule maps functions monotone on `[a, b]` to monotone
functions. -/
theorem pv_avg_monotone {p lo hi : Fin S → ℝ} (hp : ∀ s, 0 ≤ p s) {a b : ℝ}
    (hD : ∀ s c, clampC lo hi s c ∈ Set.Icc a b) {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Icc a b)) :
    Monotone (avgOp p lo hi g) := by
  intro c c' hcc
  unfold avgOp
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (hg (hD s c) (hD s c') (pv_clampC_mono lo hi s hcc)) (hp s)

/-- LS, §22.8: the value `v(c△)` is nondecreasing in the implicit consumption `c△` when the period
utility is nondecreasing. -/
theorem pv_monotone {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {a b : ℝ}
    (hD : ∀ s c, clampC lo hi s c ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc a b))
    {B : ℝ} (hB : ∀ s c, |f (clampC lo hi s c)| ≤ B) :
    Monotone (pathVal β p lo hi f) := by
  have hit : ∀ n, Monotone ((avgOp p lo hi)^[n + 1] f) := by
    intro n
    induction n with
    | zero => exact pv_avg_monotone hp hD hf
    | succ n ih =>
      rw [Function.iterate_succ']
      exact pv_avg_monotone hp hD (ih.monotoneOn _)
  intro c c' hcc
  exact (pv_summable hβ0 hβ1 hp hsum hB c).tsum_le_tsum
    (fun t => mul_le_mul_of_nonneg_left (hit t hcc) (pow_nonneg hβ0 t))
    (pv_summable hβ0 hβ1 hp hsum hB c')

/-- Averaging along the interval rule maps functions continuous on `[a, b]` to continuous
functions. -/
theorem pv_avg_continuous (p lo hi : Fin S → ℝ) {a b : ℝ}
    (hD : ∀ s c, clampC lo hi s c ∈ Set.Icc a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) : Continuous (avgOp p lo hi g) := by
  unfold avgOp
  exact continuous_finsetSum _ fun s _ =>
    continuous_const.mul (hg.comp_continuous (pv_clampC_continuous lo hi s) (hD s))

/-- LS, §22.8.1, (22.8.6)–(22.8.7), p. 951: the value `v(c△)` (and likewise `P(v(c△))`) is
continuous in the implicit consumption level `c△`. -/
theorem pv_continuous {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {a b : ℝ}
    (hD : ∀ s c, clampC lo hi s c ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {B : ℝ} (hB : ∀ s c, |f (clampC lo hi s c)| ≤ B) :
    Continuous (pathVal β p lo hi f) := by
  have hit : ∀ n, Continuous ((avgOp p lo hi)^[n + 1] f) := by
    intro n
    induction n with
    | zero => exact pv_avg_continuous p lo hi hD hf
    | succ n ih =>
      rw [Function.iterate_succ']
      exact pv_avg_continuous p lo hi hD ih.continuousOn
  refine continuous_tsum (fun t => continuous_const.mul (hit t))
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_left B) fun t c => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm]
  exact mul_le_mul_of_nonneg_right (pv_iterate_bound hp hsum hB t c) (pow_nonneg hβ0 t)

/-- The set `S_o(c△)` of (22.8.2a): states whose interval contains `c△` in its interior. -/
noncomputable def soSet (lo hi : Fin S → ℝ) (c : ℝ) : Finset (Fin S) :=
  univ.filter fun s => lo s < c ∧ c < hi s

/-- LS, (22.8.4), p. 951 (and (22.8.5) with `f = u(1 − ·)`): solving (22.8.3) for `v(c△)`,
`(1 − β Σ_{S_o} p_s) v(c△) = f(c△) Σ_{S_o} p_s + Σ_{s ∉ S_o} p_s [f(c_s) + β v(c_s)]`. -/
theorem eq_22_8_4 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {f : ℝ → ℝ} {B : ℝ}
    (hB : ∀ s c, |f (clampC lo hi s c)| ≤ B) (c : ℝ) :
    (1 - β * ∑ s ∈ soSet lo hi c, p s) * pathVal β p lo hi f c =
      (∑ s ∈ soSet lo hi c, p s) * f c + ∑ s ∈ univ.filter (fun s => ¬ (lo s < c ∧ c < hi s)),
        p s * (f (clampC lo hi s c) + β * pathVal β p lo hi f (clampC lo hi s c)) := by
  have hrec := eq_22_8_3 hβ0 hβ1 hp hsum hB c
  rw [← sum_filter_add_sum_filter_not univ (fun s => lo s < c ∧ c < hi s)] at hrec
  have hin : ∑ s ∈ soSet lo hi c, p s * (f (clampC lo hi s c) +
      β * pathVal β p lo hi f (clampC lo hi s c)) =
      (∑ s ∈ soSet lo hi c, p s) * (f c + β * pathVal β p lo hi f c) := by
    rw [sum_mul]
    refine sum_congr rfl fun s hs => ?_
    have hs' := (mem_filter.mp hs).2
    have : clampC lo hi s c = c := by
      unfold clampC
      rw [min_eq_left hs'.2.le, max_eq_right hs'.1.le]
    rw [this]
  unfold soSet at hin ⊢
  rw [hin] at hrec
  linarith

/-- LS, (22.8.9), p. 954: if no consumption interval meets the stretch between `c` and `c'`
(every state sends both to the same endpoint), the value is the same at `c` and `c'`. -/
theorem eq_22_8_9 (β : ℝ) (p lo hi : Fin S → ℝ) (f : ℝ → ℝ) {c c' : ℝ}
    (h : ∀ s, clampC lo hi s c = clampC lo hi s c') :
    pathVal β p lo hi f c = pathVal β p lo hi f c' := by
  unfold pathVal
  congr 1
  funext t
  rw [Function.iterate_succ_apply']
  unfold avgOp
  simp only [h]

/-- The interval rule with two disjoint adjacent intervals: every `c` in the gap
`[c̄_k, c̲_{k+1}]` is sent to the same endpoint in each state (LS, p. 954). -/
theorem pv_gap_clamp {n : ℕ} {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hhi : Monotone hi)
    {k k' : Fin (n + 1)} (hkk : ∀ s, s ≤ k ∨ k' ≤ s) {c c' : ℝ}
    (hc : c ∈ Set.Icc (hi k) (lo k')) (hc' : c' ∈ Set.Icc (hi k) (lo k')) (s : Fin (n + 1)) :
    clampC lo hi s c = clampC lo hi s c' := by
  rcases hkk s with hs | hs
  · have h1 := hhi hs
    unfold clampC
    rw [min_eq_right (h1.trans hc.1), min_eq_right (h1.trans hc'.1)]
  · have h1 := hlo hs
    unfold clampC
    rw [max_eq_left ((min_le_left _ _).trans (hc.2.trans h1)),
      max_eq_left ((min_le_left _ _).trans (hc'.2.trans h1))]

/-- LS, (22.8.8), p. 953: where `S_o(c△)` is nonempty and `c△` is not an endpoint of any
interval, `v` is differentiable in `c△` with `v'(c△) = A f'(c△)/(1 − βA)`, `A = Σ_{S_o} p_s`. -/
theorem pv_hasDerivAt {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {f : ℝ → ℝ} {B : ℝ}
    (hB : ∀ s c, |f (clampC lo hi s c)| ≤ B) {c₀ f' : ℝ} (hne : ∀ s, lo s ≠ c₀ ∧ hi s ≠ c₀)
    (hf : HasDerivAt f f' c₀) :
    HasDerivAt (pathVal β p lo hi f)
      ((∑ s ∈ soSet lo hi c₀, p s) * f' / (1 - β * ∑ s ∈ soSet lo hi c₀, p s)) c₀ := by
  set A := ∑ s ∈ soSet lo hi c₀, p s with hA
  have hA1 : A ≤ 1 := by
    rw [← hsum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => hp s
  have hden : 0 < 1 - β * A := by nlinarith
  set K := ∑ s ∈ univ.filter (fun s => ¬ (lo s < c₀ ∧ c₀ < hi s)),
    p s * (f (clampC lo hi s c₀) + β * pathVal β p lo hi f (clampC lo hi s c₀)) with hK
  -- near `c₀` the partition and the endpoint values do not change
  have hev : ∀ᶠ c in 𝓝 c₀, ∀ s, ((lo s < c ∧ c < hi s) ↔ (lo s < c₀ ∧ c₀ < hi s)) ∧
      (¬ (lo s < c₀ ∧ c₀ < hi s) → clampC lo hi s c = clampC lo hi s c₀) := by
    rw [Filter.eventually_all]
    intro s
    rcases lt_or_gt_of_ne (hne s).1 with h1 | h1
    · rcases lt_or_gt_of_ne (hne s).2 with h2 | h2
      · filter_upwards [eventually_gt_nhds h2] with c hc
        refine ⟨⟨fun h => absurd h.2 (not_lt.mpr hc.le),
          fun h => absurd h.2 (not_lt.mpr h2.le)⟩, fun _ => ?_⟩
        unfold clampC
        rw [min_eq_right hc.le, min_eq_right h2.le]
      · filter_upwards [eventually_gt_nhds h1, eventually_lt_nhds h2] with c hc1 hc2
        exact ⟨⟨fun _ => ⟨h1, h2⟩, fun _ => ⟨hc1, hc2⟩⟩, fun h => absurd ⟨h1, h2⟩ h⟩
    · filter_upwards [eventually_lt_nhds h1] with c hc
      refine ⟨⟨fun h => absurd h.1 (not_lt.mpr hc.le), fun h => absurd h.1 (not_lt.mpr h1.le)⟩,
        fun _ => ?_⟩
      unfold clampC
      rw [max_eq_left ((min_le_left _ _).trans hc.le),
        max_eq_left ((min_le_left _ _).trans h1.le)]
  have heq : (fun c => (A * f c + K) / (1 - β * A)) =ᶠ[𝓝 c₀] pathVal β p lo hi f := by
    filter_upwards [hev] with c hc
    have hS : soSet lo hi c = soSet lo hi c₀ := by
      unfold soSet
      exact filter_congr fun s _ => (hc s).1
    have hF : univ.filter (fun s => ¬ (lo s < c ∧ c < hi s)) =
        univ.filter (fun s => ¬ (lo s < c₀ ∧ c₀ < hi s)) :=
      filter_congr fun s _ => not_congr (hc s).1
    have h4 := eq_22_8_4 hβ0 hβ1 hp hsum hB c
    rw [hS, hF] at h4
    have hK' : ∑ s ∈ univ.filter (fun s => ¬ (lo s < c₀ ∧ c₀ < hi s)),
        p s * (f (clampC lo hi s c) + β * pathVal β p lo hi f (clampC lo hi s c)) = K := by
      rw [hK]
      refine sum_congr rfl fun s hs => ?_
      rw [(hc s).2 (mem_filter.mp hs).2]
    rw [hK', ← hA] at h4
    rw [div_eq_iff hden.ne']
    linarith
  have h1 : HasDerivAt (fun c => A * f c + K) (A * f' + 0) c₀ :=
    HasDerivAt.add (hf.const_mul A) (hasDerivAt_const c₀ K)
  have h2 := HasDerivAt.div_const h1 (1 - β * A)
  rw [add_zero] at h2
  exact h2.congr_of_eventuallyEq heq.symm

/-- LS, (22.8.8), p. 953: the slope of the Pareto frontier at `v(c△)`, as the ratio of the
`c△`-derivatives of `P(v(c△))` and `v(c△)`, is `−u'(1 − c△)/u'(c△)`. -/
theorem eq_22_8_8 {β A du du1 : ℝ} (hA : A ≠ 0) (hden : 1 - β * A ≠ 0) :
    (A * (-du1) / (1 - β * A)) / (A * du / (1 - β * A)) = -du1 / du := by
  rw [div_div_div_cancel_right₀ hden, mul_div_mul_left _ _ hA]

/-- LS, §22.8.2, p. 954: at a gap `c̄_k < c̲_{k+1}` between adjacent intervals the left slope
`−u'(1 − c̄_k)/u'(c̄_k)` of the frontier exceeds the right slope `−u'(1 − c̲_{k+1})/u'(c̲_{k+1})`,
so the frontier is not differentiable there. -/
theorem pv_kink {h : ℝ → ℝ} {D : Set ℝ} (hh : StrictAntiOn h D) {a b : ℝ} (ha : a ∈ D)
    (hb : b ∈ D) (hab : a < b) : h b < h a :=
  hh ha hb hab

/-- LS, §22.5, p. 944: if the participation constraint of type 1 binds at each lower endpoint,
`u(c̲_j) + β v(c̲_j) = u(y_j) + β v_aut`, and `c̲_1` is the smallest lower endpoint, then the
contract with `c△ = c̲_1` gives type 1 exactly `v_aut`: `△ = 0`. -/
theorem eq_22_5_low {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi y : Fin S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {u : ℝ → ℝ} {B : ℝ}
    (hB : ∀ s c, |u (clampC lo hi s c)| ≤ B) {s₀ : Fin S}
    (hmin : ∀ j, lo s₀ ≤ lo j)
    (hbind : ∀ j, u (lo j) + β * pathVal β p lo hi u (lo j) = u (y j) + β * vaut β p y u) :
    pathVal β p lo hi u (lo s₀) = vaut β p y u := by
  rw [eq_22_8_3 hβ0 hβ1 hp hsum hB, env_vaut_recursion hβ1 hsum y u]
  refine sum_congr rfl fun j _ => ?_
  have : clampC lo hi j (lo s₀) = lo j := by
    unfold clampC
    exact max_eq_left ((min_le_left _ _).trans (hmin j))
  rw [this, hbind]

/-- LS, §22.5, p. 945: with `c△ = c̄_S`, the largest upper endpoint, type 1 receives
`v_aut + Σ_j p_j x̄_j = v_aut + △_max`, where `x̄_j = u(c̄_j) + β v(c̄_j) − u(y_j) − β v_aut`. -/
theorem eq_22_5_high {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi y : Fin S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {u : ℝ → ℝ} {B : ℝ}
    (hB : ∀ s c, |u (clampC lo hi s c)| ≤ B) (hlh : ∀ s, lo s ≤ hi s) {s₁ : Fin S}
    (hmax : ∀ j, hi j ≤ hi s₁) :
    pathVal β p lo hi u (hi s₁) = vaut β p y u + ∑ j, p j *
      (u (hi j) + β * pathVal β p lo hi u (hi j) - u (y j) - β * vaut β p y u) := by
  have hc : ∀ j, clampC lo hi j (hi s₁) = hi j := by
    intro j
    unfold clampC
    rw [min_eq_right (hmax j), max_eq_right (hlh j)]
  rw [eq_22_8_3 hβ0 hβ1 hp hsum hB]
  simp only [hc]
  have key : ∑ j, p j * (u (hi j) + β * pathVal β p lo hi u (hi j) - u (y j) -
      β * vaut β p y u) = ∑ j, p j * (u (hi j) + β * pathVal β p lo hi u (hi j)) -
      ∑ j, p j * (u (y j) + β * vaut β p y u) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [key, ← env_vaut_recursion hβ1 hsum y u]
  ring

/-- Symmetric intervals commute with the reflection `c ↦ 1 − c` (LS (22.9.1c), p. 955). -/
theorem pv_clampC_symm {lo hi : Fin S → ℝ} (hlh : ∀ s, lo s ≤ hi s)
    (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s) (s : Fin S) (c : ℝ) :
    clampC lo hi (Fin.rev s) (1 - c) = 1 - clampC lo hi s c := by
  have hhi : hi (Fin.rev s) = 1 - lo s := by
    have := hsym (Fin.rev s)
    rw [Fin.rev_rev] at this
    linarith
  unfold clampC
  rw [hsym s, hhi]
  have := hlh s
  rcases le_total c (lo s) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (h1.trans this),
      max_eq_left (h1.trans le_rfl)]
  rcases le_total c (hi s) with h2 | h2
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left h2, max_eq_right h1]
  · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_right h2,
      max_eq_right this]

/-- LS, (22.9.1d), p. 955: in the symmetric environment the value of type 2 at `c△` equals the
value of type 1 at `1 − c△`: `P(v(c△)) = v(1 − c△)`, i.e. `v(c△) = P(v(1 − c△))`. -/
theorem eq_22_9_1d (β : ℝ) {p lo hi : Fin S → ℝ} (hlh : ∀ s, lo s ≤ hi s)
    (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s) (hp : ∀ s, p (Fin.rev s) = p s) (u : ℝ → ℝ)
    (c : ℝ) :
    pathVal β p lo hi (fun x => u (1 - x)) c = pathVal β p lo hi u (1 - c) := by
  have hstep : ∀ g : ℝ → ℝ, avgOp p lo hi (fun x => g (1 - x)) =
      fun x => avgOp p lo hi g (1 - x) := by
    intro g
    funext x
    unfold avgOp
    rw [← Equiv.sum_comp Fin.revPerm (fun s => p s * g (clampC lo hi s (1 - x)))]
    refine sum_congr rfl fun s _ => ?_
    simp only [Fin.revPerm_apply, hp, pv_clampC_symm hlh hsym]
  have hit : ∀ n, (avgOp p lo hi)^[n] (fun x => u (1 - x)) =
      fun x => (avgOp p lo hi)^[n] u (1 - x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hstep, Function.iterate_succ_apply' (avgOp p lo hi) n u]
  unfold pathVal
  simp only [hit]

end LS.NoCommitment
