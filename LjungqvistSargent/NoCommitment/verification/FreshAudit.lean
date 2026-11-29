import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LSIncentivesInsurance.Lagrangian
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The closed two-household economy

LS, §22.2, pp. 934–936, and (22.9.1a,b), p. 955. Two types of household receive the endowments
`y_s` and `1 − y_s` when the i.i.d. state is `s ∈ Fin S`, with probabilities `p s` (the book's
`Π_s`). The autarky value of a household of type 1 is `v_aut = Σ_s p_s u(y_s)/(1 − β)` (the
book's (21.3.2)); for type 2 it is `Σ_s p_s u(1 − y_s)/(1 − β)`.

Proved: the series form of the autarky value (`env_vaut_tsum`) and its recursive form
`v_aut = Σ_s p_s [u(y_s) + β v_aut]` (`env_vaut_recursion`); under the symmetry (22.9.1a,b)
`p_{S+1−j} = p_j`, `y_{S+1−j} = 1 − y_j` (indices reversed by `Fin.rev`) the mean endowment is
`½` (`env_mean_half`, p. 955) and the two autarky values coincide (`env_vaut_symm`).
-/

namespace LS.NoCommitment

open Finset

variable {S : ℕ}

/-- The autarky value `Σ_s p_s f(y_s)/(1 − β)` of a household with period utility `f`
(LS (21.3.2), used in §22.2). -/
noncomputable def vaut (β : ℝ) (p y : Fin S → ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ s, p s * f (y s)) / (1 - β)

/-- LS, (21.3.2) as used on p. 949: the autarky value is the expected discounted utility of the
i.i.d. endowment stream, `Σ_t β^t Σ_s p_s f(y_s)`. -/
theorem env_vaut_tsum {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p y : Fin S → ℝ) (f : ℝ → ℝ) :
    ∑' t : ℕ, β ^ t * ∑ s, p s * f (y s) = vaut β p y f := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, vaut, div_eq_inv_mul]

/-- LS, p. 949: the autarky value satisfies its own Bellman equation
`v_aut = Σ_s p_s [f(y_s) + β v_aut]`. -/
theorem env_vaut_recursion {β : ℝ} (hβ1 : β < 1) {p : Fin S → ℝ} (hsum : ∑ s, p s = 1)
    (y : Fin S → ℝ) (f : ℝ → ℝ) :
    vaut β p y f = ∑ s, p s * (f (y s) + β * vaut β p y f) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul]
  unfold vaut
  field_simp
  ring

/-- LS, (22.9.1a,b), p. 955: under the symmetry `p_{rev j} = p_j`, `y_{rev j} = 1 − y_j`, the
mean endowment `Σ_s p_s y_s` equals `½`. -/
theorem env_mean_half {p y : Fin S → ℝ} (hsum : ∑ s, p s = 1)
    (hp : ∀ j, p (Fin.rev j) = p j) (hy : ∀ j, y (Fin.rev j) = 1 - y j) :
    ∑ s, p s * y s = 1 / 2 := by
  have h : ∑ s, p s * y s = ∑ s, p s * (1 - y s) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun s => p s * y s)]
    simp only [Fin.revPerm_apply, hp, hy]
  have h2 : ∑ s, p s * (1 - y s) = 1 - ∑ s, p s * y s := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum]
  linarith

/-- LS, Exercise 22.1(a) and p. 960: under the symmetry (22.9.1a,b) the two types have the same
autarky value, `Σ p_s u(y_s)/(1 − β) = Σ p_s u(1 − y_s)/(1 − β)`. -/
theorem env_vaut_symm (β : ℝ) {p y : Fin S → ℝ} (hp : ∀ j, p (Fin.rev j) = p j)
    (hy : ∀ j, y (Fin.rev j) = 1 - y j) (u : ℝ → ℝ) :
    vaut β p y u = vaut β p (fun s => 1 - y s) u := by
  unfold vaut
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm (fun s => p s * u (y s))]
  simp only [Fin.revPerm_apply, hp, hy]

end LS.NoCommitment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Thomas–Worrall Bellman equation

LS, §22.3, pp. 936–938, §22.4.2, pp. 940–941, and §22.7, pp. 948–949. Given continuation frontiers
`Q j`, the right side of (22.3.1) in state `s` at promised value `x` is the supremum
`twT u β p y Q s x` of `u(1 − c) − u(1 − y_s) + β Σ_j p_j Q_j(χ_j)` over `(c, χ)` satisfying the
promise-keeping constraint (22.3.1b), the two participation constraints (22.3.1c,d) and
`c ∈ [0, 1]` (22.3.1e). A conditional Pareto frontier is a fixed point, `Q = twT Q`.

Proved: the bounds (22.3.1f) from (22.3.1c,d) (`eq_22_3_1f`); the **shift identity (22.4.5)**,
first for the operator with arbitrary continuation frontiers (`bm_shift_set`,
`bm_shift_operator`) and then for every fixed point (`eq_22_4_5`), which settles footnote 6;
the operator is antitone in the promised value (`bm_antitone`) and monotone in the continuation
frontiers, Blackwell's monotonicity condition (`bm_mono_Q`); Kocherlakota's state variable
`w = v_aut + Σ_j Π_j χ_j` and `v_max = v_aut + △_max` (`eq_22_7_w`, `eq_22_7_vmax`).
A proved instance of a fixed point: linear utility with `Q_j(χ) = −χ` (`bm_linear_fixed_point`).

Departure (regularity): the book takes from Thomas and Worrall (1988) that the fixed point exists
and that each `Q_s` is decreasing, strictly concave and `C¹` on `[0, x̄_s]`. Blackwell's
discounting condition fails for this operator, because the participation constraint (22.3.1d)
moves with `Q`, so the existence and regularity are not re-proved here; the later modules state
them as explicit hypotheses.
-/

namespace LS.NoCommitment

variable {S : ℕ}

/-- The constraints (22.3.1b–e) in state `s` at promised value `x`. -/
def twFeas (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (s : Fin S) (x c : ℝ)
    (χ : Fin S → ℝ) : Prop :=
  x ≤ u c - u (y s) + β * ∑ j, p j * χ j ∧ (∀ j, 0 ≤ χ j) ∧ (∀ j, 0 ≤ Q j (χ j)) ∧ 0 ≤ c ∧ c ≤ 1

/-- The objective (22.3.1a). -/
def twObj (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (s : Fin S) (c : ℝ)
    (χ : Fin S → ℝ) : ℝ :=
  u (1 - c) - u (1 - y s) + β * ∑ j, p j * Q j (χ j)

/-- The attainable values of the objective of (22.3.1). -/
def twSet (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (s : Fin S) (x : ℝ) :
    Set ℝ :=
  {r | ∃ c χ, twFeas u β p y Q s x c χ ∧ r = twObj u β p y Q s c χ}

/-- The Thomas–Worrall operator: the right side of (22.3.1). -/
noncomputable def twT (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (s : Fin S)
    (x : ℝ) : ℝ :=
  sSup (twSet u β p y Q s x)

/-- LS, (22.3.1f) and (22.3.2), p. 937: if `Q_j` is strictly decreasing on `[0, ∞)` with
`Q_j(x̄_j) = 0`, the participation constraints (22.3.1c,d) say exactly `χ_j ∈ [0, x̄_j]`. -/
theorem eq_22_3_1f {Q : ℝ → ℝ} {xbar : ℝ} (hx : 0 ≤ xbar) (hQ : StrictAntiOn Q (Set.Ici 0))
    (hQx : Q xbar = 0) (χ : ℝ) : (0 ≤ χ ∧ 0 ≤ Q χ) ↔ χ ∈ Set.Icc 0 xbar := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, not_lt.mp fun h => ?_⟩
    have := hQ (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr h0) h
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rw [← hQx]
    exact hQ.antitoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr hx) h1

/-- LS, (22.4.5) and footnote 6, p. 941: the problems on the two sides of (22.4.5) have the same
constraints, and their objectives differ by the constant `u(1 − y_q) − u(1 − y_k)`. -/
theorem bm_shift_set (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (k q : Fin S)
    (x : ℝ) :
    twSet u β p y Q k (x + u (y q) - u (y k)) =
      (fun r => r + (u (1 - y q) - u (1 - y k))) '' twSet u β p y Q q x := by
  ext r
  constructor
  · rintro ⟨c, χ, ⟨h1, h2⟩, rfl⟩
    refine ⟨twObj u β p y Q q c χ, ⟨c, χ, ⟨by linarith, h2⟩, rfl⟩, ?_⟩
    unfold twObj
    ring
  · rintro ⟨r', ⟨c, χ, ⟨h1, h2⟩, rfl⟩, rfl⟩
    refine ⟨c, χ, ⟨by linarith, h2⟩, ?_⟩
    unfold twObj
    ring

/-- The supremum of a translated nonempty bounded set. -/
theorem bm_sSup_add {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddAbove A) (e : ℝ) :
    sSup ((fun r => r + e) '' A) = sSup A + e := by
  have hne' : ((fun r => r + e) '' A).Nonempty := hne.image _
  have hbdd' : BddAbove ((fun r => r + e) '' A) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨b + e, by rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (hb ha) e⟩
  apply le_antisymm
  · exact csSup_le hne' (by rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (le_csSup hbdd ha) e)
  · have : sSup A ≤ sSup ((fun r => r + e) '' A) - e :=
      csSup_le hne fun a ha => by
        have := le_csSup hbdd' ⟨a, ha, rfl⟩
        linarith
    linarith

/-- LS, (22.4.5), p. 940, for the operator: for any continuation frontiers,
`(TQ)_k(x + u(y_q) − u(y_k)) = (TQ)_q(x) + u(1 − y_q) − u(1 − y_k)` whenever the problem at
`(q, x)` is feasible and bounded. -/
theorem bm_shift_operator (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ)
    (k q : Fin S) (x : ℝ) (hne : (twSet u β p y Q q x).Nonempty)
    (hbdd : BddAbove (twSet u β p y Q q x)) :
    twT u β p y Q k (x + u (y q) - u (y k)) =
      twT u β p y Q q x + u (1 - y q) - u (1 - y k) := by
  unfold twT
  rw [bm_shift_set, bm_sSup_add hne hbdd]
  ring

/-- LS, (22.4.5), p. 940: every solution `Q` of the Bellman equation (22.3.1) satisfies
`Q_k(x + u(y_q) − u(y_k)) = Q_q(x) + u(1 − y_q) − u(1 − y_k)`, at every `x` where the problem
at `(q, x)` is feasible and bounded (in particular on `[0, x̄_q]`); by footnote 6 the left side
may be evaluated outside `[0, x̄_k]`. -/
theorem eq_22_4_5 {u : ℝ → ℝ} {β : ℝ} {p y : Fin S → ℝ} {Q : Fin S → ℝ → ℝ}
    (hQ : ∀ s x, Q s x = twT u β p y Q s x) (k q : Fin S) (x : ℝ)
    (hne : (twSet u β p y Q q x).Nonempty) (hbdd : BddAbove (twSet u β p y Q q x)) :
    Q k (x + u (y q) - u (y k)) = Q q x + u (1 - y q) - u (1 - y k) := by
  rw [hQ k, hQ q x]
  exact bm_shift_operator u β p y Q k q x hne hbdd

/-- LS, p. 937: the right side of (22.3.1) is decreasing in the promised value `x`. -/
theorem bm_antitone (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (s : Fin S)
    {x x' : ℝ} (hxx : x ≤ x') (hne : (twSet u β p y Q s x').Nonempty)
    (hbdd : BddAbove (twSet u β p y Q s x)) :
    twT u β p y Q s x' ≤ twT u β p y Q s x := by
  refine csSup_le_csSup hbdd hne ?_
  rintro r ⟨c, χ, ⟨h1, h2⟩, rfl⟩
  exact ⟨c, χ, ⟨hxx.trans h1, h2⟩, rfl⟩

/-- Blackwell's monotonicity condition for (22.3.1): larger continuation frontiers give a larger
right side (the participation constraint (22.3.1d) only relaxes). -/
theorem bm_mono_Q (u : ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) {p : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (y : Fin S → ℝ) {Q Q' : Fin S → ℝ → ℝ} (hQQ : ∀ j z, Q j z ≤ Q' j z) (s : Fin S) (x : ℝ)
    (hne : (twSet u β p y Q s x).Nonempty) (hbdd : BddAbove (twSet u β p y Q' s x)) :
    twT u β p y Q s x ≤ twT u β p y Q' s x := by
  refine csSup_le hne ?_
  rintro r ⟨c, χ, ⟨h1, h2, h3, h4⟩, rfl⟩
  refine le_trans ?_ (le_csSup hbdd ⟨c, χ, ⟨h1, h2, fun j => (h3 j).trans (hQQ j _), h4⟩, rfl⟩)
  unfold twObj
  have : ∑ j, p j * Q j (χ j) ≤ ∑ j, p j * Q' j (χ j) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hQQ j _) (hp j)
  nlinarith

/-- LS, p. 949: with Kocherlakota's continuation value `w = v_aut + Σ_j Π_j χ_j`, his
participation constraint (22.7.1c) is the Thomas–Worrall promise `x_s ≥ 0`:
`u(c_s) + β w − (u(y_s) + β v_aut) = u(c_s) − u(y_s) + β Σ_j Π_j χ_j`. -/
theorem eq_22_7_w (u : ℝ → ℝ) (β vaut : ℝ) (p χ : Fin S → ℝ) (c ys : ℝ) :
    u c + β * (vaut + ∑ j, p j * χ j) - (u ys + β * vaut) =
      u c - u ys + β * ∑ j, p j * χ j := by
  ring

/-- LS, p. 949: every admissible Kocherlakota continuation value `w = v_aut + Σ_j Π_j χ_j` with
`χ_j ≤ x̄_j` lies below `v_max = v_aut + Σ_j Π_j x̄_j = v_aut + △_max` (22.7.1f). -/
theorem eq_22_7_vmax (vaut : ℝ) {p xbar χ : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hχ : ∀ j, χ j ≤ xbar j) : vaut + ∑ j, p j * χ j ≤ vaut + ∑ j, p j * xbar j := by
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hχ j) (hp j)
  linarith

/-- A proved fixed point of (22.3.1): with linear utility `u(c) = c` and `Q_j(χ) = −χ`, the
participation constraints force `χ = 0`, and `(TQ)_s(x) = −x = Q_s(x)` for every
`x ∈ [−y_s, 1 − y_s]`. -/
theorem bm_linear_fixed_point (β : ℝ) (p y : Fin S → ℝ) (s : Fin S) {x : ℝ}
    (hx : x ∈ Set.Icc (-y s) (1 - y s)) :
    twT id β p y (fun _ χ => -χ) s x = -x := by
  refine IsGreatest.csSup_eq ⟨⟨y s + x, fun _ => 0, ⟨?_, fun _ => le_rfl, fun _ => by simp,
    by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩, ?_⟩
  · simp
  · simp [twObj]
  · rintro r ⟨c, χ, ⟨h1, h2, h3, _⟩, rfl⟩
    have hχ : ∀ j, χ j = 0 := fun j => le_antisymm (by linarith [h3 j]) (h2 j)
    simp only [hχ, mul_zero, Finset.sum_const_zero, add_zero, id] at h1
    simp only [twObj, hχ, neg_zero, mul_zero, Finset.sum_const_zero, add_zero, id]
    linarith

end LS.NoCommitment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# First-order conditions and the interval rule

LS, §22.3, pp. 937–938, and §22.4.1, pp. 938–940. With multipliers `μ`, `βΠ_jλ_j`, `βΠ_jθ_j` on
(22.3.1b,c,d), the first-order conditions are (22.3.3a,b) and the envelope condition is (22.3.4).
Write `g⁻¹(c) = −u'(1 − c)/u'(c)` (`ginv`), the inverse of the map `g` of (22.4.1).

Proved: (22.3.5a,b) (`eq_22_3_5a`, `eq_22_3_5b`) and (22.4.2) (`eq_22_4_2`); `g⁻¹` is strictly
decreasing and negative when `u'` is positive and strictly decreasing (`foc_ginv_strictAnti`,
`foc_ginv_neg`); the three regions of p. 939 (`foc_region_1`, `foc_region_2`, `foc_region_3`);
the **interval rule (22.4.3)** `c_j = max(c̲_j, min(c, c̄_j))` from the first-order and
complementary-slackness conditions (`eq_22_4_3_foc`); and the sufficiency of these conditions
for (22.3.1) when `u` and the `Q_j` are concave, stated with supergradient inequalities
(`foc_sufficiency`).
-/

namespace LS.NoCommitment

open Finset

variable {S : ℕ}

/-- `g⁻¹(c) = −u'(1 − c)/u'(c)`, the slope of the frontier at which `c` is optimal (22.3.5a). -/
noncomputable def ginv (du : ℝ → ℝ) (c : ℝ) : ℝ := -du (1 - c) / du c

/-- LS, (22.3.5a), p. 938: from (22.3.3a) `−u'(1 − c) + μ u'(c) = 0` and the envelope condition
(22.3.4) `Q_s'(x) = −μ`, `Q_s'(x) = −u'(1 − c)/u'(c)`. -/
theorem eq_22_3_5a {du1 duc μ dQs : ℝ} (h3a : -du1 + μ * duc = 0) (h4 : dQs = -μ)
    (hduc : duc ≠ 0) : dQs = -du1 / duc := by
  rw [h4, eq_div_iff hduc]
  linarith

/-- LS, (22.3.5b), p. 938: from (22.3.3b) and (22.3.4), `Q_s'(x) = (1 + θ_j) Q_j'(χ_j) + λ_j`. -/
theorem eq_22_3_5b {β pj dQj μ lj tj dQs : ℝ}
    (h3b : β * pj * dQj + μ * β * pj + β * pj * lj + β * pj * tj * dQj = 0) (h4 : dQs = -μ)
    (hβp : β * pj ≠ 0) : dQs = (1 + tj) * dQj + lj := by
  rw [h4]
  have : β * pj * (dQj + μ + lj + tj * dQj) = 0 := by linarith
  have h := (mul_eq_zero.mp this).resolve_left hβp
  linarith

/-- LS, (22.4.2), p. 938: `g⁻¹(c) = (1 + θ_j) g⁻¹(c_j) + λ_j`, from (22.3.5a) in the current state
and (22.3.5b), where `c_j` is next period's consumption in state `j`. -/
theorem eq_22_4_2 {du : ℝ → ℝ} {c cj dQs dQj lj tj : ℝ} (hc : dQs = ginv du c)
    (hcj : dQj = ginv du cj) (h5b : dQs = (1 + tj) * dQj + lj) :
    ginv du c = (1 + tj) * ginv du cj + lj := by
  rw [← hc, ← hcj, h5b]

/-- LS, p. 938: `g⁻¹` is strictly decreasing on `(0, 1)` when `u'` is positive and strictly
decreasing there (strictly concave `u`). -/
theorem foc_ginv_strictAnti {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) : StrictAntiOn (ginv du) (Set.Ioo 0 1) := by
  intro c hc c' hc' hcc
  have m1 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have m2 : 1 - c' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc'.2], by linarith [hc'.1]⟩
  have h1 : du (1 - c) < du (1 - c') := hanti m2 m1 (by linarith)
  have h2 : du c' < du c := hanti hc hc' hcc
  have p1 := hpos c hc
  have p2 := hpos c' hc'
  have p3 := hpos _ m1
  unfold ginv
  rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ p1 p2]
  nlinarith

/-- LS, p. 940: `g⁻¹(c) < 0` on `(0, 1)` ("`g⁻¹(·)` is a negative number"). -/
theorem foc_ginv_neg {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) : ginv du c < 0 := by
  have m1 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  unfold ginv
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hpos _ m1)) (hpos c hc)

/-- LS, p. 939, region 1: with no binding participation constraint (`λ_j = θ_j = 0`), `c = c_j`
(full insurance). -/
theorem foc_region_1 {du : ℝ → ℝ} (hg : StrictAntiOn (ginv du) (Set.Ioo 0 1)) {c cj : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcj : cj ∈ Set.Ioo (0 : ℝ) 1)
    (h : ginv du c = (1 + 0) * ginv du cj + 0) : c = cj := by
  have h' : ginv du c = ginv du cj := by rw [h]; ring
  exact hg.injOn hc hcj h'

/-- LS, p. 939, region 2: if type 1's participation constraint binds (`λ_j > 0`, `θ_j = 0`) then
`c < c_j`. -/
theorem foc_region_2 {du : ℝ → ℝ} (hg : StrictAntiOn (ginv du) (Set.Ioo 0 1)) {c cj lj : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcj : cj ∈ Set.Ioo (0 : ℝ) 1) (hl : 0 < lj)
    (h : ginv du c = (1 + 0) * ginv du cj + lj) : c < cj := by
  by_contra hcon
  rcases (not_lt.mp hcon).lt_or_eq with h1 | h1
  · have := hg hcj hc h1
    linarith
  · subst h1; linarith

/-- LS, p. 939–940, region 3: if type 2's participation constraint binds (`θ_j > 0`, `λ_j = 0`)
then `c > c_j`, because `g⁻¹ < 0`. -/
theorem foc_region_3 {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hg : StrictAntiOn (ginv du) (Set.Ioo 0 1)) {c cj tj : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcj : cj ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 < tj)
    (h : ginv du c = (1 + tj) * ginv du cj + 0) : cj < c := by
  have hn := foc_ginv_neg hpos hcj
  have hlt : ginv du c < ginv du cj := by nlinarith
  by_contra hcon
  rcases (not_lt.mp hcon).lt_or_eq with h1 | h1
  · have := hg hc hcj h1
    linarith
  · subst h1; linarith

/-- LS, (22.4.3), p. 940: given the first-order condition (22.4.2), at most one binding
participation constraint, and complementary slackness (`λ_j > 0` gives `χ_j = 0`, i.e.
`c_j = c̲_j`; `θ_j > 0` gives `Q_j(χ_j) = 0`, i.e. `c_j = c̄_j`), next period's consumption follows
the interval rule `c_j = max(c̲_j, min(c, c̄_j))`. -/
theorem eq_22_4_3_foc {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {lo hi c cj lj tj : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcj : cj ∈ Set.Ioo (0 : ℝ) 1) (hint : cj ∈ Set.Icc lo hi)
    (hl : 0 ≤ lj) (ht : 0 ≤ tj) (hone : lj = 0 ∨ tj = 0) (hlb : 0 < lj → cj = lo)
    (htb : 0 < tj → cj = hi) (h42 : ginv du c = (1 + tj) * ginv du cj + lj) :
    cj = max lo (min c hi) := by
  have hg := foc_ginv_strictAnti hpos hanti
  rcases hl.lt_or_eq with hl' | hl'
  · have ht0 : tj = 0 := hone.resolve_left hl'.ne'
    rw [ht0] at h42
    have h1 := foc_region_2 hg hc hcj hl' h42
    have h2 := hlb hl'
    rw [min_eq_left (by linarith [hint.2]), max_eq_left (by linarith)]
    exact h2
  rcases ht.lt_or_eq with ht' | ht'
  · rw [← hl'] at h42
    have h1 := foc_region_3 hpos hg hc hcj ht' h42
    have h2 := htb ht'
    rw [min_eq_right (by linarith), max_eq_right (by linarith [hint.1])]
    exact h2
  · rw [← hl', ← ht'] at h42
    have h1 := foc_region_1 hg hc hcj h42
    subst h1
    rw [min_eq_left hint.2, max_eq_right hint.1]

/-- LS, (22.3.3)–(22.3.5), pp. 937–938, sufficiency: if `(c, χ)` satisfies the constraints of
(22.3.1), the first-order conditions (22.3.3a,b) with nonnegative multipliers, complementary
slackness, and the supergradient inequalities of the concave functions `u(1 − ·)`, `u` and `Q_j`
at the candidate, then `(c, χ)` attains the maximum in (22.3.1). -/
theorem foc_sufficiency {u : ℝ → ℝ} {β : ℝ} {p y : Fin S → ℝ} {Q : Fin S → ℝ → ℝ}
    {dQ lam th χ : Fin S → ℝ} {s : Fin S} {x c μ du1 duc : ℝ} (hβ : 0 ≤ β)
    (hp : ∀ j, 0 ≤ p j) (hμ : 0 ≤ μ) (hl : ∀ j, 0 ≤ lam j) (ht : ∀ j, 0 ≤ th j)
    (h3a : -du1 + μ * duc = 0)
    (h3b : ∀ j, β * p j * dQ j + μ * β * p j + β * p j * lam j + β * p j * th j * dQ j = 0)
    (hcsμ : μ * (u c - u (y s) + β * ∑ j, p j * χ j - x) = 0)
    (hcsl : ∀ j, lam j * χ j = 0) (hcst : ∀ j, th j * Q j (χ j) = 0)
    (hsg1 : ∀ c', u (1 - c') ≤ u (1 - c) - du1 * (c' - c))
    (hsg2 : ∀ c', u c' ≤ u c + duc * (c' - c))
    (hsgQ : ∀ j z, Q j z ≤ Q j (χ j) + dQ j * (z - χ j)) {c' : ℝ} {χ' : Fin S → ℝ}
    (h' : twFeas u β p y Q s x c' χ') :
    twObj u β p y Q s c' χ' ≤ twObj u β p y Q s c χ := by
  obtain ⟨hpk, hχ0, hQ0, -⟩ := h'
  have hj : ∀ j, β * (p j * Q j (χ' j)) + β * (p j * (lam j * χ' j)) +
      β * (p j * (th j * Q j (χ' j))) + μ * β * (p j * χ' j) ≤
      β * (p j * Q j (χ j)) + β * (p j * (lam j * χ j)) + β * (p j * (th j * Q j (χ j))) +
        μ * β * (p j * χ j) := by
    intro j
    have hk : 0 ≤ β * p j * (1 + th j) := mul_nonneg (mul_nonneg hβ (hp j)) (by linarith [ht j])
    have h1 := mul_le_mul_of_nonneg_left (hsgQ j (χ' j)) hk
    have h3 : (β * p j * dQ j + μ * β * p j + β * p j * lam j + β * p j * th j * dQ j) *
        (χ' j - χ j) = 0 := by rw [h3b j, zero_mul]
    linarith
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hj j
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hz1 : ∑ j, p j * (lam j * χ j) = 0 := sum_eq_zero fun j _ => by rw [hcsl j, mul_zero]
  have hz2 : ∑ j, p j * (th j * Q j (χ j)) = 0 := sum_eq_zero fun j _ => by rw [hcst j, mul_zero]
  have hn1 : 0 ≤ ∑ j, p j * (lam j * χ' j) :=
    sum_nonneg fun j _ => mul_nonneg (hp j) (mul_nonneg (hl j) (hχ0 j))
  have hn2 : 0 ≤ ∑ j, p j * (th j * Q j (χ' j)) :=
    sum_nonneg fun j _ => mul_nonneg (hp j) (mul_nonneg (ht j) (hQ0 j))
  have hc1 := hsg1 c'
  have hc2 := mul_le_mul_of_nonneg_left (hsg2 c') hμ
  have hpk' := mul_le_mul_of_nonneg_left hpk hμ
  have ha : (-du1 + μ * duc) * (c' - c) = 0 := by rw [h3a, zero_mul]
  have hb1 := mul_nonneg hβ hn1
  have hb2 := mul_nonneg hβ hn2
  have hz1' : β * ∑ j, p j * (lam j * χ j) = 0 := by rw [hz1, mul_zero]
  have hz2' : β * ∑ j, p j * (th j * Q j (χ j)) = 0 := by rw [hz2, mul_zero]
  unfold twObj
  linarith

end LS.NoCommitment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The consumption intervals

LS, §22.4.2–§22.4.4, pp. 940–944. The interval `[c̲_s, c̄_s]` of state `s` is defined by
`g⁻¹(c̲_s) = Q_s'(0)` and `g⁻¹(c̄_s) = Q_s'(x̄_s)` (p. 938). The regularity of the frontiers
(strict concavity, differentiability, monotonicity) is assumed as in the book and enters as
explicit hypotheses; the shift identity (22.4.5) is proved for every fixed point of the Bellman
equation in `LSNoCommitment.Bellman` (`eq_22_4_5`).

Proved: the derivative form (22.4.6) of the shift identity (`eq_22_4_6`); (22.4.7)
(`eq_22_4_7`); `x̄_k > x̄_q + u(y_q) − u(y_k)` (`iv_xbar_gt`); (22.4.8) (`eq_22_4_8`); the
**ordering (22.4.4)** of the upper endpoints (`eq_22_4_4_upper`) and of the lower endpoints
(the book leaves this "symmetric argument" to the reader; `eq_22_4_4_lower`); (22.4.9): `y_s ≤ c̄_s`
(`eq_22_4_9_le`), `y_s ≥ c̲_s` (`eq_22_4_9_ge`), `χ_j = x̄_j` and `y_S = c̄_S` at `(S, x̄_S)`
(`eq_22_4_9_top`), and `χ_j = 0` and `y_1 = c̲_1` at `(1, 0)` (`eq_22_4_9_bottom`, again left to
the reader in the book); and §22.4.4: one degenerate interval forces `x̄_j = 0` for all `j`
(`iv_degenerate`).
-/

namespace LS.NoCommitment

open Finset Filter Topology

variable {S : ℕ}

/-- The derivative of a strictly concave function is strictly decreasing (used in (22.4.8)). -/
theorem iv_deriv_lt {Q : ℝ → ℝ} {D : Set ℝ} (hQ : StrictConcaveOn ℝ D Q) {x y a b : ℝ}
    (hx : x ∈ D) (hy : y ∈ D) (hxy : x < y) (ha : HasDerivAt Q a x) (hb : HasDerivAt Q b y) :
    b < a :=
  (hQ.lt_slope_of_hasDerivAt hx hy hxy hb).trans (hQ.slope_lt_of_hasDerivAt hx hy hxy ha)

/-- LS, (22.4.6), p. 941: differentiating the shift identity (22.4.5),
`Q_k'(x + u(y_q) − u(y_k)) = Q_q'(x)`. -/
theorem eq_22_4_6 {Qk Qq : ℝ → ℝ} {d e x₀ a b : ℝ}
    (hshift : ∀ᶠ x in 𝓝 x₀, Qk (x + d) = Qq x + e) (ha : HasDerivAt Qk a (x₀ + d))
    (hb : HasDerivAt Qq b x₀) : a = b := by
  have h1 : HasDerivAt (fun x => Qk (x + d)) a x₀ := by
    have := ha.comp x₀ ((hasDerivAt_id x₀).add_const d)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun x => Qk (x + d)) b x₀ :=
    ((hasDerivAt_add_const_iff e).mpr hb).congr_of_eventuallyEq hshift
  exact h1.unique h2

/-- LS, (22.4.7), p. 941: at `x = x̄_q`, `Q_k(x̄_q + u(y_q) − u(y_k)) = u(1 − y_q) − u(1 − y_k) > 0`
when `y_k > y_q` and `u` is strictly increasing. -/
theorem eq_22_4_7 {u Qk Qq : ℝ → ℝ} {yk yq xq : ℝ}
    (hshift : Qk (xq + u yq - u yk) = Qq xq + u (1 - yq) - u (1 - yk)) (hQq : Qq xq = 0)
    (hu : StrictMonoOn u (Set.Icc 0 1)) (hyk : yk ∈ Set.Icc (0 : ℝ) 1)
    (hyq : yq ∈ Set.Icc (0 : ℝ) 1) (hkq : yq < yk) :
    Qk (xq + u yq - u yk) = u (1 - yq) - u (1 - yk) ∧ 0 < Qk (xq + u yq - u yk) := by
  have h := hu ⟨by linarith [hyk.2], by linarith [hyk.1]⟩
    ⟨by linarith [hyq.2], by linarith [hyq.1]⟩ (show 1 - yk < 1 - yq by linarith)
  rw [hshift, hQq, zero_add]
  exact ⟨rfl, by linarith⟩

/-- LS, p. 941: since `Q_k` is decreasing with `Q_k(x̄_k) = 0` and
`Q_k(x̄_q + u(y_q) − u(y_k)) > 0`, `x̄_k > x̄_q + u(y_q) − u(y_k)`. -/
theorem iv_xbar_gt {Qk : ℝ → ℝ} {D : Set ℝ} (hQ : AntitoneOn Qk D) {xk z : ℝ} (hxk : xk ∈ D)
    (hz : z ∈ D) (hQxk : Qk xk = 0) (hpos : 0 < Qk z) : z < xk := by
  by_contra h
  have := hQ hxk hz (not_lt.mp h)
  linarith

/-- LS, (22.4.8), p. 942: by strict concavity, `Q_k'(x̄_k) < Q_k'(x̄_q + u(y_q) − u(y_k))`. -/
theorem eq_22_4_8 {Qk : ℝ → ℝ} {D : Set ℝ} (hQ : StrictConcaveOn ℝ D Qk) {xk z a b : ℝ}
    (hz : z ∈ D) (hxk : xk ∈ D) (hzx : z < xk) (ha : HasDerivAt Qk a z)
    (hb : HasDerivAt Qk b xk) : b < a :=
  iv_deriv_lt hQ hz hxk hzx ha hb

/-- LS, (22.4.4), p. 940, upper endpoints: if `y_k > y_q` then `c̄_k > c̄_q`. Hypotheses: the
shift identity near `x̄_q`, `Q_q(x̄_q) = Q_k(x̄_k) = 0`, `Q_k` decreasing and strictly concave on a
set containing `x̄_q + u(y_q) − u(y_k)` and `x̄_k`, the derivatives, the definitions
`g⁻¹(c̄_s) = Q_s'(x̄_s)`, and `u'` positive and strictly decreasing on `(0, 1)`. -/
theorem eq_22_4_4_upper {u du Qk Qq : ℝ → ℝ} {D : Set ℝ} {yk yq xk xq ak aq bk ck cq : ℝ}
    (hu : StrictMonoOn u (Set.Icc 0 1)) (hyk : yk ∈ Set.Icc (0 : ℝ) 1)
    (hyq : yq ∈ Set.Icc (0 : ℝ) 1) (hkq : yq < yk)
    (hshift : ∀ᶠ x in 𝓝 xq, Qk (x + (u yq - u yk)) = Qq x + (u (1 - yq) - u (1 - yk)))
    (hQq : Qq xq = 0) (hQk : Qk xk = 0) (hanti : AntitoneOn Qk D)
    (hconc : StrictConcaveOn ℝ D Qk) (hzD : xq + (u yq - u yk) ∈ D) (hxkD : xk ∈ D)
    (hdz : HasDerivAt Qk bk (xq + (u yq - u yk))) (hdk : HasDerivAt Qk ak xk)
    (hdq : HasDerivAt Qq aq xq) (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hduanti : StrictAntiOn du (Set.Ioo 0 1)) (hck : ck ∈ Set.Ioo (0 : ℝ) 1)
    (hcq : cq ∈ Set.Ioo (0 : ℝ) 1) (hgk : ginv du ck = ak) (hgq : ginv du cq = aq) :
    cq < ck := by
  have h7 := eq_22_4_7 (u := u) (Qk := Qk) (Qq := Qq) (xq := xq)
    (by have := hshift.self_of_nhds; rw [← add_sub_assoc] at this; rw [this]; ring) hQq hu hyk hyq
    hkq
  have hlt := iv_xbar_gt hanti hxkD hzD hQk (by rw [← add_sub_assoc]; exact h7.2)
  have h8 := eq_22_4_8 hconc hzD hxkD hlt hdz hdk
  have h6 := eq_22_4_6 hshift hdz hdq
  have hg := foc_ginv_strictAnti hpos hduanti
  by_contra hcon
  rcases (not_lt.mp hcon).lt_or_eq with h | h
  · have := hg hck hcq h
    linarith
  · subst h; linarith

/-- LS, (22.4.4), p. 940, lower endpoints ("a symmetric argument", p. 942): if `y_k > y_q` then
`c̲_k > c̲_q`. Swapping `k` and `q` in (22.4.5) and differentiating at `x = 0` gives
`Q_q'(u(y_k) − u(y_q)) = Q_k'(0)`; strict concavity of `Q_q` gives
`Q_q'(u(y_k) − u(y_q)) < Q_q'(0)`. -/
theorem eq_22_4_4_lower {u du Qk Qq : ℝ → ℝ} {D : Set ℝ} {yk yq aq ak bq ck cq : ℝ}
    (hu : StrictMonoOn u (Set.Icc 0 1)) (hyk : yk ∈ Set.Icc (0 : ℝ) 1)
    (hyq : yq ∈ Set.Icc (0 : ℝ) 1) (hkq : yq < yk)
    (hshift : ∀ᶠ x in 𝓝 0, Qq (x + (u yk - u yq)) = Qk x + (u (1 - yk) - u (1 - yq)))
    (hconc : StrictConcaveOn ℝ D Qq) (h0D : (0 : ℝ) ∈ D) (hdD : u yk - u yq ∈ D)
    (hdq0 : HasDerivAt Qq aq 0) (hdqd : HasDerivAt Qq bq (0 + (u yk - u yq)))
    (hdk0 : HasDerivAt Qk ak 0) (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hduanti : StrictAntiOn du (Set.Ioo 0 1)) (hck : ck ∈ Set.Ioo (0 : ℝ) 1)
    (hcq : cq ∈ Set.Ioo (0 : ℝ) 1) (hgk : ginv du ck = ak) (hgq : ginv du cq = aq) :
    cq < ck := by
  have hd : 0 < u yk - u yq := sub_pos.mpr (hu hyq hyk hkq)
  have h6 := eq_22_4_6 hshift hdqd hdk0
  rw [zero_add] at hdqd
  have h8 := iv_deriv_lt hconc h0D hdD hd hdq0 hdqd
  have hg := foc_ginv_strictAnti hpos hduanti
  by_contra hcon
  rcases (not_lt.mp hcon).lt_or_eq with h | h
  · have := hg hck hcq h
    linarith
  · subst h; linarith

/-- LS, (22.4.9)–(22.4.10), p. 942: at `x = x̄_s`,
`u(1 − c̄_s) − u(1 − y_s) + β Σ_j Π_j Q_j(χ_j) = 0`
with `Q_j(χ_j) ≥ 0`, so `u(1 − c̄_s) ≤ u(1 − y_s)` and `y_s ≤ c̄_s`. -/
theorem eq_22_4_9_le {u : ℝ → ℝ} {β : ℝ} (hβ : 0 ≤ β) {p qv : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hq : ∀ j, 0 ≤ qv j) (hu : StrictMonoOn u (Set.Icc 0 1)) {ys cs : ℝ}
    (hys : ys ∈ Set.Icc (0 : ℝ) 1) (hcs : cs ∈ Set.Icc (0 : ℝ) 1)
    (h10 : u (1 - cs) - u (1 - ys) + β * ∑ j, p j * qv j = 0) : ys ≤ cs := by
  have hs : 0 ≤ β * ∑ j, p j * qv j :=
    mul_nonneg hβ (sum_nonneg fun j _ => mul_nonneg (hp j) (hq j))
  have hle : u (1 - cs) ≤ u (1 - ys) := by linarith
  have := (hu.le_iff_le ⟨by linarith [hcs.2], by linarith [hcs.1]⟩
    ⟨by linarith [hys.2], by linarith [hys.1]⟩).mp hle
  linarith

/-- LS, (22.4.9), p. 943 ("a symmetric argument"): at `x = 0` promise keeping binds,
`u(c̲_s) − u(y_s) + β Σ_j Π_j χ_j = 0` with `χ_j ≥ 0`, so `c̲_s ≤ y_s`. -/
theorem eq_22_4_9_ge {u : ℝ → ℝ} {β : ℝ} (hβ : 0 ≤ β) {p χ : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hχ : ∀ j, 0 ≤ χ j) (hu : StrictMonoOn u (Set.Icc 0 1)) {ys cs : ℝ}
    (hys : ys ∈ Set.Icc (0 : ℝ) 1) (hcs : cs ∈ Set.Icc (0 : ℝ) 1)
    (h0 : u cs - u ys + β * ∑ j, p j * χ j = 0) : cs ≤ ys := by
  have hs : 0 ≤ β * ∑ j, p j * χ j := mul_nonneg hβ (sum_nonneg fun j _ => mul_nonneg (hp j) (hχ j))
  exact (hu.le_iff_le hcs hys).mp (by linarith)

/-- LS, (22.4.9), pp. 942–943: in the top state `S` at `x = x̄_S`, the first-order conditions
(22.3.5b), complementary slackness, `Q_S'(x̄_S) < Q_j'(x̄_j)` for `j < S` (from (22.4.8)) and the
strict monotonicity of `Q_j` and `Q_j'` on `[0, x̄_j]` force `χ_j = x̄_j` for every `j`; then
(22.4.10)
gives `u(1 − c̄_S) = u(1 − y_S)`, i.e. `y_S = c̄_S`. -/
theorem eq_22_4_9_top {u : ℝ → ℝ} {β : ℝ} {p : Fin S → ℝ} {Q dQ : Fin S → ℝ → ℝ}
    {xbar χ lam th : Fin S → ℝ} {top : Fin S} {ys cs : ℝ} (hl : ∀ j, 0 ≤ lam j)
    (hχ : ∀ j, χ j ∈ Set.Icc 0 (xbar j)) (hQ : ∀ j, StrictAntiOn (Q j) (Set.Icc 0 (xbar j)))
    (hQx : ∀ j, Q j (xbar j) = 0) (hdQ : ∀ j, StrictAntiOn (dQ j) (Set.Icc 0 (xbar j)))
    (hlt : ∀ j, j ≠ top → dQ top (xbar top) < dQ j (xbar j))
    (h5b : ∀ j, dQ top (xbar top) = (1 + th j) * dQ j (χ j) + lam j)
    (hcst : ∀ j, th j * Q j (χ j) = 0) (hu : StrictMonoOn u (Set.Icc 0 1))
    (hys : ys ∈ Set.Icc (0 : ℝ) 1) (hcs : cs ∈ Set.Icc (0 : ℝ) 1)
    (h10 : u (1 - cs) - u (1 - ys) + β * ∑ j, p j * Q j (χ j) = 0) :
    (∀ j, χ j = xbar j) ∧ cs = ys := by
  have hx0 : ∀ j, 0 ≤ xbar j := fun j => (hχ j).1.trans (hχ j).2
  have hmem : ∀ j, xbar j ∈ Set.Icc 0 (xbar j) := fun j => ⟨hx0 j, le_rfl⟩
  have hQeq : ∀ j, Q j (χ j) = 0 → χ j = xbar j := by
    intro j h
    by_contra hne
    have := hQ j (hχ j) (hmem j) (lt_of_le_of_ne (hχ j).2 hne)
    linarith [hQx j]
  have hall : ∀ j, χ j = xbar j := by
    intro j
    by_cases hj : j = top
    · subst hj
      by_contra hne
      have hlt' : χ j < xbar j := lt_of_le_of_ne (hχ j).2 hne
      have hQp : 0 < Q j (χ j) := by
        have := hQ j (hχ j) (hmem j) hlt'
        linarith [hQx j]
      have ht0 : th j = 0 := by
        rcases mul_eq_zero.mp (hcst j) with h | h
        · exact h
        · linarith
      have hd := hdQ j (hχ j) (hmem j) hlt'
      have := h5b j
      rw [ht0] at this
      linarith [hl j]
    · by_contra hne
      have hlt' : χ j < xbar j := lt_of_le_of_ne (hχ j).2 hne
      have hQp : 0 < Q j (χ j) := by
        have := hQ j (hχ j) (hmem j) hlt'
        linarith [hQx j]
      have ht0 : th j = 0 := by
        rcases mul_eq_zero.mp (hcst j) with h | h
        · exact h
        · linarith
      have hd := hdQ j (hχ j) (hmem j) hlt'
      have := h5b j
      rw [ht0] at this
      linarith [hl j, hlt j hj]
  refine ⟨hall, ?_⟩
  have hz : ∑ j, p j * Q j (χ j) = 0 := sum_eq_zero fun j _ => by rw [hall j, hQx j, mul_zero]
  rw [hz, mul_zero, add_zero, sub_eq_zero] at h10
  have := hu.injOn ⟨by linarith [hcs.2], by linarith [hcs.1]⟩
    ⟨by linarith [hys.2], by linarith [hys.1]⟩ h10
  linarith

/-- LS, (22.4.9), p. 943 ("a symmetric argument"): in the bottom state `1` at `x = 0`, the
first-order conditions (22.3.5b) with `Q_j' ≤ 0`, complementary slackness `λ_j χ_j = 0`, and
`Q_j'(0) < Q_1'(0)` for `j > 1` force `χ_j = 0` for every `j`; binding promise keeping then gives
`u(c̲_1) = u(y_1)`, i.e. `y_1 = c̲_1`. -/
theorem eq_22_4_9_bottom {u : ℝ → ℝ} {β : ℝ} {p : Fin S → ℝ} {dQ : Fin S → ℝ → ℝ}
    {xbar χ lam th : Fin S → ℝ} {bot : Fin S} {ys cs : ℝ} (ht : ∀ j, 0 ≤ th j)
    (hχ : ∀ j, χ j ∈ Set.Icc 0 (xbar j)) (hdQ : ∀ j, StrictAntiOn (dQ j) (Set.Icc 0 (xbar j)))
    (hneg : ∀ j, dQ j (χ j) ≤ 0) (hgt : ∀ j, j ≠ bot → dQ j 0 < dQ bot 0)
    (h5b : ∀ j, dQ bot 0 = (1 + th j) * dQ j (χ j) + lam j) (hcsl : ∀ j, lam j * χ j = 0)
    (hu : StrictMonoOn u (Set.Icc 0 1)) (hys : ys ∈ Set.Icc (0 : ℝ) 1)
    (hcs : cs ∈ Set.Icc (0 : ℝ) 1) (hpk : u cs - u ys + β * ∑ j, p j * χ j = 0) :
    (∀ j, χ j = 0) ∧ cs = ys := by
  have hmem : ∀ j, (0 : ℝ) ∈ Set.Icc 0 (xbar j) := fun j => ⟨le_rfl, (hχ j).1.trans (hχ j).2⟩
  have hall : ∀ j, χ j = 0 := by
    intro j
    by_contra hne
    have hpos : 0 < χ j := lt_of_le_of_ne (hχ j).1 (Ne.symm hne)
    have hl0 : lam j = 0 := by
      rcases mul_eq_zero.mp (hcsl j) with h | h
      · exact h
      · linarith
    have hd := hdQ j (hmem j) (hχ j) hpos
    have h1 := h5b j
    rw [hl0, add_zero] at h1
    have h2 : (1 + th j) * dQ j (χ j) ≤ dQ j (χ j) := by nlinarith [ht j, hneg j]
    by_cases hj : j = bot
    · subst hj; linarith
    · linarith [hgt j hj]
  refine ⟨hall, ?_⟩
  have hz : ∑ j, p j * χ j = 0 := sum_eq_zero fun j _ => by rw [hall j, mul_zero]
  rw [hz, mul_zero, add_zero, sub_eq_zero] at hpk
  exact hu.injOn hcs hys hpk

/-- LS, §22.4.4, pp. 943–944: if the interval of `y_k` is degenerate (`c = y_k`, `χ_k ∈ {0}`), then
`0 = β Σ_j Π_j χ_j` forces `χ_j = 0`, and `0 = Q_k(0) = β Σ_j Π_j Q_j(χ_j)` forces `Q_j(χ_j) = 0`,
i.e. `χ_j = x̄_j`; hence `x̄_j = 0` for all `j`: autarky is the only sustainable allocation. -/
theorem iv_degenerate {β : ℝ} (hβ : 0 < β) {p : Fin S → ℝ} (hp : ∀ j, 0 < p j)
    {Q : Fin S → ℝ → ℝ} {xbar χ : Fin S → ℝ} (hχ : ∀ j, χ j ∈ Set.Icc 0 (xbar j))
    (hQ : ∀ j, StrictAntiOn (Q j) (Set.Icc 0 (xbar j))) (hQx : ∀ j, Q j (xbar j) = 0)
    (h1 : β * ∑ j, p j * χ j = 0) (h2 : β * ∑ j, p j * Q j (χ j) = 0) : ∀ j, xbar j = 0 := by
  intro j
  have hQ0 : ∀ j, 0 ≤ Q j (χ j) := fun j => by
    rw [← hQx j]
    exact (hQ j).antitoneOn (hχ j) ⟨(hχ j).1.trans (hχ j).2, le_rfl⟩ (hχ j).2
  have hs1 := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hp j).le (hχ j).1).mp
    ((mul_eq_zero.mp h1).resolve_left hβ.ne') j (mem_univ j)
  have hs2 := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hp j).le (hQ0 j)).mp
    ((mul_eq_zero.mp h2).resolve_left hβ.ne') j (mem_univ j)
  have hχ0 : χ j = 0 := (mul_eq_zero.mp hs1).resolve_left (hp j).ne'
  have hQ0' : Q j (χ j) = 0 := (mul_eq_zero.mp hs2).resolve_left (hp j).ne'
  by_contra hne
  have hlt : χ j < xbar j := by
    rw [hχ0]
    exact lt_of_le_of_ne ((hχ j).1.trans (hχ j).2) (Ne.symm hne)
  have := hQ j (hχ j) ⟨(hχ j).1.trans (hχ j).2, le_rfl⟩ hlt
  linarith [hQx j]

end LS.NoCommitment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Continuation values à la Kocherlakota

LS, §22.9, pp. 955–959. In the symmetric environment (22.9.1a,b) the intervals are symmetric,
`c̲_j = 1 − c̄_{S+1−j}` (22.9.1c; states reversed by `Fin.rev`), and there is no first-best
sustainable allocation, `c̄_1 < c̲_S`. Kocherlakota's Proposition 4.2 asserts a nondegenerate
limiting distribution of continuation values; the book shows this holds exactly when `S > 2`.

Proved: (22.9.1c) in both forms (`eq_22_9_1c`); (22.9.2) `c̲_S > ½` (`eq_22_9_2`); (22.9.3)
`ĉ_i = min{c̄_i, c̲_S}` (`eq_22_9_3`); (22.9.5) in all four cases at once, with strict inequality
for `1 < i < S` and equality for `i = 1` and `i = S` (`eq_22_9_5`, `sy_eq_first`, `sy_eq_last`);
the **theorem of §22.9.1**: for `S > 2` the household with the highest endowment has a strictly
larger continuation value than the other household, `v(c̲_S) > P(v(c̲_S)) = v(c̄_1)`
(`sy_nondegenerate`), while for `S = 2` the two coincide (`sy_degenerate_two`); and §22.9.2:
across a gap `c̄_k < c̲_{k+1}` the continuation value does not move although a participation
constraint binds (`sy_flat`).

The four cases a–d of p. 957 are handled at once by writing
`1 − min{c̄_{S+1−i}, c̲_S} = max{c̲_i, c̄_1}`.
-/

namespace LS.NoCommitment

open Finset

variable {n : ℕ}

/-- LS, (22.9.1c), p. 955: symmetric intervals, `c̲_j = 1 − c̄_{S+1−j}` and
`c̄_j = 1 − c̲_{S+1−j}`. -/
theorem eq_22_9_1c {S : ℕ} {lo hi : Fin S → ℝ} (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    (s : Fin S) : lo (Fin.rev s) = 1 - hi s ∧ hi (Fin.rev s) = 1 - lo s := by
  refine ⟨hsym s, ?_⟩
  have := hsym (Fin.rev s)
  rw [Fin.rev_rev] at this
  linarith

/-- LS, (22.9.2), p. 955: without first-best allocations, `c̄_1 < c̲_S`, and by symmetry
`c̲_S = 1 − c̄_1`, so `c̲_S > ½`. -/
theorem eq_22_9_2 {lo hi : Fin (n + 1) → ℝ} (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    (hnfb : hi 0 < lo (Fin.last n)) : 1 / 2 < lo (Fin.last n) ∧ lo (Fin.last n) = 1 - hi 0 := by
  have h := hsym 0
  rw [Fin.rev_zero] at h
  exact ⟨by linarith, h⟩

/-- LS, (22.9.3), p. 956: from `c△ = c̲_S`, next period's consumption is `ĉ_i = min{c̄_i, c̲_S}`. -/
theorem eq_22_9_3 {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hlh : ∀ s, lo s ≤ hi s)
    (i : Fin (n + 1)) : clampC lo hi i (lo (Fin.last n)) = min (hi i) (lo (Fin.last n)) := by
  unfold clampC
  rw [min_comm]
  exact max_eq_right (le_min (hlh i) (hlo (Fin.le_last i)))

/-- The reflected next-period consumption: `1 − ĉ_{S+1−i} = max{c̲_i, c̄_1}`. -/
theorem sy_reflect {lo hi : Fin (n + 1) → ℝ} (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    (i : Fin (n + 1)) :
    1 - min (hi (Fin.rev i)) (lo (Fin.last n)) = max (lo i) (hi 0) := by
  have h0 : lo (Fin.last n) = 1 - hi 0 := by
    have := hsym 0
    rwa [Fin.rev_zero] at this
  rw [(eq_22_9_1c hsym i).2]
  rcases le_total (1 - lo i) (lo (Fin.last n)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; linarith

/-- LS, (22.9.5), p. 956, cases a–d of p. 957: `min{c̄_i, c̲_S} ≥ 1 − min{c̄_{S+1−i}, c̲_S}` for
every `i`, strictly for `1 < i < S`. -/
theorem eq_22_9_5 {lo hi : Fin (n + 1) → ℝ} (hlo : StrictMono lo) (hhi : StrictMono hi)
    (hlh : ∀ s, lo s < hi s) (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    (hnfb : hi 0 < lo (Fin.last n)) (i : Fin (n + 1)) :
    1 - min (hi (Fin.rev i)) (lo (Fin.last n)) ≤ min (hi i) (lo (Fin.last n)) ∧
      (i ≠ 0 → i ≠ Fin.last n →
        1 - min (hi (Fin.rev i)) (lo (Fin.last n)) < min (hi i) (lo (Fin.last n))) := by
  rw [sy_reflect hsym i]
  refine ⟨max_le (le_min (hlh i).le (hlo.monotone (Fin.le_last i)))
    (le_min (hhi.monotone (Fin.zero_le i)) hnfb.le), fun h0 hl => ?_⟩
  exact max_lt (lt_min (hlh i) (hlo (lt_of_le_of_ne (Fin.le_last i) hl)))
    (lt_min (hhi (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm h0))) hnfb)

/-- LS, p. 957, exception (1): for `i = 1` (case b) (22.9.5) holds with equality. -/
theorem sy_eq_first {lo hi : Fin (n + 1) → ℝ} (hlh : ∀ s, lo s ≤ hi s)
    (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s) (hnfb : hi 0 < lo (Fin.last n)) :
    1 - min (hi (Fin.rev 0)) (lo (Fin.last n)) = min (hi 0) (lo (Fin.last n)) := by
  rw [sy_reflect hsym 0, max_eq_right (hlh 0), min_eq_left hnfb.le]

/-- LS, p. 957, exception (2): for `i = S` (case c) (22.9.5) holds with equality. -/
theorem sy_eq_last {lo hi : Fin (n + 1) → ℝ} (hlh : ∀ s, lo s ≤ hi s)
    (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s) (hnfb : hi 0 < lo (Fin.last n)) :
    1 - min (hi (Fin.rev (Fin.last n))) (lo (Fin.last n)) =
      min (hi (Fin.last n)) (lo (Fin.last n)) := by
  rw [sy_reflect hsym, max_eq_left hnfb.le, min_eq_right (hlh _)]

/-- The two values in (22.9.4): `v(c̲_S) = Σ_i Π_i [u(ĉ_i) + β v(ĉ_i)]` and
`P(v(c̲_S)) = Σ_i Π_i [u(1 − ĉ_{S+1−i}) + β v(1 − ĉ_{S+1−i})]`. -/
theorem eq_22_9_4 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin (n + 1) → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) (hps : ∀ s, p (Fin.rev s) = p s)
    (hlo : Monotone lo) (hlh : ∀ s, lo s ≤ hi s) (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    {u : ℝ → ℝ} {B : ℝ} (hB : ∀ s c, |u (clampC lo hi s c)| ≤ B) :
    pathVal β p lo hi u (lo (Fin.last n)) = ∑ i, p i *
        (u (min (hi i) (lo (Fin.last n))) +
          β * pathVal β p lo hi u (min (hi i) (lo (Fin.last n)))) ∧
      pathVal β p lo hi (fun x => u (1 - x)) (lo (Fin.last n)) = ∑ i, p i *
        (u (1 - min (hi (Fin.rev i)) (lo (Fin.last n))) +
          β * pathVal β p lo hi u (1 - min (hi (Fin.rev i)) (lo (Fin.last n)))) := by
  have hB2 : ∀ s c, |(fun x => u (1 - x)) (clampC lo hi s c)| ≤ B := by
    intro s c
    have := hB (Fin.rev s) (1 - c)
    rw [pv_clampC_symm hlh hsym] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [eq_22_8_3 hβ0 hβ1 hp hsum hB]
    exact sum_congr rfl fun i _ => by rw [eq_22_9_3 hlo hlh]
  · rw [eq_22_8_3 hβ0 hβ1 hp hsum hB2]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, hps, eq_22_9_3 hlo hlh, eq_22_9_1d β hlh hsym hps]

/-- LS, §22.9.1, pp. 955–957, the case `S > 2`: the type 1 household entering with the highest
endowment (`c△ = c̲_S`) has a strictly larger continuation value than the other household,
`v(c̲_S) > P(v(c̲_S))`, and `P(v(c̲_S)) = v(1 − c̲_S) = v(c̄_1)`: the limiting distribution of
continuation values is nondegenerate. -/
theorem sy_nondegenerate {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin (n + 1) → ℝ}
    (hn : 2 ≤ n) (hp : ∀ s, 0 < p s) (hsum : ∑ s, p s = 1) (hps : ∀ s, p (Fin.rev s) = p s)
    (hlo : StrictMono lo) (hhi : StrictMono hi) (hlh : ∀ s, lo s < hi s)
    (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s) (hnfb : hi 0 < lo (Fin.last n)) {u : ℝ → ℝ}
    (hu : StrictMonoOn u (Set.Icc (lo 0) (hi (Fin.last n)))) {B : ℝ}
    (hB : ∀ s c, |u (clampC lo hi s c)| ≤ B) :
    pathVal β p lo hi (fun x => u (1 - x)) (lo (Fin.last n)) <
        pathVal β p lo hi u (lo (Fin.last n)) ∧
      pathVal β p lo hi (fun x => u (1 - x)) (lo (Fin.last n)) =
        pathVal β p lo hi u (hi 0) := by
  have hlh' : ∀ s, lo s ≤ hi s := fun s => (hlh s).le
  obtain ⟨h1, h2⟩ := eq_22_9_4 hβ0 hβ1 (fun s => (hp s).le) hsum hps hlo.monotone hlh' hsym hB
  have hD : ∀ s c, clampC lo hi s c ∈ Set.Icc (lo 0) (hi (Fin.last n)) :=
    pv_clampC_mem (fun s => hlo.monotone (Fin.zero_le s))
      (fun s => hhi.monotone (Fin.le_last s)) hlh'
  have hvm := pv_monotone hβ0 hβ1 (fun s => (hp s).le) hsum hD hu.monotoneOn hB
  have hL : 1 - lo (Fin.last n) = hi 0 := by linarith [(eq_22_9_2 hsym hnfb).2]
  refine ⟨?_, by rw [eq_22_9_1d β hlh' hsym hps, hL]⟩
  rw [h1, h2]
  -- membership of the two arguments in the domain of `u`
  have hlast : hi (Fin.last n) = 1 - lo 0 := by
    have := (eq_22_9_1c hsym 0).2
    rwa [Fin.rev_zero] at this
  have hm1 : ∀ i, min (hi i) (lo (Fin.last n)) ∈ Set.Icc (lo 0) (hi (Fin.last n)) := fun i =>
    ⟨le_min ((hlo.monotone (Fin.zero_le i)).trans (hlh' i)) (hlo.monotone (Fin.zero_le _)),
      (min_le_left _ _).trans (hhi.monotone (Fin.le_last i))⟩
  have hm2 : ∀ i, 1 - min (hi (Fin.rev i)) (lo (Fin.last n)) ∈
      Set.Icc (lo 0) (hi (Fin.last n)) := by
    intro i
    obtain ⟨a, b⟩ := hm1 (Fin.rev i)
    exact ⟨by linarith, by linarith⟩
  have hle : ∀ i, 1 - min (hi (Fin.rev i)) (lo (Fin.last n)) ≤ min (hi i) (lo (Fin.last n)) :=
    fun i => (eq_22_9_5 hlo hhi hlh hsym hnfb i).1
  refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (add_le_add
    (hu.monotoneOn (hm2 i) (hm1 i) (hle i))
    (mul_le_mul_of_nonneg_left (hvm (hle i)) hβ0)) (hp i).le) ⟨⟨1, by omega⟩, mem_univ _, ?_⟩
  have hne0 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hnel : (⟨1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hlt := (eq_22_9_5 hlo hhi hlh hsym hnfb _).2 hne0 hnel
  exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (hu (hm2 _) (hm1 _) hlt)
    (mul_le_mul_of_nonneg_left (hvm hlt.le) hβ0)) (hp _)

/-- LS, §22.9.1, pp. 957–958, the case `S = 2`: both exceptions of (22.9.5) occur, and the two
households' continuation values coincide, `v(c̲_2) = P(v(c̲_2))`: the limiting distribution of
continuation values is degenerate (correcting Kocherlakota's Proposition 4.2 for `S = 2`). -/
theorem sy_degenerate_two {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin 2 → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) (hps : ∀ s, p (Fin.rev s) = p s)
    (hlo : Monotone lo) (hlh : ∀ s, lo s ≤ hi s) (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    (hnfb : hi 0 < lo (Fin.last 1)) {u : ℝ → ℝ} {B : ℝ}
    (hB : ∀ s c, |u (clampC lo hi s c)| ≤ B) :
    pathVal β p lo hi (fun x => u (1 - x)) (lo (Fin.last 1)) =
      pathVal β p lo hi u (lo (Fin.last 1)) := by
  obtain ⟨h1, h2⟩ := eq_22_9_4 hβ0 hβ1 hp hsum hps hlo hlh hsym hB
  rw [h1, h2]
  refine sum_congr rfl fun i _ => ?_
  have : 1 - min (hi (Fin.rev i)) (lo (Fin.last 1)) = min (hi i) (lo (Fin.last 1)) := by
    fin_cases i
    · exact sy_eq_first hlh hsym hnfb
    · exact sy_eq_last hlh hsym hnfb
  rw [this]

/-- LS, §22.9.2, pp. 958–959: if adjacent intervals are disjoint, `c̄_k < c̲_{k+1}`, then
`v(c̄_k) = v(c̲_{k+1}) = v̂`, while moving from `c̄_k` to state `k + 1` raises consumption to
`c̲_{k+1}` (type 1's participation constraint binds) and moving back from `c̲_{k+1}` to state `k`
lowers it to `c̄_k`: consumption responds, the continuation value does not. -/
theorem sy_flat (β : ℝ) (p : Fin (n + 1) → ℝ) {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo)
    (hhi : Monotone hi) {k k' : Fin (n + 1)} (hkk : ∀ s, s ≤ k ∨ k' ≤ s)
    (hgap : hi k < lo k') (hlhk : lo k ≤ hi k) (f : ℝ → ℝ) :
    pathVal β p lo hi f (hi k) = pathVal β p lo hi f (lo k') ∧
      clampC lo hi k' (hi k) = lo k' ∧ clampC lo hi k (lo k') = hi k := by
  refine ⟨eq_22_8_9 β p lo hi f (pv_gap_clamp hlo hhi hkk ⟨le_rfl, hgap.le⟩
    ⟨hgap.le, le_rfl⟩), ?_, ?_⟩
  · unfold clampC
    exact max_eq_left ((min_le_left _ _).trans hgap.le)
  · unfold clampC
    rw [min_eq_right hgap.le]
    exact max_eq_right hlhk

end LS.NoCommitment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A two-state example: amnesia overwhelms memory

LS, §22.10, pp. 959–965. Endowments `{1 − y, y}` with `y ∈ (½, 1)`, each with probability `½`,
`v_aut = ½[u(y) + u(1 − y)]/(1 − β)`. In the stationary allocation the household whose
participation constraint binds consumes `c` and the other `1 − c`.

Proved: (22.10.1), the two promise-keeping constraints force `v⁺ = v⁻ = v`
(`eq_22_10_1`); the welfare `u(1 − c) + βv(c)` of the low-endowment household is strictly
decreasing in `c ∈ [½, 1)` for strictly increasing concave `u` (`ts_welfare_strictAnti`), so the
optimal `c` in (22.10.2) is the least sustainable `c ∈ [½, y]` (`eq_22_10_2`); (22.10.6),
`P(v_max) = v_aut` and `c⁺ = y`
(`eq_22_10_6`); (22.10.7) (`eq_22_10_7`); the slope `dP(v̂)/dv̂ = −u'(1 − c⁺)/u'(c⁺)` obtained by
totally differentiating (22.10.3a,b) (`ts_dP_dv`); the kink at `v̄`, one-sided slopes
`−u'(1 − c)/u'(c) < −1 < −u'(c)/u'(1 − c)` (`ts_kink`); and footnote 11, `x₂ = 0`
(`ts_footnote_11`).

Not formalised: the numerical value `c = .536` (Figures 22.10.1–22.10.2, computed); see the
corrections file for footnote 14.
-/

namespace LS.NoCommitment

/-- LS, (22.10.1), p. 960: the promise-keeping constraints
`v⁺ = ½[u(c) + βv⁺] + ½[u(1 − c) + βv⁻]` and `v⁻ = ½[u(c) + βv⁺] + ½[u(1 − c) + βv⁻]` give
`v⁺ = v⁻ = v = ½[u(c) + u(1 − c)]/(1 − β)`. -/
theorem eq_22_10_1 {β vp vm uc u1c : ℝ} (hβ1 : β < 1)
    (hp : vp = 1 / 2 * (uc + β * vp) + 1 / 2 * (u1c + β * vm))
    (hm : vm = 1 / 2 * (uc + β * vp) + 1 / 2 * (u1c + β * vm)) :
    vp = vm ∧ vp = 1 / 2 / (1 - β) * (uc + u1c) := by
  have he : vp = vm := by rw [hp, ← hm]
  refine ⟨he, ?_⟩
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [← he] at hp
  field_simp
  linarith

/-- The sum `u(c) + u(1 − c)` is nonincreasing on `[½, 1]` for concave `u` (used in (22.10.2)). -/
theorem ts_sum_antitone {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.Icc 0 1) u) {c c' : ℝ}
    (hc : 1 / 2 ≤ c) (hcc : c ≤ c') (hc' : c' ≤ 1) : u c' + u (1 - c') ≤ u c + u (1 - c) := by
  rcases eq_or_lt_of_le hcc with h | h
  · rw [h]
  have hd : 0 < 2 * c' - 1 := by linarith
  set l := (c + c' - 1) / (2 * c' - 1) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hl1 : l ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hm1 : c' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hc'⟩
  have hm2 : 1 - c' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hne : 2 * c' - 1 ≠ 0 := hd.ne'
  have hl' : l * (2 * c' - 1) = c + c' - 1 := by rw [hl]; exact div_mul_cancel₀ _ hne
  have e1 : l * c' + (1 - l) * (1 - c') = c := by linear_combination hl'
  have e2 : (1 - l) * c' + l * (1 - c') = 1 - c := by linear_combination -hl'
  have k1 := hu.2 hm1 hm2 hl0 (by linarith) (by ring : l + (1 - l) = 1)
  have k2 := hu.2 hm1 hm2 (by linarith) hl0 (by ring : (1 - l) + l = 1)
  simp only [smul_eq_mul] at k1 k2
  rw [e1] at k1
  rw [e2] at k2
  nlinarith

/-- LS, (22.10.2) and Figure 22.10.1, p. 961: the welfare `u(1 − c) + βv(c)` of the household
with the low endowment, `v(c) = ½[u(c) + u(1 − c)]/(1 − β)`, is strictly decreasing in
`c ∈ [½, 1]`. -/
theorem ts_welfare_strictAnti {u : ℝ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hmono : StrictMonoOn u (Set.Icc 0 1)) (hconc : ConcaveOn ℝ (Set.Icc 0 1) u) :
    StrictAntiOn (fun c => u (1 - c) + β * (1 / 2 / (1 - β) * (u c + u (1 - c))))
      (Set.Icc (1 / 2) 1) := by
  intro c hc c' hc' hcc
  have h1 : u (1 - c') < u (1 - c) :=
    hmono ⟨by linarith [hc'.2], by linarith [hc'.1]⟩ ⟨by linarith [hc.2], by linarith [hc.1]⟩
      (by linarith)
  have h2 := ts_sum_antitone hconc hc.1 hcc.le hc'.2
  have hk : 0 ≤ β * (1 / 2 / (1 - β)) := mul_nonneg hβ0 (div_nonneg (by norm_num) (by linarith))
  have := mul_le_mul_of_nonneg_left h2 hk
  simp only
  nlinarith

/-- LS, (22.10.2), p. 961: the best sustainable `c` is the least `c ∈ [½, y]` satisfying the
participation constraint (22.10.2b) (a set containing `c = y`, autarky). -/
theorem eq_22_10_2 {u : ℝ → ℝ} {β y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hy : y ≤ 1)
    (hmono : StrictMonoOn u (Set.Icc 0 1)) (hconc : ConcaveOn ℝ (Set.Icc 0 1) u) {cstar : ℝ}
    (hstar : cstar ∈ Set.Icc (1 / 2) y)
    (hleast : ∀ c ∈ Set.Icc (1 / 2) y, 0 ≤ u c + β * (1 / 2 / (1 - β) * (u c + u (1 - c))) -
      (u y + β * (1 / 2 / (1 - β) * (u y + u (1 - y)))) → cstar ≤ c) :
    ∀ c ∈ Set.Icc (1 / 2) y, 0 ≤ u c + β * (1 / 2 / (1 - β) * (u c + u (1 - c))) -
        (u y + β * (1 / 2 / (1 - β) * (u y + u (1 - y)))) →
        u (1 - c) + β * (1 / 2 / (1 - β) * (u c + u (1 - c))) ≤
          u (1 - cstar) + β * (1 / 2 / (1 - β) * (u cstar + u (1 - cstar))) := by
  intro c hc hpc
  have hle := hleast c hc hpc
  exact (ts_welfare_strictAnti hβ0 hβ1 hmono hconc).antitoneOn
    ⟨hstar.1, hstar.2.trans hy⟩ ⟨hc.1, hc.2.trans hy⟩ hle

/-- LS, (22.10.6), p. 963: from (22.10.3b), (22.10.5) and the binding participation constraint
of the high-endowment household in the stationary allocation, `u(c) + βv = u(y) + βv_aut`,
`P(v_max) = ½[u(1 − y) + βv_aut] + ½[u(c) + βv] = v_aut`; then (22.10.5) gives
`u(1 − c⁺) = u(1 − y)`, so `c⁺ = y` for injective `u`. -/
theorem eq_22_10_6 {u : ℝ → ℝ} {β y c cp v vaut Pv : ℝ}
    (hvaut : vaut = 1 / 2 / (1 - β) * (u y + u (1 - y))) (hβ1 : β < 1)
    (h3b : Pv = 1 / 2 * (u (1 - cp) + β * Pv) + 1 / 2 * (u c + β * v))
    (h5 : u (1 - cp) + β * Pv = u (1 - y) + β * vaut) (hpc : u c + β * v = u y + β * vaut)
    (hinj : Set.InjOn u (Set.Icc 0 1)) (hcp : cp ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Pv = 1 / 2 * (u (1 - y) + β * vaut) + 1 / 2 * (u c + β * v) ∧ Pv = vaut ∧ cp = y := by
  have h6 : Pv = 1 / 2 * (u (1 - y) + β * vaut) + 1 / 2 * (u c + β * v) := by
    rw [← h5]; exact h3b
  have h1 : (1 - β) ≠ 0 := by linarith
  have hP : Pv = vaut := by
    rw [h6, hpc, hvaut]
    field_simp
    ring
  refine ⟨h6, hP, ?_⟩
  rw [hP] at h5
  have h7 : u (1 - cp) = u (1 - y) := by linarith
  have := hinj ⟨by linarith [hcp.2], by linarith [hcp.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩
    h7
  linarith

/-- LS, (22.10.7), p. 963: solving (22.10.3a) with `c⁺ = y`,
`v_max = [u(y) + u(1 − c) + βv]/(2 − β)`. -/
theorem eq_22_10_7 {u : ℝ → ℝ} {β y c v vmax : ℝ} (hβ1 : β < 1)
    (h3a : vmax = 1 / 2 * (u y + β * vmax) + 1 / 2 * (u (1 - c) + β * v)) :
    vmax = 1 / (2 - β) * (u y + u (1 - c) + β * v) := by
  have h1 : (2 - β) ≠ 0 := by linarith
  field_simp
  linarith

/-- LS, p. 963: totally differentiating (22.10.3a,b) in `c⁺`: with
`v̂(c⁺) = [½u(c⁺) + K₁]/(1 − β/2)` and `P(c⁺) = [½u(1 − c⁺) + K₂]/(1 − β/2)` (the solutions of
(22.10.3a,b)), `dP(v̂)/dv̂ = −u'(1 − c⁺)/u'(c⁺)`. -/
theorem ts_dP_dv {u : ℝ → ℝ} {du1 duc β K₁ K₂ cp : ℝ} (hβ1 : β < 1)
    (hdc : HasDerivAt u duc cp) (hd1 : HasDerivAt u du1 (1 - cp)) :
    HasDerivAt (fun x => (1 / 2 * u x + K₁) / (1 - β / 2)) (1 / 2 * duc / (1 - β / 2)) cp ∧
      HasDerivAt (fun x => (1 / 2 * u (1 - x) + K₂) / (1 - β / 2))
        (1 / 2 * (-du1) / (1 - β / 2)) cp ∧
      (1 / 2 * (-du1) / (1 - β / 2)) / (1 / 2 * duc / (1 - β / 2)) = -du1 / duc := by
  have hden : (1 - β / 2) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have := ((hdc.const_mul (1 / 2)).add (hasDerivAt_const cp K₁)).div_const (1 - β / 2)
    simpa using this
  · have h1 : HasDerivAt (fun x => u (1 - x)) (du1 * (-1)) cp := by
      have := HasDerivAt.comp cp hd1 (HasDerivAt.const_sub 1 (hasDerivAt_id cp))
      simpa [Function.comp_def] using this
    have := ((h1.const_mul (1 / 2)).add (hasDerivAt_const cp K₂)).div_const (1 - β / 2)
    simpa [mul_neg] using this
  · rw [div_div_div_cancel_right₀ hden]
    by_cases hd : duc = 0
    · simp [hd]
    · field_simp

/-- LS, pp. 963–964, the kink at `v̄`: for `c ∈ (½, 1)` and `u'` positive and strictly
decreasing, the right slope `−u'(1 − c)/u'(c)` is below `−1` and the left slope
`−u'(c)/u'(1 − c)` is above `−1`. -/
theorem ts_kink {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) :
    -du (1 - c) / du c < -1 ∧ -1 < -du c / du (1 - c) := by
  have m1 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hc1⟩
  have m2 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h := hanti m2 m1 (by linarith)
  have p1 := hpos c m1
  have p2 := hpos _ m2
  constructor
  · rw [neg_div, neg_lt_neg_iff, one_lt_div p1]; exact h
  · rw [neg_div, neg_lt_neg_iff, div_lt_one p2]; exact h

/-- LS, footnote 11, p. 965: in Thomas and Worrall's formulation the stationary state vector has
`x₂ = u(c) − u(y) + β(v − v_aut) = 0` (type 1's participation constraint binds in state 2). -/
theorem ts_footnote_11 {u : ℝ → ℝ} {β y c v vaut : ℝ} (hpc : u c + β * v = u y + β * vaut) :
    u c - u y + β * (v - vaut) = 0 := by
  linarith

end LS.NoCommitment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A three-state example

LS, §22.11, pp. 965–973. Endowments `{1 − y, ½, y}` with probabilities `{Π/2, 1 − Π, Π/2}` (here
`r` for `Π`). In the stationary allocation the household with the binding constraint consumes
`c`, the household that last had `y` consumes `ĉ` in state 2, and we write `u_c = u(c)`,
`u_{1c} = u(1 − c)`, `u_h = u(ĉ)`, `u_{1h} = u(1 − ĉ)`.

Proved: (22.11.4a,b) make `w̄⁺ = ŵ⁺` and `w̄⁻ = ŵ⁻` (`eq_22_11_4`); the closed forms (22.11.5a)
(`eq_22_11_5a`) and (22.11.5b) (`eq_22_11_5b`) with `κ = [1 − (1 − Π/2)β]⁻¹`; and the Pareto
frontier of §22.11.2: both pairs of formulas, at `c△ = ĉ` and at `c△ = c`, give the initial
assignment `{w⁺, P(w⁺)} = {w⁺, w⁻}` (`th_frontier_low`, `th_frontier_high`), the flat stretch where
the frontier is not differentiable.

Not formalised: the optimisation (22.11.6) and Figures 22.11.1–22.11.4 (computed for
`(β, γ, Π, y) = (.7, 1.1, .6, .7)`), the thresholds `Π ≈ .4` and `Π ≈ .94` (numerical).
-/

namespace LS.NoCommitment

/-- LS, (22.11.4a,b), p. 967: the right sides for `w̄⁺` and `ŵ⁺` coincide, and so do those for
`w̄⁻` and `ŵ⁻`; hence `w̄⁺ = ŵ⁺ ≡ w⁺` and `w̄⁻ = ŵ⁻ ≡ w⁻`. -/
theorem eq_22_11_4 {r β uc u1c uh u1h wbp whp wbm whm : ℝ}
    (h1 : wbp = r / 2 * (uc + β * wbp) + (1 - r) * (uh + β * whp) + r / 2 * (u1c + β * wbm))
    (h2 : whp = r / 2 * (uc + β * wbp) + (1 - r) * (uh + β * whp) + r / 2 * (u1c + β * wbm))
    (h3 : wbm = r / 2 * (uc + β * wbp) + (1 - r) * (u1h + β * whm) + r / 2 * (u1c + β * wbm))
    (h4 : whm = r / 2 * (uc + β * wbp) + (1 - r) * (u1h + β * whm) + r / 2 * (u1c + β * wbm)) :
    wbp = whp ∧ wbm = whm := by
  exact ⟨by rw [h1, ← h2], by rw [h3, ← h4]⟩

/-- LS, (22.11.5b), p. 967: `w⁻ = w⁺ − (1 − Π)/(1 − β(1 − Π)) [u(ĉ) − u(1 − ĉ)]`. -/
theorem eq_22_11_5b {r β uc u1c uh u1h wp wm : ℝ} (hden : 1 - β * (1 - r) ≠ 0)
    (hp : wp = r / 2 * (uc + β * wp) + (1 - r) * (uh + β * wp) + r / 2 * (u1c + β * wm))
    (hm : wm = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * wm) + r / 2 * (u1c + β * wm)) :
    wm = wp - (1 - r) / (1 - β * (1 - r)) * (uh - u1h) := by
  have hD : (wp - wm) * (1 - β * (1 - r)) = (1 - r) * (uh - u1h) := by
    linear_combination hp - hm
  have : wp - wm = (1 - r) / (1 - β * (1 - r)) * (uh - u1h) := by
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    linear_combination hD
  linarith

/-- LS, (22.11.5a), p. 967: with `κ = [1 − (1 − Π/2)β]⁻¹`,
`w⁺ = {(Π/2)[1 + βκΠ/2][u(c) + u(1 − c)] + (1 − Π)[u(ĉ) + βκΠu(1 − ĉ)/2]} /
{[1 − β(1 − Π)](1 − β)κ}`. -/
theorem eq_22_11_5a {r β uc u1c uh u1h wp wm : ℝ} (hden : 1 - β * (1 - r) ≠ 0)
    (hβ1 : β ≠ 1) (hk : 1 - (1 - r / 2) * β ≠ 0)
    (hp : wp = r / 2 * (uc + β * wp) + (1 - r) * (uh + β * wp) + r / 2 * (u1c + β * wm))
    (hm : wm = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * wm) + r / 2 * (u1c + β * wm)) :
    wp = (r / 2 * (1 + β * (1 - (1 - r / 2) * β)⁻¹ * r / 2) * (uc + u1c) +
        (1 - r) * (uh + β * (1 - (1 - r / 2) * β)⁻¹ * r * u1h / 2)) /
      ((1 - β * (1 - r)) * (1 - β) * (1 - (1 - r / 2) * β)⁻¹) := by
  have hD : (wp - wm) * (1 - β * (1 - r)) = (1 - r) * (uh - u1h) := by
    linear_combination hp - hm
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have key : wp * ((1 - β) * (1 - β * (1 - r))) = (1 - β * (1 - r)) *
      (r / 2 * (uc + u1c) + (1 - r) * uh) - β * r / 2 * ((1 - r) * (uh - u1h)) := by
    linear_combination (1 - β * (1 - r)) * hp - β * r / 2 * hD
  set k := (1 - (1 - r / 2) * β)⁻¹ with hkdef
  have hk' : k * (1 - (1 - r / 2) * β) = 1 := inv_mul_cancel₀ hk
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hden h1) (inv_ne_zero hk))]
  linear_combination k * key + (r / 2 * (uc + u1c) + (1 - r) * uh) * hk'

/-- LS, §22.11.2, p. 972, the range `c△ ∈ [½, ĉ]` evaluated at `c△ = ĉ`: the formulas give
`v = w⁺` and `P(v) = w⁻`. -/
theorem th_frontier_low {r β uc u1c uh u1h wp wm v Pv : ℝ} (hden : 1 - β * (1 - r) ≠ 0)
    (hp : wp = r / 2 * (uc + β * wp) + (1 - r) * (uh + β * wp) + r / 2 * (u1c + β * wm))
    (hm : wm = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * wm) + r / 2 * (u1c + β * wm))
    (hv : v = r / 2 * (u1c + β * wm) + (1 - r) * (uh + β * v) + r / 2 * (uc + β * wp))
    (hP : Pv = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * Pv) + r / 2 * (u1c + β * wm)) :
    v = wp ∧ Pv = wm := by
  have e1 : (v - wp) * (1 - β * (1 - r)) = 0 := by linear_combination hv - hp
  have e2 : (Pv - wm) * (1 - β * (1 - r)) = 0 := by linear_combination hP - hm
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hden),
    sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right hden)⟩

/-- LS, §22.11.2, p. 973, the range `c△ ∈ [c, y]` evaluated at `c△ = c`: the formulas again give
`v = w⁺` and `P(v) = w⁻`; so the initial assignment is `{w⁺, P(w⁺)} = {w⁺, w⁻}` for every
`c△ ∈ [ĉ, c]`. -/
theorem th_frontier_high {r β uc u1c uh u1h wp wm v Pv : ℝ} (hden : 1 - β * r / 2 ≠ 0)
    (hp : wp = r / 2 * (uc + β * wp) + (1 - r) * (uh + β * wp) + r / 2 * (u1c + β * wm))
    (hm : wm = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * wm) + r / 2 * (u1c + β * wm))
    (hv : v = r / 2 * (u1c + β * wm) + (1 - r) * (uh + β * wp) + r / 2 * (uc + β * v))
    (hP : Pv = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * wm) + r / 2 * (u1c + β * Pv)) :
    v = wp ∧ Pv = wm := by
  have e1 : (v - wp) * (1 - β * r / 2) = 0 := by linear_combination hv - hp
  have e2 : (Pv - wm) * (1 - β * r / 2) = 0 := by linear_combination hP - hm
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hden),
    sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right hden)⟩

end LS.NoCommitment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Decentralization: Kehoe–Levine and Alvarez–Jermann

LS, §22.14–§22.15, pp. 975–979. Kehoe and Levine add the participation constraints (22.2.1) to the
Arrow–Debreu budget constraints (22.14.1); Alvarez and Jermann price Arrow securities by the
kernel (22.15.3), the larger of the two households' marginal rates of substitution.

Proved: on any finite set of histories, a budget set (22.14.1a) restricted by participation
constraints with concave `u` is **convex** (`dc_KL_budget_convex`), the property the text uses to
invoke the second welfare theorem; the kernel (22.15.3) is at least each household's marginal rate
of substitution (`eq_22_15_3`); with two households sharing a unit endowment the larger of the two
ratios of marginal utilities is `≥ 1`, and `> 1` exactly when consumption moves (`dc_max_ratio`),
so the risk-free rate is at most `β⁻¹`, and strictly below `β⁻¹` when some participation
constraint binds with positive probability (`dc_rate_le`, `dc_rate_lt`); the bond price in the
two-state stationary allocation is `β · ½[1 + u'(1 − c)/u'(c)]` (`dc_two_state_kernel`); and
footnote 14: at the book's own inputs `(β, γ, c) = (.85, 1.1, .536)` the kernel gives a risk-free
rate between `1.02` and `β⁻¹`, so the printed `1.0146` is wrong (`dc_footnote_14`).

Not formalised (beyond the text, deferred): the existence of the Kehoe–Levine and Alvarez–Jermann
equilibria and the second welfare theorem in the infinite-dimensional commodity space.
-/

namespace LS.NoCommitment

open Finset

/-- LS, §22.14, p. 975: on a finite set `ι` of histories, the budget set (22.14.1a) restricted by
the participation constraints `Σ_{h'} w_h(h') [u(c(h')) − u(y(h'))] ≥ 0` (one for each history `h`,
with nonnegative discounted probabilities `w_h`) is convex when `u` is concave on a convex set
`D` of consumption levels. -/
theorem dc_KL_budget_convex {ι : Type*} [Fintype ι] {u : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hu : ConcaveOn ℝ D u) (q y : ι → ℝ) (w : ι → ι → ℝ) (hw : ∀ h h', 0 ≤ w h h') :
    Convex ℝ {c : ι → ℝ | (∀ h, c h ∈ D) ∧ ∑ h, q h * c h ≤ ∑ h, q h * y h ∧
      ∀ h, 0 ≤ ∑ h', w h h' * (u (c h') - u (y h'))} := by
  intro c hc c' hc' a b ha hb hab
  obtain ⟨hcD, hcb, hcp⟩ := hc
  obtain ⟨hcD', hcb', hcp'⟩ := hc'
  refine ⟨fun h => hD (hcD h) (hcD' h) ha hb hab, ?_, fun h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : ∑ h, q h * (a * c h + b * c' h) =
        a * ∑ h, q h * c h + b * ∑ h, q h * c' h := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun h _ => by ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left hcb ha
    have h2 := mul_le_mul_of_nonneg_left hcb' hb
    have h3 : a * ∑ h, q h * y h + b * ∑ h, q h * y h = ∑ h, q h * y h := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have hconc : ∀ h', a * u (c h') + b * u (c' h') ≤ u (a * c h' + b * c' h') := fun h' => by
      have := hu.2 (hcD h') (hcD' h') ha hb hab
      simpa [smul_eq_mul] using this
    have hstep : ∑ h', w h h' * (a * (u (c h') - u (y h')) + b * (u (c' h') - u (y h'))) ≤
        ∑ h', w h h' * (u ((a • c + b • c') h') - u (y h')) := by
      refine sum_le_sum fun h' _ => mul_le_mul_of_nonneg_left ?_ (hw h h')
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hconc h'
      have hab' : a * u (y h') + b * u (y h') = u (y h') := by rw [← add_mul, hab, one_mul]
      linarith
    have : ∑ h', w h h' * (a * (u (c h') - u (y h')) + b * (u (c' h') - u (y h'))) =
        a * ∑ h', w h h' * (u (c h') - u (y h')) + b * ∑ h', w h h' * (u (c' h') - u (y h')) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun h' _ => by ring
    rw [this] at hstep
    have := hcp h
    have := hcp' h
    nlinarith

/-- LS, (22.15.3), p. 977: the Alvarez–Jermann kernel
`q(X'|X) = max_i β u'(cᵢ')/u'(cᵢ) Π(X'|X)` is at least each household's marginal rate of
substitution, with equality for the household whose constraint does not bind. -/
theorem eq_22_15_3 {β pr m1 m2 : ℝ} (hβ : 0 ≤ β) (hpr : 0 ≤ pr) :
    β * m1 * pr ≤ β * max m1 m2 * pr ∧ β * m2 * pr ≤ β * max m1 m2 * pr := by
  refine ⟨?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ) hpr
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ) hpr

/-- LS, p. 978: with consumptions `c, 1 − c` today and `c', 1 − c'` tomorrow and `u'` positive and
strictly decreasing on `(0, 1)`, the larger ratio of marginal utilities is at least `1`, and
strictly larger than `1` when `c' ≠ c` (a participation constraint binds). -/
theorem dc_max_ratio {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {c c' : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc' : c' ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ max (du c' / du c) (du (1 - c') / du (1 - c)) ∧
      (c' ≠ c → 1 < max (du c' / du c) (du (1 - c') / du (1 - c))) := by
  have m1 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have m2 : 1 - c' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc'.2], by linarith [hc'.1]⟩
  have p1 := hpos c hc
  have p2 := hpos _ m1
  have hstrict : c' ≠ c → 1 < max (du c' / du c) (du (1 - c') / du (1 - c)) := by
    intro hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_max_of_lt_left ((one_lt_div p1).mpr (hanti hc' hc h))
    · exact lt_max_of_lt_right ((one_lt_div p2).mpr (hanti m2 m1 (by linarith)))
  refine ⟨?_, hstrict⟩
  by_cases hne : c' = c
  · subst hne
    rw [div_self p1.ne']
    exact le_max_left _ _
  · exact (hstrict hne).le

/-- LS, p. 978: if every next-period state has kernel `q_j = β p_j m_j` with `m_j ≥ 1`, the
risk-free rate `R = 1/Σ_j q_j` is at most `β⁻¹`. -/
theorem dc_rate_le {S : ℕ} {β : ℝ} (hβ : 0 < β) {p m : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hsum : ∑ j, p j = 1) (hm : ∀ j, 1 ≤ m j) : 1 / ∑ j, β * p j * m j ≤ 1 / β := by
  have h : β ≤ ∑ j, β * p j * m j := by
    calc β = ∑ j, β * p j * 1 := by simp only [mul_one]; rw [← mul_sum, hsum, mul_one]
      _ ≤ ∑ j, β * p j * m j :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j) (mul_nonneg hβ.le (hp j))
  exact one_div_le_one_div_of_le hβ h

/-- LS, p. 978–979: if moreover some state with positive probability has `m_j > 1` (a binding
participation constraint), the risk-free rate is strictly below `β⁻¹`: interest rates are lower
than with complete markets. -/
theorem dc_rate_lt {S : ℕ} {β : ℝ} (hβ : 0 < β) {p m : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hsum : ∑ j, p j = 1) (hm : ∀ j, 1 ≤ m j) {j₀ : Fin S} (hj₀ : 0 < p j₀) (hm₀ : 1 < m j₀) :
    1 / ∑ j, β * p j * m j < 1 / β := by
  have h : β < ∑ j, β * p j * m j := by
    calc β = ∑ j, β * p j * 1 := by simp only [mul_one]; rw [← mul_sum, hsum, mul_one]
      _ < ∑ j, β * p j * m j :=
          sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hm j) (mul_nonneg hβ.le (hp j)))
            ⟨j₀, mem_univ _, mul_lt_mul_of_pos_left hm₀ (mul_pos hβ hj₀)⟩
  exact one_div_lt_one_div_of_lt hβ h

/-- LS, footnote 14, p. 978, and Exercise 22.5(i), p. 984: in the two-state stationary allocation
(the household with the binding constraint consumes `c > ½`), the kernel is `β · ½ · 1` for the
same state tomorrow and `β · ½ · u'(1 − c)/u'(c)` for the other state, so the bond price is
`β · ½[1 + u'(1 − c)/u'(c)]`. -/
theorem dc_two_state_kernel {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {β c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) :
    β * (1 / 2) * max (du c / du c) (du (1 - c) / du (1 - c)) +
        β * (1 / 2) * max (du (1 - c) / du c) (du c / du (1 - c)) =
      β * (1 / 2) * (1 + du (1 - c) / du c) := by
  have m1 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hc1⟩
  have m2 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have p1 := hpos c m1
  have p2 := hpos _ m2
  have h := hanti m2 m1 (by linarith)
  rw [div_self p1.ne', div_self p2.ne', max_self]
  rw [max_eq_left]
  · ring
  · rw [div_le_div_iff₀ p2 p1]
    nlinarith

/-- LS, footnote 14, p. 978: with `u'(x) = x^{−γ}` and the book's inputs `β = .85`, `γ = 1.1`,
`c = .536`, the bond price `β · ½[1 + (c/(1 − c))^γ]` lies in `(.85, .9775)`, so the risk-free
rate lies in `(1.02, β⁻¹)`; the printed value `1.0146` is not attained (the kernel gives about
`1.083`). -/
theorem dc_footnote_14 :
    let q := (0.85 : ℝ) * (1 / 2) * (1 + (0.536 / 0.464 : ℝ) ^ (1.1 : ℝ))
    1.02 < 1 / q ∧ 1 / q < 1 / 0.85 ∧ 1 / q ≠ 1.0146 := by
  intro q
  have hx : (0.536 / 0.464 : ℝ) = 67 / 58 := by norm_num
  have hlo : 1 < (67 / 58 : ℝ) ^ (1.1 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hhi : (67 / 58 : ℝ) ^ (1.1 : ℝ) < 1.3 := by
    have e1 : (67 / 58 : ℝ) ^ (1.1 : ℝ) = ((67 / 58 : ℝ) ^ (11 : ℕ)) ^ ((10 : ℕ)⁻¹ : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have e2 : (1.3 : ℝ) = ((1.3 : ℝ) ^ (10 : ℕ)) ^ ((10 : ℕ)⁻¹ : ℝ) :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    rw [e1, e2]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  have hq : q = 0.85 * (1 / 2) * (1 + (67 / 58 : ℝ) ^ (1.1 : ℝ)) := by
    simp only [q, hx]
  have hq1 : 0.85 < q := by rw [hq]; nlinarith
  have hq2 : q < 0.9775 := by rw [hq]; nlinarith
  have hq0 : 0 < q := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_one_div (by norm_num) hq0]; linarith
  · exact one_div_lt_one_div_of_lt (by norm_num) hq1
  · intro h
    have : q = 1 / 1.0146 := by
      rw [← h, one_div_one_div]
    rw [this] at hq2
    norm_num at hq2

end LS.NoCommitment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 22.1–22.5

LS, pp. 980–985: the analytic parts of the five exercises.

* **22.1** (Lagrangian, two-sided): the two autarky values, which need not be equal
  (`exercise_22_1_a`, `exercise_22_1_a_unequal`); the Marcet–Marimon rewriting with two cumulative
  multipliers, reusing Chapter 21's Abel summation `LS.IncentivesInsurance.eq_21_4_3_finite`
  (`exercise_22_1_b`); the characterisation `u'(c₁)/u'(c₂) = (φ₂ + M₂)/(φ₁ + M₁)` with consumption
  constant unless a constraint binds, rising when type 1's binds and falling when type 2's binds
  (`exercise_22_1_ratio_strictAnti`, `exercise_22_1_c`).
* **22.2** (Dixit–Grossman–Gul): the autarky values are the unique solution of their Bellman
  equation (`exercise_22_2_autarky_unique`), and the recursive contract's Bellman operator
  `dggT` is monotone (`exercise_22_2_mono`).
* **22.3** (quadratic utility): the participation constraint of the memoryless contract is
  `τ(6β − 4 − τ) ≥ 0` (`exercise_22_3_pc`), so at `β = .8` the optimal transfer is `τ = .8`
  (`exercise_22_3_a`); history dependence does not change the symmetric stationary contract
  (`exercise_22_3_b`); full insurance for `β ≥ 5/6`, autarky for `β ≤ 2/3`
  (`exercise_22_3_c_full`, `exercise_22_3_c_autarky`).
* **22.4** (Kehoe–Levine without risk): the value of a 2-periodic stream (`exercise_22_4_periodic`),
  the autarky values (`exercise_22_4_a`), the competitive equilibrium `c₁ = 19/18`, `c₂ = 17/18`
  (`exercise_22_4_b`), its values (`exercise_22_4_c`), its failure of self-enforcement at odd dates
  and **not** at even dates (`exercise_22_4_d`, `exercise_22_4_d_even_false`), the periodic
  efficient  allocation `č = 125/107` (`exercise_22_4_f`, `exercise_22_4_f_iff`), the interest rates
  `5/4 > 676/605` (`exercise_22_4_g`), and the threshold `β = 11/13` (`exercise_22_4_h`).
* **22.5** (the kink): `c = ½` (`exercise_22_5_a`), `R = β⁻¹` (`exercise_22_5_b`), the autarky value
  (`exercise_22_5_c`), the first-best criterion (`exercise_22_5_e`), and `R < β⁻¹` with the
  constraints binding (`exercise_22_5_i`); parts (d), (f), (g), (h) are `twT`/`eq_22_7_w`,
  `eq_22_10_1`, `eq_22_10_2` and `sy_degenerate_two`/`sy_flat`.
-/

namespace LS.NoCommitment

open Finset

/-! ### Exercise 22.1 -/

/-- LS, Exercise 22.1(a), p. 980: the ex ante autarky values of the two types are
`Σ_s Π_s u(y_s)/(1 − β)` and `Σ_s Π_s u(1 − y_s)/(1 − β)`, the expected discounted utilities of
their endowment streams. -/
theorem exercise_22_1_a {S : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p y : Fin S → ℝ)
    (u : ℝ → ℝ) :
    ∑' t : ℕ, β ^ t * ∑ s, p s * u (y s) = vaut β p y u ∧
      ∑' t : ℕ, β ^ t * ∑ s, p s * u (1 - y s) = vaut β p (fun s => 1 - y s) u :=
  ⟨env_vaut_tsum hβ0 hβ1 p y u, env_vaut_tsum hβ0 hβ1 p (fun s => 1 - y s) u⟩

/-- LS, Exercise 22.1(a), p. 980, "these need not be equal": with the single state `y = 1` the
two autarky values differ by `[u(1) − u(0)]/(1 − β) > 0`. -/
theorem exercise_22_1_a_unequal {β : ℝ} (hβ1 : β < 1) {u : ℝ → ℝ} (hu : u 0 < u 1) :
    vaut β (fun _ : Fin 1 => 1) (fun _ => 1 - 1) u <
      vaut β (fun _ : Fin 1 => 1) (fun _ => 1) u := by
  unfold vaut
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, sub_self]
  exact div_lt_div_of_pos_right hu (by linarith)

/-- LS, Exercise 22.1(b), p. 980: over a horizon `T`, the Lagrangian with Pareto weights `φ₁, φ₂`
and multipliers `α₁, α₂` on the two households' participation constraints equals
`Σ_s β^s [(φ₁ + M₁ₛ) x₁ₛ + (φ₂ + M₂ₛ) x₂ₛ − M₁ₛ K₁ₛ − M₂ₛ K₂ₛ]`, with cumulative multipliers
`Mᵢₛ = Σ_{t ≤ s} αᵢₜ` (Chapter 21's Abel summation applied to each household). -/
theorem exercise_22_1_b (β φ₁ φ₂ : ℝ) (α₁ α₂ x₁ x₂ K₁ K₂ : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, β ^ t * (φ₁ * x₁ t + φ₂ * x₂ t) +
        ∑ t ∈ range T, α₁ t * ∑ s ∈ Ico t T, β ^ s * (x₁ s - K₁ s) +
        ∑ t ∈ range T, α₂ t * ∑ s ∈ Ico t T, β ^ s * (x₂ s - K₂ s) =
      ∑ s ∈ range T, β ^ s * ((φ₁ + Miao.RecursiveContracts.lc_cumMult α₁ s) * x₁ s +
        (φ₂ + Miao.RecursiveContracts.lc_cumMult α₂ s) * x₂ s -
        Miao.RecursiveContracts.lc_cumMult α₁ s * K₁ s -
        Miao.RecursiveContracts.lc_cumMult α₂ s * K₂ s) := by
  rw [LS.IncentivesInsurance.eq_21_4_3_finite β α₁ (fun s => x₁ s - K₁ s) T,
    LS.IncentivesInsurance.eq_21_4_3_finite β α₂ (fun s => x₂ s - K₂ s) T,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- The ratio `u'(c)/u'(1 − c)` is strictly decreasing on `(0, 1)` for strictly concave `u`. -/
theorem exercise_22_1_ratio_strictAnti {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) :
    StrictAntiOn (fun c => du c / du (1 - c)) (Set.Ioo 0 1) := by
  intro c hc c' hc' hcc
  have m1 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have m2 : 1 - c' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc'.2], by linarith [hc'.1]⟩
  have h1 : du (1 - c) < du (1 - c') := hanti m2 m1 (by linarith)
  have h2 : du c' < du c := hanti hc hc' hcc
  have p1 := hpos c hc
  have p2 := hpos c' hc'
  have p3 := hpos _ m1
  have p4 := hpos _ m2
  simp only
  rw [div_lt_div_iff₀ p4 p3]
  nlinarith

/-- LS, Exercise 22.1(c), p. 980: the first-order condition
`(φ₁ + M₁ₜ) u'(c₁ₜ) = (φ₂ + M₂ₜ) u'(c₂ₜ)` with `c₂ = 1 − c₁` gives
`u'(c₁)/u'(c₂) = (φ₂ + M₂)/(φ₁ + M₁)`; consumption stays constant unless a participation constraint
binds, rises when type 1's binds and falls when type 2's binds. -/
theorem exercise_22_1_c {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    {α₁ α₂ c : ℕ → ℝ} (h₁ : ∀ t, 0 ≤ α₁ t) (h₂ : ∀ t, 0 ≤ α₂ t)
    (hc : ∀ t, c t ∈ Set.Ioo (0 : ℝ) 1)
    (hfoc : ∀ t, (φ₁ + Miao.RecursiveContracts.lc_cumMult α₁ t) * du (c t) =
      (φ₂ + Miao.RecursiveContracts.lc_cumMult α₂ t) * du (1 - c t)) (t : ℕ) :
    du (c t) / du (1 - c t) = (φ₂ + Miao.RecursiveContracts.lc_cumMult α₂ t) /
        (φ₁ + Miao.RecursiveContracts.lc_cumMult α₁ t) ∧
      (α₁ (t + 1) = 0 → α₂ (t + 1) = 0 → c (t + 1) = c t) ∧
      (0 < α₁ (t + 1) → α₂ (t + 1) = 0 → c t < c (t + 1)) ∧
      (α₁ (t + 1) = 0 → 0 < α₂ (t + 1) → c (t + 1) < c t) := by
  set M₁ := Miao.RecursiveContracts.lc_cumMult α₁
  set M₂ := Miao.RecursiveContracts.lc_cumMult α₂
  have hM₁ : ∀ s, 0 ≤ M₁ s := fun s => sum_nonneg fun i _ => h₁ i
  have hM₂ : ∀ s, 0 ≤ M₂ s := fun s => sum_nonneg fun i _ => h₂ i
  have hs₁ : M₁ (t + 1) = M₁ t + α₁ (t + 1) := (LS.IncentivesInsurance.eq_21_4_4 α₁).2 t
  have hs₂ : M₂ (t + 1) = M₂ t + α₂ (t + 1) := (LS.IncentivesInsurance.eq_21_4_4 α₂).2 t
  have hratio : ∀ s, du (c s) / du (1 - c s) = (φ₂ + M₂ s) / (φ₁ + M₁ s) := by
    intro s
    have m1 : 1 - c s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [(hc s).2], by linarith [(hc s).1]⟩
    rw [div_eq_div_iff (hpos _ m1).ne' (by linarith [hM₁ s])]
    linarith [hfoc s]
  have hρ := exercise_22_1_ratio_strictAnti hpos hanti
  have key : ∀ {a b : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 →
      du a / du (1 - a) < du b / du (1 - b) → b < a := by
    intro a b ha hb h
    by_contra hcon
    rcases (not_lt.mp hcon).lt_or_eq with h' | h'
    · have := hρ ha hb h'
      simp only at this
      linarith
    · subst h'; linarith
  refine ⟨hratio t, fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
  · have : du (c (t + 1)) / du (1 - c (t + 1)) = du (c t) / du (1 - c t) := by
      rw [hratio, hratio, hs₁, hs₂, ha, hb, add_zero, add_zero]
    exact (hρ.injOn (hc _) (hc _) this)
  · apply key (hc _) (hc _)
    rw [hratio, hratio, hs₁, hs₂, hb, add_zero]
    exact div_lt_div_of_pos_left (by linarith [hM₂ t]) (by linarith [hM₁ t]) (by linarith)
  · apply key (hc _) (hc _)
    rw [hratio, hratio, hs₁, hs₂, ha, add_zero]
    exact div_lt_div_of_pos_right (by linarith) (by linarith [hM₁ t])

/-! ### Exercise 22.2 -/

/-- LS, Exercise 22.2, p. 980: the autarky values of a party, `A(x) = U(share in x) +
β Σ_{x'} P(x, x') A(x')` on a finite Markov state space, are the unique solution of this
equation (the party in power takes the whole pie, the other gets nothing). -/
theorem exercise_22_2_autarky_unique {K : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {P : Fin K → Fin K → ℝ} (hP : ∀ x x', 0 ≤ P x x') (hP1 : ∀ x, ∑ x', P x x' = 1)
    (r : Fin K → ℝ) {A A' : Fin K → ℝ} (hA : ∀ x, A x = r x + β * ∑ x', P x x' * A x')
    (hA' : ∀ x, A' x = r x + β * ∑ x', P x x' * A' x') : A = A' := by
  funext x
  obtain ⟨x₀, -, hx₀⟩ := exists_max_image univ (fun x => |A x - A' x|) ⟨x, mem_univ x⟩
  have e : A x₀ - A' x₀ = β * ∑ x', P x₀ x' * (A x' - A' x') := by
    rw [hA x₀, hA' x₀]
    simp only [mul_sub, sum_sub_distrib]
    ring
  have hb : |A x₀ - A' x₀| ≤ β * |A x₀ - A' x₀| := by
    calc |A x₀ - A' x₀| = β * |∑ x', P x₀ x' * (A x' - A' x')| := by
          rw [e, abs_mul, abs_of_nonneg hβ0]
      _ ≤ β * ∑ x', |P x₀ x' * (A x' - A' x')| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hβ0
      _ ≤ β * ∑ x', P x₀ x' * |A x₀ - A' x₀| := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun x' _ => ?_) hβ0
          rw [abs_mul, abs_of_nonneg (hP x₀ x')]
          exact mul_le_mul_of_nonneg_left (hx₀ x' (mem_univ _)) (hP x₀ x')
      _ = β * |A x₀ - A' x₀| := by rw [← sum_mul, hP1, one_mul]
  have h0 : |A x₀ - A' x₀| = 0 := by
    have := abs_nonneg (A x₀ - A' x₀)
    nlinarith
  have := hx₀ x (mem_univ x)
  rw [h0] at this
  have := abs_nonpos_iff.mp this
  linarith

/-- The Dixit–Grossman–Gul recursive contract (Exercise 22.2): in state `x`, with party 2
promised `w₀`, choose party 1's share `y ∈ [0, 1]` and promises `w'` to party 2, subject to promise
keeping for party 2 and both parties' participation constraints (autarky values `A₁`, `A₂`). -/
def dggSet {K : ℕ} (U : ℝ → ℝ) (β : ℝ) (P : Fin K → Fin K → ℝ) (A₁ A₂ : Fin K → ℝ)
    (V : Fin K → ℝ → ℝ) (x : Fin K) (w₀ : ℝ) : Set ℝ :=
  {r | ∃ y : ℝ, ∃ w : Fin K → ℝ, y ∈ Set.Icc 0 1 ∧
    w₀ ≤ U (1 - y) + β * ∑ x', P x x' * w x' ∧
    A₁ x ≤ U y + β * ∑ x', P x x' * V x' (w x') ∧
    A₂ x ≤ U (1 - y) + β * ∑ x', P x x' * w x' ∧
    r = U y + β * ∑ x', P x x' * V x' (w x')}

/-- The Bellman operator of the Dixit–Grossman–Gul contract (Exercise 22.2): `V(w₀, x)` is the
best value for party 1 when party 2 is promised `w₀`. -/
noncomputable def dggT {K : ℕ} (U : ℝ → ℝ) (β : ℝ) (P : Fin K → Fin K → ℝ) (A₁ A₂ : Fin K → ℝ)
    (V : Fin K → ℝ → ℝ) (x : Fin K) (w₀ : ℝ) : ℝ :=
  sSup (dggSet U β P A₁ A₂ V x w₀)

/-- LS, Exercise 22.2, p. 980: the Bellman operator of the recursive contract is monotone in the
continuation value function (Blackwell's monotonicity condition). -/
theorem exercise_22_2_mono {K : ℕ} (U : ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) {P : Fin K → Fin K → ℝ}
    (hP : ∀ x x', 0 ≤ P x x') (A₁ A₂ : Fin K → ℝ) {V V' : Fin K → ℝ → ℝ}
    (hVV : ∀ x w, V x w ≤ V' x w) (x : Fin K) (w₀ : ℝ)
    (hne : (dggSet U β P A₁ A₂ V x w₀).Nonempty) (hbdd : BddAbove (dggSet U β P A₁ A₂ V' x w₀)) :
    dggT U β P A₁ A₂ V x w₀ ≤ dggT U β P A₁ A₂ V' x w₀ := by
  refine csSup_le hne ?_
  rintro r ⟨y, w, hy, h1, h2, h3, rfl⟩
  have hle : ∑ x', P x x' * V x' (w x') ≤ ∑ x', P x x' * V' x' (w x') :=
    sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hVV x' _) (hP x x')
  have hle' := mul_le_mul_of_nonneg_left hle hβ
  exact le_trans (by linarith) (le_csSup hbdd ⟨y, w, hy, h1, by linarith, h3, rfl⟩)

/-! ### Exercise 22.3 -/

/-- The quadratic utility of Exercise 22.3, `u(c) = 4c − c²/2`. -/
noncomputable def u223 (c : ℝ) : ℝ := 4 * c - c ^ 2 / 2

/-- LS, Exercise 22.3(a), p. 981: in the memoryless contract the high-endowment household gives
`τ` to the other; with `v(τ) = ½[u(2 − τ) + u(τ)]/(1 − β)` and `v_aut = ½[u(2) + u(0)]/(1 − β)`
its participation constraint `u(2 − τ) + βv(τ) ≥ u(2) + βv_aut` is `τ(6β − 4 − τ) ≥ 0`:
`(1 − β)[lhs − rhs] = τ(6β − 4 − τ)/2`. -/
theorem exercise_22_3_pc {β : ℝ} (hβ1 : β < 1) (τ : ℝ) :
    (1 - β) * (u223 (2 - τ) + β * (1 / 2 * (u223 (2 - τ) + u223 τ) / (1 - β)) -
      (u223 2 + β * (1 / 2 * (u223 2 + u223 0) / (1 - β)))) = τ * (6 * β - 4 - τ) / 2 := by
  have h : (1 - β) ≠ 0 := by linarith
  unfold u223
  field_simp
  ring

/-- LS, Exercise 22.3(a), p. 981: at `β = .8` the sustainable memoryless transfers are
`τ ∈ [0, .8]`, and ex ante welfare `½[u(2 − τ) + u(τ)]` is maximised among them at `τ = .8`
(consumptions `1.2` and `.8`). -/
theorem exercise_22_3_a :
    (∀ τ ∈ Set.Icc (0 : ℝ) 2, (0 ≤ τ * (6 * (4 / 5) - 4 - τ) / 2 ↔ τ ≤ 4 / 5)) ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) (4 / 5), u223 (2 - τ) + u223 τ ≤ u223 (2 - 4 / 5) + u223 (4 / 5) := by
  refine ⟨fun τ hτ => ⟨fun h => ?_, fun h => ?_⟩, fun τ hτ => ?_⟩
  · by_contra hc
    have hc' := not_le.mp hc
    nlinarith [hτ.1]
  · exact div_nonneg (mul_nonneg hτ.1 (by linarith)) (by norm_num)
  · unfold u223
    nlinarith [hτ.1, hτ.2]

/-- LS, Exercise 22.3(b), p. 981: a history-dependent symmetric stationary contract that gives
`c` to the high-endowment household and `2 − c` to the other has a single continuation value
(promise keeping as in (22.10.1)), equal to the memoryless value; so history dependence does not
improve on part (a) for the equal-weight planner ("amnesia overwhelms memory", §22.10). -/
theorem exercise_22_3_b {β vp vm c : ℝ} (hβ1 : β < 1)
    (hp : vp = 1 / 2 * (u223 c + β * vp) + 1 / 2 * (u223 (2 - c) + β * vm))
    (hm : vm = 1 / 2 * (u223 c + β * vp) + 1 / 2 * (u223 (2 - c) + β * vm)) :
    vp = vm ∧ vp = 1 / 2 * (u223 c + u223 (2 - c)) / (1 - β) := by
  obtain ⟨h1, h2⟩ := eq_22_10_1 hβ1 hp hm
  refine ⟨h1, by rw [h2]; ring⟩

/-- LS, Exercise 22.3(c), p. 981: for `β ≥ 5/6` full insurance (`τ = 1`) is sustainable. -/
theorem exercise_22_3_c_full {β : ℝ} (hβ : 5 / 6 ≤ β) : 0 ≤ 1 * (6 * β - 4 - 1) / 2 := by
  linarith

/-- LS, Exercise 22.3(c), p. 981: for `β ≤ 2/3` only autarky (`τ = 0`) is sustainable; in
particular as `β → 0` the contract becomes autarky. -/
theorem exercise_22_3_c_autarky {β : ℝ} (hβ : β ≤ 2 / 3) {τ : ℝ} (hτ : 0 ≤ τ)
    (hpc : 0 ≤ τ * (6 * β - 4 - τ) / 2) : τ = 0 := by
  by_contra h
  have hτ' : 0 < τ := lt_of_le_of_ne hτ (Ne.symm h)
  have : τ * (6 * β - 4 - τ) < 0 := mul_neg_of_pos_of_neg hτ' (by linarith)
  linarith

/-! ### Exercise 22.4 -/

/-- The utility of Exercise 22.4 with `b = 5`, `γ = 2`: `u(c) = −1/(c + 5)`. -/
noncomputable def u224 (c : ℝ) : ℝ := -1 / (c + 5)

/-- LS, Exercise 22.4, p. 981: the discounted value of the 2-periodic stream `a, b, a, b, …` is
`(a + βb)/(1 − β²)`. -/
theorem exercise_22_4_periodic {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (a b : ℝ) :
    ∑' t : ℕ, β ^ t * (if Even t then a else b) = (a + β * b) / (1 - β ^ 2) := by
  have hβ2 : β ^ 2 < 1 := by nlinarith
  have hg := summable_geometric_of_lt_one (pow_nonneg hβ0 2) hβ2
  have he : ∀ k : ℕ, β ^ (2 * k) * (if Even (2 * k) then a else b) = (β ^ 2) ^ k * a := by
    intro k; simp [pow_mul]
  have ho : ∀ k : ℕ, β ^ (2 * k + 1) * (if Even (2 * k + 1) then a else b) =
      (β ^ 2) ^ k * (β * b) := by
    intro k
    have hk : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
    simp only [hk, ite_false, pow_succ, pow_mul]
    ring
  rw [← tsum_even_add_odd (by simp only [he]; exact hg.mul_right a)
    (by simp only [ho]; exact hg.mul_right (β * b))]
  simp only [he, ho, tsum_mul_right, tsum_geometric_of_lt_one (pow_nonneg hβ0 2) hβ2]
  have : (1 - β ^ 2) ≠ 0 := by linarith
  field_simp

/-- LS, Exercise 22.4(a), p. 982: at `β = .8` the autarky values are
`v_aut,h = [u(1.5) + βu(.5)]/(1 − β²) = −1070/1287` and
`v_aut,ℓ = [u(.5) + βu(1.5)]/(1 − β²) = −1090/1287`. -/
theorem exercise_22_4_a :
    (u224 (3 / 2) + 4 / 5 * u224 (1 / 2)) / (1 - (4 / 5) ^ 2) = -1070 / 1287 ∧
      (u224 (1 / 2) + 4 / 5 * u224 (3 / 2)) / (1 - (4 / 5) ^ 2) = -1090 / 1287 := by
  unfold u224; norm_num

/-- LS, Exercise 22.4(b), p. 982: with prices `q_t = βᵗ` (constant consumption makes every
marginal rate of substitution `βᵗ`), a constant consumption `c` meets type 1's budget,
`c/(1 − β) = (1.5 + .5β)/(1 − β²)`, if and only if `c = 1 + .5(1 − β)/(1 + β) = 19/18`; type 2
then consumes `17/18`, and the allocation clears the market. -/
theorem exercise_22_4_b (c : ℝ) :
    (c / (1 - 4 / 5) = (3 / 2 + 4 / 5 * (1 / 2)) / (1 - (4 / 5) ^ 2) ↔ c = 19 / 18) ∧
      (17 / 18 : ℝ) / (1 - 4 / 5) = (1 / 2 + 4 / 5 * (3 / 2)) / (1 - (4 / 5) ^ 2) ∧
      (19 / 18 : ℝ) + 17 / 18 = 1 / 2 + 3 / 2 := by
  refine ⟨⟨fun h => ?_, fun h => by rw [h]; norm_num⟩, by norm_num, by norm_num⟩
  norm_num at h
  linarith

/-- LS, Exercise 22.4(c), p. 982: the competitive-equilibrium values are
`v₁^CE = u(19/18)/(1 − β) = −90/109` and `v₂^CE = u(17/18)/(1 − β) = −90/107`. -/
theorem exercise_22_4_c :
    u224 (19 / 18) / (1 - 4 / 5) = -90 / 109 ∧ u224 (17 / 18) / (1 - 4 / 5) = -90 / 107 := by
  unfold u224; norm_num

/-- LS, Exercise 22.4(d), p. 982: at every odd date type 2 has the high endowment and strictly
prefers autarky, `v₂^CE = −90/107 < v_aut,h = −1070/1287`: the competitive allocation is not
self-enforcing. -/
theorem exercise_22_4_d : (-90 / 107 : ℝ) < -1070 / 1287 := by norm_num

/-- LS, Exercise 22.4(d), p. 982, correction: the claim holds at odd dates only. At every even
date (including `t > 0`) neither household prefers autarky: type 1 (high endowment) has
`−90/109 > −1070/1287` and type 2 (low endowment) has `−90/107 > −1090/1287`. -/
theorem exercise_22_4_d_even_false :
    ¬ ((-90 / 109 : ℝ) < -1070 / 1287 ∨ (-90 / 107 : ℝ) < -1090 / 1287) := by norm_num

/-- LS, Exercise 22.4(f), p. 982: the periodic allocation `č, 2 − č, č, …` with `č = 125/107`
makes the participation constraint of the high-endowment household bind,
`u(č) + βu(2 − č) = u(1.5) + βu(.5)`, leaves that of the low-endowment household slack, and gives
`v_h = v_aut,h = −1070/1287` and `v_ℓ = −17227/20592`. -/
theorem exercise_22_4_f :
    u224 (125 / 107) + 4 / 5 * u224 (2 - 125 / 107) = u224 (3 / 2) + 4 / 5 * u224 (1 / 2) ∧
      u224 (1 / 2) + 4 / 5 * u224 (3 / 2) < u224 (2 - 125 / 107) + 4 / 5 * u224 (125 / 107) ∧
      (u224 (125 / 107) + 4 / 5 * u224 (2 - 125 / 107)) / (1 - (4 / 5) ^ 2) = -1070 / 1287 ∧
      (u224 (2 - 125 / 107) + 4 / 5 * u224 (125 / 107)) / (1 - (4 / 5) ^ 2) =
        -17227 / 20592 := by
  unfold u224; norm_num

/-- LS, Exercise 22.4(f), p. 982: among periodic allocations with `č ∈ [1, 2)`, the high
household's participation constraint holds exactly for `č ∈ [125/107, 3/2]`; the efficient
self-enforcing one (the most consumption smoothing) is `č = 125/107`. -/
theorem exercise_22_4_f_iff {c : ℝ} (hc : c ∈ Set.Ico (1 : ℝ) 2) :
    u224 (3 / 2) + 4 / 5 * u224 (1 / 2) ≤ u224 c + 4 / 5 * u224 (2 - c) ↔
      c ∈ Set.Icc (125 / 107 : ℝ) (3 / 2) := by
  have h1 : 0 < c + 5 := by linarith [hc.1]
  have h2 : 0 < 2 - c + 5 := by linarith [hc.2]
  have key : u224 c + 4 / 5 * u224 (2 - c) - (u224 (3 / 2) + 4 / 5 * u224 (1 / 2)) =
      -(214 * c ^ 2 - 571 * c + 375) / (715 * ((c + 5) * (2 - c + 5))) := by
    unfold u224
    field_simp
    ring
  have hden : 0 < 715 * ((c + 5) * (2 - c + 5)) := by positivity
  constructor
  · intro h
    have : 0 ≤ -(214 * c ^ 2 - 571 * c + 375) / (715 * ((c + 5) * (2 - c + 5))) := by
      rw [← key]; linarith
    have hq : 214 * c ^ 2 - 571 * c + 375 ≤ 0 := by
      have := (div_nonneg_iff.mp this)
      rcases this with ⟨h3, _⟩ | ⟨_, h4⟩
      · linarith
      · linarith
    constructor <;> nlinarith
  · rintro ⟨h3, h4⟩
    have hq : 214 * c ^ 2 - 571 * c + 375 ≤ 0 := by nlinarith
    have : 0 ≤ -(214 * c ^ 2 - 571 * c + 375) / (715 * ((c + 5) * (2 - c + 5))) :=
      div_nonneg (by linarith) hden.le
    linarith [key]

/-- LS, Exercise 22.4(g), p. 982: with `u'(c) = (c + 5)⁻²`, the complete-markets rate is
`β⁻¹ = 5/4`; with the enforcement constraints the rate from a date to the next is
`u'(č)/(βu'(2 − č)) = 676/605`, constant over time and lower. -/
theorem exercise_22_4_g :
    (1 / (125 / 107 + 5) ^ 2) / (4 / 5 * (1 / (2 - 125 / 107 + 5) ^ 2)) = (676 / 605 : ℝ) ∧
      (676 / 605 : ℝ) < 1 / (4 / 5) := by
  norm_num

/-- LS, Exercise 22.4(h), p. 982: full smoothing `č = 1` satisfies the high household's
participation constraint, `(1 + β)u(1) ≥ u(1.5) + βu(.5)`, exactly when `β ≥ 11/13`; at
`β = 11/13` it binds with equality, and from there on the two interest rates coincide at `β⁻¹`. -/
theorem exercise_22_4_h {β : ℝ} :
    (u224 (3 / 2) + β * u224 (1 / 2) ≤ u224 1 + β * u224 (2 - 1) ↔ 11 / 13 ≤ β) ∧
      u224 1 + 11 / 13 * u224 (2 - 1) = u224 (3 / 2) + 11 / 13 * u224 (1 / 2) := by
  unfold u224
  constructor
  · constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
  · norm_num

/-! ### Exercise 22.5 -/

/-- LS, Exercise 22.5(a), p. 983: with equal weights and strictly concave `u`, the Pareto problem
`max u(c) + u(1 − c)` is solved uniquely by `c = ½`. -/
theorem exercise_22_5_a {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ (Set.Icc 0 1) u) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hne : c ≠ 1 / 2) : u c + u (1 - c) < 2 * u (1 / 2) := by
  have hc' : 1 - c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hne' : c ≠ 1 - c := fun h => hne (by linarith)
  have := hu.2 hc hc' hne' (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * c + 1 / 2 * (1 - c) = (1 / 2 : ℝ) by ring] at this
  linarith

/-- LS, Exercise 22.5(b), p. 983: with constant consumption `½` the price of a one-period
risk-free bond is `Σ_{y'} β · ½ · u'(½)/u'(½) = β`, so the gross rate is `β⁻¹`. -/
theorem exercise_22_5_b {β d : ℝ} (hd : d ≠ 0) :
    β * (1 / 2) * (d / d) + β * (1 / 2) * (d / d) = β := by
  rw [div_self hd]; ring

/-- LS, Exercise 22.5(c), p. 983: the ex ante autarky value is `½[u(y) + u(1 − y)]/(1 − β)`, and
after the endowment is observed it is `u(y_s) + βv_aut`. -/
theorem exercise_22_5_c {β : ℝ} (hβ1 : β < 1) (u : ℝ → ℝ) (y : ℝ) :
    vaut β (fun _ : Fin 2 => 1 / 2) ![1 - y, y] u = 1 / 2 / (1 - β) * (u y + u (1 - y)) ∧
      vaut β (fun _ : Fin 2 => 1 / 2) ![1 - y, y] u = ∑ s : Fin 2, 1 / 2 *
        (u (![1 - y, y] s) + β * vaut β (fun _ : Fin 2 => 1 / 2) ![1 - y, y] u) := by
  refine ⟨?_, env_vaut_recursion hβ1 (by norm_num) _ u⟩
  unfold vaut
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- LS, Exercise 22.5(e), p. 984: the complete-markets allocation `c = ½` forever is sustainable
iff `u(½)/(1 − β) ≥ u(y) + βv_aut`; the low-endowment household's constraint then holds
automatically for concave increasing `u` and `y ≥ ½`. -/
theorem exercise_22_5_e {u : ℝ → ℝ} {β y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hy : y ∈ Set.Icc (1 / 2 : ℝ) 1) (hmono : MonotoneOn u (Set.Icc 0 1))
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) u) :
    (u y + β * (1 / 2 / (1 - β) * (u y + u (1 - y))) ≤ u (1 / 2) + β * (u (1 / 2) / (1 - β)) ↔
      u y + β * (1 / 2 / (1 - β) * (u y + u (1 - y))) ≤ u (1 / 2) / (1 - β)) ∧
      u (1 - y) + β * (1 / 2 / (1 - β) * (u y + u (1 - y))) ≤ u (1 / 2) / (1 - β) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hsplit : u (1 / 2) + β * (u (1 / 2) / (1 - β)) = u (1 / 2) / (1 - β) := by
    field_simp; ring
  refine ⟨by rw [hsplit], ?_⟩
  have hm1 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
  have hm2 : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hJ := hconc.2 hm1 hm2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hJ
  rw [show 1 / 2 * y + 1 / 2 * (1 - y) = (1 / 2 : ℝ) by ring] at hJ
  have hlow : u (1 - y) ≤ u (1 / 2) :=
    hmono hm2 ⟨by norm_num, by norm_num⟩ (by linarith [hy.1])
  rw [← hsplit]
  have hk : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have e : β * (1 / 2 / (1 - β) * (u y + u (1 - y))) =
      β / (1 - β) * (1 / 2 * (u y + u (1 - y))) := by
    field_simp
  have e2 : β * (u (1 / 2) / (1 - β)) = β / (1 - β) * u (1 / 2) := by field_simp
  rw [e, e2]
  have := mul_le_mul_of_nonneg_left (show 1 / 2 * (u y + u (1 - y)) ≤ u (1 / 2) by linarith) hk
  linarith

/-- LS, Exercise 22.5(i), pp. 984–985: when the constraints bind (`c > ½`), the Alvarez–Jermann
risk-free rate `R = 1/(β · ½[1 + u'(1 − c)/u'(c)])` is strictly below the complete-markets rate
`β⁻¹`. -/
theorem exercise_22_5_i {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {β c : ℝ} (hβ : 0 < β) (hc : 1 / 2 < c)
    (hc1 : c < 1) : 1 / (β * (1 / 2) * (1 + du (1 - c) / du c)) < 1 / β := by
  have m1 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hc1⟩
  have m2 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hr : 1 < du (1 - c) / du c := (one_lt_div (hpos c m1)).mpr (hanti m2 m1 (by linarith))
  exact one_div_lt_one_div_of_lt hβ (by nlinarith)

end LS.NoCommitment

set_option linter.style.longLine false
#print axioms LS.NoCommitment.vaut
#print axioms LS.NoCommitment.env_vaut_tsum
#print axioms LS.NoCommitment.env_vaut_recursion
#print axioms LS.NoCommitment.env_mean_half
#print axioms LS.NoCommitment.env_vaut_symm
#print axioms LS.NoCommitment.clampC
#print axioms LS.NoCommitment.avgOp
#print axioms LS.NoCommitment.avgOp_apply
#print axioms LS.NoCommitment.pathVal
#print axioms LS.NoCommitment.eq_22_4_3
#print axioms LS.NoCommitment.eq_22_8_1a
#print axioms LS.NoCommitment.eq_22_8_2
#print axioms LS.NoCommitment.pv_clampC_mem
#print axioms LS.NoCommitment.pv_clampC_mono
#print axioms LS.NoCommitment.pv_clampC_continuous
#print axioms LS.NoCommitment.pv_avg_bound
#print axioms LS.NoCommitment.pv_iterate_bound
#print axioms LS.NoCommitment.pv_summable
#print axioms LS.NoCommitment.eq_22_8_3
#print axioms LS.NoCommitment.pv_avg_monotone
#print axioms LS.NoCommitment.pv_monotone
#print axioms LS.NoCommitment.pv_avg_continuous
#print axioms LS.NoCommitment.pv_continuous
#print axioms LS.NoCommitment.soSet
#print axioms LS.NoCommitment.eq_22_8_4
#print axioms LS.NoCommitment.eq_22_8_9
#print axioms LS.NoCommitment.pv_gap_clamp
#print axioms LS.NoCommitment.pv_hasDerivAt
#print axioms LS.NoCommitment.eq_22_8_8
#print axioms LS.NoCommitment.pv_kink
#print axioms LS.NoCommitment.eq_22_5_low
#print axioms LS.NoCommitment.eq_22_5_high
#print axioms LS.NoCommitment.pv_clampC_symm
#print axioms LS.NoCommitment.eq_22_9_1d
#print axioms LS.NoCommitment.eq_22_6_1
#print axioms LS.NoCommitment.cd_first_best_iff
#print axioms LS.NoCommitment.eq_22_6_2a
#print axioms LS.NoCommitment.eq_22_6_2b
#print axioms LS.NoCommitment.eq_22_6_3a
#print axioms LS.NoCommitment.eq_22_6_3b
#print axioms LS.NoCommitment.cpath
#print axioms LS.NoCommitment.cd_path_monotone
#print axioms LS.NoCommitment.cd_absorb
#print axioms LS.NoCommitment.cd_not_absorbed
#print axioms LS.NoCommitment.histExt
#print axioms LS.NoCommitment.cd_absorb_prob
#print axioms LS.NoCommitment.cd_absorb_tendsto
#print axioms LS.NoCommitment.eq_22_6_4
#print axioms LS.NoCommitment.cd_enter
#print axioms LS.NoCommitment.cd_last_const
#print axioms LS.NoCommitment.cd_autarky
#print axioms LS.NoCommitment.pushK
#print axioms LS.NoCommitment.cd_invariant_unique
#print axioms LS.NoCommitment.twFeas
#print axioms LS.NoCommitment.twObj
#print axioms LS.NoCommitment.twSet
#print axioms LS.NoCommitment.twT
#print axioms LS.NoCommitment.eq_22_3_1f
#print axioms LS.NoCommitment.bm_shift_set
#print axioms LS.NoCommitment.bm_sSup_add
#print axioms LS.NoCommitment.bm_shift_operator
#print axioms LS.NoCommitment.eq_22_4_5
#print axioms LS.NoCommitment.bm_antitone
#print axioms LS.NoCommitment.bm_mono_Q
#print axioms LS.NoCommitment.eq_22_7_w
#print axioms LS.NoCommitment.eq_22_7_vmax
#print axioms LS.NoCommitment.bm_linear_fixed_point
#print axioms LS.NoCommitment.ginv
#print axioms LS.NoCommitment.eq_22_3_5a
#print axioms LS.NoCommitment.eq_22_3_5b
#print axioms LS.NoCommitment.eq_22_4_2
#print axioms LS.NoCommitment.foc_ginv_strictAnti
#print axioms LS.NoCommitment.foc_ginv_neg
#print axioms LS.NoCommitment.foc_region_1
#print axioms LS.NoCommitment.foc_region_2
#print axioms LS.NoCommitment.foc_region_3
#print axioms LS.NoCommitment.eq_22_4_3_foc
#print axioms LS.NoCommitment.foc_sufficiency
#print axioms LS.NoCommitment.iv_deriv_lt
#print axioms LS.NoCommitment.eq_22_4_6
#print axioms LS.NoCommitment.eq_22_4_7
#print axioms LS.NoCommitment.iv_xbar_gt
#print axioms LS.NoCommitment.eq_22_4_8
#print axioms LS.NoCommitment.eq_22_4_4_upper
#print axioms LS.NoCommitment.eq_22_4_4_lower
#print axioms LS.NoCommitment.eq_22_4_9_le
#print axioms LS.NoCommitment.eq_22_4_9_ge
#print axioms LS.NoCommitment.eq_22_4_9_top
#print axioms LS.NoCommitment.eq_22_4_9_bottom
#print axioms LS.NoCommitment.iv_degenerate
#print axioms LS.NoCommitment.eq_22_9_1c
#print axioms LS.NoCommitment.eq_22_9_2
#print axioms LS.NoCommitment.eq_22_9_3
#print axioms LS.NoCommitment.sy_reflect
#print axioms LS.NoCommitment.eq_22_9_5
#print axioms LS.NoCommitment.sy_eq_first
#print axioms LS.NoCommitment.sy_eq_last
#print axioms LS.NoCommitment.eq_22_9_4
#print axioms LS.NoCommitment.sy_nondegenerate
#print axioms LS.NoCommitment.sy_degenerate_two
#print axioms LS.NoCommitment.sy_flat
#print axioms LS.NoCommitment.eq_22_10_1
#print axioms LS.NoCommitment.ts_sum_antitone
#print axioms LS.NoCommitment.ts_welfare_strictAnti
#print axioms LS.NoCommitment.eq_22_10_2
#print axioms LS.NoCommitment.eq_22_10_6
#print axioms LS.NoCommitment.eq_22_10_7
#print axioms LS.NoCommitment.ts_dP_dv
#print axioms LS.NoCommitment.ts_kink
#print axioms LS.NoCommitment.ts_footnote_11
#print axioms LS.NoCommitment.eq_22_11_4
#print axioms LS.NoCommitment.eq_22_11_5b
#print axioms LS.NoCommitment.eq_22_11_5a
#print axioms LS.NoCommitment.th_frontier_low
#print axioms LS.NoCommitment.th_frontier_high
#print axioms LS.NoCommitment.dc_KL_budget_convex
#print axioms LS.NoCommitment.eq_22_15_3
#print axioms LS.NoCommitment.dc_max_ratio
#print axioms LS.NoCommitment.dc_rate_le
#print axioms LS.NoCommitment.dc_rate_lt
#print axioms LS.NoCommitment.dc_two_state_kernel
#print axioms LS.NoCommitment.dc_footnote_14
#print axioms LS.NoCommitment.exercise_22_1_a
#print axioms LS.NoCommitment.exercise_22_1_a_unequal
#print axioms LS.NoCommitment.exercise_22_1_b
#print axioms LS.NoCommitment.exercise_22_1_ratio_strictAnti
#print axioms LS.NoCommitment.exercise_22_1_c
#print axioms LS.NoCommitment.exercise_22_2_autarky_unique
#print axioms LS.NoCommitment.dggSet
#print axioms LS.NoCommitment.dggT
#print axioms LS.NoCommitment.exercise_22_2_mono
#print axioms LS.NoCommitment.u223
#print axioms LS.NoCommitment.exercise_22_3_pc
#print axioms LS.NoCommitment.exercise_22_3_a
#print axioms LS.NoCommitment.exercise_22_3_b
#print axioms LS.NoCommitment.exercise_22_3_c_full
#print axioms LS.NoCommitment.exercise_22_3_c_autarky
#print axioms LS.NoCommitment.u224
#print axioms LS.NoCommitment.exercise_22_4_periodic
#print axioms LS.NoCommitment.exercise_22_4_a
#print axioms LS.NoCommitment.exercise_22_4_b
#print axioms LS.NoCommitment.exercise_22_4_c
#print axioms LS.NoCommitment.exercise_22_4_d
#print axioms LS.NoCommitment.exercise_22_4_d_even_false
#print axioms LS.NoCommitment.exercise_22_4_f
#print axioms LS.NoCommitment.exercise_22_4_f_iff
#print axioms LS.NoCommitment.exercise_22_4_g
#print axioms LS.NoCommitment.exercise_22_4_h
#print axioms LS.NoCommitment.exercise_22_5_a
#print axioms LS.NoCommitment.exercise_22_5_b
#print axioms LS.NoCommitment.exercise_22_5_c
#print axioms LS.NoCommitment.exercise_22_5_e
#print axioms LS.NoCommitment.exercise_22_5_i
