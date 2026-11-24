/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Recursive methods, history dependence and promised values

Ljungqvist and Sargent (LS), §1.4, pp. 16–25. The Markov state takes values in a finite set `S`
with transition probabilities `π(s'|s)` (`π ≥ 0`, rows summing to one) and an initial density
`μ = π₀`. A history to date `t` is `h : Fin (t + 1) → S` with `h k = s_k` (the book's
`s^t = [s_t, …, s_0]`, listed in the other order), with probability
`π_t(h) = μ(s_0) ∏_{k<t} π(s_{k+1}|s_k)` (`overview_histDens`). A consumption allocation rule is
`σ_t(h)`, and its value (1.4.5) is `v(c) = ∑_t β^t ∑_{h} u(σ_t(h)) π_t(h)` (`overview_value`).

* `overview_assets_encode_history`: iterating a policy `A' = g(A, s)` (1.4.1b) makes `A_{t+1}` a
  function of `A_0` and the history `(s_0, …, s_t)` (p. 17).
* `overview_histDens_cons`, `overview_histDens_sum`: the probability of a history starting with
  `s_0` factors as `μ(s_0)` times the probability of the continuation history under the initial
  density `π(·|s_0)`; history probabilities sum to `∑ μ`.
* `eq_1_4_6_hasSum`, `eq_1_4_6`: the recursive decomposition
  `v(c) = ∑_{s_0} [u(c_0(s_0)) + β v(c|s_0)] π₀(s_0)`, where the continuation rule is
  `(c|s_0)_t(h) = σ_{t+1}(s_0, h)` and its value `v(c|s_0)` is computed with initial density
  `π(·|s_0)`; the first form needs only that the continuation values exist, the second that `u ∘ σ`
  is bounded (`overview_value_hasSum`).
* `eq_1_4_7`: the i.i.d. case, `v = ∑_s [u(c_s) + β w_s] Π_s`.
* `overview_autarky_value`, `overview_autarky_contract`: the value of always consuming the
  endowment, `v_aut = ∑_s Π_s u(y_s)/(1 − β)`; the autarky contract satisfies the promise-keeping
  constraint (1.4.7), the participation constraints (1.4.11) and the truth-telling constraints
  (1.4.12) (`overview_promiseKeeping`, `overview_participation`, `overview_truthTelling`).
* `overview_truthTelling_constant_w`: with strictly increasing `u`, truth-telling (1.4.12) and
  equal continuation values force the net transfer `c_s − y_s` to be the same in every state: the
  planner can insure only by making continuation values vary with the report (p. 24).

**Departures.** The book's continuation value `v(c|s_0)` is the value (1.4.5) of the continuation
rule with initial density `π(·|s_0)`, not `π₀`; the formalisation makes the initial density an
argument of the value. The planner's problem (1.4.10) and the maximisation (1.4.8) are
previews of Chapters 21–22 with unspecified constraints and are stated only as objects
(`overview_plannerObjective`).
-/

open Filter Topology

namespace LS.Overview

variable {S : Type*} [Fintype S]

/-- LS, (1.4.1b), p. 17: the asset level reached from `A_0` along a history `(s_0, …, s_t)`
under the policy `A' = g(A, s)`. -/
def overview_assetPath (g : ℝ → S → ℝ) (A₀ : ℝ) : (t : ℕ) → (Fin (t + 1) → S) → ℝ
  | 0 => fun h => g A₀ (h 0)
  | t + 1 => fun h => g (overview_assetPath g A₀ t (Fin.init h)) (h (Fin.last (t + 1)))

omit [Fintype S] in
/-- LS, p. 17: "by iterating (1.4.1b), `A_{t+1}` can be expressed as a function of the history
`[s_t, …, s_0]` and `A_0`": along any state path, `A_{t+1} = Φ_t(A_0, s_0, …, s_t)`. -/
theorem overview_assets_encode_history (g : ℝ → S → ℝ) (s : ℕ → S) (A : ℕ → ℝ)
    (hA : ∀ t, A (t + 1) = g (A t) (s t)) (t : ℕ) :
    A (t + 1) = overview_assetPath g (A 0) t (fun k => s k) := by
  induction t with
  | zero => simp [overview_assetPath, hA 0]
  | succ t ih =>
    rw [hA (t + 1), ih]
    simp only [overview_assetPath]
    congr 2

/-- LS, p. 21: the probability `π_t(h)` of the history `h = (s_0, …, s_t)` induced by the
transition `π` and the initial density `μ`. -/
def overview_histDens (π : S → S → ℝ) (μ : S → ℝ) (t : ℕ) (h : Fin (t + 1) → S) : ℝ :=
  μ (h 0) * ∏ k : Fin t, π (h k.castSucc) (h k.succ)

/-- LS, (1.4.5), p. 21: the date-`t` term `∑_{h} u(σ_t(h)) π_t(h)`. -/
noncomputable def overview_periodValue (u : ℝ → ℝ) (π : S → S → ℝ) (μ : S → ℝ)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (t : ℕ) : ℝ :=
  ∑ h, u (σ t h) * overview_histDens π μ t h

/-- LS, (1.4.5), p. 21: the (ex ante) value `v(c) = ∑_t β^t ∑_{h} u(σ_t(h)) π_t(h)` of the
allocation rule `σ` from the initial density `μ`. -/
noncomputable def overview_value (u : ℝ → ℝ) (π : S → S → ℝ) (β : ℝ) (μ : S → ℝ)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) : ℝ :=
  ∑' t, β ^ t * overview_periodValue u π μ σ t

/-- LS, p. 21: the one-period continuation rule `c|s_0`, whose date-`t` component on the
continuation history `h` is `σ_{t+1}(s_0, h)`. -/
def overview_contPlan (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (s₀ : S) :
    (t : ℕ) → (Fin (t + 1) → S) → ℝ :=
  fun t h => σ (t + 1) (Fin.cons s₀ h)

omit [Fintype S] in
/-- LS, p. 21: the probability of the history `(s_0, h)` is `μ(s_0)` times the probability of
the continuation history `h` under the initial density `π(·|s_0)`. -/
theorem overview_histDens_cons (π : S → S → ℝ) (μ : S → ℝ) (t : ℕ) (s₀ : S)
    (h : Fin (t + 1) → S) :
    overview_histDens π μ (t + 1) (Fin.cons s₀ h) = μ s₀ * overview_histDens π (π s₀) t h := by
  unfold overview_histDens
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

/-- Sums over histories of length `t + 2` split into the first state and the continuation. -/
theorem overview_sum_hist_succ {M : Type*} [AddCommMonoid M] (t : ℕ)
    (F : (Fin (t + 2) → S) → M) :
    ∑ h, F h = ∑ s₀, ∑ h : Fin (t + 1) → S, F (Fin.cons s₀ h) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 2) => S)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Sums over histories of length one are sums over states. -/
theorem overview_sum_hist_zero {M : Type*} [AddCommMonoid M] (F : (Fin 1 → S) → M) :
    ∑ h, F h = ∑ s, F (fun _ => s) := by
  rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
  rfl

/-- LS, (1.4.5), p. 21: the date-0 term is `∑_{s_0} u(c_0(s_0)) μ(s_0)`. -/
theorem overview_periodValue_zero (u : ℝ → ℝ) (π : S → S → ℝ) (μ : S → ℝ)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) :
    overview_periodValue u π μ σ 0 = ∑ s₀, u (σ 0 (fun _ => s₀)) * μ s₀ := by
  unfold overview_periodValue
  rw [overview_sum_hist_zero]
  simp [overview_histDens]

/-- LS, (1.4.5)–(1.4.6), p. 21: the date-`t+1` term of `v(c)` is the `μ`-average of the date-`t`
terms of the continuation rules `c|s_0` under the initial densities `π(·|s_0)`. -/
theorem overview_periodValue_succ (u : ℝ → ℝ) (π : S → S → ℝ) (μ : S → ℝ)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (t : ℕ) :
    overview_periodValue u π μ σ (t + 1) =
      ∑ s₀, μ s₀ * overview_periodValue u π (π s₀) (overview_contPlan σ s₀) t := by
  unfold overview_periodValue
  rw [overview_sum_hist_succ]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [overview_histDens_cons]
  simp only [overview_contPlan]
  ring

/-- LS, (1.4.6), p. 21: if the continuation rule `c|s_0` has value `w(s_0)` (a convergent sum,
with initial density `π(·|s_0)`) for every `s_0`, then the value of `c` is
`∑_{s_0} [u(c_0(s_0)) + β w(s_0)] μ(s_0)`. -/
theorem eq_1_4_6_hasSum (u : ℝ → ℝ) (π : S → S → ℝ) (β : ℝ) (μ : S → ℝ)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (w : S → ℝ)
    (hw : ∀ s₀, HasSum (fun t => β ^ t * overview_periodValue u π (π s₀)
      (overview_contPlan σ s₀) t) (w s₀)) :
    HasSum (fun t => β ^ t * overview_periodValue u π μ σ t)
      (∑ s₀, (u (σ 0 (fun _ => s₀)) + β * w s₀) * μ s₀) := by
  have hsucc : HasSum (fun t => β ^ (t + 1) * overview_periodValue u π μ σ (t + 1))
      (β * ∑ s₀, μ s₀ * w s₀) := by
    have h1 : HasSum (fun t => ∑ s₀, μ s₀ * (β ^ t * overview_periodValue u π (π s₀)
        (overview_contPlan σ s₀) t)) (∑ s₀, μ s₀ * w s₀) :=
      hasSum_sum fun s₀ _ => (hw s₀).mul_left (μ s₀)
    have h2 := h1.mul_left β
    refine h2.congr_fun fun t => ?_
    rw [overview_periodValue_succ, pow_succ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    ring
  have h := HasSum.zero_add (f := fun t => β ^ t * overview_periodValue u π μ σ t) hsucc
  convert h using 1
  · rw [pow_zero, one_mul, overview_periodValue_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    ring

omit [Fintype S] in
/-- History probabilities are nonnegative. -/
theorem overview_histDens_nonneg (π : S → S → ℝ) (hπ0 : ∀ s s', 0 ≤ π s s') (μ : S → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (t : ℕ) (h : Fin (t + 1) → S) : 0 ≤ overview_histDens π μ t h :=
  mul_nonneg (hμ _) (Finset.prod_nonneg fun _ _ => hπ0 _ _)

/-- LS, p. 21: the history probabilities `π_t` sum to `∑ μ` (to one for a density `μ`). -/
theorem overview_histDens_sum (π : S → S → ℝ) (hπ1 : ∀ s, ∑ s', π s s' = 1) (t : ℕ) :
    ∀ μ : S → ℝ, ∑ h, overview_histDens π μ t h = ∑ s, μ s := by
  induction t with
  | zero =>
    intro μ
    rw [overview_sum_hist_zero]
    simp [overview_histDens]
  | succ t ih =>
    intro μ
    rw [overview_sum_hist_succ]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    simp_rw [overview_histDens_cons]
    rw [← Finset.mul_sum, ih, hπ1, mul_one]

/-- LS, (1.4.5), p. 21: if `|u(σ_t(h))| ≤ B` then each date term is bounded by `B ∑ μ`. -/
theorem overview_periodValue_bound (u : ℝ → ℝ) (π : S → S → ℝ) (hπ0 : ∀ s s', 0 ≤ π s s')
    (hπ1 : ∀ s, ∑ s', π s s' = 1) (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (B : ℝ) (hB : ∀ t h, |u (σ t h)| ≤ B) (t : ℕ) :
    |overview_periodValue u π μ σ t| ≤ B * ∑ s, μ s := by
  unfold overview_periodValue
  rw [← overview_histDens_sum π hπ1 t μ, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [abs_mul, abs_of_nonneg (overview_histDens_nonneg π hπ0 μ hμ t h)]
  exact mul_le_mul_of_nonneg_right (hB t h) (overview_histDens_nonneg π hπ0 μ hμ t h)

/-- LS, (1.4.5), p. 21: for `0 ≤ β < 1` and `u ∘ σ` bounded, the series defining `v(c)`
converges, to `overview_value`. -/
theorem overview_value_hasSum (u : ℝ → ℝ) (π : S → S → ℝ) (hπ0 : ∀ s s', 0 ≤ π s s')
    (hπ1 : ∀ s, ∑ s', π s s' = 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : S → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (B : ℝ)
    (hB : ∀ t h, |u (σ t h)| ≤ B) :
    HasSum (fun t => β ^ t * overview_periodValue u π μ σ t) (overview_value u π β μ σ) := by
  have hs : Summable fun t => β ^ t * overview_periodValue u π μ σ t := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right
      (B * ∑ s, μ s)) fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
    exact mul_le_mul_of_nonneg_left
      (overview_periodValue_bound u π hπ0 hπ1 μ hμ σ B hB t) (pow_nonneg hβ0 t)
  exact hs.hasSum

/-- LS, (1.4.6), p. 21: for `0 ≤ β < 1` and `u ∘ σ` bounded,
`v(c) = ∑_{s_0} [u(c_0(s_0)) + β v(c|s_0)] π₀(s_0)`, where `v(c|s_0)` is the value of the
continuation rule from the initial density `π(·|s_0)`. -/
theorem eq_1_4_6 (u : ℝ → ℝ) (π : S → S → ℝ) (hπ0 : ∀ s s', 0 ≤ π s s')
    (hπ1 : ∀ s, ∑ s', π s s' = 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ : S → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (B : ℝ)
    (hB : ∀ t h, |u (σ t h)| ≤ B) :
    overview_value u π β μ σ = ∑ s₀, (u (σ 0 (fun _ => s₀)) +
      β * overview_value u π β (π s₀) (overview_contPlan σ s₀)) * μ s₀ := by
  have hw : ∀ s₀, HasSum (fun t => β ^ t * overview_periodValue u π (π s₀)
      (overview_contPlan σ s₀) t) (overview_value u π β (π s₀) (overview_contPlan σ s₀)) :=
    fun s₀ => overview_value_hasSum u π hπ0 hπ1 β hβ0 hβ1 (π s₀) (hπ0 s₀) _ B
      (fun t h => hB (t + 1) _)
  exact (overview_value_hasSum u π hπ0 hπ1 β hβ0 hβ1 μ hμ σ B hB).unique
    (eq_1_4_6_hasSum u π β μ σ _ hw)

/-- LS, (1.4.7), p. 22: when the states are i.i.d. with distribution `Π` (`π(·|s) = Π` and
`π₀ = Π`), `v = ∑_s [u(c_s) + β w_s] Π_s` with `c_s = c_0(s)` and `w_s = v(c|s)`. -/
theorem eq_1_4_7 (u : ℝ → ℝ) (Pi : S → ℝ) (hP0 : ∀ s, 0 ≤ Pi s) (hP1 : ∑ s, Pi s = 1) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (σ : (t : ℕ) → (Fin (t + 1) → S) → ℝ) (B : ℝ)
    (hB : ∀ t h, |u (σ t h)| ≤ B) :
    overview_value u (fun _ => Pi) β Pi σ = ∑ s, (u (σ 0 (fun _ => s)) +
      β * overview_value u (fun _ => Pi) β Pi (overview_contPlan σ s)) * Pi s :=
  eq_1_4_6 u (fun _ => Pi) (fun _ => hP0) (fun _ => hP1) β hβ0 hβ1 Pi hP0 σ B hB

/-- LS, p. 24: the autarky allocation rule, consuming the endowment `y(s_t)` at every date. -/
def overview_autarkyPlan (y : S → ℝ) : (t : ℕ) → (Fin (t + 1) → S) → ℝ :=
  fun t h => y (h (Fin.last t))

omit [Fintype S] in
/-- LS, p. 24: the continuation of the autarky rule is the autarky rule. -/
theorem overview_contPlan_autarky (y : S → ℝ) (s₀ : S) :
    overview_contPlan (overview_autarkyPlan y) s₀ = overview_autarkyPlan y := by
  funext t h
  simp only [overview_contPlan, overview_autarkyPlan, ← Fin.succ_last, Fin.cons_succ]

/-- LS, p. 24: in the i.i.d. case the value of autarky is `v_aut = ∑_s Π_s u(y_s)/(1 − β)`. -/
theorem overview_autarky_value (u : ℝ → ℝ) (Pi : S → ℝ) (hP0 : ∀ s, 0 ≤ Pi s)
    (hP1 : ∑ s, Pi s = 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : S → ℝ) :
    overview_value u (fun _ => Pi) β Pi (overview_autarkyPlan y) =
      (∑ s, Pi s * u (y s)) / (1 - β) := by
  have hB : ∀ t h, |u (overview_autarkyPlan y t h)| ≤ ∑ s, |u (y s)| := fun t h =>
    Finset.single_le_sum (f := fun s => |u (y s)|) (fun s _ => abs_nonneg _)
      (Finset.mem_univ (h (Fin.last t)))
  have h := eq_1_4_7 u Pi hP0 hP1 β hβ0 hβ1 (overview_autarkyPlan y) _ hB
  simp only [overview_contPlan_autarky] at h
  set v := overview_value u (fun _ => Pi) β Pi (overview_autarkyPlan y)
  have h2 : v = ∑ s, Pi s * u (y s) + β * v := by
    refine h.trans ?_
    rw [Finset.sum_congr rfl (fun s _ =>
      (show (u (overview_autarkyPlan y 0 fun _ => s) + β * v) * Pi s =
        Pi s * u (y s) + Pi s * (β * v) by simp only [overview_autarkyPlan]; ring)),
      Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul]
  have hne : 1 - β ≠ 0 := by linarith
  field_simp
  linarith

/-- LS, (1.4.7), p. 23: the promise-keeping constraint, `∑_s [u(c_s) + β w_s] Π_s = v`. -/
def overview_promiseKeeping (u : ℝ → ℝ) (Pi : S → ℝ) (β v : ℝ) (c w : S → ℝ) : Prop :=
  ∑ s, (u (c s) + β * w s) * Pi s = v

/-- LS, (1.4.11), p. 24: the participation constraints `u(c_s) + β w_s ≥ u(y_s) + β v_aut`. -/
def overview_participation (u : ℝ → ℝ) (β vaut : ℝ) (y c w : S → ℝ) : Prop :=
  ∀ s, u (y s) + β * vaut ≤ u (c s) + β * w s

/-- LS, (1.4.12), p. 24: the truth-telling constraints
`u(c_s) + β w_s ≥ u(y_s − y_τ + c_τ) + β w_τ`. -/
def overview_truthTelling (u : ℝ → ℝ) (β : ℝ) (y c w : S → ℝ) : Prop :=
  ∀ s τ, u (y s - y τ + c τ) + β * w τ ≤ u (c s) + β * w s

/-- LS, (1.4.10), p. 23: the planner's objective `∑_s [y_s − c_s + β P(w_s)] Π_s`. -/
def overview_plannerObjective (Pi : S → ℝ) (β : ℝ) (P : ℝ → ℝ) (y c w : S → ℝ) : ℝ :=
  ∑ s, (y s - c s + β * P (w s)) * Pi s

/-- LS, pp. 23–24: the autarky contract `c_s = y_s`, `w_s = v_aut` delivers `v_aut` (promise
keeping (1.4.7)), satisfies the participation constraints (1.4.11) and the truth-telling
constraints (1.4.12), and gives the planner `β P(v_aut)` in (1.4.10). -/
theorem overview_autarky_contract (u : ℝ → ℝ) (Pi : S → ℝ) (hP0 : ∀ s, 0 ≤ Pi s)
    (hP1 : ∑ s, Pi s = 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : S → ℝ) (P : ℝ → ℝ) :
    let vaut := overview_value u (fun _ => Pi) β Pi (overview_autarkyPlan y)
    overview_promiseKeeping u Pi β vaut y (fun _ => vaut) ∧
      overview_participation u β vaut y y (fun _ => vaut) ∧
      overview_truthTelling u β y y (fun _ => vaut) ∧
      overview_plannerObjective Pi β P y y (fun _ => vaut) = β * P vaut := by
  intro vaut
  refine ⟨?_, fun s => le_rfl, fun s τ => by simp, ?_⟩
  · have hv := overview_autarky_value u Pi hP0 hP1 β hβ0 hβ1 y
    unfold overview_promiseKeeping
    have hne : 1 - β ≠ 0 := by linarith
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hP1]
    rw [show vaut = (∑ s, Pi s * u (y s)) / (1 - β) from hv]
    rw [show ∑ s, u (y s) * Pi s = ∑ s, Pi s * u (y s) from
      Finset.sum_congr rfl fun s _ => mul_comm _ _]
    field_simp
    ring
  · unfold overview_plannerObjective
    simp only [sub_self, zero_add]
    rw [← Finset.mul_sum, hP1, mul_one]

omit [Fintype S] in
/-- LS, p. 24, the role of continuation values in (1.4.12): with `u` strictly increasing, if
the truth-telling constraints hold and continuation values do not depend on the report
(`w_s = w̄`), then the net transfer `c_s − y_s` is the same in every state — no insurance. -/
theorem overview_truthTelling_constant_w (u : ℝ → ℝ) (hu : StrictMono u) (β wbar : ℝ)
    (y c : S → ℝ) (h : overview_truthTelling u β y c (fun _ => wbar)) (s τ : S) :
    c s - y s = c τ - y τ := by
  have h1 := h s τ
  have h2 := h τ s
  simp only [add_le_add_iff_right] at h1 h2
  have e1 := hu.le_iff_le.mp h1
  have e2 := hu.le_iff_le.mp h2
  linarith

end LS.Overview
