import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting
import AKMMFrictionalLaborMarkets.Efficiency
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue
import AKMMLaborSupply.IndivisibleLabor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Field
import LSSearchUnemployment.McCall
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Finite Markov chains with a Doeblin column

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.2.2, p. 1212.

The tool behind the claim that the island economy's labour-force process "has a unique
stationary distribution". On a finite state space `S`, a stochastic matrix `Q` with a column
bounded below, `δ ≤ Q s t₀` for every `s` (a Doeblin column), contracts zero-sum vectors in `ℓ¹`
by `1 − δ` (`mc_l1_contract`). Hence it has exactly one stationary distribution
(`mc_doeblin_existsUnique`): uniqueness from the contraction, existence from the Cauchy sequence
of iterates `μ₀Qᵏ`. The same holds when only the two-step matrix `P²` has a Doeblin column
(`mc_twoStep_existsUnique`), which is the case for the island kernel `Γ`.
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

variable {S : Type*} [Fintype S]

/-- A stochastic matrix on a finite state space. -/
def McStochastic (P : S → S → ℝ) : Prop :=
  (∀ s t, 0 ≤ P s t) ∧ ∀ s, ∑ t, P s t = 1

/-- The next-period distribution `Ψ_{t+1} = PΨ_t`, `(μP)(t) = ∑ₛ μ(s)P(s, t)` (LS, p. 1212). -/
def mcPush (P : S → S → ℝ) (μ : S → ℝ) : S → ℝ := fun t ↦ ∑ s, μ s * P s t

/-- A stationary distribution of `P`: a probability vector with `μP = μ`. -/
def McStationary (P : S → S → ℝ) (μ : S → ℝ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧ mcPush P μ = μ

/-- The two-step matrix `P²(s, t) = ∑ᵣ P(s, r)P(r, t)`. -/
def mcSq (P : S → S → ℝ) : S → S → ℝ := fun s t ↦ ∑ r, P s r * P r t

/-- `mcPush` is additive. -/
theorem mc_push_sub (P : S → S → ℝ) (a b : S → ℝ) :
    mcPush P (a - b) = mcPush P a - mcPush P b := by
  funext t
  simp only [mcPush, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- A stochastic matrix preserves total mass. -/
theorem mc_push_sum {P : S → S → ℝ} (hP : McStochastic P) (μ : S → ℝ) :
    ∑ t, mcPush P μ t = ∑ s, μ s := by
  simp only [mcPush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, hP.2 s, mul_one]

/-- A stochastic matrix maps probability vectors to probability vectors. -/
theorem mc_push_prob {P : S → S → ℝ} (hP : McStochastic P) {μ : S → ℝ} (h0 : ∀ s, 0 ≤ μ s)
    (h1 : ∑ s, μ s = 1) : (∀ t, 0 ≤ mcPush P μ t) ∧ ∑ t, mcPush P μ t = 1 :=
  ⟨fun t ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (h0 s) (hP.1 s t), (mc_push_sum hP μ).trans h1⟩

/-- Pushing forward twice is pushing forward by `P²`. -/
theorem mc_push_sq (P : S → S → ℝ) (μ : S → ℝ) :
    mcPush (mcSq P) μ = mcPush P (mcPush P μ) := by
  funext t
  simp only [mcPush, mcSq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- `P²` is stochastic when `P` is. -/
theorem mc_sq_stochastic {P : S → S → ℝ} (hP : McStochastic P) : McStochastic (mcSq P) := by
  refine ⟨fun s t ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (hP.1 s r) (hP.1 r t), fun s ↦ ?_⟩
  simp only [mcSq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP.2, mul_one]
  exact hP.2 s

/-- The `ℓ¹` contraction (Doeblin): if `δ ≤ Q(s, t₀)` for all `s`, then for every zero-sum `d`,
`∑ₜ |(dQ)(t)| ≤ (1 − δ)∑ₛ |d(s)|`. -/
theorem mc_l1_contract {Q : S → S → ℝ} (hQ : McStochastic Q) {t₀ : S} {δ : ℝ}
    (hδ : ∀ s, δ ≤ Q s t₀) {d : S → ℝ} (hd : ∑ s, d s = 0) :
    ∑ t, |mcPush Q d t| ≤ (1 - δ) * ∑ s, |d s| := by
  classical
  set w : S → S → ℝ := fun s t ↦ Q s t - if t = t₀ then δ else 0 with hw
  have hw0 : ∀ s t, 0 ≤ w s t := by
    intro s t
    by_cases h : t = t₀
    · subst h; simp only [hw, ↓reduceIte]; linarith [hδ s]
    · simp only [hw, h, ↓reduceIte, sub_zero]; exact hQ.1 s t
  have hw1 : ∀ s, ∑ t, w s t = 1 - δ := by
    intro s
    simp only [hw, Finset.sum_sub_distrib, hQ.2 s, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hpush : ∀ t, mcPush Q d t = ∑ s, d s * w s t := by
    intro t
    have : ∑ s, d s * (if t = t₀ then δ else 0) = 0 := by rw [← Finset.sum_mul, hd, zero_mul]
    simp only [mcPush, hw, mul_sub, Finset.sum_sub_distrib, this, sub_zero]
  calc ∑ t, |mcPush Q d t| ≤ ∑ t, ∑ s, |d s| * w s t := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [hpush t]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw0 s t)]
    _ = (1 - δ) * ∑ s, |d s| := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.mul_sum, hw1 s, mul_comm]

/-- Uniqueness half of the Doeblin theorem. -/
theorem mc_doeblin_unique {Q : S → S → ℝ} (hQ : McStochastic Q) {t₀ : S} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ s, δ ≤ Q s t₀) {μ ν : S → ℝ} (hμ : McStationary Q μ) (hν : McStationary Q ν) :
    μ = ν := by
  set d := μ - ν with hd
  have hsum : ∑ s, d s = 0 := by
    simp only [hd, Pi.sub_apply, Finset.sum_sub_distrib, hμ.2.1, hν.2.1, sub_self]
  have hfix : mcPush Q d = d := by rw [hd, mc_push_sub, hμ.2.2, hν.2.2]
  have hc := mc_l1_contract hQ hδ hsum
  rw [hfix] at hc
  have hnn : 0 ≤ ∑ s, |d s| := Finset.sum_nonneg fun s _ ↦ abs_nonneg _
  have h0 : ∑ s, |d s| = 0 := by nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ abs_nonneg _] at h0
  funext s
  have := h0 s (Finset.mem_univ s)
  rw [abs_eq_zero, hd, Pi.sub_apply, sub_eq_zero] at this
  exact this

/-- Existence half of the Doeblin theorem: the iterates `μ₀Qᵏ` form a Cauchy sequence whose
limit is stationary. -/
theorem mc_doeblin_exists {Q : S → S → ℝ} (hQ : McStochastic Q) {t₀ : S} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : ∀ s, δ ≤ Q s t₀) : ∃ μ, McStationary Q μ := by
  classical
  have hδ1 : δ ≤ 1 := (hδ t₀).trans (by
    rw [← hQ.2 t₀]
    exact Finset.single_le_sum (f := fun t ↦ Q t₀ t) (fun t _ ↦ hQ.1 t₀ t) (Finset.mem_univ t₀))
  set f : (S → ℝ) → S → ℝ := mcPush Q with hf
  set μ₀ : S → ℝ := fun s ↦ if s = t₀ then 1 else 0 with hμ₀
  have h00 : ∀ s, 0 ≤ μ₀ s := fun s ↦ by
    simp only [hμ₀]; split_ifs <;> norm_num
  have h01 : ∑ s, μ₀ s = 1 := by simp [hμ₀]
  set u : ℕ → S → ℝ := fun k ↦ f^[k] μ₀ with hu
  have hus : ∀ k, u (k + 1) = f (u k) := fun k ↦ Function.iterate_succ_apply' f k μ₀
  have hprob : ∀ k, (∀ s, 0 ≤ u k s) ∧ ∑ s, u k s = 1 := by
    intro k
    induction k with
    | zero => exact ⟨h00, h01⟩
    | succ k ih => rw [hus k]; exact mc_push_prob hQ ih.1 ih.2
  set d : ℕ → S → ℝ := fun k ↦ u (k + 1) - u k with hd
  have hdsum : ∀ k, ∑ s, d k s = 0 := fun k ↦ by
    simp only [hd, Pi.sub_apply, Finset.sum_sub_distrib, (hprob _).2, sub_self]
  have hdstep : ∀ k, d (k + 1) = f (d k) := fun k ↦ by
    simp only [hd]; rw [hf, mc_push_sub, ← hf, ← hus (k + 1), ← hus k]
  have hd0 : ∑ s, |d 0 s| ≤ 2 := by
    calc ∑ s, |d 0 s| ≤ ∑ s, (|u 1 s| + |u 0 s|) :=
          Finset.sum_le_sum fun s _ ↦ abs_sub _ _
      _ = 2 := by
          rw [Finset.sum_add_distrib]
          simp only [abs_of_nonneg ((hprob _).1 _), (hprob _).2]
          norm_num
  have hdk : ∀ k, ∑ s, |d k s| ≤ 2 * (1 - δ) ^ k := by
    intro k
    induction k with
    | zero => simpa using hd0
    | succ k ih =>
        rw [hdstep k]
        calc ∑ t, |f (d k) t| ≤ (1 - δ) * ∑ s, |d k s| := mc_l1_contract hQ hδ (hdsum k)
          _ ≤ (1 - δ) * (2 * (1 - δ) ^ k) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = 2 * (1 - δ) ^ (k + 1) := by ring
  have hdist : ∀ k, dist (u k) (u (k + 1)) ≤ 2 * (1 - δ) ^ k := by
    intro k
    refine (dist_pi_le_iff (by positivity)).2 fun s ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    refine le_trans ?_ (hdk k)
    exact Finset.single_le_sum (f := fun s ↦ |d k s|) (fun s _ ↦ abs_nonneg _)
      (Finset.mem_univ s)
  have hcauchy : CauchySeq u := cauchySeq_of_le_geometric (1 - δ) 2 (by linarith) hdist
  obtain ⟨μ, hμ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont : Continuous f :=
    continuous_pi fun t ↦ continuous_finsetSum _ fun s _ ↦ (continuous_apply s).mul
      continuous_const
  have h1 : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 (f μ)) := by
    simp_rw [hus]; exact (hcont.tendsto μ).comp hμ
  have h2 : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 μ) := hμ.comp (tendsto_add_atTop_nat 1)
  refine ⟨μ, fun s ↦ ?_, ?_, tendsto_nhds_unique h1 h2⟩
  · exact ge_of_tendsto' (((continuous_apply s).tendsto μ).comp hμ) fun k ↦ (hprob k).1 s
  · have hs : Tendsto (fun k ↦ ∑ s, u k s) atTop (𝓝 (∑ s, μ s)) :=
      ((continuous_finsetSum _ fun s _ ↦ continuous_apply s).tendsto μ).comp hμ
    have hc : (fun k ↦ ∑ s, u k s) = fun _ ↦ (1 : ℝ) := funext fun k ↦ (hprob k).2
    rw [hc] at hs
    exact tendsto_nhds_unique hs tendsto_const_nhds

/-- **Doeblin's theorem** for a finite chain: a stochastic matrix with a Doeblin column
`δ ≤ Q(s, t₀)`, `δ > 0`, has exactly one stationary distribution. -/
theorem mc_doeblin_existsUnique {Q : S → S → ℝ} (hQ : McStochastic Q) {t₀ : S} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : ∀ s, δ ≤ Q s t₀) : ∃! μ, McStationary Q μ := by
  obtain ⟨μ, hμ⟩ := mc_doeblin_exists hQ hδ0 hδ
  exact ⟨μ, hμ, fun ν hν ↦ mc_doeblin_unique hQ hδ0 hδ hν hμ⟩

/-- A stationary distribution of `P` is stationary for `P²`. -/
theorem mc_stationary_sq {P : S → S → ℝ} {μ : S → ℝ} (hμ : McStationary P μ) :
    McStationary (mcSq P) μ :=
  ⟨hμ.1, hμ.2.1, by rw [mc_push_sq, hμ.2.2, hμ.2.2]⟩

/-- **Doeblin's theorem, two-step version**: if the two-step matrix `P²` has a Doeblin column,
`P` has exactly one stationary distribution. -/
theorem mc_twoStep_existsUnique {P : S → S → ℝ} (hP : McStochastic P) {t₀ : S} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : ∀ s, δ ≤ mcSq P s t₀) : ∃! μ, McStationary P μ := by
  obtain ⟨μ, hμ, huniq⟩ := mc_doeblin_existsUnique (mc_sq_stochastic hP) hδ0 hδ
  have hν : McStationary (mcSq P) (mcPush P μ) := by
    obtain ⟨h0, h1⟩ := mc_push_prob hP hμ.1 hμ.2.1
    refine ⟨h0, h1, ?_⟩
    rw [mc_push_sq, ← mc_push_sq P μ, hμ.2.2]
  have heq : mcPush P μ = μ := huniq _ hν
  exact ⟨μ, ⟨hμ.1, hμ.2.1, heq⟩, fun ν hν' ↦ huniq ν (mc_stationary_sq hν')⟩

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Lucas–Prescott island model: a single market

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.2.1, pp. 1208-1211,
and (29.7.20), p. 1244.

Productivity takes `m = n + 1` values `θ₀ ≤ ⋯ ≤ θₙ` (the book's `θ₁ < ⋯ < θ_m`, indexed from
`0`), with transition probabilities `π(i, j)` (rows summing to one) that are *persistent*: the
conditional c.d.f. `∑_{j ≤ k} π(i, j)` is decreasing in `i`. The continuation value in (29.2.3),
`βE[v(θ′, x)|θ]`, is evaluated at the *same* labour force `x`, so `x` enters only through
`f′(x)` and, for each `x`, (29.2.3) is a functional equation for `v(·, x) : Fin (n + 1) → ℝ`:
`v(θᵢ, x) = max{L, θᵢf′(x) + min{M, β∑ⱼπ(i, j)v(θⱼ, x)}}` with `L = M = βv_u`. The mobility-cost
version (29.7.20) has `L = βv_u − τ`, `M = βv_u`.

* `island_contracting`, `eq_29_2_3`: the right side is a `β`-contraction in the sup norm, so
  (29.2.3) has a unique solution.
* `island_fosd`, `island_persistent_mono`: persistence (first-order stochastic dominance of the
  rows) makes `i ↦ ∑ⱼπ(i, j)g(j)` increasing for increasing `g` (Abel summation, `island_abel`).
* `island_mono_theta`: the solution is nondecreasing in `θ`.
* `island_antitone_x`: the solution is nonincreasing in `x` (because `f′` is decreasing).
* `island_case_i`, `island_case_ii`: the two cases on p. 1210 that combine into (29.2.3).
* `island_thresholds`: if `x⁺(θ)` solves (29.2.4) and `x⁻(θ)` solves (29.2.5), then
  `x⁻(θ) < x⁺(θ)` (p. 1211).
* `eq_29_7_20`, `island_antitone_tau`: with a mobility cost `τ` the functional equation (29.7.20)
  still has a unique solution, and it is nonincreasing in `τ`.
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

variable {n : ℕ}

/-- The right side of (29.2.3) (LS, p. 1210) at labour force `x`, with `fx = f′(x)`, lower
bound `L` (`= βv_u`) and cap `M` (`= βv_u`); (29.7.20) has `L = βv_u − τ`. -/
def islandT (π : ℕ → ℕ → ℝ) (θ : ℕ → ℝ) (fx L M β : ℝ) (v : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun i ↦ max L (θ i * fx + min M (β * ∑ j : Fin (n + 1), π i j * v j))

/-- The island operator is monotone in `v`. -/
theorem island_monotone {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j) (θ : ℕ → ℝ) (fx L M : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) : Monotone (islandT (n := n) π θ fx L M β) := by
  intro v w hvw i
  refine max_le_max le_rfl (add_le_add le_rfl (min_le_min le_rfl ?_))
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hvw j) (hπ0 i j)) hβ0

/-- The island operator is a `β`-contraction in the sup norm (LS, p. 1210). -/
theorem island_contracting {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) (θ : ℕ → ℝ) (fx L M : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith β.toNNReal (islandT (n := n) π θ fx L M β) := by
  refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [Real.coe_toNNReal β hβ0]
  refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
  rw [Real.dist_eq]
  simp only [islandT]
  rw [max_comm L, max_comm L]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [add_sub_add_left_eq_sub]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul, abs_of_nonneg hβ0,
    ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hβ0
  calc |∑ j : Fin (n + 1), (π i j * v j - π i j * w j)|
        ≤ ∑ j : Fin (n + 1), |π i j * v j - π i j * w j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (n + 1), π i j * dist v w := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hπ0 i j), ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist v w j) (hπ0 i j)
    _ = dist v w := by rw [← Finset.sum_mul, hπ1 i, one_mul]

/-- LS, (29.2.3), p. 1210: "given a value for `v_u`, this functional equation has a unique
solution". Here for each labour force `x`, with `fx = f′(x)`, and for any bounds `L`, `M`. -/
theorem eq_29_2_3 {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) (θ : ℕ → ℝ) (fx L M : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ∃! v : Fin (n + 1) → ℝ, islandT π θ fx L M β v = v := by
  have hf := island_contracting hπ0 hπ1 θ fx L M hβ0 hβ1
  exact ⟨_, hf.fixedPoint_isFixedPt, fun v hv ↦ hf.fixedPoint_unique hv⟩

/-- A fixed point of a contraction lies in every closed invariant set that is nonempty. -/
theorem island_fixedPoint_mem {α : Type*} [MetricSpace α] [CompleteSpace α] {K : NNReal}
    {f : α → α} (hf : ContractingWith K f) {s : Set α} (hs : IsClosed s)
    (hmaps : ∀ v ∈ s, f v ∈ s) {v₀ : α} (hv₀ : v₀ ∈ s) {v : α} (hv : f v = v) : v ∈ s := by
  have : Nonempty α := ⟨v₀⟩
  rw [hf.fixedPoint_unique hv]
  have hiter : ∀ k, f^[k] v₀ ∈ s := by
    intro k
    induction k with
    | zero => exact hv₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  exact hs.mem_of_tendsto (hf.tendsto_iterate_fixedPoint v₀) (Eventually.of_forall hiter)

/-- Fixed points of two contractions are ordered when the operators are: if `f₁ ≤ f₂`
pointwise and `f₁` is monotone, then `v₁ ≤ v₂`. -/
theorem island_le_of_le {K : NNReal} {f₁ f₂ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hf₁ : ContractingWith K f₁) (hmono : Monotone f₁) (hle : ∀ v, f₁ v ≤ f₂ v)
    {v₁ v₂ : Fin (n + 1) → ℝ} (h₁ : f₁ v₁ = v₁) (h₂ : f₂ v₂ = v₂) : v₁ ≤ v₂ := by
  refine island_fixedPoint_mem hf₁ (s := {w | w ≤ v₂}) (isClosed_le continuous_id
    continuous_const) (fun w hw ↦ ?_) (le_refl v₂) h₁
  exact (hmono hw).trans ((hle v₂).trans_eq h₂)

/-- Abel summation: `∑_{j ≤ n} p_j g_j = g_n ∑_{j ≤ n} p_j − ∑_{k < n} (∑_{j ≤ k} p_j)(g_{k+1} −
g_k)`. -/
theorem island_abel (p g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), p j * g j = g n * ∑ j ∈ Finset.range (n + 1), p j -
      ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), p j) * (g (k + 1) - g k) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
      rw [Finset.sum_range_succ (fun j ↦ p j * g j) (n + 1), ih,
        Finset.sum_range_succ (fun j ↦ p j) (n + 1),
        Finset.sum_range_succ (fun k ↦ (∑ j ∈ Finset.range (k + 1), p j) * (g (k + 1) - g k)) n]
      ring

/-- First-order stochastic dominance (ℕ-indexed): if `q`'s c.d.f. lies below `p`'s and the
totals agree, then `∑ p g ≤ ∑ q g` for every increasing `g`. -/
theorem island_fosd (p q g : ℕ → ℝ) (n : ℕ) (hg : ∀ k < n, g k ≤ g (k + 1))
    (hS : ∀ k < n, ∑ j ∈ Finset.range (k + 1), q j ≤ ∑ j ∈ Finset.range (k + 1), p j)
    (htot : ∑ j ∈ Finset.range (n + 1), p j = ∑ j ∈ Finset.range (n + 1), q j) :
    ∑ j ∈ Finset.range (n + 1), p j * g j ≤ ∑ j ∈ Finset.range (n + 1), q j * g j := by
  rw [island_abel p g n, island_abel q g n, htot]
  have : ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), q j) * (g (k + 1) - g k) ≤
      ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), p j) * (g (k + 1) - g k) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hS k (Finset.mem_range.1 hk))
      (sub_nonneg.2 (hg k (Finset.mem_range.1 hk)))
  linarith

/-- The book's persistence assumption (LS, p. 1208): `Prob(θ′ ≤ θ_k | θ) = ∑_{j ≤ k} π(θ, θⱼ)`
is decreasing in `θ`. -/
def IslandPersistent (n : ℕ) (π : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ i i' : Fin (n + 1), i ≤ i' →
    ∑ j ∈ Finset.range (k + 1), π i' j ≤ ∑ j ∈ Finset.range (k + 1), π i j

/-- Persistence makes the conditional expectation of an increasing function increasing in the
current state. -/
theorem island_persistent_mono {π : ℕ → ℕ → ℝ} (hπ1 : ∀ i : Fin (n + 1),
    ∑ j : Fin (n + 1), π i j = 1) (hpers : IslandPersistent n π) {v : Fin (n + 1) → ℝ}
    (hv : Monotone v) : Monotone fun i : Fin (n + 1) ↦ ∑ j : Fin (n + 1), π i j * v j := by
  intro i i' hii'
  set g : ℕ → ℝ := fun l ↦ if h : l < n + 1 then v ⟨l, h⟩ else 0 with hg
  have hconv : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j * v j =
      ∑ l ∈ Finset.range (n + 1), π i l * g l := by
    intro i
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ π i l * g l) (n + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hg, j.isLt, ↓reduceDIte, Fin.eta]
  have htot : ∀ i : Fin (n + 1), ∑ l ∈ Finset.range (n + 1), π i l = 1 := by
    intro i
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ π i l) (n + 1)]
    exact hπ1 i
  simp only
  rw [hconv i, hconv i']
  refine island_fosd (fun l ↦ π i l) (fun l ↦ π i' l) g n (fun k hk ↦ ?_)
    (fun k _ ↦ hpers k i i' hii') (by rw [htot i, htot i'])
  have h1 : k < n + 1 := by omega
  have h2 : k + 1 < n + 1 := by omega
  simp only [hg, h1, h2, ↓reduceDIte]
  exact hv (Fin.mk_le_mk.2 (Nat.le_succ k))

/-- LS, p. 1210: the solution of (29.2.3) is **nondecreasing in `θ`**, under persistence, for
nondecreasing `θ` and `f′(x) ≥ 0`. -/
theorem island_mono_theta {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) (hpers : IslandPersistent n π)
    {θ : ℕ → ℝ} (hθ : ∀ i i' : Fin (n + 1), i ≤ i' → θ i ≤ θ i') {fx : ℝ} (hfx : 0 ≤ fx)
    (L M : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {v : Fin (n + 1) → ℝ}
    (hv : islandT π θ fx L M β v = v) : Monotone v := by
  refine island_fixedPoint_mem (island_contracting hπ0 hπ1 θ fx L M hβ0 hβ1)
    (s := {w | Monotone w}) ?_ (fun w hw ↦ ?_) (monotone_const (c := (0 : ℝ))) hv
  · have : {w : Fin (n + 1) → ℝ | Monotone w} =
        ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {w | w i ≤ w j} := by
      ext w; simp [Monotone]
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  · intro i i' hii'
    have hE := island_persistent_mono hπ1 hpers hw hii'
    simp only at hE
    simp only [islandT]
    refine max_le_max le_rfl (add_le_add (mul_le_mul_of_nonneg_right (hθ i i' hii') hfx)
      (min_le_min le_rfl (mul_le_mul_of_nonneg_left hE hβ0)))

/-- LS, p. 1210: the solution of (29.2.3) is **nonincreasing in `x`**: if `x ≤ x′` then
`f′(x′) ≤ f′(x)` and `v(·, x′) ≤ v(·, x)`, for nonnegative productivities. -/
theorem island_antitone_x {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {θ : ℕ → ℝ}
    (hθ0 : ∀ i : Fin (n + 1), 0 ≤ θ i) {fp : ℝ → ℝ} (hfp : Antitone fp) (L M : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x x' : ℝ} (hxx' : x ≤ x') {v v' : Fin (n + 1) → ℝ}
    (hv : islandT π θ (fp x) L M β v = v) (hv' : islandT π θ (fp x') L M β v' = v') :
    v' ≤ v := by
  refine island_le_of_le (island_contracting hπ0 hπ1 θ (fp x') L M hβ0 hβ1)
    (island_monotone hπ0 θ (fp x') L M hβ0) (fun w i ↦ ?_) hv' hv
  exact max_le_max le_rfl (add_le_add (mul_le_mul_of_nonneg_left (hfp hxx') (hθ0 i)) le_rfl)

/-- LS, p. 1210, case i: if `E[v(θ′, x)|θ] ≥ v_u`, then (29.2.3) reads
`v(θ, x) = θf′(x) + βv_u`. -/
theorem island_case_i (π : ℕ → ℕ → ℝ) (θ : ℕ → ℝ) {fx β vu : ℝ} (hβ0 : 0 ≤ β)
    (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hθ : 0 ≤ θ i * fx)
    (hE : vu ≤ ∑ j : Fin (n + 1), π i j * v j) :
    islandT π θ fx (β * vu) (β * vu) β v i = θ i * fx + β * vu := by
  simp only [islandT]
  rw [min_eq_left (mul_le_mul_of_nonneg_left hE hβ0), max_eq_right (by linarith)]

/-- LS, p. 1210, case ii: if `E[v(θ′, x)|θ] ≤ v_u`, then (29.2.3) reads
`v(θ, x) = max{βv_u, θf′(x) + βE[v(θ′, x)|θ]}`, and `θf′(x) + βE[v(θ′, x)|θ] ≤ θf′(x) + βv_u`. -/
theorem island_case_ii (π : ℕ → ℕ → ℝ) (θ : ℕ → ℝ) {fx β vu : ℝ} (hβ0 : 0 ≤ β)
    (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hE : ∑ j : Fin (n + 1), π i j * v j ≤ vu) :
    islandT π θ fx (β * vu) (β * vu) β v i =
        max (β * vu) (θ i * fx + β * ∑ j : Fin (n + 1), π i j * v j) ∧
      θ i * fx + β * ∑ j : Fin (n + 1), π i j * v j ≤ θ i * fx + β * vu := by
  have h := mul_le_mul_of_nonneg_left hE hβ0
  refine ⟨?_, by linarith⟩
  simp only [islandT]
  rw [min_eq_right h]

/-- LS, (29.2.4)-(29.2.5), p. 1211: "it can be seen that `x⁻(θ) < x⁺(θ)`". Let `v(·, x)` solve
(29.2.3) for every `x > 0`, with `f′ > 0` decreasing and `θ > 0`. If `x⁺` solves (29.2.4),
`θf′(x⁺) + βE[v(θ′, x⁺)|θ] = βv_u`, and `x⁻` solves (29.2.5), `E[v(θ′, x⁻)|θ] = v_u`, then
`x⁻ < x⁺`. -/
theorem island_thresholds {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {θ : ℕ → ℝ}
    (hθ0 : ∀ i : Fin (n + 1), 0 ≤ θ i) {fp : ℝ → ℝ} (hfp : Antitone fp) (hfp0 : ∀ x, 0 < fp x)
    {β vu : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (V : ℝ → Fin (n + 1) → ℝ)
    (hV : ∀ x, islandT π θ (fp x) (β * vu) (β * vu) β (V x) = V x) (i : Fin (n + 1))
    (hθi : 0 < θ i) {xm xp : ℝ}
    (h4 : θ i * fp xp + β * ∑ j : Fin (n + 1), π i j * V xp j = β * vu)
    (h5 : ∑ j : Fin (n + 1), π i j * V xm j = vu) : xm < xp := by
  by_contra hcon
  have hle : xp ≤ xm := not_lt.1 hcon
  have hV' := island_antitone_x hπ0 hπ1 hθ0 hfp (β * vu) (β * vu) hβ0.le hβ1 hle (hV xp) (hV xm)
  have hE : ∑ j : Fin (n + 1), π i j * V xm j ≤ ∑ j : Fin (n + 1), π i j * V xp j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hV' j) (hπ0 i j)
  have := mul_pos hθi (hfp0 xp)
  nlinarith

/-- LS, (29.7.20), p. 1244: with a mobility cost `τ`, `v(θ, x) = max{βv_u − τ, θf′(x) +
min{βv_u, βE[v(θ′, x)|θ]}}` has a unique solution. -/
theorem eq_29_7_20 {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) (θ : ℕ → ℝ) (fx vu τ : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃! v : Fin (n + 1) → ℝ, islandT π θ fx (β * vu - τ) (β * vu) β v = v :=
  eq_29_2_3 hπ0 hπ1 θ fx _ _ hβ0 hβ1

/-- LS, p. 1244: the value (29.7.20) is nonincreasing in the mobility cost `τ`; `τ = 0` is
(29.2.3). -/
theorem island_antitone_tau {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) (θ : ℕ → ℝ) (fx vu : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {τ τ' : ℝ} (hττ' : τ ≤ τ') {v v' : Fin (n + 1) → ℝ}
    (hv : islandT π θ fx (β * vu - τ) (β * vu) β v = v)
    (hv' : islandT π θ fx (β * vu - τ') (β * vu) β v' = v') : v' ≤ v := by
  refine island_le_of_le (island_contracting hπ0 hπ1 θ fx _ _ hβ0 hβ1)
    (island_monotone hπ0 θ fx _ _ hβ0) (fun w i ↦ ?_) hv' hv
  exact max_le_max (by linarith) le_rfl

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The island economy: labour-force dynamics and the stationary distribution

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.2.1-29.2.2,
pp. 1210-1212.

Given thresholds `x⁻(θᵢ) ≤ x⁺(θᵢ)` (the solutions of (29.2.5) and (29.2.4)), nondecreasing in
`θ`, next period's labour force of a market `(θᵢ, x)` is `x′ = max{x⁻(θᵢ), min{x⁺(θᵢ), x}}`
(`islandNext`): cases 1-3 on pp. 1210-1211 (`island_case_1`, `island_case_2`,
`island_case_3`).

* With reallocation, `x⁺(θ₀) ≤ x⁻(θₙ)`: the interval `[x⁺(θ₀), x⁻(θₙ)]` is absorbing, the least
  productive shock sends any `x ≥ x⁺(θ₀)` to `x⁺(θ₀)` and the most productive any `x ≤ x⁻(θₙ)` to
  `x⁻(θₙ)` (`island_next_mem`, `island_next_low`, `island_next_high`). The book's ergodic set
  `X` (`islandX`) is invariant (`island_X_invariant`), the kernel `Γ` (`islandGamma`) is
  stochastic on `Fin (n + 1) × X` (`island_gamma_stochastic`), and since `π > 0`, `Γ²` has a
  Doeblin column at `(θ₀, x⁺(θ₀))` (`island_gamma_doeblin`). Hence the stationary distribution
  `Ψ(θ, x; v_u)` exists and is unique (`island_stationary_unique`).
* Without reallocation, `x⁻(θₙ) < x⁺(θ₁)`: every `x ∈ [x⁻(θₙ), x⁺(θ₀)]` is a fixed labour force
  (`island_no_realloc_fixed`), each gives a stationary distribution, and these differ
  (`island_no_realloc_nonunique`): the exception in the book's uniqueness claim.
-/

namespace LS.SearchMatchingLotteries

variable {n : ℕ}

/-- Next period's labour force of a market `(θᵢ, x)` (LS, pp. 1210-1211):
`x′ = max{x⁻(θᵢ), min{x⁺(θᵢ), x}}`. -/
def islandNext (xm xp : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ := max (xm i) (min (xp i) x)

/-- LS, p. 1210, case 1: some agents leave, `x′ = x⁺(θ)` when `x ≥ x⁺(θ)`. -/
theorem island_case_1 {xm xp : ℕ → ℝ} {i : ℕ} {x : ℝ} (hmp : xm i ≤ xp i) (hx : xp i ≤ x) :
    islandNext xm xp i x = xp i := by
  simp only [islandNext]
  rw [min_eq_left hx, max_eq_right hmp]

/-- LS, p. 1211, case 2: workers arrive, `x′ = x⁻(θ)` when `x ≤ x⁻(θ)`. -/
theorem island_case_2 {xm xp : ℕ → ℝ} {i : ℕ} {x : ℝ} (hx : x ≤ xm i) :
    islandNext xm xp i x = xm i := by
  simp only [islandNext]
  exact max_eq_left ((min_le_right _ _).trans hx)

/-- LS, p. 1211, case 3: nobody moves, `x′ = x` when `x⁻(θ) ≤ x ≤ x⁺(θ)`. -/
theorem island_case_3 {xm xp : ℕ → ℝ} {i : ℕ} {x : ℝ} (h1 : xm i ≤ x) (h2 : x ≤ xp i) :
    islandNext xm xp i x = x := by
  simp only [islandNext]
  rw [min_eq_right h2, max_eq_right h1]

/-- LS, p. 1211: the interval `[x⁺(θ₀), x⁻(θₙ)]` is absorbing when the thresholds are
nondecreasing in `θ`. -/
theorem island_next_mem {xm xp : ℕ → ℝ} (hm : ∀ i : Fin (n + 1), xm i ≤ xm n)
    (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i) {x : ℝ} (hx0 : xp 0 ≤ x) (hx1 : x ≤ xm n)
    (i : Fin (n + 1)) : xp 0 ≤ islandNext xm xp i x ∧ islandNext xm xp i x ≤ xm n := by
  simp only [islandNext]
  exact ⟨le_max_of_le_right (le_min (hp i) hx0), max_le (hm i) ((min_le_right _ _).trans hx1)⟩

/-- LS, p. 1211: a market with `x ≥ x⁺(θ₀)` that draws the least advantageous shock `θ₀` has
next period's labour force `x⁺(θ₀)`. -/
theorem island_next_low {xm xp : ℕ → ℝ} (hmp : xm 0 ≤ xp 0) {x : ℝ} (hx : xp 0 ≤ x) :
    islandNext xm xp 0 x = xp 0 :=
  island_case_1 hmp hx

/-- LS, p. 1211: a market with `x ≤ x⁻(θₙ)` that draws the most advantageous shock `θₙ` has next
period's labour force `x⁻(θₙ)`. -/
theorem island_next_high {xm xp : ℕ → ℝ} {x : ℝ} (hx : x ≤ xm n) :
    islandNext xm xp n x = xm n :=
  island_case_2 hx

/-- The ergodic set of labour forces (LS, p. 1211), in the case with reallocation:
`X = {x⁻(θᵢ), x⁺(θᵢ)}ᵢ ∩ [x⁺(θ₀), x⁻(θₙ)]`. -/
noncomputable def islandX (n : ℕ) (xm xp : ℕ → ℝ) : Finset ℝ :=
  ((Finset.univ : Finset (Fin (n + 1))).image (fun i : Fin (n + 1) ↦ xm i) ∪
    (Finset.univ : Finset (Fin (n + 1))).image (fun i : Fin (n + 1) ↦ xp i)).filter
      (fun x ↦ xp 0 ≤ x ∧ x ≤ xm n)

/-- The set `X` is invariant under the labour-force dynamics (LS, p. 1211). -/
theorem island_X_invariant {xm xp : ℕ → ℝ} (hm : ∀ i : Fin (n + 1), xm i ≤ xm n)
    (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i) (hmp : ∀ i : Fin (n + 1), xm i ≤ xp i) {x : ℝ}
    (hx : x ∈ islandX n xm xp) (i : Fin (n + 1)) : islandNext xm xp i x ∈ islandX n xm xp := by
  simp only [islandX, Finset.mem_filter] at hx ⊢
  refine ⟨?_, island_next_mem hm hp hx.2.1 hx.2.2 i⟩
  rcases le_or_gt (xp i) x with h | h
  · rw [island_case_1 (hmp i) h]
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  · rcases le_or_gt x (xm i) with h' | h'
    · rw [island_case_2 h']
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    · rw [island_case_3 h'.le h.le]
      exact hx.1

/-- `x⁺(θ₀) ∈ X` in the case with reallocation. -/
theorem island_xp0_mem {xm xp : ℕ → ℝ} (hre : xp 0 ≤ xm n) : xp 0 ∈ islandX n xm xp := by
  simp only [islandX, Finset.mem_filter]
  refine ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, ?_⟩), le_rfl, hre⟩
  simp

/-- The transition kernel of a market (LS, p. 1212):
`Γ(θ′, x′ | θ, x) = π(θ, θ′) · I(x′ = next labour force of (θ, x))`, on `Fin (n + 1) × X`. -/
noncomputable def islandGamma (n : ℕ) (π : ℕ → ℕ → ℝ) (xm xp : ℕ → ℝ) :
    (Fin (n + 1) × islandX n xm xp) → (Fin (n + 1) × islandX n xm xp) → ℝ :=
  fun s t ↦ π s.1 t.1 * if (t.2 : ℝ) = islandNext xm xp s.1 s.2 then 1 else 0

/-- `Γ` is a stochastic matrix on `Fin (n + 1) × X` (LS, p. 1212). -/
theorem island_gamma_stochastic {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {xm xp : ℕ → ℝ}
    (hm : ∀ i : Fin (n + 1), xm i ≤ xm n) (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i)
    (hmp : ∀ i : Fin (n + 1), xm i ≤ xp i) : McStochastic (islandGamma n π xm xp) := by
  classical
  refine ⟨fun s t ↦ mul_nonneg (hπ0 _ _) (by split_ifs <;> norm_num), fun s ↦ ?_⟩
  simp only [islandGamma, Fintype.sum_prod_type]
  have hone : ∀ c ∈ islandX n xm xp,
      ∑ y : islandX n xm xp, (if (y : ℝ) = c then (1 : ℝ) else 0) = 1 := by
    intro c hc
    rw [Finset.sum_coe_sort (islandX n xm xp) (fun y ↦ if y = c then (1 : ℝ) else 0),
      Finset.sum_ite_eq']
    simp [hc]
  calc ∑ j : Fin (n + 1), ∑ y : islandX n xm xp,
        π s.1 j * (if (y : ℝ) = islandNext xm xp s.1 s.2 then 1 else 0)
      = ∑ j : Fin (n + 1), π s.1 j * ∑ y : islandX n xm xp,
          (if (y : ℝ) = islandNext xm xp s.1 s.2 then 1 else 0) := by
        simp_rw [Finset.mul_sum]
    _ = 1 := by
        rw [hone _ (island_X_invariant hm hp hmp s.2.2 s.1)]
        simpa using hπ1 s.1

/-- `Γ²` has a Doeblin column at `(θ₀, x⁺(θ₀))` (LS, p. 1211: every market reaches `x⁺(θ₀)`
after two draws of `θ₀`). -/
theorem island_gamma_doeblin {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j) {xm xp : ℕ → ℝ}
    (hm : ∀ i : Fin (n + 1), xm i ≤ xm n) (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i)
    (hmp : ∀ i : Fin (n + 1), xm i ≤ xp i) (hre : xp 0 ≤ xm n) {δ : ℝ}
    (hδ : ∀ i : Fin (n + 1), δ ≤ π i 0 * π 0 0) (s : Fin (n + 1) × islandX n xm xp) :
    δ ≤ mcSq (islandGamma n π xm xp) s (0, ⟨xp 0, island_xp0_mem hre⟩) := by
  classical
  set r₀ : Fin (n + 1) × islandX n xm xp :=
    (0, ⟨islandNext xm xp s.1 s.2, island_X_invariant hm hp hmp s.2.2 s.1⟩) with hr₀
  have hx : xp 0 ≤ islandNext xm xp s.1 s.2 := by
    have := s.2.2
    simp only [islandX, Finset.mem_filter] at this
    exact (island_next_mem hm hp this.2.1 this.2.2 s.1).1
  have hterm : islandGamma n π xm xp s r₀ *
      islandGamma n π xm xp r₀ (0, ⟨xp 0, island_xp0_mem hre⟩) = π s.1 0 * π 0 0 := by
    simp only [islandGamma, hr₀, ↓reduceIte, mul_one, Fin.val_zero]
    rw [island_next_low (hmp 0) hx]
    simp
  refine (hδ s.1).trans (le_of_eq_of_le hterm.symm ?_)
  exact Finset.single_le_sum (f := fun r ↦ islandGamma n π xm xp s r *
      islandGamma n π xm xp r (0, ⟨xp 0, island_xp0_mem hre⟩))
    (fun r _ ↦ mul_nonneg (mul_nonneg (hπ0 _ _) (by split_ifs <;> norm_num))
      (mul_nonneg (hπ0 _ _) (by split_ifs <;> norm_num))) (Finset.mem_univ r₀)

/-- LS, p. 1212: in the case with reallocation, `x⁺(θ₀) ≤ x⁻(θₙ)`, and with strictly positive
transition probabilities, the labour-force process has a **unique stationary distribution**
`Ψ(θ, x; v_u)` on `Fin (n + 1) × X`. -/
theorem island_stationary_unique {π : ℕ → ℕ → ℝ} (hπpos : ∀ i j, 0 < π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {xm xp : ℕ → ℝ}
    (hm : ∀ i : Fin (n + 1), xm i ≤ xm n) (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i)
    (hmp : ∀ i : Fin (n + 1), xm i ≤ xp i) (hre : xp 0 ≤ xm n) :
    ∃! Ψ, McStationary (islandGamma n π xm xp) Ψ := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1)))
    (fun i ↦ π i 0) Finset.univ_nonempty
  have hπ0 : ∀ i j, 0 ≤ π i j := fun i j ↦ (hπpos i j).le
  refine mc_twoStep_existsUnique (island_gamma_stochastic hπ0 hπ1 hm hp hmp)
    (δ := π i₀ 0 * π 0 0) (mul_pos (hπpos _ _) (hπpos _ _))
    (island_gamma_doeblin hπ0 hm hp hmp hre fun i ↦ ?_)
  exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (hπ0 _ _)

/-- LS, p. 1211: without reallocation, every labour force in `[x⁻(θₙ), x⁺(θ₀)]` stays put. -/
theorem island_no_realloc_fixed {xm xp : ℕ → ℝ} (hm : ∀ i : Fin (n + 1), xm i ≤ xm n)
    (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i) {x : ℝ} (hx0 : xm n ≤ x) (hx1 : x ≤ xp 0)
    (i : Fin (n + 1)) : islandNext xm xp i x = x :=
  island_case_3 ((hm i).trans hx0) (hx1.trans (hp i))

/-- LS, p. 1212, the exception "when the stationary equilibrium involves no reallocation of
labor": if `x⁻(θₙ) < x⁺(θ₀)`, the shock chain `π` has a stationary distribution `ρ`, and for every
`x ∈ [x⁻(θₙ), x⁺(θ₀)]` the distribution `ρ ⊗ δₓ` is stationary for `Γ`; two such are distinct,
so the stationary distribution is not unique. -/
theorem island_no_realloc_nonunique {π : ℕ → ℕ → ℝ} (hπpos : ∀ i j, 0 < π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {xm xp : ℕ → ℝ}
    (hm : ∀ i : Fin (n + 1), xm i ≤ xm n) (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i)
    (hno : xm n < xp 0) :
    ∃ ρ : Fin (n + 1) → ℝ, McStationary (fun i j : Fin (n + 1) ↦ π i j) ρ ∧
      (∀ x, xm n ≤ x → x ≤ xp 0 → ∀ (j : Fin (n + 1)) (y : ℝ),
        ∑ i : Fin (n + 1), ρ i * (π i j * if y = islandNext xm xp i x then 1 else 0) =
          ρ j * if y = x then 1 else 0) ∧
      (fun p : Fin (n + 1) × ℝ ↦ ρ p.1 * if p.2 = xm n then (1 : ℝ) else 0) ≠
        (fun p : Fin (n + 1) × ℝ ↦ ρ p.1 * if p.2 = xp 0 then (1 : ℝ) else 0) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1)))
    (fun i ↦ π i 0) Finset.univ_nonempty
  obtain ⟨ρ, hρ, -⟩ := mc_doeblin_existsUnique (Q := fun i j : Fin (n + 1) ↦ π i j)
    ⟨fun i j ↦ (hπpos i j).le, hπ1⟩ (t₀ := 0) (hπpos i₀ 0)
    (fun i ↦ by simpa using hi₀ i (Finset.mem_univ i))
  refine ⟨ρ, hρ, fun x hx0 hx1 j y ↦ ?_, fun h ↦ ?_⟩
  · simp_rw [island_no_realloc_fixed hm hp hx0 hx1, ← mul_assoc, ← Finset.sum_mul]
    have := congrFun hρ.2.2 j
    simp only [mcPush] at this
    rw [this]
  · obtain ⟨j, hj⟩ : ∃ j, ρ j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := hρ.2.1
      simp [hcon] at this
    have := congrFun h (j, xm n)
    simp only [↓reduceIte, mul_one, hno.ne, mul_zero] at this
    exact hj this

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Diamond–Mortensen–Pissarides matching model

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.3, pp. 1213-1220.

Discrete time, `β = 1/(1 + r)`, vacancy cost `c`, output `y`, leisure `z`, separation rate `s`,
worker bargaining weight `φ ∈ [0, 1)`, and the Cobb–Douglas matching function
`M(u, v) = Auᵅv¹⁻ᵅ` with `q(θ) = M(u, v)/v = Aθ^{−α}` (`cdM`, `cdq`).

* (29.3.1): `q(v/u) = M/v`, `∂M/∂u · u/M = α`, `−q′θ/q = α` (`eq_29_3_1`; the `u`-derivative
  is AKMM's `hosios_cd_partials`).
* §29.3.1: the steady state (29.3.2), free entry (29.3.5)-(29.3.6), the Nash bargain
  (29.3.9)-(29.3.10) with uniqueness (`nash_le`, `nash_eq_iff`, `eq_29_3_10`), the wage
  equations (29.3.11)-(29.3.13) and the tightness equation (29.3.14) (`eq_29_3_2` … `eq_29_3_14`).
  With Cobb–Douglas matching (29.3.14) has exactly one solution `θ > 0` whenever `y > z`
  (`mp_cd_existsUnique`), strictly decreasing in `φ` and strictly increasing in `y`
  (`mp_theta_anti_phi`, `mp_theta_mono_y`).
* §29.3.2: the derivatives of the planner's Lagrangian (29.3.17)-(29.3.18), the stationary
  condition (29.3.19), **Hosios**: equilibrium = optimum iff `φ = α`; `φ > α` gives too few
  vacancies and `φ < α` too many (`mp_hosios`, `mp_hosios_cd`). The two slopes of p. 1217
  (`mp_slope_indiff`, `mp_slope_eq`), the tangency condition (29.3.20) and `φ = α` from it
  (`eq_29_3_20`, `mp_tangency_hosios`).
* §29.3.3: the intermediary's break-even payment (29.3.21), `w̃` and `ỹ − w̃ = φε > 0`
  (`eq_29_3_21`, `mp_wtilde`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

/-- The Cobb–Douglas matching function `M(u, v) = Auᵅv¹⁻ᵅ` (LS, (29.3.1), p. 1214). -/
noncomputable def cdM (A α u v : ℝ) : ℝ := A * u ^ α * v ^ (1 - α)

/-- The vacancy-filling probability `q(θ) = Aθ^{−α}` of the Cobb–Douglas matching function. -/
noncomputable def cdq (A α θ : ℝ) : ℝ := A * θ ^ (-α)

/-- LS, (29.3.1), p. 1214: with `M(u, v) = Auᵅv¹⁻ᵅ`, `q(v/u) = M(u, v)/v`, the elasticity of `M`
with respect to `u` is `α` and `−q′(θ)θ/q(θ) = α`. -/
theorem eq_29_3_1 {A α u v θ : ℝ} (hA : 0 < A) (hu : 0 < u) (hv : 0 < v) (hθ : 0 < θ) :
    cdM A α u v / v = cdq A α (v / u) ∧
    HasDerivAt (fun x ↦ cdM A α x v) (A * (α * u ^ (α - 1) * v ^ (1 - α))) u ∧
    A * (α * u ^ (α - 1) * v ^ (1 - α)) * u / cdM A α u v = α ∧
    HasDerivAt (cdq A α) (A * (-α * θ ^ (-α - 1))) θ ∧
    -(A * (-α * θ ^ (-α - 1))) * θ / cdq A α θ = α := by
  have pu := Real.rpow_pos_of_pos hu α
  have pv := Real.rpow_pos_of_pos hv α
  have pθ := Real.rpow_pos_of_pos hθ α
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [cdM, cdq]
    rw [Real.div_rpow hv.le hu.le, Real.rpow_neg hv.le, Real.rpow_neg hu.le,
      Real.rpow_sub hv, Real.rpow_one]
    field_simp
  · have h := (AKMM.FrictionalLaborMarkets.hosios_cd_partials (η := α) hu hv).1.const_mul A
    simpa only [cdM, mul_assoc] using h
  · simp only [cdM]
    rw [Real.rpow_sub_one hu.ne']
    field_simp
  · exact (Real.hasDerivAt_rpow_const (Or.inl hθ.ne')).const_mul A
  · simp only [cdq]
    rw [Real.rpow_sub_one hθ.ne', Real.rpow_neg hθ.le]
    field_simp

/-- LS, (29.3.2), p. 1214: inflows equal outflows, `s(1 − u) = θq(θ)u`, iff
`u = s/(s + θq(θ))`. -/
theorem eq_29_3_2 {s f u : ℝ} (hd : 0 < s + f) : s * (1 - u) = f * u ↔ u = s / (s + f) := by
  rw [eq_div_iff hd.ne']
  constructor <;> intro h <;> linarith

/-- LS, (29.3.5), p. 1215: with zero profits `V = 0`, (29.3.4) gives `J = c/(βq(θ))`. -/
theorem eq_29_3_5 {β c q J : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (h4 : (0 : ℝ) = -c + β * (q * J + (1 - q) * 0)) : J = c / (β * q) := by
  rw [eq_div_iff (by positivity)]
  linarith

/-- LS, (29.3.6), p. 1215: substituting `J = c/(βq)` into (29.3.3) with `V = 0` and
`β = 1/(1 + r)`: `w = y − (r + s)c/q(θ)`. -/
theorem eq_29_3_6 {r s y w c q J : ℝ} (hr : 0 < 1 + r) (hq : 0 < q)
    (h3 : J = y - w + 1 / (1 + r) * (s * 0 + (1 - s) * J)) (h5 : J = c / (1 / (1 + r) * q)) :
    w = y - (r + s) / q * c := by
  rw [h5] at h3
  have hr' := hr.ne'
  field_simp at h3
  have key : c * (r + s) = q * (y - w) := mul_left_cancel₀ hr' (by linear_combination h3)
  have : (r + s) / q * c = y - w := by
    rw [div_mul_eq_mul_div, div_eq_iff hq.ne']; linarith
  linarith

/-- LS, (29.3.9), p. 1215: the Nash product is maximised by the split `(φS, (1 − φ)S)`:
`x^φ(S − x)^{1−φ} ≤ (φS)^φ((1 − φ)S)^{1−φ}` for `0 ≤ x ≤ S` (weighted AM–GM). -/
theorem nash_le {φ S x : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hS : 0 < S) (hx0 : 0 ≤ x)
    (hxS : x ≤ S) : x ^ φ * (S - x) ^ (1 - φ) ≤ (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) := by
  have ha : 0 < φ * S := by positivity
  have hb : 0 < (1 - φ) * S := by nlinarith
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have hxa : φ * S * (x / (φ * S)) = x := by field_simp
  have hyb : (1 - φ) * S * ((S - x) / ((1 - φ) * S)) = S - x := by field_simp
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hφ0.le (by linarith : 0 ≤ 1 - φ)
    (div_nonneg hx0 ha.le) (div_nonneg (by linarith : 0 ≤ S - x) hb.le) (by ring)
  have hsum : φ * (x / (φ * S)) + (1 - φ) * ((S - x) / ((1 - φ) * S)) = 1 := by
    field_simp; ring
  rw [hsum] at hamgm
  calc x ^ φ * (S - x) ^ (1 - φ)
      = (φ * S * (x / (φ * S))) ^ φ * ((1 - φ) * S * ((S - x) / ((1 - φ) * S))) ^ (1 - φ) := by
        rw [hxa, hyb]
    _ = (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) *
          ((x / (φ * S)) ^ φ * ((S - x) / ((1 - φ) * S)) ^ (1 - φ)) := by
        rw [Real.mul_rpow ha.le (div_nonneg hx0 ha.le),
          Real.mul_rpow hb.le (div_nonneg (by linarith : 0 ≤ S - x) hb.le)]
        ring
    _ ≤ (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) * 1 :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = _ := mul_one _

/-- LS, (29.3.10), p. 1215: the maximiser of the Nash product is unique: equality in `nash_le`
holds only at `x = φS`. -/
theorem nash_eq_iff {φ S x : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hS : 0 < S) (hx0 : 0 ≤ x)
    (hxS : x ≤ S) :
    x ^ φ * (S - x) ^ (1 - φ) = (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) ↔ x = φ * S := by
  have ha : 0 < φ * S := by positivity
  have hb : 0 < (1 - φ) * S := by nlinarith
  have h1φ : (1 - φ) ≠ 0 := by linarith
  constructor
  · intro h
    set a := x / (φ * S) with ha'
    set b := (S - x) / ((1 - φ) * S) with hb'
    have hxa : φ * S * a = x := by rw [ha']; field_simp
    have hyb : (1 - φ) * S * b = S - x := by rw [hb']; field_simp
    have hsum : φ * a + (1 - φ) * b = 1 := by rw [ha', hb']; field_simp; ring
    have h' : (φ * S * a) ^ φ * ((1 - φ) * S * b) ^ (1 - φ) =
        (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) := by rw [hxa, hyb]; exact h
    rw [Real.mul_rpow ha.le (div_nonneg hx0 ha.le),
      Real.mul_rpow hb.le (div_nonneg (by linarith : 0 ≤ S - x) hb.le)] at h'
    have hpa := Real.rpow_pos_of_pos ha φ
    have hpb := Real.rpow_pos_of_pos hb (1 - φ)
    have h1 : a ^ φ * b ^ (1 - φ) = 1 := by
      have : (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) * (a ^ φ * b ^ (1 - φ)) =
          (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) * 1 := by linear_combination h'
      exact mul_left_cancel₀ (by positivity) this
    have ha0 : 0 ≤ a := div_nonneg hx0 ha.le
    have hb0 : 0 ≤ b := div_nonneg (by linarith) hb.le
    have h1φ' : 0 < 1 - φ := by linarith
    have heq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos (Finset.univ : Finset (Fin 2))
      ![φ, 1 - φ] ![a, b] (by intro i _; fin_cases i; exacts [hφ0, h1φ'])
      (by simp) (by intro i _; fin_cases i; exacts [ha0, hb0])).1
      (by simp [Fin.prod_univ_two, Fin.sum_univ_two, h1, hsum])
    have hab : a = b := by simpa using heq 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    have : a = 1 := by rw [← hab] at hsum; linarith
    rw [← hxa, this, mul_one]
  · rintro rfl
    congr 2
    ring

/-- LS, (29.3.10), p. 1215: subject to `S = (E − U) + J` with `E − U, J ≥ 0`, the Nash product
`(E − U)^φJ^{1−φ}` is maximised exactly at `E − U = φS`, `J = (1 − φ)S`. -/
theorem eq_29_3_10 {φ S : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hS : 0 < S) :
    (∀ eu j, 0 ≤ eu → 0 ≤ j → eu + j = S →
      eu ^ φ * j ^ (1 - φ) ≤ (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ)) ∧
    (∀ eu j, 0 ≤ eu → 0 ≤ j → eu + j = S →
      eu ^ φ * j ^ (1 - φ) = (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) →
        eu = φ * S ∧ j = (1 - φ) * S) := by
  refine ⟨fun eu j h0 hj hs ↦ ?_, fun eu j h0 hj hs heq ↦ ?_⟩
  · have : j = S - eu := by linarith
    rw [this]
    exact nash_le hφ0 hφ1 hS h0 (by linarith)
  · have hj' : j = S - eu := by linarith
    rw [hj'] at heq
    have := (nash_eq_iff hφ0 hφ1 hS h0 (by linarith)).1 heq
    exact ⟨this, by rw [hj', this]; ring⟩

/-- LS, (29.3.11), p. 1215: from (29.3.3) with `V = 0`, (29.3.7) and the split (29.3.10),
`w = rU/(1 + r) + φ(y − rU/(1 + r))`. -/
theorem eq_29_3_11 {r s φ y w U E J S : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s)
    (h3 : J = y - w + 1 / (1 + r) * (s * 0 + (1 - s) * J))
    (h7 : E = w + 1 / (1 + r) * (s * U + (1 - s) * E))
    (h10a : E - U = φ * S) (h10b : J = (1 - φ) * S) :
    w = r / (1 + r) * U + φ * (y - r / (1 + r) * U) := by
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hk : (0 : ℝ) < r + s := by linarith
  have hE : (E - U) * (r + s) = (1 + r) * w - r * U := by
    field_simp at h7; linear_combination h7
  have hJ : J * (r + s) = (1 + r) * (y - w) := by
    field_simp at h3; linear_combination h3
  have hsplit : (1 - φ) * (E - U) = φ * J := by rw [h10a, h10b]; ring
  have : (1 - φ) * ((1 + r) * w - r * U) = φ * ((1 + r) * (y - w)) := by
    rw [← hE, ← hJ]; linear_combination (r + s) * hsplit
  field_simp
  linear_combination this

/-- LS, (29.3.12), p. 1216: from (29.3.8), the split (29.3.10) and (29.3.5),
`rU/(1 + r) = z + φθc/(1 − φ)`. -/
theorem eq_29_3_12 {r φ z c θ q U E J S : ℝ} (hr : 0 < 1 + r) (hφ1 : φ < 1) (hq : 0 < q)
    (h8 : U = z + 1 / (1 + r) * (θ * q * E + (1 - θ * q) * U))
    (h10a : E - U = φ * S) (h10b : J = (1 - φ) * S) (h5 : J = c / (1 / (1 + r) * q)) :
    r / (1 + r) * U = z + φ * θ * c / (1 - φ) := by
  have h1φ : 0 < 1 - φ := by linarith
  have h1φ' : (1 - φ) ≠ 0 := by linarith
  have hr' := hr.ne'
  have hEU : E - U = φ / (1 - φ) * (c * (1 + r) / q) := by
    rw [h10a, show S = J / (1 - φ) by rw [h10b]; field_simp, h5]
    field_simp
  have h8' : r * U = (1 + r) * z + θ * q * (E - U) := by
    have := h8
    field_simp at this
    linear_combination this
  have key : r * U = (1 + r) * (z + φ * θ * c / (1 - φ)) := by
    rw [h8', hEU]; field_simp
  rw [div_mul_eq_mul_div, key]
  field_simp

/-- LS, (29.3.13), p. 1216: substituting (29.3.12) into (29.3.11), `w = z + φ(y − z + θc)`. -/
theorem eq_29_3_13 {φ y z c θ w a : ℝ} (hφ1 : φ < 1) (h11 : w = a + φ * (y - a))
    (h12 : a = z + φ * θ * c / (1 - φ)) : w = z + φ * (y - z + θ * c) := by
  have : (1 - φ) ≠ 0 := by linarith
  rw [h11, h12]
  field_simp
  ring

/-- LS, (29.3.14), p. 1216: the two wage equations (29.3.6) and (29.3.13) hold together iff
`y − z = (r + s + φθq(θ))c/((1 − φ)q(θ))` (given (29.3.13)). -/
theorem eq_29_3_14 {r s φ y z c θ q w : ℝ} (hφ1 : φ < 1) (hq : 0 < q)
    (h13 : w = z + φ * (y - z + θ * c)) :
    w = y - (r + s) / q * c ↔ y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q) := by
  have : (1 - φ) ≠ 0 := by linarith
  rw [h13, eq_div_iff (by positivity)]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- The Cobb–Douglas right side of (29.3.14):
`(r + s + φθq(θ))c/((1 − φ)q(θ)) = c/(1 − φ) · ((r + s)θᵅ/A + φθ)`. -/
theorem mp_cd_rhs {A α r s φ c θ : ℝ} (hA : 0 < A) (hφ1 : φ < 1) (hθ : 0 < θ) :
    (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ) =
      c / (1 - φ) * ((r + s) / A * θ ^ α + φ * θ) := by
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have hp := Real.rpow_pos_of_pos hθ α
  simp only [cdq]
  rw [Real.rpow_neg hθ.le]
  field_simp

/-- The map `θ ↦ c/(1 − φ)((r + s)θᵅ/A + φθ)` is strictly increasing on `θ ≥ 0`. -/
theorem mp_cd_strictMono {A α r s φ c : ℝ} (hA : 0 < A) (hα : 0 < α) (hrs : 0 < r + s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) :
    StrictMonoOn (fun θ ↦ c / (1 - φ) * ((r + s) / A * θ ^ α + φ * θ)) (Set.Ici 0) := by
  intro x hx y _ hxy
  have h1 : x ^ α < y ^ α := Real.rpow_lt_rpow hx hxy hα
  have h1φ : 0 < c / (1 - φ) := div_pos hc (by linarith)
  have h2 : 0 < (r + s) / A := div_pos hrs hA
  have h3 : φ * x ≤ φ * y := mul_le_mul_of_nonneg_left hxy.le hφ0
  have := mul_lt_mul_of_pos_left h1 h2
  exact mul_lt_mul_of_pos_left (by linarith) h1φ

/-- LS, (29.3.14), p. 1216, with Cobb–Douglas matching: if `y > z` there is **exactly one**
equilibrium tightness `θ > 0`. -/
theorem mp_cd_existsUnique {A α r s φ c y z : ℝ} (hA : 0 < A) (hα : 0 < α) (hrs : 0 < r + s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) (hyz : z < y) :
    ∃! θ, 0 < θ ∧ y - z = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ) := by
  set G : ℝ → ℝ := fun θ ↦ c / (1 - φ) * ((r + s) / A * θ ^ α + φ * θ) with hG
  have hmono := mp_cd_strictMono hA hα hrs hφ0 hφ1 hc
  have hG0 : G 0 = 0 := by simp [hG, Real.zero_rpow hα.ne']
  set K := (y - z) * (1 - φ) * A / (c * (r + s)) with hK
  have hK0 : 0 < K := by
    have : 0 < 1 - φ := by linarith
    have : 0 < y - z := by linarith
    positivity
  set T := K ^ α⁻¹ with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hK0 _
  have hTα : T ^ α = K := Real.rpow_inv_rpow hK0.le hα.ne'
  have hGT : y - z ≤ G T := by
    have h1φ : 0 < 1 - φ := by linarith
    simp only [hG, hTα, hK]
    have : c / (1 - φ) * ((r + s) / A * ((y - z) * (1 - φ) * A / (c * (r + s)))) = y - z := by
      field_simp
    have h2 : 0 ≤ c / (1 - φ) * (φ * T) := by positivity
    nlinarith
  have hcont : ContinuousOn G (Set.Icc 0 T) :=
    (continuous_const.mul ((continuous_const.mul (Real.continuous_rpow_const hα.le)).add
      (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨θ, hθI, hθ⟩ := intermediate_value_Icc hT0.le hcont ⟨by rw [hG0]; linarith, hGT⟩
  have hθ0 : 0 < θ := by
    rcases eq_or_lt_of_le hθI.1 with h | h
    · rw [← h, hG0] at hθ; linarith
    · exact h
  refine ⟨θ, ⟨hθ0, by rw [mp_cd_rhs hA hφ1 hθ0]; exact hθ.symm⟩, fun θ' ⟨hθ', h'⟩ ↦ ?_⟩
  rw [mp_cd_rhs hA hφ1 hθ'] at h'
  exact hmono.injOn (Set.mem_Ici.2 hθ'.le) (Set.mem_Ici.2 hθ0.le) (h'.symm.trans hθ.symm)

/-- LS, p. 1217: for fixed `θ > 0`, the right side of (29.3.14) is strictly increasing in `φ`. -/
theorem mp_rhs_strictMono_phi {r s c θ q φ φ' : ℝ} (hrs : 0 < r + s) (hc : 0 < c)
    (hθ : 0 < θ) (hq : 0 < q) (hφφ' : φ < φ') (hφ'1 : φ' < 1) :
    (r + s + φ * θ * q) * c / ((1 - φ) * q) < (r + s + φ' * θ * q) * c / ((1 - φ') * q) := by
  have h1 : 0 < 1 - φ := by linarith
  have h2 : 0 < 1 - φ' := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (φ' - φ) * (r + s + θ * q) * c * q := by
    have : 0 < φ' - φ := by linarith
    positivity
  nlinarith

/-- LS, p. 1217: with Cobb–Douglas matching the equilibrium tightness is **strictly decreasing
in the bargaining weight `φ`**. -/
theorem mp_theta_anti_phi {A α r s c y z φ φ' θ θ' : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hrs : 0 < r + s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφφ' : φ < φ') (hφ'1 : φ' < 1)
    (hθ : 0 < θ) (hθ' : 0 < θ')
    (h : y - z = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (h' : y - z = (r + s + φ' * θ' * cdq A α θ') * c / ((1 - φ') * cdq A α θ')) : θ' < θ := by
  by_contra hcon
  have hle : θ ≤ θ' := not_lt.1 hcon
  have hq : 0 < cdq A α θ := mul_pos hA (Real.rpow_pos_of_pos hθ _)
  have h1 := mp_rhs_strictMono_phi hrs hc hθ hq hφφ' hφ'1
  have hmono := (mp_cd_strictMono hA hα hrs (hφ0.trans hφφ'.le) hφ'1 hc).monotoneOn
    (Set.mem_Ici.2 hθ.le) (Set.mem_Ici.2 hθ'.le) hle
  rw [mp_cd_rhs hA hφ'1 hθ] at h1
  rw [mp_cd_rhs hA hφ'1 hθ'] at h'
  linarith

/-- Exercise 29.8(d) and p. 1216: with Cobb–Douglas matching the equilibrium tightness is
**strictly increasing in productivity `y`**. -/
theorem mp_theta_mono_y {A α r s c z φ y y' θ θ' : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hrs : 0 < r + s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hθ : 0 < θ) (hθ' : 0 < θ')
    (hyy' : y < y') (h : y - z = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (h' : y' - z = (r + s + φ * θ' * cdq A α θ') * c / ((1 - φ) * cdq A α θ')) : θ < θ' := by
  rw [mp_cd_rhs hA hφ1 hθ] at h
  rw [mp_cd_rhs hA hφ1 hθ'] at h'
  by_contra hcon
  have := (mp_cd_strictMono hA hα hrs hφ0 hφ1 hc).monotoneOn (Set.mem_Ici.2 hθ'.le)
    (Set.mem_Ici.2 hθ.le) (not_lt.1 hcon)
  linarith

/-- LS, (29.3.16)-(29.3.17), p. 1217: the derivative of the period-`t` Lagrangian term
`βᵗ[yn + z(1 − n) − cv] + λ[(1 − s)n + q(v/(1 − n))v − n′]` with respect to `v` is
`−βᵗc + λ[q′(θ)θ + q(θ)]`, `θ = v/(1 − n)`. -/
theorem eq_29_3_17 {q : ℝ → ℝ} {q' β y z c s lam n n' v : ℝ} (t : ℕ) (hn : n ≠ 1)
    (hq : HasDerivAt q q' (v / (1 - n))) :
    HasDerivAt (fun x ↦ β ^ t * (y * n + z * (1 - n) - c * x) +
        lam * ((1 - s) * n + q (x / (1 - n)) * x - n'))
      (-β ^ t * c + lam * (q' * (v / (1 - n)) + q (v / (1 - n)))) v := by
  have h1n : (1 - n) ≠ 0 := sub_ne_zero.2 (Ne.symm hn)
  have hθ : HasDerivAt (fun x ↦ x / (1 - n)) (1 / (1 - n)) v := (hasDerivAt_id' v).div_const _
  have hprod := (hq.comp v hθ).mul (hasDerivAt_id' v)
  have h1 : HasDerivAt (fun x ↦ β ^ t * (y * n + z * (1 - n) - c * x)) (β ^ t * -(c * 1)) v :=
    (((hasDerivAt_id' v).const_mul c).const_sub (y * n + z * (1 - n))).const_mul (β ^ t)
  have h2 := ((hprod.const_add ((1 - s) * n)).sub_const n').const_mul lam
  refine (h1.add h2).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp

/-- LS, (29.3.18), p. 1217: the derivative with respect to `n_{t+1}` of the terms of the
Lagrangian containing it, `−λ_t n + βᵗ⁺¹[yn + z(1 − n) − cv′] + λ_{t+1}[(1 − s)n +
q(v′/(1 − n))v′ − n″]`, is `−λ_t + βᵗ⁺¹(y − z) + λ_{t+1}[(1 − s) + q′(θ′)θ′²]`,
`θ′ = v′/(1 − n)`. -/
theorem eq_29_3_18 {q : ℝ → ℝ} {q' β y z c s lam lam' n v' n'' : ℝ} (t : ℕ) (hn : n ≠ 1)
    (hq : HasDerivAt q q' (v' / (1 - n))) :
    HasDerivAt (fun m ↦ -lam * m + β ^ (t + 1) * (y * m + z * (1 - m) - c * v') +
        lam' * ((1 - s) * m + q (v' / (1 - m)) * v' - n''))
      (-lam + β ^ (t + 1) * (y - z) + lam' * ((1 - s) + q' * (v' / (1 - n)) ^ 2)) n := by
  have h1n : (1 - n) ≠ 0 := sub_ne_zero.2 (Ne.symm hn)
  have hθ : HasDerivAt (fun m ↦ v' / (1 - m)) (v' / (1 - n) ^ 2) n := by
    have := ((hasDerivAt_id n).const_sub 1).inv h1n
    convert this.const_mul v' using 1
    · funext m; simp [div_eq_mul_inv]
    · simp only [id]; field_simp
  have hqc := (hq.comp n hθ).mul_const v'
  have h1 : HasDerivAt (fun m ↦ -lam * m) (-lam * 1) n := (hasDerivAt_id' n).const_mul (-lam)
  have h2 : HasDerivAt (fun m ↦ β ^ (t + 1) * (y * m + z * (1 - m) - c * v'))
      (β ^ (t + 1) * (y * 1 + z * -1)) n :=
    ((((hasDerivAt_id' n).const_mul y).add (((hasDerivAt_id' n).const_sub 1).const_mul
      z)).sub_const (c * v')).const_mul (β ^ (t + 1))
  have h3 : HasDerivAt (fun m ↦ lam' * ((1 - s) * m + q (v' / (1 - m)) * v' - n''))
      (lam' * ((1 - s) * 1 + q' * (v' / (1 - n) ^ 2) * v')) n :=
    ((((hasDerivAt_id' n).const_mul (1 - s)).add hqc).sub_const n'').const_mul lam'
  refine ((h1.add h2).add h3).congr_deriv ?_
  field_simp
  ring

/-- LS, (29.3.19), p. 1217: at a stationary solution, `λ_t = βᵗλ`, the first-order conditions
(29.3.17)-(29.3.18) with `q′(θ)θ = −αq(θ)` and `β = 1/(1 + r)` give
`y − z = (r + s + αθq(θ))c/((1 − α)q(θ))`. -/
theorem eq_29_3_19 {r s α y z c θ q q' lam : ℝ} (t : ℕ) (hr : 0 < 1 + r) (hα1 : α < 1)
    (hq : 0 < q) (hel : q' * θ = -α * q)
    (h17 : -(1 / (1 + r)) ^ t * c + (1 / (1 + r)) ^ t * lam * (q' * θ + q) = 0)
    (h18 : -((1 / (1 + r)) ^ t * lam) + (1 / (1 + r)) ^ (t + 1) * (y - z) +
      (1 / (1 + r)) ^ (t + 1) * lam * ((1 - s) + q' * θ ^ 2) = 0) :
    y - z = (r + s + α * θ * q) * c / ((1 - α) * q) := by
  have hb : 0 < (1 / (1 + r)) ^ t := by positivity
  set B := (1 / (1 + r)) ^ t with hB
  have hβr : 1 / (1 + r) * (1 + r) = 1 := by field_simp
  have h17' : lam * (1 - α) * q - c = 0 := by
    have : B * (lam * (1 - α) * q - c) = 0 := by linear_combination h17 - B * lam * hel
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  have h18' : -(1 + r) * lam + (y - z) + lam * ((1 - s) - α * θ * q) = 0 := by
    rw [pow_succ] at h18
    have : B * (1 / (1 + r)) * (-(1 + r) * lam + (y - z) + lam * ((1 - s) - α * θ * q)) = 0 := by
      linear_combination h18 - B * (1 / (1 + r)) * lam * θ * hel - B * lam * hβr
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact h
  have h1α : 0 < 1 - α := by linarith
  rw [eq_div_iff (by positivity)]
  linear_combination (1 - α) * q * h18' + (r + s + α * θ * q) * h17'

/-- LS, p. 1217, **Hosios**: if `θ` solves both the equilibrium condition (29.3.14) and the
planner's condition (29.3.19), then `φ = α`. -/
theorem mp_hosios {r s c θ q φ α y z : ℝ} (hrs : 0 < r + s) (hc : 0 < c) (hθ : 0 < θ)
    (hq : 0 < q) (hφ1 : φ < 1) (hα1 : α < 1)
    (he : y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q))
    (hp : y - z = (r + s + α * θ * q) * c / ((1 - α) * q)) : φ = α := by
  rcases lt_trichotomy φ α with h | h | h
  · have := mp_rhs_strictMono_phi hrs hc hθ hq h hα1; linarith
  · exact h
  · have := mp_rhs_strictMono_phi hrs hc hθ hq h hφ1; linarith

/-- LS, p. 1217, **Hosios with Cobb–Douglas matching**: let `θₑ` solve (29.3.14) and `θₚ` solve
(29.3.19). Then `θₑ = θₚ` iff `φ = α`; if `φ > α` the equilibrium has too few vacancies
(`θₑ < θₚ`), and if `φ < α` too many (`θₑ > θₚ`). -/
theorem mp_hosios_cd {A α r s c y z φ θe θp : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hrs : 0 < r + s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (he0 : 0 < θe) (hp0 : 0 < θp)
    (he : y - z = (r + s + φ * θe * cdq A α θe) * c / ((1 - φ) * cdq A α θe))
    (hp : y - z = (r + s + α * θp * cdq A α θp) * c / ((1 - α) * cdq A α θp)) :
    (θe = θp ↔ φ = α) ∧ (α < φ → θe < θp) ∧ (φ < α → θp < θe) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at he
    exact mp_hosios hrs hc hp0 (mul_pos hA (Real.rpow_pos_of_pos hp0 _)) hφ1 hα1 he hp
  · subst h
    obtain ⟨θ, -, huniq⟩ := mp_cd_existsUnique (y := y) (z := z) hA hα0 hrs hφ0 hφ1 hc (by
      have := mp_cd_rhs (r := r) (s := s) (c := c) hA hφ1 he0 (α := φ)
      have : 0 < c / (1 - φ) * ((r + s) / A * θe ^ φ + φ * θe) := by
        have : 0 < 1 - φ := by linarith
        positivity
      linarith)
    rw [huniq θe ⟨he0, he⟩, huniq θp ⟨hp0, hp⟩]
  · exact mp_theta_anti_phi hA hα0 hrs hc hα0.le h hφ1 hp0 he0 hp he
  · exact mp_theta_anti_phi hA hα0 hrs hc hφ0 h hα1 he0 hp0 he hp

/-- LS, p. 1217: the indifference curves of (29.3.12) in `(φ, θ)` space: on
`z + φθc/(1 − φ) = K`, `θ(φ) = (K − z)(1 − φ)/(φc)` and `∂θ/∂φ = −θ/(φ(1 − φ))`. -/
theorem mp_slope_indiff {K z c φ : ℝ} (hc : c ≠ 0) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    (∀ ψ, 0 < ψ → ψ < 1 →
      z + ψ * ((K - z) * (1 - ψ) / (ψ * c)) * c / (1 - ψ) = K) ∧
    HasDerivAt (fun ψ ↦ (K - z) * (1 - ψ) / (ψ * c))
      (-((K - z) * (1 - φ) / (φ * c)) / (φ * (1 - φ))) φ := by
  refine ⟨fun ψ h0 h1 ↦ ?_, ?_⟩
  · have : (1 - ψ) ≠ 0 := by linarith
    field_simp
    ring
  · have h1 : (1 - φ) ≠ 0 := by linarith
    have hn : HasDerivAt (fun ψ ↦ (K - z) * (1 - ψ)) ((K - z) * -1) φ :=
      ((hasDerivAt_id' φ).const_sub 1).const_mul (K - z)
    have hd : HasDerivAt (fun ψ ↦ ψ * c) (1 * c) φ := (hasDerivAt_id' φ).mul_const c
    refine (hn.div hd (mul_ne_zero hφ0.ne' hc)).congr_deriv ?_
    field_simp
    ring

/-- LS, p. 1217: the slope of the equilibrium locus (29.3.14) in `(φ, θ)` space by the implicit
function rule: if `θ(φ)` is differentiable and `(r + s)c/q(θ(φ)) + φθ(φ)c − (1 − φ)(y − z) = 0`
near `φ`, then `θ′(φ) = −(y − z + θc)/([φ − (r + s)q′(θ)q(θ)⁻²]c)`. -/
theorem mp_slope_eq {q θf : ℝ → ℝ} {q' θ' r s c y z φ : ℝ}
    (hθ : HasDerivAt θf θ' φ) (hq : HasDerivAt q q' (θf φ)) (hq0 : q (θf φ) ≠ 0)
    (hloc : ∀ᶠ ψ in 𝓝 φ, (r + s) * c / q (θf ψ) + ψ * θf ψ * c - (1 - ψ) * (y - z) = 0)
    (hden : (φ - (r + s) * q' / q (θf φ) ^ 2) * c ≠ 0) :
    θ' = -(y - z + θf φ * c) / ((φ - (r + s) * q' / q (θf φ) ^ 2) * c) := by
  have hcomp : HasDerivAt (fun ψ ↦ (r + s) * c / q (θf ψ) + ψ * θf ψ * c - (1 - ψ) * (y - z))
      ((r + s) * c * (-(q' * θ') / q (θf φ) ^ 2) + (1 * θf φ + φ * θ') * c - (-1) * (y - z))
      φ := by
    have h1 := ((hq.comp φ hθ).inv hq0).const_mul ((r + s) * c)
    have h2 := ((hasDerivAt_id φ).mul hθ).mul_const c
    have h3 := ((hasDerivAt_id φ).const_sub 1).mul_const (y - z)
    convert (h1.add h2).sub h3 using 1
    · funext ψ; simp [div_eq_mul_inv]
    · simp
  have hzero : HasDerivAt (fun ψ ↦ (r + s) * c / q (θf ψ) + ψ * θf ψ * c - (1 - ψ) * (y - z))
      0 φ := (hasDerivAt_const φ (0 : ℝ)).congr_of_eventuallyEq hloc
  have heq := hcomp.unique hzero
  rw [eq_div_iff hden]
  field_simp at heq ⊢
  linear_combination heq

/-- LS, (29.3.20), p. 1218: at a tangency of the two slopes, with `q′(θ) = −αq(θ)/θ`,
`y − z = ((r + s)α/φ + φθq(θ))c/((1 − φ)q(θ))`. -/
theorem eq_29_3_20 {r s c θ q φ α y z : ℝ} (hrs : 0 ≤ r + s) (hc : 0 < c) (hθ : 0 < θ)
    (hq : 0 < q) (hα : 0 ≤ α) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hslope : -θ / (φ * (1 - φ)) =
      -(y - z + θ * c) / ((φ - (r + s) * (-α * q / θ) / q ^ 2) * c)) :
    y - z = ((r + s) * α / φ + φ * θ * q) * c / ((1 - φ) * q) := by
  have h1φ : 0 < 1 - φ := by linarith
  have hD : φ - (r + s) * (-α * q / θ) / q ^ 2 = φ + (r + s) * α / (θ * q) := by
    field_simp; ring
  rw [hD] at hslope
  have hDpos : 0 < φ + (r + s) * α / (θ * q) := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)] at hslope
  rw [eq_div_iff (by positivity)]
  field_simp at hslope ⊢
  nlinarith [hslope]

/-- LS, p. 1218: if the tangency condition (29.3.20) and the equilibrium condition (29.3.14) hold
at the same `(φ, θ)`, then `φ = α`: the worker strength that maximises the value of being
unemployed is the Hosios value. -/
theorem mp_tangency_hosios {r s c θ q φ α y z : ℝ} (hrs : 0 < r + s) (hc : 0 < c)
    (hq : 0 < q) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (h20 : y - z = ((r + s) * α / φ + φ * θ * q) * c / ((1 - φ) * q))
    (h14 : y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q)) : φ = α := by
  have h1φ : 0 < 1 - φ := by linarith
  rw [h14, div_eq_div_iff (by positivity) (by positivity)] at h20
  field_simp at h20
  have : (r + s) * (φ - α) = 0 := by linear_combination h20
  linarith [(mul_eq_zero.1 this).resolve_left hrs.ne']

/-- LS, (29.3.21), p. 1219: the intermediary breaks even, `c = q(θ)β∑ₜβᵗ(1 − s)ᵗε`, iff
`ε = (r + s)c/q(θ)`, with `β = 1/(1 + r)`. -/
theorem eq_29_3_21 {r s c q ε : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq : 0 < q) :
    c = q * (1 / (1 + r)) * ∑' t : ℕ, (1 / (1 + r)) ^ t * (1 - s) ^ t * ε ↔
      ε = (r + s) / q * c := by
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hρ0 : 0 ≤ 1 / (1 + r) * (1 - s) := by
    have : 0 ≤ 1 - s := by linarith
    positivity
  have hρ1 : 1 / (1 + r) * (1 - s) < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hr1]; linarith
  have hsum : ∑' t : ℕ, (1 / (1 + r)) ^ t * (1 - s) ^ t * ε =
      ε / (1 - 1 / (1 + r) * (1 - s)) := by
    simp_rw [← mul_pow]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ1]
    ring
  rw [hsum]
  have hk : 0 < r + s := by linarith
  have : 1 - 1 / (1 + r) * (1 - s) = (r + s) / (1 + r) := by field_simp; ring
  rw [this]
  constructor <;> intro h
  · rw [h]; field_simp
  · rw [h]; field_simp

/-- LS, p. 1219: with the intermediary contract, `ỹ = y − ε`, (29.3.12), (29.3.14) and (29.3.21),
the Nash wage `w̃ = rU/(1 + r) + φ(ỹ − rU/(1 + r))` equals `rU/(1 + r) + φ·φ(r + s)c/((1 − φ)q)`,
exceeds the annuity value `rU/(1 + r)` when `φ > 0`, and `ỹ − w̃ = φ(r + s)c/q = φε > 0`. -/
theorem mp_wtilde {r s φ y z c θ q a ε yt wt : ℝ} (hrs : 0 < r + s) (hc : 0 < c) (hq : 0 < q)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (h12 : a = z + φ * θ * c / (1 - φ))
    (h14 : y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q)) (h21 : ε = (r + s) / q * c)
    (hyt : yt = y - ε) (hwt : wt = a + φ * (yt - a)) :
    wt = a + φ * (φ * (r + s) / ((1 - φ) * q) * c) ∧ a < wt ∧
      yt - wt = φ * (r + s) / q * c ∧ yt - wt = φ * ε ∧ 0 < yt - wt := by
  have h1φ : 0 < 1 - φ := by linarith
  have hya : yt - a = φ * (r + s) / ((1 - φ) * q) * c := by
    rw [hyt, h21, h12]
    have : y = z + (r + s + φ * θ * q) * c / ((1 - φ) * q) := by linarith
    rw [this]
    field_simp
    ring
  have hpos : 0 < φ * (r + s) / ((1 - φ) * q) * c := by positivity
  refine ⟨by rw [hwt, hya], ?_, ?_, ?_, ?_⟩
  · rw [hwt, hya]; nlinarith
  · rw [hwt]
    have : yt - (a + φ * (yt - a)) = (1 - φ) * (yt - a) := by ring
    rw [this, hya]
    field_simp
  · rw [hwt, h21]
    have : yt - (a + φ * (yt - a)) = (1 - φ) * (yt - a) := by ring
    rw [this, hya]
    field_simp
  · rw [hwt]
    have : yt - (a + φ * (yt - a)) = (1 - φ) * (yt - a) := by ring
    rw [this, hya]
    positivity

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Matching with heterogeneous jobs (Davis), separate markets, and wage posting (Moen)

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.4, pp. 1220-1227.

Job types `i ∈ ι` (a finite type) produce `yᵢ`; vacancies of type `i` cost `Cᵢ(vᵢ)`, supplied
competitively at the price `Cᵢ′(vᵢ)` (written `Cp i`). One matching function `q(θ)`,
`θ = ∑vⱼ/u`, serves all types, and `ηⱼ = vⱼ/∑ₕvₕ`.

* §29.4.1: (29.4.5) as (29.3.6) with `c = Cᵢ′`; the annuity value of unemployment
  `rU/(1 + r) = z + φθ/(1 − φ)∑ηⱼCⱼ′` and the wage (29.4.6) (`het_annuity`, `eq_29_4_6`); the
  equilibrium conditions (29.4.7)-(29.4.9).
* §29.4.2: the derivatives of the planner's Lagrangian (29.4.11)-(29.4.12) (by the derivative of
  a sum along one coordinate, `het_update_deriv`), the relative condition (29.4.13)-(29.4.14) and
  the aggregate condition (29.4.15)-(29.4.16). The **mix is efficient iff `φ = 0`**
  (`het_mix_iff`, made precise by footnote 1, `footnote_29_1`), and with `φ > 0` the equilibrium
  compresses the marginal-cost differences by the factor `1 − φ` (`het_mix_compressed`). The
  **total is efficient iff `φ = α`** (`het_total_iff`, footnote 2, `footnote_29_2`), so with
  `α > 0` and `yᵢ ≠ yⱼ` no `φ` gives both (`het_tension`).
* §29.4.3: separate markets (29.4.17)-(29.4.21), with the planner's first-order conditions in
  `(vᵢ, uᵢ, nᵢ)` (`eq_29_4_21`) and `φ = α` iff efficient (`het_separate_hosios`).
* §29.4.4: Moen's wage posting (29.4.22), the present value of a vacancy, its first-order
  condition and (29.4.23); with Cobb–Douglas matching `θ̃ = θᵢ` is its only solution
  (`moen_unique`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of `x ↦ ∑ⱼ fⱼ((v with vᵢ := x)ⱼ)` at `x = vᵢ` is `fᵢ′(vᵢ)`. -/
theorem het_update_deriv (f : ι → ℝ → ℝ) (v : ι → ℝ) (i : ι) {d : ℝ}
    (hf : HasDerivAt (f i) d (v i)) :
    HasDerivAt (fun x ↦ ∑ j, f j (Function.update v i x j)) d (v i) := by
  have h : ∀ j ∈ (Finset.univ : Finset ι), HasDerivAt (fun x ↦ f j (Function.update v i x j))
      (if j = i then d else 0) (v i) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, ↓reduceIte]
      exact hf
    · simp only [Function.update_of_ne hj, hj, ↓reduceIte]
      exact hasDerivAt_const _ _
  have := HasDerivAt.fun_sum h
  simpa [Finset.sum_ite_eq'] using this

/-- LS, (29.4.5), p. 1221: zero profits for type-`i` vacancies give
`wᵢ = yᵢ − (r + s)Cᵢ′(vᵢ)/q(θ)` ((29.3.6) with `c = Cᵢ′(vᵢ)`). -/
theorem eq_29_4_5 {r s y w Cp q J : ℝ} (hr : 0 < 1 + r) (hq : 0 < q)
    (h1 : J = y - w + 1 / (1 + r) * (s * 0 + (1 - s) * J))
    (h2 : (0 : ℝ) = -Cp + 1 / (1 + r) * (q * J + (1 - q) * 0)) :
    w = y - (r + s) / q * Cp :=
  eq_29_3_6 hr hq h1 (eq_29_3_5 (by positivity) hq h2)

omit [DecidableEq ι] in
/-- LS, p. 1221: from (29.4.4), the splits `Eⱼ − U = φSⱼ`, `Jⱼ = (1 − φ)Sⱼ` and zero profits
`Jⱼ = Cⱼ′/(βq)`, the annuity value of unemployment is `rU/(1 + r) = z + φθ/(1 − φ)∑ⱼηⱼCⱼ′`. -/
theorem het_annuity {r φ z θ q U : ℝ} {η E J S Cp : ι → ℝ} (hr : 0 < 1 + r) (hφ1 : φ < 1)
    (hq : 0 < q) (hη : ∑ j, η j = 1)
    (h4 : U = z + 1 / (1 + r) * (θ * q * ∑ j, η j * E j + (1 - θ * q) * U))
    (h10a : ∀ j, E j - U = φ * S j) (h10b : ∀ j, J j = (1 - φ) * S j)
    (h5 : ∀ j, J j = Cp j / (1 / (1 + r) * q)) :
    r / (1 + r) * U = z + φ * θ / (1 - φ) * ∑ j, η j * Cp j := by
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have hr' := hr.ne'
  have hEU : ∀ j, E j - U = φ / (1 - φ) * (Cp j * (1 + r) / q) := by
    intro j
    rw [h10a j, show S j = J j / (1 - φ) by rw [h10b j]; field_simp, h5 j]
    field_simp
  have hsumE : ∑ j, η j * E j = U + φ / (1 - φ) * (1 + r) / q * ∑ j, η j * Cp j := by
    have : ∀ j, η j * E j = η j * U + φ / (1 - φ) * (1 + r) / q * (η j * Cp j) := by
      intro j
      have := hEU j
      have hE : E j = U + φ / (1 - φ) * (Cp j * (1 + r) / q) := by linarith
      rw [hE]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ this j, Finset.sum_add_distrib, ← Finset.sum_mul, hη,
      one_mul, ← Finset.mul_sum]
  rw [hsumE] at h4
  have key : r * U = (1 + r) * (z + φ * θ / (1 - φ) * ∑ j, η j * Cp j) := by
    field_simp at h4
    have k' : r * U * (1 - φ) = (1 + r) * (z * (1 - φ) + φ * θ * ∑ j, η j * Cp j) := by
      linear_combination h4
    field_simp
    linear_combination k'
  rw [div_mul_eq_mul_div, key]
  field_simp

/-- LS, (29.4.6), p. 1221: with `wᵢ = rU/(1 + r) + φ(yᵢ − rU/(1 + r))` ((29.3.11) for type `i`)
and the annuity value `het_annuity`, `wᵢ = z + φ[yᵢ − z + θ∑ⱼηⱼCⱼ′]`. -/
theorem eq_29_4_6 {φ y z θ w a X : ℝ} (hφ1 : φ < 1) (h11 : w = a + φ * (y - a))
    (ha : a = z + φ * θ / (1 - φ) * X) : w = z + φ * (y - z + θ * X) := by
  have : (1 - φ) ≠ 0 := by linarith
  rw [h11, ha]
  field_simp
  ring

/-- LS, (29.4.7), p. 1221: equating (29.4.5) and (29.4.6),
`yᵢ − z = [r + s + φθq(θ)∑ⱼηⱼCⱼ′/Cᵢ′]Cᵢ′/((1 − φ)q(θ))`. -/
theorem eq_29_4_7 {r s φ y z θ q w Cp X : ℝ} (hφ1 : φ < 1) (hq : 0 < q) (hC : 0 < Cp)
    (h5 : w = y - (r + s) / q * Cp) (h6 : w = z + φ * (y - z + θ * X)) :
    y - z = (r + s + φ * θ * q * (X / Cp)) * Cp / ((1 - φ) * q) := by
  have : 0 < 1 - φ := by linarith
  rw [eq_div_iff (by positivity)]
  rw [h6] at h5
  field_simp at h5 ⊢
  linarith

/-- LS, (29.4.8), p. 1221: subtracting (29.4.7) for job `j` from job `i`,
`yᵢ − yⱼ = (r + s)/((1 − φ)q) [Cᵢ′ − Cⱼ′]`. -/
theorem eq_29_4_8 {r s φ z θ q X yi yj Ci Cj : ℝ} (hφ1 : φ < 1) (hq : 0 < q) (hCi : 0 < Ci)
    (hCj : 0 < Cj) (hi : yi - z = (r + s + φ * θ * q * (X / Ci)) * Ci / ((1 - φ) * q))
    (hj : yj - z = (r + s + φ * θ * q * (X / Cj)) * Cj / ((1 - φ) * q)) :
    yi - yj = (r + s) / ((1 - φ) * q) * (Ci - Cj) := by
  have : 0 < 1 - φ := by linarith
  have : yi - yj = (yi - z) - (yj - z) := by ring
  rw [this, hi, hj]
  field_simp
  ring

omit [DecidableEq ι] in
/-- LS, (29.4.9), p. 1221: multiplying (29.4.7) by `vᵢ` and summing, with `ηⱼ = vⱼ/∑ₕvₕ`,
`∑ᵢvᵢ(yᵢ − z) = (r + s + φθq)/((1 − φ)q) ∑ᵢvᵢCᵢ′`. -/
theorem eq_29_4_9 {r s φ z θ q : ℝ} {v y Cp : ι → ℝ} (hφ1 : φ < 1) (hq : 0 < q)
    (hC : ∀ i, 0 < Cp i) (hv : 0 < ∑ h, v h)
    (h7 : ∀ i, y i - z = (r + s + φ * θ * q * ((∑ j, v j / (∑ h, v h) * Cp j) / Cp i)) * Cp i /
      ((1 - φ) * q)) :
    ∑ i, v i * (y i - z) = (r + s + φ * θ * q) / ((1 - φ) * q) * ∑ i, v i * Cp i := by
  have h1φ : 0 < 1 - φ := by linarith
  have hX : ∑ j, v j / (∑ h, v h) * Cp j = (∑ j, v j * Cp j) / ∑ h, v h := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm : ∀ i, v i * (y i - z) = (r + s) / ((1 - φ) * q) * (v i * Cp i) +
      φ * θ / (1 - φ) * (v i / ∑ h, v h) * ∑ j, v j * Cp j := by
    intro i
    rw [h7 i, hX]
    have := (hC i).ne'
    field_simp
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum]
  have : ∑ i, φ * θ / (1 - φ) * (v i / ∑ h, v h) * ∑ j, v j * Cp j =
      φ * θ / (1 - φ) * ∑ j, v j * Cp j := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, div_self hv.ne', mul_one]
  rw [this]
  field_simp

/-- LS, (29.4.10b)-(29.4.11), p. 1222: the derivative with respect to `vᵢ` of the period-`t`
Lagrangian terms `−βᵗ∑ⱼCⱼ(vⱼ) + ∑ⱼλⱼ[(1 − s)nⱼ + q(∑ₖvₖ/(1 − ∑ₖnₖ))vⱼ − nⱼ′]` is
`−βᵗCᵢ′(vᵢ) + λᵢq(θ) + q′(θ)/(1 − ∑ₖnₖ) ∑ⱼλⱼvⱼ`, `θ = ∑ₖvₖ/(1 − ∑ₖnₖ)`. -/
theorem eq_29_4_11 {C : ι → ℝ → ℝ} {Cp : ι → ℝ} {q : ℝ → ℝ} {q' β s : ℝ} (t : ℕ)
    (lam n n' v : ι → ℝ) (i : ι) (hC : HasDerivAt (C i) (Cp i) (v i))
    (hq : HasDerivAt q q' ((∑ k, v k) / (1 - ∑ k, n k))) :
    HasDerivAt (fun x ↦ -β ^ t * ∑ j, C j (Function.update v i x j) +
        ∑ j, lam j * ((1 - s) * n j +
          q ((∑ k, Function.update v i x k) / (1 - ∑ k, n k)) * Function.update v i x j - n' j))
      (-β ^ t * Cp i + lam i * q ((∑ k, v k) / (1 - ∑ k, n k)) +
        q' / (1 - ∑ k, n k) * ∑ j, lam j * v j) (v i) := by
  set N := ∑ k, n k
  have hfun : (fun x ↦ -β ^ t * ∑ j, C j (Function.update v i x j) +
        ∑ j, lam j * ((1 - s) * n j +
          q ((∑ k, Function.update v i x k) / (1 - N)) * Function.update v i x j - n' j)) =
      fun x ↦ -β ^ t * ∑ j, C j (Function.update v i x j) +
        (∑ j, lam j * ((1 - s) * n j - n' j) +
          q ((∑ k, Function.update v i x k) / (1 - N)) *
            ∑ j, (fun j y ↦ lam j * y) j (Function.update v i x j)) := by
    funext x
    have e : ∑ j, lam j * ((1 - s) * n j +
          q ((∑ k, Function.update v i x k) / (1 - N)) * Function.update v i x j - n' j) =
        ∑ j, lam j * ((1 - s) * n j - n' j) +
          q ((∑ k, Function.update v i x k) / (1 - N)) * ∑ j, lam j * Function.update v i x j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
  rw [hfun]
  have hS := het_update_deriv (fun _ y ↦ y) v i (hasDerivAt_id' (v i))
  have hL := het_update_deriv (fun j y ↦ lam j * y) v i ((hasDerivAt_id' (v i)).const_mul
    (lam i))
  have hC' := (het_update_deriv C v i hC).const_mul (-β ^ t)
  have hθ := hS.div_const (1 - N)
  have hqc : HasDerivAt (fun x ↦ q ((∑ k, Function.update v i x k) / (1 - N)))
      (q' * (1 / (1 - N))) (v i) := by
    have hq' : HasDerivAt q q' ((∑ k, Function.update v i (v i) k) / (1 - N)) := by
      rwa [Function.update_eq_self]
    exact hq'.comp (v i) hθ
  have := hC'.add ((hqc.mul hL).const_add (∑ j, lam j * ((1 - s) * n j - n' j)))
  refine this.congr_deriv ?_
  simp only [Function.update_eq_self]
  ring

/-- LS, (29.4.12), p. 1222: the derivative with respect to `nᵢ` (at `t + 1`) of the Lagrangian
terms containing it, `−λᵢnᵢ + βᵗ⁺¹[∑ⱼyⱼnⱼ + z(1 − ∑ⱼnⱼ) − ∑ⱼCⱼ(vⱼ′)] + ∑ⱼλⱼ′[(1 − s)nⱼ +
q(∑ₖvₖ′/(1 − ∑ₖnₖ))vⱼ′ − nⱼ″]`, is `−λᵢ + βᵗ⁺¹(yᵢ − z) + λᵢ′(1 − s) +
q′(θ′)θ′/(1 − ∑ₖnₖ) ∑ⱼλⱼ′vⱼ′`. -/
theorem eq_29_4_12 {Cv : ℝ} {q : ℝ → ℝ} {q' β s z : ℝ} (t : ℕ) (y lam lam' n v' n'' : ι → ℝ)
    (i : ι) (hn : ∑ k, n k ≠ 1)
    (hq : HasDerivAt q q' ((∑ k, v' k) / (1 - ∑ k, n k))) :
    HasDerivAt (fun x ↦ -lam i * x + β ^ (t + 1) * (∑ j, y j * Function.update n i x j +
        z * (1 - ∑ j, Function.update n i x j) - Cv) +
        ∑ j, lam' j * ((1 - s) * Function.update n i x j +
          q ((∑ k, v' k) / (1 - ∑ k, Function.update n i x k)) * v' j - n'' j))
      (-lam i + β ^ (t + 1) * (y i - z) + lam' i * (1 - s) +
        q' * ((∑ k, v' k) / (1 - ∑ k, n k)) / (1 - ∑ k, n k) * ∑ j, lam' j * v' j) (n i) := by
  set N := ∑ k, n k
  set V := ∑ k, v' k
  have h1N : (1 - N) ≠ 0 := sub_ne_zero.2 (Ne.symm hn)
  have hfun : (fun x ↦ -lam i * x + β ^ (t + 1) * (∑ j, y j * Function.update n i x j +
        z * (1 - ∑ j, Function.update n i x j) - Cv) +
        ∑ j, lam' j * ((1 - s) * Function.update n i x j +
          q (V / (1 - ∑ k, Function.update n i x k)) * v' j - n'' j)) =
      fun x ↦ -lam i * x + β ^ (t + 1) * (∑ j, (fun j y' ↦ y j * y') j (Function.update n i x j) +
        z * (1 - ∑ j, (fun _ y' ↦ y') j (Function.update n i x j)) - Cv) +
        (∑ j, (fun j y' ↦ lam' j * (1 - s) * y') j (Function.update n i x j) +
          q (V / (1 - ∑ j, (fun _ y' ↦ y') j (Function.update n i x j))) *
            ∑ j, lam' j * v' j - ∑ j, lam' j * n'' j) := by
    funext x
    have e : ∑ j, lam' j * ((1 - s) * Function.update n i x j +
          q (V / (1 - ∑ k, Function.update n i x k)) * v' j - n'' j) =
        ∑ j, lam' j * (1 - s) * Function.update n i x j +
          q (V / (1 - ∑ k, Function.update n i x k)) * ∑ j, lam' j * v' j -
            ∑ j, lam' j * n'' j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
  rw [hfun]
  have hY := het_update_deriv (fun j y' ↦ y j * y') n i ((hasDerivAt_id' (n i)).const_mul (y i))
  have hS := het_update_deriv (fun _ y' ↦ y') n i (hasDerivAt_id' (n i))
  have hL := het_update_deriv (fun j y' ↦ lam' j * (1 - s) * y') n i
    ((hasDerivAt_id' (n i)).const_mul (lam' i * (1 - s)))
  have hden : HasDerivAt (fun x ↦ V / (1 - ∑ j, (fun _ y' ↦ y') j (Function.update n i x j)))
      (V * (1 / (1 - N) ^ 2)) (n i) := by
    have h0 := (hS.const_sub 1).inv (by simpa [Function.update_eq_self] using h1N)
    have h1 := h0.const_mul V
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    · simp only [Function.update_eq_self, neg_neg]; rfl
    · simp [div_eq_mul_inv]
  have hq' : HasDerivAt q q' (V / (1 - ∑ j, (fun _ y' ↦ y') j (Function.update n i (n i) j))) := by
    simpa [Function.update_eq_self] using hq
  have hqc := (hq'.comp (n i) hden).mul_const (∑ j, lam' j * v' j)
  have h1 := (hasDerivAt_id' (n i)).const_mul (-lam i)
  have h2 := ((hY.add ((hS.const_sub 1).const_mul z)).sub_const Cv).const_mul (β ^ (t + 1))
  have h3 := (hL.add hqc).sub_const (∑ j, lam' j * n'' j)
  refine ((h1.add h2).add h3).congr_deriv ?_
  field_simp
  ring

/-- LS, (29.4.13), p. 1222: subtracting (29.4.11) for `j` from (29.4.11) for `i`,
`λᵢ − λⱼ = βᵗ[Cᵢ′ − Cⱼ′]/q(θ)`. Footnote 1's extra multipliers enter both conditions equally as
the common term `κ` and drop out. -/
theorem eq_29_4_13 {β q κ Ci Cj li lj : ℝ} (t : ℕ) (hq : 0 < q)
    (hi : -β ^ t * Ci + li * q + κ = 0) (hj : -β ^ t * Cj + lj * q + κ = 0) :
    li - lj = β ^ t * (Ci - Cj) / q := by
  rw [eq_div_iff hq.ne']
  linear_combination hi - hj

/-- LS, (29.4.14), p. 1222: at a stationary solution (`λₜ = βᵗλ`), subtracting (29.4.12) for `j`
from (29.4.12) for `i` and using (29.4.13): `yᵢ − yⱼ = (r + s)/q [Cᵢ′ − Cⱼ′]`, `β = 1/(1 + r)`.
Common terms `κ` (the aggregate term of (29.4.12), or footnote 1's multipliers) drop out. -/
theorem eq_29_4_14 {r s z q κ yi yj Ci Cj li lj : ℝ} (hr : 0 < 1 + r) (hq : 0 < q)
    (h13 : li - lj = (Ci - Cj) / q)
    (hi : -li + 1 / (1 + r) * (yi - z) + 1 / (1 + r) * li * (1 - s) + κ = 0)
    (hj : -lj + 1 / (1 + r) * (yj - z) + 1 / (1 + r) * lj * (1 - s) + κ = 0) :
    yi - yj = (r + s) / q * (Ci - Cj) := by
  have hd : (li - lj) * (r + s) = yi - yj := by
    have := hr.ne'
    have h := sub_eq_zero.2 (hi.trans hj.symm)
    field_simp at h
    linear_combination (-1 : ℝ) * h
  rw [← hd, h13]
  field_simp

/-- LS, p. 1222: the equilibrium relative condition (29.4.8) and the efficient one (29.4.14),
for the same `θ` and marginal costs, agree for job types with `yᵢ ≠ yⱼ` **iff `φ = 0`**. -/
theorem het_mix_iff {r s φ q yi yj Ci Cj : ℝ} (hrs : 0 < r + s) (hq : 0 < q) (hφ1 : φ < 1)
    (hy : yi ≠ yj) (h8 : yi - yj = (r + s) / ((1 - φ) * q) * (Ci - Cj)) :
    yi - yj = (r + s) / q * (Ci - Cj) ↔ φ = 0 := by
  have h1φ : 0 < 1 - φ := by linarith
  have hC : Ci - Cj ≠ 0 := by
    intro h; rw [h, mul_zero, sub_eq_zero] at h8; exact hy h8
  constructor
  · intro h14
    rw [h8] at h14
    have : (r + s) / ((1 - φ) * q) = (r + s) / q := mul_right_cancel₀ hC h14
    rw [div_eq_div_iff (by positivity) hq.ne'] at this
    have : (r + s) * q * φ = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · rintro rfl
    rw [h8, sub_zero, one_mul]

/-- LS, p. 1222: with `φ > 0` the decentralised economy compresses marginal-cost differences:
for given output differences, `Cᵢ′ − Cⱼ′` in equilibrium (29.4.8) is `(1 − φ)` times its efficient
value (29.4.14), hence strictly smaller in absolute value when `yᵢ ≠ yⱼ`. -/
theorem het_mix_compressed {r s φ q yi yj Ce Cp : ℝ} (hrs : 0 < r + s) (hq : 0 < q)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (hy : yi ≠ yj)
    (h8 : yi - yj = (r + s) / ((1 - φ) * q) * Ce) (h14 : yi - yj = (r + s) / q * Cp) :
    Ce = (1 - φ) * Cp ∧ |Ce| < |Cp| := by
  have h1φ : 0 < 1 - φ := by linarith
  have hCe : Ce = (1 - φ) * Cp := by
    have := h8.symm.trans h14
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hq.ne'] at this
    have h' : (r + s) * q * Ce = (r + s) * q * ((1 - φ) * Cp) := by linear_combination this
    exact mul_left_cancel₀ (by positivity) h'
  refine ⟨hCe, ?_⟩
  have hCp : Cp ≠ 0 := by
    intro h; rw [h, mul_zero, sub_eq_zero] at h14; exact hy h14
  rw [hCe, abs_mul, abs_of_pos h1φ]
  have := abs_pos.2 hCp
  nlinarith

omit [DecidableEq ι] in
/-- LS, (29.4.15), p. 1223: multiplying (29.4.11) by `vᵢ` and summing,
`∑ᵢλᵢvᵢ = βᵗ∑ᵢvᵢCᵢ′/(q(θ) + q′(θ)θ)`, `θ = ∑vᵢ/(1 − ∑nᵢ)`. -/
theorem eq_29_4_15 {β q q' θ N : ℝ} (t : ℕ) {v lam Cp : ι → ℝ} (hN : N ≠ 1)
    (hθ : θ = (∑ i, v i) / (1 - N)) (hden : q + q' * θ ≠ 0)
    (h11 : ∀ i, -β ^ t * Cp i + lam i * q + q' / (1 - N) * ∑ j, lam j * v j = 0) :
    ∑ i, lam i * v i = β ^ t * (∑ i, v i * Cp i) / (q + q' * θ) := by
  have h1N : (1 - N) ≠ 0 := sub_ne_zero.2 (Ne.symm hN)
  have hsum : ∑ i, v i * (-β ^ t * Cp i + lam i * q + q' / (1 - N) * ∑ j, lam j * v j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [h11 i, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have e1 : ∑ i, v i * (-β ^ t * Cp i) = -β ^ t * ∑ i, v i * Cp i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ i, v i * (lam i * q) = q * ∑ i, lam i * v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e1, e2] at hsum
  rw [eq_div_iff hden, hθ]
  linear_combination hsum

/-- LS, (29.4.16), p. 1223: at a stationary solution, multiplying (29.4.12) by `vᵢ`, summing and
using (29.4.15), with `q′θ = −αq`: `∑ᵢvᵢ(yᵢ − z) = (r + s + αθq)/((1 − α)q) ∑ᵢvᵢCᵢ′`. -/
theorem eq_29_4_16 {r s α z θ q q' L Y X : ℝ} (hr : 0 < 1 + r) (hα1 : α < 1) (hq : 0 < q)
    (hel : q' * θ = -α * q) (h15 : L = X / (q + q' * θ))
    (h12 : -L + 1 / (1 + r) * (Y - z * 0) + 1 / (1 + r) * L * (1 - s) +
      1 / (1 + r) * q' * θ * θ * L = 0) :
    Y = (r + s + α * θ * q) / ((1 - α) * q) * X := by
  have h1α : 0 < 1 - α := by linarith
  rw [hel] at h15
  have hL : L = X / ((1 - α) * q) := by rw [h15]; ring_nf
  have := hr.ne'
  have h12' : (1 + r) * L = Y + L * (1 - s) + q' * θ * θ * L := by
    field_simp at h12; linear_combination (-1 : ℝ) * h12
  rw [hel] at h12'
  have hY : Y = L * (r + s + α * θ * q) := by linarith
  rw [hY, hL]
  field_simp

/-- LS, p. 1223: the equilibrium aggregate condition (29.4.9) and the efficient one (29.4.16)
hold together (for the same `θ`, `∑vᵢCᵢ′ > 0`) **iff `φ = α`**. -/
theorem het_total_iff {r s φ α θ q X Y : ℝ} (hrs : 0 < r + s) (hθ : 0 < θ) (hq : 0 < q)
    (hX : 0 < X) (hφ1 : φ < 1) (hα1 : α < 1)
    (h9 : Y = (r + s + φ * θ * q) / ((1 - φ) * q) * X) :
    Y = (r + s + α * θ * q) / ((1 - α) * q) * X ↔ φ = α := by
  constructor
  · intro h16
    refine mp_hosios (y := Y) (z := 0) hrs hX hθ hq hφ1 hα1 ?_ ?_
    · rw [sub_zero, h9]; ring
    · rw [sub_zero, h16]; ring
  · rintro rfl; exact h9

/-- LS, p. 1224, **Davis's tension**: with `α > 0` and two job types with `yᵢ ≠ yⱼ`, no bargaining
weight makes both the mix ((29.4.8) = (29.4.14)) and the total ((29.4.9) = (29.4.16))
efficient: the first needs `φ = 0`, the second `φ = α`. -/
theorem het_tension {φ α : ℝ} (hα : 0 < α) (hmix : φ = 0) (htot : φ = α) : False := by
  rw [hmix] at htot; exact hα.ne htot

omit [Fintype ι] [DecidableEq ι] in
/-- LS, footnote 1, p. 1223: with total vacancies and employment held at sustainable values
`(v, n)`, `sn = q(v/(1 − n))v`, the constrained planner's first-order conditions differ from
(29.4.11)-(29.4.12) only by multipliers common to all `i`, so differences of them give (29.4.13)
and (29.4.14) again; hence when the decentralised `(v, n)` is taken as given, equilibrium
condition (29.4.8) satisfies efficiency condition (29.4.14) exactly when `φ = 0`. -/
theorem footnote_29_1 {r s z q φ : ℝ} {β κ₁ κ₂ : ℝ} (t : ℕ) (hr : 0 < 1 + r) (hq : 0 < q)
    (hβ : β = 1 / (1 + r)) {y Cp lam : ι → ℝ}
    (h11 : ∀ i, -β ^ t * Cp i + β ^ t * lam i * q + β ^ t * κ₁ = 0)
    (h12 : ∀ i, -lam i + β * (y i - z) + β * lam i * (1 - s) + β * κ₂ = 0) (i j : ι) :
    y i - y j = (r + s) / q * (Cp i - Cp j) ∧
      (y i - y j = (r + s) / ((1 - φ) * q) * (Cp i - Cp j) → y i ≠ y j → φ < 1 →
        (r + s ≠ 0) → φ = 0) := by
  have hb : 0 < β ^ t := by rw [hβ]; positivity
  have h13 : lam i - lam j = (Cp i - Cp j) / q := by
    rw [eq_div_iff hq.ne']
    have := h11 i
    have := h11 j
    have : β ^ t * ((lam i - lam j) * q - (Cp i - Cp j)) = 0 := by
      linear_combination h11 i - h11 j
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hb.ne')
  have h14 := eq_29_4_14 (yi := y i) (yj := y j) (z := z) (s := s) (li := lam i) (lj := lam j)
    (κ := κ₂ * β) hr hq h13 (by rw [← hβ]; linear_combination h12 i)
    (by rw [← hβ]; linear_combination h12 j)
  refine ⟨h14, fun h8 hy hφ1 hrs ↦ ?_⟩
  have h1φ : 0 < 1 - φ := by linarith
  have hC : Cp i - Cp j ≠ 0 := by
    intro h; rw [h, mul_zero, sub_eq_zero] at h14; exact hy h14
  have := h8.symm.trans h14
  have h' : (r + s) / ((1 - φ) * q) = (r + s) / q := mul_right_cancel₀ hC this
  rw [div_eq_div_iff (by positivity) hq.ne'] at h'
  have : (r + s) * q * φ = 0 := by linear_combination h'
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hrs hq.ne')

omit [DecidableEq ι] in
/-- LS, footnote 2, p. 1223: with the mix forever fixed, `vᵢ = γᵢv`, `nᵢ = γᵢn` (`∑γᵢ = 1`), the
constraints (29.4.10b) add up to the one-type constraint `n′ = (1 − s)n + q(v/(1 − n))v`, the
vacancy cost `∑ᵢCᵢ(γᵢv)` has derivative `∑ᵢγᵢCᵢ′(γᵢv)`, and the stationary condition
`∑ⱼyⱼγⱼ − z = (r + s + αθq)/((1 − α)q) ∑ⱼγⱼCⱼ′(γⱼv)` multiplied by `v` is (29.4.16) for
`vᵢ = γᵢv`. -/
theorem footnote_29_2 {s z θ q v n n' r α : ℝ} {γ y : ι → ℝ} {C : ι → ℝ → ℝ} {Cp : ι → ℝ}
    (hγ : ∑ i, γ i = 1) (hC : ∀ i, HasDerivAt (C i) (Cp i) (γ i * v)) :
    (∀ ni : ι → ℝ, (∀ i, ni i = γ i * n') → (∀ i, ni i = (1 - s) * (γ i * n) +
        q * (γ i * v)) → n' = (1 - s) * n + q * v) ∧
      HasDerivAt (fun x ↦ ∑ i, C i (γ i * x)) (∑ i, γ i * Cp i) v ∧
      (∑ j, y j * γ j - z = (r + s + α * θ * q) / ((1 - α) * q) * ∑ j, γ j * Cp j →
        ∑ i, γ i * v * (y i - z) = (r + s + α * θ * q) / ((1 - α) * q) *
          ∑ i, γ i * v * Cp i) := by
  refine ⟨fun ni hni hcon ↦ ?_, ?_, fun h ↦ ?_⟩
  · have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ (hni i).symm.trans (hcon i)
    simp only [← Finset.sum_mul, hγ, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    exact this
  · have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hC i).comp v ((hasDerivAt_id' v).const_mul (γ i))
    refine this.congr_deriv (Finset.sum_congr rfl fun i _ ↦ by ring)
  · have e1 : ∑ i, γ i * v * (y i - z) = v * ∑ j, y j * γ j - v * z * ∑ i, γ i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have e2 : ∑ i, γ i * v * Cp i = v * ∑ j, γ j * Cp j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, e2, hγ]
    linear_combination v * h

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The allocating role of wages: separate markets and wage announcements

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.4.3-29.4.4,
pp. 1224-1227.

Each job type `i` has its own market with tightness `θᵢ` and vacancy-filling probability
`qᵢ = q(θᵢ)`; a worker searches in one market at a time and the value of unemployment `U` is
the same in all of them.

* §29.4.3: (29.4.18)-(29.4.20) (`eq_29_4_18`, `eq_29_4_19`, `eq_29_4_20`); the planner's
  derivative in `uᵢ` and the stationary first-order conditions giving (29.4.21)
  (`sep_u_deriv`, `eq_29_4_21`); `φ = α` iff efficient (`het_separate_hosios`); efficient wages
  differ across markets for identical workers (`sep_wage_diff`).
* §29.4.4 (Moen): (29.4.22), the present value of a vacancy, the first-order condition in `θ̃`
  and (29.4.23) (`eq_29_4_22`, `moen_pv`, `moen_foc`, `eq_29_4_23`); with Cobb–Douglas matching
  the right side of (29.4.23) is strictly decreasing in `θ̃` (`moen_rhs_strictAnti`), so
  `θ̃ = θᵢ` (`moen_unique`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

/-- LS, (29.4.18), p. 1224: in market `i`, `wᵢ = φyᵢ + (1 − φ)rU/(1 + r)` ((29.3.11) for that
market). -/
theorem eq_29_4_18 {r s φ y w U E J S : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s)
    (h1 : J = y - w + 1 / (1 + r) * (s * 0 + (1 - s) * J))
    (h3 : E = w + 1 / (1 + r) * (s * U + (1 - s) * E))
    (h10a : E - U = φ * S) (h10b : J = (1 - φ) * S) :
    w = φ * y + (1 - φ) * (r / (1 + r)) * U := by
  rw [eq_29_3_11 hr hs0 h1 h3 h10a h10b]
  ring

/-- LS, (29.4.17) and (29.4.19), p. 1225: with (29.4.17), `U = z + β{θᵢq(θᵢ)Eᵢ + [1 −
θᵢq(θᵢ)]U}`, the split and zero profits, `rU/(1 + r) = z + φθᵢCᵢ′(vᵢ)/(1 − φ)`. -/
theorem eq_29_4_19 {r φ z Cp θ q U E J S : ℝ} (hr : 0 < 1 + r) (hφ1 : φ < 1) (hq : 0 < q)
    (h17 : U = z + 1 / (1 + r) * (θ * q * E + (1 - θ * q) * U))
    (h10a : E - U = φ * S) (h10b : J = (1 - φ) * S) (h5 : J = Cp / (1 / (1 + r) * q)) :
    r / (1 + r) * U = z + φ * θ * Cp / (1 - φ) :=
  eq_29_3_12 hr hφ1 hq h17 h10a h10b h5

/-- LS, (29.4.20), p. 1225: equating (29.4.5) for market `i` with the wage implied by
(29.4.18)-(29.4.19): `yᵢ − z = (r + s + φθᵢq(θᵢ))Cᵢ′/((1 − φ)q(θᵢ))`. -/
theorem eq_29_4_20 {r s φ y z Cp θ q w a : ℝ} (hφ1 : φ < 1) (hq : 0 < q)
    (h5 : w = y - (r + s) / q * Cp) (h18 : w = φ * y + (1 - φ) * a)
    (h19 : a = z + φ * θ * Cp / (1 - φ)) :
    y - z = (r + s + φ * θ * q) * Cp / ((1 - φ) * q) := by
  have h13 := eq_29_3_13 (w := w) (y := y) (a := a) hφ1 (by rw [h18]; ring) h19
  exact (eq_29_3_14 hφ1 hq h13).1 h5

/-- LS, p. 1225: the planner's constraint `n′ = (1 − s)n + q(v/u)v` has derivative
`−q′(θ)θ²` in `u` (`θ = v/u`). -/
theorem sep_u_deriv {q : ℝ → ℝ} {q' u v : ℝ} (hu : u ≠ 0) (hq : HasDerivAt q q' (v / u)) :
    HasDerivAt (fun x ↦ q (v / x) * v) (-q' * (v / u) ^ 2) u := by
  have hθ : HasDerivAt (fun x ↦ v / x) (-(v / u ^ 2)) u := by
    have := (hasDerivAt_inv hu).const_mul v
    refine (this.congr_deriv (by field_simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    simp [div_eq_mul_inv]
  refine ((hq.comp u hθ).mul_const v).congr_deriv ?_
  field_simp

/-- LS, (29.4.21), p. 1225: at a stationary solution (`λₜ = βᵗλ`, `μₜ = βᵗμ`) the planner's
first-order conditions in `vᵢ`, `uᵢ` and `nᵢ`, with multiplier `μ` on `1 = ∑ⱼ(uⱼ + nⱼ)` and
`q′θ = −αq`, give `yᵢ − z = (r + s + αθᵢq(θᵢ))Cᵢ′/((1 − α)q(θᵢ))` and
`μ = λᵢαθᵢq(θᵢ)` in every market. -/
theorem eq_29_4_21 {r s α y z θ q q' Cp lam μ : ℝ} (t : ℕ) (hr : 0 < 1 + r) (hα1 : α < 1)
    (hq : 0 < q) (hel : q' * θ = -α * q)
    (hv : -(1 / (1 + r)) ^ t * Cp + (1 / (1 + r)) ^ t * lam * (q' * θ + q) = 0)
    (hu : (1 / (1 + r)) ^ t * lam * (-q' * θ ^ 2) - (1 / (1 + r)) ^ t * μ = 0)
    (hn : -((1 / (1 + r)) ^ t * lam) + (1 / (1 + r)) ^ (t + 1) * (y - z) +
      (1 / (1 + r)) ^ (t + 1) * lam * (1 - s) - (1 / (1 + r)) ^ (t + 1) * μ = 0) :
    y - z = (r + s + α * θ * q) * Cp / ((1 - α) * q) ∧ μ = lam * α * θ * q := by
  set B := (1 / (1 + r)) ^ t with hB
  have hb : 0 < B := by positivity
  have hμ : μ = lam * α * θ * q := by
    have : B * (μ - lam * α * θ * q) = 0 := by linear_combination -hu - B * lam * θ * hel
    linarith [(mul_eq_zero.1 this).resolve_left hb.ne']
  refine ⟨?_, hμ⟩
  have hβr : 1 / (1 + r) * (1 + r) = 1 := by field_simp
  have hv' : lam * (1 - α) * q - Cp = 0 := by
    have : B * (lam * (1 - α) * q - Cp) = 0 := by linear_combination hv - B * lam * hel
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  have hn' : -(1 + r) * lam + (y - z) + lam * (1 - s) - μ = 0 := by
    rw [pow_succ] at hn
    have : B * (1 / (1 + r)) * (-(1 + r) * lam + (y - z) + lam * (1 - s) - μ) = 0 := by
      linear_combination hn - B * lam * hβr
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact h
  have h1α : 0 < 1 - α := by linarith
  rw [eq_div_iff (by positivity)]
  rw [hμ] at hn'
  linear_combination (1 - α) * q * hn' + (r + s + α * θ * q) * hv'

/-- LS, p. 1225: "the social optimum can be attained with `φ = α` as long as different types of
jobs are sorted into separate markets": (29.4.20) and (29.4.21) hold at the same `(θᵢ, Cᵢ′)` iff
`φ = α`. -/
theorem het_separate_hosios {r s φ α y z θ q Cp : ℝ} (hrs : 0 < r + s) (hC : 0 < Cp)
    (hθ : 0 < θ) (hq : 0 < q) (hφ1 : φ < 1) (hα1 : α < 1)
    (h20 : y - z = (r + s + φ * θ * q) * Cp / ((1 - φ) * q)) :
    y - z = (r + s + α * θ * q) * Cp / ((1 - α) * q) ↔ φ = α :=
  ⟨fun h21 ↦ mp_hosios hrs hC hθ hq hφ1 hα1 h20 h21, fun h ↦ h ▸ h20⟩

/-- LS, p. 1225: socially optimal wages (29.4.18) with `φ = α` differ across markets for ex ante
identical workers: `wᵢ − wⱼ = α(yᵢ − yⱼ) ≠ 0` when `α > 0` and `yᵢ ≠ yⱼ`. -/
theorem sep_wage_diff {α a yi yj wi wj : ℝ} (hα : 0 < α) (hy : yi ≠ yj)
    (hi : wi = α * yi + (1 - α) * a) (hj : wj = α * yj + (1 - α) * a) :
    wi - wj = α * (yi - yj) ∧ wi ≠ wj := by
  have h : wi - wj = α * (yi - yj) := by rw [hi, hj]; ring
  refine ⟨h, fun he ↦ ?_⟩
  rw [he, sub_self] at h
  rcases mul_eq_zero.1 h.symm with h' | h'
  · exact hα.ne' h'
  · exact hy (sub_eq_zero.1 h')

/-- LS, (29.4.22), p. 1226: combining (29.4.3) and (29.4.17) for a market with wage `w̃` and
tightness `θ̃` (`q̃ = q(θ̃)`) that gives the worker the economy-wide `U`:
`w̃ = rU/(1 + r) + (r + s)/(θ̃q̃) [rU/(1 + r) − z]`. -/
theorem eq_29_4_22 {r s z θt qt wt U Et : ℝ} (hr : 0 < 1 + r) (hθq : 0 < θt * qt)
    (h3 : Et = wt + 1 / (1 + r) * (s * U + (1 - s) * Et))
    (h17 : U = z + 1 / (1 + r) * (θt * qt * Et + (1 - θt * qt) * U)) :
    wt = r / (1 + r) * U + (r + s) / (θt * qt) * (r / (1 + r) * U - z) := by
  have := hr.ne'
  have hE : (Et - U) * (r + s) = (1 + r) * wt - r * U := by
    field_simp at h3; linear_combination h3
  have hU : r * U = (1 + r) * z + θt * qt * (Et - U) := by
    field_simp at h17; linear_combination h17
  have hEU : Et - U = (r * U - (1 + r) * z) / (θt * qt) := by
    rw [eq_div_iff hθq.ne']; linarith
  rw [hEU] at hE
  field_simp at hE ⊢
  linear_combination -hE

/-- LS, p. 1226: the present value of posting a type-`i` vacancy for one period in market
`(w̃, θ̃)`: `−Cᵢ′ + q(θ̃)β∑ₜβᵗ(1 − s)ᵗ(yᵢ − w̃) = −Cᵢ′ + q(θ̃)(yᵢ − w̃)/(r + s)`. -/
theorem moen_pv {r s Cp qt y wt : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    -Cp + qt * (1 / (1 + r)) * ∑' t : ℕ, (1 / (1 + r)) ^ t * (1 - s) ^ t * (y - wt) =
      -Cp + qt * (y - wt) / (r + s) := by
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hρ0 : 0 ≤ 1 / (1 + r) * (1 - s) := by
    have : 0 ≤ 1 - s := by linarith
    positivity
  have hρ1 : 1 / (1 + r) * (1 - s) < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hr1]; linarith
  have hsum : ∑' t : ℕ, (1 / (1 + r)) ^ t * (1 - s) ^ t * (y - wt) =
      (y - wt) / (1 - 1 / (1 + r) * (1 - s)) := by
    simp_rw [← mul_pow]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ1]
    ring
  rw [hsum]
  have hk : 0 < r + s := by linarith
  have : 1 - 1 / (1 + r) * (1 - s) = (r + s) / (1 + r) := by field_simp; ring
  rw [this]
  field_simp

/-- LS, p. 1226: substituting (29.4.22) (with `a = rU/(1 + r)`) into the present value gives
`−Cᵢ′ + q(θ̃)(yᵢ − a)/(r + s) − (a − z)/θ̃`, whose derivative in `θ̃` is
`q′(θ̃)yᵢ/(r + s) − z/θ̃² + [1/θ̃² − q′(θ̃)/(r + s)]a`. -/
theorem moen_foc {q : ℝ → ℝ} {q' r s Cp y z a θt : ℝ} (hrs : 0 < r + s) (hθ : θt ≠ 0)
    (hq0 : q θt ≠ 0) (hq : HasDerivAt q q' θt) :
    -Cp + q θt * (y - (a + (r + s) / (θt * q θt) * (a - z))) / (r + s) =
        -Cp + q θt * (y - a) / (r + s) - (a - z) / θt ∧
      HasDerivAt (fun x ↦ -Cp + q x * (y - a) / (r + s) - (a - z) / x)
        (q' * (y / (r + s)) - z / θt ^ 2 + (1 / θt ^ 2 - q' / (r + s)) * a) θt := by
  have := hrs.ne'
  refine ⟨by field_simp; ring, ?_⟩
  have h1 := ((hq.mul_const (y - a)).div_const (r + s)).const_add (-Cp)
  have h2 := (hasDerivAt_inv hθ).const_mul (a - z)
  refine ((h1.sub h2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  · field_simp; ring
  · simp [div_eq_mul_inv]

/-- LS, (29.4.23), p. 1226: setting the derivative to zero, with `q′(θ̃) = −αq(θ̃)/θ̃` and the
conjectured `rU/(1 + r) = z + αθᵢCᵢ′/(1 − α)` ((29.4.19) with `φ = α`):
`yᵢ − z = (r + s + αθ̃q(θ̃))/((1 − α)q(θ̃)) · (θᵢ/θ̃) Cᵢ′`. -/
theorem eq_29_4_23 {r s α y z a Cp θi θt qt q' : ℝ} (hrs : 0 < r + s) (hα0 : 0 < α)
    (hα1 : α < 1) (hθt : 0 < θt) (hqt : 0 < qt) (hel : q' = -α * qt / θt)
    (ha : a = z + α * θi * Cp / (1 - α))
    (hfoc : q' * (y / (r + s)) - z / θt ^ 2 + (1 / θt ^ 2 - q' / (r + s)) * a = 0) :
    y - z = (r + s + α * θt * qt) / ((1 - α) * qt) * (θi / θt) * Cp := by
  have h1α : 0 < 1 - α := by linarith
  rw [hel, ha] at hfoc
  field_simp at hfoc
  have key : α * (θi * Cp * (r + s + α * θt * qt) - θt * qt * (1 - α) * (y - z)) = 0 := by
    linear_combination hfoc
  have := (mul_eq_zero.1 key).resolve_left hα0.ne'
  field_simp
  linear_combination -this

/-- With Cobb–Douglas matching, `θq(θ) = Aθ^{1−α}`. -/
theorem moen_theta_q {A α θ : ℝ} (hθ : 0 < θ) : θ * cdq A α θ = A * θ ^ (1 - α) := by
  simp only [cdq]
  rw [Real.rpow_sub hθ, Real.rpow_one, Real.rpow_neg hθ.le]
  field_simp

/-- LS, p. 1226: "the right side is strictly decreasing in `θ̃`" (Cobb–Douglas matching,
`Cᵢ′, θᵢ > 0`). -/
theorem moen_rhs_strictAnti {A α r s θi Cp : ℝ} (hA : 0 < A) (hα1 : α < 1) (hrs : 0 < r + s)
    (hθi : 0 < θi) (hC : 0 < Cp) :
    StrictAntiOn (fun θt ↦ (r + s + α * θt * cdq A α θt) / ((1 - α) * cdq A α θt) *
      (θi / θt) * Cp) (Set.Ioi 0) := by
  have h1α : 0 < 1 - α := by linarith
  have hform : ∀ θt, 0 < θt → (r + s + α * θt * cdq A α θt) / ((1 - α) * cdq A α θt) *
      (θi / θt) * Cp = θi * Cp / (1 - α) * ((r + s) / (A * θt ^ (1 - α)) + α) := by
    intro θt hθt
    have hq : 0 < cdq A α θt := mul_pos hA (Real.rpow_pos_of_pos hθt _)
    rw [← moen_theta_q hθt]
    field_simp
  intro x hx y hy hxy
  simp only
  rw [hform x hx, hform y hy]
  have hpx := Real.rpow_pos_of_pos (Set.mem_Ioi.1 hx) (1 - α)
  have hlt : x ^ (1 - α) < y ^ (1 - α) := Real.rpow_lt_rpow (Set.mem_Ioi.1 hx).le hxy h1α
  have : (r + s) / (A * y ^ (1 - α)) < (r + s) / (A * x ^ (1 - α)) :=
    div_lt_div_of_pos_left hrs (by positivity) (mul_lt_mul_of_pos_left hlt hA)
  have hK : 0 < θi * Cp / (1 - α) := by positivity
  nlinarith

/-- LS, p. 1226: with Cobb–Douglas matching, if `θ̃` solves (29.4.23) and `θᵢ` solves (29.4.21),
then `θ̃ = θᵢ`: firms freely announce the optimal wages. -/
theorem moen_unique {A α r s y z θi θt Cp : ℝ} (hA : 0 < A) (hα1 : α < 1) (hrs : 0 < r + s)
    (hθi : 0 < θi) (hθt : 0 < θt) (hC : 0 < Cp)
    (h23 : y - z = (r + s + α * θt * cdq A α θt) / ((1 - α) * cdq A α θt) * (θi / θt) * Cp)
    (h21 : y - z = (r + s + α * θi * cdq A α θi) * Cp / ((1 - α) * cdq A α θi)) :
    θt = θi := by
  have h21' : y - z = (r + s + α * θi * cdq A α θi) / ((1 - α) * cdq A α θi) *
      (θi / θi) * Cp := by
    rw [div_self hθi.ne', mul_one, h21]; ring
  exact (moen_rhs_strictAnti hA hα1 hrs hθi hC).injOn hθt hθi (h23.symm.trans h21')

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Employment lotteries, and lotteries for households versus firms

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.5-29.6,
pp. 1227-1234.

Utility `u` is differentiable with derivative `u′ > 0` strictly decreasing on `c ≥ 0` (`u`
increasing and strictly concave); the disutility of work is `v(0) = 0`, `v(1) = A > 0`; the
technology is `f(n) = γn`.

* The supergradient inequality `u(x) < u(c) + u′(c)(x − c)` for `x ≠ c` (`lot_supergrad`), by
  the mean value theorem.
* §29.5: with equal consumption the lottery objective is `u(c) − ψA` (`lot_objective_equal`,
  AKMM's `il_lottery`); at an interior `ψ` the first-order conditions force `c₁ = c₂`
  (`lot_foc_equal`); every feasible `(c₁, c₂, ψ)` is weakly worse than `c₁ = c₂ = ψγ`, so the
  problem reduces to (29.5.2) with `c = ψγ` (`eq_29_5_2`). The three cases: `ψ = 0`
  (`lot_case_1`), interior `ψ*` with `A/u′(γψ*) = γ`, strictly better than both `ψ = 0` and
  `ψ = 1` (`lot_case_2`), `ψ = 1` (`lot_case_3`); an instance of case 2 (`lot_case_2_example`).
* §29.6: `g′(1) < γ` (`lot_g_slope`); the aggregate production function (29.6.2) (`lotF`) is
  `min{Nγ, Zg(N/Z)}` (`lot_F_eq_min`) and is **concave** (`lot_F_concave`; the book's "convex"
  means a convex technology); it is the maximal output when each active firm employs at least one
  worker (`lot_F_max`). Under (29.6.3) neither `N = 0` nor `N = 1` is an equilibrium
  (`lot_reject_N0`, `lot_reject_N1`), an interior equilibrium exists (`lot_interior_eq`), and with
  `A = 0` the household supplies one unit (`lot_A0_full`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology Set

/-- **Supergradient inequality** (strict): if `f′ = df` is strictly decreasing on `[0, ∞)`, then
`f(x) < f(c) + f′(c)(x − c)` for `x ≠ c` in `[0, ∞)`. -/
theorem lot_supergrad {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hdf : StrictAntiOn df (Ici 0)) {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : x ≠ c) :
    f x < f c + df c * (x - c) := by
  have hcont : ∀ a b : ℝ, ContinuousOn f (Icc a b) :=
    fun a b ↦ fun y _ ↦ (hf y).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hxc with h | h
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f df h (hcont x c)
      fun y _ ↦ hf y
    have hlt : df c < df ξ := hdf (mem_Ici.2 (hx.trans hξ.1.le)) (mem_Ici.2 hc) hξ.2
    rw [eq_div_iff (by linarith)] at hslope
    nlinarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f df h (hcont c x)
      fun y _ ↦ hf y
    have hlt : df ξ < df c := hdf (mem_Ici.2 hc) (mem_Ici.2 (hc.trans hξ.1.le)) hξ.1
    rw [eq_div_iff (by linarith)] at hslope
    nlinarith

/-- The weak supergradient inequality on `[0, ∞)`. -/
theorem lot_supergrad_le {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hdf : StrictAntiOn df (Ici 0)) {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    f x ≤ f c + df c * (x - c) := by
  rcases eq_or_ne x c with h | h
  · rw [h]; simp
  · exact (lot_supergrad hf hdf hx hc h).le

/-- An increasing function: `f′ > 0` on `[0, ∞)` and `f′` strictly decreasing give
`f(c) < f(x)` for `0 ≤ c < x`. -/
theorem lot_strictMono {f df : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (df x) x)
    (hdf : StrictAntiOn df (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < df x) {x c : ℝ} (hc : 0 ≤ c)
    (hcx : c < x) : f c < f x := by
  have := lot_supergrad hf hdf hc (hc.trans hcx.le) hcx.ne
  have := hpos x (hc.trans hcx.le)
  nlinarith

/-- LS, p. 1228: with equal consumption `c₁ = c₂ = c` the lottery objective is
`ψ[u(c) − A] + (1 − ψ)u(c) = u(c) − ψA` (AKMM's `il_lottery` with `v(0) = 0`, `v(1) = A`). -/
theorem lot_objective_equal (u : ℝ → ℝ) (A c ψ : ℝ) :
    ψ * (u c - A) + (1 - ψ) * u c = u c - ψ * A := by
  have := AKMM.LaborSupply.il_lottery u (fun n ↦ n * A) 1 c ψ 1
  simp only [one_mul, zero_mul, mul_zero, sub_zero] at this
  linarith

/-- LS, p. 1228: at an interior `ψ ∈ (0, 1)`, the first-order conditions `ψu′(c₁) = ψλ`,
`(1 − ψ)u′(c₂) = (1 − ψ)λ` imply `c₁ = c₂`. -/
theorem lot_foc_equal {du : ℝ → ℝ} (hdu : StrictAntiOn du (Ici 0)) {ψ lam c₁ c₂ : ℝ}
    (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h1 : ψ * du c₁ = ψ * lam)
    (h2 : (1 - ψ) * du c₂ = (1 - ψ) * lam) : c₁ = c₂ := by
  have e1 : du c₁ = lam := mul_left_cancel₀ hψ0.ne' h1
  have e2 : du c₂ = lam := mul_left_cancel₀ (by linarith : (1 - ψ) ≠ 0) h2
  exact hdu.injOn (mem_Ici.2 hc₁) (mem_Ici.2 hc₂) (e1.trans e2.symm)

/-- LS, (29.5.2), p. 1228: every feasible lottery `(c₁, c₂, ψ)` (`ψc₁ + (1 − ψ)c₂ ≤ ψγ`,
`c₁, c₂ ≥ 0`, `ψ ∈ [0, 1]`) gives at most `u(ψγ) − ψA`, which `c₁ = c₂ = ψγ` attains: the problem
reduces to `max u(c) − ψA` subject to `c ≤ ψγ`. -/
theorem eq_29_5_2 {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) {γ A ψ c₁ c₂ : ℝ}
    (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hbud : ψ * c₁ + (1 - ψ) * c₂ ≤ ψ * γ) :
    ψ * (u c₁ - A) + (1 - ψ) * u c₂ ≤ u (ψ * γ) - ψ * A ∧
      ψ * (u (ψ * γ) - A) + (1 - ψ) * u (ψ * γ) = u (ψ * γ) - ψ * A := by
  refine ⟨?_, lot_objective_equal u A _ ψ⟩
  set c := ψ * c₁ + (1 - ψ) * c₂ with hcdef
  have hc : 0 ≤ c := by
    have : 0 ≤ 1 - ψ := by linarith
    positivity
  have j1 := lot_supergrad_le hu hdu hc₁ hc
  have j2 := lot_supergrad_le hu hdu hc₂ hc
  have hjensen : ψ * u c₁ + (1 - ψ) * u c₂ ≤ u c := by
    have : ψ * (u c + du c * (c₁ - c)) + (1 - ψ) * (u c + du c * (c₂ - c)) = u c := by
      rw [hcdef]; ring
    nlinarith
  have hmono : u c ≤ u (ψ * γ) := by
    rcases eq_or_lt_of_le hbud with h | h
    · rw [h]
    · exact (lot_strictMono hu hdu hpos hc h).le
  nlinarith

/-- The lottery objective `h(ψ) = u(γψ) − ψA` satisfies the strict supergradient inequality
`h(ψ) < h(ψ₀) + (γu′(γψ₀) − A)(ψ − ψ₀)` for `ψ ≠ ψ₀` in `[0, ∞)`. -/
theorem lot_h_supergrad {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) {γ A ψ ψ₀ : ℝ} (hγ : 0 < γ) (hψ : 0 ≤ ψ) (hψ₀ : 0 ≤ ψ₀)
    (hne : ψ ≠ ψ₀) :
    u (γ * ψ) - ψ * A < u (γ * ψ₀) - ψ₀ * A + (γ * du (γ * ψ₀) - A) * (ψ - ψ₀) := by
  have := lot_supergrad hu hdu (by positivity : 0 ≤ γ * ψ) (by positivity : 0 ≤ γ * ψ₀)
    (fun h ↦ hne (mul_left_cancel₀ hγ.ne' h))
  nlinarith

/-- LS, p. 1228, **case 1**, `A/u′(0) ≥ γ`: not working, `ψ = 0`, is strictly optimal. -/
theorem lot_case_1 {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) {γ A : ℝ} (hγ : 0 < γ)
    (hcase : γ ≤ A / du 0) {ψ : ℝ} (hψ0 : 0 < ψ) :
    u (γ * ψ) - ψ * A < u (γ * 0) - 0 * A := by
  have h0 := hpos 0 le_rfl
  have hc : γ * du (γ * 0) - A ≤ 0 := by
    rw [mul_zero]; rw [le_div_iff₀ h0] at hcase; linarith
  have := lot_h_supergrad hu hdu hγ hψ0.le le_rfl hψ0.ne' (A := A)
  nlinarith

/-- LS, p. 1229, **case 3**, `A/u′(γ) ≤ γ`: working, `ψ = 1`, is strictly optimal. -/
theorem lot_case_3 {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) {γ A : ℝ} (hγ : 0 < γ)
    (hcase : A / du γ ≤ γ) {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < 1) :
    u (γ * ψ) - ψ * A < u (γ * 1) - 1 * A := by
  have h0 := hpos γ hγ.le
  have hc : 0 ≤ γ * du (γ * 1) - A := by
    rw [mul_one]; rw [div_le_iff₀ h0] at hcase; linarith
  have := lot_h_supergrad hu hdu hγ hψ0 zero_le_one hψ1.ne (A := A)
  nlinarith

/-- LS, p. 1229, **case 2**, `A/u′(0) < γ < A/u′(γ)`: there is a unique `ψ* ∈ (0, 1)` with
`A/u′(γψ*) = γ`, and it is strictly better than every other `ψ ∈ [0, 1]`, in particular than
`ψ = 0` and `ψ = 1`: employment lotteries are welfare enhancing. -/
theorem lot_case_2 {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) (hcont : Continuous du)
    {γ A : ℝ} (hγ : 0 < γ) (hlow : A / du 0 < γ) (hhigh : γ < A / du γ) :
    ∃! ψs, 0 < ψs ∧ ψs < 1 ∧ A / du (γ * ψs) = γ ∧
      ∀ ψ, 0 ≤ ψ → ψ ≠ ψs → u (γ * ψ) - ψ * A < u (γ * ψs) - ψs * A := by
  have h0 := hpos 0 le_rfl
  have hγ0 := hpos γ hγ.le
  rw [div_lt_iff₀ h0] at hlow
  rw [lt_div_iff₀ hγ0] at hhigh
  set k : ℝ → ℝ := fun ψ ↦ γ * du (γ * ψ) with hk
  have hkc : ContinuousOn k (Icc 0 1) :=
    (continuous_const.mul (hcont.comp (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨ψs, hψI, hψs⟩ := intermediate_value_Icc' zero_le_one hkc
    (show A ∈ Icc (k 1) (k 0) from
      ⟨by simp only [hk, mul_one]; linarith, by simp only [hk, mul_zero]; linarith⟩)
  have hψ0 : 0 < ψs := by
    rcases eq_or_lt_of_le hψI.1 with h | h
    · rw [← h] at hψs; simp only [hk, mul_zero] at hψs; linarith
    · exact h
  have hψ1 : ψs < 1 := by
    rcases eq_or_lt_of_le hψI.2 with h | h
    · rw [h] at hψs; simp only [hk, mul_one] at hψs; linarith
    · exact h
  have hfoc : γ * du (γ * ψs) - A = 0 := by simp only [hk] at hψs; linarith
  have hopt : ∀ ψ, 0 ≤ ψ → ψ ≠ ψs → u (γ * ψ) - ψ * A < u (γ * ψs) - ψs * A := by
    intro ψ hψ hne
    have := lot_h_supergrad hu hdu hγ hψ hψ0.le hne (A := A)
    rw [hfoc, zero_mul, add_zero] at this
    exact this
  refine ⟨ψs, ⟨hψ0, hψ1, ?_, hopt⟩, fun ψ' ⟨h0', h1', _, hopt'⟩ ↦ ?_⟩
  · have := hpos (γ * ψs) (by positivity)
    rw [div_eq_iff this.ne']; linarith
  · by_contra hne
    have a := hopt ψ' h0'.le hne
    have b := hopt' ψs hψ0.le (Ne.symm hne)
    linarith

/-- An instance of case 2 (LS, Figure 29.5.1): `u(c) = 1 − e^{−c}`, `γ = 1`, `A = e^{−1/2}`
satisfy all hypotheses, with `ψ* = 1/2`. -/
theorem lot_case_2_example :
    (∀ x, HasDerivAt (fun c ↦ 1 - Real.exp (-c)) (Real.exp (-x)) x) ∧
      StrictAntiOn (fun c ↦ Real.exp (-c)) (Ici 0) ∧ (∀ x : ℝ, 0 ≤ x → 0 < Real.exp (-x)) ∧
      Continuous (fun c ↦ Real.exp (-c)) ∧
      Real.exp (-(1 / 2)) / Real.exp (-0) < 1 ∧ 1 < Real.exp (-(1 / 2)) / Real.exp (-1) ∧
      Real.exp (-(1 / 2)) / Real.exp (-(1 * (1 / 2))) = 1 := by
  refine ⟨fun x ↦ ?_, fun x _ y _ hxy ↦ ?_, fun x _ ↦ Real.exp_pos _,
    Real.continuous_exp.comp continuous_neg, ?_, ?_, ?_⟩
  · have := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 1
    simpa using this
  · exact Real.exp_lt_exp.2 (by linarith)
  · rw [neg_zero, Real.exp_zero, div_one]
    exact Real.exp_lt_one_iff.2 (by norm_num)
  · rw [one_lt_div (Real.exp_pos _)]
    exact Real.exp_lt_exp.2 (by norm_num)
  · rw [one_mul, div_self (Real.exp_pos _).ne']

/-- LS, p. 1231: `g(0) = 0`, `g(1) = γ` and `g″ < 0` (here: `g′` strictly decreasing on
`[0, ∞)`) imply `g′(1) < γ`. -/
theorem lot_g_slope {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) {γ : ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = γ) : dg 1 < γ := by
  have := lot_supergrad hg hdg le_rfl zero_le_one (by norm_num : (0 : ℝ) ≠ 1)
  rw [hg0, hg1] at this
  linarith

/-- The aggregate production function (29.6.2) (LS, p. 1231): `F(N) = Nγ` if `N < Z`,
`F(N) = Zg(N/Z)` if `N ≥ Z`. -/
noncomputable def lotF (Z γ : ℝ) (g : ℝ → ℝ) (N : ℝ) : ℝ := if N < Z then N * γ else Z * g (N / Z)

/-- Concavity of `g` on `[0, ∞)` from the supergradient inequality. -/
theorem lot_g_concave {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) : ConcaveOn ℝ (Ici 0) g := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hm : 0 ≤ a * x + b * y := by
    have := mem_Ici.1 hx; have := mem_Ici.1 hy; positivity
  have j1 := lot_supergrad_le hg hdg (mem_Ici.1 hx) hm
  have j2 := lot_supergrad_le hg hdg (mem_Ici.1 hy) hm
  have : a * (g (a * x + b * y) + dg (a * x + b * y) * (x - (a * x + b * y))) +
      b * (g (a * x + b * y) + dg (a * x + b * y) * (y - (a * x + b * y))) =
      g (a * x + b * y) := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  nlinarith

/-- LS, p. 1232: `F(N) = min{Nγ, Zg(N/Z)}` for `N ≥ 0`: `g(x) ≥ γx` on `[0, 1]` and
`g(x) ≤ γx` on `[1, ∞)` by concavity. -/
theorem lot_F_eq_min {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) {γ Z : ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = γ) (hZ : 0 < Z)
    {N : ℝ} (hN : 0 ≤ N) : lotF Z γ g N = min (N * γ) (Z * g (N / Z)) := by
  have hc := lot_g_concave hg hdg
  simp only [lotF]
  split_ifs with h
  · -- `x = N/Z ∈ [0, 1)`: `g(x) ≥ γx`
    have hx0 : 0 ≤ N / Z := div_nonneg hN hZ.le
    have hx1 : N / Z ≤ 1 := by rw [div_le_one hZ]; exact h.le
    have := hc.2 (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 zero_le_one)
      (by linarith : 0 ≤ 1 - N / Z) hx0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hg0, hg1] at this
    rw [min_eq_left]
    have h' : N * γ = Z * (N / Z * γ) := by field_simp
    rw [h']
    nlinarith
  · -- `x = N/Z ≥ 1`: `g(1) ≥ g(x)/x`
    have hx1 : 1 ≤ N / Z := by rw [le_div_iff₀ hZ]; linarith
    have hx0 : 0 < N / Z := by linarith
    have := hc.2 (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 hx0.le)
      (by have := one_div_le_one_div_of_le zero_lt_one hx1; rw [one_div_one] at this; linarith :
        0 ≤ 1 - 1 / (N / Z)) (by positivity : 0 ≤ 1 / (N / Z)) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, hg0] at this
    rw [one_div_mul_cancel hx0.ne', hg1] at this
    rw [min_eq_right]
    have h' : N * γ = Z * (N / Z * γ) := by field_simp
    rw [h']
    have key : g (N / Z) ≤ N / Z * γ := by
      have h2 := mul_le_mul_of_nonneg_left this hx0.le
      rwa [← mul_assoc, mul_one_div_cancel hx0.ne', one_mul] at h2
    exact mul_le_mul_of_nonneg_left key hZ.le

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Lotteries for firms: the aggregate production function and capacity utilisation

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.6, pp. 1230-1234.

Firms (measure `Z < 1`) produce `g(n)` if they employ `n ≥ 1` (29.6.1), with `g(0) = 0`,
`g(1) = γ`, `g′ > 0` strictly decreasing. The stand-in household with wage `w` and profits `Π`
solves `max_{ψ ∈ [0,1]} u(wψ + Π) − ψA` (`lotH`).

* `lot_F_concave`: the aggregate production function (29.6.2) is concave on `[0, ∞)` (the
  book's "convex" means the aggregate technology is a convex set).
* `lot_F_max`: with `k ≤ min{N, Z}` active firms sharing `N` equally (each at least one worker)
  output is `kg(N/k) ≤ F(N)`, with equality at `k = min{N, Z}`: "the maximum number of firms is
  operating".
* (29.6.3): `N = 0` is not an equilibrium (`lot_reject_N0`), `N = 1` is not (`lot_reject_N1`),
  and an interior equilibrium `N ∈ (0, 1)` exists (`lot_interior_eq`, the book only rejects the
  corners); with `A = 0` the household works with probability one (`lot_A0_full`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology Set

/-- The stand-in household's objective with wage `w`, profits `Π` and disutility `A` (LS,
p. 1233): `H(ψ) = u(wψ + Π) − ψA`. -/
def lotH (u : ℝ → ℝ) (w P A ψ : ℝ) : ℝ := u (w * ψ + P) - ψ * A

/-- The supergradient inequality for the household objective. -/
theorem lot_H_supergrad {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) {w P A ψ ψ₀ : ℝ} (hx : 0 ≤ w * ψ + P)
    (hx₀ : 0 ≤ w * ψ₀ + P) :
    lotH u w P A ψ ≤ lotH u w P A ψ₀ + (w * du (w * ψ₀ + P) - A) * (ψ - ψ₀) := by
  have := lot_supergrad_le hu hdu hx hx₀
  simp only [lotH]
  nlinarith

/-- The strict supergradient inequality for the household objective (`w ≠ 0`, `ψ ≠ ψ₀`). -/
theorem lot_H_supergrad_lt {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) {w P A ψ ψ₀ : ℝ} (hw : w ≠ 0) (hne : ψ ≠ ψ₀)
    (hx : 0 ≤ w * ψ + P) (hx₀ : 0 ≤ w * ψ₀ + P) :
    lotH u w P A ψ < lotH u w P A ψ₀ + (w * du (w * ψ₀ + P) - A) * (ψ - ψ₀) := by
  have := lot_supergrad hu hdu hx hx₀ (fun h ↦ hne (mul_left_cancel₀ hw (by linarith)))
  simp only [lotH]
  nlinarith

/-- `g(x)/x` is nonincreasing on `(0, ∞)` (concavity and `g(0) = 0`). -/
theorem lot_g_ratio {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) (hg0 : g 0 = 0) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    g x / x ≤ g y / y := by
  have hx : 0 < x := hy.trans_le hyx
  have hc := lot_g_concave hg hdg
  have := hc.2 (mem_Ici.2 hx.le) (mem_Ici.2 (le_refl (0 : ℝ))) (div_nonneg hy.le hx.le)
    (by rw [sub_nonneg, div_le_one hx]; exact hyx : 0 ≤ 1 - y / x) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, hg0] at this
  rw [div_mul_cancel₀ _ hx.ne'] at this
  rw [div_le_div_iff₀ hx hy]
  have h2 := mul_le_mul_of_nonneg_left this hx.le
  have e : x * (y / x * g x) = g x * y := by field_simp
  linarith

/-- LS, p. 1232 (with the correction that (29.6.2) is concave, i.e. the aggregate technology is
convex): `F` is concave on `[0, ∞)`. -/
theorem lot_F_concave {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) {γ Z : ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = γ) (hZ : 0 < Z) :
    ConcaveOn ℝ (Ici 0) (lotF Z γ g) := by
  have hc := lot_g_concave hg hdg
  have h1 : ConcaveOn ℝ (Ici 0) (fun N : ℝ ↦ N * γ) :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have h2 : ConcaveOn ℝ (Ici 0) (fun N : ℝ ↦ Z * g (N / Z)) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have := hc.2 (mem_Ici.2 (div_nonneg (mem_Ici.1 hx) hZ.le))
      (mem_Ici.2 (div_nonneg (mem_Ici.1 hy) hZ.le)) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : (a * x + b * y) / Z = a * (x / Z) + b * (y / Z) := by field_simp
    rw [e]
    nlinarith
  refine (h1.inf h2).congr fun N hN ↦ ?_
  rw [lot_F_eq_min hg hdg hg0 hg1 hZ (mem_Ici.1 hN)]
  rfl

/-- LS, p. 1231: with `k ∈ (0, min{N, Z}]` active firms each employing `N/k ≥ 1`, output
`kg(N/k)` is at most `F(N)`, and `k = min{N, Z}` attains `F(N)`. -/
theorem lot_F_max {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) {γ Z N k : ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = γ) (hZ : 0 < Z)
    (hk : 0 < k) (hkN : k ≤ N) (hkZ : k ≤ Z) :
    k * g (N / k) ≤ lotF Z γ g N ∧ min N Z * g (N / min N Z) = lotF Z γ g N := by
  have hN : 0 < N := hk.trans_le hkN
  have hm : 0 < min N Z := lt_min hN hZ
  have heq : min N Z * g (N / min N Z) = lotF Z γ g N := by
    simp only [lotF]
    split_ifs with h
    · rw [min_eq_left h.le, div_self hN.ne', hg1]
    · rw [min_eq_right (not_lt.1 h)]
  refine ⟨?_, heq⟩
  rw [← heq]
  have hle : N / min N Z ≤ N / k := div_le_div_of_nonneg_left hN.le hk (le_min hkN hkZ)
  have hr := lot_g_ratio hg hdg hg0 (div_pos hN hm) hle
  rw [div_le_div_iff₀ (div_pos hN hk) (div_pos hN hm)] at hr
  have e1 : k * g (N / k) * (N / min N Z) = g (N / k) * (N / min N Z) * k := by ring
  have hk' : k * g (N / k) = g (N / k) * (N / min N Z) * k / (N / min N Z) := by
    field_simp
  rw [hk']
  rw [div_le_iff₀ (div_pos hN hm)]
  have : g (N / k) * (N / min N Z) * k = g (N / k) * (N / min N Z) / (N / k) * N := by
    field_simp
  rw [this]
  have h3 : g (N / k) * (N / min N Z) / (N / k) ≤ g (N / min N Z) := by
    rw [div_le_iff₀ (div_pos hN hk)]; linarith
  have h4 : min N Z * g (N / min N Z) * (N / min N Z) = g (N / min N Z) * N := by
    field_simp
  rw [h4]
  exact mul_le_mul_of_nonneg_right h3 hN.le

/-- LS, p. 1232: by the first inequality of (29.6.3), `A/u′(0) < γ`, `N = 0` is not an
equilibrium: with `N < Z` the wage is `γ` and profits are zero, and some `ψ ∈ (0, 1]` gives the
household strictly more than `ψ = 0`. -/
theorem lot_reject_N0 {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) (hcont : Continuous du)
    {γ A : ℝ} (hγ : 0 < γ) (h3 : A / du 0 < γ) :
    ∃ ψ, 0 < ψ ∧ ψ ≤ 1 ∧ lotH u γ 0 A 0 < lotH u γ 0 A ψ := by
  have h0 := hpos 0 le_rfl
  rw [div_lt_iff₀ h0] at h3
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (du 0 - A / γ)
    (by have : A / γ < du 0 := by rw [div_lt_iff₀ hγ]; linarith
        linarith)
  set ψ := min 1 (δ / (2 * γ)) with hψ
  have hψ0 : 0 < ψ := lt_min one_pos (by positivity)
  have hψ1 : ψ ≤ 1 := min_le_left _ _
  have hγψ : γ * ψ < δ := by
    have : ψ ≤ δ / (2 * γ) := min_le_right _ _
    have : γ * ψ ≤ γ * (δ / (2 * γ)) := mul_le_mul_of_nonneg_left this hγ.le
    have e : γ * (δ / (2 * γ)) = δ / 2 := by field_simp
    linarith
  have hd : A < γ * du (γ * ψ + 0) := by
    have := hball (x := γ * ψ + 0) (by
      rw [Real.dist_eq, sub_zero, add_zero, abs_of_pos (by positivity)]; exact hγψ)
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1
    have : A / γ < du (γ * ψ + 0) := by linarith
    rwa [div_lt_iff₀ hγ, mul_comm] at this
  refine ⟨ψ, hψ0, hψ1, ?_⟩
  have := lot_H_supergrad_lt hu hdu (A := A) hγ.ne' hψ0.ne (by norm_num)
    (by positivity : 0 ≤ γ * ψ + 0)
  nlinarith

/-- LS, pp. 1232-1233: by the second inequality of (29.6.3), `g′(1/Z) < A/u′(Zg(1/Z))`, `N = 1`
is not an equilibrium: at full employment consumption is `c = Zg(1/Z)`, the wage `w = g′(1/Z)`
and profits `c − w`, and some `ψ < 1` gives the household strictly more than `ψ = 1`. -/
theorem lot_reject_N1 {u du g dg : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hcont : Continuous du) (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) (hdgpos : ∀ x, 0 ≤ x → 0 < dg x) (hg0 : g 0 = 0)
    {Z A : ℝ} (hZ : 0 < Z) (h3 : dg (1 / Z) < A / du (Z * g (1 / Z)))
    (hdupos : 0 < du (Z * g (1 / Z))) :
    ∃ ψ, 0 ≤ ψ ∧ ψ < 1 ∧ lotH u (dg (1 / Z)) (Z * g (1 / Z) - dg (1 / Z)) A 1 <
      lotH u (dg (1 / Z)) (Z * g (1 / Z) - dg (1 / Z)) A ψ := by
  set w := dg (1 / Z)
  set c := Z * g (1 / Z)
  have hw : 0 < w := hdgpos _ (by positivity)
  have hc : 0 < c := by
    have := lot_strictMono hg hdg hdgpos le_rfl (by positivity : (0 : ℝ) < 1 / Z)
    rw [hg0] at this; positivity
  rw [lt_div_iff₀ hdupos] at h3
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (A / w - du c)
    (by have : du c < A / w := by rw [lt_div_iff₀ hw]; linarith
        linarith)
  set ε := min (1 / 2) (min (δ / (2 * w)) (c / w)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεδ : w * ε < δ := by
    have : ε ≤ δ / (2 * w) := (min_le_right _ _).trans (min_le_left _ _)
    have : w * ε ≤ w * (δ / (2 * w)) := mul_le_mul_of_nonneg_left this hw.le
    have e : w * (δ / (2 * w)) = δ / 2 := by field_simp
    linarith
  have hεc : w * ε ≤ c := by
    have : ε ≤ c / w := (min_le_right _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left this hw.le
    rwa [mul_div_cancel₀ _ hw.ne'] at this
  set ψ := 1 - ε
  have harg : w * ψ + (c - w) = c - w * ε := by simp only [ψ]; ring
  have hd : w * du (w * ψ + (c - w)) < A := by
    have := hball (x := w * ψ + (c - w)) (by
      rw [harg, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      exact hεδ)
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).2
    have : du (w * ψ + (c - w)) < A / w := by linarith
    rwa [lt_div_iff₀ hw, mul_comm] at this
  refine ⟨ψ, by simp only [ψ]; linarith, by simp only [ψ]; linarith, ?_⟩
  have := lot_H_supergrad_lt hu hdu (A := A) hw.ne' (show (1 : ℝ) ≠ ψ by simp only [ψ]; linarith)
    (by linarith : 0 ≤ w * 1 + (c - w)) (by rw [harg]; linarith)
  have hψ : 1 - ψ = ε := by simp only [ψ]; ring
  nlinarith

/-- LS, p. 1233: when `A = 0` the household "inelastically supplies one unit of labor": with a
positive wage and nonnegative profits, `ψ = 1` is strictly better than every `ψ ∈ [0, 1)`. -/
theorem lot_A0_full {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) {w P ψ : ℝ} (hw : 0 < w)
    (hP : 0 ≤ P) (hψ0 : 0 ≤ ψ) (hψ1 : ψ < 1) : lotH u w P 0 ψ < lotH u w P 0 1 := by
  simp only [lotH, mul_zero, sub_zero, mul_one]
  exact lot_strictMono hu hdu hpos (by positivity) (by nlinarith)

/-- A competitive wage at aggregate employment `N` (LS, pp. 1231-1233): `γ` if `N < Z`,
`g′(N/Z)` if `N > Z`, anything in `[g′(1), γ]` at the kink `N = Z`. -/
def LotWage (Z γ : ℝ) (dg : ℝ → ℝ) (N w : ℝ) : Prop :=
  (N < Z ∧ w = γ) ∨ (N = Z ∧ dg 1 ≤ w ∧ w ≤ γ) ∨ (Z < N ∧ w = dg (N / Z))

/-- LS, p. 1232: restrictions (29.6.3) "guarantee an interior solution": there are `N ∈ (0, 1)`
and a competitive wage `w` at `N` such that the household, receiving profits `F(N) − wN`,
chooses `ψ = N`. -/
theorem lot_interior_eq {u du g dg : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) (hcont : Continuous du)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : StrictAntiOn dg (Ici 0))
    (hdgpos : ∀ x, 0 ≤ x → 0 < dg x) (hdgc : Continuous dg) {γ Z A : ℝ} (hg0 : g 0 = 0)
    (hg1 : g 1 = γ) (hZ0 : 0 < Z) (hZ1 : Z < 1) (h3a : A / du 0 < γ)
    (h3b : dg (1 / Z) < A / du (Z * g (1 / Z))) :
    ∃ N w, 0 < N ∧ N < 1 ∧ LotWage Z γ dg N w ∧
      ∀ ψ, 0 ≤ ψ → ψ ≤ 1 →
        lotH u w (lotF Z γ g N - w * N) A ψ ≤ lotH u w (lotF Z γ g N - w * N) A N := by
  have hγ : 0 < γ := by
    have := lot_strictMono hg hdg hdgpos le_rfl zero_lt_one; rw [hg0, hg1] at this; exact this
  have hdg1 := lot_g_slope hg hdg hg0 hg1
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  -- optimality from the first-order condition `w u′(F(N)) = A`
  have hopt : ∀ N w, 0 ≤ w → 0 ≤ lotF Z γ g N - w * N → 0 ≤ N →
      w * du (lotF Z γ g N) = A → ∀ ψ, 0 ≤ ψ → ψ ≤ 1 →
        lotH u w (lotF Z γ g N - w * N) A ψ ≤ lotH u w (lotF Z γ g N - w * N) A N := by
    intro N w hw hP hN hfoc ψ hψ0 _
    have := lot_H_supergrad (A := A) hu hdu (w := w) (P := lotF Z γ g N - w * N) (ψ := ψ)
      (ψ₀ := N) (by nlinarith) (by nlinarith)
    have e : w * N + (lotF Z γ g N - w * N) = lotF Z γ g N := by ring
    rw [e, hfoc, sub_self, zero_mul, add_zero] at this
    exact this
  have hFZ : lotF Z γ g Z = Z * γ := by
    simp only [lotF, lt_irrefl, ↓reduceIte, div_self hZ0.ne', hg1]
  rcases le_or_gt (γ * du (γ * Z)) A with hA | hA
  · -- case (a): an `N ∈ (0, Z]` with `γu′(γN) = A`
    have h0 := hpos 0 le_rfl
    rw [div_lt_iff₀ h0] at h3a
    set k : ℝ → ℝ := fun N ↦ γ * du (γ * N) with hk
    have hkc : ContinuousOn k (Icc 0 Z) :=
      (continuous_const.mul (hcont.comp (continuous_const.mul continuous_id))).continuousOn
    obtain ⟨N, hNI, hNk⟩ := intermediate_value_Icc' hZ0.le hkc
      (show A ∈ Icc (k Z) (k 0) from ⟨hA, by simp only [hk, mul_zero]; linarith⟩)
    have hN0 : 0 < N := by
      rcases eq_or_lt_of_le hNI.1 with h | h
      · rw [← h] at hNk; simp only [hk, mul_zero] at hNk; linarith
      · exact h
    have hfoc : γ * du (γ * N) = A := hNk
    rcases eq_or_lt_of_le hNI.2 with h | h
    · refine ⟨N, γ, hN0, h ▸ hZ1, Or.inr (Or.inl ⟨h, hdg1.le, le_rfl⟩), ?_⟩
      rw [h] at hfoc ⊢
      exact hopt Z γ hγ.le (by rw [hFZ, mul_comm]; simp) hZ0.le
        (by rw [hFZ, mul_comm Z]; exact hfoc)
    · have hF : lotF Z γ g N = N * γ := by simp only [lotF, h, ↓reduceIte]
      refine ⟨N, γ, hN0, h.trans hZ1, Or.inl ⟨h, rfl⟩, ?_⟩
      refine hopt N γ hγ.le (by rw [hF]; simp [mul_comm]) hN0.le
        (by rw [hF, mul_comm N]; exact hfoc)
  · rcases le_or_gt (dg 1 * du (Z * γ)) A with hB | hB
    · -- case (b): the kink `N = Z`
      have hd := hpos (Z * γ) (by positivity)
      refine ⟨Z, A / du (Z * γ), hZ0, hZ1, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩), ?_⟩
      · rw [le_div_iff₀ hd]; exact hB
      · rw [div_le_iff₀ hd, mul_comm Z]; linarith
      · have hApos : 0 < A := lt_of_lt_of_le (mul_pos (hdgpos 1 zero_le_one) hd) hB
        refine hopt Z _ (div_nonneg hApos.le hd.le) ?_ hZ0.le ?_
        · rw [hFZ]
          have : A / du (Z * γ) ≤ γ := by rw [div_le_iff₀ hd, mul_comm Z]; linarith
          nlinarith
        · rw [hFZ, div_mul_cancel₀ _ hd.ne']
    · -- case (c): an `N ∈ (Z, 1)` with `g′(N/Z)u′(Zg(N/Z)) = A`
      set m : ℝ → ℝ := fun N ↦ dg (N / Z) * du (Z * g (N / Z)) with hm
      have hmc : ContinuousOn m (Icc Z 1) :=
        ((hdgc.comp (continuous_id.div_const Z)).mul
          (hcont.comp (continuous_const.mul (hgc.comp (continuous_id.div_const Z))))).continuousOn
      have hdu1 := hpos (Z * g (1 / Z)) (by
        have := lot_strictMono hg hdg hdgpos le_rfl (by positivity : (0 : ℝ) < 1 / Z)
        rw [hg0] at this; positivity)
      rw [lt_div_iff₀ hdu1] at h3b
      obtain ⟨N, hNI, hNm⟩ := intermediate_value_Icc' hZ1.le hmc
        (show A ∈ Icc (m 1) (m Z) from ⟨by simp only [hm, one_div] at h3b ⊢; linarith,
          by simp only [hm, div_self hZ0.ne', hg1]; linarith⟩)
      have hNZ : Z < N := by
        rcases eq_or_lt_of_le hNI.1 with h | h
        · rw [← h] at hNm; simp only [hm, div_self hZ0.ne', hg1] at hNm; linarith
        · exact h
      have hN1 : N < 1 := by
        rcases eq_or_lt_of_le hNI.2 with h | h
        · rw [h] at hNm; simp only [hm, one_div] at hNm h3b; linarith
        · exact h
      have hF : lotF Z γ g N = Z * g (N / Z) := by simp only [lotF, not_lt.2 hNZ.le, ↓reduceIte]
      have hx : 0 ≤ N / Z := div_nonneg (hZ0.trans hNZ).le hZ0.le
      refine ⟨N, dg (N / Z), hZ0.trans hNZ, hN1, Or.inr (Or.inr ⟨hNZ, rfl⟩), ?_⟩
      refine hopt N _ (hdgpos _ hx).le ?_ (hZ0.trans hNZ).le (by rw [hF]; exact hNm)
      -- profits are nonnegative: `g(x) ≥ xg′(x)`
      rw [hF]
      have := lot_supergrad_le hg hdg (le_refl (0 : ℝ)) hx
      rw [hg0] at this
      have e : dg (N / Z) * N = Z * (dg (N / Z) * (N / Z)) := by field_simp
      rw [e]
      nlinarith

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Layoff taxes in a model of employment lotteries

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.7 and §29.7.1,
pp. 1234-1239.

A new job has productivity `p₀`; each period it keeps its productivity with probability `ξ` and
otherwise draws `p ∼ G`; a layoff costs the firm `τ`. With `β ∈ (0, 1)`, `βξ < 1`.

* (29.7.1): for each `p`, given `Ṽ = ∫V dG`, `V(p) = max{p − w + β[ξV(p) + (1 − ξ)Ṽ], −τ}` has
  the unique solution `max{(p − w + β(1 − ξ)Ṽ)/(1 − βξ), −τ}` (`eq_29_7_1`): a reservation
  productivity.
* (29.7.2)-(29.7.5): the break-even wage, `V(p) = (p − p₀)/(1 − βξ)` above `p̄`, the integral
  `Ṽ = −τG(p̄) + ∫_{p ≥ p̄}(p − p₀)/(1 − βξ) dG` for a probability measure `G`, and
  `p̄ = p₀ − (1 − βξ)τ`.
* (29.7.6)-(29.7.9): the stationary masses of jobs and aggregate profits gross of taxes (the
  book's "last inequality" in (29.7.9) is an equality).
* (29.7.10)-(29.7.12): with `u = log`, `ψ* = 1/A − (Π + T)/w` is optimal (`eq_29_7_12`), and
  (29.7.11).
* `G` uniform on `[0, 1]`, `p₀ = 1`: (29.7.13)-(29.7.15) by interval integrals; a verification
  that `V`, `Ṽ` and `w(τ)` solve (29.7.1) with break-even (`lay_uniform_verify`); `N(τ)`, its
  derivative and **`dN/dτ|_{τ=0} = −β(1 − ξ)/A < 0`** (`lay_N_eq`, `lay_N_deriv`,
  `lay_N_deriv_zero`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology Set MeasureTheory

/-- LS, (29.7.1), p. 1235: for each `p`, with `a = p − w + β(1 − ξ)Ṽ`, the equation
`V = max{a + βξV, −τ}` has exactly one solution, `V = max{a/(1 − βξ), −τ}`. -/
theorem eq_29_7_1 {b τ : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (a : ℝ) :
    max (a / (1 - b)) (-τ) = max (a + b * max (a / (1 - b)) (-τ)) (-τ) ∧
      ∀ V, V = max (a + b * V) (-τ) → V = max (a / (1 - b)) (-τ) := by
  have h1b : 0 < 1 - b := by linarith
  have key : ∀ V, V = max (a + b * V) (-τ) ↔ V = max (a / (1 - b)) (-τ) := by
    intro V
    have e : a / (1 - b) * (1 - b) = a := div_mul_cancel₀ a h1b.ne'
    constructor
    · intro hV
      rcases le_total (a + b * V) (-τ) with h | h
      · rw [max_eq_right h] at hV
        rw [hV, max_eq_right]
        rw [div_le_iff₀ h1b]; rw [hV] at h; nlinarith
      · rw [max_eq_left h] at hV
        rw [max_eq_left]
        · rw [eq_div_iff h1b.ne']; linarith
        · rw [le_div_iff₀ h1b]; nlinarith
    · intro hV
      rcases le_total (a / (1 - b)) (-τ) with h | h
      · rw [max_eq_right h] at hV
        rw [hV, max_eq_right]
        rw [div_le_iff₀ h1b] at h; nlinarith
      · rw [max_eq_left h] at hV
        rw [hV, max_eq_left]
        · field_simp; ring
        · rw [le_div_iff₀ h1b] at h; nlinarith
  exact ⟨(key _).2 rfl, fun V hV ↦ (key V).1 hV⟩

/-- LS, p. 1235: the solution of (29.7.1) has the reservation form: the job is kept
(`V(p) > −τ`) exactly when `p − w + β(1 − ξ)Ṽ > −(1 − βξ)τ`. -/
theorem lay_reservation {b τ a : ℝ} (hb1 : b < 1) :
    -τ < max (a / (1 - b)) (-τ) ↔ -(1 - b) * τ < a := by
  have h1b : 0 < 1 - b := by linarith
  rw [lt_max_iff, lt_div_iff₀ h1b]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (lt_irrefl _)
  · intro h; left; linarith

/-- LS, (29.7.2), p. 1235: if new hires exactly break even, `V(p₀) = 0` in the continuation
branch, then `w = p₀ + β(1 − ξ)Ṽ`. -/
theorem eq_29_7_2 {β ξ p₀ w Vt : ℝ} (h : p₀ - w + β * (ξ * 0 + (1 - ξ) * Vt) = 0) :
    w = p₀ + β * (1 - ξ) * Vt := by linarith

/-- LS, (29.7.3), p. 1236: above the reservation productivity,
`V(p) = p − w + β[ξV(p) + (1 − ξ)Ṽ]`, which with (29.7.2) gives `V(p) = (p − p₀)/(1 − βξ)`; the
successive substitution `V = (1 + βξ)[p − w + β(1 − ξ)Ṽ] + β²ξ²V` holds along the way. -/
theorem eq_29_7_3 {β ξ p p₀ w Vt V : ℝ} (hβξ : β * ξ < 1)
    (hV : V = p - w + β * (ξ * V + (1 - ξ) * Vt)) (h2 : w = p₀ + β * (1 - ξ) * Vt) :
    V = (1 + β * ξ) * (p - w + β * (1 - ξ) * Vt) + β ^ 2 * ξ ^ 2 * V ∧
      V = (p - p₀) / (1 - β * ξ) := by
  refine ⟨by linear_combination (1 + β * ξ) * hV, ?_⟩
  rw [eq_div_iff (by linarith)]
  rw [h2] at hV
  linarith

/-- LS, (29.7.5), p. 1236: at the reservation productivity `V(p̄) = −τ` in the continuation
branch, so with (29.7.2), `p̄ = p₀ − (1 − βξ)τ`. -/
theorem eq_29_7_5 {β ξ p₀ w Vt τ pbar : ℝ}
    (h : pbar - w + β * (ξ * -τ + (1 - ξ) * Vt) = -τ) (h2 : w = p₀ + β * (1 - ξ) * Vt) :
    pbar = p₀ - (1 - β * ξ) * τ := by
  rw [h2] at h; linarith

/-- LS, (29.7.4), p. 1236: for a probability measure `G` with a mean, `V(p) =
max{(p − p₀)/(1 − βξ), −τ}` and `p̄ = p₀ − (1 − βξ)τ`,
`Ṽ = ∫V dG = −τG(p < p̄) + ∫_{p ≥ p̄}(p − p₀)/(1 − βξ) dG`. -/
theorem eq_29_7_4 {G : Measure ℝ} [IsProbabilityMeasure G] (hint : Integrable id G)
    {β ξ p₀ τ : ℝ} (hβξ : β * ξ < 1) :
    ∫ p, max ((p - p₀) / (1 - β * ξ)) (-τ) ∂G =
      -τ * G.real (Iio (p₀ - (1 - β * ξ) * τ)) +
        ∫ p in Ici (p₀ - (1 - β * ξ) * τ), (p - p₀) / (1 - β * ξ) ∂G := by
  classical
  have h1 : 0 < 1 - β * ξ := by linarith
  set pb := p₀ - (1 - β * ξ) * τ
  have hpw : (fun p ↦ max ((p - p₀) / (1 - β * ξ)) (-τ)) =
      (Iio pb).piecewise (fun _ ↦ -τ) (fun p ↦ (p - p₀) / (1 - β * ξ)) := by
    funext p
    by_cases hp : p < pb
    · rw [Set.piecewise_eq_of_mem (Iio pb) _ _ (Set.mem_Iio.2 hp), max_eq_right]
      rw [div_le_iff₀ h1]; simp only [pb] at hp; nlinarith
    · rw [Set.piecewise_eq_of_notMem (Iio pb) _ _ (fun h ↦ hp (Set.mem_Iio.1 h)), max_eq_left]
      rw [le_div_iff₀ h1]; simp only [pb, not_lt] at hp; nlinarith
  have hint' : Integrable (fun p ↦ (p - p₀) / (1 - β * ξ)) G :=
    (hint.sub (integrable_const p₀)).div_const _
  rw [hpw, integral_piecewise measurableSet_Iio (integrable_const _).integrableOn
    hint'.integrableOn, setIntegral_const, compl_Iio, smul_eq_mul, mul_comm]

/-- LS, (29.7.6), p. 1236: the mass of jobs still at `p₀`, `μ∑ᵢξⁱ = μ/(1 − ξ)`. -/
theorem eq_29_7_6 {μ ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    μ * ∑' i : ℕ, ξ ^ i = μ / (1 - ξ) := by
  rw [tsum_geometric_of_lt_one hξ0 hξ1]; ring

/-- LS, (29.7.7), p. 1236: the mass of jobs that have redrawn and still operate,
`∑ᵢξⁱμ(1 − ξ)[1 − G(p̄)]∑ⱼ(ξ + (1 − ξ)[1 − G(p̄)])ʲ = μ[1 − G(p̄)]/((1 − ξ)G(p̄))`. -/
theorem eq_29_7_7 {μ ξ Gb : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hG0 : 0 < Gb) (hG1 : Gb ≤ 1) :
    ∑' i : ℕ, ξ ^ i * μ * (1 - ξ) * (1 - Gb) * ∑' j : ℕ, (ξ + (1 - ξ) * (1 - Gb)) ^ j =
      μ * (1 - Gb) / ((1 - ξ) * Gb) := by
  have hr0 : 0 ≤ ξ + (1 - ξ) * (1 - Gb) := by
    have : 0 ≤ 1 - ξ := by linarith
    have : 0 ≤ 1 - Gb := by linarith
    positivity
  have hr1 : ξ + (1 - ξ) * (1 - Gb) < 1 := by nlinarith
  rw [tsum_geometric_of_lt_one hr0 hr1]
  simp_rw [mul_assoc]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hξ0 hξ1]
  have : (1 - ξ) ≠ 0 := by linarith
  have : 1 - (ξ + (1 - ξ) * (1 - Gb)) = (1 - ξ) * Gb := by ring
  rw [this]
  field_simp

/-- LS, (29.7.8), p. 1237: adding (29.7.6) and (29.7.7) to the total mass `N` gives
`μ = NG(p̄)(1 − ξ)`. -/
theorem eq_29_7_8 {μ ξ Gb N : ℝ} (hξ1 : ξ < 1) (hG0 : 0 < Gb)
    (hN : N = μ / (1 - ξ) + μ * (1 - Gb) / ((1 - ξ) * Gb)) : μ = N * Gb * (1 - ξ) := by
  have : (1 - ξ) ≠ 0 := by linarith
  rw [hN]; field_simp; ring

/-- LS, (29.7.9), p. 1237: profits gross of layoff taxes,
`Π + T = μ/(1 − ξ)(p₀ − w) + μ(1 − G)/((1 − ξ)G) ∫_{p̄}(p − w)/(1 − G) dG = N[G(p₀ − w) +
∫_{p̄}(p − w) dG]`, with `I = ∫_{p̄}(p − w) dG`; the last step is an *equality* by (29.7.8). -/
theorem eq_29_7_9 {μ ξ Gb N p₀ w I : ℝ} (hξ1 : ξ < 1) (hG0 : 0 < Gb) (hG1 : Gb < 1)
    (h8 : μ = N * Gb * (1 - ξ)) :
    μ / (1 - ξ) * (p₀ - w) + μ * (1 - Gb) / ((1 - ξ) * Gb) * (I / (1 - Gb)) =
      N * (Gb * (p₀ - w) + I) := by
  have : (1 - ξ) ≠ 0 := by linarith
  have : (1 - Gb) ≠ 0 := by linarith
  rw [h8]; field_simp

/-- LS, (29.7.10)-(29.7.12), pp. 1237-1238: with `u = log`, wage `w > 0` and income `P = Π + T`,
if `ψ* = 1/A − P/w ∈ [0, 1]` then `ψ*` maximises `log(ψw + P) − ψA` over all `ψ` with positive
consumption; and `ψ*` is the solution of the interior first-order condition
`w/(ψw + P) = A`. -/
theorem eq_29_7_12 {A w P : ℝ} (hA : 0 < A) (hw : 0 < w) :
    (∀ ψ, 0 < ψ * w + P →
      Real.log (ψ * w + P) - ψ * A ≤
        Real.log ((1 / A - P / w) * w + P) - (1 / A - P / w) * A) ∧
    ∀ ψ, 0 < ψ * w + P → (w / (ψ * w + P) = A ↔ ψ = 1 / A - P / w) := by
  have hs : (1 / A - P / w) * w + P = w / A := by field_simp; ring
  refine ⟨fun ψ hψ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [hs]
    have hx : 0 < w / A := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hψ hx)
    rw [Real.log_div hψ.ne' hx.ne'] at h
    have e : (ψ * w + P) / (w / A) - 1 = (ψ - (1 / A - P / w)) * A := by field_simp; ring
    rw [e] at h
    have : (1 / A - P / w) * A = 1 - P * A / w := by field_simp
    nlinarith
  · rw [div_eq_iff hψ.ne']
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp; ring

/-- LS, (29.7.11), p. 1237: with (29.7.9), `∫_{p̄}(p − w) dG = ∫_{p̄}p dG − w(1 − G(p̄))`,
consumption is `c* = Nw + Π + T = N[G(p̄)p₀ + ∫_{p̄}p dG]`. -/
theorem eq_29_7_11 {N w Gb p₀ Ip PT : ℝ}
    (h9 : PT = N * (Gb * (p₀ - w) + (Ip - w * (1 - Gb)))) :
    N * w + PT = N * (Gb * p₀ + Ip) := by
  rw [h9]; ring

/-- The reservation productivity (29.7.5) with `p₀ = 1`: `p̄(τ) = 1 − (1 − βξ)τ`. -/
def layPbar (β ξ τ : ℝ) : ℝ := 1 - (1 - β * ξ) * τ

/-- The equilibrium wage (29.7.15): `w(τ) = 1 − β(1 − ξ)τ[1 − (1 − βξ)τ/2]`. -/
noncomputable def layW (β ξ τ : ℝ) : ℝ := 1 - β * (1 - ξ) * τ * (1 - (1 - β * ξ) * τ / 2)

/-- Equilibrium employment `N(τ) = 2w(τ)/(A[2p̄(τ) + 1 − p̄(τ)²])` (LS, p. 1239). -/
noncomputable def layN (A β ξ τ : ℝ) : ℝ :=
  2 * layW β ξ τ / (A * (2 * layPbar β ξ τ + 1 - layPbar β ξ τ ^ 2))

/-- LS, (29.7.13), p. 1239: with `G` uniform on `[0, 1]`, `p₀ = 1` and
`p̄ = 1 − (1 − βξ)τ ∈ [0, 1]`,
`Ṽ = ∫₀¹ max{(p − 1)/(1 − βξ), −τ} dp = −τp̄ + ((1 + p̄)/2 − 1)(1 − p̄)/(1 − βξ)`. -/
theorem eq_29_7_13 {β ξ τ : ℝ} (hβξ : β * ξ < 1) (hp0 : 0 ≤ layPbar β ξ τ)
    (hp1 : layPbar β ξ τ ≤ 1) :
    ∫ p in (0 : ℝ)..1, max ((p - 1) / (1 - β * ξ)) (-τ) =
      -τ * layPbar β ξ τ + ((1 + layPbar β ξ τ) / 2 - 1) * (1 - layPbar β ξ τ) /
        (1 - β * ξ) := by
  have h1 : 0 < 1 - β * ξ := by linarith
  set pb := layPbar β ξ τ with hpb
  have hcont : Continuous fun p : ℝ ↦ max ((p - 1) / (1 - β * ξ)) (-τ) :=
    ((continuous_id.sub continuous_const).div_const _).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := pb)
    (hcont.intervalIntegrable 0 pb) (hcont.intervalIntegrable pb 1)]
  have e1 : ∫ p in (0 : ℝ)..pb, max ((p - 1) / (1 - β * ξ)) (-τ) = ∫ _ in (0 : ℝ)..pb, -τ := by
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le hp0] at hp
    rw [max_eq_right]
    rw [div_le_iff₀ h1]; simp only [hpb, layPbar] at hp; nlinarith [hp.2]
  have e2 : ∫ p in pb..1, max ((p - 1) / (1 - β * ξ)) (-τ) =
      ∫ p in pb..1, (p - 1) / (1 - β * ξ) := by
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le hp1] at hp
    rw [max_eq_left]
    rw [le_div_iff₀ h1]; simp only [hpb, layPbar] at hp; nlinarith [hp.1]
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun _ ↦ (1 : ℝ))
      (continuous_id'.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- LS, (29.7.14), p. 1239: `∫_{p̄}^1 (p − w) dp = (1 − p̄²)/2 − w(1 − p̄)`, so (29.7.9) with
`G(p̄) = p̄` and `p₀ = 1` reads `Π + T = N[p̄ + (1 − p̄)(1 + p̄)/2 − w]`. -/
theorem eq_29_7_14 {N w pb : ℝ} :
    ∫ p in pb..1, (p - w) = (1 - pb ^ 2) / 2 - w * (1 - pb) ∧
      N * (pb * (1 - w) + ((1 - pb ^ 2) / 2 - w * (1 - pb))) =
        N * (pb + (1 - pb) * ((1 + pb) / 2) - w) := by
  refine ⟨?_, by ring⟩
  rw [intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun _ ↦ w)
    (continuous_id'.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- LS, (29.7.15), p. 1239: from (29.7.2) and (29.7.13),
`w = 1 + β(1 − ξ)[−τp̄ − (1 − p̄)²/(2(1 − βξ))]`, which with `p̄ = 1 − (1 − βξ)τ` is
`w(τ) = 1 − β(1 − ξ)τ[1 − (1 − βξ)τ/2]`. -/
theorem eq_29_7_15 {β ξ τ : ℝ} (hβξ : β * ξ < 1) :
    1 + β * (1 - ξ) * (-τ * layPbar β ξ τ + ((1 + layPbar β ξ τ) / 2 - 1) *
        (1 - layPbar β ξ τ) / (1 - β * ξ)) =
      1 + β * (1 - ξ) * (-τ * layPbar β ξ τ - (1 - layPbar β ξ τ) ^ 2 / (2 * (1 - β * ξ))) ∧
    1 + β * (1 - ξ) * (-τ * layPbar β ξ τ - (1 - layPbar β ξ τ) ^ 2 / (2 * (1 - β * ξ))) =
      layW β ξ τ := by
  have : (1 - β * ξ) ≠ 0 := by linarith
  refine ⟨by field_simp; ring, ?_⟩
  simp only [layW, layPbar]
  field_simp
  ring

/-- LS, pp. 1235-1239, a verification: with `G` uniform on `[0, 1]`, `p₀ = 1`, `τ ≥ 0` and
`p̄(τ) ∈ [0, 1]`, the value `V(p) = max{(p − 1)/(1 − βξ), −τ}` with `Ṽ = ∫₀¹V` and the wage
`w(τ)` solves the Bellman equation (29.7.1) at every `p`, and new hires break even, `V(1) = 0`. -/
theorem lay_uniform_verify {β ξ τ : ℝ} (hβ0 : 0 ≤ β) (hξ0 : 0 ≤ ξ) (hβξ : β * ξ < 1)
    (hτ : 0 ≤ τ) (hp0 : 0 ≤ layPbar β ξ τ) (hp1 : layPbar β ξ τ ≤ 1) (p : ℝ) :
    max ((p - 1) / (1 - β * ξ)) (-τ) =
        max (p - layW β ξ τ + β * (ξ * max ((p - 1) / (1 - β * ξ)) (-τ) +
          (1 - ξ) * ∫ p' in (0 : ℝ)..1, max ((p' - 1) / (1 - β * ξ)) (-τ))) (-τ) ∧
      max ((1 - 1) / (1 - β * ξ)) (-τ) = 0 := by
  have h1 : 0 < 1 - β * ξ := by linarith
  have hw : layW β ξ τ = 1 + β * (1 - ξ) *
      ∫ p' in (0 : ℝ)..1, max ((p' - 1) / (1 - β * ξ)) (-τ) := by
    rw [eq_29_7_13 hβξ hp0 hp1, (eq_29_7_15 hβξ).1, (eq_29_7_15 hβξ).2]
  refine ⟨?_, by rw [sub_self, zero_div, max_eq_left (by linarith)]⟩
  have hsol := (eq_29_7_1 (τ := τ) (mul_nonneg hβ0 hξ0) hβξ (p - 1)).1
  rw [hw]
  convert hsol using 2
  ring

/-- LS, p. 1239: substituting (29.7.14) into (29.7.12) with `ψ* = N`:
`N = 1/A − N[p̄ + (1 − p̄)(1 + p̄)/2 − w]/w` iff `N = 2w/(A[2p̄ + 1 − p̄²])`. -/
theorem lay_N_eq {A w pb N : ℝ} (hA : 0 < A) (hw : 0 < w) (hD : 0 < 2 * pb + 1 - pb ^ 2) :
    N = 1 / A - N * (pb + (1 - pb) * ((1 + pb) / 2) - w) / w ↔
      N = 2 * w / (A * (2 * pb + 1 - pb ^ 2)) := by
  rw [eq_div_iff (by positivity)]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- LS, p. 1239: the derivative of equilibrium employment,
`N′(τ) = (−2β(1 − ξ)p̄[2p̄ + 1 − p̄²] + 4(1 − βξ)[1 − p̄]w)/(A[2p̄ + 1 − p̄²]²)`. -/
theorem lay_N_deriv {A β ξ τ : ℝ} (hA : 0 < A)
    (hD : 2 * layPbar β ξ τ + 1 - layPbar β ξ τ ^ 2 ≠ 0) :
    HasDerivAt (layN A β ξ) ((-2 * β * (1 - ξ) * layPbar β ξ τ *
        (2 * layPbar β ξ τ + 1 - layPbar β ξ τ ^ 2) +
        4 * (1 - β * ξ) * (1 - layPbar β ξ τ) * layW β ξ τ) /
      (A * (2 * layPbar β ξ τ + 1 - layPbar β ξ τ ^ 2) ^ 2)) τ := by
  have hp : HasDerivAt (layPbar β ξ) (-(1 - β * ξ)) τ :=
    (((hasDerivAt_id' τ).const_mul (1 - β * ξ)).const_sub 1).congr_deriv (by ring)
  have hw : HasDerivAt (layW β ξ) (-(β * (1 - ξ) * layPbar β ξ τ)) τ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ β * (1 - ξ) * t * (1 - (1 - β * ξ) * t / 2))
        (β * (1 - ξ) * 1 * (1 - (1 - β * ξ) * τ / 2) +
          β * (1 - ξ) * τ * (-((1 - β * ξ) * 1 / 2))) τ :=
      ((hasDerivAt_id' τ).const_mul (β * (1 - ξ))).mul
        ((((hasDerivAt_id' τ).const_mul (1 - β * ξ)).div_const 2).const_sub 1)
    refine (h1.const_sub 1).congr_deriv ?_
    simp only [layPbar]; ring
  have hD' : HasDerivAt (fun t ↦ A * (2 * layPbar β ξ t + 1 - layPbar β ξ t ^ 2))
      (A * (2 * -(1 - β * ξ) - 2 * layPbar β ξ τ * -(1 - β * ξ))) τ := by
    have := (((hp.const_mul 2).add_const 1).sub (hp.pow 2)).const_mul A
    refine this.congr_deriv ?_
    push_cast; ring
  have hN := (hw.const_mul 2).div hD' (mul_ne_zero hA.ne' hD)
  refine hN.congr_deriv ?_
  field_simp
  ring

/-- LS, p. 1239: at `τ = 0`, `p̄(0) = 1`, `w(0) = 1` and
`dN/dτ|_{τ=0} = −β(1 − ξ)/A < 0`: employment falls when a layoff tax is introduced. -/
theorem lay_N_deriv_zero {A β ξ : ℝ} (hA : 0 < A) (hβ : 0 < β) (hξ : ξ < 1) :
    HasDerivAt (layN A β ξ) (-(β * (1 - ξ)) / A) 0 ∧ -(β * (1 - ξ)) / A < 0 := by
  have hp : layPbar β ξ 0 = 1 := by simp [layPbar]
  have hw : layW β ξ 0 = 1 := by simp [layW]
  have hD : 2 * layPbar β ξ 0 + 1 - layPbar β ξ 0 ^ 2 ≠ 0 := by rw [hp]; norm_num
  refine ⟨(lay_N_deriv hA hD).congr_deriv ?_, ?_⟩
  · rw [hp, hw]; field_simp; ring
  · have : 0 < β * (1 - ξ) := mul_pos hβ (by linarith)
    exact div_neg_of_neg_of_pos (by linarith) hA

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# An island model with layoff taxes

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.7.2,
pp. 1242-1244.

Each job is an island; a worker earns `p − z` (net of the forgone leisure `z`), keeps `p` with
probability `ξ` and otherwise draws `p′ ∼ G`; leaving costs `τ` and takes `T ≥ 1` periods, after
which the worker starts at `p₀`. Productivity states form a finite type `P` with productivities
`p : P → ℝ`, a probability vector `g` for `G`, and a state `k₀` with productivity `p₀` (the book
allows a general `G`; finiteness gives existence by Banach's theorem in finite dimensions, and
the proofs are otherwise those of the book).

* (29.7.16): the Bellman operator is a `β`-contraction, so `V(·; τ)` exists and is unique
  (`layIsland_contracting`, `eq_29_7_16`).
* (29.7.17)-(29.7.18): `β(1 − ξ)Ṽ = (1 − βξ)V(p₀) + z − p₀` and
  `p̄ = p₀ − (1 − βξ)[τ + (1 − βᵀ)V(p₀)]` (`eq_29_7_17`, `eq_29_7_18`); with `T = 0` this is
  (29.7.5) (`lay_island_T0`).
* (29.7.19): keeping the old decision rule bounds the loss from a higher tax,
  `V(p; τ′) ≥ V(p; τ) − ∑ᵢβ^{iT}Δτ`, strictly at `p₀` when the worker stays there
  (`eq_29_7_19`, `eq_29_7_19_strict`).
* The theorem on p. 1243: the reservation productivity (29.7.18) is **strictly decreasing** in
  the layoff tax (`lay_island_pbar_anti`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

variable {P : Type*} [Fintype P]

/-- The right side of (29.7.16) (LS, p. 1242): `V(k) = max{p_k − z + β[ξV(k) + (1 − ξ)∑ⱼgⱼVⱼ],
−τ + βᵀV(k₀)}`. -/
def layIslandT (p g : P → ℝ) (k₀ : P) (z β ξ τ : ℝ) (T : ℕ) (V : P → ℝ) : P → ℝ :=
  fun k ↦ max (p k - z + β * (ξ * V k + (1 - ξ) * ∑ j, g j * V j)) (-τ + β ^ T * V k₀)

/-- The operator (29.7.16) is monotone. -/
theorem layIsland_monotone {p g : P → ℝ} (hg0 : ∀ j, 0 ≤ g j) (k₀ : P) (z τ : ℝ) {β ξ : ℝ}
    (hβ0 : 0 ≤ β) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (T : ℕ) :
    Monotone (layIslandT p g k₀ z β ξ τ T) := by
  intro V W hVW k
  refine max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hVW k) hξ0) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun j _ ↦ mul_le_mul_of_nonneg_left (hVW j) (hg0 j)) (by linarith))) hβ0))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hVW k₀) (pow_nonneg hβ0 T)))

/-- The operator (29.7.16) is a `β`-contraction in the sup norm when `T ≥ 1`. -/
theorem layIsland_contracting {p g : P → ℝ} (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∑ j, g j = 1)
    (k₀ : P) (z τ : ℝ) {β ξ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) : ContractingWith β.toNNReal (layIslandT p g k₀ z β ξ τ T) := by
  refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  rw [Real.coe_toNNReal β hβ0]
  refine (dist_pi_le_iff (by positivity)).2 fun k ↦ ?_
  rw [Real.dist_eq]
  simp only [layIslandT]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have hE : |∑ j, g j * V j - ∑ j, g j * W j| ≤ dist V W := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ j, (g j * V j - g j * W j)| ≤ ∑ j, |g j * V j - g j * W j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, g j * dist V W := Finset.sum_le_sum fun j _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hg0 j), ← Real.dist_eq]
            exact mul_le_mul_of_nonneg_left (dist_le_pi_dist V W j) (hg0 j)
        _ = dist V W := by rw [← Finset.sum_mul, hg1, one_mul]
    have hk : |V k - W k| ≤ dist V W := by rw [← Real.dist_eq]; exact dist_le_pi_dist V W k
    have e : p k - z + β * (ξ * V k + (1 - ξ) * ∑ j, g j * V j) -
        (p k - z + β * (ξ * W k + (1 - ξ) * ∑ j, g j * W j)) =
        β * (ξ * (V k - W k) + (1 - ξ) * (∑ j, g j * V j - ∑ j, g j * W j)) := by ring
    rw [e, abs_mul, abs_of_nonneg hβ0]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hβ0
    rw [abs_mul, abs_mul, abs_of_nonneg hξ0, abs_of_nonneg (by linarith : 0 ≤ 1 - ξ)]
    nlinarith [mul_le_mul_of_nonneg_left hk hξ0,
      mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ 1 - ξ)]
  · have hk : |V k₀ - W k₀| ≤ dist V W := by rw [← Real.dist_eq]; exact dist_le_pi_dist V W k₀
    have e : -τ + β ^ T * V k₀ - (-τ + β ^ T * W k₀) = β ^ T * (V k₀ - W k₀) := by ring
    rw [e, abs_mul, abs_of_nonneg (pow_nonneg hβ0 T)]
    have hbT : β ^ T ≤ β := by
      calc β ^ T ≤ β ^ 1 := pow_le_pow_of_le_one hβ0 hβ1.le hT
        _ = β := pow_one β
    exact (mul_le_mul_of_nonneg_left hk (pow_nonneg hβ0 T)).trans
      (mul_le_mul_of_nonneg_right hbT dist_nonneg)

/-- LS, (29.7.16), p. 1242: for every layoff tax `τ`, the Bellman equation of the island model
with layoff taxes has a unique solution `V(·; τ)` (with `T ≥ 1`). -/
theorem eq_29_7_16 {p g : P → ℝ} (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∑ j, g j = 1) (k₀ : P)
    (z τ : ℝ) {β ξ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {T : ℕ}
    (hT : 1 ≤ T) : ∃! V : P → ℝ, layIslandT p g k₀ z β ξ τ T V = V := by
  have hf := layIsland_contracting (p := p) hg0 hg1 k₀ z τ hβ0 hβ1 hξ0 hξ1 hT
  have : Nonempty (P → ℝ) := ⟨0⟩
  exact ⟨_, hf.fixedPoint_isFixedPt, fun V hV ↦ hf.fixedPoint_unique hV⟩

/-- LS, (29.7.17), p. 1243: if workers stay at `p₀`,
`V(p₀) = p₀ − z + β[ξV(p₀) + (1 − ξ)Ṽ]` gives `β(1 − ξ)Ṽ = (1 − βξ)V(p₀) + z − p₀`. -/
theorem eq_29_7_17 {p₀ z β ξ V₀ Vt : ℝ} (h : V₀ = p₀ - z + β * (ξ * V₀ + (1 - ξ) * Vt)) :
    β * (1 - ξ) * Vt = (1 - β * ξ) * V₀ + z - p₀ := by linarith

/-- LS, (29.7.18), p. 1243: at the reservation productivity `p̄`, staying and leaving are equally
good, `V(p̄) = −τ + βᵀV(p₀)`; with (29.7.17),
`p̄ = p₀ − (1 − βξ)[τ + (1 − βᵀ)V(p₀)]`. -/
theorem eq_29_7_18 {p₀ z β ξ τ V₀ Vt pbar : ℝ} {T : ℕ}
    (h : pbar - z + β * (ξ * (-τ + β ^ T * V₀) + (1 - ξ) * Vt) = -τ + β ^ T * V₀)
    (h17 : β * (1 - ξ) * Vt = (1 - β * ξ) * V₀ + z - p₀) :
    pbar = p₀ - (1 - β * ξ) * (τ + (1 - β ^ T) * V₀) := by
  linear_combination h - h17

/-- LS, p. 1243: if moving were instantaneous, `T = 0`, (29.7.18) is (29.7.5). -/
theorem lay_island_T0 {p₀ β ξ τ V₀ : ℝ} :
    p₀ - (1 - β * ξ) * (τ + (1 - β ^ 0) * V₀) = p₀ - (1 - β * ξ) * τ := by simp

/-- LS, (29.7.19), p. 1243: under the higher tax `τ′ = τ + Δτ` the worker can keep the decision
rule of `τ`, paying at most `Δτ` every `T` periods: `∑ᵢβ^{iT}Δτ = Δτ/(1 − βᵀ)` and
`V(p; τ′) ≥ V(p; τ) − Δτ/(1 − βᵀ)` for every `p`. -/
theorem eq_29_7_19 {p g : P → ℝ} (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∑ j, g j = 1) {k₀ : P}
    {z τ τ' β ξ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {T : ℕ}
    (hT : 1 ≤ T) (hττ' : τ ≤ τ') {V V' : P → ℝ} (hV : layIslandT p g k₀ z β ξ τ T V = V)
    (hV' : layIslandT p g k₀ z β ξ τ' T V' = V') :
    ∑' i : ℕ, β ^ (i * T) * (τ' - τ) = (τ' - τ) / (1 - β ^ T) ∧
      ∀ k, V k - (τ' - τ) / (1 - β ^ T) ≤ V' k := by
  have hbT1 : β ^ T < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
  have hbT0 : 0 ≤ β ^ T := pow_nonneg hβ0 T
  refine ⟨?_, ?_⟩
  · simp_rw [mul_comm _ T, pow_mul]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hbT0 hbT1]
    ring
  set K := (τ' - τ) / (1 - β ^ T) with hK
  have hK0 : 0 ≤ K := div_nonneg (by linarith) (by linarith)
  have hKτ : (τ' - τ) = K * (1 - β ^ T) := by
    have : (1 - β ^ T) ≠ 0 := by linarith
    rw [hK]; field_simp
  set W : P → ℝ := fun k ↦ V k - K with hW
  have hinv : ∀ U, W ≤ U → W ≤ layIslandT p g k₀ z β ξ τ' T U := by
    intro U hU k
    refine le_trans ?_ (layIsland_monotone hg0 k₀ z τ' hβ0 hξ0 hξ1 T hU k)
    have hsum : ∑ j, g j * W j = ∑ j, g j * V j - K := by
      simp only [hW, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hg1, one_mul]
    have hVk : V k = max (p k - z + β * (ξ * V k + (1 - ξ) * ∑ j, g j * V j))
        (-τ + β ^ T * V k₀) := (congrFun hV k).symm
    have hBW : layIslandT p g k₀ z β ξ τ' T W k =
        max (p k - z + β * (ξ * V k + (1 - ξ) * ∑ j, g j * V j) - β * K)
          (-τ + β ^ T * V k₀ - K) := by
      simp only [layIslandT]
      rw [hsum]
      have e1 : p k - z + β * (ξ * W k + (1 - ξ) * (∑ j, g j * V j - K)) =
          p k - z + β * (ξ * V k + (1 - ξ) * ∑ j, g j * V j) - β * K := by
        simp only [hW]; ring
      have e2 : -τ' + β ^ T * W k₀ = -τ + β ^ T * V k₀ - K := by
        simp only [hW]; linear_combination -hKτ
      rw [e1, e2]
    rw [hBW]
    change V k - K ≤ _
    conv_lhs => rw [hVk]
    rw [← max_sub_sub_right]
    have : β * K ≤ K := mul_le_of_le_one_left hK0 hβ1.le
    exact max_le_max (by linarith) le_rfl
  have hf := layIsland_contracting (p := p) hg0 hg1 k₀ z τ' hβ0 hβ1 hξ0 hξ1 hT
  have hmem := island_fixedPoint_mem hf (s := {U | W ≤ U})
    (isClosed_le continuous_const continuous_id) (fun U hU ↦ hinv U hU) (le_refl W) hV'
  exact fun k ↦ hmem k

/-- LS, p. 1243, the strict version of (29.7.19) at `p₀` ("it cannot be optimal to constantly
move"): if under `τ` the worker stays at `p₀` and `τ < τ′`, then
`V(p₀; τ′) > V(p₀; τ) − Δτ/(1 − βᵀ)`. -/
theorem eq_29_7_19_strict {p g : P → ℝ} (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∑ j, g j = 1) {k₀ : P}
    {z τ τ' β ξ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {T : ℕ}
    (hT : 1 ≤ T) (hττ' : τ < τ') {V V' : P → ℝ} (hV : layIslandT p g k₀ z β ξ τ T V = V)
    (hV' : layIslandT p g k₀ z β ξ τ' T V' = V')
    (hstay : V k₀ = p k₀ - z + β * (ξ * V k₀ + (1 - ξ) * ∑ j, g j * V j)) :
    V k₀ - (τ' - τ) / (1 - β ^ T) < V' k₀ := by
  have hbT1 : β ^ T < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
  set K := (τ' - τ) / (1 - β ^ T) with hK
  have hK0 : 0 < K := div_pos (by linarith) (by linarith)
  have hbound := (eq_29_7_19 hg0 hg1 hβ0 hβ1 hξ0 hξ1 hT hττ'.le hV hV').2
  have hsum : ∑ j, g j * V j - K ≤ ∑ j, g j * V' j := by
    have : ∑ j, g j * (V j - K) ≤ ∑ j, g j * V' j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbound j) (hg0 j)
    simpa [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hg1] using this
  have hk := congrFun hV' k₀
  simp only [layIslandT] at hk
  have hstay' : p k₀ - z + β * (ξ * V' k₀ + (1 - ξ) * ∑ j, g j * V' j) ≤ V' k₀ := by
    exact (le_max_left _ (-τ' + β ^ T * V' k₀)).trans_eq hk
  have h1 : ξ * (V k₀ - K) ≤ ξ * V' k₀ := mul_le_mul_of_nonneg_left (hbound k₀) hξ0
  have h2 : (1 - ξ) * (∑ j, g j * V j - K) ≤ (1 - ξ) * ∑ j, g j * V' j :=
    mul_le_mul_of_nonneg_left hsum (by linarith)
  have h3 : β * (ξ * (V k₀ - K) + (1 - ξ) * (∑ j, g j * V j - K)) ≤
      β * (ξ * V' k₀ + (1 - ξ) * ∑ j, g j * V' j) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ0
  have : β * K < K := mul_lt_of_lt_one_left hK0 hβ1
  nlinarith

/-- LS, p. 1243, **the reservation productivity falls with the layoff tax**: with
`p̄(τ) = p₀ − (1 − βξ)[τ + (1 − βᵀ)V(p₀; τ)]` (29.7.18), if the worker stays at `p₀` under `τ`,
then `τ < τ′` implies `p̄(τ′) < p̄(τ)`. -/
theorem lay_island_pbar_anti {p g : P → ℝ} (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∑ j, g j = 1) {k₀ : P}
    {z τ τ' β ξ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {T : ℕ}
    (hT : 1 ≤ T) (hττ' : τ < τ') {V V' : P → ℝ} (hV : layIslandT p g k₀ z β ξ τ T V = V)
    (hV' : layIslandT p g k₀ z β ξ τ' T V' = V')
    (hstay : V k₀ = p k₀ - z + β * (ξ * V k₀ + (1 - ξ) * ∑ j, g j * V j)) :
    p k₀ - (1 - β * ξ) * (τ' + (1 - β ^ T) * V' k₀) <
      p k₀ - (1 - β * ξ) * (τ + (1 - β ^ T) * V k₀) := by
  have hbT1 : β ^ T < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
  have hb := eq_29_7_19_strict hg0 hg1 hβ0 hβ1 hξ0 hξ1 hT hττ' hV hV' hstay
  have h1 : 0 < 1 - β ^ T := by linarith
  have h2 : 0 < 1 - β * ξ := by nlinarith
  have h3 : (1 - β ^ T) * (V k₀ - (τ' - τ) / (1 - β ^ T)) < (1 - β ^ T) * V' k₀ :=
    mul_lt_mul_of_pos_left hb h1
  have e : (1 - β ^ T) * (V k₀ - (τ' - τ) / (1 - β ^ T)) =
      (1 - β ^ T) * V k₀ - (τ' - τ) := by field_simp
  rw [e] at h3
  nlinarith

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A matching model with layoff taxes, and Mortensen–Pissarides two-tier wages

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.7.3,
pp. 1245-1248.

* (29.7.22): given `S̃ = ∫S dG` and `U`, the match surplus has the reservation form
  `S(p) = max{(p − (1 − β)U + β(1 − ξ)S̃)/(1 − βξ), −τ}` (`eq_29_7_22`).
* The Nash products (29.7.23)-(29.7.24) and their sharing rules (29.7.25)-(29.7.26)
  (`eq_29_7_25`, `eq_29_7_26`); the outside values (29.7.27)-(29.7.28) and free entry
  (29.7.29)-(29.7.30).
* (29.7.31)-(29.7.33): the wage `wₐ(p)` and the Mortensen–Pissarides two-tier wages
  `w₁ = wₐ − βφτ`, `w₊ = wₐ + rβφτ` (`eq_29_7_32`, `mp_two_tier`).
* The present-value equivalence: for every job of `k + 1` periods and every productivity path,
  the present value of the two-tier wages is that of `wₐ` minus `β^{k+1}φτ`, which is exactly the
  worker's share `φτ` of the layoff tax that the Nash product (29.7.23) assigns to him at the
  separation (`φSₐ = −φτ`); the firm's present values agree as well (`mp_pv_worker`,
  `mp_pv_firm`, `mp_separation_shares`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

/-- LS, (29.7.22), p. 1245: for each `p`, given `U` and `S̃ = ∫S dG`,
`S(p) + U = max{p + β[ξS(p) + (1 − ξ)S̃ + U], U − τ}` has the unique solution
`S(p) = max{(p − (1 − β)U + β(1 − ξ)S̃)/(1 − βξ), −τ}`. -/
theorem eq_29_7_22 {β ξ τ U St p : ℝ} (hβ0 : 0 ≤ β) (hξ0 : 0 ≤ ξ) (hβξ : β * ξ < 1) :
    ∀ S, S + U = max (p + β * (ξ * S + (1 - ξ) * St + U)) (U - τ) ↔
      S = max ((p - (1 - β) * U + β * (1 - ξ) * St) / (1 - β * ξ)) (-τ) := by
  intro S
  have key := eq_29_7_1 (τ := τ) (mul_nonneg hβ0 hξ0) hβξ (p - (1 - β) * U + β * (1 - ξ) * St)
  have e : ∀ S, (S + U = max (p + β * (ξ * S + (1 - ξ) * St + U)) (U - τ) ↔
      S = max (p - (1 - β) * U + β * (1 - ξ) * St + β * ξ * S) (-τ)) := by
    intro S
    have : max (p + β * (ξ * S + (1 - ξ) * St + U)) (U - τ) =
        max (p - (1 - β) * U + β * (1 - ξ) * St + β * ξ * S) (-τ) + U := by
      rw [← max_add_add_right]; ring_nf
    rw [this]
    constructor <;> intro h <;> linarith
  rw [e S]
  exact ⟨key.2 S, fun h ↦ by rw [h]; exact key.1⟩

/-- LS, (29.7.25), p. 1245: maximising the Nash product (29.7.23),
`(Eₐ − Uₐ)^φJₐ^{1−φ}` subject to `Eₐ − Uₐ + Jₐ = Sₐ > 0`, gives `Eₐ − Uₐ = φSₐ`,
`Jₐ = (1 − φ)Sₐ` ((29.3.10)). -/
theorem eq_29_7_25 {φ S : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hS : 0 < S) {eu j : ℝ} (h0 : 0 ≤ eu)
    (hj : 0 ≤ j) (hs : eu + j = S)
    (hmax : ∀ eu' j', 0 ≤ eu' → 0 ≤ j' → eu' + j' = S → eu' ^ φ * j' ^ (1 - φ) ≤
      eu ^ φ * j ^ (1 - φ)) : eu = φ * S ∧ j = (1 - φ) * S := by
  have h := eq_29_3_10 hφ0 hφ1 hS
  have hle := h.1 eu j h0 hj hs
  have hge := hmax (φ * S) ((1 - φ) * S) (by positivity) (by nlinarith) (by ring)
  exact h.2 eu j h0 hj hs (le_antisymm hle hge)

/-- LS, (29.7.26), p. 1245: with Saint-Paul's threat point (29.7.24),
`(E_b − U_b)^φ(J_b + τ)^{1−φ}` subject to `E_b − U_b + J_b = S_b`, `S_b + τ > 0`, the
maximiser is `E_b − U_b = φ(S_b + τ)`, `J_b = (1 − φ)S_b − φτ`. -/
theorem eq_29_7_26 {φ S τ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hS : 0 < S + τ) {eu j : ℝ}
    (h0 : 0 ≤ eu) (hj : 0 ≤ j + τ) (hs : eu + j = S)
    (hmax : ∀ eu' j', 0 ≤ eu' → 0 ≤ j' + τ → eu' + j' = S →
      eu' ^ φ * (j' + τ) ^ (1 - φ) ≤ eu ^ φ * (j + τ) ^ (1 - φ)) :
    eu = φ * (S + τ) ∧ j = (1 - φ) * S - φ * τ := by
  have h := eq_29_3_10 hφ0 hφ1 hS
  have hs' : eu + (j + τ) = S + τ := by linarith
  have hle := h.1 eu (j + τ) h0 hj hs'
  have hge := hmax (φ * (S + τ)) ((1 - φ) * (S + τ) - τ) (by positivity) (by nlinarith)
    (by ring)
  rw [sub_add_cancel] at hge
  have := h.2 eu (j + τ) h0 hj hs' (le_antisymm hle hge)
  exact ⟨this.1, by linarith [this.2]⟩

/-- LS, (29.7.27)-(29.7.28), p. 1245: the value of unemployment
`U = z + β{θq(θ)E(p₀) + [1 − θq(θ)]U}` with the sharing rule `E(p₀) − U = φX` (`X = Sₐ(p₀)` for
(29.7.23), `X = S_b(p₀) + τ` for (29.7.24)) is `U = z + β[θq(θ)φX + U]`. -/
theorem eq_29_7_27 {z β f E U φ X : ℝ} (h : U = z + β * (f * E + (1 - f) * U))
    (hE : E - U = φ * X) : U = z + β * (f * (φ * X) + U) := by
  rw [← hE]; linear_combination h

/-- LS, (29.7.29)-(29.7.30), p. 1246: free entry, `0 = −c + βq(θ)J(p₀)`, gives
`(1 − φ)Sₐ(p₀) = c/(βq(θ))` and `(1 − φ)S_b(p₀) − φτ = c/(βq(θ))` from the respective sharing
rules. -/
theorem eq_29_7_29 {c β q φ Sa Sb τ Ja Jb : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (ha : (0 : ℝ) = -c + β * (q * Ja + (1 - q) * 0))
    (hb : (0 : ℝ) = -c + β * (q * Jb + (1 - q) * 0))
    (hJa : Ja = (1 - φ) * Sa) (hJb : Jb = (1 - φ) * Sb - φ * τ) :
    (1 - φ) * Sa = c / (β * q) ∧ (1 - φ) * Sb - φ * τ = c / (β * q) :=
  ⟨hJa ▸ eq_29_3_5 hβ hq ha, hJb ▸ eq_29_3_5 hβ hq hb⟩

/-- LS, (29.7.31)-(29.7.32), p. 1247: with `Jₐ = (1 − φ)Sₐ` (29.7.25), the firm's value (29.7.31)
`Jₐ(p) = p − wₐ(p) + β[ξJₐ(p) + (1 − ξ)J̃ₐ]` gives
`wₐ(p) = p − (1 − φ)Sₐ(p) + β[ξ(1 − φ)Sₐ(p) + (1 − ξ)(1 − φ)S̃ₐ]`. -/
theorem eq_29_7_32 {p w β ξ φ S St J Jt : ℝ} (h31 : J = p - w + β * (ξ * J + (1 - ξ) * Jt))
    (hJ : J = (1 - φ) * S) (hJt : Jt = (1 - φ) * St) :
    w = p - (1 - φ) * S + β * (ξ * ((1 - φ) * S) + (1 - ξ) * ((1 - φ) * St)) := by
  rw [hJ, hJt] at h31; linarith

/-- LS, (29.7.33) and p. 1248: with `J₁ = (1 − φ)Sₐ`, `J₊ = (1 − φ)Sₐ − φτ` (and
`J̃₊ = (1 − φ)S̃ₐ − φτ`, `G` a probability distribution), the first-period and later wages
`w₁ = p − J₁ + β[ξJ₊ + (1 − ξ)J̃₊]`, `w₊ = p − J₊ + β[ξJ₊ + (1 − ξ)J̃₊]` are
`w₁ = wₐ − βφτ` and `w₊ = wₐ + rβφτ`, `r = β⁻¹ − 1`. -/
theorem mp_two_tier {p β ξ φ τ S St wa w1 wp : ℝ} (hβ : β ≠ 0)
    (ha : wa = p - (1 - φ) * S + β * (ξ * ((1 - φ) * S) + (1 - ξ) * ((1 - φ) * St)))
    (h1 : w1 = p - (1 - φ) * S + β * (ξ * ((1 - φ) * S - φ * τ) +
      (1 - ξ) * ((1 - φ) * St - φ * τ)))
    (hp : wp = p - ((1 - φ) * S - φ * τ) + β * (ξ * ((1 - φ) * S - φ * τ) +
      (1 - ξ) * ((1 - φ) * St - φ * τ))) :
    w1 = wa - β * φ * τ ∧ wp = wa + (β⁻¹ - 1) * β * φ * τ := by
  refine ⟨by rw [h1, ha]; ring, ?_⟩
  rw [hp, ha]
  field_simp
  ring

/-- LS, p. 1248, **present value of the two-tier wages** (worker): along any productivity path,
for a job lasting `k + 1` periods, the wages `w₁ = wₐ − βφτ` then `w₊ = wₐ + rβφτ` have present
value `∑ₜβᵗwₐ,ₜ − β^{k+1}φτ`: the "bond" `βφτ` posted at hiring returns its net interest `rβφτ`
each period and its principal is the worker's share `φτ` of the layoff tax at separation. -/
theorem mp_pv_worker {β φ τ : ℝ} (hβ : β ≠ 0) (wa : ℕ → ℝ) (k : ℕ) :
    (wa 0 - β * φ * τ) + ∑ t ∈ Finset.range k, β ^ (t + 1) * (wa (t + 1) +
        (β⁻¹ - 1) * β * φ * τ) =
      ∑ t ∈ Finset.range (k + 1), β ^ t * wa t - β ^ (k + 1) * (φ * τ) := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ _ (k + 1)]
      field_simp
      ring

/-- LS, p. 1248: at a separation the surplus is `Sₐ = −τ`; the Nash product (29.7.23) gives the
worker `Eₐ − Uₐ = φSₐ = −φτ` and the firm `Jₐ = −(1 − φ)τ`, while after the first period the
Mortensen–Pissarides firm bears the whole tax, `J₊ = (1 − φ)Sₐ − φτ = −τ`, and the worker gets
`φ(Sₐ + τ) = 0`. -/
theorem mp_separation_shares {φ τ : ℝ} :
    φ * -τ = -(φ * τ) ∧ (1 - φ) * -τ = -((1 - φ) * τ) ∧ (1 - φ) * -τ - φ * τ = -τ ∧
      φ * (-τ + τ) = 0 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- LS, p. 1248, **present value of the firm's surplus**: with output `pₜ`, the firm's present
value under the two-tier wages, paying the full tax `τ` at separation, equals its present value
under `wₐ`, paying its share `(1 − φ)τ`: "the same equilibrium allocation is supported". -/
theorem mp_pv_firm {β φ τ : ℝ} (hβ : β ≠ 0) (pr wa : ℕ → ℝ) (k : ℕ) :
    (pr 0 - (wa 0 - β * φ * τ)) + ∑ t ∈ Finset.range k, β ^ (t + 1) *
        (pr (t + 1) - (wa (t + 1) + (β⁻¹ - 1) * β * φ * τ)) - β ^ (k + 1) * τ =
      ∑ t ∈ Finset.range (k + 1), β ^ t * (pr t - wa t) - β ^ (k + 1) * ((1 - φ) * τ) := by
  have hw := mp_pv_worker (φ := φ) (τ := τ) hβ wa k
  have hsplit : ∀ m : ℕ, ∑ t ∈ Finset.range m, β ^ (t + 1) *
      (pr (t + 1) - (wa (t + 1) + (β⁻¹ - 1) * β * φ * τ)) =
      ∑ t ∈ Finset.range m, β ^ (t + 1) * pr (t + 1) - ∑ t ∈ Finset.range m, β ^ (t + 1) *
        (wa (t + 1) + (β⁻¹ - 1) * β * φ * τ) := by
    intro m; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hsplit2 : ∑ t ∈ Finset.range (k + 1), β ^ t * (pr t - wa t) =
      ∑ t ∈ Finset.range (k + 1), β ^ t * pr t - ∑ t ∈ Finset.range (k + 1), β ^ t * wa t := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hpr : ∑ t ∈ Finset.range (k + 1), β ^ t * pr t =
      pr 0 + ∑ t ∈ Finset.range k, β ^ (t + 1) * pr (t + 1) := by
    rw [Finset.sum_range_succ']; simp; ring
  rw [hsplit, hsplit2, hpr]
  linear_combination -hw

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Kiyotaki–Wright search model of money

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.8, pp. 1248-1255.

Agents meet with probability `θ ∈ (0, 1]`; a fraction `x ∈ (0, 1)` of goods are an agent's
consumption goods; consuming gives `U`, accepting a good costs `ε ∈ (0, U)`; `β ∈ (0, 1)`. A
fraction `M ∈ [0, 1)` hold money, accepted by commodity traders with probability `Π ∈ [0, 1]`
(written `Pa` in the code, since `Π` is a reserved token).

* (29.8.1): the barter value `Vcⁿ = θx²(U − ε)/(1 − β)` (`eq_29_8_1`).
* The best response (p. 1251): the maximum over `π ∈ [0, 1]` of `πβV_m + (1 − π)βV_c` is
  `βmax{V_m, V_c}`, attained at `π = 1` (`π = 0`) only if `V_m > V_c` (`V_m < V_c`)
  (`kw_max_linear`, `kw_argmax`); for any solution of (29.8.2)-(29.8.3), `V_m − V_c` has the sign
  of `Π − x` (`kw_sign`); hence the best-response correspondence of Figure 29.8.1 (`kw_br`) and
  **exactly three symmetric equilibria, `Π ∈ {0, x, 1}`** (`kw_three_equilibria`).
* §29.8.2: the reduced forms (29.8.4)-(29.8.5) and `V_m = V_c + ψ(Π − x)` (`eq_29_8_4_5`); the
  mixed equilibrium `V_cⁱ(M) = V_mⁱ(M) = (1 − M)V_cⁿ`, strictly below barter when `M > 0`
  (`kw_mixed`); in the pure equilibrium `V_m > V_c` (`kw_pure`).
* Welfare: (29.8.6)-(29.8.8) (`eq_29_8_6`, `eq_29_8_7`, `eq_29_8_8`); **money can raise welfare
  iff `x < 1/2`** (`kw_welfare_iff`), the optimal quantity `M̄* = (1 − 2x)/(2 − 2x)`
  (`kw_optimal_money`), decreasing in `x` with limit `1/2` as `x → 0` (`kw_Mstar_anti`,
  `kw_Mstar_tendsto`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

/-- LS, (29.8.1), p. 1250: `Vcⁿ = θx²(U − ε) + βVcⁿ` iff `Vcⁿ = θx²(U − ε)/(1 − β)`. -/
theorem eq_29_8_1 {θ x U ε β V : ℝ} (hβ : β < 1) :
    V = θ * x ^ 2 * (U - ε) + β * V ↔ V = θ * x ^ 2 * (U - ε) / (1 - β) := by
  rw [eq_div_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- LS, p. 1251: `max_{π ∈ [0,1]} [πa + (1 − π)b] = max{a, b}`. -/
theorem kw_max_linear (a b : ℝ) :
    (∀ π, 0 ≤ π → π ≤ 1 → π * a + (1 - π) * b ≤ max a b) ∧
      ∃ π, 0 ≤ π ∧ π ≤ 1 ∧ π * a + (1 - π) * b = max a b := by
  refine ⟨fun π h0 h1 ↦ ?_, ?_⟩
  · have := le_max_left a b; have := le_max_right a b
    nlinarith
  · rcases le_total a b with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [max_eq_right h]; ring⟩
    · exact ⟨1, zero_le_one, le_rfl, by rw [max_eq_left h]; ring⟩

/-- LS, p. 1251: `π ∈ [0, 1]` maximises `πa + (1 − π)b` iff it is `1` when `a > b` and `0` when
`a < b` (any `π` when `a = b`). -/
theorem kw_argmax {a b π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    (∀ π', 0 ≤ π' → π' ≤ 1 → π' * a + (1 - π') * b ≤ π * a + (1 - π) * b) ↔
      (b < a → π = 1) ∧ (a < b → π = 0) := by
  constructor
  · intro h
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · have := h 1 zero_le_one le_rfl
      by_contra hne
      have : π < 1 := lt_of_le_of_ne h1 hne
      nlinarith
    · have := h 0 le_rfl zero_le_one
      by_contra hne
      have : 0 < π := lt_of_le_of_ne h0 (Ne.symm hne)
      nlinarith
  · rintro ⟨ha, hb⟩ π' h0' h1'
    rcases lt_trichotomy a b with h | h | h
    · rw [hb h]; nlinarith
    · rw [h]; ring_nf; rfl
    · rw [ha h]; nlinarith

/-- LS, p. 1251: for any solution `(V_c, V_m)` of (29.8.2)-(29.8.3), with the optimal acceptance
choice `max_π[πβV_m + (1 − π)βV_c] = max{βV_m, βV_c}`, the difference `V_m − V_c` has the sign
of `Π − x`: `Π < x ⇒ V_m < V_c`, `Π > x ⇒ V_m > V_c`, `Π = x ⇒ V_m = V_c`. -/
theorem kw_sign {θ x U ε β M Pa Vc Vm : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hUε : ε < U) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hM0 : 0 ≤ M) (hM1 : M < 1) (hPa : 0 ≤ Pa)
    (h2 : Vc = θ * (1 - M) * x ^ 2 * (U - ε + β * Vc) + θ * M * x * max (β * Vm) (β * Vc) +
      (1 - θ * (1 - M) * x ^ 2 - θ * M * x) * (β * Vc))
    (h3 : Vm = θ * (1 - M) * x * Pa * (U - ε + β * Vc) + (1 - θ * (1 - M) * x * Pa) * (β * Vm)) :
    (Pa < x → Vm < Vc) ∧ (x < Pa → Vc < Vm) ∧ (Pa = x → Vm = Vc) := by
  set D := Vm - Vc with hD
  have hmax : max (β * Vm) (β * Vc) = β * Vc + β * max D 0 := by
    rw [← mul_max_of_nonneg _ _ hβ0]
    rcases le_total Vm Vc with h | h
    · rw [max_eq_right h, max_eq_right (by rw [hD]; linarith : D ≤ 0)]; ring
    · rw [max_eq_left h, max_eq_left (by rw [hD]; linarith : 0 ≤ D), hD]; ring
  rw [hmax] at h2
  have key : D * (1 - β + β * θ * (1 - M) * x * Pa) + θ * M * x * β * max D 0 =
      θ * (1 - M) * x * (U - ε) * (Pa - x) := by
    rw [hD]; linear_combination h3 - h2
  have hc : 0 < 1 - β + β * θ * (1 - M) * x * Pa := by
    have : 0 ≤ β * θ * (1 - M) * x * Pa := by
      have : 0 ≤ 1 - M := by linarith
      positivity
    linarith
  have hk : 0 < θ * (1 - M) * x * (U - ε) := by
    have : 0 < 1 - M := by linarith
    have : 0 < U - ε := by linarith
    positivity
  have hm0 : 0 ≤ θ * M * x * β := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hcon
    have hD0 : 0 ≤ D := by rw [hD]; linarith
    rw [max_eq_left hD0] at key
    nlinarith
  · by_contra hcon
    have hD0 : D ≤ 0 := by rw [hD]; linarith
    rw [max_eq_right hD0] at key
    nlinarith
  · rw [h, sub_self, mul_zero] at key
    rw [h] at hc
    rcases lt_trichotomy D 0 with hD0 | hD0 | hD0
    · rw [max_eq_right hD0.le] at key; nlinarith
    · rw [hD] at hD0; linarith
    · rw [max_eq_left hD0.le] at key; nlinarith

/-- LS, p. 1252, **the best-response correspondence** (Figure 29.8.1): an acceptance
probability `π ∈ [0, 1]` is a best response to `Π` iff `π = 0` when `Π < x`, `π = 1` when
`Π > x` (any `π` when `Π = x`). -/
theorem kw_br {θ x U ε β M Pa Vc Vm π : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hUε : ε < U)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hM0 : 0 ≤ M) (hM1 : M < 1) (hPa : 0 ≤ Pa)
    (h2 : Vc = θ * (1 - M) * x ^ 2 * (U - ε + β * Vc) + θ * M * x * max (β * Vm) (β * Vc) +
      (1 - θ * (1 - M) * x ^ 2 - θ * M * x) * (β * Vc))
    (h3 : Vm = θ * (1 - M) * x * Pa * (U - ε + β * Vc) + (1 - θ * (1 - M) * x * Pa) * (β * Vm))
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    (∀ π', 0 ≤ π' → π' ≤ 1 → π' * (β * Vm) + (1 - π') * (β * Vc) ≤
        π * (β * Vm) + (1 - π) * (β * Vc)) ↔ (Pa < x → π = 0) ∧ (x < Pa → π = 1) := by
  obtain ⟨hl, hg, -⟩ := kw_sign hθ hx hUε hβ0.le hβ1 hM0 hM1 hPa h2 h3
  rw [kw_argmax hπ0 hπ1]
  have he := (kw_sign hθ hx hUε hβ0.le hβ1 hM0 hM1 hPa h2 h3).2.2
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨fun h ↦ hb (by nlinarith [hl h]), fun h ↦ ha (by nlinarith [hg h])⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hV : Vc < Vm := lt_of_mul_lt_mul_left h hβ0.le
      rcases lt_trichotomy Pa x with h' | h' | h'
      · have := hl h'; linarith
      · have := he h'; linarith
      · exact hb h'
    · have hV : Vm < Vc := lt_of_mul_lt_mul_left h hβ0.le
      rcases lt_trichotomy Pa x with h' | h' | h'
      · exact ha h'
      · have := he h'; linarith
      · have := hg h'; linarith

/-- LS, p. 1252: **exactly three symmetric equilibria**: `π = Π` is a best response to `Π`
iff `Π ∈ {0, x, 1}`. -/
theorem kw_three_equilibria {θ x U ε β M Pa Vc Vm : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx1 : x < 1)
    (hUε : ε < U) (hβ0 : 0 < β) (hβ1 : β < 1) (hM0 : 0 ≤ M) (hM1 : M < 1) (hPa0 : 0 ≤ Pa)
    (hPa1 : Pa ≤ 1)
    (h2 : Vc = θ * (1 - M) * x ^ 2 * (U - ε + β * Vc) + θ * M * x * max (β * Vm) (β * Vc) +
      (1 - θ * (1 - M) * x ^ 2 - θ * M * x) * (β * Vc))
    (h3 : Vm = θ * (1 - M) * x * Pa * (U - ε + β * Vc) + (1 - θ * (1 - M) * x * Pa) * (β * Vm)) :
    (∀ π', 0 ≤ π' → π' ≤ 1 → π' * (β * Vm) + (1 - π') * (β * Vc) ≤
        Pa * (β * Vm) + (1 - Pa) * (β * Vc)) ↔ (Pa = 0 ∨ Pa = x ∨ Pa = 1) := by
  rw [kw_br hθ hx hUε hβ0 hβ1 hM0 hM1 hPa0 h2 h3 hPa0 hPa1]
  constructor
  · rintro ⟨ha, hb⟩
    rcases lt_trichotomy Pa x with h | h | h
    · exact Or.inl (ha h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hb h))
  · rintro (h | h | h)
    · exact ⟨fun _ ↦ h, fun h' ↦ by rw [h] at h'; linarith⟩
    · exact ⟨fun h' ↦ by rw [h] at h'; exact absurd h' (lt_irrefl _),
        fun h' ↦ by rw [h] at h'; exact absurd h' (lt_irrefl _)⟩
    · exact ⟨fun h' ↦ by rw [h] at h'; linarith, fun _ ↦ h⟩

/-- LS, (29.8.4)-(29.8.5), p. 1253: setting `π = Π` in (29.8.2)-(29.8.3), the solution is
`V_c = ψ/(1 − β)[(1 − β)x + βθxΠ(MΠ + (1 − M)x)]`,
`V_m = ψ/(1 − β)[(1 − β)Π + βθxΠ(MΠ + (1 − M)x)]`, `ψ = θ(1 − M)x(U − ε)/(1 − β(1 − θxΠ))`, and
`V_m = V_c + ψ(Π − x)`. -/
theorem eq_29_8_4_5 {θ x U ε β M Pa Vc Vm : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hPa : 0 ≤ Pa)
    (h2 : Vc = θ * (1 - M) * x ^ 2 * (U - ε + β * Vc) +
      θ * M * x * (Pa * (β * Vm) + (1 - Pa) * (β * Vc)) +
      (1 - θ * (1 - M) * x ^ 2 - θ * M * x) * (β * Vc))
    (h3 : Vm = θ * (1 - M) * x * Pa * (U - ε + β * Vc) + (1 - θ * (1 - M) * x * Pa) * (β * Vm)) :
    Vm = Vc + θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * Pa)) * (Pa - x) ∧
    Vc = θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * Pa)) / (1 - β) *
      ((1 - β) * x + β * θ * x * Pa * (M * Pa + (1 - M) * x)) ∧
    Vm = θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * Pa)) / (1 - β) *
      ((1 - β) * Pa + β * θ * x * Pa * (M * Pa + (1 - M) * x)) := by
  have hden : 0 < 1 - β * (1 - θ * x * Pa) := by
    have : 0 ≤ β * θ * x * Pa := by positivity
    nlinarith
  have h1β : 0 < 1 - β := by linarith
  have hD : (Vm - Vc) * (1 - β * (1 - θ * x * Pa)) = θ * (1 - M) * x * (U - ε) * (Pa - x) := by
    linear_combination h3 - h2
  have hDv : Vm = Vc + θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * Pa)) * (Pa - x) := by
    field_simp; linear_combination hD
  have hVc : (1 - β) * Vc = θ * (1 - M) * x ^ 2 * (U - ε) + θ * M * x * Pa * β * (Vm - Vc) := by
    linear_combination h2
  refine ⟨hDv, ?_, ?_⟩
  · rw [hDv] at hVc
    field_simp at hVc ⊢
    linear_combination hVc
  · have hc : Vc = θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * Pa)) / (1 - β) *
        ((1 - β) * x + β * θ * x * Pa * (M * Pa + (1 - M) * x)) := by
      rw [hDv] at hVc
      field_simp at hVc ⊢
      linear_combination hVc
    rw [hDv, hc]
    field_simp
    ring

/-- LS, p. 1253-1254: in a mixed monetary equilibrium (`Π = x`), `V_cⁱ(M) = V_mⁱ(M) =
(1 − M)V_cⁿ`, strictly below the barter value when `M > 0`. -/
theorem kw_mixed {θ x U ε β M : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hUε : ε < U) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hM : 0 < M) :
    θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * x)) / (1 - β) *
        ((1 - β) * x + β * θ * x * x * (M * x + (1 - M) * x)) =
      (1 - M) * (θ * x ^ 2 * (U - ε) / (1 - β)) ∧
    (1 - M) * (θ * x ^ 2 * (U - ε) / (1 - β)) < θ * x ^ 2 * (U - ε) / (1 - β) := by
  have h1β : 0 < 1 - β := by linarith
  have hden : 0 < 1 - β * (1 - θ * x * x) := by
    have : 0 ≤ β * θ * x * x := by positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [show (1 - β) * x + β * θ * x * x * (M * x + (1 - M) * x) =
      x * (1 - β * (1 - θ * x * x)) by ring]
    generalize 1 - β * (1 - θ * x * x) = D at hden ⊢
    field_simp
  have : 0 < θ * x ^ 2 * (U - ε) / (1 - β) := by
    have : 0 < U - ε := by linarith
    positivity
  nlinarith

/-- LS, p. 1254: in the pure monetary equilibrium (`Π = 1`) a money trader is strictly better
off, `V_m = V_c + ψ(1 − x) > V_c`. -/
theorem kw_pure {θ x U ε β M Vc : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx1 : x < 1) (hUε : ε < U)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM1 : M < 1) :
    Vc < Vc + θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * 1)) * (1 - x) := by
  have hden : 0 < 1 - β * (1 - θ * x * 1) := by
    have : 0 ≤ β * θ * x := by positivity
    nlinarith
  have : 0 < θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * 1)) * (1 - x) := by
    have : 0 < 1 - M := by linarith
    have : 0 < U - ε := by linarith
    have : 0 < 1 - x := by linarith
    positivity
  linarith

/-- Welfare in the pure monetary equilibrium (29.8.6):
`W(M̄) = θ(1 − M̄)x(U − ε)[M̄ + (1 − M̄)x]/(1 − β)`. -/
noncomputable def kwW (θ x U ε β M : ℝ) : ℝ :=
  θ * (1 - M) * x * (U - ε) * (M + (1 - M) * x) / (1 - β)

/-- LS, (29.8.6), p. 1254: `W = M̄V_mᵖ + (1 − M̄)V_cᵖ` with the values (29.8.4)-(29.8.5) at
`Π = 1`, `M = M̄`, equals `θ(1 − M̄)x(U − ε)[M̄ + (1 − M̄)x]/(1 − β)`. -/
theorem eq_29_8_6 {θ x U ε β M : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    M * (θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * 1)) / (1 - β) *
        ((1 - β) * 1 + β * θ * x * 1 * (M * 1 + (1 - M) * x))) +
      (1 - M) * (θ * (1 - M) * x * (U - ε) / (1 - β * (1 - θ * x * 1)) / (1 - β) *
        ((1 - β) * x + β * θ * x * 1 * (M * 1 + (1 - M) * x))) = kwW θ x U ε β M := by
  have h1β : 0 < 1 - β := by linarith
  have hden : 0 < 1 - β * (1 - θ * x * 1) := by
    have : 0 ≤ β * θ * x := by positivity
    nlinarith
  simp only [kwW]
  have e : ∀ K : ℝ, M * (K * ((1 - β) * 1 + β * θ * x * 1 * (M * 1 + (1 - M) * x))) +
      (1 - M) * (K * ((1 - β) * x + β * θ * x * 1 * (M * 1 + (1 - M) * x))) =
      K * ((M + (1 - M) * x) * (1 - β * (1 - θ * x * 1))) := fun K ↦ by ring
  rw [e]
  generalize 1 - β * (1 - θ * x * 1) = D at hden ⊢
  field_simp

/-- LS, (29.8.7), p. 1254: `∂W/∂M̄ = θx(U − ε)/(1 − β) {1 − 2[M̄ + (1 − M̄)x]}`. -/
theorem eq_29_8_7 (θ x U ε β M : ℝ) (hβ : β < 1) :
    HasDerivAt (kwW θ x U ε β) (θ * x * (U - ε) / (1 - β) * (1 - 2 * (M + (1 - M) * x))) M := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h := ((((hasDerivAt_id' M).const_sub 1).const_mul θ).mul_const x |>.mul_const (U - ε)).mul
    (((hasDerivAt_id' M).add (((hasDerivAt_id' M).const_sub 1).mul_const x)))
  refine (h.div_const (1 - β)).congr_deriv ?_
  simp only [Pi.add_apply]
  field_simp
  ring

/-- LS, (29.8.8), p. 1254: `∂²W/∂M̄² = −2θx(U − ε)(1 − x)/(1 − β) < 0`. -/
theorem eq_29_8_8 {θ x U ε β : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx1 : x < 1) (hUε : ε < U)
    (hβ : β < 1) (M : ℝ) :
    HasDerivAt (fun M ↦ θ * x * (U - ε) / (1 - β) * (1 - 2 * (M + (1 - M) * x)))
      (-2 * (θ * x * (U - ε) / (1 - β)) * (1 - x)) M ∧
      -2 * (θ * x * (U - ε) / (1 - β)) * (1 - x) < 0 := by
  refine ⟨?_, ?_⟩
  · have h := ((((hasDerivAt_id' M).add (((hasDerivAt_id' M).const_sub 1).mul_const x)).const_mul
      2).const_sub 1).const_mul (θ * x * (U - ε) / (1 - β))
    refine h.congr_deriv ?_
    ring
  · have : 0 < θ * x * (U - ε) / (1 - β) := by
      have : 0 < U - ε := by linarith
      have : 0 < 1 - β := by linarith
      positivity
    have : 0 < 1 - x := by linarith
    nlinarith

/-- `W(0)` is the barter value (29.8.1). -/
theorem kw_W_zero (θ x U ε β : ℝ) : kwW θ x U ε β 0 = θ * x ^ 2 * (U - ε) / (1 - β) := by
  simp only [kwW]; ring

/-- `W(M̄) − W(0) = θx(U − ε)/(1 − β) · M̄[(1 − 2x) − M̄(1 − x)]`. -/
theorem kw_W_sub (θ x U ε β M : ℝ) :
    kwW θ x U ε β M - kwW θ x U ε β 0 =
      θ * x * (U - ε) / (1 - β) * (M * ((1 - 2 * x) - M * (1 - x))) := by
  simp only [kwW]; ring

/-- LS, p. 1255: **money can increase welfare iff `x < 1/2`**: some `M̄ ∈ (0, 1)` gives
`W(M̄) > W(0) = V_cⁿ` exactly when `x < 1/2`. -/
theorem kw_welfare_iff {θ x U ε β : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx1 : x < 1) (hUε : ε < U)
    (hβ : β < 1) :
    (∃ M, 0 < M ∧ M < 1 ∧ kwW θ x U ε β 0 < kwW θ x U ε β M) ↔ x < 1 / 2 := by
  have hK : 0 < θ * x * (U - ε) / (1 - β) := by
    have : 0 < U - ε := by linarith
    have : 0 < 1 - β := by linarith
    positivity
  constructor
  · rintro ⟨M, hM0, hM1, hW⟩
    have := kw_W_sub θ x U ε β M
    have hpos : 0 < M * ((1 - 2 * x) - M * (1 - x)) := by
      by_contra hcon
      have : θ * x * (U - ε) / (1 - β) * (M * ((1 - 2 * x) - M * (1 - x))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hK.le (not_lt.1 hcon)
      linarith
    have : 0 < (1 - 2 * x) - M * (1 - x) := pos_of_mul_pos_right hpos hM0.le
    nlinarith
  · intro h
    refine ⟨(1 - 2 * x) / (2 * (1 - x)), ?_, ?_, ?_⟩
    · have : 0 < 1 - x := by linarith
      exact div_pos (by linarith) (by positivity)
    · rw [div_lt_one (by linarith)]; linarith
    · have := kw_W_sub θ x U ε β ((1 - 2 * x) / (2 * (1 - x)))
      have h1x : (1 - x) ≠ 0 := by linarith
      have e : (1 - 2 * x) / (2 * (1 - x)) * ((1 - 2 * x) - (1 - 2 * x) / (2 * (1 - x)) *
          (1 - x)) = (1 - 2 * x) ^ 2 / (4 * (1 - x)) := by field_simp; ring
      rw [e] at this
      have : 0 < (1 - 2 * x) ^ 2 / (4 * (1 - x)) := by
        have : 0 < 1 - 2 * x := by linarith
        have : 0 < 1 - x := by linarith
        positivity
      nlinarith

/-- LS, p. 1255: for `x < 1/2` the **optimum quantity of money** `M̄* = (1 − 2x)/(2 − 2x)`
maximises `W` over `M̄ ∈ [0, 1]`, and `M̄* ∈ (0, 1/2]`. -/
theorem kw_optimal_money {θ x U ε β : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx2 : x < 1 / 2)
    (hUε : ε < U) (hβ : β < 1) :
    0 < (1 - 2 * x) / (2 - 2 * x) ∧ (1 - 2 * x) / (2 - 2 * x) ≤ 1 / 2 ∧
      θ * x * (U - ε) / (1 - β) * (1 - 2 * ((1 - 2 * x) / (2 - 2 * x) +
        (1 - (1 - 2 * x) / (2 - 2 * x)) * x)) = 0 ∧
      ∀ M, kwW θ x U ε β M ≤ kwW θ x U ε β ((1 - 2 * x) / (2 - 2 * x)) := by
  have h2x : 0 < 2 - 2 * x := by linarith
  have h1x : (1 - x) ≠ 0 := by linarith
  have h2x' : (2 - 2 * x) ≠ 0 := by linarith
  have hK : 0 < θ * x * (U - ε) / (1 - β) := by
    have : 0 < U - ε := by linarith
    have : 0 < 1 - β := by linarith
    positivity
  refine ⟨div_pos (by linarith) h2x, ?_, ?_, fun M ↦ ?_⟩
  · rw [div_le_iff₀ h2x]; nlinarith
  · have : 1 - 2 * ((1 - 2 * x) / (2 - 2 * x) + (1 - (1 - 2 * x) / (2 - 2 * x)) * x) = 0 := by
      field_simp; ring
    rw [this, mul_zero]
  · have h1 := kw_W_sub θ x U ε β M
    have h2 := kw_W_sub θ x U ε β ((1 - 2 * x) / (2 - 2 * x))
    have key : M * ((1 - 2 * x) - M * (1 - x)) ≤ (1 - 2 * x) / (2 - 2 * x) *
        ((1 - 2 * x) - (1 - 2 * x) / (2 - 2 * x) * (1 - x)) := by
      have e : (1 - 2 * x) / (2 - 2 * x) * ((1 - 2 * x) - (1 - 2 * x) / (2 - 2 * x) * (1 - x)) -
          M * ((1 - 2 * x) - M * (1 - x)) = (1 - x) * (M - (1 - 2 * x) / (2 - 2 * x)) ^ 2 := by
        field_simp; ring
      have : 0 ≤ (1 - x) * (M - (1 - 2 * x) / (2 - 2 * x)) ^ 2 := by
        have : 0 < 1 - x := by linarith
        positivity
      linarith
    have := mul_le_mul_of_nonneg_left key hK.le
    linarith

/-- LS, p. 1255: `M̄* = (1 − 2x)/(2 − 2x)` "varies negatively with `x`". -/
theorem kw_Mstar_anti : StrictAntiOn (fun x : ℝ ↦ (1 - 2 * x) / (2 - 2 * x)) (Set.Iio 1) := by
  intro a ha b hb hab
  have ha' : 0 < 2 - 2 * a := by have := Set.mem_Iio.1 ha; linarith
  have hb' : 0 < 2 - 2 * b := by have := Set.mem_Iio.1 hb; linarith
  simp only
  rw [div_lt_div_iff₀ hb' ha']
  nlinarith

/-- LS, p. 1255: "`M̄*` converges to `.5` when `x` goes to zero". -/
theorem kw_Mstar_tendsto :
    Tendsto (fun x : ℝ ↦ (1 - 2 * x) / (2 - 2 * x)) (𝓝 0) (𝓝 (1 / 2)) := by
  have h : Tendsto (fun x : ℝ ↦ (1 - 2 * x) / (2 - 2 * x)) (𝓝 0)
      (𝓝 ((1 - 2 * 0) / (2 - 2 * 0))) :=
    ((tendsto_const_nhds.sub (tendsto_id.const_mul 2)).div
      (tendsto_const_nhds.sub (tendsto_id.const_mul 2)) (by norm_num))
  simpa using h

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 29.1-29.4

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., Exercises 29.1-29.4,
pp. 1257-1261.

* **29.1** (two-state island economy, `θ_L < θ_H`, persistence `p ∈ (1/2, 1)`): (a) the ergodic
  set is `{x₁, x₂} = {x⁺(θ_L), x⁻(θ_H)}`; (b) the transition matrix on the four states, its unique
  stationary distribution and `x̂ = (x₁ + x₂)/2`; (c) the value is `βv_u` at `(θ_L, x₁)` and
  `(θ_L, x₂)` (in fact at every `(θ, x)` with `x ≥ x⁺(θ)`); (d) equation (2) from the threshold
  conditions, condition (1) is necessary, and under (1) and the Inada condition (2) has exactly one
  solution `x₂ ∈ (x̂, 2x̂)`; (e) the planner's derivative vanishes iff (2) holds, and is positive at
  the equal distribution iff (1) holds.
* **29.2** (Gomes–Greenwood–Rebelo): (a) McCall with discount `β(1 − μ)` (LS Chapter 6's
  `mcVal`); (b) the reservation wage does not rise with `μ`; (c) the steady-state unemployment
  rate; (d) with booms and recessions the explicit continuation value, the reservation wages
  `w_B < w_R`, and quits in recessions for `w ∈ [w_B, w_R)`; (e) the law of motion of `(G, U, E)`
  preserves the population.
* **29.3**: (b) two draws in booms raise the outside value, `Q_B ≥ Q_R`, and with `Q_R < Q_B`
  the reservation wages satisfy `w_R < w_B`: workers with `w ∈ [w_R, w_B)` quit in booms.
* **29.4** (a): with Cobb–Douglas matching, market tightness rises and unemployment falls with the
  skill level `hᵢ`; (c) with benefits proportional to `hᵢ` they do not depend on `hᵢ`.
-/


namespace LS.SearchMatchingLotteries

open Filter Topology Set MeasureTheory

/-! ### Exercise 29.1 -/

/-- LS, Exercise 29.1(a), p. 1257: with two productivity levels and reallocation, the ergodic
set is `{x₁, x₂}` with `x₁ = x⁺(θ_L)`, `x₂ = x⁻(θ_H)`. -/
theorem exercise_29_1_a {xm xp : ℕ → ℝ} (hmp0 : xm 0 ≤ xp 0) (hmp1 : xm 1 ≤ xp 1)
    (hre : xp 0 ≤ xm 1) : (islandX 1 xm xp : Set ℝ) = {xp 0, xm 1} := by
  ext x
  simp only [islandX, Finset.coe_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, hi⟩ | ⟨i, hi⟩, h0, h1⟩ <;> fin_cases i
    · have h' : xm 0 = x := hi
      left; linarith
    · have h' : xm 1 = x := hi
      right; exact h'.symm
    · have h' : xp 0 = x := hi
      left; exact h'.symm
    · have h' : xp 1 = x := hi
      right; linarith
  · rintro (h | h) <;> subst h
    · exact ⟨Or.inr ⟨0, rfl⟩, le_rfl, hre⟩
    · exact ⟨Or.inl ⟨1, rfl⟩, hre, le_rfl⟩

/-- The two-state transition probabilities of Exercise 29.1: stay with probability `p`. -/
def ex291pi (p : ℝ) (i j : Fin 2) : ℝ := if i = j then p else 1 - p

/-- The transition matrix `Γ` of Exercise 29.1(b) on the states `(θ, x) ∈ Fin 2 × Fin 2`: a market
of type `θ_L` (index `0`) has labour force `x₁` (index `0`) next period, a market of type `θ_H`
has `x₂`, whatever its current labour force. -/
def ex291Gamma (p : ℝ) (s t : Fin 2 × Fin 2) : ℝ :=
  ex291pi p s.1 t.1 * if t.2 = s.1 then 1 else 0

/-- LS, Exercise 29.1(b), p. 1257: `Γ` is stochastic, `Ψ(θⱼ, x_b) = π(θ_b, θⱼ)/2` is its unique
stationary distribution, and the average labour force is `x̂ = (x₁ + x₂)/2`. -/
theorem exercise_29_1_b {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (x : Fin 2 → ℝ) :
    McStochastic (ex291Gamma p) ∧
      (∃! Ψ, McStationary (ex291Gamma p) Ψ) ∧
      McStationary (ex291Gamma p) (fun t ↦ ex291pi p t.2 t.1 / 2) ∧
      ∑ t : Fin 2 × Fin 2, x t.2 * (ex291pi p t.2 t.1 / 2) = (x 0 + x 1) / 2 := by
  have hst : McStochastic (ex291Gamma p) := by
    refine ⟨fun s t ↦ ?_, fun s ↦ ?_⟩
    · simp only [ex291Gamma, ex291pi]
      split_ifs <;> linarith
    · obtain ⟨i, a⟩ := s
      fin_cases i <;> simp [ex291Gamma, ex291pi, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hstat : McStationary (ex291Gamma p) (fun t ↦ ex291pi p t.2 t.1 / 2) := by
    refine ⟨fun s ↦ ?_, ?_, ?_⟩
    · simp only [ex291pi]; split_ifs <;> linarith
    · simp [ex291pi, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    · funext t
      obtain ⟨j, b⟩ := t
      fin_cases j <;> fin_cases b <;>
        simp [mcPush, ex291Gamma, ex291pi, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
  refine ⟨hst, ?_, hstat, ?_⟩
  · refine mc_twoStep_existsUnique hst (t₀ := (0, 0)) (δ := (1 - p) * p)
      (mul_pos (by linarith) (by linarith)) fun s ↦ ?_
    have hterm : ex291Gamma p s (0, s.1) * ex291Gamma p (0, s.1) (0, 0) = ex291pi p s.1 0 * p := by
      simp [ex291Gamma, ex291pi]
    have hle : ex291Gamma p s (0, s.1) * ex291Gamma p (0, s.1) (0, 0) ≤
        mcSq (ex291Gamma p) s (0, 0) :=
      Finset.single_le_sum (f := fun r ↦ ex291Gamma p s r * ex291Gamma p r (0, 0))
        (fun r _ ↦ mul_nonneg (hst.1 _ _) (hst.1 _ _)) (Finset.mem_univ _)
    have hpi : 1 - p ≤ ex291pi p s.1 0 := by
      simp only [ex291pi]; split_ifs <;> linarith
    nlinarith
  · simp [ex291pi, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

/-- LS, Exercise 29.1(c), p. 1257: if `x⁺(θᵢ) = x₁` solves (29.2.4), the value is `βv_u` at
`(θᵢ, x₁)` and at every `(θᵢ, x₂)` with `x₂ > x₁` (`f′(x₂) < f′(x₁)`): "the value function
takes on the same value" `βv_u` at `(θ_L, x₁)` and `(θ_L, x₂)`. -/
theorem exercise_29_1_c {n : ℕ} {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {θ : ℕ → ℝ}
    (hθ0 : ∀ i : Fin (n + 1), 0 ≤ θ i) {β vu fx₁ fx₂ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {v₁ v₂ : Fin (n + 1) → ℝ} (hv₁ : islandT π θ fx₁ (β * vu) (β * vu) β v₁ = v₁)
    (hv₂ : islandT π θ fx₂ (β * vu) (β * vu) β v₂ = v₂) (hfx : fx₂ < fx₁) (i : Fin (n + 1))
    (hθi : 0 < θ i) (h4 : θ i * fx₁ + β * ∑ j : Fin (n + 1), π i j * v₁ j = β * vu) :
    v₁ i = β * vu ∧ v₂ i = β * vu := by
  have hle : v₂ ≤ v₁ := island_le_of_le (island_contracting hπ0 hπ1 θ fx₂ _ _ hβ0 hβ1)
    (island_monotone hπ0 θ fx₂ _ _ hβ0) (fun w k ↦ max_le_max le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left hfx.le (hθ0 k)) le_rfl)) hv₂ hv₁
  have hE : ∑ j : Fin (n + 1), π i j * v₂ j ≤ ∑ j : Fin (n + 1), π i j * v₁ j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hπ0 i j)
  refine ⟨?_, ?_⟩
  · rw [← hv₁]
    simp only [islandT]
    refine max_eq_left ?_
    have := min_le_right (β * vu) (β * ∑ j : Fin (n + 1), π i j * v₁ j)
    linarith
  · rw [← hv₂]
    simp only [islandT]
    refine max_eq_left ?_
    have := min_le_right (β * vu) (β * ∑ j : Fin (n + 1), π i j * v₂ j)
    have := mul_le_mul_of_nonneg_left hE hβ0
    have := mul_lt_mul_of_pos_left hfx hθi
    linarith

/-- LS, Exercise 29.1(d), p. 1257, equation (2): with `v(θ_L, x₁) = v(θ_L, x₂) = βv_u` (part (c))
and `v(θ_H, xₖ) = θ_Hf′(xₖ) + βv_u` (case i on p. 1210, newcomers arrive), the threshold
conditions (29.2.5) at `(θ_H, x₂)` and (29.2.4) at `(θ_L, x₁)` give
`[θ_L + β(1 − p)θ_H]f′(x₁) = βpθ_Hf′(x₂)`. -/
theorem exercise_29_1_d_eq2 {p β vu θL θH f₁ f₂ : ℝ}
    (h5 : p * (θH * f₂ + β * vu) + (1 - p) * (β * vu) = vu)
    (h4 : θL * f₁ + β * (p * (β * vu) + (1 - p) * (θH * f₁ + β * vu)) = β * vu) :
    (θL + β * (1 - p) * θH) * f₁ = β * p * θH * f₂ := by
  have e1 : p * θH * f₂ = (1 - β) * vu := by linarith
  have e2 : (θL + β * (1 - p) * θH) * f₁ = β * (1 - β) * vu := by linear_combination h4
  rw [e2]; linear_combination (-β) * e1

/-- LS, Exercise 29.1(d), p. 1257, condition (1) is necessary: if (2) holds with
`x₁ = 2x̂ − x₂ < x₂` and `f′` positive and strictly decreasing, then `β(2p − 1)θ_H > θ_L`. -/
theorem exercise_29_1_d_cond {p β θL θH f₁ f₂ : ℝ} (hβ : 0 < β) (hp : 0 < p) (hθH : 0 < θH)
    (hf₂ : 0 < f₂) (hf : f₂ < f₁) (h2 : (θL + β * (1 - p) * θH) * f₁ = β * p * θH * f₂) :
    θL < β * (2 * p - 1) * θH := by
  have : β * p * θH * f₂ < β * p * θH * f₁ := by
    have : 0 < β * p * θH := by positivity
    nlinarith
  have hf₁ : 0 < f₁ := hf₂.trans hf
  nlinarith

/-- LS, Exercise 29.1(d), p. 1258: under condition (1), with `f′` positive, continuous and
strictly decreasing on `(0, ∞)` and `f′(x) → ∞` as `x → 0⁺` (29.2.1), equation (2) with
`x₁ = 2x̂ − x₂` has exactly one solution `x₂ ∈ (x̂, 2x̂)`. -/
theorem exercise_29_1_d_exists {fp : ℝ → ℝ} (hfc : ContinuousOn fp (Ioi 0))
    (hfa : StrictAntiOn fp (Ioi 0)) (hfpos : ∀ y, 0 < y → 0 < fp y)
    (hinada : Tendsto fp (𝓝[>] 0) atTop) {p β θL θH xh : ℝ} (hβ : 0 < β) (hp1 : p < 1)
    (hθL : 0 < θL) (hθH : 0 < θH) (hxh : 0 < xh) (h1 : θL < β * (2 * p - 1) * θH) :
    ∃! x₂, xh < x₂ ∧ x₂ < 2 * xh ∧
      (θL + β * (1 - p) * θH) * fp (2 * xh - x₂) = β * p * θH * fp x₂ := by
  have hp0 : 0 < p := by nlinarith [mul_pos hβ hθH]
  set K := θL + β * (1 - p) * θH with hK
  have hK0 : 0 < K := by
    have : 0 ≤ β * (1 - p) * θH := mul_nonneg (mul_nonneg hβ.le (by linarith)) hθH.le
    linarith
  set F : ℝ → ℝ := fun x ↦ K * fp (2 * xh - x) - β * p * θH * fp x with hF
  have hFx : F xh < 0 := by
    simp only [hF, show 2 * xh - xh = xh by ring]
    have := hfpos xh hxh
    have : K < β * p * θH := by rw [hK]; linarith
    nlinarith
  -- a point near `2x̂` where `F > 0`
  have hev := (hinada.eventually (eventually_gt_atTop (β * p * θH * fp xh / K))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < xh / 2 by positivity))
  obtain ⟨y, hy, hyI⟩ := hev.exists
  set x' := 2 * xh - y with hx'
  have hx'1 : xh < x' := by rw [hx']; linarith [hyI.2]
  have hx'2 : x' < 2 * xh := by rw [hx']; linarith [hyI.1]
  have hFx' : 0 < F x' := by
    simp only [hF, hx', show 2 * xh - (2 * xh - y) = y by ring]
    rw [div_lt_iff₀ hK0] at hy
    have : fp (2 * xh - y) ≤ fp xh := (hfa.antitoneOn (mem_Ioi.2 hxh)
      (mem_Ioi.2 (by linarith [hyI.2])) (by linarith [hyI.2]))
    have : 0 < β * p * θH := by positivity
    nlinarith
  have hcont : ContinuousOn F (Icc xh x') := by
    refine ContinuousOn.sub (continuousOn_const.mul (hfc.comp (continuousOn_const.sub
      continuousOn_id) fun x hx ↦ mem_Ioi.2 ?_)) (continuousOn_const.mul (hfc.mono fun x hx ↦
        mem_Ioi.2 (hxh.trans_le hx.1)))
    linarith [hx.2]
  obtain ⟨x₂, hxI, hx₂⟩ := intermediate_value_Icc hx'1.le hcont ⟨hFx.le, hFx'.le⟩
  have hne1 : x₂ ≠ xh := fun h ↦ by rw [h] at hx₂; linarith
  have hlt1 : xh < x₂ := lt_of_le_of_ne hxI.1 (Ne.symm hne1)
  have hlt2 : x₂ < 2 * xh := hxI.2.trans_lt hx'2
  have hmono : ∀ a b, xh < a → a < b → b < 2 * xh → F a < F b := by
    intro a b ha hab hb
    simp only [hF]
    have h1' : fp (2 * xh - a) < fp (2 * xh - b) := hfa (mem_Ioi.2 (by linarith))
      (mem_Ioi.2 (by linarith)) (by linarith)
    have h2' : fp b < fp a := hfa (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hab
    have : 0 < β * p * θH := by positivity
    nlinarith
  refine ⟨x₂, ⟨hlt1, hlt2, by simp only [hF] at hx₂; linarith⟩, fun z ⟨hz1, hz2, hz⟩ ↦ ?_⟩
  have hFz : F z = 0 := by simp only [hF]; linarith
  rcases lt_trichotomy z x₂ with h | h | h
  · have := hmono z x₂ hz1 h hlt2; linarith
  · exact h
  · have := hmono x₂ z hlt1 h hz2; linarith

/-- LS, Exercise 29.1(e), p. 1258: starting from the equal distribution `x̂` the planner moves
labour so that from period 1 on the distribution is the stationary one of part (b); the present
value of output as a function of `x₂` (with `x₁ = 2x̂ − x₂`) is
`½[θ_Lf(x₁) + θ_Hf(x̂)] + β/(1 − β){(p/2)[θ_Lf(x₁) + θ_Hf(x₂)] + ((1 − p)/2)[θ_L + θ_H]f(x₁)}`.
Its derivative vanishes iff (2) holds, and is positive at `x₂ = x̂` iff (1) holds. -/
theorem exercise_29_1_e {f fp : ℝ → ℝ} (hf : ∀ y, 0 < y → HasDerivAt f (fp y) y)
    {p β θL θH xh x₂ : ℝ} (hβ1 : β < 1) (hx₁ : 0 < 2 * xh - x₂) (hx₂ : 0 < x₂) :
    HasDerivAt (fun y ↦ (θL * f (2 * xh - y) + θH * f xh) / 2 + β / (1 - β) *
        (p / 2 * (θL * f (2 * xh - y) + θH * f y) +
          (1 - p) / 2 * ((θL + θH) * f (2 * xh - y))))
      ((β * p * θH * fp x₂ - (θL + β * (1 - p) * θH) * fp (2 * xh - x₂)) / (2 * (1 - β))) x₂ ∧
    ((β * p * θH * fp x₂ - (θL + β * (1 - p) * θH) * fp (2 * xh - x₂)) / (2 * (1 - β)) = 0 ↔
      (θL + β * (1 - p) * θH) * fp (2 * xh - x₂) = β * p * θH * fp x₂) ∧
    (0 < fp xh → (0 < (β * p * θH * fp xh - (θL + β * (1 - p) * θH) * fp (2 * xh - xh)) /
      (2 * (1 - β)) ↔ θL < β * (2 * p - 1) * θH)) := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, ?_, fun hfx ↦ ?_⟩
  · have hc : HasDerivAt (fun y ↦ f (2 * xh - y)) (fp (2 * xh - x₂) * -1) x₂ :=
      (hf _ hx₁).comp x₂ (((hasDerivAt_id' x₂).const_sub (2 * xh)).congr_deriv (by ring))
    have h := (((hc.const_mul θL).add_const (θH * f xh)).div_const 2).add
      ((((hc.const_mul θL).add ((hf x₂ hx₂).const_mul θH)).const_mul (p / 2)).add
        ((hc.const_mul (θL + θH)).const_mul ((1 - p) / 2)) |>.const_mul (β / (1 - β)))
    refine h.congr_deriv ?_
    field_simp
    ring
  · rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h (by positivity)
    · intro h; left; linarith
  · rw [show 2 * xh - xh = xh by ring, lt_div_iff₀ (by positivity), zero_mul]
    constructor
    · intro h
      have : 0 < (β * p * θH - (θL + β * (1 - p) * θH)) * fp xh := by linarith
      have := (pos_iff_pos_of_mul_pos this).2 hfx
      linarith
    · intro h
      have : 0 < β * p * θH - (θL + β * (1 - p) * θH) := by linarith
      nlinarith

/-! ### Exercise 29.2 -/

/-- LS, Exercise 29.2(a), p. 1258: with death probability `μ`, the worker's problem is McCall's
with discount `β̂ = β(1 − μ)` and `c = b`: the value of holding a wage (offer) `w` is
`v(w) = max{w/(1 − β̂), b + β̂∫v dF}` (LS Chapter 6's `mcVal`, (6.3.1)), of reservation form:
work iff `w ≥ w̄` (6.3.2). An employed worker at an accepted wage `w ≥ w̄` faces the same
comparison every period and never quits. -/
theorem exercise_29_2_a {F : Measure ℝ} [IsProbabilityMeasure F] (hi : Integrable id F)
    (b : ℝ) {β μ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∃ hb0 : 0 ≤ β * (1 - μ), ∃ hb1 : β * (1 - μ) < 1,
      (∀ w, LS.SearchUnemployment.mcVal F hi b hb0 hb1 w = max (w / (1 - β * (1 - μ)))
        (b + β * (1 - μ) * ∫ x, LS.SearchUnemployment.mcVal F hi b hb0 hb1 x ∂F)) ∧
      ∀ w ≥ SargentStachurski.AdditionalApplications.wstar F hi b hb0 hb1,
        LS.SearchUnemployment.mcVal F hi b hb0 hb1 w = w / (1 - β * (1 - μ)) := by
  have hb0 : 0 ≤ β * (1 - μ) := mul_nonneg hβ0 (by linarith)
  have hb1 : β * (1 - μ) < 1 := by nlinarith
  exact ⟨hb0, hb1, LS.SearchUnemployment.eq_6_3_1 hi b hb0 hb1,
    (LS.SearchUnemployment.eq_6_3_2 hi b hb0 hb1).2⟩

/-- LS, Exercise 29.2(b), p. 1259: the McCall reservation wage is nondecreasing in the discount
factor; hence a higher death probability `μ` (a lower `β(1 − μ)`) does not raise, and in general
lowers, the unemployed worker's reservation wage. -/
theorem exercise_29_2_b {F : Measure ℝ} [IsProbabilityMeasure F] (hi : Integrable id F)
    (b : ℝ) {β₁ β₂ : ℝ} (h0 : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (h1 : β₂ < 1) :
    SargentStachurski.AdditionalApplications.wstar F hi b h0 (h12.trans_lt h1) ≤
      SargentStachurski.AdditionalApplications.wstar F hi b (h0.trans h12) h1 := by
  set w₁ := SargentStachurski.AdditionalApplications.wstar F hi b h0 (h12.trans_lt h1)
  set w₂ := SargentStachurski.AdditionalApplications.wstar F hi b (h0.trans h12) h1
  have e1 := LS.SearchUnemployment.eq_6_3_3 hi b h0 (h12.trans_lt h1)
  have e2 := LS.SearchUnemployment.eq_6_3_3 hi b (h0.trans h12) h1
  have hI : ∀ w, 0 ≤ ∫ x, max (x - w) 0 ∂F :=
    fun w ↦ integral_nonneg fun x ↦ le_max_right _ _
  have hk : β₁ / (1 - β₁) ≤ β₂ / (1 - β₂) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  by_contra hcon
  have hlt : w₂ < w₁ := not_le.1 hcon
  have hmono : ∫ x, max (x - w₁) 0 ∂F ≤ ∫ x, max (x - w₂) 0 ∂F :=
    integral_mono (LS.SearchUnemployment.mc_integrable_posPart hi _)
      (LS.SearchUnemployment.mc_integrable_posPart hi _) fun x ↦
        max_le_max (by linarith) le_rfl
  have h2 : β₁ / (1 - β₁) * ∫ x, max (x - w₁) 0 ∂F ≤ β₂ / (1 - β₂) * ∫ x, max (x - w₂) 0 ∂F :=
    mul_le_mul hk hmono (hI _) (div_nonneg (h0.trans h12) (by linarith))
  linarith

/-- LS, Exercise 29.2(c), p. 1259: unemployed workers who draw below `w̄` stay unemployed, the
survivors are `1 − μ` and entrants `μ` are unemployed: `U′ = μ + (1 − μ)F(w̄)U`. The steady-state
unemployment rate is `u = μ/(1 − (1 − μ)F(w̄))`, increasing in `F(w̄)` (so in `w̄`). -/
theorem exercise_29_2_c {μ Fw U : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hF1 : Fw ≤ 1) :
    (U = μ + (1 - μ) * Fw * U ↔ U = μ / (1 - (1 - μ) * Fw)) ∧
      ∀ Fw', Fw ≤ Fw' → Fw' ≤ 1 → μ / (1 - (1 - μ) * Fw) ≤ μ / (1 - (1 - μ) * Fw') := by
  have hden : ∀ G, G ≤ 1 → 0 < 1 - (1 - μ) * G := fun G hG ↦ by nlinarith
  refine ⟨?_, fun Fw' h h' ↦ ?_⟩
  · rw [eq_div_iff (hden Fw hF1).ne']
    constructor <;> intro h <;> linarith
  · exact div_le_div_of_nonneg_left hμ0.le (hden Fw' h') (by nlinarith)

/-- The continuation value of Exercise 29.2(d) (expected over the next state), given the outside
value `Q` of drawing a new wage, boom premium `z` and discount `b = β(1 − μ)`. -/
noncomputable def ex292e (b z Q w : ℝ) : ℝ :=
  if w ≤ (1 - b) * Q - z then Q
  else if w ≤ (1 - b) * Q - b * z / 2 then (w + z + Q) / (2 - b) else (w + z / 2) / (1 - b)

/-- LS, Exercise 29.2(d), p. 1259: with i.i.d. booms (income `w + z`) and recessions (income
`w`), the expected value `e(w)` of holding wage `w` solves
`e = ½[max{w + z + be, Q} + max{w + be, Q}]` (`b = β(1 − μ)`, `Q` the value of drawing) uniquely,
by the explicit `ex292e`. The reservation wages are `w_B = (1 − b)Q − z < w_R = (1 − b)Q − bz/2`:
a worker with `w ∈ [w_B, w_R)` works in booms and quits in recessions. -/
theorem exercise_29_2_d {b z Q : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hz : 0 < z) :
    (1 - b) * Q - z < (1 - b) * Q - b * z / 2 ∧
    (∀ w, ex292e b z Q w = (max (w + z + b * ex292e b z Q w) Q +
      max (w + b * ex292e b z Q w) Q) / 2) ∧
    (∀ w e, e = (max (w + z + b * e) Q + max (w + b * e) Q) / 2 → e = ex292e b z Q w) ∧
    ∀ w, (1 - b) * Q - z ≤ w → w < (1 - b) * Q - b * z / 2 →
      Q ≤ w + z + b * ex292e b z Q w ∧ w + b * ex292e b z Q w < Q := by
  have h1b : 0 < 1 - b := by linarith
  have h2b : 0 < 2 - b := by linarith
  have hfix : ∀ w, ex292e b z Q w = (max (w + z + b * ex292e b z Q w) Q +
      max (w + b * ex292e b z Q w) Q) / 2 := by
    intro w
    simp only [ex292e]
    split_ifs with h1 h2
    · rw [max_eq_right (by nlinarith), max_eq_right (by nlinarith)]; ring
    · have e1 : Q ≤ w + z + b * ((w + z + Q) / (2 - b)) := by
        rw [← sub_nonneg]
        have : w + z + b * ((w + z + Q) / (2 - b)) - Q = 2 * (w - ((1 - b) * Q - z)) / (2 - b) := by
          field_simp; ring
        rw [this]; exact div_nonneg (by linarith) h2b.le
      have e2 : w + b * ((w + z + Q) / (2 - b)) ≤ Q := by
        rw [← sub_nonneg]
        have : Q - (w + b * ((w + z + Q) / (2 - b))) =
            2 * ((1 - b) * Q - b * z / 2 - w) / (2 - b) := by field_simp; ring
        rw [this]; exact div_nonneg (by linarith) h2b.le
      rw [max_eq_left e1, max_eq_right e2]
      field_simp; ring
    · have e1 : Q ≤ w + b * ((w + z / 2) / (1 - b)) := by
        rw [← sub_nonneg]
        have : w + b * ((w + z / 2) / (1 - b)) - Q = (w - ((1 - b) * Q - b * z / 2)) / (1 - b) := by
          field_simp; ring
        rw [this]; exact div_nonneg (by linarith) h1b.le
      rw [max_eq_left (by linarith), max_eq_left e1]
      field_simp; ring
  refine ⟨by nlinarith, hfix, fun w e he ↦ ?_, fun w hw1 hw2 ↦ ?_⟩
  · -- uniqueness: the map is a `b`-contraction
    set e' := ex292e b z Q w
    have he' := hfix w
    have hd : |e - e'| ≤ b * |e - e'| := by
      have a1 := abs_max_sub_max_le_abs (w + z + b * e) (w + z + b * e') Q
      have a2 := abs_max_sub_max_le_abs (w + b * e) (w + b * e') Q
      have r1 : |w + z + b * e - (w + z + b * e')| = b * |e - e'| := by
        rw [show w + z + b * e - (w + z + b * e') = b * (e - e') by ring, abs_mul,
          abs_of_nonneg hb0]
      have r2 : |w + b * e - (w + b * e')| = b * |e - e'| := by
        rw [show w + b * e - (w + b * e') = b * (e - e') by ring, abs_mul, abs_of_nonneg hb0]
      rw [r1] at a1; rw [r2] at a2
      have key : e - e' = ((max (w + z + b * e) Q - max (w + z + b * e') Q) +
          (max (w + b * e) Q - max (w + b * e') Q)) / 2 := by linarith
      conv_lhs => rw [key, abs_div, abs_two]
      have := abs_add_le (max (w + z + b * e) Q - max (w + z + b * e') Q)
        (max (w + b * e) Q - max (w + b * e') Q)
      linarith
    have : |e - e'| = 0 := by nlinarith [abs_nonneg (e - e')]
    exact sub_eq_zero.1 (abs_eq_zero.1 this)
  · simp only [ex292e]
    split_ifs with h1 h2
    · have h' : w = (1 - b) * Q - z := le_antisymm h1 hw1
      constructor <;> nlinarith
    · constructor
      · rw [← sub_nonneg]
        have : w + z + b * ((w + z + Q) / (2 - b)) - Q = 2 * (w - ((1 - b) * Q - z)) / (2 - b) := by
          field_simp; ring
        rw [this]; exact div_nonneg (by linarith) h2b.le
      · rw [← sub_pos]
        have : Q - (w + b * ((w + z + Q) / (2 - b))) =
            2 * ((1 - b) * Q - b * z / 2 - w) / (2 - b) := by field_simp; ring
        rw [this]; exact div_pos (by linarith) h2b
    · exact absurd hw2.le h2

/-- LS, Exercise 29.2(e), p. 1259: the law of motion of the fractions employed at
`w ∈ [w_B, w_R)` (`G`), unemployed (`U`) and employed at `w ≥ w_R` (`E`), when next period is a
boom or a recession (`Fb = F(w_B)`, `Fr = F(w_R)`). It preserves the population. -/
theorem exercise_29_2_e {μ Fb Fr G U E : ℝ} (h : G + U + E = 1) :
    -- boom next period
    (1 - μ) * (G + U * (Fr - Fb)) + (μ + (1 - μ) * U * Fb) + (1 - μ) * (E + U * (1 - Fr)) = 1 ∧
    -- recession next period
    0 + (μ + (1 - μ) * (U * Fr + G)) + (1 - μ) * (E + U * (1 - Fr)) = 1 := by
  constructor <;> linear_combination (1 - μ) * h

/-! ### Exercise 29.3 -/

/-- LS, Exercise 29.3(b), p. 1260: two draws in booms raise the value of searching. For an
increasing continuation value `e` (integrable as needed), the value of the best of two draws is at
least that of one: `∫e(max{w₁, w₂}) d(F ⊗ F) ≥ ∫e dF`, so `Q_B ≥ Q_R`. -/
theorem exercise_29_3_b_Q {F : Measure ℝ} [IsProbabilityMeasure F] {e : ℝ → ℝ}
    (he : Monotone e) (hi2 : Integrable (fun w : ℝ × ℝ ↦ e (max w.1 w.2)) (F.prod F))
    (hi1 : Integrable e F) : ∫ w, e w ∂F ≤ ∫ w : ℝ × ℝ, e (max w.1 w.2) ∂(F.prod F) := by
  have h1 : ∫ w : ℝ × ℝ, e w.1 ∂(F.prod F) = ∫ w, e w ∂F := by
    rw [integral_fun_fst]; simp
  rw [← h1]
  refine integral_mono ?_ hi2 fun w ↦ he (le_max_left _ _)
  have := hi1.comp_fst (ν := F)
  exact this

/-- LS, Exercise 29.3(a)-(b), p. 1260: with outside values `Q_R < Q_B` and the expected
continuation `e = ½[max{w + be, Q_B} + max{w + be, Q_R}]`, the reservation wages are
`w_R = Q_R − b(Q_B + Q_R)/2 < w_B = (1 − b)Q_B`, and a worker with `w ∈ [w_R, w_B)` works in
recessions but quits in booms (continuation values `(Q_B + Q_R)/2` below `w_R` and
`(Q_B + w)/(2 − b)` on `[w_R, w_B]`). -/
theorem exercise_29_3_b {b QB QR : ℝ} (hb1 : b < 1) (hQ : QR < QB) :
    QR - b * (QB + QR) / 2 < (1 - b) * QB ∧
    (∀ w, QR - b * (QB + QR) / 2 ≤ w → w ≤ (1 - b) * QB →
      (QB + w) / (2 - b) = (max (w + b * ((QB + w) / (2 - b))) QB +
        max (w + b * ((QB + w) / (2 - b))) QR) / 2 ∧
      QR ≤ w + b * ((QB + w) / (2 - b)) ∧ w + b * ((QB + w) / (2 - b)) ≤ QB) ∧
    ∀ w, w ≤ QR - b * (QB + QR) / 2 →
      (QB + QR) / 2 =
        (max (w + b * ((QB + QR) / 2)) QB + max (w + b * ((QB + QR) / 2)) QR) / 2 := by
  have h2b : 0 < 2 - b := by linarith
  refine ⟨by nlinarith, fun w hw1 hw2 ↦ ?_, fun w hw ↦ ?_⟩
  · have e1 : QR ≤ w + b * ((QB + w) / (2 - b)) := by
      rw [← sub_nonneg]
      have : w + b * ((QB + w) / (2 - b)) - QR =
          (2 * w + b * QB - (2 - b) * QR) / (2 - b) := by field_simp; ring
      rw [this]; refine div_nonneg ?_ h2b.le; nlinarith
    have e2 : w + b * ((QB + w) / (2 - b)) ≤ QB := by
      rw [← sub_nonneg]
      have : QB - (w + b * ((QB + w) / (2 - b))) = 2 * ((1 - b) * QB - w) / (2 - b) := by
        field_simp; ring
      rw [this]; exact div_nonneg (by linarith) h2b.le
    refine ⟨?_, e1, e2⟩
    rw [max_eq_right e2, max_eq_left e1]
    field_simp; ring
  · rw [max_eq_right (by nlinarith), max_eq_right (by nlinarith)]

/-! ### Exercise 29.4 -/

/-- LS, Exercise 29.4(a), p. 1261: in skill market `i` (output `hᵢ`, vacancy cost `chᵢ`, benefit
`b > 0`), the tightness condition (29.3.14) divided by `hᵢ` reads
`1 − b/hᵢ = (r + s + φθq(θ))c/((1 − φ)q(θ))`; with Cobb–Douglas matching, a higher skill level
gives strictly higher tightness and strictly lower unemployment `u = s/(s + Aθ^{1−α})`. -/
theorem exercise_29_4_a {A α r s φ c b h h' θ θ' : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hrs : 0 < r + s) (hs : 0 < s) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) (hb : 0 < b)
    (hh : 0 < h) (hhh' : h < h') (hθ : 0 < θ) (hθ' : 0 < θ')
    (he : 1 - b / h = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (he' : 1 - b / h' = (r + s + φ * θ' * cdq A α θ') * c / ((1 - φ) * cdq A α θ')) :
    θ < θ' ∧ s / (s + A * θ' ^ (1 - α)) < s / (s + A * θ ^ (1 - α)) := by
  have hlt : 1 - b / h < 1 - b / h' := by
    have : b / h' < b / h := div_lt_div_of_pos_left hb hh hhh'
    linarith
  have hθθ' : θ < θ' := mp_theta_mono_y (z := 0) hA hα0 hrs hc hφ0 hφ1 hθ hθ' hlt
    (by rw [sub_zero]; exact he) (by rw [sub_zero]; exact he')
  refine ⟨hθθ', ?_⟩
  have : θ ^ (1 - α) < θ' ^ (1 - α) := Real.rpow_lt_rpow hθ.le hθθ' (by linarith)
  have hp := Real.rpow_pos_of_pos hθ (1 - α)
  exact div_lt_div_of_pos_left hs (by positivity) (by nlinarith)

/-- LS, Exercise 29.4(c), p. 1261: if benefits are proportional to productivity, `b = ρhᵢ`, the
tightness condition `1 − ρ = …` does not involve `hᵢ`, so (by uniqueness) tightness and
unemployment are the same in every skill market. -/
theorem exercise_29_4_c {A α r s φ c ρ θ θ' : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hrs : 0 < r + s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) (hθ : 0 < θ) (hθ' : 0 < θ')
    (he : 1 - ρ = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (he' : 1 - ρ = (r + s + φ * θ' * cdq A α θ') * c / ((1 - φ) * cdq A α θ')) : θ = θ' := by
  rw [mp_cd_rhs hA hφ1 hθ] at he
  rw [mp_cd_rhs hA hφ1 hθ'] at he'
  exact (mp_cd_strictMono hA hα0 hrs hφ0 hφ1 hc).injOn (mem_Ici.2 hθ.le) (mem_Ici.2 hθ'.le)
    (he.symm.trans he')

end LS.SearchMatchingLotteries

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 29.5-29.11

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., Exercises 29.5-29.11,
pp. 1261-1268.

* **29.5** (a) (Marimon–Zilibotti): the match surplus `S(p) = (ph − (1 − β)U)/(1 − β(1 − s))`,
  the reservation match quality `p̄ = (1 − β)U/h`, `p̄ = b/h + φθc/(1 − φ)` from free entry, at most
  one equilibrium `(θ, p̄)`, and the steady-state unemployment rate.
* **29.6** (a) (Ljungqvist–Sargent): given the employment values, the value of unemployment with
  benefit `b` is the unique fixed point of `u = b + β∑ₖgₖmax{Eₖ, u}`, strictly increasing in `b`,
  so higher benefits (a higher replacement ratio) shrink the set of acceptable offers.
* **29.7** (temporary jobs): the unique continuation value, the reservation wage `(1 − β)Q`
  independent of the job's duration without layoff costs, the two reservation wages
  `(1 − β)Q + βμτ` (unemployed) `> (1 − β)(Q − τ)` (employed) with layoff costs, and the
  short-job reservation wage above the long-job one; the law of motion of `(N_s, N_l, U)`.
* **29.8** (Manuelli): (a)-(c) the DMP equations with a general matching function and the
  uniqueness of `θ`; (d) `y′ > y` raises `θ`; (e) the unemployment path after the jump, job
  creation and job destruction.
* **29.9** (workweek): (a) the joint surplus is maximised at `x = 1`; (b)-(c) equilibrium and
  (constrained) planner coincide iff `φ = α`; (d) a shorter workweek lowers tightness and raises
  unemployment.
* **29.10** (convex vacancy costs): (a) uniqueness and comparative statics of `θ` in `y`, `z` and
  `C′`; (b) the planner's condition and efficiency iff `φ = α`.
* **29.11** (subsistence and wealth): (a)-(b) `w*(0) = a < w*(1) = βEw < w*(2)`; (c) a constant
  unemployment rate under population growth; (d) redistributing towards wealthier types raises
  it; and the distribution of the duration of unemployment of a type-2 worker.
-/


namespace LS.SearchMatchingLotteries

open Filter Topology Set MeasureTheory

/-! ### Exercise 29.5 -/

/-- LS, Exercise 29.5(a), p. 1262: with `E(p) = w + β[sU + (1 − s)E(p)]` and
`J(p) = ph − w + β(1 − s)J(p)` (a destroyed job is a vacancy worth `0`), the match surplus is
`S(p) = E(p) − U + J(p) = (ph − (1 − β)U)/(1 − β(1 − s))`, whatever the wage. -/
theorem exercise_29_5_a_surplus {β s p hh w U E J : ℝ} (hd : 1 - β * (1 - s) ≠ 0)
    (hE : E = w + β * (s * U + (1 - s) * E)) (hJ : J = p * hh - w + β * (s * 0 + (1 - s) * J)) :
    E - U + J = (p * hh - (1 - β) * U) / (1 - β * (1 - s)) := by
  rw [eq_div_iff hd]
  linear_combination hE + hJ

/-- LS, Exercise 29.5(a): the match is formed iff `S(p) ≥ 0`, i.e. iff `p ≥ p̄ = (1 − β)U/h`. -/
theorem exercise_29_5_a_reservation {β s p hh U : ℝ} (hd : 0 < 1 - β * (1 - s)) (hh0 : 0 < hh) :
    0 ≤ (p * hh - (1 - β) * U) / (1 - β * (1 - s)) ↔ (1 - β) * U / hh ≤ p := by
  rw [div_nonneg_iff, div_le_iff₀ hh0]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · linarith
    · linarith
  · intro h; left; exact ⟨by linarith, hd.le⟩

/-- LS, Exercise 29.5(a): with `I = ∫S(p)⁺dG`, the worker's share `φI` and the firm's `(1 − φ)I`,
free entry `ch = βq(θ)(1 − φ)I` and `U = b + β[θq(θ)φI + U]` give
`(1 − β)U = b + φθch/(1 − φ)`, hence `p̄ = b/h + φθc/(1 − φ)`. -/
theorem exercise_29_5_a_U {β θ q φ c hh b U I : ℝ} (hφ1 : φ < 1) (hh0 : 0 < hh)
    (hentry : c * hh = β * q * ((1 - φ) * I)) (hU : U = b + β * (θ * q * (φ * I) + U)) :
    (1 - β) * U = b + φ * θ * c * hh / (1 - φ) ∧
      (1 - β) * U / hh = b / hh + φ * θ * c / (1 - φ) := by
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have key : (1 - β) * U = b + φ * θ * c * hh / (1 - φ) := by
    have : β * q * I = c * hh / (1 - φ) := by
      rw [eq_div_iff h1φ]; linarith
    have e : β * (θ * q * (φ * I)) = φ * θ * (β * q * I) := by ring
    rw [this] at e
    have : (1 - β) * U = b + β * (θ * q * (φ * I)) := by linarith
    rw [this, e]; ring
  refine ⟨key, ?_⟩
  rw [key]; field_simp

/-- LS, Exercise 29.5(a): the equilibrium `(θ, p̄)` is unique: if `p̄ᵢ = b/h + φθᵢc/(1 − φ)` and
`K = q(θᵢ)I(p̄ᵢ)` (`K > 0`) for `i = 1, 2`, with `q > 0` strictly decreasing and `I` (the expected
surplus) nonincreasing, then `θ₁ = θ₂`. -/
theorem exercise_29_5_a_unique {q Ib : ℝ → ℝ} (hq : StrictAntiOn q (Ioi 0))
    (hqpos : ∀ θ, 0 < θ → 0 < q θ) (hI : Antitone Ib) {b hh φ c K θ₁ θ₂ : ℝ} (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hc : 0 < c) (hK : 0 < K) (h₁ : 0 < θ₁) (h₂ : 0 < θ₂)
    (e₁ : K = q θ₁ * Ib (b / hh + φ * θ₁ * c / (1 - φ)))
    (e₂ : K = q θ₂ * Ib (b / hh + φ * θ₂ * c / (1 - φ))) : θ₁ = θ₂ := by
  have h1φ : 0 < 1 - φ := by linarith
  have key : ∀ a a', 0 < a → 0 < a' → a < a' →
      K = q a * Ib (b / hh + φ * a * c / (1 - φ)) →
      K = q a' * Ib (b / hh + φ * a' * c / (1 - φ)) → False := by
    intro a a' ha ha' hlt ea ea'
    have hpa : b / hh + φ * a * c / (1 - φ) ≤ b / hh + φ * a' * c / (1 - φ) := by
      have : φ * a * c ≤ φ * a' * c := by
        have := mul_le_mul_of_nonneg_left hlt.le hφ0.le
        nlinarith
      linarith [div_le_div_of_nonneg_right this h1φ.le]
    have hIa := hI hpa
    have hqa : q a' < q a := hq (mem_Ioi.2 ha) (mem_Ioi.2 ha') hlt
    have hIpos : 0 < Ib (b / hh + φ * a' * c / (1 - φ)) := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (hqpos a' ha').le (not_lt.1 hcon)
      linarith
    have := hqpos a' ha'
    nlinarith
  rcases lt_trichotomy θ₁ θ₂ with h | h | h
  · exact (key θ₁ θ₂ h₁ h₂ h e₁ e₂).elim
  · exact h
  · exact (key θ₂ θ₁ h₂ h₁ h e₂ e₁).elim

/-- LS, Exercise 29.5(a): in a steady state, `s(1 − u) = θq(θ)[1 − G(p̄)]u` iff
`u = s/(s + θq(θ)[1 − G(p̄)])` ((29.3.2) with the acceptance probability). -/
theorem exercise_29_5_a_u {s θ q Gb u : ℝ} (hd : 0 < s + θ * q * (1 - Gb)) :
    s * (1 - u) = θ * q * (1 - Gb) * u ↔ u = s / (s + θ * q * (1 - Gb)) :=
  eq_29_3_2 hd

/-! ### Exercise 29.6 -/

/-- LS, Exercise 29.6(a), p. 1262: with finitely many wage offers `k` (probabilities `gₖ`) and
given employment values `Eₖ` at the worker's human capital, the value of unemployment with
benefit `b` (after a rejection the worker stays unemployed with the same `b` and `h`) is the unique
`u` with `u = b + β∑ₖgₖmax{Eₖ, u}`. -/
theorem exercise_29_6_a_exists {K : Type*} [Fintype K] {g E : K → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hg1 : ∑ k, g k = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (b : ℝ) :
    ∃! u : ℝ, u = b + β * ∑ k, g k * max (E k) u := by
  set T : ℝ → ℝ := fun u ↦ b + β * ∑ k, g k * max (E k) u with hT
  have hc : ContractingWith β.toNNReal T := by
    refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Real.coe_toNNReal β hβ0, Real.dist_eq, Real.dist_eq]
    simp only [hT, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg hβ0]
    refine mul_le_mul_of_nonneg_left ?_ hβ0
    calc |∑ k, g k * (max (E k) u - max (E k) v)|
        ≤ ∑ k, |g k * (max (E k) u - max (E k) v)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, g k * |u - v| := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (hg0 k)]
          refine mul_le_mul_of_nonneg_left ?_ (hg0 k)
          rw [max_comm (E k), max_comm (E k)]
          exact abs_max_sub_max_le_abs _ _ _
      _ = |u - v| := by rw [← Finset.sum_mul, hg1, one_mul]
  exact ⟨_, (hc.fixedPoint_isFixedPt).symm, fun u hu ↦ hc.fixedPoint_unique hu.symm⟩

/-- LS, Exercise 29.6(a): the value of unemployment is strictly increasing in the benefit, so a
higher benefit (a higher replacement ratio `γ`, or higher past earnings) makes the worker accept a
subset of the offers he accepted before: reservation-wage behaviour shifts up. -/
theorem exercise_29_6_a_mono {K : Type*} [Fintype K] {g E : K → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hg1 : ∑ k, g k = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {b b' u u' : ℝ} (hbb' : b < b')
    (hu : u = b + β * ∑ k, g k * max (E k) u) (hu' : u' = b' + β * ∑ k, g k * max (E k) u') :
    u < u' ∧ ∀ k, u' ≤ E k → u ≤ E k := by
  have hlt : u < u' := by
    by_contra hcon
    have hle : u' ≤ u := not_lt.1 hcon
    have hs : ∑ k, g k * max (E k) u' ≥ ∑ k, g k * max (E k) u - (u - u') := by
      have : ∀ k, g k * max (E k) u' ≥ g k * max (E k) u - g k * (u - u') := by
        intro k
        have : max (E k) u - (u - u') ≤ max (E k) u' := by
          rcases le_total (E k) u' with h | h
          · rw [max_eq_right h, max_eq_right (h.trans hle)]; linarith
          · rw [max_eq_left h]
            rcases le_total (E k) u with h' | h'
            · rw [max_eq_right h']; linarith
            · rw [max_eq_left h']; linarith
        nlinarith [hg0 k]
      calc ∑ k, g k * max (E k) u' ≥ ∑ k, (g k * max (E k) u - g k * (u - u')) :=
            Finset.sum_le_sum fun k _ ↦ this k
        _ = ∑ k, g k * max (E k) u - (u - u') := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hg1, one_mul]
    have : u' - u ≥ (b' - b) - β * (u - u') := by
      rw [hu', hu]
      nlinarith
    nlinarith
  exact ⟨hlt, fun k hk ↦ hlt.le.trans hk⟩

/-! ### Exercise 29.7 -/

/-- The continuation value of Exercise 29.7 for a job with wage `w`, loss probability `μ`,
outside value `Q` and layoff cost `τ` (`τ = 0` without layoff costs). -/
noncomputable def ex297e (β μ τ Q w : ℝ) : ℝ :=
  if (1 - β) * (Q - τ) ≤ w then (w + β * μ * (Q - τ)) / (1 - β * (1 - μ)) else w + β * (Q - τ)

/-- LS, Exercise 29.7(a), p. 1263: the value of working at `w`,
`e = w + β[μ(Q − τ) + (1 − μ)max{e, Q − τ}]`, has exactly one solution, `ex297e`. -/
theorem exercise_29_7_a {β μ τ Q w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) :
    ex297e β μ τ Q w = w + β * (μ * (Q - τ) + (1 - μ) * max (ex297e β μ τ Q w) (Q - τ)) ∧
      ∀ e, e = w + β * (μ * (Q - τ) + (1 - μ) * max e (Q - τ)) → e = ex297e β μ τ Q w := by
  have hD : 0 < 1 - β * (1 - μ) := by nlinarith
  have hfix : ex297e β μ τ Q w =
      w + β * (μ * (Q - τ) + (1 - μ) * max (ex297e β μ τ Q w) (Q - τ)) := by
    simp only [ex297e]
    split_ifs with h
    · have : Q - τ ≤ (w + β * μ * (Q - τ)) / (1 - β * (1 - μ)) := by
        rw [le_div_iff₀ hD]; nlinarith
      rw [max_eq_left this]
      field_simp; ring
    · rw [max_eq_right (by nlinarith)]; ring
  refine ⟨hfix, fun e he ↦ ?_⟩
  set e' := ex297e β μ τ Q w
  have hb : 0 ≤ β * (1 - μ) := mul_nonneg hβ0 (by linarith)
  have hd : |e - e'| ≤ β * (1 - μ) * |e - e'| := by
    have key : e - e' = β * (1 - μ) * (max e (Q - τ) - max e' (Q - τ)) := by
      have := hfix; linear_combination he - this
    conv_lhs => rw [key]
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hb
  have hb1 : β * (1 - μ) < 1 := by nlinarith
  have : |e - e'| = 0 := by nlinarith [abs_nonneg (e - e')]
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

/-- LS, Exercise 29.7(c), p. 1264: with a layoff cost `τ ≥ 0`, a previously unemployed worker
accepts last period's offer iff `e ≥ Q`, i.e. iff `w ≥ (1 − β)Q + βμτ`; a previously employed
worker keeps working iff `e ≥ Q − τ`, i.e. iff `w ≥ (1 − β)(Q − τ)`; the second reservation wage
is lower when `τ > 0`. -/
theorem exercise_29_7_c {β μ τ Q w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hμ0 : 0 ≤ μ)
    (hτ : 0 ≤ τ) :
    (Q ≤ ex297e β μ τ Q w ↔ (1 - β) * Q + β * μ * τ ≤ w) ∧
      (Q - τ ≤ ex297e β μ τ Q w ↔ (1 - β) * (Q - τ) ≤ w) ∧
      (0 < τ → (1 - β) * (Q - τ) < (1 - β) * Q + β * μ * τ) := by
  have hD : 0 < 1 - β * (1 - μ) := by nlinarith
  refine ⟨?_, ?_, fun hτ' ↦ by nlinarith⟩
  · simp only [ex297e]
    split_ifs with h
    · rw [le_div_iff₀ hD]; constructor <;> intro h' <;> nlinarith
    · constructor
      · intro h'; nlinarith
      · intro h'; nlinarith
  · simp only [ex297e]
    split_ifs with h
    · rw [le_div_iff₀ hD]; constructor <;> intro _ <;> nlinarith
    · constructor
      · intro h'; nlinarith
      · intro h'; exact absurd h' h

/-- LS, Exercise 29.7(b), p. 1264: without layoff costs the reservation wage `(1 − β)Q` does not
depend on whether the job is short- or long-lasting: for every `μ`, `e_μ(w) ≥ Q ⟺ w ≥ (1 − β)Q`.
(At `w = (1 − β)Q` the job pays the annuity value of searching, whatever its duration.) -/
theorem exercise_29_7_b {β μ Q w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hμ0 : 0 ≤ μ) :
    Q ≤ ex297e β μ 0 Q w ↔ (1 - β) * Q ≤ w := by
  have := (exercise_29_7_c (Q := Q) (w := w) hβ0 hβ1 hμ0 le_rfl).1
  rw [this, mul_zero, add_zero]

/-- LS, Exercise 29.7(d), p. 1264: with a layoff cost `τ > 0`, an unemployed worker's
reservation wage for a short-lasting job (`μ_s`) exceeds that for a long-lasting job
(`μ_l < μ_s`): `(1 − β)Q + βμ_sτ > (1 − β)Q + βμ_lτ`. -/
theorem exercise_29_7_d {β μs μl τ Q : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hμ : μl < μs) :
    (1 - β) * Q + β * μl * τ < (1 - β) * Q + β * μs * τ := by
  have := mul_lt_mul_of_pos_left hμ (mul_pos hβ hτ)
  nlinarith

/-- LS, Exercise 29.7(e), p. 1264: with the reservation wages `w̄_s, w̄_l` (accepted jobs are
never quit, since the employed worker's reservation wage is lower) the fractions employed in short
and long jobs and unemployed evolve by
`N_s′ = (1 − μ_s)N_s + π_s[1 − F(w̄_s)]U`, `N_l′ = (1 − μ_l)N_l + π_l[1 − F(w̄_l)]U`,
`U′ = μ_sN_s + μ_lN_l + [π_sF(w̄_s) + π_lF(w̄_l)]U`, which preserves the population. -/
theorem exercise_29_7_e {μs μl πs πl Fs Fl Ns Nl U : ℝ} (hπ : πs + πl = 1)
    (h : Ns + Nl + U = 1) :
    ((1 - μs) * Ns + πs * (1 - Fs) * U) + ((1 - μl) * Nl + πl * (1 - Fl) * U) +
      (μs * Ns + μl * Nl + (πs * Fs + πl * Fl) * U) = 1 := by
  linear_combination h + U * hπ

/-! ### Exercise 29.8 -/

/-- LS, Exercise 29.8(a)-(b), p. 1265, for a general matching function: zero profits give
`w = y − (r + s)c/q(θ)` ((29.3.6)) and Nash bargaining gives `w = z + φ(y − z + θc)` ((29.3.13)). -/
theorem exercise_29_8_ab {r s φ y z c θ q w a J : ℝ} (hr : 0 < 1 + r) (hq : 0 < q) (hφ1 : φ < 1)
    (h3 : J = y - w + 1 / (1 + r) * (s * 0 + (1 - s) * J)) (h5 : J = c / (1 / (1 + r) * q))
    (h11 : w = a + φ * (y - a)) (h12 : a = z + φ * θ * c / (1 - φ)) :
    w = y - (r + s) / q * c ∧ w = z + φ * (y - z + θ * c) :=
  ⟨eq_29_3_6 hr hq h3 h5, eq_29_3_13 hφ1 h11 h12⟩

/-- LS, Exercise 29.8(c), p. 1265: the equilibrium tightness solves (29.3.14), whose right side
is strictly increasing in `θ` when `q` is positive and strictly decreasing; so there is at most one
equilibrium `θ` (one exactly, with Cobb–Douglas matching, `mp_cd_existsUnique`). -/
theorem exercise_29_8_c {q : ℝ → ℝ} (hq : StrictAntiOn q (Ioi 0))
    (hqpos : ∀ θ, 0 < θ → 0 < q θ) {r s φ c y z θ₁ θ₂ : ℝ} (hrs : 0 < r + s) (hφ0 : 0 ≤ φ)
    (hφ1 : φ < 1) (hc : 0 < c) (h₁ : 0 < θ₁) (h₂ : 0 < θ₂)
    (e₁ : y - z = (r + s + φ * θ₁ * q θ₁) * c / ((1 - φ) * q θ₁))
    (e₂ : y - z = (r + s + φ * θ₂ * q θ₂) * c / ((1 - φ) * q θ₂)) : θ₁ = θ₂ := by
  have h1φ : 0 < 1 - φ := by linarith
  have hform : ∀ θ, 0 < θ → (r + s + φ * θ * q θ) * c / ((1 - φ) * q θ) =
      c / (1 - φ) * ((r + s) / q θ + φ * θ) := by
    intro θ hθ; have := hqpos θ hθ; field_simp
  have hmono : ∀ a b, 0 < a → a < b → c / (1 - φ) * ((r + s) / q a + φ * a) <
      c / (1 - φ) * ((r + s) / q b + φ * b) := by
    intro a b ha hab
    have hb : 0 < b := ha.trans hab
    have hqab : q b < q a := hq (mem_Ioi.2 ha) (mem_Ioi.2 hb) hab
    have : (r + s) / q a < (r + s) / q b := div_lt_div_of_pos_left hrs (hqpos b hb) hqab
    have : φ * a ≤ φ * b := mul_le_mul_of_nonneg_left hab.le hφ0
    exact mul_lt_mul_of_pos_left (by linarith) (div_pos hc h1φ)
  rw [hform θ₁ h₁] at e₁
  rw [hform θ₂ h₂] at e₂
  rcases lt_trichotomy θ₁ θ₂ with h | h | h
  · have := hmono _ _ h₁ h; linarith
  · exact h
  · have := hmono _ _ h₂ h; linarith

/-- LS, Exercise 29.8(d), p. 1265: a permanent rise in productivity `y′ > y` raises the
equilibrium tightness, `θ′ > θ` (Cobb–Douglas matching). The tightness condition involves no
state variable (not `u`), so `θ` jumps at once to `θ′`. -/
theorem exercise_29_8_d {A α r s c z φ y y' θ θ' : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hrs : 0 < r + s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hθ : 0 < θ) (hθ' : 0 < θ')
    (hyy' : y < y') (h : y - z = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (h' : y' - z = (r + s + φ * θ' * cdq A α θ') * c / ((1 - φ) * cdq A α θ')) : θ < θ' :=
  mp_theta_mono_y hA hα hrs hc hφ0 hφ1 hθ hθ' hyy' h h'

/-- LS, Exercise 29.8(e), p. 1265: with job-finding rate `f = θ′q(θ′)` constant after the jump,
`u_{t+1} = u_t + JD_t − JC_t`, `JD_t = s(1 − u_t)`, `JC_t = fu_t`, has the solution
`u_t = u* + (1 − s − f)ᵗ(u₀ − u*)`, `u* = s/(s + f)`; if `s + f ≤ 1` and `u₀ ≥ u*`, unemployment
falls monotonically to `u*`, job creation falls and job destruction rises, both converging to
`su*·f/s = fu*`. -/
theorem exercise_29_8_e {s f : ℝ} {u : ℕ → ℝ} (hs : 0 < s) (hf : 0 < f) (hsf : s + f ≤ 1)
    (hrec : ∀ t, u (t + 1) = u t + s * (1 - u t) - f * u t) (h0 : s / (s + f) ≤ u 0) :
    (∀ t, u t = s / (s + f) + (1 - s - f) ^ t * (u 0 - s / (s + f))) ∧
      (∀ t, u (t + 1) ≤ u t) ∧ (∀ t, s / (s + f) ≤ u t) ∧
      (∀ t, f * u (t + 1) ≤ f * u t ∧ s * (1 - u t) ≤ s * (1 - u (t + 1))) ∧
      Tendsto u atTop (𝓝 (s / (s + f))) := by
  set us := s / (s + f) with hus
  have hsf0 : 0 < s + f := by linarith
  have hfix : us = us + s * (1 - us) - f * us := by
    have : s * (1 - us) - f * us = 0 := by rw [hus]; field_simp; ring
    linarith
  have hclosed : ∀ t, u t = us + (1 - s - f) ^ t * (u 0 - us) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hrec t, ih, pow_succ]; linear_combination (-1 : ℝ) * hfix
  have hr0 : 0 ≤ 1 - s - f := by linarith
  have hr1 : 1 - s - f < 1 := by linarith
  have hd0 : 0 ≤ u 0 - us := by linarith
  have hdec : ∀ t, u (t + 1) ≤ u t := by
    intro t
    rw [hclosed (t + 1), hclosed t, pow_succ]
    have := pow_nonneg hr0 t
    have : (1 - s - f) ^ t * (1 - s - f) * (u 0 - us) ≤ (1 - s - f) ^ t * (u 0 - us) := by
      have := mul_nonneg this hd0
      nlinarith
    linarith
  have hge : ∀ t, us ≤ u t := fun t ↦ by
    rw [hclosed t]; have := pow_nonneg hr0 t; nlinarith
  refine ⟨hclosed, hdec, hge, fun t ↦ ⟨mul_le_mul_of_nonneg_left (hdec t) hf.le,
    mul_le_mul_of_nonneg_left (by linarith [hdec t]) hs.le⟩, ?_⟩
  have ht : Tendsto (fun t ↦ us + (1 - s - f) ^ t * (u 0 - us)) atTop (𝓝 (us + 0 * (u 0 - us))) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const _)
  rw [zero_mul, add_zero] at ht
  exact ht.congr fun t ↦ (hclosed t).symm

/-! ### Exercise 29.9 -/

/-- LS, Exercise 29.9(a), p. 1266: a match with workweek `x ∈ [0, 1]` produces `yx` at work and
`z(1 − x)` at home; its surplus over unemployment `(y − z)x` is strictly maximised at `x = 1` when
`y > z`, so in the unconstrained equilibrium `x = 1` and the model is the basic one of §29.3. -/
theorem exercise_29_9_a {y z x : ℝ} (hyz : z < y) (hx1 : x < 1) :
    y * x + z * (1 - x) - z < y * 1 + z * (1 - 1) - z := by nlinarith

/-- LS, Exercise 29.9(b)-(c), p. 1266: with workweek `x ∈ (0, 1]` (`x = 1` unconstrained, `x = x*`
restricted) the equilibrium condition is (29.3.14) with `y − z` replaced by `(y − z)x`, and the
(constrained) planner's is (29.3.19) likewise; with `q = Aθ^{−α}` they have the same solution iff
`φ = α`. -/
theorem exercise_29_9_bc {A α r s c y z x φ θe θp : ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hrs : 0 < r + s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (he0 : 0 < θe)
    (hp0 : 0 < θp)
    (he : (y - z) * x - 0 = (r + s + φ * θe * cdq A α θe) * c / ((1 - φ) * cdq A α θe))
    (hp : (y - z) * x - 0 = (r + s + α * θp * cdq A α θp) * c / ((1 - α) * cdq A α θp)) :
    θe = θp ↔ φ = α :=
  (mp_hosios_cd hA hα0 hα1 hrs hc hφ0 hφ1 he0 hp0 he hp).1

/-- LS, Exercise 29.9(d), p. 1267: a tighter workweek restriction `x* < x**` lowers market
tightness and raises unemployment `u = s/(s + Aθ^{1−α})` (fewer jobs); the per-period payment
`wx + z(1 − x) = z + φ[(y − z)x + θc]` falls. -/
theorem exercise_29_9_d {A α r s c y z φ x x' θ θ' : ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hrs : 0 < r + s) (hs : 0 < s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hyz : z < y) (hxx' : x < x') (hθ : 0 < θ) (hθ' : 0 < θ')
    (h : (y - z) * x - 0 = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (h' : (y - z) * x' - 0 = (r + s + φ * θ' * cdq A α θ') * c / ((1 - φ) * cdq A α θ')) :
    θ < θ' ∧ s / (s + A * θ' ^ (1 - α)) < s / (s + A * θ ^ (1 - α)) ∧
      z + φ * ((y - z) * x + θ * c) ≤ z + φ * ((y - z) * x' + θ' * c) := by
  have hlt : θ < θ' := mp_theta_mono_y hA hα0 hrs hc hφ0 hφ1 hθ hθ'
    (by nlinarith : (y - z) * x < (y - z) * x') h h'
  refine ⟨hlt, ?_, ?_⟩
  · have : θ ^ (1 - α) < θ' ^ (1 - α) := Real.rpow_lt_rpow hθ.le hlt (by linarith)
    have hp := Real.rpow_pos_of_pos hθ (1 - α)
    exact div_lt_div_of_pos_left hs (by positivity) (by nlinarith)
  · have : (y - z) * x + θ * c ≤ (y - z) * x' + θ' * c := by nlinarith
    nlinarith

/-! ### Exercise 29.10 -/

/-- Vacancies per worker in the steady state of Exercise 29.10: `v(θ) = θu(θ)`,
`u = s/(s + θq(θ))`, with `q = Aθ^{−α}` is `θs/(s + Aθ^{1−α})`; it is strictly increasing. -/
theorem exercise_29_10_v_mono {A α s : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hs : 0 < s) :
    StrictMonoOn (fun θ ↦ θ * s / (s + A * θ ^ (1 - α))) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  have hform : ∀ t, 0 < t → t * s / (s + A * t ^ (1 - α)) = s / (s / t + A * t ^ (-α)) := by
    intro t ht
    rw [Real.rpow_sub ht, Real.rpow_one, Real.rpow_neg ht.le]
    have := Real.rpow_pos_of_pos ht α
    field_simp
  simp only
  rw [hform a ha', hform b hb']
  have h1 : s / b < s / a := div_lt_div_of_pos_left hs ha' hab
  have h2 : b ^ (-α) < a ^ (-α) := Real.rpow_lt_rpow_of_neg ha' hab (by linarith)
  have hpos : 0 < s / b + A * b ^ (-α) := by
    have := Real.rpow_pos_of_pos hb' (-α); positivity
  exact div_lt_div_of_pos_left hs hpos (by nlinarith)

/-- LS, Exercise 29.10(a), p. 1267: with vacancies supplied at the price `C′(v)`, the
equilibrium condition is `y − z = (r + s + φθq)C′(v(θ))/((1 − φ)q)`. With Cobb–Douglas matching and
`C′` positive and increasing its right side is strictly increasing in `θ`; hence a larger `y − z`
(a higher `y` or a lower `z`) gives a strictly higher `θ`, and a uniformly higher marginal cost
schedule `C₂′ ≥ C₁′` a weakly lower `θ`. -/
theorem exercise_29_10_a {A α r s φ : ℝ} {Cp₁ Cp₂ : ℝ → ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hrs : 0 < r + s) (hs : 0 < s) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hC₁ : MonotoneOn Cp₁ (Ioi 0)) (hC₁pos : ∀ v, 0 < v → 0 < Cp₁ v) {Y Y' θ θ' : ℝ}
    (hθ : 0 < θ) (hθ' : 0 < θ') :
    (Y < Y' → Y = (r + s + φ * θ * cdq A α θ) * Cp₁ (θ * s / (s + A * θ ^ (1 - α))) /
        ((1 - φ) * cdq A α θ) →
      Y' = (r + s + φ * θ' * cdq A α θ') * Cp₁ (θ' * s / (s + A * θ' ^ (1 - α))) /
        ((1 - φ) * cdq A α θ') → θ < θ') ∧
    ((∀ v, 0 < v → Cp₁ v ≤ Cp₂ v) →
      Y = (r + s + φ * θ * cdq A α θ) * Cp₁ (θ * s / (s + A * θ ^ (1 - α))) /
        ((1 - φ) * cdq A α θ) →
      Y = (r + s + φ * θ' * cdq A α θ') * Cp₂ (θ' * s / (s + A * θ' ^ (1 - α))) /
        ((1 - φ) * cdq A α θ') → θ' ≤ θ) := by
  have h1φ : 0 < 1 - φ := by linarith
  set v : ℝ → ℝ := fun t ↦ t * s / (s + A * t ^ (1 - α)) with hv
  have hvpos : ∀ t, 0 < t → 0 < v t := fun t ht ↦ by
    have := Real.rpow_pos_of_pos ht (1 - α); simp only [hv]; positivity
  have hvm := exercise_29_10_v_mono hA hα0 hs
  have hG := mp_cd_strictMono (c := 1) hA hα0 hrs hφ0 hφ1 one_pos
  have hform : ∀ (Cp : ℝ → ℝ) t, 0 < t → (r + s + φ * t * cdq A α t) * Cp (v t) /
      ((1 - φ) * cdq A α t) = Cp (v t) * (1 / (1 - φ) * ((r + s) / A * t ^ α + φ * t)) := by
    intro Cp t ht
    rw [show (r + s + φ * t * cdq A α t) * Cp (v t) / ((1 - φ) * cdq A α t) =
      (r + s + φ * t * cdq A α t) * 1 / ((1 - φ) * cdq A α t) * Cp (v t) by ring,
      mp_cd_rhs hA hφ1 ht]
    ring
  have hRpos : ∀ t, 0 < t → 0 < 1 / (1 - φ) * ((r + s) / A * t ^ α + φ * t) := fun t ht ↦ by
    have := Real.rpow_pos_of_pos ht α
    have : 0 ≤ φ * t := mul_nonneg hφ0 ht.le
    have : 0 < (r + s) / A * t ^ α := by positivity
    positivity
  -- strict monotonicity of the right side in `θ`
  have hRmono : ∀ a b, 0 < a → a < b → Cp₁ (v a) * (1 / (1 - φ) * ((r + s) / A * a ^ α + φ * a)) <
      Cp₁ (v b) * (1 / (1 - φ) * ((r + s) / A * b ^ α + φ * b)) := by
    intro a b ha hab
    have hb : 0 < b := ha.trans hab
    have hCv : Cp₁ (v a) ≤ Cp₁ (v b) :=
      hC₁ (mem_Ioi.2 (hvpos a ha)) (mem_Ioi.2 (hvpos b hb)) (hvm ha hb hab).le
    have hg := hG (mem_Ici.2 ha.le) (mem_Ici.2 hb.le) hab
    simp only [] at hg
    have := hC₁pos (v a) (hvpos a ha)
    have := hRpos a ha
    nlinarith
  refine ⟨fun hYY' hY hY' ↦ ?_, fun hC hY hY' ↦ ?_⟩
  · rw [hform Cp₁ θ hθ] at hY
    rw [hform Cp₁ θ' hθ'] at hY'
    by_contra hcon
    rcases eq_or_lt_of_le (not_lt.1 hcon) with h | h
    · rw [h] at hY'; linarith
    · have := hRmono θ' θ hθ' h; linarith
  · rw [hform Cp₁ θ hθ] at hY
    rw [hform Cp₂ θ' hθ'] at hY'
    by_contra hcon
    have h : θ < θ' := not_le.1 hcon
    have h1 := hRmono θ θ' hθ h
    have h2 : Cp₁ (v θ') * (1 / (1 - φ) * ((r + s) / A * θ' ^ α + φ * θ')) ≤
        Cp₂ (v θ') * (1 / (1 - φ) * ((r + s) / A * θ' ^ α + φ * θ')) :=
      mul_le_mul_of_nonneg_right (hC _ (hvpos θ' hθ')) (hRpos θ' hθ').le
    linarith

/-- LS, Exercise 29.10(b), p. 1267: the planner's first-order conditions with vacancy cost
`C(v)` are those of (29.3.17)-(29.3.18) with `c` replaced by `C′(v)`, so at a stationary
solution `y − z = (r + s + αθq)C′(v)/((1 − α)q)` ((29.3.19)); the market equilibrium (with the
same `θ`, `v`) is efficient iff `φ = α`. -/
theorem exercise_29_10_b {r s α φ y z θ q q' Cv lam : ℝ} (t : ℕ) (hr : 0 < 1 + r)
    (hrs : 0 < r + s) (hα1 : α < 1) (hφ1 : φ < 1) (hq : 0 < q) (hθ : 0 < θ) (hC : 0 < Cv)
    (hel : q' * θ = -α * q)
    (h17 : -(1 / (1 + r)) ^ t * Cv + (1 / (1 + r)) ^ t * lam * (q' * θ + q) = 0)
    (h18 : -((1 / (1 + r)) ^ t * lam) + (1 / (1 + r)) ^ (t + 1) * (y - z) +
      (1 / (1 + r)) ^ (t + 1) * lam * ((1 - s) + q' * θ ^ 2) = 0)
    (heq : y - z = (r + s + φ * θ * q) * Cv / ((1 - φ) * q)) :
    y - z = (r + s + α * θ * q) * Cv / ((1 - α) * q) ∧ φ = α := by
  have hp := eq_29_3_19 t hr hα1 hq hel h17 h18
  exact ⟨hp, mp_hosios hrs hC hθ hq hφ1 hα1 heq hp⟩

/-! ### Exercise 29.11 -/

/-- LS, Exercise 29.11(a), p. 1268: wealth evolves as `k′ = (k − a)/β` (`1 + r = β⁻¹`) while
unemployed, so a type-2 worker (`a(1 + β)`) becomes type 1 (`a`) and a type-1 worker type 0 (`0`)
after one rejection; a type-0 worker cannot finance a period without income (`0 < a`), so must
accept every offer in `[a, b]`: `w*(0) = a`. A type-1 worker compares `w/(1 − β)` with the value
`βEw/(1 − β)` of rejecting once and then accepting, so accepts iff `w ≥ w*(1) = βEw`. -/
theorem exercise_29_11_a {a β Ew w : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (a * (1 + β) - a) / β = a ∧ (a - a) / β = 0 ∧
      (β * Ew / (1 - β) ≤ w / (1 - β) ↔ β * Ew ≤ w) := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨by field_simp; ring, by simp, div_le_div_iff_of_pos_right h1β⟩

/-- LS, Exercise 29.11(b), p. 1268: with `Ew > a/β` and offers below `βEw` having positive
probability (`a` lies in the support), `w*(0) = a < w*(1) = βEw < w*(2) = β∫max{w, w*(1)} dF`:
wealthier workers are choosier, so financial wealth and the probability of employment are
negatively related across workers. -/
theorem exercise_29_11_b {F : Measure ℝ} [IsProbabilityMeasure F] (hi : Integrable id F)
    {a β : ℝ} (hβ : 0 < β) (hEw : a / β < ∫ w, w ∂F)
    (hsupp : 0 < F (Iio (β * ∫ w, w ∂F))) :
    a < β * ∫ w, w ∂F ∧ β * ∫ w, w ∂F < β * ∫ w, max w (β * ∫ w, w ∂F) ∂F := by
  set c := β * ∫ w, w ∂F with hc
  refine ⟨by rw [div_lt_iff₀ hβ] at hEw; linarith, ?_⟩
  have hsplit : ∀ w : ℝ, max w c = w + max (c - w) 0 := fun w ↦ by
    rcases le_total w c with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hint : Integrable (fun w : ℝ ↦ max (c - w) 0) F :=
    ((integrable_const c).sub hi).sup (integrable_const 0)
  have hpos : 0 < ∫ w, max (c - w) 0 ∂F := by
    refine (integral_pos_iff_support_of_nonneg (f := fun w : ℝ ↦ max (c - w) 0)
      (fun w ↦ le_max_right _ _) hint).2 ?_
    have : Function.support (fun w : ℝ ↦ max (c - w) 0) = Iio c := by
      ext w
      simp only [Function.mem_support, mem_Iio, ne_eq]
      constructor
      · intro h; by_contra hcon; exact h (max_eq_right (by linarith))
      · intro h; rw [max_eq_left (by linarith)]; linarith
    rw [this]; exact hsupp
  simp_rw [hsplit]
  have hadd := integral_add (μ := F) hi hint
  simp only [id] at hadd
  rw [hadd]
  nlinarith

/-- The unemployment rate of Exercise 29.11(c), with rejection probabilities `R₁ = F(w*(1))`,
`R₂ = F(w*(2))` and population growth `n`. -/
noncomputable def ex2911u (n φ₁ φ₂ R₁ R₂ : ℝ) : ℝ :=
  n / (1 + n) * (1 + (φ₁ * R₁ + φ₂ * R₂) / (1 + n) + φ₂ * R₂ * R₁ / (1 + n) ^ 2)

/-- LS, Exercise 29.11(c), p. 1268: with `N_t = N₀(1 + n)ᵗ`, the unemployed at `t` are all
`nN_{t−1}`
newborns, the newborns of `t − 1` of types 1 and 2 who rejected, and those of `t − 2` of type 2
who rejected twice: `U_t = nN_{t−1} + nN_{t−2}(φ₁R₁ + φ₂R₂) + nN_{t−3}φ₂R₂R₁`. The unemployment
rate `U_t/N_t` is the constant `ex2911u`. -/
theorem exercise_29_11_c {n N₀ φ₁ φ₂ R₁ R₂ : ℝ} (hn : 0 < n) (hN : 0 < N₀) (t : ℕ) :
    (n * (N₀ * (1 + n) ^ (t + 2)) + n * (N₀ * (1 + n) ^ (t + 1)) * (φ₁ * R₁ + φ₂ * R₂) +
        n * (N₀ * (1 + n) ^ t) * (φ₂ * R₂ * R₁)) / (N₀ * (1 + n) ^ (t + 3)) =
      ex2911u n φ₁ φ₂ R₁ R₂ := by
  simp only [ex2911u]
  have : (0 : ℝ) < 1 + n := by linarith
  field_simp
  ring

/-- LS, Exercise 29.11(d), p. 1268: redistributing towards wealth raises unemployment: more
type-2 workers (fewer of type 0) raise the rate, and so does moving workers from type 1 to type 2
(since `R₁ ≤ R₂`). -/
theorem exercise_29_11_d {n φ₁ φ₂ φ₂' R₁ R₂ d : ℝ} (hn : 0 < n) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hR : R₁ ≤ R₂) (hφ : φ₂ ≤ φ₂') (hd : 0 ≤ d) :
    ex2911u n φ₁ φ₂ R₁ R₂ ≤ ex2911u n φ₁ φ₂' R₁ R₂ ∧
      ex2911u n φ₁ φ₂ R₁ R₂ ≤ ex2911u n (φ₁ - d) (φ₂ + d) R₁ R₂ := by
  simp only [ex2911u]
  have h1n : 0 < 1 + n := by linarith
  have hk : 0 < n / (1 + n) := by positivity
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hk.le
    have h1 : (φ₁ * R₁ + φ₂ * R₂) / (1 + n) ≤ (φ₁ * R₁ + φ₂' * R₂) / (1 + n) :=
      div_le_div_of_nonneg_right (by nlinarith) h1n.le
    have h2 : φ₂ * R₂ * R₁ / (1 + n) ^ 2 ≤ φ₂' * R₂ * R₁ / (1 + n) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hR₂ hR₁]) (by positivity)
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ hk.le
    have h1 : (φ₁ * R₁ + φ₂ * R₂) / (1 + n) ≤ ((φ₁ - d) * R₁ + (φ₂ + d) * R₂) / (1 + n) :=
      div_le_div_of_nonneg_right (by nlinarith) h1n.le
    have h2 : φ₂ * R₂ * R₁ / (1 + n) ^ 2 ≤ (φ₂ + d) * R₂ * R₁ / (1 + n) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hR₂ hR₁]) (by positivity)
    linarith

/-- LS, Exercise 29.11, extra credit, p. 1268: a type-2 worker is unemployed for one period
(birth) with probability `1 − R₂`, two with `R₂(1 − R₁)` and three with `R₂R₁` (then, as type 0,
accepts surely): the probabilities sum to one and the mean duration is `1 + R₂ + R₂R₁`. -/
theorem exercise_29_11_duration (R₁ R₂ : ℝ) :
    (1 - R₂) + R₂ * (1 - R₁) + R₂ * R₁ = 1 ∧
      1 * (1 - R₂) + 2 * (R₂ * (1 - R₁)) + 3 * (R₂ * R₁) = 1 + R₂ + R₂ * R₁ := by
  constructor <;> ring

end LS.SearchMatchingLotteries

set_option linter.style.longLine false
#print axioms LS.SearchMatchingLotteries.McStochastic
#print axioms LS.SearchMatchingLotteries.mcPush
#print axioms LS.SearchMatchingLotteries.McStationary
#print axioms LS.SearchMatchingLotteries.mcSq
#print axioms LS.SearchMatchingLotteries.mc_push_sub
#print axioms LS.SearchMatchingLotteries.mc_push_sum
#print axioms LS.SearchMatchingLotteries.mc_push_prob
#print axioms LS.SearchMatchingLotteries.mc_push_sq
#print axioms LS.SearchMatchingLotteries.mc_sq_stochastic
#print axioms LS.SearchMatchingLotteries.mc_l1_contract
#print axioms LS.SearchMatchingLotteries.mc_doeblin_unique
#print axioms LS.SearchMatchingLotteries.mc_doeblin_exists
#print axioms LS.SearchMatchingLotteries.mc_doeblin_existsUnique
#print axioms LS.SearchMatchingLotteries.mc_stationary_sq
#print axioms LS.SearchMatchingLotteries.mc_twoStep_existsUnique
#print axioms LS.SearchMatchingLotteries.islandT
#print axioms LS.SearchMatchingLotteries.island_monotone
#print axioms LS.SearchMatchingLotteries.island_contracting
#print axioms LS.SearchMatchingLotteries.eq_29_2_3
#print axioms LS.SearchMatchingLotteries.island_fixedPoint_mem
#print axioms LS.SearchMatchingLotteries.island_le_of_le
#print axioms LS.SearchMatchingLotteries.island_abel
#print axioms LS.SearchMatchingLotteries.island_fosd
#print axioms LS.SearchMatchingLotteries.IslandPersistent
#print axioms LS.SearchMatchingLotteries.island_persistent_mono
#print axioms LS.SearchMatchingLotteries.island_mono_theta
#print axioms LS.SearchMatchingLotteries.island_antitone_x
#print axioms LS.SearchMatchingLotteries.island_case_i
#print axioms LS.SearchMatchingLotteries.island_case_ii
#print axioms LS.SearchMatchingLotteries.island_thresholds
#print axioms LS.SearchMatchingLotteries.eq_29_7_20
#print axioms LS.SearchMatchingLotteries.island_antitone_tau
#print axioms LS.SearchMatchingLotteries.islandNext
#print axioms LS.SearchMatchingLotteries.island_case_1
#print axioms LS.SearchMatchingLotteries.island_case_2
#print axioms LS.SearchMatchingLotteries.island_case_3
#print axioms LS.SearchMatchingLotteries.island_next_mem
#print axioms LS.SearchMatchingLotteries.island_next_low
#print axioms LS.SearchMatchingLotteries.island_next_high
#print axioms LS.SearchMatchingLotteries.islandX
#print axioms LS.SearchMatchingLotteries.island_X_invariant
#print axioms LS.SearchMatchingLotteries.island_xp0_mem
#print axioms LS.SearchMatchingLotteries.islandGamma
#print axioms LS.SearchMatchingLotteries.island_gamma_stochastic
#print axioms LS.SearchMatchingLotteries.island_gamma_doeblin
#print axioms LS.SearchMatchingLotteries.island_stationary_unique
#print axioms LS.SearchMatchingLotteries.island_no_realloc_fixed
#print axioms LS.SearchMatchingLotteries.island_no_realloc_nonunique
#print axioms LS.SearchMatchingLotteries.cdM
#print axioms LS.SearchMatchingLotteries.cdq
#print axioms LS.SearchMatchingLotteries.eq_29_3_1
#print axioms LS.SearchMatchingLotteries.eq_29_3_2
#print axioms LS.SearchMatchingLotteries.eq_29_3_5
#print axioms LS.SearchMatchingLotteries.eq_29_3_6
#print axioms LS.SearchMatchingLotteries.nash_le
#print axioms LS.SearchMatchingLotteries.nash_eq_iff
#print axioms LS.SearchMatchingLotteries.eq_29_3_10
#print axioms LS.SearchMatchingLotteries.eq_29_3_11
#print axioms LS.SearchMatchingLotteries.eq_29_3_12
#print axioms LS.SearchMatchingLotteries.eq_29_3_13
#print axioms LS.SearchMatchingLotteries.eq_29_3_14
#print axioms LS.SearchMatchingLotteries.mp_cd_rhs
#print axioms LS.SearchMatchingLotteries.mp_cd_strictMono
#print axioms LS.SearchMatchingLotteries.mp_cd_existsUnique
#print axioms LS.SearchMatchingLotteries.mp_rhs_strictMono_phi
#print axioms LS.SearchMatchingLotteries.mp_theta_anti_phi
#print axioms LS.SearchMatchingLotteries.mp_theta_mono_y
#print axioms LS.SearchMatchingLotteries.eq_29_3_17
#print axioms LS.SearchMatchingLotteries.eq_29_3_18
#print axioms LS.SearchMatchingLotteries.eq_29_3_19
#print axioms LS.SearchMatchingLotteries.mp_hosios
#print axioms LS.SearchMatchingLotteries.mp_hosios_cd
#print axioms LS.SearchMatchingLotteries.mp_slope_indiff
#print axioms LS.SearchMatchingLotteries.mp_slope_eq
#print axioms LS.SearchMatchingLotteries.eq_29_3_20
#print axioms LS.SearchMatchingLotteries.mp_tangency_hosios
#print axioms LS.SearchMatchingLotteries.eq_29_3_21
#print axioms LS.SearchMatchingLotteries.mp_wtilde
#print axioms LS.SearchMatchingLotteries.het_update_deriv
#print axioms LS.SearchMatchingLotteries.eq_29_4_5
#print axioms LS.SearchMatchingLotteries.het_annuity
#print axioms LS.SearchMatchingLotteries.eq_29_4_6
#print axioms LS.SearchMatchingLotteries.eq_29_4_7
#print axioms LS.SearchMatchingLotteries.eq_29_4_8
#print axioms LS.SearchMatchingLotteries.eq_29_4_9
#print axioms LS.SearchMatchingLotteries.eq_29_4_11
#print axioms LS.SearchMatchingLotteries.eq_29_4_12
#print axioms LS.SearchMatchingLotteries.eq_29_4_13
#print axioms LS.SearchMatchingLotteries.eq_29_4_14
#print axioms LS.SearchMatchingLotteries.het_mix_iff
#print axioms LS.SearchMatchingLotteries.het_mix_compressed
#print axioms LS.SearchMatchingLotteries.eq_29_4_15
#print axioms LS.SearchMatchingLotteries.eq_29_4_16
#print axioms LS.SearchMatchingLotteries.het_total_iff
#print axioms LS.SearchMatchingLotteries.het_tension
#print axioms LS.SearchMatchingLotteries.footnote_29_1
#print axioms LS.SearchMatchingLotteries.footnote_29_2
#print axioms LS.SearchMatchingLotteries.eq_29_4_18
#print axioms LS.SearchMatchingLotteries.eq_29_4_19
#print axioms LS.SearchMatchingLotteries.eq_29_4_20
#print axioms LS.SearchMatchingLotteries.sep_u_deriv
#print axioms LS.SearchMatchingLotteries.eq_29_4_21
#print axioms LS.SearchMatchingLotteries.het_separate_hosios
#print axioms LS.SearchMatchingLotteries.sep_wage_diff
#print axioms LS.SearchMatchingLotteries.eq_29_4_22
#print axioms LS.SearchMatchingLotteries.moen_pv
#print axioms LS.SearchMatchingLotteries.moen_foc
#print axioms LS.SearchMatchingLotteries.eq_29_4_23
#print axioms LS.SearchMatchingLotteries.moen_theta_q
#print axioms LS.SearchMatchingLotteries.moen_rhs_strictAnti
#print axioms LS.SearchMatchingLotteries.moen_unique
#print axioms LS.SearchMatchingLotteries.lot_supergrad
#print axioms LS.SearchMatchingLotteries.lot_supergrad_le
#print axioms LS.SearchMatchingLotteries.lot_strictMono
#print axioms LS.SearchMatchingLotteries.lot_objective_equal
#print axioms LS.SearchMatchingLotteries.lot_foc_equal
#print axioms LS.SearchMatchingLotteries.eq_29_5_2
#print axioms LS.SearchMatchingLotteries.lot_h_supergrad
#print axioms LS.SearchMatchingLotteries.lot_case_1
#print axioms LS.SearchMatchingLotteries.lot_case_3
#print axioms LS.SearchMatchingLotteries.lot_case_2
#print axioms LS.SearchMatchingLotteries.lot_case_2_example
#print axioms LS.SearchMatchingLotteries.lot_g_slope
#print axioms LS.SearchMatchingLotteries.lotF
#print axioms LS.SearchMatchingLotteries.lot_g_concave
#print axioms LS.SearchMatchingLotteries.lot_F_eq_min
#print axioms LS.SearchMatchingLotteries.lotH
#print axioms LS.SearchMatchingLotteries.lot_H_supergrad
#print axioms LS.SearchMatchingLotteries.lot_H_supergrad_lt
#print axioms LS.SearchMatchingLotteries.lot_g_ratio
#print axioms LS.SearchMatchingLotteries.lot_F_concave
#print axioms LS.SearchMatchingLotteries.lot_F_max
#print axioms LS.SearchMatchingLotteries.lot_reject_N0
#print axioms LS.SearchMatchingLotteries.lot_reject_N1
#print axioms LS.SearchMatchingLotteries.lot_A0_full
#print axioms LS.SearchMatchingLotteries.LotWage
#print axioms LS.SearchMatchingLotteries.lot_interior_eq
#print axioms LS.SearchMatchingLotteries.eq_29_7_1
#print axioms LS.SearchMatchingLotteries.lay_reservation
#print axioms LS.SearchMatchingLotteries.eq_29_7_2
#print axioms LS.SearchMatchingLotteries.eq_29_7_3
#print axioms LS.SearchMatchingLotteries.eq_29_7_5
#print axioms LS.SearchMatchingLotteries.eq_29_7_4
#print axioms LS.SearchMatchingLotteries.eq_29_7_6
#print axioms LS.SearchMatchingLotteries.eq_29_7_7
#print axioms LS.SearchMatchingLotteries.eq_29_7_8
#print axioms LS.SearchMatchingLotteries.eq_29_7_9
#print axioms LS.SearchMatchingLotteries.eq_29_7_12
#print axioms LS.SearchMatchingLotteries.eq_29_7_11
#print axioms LS.SearchMatchingLotteries.layPbar
#print axioms LS.SearchMatchingLotteries.layW
#print axioms LS.SearchMatchingLotteries.layN
#print axioms LS.SearchMatchingLotteries.eq_29_7_13
#print axioms LS.SearchMatchingLotteries.eq_29_7_14
#print axioms LS.SearchMatchingLotteries.eq_29_7_15
#print axioms LS.SearchMatchingLotteries.lay_uniform_verify
#print axioms LS.SearchMatchingLotteries.lay_N_eq
#print axioms LS.SearchMatchingLotteries.lay_N_deriv
#print axioms LS.SearchMatchingLotteries.lay_N_deriv_zero
#print axioms LS.SearchMatchingLotteries.layIslandT
#print axioms LS.SearchMatchingLotteries.layIsland_monotone
#print axioms LS.SearchMatchingLotteries.layIsland_contracting
#print axioms LS.SearchMatchingLotteries.eq_29_7_16
#print axioms LS.SearchMatchingLotteries.eq_29_7_17
#print axioms LS.SearchMatchingLotteries.eq_29_7_18
#print axioms LS.SearchMatchingLotteries.lay_island_T0
#print axioms LS.SearchMatchingLotteries.eq_29_7_19
#print axioms LS.SearchMatchingLotteries.eq_29_7_19_strict
#print axioms LS.SearchMatchingLotteries.lay_island_pbar_anti
#print axioms LS.SearchMatchingLotteries.eq_29_7_22
#print axioms LS.SearchMatchingLotteries.eq_29_7_25
#print axioms LS.SearchMatchingLotteries.eq_29_7_26
#print axioms LS.SearchMatchingLotteries.eq_29_7_27
#print axioms LS.SearchMatchingLotteries.eq_29_7_29
#print axioms LS.SearchMatchingLotteries.eq_29_7_32
#print axioms LS.SearchMatchingLotteries.mp_two_tier
#print axioms LS.SearchMatchingLotteries.mp_pv_worker
#print axioms LS.SearchMatchingLotteries.mp_separation_shares
#print axioms LS.SearchMatchingLotteries.mp_pv_firm
#print axioms LS.SearchMatchingLotteries.eq_29_8_1
#print axioms LS.SearchMatchingLotteries.kw_max_linear
#print axioms LS.SearchMatchingLotteries.kw_argmax
#print axioms LS.SearchMatchingLotteries.kw_sign
#print axioms LS.SearchMatchingLotteries.kw_br
#print axioms LS.SearchMatchingLotteries.kw_three_equilibria
#print axioms LS.SearchMatchingLotteries.eq_29_8_4_5
#print axioms LS.SearchMatchingLotteries.kw_mixed
#print axioms LS.SearchMatchingLotteries.kw_pure
#print axioms LS.SearchMatchingLotteries.kwW
#print axioms LS.SearchMatchingLotteries.eq_29_8_6
#print axioms LS.SearchMatchingLotteries.eq_29_8_7
#print axioms LS.SearchMatchingLotteries.eq_29_8_8
#print axioms LS.SearchMatchingLotteries.kw_W_zero
#print axioms LS.SearchMatchingLotteries.kw_W_sub
#print axioms LS.SearchMatchingLotteries.kw_welfare_iff
#print axioms LS.SearchMatchingLotteries.kw_optimal_money
#print axioms LS.SearchMatchingLotteries.kw_Mstar_anti
#print axioms LS.SearchMatchingLotteries.kw_Mstar_tendsto
#print axioms LS.SearchMatchingLotteries.exercise_29_1_a
#print axioms LS.SearchMatchingLotteries.ex291pi
#print axioms LS.SearchMatchingLotteries.ex291Gamma
#print axioms LS.SearchMatchingLotteries.exercise_29_1_b
#print axioms LS.SearchMatchingLotteries.exercise_29_1_c
#print axioms LS.SearchMatchingLotteries.exercise_29_1_d_eq2
#print axioms LS.SearchMatchingLotteries.exercise_29_1_d_cond
#print axioms LS.SearchMatchingLotteries.exercise_29_1_d_exists
#print axioms LS.SearchMatchingLotteries.exercise_29_1_e
#print axioms LS.SearchMatchingLotteries.exercise_29_2_a
#print axioms LS.SearchMatchingLotteries.exercise_29_2_b
#print axioms LS.SearchMatchingLotteries.exercise_29_2_c
#print axioms LS.SearchMatchingLotteries.ex292e
#print axioms LS.SearchMatchingLotteries.exercise_29_2_d
#print axioms LS.SearchMatchingLotteries.exercise_29_2_e
#print axioms LS.SearchMatchingLotteries.exercise_29_3_b_Q
#print axioms LS.SearchMatchingLotteries.exercise_29_3_b
#print axioms LS.SearchMatchingLotteries.exercise_29_4_a
#print axioms LS.SearchMatchingLotteries.exercise_29_4_c
#print axioms LS.SearchMatchingLotteries.exercise_29_5_a_surplus
#print axioms LS.SearchMatchingLotteries.exercise_29_5_a_reservation
#print axioms LS.SearchMatchingLotteries.exercise_29_5_a_U
#print axioms LS.SearchMatchingLotteries.exercise_29_5_a_unique
#print axioms LS.SearchMatchingLotteries.exercise_29_5_a_u
#print axioms LS.SearchMatchingLotteries.exercise_29_6_a_exists
#print axioms LS.SearchMatchingLotteries.exercise_29_6_a_mono
#print axioms LS.SearchMatchingLotteries.ex297e
#print axioms LS.SearchMatchingLotteries.exercise_29_7_a
#print axioms LS.SearchMatchingLotteries.exercise_29_7_c
#print axioms LS.SearchMatchingLotteries.exercise_29_7_b
#print axioms LS.SearchMatchingLotteries.exercise_29_7_d
#print axioms LS.SearchMatchingLotteries.exercise_29_7_e
#print axioms LS.SearchMatchingLotteries.exercise_29_8_ab
#print axioms LS.SearchMatchingLotteries.exercise_29_8_c
#print axioms LS.SearchMatchingLotteries.exercise_29_8_d
#print axioms LS.SearchMatchingLotteries.exercise_29_8_e
#print axioms LS.SearchMatchingLotteries.exercise_29_9_a
#print axioms LS.SearchMatchingLotteries.exercise_29_9_bc
#print axioms LS.SearchMatchingLotteries.exercise_29_9_d
#print axioms LS.SearchMatchingLotteries.exercise_29_10_v_mono
#print axioms LS.SearchMatchingLotteries.exercise_29_10_a
#print axioms LS.SearchMatchingLotteries.exercise_29_10_b
#print axioms LS.SearchMatchingLotteries.exercise_29_11_a
#print axioms LS.SearchMatchingLotteries.exercise_29_11_b
#print axioms LS.SearchMatchingLotteries.ex2911u
#print axioms LS.SearchMatchingLotteries.exercise_29_11_c
#print axioms LS.SearchMatchingLotteries.exercise_29_11_d
#print axioms LS.SearchMatchingLotteries.exercise_29_11_duration
