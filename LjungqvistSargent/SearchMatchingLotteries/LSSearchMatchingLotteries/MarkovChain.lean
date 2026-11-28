/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic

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
