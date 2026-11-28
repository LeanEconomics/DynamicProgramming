/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchMatchingLotteries.Island
import Mathlib.Tactic.LinearCombination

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
