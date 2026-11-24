/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Nonnegative investment (HM, §7.4.1, pp. 398–401)

With irreversible investment the Bellman equation (7.15) restricts the choice to
`D_{K,Z} = [(1 − δ)K, Zf(K) + (1 − δ)K]`. Heer and Maußner offer two implementations.

1. Skip grid points below `(1 − δ)Kᵢ` in the search; "since `(1 − δ)Kᵢ < Kᵢ`, this `r` always
   exists" (`irr_search_start`).
2. Leave the algorithm unchanged and cap consumption at output, (7.16):
   `C = Z_jKᵢ^α` if `K_k ≤ (1 − δ)Kᵢ`, and `Z_jKᵢ^α + (1 − δ)Kᵢ − K_k` otherwise. The text claims
   "this indeed imposes the constraint", and that once `V¹` is increasing "the algorithm does not
   pick capital stocks that violate the constraint".

What is true: the capped return is `u(min(y, y + (1 − δ)K − K′))`, which agrees with the
constrained return on `D_{K,Z}` (`irr_capped_eq_on_feasible`); choosing `K′ < (1 − δ)K` under
the cap is free disposal of capital. If the continuation value is increasing and the grid
contains `(1 − δ)Kᵢ`, the capped problem has the constrained value and (for a strictly
increasing continuation value) only feasible maximisers (`irr_capped_correct`). Without the
grid point `(1 − δ)Kᵢ` both conclusions fail, even with a strictly increasing continuation
value (`irr_capped_counterexample`); and with the initial `V⁰ = 0` the maximisers of the capped
problem are exactly the grid points `K_k ≤ (1 − δ)Kᵢ` (`irr_capped_zero_value`), i.e. the
book's own first step selects a point that violates the constraint unless it equals
`(1 − δ)Kᵢ`.
-/

namespace HM.ValueFunctionIteration

/-- HM, (7.15), p. 399: the feasible set `D_{K,Z} = [(1 − δ)K, Zf(K) + (1 − δ)K]` is nonempty
iff output `Zf(K)` is nonnegative, and it is compact. -/
theorem irr_feasible_set (δ K y : ℝ) :
    ((Set.Icc ((1 - δ) * K) (y + (1 - δ) * K)).Nonempty ↔ 0 ≤ y) ∧
      IsCompact (Set.Icc ((1 - δ) * K) (y + (1 - δ) * K)) := by
  refine ⟨?_, isCompact_Icc⟩
  rw [Set.nonempty_Icc]
  constructor <;> intro h <;> linarith

/-- HM, p. 400: the search can always start: on an increasing grid, from any index `k` there is
an index `k′ ≥ k` with `K_{k′} ≥ (1 − δ)Kᵢ` (namely `max k i`), since `(1 − δ)Kᵢ ≤ Kᵢ`. -/
theorem irr_search_start {n : ℕ} {K : Fin n → ℝ} (hK : Monotone K) {δ : ℝ} (hδ : 0 ≤ δ)
    (i k : Fin n) (hKi : 0 ≤ K i) : ∃ k', k ≤ k' ∧ (1 - δ) * K i ≤ K k' := by
  refine ⟨max k i, le_max_left _ _, ?_⟩
  have h1 : K i ≤ K (max k i) := hK (le_max_right _ _)
  nlinarith

/-- HM, (7.16), p. 400: consumption capped at output `y = Z_jKᵢ^α` when the choice `K′` is
below `k₀ = (1 − δ)Kᵢ`. -/
noncomputable def cappedC (y k₀ K' : ℝ) : ℝ := if K' ≤ k₀ then y else y + k₀ - K'

/-- The capped consumption is `min(y, y + (1 − δ)K − K′)`: the household may dispose of capital
for free but cannot eat it. -/
theorem irr_cappedC_eq_min (y k₀ K' : ℝ) : cappedC y k₀ K' = min y (y + k₀ - K') := by
  unfold cappedC
  split_ifs with h
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]

/-- HM, (7.16), p. 400: on the feasible set `K′ ≥ (1 − δ)K` the capped return is the return of
(7.15). -/
theorem irr_capped_eq_on_feasible (u : ℝ → ℝ) {y k₀ K' : ℝ} (h : k₀ ≤ K') :
    u (cappedC y k₀ K') = u (y + k₀ - K') := by
  unfold cappedC
  split_ifs with h'
  · have : K' = k₀ := le_antisymm h' h
    rw [this]
    ring_nf
  · rfl

/-- HM, (7.16), p. 400, the true statement: if the continuation value `W` is increasing and
the grid point `k₀ = (1 − δ)Kᵢ` is available, every infeasible choice `K″ < k₀` does no better
under the cap than the feasible choice `k₀`, and strictly worse if `W` is strictly increasing.
So the capped problem has the value of the constrained one and, for strictly increasing `W`,
only feasible maximisers. -/
theorem irr_capped_correct (u W : ℝ → ℝ) (β : ℝ) (hβ : 0 ≤ β) {y k₀ K'' : ℝ}
    (hK'' : K'' < k₀) :
    (Monotone W →
      u (cappedC y k₀ K'') + β * W K'' ≤ u (y + k₀ - k₀) + β * W k₀) ∧
    (StrictMono W → 0 < β →
      u (cappedC y k₀ K'') + β * W K'' < u (y + k₀ - k₀) + β * W k₀) := by
  have hc : cappedC y k₀ K'' = y + k₀ - k₀ := by
    unfold cappedC
    simp only [hK''.le, ↓reduceIte]
    ring
  rw [hc]
  refine ⟨fun hW => ?_, fun hW hβ' => ?_⟩
  · have := hW hK''.le
    nlinarith
  · have := hW hK''
    nlinarith

/-- HM, p. 400, "with condition (7.16) imposed, the algorithm does not pick capital stocks
that violate the constraint" is false when `(1 − δ)Kᵢ` is not a grid point: with grid
`{0, 1}`, `(1 − δ)Kᵢ = 1/2`, output `y = 1`, `u(C) = −1/C` (`η = 2`), `β = 1/2` and the strictly
increasing continuation value `W(0) = 0`, `W(1) = 1`, the capped objective is `−1` at the
infeasible `K′ = 0` and `−3/2` at the only feasible grid point `K′ = 1`: the capped problem
picks the infeasible point and overstates the value. -/
theorem irr_capped_counterexample :
    let u : ℝ → ℝ := fun C => -1 / C
    let W : ℝ → ℝ := fun K => K
    StrictMono W ∧ (0 : ℝ) < 1 / 2 ∧ ¬ ((1 : ℝ) / 2 ≤ 0) ∧ (1 : ℝ) / 2 ≤ 1 ∧
      u (cappedC 1 (1 / 2) 0) + 1 / 2 * W 0 = -1 ∧
      u (cappedC 1 (1 / 2) 1) + 1 / 2 * W 1 = -3 / 2 ∧
      u (1 + 1 / 2 - 1) + 1 / 2 * W 1 = -3 / 2 := by
  intro u W
  refine ⟨strictMono_id, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · simp only [u, W, cappedC]; norm_num
  · simp only [u, W, cappedC]; norm_num
  · simp only [u, W]; norm_num

/-- HM, p. 400, the first iteration from `V⁰ = 0`: with a strictly increasing `u`, the capped
objective `u(C̃(K′))` is maximal exactly at the grid points `K′ ≤ (1 − δ)Kᵢ`, all of which
violate the constraint except `(1 − δ)Kᵢ` itself. -/
theorem irr_capped_zero_value (u : ℝ → ℝ) (hu : StrictMono u) {y k₀ : ℝ} (G : Set ℝ)
    (hG : ∃ K ∈ G, K ≤ k₀) (K' : ℝ) :
    (∀ K ∈ G, u (cappedC y k₀ K) ≤ u (cappedC y k₀ K')) ↔ K' ≤ k₀ := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨K, hK, hKk⟩ := hG
    have := h K hK
    have hc' : ¬ K' ≤ k₀ := not_le.2 hc
    unfold cappedC at this
    simp only [hKk, hc', ↓reduceIte] at this
    have := hu.le_iff_le.1 this
    linarith
  · intro hK K _
    unfold cappedC
    simp only [hK, ↓reduceIte]
    split_ifs with h
    · exact le_rfl
    · exact hu.monotone (by push Not at h; linarith)

end HM.ValueFunctionIteration
