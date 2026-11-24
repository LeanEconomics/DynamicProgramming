/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MarkovDecisionProcesses.Bellman
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi

/-!
# The discrete deterministic Ramsey model (HM, §§7.1–7.2, pp. 369–376)

Heer and Maußner replace the Ramsey model (7.1) by a model whose state space is a finite grid
`K = {K₁ < ⋯ < Kₙ}` and iterate on the discrete Bellman equation

`vᵢ^{s+1} = max_{K_j ∈ Dᵢ} u(f(Kᵢ) − K_j) + β v_j^s`,  `Dᵢ = {K ∈ K : K ≤ f(Kᵢ)}` (p. 373).

We build this problem as a Markov decision process of Sargent and Stachurski (Vol. 1, Ch. 5),
with states and actions the grid indices `Fin n` and deterministic transitions, and obtain from
that library: the Bellman equation of the discrete problem, the `β`-contraction property, the
convergence of value function iteration from any starting vector (p. 370, p. 373) and its
linear rate `‖v^{s+1} − v*‖ ≤ β‖v^s − v*‖` (p. 376).

Also proved: the size `nᵈ` of a `d`-dimensional grid (the curse of dimensionality, p. 370); the
uneven grid `Kᵢ = K₁ + Δ(i − 1)²` ends at `Kₙ` and has increasing spacing, and the grid with
constant logarithmic distance ends at `Kₙ` (p. 372); the two initial value functions of p. 373
and p. 374 (the solution `K′ = 0` of the problem with zero continuation value, and the
stationary value `u(f(K*) − K*)/(1 − β)`); and the first iterate from `v = 0` on the grid.

Departure: the grid problem needs `Dᵢ ≠ ∅`, i.e. some grid point not above `f(Kᵢ)`; the book
leaves this implicit. We assume it (it holds whenever `K₁ ≤ f(Kᵢ)` for all `i`).
-/

namespace HM.ValueFunctionIteration

open Finset
open SargentStachurski.MarkovDecisionProcesses

/-! ### The curse of dimensionality (p. 370) -/

/-- HM, §7.1, p. 370: a `d`-dimensional grid with `n` points in each dimension has `nᵈ`
elements (the curse of dimensionality). -/
theorem grids_curse_of_dimensionality (n d : ℕ) : Fintype.card (Fin d → Fin n) = n ^ d := by
  simp

/-! ### Grids (p. 372) -/

/-- HM, p. 372: the uneven grid `Kᵢ = K₁ + Δ(i − 1)²`, `Δ = (Kₙ − K₁)/(n − 1)²`, indexed from
`i = 1`. -/
noncomputable def unevenGrid (K₁ Kₙ : ℝ) (n i : ℕ) : ℝ :=
  K₁ + (Kₙ - K₁) / ((n : ℝ) - 1) ^ 2 * ((i : ℝ) - 1) ^ 2

/-- HM, p. 372: the uneven grid starts at `K₁`. -/
theorem grids_uneven_first (K₁ Kₙ : ℝ) (n : ℕ) : unevenGrid K₁ Kₙ n 1 = K₁ := by
  simp [unevenGrid]

/-- HM, p. 372: the uneven grid ends at `Kₙ` (for `n ≥ 2`). -/
theorem grids_uneven_last (K₁ Kₙ : ℝ) {n : ℕ} (hn : 2 ≤ n) : unevenGrid K₁ Kₙ n n = Kₙ := by
  have h : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold unevenGrid
  field_simp
  ring

/-- HM, p. 372: for `K₁ < Kₙ` the uneven grid is strictly increasing in `i ≥ 1`. -/
theorem grids_uneven_strictMono (K₁ Kₙ : ℝ) (hK : K₁ < Kₙ) {n : ℕ} (hn : 2 ≤ n) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) : unevenGrid K₁ Kₙ n i < unevenGrid K₁ Kₙ n j := by
  unfold unevenGrid
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (Kₙ - K₁) / ((n : ℝ) - 1) ^ 2 :=
    div_pos (by linarith) (pow_pos (by linarith) 2)
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have : ((i : ℝ) - 1) ^ 2 < ((j : ℝ) - 1) ^ 2 := by nlinarith
  nlinarith

/-- HM, p. 372: the uneven grid has more points in the lower part of the interval: its spacing
`K_{i+1} − Kᵢ = Δ(2i − 1)` increases with `i`. -/
theorem grids_uneven_spacing (K₁ Kₙ : ℝ) (n i : ℕ) :
    unevenGrid K₁ Kₙ n (i + 1) - unevenGrid K₁ Kₙ n i =
      (Kₙ - K₁) / ((n : ℝ) - 1) ^ 2 * (2 * (i : ℝ) - 1) := by
  unfold unevenGrid
  push_cast
  ring

/-- HM, p. 372: the grid with constant logarithmic distance, `Kᵢ = K₁ exp((i − 1)Δ)`,
`Δ = (ln Kₙ − ln K₁)/(n − 1)`. -/
noncomputable def logGrid (K₁ Kₙ : ℝ) (n i : ℕ) : ℝ :=
  K₁ * Real.exp (((i : ℝ) - 1) * ((Real.log Kₙ - Real.log K₁) / ((n : ℝ) - 1)))

/-- HM, p. 372: the logarithmic grid ends at `Kₙ` (for `0 < K₁`, `0 < Kₙ`, `n ≥ 2`). -/
theorem grids_log_last {K₁ Kₙ : ℝ} (h₁ : 0 < K₁) (hₙ : 0 < Kₙ) {n : ℕ} (hn : 2 ≤ n) :
    logGrid K₁ Kₙ n n = Kₙ := by
  have h : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold logGrid
  rw [mul_div_cancel₀ _ h, Real.exp_sub, Real.exp_log hₙ, Real.exp_log h₁]
  field_simp

/-- HM, p. 372: neighbouring points of the logarithmic grid have the constant distance
`Δ = ln K_{i+1} − ln Kᵢ`. -/
theorem grids_log_spacing {K₁ Kₙ : ℝ} (h₁ : 0 < K₁) (n i : ℕ) :
    Real.log (logGrid K₁ Kₙ n (i + 1)) - Real.log (logGrid K₁ Kₙ n i) =
      (Real.log Kₙ - Real.log K₁) / ((n : ℝ) - 1) := by
  unfold logGrid
  rw [Real.log_mul h₁.ne' (Real.exp_pos _).ne', Real.log_mul h₁.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  push_cast
  ring

/-! ### The discrete Ramsey model as a Markov decision process (p. 373) -/

/-- HM, p. 373: the discrete Ramsey model on the grid `K : Fin n → ℝ` with resources `f`,
utility `u` and discount factor `β`. States and actions are grid indices; the feasible set is
`Dᵢ = {j : K_j ≤ f(Kᵢ)}`, the return `u(f(Kᵢ) − K_j)`, and the next state is `j` for sure. -/
noncomputable def ramseyMDP {n : ℕ} (K : Fin n → ℝ) (f u : ℝ → ℝ) (β : ℝ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hD : ∀ i, ∃ j, K j ≤ f (K i)) : MDP (Fin n) (Fin n) where
  Γ i := univ.filter fun j => K j ≤ f (K i)
  Γ_nonempty i := by
    obtain ⟨j, hj⟩ := hD i
    exact ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩⟩
  β := β
  β_pos := hβ0
  β_lt_one := hβ1
  r i j := u (f (K i) - K j)
  P _ j i' := if i' = j then 1 else 0
  P_nonneg _ _ _ := by split_ifs <;> norm_num
  P_rowsum _ j := by simp

variable {n : ℕ} (K : Fin n → ℝ) (f u : ℝ → ℝ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
  (hD : ∀ i, ∃ j, K j ≤ f (K i))

/-- HM, p. 373: `K_j ∈ Dᵢ` iff `K_j ≤ f(Kᵢ)`. -/
theorem grids_mem_Γ {i j : Fin n} :
    j ∈ (ramseyMDP K f u β hβ0 hβ1 hD).Γ i ↔ K j ≤ f (K i) := by
  simp [ramseyMDP]

/-- In the discrete Ramsey model the action value is `u(f(Kᵢ) − K_j) + β v_j`. -/
theorem grids_B_apply (v : Fin n → ℝ) (i j : Fin n) :
    (ramseyMDP K f u β hβ0 hβ1 hD).B v i j = u (f (K i) - K j) + β * v j := by
  simp [MDP.B, ramseyMDP]

/-- HM, p. 373: the Bellman operator of the discrete Ramsey model,
`(Tv)ᵢ = max_{K_j ∈ Dᵢ} u(f(Kᵢ) − K_j) + β v_j`. -/
theorem grids_T_apply (v : Fin n → ℝ) (i : Fin n) :
    (ramseyMDP K f u β hβ0 hβ1 hD).T v i =
      ((ramseyMDP K f u β hβ0 hβ1 hD).Γ i).sup' ((ramseyMDP K f u β hβ0 hβ1 hD).Γ_nonempty i)
        fun j => u (f (K i) - K j) + β * v j := by
  rw [MDP.T_apply]
  congr 1
  funext j
  exact grids_B_apply K f u β hβ0 hβ1 hD v i j

/-- HM, (7.1) on the grid, p. 373: the value function `v*` of the discrete problem solves the
discrete Bellman equation `v*ᵢ = max_{K_j ∈ Dᵢ} u(f(Kᵢ) − K_j) + β v*_j`. -/
theorem grids_bellman (i : Fin n) :
    (ramseyMDP K f u β hβ0 hβ1 hD).vstar i =
      ((ramseyMDP K f u β hβ0 hβ1 hD).Γ i).sup' ((ramseyMDP K f u β hβ0 hβ1 hD).Γ_nonempty i)
        fun j => u (f (K i) - K j) + β * (ramseyMDP K f u β hβ0 hβ1 hD).vstar j := by
  rw [← grids_T_apply]
  exact (congrFun (ramseyMDP K f u β hβ0 hβ1 hD).isFixedPt_T_vstar i).symm

/-- HM, p. 373 (footnote 3, Judd Theorem 12.1.1): the discrete Bellman operator is a
`β`-contraction in the sup norm. -/
theorem grids_contraction :
    IsContractionOn (ramseyMDP K f u β hβ0 hβ1 hD).T Set.univ β :=
  (ramseyMDP K f u β hβ0 hβ1 hD).isContractionOn_T

/-- HM, p. 370 and p. 373: value function iteration on the grid converges to the exact value
function `v*` of the discrete problem from every initial vector. -/
theorem grids_vfi_converges (v : Fin n → ℝ) :
    Filter.Tendsto (fun s : ℕ => (ramseyMDP K f u β hβ0 hβ1 hD).T^[s] v) Filter.atTop
      (nhds (ramseyMDP K f u β hβ0 hβ1 hD).vstar) :=
  (ramseyMDP K f u β hβ0 hβ1 hD).tendsto_iterate_T v

/-- HM, p. 376: value function iteration converges linearly at the rate `β`:
`‖v^{s+1} − v*‖ ≤ β‖v^s − v*‖`. -/
theorem grids_vfi_linear_rate (v : Fin n → ℝ) :
    ‖(ramseyMDP K f u β hβ0 hβ1 hD).T v - (ramseyMDP K f u β hβ0 hβ1 hD).vstar‖ ≤
      β * ‖v - (ramseyMDP K f u β hβ0 hβ1 hD).vstar‖ := by
  have h := (ramseyMDP K f u β hβ0 hβ1 hD).norm_iterate_T_sub_vstar_le v 1
  simp only [pow_one, Function.iterate_one] at h
  exact h

/-- HM, p. 376: after `s` iterations `‖v^s − v*‖ ≤ βˢ‖v⁰ − v*‖`. -/
theorem grids_vfi_geometric (v : Fin n → ℝ) (s : ℕ) :
    ‖(ramseyMDP K f u β hβ0 hβ1 hD).T^[s] v - (ramseyMDP K f u β hβ0 hβ1 hD).vstar‖ ≤
      β ^ s * ‖v - (ramseyMDP K f u β hβ0 hβ1 hD).vstar‖ :=
  (ramseyMDP K f u β hβ0 hβ1 hD).norm_iterate_T_sub_vstar_le v s

/-- HM, p. 373: the first iterate from the zero vector. If `u` is increasing and the grid is
increasing, `(T0)ᵢ = u(f(Kᵢ) − K₁)`: with no continuation value the smallest grid point is
chosen. -/
theorem grids_T_zero (hu : Monotone u) (hK : Monotone K) (i : Fin n) (h0 : 0 < n) :
    (ramseyMDP K f u β hβ0 hβ1 hD).T 0 i = u (f (K i) - K ⟨0, h0⟩) := by
  rw [grids_T_apply]
  have hmem : (⟨0, h0⟩ : Fin n) ∈ (ramseyMDP K f u β hβ0 hβ1 hD).Γ i := by
    rw [grids_mem_Γ]
    obtain ⟨j, hj⟩ := hD i
    exact (hK ((Fin.le_def.2 (Nat.zero_le j.val) : (⟨0, h0⟩ : Fin n) ≤ j))).trans hj
  refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
  · simp only [Pi.zero_apply, mul_zero, add_zero]
    exact hu (by linarith [hK ((Fin.le_def.2 (Nat.zero_le j.val) : (⟨0, h0⟩ : Fin n) ≤ j))])
  · refine le_trans ?_ (Finset.le_sup' _ hmem)
    simp

/-- HM, p. 373: the problem `max_{0 ≤ K′ ≤ f(K)} u(f(K) − K′) + β·0` is solved by `K′ = 0`;
for strictly increasing `u` this is its only solution. -/
theorem grids_initial_zero_continuation {u : ℝ → ℝ} (hu : StrictMono u) {fK K' : ℝ}
    (hK' : 0 ≤ K') : u (fK - K') + β * 0 ≤ u (fK - 0) + β * 0 ∧
      (u (fK - K') + β * 0 = u (fK - 0) + β * 0 → K' = 0) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [mul_zero, add_zero, sub_zero]
    exact hu.monotone (by linarith)
  · simp only [mul_zero, add_zero, sub_zero] at h
    have := hu.injective h
    linarith

/-- HM, p. 374: the stationary value `V(K*) = u(f(K*) − K*)/(1 − β)` solves the stationary
Bellman equation `V(K*) = u(f(K*) − K*) + βV(K*)`; it initialises Algorithm 7.2.2, Step 2. -/
theorem grids_stationary_value {β : ℝ} (hβ1 : β < 1) (c : ℝ) :
    c / (1 - β) = c + β * (c / (1 - β)) := by
  have : 1 - β ≠ 0 := by linarith
  field_simp
  ring

/-- HM, p. 374: the stationary value is the discounted sum of the stationary utility,
`∑ βˢ u(f(K*) − K*) = u(f(K*) − K*)/(1 − β)`. -/
theorem grids_stationary_value_tsum {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (c : ℝ) :
    ∑' s : ℕ, β ^ s * c = c / (1 - β) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  ring

end HM.ValueFunctionIteration
