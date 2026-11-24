import MarkovDecisionProcesses.Bellman
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PolicyIterationNewton.FiniteActions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The stopping rule of value function iteration (HM, §7.2, p. 373; Algorithms 7.2.2, 7.3.1)

Heer and Maußner stop value function iteration when `‖v^{s+1} − v^s‖∞ < ε(1 − β)` and write
(p. 373): "then the error in accepting `h^s` and `v^s` as solution is smaller than `ε`, i.e.
`‖v^s − v*‖∞ < ε`". For any finite Markov decision process (Sargent–Stachurski, Vol. 1, Ch. 5)
we prove:

* the claim about `v^s` (`stopping_rule_value`), and the sharper `‖v^{s+1} − v*‖ < βε`;
* the claim about the policy is false as printed: the policy `h^s`, greedy with respect to
  `v^s`, only satisfies `‖v_{h^s} − v*‖ ≤ 2βε/(1 − β)` (`stopping_rule_policy`, from the bound
  `(1 − β)‖v_σ − v*‖ ≤ 2β‖v − v*‖` for `v`-greedy `σ`), and a two-state example has
  `‖Tv − v‖ < ε(1 − β)` but `‖v_σ − v*‖ ≥ ε` (`stopping_rule_policy_counterexample`).
-/

namespace HM.ValueFunctionIteration

open Finset
open SargentStachurski.MarkovDecisionProcesses

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] (M : MDP X A)

/-- The a-posteriori bound behind the stopping rule: `(1 − β)‖v − v*‖ ≤ ‖Tv − v‖`. -/
theorem stopping_rule_aposteriori (v : X → ℝ) :
    (1 - M.β) * ‖v - M.vstar‖ ≤ ‖M.T v - v‖ := by
  have hc : ‖M.T v - M.vstar‖ ≤ M.β * ‖v - M.vstar‖ := by
    have h := M.norm_iterate_T_sub_vstar_le v 1
    simp only [pow_one, Function.iterate_one] at h
    exact h
  have htri : ‖v - M.vstar‖ ≤ ‖M.T v - v‖ + ‖M.T v - M.vstar‖ := by
    calc ‖v - M.vstar‖ = ‖-(M.T v - v) + (M.T v - M.vstar)‖ := by congr 1; abel
      _ ≤ ‖-(M.T v - v)‖ + ‖M.T v - M.vstar‖ := norm_add_le _ _
      _ = ‖M.T v - v‖ + ‖M.T v - M.vstar‖ := by rw [norm_neg]
  linarith

/-- HM, p. 373 (Algorithm 7.2.2, Step 4): if `‖v^{s+1} − v^s‖∞ < ε(1 − β)` with
`v^{s+1} = Tv^s`, then `‖v^s − v*‖∞ < ε`. -/
theorem stopping_rule_value (v : X → ℝ) {ε : ℝ} (h : ‖M.T v - v‖ < ε * (1 - M.β)) :
    ‖v - M.vstar‖ < ε := by
  have ha := stopping_rule_aposteriori M v
  have h1 : 0 < 1 - M.β := by linarith [M.β_lt_one]
  by_contra hcon
  push Not at hcon
  nlinarith

/-- HM, p. 373: under the stopping rule the accepted iterate `v^{s+1} = Tv^s` is even within
`βε` of `v*`. -/
theorem stopping_rule_next (v : X → ℝ) {ε : ℝ} (h : ‖M.T v - v‖ < ε * (1 - M.β)) :
    ‖M.T v - M.vstar‖ < M.β * ε := by
  have hc : ‖M.T v - M.vstar‖ ≤ M.β * ‖v - M.vstar‖ := by
    have h' := M.norm_iterate_T_sub_vstar_le v 1
    simp only [pow_one, Function.iterate_one] at h'
    exact h'
  have := stopping_rule_value M v h
  nlinarith [M.β_pos]

/-- The loss from a greedy policy: if `σ` is `v`-greedy then
`(1 − β)‖v_σ − v*‖ ≤ 2β‖v − v*‖` (Williams–Baird; Puterman, Prop. 6.3.1). -/
theorem stopping_rule_greedy_loss {v : X → ℝ} {σ : X → A} (hσ : M.IsGreedy v σ) :
    (1 - M.β) * ‖M.vσ σ - M.vstar‖ ≤ 2 * M.β * ‖v - M.vstar‖ := by
  have hfix : M.Tσ σ (M.vσ σ) = M.vσ σ := M.isFixedPt_vσ σ
  have hT : M.Tσ σ v = M.T v := M.Tσ_eq_T_of_isGreedy hσ
  have hstar : M.T M.vstar = M.vstar := M.isFixedPt_T_vstar
  have h1 : ‖M.Tσ σ (M.vσ σ) - M.Tσ σ v‖ ≤ M.β * ‖M.vσ σ - v‖ := by
    have := (M.isContractionOn_Tσ σ).norm_sub_le (M.vσ σ) (Set.mem_univ _) v (Set.mem_univ _)
    exact this
  have h2 : ‖M.T v - M.T M.vstar‖ ≤ M.β * ‖v - M.vstar‖ :=
    M.isContractionOn_T.norm_sub_le v (Set.mem_univ _) M.vstar (Set.mem_univ _)
  rw [hfix, hT] at h1
  rw [hstar] at h2
  have h3 : ‖M.vσ σ - v‖ ≤ ‖M.vσ σ - M.vstar‖ + ‖v - M.vstar‖ := by
    calc ‖M.vσ σ - v‖ = ‖(M.vσ σ - M.vstar) - (v - M.vstar)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have h4 : ‖M.vσ σ - M.vstar‖ ≤ ‖M.vσ σ - M.T v‖ + ‖M.T v - M.vstar‖ := by
    calc ‖M.vσ σ - M.vstar‖ = ‖(M.vσ σ - M.T v) + (M.T v - M.vstar)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  nlinarith [M.β_pos]

/-- HM, p. 373, corrected: under the stopping rule `‖v^{s+1} − v^s‖ < ε(1 − β)`, the policy
`h^s` (greedy for `v^s`) satisfies `‖v_{h^s} − v*‖ ≤ 2βε/(1 − β)`, not `< ε`. -/
theorem stopping_rule_policy {v : X → ℝ} {σ : X → A} (hσ : M.IsGreedy v σ) {ε : ℝ}
    (h : ‖M.T v - v‖ < ε * (1 - M.β)) :
    ‖M.vσ σ - M.vstar‖ ≤ 2 * M.β * ε / (1 - M.β) := by
  have h1 : 0 < 1 - M.β := by linarith [M.β_lt_one]
  have hl := stopping_rule_greedy_loss M hσ
  have hv := stopping_rule_value M v h
  rw [le_div_iff₀ h1]
  nlinarith [M.β_pos]

/-- The two-state counterexample: state `0` can move to the absorbing state `1` (action `0`) or
stay (action `1`), both with reward `0`; state `1` pays `1` per period; `β = 3/4`. -/
noncomputable def stoppingExample : MDP (Fin 2) (Fin 2) where
  Γ _ := univ
  Γ_nonempty _ := univ_nonempty
  β := 3 / 4
  β_pos := by norm_num
  β_lt_one := by norm_num
  r x _ := if x = 1 then 1 else 0
  P x a x' := if x = 0 ∧ a = 1 then (if x' = 0 then 1 else 0) else (if x' = 1 then 1 else 0)
  P_nonneg _ _ _ := by split_ifs <;> norm_num
  P_rowsum x a := by
    rw [Fin.sum_univ_two]
    split_ifs <;> simp_all

/-- HM, p. 373, the claim about `h^s` is false: in `stoppingExample` the vector `v = (2, 2)`
passes the stopping test with `ε = 3` (`‖Tv − v‖ = 1/2 < ε(1 − β) = 3/4`), the policy "stay"
is `v`-greedy, and its value is `ε = 3` below `v*` in state `0`. -/
theorem stopping_rule_policy_counterexample :
    ∃ (v : Fin 2 → ℝ) (σ : Fin 2 → Fin 2) (ε : ℝ), stoppingExample.IsGreedy v σ ∧
      ‖stoppingExample.T v - v‖ < ε * (1 - stoppingExample.β) ∧
      ε ≤ ‖stoppingExample.vσ σ - stoppingExample.vstar‖ := by
  set M := stoppingExample with hM
  have hβ : M.β = 3 / 4 := rfl
  have hB : ∀ (w : Fin 2 → ℝ) x a, M.B w x a =
      (if x = 1 then 1 else 0) + 3 / 4 * (if x = 0 ∧ a = 1 then w 0 else w 1) := by
    intro w x a
    simp only [MDP.B, hM, stoppingExample, Fin.sum_univ_two]
    split_ifs <;> simp_all
  refine ⟨fun _ => 2, fun _ => 1, 3, ⟨fun _ => mem_univ _, fun x a _ => ?_⟩, ?_, ?_⟩
  · rw [hB, hB]
    split_ifs <;> simp_all
  · -- `Tv = (3/2, 5/2)`
    have hT : M.T (fun _ => 2) = ![3 / 2, 5 / 2] := by
      funext x
      change (M.Γ x).sup' (M.Γ_nonempty x) (M.B (fun _ => 2) x) = _
      refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
      · rw [hB]
        fin_cases x <;> simp <;> norm_num
      · refine le_trans ?_ (Finset.le_sup' _ (mem_univ (0 : Fin 2)))
        rw [hB]
        fin_cases x <;> simp <;> norm_num
    have hd : (![3 / 2, 5 / 2] : Fin 2 → ℝ) - (fun _ => 2) = ![-(1 / 2), 1 / 2] := by
      funext x
      fin_cases x <;> norm_num
    rw [hT, hβ, hd]
    have : ‖(![-(1 / 2), 1 / 2] : Fin 2 → ℝ)‖ = 1 / 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun x => ?_) ?_
      · fin_cases x <;> norm_num [Real.norm_eq_abs]
      · have := norm_le_pi_norm (![-(1 / 2), 1 / 2] : Fin 2 → ℝ) 1
        norm_num [Real.norm_eq_abs] at this
        linarith
    rw [this]
    norm_num
  · -- `v_stay = (0, 4)` and `v_move = (3, 4) ≤ v*`
    have hstay : M.vσ (fun _ => 1) = ![0, 4] := by
      refine (M.eq_vσ_of_isFixedPt _ ?_).symm
      funext x
      change M.B _ x _ = _
      rw [hB]
      fin_cases x <;> norm_num
    have hmove : M.vσ (fun _ => 0) = ![3, 4] := by
      refine (M.eq_vσ_of_isFixedPt _ ?_).symm
      funext x
      change M.B _ x _ = _
      rw [hB]
      fin_cases x <;> norm_num
    have hle : (3 : ℝ) ≤ M.vstar 0 := by
      have := M.vσ_le_vstar ⟨fun _ => 0, fun _ => mem_univ _⟩ 0
      rw [hmove] at this
      simpa using this
    have h0 := norm_le_pi_norm (M.vσ (fun _ => 1) - M.vstar) 0
    rw [hstay] at h0
    simp only [Pi.sub_apply, Matrix.cons_val_zero, zero_sub, norm_neg, Real.norm_eq_abs] at h0
    rw [hstay]
    have : (3 : ℝ) ≤ |M.vstar 0| := le_trans hle (le_abs_self _)
    linarith

end HM.ValueFunctionIteration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exploiting monotonicity and concavity on the grid (HM, §7.2, pp. 374–378)

Heer and Maußner speed up the maximisation step of value function iteration in three ways.

* **Monotonicity** (p. 374): since the policy is monotone, the search for `j*ᵢ` can start at
  `j*_{i−1}`. We prove the discrete statement directly: for the return
  `u(f(Kᵢ) − K_j) + β v_j` with `u` strictly concave on `[0, ∞)` and `f(Kᵢ) < f(K_{i′})`, every
  maximiser at `i` lies weakly below every maximiser at `i′` (`gridsearch_monotone_argmax`).
  This holds for every continuation vector `v`, hence for every iterate `v^s` of value function
  iteration, not only for the solution, which is what the search restriction of Algorithm 7.2.2
  needs.
* **Concavity** (p. 374): a concave function on a grid is first increasing and then
  decreasing. We prove that every concave sequence has a peak (strictly increasing before it,
  weakly decreasing after it), which is all that the binary search of Algorithm 7.2.1 uses,
  and that `φ(K′) = u(f(K) − K′) + β v(K′)` is concave on an equally spaced grid when `u` is
  concave and `v` is a concave sequence.
* **Interpolation** (p. 378): if `K_j` maximises a concave `φ` on the grid, then no point outside
  `[K_{j−1}, K_{j+1}]` does better (and, for strictly concave `φ`, every maximiser lies in that
  bracket); the linear interpolant (7.5) is a convex combination of neighbouring grid values, so
  it is continuous, reproduces the nodes, and is nonexpansive in the sup norm.

Departure: the book derives the concavity of `φ` from the strict concavity of the continuous
value function (footnote 4); on the grid the iterates `v^s` need not be concave sequences, so we
state the grid facts under explicit concavity hypotheses.
-/

namespace HM.ValueFunctionIteration

/-! ### Monotone search (p. 374) -/

/-- Strict concavity, four-point form: if `x₁ < x₂ < x₄` with `x₁ + x₄ = x₂ + x₃` in a set
where `u` is strictly concave, then `u(x₁) + u(x₄) < u(x₂) + u(x₃)`. -/
theorem gridsearch_four_point {u : ℝ → ℝ} {s : Set ℝ} (hu : StrictConcaveOn ℝ s u)
    {x₁ x₂ x₃ x₄ : ℝ} (h₁ : x₁ ∈ s) (h₄ : x₄ ∈ s) (h12 : x₁ < x₂) (h24 : x₂ < x₄)
    (hsum : x₁ + x₄ = x₂ + x₃) :
    u x₁ + u x₄ < u x₂ + u x₃ := by
  set t := (x₄ - x₂) / (x₄ - x₁) with ht
  have hd : 0 < x₄ - x₁ := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hd
  have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
  have e2 : t * x₁ + (1 - t) * x₄ = x₂ := by
    rw [ht]; field_simp; ring
  have e3 : (1 - t) * x₁ + t * x₄ = x₃ := by
    have hx3 : x₃ = x₁ + x₄ - x₂ := by linarith
    rw [ht, hx3]; field_simp; ring
  have hne : x₁ ≠ x₄ := by linarith
  have a2 := hu.2 h₁ h₄ hne ht0 (by linarith : 0 < 1 - t) (by ring)
  have a3 := hu.2 h₁ h₄ hne (by linarith : 0 < 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at a2 a3
  rw [e2] at a2
  rw [e3] at a3
  linarith

/-- HM, p. 374: the monotonicity of the policy on the grid. Let `u` be strictly concave on
`[0, ∞)`, let `v` be any vector of continuation values, and let `aᵢ < a_{i′}` be the resources
`f(Kᵢ) < f(K_{i′})`. If `K_j` maximises `u(aᵢ − K) + βv(K)` over grid points `K ≤ aᵢ` and `K_{j′}`
maximises `u(a_{i′} − K) + βv(K)` over grid points `K ≤ a_{i′}`, then `K_j ≤ K_{j′}`. -/
theorem gridsearch_monotone_argmax {ι : Type*} {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ (Set.Ici 0) u)
    (K v : ι → ℝ) (β a a' : ℝ) (haa' : a < a') {j j' : ι} (hj : K j ≤ a)
    (hmax : ∀ k, K k ≤ a → u (a - K k) + β * v k ≤ u (a - K j) + β * v j)
    (hmax' : ∀ k, K k ≤ a' → u (a' - K k) + β * v k ≤ u (a' - K j') + β * v j') :
    K j ≤ K j' := by
  by_contra hlt
  push Not at hlt
  have h1 := hmax j' (by linarith)
  have h2 := hmax' j (by linarith)
  have h4 := gridsearch_four_point hu (x₁ := a - K j) (x₂ := a - K j') (x₃ := a' - K j)
    (x₄ := a' - K j') (by simp only [Set.mem_Ici]; linarith)
    (by simp only [Set.mem_Ici]; linarith) (by linarith) (by linarith) (by ring)
  linarith

/-- HM, p. 374 (Algorithm 7.2.2, Step 3): the search restriction loses no maximiser. If `j*`
maximises at the grid point `K_{i−1}` and `f(K_{i−1}) < f(Kᵢ)`, then on a strictly increasing
grid every maximiser at `Kᵢ` lies in `{j*, j* + 1, …, n}`. -/
theorem gridsearch_search_restriction {n : ℕ} {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ (Set.Ici 0) u)
    {K : Fin n → ℝ} (hK : StrictMono K) (v : Fin n → ℝ) (β a a' : ℝ) (haa' : a < a')
    {jstar j : Fin n} (hjs : K jstar ≤ a)
    (hmax : ∀ k, K k ≤ a → u (a - K k) + β * v k ≤ u (a - K jstar) + β * v jstar)
    (hmax' : ∀ k, K k ≤ a' → u (a' - K k) + β * v k ≤ u (a' - K j) + β * v j) :
    jstar ≤ j :=
  hK.le_iff_le.1 (gridsearch_monotone_argmax hu K v β a a' haa' hjs hmax hmax')

/-! ### Concave sequences have a peak (p. 374) -/

/-- A sequence is concave on the index range `[a, b]`: its increments are nonincreasing. -/
def IsConcaveSeq (g : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i + 2 ≤ b → g (i + 2) - g (i + 1) ≤ g (i + 1) - g i

/-- `p ∈ [a, b]` is a peak of `g` on `[a, b]`: `g` strictly increases up to `p` and weakly
decreases after `p`. -/
def HasPeak (g : ℕ → ℝ) (a b p : ℕ) : Prop :=
  a ≤ p ∧ p ≤ b ∧ (∀ i, a ≤ i → i < p → g i < g (i + 1)) ∧
    (∀ i, p ≤ i → i < b → g (i + 1) ≤ g i)

/-- Before its peak a sequence with a peak stays below the peak value. -/
theorem gridsearch_peak_increasing {g : ℕ → ℝ} {a b p : ℕ} (h : HasPeak g a b p) :
    ∀ k, a ≤ k → k ≤ p → g k ≤ g p := by
  intro k hak hkp
  have key : ∀ m, k ≤ m → m ≤ p → g k ≤ g m := by
    intro m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m hkm ih =>
      intro hm
      have := h.2.2.1 m (by omega) (by omega)
      linarith [ih (by omega)]
  exact key p hkp le_rfl

/-- After its peak a sequence with a peak stays below the peak value. -/
theorem gridsearch_peak_decreasing {g : ℕ → ℝ} {a b p : ℕ} (h : HasPeak g a b p) :
    ∀ k, p ≤ k → k ≤ b → g k ≤ g p := by
  intro k hpk
  induction k, hpk using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ m hpm ih =>
    intro hm
    have := h.2.2.2 m hpm (by omega)
    linarith [ih (by omega)]

/-- HM, p. 374: a peak is a maximiser on `[a, b]`. -/
theorem gridsearch_peak_max {g : ℕ → ℝ} {a b p : ℕ} (h : HasPeak g a b p) :
    ∀ k, a ≤ k → k ≤ b → g k ≤ g p := by
  intro k hak hkb
  rcases le_total k p with hkp | hpk
  · exact gridsearch_peak_increasing h k hak hkp
  · exact gridsearch_peak_decreasing h k hpk hkb

/-- HM, p. 374: "a concave function defined over a grid of `n` points takes its maximum either at
one of the boundary points or in the interior; it is first increasing and then decreasing".
Every concave sequence on `[a, b]` (`a ≤ b`) has a peak. -/
theorem gridsearch_concave_hasPeak {g : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) (hg : IsConcaveSeq g a b) :
    ∃ p, HasPeak g a b p := by
  classical
  have hex : ∃ i, a ≤ i ∧ (i = b ∨ g (i + 1) ≤ g i) := ⟨b, hab, Or.inl rfl⟩
  let p := Nat.find hex
  have hp : a ≤ p ∧ (p = b ∨ g (p + 1) ≤ g p) := Nat.find_spec hex
  have hmin : ∀ i, i < p → ¬ (a ≤ i ∧ (i = b ∨ g (i + 1) ≤ g i)) := fun i hi => Nat.find_min hex hi
  have hpb : p ≤ b := Nat.find_min' hex ⟨hab, Or.inl rfl⟩
  refine ⟨p, hp.1, hpb, fun i hai hip => ?_, fun i hpi hib => ?_⟩
  · have := hmin i hip
    push Not at this
    exact (this hai).2
  · -- the increments from `p` on are `≤ 0`
    have hdp : p < b → g (p + 1) - g p ≤ 0 := by
      intro hpb'
      rcases hp.2 with h | h
      · omega
      · linarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpi
    induction d with
    | zero => simpa using hdp hib
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hg (p + d) (by omega) (by omega)
      have e1 : p + (d + 1) + 1 = p + d + 2 := by ring
      have e2 : p + (d + 1) = p + d + 1 := by ring
      rw [e1, e2]
      linarith

/-- HM, (7.2), p. 374, on an equally spaced grid `K_j = K₁ + jΔ`: if `u` is concave on
`[0, ∞)` and `v` is concave, then `φ_j = u(a − K_j) + β v_j` has nonpositive second
differences wherever `a − K_{j+2} ≥ 0` (so `φ` is a concave sequence on the feasible indices). -/
theorem gridsearch_phi_concave {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.Ici 0) u) {K₁ Δ a β : ℝ}
    (hβ : 0 ≤ β) (v : ℕ → ℝ) {j : ℕ} (hv : v (j + 2) - v (j + 1) ≤ v (j + 1) - v j)
    (hfeas : 0 ≤ a - (K₁ + ((j : ℝ) + 2) * Δ)) (hΔ : 0 ≤ Δ) :
    (u (a - (K₁ + ((j : ℝ) + 2) * Δ)) + β * v (j + 2)) -
        (u (a - (K₁ + ((j : ℝ) + 1) * Δ)) + β * v (j + 1)) ≤
      (u (a - (K₁ + ((j : ℝ) + 1) * Δ)) + β * v (j + 1)) -
        (u (a - (K₁ + (j : ℝ) * Δ)) + β * v j) := by
  set x := a - (K₁ + ((j : ℝ) + 2) * Δ) with hx
  have hm : a - (K₁ + ((j : ℝ) + 1) * Δ) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + 2 * Δ) := by
    simp only [smul_eq_mul, hx]; ring
  have hy : a - (K₁ + (j : ℝ) * Δ) = x + 2 * Δ := by rw [hx]; ring
  have hc := hu.2 (Set.mem_Ici.2 hfeas) (Set.mem_Ici.2 (by linarith : 0 ≤ x + 2 * Δ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hm] at hc
  rw [hy]
  simp only [smul_eq_mul] at hc
  nlinarith

/-! ### Bracketing the continuous maximiser (p. 378) -/

/-- One-sided bracket: if `φ` is concave on `s`, `x₀ < x₁ < x` lie in `s` and
`φ(x₁) ≤ φ(x₀)`, then `φ(x) ≤ φ(x₀)`. -/
theorem gridsearch_bracket_right {φ : ℝ → ℝ} {s : Set ℝ} (hφ : ConcaveOn ℝ s φ) {x₀ x₁ x : ℝ}
    (h₀ : x₀ ∈ s) (hx : x ∈ s) (h01 : x₀ < x₁) (h1x : x₁ < x) (hφ1 : φ x₁ ≤ φ x₀) :
    φ x ≤ φ x₀ := by
  by_contra hcon
  push Not at hcon
  set t := (x - x₁) / (x - x₀) with ht
  have hd : 0 < x - x₀ := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
  have e : t * x₀ + (1 - t) * x = x₁ := by rw [ht]; field_simp; ring
  have hc := hφ.2 h₀ hx ht0 (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul] at hc
  rw [e] at hc
  nlinarith

/-- One-sided bracket to the left: if `x < x₁ < x₀` and `φ(x₁) ≤ φ(x₀)` then `φ(x) ≤ φ(x₀)`. -/
theorem gridsearch_bracket_left {φ : ℝ → ℝ} {s : Set ℝ} (hφ : ConcaveOn ℝ s φ) {x₀ x₁ x : ℝ}
    (h₀ : x₀ ∈ s) (hx : x ∈ s) (h10 : x₁ < x₀) (hx1 : x < x₁) (hφ1 : φ x₁ ≤ φ x₀) :
    φ x ≤ φ x₀ := by
  have hφ' : ConcaveOn ℝ (-s) (fun y => φ (-y)) := by
    refine ⟨hφ.1.neg, fun a ha b hb μ ν hμ hν hμν => ?_⟩
    have := hφ.2 ha hb hμ hν hμν
    simp only [smul_eq_mul, neg_add, mul_neg] at this ⊢
    exact this
  have := gridsearch_bracket_right hφ' (x₀ := -x₀) (x₁ := -x₁) (x := -x)
    (by simpa using h₀) (by simpa using hx) (by linarith) (by linarith) (by simpa using hφ1)
  simpa using this

/-- HM, p. 378: if the grid point `K_j` maximises the concave function `φ` among its neighbours
`K_{j−1} < K_j < K_{j+1}`, then no point outside `[K_{j−1}, K_{j+1}]` gives a larger value:
the continuous maximiser can be searched for in `[K_{j−1}, K_{j+1}]`. -/
theorem gridsearch_bracket {φ : ℝ → ℝ} {s : Set ℝ} (hφ : ConcaveOn ℝ s φ) {xl xj xu x : ℝ}
    (hj : xj ∈ s) (hx : x ∈ s) (hlj : xl < xj) (hju : xj < xu) (hl : φ xl ≤ φ xj)
    (hu : φ xu ≤ φ xj) (hout : x ∉ Set.Icc xl xu) : φ x ≤ φ xj := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hout
  rcases hout with h | h
  · exact gridsearch_bracket_left hφ hj hx hlj h hl
  · exact gridsearch_bracket_right hφ hj hx hju h hu

/-- HM, p. 378, strict form: for strictly concave `φ`, every maximiser of `φ` on `s` lies in the
bracket `[K_{j−1}, K_{j+1}]` around the grid maximiser `K_j`. -/
theorem gridsearch_bracket_strict {φ : ℝ → ℝ} {s : Set ℝ} (hφ : StrictConcaveOn ℝ s φ)
    {xl xj xu x : ℝ} (hj : xj ∈ s) (hlj : xl < xj) (hju : xj < xu)
    (hl : φ xl ≤ φ xj) (hu : φ xu ≤ φ xj) (hx : x ∈ s) (hmax : ∀ y ∈ s, φ y ≤ φ x) :
    x ∈ Set.Icc xl xu := by
  by_contra hout
  have hle := gridsearch_bracket hφ.concaveOn hj hx hlj hju hl hu hout
  have hxj : x ≠ xj := by
    rintro rfl
    exact hout ⟨hlj.le, hju.le⟩
  have heq : φ x = φ xj := le_antisymm hle (hmax xj hj)
  -- the midpoint of `x` and `xj` would do strictly better
  have hc := hφ.2 hx hj hxj (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xj ∈ s :=
    hφ.1 hx hj (by norm_num) (by norm_num) (by norm_num)
  have := hmax _ hmid
  simp only [smul_eq_mul] at hc this
  linarith

/-! ### Linear interpolation between grid points (7.5), p. 378 -/

/-- HM, (7.5), p. 378: the linear interpolant between `(Kᵢ, vᵢ)` and `(K_{i+1}, v_{i+1})`. -/
noncomputable def linInterp (k₀ k₁ v₀ v₁ x : ℝ) : ℝ :=
  v₀ + (v₁ - v₀) * ((x - k₀) / (k₁ - k₀))

/-- The interpolant reproduces the left node. -/
theorem gridsearch_linInterp_left (k₀ k₁ v₀ v₁ : ℝ) : linInterp k₀ k₁ v₀ v₁ k₀ = v₀ := by
  simp [linInterp]

/-- The interpolant reproduces the right node. -/
theorem gridsearch_linInterp_right {k₀ k₁ : ℝ} (h : k₀ < k₁) (v₀ v₁ : ℝ) :
    linInterp k₀ k₁ v₀ v₁ k₁ = v₁ := by
  have : k₁ - k₀ ≠ 0 := by linarith
  simp [linInterp, div_self this]

/-- HM, p. 378: the linear interpolant is continuous. -/
theorem gridsearch_linInterp_continuous (k₀ k₁ v₀ v₁ : ℝ) :
    Continuous (linInterp k₀ k₁ v₀ v₁) := by
  unfold linInterp
  fun_prop

/-- The interpolant is the convex combination `(1 − t)vᵢ + t v_{i+1}`,
`t = (x − Kᵢ)/(K_{i+1} − Kᵢ) ∈ [0, 1]` on the bracket. -/
theorem gridsearch_linInterp_convex {k₀ k₁ x : ℝ} (h : k₀ < k₁) (hx : x ∈ Set.Icc k₀ k₁)
    (v₀ v₁ : ℝ) : ∃ t ∈ Set.Icc (0 : ℝ) 1, linInterp k₀ k₁ v₀ v₁ x = (1 - t) * v₀ + t * v₁ := by
  have hd : 0 < k₁ - k₀ := by linarith
  refine ⟨(x - k₀) / (k₁ - k₀), ⟨div_nonneg (by linarith [hx.1]) hd.le,
    (div_le_one hd).2 (by linarith [hx.2])⟩, ?_⟩
  unfold linInterp
  ring

/-- The interpolant is nonexpansive in the node values: on the bracket,
`|v̂(x) − ŵ(x)| ≤ max(|vᵢ − wᵢ|, |v_{i+1} − w_{i+1}|)`. This is what makes the interpolated
iteration (7.13) a contraction. -/
theorem gridsearch_linInterp_nonexpansive {k₀ k₁ x : ℝ} (h : k₀ < k₁) (hx : x ∈ Set.Icc k₀ k₁)
    (v₀ v₁ w₀ w₁ : ℝ) :
    |linInterp k₀ k₁ v₀ v₁ x - linInterp k₀ k₁ w₀ w₁ x| ≤ max |v₀ - w₀| |v₁ - w₁| := by
  have hd : 0 < k₁ - k₀ := by linarith
  set t := (x - k₀) / (k₁ - k₀) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith [hx.2])
  have e : linInterp k₀ k₁ v₀ v₁ x - linInterp k₀ k₁ w₀ w₁ x =
      (1 - t) * (v₀ - w₀) + t * (v₁ - w₁) := by
    unfold linInterp
    rw [← ht]
    ring
  rw [e]
  calc |(1 - t) * (v₀ - w₀) + t * (v₁ - w₁)|
      ≤ |(1 - t) * (v₀ - w₀)| + |t * (v₁ - w₁)| := abs_add_le _ _
    _ = (1 - t) * |v₀ - w₀| + t * |v₁ - w₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), abs_of_nonneg ht0]
    _ ≤ (1 - t) * max |v₀ - w₀| |v₁ - w₁| + t * max |v₀ - w₀| |v₁ - w₁| := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max |v₀ - w₀| |v₁ - w₁| := by ring

end HM.ValueFunctionIteration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Policy function iteration and modified policy iteration (HM, §7.2, pp. 376–377)

Policy function iteration evaluates a grid policy `h` by solving `v = u + βQv` (7.3), where `Q`
has a one in row `i`, column `hᵢ` and zeros elsewhere, so `v = [I − βQ]⁻¹u`. We prove:

* `Q` is a stochastic matrix, `I − βQ` is invertible for `0 ≤ β < 1`, and (7.3) holds iff
  `v = [I − βQ]⁻¹u` (`eq_7_3`); the line "we set `v¹ = [Iₙ − βQ¹]u¹`" (p. 377) omits the
  inverse and is false as printed (`pi_printed_v1_counterexample`);
* `I − βQ` has `2n − #{i : hᵢ = i}` nonzero entries, at most `2n`, with equality when `Q` has a
  zero diagonal (`pi_nonzeros`, `pi_nonzeros_le`, `pi_nonzeros_eq`), and the memory figures of
  p. 377 (`pi_memory_figures`);
* for any finite MDP (Sargent–Stachurski): the improvement step, the stopping rule of policy
  iteration and the Newton form of the step (Puterman–Brumelle), all from the
  `MarkovDecisionProcesses` library, and finite termination from `PolicyIterationNewton`
  (`pi_terminates`), after identifying the two libraries' value functions
  (`pi_vstar_eq`);
* modified policy iteration (7.4) computes `v¹ = T_{h¹}ᵏ v⁰`; once `h¹` is optimal the error
  contracts by `βᵏ` (`mpi_rate_settled`), and a one-state example has ratio exactly `βᵏ`, so the
  printed rate `β^{k+1}` (p. 377) does not hold with the indexing of (7.4)
  (`mpi_rate_counterexample`).
-/

namespace HM.ValueFunctionIteration

open Finset Matrix
open SargentStachurski.MarkovDecisionProcesses

/-! ### The matrix `Q` of a grid policy (7.3) -/

/-- HM, p. 376: the matrix `Q` of the grid policy `h`: a one in row `i`, column `hᵢ`. -/
def policyQ {n : ℕ} (h : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j = h i then 1 else 0

/-- HM, p. 376: `Q` is a stochastic matrix (one `1` in every row). -/
theorem pi_policyQ_isMarkov {n : ℕ} (h : Fin n → Fin n) : IsMarkov (policyQ h) where
  nonneg i j := by simp only [policyQ, of_apply]; split_ifs <;> norm_num
  rowsum i := by simp [policyQ]

/-- `(Qv)ᵢ = v_{hᵢ}`. -/
theorem pi_policyQ_mulVec {n : ℕ} (h : Fin n → Fin n) (v : Fin n → ℝ) (i : Fin n) :
    (policyQ h *ᵥ v) i = v (h i) := by
  simp [policyQ, mulVec, dotProduct]

/-- For a stochastic `Q` and `0 ≤ β < 1`, `I − βQ` is invertible. -/
theorem pi_isUnit {X : Type*} [Fintype X] [DecidableEq X] {Q : Matrix X X ℝ} (hQ : IsMarkov Q)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : IsUnit (1 - β • Q) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro w w' hww'
  have h0 : (1 - β • Q) *ᵥ (w - w') = 0 := by rw [mulVec_sub, hww', sub_self]
  have h1 : w - w' = β • (Q *ᵥ (w - w')) := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at h0
    exact h0
  have h2 : ‖w - w'‖ ≤ β * ‖w - w'‖ := by
    calc ‖w - w'‖ = ‖β • (Q *ᵥ (w - w'))‖ := by rw [← h1]
      _ = β * ‖Q *ᵥ (w - w')‖ := by rw [norm_smul, Real.norm_of_nonneg hβ0]
      _ ≤ β * ‖w - w'‖ := mul_le_mul_of_nonneg_left (hQ.norm_mulVec_le _) hβ0
  have h3 : ‖w - w'‖ = 0 := by nlinarith [norm_nonneg (w - w')]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- **HM, (7.3)**, p. 376: for a stochastic `Q` (in particular the matrix of a grid policy) and
`0 ≤ β < 1`, `v = u + βQv` holds iff `v = [I − βQ]⁻¹u`. -/
theorem eq_7_3 {X : Type*} [Fintype X] [DecidableEq X] {Q : Matrix X X ℝ} (hQ : IsMarkov Q)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u v : X → ℝ) :
    v = u + β • (Q *ᵥ v) ↔ v = (1 - β • Q)⁻¹ *ᵥ u := by
  have hU := pi_isUnit hQ hβ0 hβ1
  have hdet : IsUnit (1 - β • Q).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have key : v = u + β • (Q *ᵥ v) ↔ (1 - β • Q) *ᵥ v = u := by
    rw [sub_mulVec, one_mulVec, smul_mulVec]
    constructor
    · intro h; rw [sub_eq_iff_eq_add]; exact h
    · intro h; rw [sub_eq_iff_eq_add] at h; exact h
  rw [key]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

/-- HM, p. 377: "we set `v¹ = [Iₙ − βQ¹]u¹`" is false as printed (the inverse is missing): with
`n = 1`, `h = id`, `u = 1`, `β = 1/2`, the vector `[I − βQ]u = 1/2` does not solve (7.3), whose
solution is `[I − βQ]⁻¹u = 2`. -/
theorem pi_printed_v1_counterexample :
    let Q := policyQ (id : Fin 1 → Fin 1)
    let u : Fin 1 → ℝ := fun _ => 1
    let v := (1 - (1 / 2 : ℝ) • Q) *ᵥ u
    v ≠ u + (1 / 2 : ℝ) • (Q *ᵥ v) ∧ (1 - (1 / 2 : ℝ) • Q)⁻¹ *ᵥ u = fun _ => 2 := by
  intro Q u v
  have hQ : Q = 1 := by
    ext i j
    simp [Q, policyQ, Matrix.one_apply, Fin.fin_one_eq_zero]
  have hv : v = fun _ => 1 / 2 := by
    funext i
    simp only [v, hQ, u]
    simp [mulVec, dotProduct, Fin.fin_one_eq_zero]
    norm_num
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun h 0
    rw [hv, hQ] at this
    simp at this
    norm_num at this
  · have hsol := (eq_7_3 (pi_policyQ_isMarkov (id : Fin 1 → Fin 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) u (fun _ => 2)).1 (by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
        rw [pi_policyQ_mulVec]
        norm_num)
    exact hsol.symm

/-! ### Sparsity of `I − βQ` (p. 377) -/

/-- The nonzero columns of row `i` of `I − βQ` are `{i, hᵢ}`. -/
theorem pi_row_nonzero {n : ℕ} (h : Fin n → Fin n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (i : Fin n) : univ.filter (fun j => (1 - β • policyQ h) i j ≠ 0) = {i, h i} := by
  have e : ∀ j, (1 - β • policyQ h) i j =
      (if i = j then 1 else 0) - β * (if j = h i then 1 else 0) := by
    intro j
    simp [policyQ, Matrix.one_apply]
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, e]
  constructor
  · intro hne
    by_contra hc
    push Not at hc
    apply hne
    have h1 : ¬ i = j := fun h' => hc.1 h'.symm
    simp [h1, hc.2]
  · rintro (rfl | rfl)
    · simp only [↓reduceIte]
      split_ifs <;> intro hc <;> linarith
    · simp only [↓reduceIte]
      split_ifs <;> intro hc <;> linarith

/-- HM, p. 377: the number of nonzero entries of `I − βQ` is `∑ᵢ #{i, hᵢ}`. -/
theorem pi_nonzeros {n : ℕ} (h : Fin n → Fin n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (univ.filter (fun p : Fin n × Fin n => (1 - β • policyQ h) p.1 p.2 ≠ 0)).card =
      ∑ i, ({i, h i} : Finset (Fin n)).card := by
  rw [← Finset.sum_congr rfl fun i _ => congrArg Finset.card (pi_row_nonzero h hβ0 hβ1 i)]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

/-- HM, p. 377: "`(Iₙ − βQ)` is a sparse matrix: it has `2n` nonzero elements at most". -/
theorem pi_nonzeros_le {n : ℕ} (h : Fin n → Fin n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (univ.filter (fun p : Fin n × Fin n => (1 - β • policyQ h) p.1 p.2 ≠ 0)).card ≤ 2 * n := by
  rw [pi_nonzeros h hβ0 hβ1]
  calc ∑ i, ({i, h i} : Finset (Fin n)).card ≤ ∑ _i : Fin n, 2 :=
        Finset.sum_le_sum fun i _ => Finset.card_le_two
    _ = 2 * n := by simp [mul_comm]

/-- HM, p. 377: the bound `2n` is attained exactly "where all elements on the main diagonal of
`Q` are equal to zero", i.e. `hᵢ ≠ i` for all `i`. -/
theorem pi_nonzeros_eq {n : ℕ} (h : Fin n → Fin n) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hdiag : ∀ i, h i ≠ i) :
    (univ.filter (fun p : Fin n × Fin n => (1 - β • policyQ h) p.1 p.2 ≠ 0)).card = 2 * n := by
  rw [pi_nonzeros h hβ0 hβ1]
  rw [Finset.sum_congr rfl fun i _ => Finset.card_pair (hdiag i).symm]
  simp [mul_comm]

/-- HM, p. 377: the memory figures: a `10,000 × 10,000` matrix has `10⁸` elements, i.e.
`8 · 10⁸` bytes (`0.8` gigabytes) in double precision, while the sparse `2n × 3` storage needs
`480,000` bytes (`480` kilobytes). -/
theorem pi_memory_figures :
    (10000 : ℕ) * 10000 = 10 ^ 8 ∧ (10 ^ 8 : ℕ) * 8 = 8 * 10 ^ 8 ∧
      2 * 10000 * 3 * 8 = (480000 : ℕ) := by
  norm_num

/-! ### Howard improvement, termination and the Newton step (p. 376) -/

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] (M : MDP X A)

omit [DecidableEq X] [DecidableEq A] in
/-- HM, p. 376: the improvement step of policy function iteration: the policy greedy for the
value `v_h` of a feasible policy `h` does at least as well, `v_h ≤ v_{h′}`. -/
theorem pi_improvement {σ σ' : X → A} (hσ : M.IsFeasible σ) (hσ' : M.IsGreedy (M.vσ σ) σ') :
    M.vσ σ ≤ M.vσ σ' :=
  M.vσ_le_vσ_of_isGreedy hσ hσ'

/-- HM, p. 376: when policy iteration stops improving (`v_{h′} = v_h`) the policy is optimal. -/
theorem pi_stops_optimal {σ σ' : X → A} (hσ' : M.IsGreedy (M.vσ σ) σ')
    (heq : M.vσ σ' = M.vσ σ) : M.IsOptimal σ' :=
  M.isOptimal_of_hpi_fixed hσ' heq

omit [DecidableEq A] in
/-- HM, p. 376 (Puterman and Brumelle 1979): policy iteration is Newton's method for
`Tv − v = 0`: the next value `v_h = [I − βQ_h]⁻¹u_h` equals the Newton step
`v − [I − βQ_h]⁻¹(v − Tv)` with the derivative `I − βQ_h` of `v ↦ v − Tv` along the greedy
policy. -/
theorem pi_newton {v : X → ℝ} {σ : X → A} (hσ : M.IsGreedy v σ) :
    (1 - M.β • M.Pσ σ)⁻¹ *ᵥ (M.T v - M.β • (M.Pσ σ *ᵥ v)) = M.vσ σ :=
  M.newton_step_eq_vσ hσ

/-- The MDP as a `FiniteMDP` of the `PolicyIterationNewton` library. -/
noncomputable def toFiniteMDP : DPExtensions.PolicyIterationNewton.FiniteMDP X A where
  Γ := M.Γ
  Γ_nonempty := M.Γ_nonempty
  r := M.r
  β := M.β
  β_nonneg := M.β_pos.le
  β_lt_one := M.β_lt_one
  P := M.P
  P_nonneg := M.P_nonneg
  P_sum := M.P_rowsum

/-- The value function of `PolicyIterationNewton` is the value function `v*` of the
`MarkovDecisionProcesses` library. -/
theorem pi_vstar_eq : (toFiniteMDP M).toPolicyModel.vstar = M.vstar := by
  set F := toFiniteMDP M
  apply M.eq_vstar_of_isFixedPt
  have hQB : ∀ v x a, F.Q v x a = M.B v x a := by
    intro v x a
    simp only [DPExtensions.PolicyIterationNewton.FiniteMDP.Q, MDP.B, F, toFiniteMDP, mul_comm]
  have hT : ∀ v, F.toPolicyModel.T v = M.T v := by
    intro v
    funext x
    change F.Q v x (F.greedyAct v x) = (M.Γ x).sup' (M.Γ_nonempty x) (M.B v x)
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun a ha => ?_)
    · rw [hQB]; exact Finset.le_sup' _ (F.greedyAct_mem v x)
    · rw [← hQB]; exact F.greedyAct_max v x ha
  rw [Function.IsFixedPt, ← hT]
  exact F.toPolicyModel.T_vstar

/-- HM, p. 376: policy function iteration terminates: from any feasible policy it reaches the
value function `v*` after finitely many steps (`PolicyIterationNewton.exists_pi_terminates`). -/
theorem pi_terminates (σ₀ : (toFiniteMDP M).Pol) :
    ∃ K, ∀ k, K ≤ k → (toFiniteMDP M).toPolicyModel.piValue σ₀ k = M.vstar := by
  obtain ⟨K, hK⟩ := (toFiniteMDP M).exists_pi_terminates_finite σ₀
  exact ⟨K, fun k hk => (hK k hk).trans (pi_vstar_eq M)⟩

/-! ### Modified policy iteration (7.4), p. 377 -/

/-- HM, (7.4), p. 377: the iterates `w¹ = v⁰`, `w^{s+1} = u + βQ¹wˢ`; `v¹ = w^{k+1}`. -/
def mpiInner (σ : X → A) (v₀ : X → ℝ) : ℕ → X → ℝ
  | 0 => v₀
  | s + 1 => M.Tσ σ (mpiInner σ v₀ s)

omit [DecidableEq X] [DecidableEq A] in
/-- HM, (7.4), p. 377: `w^{s+1} = u + βQ¹wˢ` is the policy operator `T_{h¹}`, so
`v¹ = w^{k+1} = T_{h¹}ᵏ v⁰` (`k` applications). -/
theorem eq_7_4 (σ : X → A) (v₀ : X → ℝ) (k : ℕ) :
    mpiInner M σ v₀ k = (M.Tσ σ)^[k] v₀ ∧
      ∀ s, mpiInner M σ v₀ (s + 1) = M.rσ σ + M.β • (M.Pσ σ *ᵥ mpiInner M σ v₀ s) := by
  refine ⟨?_, fun s => M.Tσ_eq σ _⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- HM, p. 377, the rate of modified policy iteration in precise form: once the policy `h¹` is
optimal, `‖v¹ − v*‖ ≤ βᵏ‖v⁰ − v*‖` for `v¹ = T_{h¹}ᵏ v⁰`. -/
theorem mpi_rate_settled {σ : X → A} (hσ : M.IsOptimal σ) (v₀ : X → ℝ) (k : ℕ) :
    ‖(M.Tσ σ)^[k] v₀ - M.vstar‖ ≤ M.β ^ k * ‖v₀ - M.vstar‖ := by
  rw [← hσ.2]
  exact (M.isContractionOn_Tσ σ).norm_iterate_sub_fixedPt_le (Set.mem_univ _) (Set.mem_univ _)
    (M.isFixedPt_vσ σ) k

/-- The one-state, one-action MDP with zero reward and discount factor `β`. -/
noncomputable def mpiExample (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) : MDP (Fin 1) (Fin 1) where
  Γ _ := univ
  Γ_nonempty _ := univ_nonempty
  β := β
  β_pos := hβ0
  β_lt_one := hβ1
  r _ _ := 0
  P _ _ _ := 1
  P_nonneg _ _ _ := zero_le_one
  P_rowsum _ _ := by simp

/-- HM, p. 377, "this algorithm achieves linear convergence at rate `β^{k+1}`": with the
indexing of (7.4) (`v¹ = T_{h¹}ᵏ v⁰`) the rate is `βᵏ`, not `β^{k+1}`. In the one-state example
the policy is optimal and `‖v¹ − v*‖ = βᵏ‖v⁰ − v*‖ > β^{k+1}‖v⁰ − v*‖` for `v⁰ = 1`. -/
theorem mpi_rate_counterexample (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (k : ℕ) :
    let M := mpiExample β hβ0 hβ1
    M.IsOptimal (fun _ => 0) ∧
      ‖(M.Tσ (fun _ => 0))^[k] (fun _ => 1) - M.vstar‖ = β ^ k * ‖(fun _ => (1 : ℝ)) - M.vstar‖ ∧
      β ^ (k + 1) * ‖(fun _ => (1 : ℝ)) - M.vstar‖ <
        ‖(M.Tσ (fun _ => 0))^[k] (fun _ => 1) - M.vstar‖ := by
  intro M
  have hT : ∀ v : Fin 1 → ℝ, M.Tσ (fun _ => 0) v = β • v := by
    intro v
    funext x
    simp [MDP.Tσ, MDP.B, M, mpiExample, Fin.fin_one_eq_zero x]
  have hit : ∀ j, (M.Tσ (fun _ => 0))^[j] (fun _ => 1) = fun _ => β ^ j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, hT]
      funext x
      simp [pow_succ, mul_comm]
  have hstar : M.vstar = 0 := by
    symm
    apply M.eq_vstar_of_isFixedPt
    funext x
    change (M.Γ x).sup' (M.Γ_nonempty x) (M.B 0 x) = 0
    simp [MDP.B, M, mpiExample]
  have hopt : M.IsOptimal (fun _ => 0) :=
    ⟨fun _ => mem_univ _, by
      rw [hstar]
      symm
      apply M.eq_vσ_of_isFixedPt
      rw [Function.IsFixedPt, hT, smul_zero]⟩
  have hn : ∀ c : ℝ, ‖(fun _ => c : Fin 1 → ℝ)‖ = |c| := by
    intro c
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun _ => le_of_eq ?_) ?_
    · rw [Real.norm_eq_abs]
    · have := norm_le_pi_norm (fun _ => c : Fin 1 → ℝ) 0
      rwa [Real.norm_eq_abs] at this
  have e1 : (M.Tσ (fun _ => 0))^[k] (fun _ => 1) - M.vstar = fun _ => β ^ k := by
    rw [hit, hstar, sub_zero]
  have e2 : (fun _ => (1 : ℝ)) - M.vstar = fun _ => 1 := by
    rw [hstar, sub_zero]
  refine ⟨hopt, ?_, ?_⟩
  · rw [e1, e2, hn, hn, abs_one, mul_one, abs_of_pos (pow_pos hβ0 k)]
  · rw [e1, e2, hn, hn, abs_one, mul_one, abs_of_pos (pow_pos hβ0 k), pow_succ]
    have := pow_pos hβ0 k
    nlinarith

end HM.ValueFunctionIteration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Value function iteration for stochastic models (HM, §7.3, pp. 383–391)

The stochastic growth model (7.6) is discretised on a capital grid `K = {K₁, …, Kₙ}` and a
Markov chain `Z = {Z₁, …, Z_m}` with transition matrix `P`. The value function is an `n × m`
matrix solving (7.7)/(7.9):

`v_{ij} = max_{K_k ∈ D_{ij} ∩ K} u(Z_j, Kᵢ, K_k) + β ∑ₗ p_{jl} v_{kl}`.

We build this discrete problem as a Markov decision process (`stochMDP`) and obtain the
Bellman equation (7.7), convergence and the stopping rule of Algorithm 7.3.1. Also proved:

* the two-state employment chain is determined by `p₁₂`, `p₂₁` (p. 384);
* the Gauss–Hermite grid width (p. 385): the condition `z̄ ≥ √2 σ_ε x̄/(1 − ρ)`, the corrected
  width `µ = 2√2 x̄ √(1 − ρ²)/(1 − ρ)`, increasing in `ρ ∈ [0, 1)`, with `18 < µ < 18.5` at
  `ρ = 0.82`, `x̄ = 2.02` as the text says; the printed `|z̄ − z| = 2√2σ_ε x̄` and
  `µ = 2√2 x̄ √(1 − ρ)/(1 − ρ)` (which gives `µ < 14`) are wrong;
* per-shock steady states (7.10) are unique and increase with `Z_j`, and the Cobb–Douglas
  closed form `K(z)` of p. 393;
* the initial value function of p. 387 is `V⁰ = U(I − βP′)⁻¹` (`eq_V0`), not the printed
  `(I − βP′)⁻¹U` (which does not conform; even for square `U` it fails,
  `V0_printed_counterexample`);
* the matrix `Q` of the vectorised policy evaluation (p. 388) is stochastic, its row/column
  index `r = (i − 1)m + j` is the row-major `finProdFinEquiv`, and (7.12) is the policy
  operator;
* the interpolated iteration (7.13) is a `β`-contraction whenever interpolation uses convex
  weights (linear interpolation), so it converges;
* independent shocks: `P₁ ⊗ P₂` is stochastic (p. 390).
-/

namespace HM.ValueFunctionIteration

open Finset Matrix
open SargentStachurski.MarkovDecisionProcesses

/-! ### The discrete stochastic problem (7.7) -/

/-- HM, (7.7), p. 384: the discrete stochastic dynamic program on the grid `Fin n × Fin m`
(capital index `i`, shock index `j`), with choices `k ∈ Γ(i, j) ⊆ Fin n` (the grid points in
`D_{ij}`), return `u(Z_j, Kᵢ, K_k)` and transition `(k, l)` with probability `p_{jl}`. -/
noncomputable def stochMDP {n m : ℕ} (Γ : Fin n × Fin m → Finset (Fin n))
    (hΓ : ∀ s, (Γ s).Nonempty) (R : Fin n × Fin m → Fin n → ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : IsMarkov P) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) : MDP (Fin n × Fin m) (Fin n) where
  Γ := Γ
  Γ_nonempty := hΓ
  β := β
  β_pos := hβ0
  β_lt_one := hβ1
  r := R
  P s k s' := if s'.1 = k then P s.2 s'.2 else 0
  P_nonneg s k s' := by split_ifs; exacts [hP.nonneg _ _, le_rfl]
  P_rowsum s k := by
    rw [Fintype.sum_prod_type]
    simp [hP.rowsum]

variable {n m : ℕ} (Γ : Fin n × Fin m → Finset (Fin n)) (hΓ : ∀ s, (Γ s).Nonempty)
  (R : Fin n × Fin m → Fin n → ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : IsMarkov P) (β : ℝ)
  (hβ0 : 0 < β) (hβ1 : β < 1)

/-- The action value of `stochMDP` is `u(Z_j, Kᵢ, K_k) + β ∑ₗ p_{jl} v_{kl}`. -/
theorem stoch_B_apply (v : Fin n × Fin m → ℝ) (i : Fin n) (j : Fin m) (k : Fin n) :
    (stochMDP Γ hΓ R P hP β hβ0 hβ1).B v (i, j) k = R (i, j) k + β * ∑ l, P j l * v (k, l) := by
  simp only [MDP.B, stochMDP, Fintype.sum_prod_type]
  congr 2
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro b _ hb; simp [hb]
  · simp

/-- **HM, (7.7)**, p. 384: the value function of the discrete problem solves
`v_{ij} = max_{k ∈ Γ(i,j)} u(Z_j, Kᵢ, K_k) + β ∑ₗ p_{jl} v_{kl}`. -/
theorem eq_7_7 (i : Fin n) (j : Fin m) :
    (stochMDP Γ hΓ R P hP β hβ0 hβ1).vstar (i, j) = (Γ (i, j)).sup' (hΓ (i, j)) fun k =>
      R (i, j) k + β * ∑ l, P j l * (stochMDP Γ hΓ R P hP β hβ0 hβ1).vstar (k, l) := by
  have h := congrFun (stochMDP Γ hΓ R P hP β hβ0 hβ1).isFixedPt_T_vstar (i, j)
  rw [← h]
  change ((stochMDP Γ hΓ R P hP β hβ0 hβ1).Γ (i, j)).sup' _ _ = _
  congr 1
  funext k
  rw [stoch_B_apply]

/-- **HM, (7.9)**, p. 385: iterating on (7.7) converges to `V`, geometrically at rate `β`. -/
theorem eq_7_9 (v : Fin n × Fin m → ℝ) (s : ℕ) :
    Filter.Tendsto (fun s : ℕ => (stochMDP Γ hΓ R P hP β hβ0 hβ1).T^[s] v) Filter.atTop
      (nhds (stochMDP Γ hΓ R P hP β hβ0 hβ1).vstar) ∧
    ‖(stochMDP Γ hΓ R P hP β hβ0 hβ1).T^[s] v - (stochMDP Γ hΓ R P hP β hβ0 hβ1).vstar‖ ≤
      β ^ s * ‖v - (stochMDP Γ hΓ R P hP β hβ0 hβ1).vstar‖ :=
  ⟨(stochMDP Γ hΓ R P hP β hβ0 hβ1).tendsto_iterate_T v,
    (stochMDP Γ hΓ R P hP β hβ0 hβ1).norm_iterate_T_sub_vstar_le v s⟩

/-- HM, Algorithm 7.3.1, Step 3, p. 390: if `max |v¹ᵢⱼ − v⁰ᵢⱼ| < ε(1 − β)` with `V¹ = TV⁰`, then
`V⁰` is within `ε` of the solution `V`. -/
theorem algorithm_7_3_1_stop (v : Fin n × Fin m → ℝ) {ε : ℝ}
    (h : ‖(stochMDP Γ hΓ R P hP β hβ0 hβ1).T v - v‖ < ε * (1 - β)) :
    ‖v - (stochMDP Γ hΓ R P hP β hβ0 hβ1).vstar‖ < ε :=
  stopping_rule_value _ v h

/-- HM, p. 383: the feasible grid points of the stochastic growth model,
`D_{ij} ∩ K = {k : K_k ≤ Z_j f(Kᵢ) + (1 − δ)Kᵢ}`, nonempty when `K₁` is affordable. -/
theorem stoch_growth_feasible_nonempty (K : Fin n → ℝ) (Z : Fin m → ℝ) (f : ℝ → ℝ) (δ : ℝ)
    (h0 : 0 < n) (haff : ∀ i j, K ⟨0, h0⟩ ≤ Z j * f (K i) + (1 - δ) * K i)
    (s : Fin n × Fin m) :
    (univ.filter fun k => K k ≤ Z s.2 * f (K s.1) + (1 - δ) * K s.1).Nonempty :=
  ⟨⟨0, h0⟩, mem_filter.2 ⟨mem_univ _, haff s.1 s.2⟩⟩

/-! ### The employment chain (p. 384) -/

/-- HM, p. 384: the two-state employment chain with job-loss probability `p₁₂` and
job-finding probability `p₂₁`. -/
def employmentP (p₁₂ p₂₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - p₁₂, p₁₂; p₂₁, 1 - p₂₁]

/-- HM, p. 384: the employment chain is a Markov chain iff `p₁₂, p₂₁ ∈ [0, 1]`. -/
theorem stoch_employment_isMarkov_iff (p₁₂ p₂₁ : ℝ) :
    IsMarkov (employmentP p₁₂ p₂₁) ↔ (0 ≤ p₁₂ ∧ p₁₂ ≤ 1) ∧ (0 ≤ p₂₁ ∧ p₂₁ ≤ 1) := by
  constructor
  · intro h
    have a : 0 ≤ 1 - p₁₂ := by simpa [employmentP] using h.nonneg 0 0
    have b : 0 ≤ p₁₂ := by simpa [employmentP] using h.nonneg 0 1
    have c : 0 ≤ p₂₁ := by simpa [employmentP] using h.nonneg 1 0
    have d : 0 ≤ 1 - p₂₁ := by simpa [employmentP] using h.nonneg 1 1
    exact ⟨⟨b, by linarith⟩, ⟨c, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · fin_cases x <;> fin_cases y <;> simp [employmentP] <;> linarith
    · fin_cases x <;> simp [employmentP, Fin.sum_univ_two]

/-- HM, p. 384: "the matrix `P` is fully determined" by `p₁₂` and `p₂₁`: every two-state
Markov matrix with these off-diagonal entries is `employmentP p₁₂ p₂₁`. -/
theorem stoch_employment_unique {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : IsMarkov Q) :
    Q = employmentP (Q 0 1) (Q 1 0) := by
  have r0 := hQ.rowsum 0
  have r1 := hQ.rowsum 1
  rw [Fin.sum_univ_two] at r0 r1
  ext x y
  fin_cases x <;> fin_cases y <;> simp [employmentP] <;> linarith

/-! ### The Gauss–Hermite grid width (p. 385) -/

/-- HM, p. 385: with `0 ≤ ρ < 1` and shift `s = √2 σ_ε x̄ ≥ 0`, the extreme Gauss–Hermite
nodes `ρz ± s` stay in `[−z̄, z̄]` for every grid point `z ∈ [−z̄, z̄]` (`z̄ ≥ 0`) iff
`z̄ ≥ s/(1 − ρ)`. -/
theorem stoch_gh_grid_condition {ρ s zbar : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hz : 0 ≤ zbar) :
    (∀ z, -zbar ≤ z → z ≤ zbar → ρ * z + s ≤ zbar ∧ -zbar ≤ ρ * z - s) ↔
      s / (1 - ρ) ≤ zbar := by
  have h1 : 0 < 1 - ρ := by linarith
  rw [div_le_iff₀ h1]
  constructor
  · intro h
    have := (h zbar (by linarith) le_rfl).1
    linarith
  · intro h z hz1 hz2
    constructor
    · nlinarith
    · nlinarith

/-- HM, p. 385, corrected: the width of the z-grid is `|z̄ − z̲| = 2√2 σ_ε x̄/(1 − ρ)`, which
differs from the printed `2√2 σ_ε x̄` whenever `ρ ≠ 0`. -/
theorem stoch_gh_width_printed {ρ σ xbar : ℝ} (hρ1 : ρ < 1) (hρ : ρ ≠ 0) (hσ : 0 < σ)
    (hx : 0 < xbar) :
    2 * (Real.sqrt 2 * σ * xbar) / (1 - ρ) ≠ 2 * Real.sqrt 2 * σ * xbar := by
  have h1 : 1 - ρ ≠ 0 := by linarith
  have hpos : 0 < 2 * Real.sqrt 2 * σ * xbar := by positivity
  intro h
  rw [div_eq_iff h1] at h
  have : 2 * Real.sqrt 2 * σ * xbar * ρ = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · exact hρ h'

/-- HM, p. 385: the minimal grid width relative to `σ_z = σ_ε/√(1 − ρ²)`. -/
noncomputable def ghMu (ρ xbar : ℝ) : ℝ := 2 * Real.sqrt 2 * Real.sqrt (1 - ρ ^ 2) / (1 - ρ) * xbar

/-- HM, p. 385, corrected: `(2√2 σ_ε x̄/(1 − ρ))/σ_z = µ = 2√2 x̄ √(1 − ρ²)/(1 − ρ)`. -/
theorem stoch_gh_mu {ρ σ xbar : ℝ} (hρ1 : ρ < 1) (hρ : -1 < ρ) (hσ : 0 < σ) :
    2 * (Real.sqrt 2 * σ * xbar) / (1 - ρ) / (σ / Real.sqrt (1 - ρ ^ 2)) = ghMu ρ xbar := by
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h3 : Real.sqrt (1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
  unfold ghMu
  field_simp

/-- `µ² = 8x̄²(1 + ρ)/(1 − ρ)`. -/
theorem stoch_gh_mu_sq {ρ xbar : ℝ} (hρ1 : ρ < 1) (hρ : -1 < ρ) :
    ghMu ρ xbar ^ 2 = 8 * xbar ^ 2 * ((1 + ρ) / (1 - ρ)) := by
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  unfold ghMu
  rw [div_mul_eq_mul_div, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt h2]
  field_simp
  ring

/-- HM, p. 385: "for a given `x̄`, this is an increasing function of the parameter `ρ` in the
interval `[0, 1)`" (for the corrected `µ`; it is increasing on all of `(−1, 1)`). -/
theorem stoch_gh_mu_strictMonoOn {xbar : ℝ} (hx : 0 < xbar) :
    StrictMonoOn (fun ρ => ghMu ρ xbar) (Set.Ioo (-1) 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioo] at ha hb
  have hpa : 0 ≤ ghMu a xbar := by
    unfold ghMu
    have : 0 < 1 - a := by linarith
    positivity
  have hpb : 0 ≤ ghMu b xbar := by
    unfold ghMu
    have : 0 < 1 - b := by linarith
    positivity
  have hsq : ghMu a xbar ^ 2 < ghMu b xbar ^ 2 := by
    rw [stoch_gh_mu_sq ha.2 ha.1, stoch_gh_mu_sq hb.2 hb.1]
    have h1 : (1 + a) / (1 - a) < (1 + b) / (1 - b) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have : 0 < 8 * xbar ^ 2 := by positivity
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hpb hsq

/-- HM, p. 385: "`µ ≈ 18` for `ρ_z = 0.82` and `x̄ = 2.02`": the corrected `µ` lies in
`(18, 18.5)`, six times the width `3σ_z`. -/
theorem stoch_gh_mu_value : 18 < ghMu 0.82 2.02 ∧ ghMu 0.82 2.02 < 18.5 ∧
    6 < ghMu 0.82 2.02 / 3 := by
  have hsq := stoch_gh_mu_sq (ρ := 0.82) (xbar := 2.02) (by norm_num) (by norm_num)
  have hpos : 0 ≤ ghMu 0.82 2.02 := by unfold ghMu; norm_num; positivity
  norm_num at hsq
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- HM, p. 385: the printed formula `µ = 2√2 (√(1 − ρ)/(1 − ρ)) x̄` gives `µ < 14` at
`ρ = 0.82`, `x̄ = 2.02`, contradicting the text's `µ ≈ 18`. -/
theorem stoch_gh_mu_printed_value :
    2 * Real.sqrt 2 * (Real.sqrt (1 - 0.82) / (1 - 0.82)) * 2.02 < 14 := by
  set x := 2 * Real.sqrt 2 * (Real.sqrt (1 - 0.82) / (1 - 0.82)) * 2.02 with hx
  have hsq : x ^ 2 = 8 * 2.02 ^ 2 / (1 - 0.82) := by
    rw [hx, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    ring
  have hpos : 0 ≤ x := by rw [hx]; norm_num; positivity
  norm_num at hsq
  nlinarith

/-! ### Per-shock steady states (7.10) and the closed form of p. 393 -/

/-- HM, (7.10), p. 386: the per-shock steady state `1 = β(1 − δ + Z_j f′(K*_j))` is unique
when `f′` is strictly decreasing and `Z_j > 0`. -/
theorem eq_7_10_unique {f' : ℝ → ℝ} (hf' : StrictAntiOn f' (Set.Ioi 0)) {β δ Z K K' : ℝ}
    (hβ : 0 < β) (hZ : 0 < Z) (hK : 0 < K) (hK' : 0 < K')
    (h : 1 = β * (1 - δ + Z * f' K)) (h' : 1 = β * (1 - δ + Z * f' K')) : K = K' := by
  have e : f' K = f' K' := by
    have : Z * f' K = Z * f' K' := by
      have h1 : β * (Z * f' K) = β * (Z * f' K') := by linarith
      exact mul_left_cancel₀ hβ.ne' h1
    exact mul_left_cancel₀ hZ.ne' this
  exact hf'.injOn hK hK' e

/-- HM, (7.10), p. 386: the per-shock steady states increase with the shock: `Z₁ < Z₂` gives
`K*₁ < K*₂` (so `K*₁` and `K*_m` are the natural grid bounds). -/
theorem eq_7_10_monotone {f' : ℝ → ℝ} (hf' : StrictAntiOn f' (Set.Ioi 0)) {β δ Z₁ Z₂ K₁ K₂ : ℝ}
    (hβ : 0 < β) (hZ₁ : 0 < Z₁) (hZ : Z₁ < Z₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hpos : 0 < f' K₁) (h₁ : 1 = β * (1 - δ + Z₁ * f' K₁)) (h₂ : 1 = β * (1 - δ + Z₂ * f' K₂)) :
    K₁ < K₂ := by
  by_contra hle
  push Not at hle
  have hf : f' K₁ ≤ f' K₂ := hf'.antitoneOn hK₂ hK₁ hle
  have e : Z₁ * f' K₁ = Z₂ * f' K₂ := by
    have h1 : β * (Z₁ * f' K₁) = β * (Z₂ * f' K₂) := by linarith
    exact mul_left_cancel₀ hβ.ne' h1
  nlinarith

/-- HM, p. 393: the steady state under `z = ln Z` held fixed,
`K(z) = ((1 − β(1 − δ))/(αβeᶻ))^{1/(α − 1)}`. -/
noncomputable def steadyK (α β δ z : ℝ) : ℝ :=
  ((1 - β * (1 - δ)) / (α * β * Real.exp z)) ^ (1 / (α - 1))

/-- HM, p. 393: `K(z)` solves (7.10) with `f(K) = Kᵅ`: `1 = β(1 − δ + αeᶻK(z)^{α−1})`. -/
theorem stoch_steadyK_spec {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 ≤ δ) (z : ℝ) :
    0 < steadyK α β δ z ∧ 1 = β * (1 - δ + α * Real.exp z * steadyK α β δ z ^ (α - 1)) := by
  have hc : 0 < 1 - β * (1 - δ) := by nlinarith
  have hb : 0 < (1 - β * (1 - δ)) / (α * β * Real.exp z) := by positivity
  have hne : α - 1 ≠ 0 := by linarith
  refine ⟨Real.rpow_pos_of_pos hb _, ?_⟩
  unfold steadyK
  rw [← Real.rpow_mul hb.le, one_div, inv_mul_cancel₀ hne, Real.rpow_one]
  field_simp
  ring

/-- HM, p. 393: `K(z)` is the only positive solution of (7.10) with `f(K) = Kᵅ`. -/
theorem stoch_steadyK_unique {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) {z K : ℝ} (hK : 0 < K)
    (h : 1 = β * (1 - δ + α * Real.exp z * K ^ (α - 1))) : K = steadyK α β δ z := by
  have hc : 0 < 1 - β * (1 - δ) := by nlinarith
  have hne : α - 1 ≠ 0 := by linarith
  have e : K ^ (α - 1) = (1 - β * (1 - δ)) / (α * β * Real.exp z) := by
    field_simp
    linarith
  unfold steadyK
  rw [← e, ← Real.rpow_mul hK.le, one_div, mul_inv_cancel₀ hne, Real.rpow_one]

/-- HM, p. 393: `K(z)` is strictly increasing in `z`, so `K(z₁) < K(z_m)` bound the grid. -/
theorem stoch_steadyK_strictMono {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) : StrictMono (steadyK α β δ) := by
  intro z₁ z₂ hz
  have hc : 0 < 1 - β * (1 - δ) := by nlinarith
  unfold steadyK
  apply Real.rpow_lt_rpow_of_neg (by positivity)
  · apply div_lt_div_of_pos_left hc (by positivity)
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 hz) (by positivity)
  · rw [one_div]
    exact inv_lt_zero.2 (by linarith)

/-! ### The initial value function of p. 387 -/

/-- HM, p. 387, corrected: `v⁰ᵢⱼ = uᵢⱼ + β ∑ₗ p_{jl} v⁰ᵢₗ` for all `i, j` iff
`V⁰ = U(I − βP′)⁻¹` (the printed `(I − βP′)⁻¹U` does not conform: `U` is `n × m`). -/
theorem eq_V0 {P : Matrix (Fin m) (Fin m) ℝ} (hP : IsMarkov P) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (U V : Matrix (Fin n) (Fin m) ℝ) :
    (∀ i j, V i j = U i j + β * ∑ l, P j l * V i l) ↔ V = U * (1 - β • Pᵀ)⁻¹ := by
  have hU : IsUnit (1 - β • Pᵀ) := by
    have h := pi_isUnit hP hβ0 hβ1
    have e : (1 - β • Pᵀ) = (1 - β • P)ᵀ := by
      rw [transpose_sub, transpose_one, transpose_smul]
    rw [e, Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact h
  have hdet : IsUnit (1 - β • Pᵀ).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have e : ∀ i j, (V * (1 - β • Pᵀ) : Matrix (Fin n) (Fin m) ℝ) i j =
      V i j - β * ∑ l, P j l * V i l := by
    intro i j
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply]
    simp only [transpose_apply, mul_comm]
  have key : (∀ i j, V i j = U i j + β * ∑ l, P j l * V i l) ↔ V * (1 - β • Pᵀ) = U := by
    constructor
    · intro h
      ext i j
      rw [e]
      linarith [h i j]
    · intro h i j
      have := congrFun (congrFun h i) j
      rw [e] at this
      linarith
  rw [key]
  constructor
  · intro h
    rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- HM, p. 387: the printed `V⁰ = (I − βP′)⁻¹U` is wrong even when `U` is square: with the
swap chain `P = [[0, 1], [1, 0]]`, `U = [[1, 0], [0, 0]]` and `β = 1/2`, it does not solve
`v⁰ᵢⱼ = uᵢⱼ + β ∑ₗ p_{jl} v⁰ᵢₗ`. -/
theorem V0_printed_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let W := (1 - (1 / 2 : ℝ) • Pᵀ)⁻¹ * U
    ¬ ∀ i j, W i j = U i j + 1 / 2 * ∑ l, P j l * W i l := by
  intro P U W h
  have hP : IsMarkov P := ⟨fun x y => by fin_cases x <;> fin_cases y <;> simp [P],
    fun x => by fin_cases x <;> simp [P, Fin.sum_univ_two]⟩
  set N := 1 - (1 / 2 : ℝ) • Pᵀ with hN
  have hW : W = U * N⁻¹ := (eq_V0 hP (by norm_num) (by norm_num) U W).1 h
  have hU : IsUnit N := by
    have e : N = (1 - (1 / 2 : ℝ) • P)ᵀ := by
      rw [hN, transpose_sub, transpose_one, transpose_smul]
    rw [e, Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact pi_isUnit hP (by norm_num) (by norm_num)
  have hdet : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  -- `N⁻¹U = UN⁻¹` forces `UN = NU`
  have hcomm : U * N = N * U := by
    have h1 : N * W * N = N * (U * N⁻¹) * N := by rw [hW]
    simp only [W] at h1
    rw [← Matrix.mul_assoc N _ U, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
      Matrix.mul_assoc N (U * N⁻¹) N, Matrix.mul_assoc U, Matrix.nonsing_inv_mul _ hdet,
      Matrix.mul_one] at h1
    exact h1
  have := congrFun (congrFun hcomm 0) 1
  simp [hN, P, U, mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this

/-! ### The vectorised policy evaluation (p. 388) and (7.12) -/

/-- HM, p. 388: the `nm × nm` matrix `Q` of the policy `H = (h_{ij})`: row `(i, j)`, column
`(h_{ij}, l)` holds `p_{jl}`; all other entries are zero. -/
def stochQ (H : Fin n × Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.of fun s s' => if s'.1 = H s then P s.2 s'.2 else 0

/-- HM, p. 388: `Q` is the closed-loop transition matrix of the policy `H` in `stochMDP`. -/
theorem stoch_Q_eq_Pσ (H : Fin n × Fin m → Fin n) :
    (stochMDP Γ hΓ R P hP β hβ0 hβ1).Pσ H = stochQ H P := by
  ext s s'
  rfl

include hP in
/-- HM, p. 388: `Q` is a stochastic matrix. -/
theorem stoch_Q_isMarkov (H : Fin n × Fin m → Fin n) : IsMarkov (stochQ H P) where
  nonneg s s' := by
    simp only [stochQ, of_apply]
    split_ifs
    exacts [hP.nonneg _ _, le_rfl]
  rowsum s := by
    simp only [stochQ, of_apply, Fintype.sum_prod_type]
    simp [hP.rowsum]

/-- HM, p. 388: `vec V = vec U + βQ vec V` is the system
`v_{ij} = u_{ij} + β∑ₗ p_{jl} v_{h_{ij} l}`. -/
theorem stoch_vec_eq (H : Fin n × Fin m → Fin n) (u v : Fin n × Fin m → ℝ) :
    v = u + β • (stochQ H P *ᵥ v) ↔
      ∀ i j, v (i, j) = u (i, j) + β * ∑ l, P j l * v (H (i, j), l) := by
  have e : ∀ i j, (stochQ H P *ᵥ v) (i, j) = ∑ l, P j l * v (H (i, j), l) := by
    intro i j
    simp only [mulVec, dotProduct, stochQ, of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (H (i, j))]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  constructor
  · intro h i j
    have := congrFun h (i, j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, e]
  · intro h
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h s.1 s.2, e]

/-- HM, p. 388: the row index `r = (i − 1)m + j` (columns `(h_{ij} − 1)m + l`) is the
row-major enumeration `finProdFinEquiv` of `Fin n × Fin m` (0-based: `r = im + j`). -/
theorem stoch_vec_index (i : Fin n) (j : Fin m) :
    ((finProdFinEquiv (i, j) : Fin (n * m)) : ℕ) = i * m + j := by
  simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- **HM, (7.12)**, p. 388: the iteration `w^{r+1} = vec U + βQw^r` is the policy operator of
`H` in `stochMDP`; hence `vec V^{s+1} = T_Hᴿ vec V^s` (`eq_7_4`), which converges to the value of
`H` as `R → ∞` and, once `H` is optimal, contracts the error by `βᴿ`. -/
theorem eq_7_12 (H : Fin n × Fin m → Fin n) (w : Fin n × Fin m → ℝ) :
    (stochMDP Γ hΓ R P hP β hβ0 hβ1).Tσ H w = (fun s => R s (H s)) + β • (stochQ H P *ᵥ w) := by
  rw [MDP.Tσ_eq, stoch_Q_eq_Pσ]
  rfl

/-! ### The interpolated iteration (7.13) -/

/-- HM, (7.13), p. 389: one step of the interpolated iteration. The value at the off-grid
maximiser `K(i, j)` in column `l` is interpolated with weights `λ_{ij}(k)` on the grid values
`w_{kl}`: `w^{r+1}_{ij} = u_{ij} + β∑ₗ p_{jl} ∑ₖ λ_{ij}(k) w^r_{kl}`. -/
def interpStep (u : Fin n × Fin m → ℝ) (lam : Fin n × Fin m → Fin n → ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (β : ℝ) (w : Fin n × Fin m → ℝ) : Fin n × Fin m → ℝ :=
  fun s => u s + β * ∑ l, P s.2 l * ∑ k, lam s k * w (k, l)

/-- The kernel of (7.13): `((i, j), (k, l)) ↦ p_{jl} λ_{ij}(k)`. -/
def interpKernel (lam : Fin n × Fin m → Fin n → ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.of fun s s' => P s.2 s'.2 * lam s s'.1

include hP in
/-- With convex interpolation weights (nonnegative, summing to one; linear interpolation, see
`gridsearch_linInterp_convex`) the kernel of (7.13) is stochastic. -/
theorem stoch_interpKernel_isMarkov {lam : Fin n × Fin m → Fin n → ℝ}
    (hlam0 : ∀ s k, 0 ≤ lam s k) (hlam1 : ∀ s, ∑ k, lam s k = 1) :
    IsMarkov (interpKernel lam P) where
  nonneg s s' := mul_nonneg (hP.nonneg _ _) (hlam0 _ _)
  rowsum s := by
    simp only [interpKernel, of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hlam1, mul_one, hP.rowsum]

include hP hβ0 hβ1 in
/-- **HM, (7.13)**, p. 389: with convex interpolation weights the interpolated iteration is a
`β`-contraction in the sup norm. -/
theorem eq_7_13_contraction (u : Fin n × Fin m → ℝ) {lam : Fin n × Fin m → Fin n → ℝ}
    (hlam0 : ∀ s k, 0 ≤ lam s k) (hlam1 : ∀ s, ∑ k, lam s k = 1) :
    IsContractionOn (interpStep u lam P β) Set.univ β where
  mapsTo := fun _ _ => Set.mem_univ _
  nonneg := hβ0.le
  lt_one := hβ1
  norm_sub_le w _ w' _ := by
    have hK := stoch_interpKernel_isMarkov P hP hlam0 hlam1
    have e : ∀ v, interpStep u lam P β v = u + β • (interpKernel lam P *ᵥ v) := by
      intro v
      funext s
      simp only [interpStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
        interpKernel, of_apply, Fintype.sum_prod_type, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e, e, add_sub_add_left_eq_sub, ← smul_sub, ← mulVec_sub, norm_smul,
      Real.norm_of_nonneg hβ0.le]
    exact mul_le_mul_of_nonneg_left (hK.norm_mulVec_le _) hβ0.le

include hP hβ0 hβ1 in
/-- HM, (7.13), p. 389: the interpolated iteration has a unique fixed point and converges to it
from every `W¹`, so `R → ∞` in (7.13) is well defined. -/
theorem eq_7_13_converges (u : Fin n × Fin m → ℝ) {lam : Fin n × Fin m → Fin n → ℝ}
    (hlam0 : ∀ s k, 0 ≤ lam s k) (hlam1 : ∀ s, ∑ k, lam s k = 1) :
    ∃ w, Function.IsFixedPt (interpStep u lam P β) w ∧
      ∀ w₀, Filter.Tendsto (fun r : ℕ => (interpStep u lam P β)^[r] w₀) Filter.atTop (nhds w) := by
  have hc := eq_7_13_contraction P hP β hβ0 hβ1 u hlam0 hlam1
  obtain ⟨w, -, hw⟩ := hc.exists_fixedPt isClosed_univ ⟨0, Set.mem_univ 0⟩
  exact ⟨w, hw, fun w₀ => hc.tendsto_iterate_fixedPt (Set.mem_univ _) (Set.mem_univ _) hw⟩

/-! ### Independent shocks (p. 390) -/

/-- HM, p. 390: for independent shocks the transition matrix of `Z₁ × Z₂` is the Kronecker
product `P = P₁ ⊗ P₂`, and it is stochastic. -/
theorem stoch_kronecker_isMarkov {m₁ m₂ : ℕ} {P₁ : Matrix (Fin m₁) (Fin m₁) ℝ}
    {P₂ : Matrix (Fin m₂) (Fin m₂) ℝ} (h₁ : IsMarkov P₁) (h₂ : IsMarkov P₂) :
    IsMarkov (Matrix.kroneckerMap (· * ·) P₁ P₂) where
  nonneg s s' := mul_nonneg (h₁.nonneg _ _) (h₂.nonneg _ _)
  rowsum s := by
    simp only [kroneckerMap_apply, Fintype.sum_prod_type, ← Finset.mul_sum, h₂.rowsum, mul_one,
      h₁.rowsum]

/-! ### Evaluation (§7.3.8, pp. 394–396): exact arithmetic on the printed tables -/

/-- HM, p. 395: "modified policy iteration speeds up the solution by a factor of more than 5 in
GAUSS code and more than 6 in MATLAB". From Table 7.3 (`n = 1,000`, methods 3 and 4) the GAUSS
factor is `9346.36/1354.87 > 6.8` and the MATLAB factor is `4355.14/778.73 < 5.6`: the MATLAB
claim is false (the labels are swapped). -/
theorem table_7_3_mpi_factors :
    (6.8 : ℝ) < 9346.36 / 1354.87 ∧ (4355.14 : ℝ) / 778.73 < 5.6 ∧ (4355.14 : ℝ) / 778.73 < 6 := by
  norm_num

/-- HM, p. 396: "cubic interpolation achieves a factor of over 322": from Table 7.4 the factor is
`3.815·10⁻²/1.183·10⁻⁵ > 3200`, ten times the printed figure. -/
theorem table_7_4_cubic_factor : (3200 : ℝ) < 3.815e-2 / 1.183e-5 := by
  norm_num

end HM.ValueFunctionIteration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Value function iteration and linear programming (HM, §7.3.7, pp. 391–392)

Trick and Zin observe that the discrete value function satisfies the linear constraints
`v_{ij} ≥ u(Z_j, Kᵢ, K_l) + β(p_{j1}v_{l1} + ⋯ + p_{jm}v_{lm})` and that "the smallest `nm`
elements that meet these conditions" minimise `∑ᵢ∑ⱼ v_{ij}`: the linear programme (7.14).

For any finite Markov decision process we prove the LP characterisation (not in the
Sargent–Stachurski library): `v` satisfies all constraints iff `Tv ≤ v`; then `v ≥ v*`; `v*`
satisfies them; hence `v*` is the least feasible vector and the unique minimiser of `∑ cₓvₓ`
for any positive weights `c` (`lp_vstar_unique_min`). For the book's programme (7.14) we prove
that the printed matrix `A` gives `(Av)_{r(i,j,l)} = v_{ij} − β∑ₛ p_{js}v_{ls}` (`eq_7_14_A`), so
`u ≤ Av` are exactly the constraints, that `r(i, j, l) = (i − 1)nm + (j − 1)n + l` enumerates
the `n²m` rows bijectively, and that the solution of (7.14) is the value function of the
discrete problem (`eq_7_14_solution`).

For the spline-reduced programme of Trick and Zin (1997): it has `2pm` variables
(`40 × 9 = 360` for `p = 20`, `m = 9`); the printed continuity conditions
`a_{l,j} = a_{l+1,j}`, `b_{l,j}K_{l,l+1} = b_{l+1,j}K_{l,l+1}` force neighbouring pieces to
coincide (`lp_spline_printed_forces_equal`), whereas continuity at the joint is
`a_{l,j} + b_{l,j}K_{l,l+1} = a_{l+1,j} + b_{l+1,j}K_{l,l+1}` (`lp_spline_continuity_iff`,
`lp_spline_printed_counterexample`).
-/

namespace HM.ValueFunctionIteration

open Finset Matrix
open SargentStachurski.MarkovDecisionProcesses

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] (M : MDP X A)

/-- The linear constraints of Trick and Zin: `v_x ≥ r(x, a) + β∑ v_{x′}P(x, a, x′)` for every
state `x` and every feasible action `a`. -/
def IsLPFeasible (v : X → ℝ) : Prop := ∀ x, ∀ a ∈ M.Γ x, M.B v x a ≤ v x

omit [DecidableEq X] [DecidableEq A] in
/-- The constraints say `Tv ≤ v`. -/
theorem lp_feasible_iff (v : X → ℝ) : IsLPFeasible M v ↔ M.T v ≤ v := by
  constructor
  · intro h x
    exact Finset.sup'_le _ _ fun a ha => h x a ha
  · intro h x a ha
    exact (M.B_le_T v ha).trans (h x)

/-- HM, p. 391: the value function `v*` satisfies the constraints. -/
theorem lp_vstar_feasible : IsLPFeasible M M.vstar :=
  (lp_feasible_iff M _).2 (le_of_eq M.isFixedPt_T_vstar.eq)

/-- HM, p. 391: every vector satisfying the constraints lies above `v*` (monotonicity of `T`
and convergence of `Tᵏv` to `v*`): `v*` is the smallest feasible vector. -/
theorem lp_feasible_ge_vstar {v : X → ℝ} (hv : IsLPFeasible M v) : M.vstar ≤ v := by
  have hTv : M.T v ≤ v := (lp_feasible_iff M v).1 hv
  have hk : ∀ k : ℕ, M.T^[k] v ≤ v := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (M.T_monotone ih).trans hTv
  intro x
  exact le_of_tendsto' (tendsto_pi_nhds.1 (M.tendsto_iterate_T v) x) fun k => hk k x

/-- **Trick–Zin LP characterisation** (HM, §7.3.7, p. 391): for any positive weights `c`
(the book uses `c = 1`), `v*` minimises `∑ₓ cₓvₓ` subject to the constraints, and it is the
only minimiser. -/
theorem lp_vstar_unique_min {c : X → ℝ} (hc : ∀ x, 0 < c x) :
    IsLPFeasible M M.vstar ∧
      (∀ v, IsLPFeasible M v → ∑ x, c x * M.vstar x ≤ ∑ x, c x * v x) ∧
      ∀ v, IsLPFeasible M v → ∑ x, c x * v x = ∑ x, c x * M.vstar x → v = M.vstar := by
  refine ⟨lp_vstar_feasible M, fun v hv => ?_, fun v hv heq => ?_⟩
  · exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (lp_feasible_ge_vstar M hv x) (hc x).le
  · have hge := lp_feasible_ge_vstar M hv
    have hzero : ∑ x, c x * (v x - M.vstar x) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, heq, sub_self]
    have hnn : ∀ x ∈ univ, 0 ≤ c x * (v x - M.vstar x) := fun x _ =>
      mul_nonneg (hc x).le (by linarith [hge x])
    funext x
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero x (mem_univ x)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hc x).ne'
    · linarith

/-! ### The linear programme (7.14) -/

variable {n m : ℕ}

/-- HM, (7.14), p. 391: the `n²m × nm` constraint matrix `A`. Rows are `r(i, j, l)`; columns
`(s − 1)n + l` are the pairs `(s, l)` and carry `v_{ls}` (`v = vec V`, stacking columns). -/
def lpA (β : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n × Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun r c =>
    (if c = (r.2.1, r.1) then 1 else 0) - β * P r.2.1 c.1 * (if c.2 = r.2.2 then 1 else 0)

/-- HM, p. 392: the entries of `A` as printed: `a(r(i,j,l), (j − 1)n + i) = 1` if `l ≠ i`;
`a(r(i,j,l), (s − 1)n + l) = 1 − βp_{js}` if `l = i` and `s = j`, and `−βp_{js}` otherwise;
all other entries are zero. -/
theorem lp_A_entries (β : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (i l : Fin n) (j s : Fin m) :
    (l ≠ i → lpA β P (i, j, l) (j, i) = 1) ∧
    (lpA β P (i, j, i) (j, i) = 1 - β * P j j) ∧
    (¬ (l = i ∧ s = j) → lpA β P (i, j, l) (s, l) = -(β * P j s)) ∧
    (∀ c : Fin m × Fin n, c ≠ (j, i) → c.2 ≠ l → lpA β P (i, j, l) c = 0) := by
  refine ⟨fun h => ?_, ?_, fun h => ?_, fun c h1 h2 => ?_⟩
  · have h' : i ≠ l := fun e => h e.symm
    simp [lpA, h']
  · simp [lpA]
  · have : (s, l) ≠ (j, i) := by
      intro e
      simp only [Prod.mk.injEq] at e
      exact h ⟨e.2, e.1⟩
    simp [lpA, this]
  · simp [lpA, h1, h2]

/-- Column stacking: `vec V (s, l) = V_{ls}`. -/
def vecCM (V : Matrix (Fin n) (Fin m) ℝ) : Fin m × Fin n → ℝ := fun c => V c.2 c.1

/-- HM, (7.14), p. 392: `(A vec V)_{r(i,j,l)} = v_{ij} − β∑ₛ p_{js} v_{ls}`. -/
theorem eq_7_14_A (β : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin m) ℝ)
    (i l : Fin n) (j : Fin m) :
    (lpA β P *ᵥ vecCM V) (i, j, l) = V i j - β * ∑ s, P j s * V l s := by
  simp only [mulVec, dotProduct, lpA, of_apply, sub_mul, Finset.sum_sub_distrib, vecCM]
  congr 1
  · rw [Finset.sum_eq_single (j, i)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single l]
    · simp; ring
    · intro b _ hb; simp [hb]
    · simp

/-- HM, (7.14), p. 391: `u ≤ A vec V` is exactly the set of constraints
`v_{ij} ≥ u(Z_j, Kᵢ, K_l) + β∑ₛ p_{js}v_{ls}` over all `(i, j, l)`. -/
theorem eq_7_14_feasible_iff (β : ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin n × Fin m × Fin n → ℝ) (V : Matrix (Fin n) (Fin m) ℝ) :
    u ≤ lpA β P *ᵥ vecCM V ↔ ∀ i j l, u (i, j, l) + β * ∑ s, P j s * V l s ≤ V i j := by
  constructor
  · intro h i j l
    have := h (i, j, l)
    rw [eq_7_14_A] at this
    linarith
  · intro h r
    obtain ⟨i, j, l⟩ := r
    rw [eq_7_14_A]
    linarith [h i j l]

/-- HM, p. 391: the row index `r(i, j, l) = (i − 1)nm + (j − 1)n + l` enumerates the `n²m`
constraints bijectively (0-based: `r = i·nm + j·n + l`). -/
theorem lp_row_index :
    ∃ e : Fin n × Fin m × Fin n ≃ Fin (n * (m * n)),
      ∀ i j l, ((e (i, j, l) : Fin (n * (m * n))) : ℕ) = i * (m * n) + j * n + l := by
  refine ⟨(Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv,
    fun i j l => ?_⟩
  simp [finProdFinEquiv]
  ring

/-- **HM, (7.14)**, p. 391: the solution of the linear programme is the value function of the
discrete problem (7.7) when every grid point is a feasible choice: with
`v*` the value function of `stochMDP` with `Γ = univ`, the matrix `V*` satisfies `u ≤ A vec V*`,
minimises `∑ᵢ∑ⱼ v_{ij}` over all feasible `V`, and is the only minimiser. -/
theorem eq_7_14_solution (hn : 0 < n) (R : Fin n × Fin m → Fin n → ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (hP : IsMarkov P) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let M := stochMDP (fun _ => univ) (fun _ => univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) R P hP β hβ0 hβ1
    let Vs : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => M.vstar (i, j)
    let u : Fin n × Fin m × Fin n → ℝ := fun r => R (r.1, r.2.1) r.2.2
    u ≤ lpA β P *ᵥ vecCM Vs ∧
      (∀ V : Matrix (Fin n) (Fin m) ℝ, u ≤ lpA β P *ᵥ vecCM V →
        ∑ i, ∑ j, Vs i j ≤ ∑ i, ∑ j, V i j) ∧
      ∀ V : Matrix (Fin n) (Fin m) ℝ, u ≤ lpA β P *ᵥ vecCM V →
        ∑ i, ∑ j, V i j = ∑ i, ∑ j, Vs i j → V = Vs := by
  intro M Vs u
  -- feasibility for the LP is feasibility for the MDP
  have hfeas : ∀ V : Matrix (Fin n) (Fin m) ℝ,
      u ≤ lpA β P *ᵥ vecCM V ↔ IsLPFeasible M (fun s => V s.1 s.2) := by
    intro V
    rw [eq_7_14_feasible_iff]
    constructor
    · intro h s k _
      obtain ⟨i, j⟩ := s
      rw [stoch_B_apply]
      exact h i j k
    · intro h i j l
      have := h (i, j) l (mem_univ _)
      rw [stoch_B_apply] at this
      exact this
  have hVs : (fun s : Fin n × Fin m => Vs s.1 s.2) = M.vstar := by
    funext s; rfl
  have hmin := lp_vstar_unique_min M (c := fun _ => 1) (fun _ => one_pos)
  have hsum : ∀ V : Matrix (Fin n) (Fin m) ℝ,
      ∑ s : Fin n × Fin m, (fun _ => (1 : ℝ)) s * V s.1 s.2 = ∑ i, ∑ j, V i j := by
    intro V
    simp [Fintype.sum_prod_type]
  refine ⟨(hfeas Vs).2 (by rw [hVs]; exact hmin.1), fun V hV => ?_, fun V hV heq => ?_⟩
  · have := hmin.2.1 _ ((hfeas V).1 hV)
    rw [← hVs, hsum, hsum] at this
    exact this
  · have h := hmin.2.2 _ ((hfeas V).1 hV) (by rw [← hVs, hsum, hsum]; exact heq)
    ext i j
    have := congrFun h (i, j)
    rw [← hVs] at this
    exact this

/-! ### The spline-reduced programme (p. 392) -/

/-- HM, p. 392: the spline-reduced programme has `2pm` variables `(a_{l,j}, b_{l,j})`; for
`n = 1000`, `m = 9`, `p = 20` this reduces `nm = 9000` variables to `40 × 9 = 360`. -/
theorem lp_spline_variables (p m : ℕ) :
    Fintype.card (Fin p × Fin m × Fin 2) = 2 * p * m ∧
      1000 * 9 = 9000 ∧ 2 * 20 * 9 = 360 ∧ 40 * 9 = 360 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- HM, p. 392, corrected: two linear pieces `a + bK` and `a′ + b′K` join continuously at the
joint `K_{l,l+1}` iff `a + bK_{l,l+1} = a′ + b′K_{l,l+1}`. -/
theorem lp_spline_continuity_iff (a b a' b' Kj : ℝ) :
    (fun x => a + b * x) Kj = (fun x => a' + b' * x) Kj ↔ a + b * Kj = a' + b' * Kj :=
  Iff.rfl

/-- HM, p. 392, the printed continuity conditions `a_{l,j} = a_{l+1,j}` and
`b_{l,j}K_{l,l+1} = b_{l+1,j}K_{l,l+1}` (with `K_{l,l+1} ≠ 0`) force the two pieces to be the
same line, so the reduced programme collapses to a single linear function. -/
theorem lp_spline_printed_forces_equal {a b a' b' Kj : ℝ} (hK : Kj ≠ 0) (ha : a = a')
    (hb : b * Kj = b' * Kj) : ∀ x, a + b * x = a' + b' * x := by
  have : b = b' := mul_right_cancel₀ hK hb
  intro x
  rw [ha, this]

/-- HM, p. 392: a continuous piecewise linear function violating the printed conditions: the
pieces `K` and `2K − 1` join continuously at `K_{1,2} = 1`, but `0 ≠ −1`. -/
theorem lp_spline_printed_counterexample :
    (0 : ℝ) + 1 * 1 = -1 + 2 * 1 ∧ ¬ ((0 : ℝ) = -1 ∧ (1 : ℝ) * 1 = 2 * 1) := by
  norm_num

end HM.ValueFunctionIteration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The benchmark model (HM, §7.4.2, pp. 401–404)

The benchmark business cycle model with labour-augmenting progress `A_{t+1} = aA_t` is solved
by value function iteration after scaling by `A_t`. We prove:

* the discount factor of the scaled problem is `β̃ = βa^{1−η}`:
  `βˢ(A_{t+s}/A_t)^{1−η} = β̃ˢ` (`bm_discount`), because the period utility
  `(C(1 − L)^θ)^{1−η}/(1 − η)` is homogeneous of degree `1 − η` in `C` (`bm_utility_scaling`);
* the scaled resource constraint `ak_{t+1} = e^{z}kᵅL^{1−α} + (1 − δ)k − c` (`bm_resource`);
* the hours condition (7.17): the derivative of the period utility with respect to `L`
  (`bm_hasDerivAt`) vanishes iff `θ(e^{z}kᵅL^{1−α} + (1 − δ)k − ak′) = (1 − α)(1 − L)e^{z}kᵅL^{−α}`
  (`eq_7_17`);
* "for each `k′ < (e^{z}kᵅ + (1 − δ)k)/a`, (7.17) has a unique solution in `(0, 1)`", at which
  consumption is positive (`eq_7_17_unique`); for larger `k′` consumption is nonpositive for
  every `L ∈ (0, 1]` (`eq_7_17_infeasible`).
-/

namespace HM.ValueFunctionIteration

open Filter Topology

/-- HM, p. 402: the period utility is homogeneous of degree `1 − η` in consumption:
`((cA)^{1−η}(1 − L)^{θ(1−η)})/(1 − η) = A^{1−η}(c^{1−η}(1 − L)^{θ(1−η)})/(1 − η)`. -/
theorem bm_utility_scaling {c A : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (L θ η : ℝ) :
    (c * A) ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η) =
      A ^ (1 - η) * (c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η)) := by
  rw [Real.mul_rpow hc hA]
  ring

/-- HM, p. 402: with `A_{t+s} = aˢA_t`, the discount factor of the scaled problem is
`β̃ = βa^{1−η}`: `βˢ(aˢ)^{1−η} = (βa^{1−η})ˢ`. -/
theorem bm_discount {a : ℝ} (ha : 0 ≤ a) (β η : ℝ) (s : ℕ) :
    β ^ s * (a ^ s) ^ (1 - η) = (β * a ^ (1 - η)) ^ s := by
  rw [mul_pow, ← Real.rpow_natCast a s, ← Real.rpow_mul ha, mul_comm (s : ℝ),
    Real.rpow_mul ha, Real.rpow_natCast]

/-- HM, p. 402: dividing the resource constraint
`K_{t+1} = e^{z}K_tᵅ(A_tL_t)^{1−α} + (1 − δ)K_t − C_t` by `A_t`, with `K_t = k_tA_t`,
`C_t = c_tA_t` and `A_{t+1} = aA_t`, gives `ak_{t+1} = e^{z}k_tᵅL_t^{1−α} + (1 − δ)k_t − c_t`. -/
theorem bm_resource {A k L a k' c z α δ : ℝ} (hA : 0 < A) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    k' * (a * A) = Real.exp z * (k * A) ^ α * (A * L) ^ (1 - α) + (1 - δ) * (k * A) - c * A ↔
      a * k' = Real.exp z * k ^ α * L ^ (1 - α) + (1 - δ) * k - c := by
  have e : (k * A) ^ α * (A * L) ^ (1 - α) = A * (k ^ α * L ^ (1 - α)) := by
    rw [Real.mul_rpow hk hA.le, Real.mul_rpow hA.le hL]
    have : A ^ α * A ^ (1 - α) = A := by
      rw [← Real.rpow_add hA]; simp
    calc k ^ α * A ^ α * (A ^ (1 - α) * L ^ (1 - α))
        = (A ^ α * A ^ (1 - α)) * (k ^ α * L ^ (1 - α)) := by ring
      _ = A * (k ^ α * L ^ (1 - α)) := by rw [this]
  rw [mul_assoc (Real.exp z), e]
  constructor
  · intro h
    have h' : A * (a * k') = A * (Real.exp z * k ^ α * L ^ (1 - α) + (1 - δ) * k - c) := by
      linarith
    exact mul_left_cancel₀ hA.ne' h'
  · intro h
    rw [show k' * (a * A) = A * (a * k') by ring, h]
    ring

/-- Consumption as a function of hours: `c(L) = Y L^{1−α} + b`, with `Y = e^{z}kᵅ` and
`b = (1 − δ)k − ak′`. -/
noncomputable def bmCons (Y b α L : ℝ) : ℝ := Y * L ^ (1 - α) + b

/-- HM, p. 402: the derivative of the period utility
`g(L) = c(L)^{1−η}(1 − L)^{θ(1−η)}/(1 − η)` with respect to hours. -/
theorem bm_hasDerivAt {Y b α θ η L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) (hc : 0 < bmCons Y b α L) :
    HasDerivAt (fun L => bmCons Y b α L ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η))
      (((1 - η) * bmCons Y b α L ^ (1 - η - 1) * (Y * ((1 - α) * L ^ (1 - α - 1))) *
          (1 - L) ^ (θ * (1 - η)) +
        bmCons Y b α L ^ (1 - η) * (θ * (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) * (-1))) /
          (1 - η)) L := by
  have hcons : HasDerivAt (bmCons Y b α) (Y * ((1 - α) * L ^ (1 - α - 1))) L := by
    unfold bmCons
    exact ((Real.hasDerivAt_rpow_const (Or.inl hL0.ne')).const_mul Y).add_const b
  have h1 : HasDerivAt (fun L => bmCons Y b α L ^ (1 - η))
      ((1 - η) * bmCons Y b α L ^ (1 - η - 1) * (Y * ((1 - α) * L ^ (1 - α - 1)))) L :=
    (Real.hasDerivAt_rpow_const (Or.inl hc.ne')).comp L hcons
  have h2 : HasDerivAt (fun L => (1 - L) ^ (θ * (1 - η)))
      (θ * (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) * (-1)) L := by
    have hlin : HasDerivAt (fun L : ℝ => 1 - L) (-1) L := by
      simpa using (hasDerivAt_id L).const_sub 1
    exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith : (1 - L) ≠ 0))).comp L hlin
  exact (h1.mul h2).div_const (1 - η)

/-- **HM, (7.17)**, p. 402: for `η ≠ 1`, `L ∈ (0, 1)` and positive consumption, the derivative of
the period utility with respect to hours vanishes iff
`θ(e^{z}kᵅL^{1−α} + (1 − δ)k − ak′) = (1 − α)(1 − L)e^{z}kᵅL^{−α}`. -/
theorem eq_7_17 {Y b α θ η L : ℝ} (hη : η ≠ 1) (hL1 : L < 1)
    (hc : 0 < bmCons Y b α L) :
    ((1 - η) * bmCons Y b α L ^ (1 - η - 1) * (Y * ((1 - α) * L ^ (1 - α - 1))) *
          (1 - L) ^ (θ * (1 - η)) +
        bmCons Y b α L ^ (1 - η) * (θ * (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) * (-1))) /
          (1 - η) = 0 ↔
      θ * bmCons Y b α L = (1 - α) * (1 - L) * Y * L ^ (-α) := by
  set c := bmCons Y b α L with hcdef
  have hη' : 1 - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have h1L : 0 < 1 - L := by linarith
  have ec : c ^ (1 - η - 1) = c ^ (1 - η) / c := Real.rpow_sub_one hc.ne' _
  have eL : (1 - L) ^ (θ * (1 - η) - 1) = (1 - L) ^ (θ * (1 - η)) / (1 - L) :=
    Real.rpow_sub_one h1L.ne' _
  have eα : L ^ (1 - α - 1) = L ^ (-α) := by congr 1; ring
  rw [ec, eL, eα]
  have hpc : 0 < c ^ (1 - η) := Real.rpow_pos_of_pos hc _
  have hpL : 0 < (1 - L) ^ (θ * (1 - η)) := Real.rpow_pos_of_pos h1L _
  have key : ((1 - η) * (c ^ (1 - η) / c) * (Y * ((1 - α) * L ^ (-α))) *
          (1 - L) ^ (θ * (1 - η)) +
        c ^ (1 - η) * (θ * (1 - η) * ((1 - L) ^ (θ * (1 - η)) / (1 - L)) * (-1))) / (1 - η) =
      c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (c * (1 - L)) *
        ((1 - α) * (1 - L) * Y * L ^ (-α) - θ * c) := by
    field_simp
    ring
  rw [key]
  have hpos : 0 < c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (c * (1 - L)) := by positivity
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' hpos.ne'
    · linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- The left side minus the right side of (7.17), `Φ(L) = θc(L) − (1 − α)(1 − L)Y L^{−α}`. -/
noncomputable def bmPhi (Y b α θ L : ℝ) : ℝ := θ * bmCons Y b α L - (1 - α) * (1 - L) * Y * L ^ (-α)

theorem bm_phi_strictMonoOn {Y b α θ : ℝ} (hY : 0 < Y) (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) : StrictMonoOn (bmPhi Y b α θ) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioc] at hx hy
  unfold bmPhi bmCons
  have h1 : x ^ (1 - α) < y ^ (1 - α) := Real.rpow_lt_rpow hx.1.le hxy (by linarith)
  have h2 : y ^ (-α) < x ^ (-α) := Real.rpow_lt_rpow_of_neg hx.1 hxy (by linarith)
  have h3 : 0 < y ^ (-α) := Real.rpow_pos_of_pos hy.1 _
  have h4 : 0 ≤ 1 - y := by linarith
  have h5 : (1 - y) * y ^ (-α) < (1 - x) * x ^ (-α) := by nlinarith
  have e1 : θ * (Y * x ^ (1 - α)) < θ * (Y * y ^ (1 - α)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 hY) hθ
  have hαY : 0 < (1 - α) * Y := mul_pos (by linarith) hY
  have e2 : (1 - α) * Y * ((1 - y) * y ^ (-α)) < (1 - α) * Y * ((1 - x) * x ^ (-α)) :=
    mul_lt_mul_of_pos_left h5 hαY
  linarith

/-- **HM, p. 402**: "for each `k′ < (e^{z}kᵅ + (1 − δ)k)/a`, equation (7.17) has a unique solution
in `(0, 1)`". With `Y = e^{z}kᵅ > 0` and `b = (1 − δ)k − ak′`, the condition is `Y + b > 0`; the
solution has positive consumption. -/
theorem eq_7_17_unique {Y b α θ : ℝ} (hY : 0 < Y) (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hYb : 0 < Y + b) :
    ∃! L, L ∈ Set.Ioo (0 : ℝ) 1 ∧ θ * bmCons Y b α L = (1 - α) * (1 - L) * Y * L ^ (-α) ∧
      0 < bmCons Y b α L := by
  have hmono := bm_phi_strictMonoOn (b := b) hY hα0 hα1 hθ
  -- `Φ(1) > 0`
  have h1 : 0 < bmPhi Y b α θ 1 := by
    unfold bmPhi bmCons
    simp only [Real.one_rpow, mul_one, sub_self, mul_zero, zero_mul, sub_zero]
    positivity
  -- some `L₀ ∈ (0, 1)` has `Φ(L₀) < 0`
  have hB : ∃ L₀ ∈ Set.Ioo (0 : ℝ) 1, bmPhi Y b α θ L₀ < 0 := by
    have ht : Tendsto (fun L : ℝ => L ^ (-α)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith : -α < 0)
    set Mb := 2 * θ * (Y + |b|) / ((1 - α) * Y) + 1 with hMb
    have hev1 : ∀ᶠ L in 𝓝[>] (0 : ℝ), Mb < L ^ (-α) := ht.eventually_gt_atTop Mb
    have hev2 : ∀ᶠ L in 𝓝[>] (0 : ℝ), L ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨L, hL1, hL2⟩ := (hev1.and hev2).exists
    refine ⟨L, ⟨hL2.1, by linarith [hL2.2]⟩, ?_⟩
    unfold bmPhi bmCons
    have hLa : L ^ (1 - α) ≤ 1 := Real.rpow_le_one hL2.1.le (by linarith [hL2.2]) (by linarith)
    have hLa0 : 0 ≤ L ^ (1 - α) := Real.rpow_nonneg hL2.1.le _
    have hb : b ≤ |b| := le_abs_self b
    have hc0 : Y * L ^ (1 - α) + b ≤ Y + |b| := by
      nlinarith [mul_le_mul_of_nonneg_left hLa hY.le]
    have hc : θ * (Y * L ^ (1 - α) + b) ≤ θ * (Y + |b|) := mul_le_mul_of_nonneg_left hc0 hθ.le
    have hden : 0 < (1 - α) * Y := by nlinarith
    have hM : 2 * θ * (Y + |b|) < (1 - α) * Y * L ^ (-α) := by
      have : 2 * θ * (Y + |b|) / ((1 - α) * Y) < L ^ (-α) := by linarith
      have h' := (div_lt_iff₀ hden).1 this
      linarith
    have h12 : 1 / 2 < 1 - L := by linarith [hL2.2]
    have hpos : 0 < L ^ (-α) := Real.rpow_pos_of_pos hL2.1 _
    have e : (1 - α) * Y * L ^ (-α) * (1 / 2) < (1 - α) * Y * L ^ (-α) * (1 - L) :=
      mul_lt_mul_of_pos_left h12 (mul_pos hden hpos)
    linarith
  obtain ⟨L₀, hL₀, hneg⟩ := hB
  -- continuity of `Φ` on `[L₀, 1]` and the intermediate value theorem
  have hcont : ContinuousOn (bmPhi Y b α θ) (Set.Icc L₀ 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hL₀.1 hx.1
    unfold bmPhi bmCons
    refine ContinuousAt.continuousWithinAt ?_
    have c1 : ContinuousAt (fun L : ℝ => L ^ (1 - α)) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
    have c2 : ContinuousAt (fun L : ℝ => L ^ (-α)) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
    exact ((continuousAt_const.mul (continuousAt_const.mul c1 |>.add continuousAt_const)).sub
      (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul
        continuousAt_const).mul c2))
  obtain ⟨L, hL, hzero⟩ := intermediate_value_Icc hL₀.2.le hcont ⟨hneg.le, h1.le⟩
  have hL0 : 0 < L := lt_of_lt_of_le hL₀.1 hL.1
  have hLne : L ≠ 1 := by
    intro h; rw [h] at hzero; linarith
  have hLlt : L < 1 := lt_of_le_of_ne hL.2 hLne
  have hsol : θ * bmCons Y b α L = (1 - α) * (1 - L) * Y * L ^ (-α) := by
    unfold bmPhi at hzero; linarith
  have hcpos : 0 < bmCons Y b α L := by
    have : 0 < (1 - α) * (1 - L) * Y * L ^ (-α) := by
      have := Real.rpow_pos_of_pos hL0 (-α)
      have h1L : 0 < 1 - L := by linarith
      have h1α : 0 < 1 - α := by linarith
      positivity
    have h2 : 0 < θ * bmCons Y b α L := by rw [hsol]; exact this
    exact pos_of_mul_pos_right h2 hθ.le
  refine ⟨L, ⟨⟨hL0, hLlt⟩, hsol, hcpos⟩, fun L' hL' => ?_⟩
  have h0 : bmPhi Y b α θ L' = bmPhi Y b α θ L := by
    unfold bmPhi
    rw [hL'.2.1, hsol]
    ring
  exact hmono.injOn ⟨hL'.1.1, hL'.1.2.le⟩ ⟨hL0, hLlt.le⟩ h0

/-- HM, p. 402: the bound on `k′` is also necessary: if `k′ ≥ (e^{z}kᵅ + (1 − δ)k)/a`
(`Y + b ≤ 0`) then consumption `c(L)` is nonpositive for every `L ∈ (0, 1]`. -/
theorem eq_7_17_infeasible {Y b α : ℝ} (hY : 0 ≤ Y) (hα1 : α ≤ 1) (hYb : Y + b ≤ 0) {L : ℝ}
    (hL : L ∈ Set.Ioc (0 : ℝ) 1) : bmCons Y b α L ≤ 0 := by
  unfold bmCons
  have : L ^ (1 - α) ≤ 1 := Real.rpow_le_one hL.1.le hL.2 (by linarith)
  nlinarith

end HM.ValueFunctionIteration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems of Chapter 7 (HM, pp. 405–409): the analytic parts

* **Problem 7.1** (nonnegative investment), part 1: the Karush–Kuhn–Tucker conditions of the
  maximisation in (7.15) (`problem_7_1_kkt`), the envelope conditions in the binding and the
  slack case (`problem_7_1_envelope_binding`, `problem_7_1_envelope_slack`), the derivative of
  the expected continuation value for a Markov chain (`problem_7_1_W_deriv`), and the resulting
  Euler equation `u′(C) − μ = β∑ₗ p_{jl}[u′(C′ₗ)(Z_l f′(K′) + 1 − δ) − μ′ₗ(1 − δ)]`
  (`problem_7_1_euler`).
* **Problem 7.2** (stochastic growth), part 1: lifetime utility satisfies
  `U_t = u_t + βE_tU_{t+1}` by the law of iterated expectations (`problem_7_2_recursive`);
  part 2: scaling by `A_{t−1}^{η−1}` gives `u_t = ũ(c_t, L_t) + βa_t^{1−η}E_tu_{t+1}` for the
  utility without the constant `−1` (`problem_7_2_scaling`); with the printed `−1` the scaled
  recursion is false (`problem_7_2_printed_counterexample`).
* **Problem 7.3** (Erosa–Ventura): the firm's first-order conditions and Euler's theorem
  (`problem_7_3_firm_foc`, `problem_7_3_euler_theorem`); the steady state needs
  `1 + r = 1/β`, not the hint's `r = 1/β` (`problem_7_3_steady_rate`); the credit cost
  `γ(i) = γ₀(i/(1 − i))^θ` is zero at `0`, strictly increasing and unbounded, so the cutoff
  condition has a unique interior solution `0 < s < 1` (`problem_7_3_cutoff`); Leibniz's rule of
  footnote 13 for variable limits (`problem_7_3_leibniz`); and the goods market clears,
  `Y = G + δK + C` (`problem_7_3_walras`).

The computational parts (7.1.2–3, 7.2.3, 7.3.1–3) are listed in the source map.
-/

namespace HM.ValueFunctionIteration

open Filter Topology MeasureTheory

/-! ### Problem 7.1 -/

/-- **Problem 7.1, part 1** (HM, p. 405): the Karush–Kuhn–Tucker conditions. If `x*` maximises
`F` on `[lo, hi]` with `x* < hi` and `F′(x*) = −u′(C) + W′(x*)`, then there is `μ ≥ 0` with
`u′(C) − μ = W′(x*)` and `μ(x* − lo) = 0` (`lo = (1 − δ)K`, `W` the discounted expected
continuation value). -/
theorem problem_7_1_kkt {F : ℝ → ℝ} {lo hi x uC W' : ℝ} (hx : x ∈ Set.Ico lo hi)
    (hmax : ∀ y ∈ Set.Icc lo hi, F y ≤ F x) (hF : HasDerivAt F (-uC + W') x) :
    ∃ μ, 0 ≤ μ ∧ uC - μ = W' ∧ μ * (x - lo) = 0 := by
  -- the derivative is `≤ 0` at a maximiser that is not the right end point
  have hle : -uC + W' ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have ht := (hasDerivAt_iff_tendsto_slope.1 hF).mono_left
      (nhdsWithin_mono x (fun y (hy : x < y) => ne_of_gt hy))
    have hev : ∀ᶠ y in 𝓝[>] x, 0 < slope F x y ∧ y ∈ Set.Ioo x hi :=
      (ht.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsGT hx.2)
    obtain ⟨y, hy1, hy2⟩ := hev.exists
    rw [slope_def_field] at hy1
    have hyx : 0 < y - x := by linarith [hy2.1]
    have : F x < F y := by
      have := (div_pos_iff_of_pos_right hyx).1 hy1
      linarith
    linarith [hmax y ⟨by linarith [hx.1, hy2.1], hy2.2.le⟩]
  rcases eq_or_lt_of_le hx.1 with heq | hlt
  · -- binding constraint: `μ = u′(C) − W′ ≥ 0`
    exact ⟨uC - W', by linarith, by ring, by rw [← heq]; ring⟩
  · -- slack constraint: interior maximum, `F′(x*) = 0`, `μ = 0`
    have hloc : IsLocalMax F x := by
      have hmem : Set.Ioo lo hi ∈ 𝓝 x := Ioo_mem_nhds hlt hx.2
      filter_upwards [hmem] with y hy
      exact hmax y ⟨hy.1.le, hy.2.le⟩
    have h0 := hloc.hasDerivAt_eq_zero hF
    exact ⟨0, le_rfl, by linarith, by ring⟩

/-- A differentiable minorant touching a differentiable function has the same derivative. -/
theorem problem_7_1_touching {v φ : ℝ → ℝ} {K dv dφ : ℝ} (hv : HasDerivAt v dv K)
    (hφ : HasDerivAt φ dφ K) (hle : ∀ᶠ y in 𝓝 K, φ y ≤ v y) (heq : φ K = v K) : dv = dφ := by
  have hmin : IsLocalMin (fun y => v y - φ y) K := by
    filter_upwards [hle] with y hy
    linarith
  have := hmin.hasDerivAt_eq_zero (hv.sub hφ)
  linarith

/-- **Problem 7.1, part 1**, envelope condition when the constraint binds (`K′ = (1 − δ)K`):
`v′(K) = u′(C)(Zf′(K) + 1 − δ) − μ(1 − δ)` with `μ = u′(C) − W′(K′)`. Here `v` is any function
that is at least the value of every feasible choice and equals it at the optimum. -/
theorem problem_7_1_envelope_binding {u f W v : ℝ → ℝ} {Z δ K uC fK W' dv : ℝ}
    (hy : ∀ x, 0 ≤ Z * f x)
    (hv : ∀ x x', (1 - δ) * x ≤ x' → x' ≤ Z * f x + (1 - δ) * x →
      u (Z * f x + (1 - δ) * x - x') + W x' ≤ v x)
    (hvK : v K = u (Z * f K) + W ((1 - δ) * K))
    (hu : HasDerivAt u uC (Z * f K)) (hf : HasDerivAt f fK K)
    (hW : HasDerivAt W W' ((1 - δ) * K)) (hdv : HasDerivAt v dv K) :
    dv = uC * (Z * fK + (1 - δ)) - (uC - W') * (1 - δ) := by
  have hφ : HasDerivAt (fun x => u (Z * f x) + W ((1 - δ) * x))
      (uC * (Z * fK) + W' * (1 - δ)) K := by
    have h1 := hu.comp K (hf.const_mul Z)
    have h2 := hW.comp K ((hasDerivAt_id K).const_mul (1 - δ))
    simp only [mul_one] at h2
    exact h1.add h2
  have h := problem_7_1_touching hdv hφ (Eventually.of_forall fun x => by
      have := hv x ((1 - δ) * x) le_rfl (by linarith [hy x])
      simp only [add_sub_cancel_right] at this
      exact this) hvK.symm
  rw [h]
  ring

/-- **Problem 7.1, part 1**, envelope condition when the constraint is slack
(`(1 − δ)K < K′ < Zf(K) + (1 − δ)K`): `v′(K) = u′(C)(Zf′(K) + 1 − δ)`, i.e. `μ = 0`. -/
theorem problem_7_1_envelope_slack {u f W v : ℝ → ℝ} {Z δ K K' uC fK dv : ℝ}
    (hv : ∀ x x', (1 - δ) * x ≤ x' → x' ≤ Z * f x + (1 - δ) * x →
      u (Z * f x + (1 - δ) * x - x') + W x' ≤ v x)
    (hlo : (1 - δ) * K < K') (hhi : K' < Z * f K + (1 - δ) * K)
    (hvK : v K = u (Z * f K + (1 - δ) * K - K') + W K')
    (hu : HasDerivAt u uC (Z * f K + (1 - δ) * K - K')) (hf : HasDerivAt f fK K)
    (hdv : HasDerivAt v dv K) :
    dv = uC * (Z * fK + (1 - δ)) := by
  have hR : HasDerivAt (fun x => Z * f x + (1 - δ) * x - K') (Z * fK + (1 - δ)) K := by
    have := ((hf.const_mul Z).add ((hasDerivAt_id K).const_mul (1 - δ))).sub_const K'
    simpa using this
  have hφ : HasDerivAt (fun x => u (Z * f x + (1 - δ) * x - K') + W K')
      (uC * (Z * fK + (1 - δ))) K := (hu.comp K hR).add_const _
  -- `K′` stays feasible near `K`
  have hc1 : ContinuousAt (fun x => (1 - δ) * x) K := by fun_prop
  have hc2 : ContinuousAt (fun x => Z * f x + (1 - δ) * x) K :=
    ((hf.continuousAt.const_mul Z).add (continuousAt_id.const_mul (1 - δ)))
  have hev1 : ∀ᶠ x in 𝓝 K, (1 - δ) * x < K' := hc1.eventually (gt_mem_nhds hlo)
  have hev2 : ∀ᶠ x in 𝓝 K, K' < Z * f x + (1 - δ) * x := hc2.eventually (lt_mem_nhds hhi)
  exact problem_7_1_touching hdv hφ (by
    filter_upwards [hev1, hev2] with x h1 h2
    exact hv x K' h1.le h2.le) hvK.symm

/-- **Problem 7.1, part 1**: with a Markov chain, the discounted expected continuation value
`W(K′) = β∑ₗ p_{jl}v(K′, Z_l)` has derivative `β∑ₗ p_{jl}v_K(K′, Z_l)`. -/
theorem problem_7_1_W_deriv {m : ℕ} (v : Fin m → ℝ → ℝ) (dv : Fin m → ℝ) (p : Fin m → ℝ)
    (β K' : ℝ) (hv : ∀ l, HasDerivAt (v l) (dv l) K') :
    HasDerivAt (fun x => β * ∑ l, p l * v l x) (β * ∑ l, p l * dv l) K' := by
  have hs : HasDerivAt (fun x => ∑ l, p l * v l x) (∑ l, p l * dv l) K' := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (hv l).const_mul (p l))
    simpa using this
  exact hs.const_mul β

/-- **Problem 7.1, part 1**: the Euler equation of the model with nonnegative investment,
`u′(C) − μ = β∑ₗ p_{jl}[u′(C′ₗ)(Z_l f′(K′) + 1 − δ) − μ′ₗ(1 − δ)]`, from the first-order
condition `u′(C) − μ = β∑ₗ p_{jl}v_K(K′, Z_l)` and the envelope conditions of the next period. -/
theorem problem_7_1_euler {m : ℕ} {uC μ β δ fK' : ℝ} {p uC' μ' Z dvK : Fin m → ℝ}
    (hfoc : uC - μ = β * ∑ l, p l * dvK l)
    (henv : ∀ l, dvK l = uC' l * (Z l * fK' + (1 - δ)) - μ' l * (1 - δ)) :
    uC - μ = β * ∑ l, p l * (uC' l * (Z l * fK' + (1 - δ)) - μ' l * (1 - δ)) := by
  rw [hfoc]
  simp only [henv]

/-! ### Problem 7.2 -/

/-- **Problem 7.2, part 1** (HM, p. 405): lifetime utility `U_t = E_t∑ₛ βˢu_{t+s}` satisfies
`U_t = u_t + βE_tU_{t+1}` (almost surely), by the law of iterated expectations
`E_tE_{t+1} = E_t`. Period utilities are bounded and adapted to the filtration `ℱ`. -/
theorem problem_7_2_recursive {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ : ℕ → MeasurableSpace Ω) (hle : ∀ t, ℱ t ≤ m0)
    (hmono : ∀ t, ℱ t ≤ ℱ (t + 1)) (u : ℕ → Ω → ℝ)
    (hu : ∀ t, StronglyMeasurable[ℱ t] (u t)) {B β : ℝ} (hB : ∀ t ω, |u t ω| ≤ B)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    μ[fun ω => ∑' s, β ^ s * u (t + s) ω | ℱ t] =ᵐ[μ]
      u t + β • μ[μ[fun ω => ∑' s, β ^ s * u (t + 1 + s) ω | ℱ (t + 1)] | ℱ t] := by
  set S : ℕ → Ω → ℝ := fun t ω => ∑' s, β ^ s * u (t + s) ω with hS
  have hsum : ∀ t ω, Summable fun s => β ^ s * u (t + s) ω := by
    intro t ω
    refine Summable.of_norm_bounded (g := fun s => β ^ s * B)
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right B) fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 s)]
    exact mul_le_mul_of_nonneg_left (hB _ _) (pow_nonneg hβ0 s)
  -- `S_t = u_t + βS_{t+1}`
  have hrec : ∀ t, S t = u t + β • S (t + 1) := by
    intro t
    funext ω
    simp only [hS, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [(hsum t ω).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, add_zero, pow_succ]
    rw [← tsum_mul_left]
    congr 1
    refine tsum_congr fun s => ?_
    rw [show t + (s + 1) = t + 1 + s by ring]
    ring
  -- measurability and integrability of `S_t`
  have hmeas : ∀ t, StronglyMeasurable[m0] (S t) := by
    intro t
    have hlim : Tendsto (fun N : ℕ => fun ω => ∑ s ∈ Finset.range N, β ^ s * u (t + s) ω)
        atTop (𝓝 (S t)) :=
      tendsto_pi_nhds.2 fun ω => (hsum t ω).hasSum.tendsto_sum_nat
    refine stronglyMeasurable_of_tendsto _ (fun N => ?_) hlim
    refine Finset.stronglyMeasurable_fun_sum _ fun s _ => ?_
    exact ((hu (t + s)).mono (hle _)).const_mul _
  have hbound : ∀ t ω, ‖S t ω‖ ≤ B / (1 - β) := by
    intro t ω
    rw [Real.norm_eq_abs]
    have hg := (summable_geometric_of_lt_one hβ0 hβ1).mul_right B
    have hgeo : ∑' s : ℕ, β ^ s * B = B / (1 - β) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]; ring
    have hup : S t ω ≤ ∑' s : ℕ, β ^ s * B :=
      Summable.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (le_of_abs_le (hB _ _))
        (pow_nonneg hβ0 s)) (hsum t ω) hg
    have hlo : ∑' s : ℕ, β ^ s * (-B) ≤ S t ω :=
      Summable.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hB _ _))
        (pow_nonneg hβ0 s)) ((summable_geometric_of_lt_one hβ0 hβ1).mul_right (-B)) (hsum t ω)
    have hgeo' : ∑' s : ℕ, β ^ s * (-B) = -(B / (1 - β)) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]; ring
    rw [abs_le]
    constructor <;> linarith
  have hint : ∀ t, Integrable (S t) μ := fun t =>
    Integrable.mono' (integrable_const (B / (1 - β))) (hmeas t).aestronglyMeasurable
      (Eventually.of_forall (hbound t))
  have huint : ∀ t, Integrable (u t) μ := fun t =>
    Integrable.mono' (integrable_const B) ((hu t).mono (hle t)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB t ω)
  -- the three steps
  have h1 : μ[S t | ℱ t] =ᵐ[μ] μ[u t | ℱ t] + μ[β • S (t + 1) | ℱ t] := by
    rw [hrec t]
    exact condExp_add (huint t) ((hint (t + 1)).smul β) _
  have h2 : μ[u t | ℱ t] = u t := condExp_of_stronglyMeasurable (hle t) (hu t) (huint t)
  have h3 : μ[β • S (t + 1) | ℱ t] =ᵐ[μ] β • μ[S (t + 1) | ℱ t] := condExp_smul _ _ _
  have h4 : μ[μ[S (t + 1) | ℱ (t + 1)] | ℱ t] =ᵐ[μ] μ[S (t + 1) | ℱ t] :=
    condExp_condExp_of_le (hmono t) (hle (t + 1))
  have hS1 : (fun ω => ∑' s, β ^ s * u (t + 1 + s) ω) = S (t + 1) := rfl
  rw [hS1]
  filter_upwards [h1, h3, h4] with ω e1 e3 e4
  rw [e1, Pi.add_apply, h2, e3, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, e4]

/-- The period utility without the constant: `ũ(C, L) = C^{1−η}(1 − L)^{θ(1−η)}/(1 − η)`. -/
noncomputable def utilNoConst (θ η C L : ℝ) : ℝ := C ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η)

/-- **Problem 7.2, part 2** (HM, p. 406), corrected: with the utility `ũ` (no constant),
`U_t = ũ(C_t, L_t) + βE_tU_{t+1}` and `E_tU_{t+1} = A_t^{1−η}E_tu_{t+1}` (pulling out the known
`A_t`), the scaled utility `u_t = U_tA_{t−1}^{η−1}` satisfies
`u_t = ũ(c_t, L_t) + βa_t^{1−η}E_tu_{t+1}`, with `c_t = C_t/A_{t−1}`, `a_t = A_t/A_{t−1}`. -/
theorem problem_7_2_scaling {θ η β A₀ a c L U EU Eu : ℝ} (hA₀ : 0 < A₀) (ha : 0 < a)
    (hc : 0 ≤ c) (hU : U = utilNoConst θ η (c * A₀) L + β * EU)
    (hEU : EU = (a * A₀) ^ (1 - η) * Eu) :
    U * A₀ ^ (η - 1) = utilNoConst θ η c L + β * a ^ (1 - η) * Eu := by
  have hA : A₀ ^ (1 - η) * A₀ ^ (η - 1) = 1 := by
    rw [← Real.rpow_add hA₀]; simp
  rw [hU, hEU, Real.mul_rpow ha.le hA₀.le]
  unfold utilNoConst
  rw [Real.mul_rpow hc hA₀.le]
  have e1 : c ^ (1 - η) * A₀ ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η) * A₀ ^ (η - 1) =
      c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η) * (A₀ ^ (1 - η) * A₀ ^ (η - 1)) := by
    ring
  have e2 : β * (a ^ (1 - η) * A₀ ^ (1 - η) * Eu) * A₀ ^ (η - 1) =
      β * a ^ (1 - η) * Eu * (A₀ ^ (1 - η) * A₀ ^ (η - 1)) := by ring
  rw [add_mul, e1, e2, hA, mul_one, mul_one]

/-- **Problem 7.2, part 2** (HM, p. 406): the printed scaled recursion, with the utility
`(C^{1−η}(1 − L)^{θ(1−η)} − 1)/(1 − η)`, is false: for `η = 2`, `L = 0`, `A_{t−1} = 2`,
`c_t = 1` and no future (`E_tU_{t+1} = E_tu_{t+1} = 0`), `U_tA_{t−1}^{η−1} = 1` but the printed
right side is `0`. -/
theorem problem_7_2_printed_counterexample :
    let uc : ℝ → ℝ := fun C => (C ^ (1 - (2 : ℝ)) * (1 - 0) ^ (0 * (1 - (2 : ℝ))) - 1) / (1 - 2)
    uc (1 * 2) * 2 ^ ((2 : ℝ) - 1) = 1 ∧ uc 1 = 0 := by
  intro uc
  simp only [uc]
  norm_num

/-! ### Problem 7.3 -/

/-- **Problem 7.3** (HM, p. 408): the firm's first-order conditions. The marginal products of
`Y = Kᵅ(L_y)^{1−α}` are `αK^{α−1}L_y^{1−α} = r + δ` and `(1 − α)KᵅL_y^{−α} = w`. -/
theorem problem_7_3_firm_foc {α K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun x => x ^ α * L ^ (1 - α)) (α * K ^ (α - 1) * L ^ (1 - α)) K ∧
      HasDerivAt (fun y => K ^ α * y ^ (1 - α)) ((1 - α) * K ^ α * L ^ (-α)) L := by
  refine ⟨?_, ?_⟩
  · exact (Real.hasDerivAt_rpow_const (Or.inl hK.ne')).mul_const _
  · have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul (K ^ α)
    have e : 1 - α - 1 = -α := by ring
    rw [e] at h
    convert h using 1
    ring

/-- **Problem 7.3**: Euler's theorem for the Cobb–Douglas technology, `Y = wL_y + (r + δ)K`. -/
theorem problem_7_3_euler_theorem {α K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    K ^ α * L ^ (1 - α) =
      (1 - α) * K ^ α * L ^ (-α) * L + α * K ^ (α - 1) * L ^ (1 - α) * K := by
  have e1 : L ^ (-α) * L = L ^ (1 - α) := by
    rw [show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add_one hL.ne']
  have e2 : K ^ (α - 1) * K = K ^ α := by
    rw [← Real.rpow_add_one hK.ne']; simp
  calc K ^ α * L ^ (1 - α)
        = (1 - α) * K ^ α * (L ^ (-α) * L) + α * L ^ (1 - α) * (K ^ (α - 1) * K) := by
          rw [e1, e2]; ring
    _ = _ := by ring

/-- **Problem 7.3** (HM, p. 408, hint 1): with a constant marginal utility of wealth
`λ = β(1 + r)λ`, the steady-state interest rate satisfies `1 + r = 1/β`; the hint's
"`r = 1/β`" cannot hold, since then `β(1 + r) = 1 + β > 1`. -/
theorem problem_7_3_steady_rate {β r lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (h : lam = β * (1 + r) * lam) : 1 + r = 1 / β ∧ r ≠ 1 / β := by
  have h1 : β * (1 + r) = 1 := by
    have : lam * (β * (1 + r)) = lam * 1 := by linarith
    exact mul_left_cancel₀ hlam.ne' this
  refine ⟨by field_simp; linarith, fun hr => ?_⟩
  rw [hr] at h1
  field_simp at h1
  linarith

/-- The credit cost of good `i`: `γ(i) = γ₀(i/(1 − i))^θ`. -/
noncomputable def creditCost (γ₀ θ i : ℝ) : ℝ := γ₀ * (i / (1 - i)) ^ θ

/-- **Problem 7.3** (HM, p. 407): "credit costs go to zero for `i → 0`" and "to infinity for
`i → 1`", and they increase in between; hence for every positive cost of cash `R` the cutoff
condition `wγ(s) = R` has exactly one solution, and it is interior: `0 < s < 1`. -/
theorem problem_7_3_cutoff {γ₀ θ w R : ℝ} (hγ : 0 < γ₀) (hθ : 0 < θ) (hw : 0 < w) (hR : 0 < R) :
    creditCost γ₀ θ 0 = 0 ∧ StrictMonoOn (creditCost γ₀ θ) (Set.Ico 0 1) ∧
      Tendsto (creditCost γ₀ θ) (𝓝[<] 1) atTop ∧
      ∃! s, s ∈ Set.Ioo (0 : ℝ) 1 ∧ w * creditCost γ₀ θ s = R := by
  have hzero : creditCost γ₀ θ 0 = 0 := by
    simp [creditCost, Real.zero_rpow hθ.ne']
  have hmono : StrictMonoOn (creditCost γ₀ θ) (Set.Ico 0 1) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ico] at hx hy
    unfold creditCost
    apply mul_lt_mul_of_pos_left _ hγ
    apply Real.rpow_lt_rpow (div_nonneg hx.1 (by linarith)) _ hθ
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hratio : Tendsto (fun i : ℝ => i / (1 - i)) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun i : ℝ => 1 - i) (𝓝[<] 1) (𝓝[>] 0) := by
      have hc : Tendsto (fun i : ℝ => 1 - i) (𝓝[<] 1) (𝓝 0) := by
        have : Tendsto (fun i : ℝ => 1 - i) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      exact tendsto_nhdsWithin_iff.2 ⟨hc, by
        filter_upwards [self_mem_nhdsWithin] with i hi
        simp only [Set.mem_Iio] at hi
        simp only [Set.mem_Ioi]; linarith⟩
    have h2 : Tendsto (fun i : ℝ => i) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto 1)
    exact h2.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h1) |>.congr fun i => by
      simp [div_eq_mul_inv]
  have hlim : Tendsto (creditCost γ₀ θ) (𝓝[<] 1) atTop :=
    ((tendsto_rpow_atTop hθ).comp hratio).const_mul_atTop hγ
  refine ⟨hzero, hmono, hlim, ?_⟩
  -- existence by the intermediate value theorem on `[0, s₁]`
  obtain ⟨s₁, hs₁, hbig⟩ : ∃ s₁ ∈ Set.Ioo (0 : ℝ) 1, R / w < creditCost γ₀ θ s₁ := by
    have hev := (hlim.eventually_gt_atTop (R / w)).and (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    exact ⟨s, hs2, hs1⟩
  have hcont : ContinuousOn (creditCost γ₀ θ) (Set.Icc 0 s₁) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hs₁.2
    unfold creditCost
    refine ContinuousAt.continuousWithinAt ?_
    have hd : ContinuousAt (fun i : ℝ => i / (1 - i)) x :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith)
    exact continuousAt_const.mul (hd.rpow_const (Or.inr hθ.le))
  obtain ⟨s, hs, hval⟩ := intermediate_value_Icc hs₁.1.le hcont
    ⟨by rw [hzero]; positivity, hbig.le⟩
  have hs0 : s ≠ 0 := by
    intro h; rw [h, hzero] at hval; exact (div_pos hR hw).ne' hval.symm
  have hsol : w * creditCost γ₀ θ s = R := by rw [hval]; field_simp
  refine ⟨s, ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_lt hs.2 hs₁.2⟩, hsol⟩,
    fun s' hs' => ?_⟩
  have e : creditCost γ₀ θ s' = creditCost γ₀ θ s := by
    have := hs'.2.trans hsol.symm
    exact mul_left_cancel₀ hw.ne' this
  exact hmono.injOn ⟨hs'.1.1.le, hs'.1.2⟩ ⟨hs.1, lt_of_le_of_lt hs.2 hs₁.2⟩ e

/-- **Problem 7.3, footnote 13** (HM, p. 408): Leibniz's rule for variable limits,
`d/dx ∫_{a(x)}^{b(x)} f = f(b(x))b′(x) − f(a(x))a′(x)`, for continuous `f`. (The term with an
`x`-dependent integrand is not formalised.) -/
theorem problem_7_3_leibniz {f a b : ℝ → ℝ} {a' b' x : ℝ} (hf : Continuous f)
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun y => ∫ t in a y..b y, f t) (f (b x) * b' - f (a x) * a') x := by
  have hF : ∀ c, HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, f t) (f c) c := fun c =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have e : (fun y => ∫ t in a y..b y, f t) =
      fun y => (∫ t in (0 : ℝ)..b y, f t) - ∫ t in (0 : ℝ)..a y, f t := by
    funext y
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  rw [e]
  have h1 := (hF (b x)).comp x hb
  have h2 := (hF (a x)).comp x ha
  convert h1.sub h2 using 1
  funext y
  rfl

/-- **Problem 7.3** (HM, p. 408): the goods market clears. With the steady-state budget
`c + wL_f + k + (1 + π)m = (1 + r)k + w + m` (the credit cost `w∫₀ˢγ` paid as the labour
`L_f` of the intermediaries), output `Y = wL_y + (r + δ)K`, `L_y + L_f = 1`, `G = πM` and
`M = m`, `K = k`, `C = c`: `Y = G + δK + C`. -/
theorem problem_7_3_walras {c w Lf Ly k m infl r δ Y G K M C : ℝ}
    (hbudget : c + w * Lf + k + (1 + infl) * m = (1 + r) * k + w + m)
    (hY : Y = w * Ly + (r + δ) * K) (hL : Ly + Lf = 1) (hG : G = infl * M) (hM : M = m)
    (hK : K = k) (hC : C = c) : Y = G + δ * K + C := by
  subst hM hK hC
  rw [hY, hG]
  have : Ly = 1 - Lf := by linarith
  rw [this]
  linarith

end HM.ValueFunctionIteration

set_option linter.style.longLine false
#print axioms HM.ValueFunctionIteration.grids_curse_of_dimensionality
#print axioms HM.ValueFunctionIteration.unevenGrid
#print axioms HM.ValueFunctionIteration.grids_uneven_first
#print axioms HM.ValueFunctionIteration.grids_uneven_last
#print axioms HM.ValueFunctionIteration.grids_uneven_strictMono
#print axioms HM.ValueFunctionIteration.grids_uneven_spacing
#print axioms HM.ValueFunctionIteration.logGrid
#print axioms HM.ValueFunctionIteration.grids_log_last
#print axioms HM.ValueFunctionIteration.grids_log_spacing
#print axioms HM.ValueFunctionIteration.ramseyMDP
#print axioms HM.ValueFunctionIteration.grids_mem_Γ
#print axioms HM.ValueFunctionIteration.grids_B_apply
#print axioms HM.ValueFunctionIteration.grids_T_apply
#print axioms HM.ValueFunctionIteration.grids_bellman
#print axioms HM.ValueFunctionIteration.grids_contraction
#print axioms HM.ValueFunctionIteration.grids_vfi_converges
#print axioms HM.ValueFunctionIteration.grids_vfi_linear_rate
#print axioms HM.ValueFunctionIteration.grids_vfi_geometric
#print axioms HM.ValueFunctionIteration.grids_T_zero
#print axioms HM.ValueFunctionIteration.grids_initial_zero_continuation
#print axioms HM.ValueFunctionIteration.grids_stationary_value
#print axioms HM.ValueFunctionIteration.grids_stationary_value_tsum
#print axioms HM.ValueFunctionIteration.stopping_rule_aposteriori
#print axioms HM.ValueFunctionIteration.stopping_rule_value
#print axioms HM.ValueFunctionIteration.stopping_rule_next
#print axioms HM.ValueFunctionIteration.stopping_rule_greedy_loss
#print axioms HM.ValueFunctionIteration.stopping_rule_policy
#print axioms HM.ValueFunctionIteration.stoppingExample
#print axioms HM.ValueFunctionIteration.stopping_rule_policy_counterexample
#print axioms HM.ValueFunctionIteration.gridsearch_four_point
#print axioms HM.ValueFunctionIteration.gridsearch_monotone_argmax
#print axioms HM.ValueFunctionIteration.gridsearch_search_restriction
#print axioms HM.ValueFunctionIteration.IsConcaveSeq
#print axioms HM.ValueFunctionIteration.HasPeak
#print axioms HM.ValueFunctionIteration.gridsearch_peak_increasing
#print axioms HM.ValueFunctionIteration.gridsearch_peak_decreasing
#print axioms HM.ValueFunctionIteration.gridsearch_peak_max
#print axioms HM.ValueFunctionIteration.gridsearch_concave_hasPeak
#print axioms HM.ValueFunctionIteration.gridsearch_phi_concave
#print axioms HM.ValueFunctionIteration.gridsearch_bracket_right
#print axioms HM.ValueFunctionIteration.gridsearch_bracket_left
#print axioms HM.ValueFunctionIteration.gridsearch_bracket
#print axioms HM.ValueFunctionIteration.gridsearch_bracket_strict
#print axioms HM.ValueFunctionIteration.linInterp
#print axioms HM.ValueFunctionIteration.gridsearch_linInterp_left
#print axioms HM.ValueFunctionIteration.gridsearch_linInterp_right
#print axioms HM.ValueFunctionIteration.gridsearch_linInterp_continuous
#print axioms HM.ValueFunctionIteration.gridsearch_linInterp_convex
#print axioms HM.ValueFunctionIteration.gridsearch_linInterp_nonexpansive
#print axioms HM.ValueFunctionIteration.bsStep
#print axioms HM.ValueFunctionIteration.bsStep_cases
#print axioms HM.ValueFunctionIteration.bsStep_gap
#print axioms HM.ValueFunctionIteration.bsStep_peak
#print axioms HM.ValueFunctionIteration.best3
#print axioms HM.ValueFunctionIteration.best3_spec
#print axioms HM.ValueFunctionIteration.bestOf
#print axioms HM.ValueFunctionIteration.bestOf_spec
#print axioms HM.ValueFunctionIteration.bsSearch
#print axioms HM.ValueFunctionIteration.bsSteps
#print axioms HM.ValueFunctionIteration.bsSearch_spec
#print axioms HM.ValueFunctionIteration.algorithm_7_2_1_correct
#print axioms HM.ValueFunctionIteration.bsSteps_le
#print axioms HM.ValueFunctionIteration.bsSteps_ge
#print axioms HM.ValueFunctionIteration.bsSteps_printed
#print axioms HM.ValueFunctionIteration.algorithm_7_2_1_printed_correct
#print axioms HM.ValueFunctionIteration.algorithm_7_2_1_printed_loops_two
#print axioms HM.ValueFunctionIteration.algorithm_7_2_1_printed_loops_three
#print axioms HM.ValueFunctionIteration.algorithm_7_2_1_printed_loops_three_concave
#print axioms HM.ValueFunctionIteration.algorithm_7_2_1_kremer_counterexample
#print axioms HM.ValueFunctionIteration.algorithm_7_2_1_log_bound
#print axioms HM.ValueFunctionIteration.algorithm_7_2_1_thousand
#print axioms HM.ValueFunctionIteration.policyQ
#print axioms HM.ValueFunctionIteration.pi_policyQ_isMarkov
#print axioms HM.ValueFunctionIteration.pi_policyQ_mulVec
#print axioms HM.ValueFunctionIteration.pi_isUnit
#print axioms HM.ValueFunctionIteration.eq_7_3
#print axioms HM.ValueFunctionIteration.pi_printed_v1_counterexample
#print axioms HM.ValueFunctionIteration.pi_row_nonzero
#print axioms HM.ValueFunctionIteration.pi_nonzeros
#print axioms HM.ValueFunctionIteration.pi_nonzeros_le
#print axioms HM.ValueFunctionIteration.pi_nonzeros_eq
#print axioms HM.ValueFunctionIteration.pi_memory_figures
#print axioms HM.ValueFunctionIteration.pi_improvement
#print axioms HM.ValueFunctionIteration.pi_stops_optimal
#print axioms HM.ValueFunctionIteration.pi_newton
#print axioms HM.ValueFunctionIteration.toFiniteMDP
#print axioms HM.ValueFunctionIteration.pi_vstar_eq
#print axioms HM.ValueFunctionIteration.pi_terminates
#print axioms HM.ValueFunctionIteration.mpiInner
#print axioms HM.ValueFunctionIteration.eq_7_4
#print axioms HM.ValueFunctionIteration.mpi_rate_settled
#print axioms HM.ValueFunctionIteration.mpiExample
#print axioms HM.ValueFunctionIteration.mpi_rate_counterexample
#print axioms HM.ValueFunctionIteration.stochMDP
#print axioms HM.ValueFunctionIteration.stoch_B_apply
#print axioms HM.ValueFunctionIteration.eq_7_7
#print axioms HM.ValueFunctionIteration.eq_7_9
#print axioms HM.ValueFunctionIteration.algorithm_7_3_1_stop
#print axioms HM.ValueFunctionIteration.stoch_growth_feasible_nonempty
#print axioms HM.ValueFunctionIteration.employmentP
#print axioms HM.ValueFunctionIteration.stoch_employment_isMarkov_iff
#print axioms HM.ValueFunctionIteration.stoch_employment_unique
#print axioms HM.ValueFunctionIteration.stoch_gh_grid_condition
#print axioms HM.ValueFunctionIteration.stoch_gh_width_printed
#print axioms HM.ValueFunctionIteration.ghMu
#print axioms HM.ValueFunctionIteration.stoch_gh_mu
#print axioms HM.ValueFunctionIteration.stoch_gh_mu_sq
#print axioms HM.ValueFunctionIteration.stoch_gh_mu_strictMonoOn
#print axioms HM.ValueFunctionIteration.stoch_gh_mu_value
#print axioms HM.ValueFunctionIteration.stoch_gh_mu_printed_value
#print axioms HM.ValueFunctionIteration.eq_7_10_unique
#print axioms HM.ValueFunctionIteration.eq_7_10_monotone
#print axioms HM.ValueFunctionIteration.steadyK
#print axioms HM.ValueFunctionIteration.stoch_steadyK_spec
#print axioms HM.ValueFunctionIteration.stoch_steadyK_unique
#print axioms HM.ValueFunctionIteration.stoch_steadyK_strictMono
#print axioms HM.ValueFunctionIteration.eq_V0
#print axioms HM.ValueFunctionIteration.V0_printed_counterexample
#print axioms HM.ValueFunctionIteration.stochQ
#print axioms HM.ValueFunctionIteration.stoch_Q_eq_Pσ
#print axioms HM.ValueFunctionIteration.stoch_Q_isMarkov
#print axioms HM.ValueFunctionIteration.stoch_vec_eq
#print axioms HM.ValueFunctionIteration.stoch_vec_index
#print axioms HM.ValueFunctionIteration.eq_7_12
#print axioms HM.ValueFunctionIteration.interpStep
#print axioms HM.ValueFunctionIteration.interpKernel
#print axioms HM.ValueFunctionIteration.stoch_interpKernel_isMarkov
#print axioms HM.ValueFunctionIteration.eq_7_13_contraction
#print axioms HM.ValueFunctionIteration.eq_7_13_converges
#print axioms HM.ValueFunctionIteration.stoch_kronecker_isMarkov
#print axioms HM.ValueFunctionIteration.table_7_3_mpi_factors
#print axioms HM.ValueFunctionIteration.table_7_4_cubic_factor
#print axioms HM.ValueFunctionIteration.IsLPFeasible
#print axioms HM.ValueFunctionIteration.lp_feasible_iff
#print axioms HM.ValueFunctionIteration.lp_vstar_feasible
#print axioms HM.ValueFunctionIteration.lp_feasible_ge_vstar
#print axioms HM.ValueFunctionIteration.lp_vstar_unique_min
#print axioms HM.ValueFunctionIteration.lpA
#print axioms HM.ValueFunctionIteration.lp_A_entries
#print axioms HM.ValueFunctionIteration.vecCM
#print axioms HM.ValueFunctionIteration.eq_7_14_A
#print axioms HM.ValueFunctionIteration.eq_7_14_feasible_iff
#print axioms HM.ValueFunctionIteration.lp_row_index
#print axioms HM.ValueFunctionIteration.eq_7_14_solution
#print axioms HM.ValueFunctionIteration.lp_spline_variables
#print axioms HM.ValueFunctionIteration.lp_spline_continuity_iff
#print axioms HM.ValueFunctionIteration.lp_spline_printed_forces_equal
#print axioms HM.ValueFunctionIteration.lp_spline_printed_counterexample
#print axioms HM.ValueFunctionIteration.irr_feasible_set
#print axioms HM.ValueFunctionIteration.irr_search_start
#print axioms HM.ValueFunctionIteration.cappedC
#print axioms HM.ValueFunctionIteration.irr_cappedC_eq_min
#print axioms HM.ValueFunctionIteration.irr_capped_eq_on_feasible
#print axioms HM.ValueFunctionIteration.irr_capped_correct
#print axioms HM.ValueFunctionIteration.irr_capped_counterexample
#print axioms HM.ValueFunctionIteration.irr_capped_zero_value
#print axioms HM.ValueFunctionIteration.bm_utility_scaling
#print axioms HM.ValueFunctionIteration.bm_discount
#print axioms HM.ValueFunctionIteration.bm_resource
#print axioms HM.ValueFunctionIteration.bmCons
#print axioms HM.ValueFunctionIteration.bm_hasDerivAt
#print axioms HM.ValueFunctionIteration.eq_7_17
#print axioms HM.ValueFunctionIteration.bmPhi
#print axioms HM.ValueFunctionIteration.bm_phi_strictMonoOn
#print axioms HM.ValueFunctionIteration.eq_7_17_unique
#print axioms HM.ValueFunctionIteration.eq_7_17_infeasible
#print axioms HM.ValueFunctionIteration.problem_7_1_kkt
#print axioms HM.ValueFunctionIteration.problem_7_1_touching
#print axioms HM.ValueFunctionIteration.problem_7_1_envelope_binding
#print axioms HM.ValueFunctionIteration.problem_7_1_envelope_slack
#print axioms HM.ValueFunctionIteration.problem_7_1_W_deriv
#print axioms HM.ValueFunctionIteration.problem_7_1_euler
#print axioms HM.ValueFunctionIteration.problem_7_2_recursive
#print axioms HM.ValueFunctionIteration.utilNoConst
#print axioms HM.ValueFunctionIteration.problem_7_2_scaling
#print axioms HM.ValueFunctionIteration.problem_7_2_printed_counterexample
#print axioms HM.ValueFunctionIteration.problem_7_3_firm_foc
#print axioms HM.ValueFunctionIteration.problem_7_3_euler_theorem
#print axioms HM.ValueFunctionIteration.problem_7_3_steady_rate
#print axioms HM.ValueFunctionIteration.creditCost
#print axioms HM.ValueFunctionIteration.problem_7_3_cutoff
#print axioms HM.ValueFunctionIteration.problem_7_3_leibniz
#print axioms HM.ValueFunctionIteration.problem_7_3_walras
