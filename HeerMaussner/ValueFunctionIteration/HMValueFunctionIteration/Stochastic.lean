/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMValueFunctionIteration.StoppingRule
import HMValueFunctionIteration.PolicyIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic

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
