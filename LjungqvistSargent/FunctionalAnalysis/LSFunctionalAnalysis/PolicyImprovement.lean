/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFunctionalAnalysis.Blackwell
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The policy improvement algorithm

LS, Appendix A.2.1, pp. 1380–1382: the operators `T_μ`, their fixed points `v_μ`, Theorem A.2.1
and the two-step policy improvement (Howard) algorithm.

**Abstract form.** A `PolicySystem` is a family of operators `T_σ` on `X →ᵇ ℝ`, indexed by
policies `σ`, together with an operator `T`. Each `T_σ` is monotone and discounts with a common
`β < 1`. Also `T_σ v ≤ Tv` for every `σ`, and every `v` has a greedy policy `σ` with
`T_σ v = Tv`. This covers the deterministic problem of the text and also stochastic problems and
finite Markov chains, which later chapters need.
* `Tσ_contraction`, `T_contraction`: each `T_σ` and `T` is a contraction (Blackwell).
* `value σ` (`v_σ`): the fixed point of `T_σ`, the limit of `T_σᵏ v₀`; `vstar`: the fixed
  point of `T`.
* `theorem_A_2_1`: if `T_μ̄ v_μ = T v_μ`, then `v_μ̄ ≥ v_μ`; and `v_μ̄ = v_μ` forces the Bellman
  equation `T v_μ = v_μ`.
* `theorem_A_2_1_strict`: if `μ` is not optimal, then `v_μ̄(x) > v_μ(x)` for some `x`.
* `value_le_vstar`, `isOptimal_iff`, `exists_optimal`: `v* ≥ v_σ` for every `σ`, a policy is
  optimal iff `v_σ = v*`, and an optimal policy exists.
* `policyIteration_ge_iterate`, `policyIteration_tendsto`: the algorithm from any `μ₀`
  satisfies `Tᵏ v_{μ₀} ≤ v_{μₖ} ≤ v*`, so `d_∞(v_{μₖ}, v*) ≤ βᵏ d_∞(v_{μ₀}, v*)` and
  `v_{μₖ} → v*`.

**The deterministic problem** (`detSystem`): the state space `X` is discrete, control sets
`U(x)` are finite and nonempty, the return `r` is bounded, and `x′ = g(x, u)`. Here
`T_μ v(x) = r(x, μ(x)) + βv(g(x, μ(x)))` and `Tv(x) = max_{u ∈ U(x)} [r(x, u) + βv(g(x, u))]`.
* `detValue_eq_tsum`: `v_μ(x) = ∑ₜ βᵗ r(xₜ, μ(xₜ))` along `x_{t+1} = g(xₜ, μ(xₜ))`, the value
  of following `μ` forever.

**Correction.** The book says that, for a fixed `μ`, `T_μ` maps bounded continuous functions
into bounded continuous functions. This needs `μ` to be continuous, and a policy attaining
`T(v)` need not be. `lsfa_policyOp_discontinuous` gives a continuous problem, a policy attaining
`T(0)` at every state, and a bounded continuous `w` with `T_μ w` discontinuous. This is why the
abstract form uses `X →ᵇ ℝ` and the deterministic form uses a discrete `X`.
-/

open Filter Topology BoundedContinuousFunction

namespace LS.FunctionalAnalysis

/-- LS, §A.2.1, p. 1381: a family of policy operators `T_σ` and the Bellman operator `T` on
`X →ᵇ ℝ`. -/
structure PolicySystem (X P : Type*) [TopologicalSpace X] where
  /-- The operator `T_σ` of a policy `σ`. -/
  Tσ : P → (X →ᵇ ℝ) → (X →ᵇ ℝ)
  /-- The Bellman operator `T`. -/
  T : (X →ᵇ ℝ) → (X →ᵇ ℝ)
  /-- The discount factor. -/
  β : ℝ
  β_nonneg : 0 ≤ β
  β_lt_one : β < 1
  mono : ∀ σ v w, v ≤ w → Tσ σ v ≤ Tσ σ w
  disc : ∀ σ v (c : ℝ), 0 < c → Tσ σ (v + const X c) ≤ Tσ σ v + const X (β * c)
  le_T : ∀ σ v, Tσ σ v ≤ T v
  greedy : ∀ v, ∃ σ, Tσ σ v = T v

namespace PolicySystem

variable {X P : Type*} [TopologicalSpace X] (S : PolicySystem X P)

/-- `T` is monotone. -/
theorem T_mono {v w : X →ᵇ ℝ} (h : v ≤ w) : S.T v ≤ S.T w := by
  obtain ⟨σ, hσ⟩ := S.greedy v
  rw [← hσ]
  exact (S.mono σ v w h).trans (S.le_T σ w)

/-- `T` discounts. -/
theorem T_disc (v : X →ᵇ ℝ) (c : ℝ) (hc : 0 < c) :
    S.T (v + const X c) ≤ S.T v + const X (S.β * c) := by
  obtain ⟨σ, hσ⟩ := S.greedy (v + const X c)
  rw [← hσ]
  refine (S.disc σ v c hc).trans fun x => ?_
  have : (S.Tσ σ v) x ≤ (S.T v) x := S.le_T σ v x
  change (S.Tσ σ v) x + S.β * c ≤ (S.T v) x + S.β * c
  linarith

/-- LS, p. 1381: each `T_σ` is a contraction (Blackwell's conditions). -/
theorem Tσ_contraction (σ : P) :
    IsContractionLS (S.Tσ σ) S.β ∧ ContractingWith ⟨S.β, S.β_nonneg⟩ (S.Tσ σ) :=
  blackwell_contractingWith S.β_nonneg S.β_lt_one (S.mono σ) (S.disc σ)

/-- `T` is a contraction. -/
theorem T_contraction : IsContractionLS S.T S.β ∧ ContractingWith ⟨S.β, S.β_nonneg⟩ S.T :=
  blackwell_contractingWith S.β_nonneg S.β_lt_one (fun _ _ h => S.T_mono h) S.T_disc

/-- LS, p. 1381: `v_σ`, the unique solution of `v_σ = T_σ v_σ`. -/
noncomputable def value (σ : P) : X →ᵇ ℝ :=
  ContractingWith.fixedPoint (S.Tσ σ) (S.Tσ_contraction σ).2

/-- The unique fixed point `v*` of `T`. -/
noncomputable def vstar : X →ᵇ ℝ := ContractingWith.fixedPoint S.T S.T_contraction.2

/-- Being optimal: `v_μ ≥ v_σ` for every policy `σ`. -/
def IsOptimal (μ : P) : Prop := ∀ σ, S.value σ ≤ S.value μ

theorem value_fixed (σ : P) : S.Tσ σ (S.value σ) = S.value σ :=
  ContractingWith.fixedPoint_isFixedPt _

theorem value_unique (σ : P) {v : X →ᵇ ℝ} (hv : S.Tσ σ v = v) : v = S.value σ :=
  ContractingWith.fixedPoint_unique _ hv

theorem vstar_fixed : S.T S.vstar = S.vstar := ContractingWith.fixedPoint_isFixedPt _

theorem vstar_unique {v : X →ᵇ ℝ} (hv : S.T v = v) : v = S.vstar :=
  ContractingWith.fixedPoint_unique _ hv

/-- LS, p. 1381: `v_σ = lim_k T_σᵏ v₀` from any `v₀`, uniformly. -/
theorem tendsto_value (σ : P) (v₀ : X →ᵇ ℝ) :
    Tendsto (fun k => (S.Tσ σ)^[k] v₀) atTop (𝓝 (S.value σ)) ∧
      TendstoUniformly (fun k => ⇑((S.Tσ σ)^[k] v₀)) (S.value σ) atTop := by
  have h := ContractingWith.tendsto_iterate_fixedPoint (S.Tσ_contraction σ).2 v₀
  exact ⟨h, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 h⟩

theorem lsfa_isClosed_ge (v : X →ᵇ ℝ) : IsClosed {f : X →ᵇ ℝ | v ≤ f} := by
  have : {f : X →ᵇ ℝ | v ≤ f} = ⋂ x, {f : X →ᵇ ℝ | v x ≤ f x} := by
    ext f
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_eval_const x)

theorem lsfa_isClosed_le (v : X →ᵇ ℝ) : IsClosed {f : X →ᵇ ℝ | f ≤ v} := by
  have : {f : X →ᵇ ℝ | f ≤ v} = ⋂ x, {f : X →ᵇ ℝ | f x ≤ v x} := by
    ext f
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun x => isClosed_le (continuous_eval_const x) continuous_const

/-- LS, p. 1382 (proof of Theorem A.2.1): if `T_σ v ≥ v` then `v_σ ≥ v` ("apply `T_μ̄`
repeatedly and use monotonicity"). -/
theorem le_value_of_le {σ : P} {v : X →ᵇ ℝ} (h : v ≤ S.Tσ σ v) : v ≤ S.value σ := by
  have hit : ∀ n, v ≤ (S.Tσ σ)^[n] v := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact h.trans (S.mono σ _ _ ih)
  exact (lsfa_isClosed_ge v).mem_of_tendsto (S.tendsto_value σ v).1 (Eventually.of_forall hit)

/-- If `T_σ v ≤ v` then `v_σ ≤ v`. -/
theorem value_le_of_le {σ : P} {v : X →ᵇ ℝ} (h : S.Tσ σ v ≤ v) : S.value σ ≤ v := by
  have hit : ∀ n, (S.Tσ σ)^[n] v ≤ v := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (S.mono σ _ _ ih).trans h
  exact (lsfa_isClosed_le v).mem_of_tendsto (S.tendsto_value σ v).1 (Eventually.of_forall hit)

/-- **Theorem A.2.1** (LS, p. 1381). Let `μ̄` attain `T` at `v_μ`: `T_μ̄ v_μ = T v_μ`. Then
`v_μ̄ ≥ v_μ`; and if `v_μ̄ = v_μ`, then `v_μ` satisfies the Bellman equation `v_μ = T v_μ`. -/
theorem theorem_A_2_1 {μ μbar : P} (hμbar : S.Tσ μbar (S.value μ) = S.T (S.value μ)) :
    S.value μ ≤ S.value μbar ∧ (S.value μbar = S.value μ → S.T (S.value μ) = S.value μ) := by
  have hge : S.value μ ≤ S.Tσ μbar (S.value μ) := by
    rw [hμbar]
    calc S.value μ = S.Tσ μ (S.value μ) := (S.value_fixed μ).symm
      _ ≤ S.T (S.value μ) := S.le_T μ _
  refine ⟨S.le_value_of_le hge, fun heq => ?_⟩
  rw [← hμbar]
  conv_rhs => rw [← heq, ← S.value_fixed μbar]
  rw [heq]

/-- `v* ≥ v_σ` for every policy `σ`. -/
theorem value_le_vstar (σ : P) : S.value σ ≤ S.vstar :=
  S.value_le_of_le ((S.le_T σ _).trans_eq S.vstar_fixed)

/-- A policy that is greedy at `v*` has value `v*`; in particular an optimal policy exists. -/
theorem exists_optimal : ∃ σ, S.value σ = S.vstar := by
  obtain ⟨σ, hσ⟩ := S.greedy S.vstar
  exact ⟨σ, (S.value_unique σ (hσ.trans S.vstar_fixed)).symm⟩

/-- A policy is optimal iff its value is `v*`. -/
theorem isOptimal_iff (μ : P) : S.IsOptimal μ ↔ S.value μ = S.vstar := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := S.exists_optimal
    exact le_antisymm (S.value_le_vstar μ) (hσ ▸ h σ)
  · intro h σ
    rw [h]
    exact S.value_le_vstar σ

/-- **Theorem A.2.1**, second part (LS, p. 1381): if `μ` is not optimal, the improved policy
`μ̄` is strictly better somewhere, `v_μ̄(x) > v_μ(x)`. -/
theorem theorem_A_2_1_strict {μ μbar : P} (hμbar : S.Tσ μbar (S.value μ) = S.T (S.value μ))
    (hμ : ¬ S.IsOptimal μ) : ∃ x, S.value μ x < S.value μbar x := by
  by_contra h
  push Not at h
  obtain ⟨hle, hbell⟩ := S.theorem_A_2_1 hμbar
  have heq : S.value μbar = S.value μ := le_antisymm h hle
  exact hμ ((S.isOptimal_iff μ).2 (S.vstar_unique (hbell heq)))

/-- Improvement goes at least as far as one Bellman step: `v_μ̄ ≥ T v_μ`. -/
theorem T_value_le {μ μbar : P} (hμbar : S.Tσ μbar (S.value μ) = S.T (S.value μ)) :
    S.T (S.value μ) ≤ S.value μbar := by
  have h1 : S.value μ ≤ S.Tσ μbar (S.value μ) := by
    rw [hμbar]
    exact (S.value_fixed μ).symm.le.trans (S.le_T μ _)
  refine S.le_value_of_le ?_
  rw [← hμbar]
  exact S.mono μbar _ _ h1

/-- LS, p. 1382: the policy improvement algorithm from `μ₀`; step 1 computes `v_μ`, step 2
takes a policy attaining `T(v_μ)`. -/
noncomputable def policyIteration (μ₀ : P) : ℕ → P
  | 0 => μ₀
  | k + 1 => (S.greedy (S.value (policyIteration μ₀ k))).choose

theorem policyIteration_greedy (μ₀ : P) (k : ℕ) :
    S.Tσ (S.policyIteration μ₀ (k + 1)) (S.value (S.policyIteration μ₀ k)) =
      S.T (S.value (S.policyIteration μ₀ k)) := by
  rw [policyIteration]
  exact (S.greedy (S.value (S.policyIteration μ₀ k))).choose_spec

/-- The values of the algorithm increase. -/
theorem policyIteration_mono (μ₀ : P) (k : ℕ) :
    S.value (S.policyIteration μ₀ k) ≤ S.value (S.policyIteration μ₀ (k + 1)) :=
  (S.theorem_A_2_1 (S.policyIteration_greedy μ₀ k)).1

/-- `Tᵏ v_{μ₀} ≤ v_{μₖ} ≤ v*`. -/
theorem policyIteration_ge_iterate (μ₀ : P) (k : ℕ) :
    S.T^[k] (S.value μ₀) ≤ S.value (S.policyIteration μ₀ k) ∧
      S.value (S.policyIteration μ₀ k) ≤ S.vstar := by
  refine ⟨?_, S.value_le_vstar _⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (S.T_mono ih).trans (S.T_value_le (S.policyIteration_greedy μ₀ k))

/-- LS, p. 1382: the policy improvement algorithm converges:
`d_∞(v_{μₖ}, v*) ≤ βᵏ d_∞(v_{μ₀}, v*)`, so `v_{μₖ} → v*`. -/
theorem policyIteration_tendsto (μ₀ : P) :
    (∀ k, dist (S.value (S.policyIteration μ₀ k)) S.vstar ≤
      S.β ^ k * dist (S.value μ₀) S.vstar) ∧
      Tendsto (fun k => S.value (S.policyIteration μ₀ k)) atTop (𝓝 S.vstar) := by
  have hc := S.T_contraction.1
  have hrate : ∀ k, dist (S.value (S.policyIteration μ₀ k)) S.vstar ≤
      S.β ^ k * dist (S.value μ₀) S.vstar := by
    intro k
    obtain ⟨h1, h2⟩ := S.policyIteration_ge_iterate μ₀ k
    have hT := hc.dist_iterate k (S.value μ₀) S.vstar
    rw [Function.iterate_fixed S.vstar_fixed] at hT
    refine (dist_le (by positivity [S.β_nonneg])).2 fun x => ?_
    have hx := dist_coe_le_dist (f := S.T^[k] (S.value μ₀)) (g := S.vstar) x
    rw [Real.dist_eq] at hx ⊢
    have a : (S.T^[k] (S.value μ₀)) x ≤ (S.value (S.policyIteration μ₀ k)) x := h1 x
    have b : (S.value (S.policyIteration μ₀ k)) x ≤ S.vstar x := h2 x
    rw [abs_le] at hx ⊢
    constructor <;> linarith [hx.1, hx.2, hT]
  refine ⟨hrate, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ => S.β ^ k * dist (S.value μ₀) S.vstar) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one S.β_nonneg S.β_lt_one).mul_const
      (dist (S.value μ₀) S.vstar)
  exact squeeze_zero (fun _ => dist_nonneg) hrate hlim

end PolicySystem

/-! ### The deterministic problem on a discrete state space -/

variable {X A : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- LS, p. 1381: `T_μ v(x) = r(x, μ(x)) + βv(g(x, μ(x)))` for a feasible policy `μ`. -/
noncomputable def detPolicyOp (U : X → Finset A) (r : X → A → ℝ) (g : X → A → X) (β B : ℝ)
    (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ B) (μ : {μ : X → A // ∀ x, μ x ∈ U x}) (v : X →ᵇ ℝ) :
    X →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (fun x => r x (μ.1 x) + β * v (g x (μ.1 x))) (B + |β| * ‖v‖)
    fun x => by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add (hr x _ (μ.2 x)) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (v.norm_coe_le_norm _))
        (abs_nonneg β)

/-- LS, p. 1379: `Tv(x) = max_{u ∈ U(x)} [r(x, u) + βv(g(x, u))]`. -/
noncomputable def detBellman (U : X → Finset A) (hU : ∀ x, (U x).Nonempty) (r : X → A → ℝ)
    (g : X → A → X) (β B : ℝ) (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ B) (v : X →ᵇ ℝ) : X →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (fun x => (U x).sup' (hU x) fun u => r x u + β * v (g x u))
    (B + |β| * ‖v‖) fun x => by
      obtain ⟨u, hu, he⟩ := Finset.exists_mem_eq_sup' (hU x) fun u => r x u + β * v (g x u)
      rw [he, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add (hr x u hu) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (v.norm_coe_le_norm _))
        (abs_nonneg β)

/-- LS, §A.2.1, pp. 1380–1381: the deterministic problem as a `PolicySystem`. `T_μ` is
monotone and discounts (the book's items 1–2, p. 1381), `T_μ ≤ T`, and every `v` has a policy
attaining `T(v)`. -/
noncomputable def detSystem (U : X → Finset A) (hU : ∀ x, (U x).Nonempty) (r : X → A → ℝ)
    (g : X → A → X) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (B : ℝ)
    (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ B) : PolicySystem X {μ : X → A // ∀ x, μ x ∈ U x} where
  Tσ := detPolicyOp U r g β B hr
  T := detBellman U hU r g β B hr
  β := β
  β_nonneg := hβ0
  β_lt_one := hβ1
  mono := fun μ v w h x => by
    change r x (μ.1 x) + β * v (g x (μ.1 x)) ≤ r x (μ.1 x) + β * w (g x (μ.1 x))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h _) hβ0)
  disc := fun μ v c _ x => by
    change r x (μ.1 x) + β * (v (g x (μ.1 x)) + c) ≤ r x (μ.1 x) + β * v (g x (μ.1 x)) + β * c
    linarith
  le_T := fun μ v x => by
    change r x (μ.1 x) + β * v (g x (μ.1 x)) ≤
      (U x).sup' (hU x) fun u => r x u + β * v (g x u)
    exact Finset.le_sup' (fun u => r x u + β * v (g x u)) (μ.2 x)
  greedy := fun v => by
    choose μ hμ he using fun x =>
      Finset.exists_mem_eq_sup' (hU x) fun u => r x u + β * v (g x u)
    refine ⟨⟨μ, hμ⟩, ?_⟩
    ext x
    exact (he x).symm

/-- The path `xₜ` generated by a policy: `x_{t+1} = g(xₜ, μ(xₜ))`. -/
def detPath (g : X → A → X) (μ : X → A) (x : X) (t : ℕ) : X := (fun y => g y (μ y))^[t] x

/-- LS, p. 1381: "`v_μ(x)` is the value of the objective function that would be attained by
using the stationary policy `μ(x)` each period": `v_μ(x) = ∑ₜ βᵗ r(xₜ, μ(xₜ))`. -/
theorem detValue_eq_tsum (U : X → Finset A) (hU : ∀ x, (U x).Nonempty) (r : X → A → ℝ)
    (g : X → A → X) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (B : ℝ)
    (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ B) (μ : {μ : X → A // ∀ x, μ x ∈ U x}) (x : X) :
    (detSystem U hU r g hβ0 hβ1 B hr).value μ x =
      ∑' t, β ^ t * r (detPath g μ.1 x t) (μ.1 (detPath g μ.1 x t)) := by
  set f : X → ℕ → ℝ := fun x t => β ^ t * r (detPath g μ.1 x t) (μ.1 (detPath g μ.1 x t))
  have hbd : ∀ x t, ‖f x t‖ ≤ B * β ^ t := fun x t => by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ0]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hr _ _ (μ.2 _)) (pow_nonneg hβ0 t)
  have hsg : Summable fun t : ℕ => B * β ^ t :=
    (summable_geometric_of_lt_one hβ0 hβ1).mul_left B
  have hsum : ∀ x, Summable (f x) := fun x => Summable.of_norm_bounded hsg (hbd x)
  have hnorm : ∀ x, ‖∑' t, f x t‖ ≤ B / (1 - β) := fun x => by
    rw [div_eq_mul_inv]
    exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hβ0 hβ1).mul_left B) (hbd x)
  set w : X →ᵇ ℝ := ofNormedAddCommGroupDiscrete (fun x => ∑' t, f x t) (B / (1 - β)) hnorm
  have hw : (detSystem U hU r g hβ0 hβ1 B hr).Tσ μ w = w := by
    ext y
    change r y (μ.1 y) + β * (∑' t, f (g y (μ.1 y)) t) = ∑' t, f y t
    rw [(hsum y).tsum_eq_zero_add, ← tsum_mul_left]
    congr 1
    · simp [f, detPath]
    · refine tsum_congr fun t => ?_
      simp only [f, detPath]
      rw [Function.iterate_succ_apply, pow_succ]
      ring
  rw [← (detSystem U hU r g hβ0 hβ1 B hr).value_unique μ hw]
  rfl

/-- **Correction** (LS, p. 1381): a policy attaining `T(v)` need not be continuous, and then
`T_μ` need not map bounded continuous functions into bounded continuous functions. Take
`X = ℝ`, `U(x) = {0, 1}`, `r = 0`, `g(x, u) = u` and `β = 1/2`. Then `T(0) = 0`, and
`μ(x) = 1_{x > 0}` attains it at every `x`. For the bounded continuous
`w(y) = min{1, max{0, y}}`, `T_μ w(x) = w(μ(x))/2 = 1_{x > 0}/2` is not continuous. -/
theorem lsfa_policyOp_discontinuous :
    let μ : ℝ → ℝ := fun x => if 0 < x then 1 else 0
    let w : ℝ → ℝ := fun y => min 1 (max 0 y)
    (∀ x, μ x ∈ ({0, 1} : Set ℝ)) ∧
      (∀ _x : ℝ, ∀ u ∈ ({0, 1} : Set ℝ), (0 : ℝ) + 1 / 2 * 0 ≤ 0 + 1 / 2 * (0 : ℝ)) ∧
      Continuous w ∧ (∀ y, |w y| ≤ 1) ∧ ¬ Continuous fun x => (0 : ℝ) + 1 / 2 * w (μ x) := by
  intro μ w
  refine ⟨fun x => ?_, fun _ _ _ => le_rfl, by fun_prop, fun y => ?_, fun hc => ?_⟩
  · simp only [μ]
    split_ifs <;> simp
  · rw [abs_le]
    constructor
    · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (le_min zero_le_one (le_max_left _ _))
    · exact min_le_left _ _
  · have h1 : Tendsto (fun x => (0 : ℝ) + 1 / 2 * w (μ x)) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) + 1 / 2 * w (μ 0))) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x => (0 : ℝ) + 1 / 2 * w (μ x)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : (0 : ℝ) < x := hx
      simp only [μ, w, hx', ↓reduceIte]
      norm_num
    have := tendsto_nhds_unique h1 h2
    simp only [μ, w, lt_irrefl, ↓reduceIte] at this
    norm_num at this

end LS.FunctionalAnalysis
