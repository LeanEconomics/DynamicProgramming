import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import IncompleteMarkets.AYFirm
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Reflection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import IncompleteMarkets.BWHousehold
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import LSOverview.SavingsProblem
import LSSelfInsurance.IIDDivergence
import Mathlib.Probability.Martingale.Basic
import IncompleteMarkets.BWMoney
import IncompleteMarkets.BWRate
import IncompleteMarkets.BWSeigniorage
import IncompleteMarkets.AYExistence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Field.GeomSum
import IncompleteMarkets.BWKrusellSmith
import IncompleteMarkets.BWExamples
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Finite-state discounted Bellman operators

Tools for Ljungqvist and Sargent (LS), Chapter 18, pp. 787–788 ((18.2.3)) and the Bellman
equations of Exercises 18.1, 18.2 and 18.5, pp. 827–832: all are finite-state discounted dynamic
programmes in which the household chooses an action from a finite nonempty feasible set.

For a finite state space `X`, an action type `Act`, feasible sets `Γ x` (finite, nonempty), a
return `R x a` and nonnegative transition weights `K x a y` with total mass at most `β < 1`,
the **Bellman operator** is
`(T v)(x) = max_{a ∈ Γ x} {R x a + ∑_y K x a y · v y}` (`fbBellman`).

* `fb_sup'_le_add`: maxima over the same finite set differ by at most the largest difference.
* `fb_dist_le`: `T` is a `β`-contraction in the sup metric.
* `fb_exists_unique`: the Bellman equation `v = T v` has a unique solution (Banach), and value
  iteration `Tⁿ v₀` converges to it from any `v₀` (`fb_value_iteration`): the algorithm the
  book describes ("iterate to convergence").
-/

namespace LS.IncompleteMarkets

open Finset

variable {X Act : Type*} [Fintype X]

/-- The **finite Bellman operator** `(T v)(x) = max_{a ∈ Γ x} {R x a + ∑_y K x a y · v y}`. -/
noncomputable def fbBellman (Γ : X → Finset Act) (hΓ : ∀ x, (Γ x).Nonempty) (R : X → Act → ℝ)
    (K : X → Act → X → ℝ) (v : X → ℝ) : X → ℝ :=
  fun x => (Γ x).sup' (hΓ x) fun a => R x a + ∑ y, K x a y * v y

/-- If `f a ≤ g a + d` for all `a ∈ s`, then `max_s f ≤ max_s g + d`. -/
theorem fb_sup'_le_add {s : Finset Act} (hs : s.Nonempty) {f g : Act → ℝ} {d : ℝ}
    (h : ∀ a ∈ s, f a ≤ g a + d) : s.sup' hs f ≤ s.sup' hs g + d := by
  refine Finset.sup'_le hs f fun a ha => (h a ha).trans ?_
  have := Finset.le_sup' g ha
  linarith

/-- A weighted sum with nonnegative weights of total mass at most `β` moves by at most `β` times
the sup distance. -/
theorem fb_weighted_le {k : X → ℝ} (hk : ∀ y, 0 ≤ k y) {β : ℝ} (hsum : ∑ y, k y ≤ β)
    (v w : X → ℝ) : ∑ y, k y * v y ≤ ∑ y, k y * w y + β * dist v w := by
  have hd : 0 ≤ dist v w := dist_nonneg
  have h1 : ∑ y, k y * v y ≤ ∑ y, k y * (w y + dist v w) := by
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hk y)
    have h := dist_le_pi_dist v w y
    rw [Real.dist_eq] at h
    linarith [le_abs_self (v y - w y)]
  have h2 : ∑ y, k y * (w y + dist v w) = ∑ y, k y * w y + (∑ y, k y) * dist v w := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h3 : (∑ y, k y) * dist v w ≤ β * dist v w := mul_le_mul_of_nonneg_right hsum hd
  linarith

/-- The finite Bellman operator is a `β`-contraction in the sup metric. -/
theorem fb_dist_le (Γ : X → Finset Act) (hΓ : ∀ x, (Γ x).Nonempty) (R : X → Act → ℝ)
    (K : X → Act → X → ℝ) (hK : ∀ x a y, 0 ≤ K x a y) {β : ℝ} (hβ : 0 ≤ β)
    (hsum : ∀ x a, ∑ y, K x a y ≤ β) (v w : X → ℝ) :
    dist (fbBellman Γ hΓ R K v) (fbBellman Γ hΓ R K w) ≤ β * dist v w := by
  refine (dist_pi_le_iff (mul_nonneg hβ dist_nonneg)).2 fun x => ?_
  rw [Real.dist_eq, abs_le]
  have h1 : fbBellman Γ hΓ R K v x ≤ fbBellman Γ hΓ R K w x + β * dist v w :=
    fb_sup'_le_add (hΓ x) fun a _ => by
      have := fb_weighted_le (hK x a) (hsum x a) v w
      linarith
  have h2 : fbBellman Γ hΓ R K w x ≤ fbBellman Γ hΓ R K v x + β * dist w v :=
    fb_sup'_le_add (hΓ x) fun a _ => by
      have := fb_weighted_le (hK x a) (hsum x a) w v
      linarith
  rw [dist_comm w v] at h2
  constructor <;> linarith

/-- The finite Bellman operator is a contraction with modulus `β ∈ [0, 1)`. -/
theorem fb_contracting (Γ : X → Finset Act) (hΓ : ∀ x, (Γ x).Nonempty) (R : X → Act → ℝ)
    (K : X → Act → X → ℝ) (hK : ∀ x a y, 0 ≤ K x a y) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hsum : ∀ x a, ∑ y, K x a y ≤ β) :
    ContractingWith ⟨β, hβ⟩ (fbBellman Γ hΓ R K) := by
  refine ⟨by exact_mod_cast hβ1, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  exact fb_dist_le Γ hΓ R K hK hβ hsum v w

/-- **Existence and uniqueness** of the solution of a finite Bellman equation `v = T v`. -/
theorem fb_exists_unique (Γ : X → Finset Act) (hΓ : ∀ x, (Γ x).Nonempty) (R : X → Act → ℝ)
    (K : X → Act → X → ℝ) (hK : ∀ x a y, 0 ≤ K x a y) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hsum : ∀ x a, ∑ y, K x a y ≤ β) :
    ∃! v : X → ℝ, fbBellman Γ hΓ R K v = v := by
  have hc := fb_contracting Γ hΓ R K hK hβ hβ1 hsum
  refine ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun w hw => ?_⟩
  exact hc.fixedPoint_unique hw

/-- **Value iteration** converges: from any initial guess `v₀`, `Tⁿ v₀` tends to the solution of
the Bellman equation. -/
theorem fb_value_iteration (Γ : X → Finset Act) (hΓ : ∀ x, (Γ x).Nonempty) (R : X → Act → ℝ)
    (K : X → Act → X → ℝ) (hK : ∀ x a y, 0 ≤ K x a y) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hsum : ∀ x a, ∑ y, K x a y ≤ β) (v₀ : X → ℝ) :
    ∃ v, fbBellman Γ hΓ R K v = v ∧
      Filter.Tendsto (fun n => (fbBellman Γ hΓ R K)^[n] v₀) Filter.atTop (nhds v) := by
  have hc := fb_contracting Γ hΓ R K hK hβ hβ1 hsum
  exact ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, hc.tendsto_iterate_fixedPoint v₀⟩

/-- Attainment: the maximum in the Bellman operator is attained by some feasible action. -/
theorem fb_attained (Γ : X → Finset Act) (hΓ : ∀ x, (Γ x).Nonempty) (R : X → Act → ℝ)
    (K : X → Act → X → ℝ) (v : X → ℝ) (x : X) :
    ∃ a ∈ Γ x, fbBellman Γ hΓ R K v x = R x a + ∑ y, K x a y * v y := by
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' (hΓ x) fun a => R x a + ∑ y, K x a y * v y
  exact ⟨a, ha, h⟩

/-- Grid transition weights `1[h′ = a′] · c · q(j)` on a state `(h′, j)`: the expected
continuation is `c ∑_j q(j) v(a′, j)`. -/
theorem fb_grid_kern_sum {G S : Type*} [Fintype G] [DecidableEq G] [Fintype S] (a' : G) (c : ℝ)
    (q : S → ℝ) (v : G × S → ℝ) :
    ∑ y : G × S, (if y.1 = a' then c * q y.2 else 0) * v y = c * ∑ j, q j * v (a', j) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a']
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ite_true]
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ a') h

/-- The total mass of grid transition weights: `∑_{(h′, j)} 1[h′ = a′] c q(j) = c ∑_j q(j)`. -/
theorem fb_grid_kern_mass {G S : Type*} [Fintype G] [DecidableEq G] [Fintype S] (a' : G)
    (c : ℝ) (q : S → ℝ) :
    ∑ y : G × S, (if y.1 = a' then c * q y.2 else 0) = c * ∑ j, q j := by
  have h := fb_grid_kern_sum a' c q fun _ => 1
  simpa only [mul_one] using h

/-- Grid transition weights with `c ≥ 0` and `q ≥ 0` are nonnegative. -/
theorem fb_grid_kern_nonneg {G S : Type*} [DecidableEq G] {a' : G} {c : ℝ} {q : S → ℝ}
    (hc : 0 ≤ c) (hq : ∀ j, 0 ≤ q j) (y : G × S) :
    0 ≤ if y.1 = a' then c * q y.2 else 0 := by
  split_ifs
  · exact mul_nonneg hc (hq _)
  · exact le_rfl

end LS.IncompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §18.2: the savings problem on a grid, wealth–employment distributions, Huggett and Aiyagari

Ljungqvist and Sargent (LS), §18.2, pp. 787–794. Assets lie on a grid `A = [ā₁ < ⋯ < āₙ]`
(`A : Fin n → ℝ`), labour income is `w s̄ᵢ` with `s` an `m`-state Markov chain with transition
matrix `P` (`Fin m`, row-stochastic). The household solves (18.2.1)–(18.2.2).

* `sgBellman`, `eq_18_2_3`: the Bellman equation (18.2.3) has a unique solution when
  `0 ≤ β < 1` and some grid point is affordable in every state (consumption `c ≥ 0`); it is
  attained by a policy `a′ = g(a, s)` (`sg_policy_exists`).
* `sgLawStep`, `eq_18_2_4`: the law of motion (18.2.4) of the distribution `λ_t(a, s)` is
  `λ_{t+1} = λ_t 𝒫` for the stacked `N × N` matrix `𝒫((a, s), (a′, s′)) = I(a′, a, s)P(s, s′)`
  (`sgChain`), which is a stochastic matrix (`sg_chain_nonneg`, `sg_chain_rowsum`); a stationary
  distribution is a left unit eigenvector (`sg_stationary_iff`).
* `sg_index`: the stacking `j = (i − 1)m + h` (the book's 1-based index) is a bijection between
  pairs `(āᵢ, s̄ₕ)` and `{1, …, N}`, `N = nm`; the stacked chain on `Fin (n * m)` has the same
  stationary distributions (`sg_stacked_stationary_iff`).
* `SGHuggettEqm`: Huggett's definition (p. 790), with a concrete instance (`sg_huggett_example`).
* `eq_18_2_5`, `SGAiyagariEqm`: Aiyagari's definition (pp. 791–793) with Cobb–Douglas prices
  (Miao's `ay_cdFK`, `ay_cdFL`), the reduction `a ≡ k`, `r = r̃ − δ` (`sg_aiyagari_budget`) and a
  concrete instance (`sg_aiyagari_example`).
* `sgRelax`, `sg_relax_fixed_iff`, `sg_relax_lipschitz`: the relaxation step of §18.2.6,
  `K_{j+1} = ξK_j + (1 − ξ)K_j*`, has the same fixed points as `K ↦ K*` and contracts when `K*`
  is `L`-Lipschitz with `ξ + (1 − ξ)L < 1`.

**Departures.** The book's grid is listed as `[ā₁, …, ā_m]` in §18.2.3 but has `n` points in
§18.2; we use `n` throughout. The book writes the indicator as both `I(a′, s, a)` and
`I(a′, a, s)`; we use `I(a′, a, s) = 1[a′ = g(a, s)]`.
-/

namespace LS.IncompleteMarkets

open Finset Matrix

variable {n m : ℕ}

/-- The data of the grid savings problem (LS, (18.2.1)–(18.2.2), p. 787). -/
structure SGProblem (n m : ℕ) where
  A : Fin n → ℝ
  sbar : Fin m → ℝ
  P : Matrix (Fin m) (Fin m) ℝ
  β : ℝ
  u : ℝ → ℝ
  w : ℝ
  r : ℝ

namespace SGProblem

/-- Feasible choices `a′ ∈ A` with nonnegative consumption `c = (1 + r)a + ws − a′ ≥ 0`. -/
noncomputable def feas (S : SGProblem n m) (x : Fin n × Fin m) : Finset (Fin n) :=
  {a' | S.A a' ≤ (1 + S.r) * S.A x.1 + S.w * S.sbar x.2}

/-- The return `u((1 + r)a + ws − a′)`. -/
noncomputable def ret (S : SGProblem n m) (x : Fin n × Fin m) (a' : Fin n) : ℝ :=
  S.u ((1 + S.r) * S.A x.1 + S.w * S.sbar x.2 - S.A a')

/-- The discounted transition weights `β · 1[h′ = a′] · P(i, j)`. -/
noncomputable def kern (S : SGProblem n m) (x : Fin n × Fin m) (a' : Fin n)
    (y : Fin n × Fin m) : ℝ :=
  if y.1 = a' then S.β * S.P x.2 y.2 else 0

end SGProblem

/-- Membership in the feasible set. -/
theorem sg_mem_feas (S : SGProblem n m) (x : Fin n × Fin m) (a' : Fin n) :
    a' ∈ S.feas x ↔ S.A a' ≤ (1 + S.r) * S.A x.1 + S.w * S.sbar x.2 := by
  simp [SGProblem.feas]

/-- `P` is a stochastic matrix. -/
def sgStochastic (P : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

/-- The expected continuation
`∑_{(h′, j)} β 1[h′ = a′] P(i, j) v(h′, j) = β ∑_j P(i, j) v(a′, j)`. -/
theorem sg_kern_sum (S : SGProblem n m) (x : Fin n × Fin m) (a' : Fin n)
    (v : Fin n × Fin m → ℝ) :
    ∑ y, S.kern x a' y * v y = S.β * ∑ j, S.P x.2 j * v (a', j) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a']
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [SGProblem.kern, ite_true]
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [SGProblem.kern, hb]
  · intro h; exact absurd (Finset.mem_univ a') h

/-- The Bellman operator of (18.2.3),
`(Tv)(āₕ, s̄ᵢ) = max_{a′ ∈ A, c ≥ 0} {u[(1 + r)āₕ + ws̄ᵢ − a′] + β ∑_j P(i, j)v(a′, s̄ⱼ)}`. -/
noncomputable def sgBellman (S : SGProblem n m) (hfeas : ∀ x, (S.feas x).Nonempty) :
    (Fin n × Fin m → ℝ) → Fin n × Fin m → ℝ :=
  fbBellman S.feas hfeas S.ret S.kern

/-- The Bellman operator written as in (18.2.3). -/
theorem sg_bellman_apply (S : SGProblem n m) (hfeas : ∀ x, (S.feas x).Nonempty)
    (v : Fin n × Fin m → ℝ) (x : Fin n × Fin m) :
    sgBellman S hfeas v x = (S.feas x).sup' (hfeas x) fun a' =>
      S.u ((1 + S.r) * S.A x.1 + S.w * S.sbar x.2 - S.A a') +
        S.β * ∑ j, S.P x.2 j * v (a', j) := by
  simp only [sgBellman, fbBellman, sg_kern_sum]
  rfl

/-- **LS, (18.2.3), p. 787**: with `0 ≤ β < 1`, `P` stochastic and some affordable grid point in
every state, the Bellman equation has a unique solution `v(a, s)`, and value iteration converges
to it. -/
theorem eq_18_2_3 (S : SGProblem n m) (hfeas : ∀ x, (S.feas x).Nonempty) (hP : sgStochastic S.P)
    (hβ : 0 ≤ S.β) (hβ1 : S.β < 1) :
    ∃! v, sgBellman S hfeas v = v := by
  refine fb_exists_unique S.feas hfeas S.ret S.kern (fun x a y => ?_) hβ hβ1 fun x a => ?_
  · simp only [SGProblem.kern]
    split_ifs
    · exact mul_nonneg hβ (hP.1 _ _)
    · exact le_rfl
  · have h := sg_kern_sum S x a fun _ => 1
    simp only [mul_one] at h
    rw [h, hP.2]
    simp

/-- LS, p. 788: the maximum in (18.2.3) is attained, so a policy function `a′ = g(a, s)` exists,
mapping each state to a feasible grid point at which the maximum is attained. -/
theorem sg_policy_exists (S : SGProblem n m) (hfeas : ∀ x, (S.feas x).Nonempty)
    (v : Fin n × Fin m → ℝ) :
    ∃ g : Fin n → Fin m → Fin n, ∀ x, g x.1 x.2 ∈ S.feas x ∧
      sgBellman S hfeas v x = S.u ((1 + S.r) * S.A x.1 + S.w * S.sbar x.2 - S.A (g x.1 x.2)) +
        S.β * ∑ j, S.P x.2 j * v (g x.1 x.2, j) := by
  choose g hg using fun x => fb_attained S.feas hfeas S.ret S.kern v x
  refine ⟨fun h i => g (h, i), fun x => ⟨(hg x).1, ?_⟩⟩
  change fbBellman S.feas hfeas S.ret S.kern v x = _
  rw [(hg x).2, sg_kern_sum]
  rfl

/-- The **stacked Markov chain** on `x = (a, s)` (LS, p. 789):
`𝒫((a, s), (a′, s′)) = I(a′, a, s)P(s, s′)`, `I(a′, a, s) = 1[a′ = g(a, s)]`. -/
noncomputable def sgChain (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  fun x y => if g x.1 x.2 = y.1 then P x.2 y.2 else 0

/-- The right side of (18.2.4): `∑_s ∑_{a : a′ = g(a, s)} λ_t(a, s)P(s, s′)`. -/
noncomputable def sgLawStep (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin n × Fin m → ℝ) (y : Fin n × Fin m) : ℝ :=
  ∑ s, ∑ a ∈ ({a | g a s = y.1} : Finset (Fin n)), lam (a, s) * P s y.2

/-- **LS, (18.2.4), p. 788**: the law of motion of `λ_t` is multiplication by the stacked
chain, `λ_{t+1} = λ_t 𝒫`. -/
theorem eq_18_2_4 (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin n × Fin m → ℝ) : sgLawStep g P lam = lam ᵥ* sgChain g P := by
  funext y
  simp only [sgLawStep, vecMul, dotProduct, sgChain, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- The stacked chain has nonnegative entries when `P` does. -/
theorem sg_chain_nonneg (g : Fin n → Fin m → Fin n) {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : sgStochastic P) (x y : Fin n × Fin m) : 0 ≤ sgChain g P x y := by
  simp only [sgChain]
  split_ifs
  · exact hP.1 _ _
  · exact le_rfl

/-- The stacked chain is a stochastic matrix: its rows sum to one. -/
theorem sg_chain_rowsum (g : Fin n → Fin m → Fin n) {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : sgStochastic P) (x : Fin n × Fin m) : ∑ y, sgChain g P x y = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (g x.1 x.2)]
  · simp only [sgChain, ite_true]
    exact hP.2 _
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [sgChain, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- LS, p. 788: `λ` is a **stationary distribution** (`λ_{t+1} = λ_t` in (18.2.4)) iff it is a
left eigenvector of the stacked chain with unit eigenvalue. -/
theorem sg_stationary_iff (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin n × Fin m → ℝ) : sgLawStep g P lam = lam ↔ lam ᵥ* sgChain g P = lam := by
  rw [eq_18_2_4]

/-- LS, p. 789: the stacking `j = (i − 1)m + h` (1-based) of the pair `(āᵢ, s̄ₕ)`. The 0-based
equivalence `Fin n × Fin m ≃ Fin (n * m)` sends `(i, h)` to `h + m i`, i.e.
`j = (i − 1)m + h` for 1-based `i, h, j`. -/
theorem sg_index (i : Fin n) (h : Fin m) :
    ((finProdFinEquiv (i, h) : Fin (n * m)) : ℕ) + 1 = ((i : ℕ) + 1 - 1) * m + ((h : ℕ) + 1) := by
  simp only [finProdFinEquiv_apply_val, add_tsub_cancel_right]
  ring

/-- The stacked chain as an `N × N` matrix, `N = nm`, indexed by `j = (i − 1)m + h`. -/
noncomputable def sgStacked (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (n * m)) (Fin (n * m)) ℝ :=
  reindex finProdFinEquiv finProdFinEquiv (sgChain g P)

/-- LS, p. 789: "unstacking" an invariant vector `π∞` of the `N × N` chain gives the stationary
distribution `λ(āᵢ, s̄ₕ) = π∞(j)`, and conversely. -/
theorem sg_stacked_stationary_iff (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ)
    (pinf : Fin (n * m) → ℝ) :
    pinf ᵥ* sgStacked g P = pinf ↔
      (fun x => pinf (finProdFinEquiv x)) ᵥ* sgChain g P = fun x => pinf (finProdFinEquiv x) := by
  constructor
  · intro h
    funext y
    have := congrFun h (finProdFinEquiv y)
    rw [← this]
    simp only [sgStacked, vecMul, dotProduct, reindex_apply, submatrix_apply,
      Equiv.symm_apply_apply]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun x => by simp
  · intro h
    funext j
    have := congrFun h (finProdFinEquiv.symm j)
    simp only [Equiv.apply_symm_apply] at this
    rw [← this]
    simp only [sgStacked, vecMul, dotProduct, reindex_apply, submatrix_apply]
    exact (Fintype.sum_equiv finProdFinEquiv _ _ fun x => by simp).symm

/-- LS, p. 790: the population mean of assets `E(a)(r) = ∑_{a, s} λ(a, s)g(a, s)`. -/
noncomputable def sgMeanAssets (A : Fin n → ℝ) (g : Fin n → Fin m → Fin n)
    (lam : Fin n × Fin m → ℝ) : ℝ :=
  ∑ x, lam x * A (g x.1 x.2)

/-- `λ` is a probability vector. -/
def sgProb {X : Type*} [Fintype X] (lam : X → ℝ) : Prop := (∀ x, 0 ≤ lam x) ∧ ∑ x, lam x = 1

/-- **Huggett's definition** (LS, pp. 790–791). Given a borrowing limit `φ` (the lowest grid
point `ā₁ = −φ`), a stationary equilibrium is an interest rate `r`, a policy `g(a, s)` and a
stationary distribution `λ(a, s)` such that (a) `g` solves the household's problem (it attains
the maximum in (18.2.3) for the solution `v`), (b) `λ` is the invariant distribution of the
chain induced by `P` and `g`, (c) the loan market clears, `∑ λ(a, s)g(a, s) = 0`. -/
structure SGHuggettEqm (S : SGProblem n m) (hfeas : ∀ x, (S.feas x).Nonempty) where
  v : Fin n × Fin m → ℝ
  g : Fin n → Fin m → Fin n
  lam : Fin n × Fin m → ℝ
  bellman : sgBellman S hfeas v = v
  feasible : ∀ x, g x.1 x.2 ∈ S.feas x
  attains : ∀ x, v x = S.u ((1 + S.r) * S.A x.1 + S.w * S.sbar x.2 - S.A (g x.1 x.2)) +
    S.β * ∑ j, S.P x.2 j * v (g x.1 x.2, j)
  prob : sgProb lam
  stationary : lam ᵥ* sgChain g S.P = lam
  clear : sgMeanAssets S.A g lam = 0

/-- The one-point economy used as an instance: grid `{0}`, one employment state `s̄ = 1`. -/
noncomputable def sgOnePoint (β r w : ℝ) (u : ℝ → ℝ) (a0 : ℝ) : SGProblem 1 1 where
  A := fun _ => a0
  sbar := fun _ => 1
  P := fun _ _ => 1
  β := β
  u := u
  w := w
  r := r

theorem sg_onePoint_stochastic (β r w : ℝ) (u : ℝ → ℝ) (a0 : ℝ) :
    sgStochastic (sgOnePoint β r w u a0).P :=
  ⟨fun _ _ => zero_le_one, fun _ => by simp [sgOnePoint]⟩

theorem sg_onePoint_feas {β r w : ℝ} {u : ℝ → ℝ} {a0 : ℝ} (h : 0 ≤ r * a0 + w) :
    ∀ x, ((sgOnePoint β r w u a0).feas x).Nonempty := fun x => ⟨0, by
  rw [sg_mem_feas]
  simp only [sgOnePoint]
  nlinarith⟩

/-- The one-point problem has a solution of its Bellman equation attained at the only grid
point, with the unique invariant distribution. -/
theorem sg_onePoint_solution {β r w : ℝ} {u : ℝ → ℝ} {a0 : ℝ} (h : 0 ≤ r * a0 + w)
    (hβ : 0 ≤ β) (hβ1 : β < 1) :
    ∃ v, sgBellman (sgOnePoint β r w u a0) (sg_onePoint_feas h) v = v ∧
      (∀ x, v x = (sgOnePoint β r w u a0).u ((1 + r) * a0 + w * 1 - a0) +
        β * ∑ j, (sgOnePoint β r w u a0).P x.2 j * v (0, j)) := by
  obtain ⟨v, hv, -⟩ := eq_18_2_3 (sgOnePoint β r w u a0) (sg_onePoint_feas h)
    (sg_onePoint_stochastic β r w u a0) hβ hβ1
  refine ⟨v, hv, fun x => ?_⟩
  have hx := congrFun hv x
  rw [sg_bellman_apply] at hx
  rw [← hx]
  have hs : (sgOnePoint β r w u a0).feas x = {0} := by
    ext a
    rw [Fin.fin_one_eq_zero a, Finset.mem_singleton, sg_mem_feas]
    simp only [sgOnePoint]
    exact iff_of_true (by nlinarith) trivial
  simp only [hs, Finset.sup'_singleton]
  rfl

/-- **Huggett's definition is not vacuous**: the one-point economy with grid `{0}` (`φ = 0`)
has a stationary equilibrium at every rate `r` with `0 ≤ w` and `0 ≤ β < 1`. -/
theorem sg_huggett_example {β r w : ℝ} {u : ℝ → ℝ} (hw : 0 ≤ w) (hβ : 0 ≤ β) (hβ1 : β < 1) :
    Nonempty (SGHuggettEqm (sgOnePoint β r w u 0) (sg_onePoint_feas (by simpa using hw))) := by
  have h : 0 ≤ r * 0 + w := by simpa using hw
  obtain ⟨v, hv, hatt⟩ := sg_onePoint_solution (u := u) h hβ hβ1
  refine ⟨⟨v, fun _ _ => 0, fun _ => 1, hv, fun x => ?_, fun x => ?_, ⟨fun _ => zero_le_one,
    by simp⟩, ?_, ?_⟩⟩
  · rw [sg_mem_feas]
    simp only [sgOnePoint]
    nlinarith
  · rw [hatt x]
    simp [sgOnePoint]
  · funext y
    simp [vecMul, dotProduct, sgChain, sgOnePoint, Fin.fin_one_eq_zero y.1]
  · simp [sgMeanAssets, sgOnePoint]

/-- LS, p. 792: with `a_t ≡ k_t` and `r ≡ r̃ − δ`, the Aiyagari budget
`c + k′ = (1 + r̃ − δ)k + ws` is (18.2.2). -/
theorem sg_aiyagari_budget (c k k' rt δ w s x : ℝ) :
    (k' = (1 - δ) * k + x ∧ c + x = rt * k + w * s) →
      c + k' = (1 + (rt - δ)) * k + w * s := by
  rintro ⟨h1, h2⟩
  linarith

/-- **LS, (18.2.5), p. 793**: the Cobb–Douglas factor prices `w = ∂F/∂N = (1 − α)A(K/N)^α`,
`r = ∂F/∂K − δ = αA(K/N)^{α−1} − δ` (Miao's `ay_cdFL`, `ay_cdFK`), and they are the partial
derivatives of `F(K, N) = AK^αN^{1−α}`. -/
theorem eq_18_2_5 (Atfp α : ℝ) {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    HasDerivAt (fun k => Miao.IncompleteMarkets.ay_cdF Atfp α (k, N))
        (Miao.IncompleteMarkets.ay_cdFK Atfp α K N) K ∧
      HasDerivAt (fun l => Miao.IncompleteMarkets.ay_cdF Atfp α (K, l))
        (Miao.IncompleteMarkets.ay_cdFL Atfp α K N) N :=
  ⟨Miao.IncompleteMarkets.ay_cd_hasDerivAt_K Atfp α hK hN,
    Miao.IncompleteMarkets.ay_cd_hasDerivAt_L Atfp α hK hN⟩

/-- **Aiyagari's definition** (LS, p. 793), on the grid, with Cobb–Douglas technology: a policy
`g(k, s)`, a distribution `λ(k, s)` and positive `(K, r, w)` such that (a) the prices satisfy
(18.2.5) with `N = ξ∞′s̄` the mean employment under the invariant distribution `ξ∞` of `P`,
(b) `g` solves the household's problem, (c) `λ` is stationary for `[g, P]`, (d) `K = ∑ λ g`. -/
structure SGAiyagariEqm (S : SGProblem n m) (hf : ∀ x, (S.feas x).Nonempty) (Atfp α δ : ℝ) where
  K : ℝ
  N : ℝ
  xi : Fin m → ℝ
  v : Fin n × Fin m → ℝ
  g : Fin n → Fin m → Fin n
  lam : Fin n × Fin m → ℝ
  K_pos : 0 < K
  r_pos : 0 < S.r
  w_pos : 0 < S.w
  xi_prob : sgProb xi
  xi_stat : xi ᵥ* S.P = xi
  N_eq : N = ∑ i, xi i * S.sbar i
  wage : S.w = Miao.IncompleteMarkets.ay_cdFL Atfp α K N
  rate : S.r = Miao.IncompleteMarkets.ay_cdFK Atfp α K N - δ
  bellman : sgBellman S hf v = v
  feasible : ∀ x, g x.1 x.2 ∈ S.feas x
  attains : ∀ x, v x = S.u ((1 + S.r) * S.A x.1 + S.w * S.sbar x.2 - S.A (g x.1 x.2)) +
    S.β * ∑ j, S.P x.2 j * v (g x.1 x.2, j)
  prob : sgProb lam
  stationary : lam ᵥ* sgChain g S.P = lam
  capital : K = sgMeanAssets S.A g lam

/-- **Aiyagari's definition is not vacuous**: with `A = 1`, `α = 1/2`, `δ = 1/4`, one
employment state `s̄ = 1` and the grid `{1}`, `K = N = 1`, `w = 1/2`, `r = 1/4` is a stationary
equilibrium (for any `u` and `0 ≤ β < 1`). -/
theorem sg_aiyagari_example {β : ℝ} {u : ℝ → ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    Nonempty (SGAiyagariEqm (sgOnePoint β (1 / 4) (1 / 2) u 1)
      (sg_onePoint_feas (by norm_num)) 1 (1 / 2) (1 / 4)) := by
  have h : (0 : ℝ) ≤ 1 / 4 * 1 + 1 / 2 := by norm_num
  obtain ⟨v, hv, hatt⟩ := sg_onePoint_solution (u := u) h hβ hβ1
  have hFK : Miao.IncompleteMarkets.ay_cdFK 1 (1 / 2) 1 1 = 1 / 2 := by
    simp [Miao.IncompleteMarkets.ay_cdFK]
  have hFL : Miao.IncompleteMarkets.ay_cdFL 1 (1 / 2) 1 1 = 1 / 2 := by
    simp [Miao.IncompleteMarkets.ay_cdFL]; norm_num
  refine ⟨⟨1, 1, fun _ => 1, v, fun _ _ => 0, fun _ => 1, one_pos, by norm_num [sgOnePoint],
    by norm_num [sgOnePoint], ⟨fun _ => zero_le_one, by simp⟩, ?_, by simp [sgOnePoint], ?_, ?_,
    hv, fun x => ?_, fun x => ?_, ⟨fun _ => zero_le_one, by simp⟩, ?_, ?_⟩⟩
  · funext i; simp [vecMul, dotProduct, sgOnePoint]
  · rw [hFL]; rfl
  · rw [hFK]; simp only [sgOnePoint]; norm_num
  · rw [sg_mem_feas]
    simp only [sgOnePoint]
    norm_num
  · rw [hatt x]
    simp [sgOnePoint]
  · funext y
    simp [vecMul, dotProduct, sgChain, sgOnePoint, Fin.fin_one_eq_zero y.1]
  · simp [sgMeanAssets, sgOnePoint]

/-- LS, §18.2.6, step 3, p. 794: the relaxation `K_{j+1} = ξK_j + (1 − ξ)K_j*`. -/
def sgRelax (ξ : ℝ) (Φ : ℝ → ℝ) (K : ℝ) : ℝ := ξ * K + (1 - ξ) * Φ K

/-- LS, p. 794: for `ξ < 1` the relaxed map has the same fixed points as `K ↦ K*`, so its fixed
point is an equilibrium `K`. -/
theorem sg_relax_fixed_iff {ξ : ℝ} (hξ : ξ < 1) (Φ : ℝ → ℝ) (K : ℝ) :
    sgRelax ξ Φ K = K ↔ Φ K = K := by
  simp only [sgRelax]
  constructor
  · intro h
    have h1 : (1 - ξ) * (Φ K - K) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (by linarith)
    · linarith
  · intro h; rw [h]; ring

/-- LS, p. 794 and footnote 5: if `K ↦ K*` is `L`-Lipschitz, the relaxed map with `ξ ∈ [0, 1]` is
`(ξ + (1 − ξ)L)`-Lipschitz; with `ξ + (1 − ξ)L < 1` it is a contraction even when `L ≥ 1`
fails to make direct iteration contract only through `ξ`. -/
theorem sg_relax_lipschitz {ξ L : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {Φ : ℝ → ℝ}
    (hΦ : ∀ K K', |Φ K - Φ K'| ≤ L * |K - K'|) (K K' : ℝ) :
    |sgRelax ξ Φ K - sgRelax ξ Φ K'| ≤ (ξ + (1 - ξ) * L) * |K - K'| := by
  have e : sgRelax ξ Φ K - sgRelax ξ Φ K' = ξ * (K - K') + (1 - ξ) * (Φ K - Φ K') := by
    simp only [sgRelax]; ring
  rw [e]
  calc |ξ * (K - K') + (1 - ξ) * (Φ K - Φ K')|
      ≤ |ξ * (K - K')| + |(1 - ξ) * (Φ K - Φ K')| := abs_add_le _ _
    _ = ξ * |K - K'| + (1 - ξ) * |Φ K - Φ K'| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hξ0, abs_of_nonneg (show (0 : ℝ) ≤ 1 - ξ by linarith)]
    _ ≤ ξ * |K - K'| + (1 - ξ) * (L * |K - K'|) := by
        have := mul_le_mul_of_nonneg_left (hΦ K K') (show (0 : ℝ) ≤ 1 - ξ by linarith)
        linarith
    _ = (ξ + (1 - ξ) * L) * |K - K'| := by ring

end LS.IncompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §18.4: the nonstochastic savings problem when `β(1 + r) < 1`

Ljungqvist and Sargent (LS), §18.3–§18.4, pp. 794–796. With `s_t ≡ s` the household maximises
`∑ β^t u(c_t)` subject to `c_t + a_{t+1} = (1 + r)a_t + ws` (18.3.1b) and `a_{t+1} ≥ −φ`
(18.3.1c), with `β = 1/(1 + ρ)` (p. 794).

* `ds_rate_iff`: `β(1 + r) < 1 ↔ r < ρ` and `β(1 + r) = 1 ↔ r = ρ`.
* `eq_18_4_3`: off the constraint the Euler equation `u′(c_{t+1}) = u′(c_t)/(β(1 + r))` and
  `β(1 + r) < 1` give `u′(c_{t+1}) > u′(c_t)` and `c_{t+1} < c_t` (`u′` strictly decreasing).
* `ds_cons_converges`: a decreasing consumption sequence bounded below (Inada or `c ≥ 0`)
  converges.
* `eq_18_4_4`: at the borrowing limit `a_{t+1} = a_t = −φ`, `c̄ = ws − rφ`.
* `ds_budget_finite`, `eq_18_4_5`: solving (18.3.1b) forward,
  `a₀ = ∑_{t<T}(1 + r)^{−(t+1)}(c_t − ws) + (1 + r)^{−T}a_T`, and if `(1 + r)^{−T}a_T → 0` the
  partial sums of `(1 + r)^{−1}∑(1 + r)^{−t}(c_t − ws)` converge to `a₀`.
* `eq_18_4_6`: nonnegative consumption at the steady state forces `φ ≤ ws/r` (`r > 0`).
* `ds_steady_state_lt`: when `r < ρ` a steady state off the borrowing limit would satisfy the
  Euler equation `u′(c̄) = β(1 + r)u′(c̄)`, impossible; so `ā = −φ`.
* `ds_rollover`: when `β(1 + r) = 1`, constant consumption with the present-value budget gives
  `c = ws + ra₀` and `a_t = a₀` for all `t`: rolling over initial assets is optimal and any `a₀`
  is a stationary value (`ds_rollover_stationary`).
-/

namespace LS.IncompleteMarkets

open Filter Topology Finset

/-- LS, p. 794: with `β = 1/(1 + ρ)`, `ρ > −1` and `1 + r > 0`, `β(1 + r) < 1 ↔ r < ρ` and
`β(1 + r) = 1 ↔ r = ρ`. -/
theorem ds_rate_iff {ρ r : ℝ} (hρ : 0 < 1 + ρ) :
    (1 / (1 + ρ) * (1 + r) < 1 ↔ r < ρ) ∧ (1 / (1 + ρ) * (1 + r) = 1 ↔ r = ρ) := by
  have e : 1 / (1 + ρ) * (1 + r) = (1 + r) / (1 + ρ) := by ring
  rw [e, div_lt_one hρ, div_eq_one_iff_eq hρ.ne']
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- **LS, (18.4.3), p. 795**: when `a_{t+1} > −φ` the first-order condition (18.4.2) holds with
equality, `u′(c_{t+1}) = u′(c_t)/(β(1 + r))`; with `0 < β(1 + r) < 1` and `u′(c_t) > 0` this
gives `u′(c_{t+1}) > u′(c_t)`, hence `c_{t+1} < c_t` for `u′` strictly decreasing. -/
theorem eq_18_4_3 {du : ℝ → ℝ} (hdu : StrictAnti du) {β R c c' : ℝ} (hβR : 0 < β * R)
    (hβR1 : β * R < 1) (hpos : 0 < du c) (heuler : du c' = du c / (β * R)) :
    du c < du c' ∧ c' < c := by
  have h1 : du c < du c / (β * R) := by
    rw [lt_div_iff₀ hβR]
    nlinarith
  rw [← heuler] at h1
  exact ⟨h1, hdu.lt_iff_gt.1 h1⟩

/-- LS, p. 795: a monotone decreasing consumption sequence that is bounded below (by an Inada
condition or by `c ≥ 0`) converges. -/
theorem ds_cons_converges {c : ℕ → ℝ} (hc : Antitone c) {b : ℝ} (hb : ∀ t, b ≤ c t) :
    ∃ cbar, b ≤ cbar ∧ Tendsto c atTop (𝓝 cbar) := by
  have hbdd : BddBelow (Set.range c) := ⟨b, by rintro _ ⟨t, rfl⟩; exact hb t⟩
  refine ⟨⨅ t, c t, le_ciInf hb, tendsto_atTop_ciInf hc hbdd⟩

/-- **LS, (18.4.4), p. 795**: at the borrowing limit, `a_{t+1} = a_t = −φ`, the budget (18.3.1b)
gives `c_t = c̄ = ws − rφ`. -/
theorem eq_18_4_4 {c w s r φ : ℝ} (h : c + -φ = w * s + (1 + r) * -φ) : c = w * s - r * φ := by
  linarith

/-- LS, p. 795: solving the budget (18.3.1b) forward `T` periods,
`a₀ = ∑_{t<T} (1 + r)^{−(t+1)}(c_t − ws) + (1 + r)^{−T} a_T`. -/
theorem ds_budget_finite {a c : ℕ → ℝ} {w s r : ℝ} (hr : 0 < 1 + r)
    (hb : ∀ t, c t + a (t + 1) = w * s + (1 + r) * a t) (T : ℕ) :
    a 0 = ∑ t ∈ range T, ((1 + r) ^ (t + 1))⁻¹ * (c t - w * s) + ((1 + r) ^ T)⁻¹ * a T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [ih, Finset.sum_range_succ]
    have hT : a T = ((1 + r))⁻¹ * (c T - w * s) + ((1 + r))⁻¹ * a (T + 1) := by
      field_simp
      linarith [hb T]
    rw [hT]
    have hne : (1 + r) ^ T ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    ring

/-- **LS, (18.4.5), p. 795**: the present-value budget constraint
`a₀ = (1 + r)^{−1} ∑_{t ≥ 0} (1 + r)^{−t}(c_t − ws)`, the infinite sum being the limit of the
partial sums, valid when `(1 + r)^{−T} a_T → 0`. -/
theorem eq_18_4_5 {a c : ℕ → ℝ} {w s r : ℝ} (hr : 0 < 1 + r)
    (hb : ∀ t, c t + a (t + 1) = w * s + (1 + r) * a t)
    (htv : Tendsto (fun T => ((1 + r) ^ T)⁻¹ * a T) atTop (𝓝 0)) :
    Tendsto (fun T => (1 + r)⁻¹ * ∑ t ∈ range T, ((1 + r) ^ t)⁻¹ * (c t - w * s)) atTop
      (𝓝 (a 0)) := by
  have e : ∀ T, (1 + r)⁻¹ * ∑ t ∈ range T, ((1 + r) ^ t)⁻¹ * (c t - w * s) =
      a 0 - ((1 + r) ^ T)⁻¹ * a T := by
    intro T
    rw [ds_budget_finite hr hb T, Finset.mul_sum]
    have : ∀ t ∈ range T, (1 + r)⁻¹ * (((1 + r) ^ t)⁻¹ * (c t - w * s)) =
        ((1 + r) ^ (t + 1))⁻¹ * (c t - w * s) := fun t _ => by rw [pow_succ]; field_simp
    rw [Finset.sum_congr rfl this]
    ring
  simp only [e]
  simpa using (tendsto_const_nhds (x := a 0)).sub htv

/-- **LS, (18.4.6), p. 796**: if consumption at the borrowing limit `c̄ = ws − rφ` (18.4.4) must be
nonnegative and `r > 0`, then `φ ≤ ws/r`, the natural debt limit. -/
theorem eq_18_4_6 {w s r φ : ℝ} (hr : 0 < r) (hc : 0 ≤ w * s - r * φ) : φ ≤ w * s / r := by
  rw [le_div_iff₀ hr]
  linarith

/-- LS, p. 796 (converse of (18.4.6)): for `r > 0` every `φ ≤ ws/r` leaves `c̄ = ws − rφ ≥ 0`. -/
theorem ds_natural_iff {w s r φ : ℝ} (hr : 0 < r) : 0 ≤ w * s - r * φ ↔ φ ≤ w * s / r := by
  rw [le_div_iff₀ hr]
  constructor <;> intro h <;> linarith

/-- LS, p. 796: when `β(1 + r) < 1`, a steady state `(ā, c̄)` off the borrowing limit (`ā > −φ`)
would satisfy the Euler equation (18.4.2) with equality, `u′(c̄) = β(1 + r)u′(c̄)`, which is
impossible for `u′(c̄) > 0`; hence the steady-state asset level is `ā = −φ`. -/
theorem ds_steady_state_lt {β R φ abar du : ℝ} (hβR : β * R < 1) (hdu : 0 < du)
    (habar : -φ ≤ abar) (heuler : -φ < abar → du = β * R * du) : abar = -φ := by
  by_contra hne
  have h := heuler (lt_of_le_of_ne habar (Ne.symm hne))
  nlinarith

/-- **LS, p. 796 (the case `β(1 + r) = 1`)**: with `r > 0`, constant consumption `c_t = c`, the
budget (18.3.1b) and the present-value condition `(1 + r)^{−T}a_T → 0`, consumption is
`c = ws + ra₀` and assets are rolled over, `a_t = a₀` for all `t`. -/
theorem ds_rollover {a : ℕ → ℝ} {c w s r : ℝ} (hr : 0 < r)
    (hb : ∀ t, c + a (t + 1) = w * s + (1 + r) * a t)
    (htv : Tendsto (fun T => ((1 + r) ^ T)⁻¹ * a T) atTop (𝓝 0)) :
    c = w * s + r * a 0 ∧ ∀ t, a t = a 0 := by
  have hr1 : 0 < 1 + r := by linarith
  have hpv := eq_18_4_5 (c := fun _ => c) hr1 hb htv
  have hgeo : Tendsto (fun T => (1 + r)⁻¹ * ∑ t ∈ range T, ((1 + r) ^ t)⁻¹ * (c - w * s))
      atTop (𝓝 ((c - w * s) / r)) := by
    have hq : (1 + r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hs := (hasSum_geometric_of_lt_one (inv_pos.2 hr1).le hq).tendsto_sum_nat
    have e : ∀ T, (1 + r)⁻¹ * ∑ t ∈ range T, ((1 + r) ^ t)⁻¹ * (c - w * s) =
        (1 + r)⁻¹ * (c - w * s) * ∑ t ∈ range T, (1 + r)⁻¹ ^ t := by
      intro T
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [inv_pow]; ring
    simp only [e]
    have hlim : (1 + r)⁻¹ * (c - w * s) * (1 - (1 + r)⁻¹)⁻¹ = (c - w * s) / r := by
      have hr0 : r ≠ 0 := hr.ne'
      field_simp
      ring_nf
      field_simp
    rw [← hlim]
    exact hs.const_mul _
  have ha0 : a 0 = (c - w * s) / r := tendsto_nhds_unique hpv hgeo
  have hc : c = w * s + r * a 0 := by
    rw [ha0]; field_simp; ring
  refine ⟨hc, fun t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    have := hb t
    rw [ih] at this
    linarith

/-- LS, p. 796: when `β(1 + r) = 1`, any `a₀` is a stationary value of assets: the plan
`a_t = a₀`, `c_t = ws + ra₀` satisfies the budget constraint (18.3.1b) at every date. -/
theorem ds_rollover_stationary (a0 w s r : ℝ) (t : ℕ) :
    (w * s + r * a0) + (fun _ : ℕ => a0) (t + 1) = w * s + (1 + r) * (fun _ : ℕ => a0) t := by
  simp only
  ring

end LS.IncompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §18.5: natural and ad hoc borrowing limits; cash on hand

Ljungqvist and Sargent (LS), §18.5–§18.5.1, pp. 797–798.

* `bl_budget_finite`: solving the budget `c_t + a_{t+1} = ws_t + (1 + r)a_t` forward,
  `a_t = ∑_{j<T}(1 + r)^{−(j+1)}(c_{t+j} − ws_{t+j}) + (1 + r)^{−T}a_{t+T}`.
* `eq_18_5_1`: with `c ≥ 0` and `(1 + r)^{−T}a_{t+T} → 0`,
  `a_t ≥ −(1 + r)^{−1}∑_j ws_{t+j}(1 + r)^{−j}`.
* `eq_18_5_2`: for every income sequence with `s ≥ s̄₁` the right side is at most `−s̄₁w/r`, with
  equality for the constant sequence `s ≡ s̄₁`; so the bound holds for all sequences iff
  `a_t ≥ −s̄₁w/r` (`bl_natural_iff`).
* `eq_18_5_4`: `φ = min(b, s̄₁w/r)` is at most both the ad hoc and the natural limit; any solution
  of the household's Bellman equation has `rφ ≤ ws(s)` in every state (Miao's
  `bw_natural_limit`, `bl_bellman_natural`).
* `bl_cash_on_hand`, `eq_18_5_5`: `z_t = ws_t + (1 + r)a_t + φ = ws_t + (1 + r)â_t − rφ` with
  `â = a + φ`, and the budget set in `(a, a′ ≥ −φ)` is the budget set (18.5.5a)–(18.5.5b) in
  `(z, â′ ≥ 0)`.
* `eq_18_5_6`: when `P` has identical rows (i.i.d. `s`), the objective of (18.5.6) does not
  depend on `s_t`, so neither do the value function nor the decision rule (`bl_iid_value`).
-/

namespace LS.IncompleteMarkets

open Filter Topology Finset

/-- LS, p. 797: the budget solved forward `T` periods from date `t`. -/
theorem bl_budget_finite {a c y : ℕ → ℝ} {r : ℝ} (hr : 0 < 1 + r)
    (hb : ∀ t, c t + a (t + 1) = y t + (1 + r) * a t) (t T : ℕ) :
    a t = ∑ j ∈ range T, ((1 + r) ^ (j + 1))⁻¹ * (c (t + j) - y (t + j)) +
      ((1 + r) ^ T)⁻¹ * a (t + T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [ih, Finset.sum_range_succ]
    have hT : a (t + T) = ((1 + r))⁻¹ * (c (t + T) - y (t + T)) +
        ((1 + r))⁻¹ * a (t + (T + 1)) := by
      rw [← add_assoc]
      field_simp
      linarith [hb (t + T)]
    rw [hT]
    have hne : (1 + r) ^ T ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    ring

/-- **LS, (18.5.1), p. 797**: imposing `c_t ≥ 0` and solving the budget forward, if
`(1 + r)^{−T}a_{t+T} → 0` and the present value of income `∑_j y_{t+j}(1 + r)^{−j}` (with
`y = ws`) has sum `S`, then `a_t ≥ −S/(1 + r)`. -/
theorem eq_18_5_1 {a c y : ℕ → ℝ} {r : ℝ} (hr : 0 < 1 + r)
    (hb : ∀ t, c t + a (t + 1) = y t + (1 + r) * a t) (hc : ∀ t, 0 ≤ c t) (t : ℕ)
    (htv : Tendsto (fun T => ((1 + r) ^ T)⁻¹ * a (t + T)) atTop (𝓝 0)) {S : ℝ}
    (hS : HasSum (fun j => y (t + j) * ((1 + r) ^ j)⁻¹) S) :
    -(1 / (1 + r)) * S ≤ a t := by
  have hlow : ∀ T, -(1 / (1 + r)) * ∑ j ∈ range T, y (t + j) * ((1 + r) ^ j)⁻¹ +
      ((1 + r) ^ T)⁻¹ * a (t + T) ≤ a t := by
    intro T
    rw [bl_budget_finite hr hb t T, Finset.mul_sum]
    have : ∀ j ∈ range T, -(1 / (1 + r)) * (y (t + j) * ((1 + r) ^ j)⁻¹) ≤
        ((1 + r) ^ (j + 1))⁻¹ * (c (t + j) - y (t + j)) := by
      intro j _
      have hp : 0 < ((1 + r) ^ (j + 1))⁻¹ := inv_pos.2 (pow_pos hr _)
      have e : -(1 / (1 + r)) * (y (t + j) * ((1 + r) ^ j)⁻¹) =
          ((1 + r) ^ (j + 1))⁻¹ * (-y (t + j)) := by rw [pow_succ]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith [hc (t + j)]) hp.le
    linarith [Finset.sum_le_sum this]
  have hlim : Tendsto (fun T => -(1 / (1 + r)) * ∑ j ∈ range T, y (t + j) * ((1 + r) ^ j)⁻¹ +
      ((1 + r) ^ T)⁻¹ * a (t + T)) atTop (𝓝 (-(1 / (1 + r)) * S + 0)) :=
    (hS.tendsto_sum_nat.const_mul _).add htv
  rw [add_zero] at hlim
  exact le_of_tendsto' hlim hlow

/-- The present value of the constant income `ws̄₁`, `(1 + r)^{−1}∑_j ws̄₁(1 + r)^{−j} = s̄₁w/r`
(`r > 0`). -/
theorem bl_pv_const {w s1 r : ℝ} (hr : 0 < r) :
    HasSum (fun j : ℕ => w * s1 * ((1 + r) ^ j)⁻¹) (w * s1 * ((1 + r) / r)) := by
  have hq : (1 + r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h := (hasSum_geometric_of_lt_one (inv_pos.2 (by linarith : (0 : ℝ) < 1 + r)).le hq).mul_left
    (w * s1)
  have e : (1 - (1 + r)⁻¹)⁻¹ = (1 + r) / r := by
    have : (1 : ℝ) + r ≠ 0 := by linarith
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
    ring_nf
    field_simp
  rw [e] at h
  simpa only [inv_pow] using h

/-- **LS, (18.5.2), p. 797**: for every income sequence with `s_{t+j} ≥ s̄₁` (and `w ≥ 0`),
the bound (18.5.1) is at most `−s̄₁w/r`; for the constant sequence `s ≡ s̄₁` it equals
`−s̄₁w/r`. Requiring (18.5.1) for all income sequences is therefore `a_t ≥ −s̄₁w/r`. -/
theorem eq_18_5_2 {w s1 r : ℝ} (hr : 0 < r) (hw : 0 ≤ w) {s : ℕ → ℝ} (hs : ∀ j, s1 ≤ s j)
    {S : ℝ} (hS : HasSum (fun j => w * s j * ((1 + r) ^ j)⁻¹) S) :
    -(1 / (1 + r)) * S ≤ -(s1 * w / r) ∧
      -(1 / (1 + r)) * (w * s1 * ((1 + r) / r)) = -(s1 * w / r) := by
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hle : w * s1 * ((1 + r) / r) ≤ S := by
    refine hasSum_le (fun j => ?_) (bl_pv_const hr) hS
    have hp : 0 ≤ ((1 + r) ^ j)⁻¹ := (inv_pos.2 (pow_pos hr1 _)).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs j) hw) hp
  have e : -(1 / (1 + r)) * (w * s1 * ((1 + r) / r)) = -(s1 * w / r) := by
    field_simp
  refine ⟨?_, e⟩
  rw [← e]
  have : 0 < 1 / (1 + r) := by positivity
  nlinarith

/-- LS, p. 797: requiring `a ≥ −(1 + r)^{−1}PV(ws)` for every income sequence with values at
least `s̄₁` is equivalent to the natural limit `a ≥ −s̄₁w/r`. -/
theorem bl_natural_iff {w s1 r a : ℝ} (hr : 0 < r) (hw : 0 ≤ w) :
    (∀ s : ℕ → ℝ, (∀ j, s1 ≤ s j) → ∀ S, HasSum (fun j => w * s j * ((1 + r) ^ j)⁻¹) S →
      -(1 / (1 + r)) * S ≤ a) ↔ -(s1 * w / r) ≤ a := by
  constructor
  · intro h
    have := h (fun _ => s1) (fun _ => le_rfl) _ (bl_pv_const hr)
    rwa [(eq_18_5_2 hr hw (s := fun _ => s1) (fun _ => le_rfl) (bl_pv_const hr)).2] at this
  · intro ha s hs S hS
    exact (eq_18_5_2 hr hw hs hS).1.trans ha

/-- **LS, (18.5.3)–(18.5.4), p. 797**: the debt limit `φ = min(b, s̄₁w/r)` is at most both the
ad hoc limit `b` and the natural limit `s̄₁w/r`, and equals the natural limit when `b` is
large. -/
theorem eq_18_5_4 (b s1 w r : ℝ) :
    min b (s1 * w / r) ≤ b ∧ min b (s1 * w / r) ≤ s1 * w / r ∧
      (s1 * w / r ≤ b → min b (s1 * w / r) = s1 * w / r) :=
  ⟨min_le_left _ _, min_le_right _ _, fun h => min_eq_right h⟩

/-- LS, p. 797 (feasibility of repaying for sure): if the household's Bellman equation (Miao's
form (17.4) with endowment `y(s) = ws(s)`) has a solution with debt limit `φ`, then consumption
at the limit is nonnegative in every state: `rφ ≤ ws(s)`, i.e. `φ ≤ ws̄₁/r` for `r > 0`. -/
theorem bl_bellman_natural {E : Type*} [MeasurableSpace E]
    {H : Miao.IncompleteMarkets.BWEconomy E} {r φ : ℝ} {y : E → ℝ} {V g : ℝ → E → ℝ}
    (h : H.Bellman r φ y V g) (hr : 0 < r) (s : E) : φ ≤ y s / r := by
  rw [le_div_iff₀ hr]
  have := Miao.IncompleteMarkets.bw_natural_limit h s
  linarith

/-- LS, p. 798: cash on hand `z_t = ws_t + (1 + r)a_t + φ` equals `ws_t + (1 + r)â_t − rφ` with
`â_t = a_t + φ`. -/
theorem bl_cash_on_hand (w s r a φ : ℝ) :
    w * s + (1 + r) * a + φ = w * s + (1 + r) * (a + φ) - r * φ := by ring

/-- **LS, (18.5.5a)–(18.5.5b), p. 798**: in terms of `â = a + φ` and `z = ws + (1 + r)â − rφ`
the budget set `c + a′ ≤ (1 + r)a + ws`, `a′ ≥ −φ` is `c + â′ ≤ z`, `â′ ≥ 0`, and next period's
cash on hand is `z′ = ws′ + (1 + r)â′ − rφ`. -/
theorem eq_18_5_5 (w s s' r a a' c φ : ℝ) :
    ((c + a' ≤ (1 + r) * a + w * s ∧ -φ ≤ a') ↔
      (c + (a' + φ) ≤ w * s + (1 + r) * (a + φ) - r * φ ∧ 0 ≤ a' + φ)) ∧
    w * s' + (1 + r) * a' + φ = w * s' + (1 + r) * (a' + φ) - r * φ := by
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩,
    by ring⟩

/-- The objective of the Bellman equation (18.5.6) with `m` employment states:
`u(z − â′) + β∑_j P(i, j)v(ws̄_j + (1 + r)â′ − rφ, j)`. -/
noncomputable def blObjective {m : ℕ} (u : ℝ → ℝ) (β w r φ : ℝ) (sbar : Fin m → ℝ)
    (P : Fin m → Fin m → ℝ) (v : ℝ → Fin m → ℝ) (z : ℝ) (i : Fin m) (ah : ℝ) : ℝ :=
  u (z - ah) + β * ∑ j, P i j * v (w * sbar j + (1 + r) * ah - r * φ) j

/-- **LS, (18.5.6), p. 798**: if `P` has identical rows (`s` i.i.d.), the objective of the
Bellman equation does not depend on the current employment state: `s_t` is purely an
information variable for `s_{t+1}`. -/
theorem eq_18_5_6 {m : ℕ} (u : ℝ → ℝ) (β w r φ : ℝ) (sbar : Fin m → ℝ) {P : Fin m → Fin m → ℝ}
    (hiid : ∀ i i', P i = P i') (v : ℝ → Fin m → ℝ) (z : ℝ) (i i' : Fin m) :
    blObjective u β w r φ sbar P v z i = blObjective u β w r φ sbar P v z i' := by
  funext ah
  simp only [blObjective, hiid i i']

/-- LS, p. 798: with i.i.d. `s`, any solution of (18.5.6) (the value is the supremum of the
objective over `â′ ∈ [0, z]`) is independent of `s`, `v(z, s) = v(z, s′)`, and so are the
maximisers (the decision rule `A(z, s)` of (18.5.7)). -/
theorem bl_iid_value {m : ℕ} (u : ℝ → ℝ) (β w r φ : ℝ) (sbar : Fin m → ℝ)
    {P : Fin m → Fin m → ℝ} (hiid : ∀ i i', P i = P i') {v : ℝ → Fin m → ℝ}
    (hv : ∀ z i, v z i = sSup (blObjective u β w r φ sbar P v z i '' Set.Icc 0 z))
    (z : ℝ) (i i' : Fin m) :
    v z i = v z i' ∧ ∀ ah, (blObjective u β w r φ sbar P v z i ah = v z i ↔
      blObjective u β w r φ sbar P v z i' ah = v z i') := by
  have h := eq_18_5_6 u β w r φ sbar hiid v z i i'
  have hv' : v z i = v z i' := by rw [hv z i, hv z i', h]
  exact ⟨hv', fun ah => by rw [h, hv']⟩

end LS.IncompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §18.5.2: supermartingale convergence again

Ljungqvist and Sargent (LS), §18.5.2, pp. 799–800. With `M_t = β^t(1 + r)^t u′(c_t) ≥ 0`:

* `sm_increment`: `M_{t+1} − M_t = β^t(1 + r)^t[β(1 + r)u′(c_{t+1}) − u′(c_t)]`.
* `eq_18_5_9`: the Euler inequality (18.5.8) in conditional-expectation form,
  `β(1 + r)E_t u′(c_{t+1}) ≤ u′(c_t)`, makes `M_t` a supermartingale (18.5.9).
* `sm_converges`: being nonnegative, `M_t` converges almost surely (supermartingale
  convergence theorem, through LS Chapter 1's `overview_marginal_utility_converges`).
* `sm_case1` (case 1, `β(1 + r) > 1`): almost surely `u′(c_t) → 0`, hence `c_t → +∞` when `u′`
  is positive and decreasing on `(0, ∞)`.
* `sm_case2_example` (case 2, `β(1 + r) < 1`, nonstochastic): along the Euler equation
  `u′(c_{t+1}) = u′(c_t)/(β(1 + r))`, `u′(c_t) → +∞`: the household impoverishes itself.
* `sm_zmax_contradiction` (case 3, `β(1 + r) = 1`, i.i.d. `s`, Aiyagari's argument, p. 800): no
  upper bound `z_max = ws_max + (1 + r)A(z_max) − rφ` on cash on hand is compatible with the
  Euler equation and a strictly decreasing `v′` when some lower income has positive probability.
* `sm_case3_divergence`: the almost-sure statement behind it — cash on hand, consumption diverge
  and `u′(c_t) → 0` — is LS Chapter 17's `iid_divergence` (proved on the path space of i.i.d.
  income; Chamberlain–Wilson for the general case is beyond the text).
-/

namespace LS.IncompleteMarkets

open MeasureTheory Filter Topology ProbabilityTheory

/-- LS, p. 799: `M_{t+1} − M_t = β^t(1 + r)^t[β(1 + r)u′(c_{t+1}) − u′(c_t)]` for
`M_t = (β(1 + r))^t u′(c_t)`. -/
theorem sm_increment (β R : ℝ) (du : ℕ → ℝ) (t : ℕ) :
    (β * R) ^ (t + 1) * du (t + 1) - (β * R) ^ t * du t =
      β ^ t * R ^ t * (β * R * du (t + 1) - du t) := by
  rw [pow_succ, mul_pow]
  ring

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- **LS, (18.5.8)–(18.5.9), p. 799**: if marginal utility `X_t = u′(c_t)` is adapted and
integrable and satisfies the Euler inequality `β(1 + r)E_t X_{t+1} ≤ X_t` almost surely, with
`β(1 + r) ≥ 0`, then `M_t = (β(1 + r))^t X_t` is a supermartingale: `E_t(M_{t+1} − M_t) ≤ 0`. -/
theorem eq_18_5_9 {X : ℕ → Ω → ℝ} {β R : ℝ} (hβR : 0 ≤ β * R)
    (hadp : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) μ)
    (heuler : ∀ t, (fun ω => β * R * μ[X (t + 1) | ℱ t] ω) ≤ᵐ[μ] X t) :
    Supermartingale (fun t ω => (β * R) ^ t * X t ω) ℱ μ := by
  refine supermartingale_nat (fun t => ?_) (fun t => (hint t).const_mul _) fun t => ?_
  · exact (hadp t).const_mul _
  · have hs := condExp_smul (μ := μ) ((β * R) ^ (t + 1)) (X (t + 1)) (ℱ t)
    filter_upwards [hs, heuler t] with ω h1 h2
    have e : (fun ω => (β * R) ^ (t + 1) * X (t + 1) ω) = (β * R) ^ (t + 1) • X (t + 1) := by
      funext ω; simp
    rw [e, h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hp : 0 ≤ (β * R) ^ t := pow_nonneg hβR t
    calc (β * R) ^ (t + 1) * μ[X (t + 1) | ℱ t] ω
        = (β * R) ^ t * (β * R * μ[X (t + 1) | ℱ t] ω) := by ring
      _ ≤ (β * R) ^ t * X t ω := mul_le_mul_of_nonneg_left h2 hp

/-- LS, p. 799: because `M_t ≥ 0`, the supermartingale convergence theorem gives
`M_t → M̄` almost surely. -/
theorem sm_converges {X : ℕ → Ω → ℝ} {β R : ℝ} (hβR : 0 ≤ β * R)
    (hadp : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) μ)
    (heuler : ∀ t, (fun ω => β * R * μ[X (t + 1) | ℱ t] ω) ≤ᵐ[μ] X t)
    (hnn : ∀ t ω, 0 ≤ X t ω) :
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun t => (β * R) ^ t * X t ω) atTop (𝓝 L) :=
  LS.Overview.overview_marginal_utility_converges _ (eq_18_5_9 hβR hadp hint heuler)
    fun t ω => mul_nonneg (pow_nonneg hβR t) (hnn t ω)

/-- If `q^t x_t` converges and `q > 1`, then `x_t → 0`. -/
theorem sm_tendsto_zero_of_scaled {q : ℝ} (hq : 1 < q) {x : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun t => q ^ t * x t) atTop (𝓝 L)) : Tendsto x atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hinv : Tendsto (fun t : ℕ => (q⁻¹) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 hq0).le (inv_lt_one_of_one_lt₀ hq)
  have hprod := hinv.mul h
  rw [zero_mul] at hprod
  refine hprod.congr fun t => ?_
  rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]

/-- If `u′ > 0` is decreasing on `(0, ∞)`, `c_t > 0` and `u′(c_t) → 0`, then `c_t → +∞`. -/
theorem sm_cons_tendsto_top {du : ℝ → ℝ} (hpos : ∀ c, 0 < c → 0 < du c)
    (hanti : AntitoneOn du (Set.Ioi 0)) {c : ℕ → ℝ} (hc : ∀ t, 0 < c t)
    (h : Tendsto (fun t => du (c t)) atTop (𝓝 0)) : Tendsto c atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  set K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hev := (tendsto_order.1 h).2 (du K') (hpos K' hK')
  filter_upwards [hev] with t ht
  by_contra hlt
  have hle : c t ≤ K' := (lt_of_not_ge hlt).le.trans (le_max_left _ _)
  have := hanti (Set.mem_Ioi.2 (hc t)) (Set.mem_Ioi.2 hK') hle
  linarith

/-- **LS, p. 799, case 1 (`β(1 + r) > 1`)**: with the Euler inequality, almost surely
`u′(c_t) → 0`; when `u′` is positive and decreasing on `(0, ∞)` and consumption positive,
`c_t → +∞` almost surely. -/
theorem sm_case1 {c : ℕ → Ω → ℝ} {du : ℝ → ℝ} {β R : ℝ} (hβR : 1 < β * R)
    (hadp : StronglyAdapted ℱ fun t ω => du (c t ω))
    (hint : ∀ t, Integrable (fun ω => du (c t ω)) μ)
    (heuler : ∀ t, (fun ω => β * R * μ[fun ω => du (c (t + 1) ω) | ℱ t] ω) ≤ᵐ[μ]
      fun ω => du (c t ω))
    (hpos : ∀ x, 0 < x → 0 < du x) (hanti : AntitoneOn du (Set.Ioi 0))
    (hc : ∀ t ω, 0 < c t ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => du (c t ω)) atTop (𝓝 0) ∧
      Tendsto (fun t => c t ω) atTop atTop := by
  filter_upwards [sm_converges (X := fun t ω => du (c t ω)) (by linarith) hadp hint heuler
    fun t ω => (hpos _ (hc t ω)).le] with ω ⟨L, hL⟩
  have h0 := sm_tendsto_zero_of_scaled hβR hL
  exact ⟨h0, sm_cons_tendsto_top hpos hanti (fun t => hc t ω) h0⟩

/-- **LS, p. 799, case 2 (`β(1 + r) < 1`), the nonstochastic example**: along the Euler
equation `u′(c_{t+1}) = u′(c_t)/(β(1 + r))` (natural borrowing limit, never binding),
`u′(c_t) = u′(c₀)(β(1 + r))^{−t} → +∞`: marginal utility diverges. -/
theorem sm_case2_example {x : ℕ → ℝ} {β R : ℝ} (hβR0 : 0 < β * R) (hβR : β * R < 1)
    (h0 : 0 < x 0) (heuler : ∀ t, x (t + 1) = x t / (β * R)) : Tendsto x atTop atTop := by
  have hform : ∀ t, x t = x 0 * ((β * R)⁻¹) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [heuler, ih, pow_succ]; ring
  have hq : 1 < (β * R)⁻¹ := one_lt_inv_iff₀.2 ⟨hβR0, hβR⟩
  have := (tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop h0
  exact this.congr fun t => (hform t).symm

/-- **LS, p. 800 (Aiyagari's argument, case 3, `β(1 + r) = 1`, i.i.d. `s`)**: let `v′` be strictly
decreasing (strict concavity of `v`), `w > 0`, and let the state `s̄_{max}` be the highest income
with some lower income `s̄ⱼ < s̄_{max}` of positive probability `pⱼ`. Then `z_max =
ws̄_{max} + (1 + r)A(z_max) − rφ` cannot satisfy the Euler equation with the
Benveniste–Scheinkman formula, `v′(z_max) ≥ ∑ⱼ pⱼ v′(ws̄ⱼ + (1 + r)A(z_max) − rφ)`. -/
theorem sm_zmax_contradiction {m : ℕ} {p sbar : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) {jmax : Fin m} (hmax : ∀ j, sbar j ≤ sbar jmax)
    (hlow : ∃ j, 0 < p j ∧ sbar j < sbar jmax) {dv : ℝ → ℝ} (hdv : StrictAnti dv)
    {w R Az r φ : ℝ} (hw : 0 < w) :
    ¬ dv (w * sbar jmax + R * Az - r * φ) ≥
      ∑ j, p j * dv (w * sbar j + R * Az - r * φ) := by
  intro h
  set zmax := w * sbar jmax + R * Az - r * φ
  have hle : ∀ j ∈ Finset.univ, p j * dv zmax ≤ p j * dv (w * sbar j + R * Az - r * φ) :=
    fun j _ => mul_le_mul_of_nonneg_left (hdv.antitone (by nlinarith [hmax j])) (hp j)
  obtain ⟨j, hpj, hj⟩ := hlow
  have hlt : p j * dv zmax < p j * dv (w * sbar j + R * Az - r * φ) :=
    mul_lt_mul_of_pos_left (hdv (by nlinarith)) hpj
  have hsum := Finset.sum_lt_sum hle ⟨j, Finset.mem_univ _, hlt⟩
  rw [← Finset.sum_mul, hp1, one_mul] at hsum
  linarith

/-- **LS, p. 800 (case 3, the almost-sure statement)**: with `β(1 + r) = 1`, i.i.d. income
`y_t = ws_t` of the model's law, non-degenerate at both ends, cash on hand `z_t → +∞`,
consumption `c_t → +∞` and `u′(c_t) → 0` almost surely (LS Chapter 17's `iid_divergence`, in
Miao's income-fluctuation model). -/
theorem sm_case3_divergence {M : Miao.IncompleteMarkets.SIModel} (S : M.Solution)
    (hβR : M.β * M.R = 1) (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t))
    (hind : iIndepFun Y μ) (hlaw : ∀ t, μ.map (Y t) = M.law) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : 2 * δ < M.ymax - M.ymin) (hlow : 0 < M.law (Set.Iic (M.ymin + δ)))
    (hhigh : 0 < M.law (Set.Ici (M.ymax - δ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => LS.SelfInsurance.iidPath S Y t ω) atTop atTop ∧
      Tendsto (fun t => S.cons (LS.SelfInsurance.iidPath S Y t ω)) atTop atTop ∧
      Tendsto (fun t => S.dV (LS.SelfInsurance.iidPath S Y t ω)) atTop (𝓝 0) :=
  LS.SelfInsurance.iid_divergence S hβR Y hY hind hlaw hδ0 hδ hlow hhigh

end LS.IncompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §18.6–§18.11: the `Ea(r)` curve, Propositions 1 and 2, capital, credit, fiat money, seigniorage

Ljungqvist and Sargent (LS), §18.6, pp. 800–803, and §18.8–§18.11, pp. 806–813. The household
problem with rate `r`, debt limit `φ` and labour income `y(s) = ws(s)` is Miao's (17.4)
(`Miao.IncompleteMarkets.BWEconomy.Bellman`); `Ea(r; φ)` is the set of mean asset holdings over
all solutions and stationary distributions (`BWEconomy.EaSet`; the book writes a function).

* **Proposition 1** (`proposition_1`, `proposition_1_policy`, `proposition_1_mem`): at `r = 0`
  the rule for `â = a + φ` does not depend on `φ`, and `Ea(0; φ) = Ea(0; 0) − φ`.
* **Proposition 2**: the equilibrium rate is below `ρ` (`proposition_2_lt`, `proposition_2_rho`,
  Miao's stationary-martingale argument, for i.i.d. non-degenerate income); "the natural debt
  limit gives the highest rate" (`proposition_2_highest`) is proved conditionally on `Ea(r; φ)`
  being decreasing in `φ`, continuity, and `Ea(r) → ∞` as `r ↑ ρ` (the monotonicity is beyond
  the text and deferred).
* (18.8.1), (18.9.1) (`eq_18_8_1`, `eq_18_9_1`): the complete-markets capital stock `K₀` solves
  `F_K − δ = ρ`; at an Aiyagari equilibrium `r₁ < ρ`, so `K₁ = K(r₁) > K₀`: overaccumulation.
* (18.10.1) (`eq_18_10_1`): `r` is a Huggett equilibrium rate iff `0 ∈ Ea(r; φ)`.
* Fiat money (18.10.2) (`eq_18_10_2`, `ea_fiat_family`, `ea_fiat_none`): the quantity theory
  `p = M/Ea(0)`; the stationary equilibria indexed by `φ ∈ (0, m̄)` with identical `â` and
  higher prices; no monetary equilibrium for `φ > m̄`.
* Seigniorage (18.11.1)–(18.11.2) (`eq_18_11_1`, `eq_18_11_2`, `ea_seign_initial_price`,
  `ea_seign_hyperbola_mono`, `ea_seign_selection`): `ā = G/(−r)`, `r < 0`, `p₀` from
  `ā = M₀/p₀ + G`, the hyperbola is increasing in `r`, and the highest-return selection.
-/

namespace LS.IncompleteMarkets

open MeasureTheory Filter Topology
open Miao.IncompleteMarkets

variable {E : Type*} [MeasurableSpace E]

/-- **Proposition 1** (LS, p. 802). When `r = 0`, `Ea(0; φ) = Ea(0; 0) − φ`: the set of mean
asset holdings with debt limit `φ` is that with limit `0` shifted left by `φ`. -/
theorem proposition_1 (H : BWEconomy E) (φ : ℝ) (y : E → ℝ) :
    H.EaSet 0 φ y = (fun m => m - φ) '' H.EaSet 0 0 y :=
  proposition_17_2_1 H φ y

/-- **Proposition 1**, policy form (LS, p. 802), with the decision rule written `g(a, s)` (the
book writes `g(a_t, z_t)`, but its second argument is the employment state `s_t`): at `r = 0`,
`(V, g)` solves the problem with limit `φ` iff `V̂(â, s) = V(â − φ, s)`,
`ĝ(â, s) = g(â − φ, s) + φ` solve it with limit `0`; so `a_{t+1} + φ = ĝ(a_t + φ, s_t)`. -/
theorem proposition_1_policy (H : BWEconomy E) (φ : ℝ) (y : E → ℝ) (V g : ℝ → E → ℝ) :
    H.Bellman 0 φ y V g ↔
      H.Bellman 0 0 y (fun x s => V (x - φ) s) (fun x s => g (x - φ) s + φ) :=
  proposition_17_2_1_policy H φ y V g

/-- LS, p. 803: at `r = 0` an increase in `φ` displaces the `Ea` curve to the left by `φ`:
`m ∈ Ea(0; 0) ↔ m − φ ∈ Ea(0; φ)` (Figure 18.6.2, Figure 18.6.3: `b = 6` vs `b = 3`). -/
theorem proposition_1_mem (H : BWEconomy E) (φ m : ℝ) (y : E → ℝ) :
    m ∈ H.EaSet 0 0 y ↔ m - φ ∈ H.EaSet 0 φ y := by
  rw [proposition_1 H φ y]
  constructor
  · intro h; exact ⟨m, h, rfl⟩
  · rintro ⟨m', hm', he⟩
    have : m' = m := by linarith
    rwa [← this]

/-- LS, p. 800: `Eâ(r) = Ea(r) + φ`: mean assets plus borrowing capacity. -/
theorem ea_hat_mean (lam : Measure (ℝ × E)) [IsProbabilityMeasure lam] {g : ℝ → E → ℝ}
    (hI : Integrable (fun p => g p.1 p.2) lam) (φ : ℝ) :
    ∫ p, (g p.1 p.2 + φ) ∂lam = ∫ p, g p.1 p.2 ∂lam + φ := by
  rw [integral_add hI (integrable_const φ)]
  simp

/-- **Proposition 2**, `r < ρ` (LS, p. 808), in the cash-on-hand formulation with i.i.d.
non-degenerate income (Miao's `proposition_17_2_3_lt`): if cash on hand has a stationary
distribution, then `β(1 + r) < 1`. -/
theorem proposition_2_lt {M : SIModel} (S : M.Solution) {lam : Measure ℝ}
    [IsProbabilityMeasure lam] (hsupp : lam (Set.Iio M.xmin) = 0) (hst : bw_cohStationary S lam)
    (hnd : ∀ c, ¬ ∀ᵐ y ∂M.law, y = c) : M.β * M.R < 1 :=
  proposition_17_2_3_lt S hsupp hst hnd

/-- **Proposition 2** (LS, p. 808), with `β = 1/(1 + ρ)` and `1 + r = R`: the interest rate of
any stationary equilibrium falls short of `ρ`, the complete-markets rate. -/
theorem proposition_2_rho {M : SIModel} (S : M.Solution) {lam : Measure ℝ}
    [IsProbabilityMeasure lam] (hsupp : lam (Set.Iio M.xmin) = 0) (hst : bw_cohStationary S lam)
    (hnd : ∀ c, ¬ ∀ᵐ y ∂M.law, y = c) {ρ r : ℝ} (hρ : 0 < 1 + ρ) (hβ : M.β = 1 / (1 + ρ))
    (hR : M.R = 1 + r) : r < ρ := by
  have h := proposition_2_lt S hsupp hst hnd
  rw [hβ, hR] at h
  exact (ds_rate_iff hρ).1.1 h

/-- **Proposition 2**, "the natural debt limit gives the highest rate" (LS, p. 808), conditional
on the shape of the `Ea(r; φ)` curves (Figures 18.6.1–18.6.3). Suppose `Ea(r; φ)` is decreasing
in `φ` (the deferred monotonicity), `Ea(·; φ_nat)` is continuous on `[r_φ, ρ)` and diverges to
`+∞` as `r ↑ ρ`. If `r_φ < ρ` is an equilibrium rate for a limit `φ ≤ φ_nat`, then the natural
limit has an equilibrium rate `r_nat ∈ [r_φ, ρ)`. -/
theorem proposition_2_highest {Ea : ℝ → ℝ → ℝ} {ρ rφ φ φnat : ℝ}
    (hmono : ∀ r, Antitone (Ea r)) (hφ : φ ≤ φnat) (hrφ : rφ < ρ)
    (hcont : ContinuousOn (fun r => Ea r φnat) (Set.Ico rφ ρ))
    (hdiv : Tendsto (fun r => Ea r φnat) (𝓝[<] ρ) atTop) (heq : Ea rφ φ = 0) :
    ∃ rnat, rφ ≤ rnat ∧ rnat < ρ ∧ Ea rnat φnat = 0 := by
  have hle : Ea rφ φnat ≤ 0 := heq ▸ hmono rφ hφ
  obtain ⟨b, hb, hbge⟩ : ∃ b, b ∈ Set.Ioo rφ ρ ∧ 0 ≤ Ea b φnat := by
    have h1 : ∀ᶠ r in 𝓝[<] ρ, 0 ≤ Ea r φnat := hdiv.eventually (eventually_ge_atTop 0)
    have h2 : ∀ᶠ r in 𝓝[<] ρ, r ∈ Set.Ioo rφ ρ := Ioo_mem_nhdsLT hrφ
    obtain ⟨b, hb1, hb2⟩ := (h1.and h2).exists
    exact ⟨b, hb2, hb1⟩
  have hsub : Set.Icc rφ b ⊆ Set.Ico rφ ρ := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hb.2⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hb.1.le (hcont.mono hsub) ⟨hle, hbge⟩
  exact ⟨c, hc.1, lt_of_le_of_lt hc.2 hb.2, hc0⟩

/-- The hypotheses of `proposition_2_highest` are satisfiable: `Ea(r; φ) = r/(ρ − r) − φ` is
decreasing in `φ`, continuous on `[r, ρ)` and diverges as `r ↑ ρ`. -/
theorem ea_highest_example (ρ : ℝ) :
    (∀ r, Antitone (fun φ : ℝ => r / (ρ - r) - φ)) ∧
      ContinuousOn (fun r : ℝ => r / (ρ - r) - 0) (Set.Ico 0 ρ) ∧
      (0 < ρ → Tendsto (fun r : ℝ => r / (ρ - r) - 0) (𝓝[<] ρ) atTop) := by
  refine ⟨fun r φ φ' h => by simp only; linarith, ?_, fun hρ => ?_⟩
  · refine ContinuousOn.sub (ContinuousOn.div continuousOn_id (continuousOn_const.sub
      continuousOn_id) fun x hx => ?_) continuousOn_const
    exact sub_ne_zero.2 (ne_of_gt hx.2)
  · simp only [sub_zero]
    have h1 : Tendsto (fun r : ℝ => ρ - r) (𝓝[<] ρ) (𝓝[>] 0) := by
      have hc : Tendsto (fun r : ℝ => ρ - r) (𝓝 ρ) (𝓝 0) := by
        have := (continuous_sub_left ρ).tendsto ρ
        simpa using this
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hc.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.2 (Set.mem_Iio.1 hr)
    have h2 : Tendsto (fun r : ℝ => (ρ - r)⁻¹) (𝓝[<] ρ) atTop :=
      tendsto_inv_nhdsGT_zero.comp h1
    have h3 : Tendsto (fun r : ℝ => r) (𝓝[<] ρ) (𝓝 ρ) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    exact (h3.pos_mul_atTop hρ h2).congr fun r => by ring

/-- **LS, (18.8.1), p. 806**: the stationary optimal capital stock `K₀ = K(ρ)` solves
`F_K(K, N) − δ = ρ` (Cobb–Douglas, `K(r) = N(αA/(r + δ))^{1/(1−α)}`, Miao's `ay_Kd`). -/
theorem eq_18_8_1 {A α δ N ρ : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 < N)
    (hρ : -δ < ρ) : ay_cdFK A α (ay_Kd A α δ N ρ) N - δ = ρ := by
  rw [ay_Kd_foc hA hα0 hα1 hN hρ]
  ring

/-- **LS, (18.9.1), p. 807**: the inverted marginal condition `K = K(r)` is downward sloping, so
an equilibrium `Ea(r₁) = K(r₁)` with `r₁ < ρ` has `K₁ = K(r₁) > K₀ = K(ρ)`: capital is
overaccumulated in the stochastic model (Miao's `ay_overaccumulation`). -/
theorem eq_18_9_1 {A α δ N ρ r₁ K₁ : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 < N)
    (hδ : 0 < δ) (hr : -δ < r₁) (hrρ : r₁ < ρ) (heq : K₁ = ay_Kd A α δ N r₁) :
    ay_Kd A α δ N ρ < K₁ :=
  heq ▸ (ay_overaccumulation hA hα0 hα1 hN hδ hr hrρ).1

/-- **LS, (18.10.1), p. 808**: `r` is a stationary equilibrium rate of Huggett's economy with debt
limit `φ` iff `0 ∈ Ea(r; φ)`, the intersection of the `Ea(r)` curve with the `r`-axis. -/
theorem eq_18_10_1 (H : BWEconomy E) (φ r : ℝ) :
    (∃ eqm : BWHuggettEqm H φ, eqm.r = r) ↔ 0 ∈ H.EaSet r φ H.e :=
  definition_17_2_1 H φ r

/-- LS, footnote 12, p. 809: if the minimum endowment `s̄₁` is zero, the natural borrowing limit
`s̄₁w/r` is zero. -/
theorem ea_natural_zero (w r : ℝ) : (0 : ℝ) * w / r = 0 := by simp

/-- **LS, (18.10.2), p. 810** (the quantity theory): with `M > 0` and `Ea(0) > 0`, the stationary
condition `Ea(0) = M/p` determines `p = M/Ea(0)`. -/
theorem eq_18_10_2 {M m p : ℝ} (hM : 0 < M) (hm : 0 < m) : (0 < p ∧ m = M / p) ↔ p = M / m :=
  bw_fiat_quantity_theory hM hm

/-- LS, p. 811: with `m̄ ∈ Ea(0; 0)`, every `φ ∈ (0, m̄)` gives a stationary monetary equilibrium
with the same `â` (Proposition 1), real balances `m̄ − φ ∈ Ea(0; φ)` and a higher price level
`M/(m̄ − φ) > M/m̄`: expanding inside money lowers the value of outside money. -/
theorem ea_fiat_family (H : BWEconomy E) {M mbar φ : ℝ} (hm : mbar ∈ H.EaSet 0 0 H.e)
    (hM : 0 < M) (hφ : 0 < φ) (hφm : φ < mbar) :
    mbar - φ ∈ H.EaSet 0 φ H.e ∧ M / mbar < M / (mbar - φ) :=
  bw_fiat_borrowing_raises_price H hm hM hφ (by linarith)

/-- LS, p. 811: if `φ > m̄` there is no stationary monetary equilibrium with a finite positive
price level for the asset level `m̄ − φ < 0`. -/
theorem ea_fiat_none (H : BWEconomy E) {M mbar φ : ℝ} (hm : mbar ∈ H.EaSet 0 0 H.e)
    (hM : 0 < M) (hφ : mbar < φ) :
    mbar - φ ∈ H.EaSet 0 φ H.e ∧ mbar - φ < 0 ∧ ∀ p, 0 < p → M / p ≠ mbar - φ :=
  bw_fiat_driven_out H hm hM hφ

/-- **LS, (18.11.1), p. 811**: the government budget `M_{t+1} = M_t + p_tG` is, for `t ≥ 1`,
`M_{t+1}/p_t = (M_t/p_{t−1})(p_{t−1}/p_t) + G`. -/
theorem eq_18_11_1 {M M' p p₀ G : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) :
    M' = M + p * G ↔ M' / p = M / p₀ * (p₀ / p) + G := by
  rw [← bw_seign_budget hp hp₀]
  constructor
  · intro h; rw [h]; field_simp
  · intro h; field_simp at h; linarith

/-- **LS, (18.11.2), p. 812**: with `p_{t−1}/p_t = 1 + r` and `M_{t+1}/p_t = ā`, the budget gives
`ā = G/(−r)`; for `G > 0` and `ā > 0`, `r < 0`: `−r` is an inflation tax. -/
theorem eq_18_11_2 {abar r G : ℝ} (hG : 0 < G) (hst : abar = abar * (1 + r) + G)
    (ha : 0 < abar) : r < 0 ∧ abar = G / (-r) := by
  obtain ⟨hr, h⟩ := bw_seign_neg_rate hG hst ha
  refine ⟨hr, ?_⟩
  rw [h, div_neg, neg_div]

/-- LS, p. 812: the initial price level is determined by `ā = M₀/p₀ + G`, `p₀ = M₀/(ā − G)`,
proportional to `M₀`. -/
theorem ea_seign_initial_price {abar M₀ p₀ G : ℝ} (hp₀ : 0 < p₀) (hm : G < abar) :
    abar = M₀ / p₀ + G ↔ p₀ = M₀ / (abar - G) :=
  bw_seign_initial_price hp₀ hm

/-- LS, p. 812: for `G > 0` the curve `ā = G/(−r)` is a rectangular hyperbola in the south-east
quadrant with positive slope: strictly increasing in `r` on `r < 0`. -/
theorem ea_seign_hyperbola_mono {G : ℝ} (hG : 0 < G) :
    StrictMonoOn (fun r : ℝ => G / (-r)) (Set.Iio 0) ∧ ∀ r < 0, 0 < G / (-r) := by
  refine ⟨fun r hr r' hr' hrr => ?_, fun r hr => div_pos hG (by linarith)⟩
  have h1 : 0 < -r' := by linarith [Set.mem_Iio.1 hr']
  exact div_lt_div_of_pos_left hG h1 (by linarith)

/-- LS, p. 813 (the highest-return selection, Miao's `bw_seign_comparative_statics`): if `Ea` is
continuous on `[r₂, 0]` and `r₂ < 0` is an equilibrium for the deficit `G₂`, then for every
smaller deficit `0 < G₁ < G₂` there is an equilibrium `r₁ ∈ (r₂, 0)`: increasing `G` lowers the
highest equilibrium return. -/
theorem ea_seign_selection {Ea : ℝ → ℝ} {r₂ G₁ G₂ : ℝ} (hr₂ : r₂ < 0)
    (hEa : ContinuousOn Ea (Set.Icc r₂ 0)) (heq : Ea r₂ = -G₂ / r₂) (hG₁ : 0 < G₁)
    (hG : G₁ < G₂) : ∃ r₁, r₂ < r₁ ∧ r₁ < 0 ∧ Ea r₁ = -G₁ / r₁ :=
  bw_seign_comparative_statics hr₂ hEa heq hG₁ hG

end LS.IncompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §18.12: exchange rate indeterminacy (Kareken–Wallace)

Ljungqvist and Sargent (LS), §18.12, pp. 813–814. Two Bewley economies share one good; residents
hold either currency; `p_{1,t} = e_t p_{2,t}`; country `i` finances `G_i` by printing money, and
`ā_i` denotes real balances of currency `i`.

* `xr_equal_returns`: equal rates of return `p_{i,t−1}/p_{i,t}` force `e_t = e_{t−1}`.
* `eq_18_12_1`: summing the stationary budgets (18.12.1)–(18.12.2) gives
  `ā₁ + ā₂ = (G₁ + G₂)/(−r)`.
* `eq_18_12_3`, `xr_summed`: the time-0 budgets (18.12.3) summed with `p_{1,0} = ep_{2,0}` give
  `(ā₁ + ā₂) − (G₁ + G₂) = (M_{1,0} + eM_{2,0})/p_{1,0}`, and this single equation has a solution
  `p_{1,0}` for every `e > 0` (`xr_summed_indeterminate`).

**Correction.** The book's inference from the summed equation is invalid as printed: with each
country's real balances stationary, (18.12.1) alone gives `ā₁ = G₁/(−r)` and (18.12.2) gives
`ā₂ = G₂/(−r)`, and then each (18.12.3) pins its own `p_{i,0}`, so `e = p_{1,0}/p_{2,0}` is
**determined** (`xr_determinate`; counterexample to "a solution for any `e`":
`xr_book_claim_false`). The indeterminacy does hold for the world economy, whose households
care only about total real balances: the composition `ā_{1,t} = G₁/(−r) + k(1 + r)^t`,
`ā_{2,t} = G₂/(−r) − k(1 + r)^t` satisfies both governments' budgets at every date with constant
world balances `(G₁ + G₂)/(−r)`, and as `k` varies the exchange rate takes every value in
`(0, ∞)` (`xr_indeterminate`). With zero deficits and `r = 0` the stationary construction itself
works for every `e` (`xr_indeterminate_zero_deficit`).
-/

namespace LS.IncompleteMarkets

/-- LS, p. 813: equality of rates of return `p_{1,t−1}/p_{1,t} = p_{2,t−1}/p_{2,t}` with
`p_{1,s} = e_s p_{2,s}` implies `e_t = e_{t−1}`. -/
theorem xr_equal_returns {p1 p1' p2 p2' e e' : ℝ} (hp2 : 0 < p2) (hp2' : 0 < p2')
    (he' : 0 < e') (h1 : p1 = e * p2) (h1' : p1' = e' * p2')
    (hret : p1 / p1' = p2 / p2') : e' = e := by
  rw [h1, h1'] at hret
  field_simp at hret
  linarith

/-- **LS, (18.12.1)–(18.12.2), p. 814**: the stationary budgets `ā_i = ā_i(1 + r) + G_i` summed
give `ā₁ + ā₂ = (G₁ + G₂)/(−r)` (`r ≠ 0`). -/
theorem eq_18_12_1 {a1 a2 r G1 G2 : ℝ} (hr : r ≠ 0) (h1 : a1 = a1 * (1 + r) + G1)
    (h2 : a2 = a2 * (1 + r) + G2) : a1 + a2 = (G1 + G2) / (-r) := by
  rw [eq_div_iff (neg_ne_zero.2 hr)]
  linarith

/-- **LS, (18.12.3), p. 814**: the time-0 budget `M_{i,1}/p_{i,0} = M_{i,0}/p_{i,0} + G_i` is
`ā_i = M_{i,0}/p_{i,0} + G_i` with `ā_i = M_{i,1}/p_{i,0}`. -/
theorem eq_18_12_3 {M1 M0 p G a : ℝ} (ha : a = M1 / p) (h : M1 / p = M0 / p + G) :
    a = M0 / p + G := ha.trans h

/-- LS, p. 814: adding the two (18.12.3) and using `p_{1,0} = ep_{2,0}`,
`(ā₁ + ā₂) − (G₁ + G₂) = (M_{1,0} + eM_{2,0})/p_{1,0}`. -/
theorem xr_summed {a1 a2 G1 G2 M10 M20 p10 p20 e : ℝ} (hp : 0 < p20) (he : 0 < e)
    (hpe : p10 = e * p20) (h1 : a1 = M10 / p10 + G1) (h2 : a2 = M20 / p20 + G2) :
    (a1 + a2) - (G1 + G2) = (M10 + e * M20) / p10 := by
  rw [h1, h2, hpe]
  field_simp
  ring

/-- LS, p. 814 (the book's claim about the summed equation): if `(ā₁ + ā₂) − (G₁ + G₂) > 0` and
`M_{1,0} + eM_{2,0} > 0` for all `e > 0`, then for every `e > 0` the summed equation has a
solution `p_{1,0} > 0`. -/
theorem xr_summed_indeterminate {A G M10 M20 e : ℝ} (hA : 0 < A - G) (hM10 : 0 < M10)
    (hM20 : 0 < M20) (he : 0 < e) :
    ∃ p10, 0 < p10 ∧ A - G = (M10 + e * M20) / p10 := by
  refine ⟨(M10 + e * M20) / (A - G), by positivity, ?_⟩
  have h : M10 + e * M20 ≠ 0 := by positivity
  field_simp

/-- **Correction to LS, p. 814**: with each country's real balances stationary, (18.12.1),
(18.12.2) and the two time-0 budgets (18.12.3) determine the exchange rate,
`e = p_{1,0}/p_{2,0} = (M_{1,0}/M_{2,0})·(ā₂ − G₂)/(ā₁ − G₁)` with `ā_i = G_i/(−r)`. -/
theorem xr_determinate {a1 a2 r G1 G2 M10 M20 p10 p20 : ℝ} (hr : r ≠ 0)
    (h1 : a1 = a1 * (1 + r) + G1) (h2 : a2 = a2 * (1 + r) + G2) (hp10 : 0 < p10)
    (hp20 : 0 < p20) (h01 : a1 = M10 / p10 + G1) (h02 : a2 = M20 / p20 + G2)
    (hd1 : a1 - G1 ≠ 0) (hM20 : M20 ≠ 0) :
    a1 = G1 / (-r) ∧ a2 = G2 / (-r) ∧ p10 / p20 = M10 / M20 * ((a2 - G2) / (a1 - G1)) := by
  have hnr : -r ≠ 0 := neg_ne_zero.2 hr
  refine ⟨by rw [eq_div_iff hnr]; linarith, by rw [eq_div_iff hnr]; linarith, ?_⟩
  have e1 : a1 - G1 = M10 / p10 := by linarith
  have e2 : a2 - G2 = M20 / p20 := by linarith
  rw [e1, e2]
  have hM10 : M10 ≠ 0 := by
    intro h; rw [h, zero_div] at e1; exact hd1 e1
  field_simp

/-- **Counterexample to LS, p. 814** ("if there is a solution for some `e`, there is a solution
for any other `e`") under the book's stationary budgets: with `G₁ = G₂ = 1`, `r = −1/2`,
`M_{1,0} = M_{2,0} = 1`, the system (18.12.1)–(18.12.3) has the solution `e = 1`
(`ā_i = 2`, `p_{i,0} = 1`) but no solution with `e = 2`. -/
theorem xr_book_claim_false :
    (∃ a1 a2 p10 p20 : ℝ, 0 < p10 ∧ 0 < p20 ∧ p10 = 1 * p20 ∧
      a1 = a1 * (1 + -1 / 2) + 1 ∧ a2 = a2 * (1 + -1 / 2) + 1 ∧
      a1 = 1 / p10 + 1 ∧ a2 = 1 / p20 + 1) ∧
    ¬ ∃ a1 a2 p10 p20 : ℝ, 0 < p10 ∧ 0 < p20 ∧ p10 = 2 * p20 ∧
      a1 = a1 * (1 + -1 / 2) + 1 ∧ a2 = a2 * (1 + -1 / 2) + 1 ∧
      a1 = 1 / p10 + 1 ∧ a2 = 1 / p20 + 1 := by
  refine ⟨⟨2, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨a1, a2, p10, p20, hp10, hp20, he, h1, h2, h01, h02⟩
  have ha1 : a1 = 2 := by linarith
  have ha2 : a2 = 2 := by linarith
  rw [ha1] at h01
  rw [ha2] at h02
  have hp1 : p10 = 1 := by
    field_simp at h01; linarith
  have hp2 : p20 = 1 := by
    field_simp at h02; linarith
  rw [hp1, hp2] at he
  norm_num at he

/-- **LS, p. 814, corrected (Kareken–Wallace indeterminacy).** Let `G₁, G₂ > 0`, `−1 < r < 0`
and `M_{1,0}, M_{2,0} > 0`. For every `e > 0` there is a composition
`ā_{1,t} = G₁/(−r) + k(1 + r)^t`, `ā_{2,t} = G₂/(−r) − k(1 + r)^t` of world real balances and
initial prices `p_{1,0} = ep_{2,0} > 0` such that both governments' budgets hold at every date,
`ā_{i,t+1} = ā_{i,t}(1 + r) + G_i`, world balances are constant `(G₁ + G₂)/(−r)`, the time-0
budgets `ā_{i,0} = M_{i,0}/p_{i,0} + G_i` hold, and real balances stay positive. -/
theorem xr_indeterminate {G1 G2 r M10 M20 e : ℝ} (hG1 : 0 < G1) (hG2 : 0 < G2)
    (hr1 : -1 < r) (hr0 : r < 0) (hM10 : 0 < M10) (hM20 : 0 < M20) (he : 0 < e) :
    ∃ (k p10 p20 : ℝ), 0 < p10 ∧ 0 < p20 ∧ p10 = e * p20 ∧
      (∀ t : ℕ, G1 / (-r) + k * (1 + r) ^ (t + 1) =
        (G1 / (-r) + k * (1 + r) ^ t) * (1 + r) + G1) ∧
      (∀ t : ℕ, G2 / (-r) - k * (1 + r) ^ (t + 1) =
        (G2 / (-r) - k * (1 + r) ^ t) * (1 + r) + G2) ∧
      (∀ t : ℕ, (G1 / (-r) + k * (1 + r) ^ t) + (G2 / (-r) - k * (1 + r) ^ t) =
        (G1 + G2) / (-r)) ∧
      G1 / (-r) + k = M10 / p10 + G1 ∧ G2 / (-r) - k = M20 / p20 + G2 ∧
      (∀ t : ℕ, 0 < G1 / (-r) + k * (1 + r) ^ t ∧ 0 < G2 / (-r) - k * (1 + r) ^ t) := by
  have hnr : 0 < -r := by linarith
  have h1r : 0 < 1 + r := by linarith
  have hrne : r ≠ 0 := hr0.ne
  set c1 := G1 * (1 + r) / (-r) with hc1
  set c2 := G2 * (1 + r) / (-r) with hc2
  have hc1p : 0 < c1 := by positivity
  have hc2p : 0 < c2 := by positivity
  set q := e * M20 / M10 with hq
  have hqp : 0 < q := by positivity
  set k := (c2 - q * c1) / (1 + q) with hk
  have hA1 : G1 / (-r) + k - G1 = (c1 + c2) / (1 + q) := by
    rw [hk, hc1, hc2]; field_simp; ring
  have hA2 : G2 / (-r) - k - G2 = q * (c1 + c2) / (1 + q) := by
    rw [hk, hc1, hc2]; field_simp; ring
  have hA1p : 0 < G1 / (-r) + k - G1 := by rw [hA1]; positivity
  have hA2p : 0 < G2 / (-r) - k - G2 := by rw [hA2]; positivity
  set p10 := M10 / (G1 / (-r) + k - G1) with hp10
  set p20 := M20 / (G2 / (-r) - k - G2) with hp20
  have hp10p : 0 < p10 := by positivity
  have hp20p : 0 < p20 := by positivity
  refine ⟨k, p10, p20, hp10p, hp20p, ?_, fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_,
    fun t => ?_⟩
  · rw [hp10, hp20, hA1, hA2, hq]
    field_simp
  · rw [pow_succ]; field_simp; ring
  · rw [pow_succ]; field_simp; ring
  · field_simp; ring
  · rw [hp10]; field_simp; ring
  · rw [hp20]; field_simp; ring
  · have hx0 : 0 < (1 + r) ^ t := pow_pos h1r t
    have hx1 : (1 + r) ^ t ≤ 1 := pow_le_one₀ h1r.le (by linarith)
    have hG1r : 0 < G1 / (-r) := by positivity
    have hG2r : 0 < G2 / (-r) := by positivity
    constructor
    · rcases le_or_gt 0 k with hk0 | hk0
      · have := mul_nonneg hk0 hx0.le; linarith
      · have : k ≤ k * (1 + r) ^ t := by nlinarith
        linarith
    · rcases le_or_gt k 0 with hk0 | hk0
      · have := mul_nonpos_of_nonpos_of_nonneg hk0 hx0.le; linarith
      · have : k * (1 + r) ^ t ≤ k := by nlinarith
        linarith

/-- LS, p. 814 (zero deficits): with `G₁ = G₂ = 0` and `r = 0`, every split of world real
balances `ā > 0` is stationary, and for every `e > 0` the prices `p_{1,0} = (M_{1,0} +
eM_{2,0})/ā`, `p_{2,0} = p_{1,0}/e` and balances `ā_i = M_{i,0}/p_{i,0}` satisfy (18.12.1)–(18.12.3)
with `ā₁ + ā₂ = ā`: the exchange rate is indeterminate. -/
theorem xr_indeterminate_zero_deficit {A M10 M20 e : ℝ} (hA : 0 < A) (hM10 : 0 < M10)
    (hM20 : 0 < M20) (he : 0 < e) :
    ∃ p10 p20 a1 a2 : ℝ, 0 < p10 ∧ 0 < p20 ∧ p10 = e * p20 ∧
      a1 = a1 * (1 + 0) + 0 ∧ a2 = a2 * (1 + 0) + 0 ∧
      a1 = M10 / p10 + 0 ∧ a2 = M20 / p20 + 0 ∧ a1 + a2 = A := by
  set p10 := (M10 + e * M20) / A
  have hp10 : 0 < p10 := by positivity
  refine ⟨p10, p10 / e, M10 / p10, M20 / (p10 / e), hp10, by positivity, by field_simp,
    by ring, by ring, by ring, by ring, ?_⟩
  have hne : M10 + e * M20 ≠ 0 := by positivity
  simp only [p10]
  field_simp

end LS.IncompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §18.13: interest on currency, Propositions 3 and 4, implicit interest through deflation

Ljungqvist and Sargent (LS), §18.13, pp. 815–819. Households cannot borrow (`b = 0`); the
government pays nominal interest `r̃` on currency, financed by the lump-sum tax `τ`. The
stationary equilibrium is Miao's `BWBewleyEqm` (endowment `ws(s)` written `e(s)`).

* Explicit interest (`ic_tau`, `ic_budget`, `ic_mapping`, `ic_clearing`): `τ = r̃M/p`; with
  `r = r̃`, `φ = M/p`, `â = m/p` the household budget is Aiyagari's (18.3.1); `E m′/p = M/p` iff
  `Eâ(r) = φ` iff `Ea(r) = 0`.
* **Proposition 3** (`proposition_3`): an interest-on-currency equilibrium has the same
  allocation and interest rate as Huggett's economy with `φ = M/p`.
* Back-solving (`ic_backsolving`): steps 1–3 of p. 817.
* §18.13.2 (`ic_tax_le`, `ic_real_balances_le`): `τ = rM/p ≤ ws(s)` in every state, so
  `M/p ≤ ws₁/r`; the supportable rates are the Huggett rates for `0 < φ` at most the natural
  limit (`ic_rates`).
* **Proposition 4** (`proposition_4`): conditional on the deferred monotonicity of `Ea(r; φ)` in
  `φ` (as `proposition_2_highest`), every rate supported by interest on currency is at most a
  natural-limit Huggett rate, which is itself supported; the Friedman rule `r = ρ` cannot be
  implemented (`ic_friedman`).
* Implicit interest (`ic_implicit_money`, `ic_implicit_rate`, `ic_implicit_tax`, `eq_18_13_1`,
  `ic_implicit_deflation`): `M_{t+1} = M_t(1 + g)`, `(1 + r) = (1 + g)^{−1}`,
  `τ = (M_t/p_{t−1})r`, the budget (18.13.1) with `φ = M_t/p_{t−1}`.
-/

namespace LS.IncompleteMarkets

open MeasureTheory Filter Topology
open Miao.IncompleteMarkets

variable {E : Type*} [MeasurableSpace E]

/-- LS, p. 816: with `M_{t+1} = M_t = M` and a constant price level, the government budget
`M_{t+1} = M_t + r̃M_t − τp_t` gives `τ = r̃M/p`. -/
theorem ic_tau {τ p M rt : ℝ} (hp : 0 < p) : eq_17_9 τ p M M rt ↔ τ = rt * M / p :=
  eq_17_10 hp

/-- LS, p. 816: substituting `τ = r̃M/p` into the household budget
`m′/p + c ≤ (1 + r̃)m/p + ws − τ`. -/
theorem ic_budget {m m' p c w s rt M τ : ℝ} (hτ : τ = rt * M / p) :
    (m' / p + c ≤ (1 + rt) * m / p + w * s - τ) ↔
      (m' / p + c ≤ (1 + rt) * m / p + w * s - rt * M / p) :=
  bw_bewley_budget hτ

/-- LS, p. 816: with `r = r̃`, `φ = M/p` and `â = m/p ≥ 0`, the budget
`c + â′ = (1 + r̃)â + ws − r̃φ` is (18.3.1b) in `a = â − φ`, and `â′ ≥ 0` is (18.3.1c). -/
theorem ic_mapping (q q' c w s rt φ : ℝ) :
    (c + q' = (1 + rt) * q + w * s - rt * φ ↔
      c + (q' - φ) = (1 + rt) * (q - φ) + w * s) ∧ (0 ≤ q' ↔ -φ ≤ q' - φ) :=
  bw_bewley_mapping q q' c w s rt φ

/-- LS, p. 816: for a stationary `λ` of real balances, supply equals demand, `E m′/p = M/p`
(`Eâ(r) = φ`), iff `Ea(r) = 0` for the distribution of `a = â − φ`. -/
theorem ic_clearing {lam : Measure (ℝ × E)} [IsProbabilityMeasure lam] {h : ℝ → E → ℝ}
    (hI : Integrable (fun q => h q.1 q.2) lam) (φ : ℝ) :
    ∫ q, h q.1 q.2 ∂lam = φ ↔
      ∫ p, (h (p.1 - -φ) p.2 + -φ) ∂(lam.map (bw_shift (-φ))) = 0 :=
  eq_17_11 hI φ

/-- **Proposition 3** (LS, p. 816). A stationary equilibrium with interest on currency financed by
lump-sum taxation has the same allocation and interest rate as an equilibrium of Huggett's free
banking model with debt limit `φ = M/p`, the equilibrium real balances: the rate is `r̃`, the asset
policy is `g(q − φ) = h(q) − φ`, consumption agrees state by state, and the distribution is that
of real balances shifted by `−φ`. -/
theorem proposition_3 {H : BWEconomy E} (B : BWBewleyEqm H) :
    B.toHuggett.r = B.rt ∧
    (∀ q s, B.toHuggett.g (q - B.M / B.p) s = B.h q s - B.M / B.p) ∧
    (∀ q s, (1 + B.toHuggett.r) * (q - B.M / B.p) + H.e s - B.toHuggett.g (q - B.M / B.p) s =
      (1 + B.rt) * q + (H.e s - B.τ) - B.h q s) ∧
    B.toHuggett.lam = B.lam.map (bw_shift (-(B.M / B.p))) :=
  proposition_17_2_2 B

/-- LS, p. 817 (**back-solving**, steps 1–3): from a Huggett equilibrium with debt limit `φ > 0`
and rate `r` (step 2, `Ea(r) = 0`) and any money stock `M > 0`, the price level `p = M/φ`
(step 1) and the tax `τ = rM/p = rφ` (step 3) give an interest-on-currency equilibrium with real
balances `M/p = φ`. -/
theorem ic_backsolving {H : BWEconomy E} {φ : ℝ} (Q : BWHuggettEqm H φ) (hφ : 0 < φ) (M : ℝ)
    (hM : 0 < M) :
    (bw_backSolve Q hφ M hM).p = M / φ ∧ (bw_backSolve Q hφ M hM).rt = Q.r ∧
      (bw_backSolve Q hφ M hM).τ = Q.r * φ ∧
      (bw_backSolve Q hφ M hM).M / (bw_backSolve Q hφ M hM).p = φ :=
  bw_backsolving Q hφ M hM

/-- **LS, §18.13.2, p. 817**: the government budget and the budget of a household with zero real
balances imply `τ = rM/p ≤ ws(s)` for every realisation of `s`. -/
theorem ic_tax_le {H : BWEconomy E} (B : BWBewleyEqm H) (s : E) :
    B.rt * (B.M / B.p) ≤ H.e s :=
  bw_bewley_real_balances_le B s

/-- LS, p. 817: hence for `r > 0`, `M/p ≤ ws₁/r` (with `ws₁ = e(s₁)` the lowest income): the
largest level of real balances is the natural debt limit. -/
theorem ic_real_balances_le {H : BWEconomy E} (B : BWBewleyEqm H) (hr : 0 < B.rt) (s : E) :
    B.M / B.p ≤ H.e s / B.rt := by
  rw [le_div_iff₀ hr, mul_comm]
  exact ic_tax_le B s

/-- LS, p. 817: a rate is supported by paying interest on currency iff it is a Huggett
equilibrium rate for some debt limit `φ > 0` (Miao's `proposition_17_2_3_rates`). -/
theorem ic_rates (H : BWEconomy E) (r : ℝ) :
    (∃ B : BWBewleyEqm H, B.rt = r) ↔ ∃ φ, 0 < φ ∧ ∃ Q : BWHuggettEqm H φ, Q.r = r :=
  proposition_17_2_3_rates H r

/-- **Proposition 4** (LS, p. 818), conditional on the shape of the `Ea(r; φ)` curves (the
deferred monotonicity in `φ`, as in `proposition_2_highest`). In terms of a mean-asset function
`Ea(r; φ)`: every rate `r < ρ` supported by interest on currency (`Ea(r; φ) = 0` for some
`φ ≤ φ_nat`) is at most an equilibrium rate of the pure credit model with the natural debt
limit, and that rate is itself supported (with `φ = φ_nat`). -/
theorem proposition_4 {Ea : ℝ → ℝ → ℝ} {ρ r φ φnat : ℝ} (hmono : ∀ r, Antitone (Ea r))
    (hφ : φ ≤ φnat) (hr : r < ρ) (hcont : ContinuousOn (fun r => Ea r φnat) (Set.Ico r ρ))
    (hdiv : Tendsto (fun r => Ea r φnat) (𝓝[<] ρ) atTop) (heq : Ea r φ = 0) :
    ∃ rnat, r ≤ rnat ∧ rnat < ρ ∧ Ea rnat φnat = 0 :=
  proposition_2_highest hmono hφ hr hcont hdiv heq

/-- LS, p. 818: **Friedman's rule cannot be implemented**. In the i.i.d. cash-on-hand model with
non-degenerate income, a stationary distribution forces `r < ρ`; so no stationary equilibrium
pays real interest on currency at the rate `ρ`. -/
theorem ic_friedman {M : SIModel} (S : M.Solution) {lam : Measure ℝ}
    [IsProbabilityMeasure lam] (hsupp : lam (Set.Iio M.xmin) = 0) (hst : bw_cohStationary S lam)
    (hnd : ∀ c, ¬ ∀ᵐ y ∂M.law, y = c) {ρ : ℝ} (hρ : 0 < 1 + ρ) (hβ : M.β = 1 / (1 + ρ)) :
    M.R ≠ 1 + ρ := by
  intro hR
  have := proposition_2_rho S hsupp hst hnd hρ hβ hR
  exact lt_irrefl _ this

/-- LS, p. 819: `M_{t+1} = M_t(1 + g)` is `M_{t+1}/p_t = (M_t/p_{t−1})(p_{t−1}/p_t)(1 + g)`. -/
theorem ic_implicit_money {M M' p p₀ g : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) :
    M' = M * (1 + g) ↔ M' / p = M / p₀ * (p₀ / p) * (1 + g) :=
  bw_implicit_money hp hp₀

/-- LS, p. 819: a steady state with constant real balances and `p_{t−1}/p_t = 1 + r` gives
`1 + r = (1 + g)^{−1}`. -/
theorem ic_implicit_rate {M M' p p₀ g r : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) (hM : 0 < M)
    (hg : M' = M * (1 + g)) (hreal : M' / p = M / p₀) (hinfl : p / p₀ = 1 / (1 + r)) :
    1 + r = 1 / (1 + g) :=
  bw_implicit_rate hp hp₀ hM hg hreal hinfl

/-- LS, p. 819: with `r̃ = 0` and `τp_t = −gM_t`, the tax is `τ = −(M_t/p_{t−1})(1 + r)g`, which
with `1 + r = (1 + g)^{−1}` equals `τ = (M_t/p_{t−1})r`. -/
theorem ic_implicit_tax {τ M M' p p₀ g r : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) (hr : 0 < 1 + r)
    (hgov : eq_17_9 τ p M M' 0) (hg : M' = M * (1 + g)) (hg' : 1 + g = 1 / (1 + r))
    (hinfl : p₀ / p = 1 + r) : τ = -(g * M / p) ∧ τ = M / p₀ * r :=
  bw_implicit_tax hp hp₀ hr hgov hg hg' hinfl

/-- **LS, (18.13.1), p. 819**: with these taxes the budget is
`c + m_{t+1}/p_t ≤ (m_t/p_{t−1})(1 + r) + ws − (M_t/p_{t−1})r`, Aiyagari's budget with
`φ = M_t/p_{t−1}`. -/
theorem eq_18_13_1 {m m' p p₀ c w s M r : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀)
    (hinfl : p₀ / p = 1 + r) :
    (m' / p + c ≤ m / p + w * s - M / p₀ * r) ↔
      (c + m' / p ≤ (1 + r) * (m / p₀) + w * s - r * (M / p₀)) :=
  bw_implicit_budget hp hp₀ hinfl

/-- LS, p. 819: for `r > 0` the government retires currency, `M_{t+1} − M_t = −(r/(1 + r))M_t`,
and prices fall, `p_t/p_{t−1} = (1 + r)^{−1} < 1`: interest is paid through deflation. -/
theorem ic_implicit_deflation {M M' g r : ℝ} (hr : 0 < r) (hg : M' = M * (1 + g))
    (hg' : 1 + g = 1 / (1 + r)) : M' - M = -(r / (1 + r)) * M ∧ 1 / (1 + r) < 1 :=
  bw_implicit_deflation hr hg hg'

end LS.IncompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §18.14: precautionary savings

Ljungqvist and Sargent (LS), §18.14, pp. 820–822.

* `ps_two_period` (p. 820–821): in the two-period model, if `u′` is strictly decreasing and
  strictly convex (`u‴ > 0`) and next period's income `w₁` is random with mean `w̄₁` and not
  degenerate, the stochastic Euler equation forces strictly more saving than the deterministic
  one, `a₁ˢ > a₁ⁿ`. Strict convexity of `u′` follows from `u‴ > 0` (`ps_strictConvex_of_third`).
* `ps_quadratic_no_precaution` (footnote 18): with quadratic utility (`u′` affine) the two Euler
  equations coincide, so `a₁ˢ = a₁ⁿ`: no precautionary saving.
* `ps_footnote_17`: with `β(1 + r) = 1` and `T` periods left, constant consumption with
  `∑_{t<T} c/(1 + r)^t = Ω` is `c = (r/(1 + r))[1 − (1 + r)^{−T}]^{−1}Ω = MPC_T Ω`.
* `ps_hara_quadratic`, `ps_hara_cara`, `ps_hara_crra` (p. 821): the HARA constant
  `k = u‴u′/u″²` is `0` for quadratic, `1` for CARA and `(γ + 1)/γ > 1` for CRRA utility, with the
  derivatives computed (`ps_cara_derivs`, `ps_crra_derivs`).

The Carroll–Kimball concavity theorem (pp. 821–822) is a cited result, not proved in the text.
-/

namespace LS.IncompleteMarkets

open Finset

/-- LS, p. 821: if `u″ = (u′)′` has a strictly positive derivative `u‴` on `(0, ∞)` (and `u′` is
continuous there), then `u′` is strictly convex on `(0, ∞)`: marginal utility is convex. -/
theorem ps_strictConvex_of_third {du : ℝ → ℝ} (hc : ContinuousOn du (Set.Ioi 0))
    (h3 : ∀ x, 0 < x → 0 < (deriv^[2] du) x) : StrictConvexOn ℝ (Set.Ioi 0) du :=
  strictConvexOn_of_deriv2_pos (convex_Ioi 0) hc fun x hx => h3 x (by
    rw [interior_Ioi] at hx; exact hx)

/-- **LS, pp. 820–821 (the two-period precautionary saving argument)**. Let `u′` be strictly
decreasing and strictly convex on `(0, ∞)`, `β(1 + r) > 0`, `1 + r > 0`, and let next period's
income take the values `w₁ⱼ` with probabilities `pⱼ > 0` and mean `w̄₁`, not all equal. If `a₁ⁿ`
solves the deterministic Euler equation `u′[(1 + r)a₀ + w₀ − a] = β(1 + r)u′[(1 + r)a + w̄₁]` and
`a₁ˢ` the stochastic one `u′[(1 + r)a₀ + w₀ − a] = β(1 + r)E₀u′[(1 + r)a + w₁]` (all
consumptions positive), then `a₁ˢ > a₁ⁿ`. -/
theorem ps_two_period {m : ℕ} {du : ℝ → ℝ} (hanti : StrictAntiOn du (Set.Ioi 0))
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) du) {β R a0 w0 wbar an as : ℝ} (hβR : 0 < β * R)
    (hR : 0 < R) {p w1 : Fin m → ℝ} (hp : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1)
    (hmean : ∑ j, p j * w1 j = wbar) (hnd : ∃ j k, w1 j ≠ w1 k)
    (hc0n : 0 < R * a0 + w0 - an) (hc0s : 0 < R * a0 + w0 - as)
    (hc1n : 0 < R * an + wbar) (hc1s : ∀ j, 0 < R * as + w1 j)
    (heun : du (R * a0 + w0 - an) = β * R * du (R * an + wbar))
    (heus : du (R * a0 + w0 - as) = β * R * ∑ j, p j * du (R * as + w1 j)) :
    an < as := by
  have hsum : ∑ j, p j • (R * as + w1 j) = R * as + wbar := by
    simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← hmean]
    rw [← Finset.sum_mul, hp1]; ring
  have hc1s' : 0 < R * as + wbar := by
    rw [← hsum]
    obtain ⟨j, -⟩ := hnd
    exact Finset.sum_pos (fun j _ => by rw [smul_eq_mul]; exact mul_pos (hp j) (hc1s j))
      ⟨j, Finset.mem_univ _⟩
  -- strict Jensen: `u′(E x) < E u′(x)`
  have hjensen : du (R * as + wbar) < ∑ j, p j * du (R * as + w1 j) := by
    have h := hconv.map_sum_lt (t := Finset.univ) (w := p) (p := fun j => R * as + w1 j)
      (fun j _ => hp j) hp1 (fun j _ => hc1s j) (by
        obtain ⟨j, k, hjk⟩ := hnd
        exact ⟨j, Finset.mem_univ _, k, Finset.mem_univ _, fun h => hjk (by linarith)⟩)
    rw [hsum] at h
    simpa only [smul_eq_mul] using h
  by_contra hle
  have hle : as ≤ an := not_lt.1 hle
  -- `u′(c₀)` is increasing in saving
  have h1 : du (R * a0 + w0 - as) ≤ du (R * a0 + w0 - an) :=
    hanti.antitoneOn hc0n hc0s (by linarith)
  -- `u′(c₁)` is decreasing in saving
  have h2 : du (R * an + wbar) ≤ du (R * as + wbar) :=
    hanti.antitoneOn hc1s' hc1n (by nlinarith)
  have h3 : β * R * du (R * an + wbar) ≤ β * R * du (R * as + wbar) :=
    mul_le_mul_of_nonneg_left h2 hβR.le
  have h4 : β * R * du (R * as + wbar) < β * R * ∑ j, p j * du (R * as + w1 j) :=
    mul_lt_mul_of_pos_left hjensen hβR
  linarith

/-- **LS, footnote 18, p. 822 (quadratic utility: no precautionary saving)**. With
`u′(c) = α − κc`, `κ > 0`, the stochastic Euler equation `E u′[(1 + r)a + w₁] = u′[(1 + r)a + w̄₁]`
coincides with the deterministic one, and its solution is unique; hence `a₁ˢ = a₁ⁿ`. -/
theorem ps_quadratic_no_precaution {m : ℕ} {α κ β R a0 w0 wbar an as : ℝ} (hκ : 0 < κ)
    (hβR : 0 ≤ β * R) (hR : 0 < R) {p w1 : Fin m → ℝ} (hp1 : ∑ j, p j = 1)
    (hmean : ∑ j, p j * w1 j = wbar)
    (heun : α - κ * (R * a0 + w0 - an) = β * R * (α - κ * (R * an + wbar)))
    (heus : α - κ * (R * a0 + w0 - as) = β * R * ∑ j, p j * (α - κ * (R * as + w1 j))) :
    as = an := by
  have hE : ∑ j, p j * (α - κ * (R * as + w1 j)) = α - κ * (R * as + wbar) := by
    have : ∀ j, p j * (α - κ * (R * as + w1 j)) = (α - κ * R * as) * p j - κ * (p j * w1 j) :=
      fun j => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hmean]
    ring
  rw [hE] at heus
  have hcoef : 0 < κ + β * R * κ * R := by positivity
  have : (κ + β * R * κ * R) * (as - an) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- **LS, footnote 17, p. 821**: with `β(1 + r) = 1` and `T ≥ 1` periods left, constant
consumption with `∑_{t<T} c/(1 + r)^t = Ω` is `c = (r/(1 + r))[1 − (1 + r)^{−T}]^{−1}Ω`, so the
marginal propensity to consume `MPC_T` depends only on the horizon `T`. -/
theorem ps_footnote_17 {r c Ω : ℝ} (hr : 0 < r) {T : ℕ} (hT : 1 ≤ T)
    (h : ∑ t ∈ range T, c / (1 + r) ^ t = Ω) :
    c = r / (1 + r) * (1 - ((1 + r) ^ T)⁻¹)⁻¹ * Ω := by
  have h1r : (0 : ℝ) < 1 + r := by linarith
  set q := (1 + r)⁻¹ with hq
  have hq1 : q ≠ 1 := by
    rw [hq]; intro h; rw [inv_eq_one] at h; linarith
  have hqlt : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hqT : q ^ T < 1 := pow_lt_one₀ (inv_pos.2 h1r).le hqlt (by omega)
  have hsum : ∑ t ∈ range T, c / (1 + r) ^ t = c * ((q ^ T - 1) / (q - 1)) := by
    rw [← geom_sum_eq hq1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hq, inv_pow, div_eq_mul_inv]
  rw [hsum] at h
  have hqT' : ((1 + r) ^ T)⁻¹ = q ^ T := by rw [hq, inv_pow]
  rw [hqT', ← h]
  have hr' : r / (1 + r) = 1 - q := by rw [hq]; field_simp; ring
  rw [hr']
  have h1 : q - 1 ≠ 0 := sub_ne_zero.2 hq1
  have h2 : 1 - q ^ T ≠ 0 := by linarith
  have h3 : q ^ T - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **LS, p. 821 (quadratic utility)**: for `u(c) = −(c̄ − c)²/2`, `u′ = c̄ − c`, `u″ = −1`,
`u‴ = 0`, so the HARA constant `k = u‴u′/u″²` is `0`. -/
theorem ps_hara_quadratic (cbar c : ℝ) :
    HasDerivAt (fun x => -(cbar - x) ^ 2 / 2) (cbar - c) c ∧
      HasDerivAt (fun x => cbar - x) (-1) c ∧ HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 c ∧
      0 * (cbar - c) / (-1 : ℝ) ^ 2 = 0 := by
  have h1 : HasDerivAt (fun x : ℝ => cbar - x) (-1) c := by
    simpa using (hasDerivAt_id c).const_sub cbar
  refine ⟨?_, h1, hasDerivAt_const c _, by simp⟩
  have := ((h1.pow 2).neg).div_const 2
  convert this using 1
  push_cast
  ring

/-- The derivatives of CARA utility `u(c) = −e^{−αc}/α`: `u′ = e^{−αc}`, `u″ = −αe^{−αc}`,
`u‴ = α²e^{−αc}`. -/
theorem ps_cara_derivs {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    HasDerivAt (fun x => -Real.exp (-α * x) / α) (Real.exp (-α * c)) c ∧
      HasDerivAt (fun x => Real.exp (-α * x)) (-α * Real.exp (-α * c)) c ∧
      HasDerivAt (fun x => -α * Real.exp (-α * x)) (α ^ 2 * Real.exp (-α * c)) c := by
  have hlin : HasDerivAt (fun x : ℝ => -α * x) (-α) c := by
    simpa using (hasDerivAt_id c).const_mul (-α)
  have he : HasDerivAt (fun x => Real.exp (-α * x)) (Real.exp (-α * c) * (-α)) c :=
    hlin.exp
  refine ⟨?_, ?_, ?_⟩
  · have := (he.neg).div_const α
    convert this using 1
    field_simp
  · convert he using 1; ring
  · convert he.const_mul (-α) using 1; ring

/-- **LS, p. 821 (CARA)**: with `u′ = e^{−αc}`, `u″ = −αe^{−αc}`, `u‴ = α²e^{−αc}`, `k = 1`. -/
theorem ps_hara_cara {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    α ^ 2 * Real.exp (-α * c) * Real.exp (-α * c) / (-α * Real.exp (-α * c)) ^ 2 = 1 := by
  have he : Real.exp (-α * c) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- The derivatives of CRRA marginal utility `u′(c) = c^{−γ}` (`c > 0`):
`u″ = −γc^{−γ−1}`, `u‴ = γ(γ + 1)c^{−γ−2}`. -/
theorem ps_crra_derivs (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x => x ^ (-γ)) (-γ * c ^ (-γ - 1)) c ∧
      HasDerivAt (fun x => -γ * x ^ (-γ - 1)) (γ * (γ + 1) * c ^ (-γ - 2)) c := by
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hc.ne'), ?_⟩
  have h := (Real.hasDerivAt_rpow_const (p := -γ - 1) (Or.inl hc.ne')).const_mul (-γ)
  convert h using 1
  rw [show -γ - 1 - 1 = -γ - 2 by ring]
  ring

/-- **LS, p. 821 (CRRA)**: with `u′ = c^{−γ}`, `u″ = −γc^{−γ−1}`, `u‴ = γ(γ + 1)c^{−γ−2}`,
`k = u‴u′/u″² = (γ + 1)/γ`, which exceeds `1` for `γ > 0`. -/
theorem ps_hara_crra {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    γ * (γ + 1) * c ^ (-γ - 2) * c ^ (-γ) / (-γ * c ^ (-γ - 1)) ^ 2 = (γ + 1) / γ ∧
      1 < (γ + 1) / γ := by
  have e1 : c ^ (-γ - 2) * c ^ (-γ) = (c ^ (-γ - 1)) ^ 2 := by
    rw [← Real.rpow_add hc, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1; push_cast; ring
  have hpos : 0 < c ^ (-γ - 1) := Real.rpow_pos_of_pos hc _
  refine ⟨?_, by rw [lt_div_iff₀ hγ]; linarith⟩
  rw [mul_assoc, e1]
  field_simp

end LS.IncompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §18.15: models with fluctuating aggregate variables (Krusell–Smith)

Ljungqvist and Sargent (LS), §18.15, pp. 822–826.

* `eq_18_15_2`: the Aiyagari budget `c + k′ = r̃k + ws + (1 − δ)k` is (18.2.2) with `r = r̃ − δ`.
* `eq_18_15_3`: with `F(K, N) = K^αN^{1−α}`, `r̃ = α(K/N)^{α−1}` and `w = (1 − α)(K/N)^α` are the
  marginal products, and they exhaust output, `r̃K + wN = F(K, N)` (`ks_product_exhaustion`).
* `eq_18_15_7`: with the aggregate shock `z`, `r̃ = zα(K/N)^{α−1}` and `w = z(1 − α)(K/N)^α` are the
  marginal products of `zF`.
* `ks_labour_constant` (footnote 21): if the `s`-marginal of `λ_t` is the invariant distribution
  of `s`, `N_t = ∑ λ_t(k, s)s` is constant.
* The recursive competitive equilibrium (p. 825): Miao's `BWRecEqm` (value function, decision
  rule `k′ = f(k, s; λ, z)`, prices and a law of motion `H` generated by `f`), non-vacuous
  (`ks_rce_example`).
* The Krusell–Smith algorithm (pp. 825–826): the first moment is `K` (`ks_first_moment`); if the
  simulated aggregate path obeys the perceived log-linear law exactly, least squares returns its
  coefficients, so they are a fixed point of the iteration (`ks_consistent_of_exact`).

The approximate-aggregation findings and the wealth-distribution comparisons are numerical.
-/

namespace LS.IncompleteMarkets

open MeasureTheory
open Miao.IncompleteMarkets

/-- **LS, (18.15.2), p. 823**: `c + k′ = r̃k + ws + (1 − δ)k` is the budget (18.2.2) with
`a ≡ k` and `r = r̃ − δ`. -/
theorem eq_18_15_2 (c k k' rt w s δ : ℝ) :
    c + k' = rt * k + w * s + (1 - δ) * k ↔ c + k' = (1 + (rt - δ)) * k + w * s := by
  constructor <;> intro h <;> linarith

/-- **LS, (18.15.3a)–(18.15.3b), p. 823**: for `F(K, N) = K^αN^{1−α}` (Miao's `ay_cdF 1 α`),
`r̃ = ∂F/∂K = α(K/N)^{α−1}` and `w = ∂F/∂N = (1 − α)(K/N)^α`. -/
theorem eq_18_15_3 (α : ℝ) {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    HasDerivAt (fun k => ay_cdF 1 α (k, N)) (α * (K / N) ^ (α - 1)) K ∧
      HasDerivAt (fun l => ay_cdF 1 α (K, l)) ((1 - α) * (K / N) ^ α) N := by
  obtain ⟨h1, h2⟩ := eq_18_2_5 1 α hK hN
  refine ⟨?_, ?_⟩
  · convert h1 using 1; simp [ay_cdFK]
  · convert h2 using 1; simp [ay_cdFL]

/-- LS, p. 823: with constant returns, factor payments exhaust output,
`r̃K + wN = K^αN^{1−α}`. -/
theorem ks_product_exhaustion (α : ℝ) {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    α * (K / N) ^ (α - 1) * K + (1 - α) * (K / N) ^ α * N = K ^ α * N ^ (1 - α) := by
  have hKN : 0 < K / N := div_pos hK hN
  have e1 : (K / N) ^ (α - 1) * K = (K / N) ^ α * N := by
    rw [Real.rpow_sub hKN, Real.rpow_one]
    field_simp
  have e2 : (K / N) ^ α * N = K ^ α * N ^ (1 - α) := by
    rw [Real.div_rpow hK.le hN.le, Real.rpow_sub hN, Real.rpow_one]
    field_simp
  calc α * (K / N) ^ (α - 1) * K + (1 - α) * (K / N) ^ α * N
      = α * ((K / N) ^ (α - 1) * K) + (1 - α) * ((K / N) ^ α * N) := by ring
    _ = K ^ α * N ^ (1 - α) := by rw [e1, e2]; ring

/-- **LS, (18.15.7b)–(18.15.7c), p. 824**: with the aggregate productivity shock `z`,
`r̃(K, N, z) = zα(K/N)^{α−1}` and `w(K, N, z) = z(1 − α)(K/N)^α` are the marginal products of
`zK^αN^{1−α}`. -/
theorem eq_18_15_7 (α z : ℝ) {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    HasDerivAt (fun k => z * ay_cdF 1 α (k, N)) (z * (α * (K / N) ^ (α - 1))) K ∧
      HasDerivAt (fun l => z * ay_cdF 1 α (K, l)) (z * ((1 - α) * (K / N) ^ α)) N := by
  obtain ⟨h1, h2⟩ := eq_18_15_3 α hK hN
  exact ⟨h1.const_mul z, h2.const_mul z⟩

/-- **LS, (18.15.5)/(18.15.9) and footnote 21, p. 824**: if the `s`-marginal of the distribution
`λ_t(k, s)` is the invariant distribution `ξ` of `s`, aggregate labour
`N_t = ∑_{k, s} λ_t(k, s)s = ∑_s ξ(s)s` is the same at every date. -/
theorem ks_labour_constant {n m : ℕ} (lam : ℕ → Fin n × Fin m → ℝ) (sbar xi : Fin m → ℝ)
    (hmarg : ∀ t s, ∑ k, lam t (k, s) = xi s) (t : ℕ) :
    ∑ x, lam t x * sbar x.2 = ∑ s, xi s * sbar s := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only
  rw [← Finset.sum_mul, hmarg]

/-- **LS, Definition, p. 825**: a recursive competitive equilibrium of the economy with aggregate
shocks (Miao's `BWRecEqm`: price functions, a value function, a decision rule and a law of
motion for `λ` generated by the decision rule) exists in a concrete economy: the definition is
not vacuous. -/
theorem ks_rce_example : Nonempty (BWRecEqm bw_aggExample) := ⟨bw_recEqm_example⟩

/-- LS, p. 825: the first moment of the capital distribution is aggregate capital `K`. -/
theorem ks_first_moment {L : Type*} [MeasurableSpace L] (I : ℕ) (lam : Measure (ℝ × L)) :
    bw_moments (I + 1) lam 0 = bw_aggK lam :=
  bw_moments_first I lam

/-- LS, pp. 825–826 (the Krusell–Smith iteration): if the simulated aggregate capital path obeys
the perceived law `ln K_{t+1} = b_{0z} + b_{1z} ln K_t` exactly and `ln K_t` varies within each
`z`-subsample, least squares returns `(b₀, b₁)`: the guess is a fixed point. -/
theorem ks_consistent_of_exact {Z : Type*} [DecidableEq Z]
    {sim : (Z → ℝ) → (Z → ℝ) → ℕ → ℝ} {zs : ℕ → Z} {T0 T : ℕ} {b0 b1 : Z → ℝ}
    (hlaw : ∀ t, T0 ≤ t → t < T → sim b0 b1 (t + 1) = bw_ksLaw b0 b1 (zs t) (sim b0 b1 t))
    (hvar : ∀ z, ∑ t ∈ bw_ksSample zs T0 T z,
      (Real.log (sim b0 b1 t) - bw_mean (bw_ksSample zs T0 T z)
        (fun t => Real.log (sim b0 b1 t))) ^ 2 ≠ 0) :
    bw_ksConsistent sim zs T0 T b0 b1 :=
  bw_ks_fixed_point_of_exact hlaw hvar

end LS.IncompleteMarkets

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 18.1–18.7

Ljungqvist and Sargent (LS), Chapter 18, Exercises, pp. 827–835. The analytic parts:

* **18.1** (random discount factor): the three coupled Bellman equations
  `v(β̄ᵢ, a, s) = max {u(c) + β̄ᵢ ∑ⱼ∑_{s′} Pᵢⱼ P(s, s′)v(β̄ⱼ, a′, s′)}` on a grid
  (`ex181Bellman`); they have a unique solution and value iteration converges, because the
  operator contracts with modulus `max β̄ᵢ < 1` (`exercise_18_1_a`, `exercise_18_1_b`).
* **18.2(a)** (Bertola's mobility costs): the Bellman equation with the move/stay choice
  (`ex182Bellman`, `exercise_18_2_a`); in a good job, moving is strictly dominated
  (`exercise_18_2_a_good`). Parts (b)–(d) are Matlab computations.
* **18.3** (unemployment): the employed value in closed form and the reservation-wage property
  (`exercise_18_3_a`), the difference equation and the stationary condition
  `λ(1 − U) = f(U)[1 − F(w̄)]U` (`exercise_18_3_b`, `exercise_18_3_b_unit`), the stationary
  equilibrium (`Ex183Eqm`, with the degenerate equilibrium `U = 1` forced by `f(1) = 0`,
  `exercise_18_3_c`).
* **18.4** (asset insurance): the Bellman equation including the income `y` (`ex184Bellman`,
  `exercise_18_4_bellman`; the printed equation drops `y`, `exercise_18_4_printed`), the
  identity `ν = Y + τ` for a balanced insurance budget (`exercise_18_4_budget`) and the
  stationary equilibrium (`Ex184Eqm`, `exercise_18_4_example`).
* **18.5** (Acemoglu–Shimer): the four coupled Bellman equations (`ex185Bellman`,
  `exercise_18_5_a`) with the upgrade probability of part (c) (`exercise_18_5_c`, reducing to
  part (a) at `δ_upgrade = 0`), and the stationary equilibrium (`Ex185Eqm`, `exercise_18_5_b`).
* **18.6** (gluing equilibria): (a) Huggett's equilibrium (Miao's `BWHuggettEqm`); (b) `F` is
  the CDF of the asset marginal of `Λ` (`exercise_18_6_b`); (e) a Bewley equilibrium with valued
  fiat money (`exercise_18_6_e`); (f) the inverse probability integral transform: `G⁻¹(i)`, `i`
  uniform on `(0, 1)`, has CDF `G` (`exercise_18_6_f_quantile`), the transfer
  `T̃ = G⁻¹ − F⁻¹` moves the distribution from `F` to `G` preserving ranks (`exercise_18_6_f`);
  with the printed `a_B = (1 + r₀)a_H + T̃` it fails (`exercise_18_6_f_printed_false`), and the
  transfer `T̃ = G⁻¹ − (1 + r₀)F⁻¹` repairs it (`exercise_18_6_f_corrected`).
* **18.7** (real bills): (a) `A_{t+1} = (M_{t+1} − M₀)/p`, (b) market clearing at the original
  price level for every purchase sequence, (c) `p = M₀/Ea(0)` rises with `M₀` and does not
  depend on `M_t`, `t ≥ 1` (`exercise_18_7_a`, `exercise_18_7_b`, `exercise_18_7_c`).
-/

namespace LS.IncompleteMarkets

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology
open Miao.IncompleteMarkets

/-! ### Exercise 18.1 -/

/-- The data of Exercise 18.1: an asset grid `A`, the discount-factor values `β̄ᵢ` with the
`k`-state chain `Pβ`, employment values `s̄` with the chain `P`. -/
structure Ex181 (n k m : ℕ) where
  A : Fin n → ℝ
  βbar : Fin k → ℝ
  Pβ : Matrix (Fin k) (Fin k) ℝ
  sbar : Fin m → ℝ
  P : Matrix (Fin m) (Fin m) ℝ
  u : ℝ → ℝ
  w : ℝ
  r : ℝ

namespace Ex181

variable {n k m : ℕ}

/-- Feasible asset choices (nonnegative consumption). The state is `(a, (βᵢ, s))`. -/
noncomputable def feas (D : Ex181 n k m) (x : Fin n × (Fin k × Fin m)) : Finset (Fin n) :=
  {a' | D.A a' ≤ (1 + D.r) * D.A x.1 + D.w * D.sbar x.2.2}

/-- The return `u((1 + r)a + ws − a′)`. -/
noncomputable def ret (D : Ex181 n k m) (x : Fin n × (Fin k × Fin m)) (a' : Fin n) : ℝ :=
  D.u ((1 + D.r) * D.A x.1 + D.w * D.sbar x.2.2 - D.A a')

/-- The discounted transition weights `1[h′ = a′] β̄ᵢ Pβ(i, j) P(s, s′)`. -/
noncomputable def kern (D : Ex181 n k m) (x : Fin n × (Fin k × Fin m)) (a' : Fin n)
    (y : Fin n × (Fin k × Fin m)) : ℝ :=
  if y.1 = a' then D.βbar x.2.1 * (D.Pβ x.2.1 y.2.1 * D.P x.2.2 y.2.2) else 0

end Ex181

/-- The Bellman operator of Exercise 18.1: for each value `β̄ᵢ` of the discount factor one
Bellman equation, the `k` (= three) equations coupled through `Pβ`. -/
noncomputable def ex181Bellman {n k m : ℕ} (D : Ex181 n k m)
    (hfeas : ∀ x, (D.feas x).Nonempty) :
    (Fin n × (Fin k × Fin m) → ℝ) → Fin n × (Fin k × Fin m) → ℝ :=
  fbBellman D.feas hfeas D.ret D.kern

/-- The product chain of `(β, s)` has rows summing to one. -/
theorem ex181_prod_rowsum {k m : ℕ} {Pβ : Matrix (Fin k) (Fin k) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} (hPβ : sgStochastic Pβ) (hP : sgStochastic P)
    (i : Fin k) (s : Fin m) : ∑ y : Fin k × Fin m, Pβ i y.1 * P s y.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hP.2, mul_one, hPβ.2]

/-- **LS, Exercise 18.1, p. 827**: if `0 ≤ β̄ᵢ ≤ β̄ < 1`, `Pβ`, `P` are stochastic and some grid
point is affordable in every state, the coupled Bellman equations have a unique solution. -/
theorem exercise_18_1_a {n k m : ℕ} (D : Ex181 n k m) (hfeas : ∀ x, (D.feas x).Nonempty)
    (hPβ : sgStochastic D.Pβ) (hP : sgStochastic D.P) {βmax : ℝ}
    (hb0 : 0 ≤ βmax) (hβ0 : ∀ i, 0 ≤ D.βbar i) (hβ : ∀ i, D.βbar i ≤ βmax) (hβ1 : βmax < 1) :
    ∃! v, ex181Bellman D hfeas v = v := by
  refine fb_exists_unique D.feas hfeas D.ret D.kern (fun x a y => ?_) hb0 hβ1 fun x a => ?_
  · exact fb_grid_kern_nonneg (q := fun y : Fin k × Fin m => D.Pβ x.2.1 y.1 * D.P x.2.2 y.2)
      (hβ0 _) (fun y => mul_nonneg (hPβ.1 _ _) (hP.1 _ _)) y
  · have h := fb_grid_kern_mass (S := Fin k × Fin m) a (D.βbar x.2.1)
      fun y => D.Pβ x.2.1 y.1 * D.P x.2.2 y.2
    simp only [Ex181.kern]
    rw [h, ex181_prod_rowsum hPβ hP, mul_one]
    exact hβ _

/-- **LS, Exercise 18.1, p. 828 (the algorithm)**: iterating on the coupled Bellman equations
from any initial guess converges to their solution (value iteration). -/
theorem exercise_18_1_b {n k m : ℕ} (D : Ex181 n k m) (hfeas : ∀ x, (D.feas x).Nonempty)
    (hPβ : sgStochastic D.Pβ) (hP : sgStochastic D.P) {βmax : ℝ}
    (hb0 : 0 ≤ βmax) (hβ0 : ∀ i, 0 ≤ D.βbar i) (hβ : ∀ i, D.βbar i ≤ βmax) (hβ1 : βmax < 1)
    (v₀ : Fin n × (Fin k × Fin m) → ℝ) :
    ∃ v, ex181Bellman D hfeas v = v ∧
      Tendsto (fun j => (ex181Bellman D hfeas)^[j] v₀) atTop (𝓝 v) := by
  refine fb_value_iteration D.feas hfeas D.ret D.kern (fun x a y => ?_) hb0 hβ1 (fun x a => ?_) v₀
  · exact fb_grid_kern_nonneg (q := fun y : Fin k × Fin m => D.Pβ x.2.1 y.1 * D.P x.2.2 y.2)
      (hβ0 _) (fun y => mul_nonneg (hPβ.1 _ _) (hP.1 _ _)) y
  · have h := fb_grid_kern_mass (S := Fin k × Fin m) a (D.βbar x.2.1)
      fun y => D.Pβ x.2.1 y.1 * D.P x.2.2 y.2
    simp only [Ex181.kern]
    rw [h, ex181_prod_rowsum hPβ hP, mul_one]
    exact hβ _

/-! ### Exercise 18.2 -/

/-- The data of Exercise 18.2 (Bertola): an asset grid `A ≥ 0`, gross return `R`, wages
`w_g > w_b`, persistence `p`, moving cost `m`. Wage state `0` is the good wage, `1` the bad. -/
structure Ex182 (n : ℕ) where
  A : Fin n → ℝ
  R : ℝ
  wg : ℝ
  wb : ℝ
  p : ℝ
  mc : ℝ
  β : ℝ
  u : ℝ → ℝ

namespace Ex182

variable {n : ℕ}

/-- The wage in state `ω` (`0` good, `1` bad). -/
def wage (D : Ex182 n) (ω : Fin 2) : ℝ := if ω = 0 then D.wg else D.wb

/-- Income given the move decision: a mover pays `m` and starts a new job paying `w_g`. -/
def income (D : Ex182 n) (ω : Fin 2) (move : Bool) : ℝ :=
  if move then D.wg - D.mc else D.wage ω

/-- The wage state from which next period's wage is drawn: a mover's new job is a good job. -/
def source (ω : Fin 2) (move : Bool) : Fin 2 := if move then 0 else ω

/-- The wage transition `Prob(ω′ | ω) = p` if `ω′ = ω`, `1 − p` otherwise. -/
def trans (D : Ex182 n) (ω ω' : Fin 2) : ℝ := if ω' = ω then D.p else 1 - D.p

/-- Feasible choices `(move, A′)` with `c = RA + income − A′ ≥ 0`. -/
noncomputable def feas (D : Ex182 n) (x : Fin n × Fin 2) : Finset (Bool × Fin n) :=
  {a | D.A a.2 ≤ D.R * D.A x.1 + D.income x.2 a.1}

/-- The return `u(RA + income − A′)`. -/
noncomputable def ret (D : Ex182 n) (x : Fin n × Fin 2) (a : Bool × Fin n) : ℝ :=
  D.u (D.R * D.A x.1 + D.income x.2 a.1 - D.A a.2)

/-- Transition weights `β 1[A″ = A′] Prob(ω′ | source)`. -/
noncomputable def kern (D : Ex182 n) (x : Fin n × Fin 2) (a : Bool × Fin n)
    (y : Fin n × Fin 2) : ℝ :=
  if y.1 = a.2 then D.β * D.trans (source x.2 a.1) y.2 else 0

end Ex182

/-- **LS, Exercise 18.2(a), p. 828**: the worker's Bellman equation
`v(A, w) = max_{I ∈ {0, 1}, A′ ≥ 0} {u(RA + w_I − mI − A′) + β E[v(A′, w′) | w_I]}`, where a mover
(`I = 1`) earns `w_g − m` and draws next period's wage from the good state. -/
noncomputable def ex182Bellman {n : ℕ} (D : Ex182 n) (hfeas : ∀ x, (D.feas x).Nonempty) :
    (Fin n × Fin 2 → ℝ) → Fin n × Fin 2 → ℝ :=
  fbBellman D.feas hfeas D.ret D.kern

/-- **LS, Exercise 18.2(a)**: with `0 ≤ β < 1`, `0 ≤ p ≤ 1` and a feasible choice in every
state, the worker's Bellman equation has a unique solution, attained by a decision rule
(`fb_attained`), and value iteration converges to it (`fb_value_iteration`). -/
theorem exercise_18_2_a {n : ℕ} (D : Ex182 n) (hfeas : ∀ x, (D.feas x).Nonempty)
    (hβ0 : 0 ≤ D.β) (hβ1 : D.β < 1) (hp0 : 0 ≤ D.p) (hp1 : D.p ≤ 1) :
    ∃! v, ex182Bellman D hfeas v = v := by
  have hq : ∀ ω j, 0 ≤ D.trans ω j := fun ω j => by
    simp only [Ex182.trans]; split_ifs <;> linarith
  have hsum : ∀ ω, ∑ j, D.trans ω j = 1 := fun ω => by
    simp only [Ex182.trans, Fin.sum_univ_two]
    fin_cases ω <;> simp
  refine fb_exists_unique D.feas hfeas D.ret D.kern (fun x a y => ?_) hβ0 hβ1 fun x a => ?_
  · exact fb_grid_kern_nonneg hβ0 (hq _) y
  · simp only [Ex182.kern]
    rw [fb_grid_kern_mass, hsum, mul_one]

/-- **LS, Exercise 18.2(a)**: in a good job moving is strictly dominated. For `u` strictly
increasing and any continuation `v`, at `w = w_g` the objective of moving with `A′` is strictly
below that of staying with the same `A′`: the mover pays `m` for the wage he already has. -/
theorem exercise_18_2_a_good {n : ℕ} (D : Ex182 n) (hu : StrictMono D.u) (hm : 0 < D.mc)
    (v : Fin n × Fin 2 → ℝ) (A : Fin n) (A' : Fin n) :
    D.ret (A, 0) (true, A') + ∑ y, D.kern (A, 0) (true, A') y * v y <
      D.ret (A, 0) (false, A') + ∑ y, D.kern (A, 0) (false, A') y * v y := by
  have hk : ∀ y, D.kern (A, 0) (true, A') y = D.kern (A, 0) (false, A') y := fun y => by
    simp [Ex182.kern, Ex182.source]
  simp only [hk]
  have : D.ret (A, 0) (true, A') < D.ret (A, 0) (false, A') := by
    simp only [Ex182.ret, Ex182.income, Ex182.wage]
    apply hu
    simp only [ite_true, Bool.false_eq_true, ite_false]
    linarith
  linarith

/-! ### Exercise 18.3 -/

/-- **LS, Exercise 18.3(a), p. 829**: the Bellman equation of an employed worker,
`V_e(w) = w + β[(1 − λ)V_e(w) + λV_u]`, gives `V_e(w) = (w + βλV_u)/(1 − β(1 − λ))`. -/
theorem exercise_18_3_a_ve {β lam Vu Ve w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl0 : 0 ≤ lam)
    (h : Ve = w + β * ((1 - lam) * Ve + lam * Vu)) :
    Ve = (w + β * lam * Vu) / (1 - β * (1 - lam)) := by
  have hd : 0 < 1 - β * (1 - lam) := by nlinarith
  rw [eq_div_iff hd.ne']
  linarith

/-- **LS, Exercise 18.3(a)**: the **reservation-wage property**. With `V_e` as above, accepting
(`V_e(w) ≥ V_u`) is optimal iff `w ≥ w̄ = (1 − β)V_u`. -/
theorem exercise_18_3_a {β lam Vu w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl0 : 0 ≤ lam) :
    Vu ≤ (w + β * lam * Vu) / (1 - β * (1 - lam)) ↔ (1 - β) * Vu ≤ w := by
  have hd : 0 < 1 - β * (1 - lam) := by nlinarith
  rw [le_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- LS, Exercise 18.3(b): the law of motion of the unemployment rate,
`U_{t+1} = U_t + λ(1 − U_t) − f(U_t)[1 − F(w̄)]U_t`. -/
def ex183Next (lam : ℝ) (f : ℝ → ℝ) (Fbar U : ℝ) : ℝ := U + lam * (1 - U) - f U * (1 - Fbar) * U

/-- **LS, Exercise 18.3(b), p. 829**: `U` is a stationary point of the difference equation iff
`λ(1 − U) = f(U)[1 − F(w̄)]U`. -/
theorem exercise_18_3_b (lam : ℝ) (f : ℝ → ℝ) (Fbar U : ℝ) :
    ex183Next lam f Fbar U = U ↔ lam * (1 - U) = f U * (1 - Fbar) * U := by
  simp only [ex183Next]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 18.3(b): with `λ, f(U), F(w̄) ∈ [0, 1]` the difference equation maps `[0, 1]`
into itself. -/
theorem exercise_18_3_b_unit {lam : ℝ} {f : ℝ → ℝ} {Fbar U : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hf0 : 0 ≤ f U) (hf1 : f U ≤ 1) (hF0 : 0 ≤ Fbar) (hF1 : Fbar ≤ 1) (hU0 : 0 ≤ U)
    (hU1 : U ≤ 1) : 0 ≤ ex183Next lam f Fbar U ∧ ex183Next lam f Fbar U ≤ 1 := by
  simp only [ex183Next]
  have h1 : 0 ≤ f U * (1 - Fbar) := mul_nonneg hf0 (by linarith)
  have h2 : f U * (1 - Fbar) ≤ 1 := by nlinarith
  constructor <;> nlinarith [mul_nonneg h1 hU0, mul_nonneg hl0 (sub_nonneg.2 hU1)]

/-- The unemployed worker's Bellman equation with a finite offer distribution (wages `wv j`
with probabilities `q j`), offer probability `μ`, and `V_e(w) = (w + βλV_u)/(1 − β(1 − λ))`:
`V_u = β[μ ∑ⱼ qⱼ max(V_e(wⱼ), V_u) + (1 − μ)V_u]`. -/
def ex183Vu {J : ℕ} (β lam mu : ℝ) (q wv : Fin J → ℝ) (Vu : ℝ) : Prop :=
  Vu = β * (mu * ∑ j, q j * max ((wv j + β * lam * Vu) / (1 - β * (1 - lam))) Vu +
    (1 - mu) * Vu)

/-- **LS, Exercise 18.3(c), p. 829**: a **stationary equilibrium**: an unemployment rate
`U ∈ [0, 1]`, the value `V_u` of the unemployed with offer probability `μ = f(U)`, the
reservation wage `w̄ = (1 − β)V_u`, and the stationary condition with
`F(w̄) = ∑_{wⱼ < w̄} qⱼ`. -/
structure Ex183Eqm {J : ℕ} (β lam : ℝ) (f : ℝ → ℝ) (q wv : Fin J → ℝ) where
  U : ℝ
  Vu : ℝ
  wbar : ℝ
  U_mem : U ∈ Set.Icc (0 : ℝ) 1
  value : ex183Vu β lam (f U) q wv Vu
  reservation : wbar = (1 - β) * Vu
  stationary : lam * (1 - U) = f U * (1 - ∑ j ∈ ({j | wv j < wbar} : Finset (Fin J)), q j) * U

/-- **LS, Exercise 18.3(c)**: since `f(1) = 0`, `U = 1` (no offers, everyone unemployed, `V_u = 0`,
`w̄ = 0`) is always a stationary equilibrium: the stationary condition has the degenerate root
`U = 1` besides any interior one. -/
theorem exercise_18_3_c {J : ℕ} (β lam : ℝ) {f : ℝ → ℝ} (hf1 : f 1 = 0) (q wv : Fin J → ℝ) :
    ∃ E : Ex183Eqm β lam f q wv, E.U = 1 := by
  refine ⟨⟨1, 0, 0, ⟨zero_le_one, le_rfl⟩, ?_, by ring, ?_⟩, rfl⟩
  · simp [ex183Vu, hf1]
  · simp [hf1]

/-! ### Exercise 18.4 -/

/-- The data of Exercise 18.4: capital grid `K ≥ 0`, income `y`, curvature `α`, tax `τ`,
insurance `g`, returns `x̄₀ > 1 > x̄₁` (state `0` good, `1` bad) with chain `P`. -/
structure Ex184 (n : ℕ) where
  K : Fin n → ℝ
  y : ℝ
  α : ℝ
  τ : ℝ
  g : ℝ
  xbar : Fin 2 → ℝ
  P : Matrix (Fin 2) (Fin 2) ℝ
  β : ℝ
  u : ℝ → ℝ

namespace Ex184

variable {n : ℕ}

/-- Resources `y + max(x, g)k^α − τ`. -/
noncomputable def res (D : Ex184 n) (x : Fin n × Fin 2) : ℝ :=
  D.y + max (D.xbar x.2) D.g * D.K x.1 ^ D.α - D.τ

/-- Feasible `k′` with `c ≥ 0`. -/
noncomputable def feas (D : Ex184 n) (x : Fin n × Fin 2) : Finset (Fin n) :=
  {a | D.K a ≤ D.res x}

/-- The return `u(y + max(x, g)k^α − k′ − τ)`. -/
noncomputable def ret (D : Ex184 n) (x : Fin n × Fin 2) (a : Fin n) : ℝ :=
  D.u (D.res x - D.K a)

/-- Transition weights `β 1[k″ = k′] P(x, x′)`. -/
noncomputable def kern (D : Ex184 n) (x : Fin n × Fin 2) (a : Fin n) (y : Fin n × Fin 2) : ℝ :=
  if y.1 = a then D.β * D.P x.2 y.2 else 0

/-- Average output `Y = ∑ x k^α λ(k, x)`. -/
noncomputable def output (D : Ex184 n) (lam : Fin n × Fin 2 → ℝ) : ℝ :=
  ∑ z, D.xbar z.2 * D.K z.1 ^ D.α * lam z

/-- The average return including insurance, `ν = x̄₀∑k^αλ(k, x₀) + max(g, x̄₁)∑k^αλ(k, x₁)`. -/
noncomputable def nu (D : Ex184 n) (lam : Fin n × Fin 2 → ℝ) : ℝ :=
  D.xbar 0 * ∑ k, D.K k ^ D.α * lam (k, 0) + max D.g (D.xbar 1) * ∑ k, D.K k ^ D.α * lam (k, 1)

/-- The government's insurance payments `max(0, g − x̄₁)∑k^αλ(k, x₁)`. -/
noncomputable def payout (D : Ex184 n) (lam : Fin n × Fin 2 → ℝ) : ℝ :=
  max 0 (D.g - D.xbar 1) * ∑ k, D.K k ^ D.α * lam (k, 1)

end Ex184

/-- **LS, Exercise 18.4, p. 830, corrected**: the household's Bellman operator
`v(k, x) = max_{k′} {u(y + max(x, g)k^α − k′ − τ) + β∑_{x′} v(k′, x′)P(x, x′)}`, including the
income `y` of the budget constraint (which the printed equation omits). -/
noncomputable def ex184Bellman {n : ℕ} (D : Ex184 n) (hfeas : ∀ x, (D.feas x).Nonempty) :
    (Fin n × Fin 2 → ℝ) → Fin n × Fin 2 → ℝ :=
  fbBellman D.feas hfeas D.ret D.kern

/-- **LS, Exercise 18.4**: the (corrected) Bellman equation has a unique solution. -/
theorem exercise_18_4_bellman {n : ℕ} (D : Ex184 n) (hfeas : ∀ x, (D.feas x).Nonempty)
    (hP : sgStochastic D.P) (hβ0 : 0 ≤ D.β) (hβ1 : D.β < 1) :
    ∃! v, ex184Bellman D hfeas v = v := by
  refine fb_exists_unique D.feas hfeas D.ret D.kern (fun x a y => ?_) hβ0 hβ1 fun x a => ?_
  · exact fb_grid_kern_nonneg hβ0 (hP.1 _) y
  · simp only [Ex184.kern]
    rw [fb_grid_kern_mass, hP.2, mul_one]

/-- **Correction to LS, Exercise 18.4, p. 830**: the printed Bellman equation's return
`u(max(x, g)k^α − k′ − τ)` is the return of the budget constraint
`c + k′ + τ ≤ y + max(x, g)k^α` only when `y = 0`; for `y > 0` and `u` strictly increasing it is
strictly smaller at every `(k, x, k′)`. -/
theorem exercise_18_4_printed {n : ℕ} (D : Ex184 n) (hu : StrictMono D.u) (hy : 0 < D.y)
    (x : Fin n × Fin 2) (a : Fin n) :
    D.u (max (D.xbar x.2) D.g * D.K x.1 ^ D.α - D.K a - D.τ) < D.ret x a := by
  apply hu
  simp only [Ex184.res]
  linarith

/-- **LS, Exercise 18.4**: the average return including insurance exceeds average output by the
insurance payments, `ν = Y + max(0, g − x̄₁)∑k^αλ(k, x₁)`; so with the government budget
balanced (`τ` equal to the payments, per household) `ν = Y + τ`. -/
theorem exercise_18_4_budget {n : ℕ} (D : Ex184 n) (lam : Fin n × Fin 2 → ℝ) :
    D.nu lam = D.output lam + D.payout lam := by
  have hmax : max D.g (D.xbar 1) = D.xbar 1 + max 0 (D.g - D.xbar 1) := by
    rcases le_total D.g (D.xbar 1) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  simp only [Ex184.nu, Ex184.output, Ex184.payout, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hmax]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **LS, Exercise 18.4: a stationary equilibrium** for given policy `(τ, g)`: a value function
solving the Bellman equation, a decision rule `k′ = G(k, x)` attaining it, a stationary
distribution `λ(k, x)` of `[G, P]`, and a balanced budget `τ = max(0, g − x̄₁)∑k^αλ(k, x₁)`. -/
structure Ex184Eqm {n : ℕ} (D : Ex184 n) (hfeas : ∀ x, (D.feas x).Nonempty) where
  v : Fin n × Fin 2 → ℝ
  G : Fin n → Fin 2 → Fin n
  lam : Fin n × Fin 2 → ℝ
  bellman : ex184Bellman D hfeas v = v
  feasible : ∀ x, G x.1 x.2 ∈ D.feas x
  attains : ∀ x, v x = D.ret x (G x.1 x.2) + ∑ y, D.kern x (G x.1 x.2) y * v y
  prob : sgProb lam
  stationary : lam ᵥ* sgChain G D.P = lam
  budget : D.τ = D.payout lam

/-- The one-point capital grid `{0}` economy used as an instance. -/
noncomputable def ex184OnePoint (y α g β : ℝ) (u : ℝ → ℝ) : Ex184 1 where
  K := fun _ => 0
  y := y
  α := α
  τ := 0
  g := g
  xbar := ![2, 1 / 2]
  P := fun _ _ => 1 / 2
  β := β
  u := u

theorem ex184_onePoint_feas {y α g β : ℝ} {u : ℝ → ℝ} (hα : 0 < α) (hy : 0 ≤ y) :
    ∀ x, ((ex184OnePoint y α g β u).feas x).Nonempty := fun x => ⟨0, by
  simp only [Ex184.feas, Ex184.res, ex184OnePoint, Finset.mem_filter, Finset.mem_univ,
    true_and, Real.zero_rpow hα.ne', mul_zero]
  linarith⟩

/-- **LS, Exercise 18.4: the definition is not vacuous**: with the capital grid `{0}` (so output
and insurance payments vanish), `τ = 0`, i.i.d. returns `P(x, x′) = 1/2`, the uniform `λ` is a
stationary equilibrium. -/
theorem exercise_18_4_example {y α g β : ℝ} {u : ℝ → ℝ} (hα : 0 < α) (hy : 0 ≤ y)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Nonempty (Ex184Eqm (ex184OnePoint y α g β u) (ex184_onePoint_feas hα hy)) := by
  set D := ex184OnePoint y α g β u
  have hP : sgStochastic D.P := ⟨fun _ _ => by norm_num [D, ex184OnePoint], fun _ => by
    simp only [D, ex184OnePoint, Fin.sum_univ_two]; norm_num⟩
  obtain ⟨v, hv, -⟩ := exercise_18_4_bellman D (ex184_onePoint_feas hα hy) hP hβ0 hβ1
  have hmem : ∀ x, (0 : Fin 1) ∈ D.feas x := fun x => by
    simp only [D, Ex184.feas, Ex184.res, ex184OnePoint, Finset.mem_filter, Finset.mem_univ,
      true_and, Real.zero_rpow hα.ne', mul_zero]
    linarith
  have hfs : ∀ x, D.feas x = {0} := fun x => by
    ext a; rw [Fin.fin_one_eq_zero a, Finset.mem_singleton]; exact iff_of_true (hmem x) rfl
  refine ⟨⟨v, fun _ _ => 0, fun _ => 1 / 2, hv, fun x => hmem x, fun x => ?_,
    ⟨fun _ => by norm_num, by simp⟩, ?_, ?_⟩⟩
  · have hx := congrFun hv x
    simp only [ex184Bellman, fbBellman, hfs, Finset.sup'_singleton] at hx
    exact hx.symm
  · funext z
    simp only [vecMul, dotProduct, sgChain, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.fin_one_eq_zero z.1, ite_true, ex184OnePoint, Finset.univ_unique,
      Finset.sum_singleton]
    norm_num
  · simp [ex184OnePoint, Ex184.payout, Real.zero_rpow hα.ne']

/-! ### Exercise 18.5 -/

/-- The data of Exercise 18.5 (Acemoglu–Shimer): asset grid `A ≥ 0`, the grid `hv` of hours /
search time, gross return `R`, wages `w_g > w_b`, benefits `b`, tax `τ`, separation rates `δ_g`,
`δ_b`, the upgrade probability `δ_up` of part (c) (`0` in part (a)), the expiry probability `φ`,
arrival rates `m_g < m_b`, and the period utility `U(c, h) = (c(h̄ − h)^η)^{1−θ}/(1 − θ)`.
Employment states: `0` good job, `1` bad job, `2` unemployed and eligible, `3` unemployed and
ineligible. An action is `(a′, h, target, quit)`. -/
structure Ex185 (n q : ℕ) where
  A : Fin n → ℝ
  hv : Fin q → ℝ
  R : ℝ
  β : ℝ
  wg : ℝ
  wb : ℝ
  b : ℝ
  τ : ℝ
  δg : ℝ
  δb : ℝ
  δup : ℝ
  φ : ℝ
  mg : ℝ
  mb : ℝ
  U : ℝ → ℝ → ℝ

namespace Ex185

variable {n q : ℕ}

/-- An action: next assets, hours (or search time), search target (`0` good, `1` bad), quit. -/
abbrev Act (n q : ℕ) := Fin n × Fin q × Fin 2 × Bool

/-- Income: after-tax earnings in a job (zero after quitting), benefits `b` when eligible. -/
def income (D : Ex185 n q) (s : Fin 4) (a : Act n q) : ℝ :=
  if s = 0 then D.wg * D.hv a.2.1 * (1 - D.τ)
  else if s = 1 then (if a.2.2.2 then 0 else D.wb * D.hv a.2.1 * (1 - D.τ))
  else if s = 2 then D.b else 0

/-- Pre-tax earnings (the tax base). -/
def earnings (D : Ex185 n q) (s : Fin 4) (a : Act n q) : ℝ :=
  if s = 0 then D.wg * D.hv a.2.1
  else if s = 1 then (if a.2.2.2 then 0 else D.wb * D.hv a.2.1) else 0

/-- The arrival probability `m_j h` of a job of the targeted type. -/
def arrival (D : Ex185 n q) (a : Act n q) : ℝ := (if a.2.2.1 = 0 then D.mg else D.mb) * D.hv a.2.1

/-- The probability vector of finding the targeted job. -/
def jobVec (t : Fin 2) (f : ℝ) : Fin 4 → ℝ := if t = 0 then ![f, 0, 0, 0] else ![0, f, 0, 0]

/-- The transition of the employment state: a good job ends with probability `δ_g`; a bad job
(not quit) ends with probability `δ_b` and is upgraded with probability `δ_up`; the unemployed
find the targeted job with probability `m_j h`, and eligibility expires with probability `φ`; a
worker who quits searches as an ineligible worker. -/
noncomputable def trans (D : Ex185 n q) (s : Fin 4) (a : Act n q) : Fin 4 → ℝ :=
  if s = 0 then ![1 - D.δg, 0, D.δg, 0]
  else if s = 1 ∧ a.2.2.2 = false then
    ![(1 - D.δb) * D.δup, (1 - D.δb) * (1 - D.δup), D.δb, 0]
  else if s = 2 then
    jobVec a.2.2.1 (D.arrival a) + ![0, 0, (1 - D.arrival a) * (1 - D.φ),
      (1 - D.arrival a) * D.φ]
  else jobVec a.2.2.1 (D.arrival a) + ![0, 0, 0, 1 - D.arrival a]

/-- Feasible actions: `a′ = R(a + y − c) ≥ 0` with `c ≥ 0`. -/
noncomputable def feas (D : Ex185 n q) (x : Fin n × Fin 4) : Finset (Act n q) :=
  {a | D.A a.1 / D.R ≤ D.A x.1 + D.income x.2 a}

/-- The return `U(a + y − a′/R, h)`. -/
noncomputable def ret (D : Ex185 n q) (x : Fin n × Fin 4) (a : Act n q) : ℝ :=
  D.U (D.A x.1 + D.income x.2 a - D.A a.1 / D.R) (D.hv a.2.1)

/-- Transition weights `β 1[a″ = a′] Prob(s′ | s, action)`. -/
noncomputable def kern (D : Ex185 n q) (x : Fin n × Fin 4) (a : Act n q)
    (y : Fin n × Fin 4) : ℝ :=
  if y.1 = a.1 then D.β * D.trans x.2 a y.2 else 0

/-- The probabilities are in `[0, 1]`. -/
def Valid (D : Ex185 n q) : Prop :=
  D.δg ∈ Set.Icc (0 : ℝ) 1 ∧ D.δb ∈ Set.Icc (0 : ℝ) 1 ∧ D.δup ∈ Set.Icc (0 : ℝ) 1 ∧
    D.φ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a : Act n q, D.arrival a ∈ Set.Icc (0 : ℝ) 1

end Ex185

theorem ex185_trans_sum {n q : ℕ} (D : Ex185 n q) (s : Fin 4) (a : Ex185.Act n q) :
    ∑ j, D.trans s a j = 1 := by
  simp only [Ex185.trans, Ex185.jobVec]
  split_ifs <;> simp [Fin.sum_univ_four] <;> ring

theorem ex185_trans_nonneg {n q : ℕ} {D : Ex185 n q} (hD : D.Valid) (s : Fin 4)
    (a : Ex185.Act n q) (j : Fin 4) : 0 ≤ D.trans s a j := by
  obtain ⟨⟨hg0, hg1⟩, ⟨hb0, hb1⟩, ⟨hu0, hu1⟩, ⟨hφ0, hφ1⟩, hf⟩ := hD
  obtain ⟨hf0, hf1⟩ := hf a
  simp only [Ex185.trans, Ex185.jobVec]
  fin_cases j <;> split_ifs <;>
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one,
      add_zero, zero_add] <;>
    positivity

/-- **LS, Exercise 18.5(a), p. 831**: the four coupled Bellman equations, one per employment
state `V_g, V_b, V_u^e, V_u^i`, as a single operator on `(a, state)`: in a good job the worker
chooses hours and savings; in a bad job also whether to quit; unemployed workers choose search
time and the type of job to search for. -/
noncomputable def ex185Bellman {n q : ℕ} (D : Ex185 n q) (hfeas : ∀ x, (D.feas x).Nonempty) :
    (Fin n × Fin 4 → ℝ) → Fin n × Fin 4 → ℝ :=
  fbBellman D.feas hfeas D.ret D.kern

/-- **LS, Exercise 18.5(a), (c)**: for `0 ≤ β < 1` and valid probabilities (any upgrade
probability `δ_up ∈ [0, 1]`), the four Bellman equations have a unique solution. -/
theorem exercise_18_5_a {n q : ℕ} (D : Ex185 n q) (hfeas : ∀ x, (D.feas x).Nonempty)
    (hD : D.Valid) (hβ0 : 0 ≤ D.β) (hβ1 : D.β < 1) :
    ∃! v, ex185Bellman D hfeas v = v := by
  refine fb_exists_unique D.feas hfeas D.ret D.kern (fun x a y => ?_) hβ0 hβ1 fun x a => ?_
  · exact fb_grid_kern_nonneg hβ0 (ex185_trans_nonneg hD x.2 a) y
  · simp only [Ex185.kern]
    rw [fb_grid_kern_mass, ex185_trans_sum, mul_one]

/-- **LS, Exercise 18.5(c), p. 832**: with the upgrade probability `δ_up`, a bad job (not quit)
becomes a good one with probability `(1 − δ_b)δ_up`; at `δ_up = 0` the transition is that of
part (a), `(0, 1 − δ_b, δ_b, 0)`. -/
theorem exercise_18_5_c {n q : ℕ} (D : Ex185 n q) (a : Ex185.Act n q) (hquit : a.2.2.2 = false) :
    D.trans 1 a = ![(1 - D.δb) * D.δup, (1 - D.δb) * (1 - D.δup), D.δb, 0] ∧
      (D.δup = 0 → D.trans 1 a = ![0, 1 - D.δb, D.δb, 0]) := by
  have h : D.trans 1 a = ![(1 - D.δb) * D.δup, (1 - D.δb) * (1 - D.δup), D.δb, 0] := by
    simp [Ex185.trans, hquit]
  refine ⟨h, fun h0 => ?_⟩
  rw [h, h0]
  simp

/-- The chain on `(a, state)` induced by a policy. -/
noncomputable def ex185Chain {n q : ℕ} (D : Ex185 n q) (pol : Fin n × Fin 4 → Ex185.Act n q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  fun x y => if (pol x).1 = y.1 then D.trans x.2 (pol x) y.2 else 0

/-- **LS, Exercise 18.5(b), p. 832: a stationary stochastic equilibrium**: the value functions
solve the Bellman equations, a policy attains them, `λ` is a stationary distribution of the
induced chain over (assets, employment state), and the flat tax balances the
unemployment-insurance budget, `τ ∑ λ · earnings = b ∑_a λ(a, eligible)`. -/
structure Ex185Eqm {n q : ℕ} (D : Ex185 n q) (hfeas : ∀ x, (D.feas x).Nonempty) where
  v : Fin n × Fin 4 → ℝ
  pol : Fin n × Fin 4 → Ex185.Act n q
  lam : Fin n × Fin 4 → ℝ
  bellman : ex185Bellman D hfeas v = v
  feasible : ∀ x, pol x ∈ D.feas x
  attains : ∀ x, v x = D.ret x (pol x) + ∑ y, D.kern x (pol x) y * v y
  prob : sgProb lam
  stationary : lam ᵥ* ex185Chain D pol = lam
  budget : D.τ * ∑ x, lam x * D.earnings x.2 (pol x) = D.b * ∑ a, lam (a, 2)

/-- A one-point economy for Exercise 18.5: no separations (`δ_g = 0`), no benefits, no tax. -/
noncomputable def ex185OnePoint (β : ℝ) (U : ℝ → ℝ → ℝ) : Ex185 1 1 where
  A := fun _ => 0
  hv := fun _ => 1
  R := 1
  β := β
  wg := 1
  wb := 1
  b := 0
  τ := 0
  δg := 0
  δb := 0
  δup := 0
  φ := 0
  mg := 0
  mb := 0
  U := U

theorem ex185_onePoint_feas (β : ℝ) (U : ℝ → ℝ → ℝ) (x : Fin 1 × Fin 4)
    (a : Ex185.Act 1 1) : a ∈ (ex185OnePoint β U).feas x := by
  rcases a with ⟨a1, h, t, qt⟩
  cases qt <;> simp only [Ex185.feas, ex185OnePoint, Ex185.income] <;>
    split_ifs <;> norm_num

/-- **LS, Exercise 18.5(b): the definition is not vacuous**: in the one-point economy with no
separations, every worker in a good job, `λ = δ_{(0, good)}`, is a stationary equilibrium. -/
theorem exercise_18_5_b {β : ℝ} {U : ℝ → ℝ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Nonempty (Ex185Eqm (ex185OnePoint β U)
      (fun x => ⟨(0, 0, 0, false), ex185_onePoint_feas β U x _⟩)) := by
  set D := ex185OnePoint β U
  have hfeas : ∀ x, (D.feas x).Nonempty := fun x => ⟨(0, 0, 0, false),
    ex185_onePoint_feas β U x _⟩
  have hD : D.Valid := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩,
    ⟨le_rfl, zero_le_one⟩, fun a => by simp [D, ex185OnePoint, Ex185.arrival]⟩
  obtain ⟨v, hv, -⟩ := exercise_18_5_a D hfeas hD hβ0 hβ1
  choose pol hpol using fun x => fb_attained D.feas hfeas D.ret D.kern v x
  refine ⟨⟨v, pol, fun x => if x.2 = 0 then 1 else 0, hv, fun x => (hpol x).1,
    fun x => ?_, ⟨fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩, ?_, ?_⟩⟩
  · rw [← (hpol x).2]
    exact (congrFun hv x).symm
  · rw [Fintype.sum_prod_type]
    simp
  · funext y
    have h0 : (ex185OnePoint β U).trans 0 (pol (0, 0)) = ![1, 0, 0, 0] := by
      simp [Ex185.trans, ex185OnePoint]
    fin_cases y <;> simp [vecMul, dotProduct, ex185Chain, Fintype.sum_prod_type,
      h0, Fin.fin_one_eq_zero]
  · simp [ex185OnePoint]

/-! ### Exercise 18.6 -/

/-- **LS, Exercise 18.6(a), p. 833**: Huggett's equilibrium (Miao's `BWHuggettEqm`) is not
vacuous: the cycle economy with debt limit `1/4` has one with `r = 0`. -/
theorem exercise_18_6_a : ∃ eqm : BWHuggettEqm bw_cycle (1 / 4), eqm.r = 0 :=
  bw_cycle_huggett

/-- **LS, Exercise 18.6(b), p. 833**: the cross-section CDF `F` of net assets is the CDF of the
asset marginal of the equilibrium distribution `Λ(a, s)`: `F(x) = Λ{(a, s) : a ≤ x}`. -/
theorem exercise_18_6_b {E : Type*} [MeasurableSpace E] (Λ : Measure (ℝ × E))
    [IsProbabilityMeasure Λ] (x : ℝ) :
    ENNReal.ofReal (cdf (Λ.map Prod.fst) x) = Λ {p | p.1 ≤ x} := by
  have : IsProbabilityMeasure (Λ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  rw [ofReal_cdf, Measure.map_apply measurable_fst measurableSet_Iic]
  rfl

/-- **LS, Exercise 18.6(e), p. 834**: a stationary Bewley equilibrium with valued unbacked fiat
currency is a stationary solution at `r = 0`, `φ = 0` with `Ea(0) = M/p > 0`; it exists in the
cycle economy for every money stock (price level `p = 4M`). -/
theorem exercise_18_6_e (M : ℝ) (hM : 0 < M) :
    ∃ p, 0 < p ∧ M / p ∈ bw_cycle.EaSet 0 0 bw_cycle.e := by
  obtain ⟨hp, he, hE⟩ := bw_cycle_fiat M hM
  exact ⟨4 * M, hp, he ▸ hE⟩

/-- The (generalised) inverse of a CDF, `G⁻¹(i) = inf{x : i ≤ G(x)}`. -/
noncomputable def exQuantile (G : ℝ → ℝ) (i : ℝ) : ℝ := sInf {x | i ≤ G x}

/-- The Galois property of the quantile function: for `i ∈ (0, 1)`,
`G⁻¹(i) ≤ x ↔ i ≤ G(x)` (`G` the CDF of a probability measure: monotone, right-continuous,
limits `0` and `1`). -/
theorem exercise_18_6_galois (ν : Measure ℝ) [IsProbabilityMeasure ν] {i : ℝ} (hi0 : 0 < i)
    (hi1 : i < 1) (x : ℝ) : exQuantile (cdf ν) i ≤ x ↔ i ≤ cdf ν x := by
  set S := {x | i ≤ cdf ν x} with hS
  have hne : S.Nonempty := by
    obtain ⟨y, hy⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hi1)).exists
    exact ⟨y, hy.le⟩
  have hbdd : BddBelow S := by
    obtain ⟨x0, hx0⟩ := Filter.eventually_atBot.1
      ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hi0))
    refine ⟨x0, fun y hy => ?_⟩
    by_contra hlt
    have := hx0 y (le_of_lt (not_le.1 hlt))
    exact absurd hy (not_le.2 this)
  constructor
  · intro h
    have hq : i ≤ cdf ν (sInf S) := by
      have hcont : ContinuousWithinAt (cdf ν) (Set.Ioi (sInf S)) (sInf S) :=
        ((cdf ν).right_continuous (sInf S)).mono Set.Ioi_subset_Ici_self
      have hev : ∀ᶠ y in 𝓝[>] (sInf S), i ≤ cdf ν y :=
        eventually_nhdsWithin_of_forall fun y hy => by
          obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt hne hy
          exact le_trans hs (monotone_cdf ν hsy.le)
      exact ge_of_tendsto hcont hev
    exact hq.trans (monotone_cdf ν h)
  · intro h
    exact csInf_le hbdd h

/-- The quantile function is monotone on `(0, 1)`. -/
theorem ex186_quantile_mono (ν : Measure ℝ) [IsProbabilityMeasure ν] {i i' : ℝ}
    (hi0 : 0 < i) (hi' : i' < 1) (hii : i ≤ i') :
    exQuantile (cdf ν) i ≤ exQuantile (cdf ν) i' := by
  have h1 := (exercise_18_6_galois ν (hi0.trans_le hii) hi' (exQuantile (cdf ν) i')).1 le_rfl
  exact (exercise_18_6_galois ν hi0 (hii.trans_lt hi') _).2 (hii.trans h1)

/-- **LS, Exercise 18.6(f) and footnote 25, p. 834 (the inverse probability integral transform)**:
if `i` is uniform on `(0, 1)` and `G` is the CDF of `ν`, then `G⁻¹(i)` has CDF `G`:
`Leb{i ∈ (0, 1) : G⁻¹(i) ≤ x} = ν(−∞, x] = G(x)`. -/
theorem exercise_18_6_f_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    volume {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ exQuantile (cdf ν) i ≤ x} = ν (Set.Iic x) := by
  have hset : {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ exQuantile (cdf ν) i ≤ x} =
      Set.Ioo 0 1 ∩ Set.Iic (cdf ν x) := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨hi, h⟩; exact ⟨hi, (exercise_18_6_galois ν hi.1 hi.2 x).1 h⟩
    · rintro ⟨hi, h⟩; exact ⟨hi, (exercise_18_6_galois ν hi.1 hi.2 x).2 h⟩
  rw [hset, ← ofReal_cdf]
  have h0 := cdf_nonneg ν x
  rcases (cdf_le_one ν x).lt_or_eq with h1 | h1
  · have : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (cdf ν x) = Set.Ioc 0 (cdf ν x) := by
      ext i
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, -⟩, h3⟩; exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩; exact ⟨⟨h2, lt_of_le_of_lt h3 h1⟩, h3⟩
    rw [this, Real.volume_Ioc, sub_zero]
  · have : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (cdf ν x) = Set.Ioo 0 1 := by
      rw [h1]
      exact Set.inter_eq_left.2 fun i hi => le_of_lt hi.2
    rw [this, Real.volume_Ioo, h1, sub_zero]

/-- **LS, Exercise 18.6(f) (the transfer scheme)**: with `F`, `G` the CDFs of the Huggett and
Bewley wealth distributions and agents `i` uniform on `(0, 1)` holding `a_F(i) = F⁻¹(i)`, the
transfer `T̃(i) = G⁻¹(i) − F⁻¹(i)` (in time-0 goods) gives `a_G(i) = a_F(i) + T̃(i) = G⁻¹(i)`,
whose CDF is `G`, and (i) preserves ranks: `a_F` and `a_G` are both nondecreasing in `i`. -/
theorem exercise_18_6_f (νF νG : Measure ℝ) [IsProbabilityMeasure νF] [IsProbabilityMeasure νG]
    (x : ℝ) :
    volume {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ exQuantile (cdf νF) i +
      (exQuantile (cdf νG) i - exQuantile (cdf νF) i) ≤ x} = νG (Set.Iic x) ∧
    ∀ i i', 0 < i → i' < 1 → i ≤ i' →
      exQuantile (cdf νF) i ≤ exQuantile (cdf νF) i' ∧
      exQuantile (cdf νF) i + (exQuantile (cdf νG) i - exQuantile (cdf νF) i) ≤
        exQuantile (cdf νF) i' + (exQuantile (cdf νG) i' - exQuantile (cdf νF) i') := by
  refine ⟨?_, fun i i' hi0 hi' hii => ⟨ex186_quantile_mono νF hi0 hi' hii, ?_⟩⟩
  · simp only [add_sub_cancel]
    exact exercise_18_6_f_quantile νG x
  · simp only [add_sub_cancel]
    exact ex186_quantile_mono νG hi0 hi' hii

/-- **Correction to LS, Exercise 18.6(f)**: with the printed `a_B(i) = (1 + r₀)a_H(i) + T̃(i)` and
the hint's `T̃ = G⁻¹ − F⁻¹`, the Bewley assets need not have CDF `G`. With `F = G` the CDF of a
unit mass at `1` and `r₀ = 1`, `a_B(i) = 2` for all `i`, so `Leb{a_B ≤ 1} = 0 ≠ 1 = G(1)`. -/
theorem exercise_18_6_f_printed_false :
    volume {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 + 1) * exQuantile (cdf (Measure.dirac (1 : ℝ))) i +
      (exQuantile (cdf (Measure.dirac (1 : ℝ))) i - exQuantile (cdf (Measure.dirac (1 : ℝ))) i)
        ≤ 1} ≠ Measure.dirac (1 : ℝ) (Set.Iic 1) := by
  have hempty : {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 + 1) * exQuantile (cdf (Measure.dirac (1 : ℝ))) i +
      (exQuantile (cdf (Measure.dirac (1 : ℝ))) i - exQuantile (cdf (Measure.dirac (1 : ℝ))) i)
        ≤ 1} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hi h
    have hq : exQuantile (cdf (Measure.dirac (1 : ℝ))) i ≤ 1 / 2 := by linarith
    have h2 := (exercise_18_6_galois (Measure.dirac (1 : ℝ)) hi.1 hi.2 (1 / 2)).1 hq
    have h3 : ENNReal.ofReal (cdf (Measure.dirac (1 : ℝ)) (1 / 2)) = 0 := by
      rw [ofReal_cdf, Measure.dirac_apply' _ measurableSet_Iic]
      simp only [Set.indicator, Set.mem_Iic]
      norm_num
    rw [ENNReal.ofReal_eq_zero] at h3
    linarith [hi.1]
  rw [hempty, measure_empty, Measure.dirac_apply' _ measurableSet_Iic]
  simp

/-- **LS, Exercise 18.6(f), corrected**: with `a_B(i) = (1 + r₀)a_H(i) + T̃(i)` as printed, the
transfer `T̃(i) = G⁻¹(i) − (1 + r₀)F⁻¹(i)` moves the distribution to `G` and preserves ranks. -/
theorem exercise_18_6_f_corrected (νF νG : Measure ℝ) [IsProbabilityMeasure νF]
    [IsProbabilityMeasure νG] (r0 x : ℝ) :
    volume {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 + r0) * exQuantile (cdf νF) i +
      (exQuantile (cdf νG) i - (1 + r0) * exQuantile (cdf νF) i) ≤ x} = νG (Set.Iic x) := by
  simp only [add_sub_cancel]
  exact exercise_18_6_f_quantile νG x

/-! ### Exercise 18.7 -/

/-- **LS, Exercise 18.7(a), p. 835**: solving the monetary authority's budget
`A_{t+1} = A_t + (M_{t+1} − M_t)/p`, `A₀ = 0`, backwards gives `A_t = (M_t − M₀)/p`. -/
theorem exercise_18_7_a {A M : ℕ → ℝ} {p : ℝ} (hA0 : A 0 = 0)
    (h1 : ∀ t, A (t + 1) = A t + (M (t + 1) - M t) / p) (t : ℕ) :
    A t = (M t - M 0) / p := by
  induction t with
  | zero => rw [hA0]; ring
  | succ t ih => rw [h1, ih]; ring

/-- **LS, Exercise 18.7(b)**: if the constant price level satisfies `Ea(0) = M₀/p`, the
securities-market condition `A_{t+1} + Ea(0) = M_{t+1}/p` holds at the same `p` for every
purchase sequence `{A_{t+1}}` and money supply satisfying the budget. -/
theorem exercise_18_7_b {A M : ℕ → ℝ} {p Ea0 : ℝ} (hA0 : A 0 = 0)
    (h1 : ∀ t, A (t + 1) = A t + (M (t + 1) - M t) / p) (hEa : Ea0 = M 0 / p) (t : ℕ) :
    A (t + 1) + Ea0 = M (t + 1) / p := by
  rw [exercise_18_7_a hA0 h1, hEa]
  ring

/-- **LS, Exercise 18.7(c)**: the market condition at any date pins the price level at
`p = M₀/Ea(0)`, which depends on `M₀` only (not on `M_t`, `t ≥ 1`: inside money is not
inflationary) and rises with `M₀` (outside money is). -/
theorem exercise_18_7_c {A M : ℕ → ℝ} {p Ea0 : ℝ} (hp : 0 < p) (hEa : 0 < Ea0) (hA0 : A 0 = 0)
    (h1 : ∀ t, A (t + 1) = A t + (M (t + 1) - M t) / p) (t : ℕ)
    (h2 : A (t + 1) + Ea0 = M (t + 1) / p) :
    p = M 0 / Ea0 ∧ ∀ M0', M 0 < M0' → M 0 / Ea0 < M0' / Ea0 := by
  rw [exercise_18_7_a hA0 h1] at h2
  have h3 : Ea0 = M 0 / p := by
    field_simp at h2 ⊢
    linarith
  have hM0 : M 0 ≠ 0 := by
    intro h; rw [h, zero_div] at h3; linarith
  refine ⟨?_, fun M0' hM => div_lt_div_of_pos_right hM hEa⟩
  rw [h3]
  field_simp

end LS.IncompleteMarkets

set_option linter.style.longLine false
#print axioms LS.IncompleteMarkets.fbBellman
#print axioms LS.IncompleteMarkets.fb_sup'_le_add
#print axioms LS.IncompleteMarkets.fb_weighted_le
#print axioms LS.IncompleteMarkets.fb_dist_le
#print axioms LS.IncompleteMarkets.fb_contracting
#print axioms LS.IncompleteMarkets.fb_exists_unique
#print axioms LS.IncompleteMarkets.fb_value_iteration
#print axioms LS.IncompleteMarkets.fb_attained
#print axioms LS.IncompleteMarkets.fb_grid_kern_sum
#print axioms LS.IncompleteMarkets.fb_grid_kern_mass
#print axioms LS.IncompleteMarkets.fb_grid_kern_nonneg
#print axioms LS.IncompleteMarkets.SGProblem
#print axioms LS.IncompleteMarkets.SGProblem.mk
#print axioms LS.IncompleteMarkets.SGProblem.A
#print axioms LS.IncompleteMarkets.SGProblem.sbar
#print axioms LS.IncompleteMarkets.SGProblem.P
#print axioms LS.IncompleteMarkets.SGProblem.β
#print axioms LS.IncompleteMarkets.SGProblem.u
#print axioms LS.IncompleteMarkets.SGProblem.w
#print axioms LS.IncompleteMarkets.SGProblem.r
#print axioms LS.IncompleteMarkets.SGProblem.feas
#print axioms LS.IncompleteMarkets.SGProblem.ret
#print axioms LS.IncompleteMarkets.SGProblem.kern
#print axioms LS.IncompleteMarkets.sg_mem_feas
#print axioms LS.IncompleteMarkets.sgStochastic
#print axioms LS.IncompleteMarkets.sg_kern_sum
#print axioms LS.IncompleteMarkets.sgBellman
#print axioms LS.IncompleteMarkets.sg_bellman_apply
#print axioms LS.IncompleteMarkets.eq_18_2_3
#print axioms LS.IncompleteMarkets.sg_policy_exists
#print axioms LS.IncompleteMarkets.sgChain
#print axioms LS.IncompleteMarkets.sgLawStep
#print axioms LS.IncompleteMarkets.eq_18_2_4
#print axioms LS.IncompleteMarkets.sg_chain_nonneg
#print axioms LS.IncompleteMarkets.sg_chain_rowsum
#print axioms LS.IncompleteMarkets.sg_stationary_iff
#print axioms LS.IncompleteMarkets.sg_index
#print axioms LS.IncompleteMarkets.sgStacked
#print axioms LS.IncompleteMarkets.sg_stacked_stationary_iff
#print axioms LS.IncompleteMarkets.sgMeanAssets
#print axioms LS.IncompleteMarkets.sgProb
#print axioms LS.IncompleteMarkets.SGHuggettEqm
#print axioms LS.IncompleteMarkets.SGHuggettEqm.mk
#print axioms LS.IncompleteMarkets.SGHuggettEqm.v
#print axioms LS.IncompleteMarkets.SGHuggettEqm.g
#print axioms LS.IncompleteMarkets.SGHuggettEqm.lam
#print axioms LS.IncompleteMarkets.SGHuggettEqm.bellman
#print axioms LS.IncompleteMarkets.SGHuggettEqm.feasible
#print axioms LS.IncompleteMarkets.SGHuggettEqm.attains
#print axioms LS.IncompleteMarkets.SGHuggettEqm.prob
#print axioms LS.IncompleteMarkets.SGHuggettEqm.stationary
#print axioms LS.IncompleteMarkets.SGHuggettEqm.clear
#print axioms LS.IncompleteMarkets.sgOnePoint
#print axioms LS.IncompleteMarkets.sg_onePoint_stochastic
#print axioms LS.IncompleteMarkets.sg_onePoint_feas
#print axioms LS.IncompleteMarkets.sg_onePoint_solution
#print axioms LS.IncompleteMarkets.sg_huggett_example
#print axioms LS.IncompleteMarkets.sg_aiyagari_budget
#print axioms LS.IncompleteMarkets.eq_18_2_5
#print axioms LS.IncompleteMarkets.SGAiyagariEqm
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.mk
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.K
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.N
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.xi
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.v
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.g
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.lam
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.K_pos
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.r_pos
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.w_pos
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.xi_prob
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.xi_stat
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.N_eq
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.wage
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.rate
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.bellman
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.feasible
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.attains
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.prob
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.stationary
#print axioms LS.IncompleteMarkets.SGAiyagariEqm.capital
#print axioms LS.IncompleteMarkets.sg_aiyagari_example
#print axioms LS.IncompleteMarkets.sgRelax
#print axioms LS.IncompleteMarkets.sg_relax_fixed_iff
#print axioms LS.IncompleteMarkets.sg_relax_lipschitz
#print axioms LS.IncompleteMarkets.ds_rate_iff
#print axioms LS.IncompleteMarkets.eq_18_4_3
#print axioms LS.IncompleteMarkets.ds_cons_converges
#print axioms LS.IncompleteMarkets.eq_18_4_4
#print axioms LS.IncompleteMarkets.ds_budget_finite
#print axioms LS.IncompleteMarkets.eq_18_4_5
#print axioms LS.IncompleteMarkets.eq_18_4_6
#print axioms LS.IncompleteMarkets.ds_natural_iff
#print axioms LS.IncompleteMarkets.ds_steady_state_lt
#print axioms LS.IncompleteMarkets.ds_rollover
#print axioms LS.IncompleteMarkets.ds_rollover_stationary
#print axioms LS.IncompleteMarkets.bl_budget_finite
#print axioms LS.IncompleteMarkets.eq_18_5_1
#print axioms LS.IncompleteMarkets.bl_pv_const
#print axioms LS.IncompleteMarkets.eq_18_5_2
#print axioms LS.IncompleteMarkets.bl_natural_iff
#print axioms LS.IncompleteMarkets.eq_18_5_4
#print axioms LS.IncompleteMarkets.bl_bellman_natural
#print axioms LS.IncompleteMarkets.bl_cash_on_hand
#print axioms LS.IncompleteMarkets.eq_18_5_5
#print axioms LS.IncompleteMarkets.blObjective
#print axioms LS.IncompleteMarkets.eq_18_5_6
#print axioms LS.IncompleteMarkets.bl_iid_value
#print axioms LS.IncompleteMarkets.sm_increment
#print axioms LS.IncompleteMarkets.eq_18_5_9
#print axioms LS.IncompleteMarkets.sm_converges
#print axioms LS.IncompleteMarkets.sm_tendsto_zero_of_scaled
#print axioms LS.IncompleteMarkets.sm_cons_tendsto_top
#print axioms LS.IncompleteMarkets.sm_case1
#print axioms LS.IncompleteMarkets.sm_case2_example
#print axioms LS.IncompleteMarkets.sm_zmax_contradiction
#print axioms LS.IncompleteMarkets.sm_case3_divergence
#print axioms LS.IncompleteMarkets.proposition_1
#print axioms LS.IncompleteMarkets.proposition_1_policy
#print axioms LS.IncompleteMarkets.proposition_1_mem
#print axioms LS.IncompleteMarkets.ea_hat_mean
#print axioms LS.IncompleteMarkets.proposition_2_lt
#print axioms LS.IncompleteMarkets.proposition_2_rho
#print axioms LS.IncompleteMarkets.proposition_2_highest
#print axioms LS.IncompleteMarkets.ea_highest_example
#print axioms LS.IncompleteMarkets.eq_18_8_1
#print axioms LS.IncompleteMarkets.eq_18_9_1
#print axioms LS.IncompleteMarkets.eq_18_10_1
#print axioms LS.IncompleteMarkets.ea_natural_zero
#print axioms LS.IncompleteMarkets.eq_18_10_2
#print axioms LS.IncompleteMarkets.ea_fiat_family
#print axioms LS.IncompleteMarkets.ea_fiat_none
#print axioms LS.IncompleteMarkets.eq_18_11_1
#print axioms LS.IncompleteMarkets.eq_18_11_2
#print axioms LS.IncompleteMarkets.ea_seign_initial_price
#print axioms LS.IncompleteMarkets.ea_seign_hyperbola_mono
#print axioms LS.IncompleteMarkets.ea_seign_selection
#print axioms LS.IncompleteMarkets.xr_equal_returns
#print axioms LS.IncompleteMarkets.eq_18_12_1
#print axioms LS.IncompleteMarkets.eq_18_12_3
#print axioms LS.IncompleteMarkets.xr_summed
#print axioms LS.IncompleteMarkets.xr_summed_indeterminate
#print axioms LS.IncompleteMarkets.xr_determinate
#print axioms LS.IncompleteMarkets.xr_book_claim_false
#print axioms LS.IncompleteMarkets.xr_indeterminate
#print axioms LS.IncompleteMarkets.xr_indeterminate_zero_deficit
#print axioms LS.IncompleteMarkets.ic_tau
#print axioms LS.IncompleteMarkets.ic_budget
#print axioms LS.IncompleteMarkets.ic_mapping
#print axioms LS.IncompleteMarkets.ic_clearing
#print axioms LS.IncompleteMarkets.proposition_3
#print axioms LS.IncompleteMarkets.ic_backsolving
#print axioms LS.IncompleteMarkets.ic_tax_le
#print axioms LS.IncompleteMarkets.ic_real_balances_le
#print axioms LS.IncompleteMarkets.ic_rates
#print axioms LS.IncompleteMarkets.proposition_4
#print axioms LS.IncompleteMarkets.ic_friedman
#print axioms LS.IncompleteMarkets.ic_implicit_money
#print axioms LS.IncompleteMarkets.ic_implicit_rate
#print axioms LS.IncompleteMarkets.ic_implicit_tax
#print axioms LS.IncompleteMarkets.eq_18_13_1
#print axioms LS.IncompleteMarkets.ic_implicit_deflation
#print axioms LS.IncompleteMarkets.ps_strictConvex_of_third
#print axioms LS.IncompleteMarkets.ps_two_period
#print axioms LS.IncompleteMarkets.ps_quadratic_no_precaution
#print axioms LS.IncompleteMarkets.ps_footnote_17
#print axioms LS.IncompleteMarkets.ps_hara_quadratic
#print axioms LS.IncompleteMarkets.ps_cara_derivs
#print axioms LS.IncompleteMarkets.ps_hara_cara
#print axioms LS.IncompleteMarkets.ps_crra_derivs
#print axioms LS.IncompleteMarkets.ps_hara_crra
#print axioms LS.IncompleteMarkets.eq_18_15_2
#print axioms LS.IncompleteMarkets.eq_18_15_3
#print axioms LS.IncompleteMarkets.ks_product_exhaustion
#print axioms LS.IncompleteMarkets.eq_18_15_7
#print axioms LS.IncompleteMarkets.ks_labour_constant
#print axioms LS.IncompleteMarkets.ks_rce_example
#print axioms LS.IncompleteMarkets.ks_first_moment
#print axioms LS.IncompleteMarkets.ks_consistent_of_exact
#print axioms LS.IncompleteMarkets.Ex181
#print axioms LS.IncompleteMarkets.Ex181.mk
#print axioms LS.IncompleteMarkets.Ex181.A
#print axioms LS.IncompleteMarkets.Ex181.βbar
#print axioms LS.IncompleteMarkets.Ex181.Pβ
#print axioms LS.IncompleteMarkets.Ex181.sbar
#print axioms LS.IncompleteMarkets.Ex181.P
#print axioms LS.IncompleteMarkets.Ex181.u
#print axioms LS.IncompleteMarkets.Ex181.w
#print axioms LS.IncompleteMarkets.Ex181.r
#print axioms LS.IncompleteMarkets.Ex181.feas
#print axioms LS.IncompleteMarkets.Ex181.ret
#print axioms LS.IncompleteMarkets.Ex181.kern
#print axioms LS.IncompleteMarkets.ex181Bellman
#print axioms LS.IncompleteMarkets.ex181_prod_rowsum
#print axioms LS.IncompleteMarkets.exercise_18_1_a
#print axioms LS.IncompleteMarkets.exercise_18_1_b
#print axioms LS.IncompleteMarkets.Ex182
#print axioms LS.IncompleteMarkets.Ex182.mk
#print axioms LS.IncompleteMarkets.Ex182.A
#print axioms LS.IncompleteMarkets.Ex182.R
#print axioms LS.IncompleteMarkets.Ex182.wg
#print axioms LS.IncompleteMarkets.Ex182.wb
#print axioms LS.IncompleteMarkets.Ex182.p
#print axioms LS.IncompleteMarkets.Ex182.mc
#print axioms LS.IncompleteMarkets.Ex182.β
#print axioms LS.IncompleteMarkets.Ex182.u
#print axioms LS.IncompleteMarkets.Ex182.wage
#print axioms LS.IncompleteMarkets.Ex182.income
#print axioms LS.IncompleteMarkets.Ex182.source
#print axioms LS.IncompleteMarkets.Ex182.trans
#print axioms LS.IncompleteMarkets.Ex182.feas
#print axioms LS.IncompleteMarkets.Ex182.ret
#print axioms LS.IncompleteMarkets.Ex182.kern
#print axioms LS.IncompleteMarkets.ex182Bellman
#print axioms LS.IncompleteMarkets.exercise_18_2_a
#print axioms LS.IncompleteMarkets.exercise_18_2_a_good
#print axioms LS.IncompleteMarkets.exercise_18_3_a_ve
#print axioms LS.IncompleteMarkets.exercise_18_3_a
#print axioms LS.IncompleteMarkets.ex183Next
#print axioms LS.IncompleteMarkets.exercise_18_3_b
#print axioms LS.IncompleteMarkets.exercise_18_3_b_unit
#print axioms LS.IncompleteMarkets.ex183Vu
#print axioms LS.IncompleteMarkets.Ex183Eqm
#print axioms LS.IncompleteMarkets.Ex183Eqm.mk
#print axioms LS.IncompleteMarkets.Ex183Eqm.U
#print axioms LS.IncompleteMarkets.Ex183Eqm.Vu
#print axioms LS.IncompleteMarkets.Ex183Eqm.wbar
#print axioms LS.IncompleteMarkets.Ex183Eqm.U_mem
#print axioms LS.IncompleteMarkets.Ex183Eqm.value
#print axioms LS.IncompleteMarkets.Ex183Eqm.reservation
#print axioms LS.IncompleteMarkets.Ex183Eqm.stationary
#print axioms LS.IncompleteMarkets.exercise_18_3_c
#print axioms LS.IncompleteMarkets.Ex184
#print axioms LS.IncompleteMarkets.Ex184.mk
#print axioms LS.IncompleteMarkets.Ex184.K
#print axioms LS.IncompleteMarkets.Ex184.y
#print axioms LS.IncompleteMarkets.Ex184.α
#print axioms LS.IncompleteMarkets.Ex184.τ
#print axioms LS.IncompleteMarkets.Ex184.g
#print axioms LS.IncompleteMarkets.Ex184.xbar
#print axioms LS.IncompleteMarkets.Ex184.P
#print axioms LS.IncompleteMarkets.Ex184.β
#print axioms LS.IncompleteMarkets.Ex184.u
#print axioms LS.IncompleteMarkets.Ex184.res
#print axioms LS.IncompleteMarkets.Ex184.feas
#print axioms LS.IncompleteMarkets.Ex184.ret
#print axioms LS.IncompleteMarkets.Ex184.kern
#print axioms LS.IncompleteMarkets.Ex184.output
#print axioms LS.IncompleteMarkets.Ex184.nu
#print axioms LS.IncompleteMarkets.Ex184.payout
#print axioms LS.IncompleteMarkets.ex184Bellman
#print axioms LS.IncompleteMarkets.exercise_18_4_bellman
#print axioms LS.IncompleteMarkets.exercise_18_4_printed
#print axioms LS.IncompleteMarkets.exercise_18_4_budget
#print axioms LS.IncompleteMarkets.Ex184Eqm
#print axioms LS.IncompleteMarkets.Ex184Eqm.mk
#print axioms LS.IncompleteMarkets.Ex184Eqm.v
#print axioms LS.IncompleteMarkets.Ex184Eqm.G
#print axioms LS.IncompleteMarkets.Ex184Eqm.lam
#print axioms LS.IncompleteMarkets.Ex184Eqm.bellman
#print axioms LS.IncompleteMarkets.Ex184Eqm.feasible
#print axioms LS.IncompleteMarkets.Ex184Eqm.attains
#print axioms LS.IncompleteMarkets.Ex184Eqm.prob
#print axioms LS.IncompleteMarkets.Ex184Eqm.stationary
#print axioms LS.IncompleteMarkets.Ex184Eqm.budget
#print axioms LS.IncompleteMarkets.ex184OnePoint
#print axioms LS.IncompleteMarkets.ex184_onePoint_feas
#print axioms LS.IncompleteMarkets.exercise_18_4_example
#print axioms LS.IncompleteMarkets.Ex185
#print axioms LS.IncompleteMarkets.Ex185.mk
#print axioms LS.IncompleteMarkets.Ex185.A
#print axioms LS.IncompleteMarkets.Ex185.hv
#print axioms LS.IncompleteMarkets.Ex185.R
#print axioms LS.IncompleteMarkets.Ex185.β
#print axioms LS.IncompleteMarkets.Ex185.wg
#print axioms LS.IncompleteMarkets.Ex185.wb
#print axioms LS.IncompleteMarkets.Ex185.b
#print axioms LS.IncompleteMarkets.Ex185.τ
#print axioms LS.IncompleteMarkets.Ex185.δg
#print axioms LS.IncompleteMarkets.Ex185.δb
#print axioms LS.IncompleteMarkets.Ex185.δup
#print axioms LS.IncompleteMarkets.Ex185.φ
#print axioms LS.IncompleteMarkets.Ex185.mg
#print axioms LS.IncompleteMarkets.Ex185.mb
#print axioms LS.IncompleteMarkets.Ex185.U
#print axioms LS.IncompleteMarkets.Ex185.Act
#print axioms LS.IncompleteMarkets.Ex185.income
#print axioms LS.IncompleteMarkets.Ex185.earnings
#print axioms LS.IncompleteMarkets.Ex185.arrival
#print axioms LS.IncompleteMarkets.Ex185.jobVec
#print axioms LS.IncompleteMarkets.Ex185.trans
#print axioms LS.IncompleteMarkets.Ex185.feas
#print axioms LS.IncompleteMarkets.Ex185.ret
#print axioms LS.IncompleteMarkets.Ex185.kern
#print axioms LS.IncompleteMarkets.Ex185.Valid
#print axioms LS.IncompleteMarkets.ex185_trans_sum
#print axioms LS.IncompleteMarkets.ex185_trans_nonneg
#print axioms LS.IncompleteMarkets.ex185Bellman
#print axioms LS.IncompleteMarkets.exercise_18_5_a
#print axioms LS.IncompleteMarkets.exercise_18_5_c
#print axioms LS.IncompleteMarkets.ex185Chain
#print axioms LS.IncompleteMarkets.Ex185Eqm
#print axioms LS.IncompleteMarkets.Ex185Eqm.mk
#print axioms LS.IncompleteMarkets.Ex185Eqm.v
#print axioms LS.IncompleteMarkets.Ex185Eqm.pol
#print axioms LS.IncompleteMarkets.Ex185Eqm.lam
#print axioms LS.IncompleteMarkets.Ex185Eqm.bellman
#print axioms LS.IncompleteMarkets.Ex185Eqm.feasible
#print axioms LS.IncompleteMarkets.Ex185Eqm.attains
#print axioms LS.IncompleteMarkets.Ex185Eqm.prob
#print axioms LS.IncompleteMarkets.Ex185Eqm.stationary
#print axioms LS.IncompleteMarkets.Ex185Eqm.budget
#print axioms LS.IncompleteMarkets.ex185OnePoint
#print axioms LS.IncompleteMarkets.ex185_onePoint_feas
#print axioms LS.IncompleteMarkets.exercise_18_5_b
#print axioms LS.IncompleteMarkets.exercise_18_6_a
#print axioms LS.IncompleteMarkets.exercise_18_6_b
#print axioms LS.IncompleteMarkets.exercise_18_6_e
#print axioms LS.IncompleteMarkets.exQuantile
#print axioms LS.IncompleteMarkets.exercise_18_6_galois
#print axioms LS.IncompleteMarkets.ex186_quantile_mono
#print axioms LS.IncompleteMarkets.exercise_18_6_f_quantile
#print axioms LS.IncompleteMarkets.exercise_18_6_f
#print axioms LS.IncompleteMarkets.exercise_18_6_f_printed_false
#print axioms LS.IncompleteMarkets.exercise_18_6_f_corrected
#print axioms LS.IncompleteMarkets.exercise_18_7_a
#print axioms LS.IncompleteMarkets.exercise_18_7_b
#print axioms LS.IncompleteMarkets.exercise_18_7_c
