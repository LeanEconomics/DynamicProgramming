/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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
