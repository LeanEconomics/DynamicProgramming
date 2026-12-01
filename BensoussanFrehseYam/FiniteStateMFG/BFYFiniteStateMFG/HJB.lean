/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Model

/-!
# The HJB equation for a given flow, and the verification theorem

Tool project beyond the text of Bensoussan, Frehse and Yam (2013). The finite-state counterpart
of the HJB equation (3.9), p. 12, for a given flow `m̄(t)` of population laws:

  `−u̇(x, t) = H(x, m̄(t), u(t))`,  `u(x, T) = h(x, m̄(T))`,

with the Hamiltonian `H(x, m, q) = inf_v [f(x, m, v) + ∑_y Q(x, m, v)(y) q(y)]` of
`BFYFiniteStateMFG.Model`.

Proved here:
* **existence and uniqueness** for a finite action set when the data are continuous in time along
  the flow (`fsm_hjb_exists`, `fsm_hjb_unique`): the Hamiltonian is Lipschitz in `q` uniformly
  (`fsm_ham_lipschitz`) and continuous in `t` (a finite minimum of continuous functions), so the
  ODE tools apply; a minimising feedback `v̂(t, x)` exists with
  `−u̇ = L(x, m̄, v̂, u)` (`fsm_hjb_exists_feedback`);
* the **verification theorem** (3.10), p. 12 (`fsm_verification`, `eq_3_10`): if `u` solves the
  HJB equation with a minimising feedback `v̂`, then for every feedback `v` with a (nonnegative)
  law `p` the cost satisfies `J(v, m̄) ≥ ⟨p(0), u(0)⟩`, with equality for `v̂` and its law. The
  proof differentiates `⟨p(t), u(t)⟩` (the product rule on finite sums) and integrates the
  resulting inequality (`intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le`); no regularity
  of the competing feedback `v` in time is needed, only integrability of its running cost.
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]

/-- The HJB field `u ↦ (x ↦ −H(x, m̄(t), u))`. -/
noncomputable def fsm_hjbField (M : fsm_Model X V) (mbar : ℝ → X → ℝ) (t : ℝ) (u : X → ℝ) :
    X → ℝ :=
  fun x => -fsm_ham M x (mbar t) u

/-- `|∑_y Q_y d_y| ≤ (card X · B) ‖d‖` when `|Q_y| ≤ B`. -/
theorem fsm_abs_sum_mul_le {Qr d : X → ℝ} {B : ℝ} (hB : ∀ y, |Qr y| ≤ B) :
    |∑ y, Qr y * d y| ≤ (Fintype.card X * B) * ‖d‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ y, |Qr y * d y| ≤ ∑ _y : X, B * ‖d‖ := Finset.sum_le_sum fun y _ => by
        rw [abs_mul]
        exact mul_le_mul (hB y) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm d y)
          (abs_nonneg _) ((abs_nonneg _).trans (hB y))
    _ = (Fintype.card X * B) * ‖d‖ := by rw [Finset.sum_const, Finset.card_univ]; ring

/-- The Hamiltonian is Lipschitz in `q` for a finite action set: if `|Q(x, m, v)(y)| ≤ B` for
all `v, y` then `|H(x, m, q) − H(x, m, q')| ≤ (card X · B) ‖q − q'‖`. -/
theorem fsm_ham_lipschitz [Finite V] [Nonempty V] (M : fsm_Model X V) {x : X} {m : X → ℝ}
    {B : ℝ} (hB : ∀ v y, |M.Q x m v y| ≤ B) (q q' : X → ℝ) :
    |fsm_ham M x m q - fsm_ham M x m q'| ≤ (Fintype.card X * B) * ‖q - q'‖ := by
  have key : ∀ q q' : X → ℝ, fsm_ham M x m q - fsm_ham M x m q' ≤
      (Fintype.card X * B) * ‖q - q'‖ := fun q q' => by
    rw [fsm_ham_eq_lag_argmin M x m q', fsm_ham_eq_lag M (fsm_argmin_spec M x m q)]
    have h1 := fsm_argmin_spec M x m q (fsm_argmin M x m q')
    have h2 := fsm_lag_sub M x m (fsm_argmin M x m q') q q'
    have h3 := fsm_abs_sum_mul_le (d := q - q') (hB (fsm_argmin M x m q'))
    simp only [Pi.sub_apply] at h3
    linarith [le_abs_self (∑ y, M.Q x m (fsm_argmin M x m q') y * (q y - q' y))]
  refine abs_le.2 ⟨?_, key q q'⟩
  have := key q' q
  rw [norm_sub_rev] at this
  linarith

/-- Rates continuous in time along the flow are uniformly bounded on `[0, T]`. -/
theorem fsm_exists_rate_bound [Finite V] (M : fsm_Model X V) {mbar : ℝ → X → ℝ} {T : ℝ}
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x v y, |M.Q x (mbar t) v y| ≤ B := by
  have := Fintype.ofFinite V
  choose C hC using fun p : X × V × X =>
    isCompact_Icc.exists_bound_of_continuousOn (hQc p.1 p.2.1 p.2.2)
  refine ⟨∑ p, max (C p) 0, Finset.sum_nonneg fun p _ => le_max_right _ _,
    fun t ht x v y => ?_⟩
  calc |M.Q x (mbar t) v y| ≤ max (C (x, v, y)) 0 := (hC (x, v, y) t ht).trans (le_max_left _ _)
    _ ≤ ∑ p, max (C p) 0 :=
      Finset.single_le_sum (f := fun p => max (C p) 0) (fun p _ => le_max_right _ _)
        (Finset.mem_univ (x, v, y))

/-- The HJB field is Lipschitz, uniformly on `[0, T]`. -/
theorem fsm_hjbField_lipschitz [Finite V] [Nonempty V] (M : fsm_Model X V)
    {mbar : ℝ → X → ℝ} {T : ℝ}
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzWith K (fsm_hjbField M mbar t) := by
  obtain ⟨B, hB0, hB⟩ := fsm_exists_rate_bound M hQc
  have hC : 0 ≤ (Fintype.card X : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
  refine ⟨⟨Fintype.card X * B, hC⟩, fun t ht => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).2 fun x => ?_
  simp only [fsm_hjbField, Pi.sub_apply, Real.norm_eq_abs]
  rw [show -fsm_ham M x (mbar t) q - -fsm_ham M x (mbar t) q' =
    -(fsm_ham M x (mbar t) q - fsm_ham M x (mbar t) q') by ring, abs_neg]
  exact fsm_ham_lipschitz M (hB t ht x) q q'

/-- The HJB field is continuous in time when the data are continuous along the flow. -/
theorem fsm_hjbField_continuousOn [Finite V] [Nonempty V] (M : fsm_Model X V)
    {mbar : ℝ → X → ℝ} {T : ℝ}
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T))
    (hfc : ∀ x v, ContinuousOn (fun t => M.f x (mbar t) v) (Icc 0 T)) (q : X → ℝ) :
    ContinuousOn (fun t => fsm_hjbField M mbar t q) (Icc 0 T) := by
  have := Fintype.ofFinite V
  refine continuousOn_pi.2 fun x => ?_
  simp only [fsm_hjbField, fsm_ham_eq_inf']
  refine ContinuousOn.neg (ContinuousOn.finset_inf'_apply _ fun v _ => ?_)
  simp only [fsm_lag]
  exact (hfc x v).add (continuousOn_finsetSum _ fun y _ => (hQc x v y).mul continuousOn_const)

/-- **Existence for the HJB equation** (3.9), finite-state, finite action set: for data
continuous in time along the flow `m̄`, the backward problem `−u̇ = H(x, m̄(t), u)`,
`u(T) = h(·, m̄(T))` has a solution on `[0, T]`. -/
theorem fsm_hjb_exists [Finite V] [Nonempty V] (M : fsm_Model X V) {mbar : ℝ → X → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T))
    (hfc : ∀ x v, ContinuousOn (fun t => M.f x (mbar t) v) (Icc 0 T)) :
    ∃ u : ℝ → X → ℝ, (∀ x, u T x = M.h x (mbar T)) ∧ fsm_IsSol (fsm_hjbField M mbar) T u := by
  obtain ⟨K, hK⟩ := fsm_hjbField_lipschitz M hQc
  obtain ⟨u, huT, hu⟩ := fsm_ode_exists_backward hT (fsm_hjbField_continuousOn M hQc hfc) hK
    (fun x => M.h x (mbar T))
  exact ⟨u, fun x => by rw [huT], hu⟩

/-- **Uniqueness for the HJB equation** (finite action set). -/
theorem fsm_hjb_unique [Finite V] [Nonempty V] (M : fsm_Model X V) {mbar : ℝ → X → ℝ} {T : ℝ}
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T)) {u u' : ℝ → X → ℝ}
    (hu : fsm_IsSol (fsm_hjbField M mbar) T u) (hu' : fsm_IsSol (fsm_hjbField M mbar) T u')
    (hT : u T = u' T) : EqOn u u' (Icc 0 T) := by
  obtain ⟨K, hK⟩ := fsm_hjbField_lipschitz M hQc
  exact fsm_ode_unique_backward hK hu hu' hT

/-- **HJB in feedback form** (finite action set): there are a solution `u` and a feedback
`v̂(t, x) = argmin_v L(x, m̄(t), v, u(t))` with `−u̇ = L(x, m̄, v̂, u)` and `v̂` minimising. -/
theorem fsm_hjb_exists_feedback [Finite V] [Nonempty V] (M : fsm_Model X V)
    {mbar : ℝ → X → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T))
    (hfc : ∀ x v, ContinuousOn (fun t => M.f x (mbar t) v) (Icc 0 T)) :
    ∃ (u : ℝ → X → ℝ) (vhat : ℝ → X → V), (∀ x, u T x = M.h x (mbar T)) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t))
        (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, ∀ x v,
        fsm_lag M x (mbar t) (vhat t x) (u t) ≤ fsm_lag M x (mbar t) v (u t) := by
  obtain ⟨u, huT, hu⟩ := fsm_hjb_exists M hT hQc hfc
  refine ⟨u, fun t x => fsm_argmin M x (mbar t) (u t), huT, fun t ht => ?_,
    fun t _ x v => fsm_argmin_spec M x (mbar t) (u t) v⟩
  have h := hu t ht
  have heq : fsm_hjbField M mbar t (u t) =
      fun x => -fsm_lag M x (mbar t) (fsm_argmin M x (mbar t) (u t)) (u t) :=
    funext fun x => by rw [fsm_hjbField, fsm_ham_eq_lag_argmin]
  rw [heq] at h
  exact h

/-- The derivative of `⟨p(t), u(t)⟩` along a law `p` of `v` and an HJB solution `u` in
feedback form: `⟨p A_v, u⟩ − ∑_x p_x L(x, m̄, v̂, u)`. -/
theorem fsm_hasDerivWithinAt_pairing (M : fsm_Model X V) {mbar u p : ℝ → X → ℝ}
    {vhat v : ℝ → X → V} {T t : ℝ}
    (hu : HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t)) (Icc 0 T) t)
    (hp : HasDerivWithinAt p (fsm_fpField (fsm_genPath M mbar v) t (p t)) (Icc 0 T) t) :
    HasDerivWithinAt (fun s => p s ⬝ᵥ u s)
      (∑ x, p t x * (fsm_lag M x (mbar t) (v t x) (u t) - M.f x (mbar t) (v t x)
        - fsm_lag M x (mbar t) (vhat t x) (u t))) (Icc 0 T) t := by
  convert fsm_hasDerivWithinAt_dot hp hu using 1
  rw [fsm_fpField, ← Matrix.dotProduct_mulVec]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [fsm_lag, fsm_genPath, fsm_gen, mulVec, dotProduct, Matrix.of_apply]
  ring

/-- **Verification theorem, inequality** (finite-state (3.10), p. 12): if `u` solves the HJB
equation against the flow `m̄` with a minimising feedback `v̂`, then every feedback `v` with a
nonnegative law `p` and integrable running cost has cost at least `⟨p(0), u(0)⟩`. -/
theorem fsm_verification (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {mbar u : ℝ → X → ℝ}
    {vhat : ℝ → X → V}
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t)) (Icc 0 T) t)
    (hmin : ∀ t ∈ Icc 0 T, ∀ x v,
      fsm_lag M x (mbar t) (vhat t x) (u t) ≤ fsm_lag M x (mbar t) v (u t))
    (huT : ∀ x, u T x = M.h x (mbar T)) {v : ℝ → X → V} {p : ℝ → X → ℝ}
    (hp : fsm_IsSol (fsm_fpField (fsm_genPath M mbar v)) T p)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ p t x)
    (hint : IntervalIntegrable (fsm_runCost M mbar v p) volume 0 T) :
    p 0 ⬝ᵥ u 0 ≤ fsm_cost M T mbar v p := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => -(p s ⬝ᵥ u s))
      (-∑ x, p t x * (fsm_lag M x (mbar t) (v t x) (u t) - M.f x (mbar t) (v t x)
        - fsm_lag M x (mbar t) (vhat t x) (u t))) (Icc 0 T) t := fun t ht =>
    (fsm_hasDerivWithinAt_pairing M (hu t ht) (hp t ht)).neg
  have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (φ := fsm_runCost M mbar v p) hT
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩))
    (by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hint.1)
    (fun t ht => by
      have htI := Ioo_subset_Icc_self ht
      rw [fsm_runCost, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_left (hmin t htI x (v t x)) (hpos t htI x)
      nlinarith)
  have hTsum : p T ⬝ᵥ u T = ∑ x, p T x * M.h x (mbar T) := by
    simp only [dotProduct, huT]
  rw [fsm_cost, ← hTsum]
  linarith

/-- **Verification theorem, equality** (finite-state (3.10), p. 12): for the minimising
feedback `v̂` and its law `p̂`, the cost equals `⟨p̂(0), u(0)⟩`. -/
theorem fsm_verification_eq (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {mbar u : ℝ → X → ℝ}
    {vhat : ℝ → X → V}
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t)) (Icc 0 T) t)
    (huT : ∀ x, u T x = M.h x (mbar T)) {p : ℝ → X → ℝ}
    (hp : fsm_IsSol (fsm_fpField (fsm_genPath M mbar vhat)) T p)
    (hint : IntervalIntegrable (fsm_runCost M mbar vhat p) volume 0 T) :
    fsm_cost M T mbar vhat p = p 0 ⬝ᵥ u 0 := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => -(p s ⬝ᵥ u s))
      (fsm_runCost M mbar vhat p t) (Icc 0 T) t := fun t ht => by
    have h := (fsm_hasDerivWithinAt_pairing M (hu t ht) (hp t ht)).neg
    convert h using 1
    simp only [fsm_runCost, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩)) hint
  have hTsum : p T ⬝ᵥ u T = ∑ x, p T x * M.h x (mbar T) := by
    simp only [dotProduct, huT]
  rw [fsm_cost, heq, ← hTsum]
  ring

/-- BFY, (3.10), p. 12 [level (a)]: finite-state form: if `u` solves the HJB equation (3.9)
against `m̄` with minimising feedback `v̂` whose law `p̂` (from `m₀`) has integrable running cost,
then `J(v̂, m̄) = ⟨m₀, u(0)⟩ ≤ J(v, m̄)` for every feedback `v` with a law from `m₀` and
integrable running cost. -/
theorem eq_3_10 (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ} {mbar u : ℝ → X → ℝ}
    {vhat : ℝ → X → V}
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t)) (Icc 0 T) t)
    (hmin : ∀ t ∈ Icc 0 T, ∀ x v,
      fsm_lag M x (mbar t) (vhat t x) (u t) ≤ fsm_lag M x (mbar t) v (u t))
    (huT : ∀ x, u T x = M.h x (mbar T)) {phat : ℝ → X → ℝ}
    (hphat : fsm_IsLaw M T m₀ mbar vhat phat)
    (hint : IntervalIntegrable (fsm_runCost M mbar vhat phat) volume 0 T) :
    fsm_cost M T mbar vhat phat = m₀ ⬝ᵥ u 0 ∧
      ∀ (v : ℝ → X → V) (p : ℝ → X → ℝ), fsm_IsLaw M T m₀ mbar v p →
        IntervalIntegrable (fsm_runCost M mbar v p) volume 0 T →
        fsm_cost M T mbar vhat phat ≤ fsm_cost M T mbar v p := by
  have heq := fsm_verification_eq M hT hu huT hphat.2.1 hint
  rw [hphat.1] at heq
  refine ⟨heq, fun v p hp hpint => ?_⟩
  have := fsm_verification M hT hu hmin huT hp.2.1 hp.2.2 hpint
  rw [hp.1] at this
  rw [heq]
  exact this

end BFY.FiniteStateMFG
