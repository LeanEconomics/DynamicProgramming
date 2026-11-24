/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMStationaryDistributions.Lottery
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# The household problem with a perceived law of motion (HM (9.11), Algorithms 9.3.1, 9.4.1)

Heer and Maußner (HM), §9.3.1, pp. 491–495, and §9.4.2, pp. 508–509. In Step 4 of
Algorithms 9.3.1 and 9.4.1 the household solves the Bellman equation (9.11)
`v(ε, a, K) = max_{a′} u(c) + β Σ_{ε′} π(ε′|ε) v(ε′, a′, K′(K))` on a grid
`(ε, aᵢ, K_j)`; the perceived next-period capital `K′ = e^{γ₀+γ₁ ln K_j}` is generally not a
grid point and `v(·, ·, K′)` is evaluated by linear interpolation between the neighbouring
`K` nodes (p. 494).

* `pb_T`: the Bellman operator `(Tv)(s) = max_{a ∈ C(s)} R(s, a) + β Σ_{s′} P(s, a, s′)v(s′)`
  on functions of a finite state set, for any nonnegative weights `P` summing to one.
* `pb_T_dist_le`, `pb_T_contracting`: `T` is a `β`-contraction in the sup norm, so (9.11) has a
  unique solution and value function iteration converges to it from every initial guess,
  e.g. the "consume current income forever" guess of p. 494 (`pb_vfi_converges`).
* `pb_interpKernel`, `pb_interpKernel_nonneg`, `pb_interpKernel_sum`: the continuation weights
  of Step 4, `P((ε, i, j), k, (ε′, i′, j′)) = π(ε′|ε)·[i′ = k]·w_{j′}(K′(ε, j))`, with
  `w` the linear-interpolation (lottery) weights of `K′` between grid nodes (Ch 8's
  `lotteryWeight`), are nonnegative and sum to one, so linear interpolation in `K` preserves
  the contraction (`alg_9_3_1_step4_contraction`). With `ε` replaced by the pair `(Z, ε)` and
  `K′` depending on `Z`, this is Step 4 of Algorithm 9.4.1 with the law (9.26).

The book gives no convergence statement for Step 4; it refers to the methods of Part I.
-/

namespace HM.DistributionDynamics

open Finset

variable {S A : Type*} [Fintype S]

/-- The Bellman operator `(Tv)(s) = max_{a ∈ C(s)} R(s, a) + β Σ_{s′} P(s, a, s′) v(s′)` on a
finite state set with nonempty choice sets `C(s)` (HM, (9.11), p. 491). -/
noncomputable def pb_T (C : S → Finset A) (hC : ∀ s, (C s).Nonempty) (R : S → A → ℝ)
    (P : S → A → S → ℝ) (β : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s => (C s).sup' (hC s) fun a => R s a + β * ∑ s', P s a s' * v s'

omit [Fintype S] in
/-- Maxima over a nonempty finite set differ by at most the largest pointwise difference. -/
theorem pb_sup'_sub {s : Finset A} (h : s.Nonempty) {f g : A → ℝ} {M : ℝ}
    (hfg : ∀ a ∈ s, |f a - g a| ≤ M) : |s.sup' h f - s.sup' h g| ≤ M := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le h _ fun a ha => ?_
    have := (abs_sub_le_iff.1 (hfg a ha)).1
    linarith [Finset.le_sup' g ha]
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le h _ fun a ha => ?_
    have := (abs_sub_le_iff.1 (hfg a ha)).2
    linarith [Finset.le_sup' f ha]

/-- HM, (9.11): with nonnegative continuation weights summing to one and `β ≥ 0`, the Bellman
operator satisfies `‖Tv − Tw‖ ≤ β‖v − w‖` in the sup norm. -/
theorem pb_T_dist_le {C : S → Finset A} (hC : ∀ s, (C s).Nonempty) (R : S → A → ℝ)
    {P : S → A → S → ℝ} (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    {β : ℝ} (hβ : 0 ≤ β) (v w : S → ℝ) :
    dist (pb_T C hC R P β v) (pb_T C hC R P β w) ≤ β * dist v w := by
  refine (dist_pi_le_iff (mul_nonneg hβ dist_nonneg)).2 fun s => ?_
  rw [Real.dist_eq]
  refine pb_sup'_sub (hC s) fun a _ => ?_
  have hsum : |∑ s', P s a s' * v s' - ∑ s', P s a s' * w s'| ≤ dist v w := by
    rw [← sum_sub_distrib]
    calc |∑ s', (P s a s' * v s' - P s a s' * w s')|
        ≤ ∑ s', |P s a s' * v s' - P s a s' * w s'| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ s', P s a s' * dist v w := by
          refine sum_le_sum fun s' _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hP0 s a s'), ← Real.dist_eq]
          exact mul_le_mul_of_nonneg_left (dist_le_pi_dist v w s') (hP0 s a s')
      _ = dist v w := by rw [← sum_mul, hP1, one_mul]
  have e : R s a + β * ∑ s', P s a s' * v s' - (R s a + β * ∑ s', P s a s' * w s') =
      β * (∑ s', P s a s' * v s' - ∑ s', P s a s' * w s') := by ring
  rw [e, abs_mul, abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left hsum hβ

/-- HM, (9.11): for `0 ≤ β < 1` the Bellman operator is a contraction with modulus `β`. -/
theorem pb_T_contracting {C : S → Finset A} (hC : ∀ s, (C s).Nonempty) (R : S → A → ℝ)
    {P : S → A → S → ℝ} (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (pb_T C hC R P β) :=
  ⟨NNReal.coe_lt_coe.1 (by rw [NNReal.coe_one]; exact hβ1),
    LipschitzWith.of_dist_le_mul fun v w => pb_T_dist_le hC R hP0 hP1 hβ0 v w⟩

/-- HM, (9.11), Step 4 of Algorithms 9.3.1 and 9.4.1: the Bellman equation has a unique
solution `v*`, and value function iteration converges to it from every initial guess `v₀`. -/
theorem pb_vfi_converges {C : S → Finset A} (hC : ∀ s, (C s).Nonempty) (R : S → A → ℝ)
    {P : S → A → S → ℝ} (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃! vs : S → ℝ, pb_T C hC R P β vs = vs ∧
      ∀ v₀, Filter.Tendsto (fun n => (pb_T C hC R P β)^[n] v₀) Filter.atTop (nhds vs) := by
  have hc := pb_T_contracting hC R hP0 hP1 hβ0 hβ1
  refine ⟨ContractingWith.fixedPoint _ hc, ⟨ContractingWith.fixedPoint_isFixedPt hc,
    fun v₀ => ContractingWith.tendsto_iterate_fixedPoint hc v₀⟩, fun w hw => ?_⟩
  exact ContractingWith.fixedPoint_unique hc hw.1

variable {E : Type*} [Fintype E] {m nK : ℕ}

/-- HM, p. 494: the continuation weights of Step 4 of Algorithm 9.3.1 on states
`(ε, aᵢ, K_j)` with choice `a′ = a_k`: `π(ε′|ε)·[i′ = k]·w_{j′}(K′(ε, j))`, where `w` are the
linear-interpolation weights of `K′ = K′(ε, j)` between the nodes `K_{J(ε, j)}` and
`K_{J(ε, j)+1}` of the capital grid `Kg`. -/
noncomputable def pb_interpKernel (pr : E → E → ℝ) (Kg : ℕ → ℝ) (J : E → Fin (nK + 2) → ℕ)
    (Kp : E → Fin (nK + 2) → ℝ) :
    E × Fin m × Fin (nK + 2) → Fin m → E × Fin m × Fin (nK + 2) → ℝ :=
  fun s k s' => pr s.1 s'.1 * (if s'.2.1 = k then 1 else 0) *
    HM.StationaryDistributions.lotteryWeight Kg (J s.1 s.2.2) (Kp s.1 s.2.2) s'.2.2

omit [Fintype E] in
/-- HM, p. 494: the interpolation weights are nonnegative when `π` is and `K′` lies in its
cell of the capital grid. -/
theorem pb_interpKernel_nonneg {pr : E → E → ℝ} (hpr0 : ∀ e e', 0 ≤ pr e e') {Kg : ℕ → ℝ}
    (hK : StrictMono Kg) {J : E → Fin (nK + 2) → ℕ} {Kp : E → Fin (nK + 2) → ℝ}
    (hcell : ∀ e j, Kg (J e j) ≤ Kp e j ∧ Kp e j ≤ Kg (J e j + 1))
    (s : E × Fin m × Fin (nK + 2)) (k : Fin m) (s' : E × Fin m × Fin (nK + 2)) :
    0 ≤ pb_interpKernel pr Kg J Kp s k s' := by
  unfold pb_interpKernel
  refine mul_nonneg (mul_nonneg (hpr0 _ _) (by split_ifs <;> norm_num)) ?_
  exact HM.StationaryDistributions.lottery_nonneg (hK (Nat.lt_add_one _))
    (hcell _ _).1 (hcell _ _).2 _

/-- HM, p. 494: the interpolation weights sum to one when `π` is row-stochastic and every cell
index is at most `nK`. -/
theorem pb_interpKernel_sum {pr : E → E → ℝ} (hpr1 : ∀ e, ∑ e', pr e e' = 1) {Kg : ℕ → ℝ}
    (hK : StrictMono Kg) {J : E → Fin (nK + 2) → ℕ} (hJ : ∀ e j, J e j ≤ nK)
    (Kp : E → Fin (nK + 2) → ℝ) (s : E × Fin m × Fin (nK + 2)) (k : Fin m) :
    ∑ s', pb_interpKernel pr Kg J Kp s k s' = 1 := by
  have hw : ∑ j' : Fin (nK + 2),
      HM.StationaryDistributions.lotteryWeight Kg (J s.1 s.2.2) (Kp s.1 s.2.2) j' = 1 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j => HM.StationaryDistributions.lotteryWeight Kg (J s.1 s.2.2) (Kp s.1 s.2.2) j)]
    exact HM.StationaryDistributions.lottery_sum_one (hK (Nat.lt_add_one _)).ne
      (by have := hJ s.1 s.2.2; omega)
  simp only [pb_interpKernel, Fintype.sum_prod_type]
  have hi : ∀ e', ∑ i' : Fin m, ∑ j' : Fin (nK + 2), pr s.1 e' * (if i' = k then 1 else 0) *
      HM.StationaryDistributions.lotteryWeight Kg (J s.1 s.2.2) (Kp s.1 s.2.2) j' =
      pr s.1 e' := fun e' => by
    simp only [← mul_sum, hw, mul_one, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte]
  simp only [hi, hpr1]

/-- HM, Algorithm 9.3.1, Step 4, p. 494 (and Algorithm 9.4.1 with `ε` replaced by `(Z, ε)`):
with the perceived next-period capital `K′` interpolated linearly on the capital grid, the
Bellman operator of (9.11) on the grid `(ε, aᵢ, K_j)` is a `β`-contraction; hence it has a
unique fixed point and value function iteration converges. -/
theorem alg_9_3_1_step4_contraction {pr : E → E → ℝ} (hpr0 : ∀ e e', 0 ≤ pr e e')
    (hpr1 : ∀ e, ∑ e', pr e e' = 1) {Kg : ℕ → ℝ} (hK : StrictMono Kg)
    {J : E → Fin (nK + 2) → ℕ} (hJ : ∀ e j, J e j ≤ nK) {Kp : E → Fin (nK + 2) → ℝ}
    (hcell : ∀ e j, Kg (J e j) ≤ Kp e j ∧ Kp e j ≤ Kg (J e j + 1))
    {C : E × Fin m × Fin (nK + 2) → Finset (Fin m)} (hC : ∀ s, (C s).Nonempty)
    (R : E × Fin m × Fin (nK + 2) → Fin m → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃! vs, pb_T C hC R (pb_interpKernel pr Kg J Kp) β vs = vs ∧
      ∀ v₀, Filter.Tendsto (fun n => (pb_T C hC R (pb_interpKernel pr Kg J Kp) β)^[n] v₀)
        Filter.atTop (nhds vs) :=
  pb_vfi_converges hC R (pb_interpKernel_nonneg hpr0 hK hcell)
    (pb_interpKernel_sum hpr1 hK hJ Kp) hβ0 hβ1

end HM.DistributionDynamics
