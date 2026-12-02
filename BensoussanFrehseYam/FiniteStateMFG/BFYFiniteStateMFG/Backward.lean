/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Forward
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The backward (policy-evaluation) equation and the duality identity

Tool project beyond the text of Bensoussan, Frehse and Yam (2013). The finite-state counterpart
of the linear backward equation (4.14), p. 19, `−∂u/∂t + Au − g·Du = f`, `u(T) = h`: with a
time-dependent generator `A(t)` and a running cost `c(t) ∈ ℝ^X`,

  `−u̇ = A(t) u + c(t)`,  `u(T) = g`.

Proved here:
* existence and uniqueness of the terminal value problem (`fsm_bw_exists`, `fsm_bw_unique`);
* the **duality identity** (the finite-state form of the pairing of `A` with `A*` used throughout
  Chapters 3 and 4): if `ṁ = mA + r` and `−u̇ = Au + c` then
  `d/dt ⟨m, u⟩ = ⟨r, u⟩ − ⟨m, c⟩` (`fsm_duality_deriv`), and integrated over `[0, T]`
  (`fsm_duality`);
* the **cost representation** (4.15), p. 19 (and (3.10)): for the law `m` of a feedback, the
  cost `∫₀ᵀ ⟨m, c⟩ dt + ⟨m(T), g⟩` equals `⟨m₀, u(0)⟩` (`fsm_cost_eq_initial`).
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X : Type*} [Fintype X]

/-- The backward field `u ↦ −(A(t)u + c(t))`, so that `u̇ = fsm_bwField A c t u` is
`−u̇ = Au + c`. -/
def fsm_bwField (A : ℝ → Matrix X X ℝ) (c : ℝ → X → ℝ) (t : ℝ) (u : X → ℝ) : X → ℝ :=
  -(A t *ᵥ u + c t)

/-- The backward field is Lipschitz, uniformly on `[0, T]`, for a continuous generator. -/
theorem fsm_bwField_lipschitz {A : ℝ → Matrix X X ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) (c : ℝ → X → ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzWith K (fsm_bwField A c t) := by
  obtain ⟨B, hB0, hB⟩ := fsm_exists_entry_bound hA
  refine ⟨⟨Fintype.card X * B, by positivity⟩, fun t ht => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun u u' => ?_
  rw [dist_eq_norm, dist_eq_norm, fsm_bwField, fsm_bwField,
    show -(A t *ᵥ u + c t) - -(A t *ᵥ u' + c t) = -(A t *ᵥ (u - u')) by
      rw [Matrix.mulVec_sub]; abel, norm_neg]
  exact fsm_norm_mulVec_le (hB t ht) _

/-- The backward field is continuous in time for a continuous generator and running cost. -/
theorem fsm_bwField_continuousOn {A : ℝ → Matrix X X ℝ} {c : ℝ → X → ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T))
    (hc : ∀ x, ContinuousOn (fun t => c t x) (Icc 0 T)) (u : X → ℝ) :
    ContinuousOn (fun t => fsm_bwField A c t u) (Icc 0 T) := by
  refine continuousOn_pi.2 fun x => ?_
  simp only [fsm_bwField, Pi.neg_apply, Pi.add_apply, mulVec, dotProduct]
  exact ((continuousOn_finsetSum _ fun y _ => (hA x y).mul continuousOn_const).add (hc x)).neg

/-- **Existence for the backward equation** `−u̇ = A(t)u + c(t)`, `u(T) = g`. -/
theorem fsm_bw_exists {A : ℝ → Matrix X X ℝ} {c : ℝ → X → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T))
    (hc : ∀ x, ContinuousOn (fun t => c t x) (Icc 0 T)) (g : X → ℝ) :
    ∃ u : ℝ → X → ℝ, u T = g ∧ fsm_IsSol (fsm_bwField A c) T u := by
  obtain ⟨K, hK⟩ := fsm_bwField_lipschitz hA c
  exact fsm_ode_exists_backward hT (fsm_bwField_continuousOn hA hc) hK g

/-- **Uniqueness for the backward equation.** -/
theorem fsm_bw_unique {A : ℝ → Matrix X X ℝ} {c : ℝ → X → ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {u u' : ℝ → X → ℝ}
    (hu : fsm_IsSol (fsm_bwField A c) T u) (hu' : fsm_IsSol (fsm_bwField A c) T u')
    (hT : u T = u' T) : EqOn u u' (Icc 0 T) := by
  obtain ⟨K, hK⟩ := fsm_bwField_lipschitz hA c
  exact fsm_ode_unique_backward hK hu hu' hT

/-- Product rule for the pairing `⟨m, u⟩ = ∑_x m_x u_x`. -/
theorem fsm_hasDerivWithinAt_dot {m u : ℝ → X → ℝ} {m' u' : X → ℝ} {s : Set ℝ} {t : ℝ}
    (hm : HasDerivWithinAt m m' s t) (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r => m r ⬝ᵥ u r) (m' ⬝ᵥ u t + m t ⬝ᵥ u') s t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun x _ =>
    ((hasDerivWithinAt_pi.1 hm) x).mul ((hasDerivWithinAt_pi.1 hu) x)

/-- **Duality identity, differential form.** If `ṁ = mA(t) + r(t)` and `−u̇ = A(t)u + c(t)`
then `d/dt ⟨m, u⟩ = ⟨r, u⟩ − ⟨m, c⟩`: the generator terms cancel since `⟨mA, u⟩ = ⟨m, Au⟩`. -/
theorem fsm_duality_deriv {A : ℝ → Matrix X X ℝ} {r c : ℝ → X → ℝ} {m u : ℝ → X → ℝ}
    {s : Set ℝ} {t : ℝ} (hm : HasDerivWithinAt m (m t ᵥ* A t + r t) s t)
    (hu : HasDerivWithinAt u (fsm_bwField A c t (u t)) s t) :
    HasDerivWithinAt (fun r => m r ⬝ᵥ u r) (r t ⬝ᵥ u t - m t ⬝ᵥ c t) s t := by
  convert fsm_hasDerivWithinAt_dot hm hu using 1
  simp only [fsm_bwField, add_dotProduct, dotProduct_neg, dotProduct_add,
    Matrix.dotProduct_mulVec]
  ring

/-- **Duality identity, integrated.** If `ṁ = mA + r` and `−u̇ = Au + c` on `[0, T]` and
`⟨r, u⟩ − ⟨m, c⟩` is integrable, then
`⟨m(T), u(T)⟩ − ⟨m(0), u(0)⟩ = ∫₀ᵀ (⟨r, u⟩ − ⟨m, c⟩) dt`. -/
theorem fsm_duality {A : ℝ → Matrix X X ℝ} {r c : ℝ → X → ℝ} {m u : ℝ → X → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hm : ∀ t ∈ Icc 0 T, HasDerivWithinAt m (m t ᵥ* A t + r t) (Icc 0 T) t)
    (hu : fsm_IsSol (fsm_bwField A c) T u)
    (hint : IntervalIntegrable (fun t => r t ⬝ᵥ u t - m t ⬝ᵥ c t) volume 0 T) :
    (∫ t in (0)..T, (r t ⬝ᵥ u t - m t ⬝ᵥ c t)) = m T ⬝ᵥ u T - m 0 ⬝ᵥ u 0 := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => m s ⬝ᵥ u s)
      (r t ⬝ᵥ u t - m t ⬝ᵥ c t) (Icc 0 T) t := fun t ht => fsm_duality_deriv (hm t ht) (hu t ht)
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
    (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) hint
  exact (hd t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩)

/-- **Cost representation** (4.15), p. 19, finite-state form: if `m` is the law
(`ṁ = mA`) and `u` solves `−u̇ = Au + c`, `u(T) = g`, then
`∫₀ᵀ ⟨m, c⟩ dt + ⟨m(T), g⟩ = ⟨m(0), u(0)⟩`. -/
theorem fsm_cost_eq_initial {A : ℝ → Matrix X X ℝ} {c : ℝ → X → ℝ} {m u : ℝ → X → ℝ} {T : ℝ}
    {g : X → ℝ} (hT : 0 ≤ T) (hm : fsm_IsSol (fsm_fpField A) T m)
    (hu : fsm_IsSol (fsm_bwField A c) T u) (huT : u T = g)
    (hint : IntervalIntegrable (fun t => m t ⬝ᵥ c t) volume 0 T) :
    (∫ t in (0)..T, m t ⬝ᵥ c t) + m T ⬝ᵥ g = m 0 ⬝ᵥ u 0 := by
  have h := fsm_duality (r := fun _ => 0) hT (fun t ht => by
    simpa [fsm_fpField] using hm t ht) hu
    (by simp only [zero_dotProduct, zero_sub]; exact hint.neg)
  simp only [zero_dotProduct, zero_sub, intervalIntegral.integral_neg] at h
  rw [← huT]
  linarith

end BFY.FiniteStateMFG
