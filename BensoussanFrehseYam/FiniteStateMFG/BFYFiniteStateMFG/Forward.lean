/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.ODE
import ContinuousTime.MarkovSemigroups

/-!
# The forward (Fokker–Planck) equation on a finite state space

Tool project beyond the text of Bensoussan, Frehse and Yam (2013). The finite-state counterpart
of the Fokker–Planck equation (3.4), p. 11 (and (4.2), p. 15): with a time-dependent generator
`A(t)` (an intensity matrix at each time: rows sum to zero, off-diagonal entries nonnegative,
`A(t) x y` the jump rate from `x` to `y`), the law `m(t)` of the state is a row vector solving

  `ṁ(t) = m(t) A(t)`, i.e. `ṁ_y = ∑_x m_x A_{xy}`, `m(0) = m₀`

(`ṁ = Aᵀm` in column form; `A*m + div(gm)` of the diffusion becomes `−Aᵀm`).

Proved here, for a generator continuous in time on `[0, T]`:
* existence and uniqueness (`fsm_fp_exists`, `fsm_fp_unique`);
* conservation of mass (`fsm_fp_sum`) and positivity (`fsm_fp_nonneg`), hence preservation of
  probability vectors (`fsm_fp_isDistribution`); positivity is proved by solving the equation
  with the positive part `m⁺` in place of `m`, showing that solution stays nonnegative, and
  invoking uniqueness;
* for a constant generator `Q` the solution is `m₀ e^{tQ}` (`fsm_fp_const`), by the Kolmogorov
  forward equation of Sargent–Stachurski (`kolmogorov_forward`).

The set of probability vectors uses `IsDistribution` of Sargent–Stachurski; it is compact and
convex (`fsm_isCompact_simplex`, `fsm_convex_simplex`).
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X : Type*} [Fintype X]

/-- The set of probability vectors on `X`. -/
def fsm_simplex : Set (X → ℝ) := {m | IsDistribution m}

/-- The probability vectors form a convex set. -/
theorem fsm_convex_simplex : Convex ℝ (fsm_simplex : Set (X → ℝ)) := by
  intro m hm m' hm' a b ha hb hab
  refine ⟨fun x => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hm.nonneg x)) (mul_nonneg hb (hm'.nonneg x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hm.sum_eq_one, hm'.sum_eq_one, mul_one, hab]

/-- The probability vectors form a closed set. -/
theorem fsm_isClosed_simplex : IsClosed (fsm_simplex : Set (X → ℝ)) := by
  have h1 : IsClosed {m : X → ℝ | ∀ x, 0 ≤ m x} := by
    have : {m : X → ℝ | ∀ x, 0 ≤ m x} = ⋂ x, {m | 0 ≤ m x} := by
      ext m
      simp
    rw [this]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed {m : X → ℝ | ∑ x, m x = 1} :=
    isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
  have : (fsm_simplex : Set (X → ℝ)) = {m | ∀ x, 0 ≤ m x} ∩ {m | ∑ x, m x = 1} := by
    ext m
    exact ⟨fun h => ⟨h.nonneg, h.sum_eq_one⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this]
  exact h1.inter h2

/-- The probability vectors form a compact set. -/
theorem fsm_isCompact_simplex : IsCompact (fsm_simplex : Set (X → ℝ)) := by
  refine Metric.isCompact_of_isClosed_isBounded fsm_isClosed_simplex ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun m hm => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg x), ← hm.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => hm.nonneg y) (Finset.mem_univ x)

/-- A distribution has entries at most one. -/
theorem fsm_le_one_of_mem_simplex {m : X → ℝ} (hm : m ∈ fsm_simplex) (x : X) : m x ≤ 1 := by
  rw [← hm.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => hm.nonneg y) (Finset.mem_univ x)

/-- The simplex is nonempty when `X` is. -/
theorem fsm_simplex_nonempty [Nonempty X] : (fsm_simplex : Set (X → ℝ)).Nonempty := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨Pi.single x₀ 1, fun x => ?_, ?_⟩
  · by_cases h : x = x₀
    · subst h; simp
    · simp [h]
  · simp

/-- Mass balance of an intensity matrix: `∑_y (mA)_y = 0` for every `m`. -/
theorem fsm_sum_vecMul_eq_zero {A : Matrix X X ℝ} (hA : IsIntensity A) (m : X → ℝ) :
    ∑ y, (m ᵥ* A) y = 0 := by
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hA.2]

/-- The entries of `m A` bounded by the sup norm: `‖mA‖ ≤ (card X · B) ‖m‖` if `|A x y| ≤ B`. -/
theorem fsm_norm_vecMul_le {A : Matrix X X ℝ} {B : ℝ} (hB : ∀ x y, |A x y| ≤ B) (m : X → ℝ) :
    ‖m ᵥ* A‖ ≤ (Fintype.card X * B) * ‖m‖ := by
  have hB0 : 0 ≤ B ∨ IsEmpty X := by
    rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hB x x))
  rcases hB0 with hB0 | hX
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y => ?_
    rw [Real.norm_eq_abs, vecMul, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |m x * A x y| ≤ ∑ _x : X, ‖m‖ * B := Finset.sum_le_sum fun x _ => by
          rw [abs_mul]
          exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm m x) (hB x y)
            (abs_nonneg _) (norm_nonneg _)
      _ = (Fintype.card X * B) * ‖m‖ := by rw [Finset.sum_const, Finset.card_univ]; ring
  · rw [Subsingleton.elim (m ᵥ* A) 0, norm_zero]
    simp [Fintype.card_eq_zero]

/-- The same bound for `A *ᵥ u`. -/
theorem fsm_norm_mulVec_le {A : Matrix X X ℝ} {B : ℝ} (hB : ∀ x y, |A x y| ≤ B) (u : X → ℝ) :
    ‖A *ᵥ u‖ ≤ (Fintype.card X * B) * ‖u‖ := by
  rw [← Matrix.vecMul_transpose]
  exact fsm_norm_vecMul_le (fun x y => hB y x) u

omit [Fintype X] in
/-- A generator continuous on `[0, T]` has uniformly bounded entries there. -/
theorem fsm_exists_entry_bound [Finite X] {A : ℝ → Matrix X X ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ B := by
  have := Fintype.ofFinite X
  choose C hC using fun p : X × X => isCompact_Icc.exists_bound_of_continuousOn (hA p.1 p.2)
  refine ⟨∑ p, max (C p) 0, Finset.sum_nonneg fun p _ => le_max_right _ _, fun t ht x y => ?_⟩
  calc |A t x y| ≤ max (C (x, y)) 0 := (hC (x, y) t ht).trans (le_max_left _ _)
    _ ≤ ∑ p, max (C p) 0 :=
      Finset.single_le_sum (f := fun p => max (C p) 0) (fun p _ => le_max_right _ _)
        (Finset.mem_univ (x, y))

/-- The Fokker–Planck vector field `m ↦ m A(t)`, finite-state form of `−A*m − div(gm)`
in (3.4). -/
def fsm_fpField (A : ℝ → Matrix X X ℝ) (t : ℝ) (m : X → ℝ) : X → ℝ := m ᵥ* A t

/-- The Fokker–Planck field is Lipschitz, uniformly on `[0, T]`, for a continuous generator. -/
theorem fsm_fpField_lipschitz {A : ℝ → Matrix X X ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzWith K (fsm_fpField A t) := by
  obtain ⟨B, hB0, hB⟩ := fsm_exists_entry_bound hA
  refine ⟨⟨Fintype.card X * B, by positivity⟩, fun t ht => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun m m' => ?_
  rw [dist_eq_norm, dist_eq_norm, fsm_fpField, fsm_fpField, ← Matrix.sub_vecMul]
  exact fsm_norm_vecMul_le (hB t ht) _

/-- The Fokker–Planck field is continuous in time for a continuous generator. -/
theorem fsm_fpField_continuousOn {A : ℝ → Matrix X X ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) (m : X → ℝ) :
    ContinuousOn (fun t => fsm_fpField A t m) (Icc 0 T) := by
  refine continuousOn_pi.2 fun y => ?_
  simp only [fsm_fpField, vecMul, dotProduct]
  exact continuousOn_finsetSum _ fun x _ => continuousOn_const.mul (hA x y)

/-- **Existence for the forward equation** (finite-state (3.4)): for a generator continuous on
`[0, T]` the problem `ṁ = m A(t)`, `m(0) = m₀` has a solution on `[0, T]`. -/
theorem fsm_fp_exists {A : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) (m₀ : X → ℝ) :
    ∃ m : ℝ → X → ℝ, m 0 = m₀ ∧ fsm_IsSol (fsm_fpField A) T m := by
  obtain ⟨K, hK⟩ := fsm_fpField_lipschitz hA
  exact fsm_ode_exists hT (fsm_fpField_continuousOn hA) hK m₀

/-- **Uniqueness for the forward equation.** -/
theorem fsm_fp_unique {A : ℝ → Matrix X X ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m m' : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (hm' : fsm_IsSol (fsm_fpField A) T m')
    (h0 : m 0 = m' 0) : EqOn m m' (Icc 0 T) := by
  obtain ⟨K, hK⟩ := fsm_fpField_lipschitz hA
  exact fsm_ode_unique hK hm hm' h0

/-- The derivative of the total mass along a solution of `ṁ = mA(t) + r(t)`. -/
theorem fsm_hasDerivWithinAt_sum {m : ℝ → X → ℝ} {m' : X → ℝ} {T t : ℝ}
    (hm : HasDerivWithinAt m m' (Icc 0 T) t) :
    HasDerivWithinAt (fun s => ∑ x, m s x) (∑ x, m' x) (Icc 0 T) t :=
  HasDerivWithinAt.fun_sum fun x _ => (hasDerivWithinAt_pi.1 hm) x

/-- A function with zero derivative within `[0, T]` is constant on `[0, T]`. -/
theorem fsm_const_of_deriv_zero {g : ℝ → ℝ} {T : ℝ}
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g 0 (Icc 0 T) t) : ∀ t ∈ Icc 0 T, g t = g 0 :=
  constant_of_has_deriv_right_zero (fun t ht => (hg t ht).continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩))

/-- **Conservation of mass** along the forward equation. -/
theorem fsm_fp_sum {A : ℝ → Matrix X X ℝ} {T : ℝ} (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t))
    {m : ℝ → X → ℝ} (hm : fsm_IsSol (fsm_fpField A) T m) :
    ∀ t ∈ Icc 0 T, ∑ x, m t x = ∑ x, m 0 x := by
  refine fsm_const_of_deriv_zero fun t ht => ?_
  have h := fsm_hasDerivWithinAt_sum (hm t ht)
  rwa [fsm_fpField, fsm_sum_vecMul_eq_zero (hgen t ht)] at h

/-- The positive part, componentwise. -/
def fsm_pos (w : X → ℝ) : X → ℝ := fun x => max (w x) 0

/-- The positive part is `1`-Lipschitz in the sup norm. -/
theorem fsm_pos_lipschitz : LipschitzWith 1 (fsm_pos (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun x => ?_
  rw [Real.dist_eq, fsm_pos, fsm_pos]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist v w x)

/-- **Positivity of the forward equation**: a solution with `m(0) ≥ 0` stays nonnegative on
`[0, T]` when `A(t)` is an intensity matrix continuous in `t`. -/
theorem fsm_fp_nonneg {A : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t))
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (h0 : ∀ x, 0 ≤ m 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x := by
  classical
  obtain ⟨K, hK⟩ := fsm_fpField_lipschitz hA
  -- the auxiliary field `m ↦ m⁺ A(t)`
  set G : ℝ → (X → ℝ) → (X → ℝ) := fun t w => fsm_fpField A t (fsm_pos w) with hG
  have hGc : ∀ w, ContinuousOn (G · w) (Icc 0 T) := fun w => fsm_fpField_continuousOn hA _
  have hGl : ∀ t ∈ Icc 0 T, LipschitzWith K (G t) := fun t ht => by
    have := (hK t ht).comp fsm_pos_lipschitz
    rwa [mul_one] at this
  obtain ⟨β, hβ0, hβ⟩ := fsm_ode_exists hT hGc hGl (m 0)
  have hβnn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ β t x := by
    intro t ht x
    refine fsm_nonneg_of_deriv (g := fun s => β s x)
      (fun s hs => (hasDerivWithinAt_pi.1 (hβ s hs)) x) (by rw [hβ0]; exact h0 x)
      (fun s hs hneg => ?_) t ht
    simp only [hG, fsm_fpField, vecMul, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hx : fsm_pos (β s) x = 0 := by simp [fsm_pos, hneg.le]
    rw [hx, zero_mul, zero_add]
    exact Finset.sum_nonneg fun y hy => mul_nonneg (le_max_right _ _)
      ((hgen s hs).1 y x (Finset.ne_of_mem_erase hy))
  have hβsol : fsm_IsSol (fsm_fpField A) T β := by
    intro t ht
    have h := hβ t ht
    have hp : fsm_pos (β t) = β t := funext fun x => max_eq_left (hβnn t ht x)
    simp only [hG, hp] at h
    exact h
  have heq := fsm_fp_unique hA hm hβsol hβ0.symm
  intro t ht x
  rw [heq ht]
  exact hβnn t ht x

/-- **Preservation of probability vectors** by the forward equation. -/
theorem fsm_fp_isDistribution {A : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t))
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (h0 : IsDistribution (m 0)) :
    ∀ t ∈ Icc 0 T, IsDistribution (m t) := fun t ht =>
  ⟨fsm_fp_nonneg hT hgen hA hm h0.nonneg t ht, by rw [fsm_fp_sum hgen hm t ht, h0.sum_eq_one]⟩

variable [DecidableEq X]

/-- **Constant generator**: `m(t) = m₀ e^{tQ}` solves the forward equation (the Kolmogorov
forward equation of Sargent–Stachurski, row form). -/
theorem fsm_fp_const_isSol (Q : Matrix X X ℝ) (T : ℝ) (m₀ : X → ℝ) :
    fsm_IsSol (fsm_fpField fun _ => Q) T (fun t => m₀ ᵥ* NormedSpace.exp (t • Q)) := by
  intro t _
  refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun y => ?_)
  simp only [fsm_fpField, vecMul_vecMul]
  simp only [vecMul, dotProduct]
  exact HasDerivAt.fun_sum fun x _ => (kolmogorov_forward Q t x y).const_mul (m₀ x)

/-- For a constant intensity matrix `Q`, the unique solution of the forward equation is
`m₀ e^{tQ}`. -/
theorem fsm_fp_const {Q : Matrix X X ℝ} {T : ℝ} {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField fun _ => Q) T m) :
    ∀ t ∈ Icc 0 T, m t = m 0 ᵥ* NormedSpace.exp (t • Q) := by
  intro t ht
  have h := fsm_fp_unique (A := fun _ => Q) (fun _ _ => continuousOn_const) hm
    (fsm_fp_const_isSol Q T (m 0)) (by simp) ht
  exact h

end BFY.FiniteStateMFG
