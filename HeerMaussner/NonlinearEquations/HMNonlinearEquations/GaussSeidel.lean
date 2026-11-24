/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Gauss–Seidel method

HM, §15.3.2, pp. 818–819 and footnote 3. To solve `f(x) = 0`, `f : ℝⁿ → ℝⁿ`, a Gauss–Seidel
sweep updates the coordinates in turn, `x_i^{s+1}` solving
`0 = fᵢ(x₁^{s+1}, …, x_{i−1}^{s+1}, xᵢ, x_{i+1}ˢ, …, xₙˢ)` (`gsSweep`, with `gsExact`); the
fixed-point form of footnote 3 instead sets `x_i^{s+1} = Fᵢ(…)` with `F(x) = x − f(x)`
(`gsFixed`).

Carnahan et al.'s condition: on the sup-norm ball `N(x*, ε)` there is `K < 1` with
`∑_{j≠i} |∂fᵢ/∂xⱼ| + |1 − ∂fᵢ/∂xᵢ| ≤ K` for every `i` (`CarnahanCondition`). It makes `F` a
sup-norm contraction with modulus `K` on the ball (`carnahan_lipschitz`). Under it each
univariate equation has a solution within `‖y − x*‖` of `x*ᵢ` (`gs_univariate_exists`), every
such solution moves the coordinate to within `K‖y − x*‖` of `x*ᵢ` (`gs_exact_coord`), a sweep in
either form contracts the error by `K` (`gs_sweep_contract`), and the iterations converge to
`x*` from every starting point in the ball (`gauss_seidel_converges_fixed`,
`gauss_seidel_converges_exact`).

Departures. The book says the iterations "converge to x0"; they converge to `x*`. Footnote 3's
`Fᵢ = xᵢ − fᵢ` gives the fixed-point sweep, while the text describes exact univariate solves;
the condition is proved sufficient for both. The book's strict `< K` is weakened to `≤ K`.
-/

namespace HM.NonlinearEquations

open Filter Topology

variable {n : ℕ}

/-- HM, p. 819: the partial derivative `∂fᵢ/∂xⱼ(x)`. -/
noncomputable def partialD (f : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single j 1) i

/-- HM, p. 819 (Carnahan et al. 1969, p. 308): on the sup-norm ball `N(x*, ε)`, `f` is
differentiable and `∑_{j≠i} |∂fᵢ/∂xⱼ| + |1 − ∂fᵢ/∂xᵢ| ≤ K` for every `i`. -/
def CarnahanCondition (f : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (ε K : ℝ) : Prop :=
  (∀ x ∈ Metric.ball xs ε, DifferentiableAt ℝ f x) ∧
    ∀ x ∈ Metric.ball xs ε, ∀ i,
      ∑ j ∈ Finset.univ.erase i, |partialD f x i j| + |1 - partialD f x i i| ≤ K

/-- HM, p. 819: Carnahan's condition is satisfiable: `f(x) = (x − c)/2` meets it on every ball
around its zero `c` with `K = 1/2`. -/
theorem carnahan_instance (c : Fin n → ℝ) (ε : ℝ) :
    CarnahanCondition (fun x => (1 / 2 : ℝ) • (x - c)) c ε (1 / 2) := by
  have hd : ∀ x, HasFDerivAt (fun x => (1 / 2 : ℝ) • (x - c))
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
    fun x => ((hasFDerivAt_id x).sub_const c).const_smul (1 / 2 : ℝ)
  refine ⟨fun x _ => (hd x).differentiableAt, fun x _ i => ?_⟩
  have hp : ∀ j, partialD (fun x => (1 / 2 : ℝ) • (x - c)) x i j =
      (1 / 2 : ℝ) * (Pi.single j (1 : ℝ) : Fin n → ℝ) i := by
    intro j
    unfold partialD
    rw [(hd x).fderiv]
    simp
  have h0 : ∑ j ∈ Finset.univ.erase i, |partialD (fun x => (1 / 2 : ℝ) • (x - c)) x i j| = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [hp j]
    simp [(Finset.ne_of_mem_erase hj).symm]
  rw [h0, hp i]
  norm_num

/-- HM, p. 819, footnote 3: Carnahan's condition makes `F(x) = x − f(x)` a sup-norm
contraction with modulus `K` on `N(x*, ε)`. -/
theorem carnahan_lipschitz {f : (Fin n → ℝ) → Fin n → ℝ} {xs : Fin n → ℝ} {ε K : ℝ}
    (hK : 0 ≤ K) (hC : CarnahanCondition f xs ε K) {y z : Fin n → ℝ}
    (hy : y ∈ Metric.ball xs ε) (hz : z ∈ Metric.ball xs ε) :
    ‖(y - f y) - (z - f z)‖ ≤ K * ‖y - z‖ := by
  have hF : ∀ x ∈ Metric.ball xs ε,
      HasFDerivAt (fun x => x - f x) (ContinuousLinearMap.id ℝ (Fin n → ℝ) - fderiv ℝ f x) x :=
    fun x hx => (hasFDerivAt_id x).sub (hC.1 x hx).hasFDerivAt
  have hbound : ∀ x ∈ Metric.ball xs ε,
      ‖fderiv ℝ (fun x => x - f x) x‖ ≤ K := by
    intro x hx
    rw [(hF x hx).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hK (fun v => ?_)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
    have hsum : fderiv ℝ f x v = ∑ j, v j • fderiv ℝ f x (Pi.single j 1) := by
      have := LinearMap.pi_apply_eq_sum_univ (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) v
      have hs : ∀ j : Fin n, (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 := by
        intro j
        funext k
        simp [Pi.single_apply, eq_comm]
      simpa [hs] using this
    have hvi : v i = ∑ j, (if i = j then (1 : ℝ) else 0) * v j := by simp
    have hcoord : ((ContinuousLinearMap.id ℝ (Fin n → ℝ) - fderiv ℝ f x) v) i =
        ∑ j, ((if i = j then (1 : ℝ) else 0) - partialD f x i j) * v j := by
      simp only [FunLike.coe_sub, ContinuousLinearMap.coe_id', Pi.sub_apply, id_eq,
        hsum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, partialD, sub_mul,
        Finset.sum_sub_distrib]
      rw [← hvi]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    rw [Real.norm_eq_abs, hcoord]
    have hrow : ∑ j, |(if i = j then (1 : ℝ) else 0) - partialD f x i j| =
        ∑ j ∈ Finset.univ.erase i, |partialD f x i j| + |1 - partialD f x i i| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
      congr 1
      · exact Finset.sum_congr rfl (fun j hj => by
          simp [Ne.symm (Finset.ne_of_mem_erase hj)])
      · simp
    calc |∑ j, ((if i = j then (1 : ℝ) else 0) - partialD f x i j) * v j|
        ≤ ∑ j, |((if i = j then (1 : ℝ) else 0) - partialD f x i j) * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(if i = j then (1 : ℝ) else 0) - partialD f x i j| * ‖v‖ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, |partialD f x i j| + |1 - partialD f x i i|) * ‖v‖ := by
          rw [← Finset.sum_mul, hrow]
      _ ≤ K * ‖v‖ := mul_le_mul_of_nonneg_right (hC.2 x hx i) (norm_nonneg _)
  have := (convex_ball xs ε).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hF x hx).differentiableAt) hbound hz hy
  simpa using this

/-- HM, p. 819: the Gauss–Seidel sweep with coordinate rule `u`: coordinates `0, …, k − 1` have
been replaced in turn, `xᵢ ← u i y` with `y` the current vector. -/
noncomputable def gsPartial (u : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x
  | k + 1 =>
    if h : k < n then Function.update (gsPartial u x k) ⟨k, h⟩ (u ⟨k, h⟩ (gsPartial u x k))
    else gsPartial u x k

/-- HM, p. 819: one full Gauss–Seidel sweep `xˢ ↦ x^{s+1}`. -/
noncomputable def gsSweep (u : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  gsPartial u x n

/-- HM, p. 819, footnote 3: the fixed-point rule `xᵢ ← Fᵢ(y) = yᵢ − fᵢ(y)`. -/
def gsFixed (f : (Fin n → ℝ) → Fin n → ℝ) : Fin n → (Fin n → ℝ) → ℝ :=
  fun i y => y i - f y i

/-- HM, p. 819: a sweep contracts the sup-norm error by `K ∈ [0, 1]` whenever each coordinate
rule obeys `|u i y − x*ᵢ| ≤ K‖y − x*‖` on the ball. -/
theorem gs_sweep_contract {u : Fin n → (Fin n → ℝ) → ℝ} {xs : Fin n → ℝ} {ε K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hu : ∀ i y, y ∈ Metric.ball xs ε → |u i y - xs i| ≤ K * ‖y - xs‖)
    {x : Fin n → ℝ} (hx : x ∈ Metric.ball xs ε) :
    ‖gsSweep u x - xs‖ ≤ K * ‖x - xs‖ := by
  have hx' : ‖x - xs‖ < ε := by simpa [dist_eq_norm] using hx
  have key : ∀ k ≤ n, ‖gsPartial u x k - xs‖ ≤ ‖x - xs‖ ∧
      ∀ j : Fin n, (j : ℕ) < k → |gsPartial u x k j - xs j| ≤ K * ‖x - xs‖ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      have hkn : k < n := hk
      obtain ⟨ih1, ih2⟩ := ih hkn.le
      have hmem : gsPartial u x k ∈ Metric.ball xs ε := by
        simpa [dist_eq_norm] using lt_of_le_of_lt ih1 hx'
      have hnew : |u ⟨k, hkn⟩ (gsPartial u x k) - xs ⟨k, hkn⟩| ≤ K * ‖x - xs‖ :=
        (hu _ _ hmem).trans (mul_le_mul_of_nonneg_left ih1 hK0)
      have hKx : K * ‖x - xs‖ ≤ ‖x - xs‖ := by
        nlinarith [norm_nonneg (x - xs)]
      have hcoord : ∀ j : Fin n, gsPartial u x (k + 1) j =
          if j = ⟨k, hkn⟩ then u ⟨k, hkn⟩ (gsPartial u x k) else gsPartial u x k j := by
        intro j
        simp only [gsPartial, hkn, ↓reduceDIte, Function.update_apply]
      refine ⟨?_, fun j hj => ?_⟩
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => ?_)
        rw [Pi.sub_apply, hcoord j, Real.norm_eq_abs]
        split_ifs with hjk
        · subst hjk; exact hnew.trans hKx
        · have := norm_le_pi_norm (gsPartial u x k - xs) j
          rw [Pi.sub_apply, Real.norm_eq_abs] at this
          exact this.trans ih1
      · rw [hcoord j]
        split_ifs with hjk
        · subst hjk; exact hnew
        · have : (j : ℕ) < k := by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
            · exact h
            · exact absurd (Fin.ext h) hjk
          exact ih2 j this
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j => ?_)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (key n le_rfl).2 j j.isLt

/-- HM, p. 819: if every sweep contracts the error by `K < 1` on the ball, the Gauss–Seidel
iterations from any `x⁰ ∈ N(x*, ε)` stay in the ball, obey `‖xˢ − x*‖ ≤ Kˢ‖x⁰ − x*‖`, and
converge to `x*`. -/
theorem gs_iterate_converges {u : Fin n → (Fin n → ℝ) → ℝ} {xs : Fin n → ℝ} {ε K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hu : ∀ i y, y ∈ Metric.ball xs ε → |u i y - xs i| ≤ K * ‖y - xs‖)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ Metric.ball xs ε) :
    (∀ s, ‖(gsSweep u)^[s] x0 - xs‖ ≤ K ^ s * ‖x0 - xs‖) ∧
      Tendsto (fun s => (gsSweep u)^[s] x0) atTop (𝓝 xs) := by
  have hx0' : ‖x0 - xs‖ < ε := by simpa [dist_eq_norm] using hx0
  have hb : ∀ s, ‖(gsSweep u)^[s] x0 - xs‖ ≤ K ^ s * ‖x0 - xs‖ := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have hpow : K ^ s * ‖x0 - xs‖ ≤ ‖x0 - xs‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hK0 hK1.le)
      have hmem : (gsSweep u)^[s] x0 ∈ Metric.ball xs ε := by
        simpa [dist_eq_norm] using lt_of_le_of_lt (ih.trans hpow) hx0'
      rw [Function.iterate_succ_apply']
      calc ‖gsSweep u ((gsSweep u)^[s] x0) - xs‖ ≤ K * ‖(gsSweep u)^[s] x0 - xs‖ :=
            gs_sweep_contract hK0 hK1.le hu hmem
        _ ≤ K * (K ^ s * ‖x0 - xs‖) := mul_le_mul_of_nonneg_left ih hK0
        _ = K ^ (s + 1) * ‖x0 - xs‖ := by ring
  refine ⟨hb, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).mul_const ‖x0 - xs‖

/-- HM, p. 819, footnote 3, corrected: under Carnahan's condition with `K < 1`, the fixed-point
Gauss–Seidel iterations `x_i^{s+1} = Fᵢ(x₁^{s+1}, …, x_{i−1}^{s+1}, xᵢˢ, …, xₙˢ)` from every
`x⁰ ∈ N(x*, ε)` converge to `x*` (not to `x⁰`), with error at most `Kˢ‖x⁰ − x*‖`. -/
theorem gauss_seidel_converges_fixed {f : (Fin n → ℝ) → Fin n → ℝ} {xs : Fin n → ℝ}
    {ε K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1) (hC : CarnahanCondition f xs ε K) (hroot : f xs = 0)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ Metric.ball xs ε) :
    (∀ s, ‖(gsSweep (gsFixed f))^[s] x0 - xs‖ ≤ K ^ s * ‖x0 - xs‖) ∧
      Tendsto (fun s => (gsSweep (gsFixed f))^[s] x0) atTop (𝓝 xs) := by
  refine gs_iterate_converges hK0 hK1 (fun i y hy => ?_) hx0
  have hxs : xs ∈ Metric.ball xs ε := Metric.mem_ball_self (Metric.pos_of_mem_ball hx0)
  have hL := carnahan_lipschitz hK0 hC hy hxs
  rw [hroot, sub_zero] at hL
  calc |gsFixed f i y - xs i| = ‖((y - f y) - xs) i‖ := by
        simp [gsFixed, Real.norm_eq_abs]
    _ ≤ ‖(y - f y) - xs‖ := norm_le_pi_norm _ i
    _ ≤ K * ‖y - xs‖ := hL

/-- HM, p. 819: under Carnahan's condition, if `t` solves the `i`-th univariate equation
`fᵢ(y₁, …, t, …, yₙ) = 0` with the updated point in `N(x*, ε)`, then `|t − x*ᵢ| ≤ K‖y − x*‖`. -/
theorem gs_exact_coord {f : (Fin n → ℝ) → Fin n → ℝ} {xs : Fin n → ℝ} {ε K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hC : CarnahanCondition f xs ε K) (hroot : f xs = 0)
    {y : Fin n → ℝ} {i : Fin n} {t : ℝ} (hzt : Function.update y i t ∈ Metric.ball xs ε)
    (ht : f (Function.update y i t) i = 0) : |t - xs i| ≤ K * ‖y - xs‖ := by
  set z := Function.update y i t
  have hxs : xs ∈ Metric.ball xs ε := Metric.mem_ball_self (Metric.pos_of_mem_ball hzt)
  have hL := carnahan_lipschitz hK0 hC hzt hxs
  rw [hroot, sub_zero] at hL
  have hti : |t - xs i| ≤ K * ‖z - xs‖ := by
    calc |t - xs i| = ‖((z - f z) - xs) i‖ := by
          simp [z, ht, Real.norm_eq_abs]
      _ ≤ ‖(z - f z) - xs‖ := norm_le_pi_norm _ i
      _ ≤ K * ‖z - xs‖ := hL
  have hz : ‖z - xs‖ ≤ max ‖y - xs‖ |t - xs i| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp [z, Real.norm_eq_abs]
    · have : ‖(y - xs) j‖ ≤ ‖y - xs‖ := norm_le_pi_norm _ j
      simp only [z, Pi.sub_apply, Function.update_of_ne hj] at this ⊢
      exact this.trans (le_max_left _ _)
  rcases le_total ‖y - xs‖ |t - xs i| with h | h
  · rw [max_eq_right h] at hz
    have : |t - xs i| ≤ K * |t - xs i| := hti.trans (mul_le_mul_of_nonneg_left hz hK0)
    have h0 : |t - xs i| = 0 := by nlinarith [abs_nonneg (t - xs i)]
    rw [h0]
    positivity
  · rw [max_eq_left h] at hz
    exact hti.trans (mul_le_mul_of_nonneg_left hz hK0)

/-- HM, p. 819: under Carnahan's condition, for `y ∈ N(x*, ε)` each univariate equation
`fᵢ(y₁, …, t, …, yₙ) = 0` has a solution `t` with `|t − x*ᵢ| ≤ ‖y − x*‖` (so the updated point
stays in the ball). -/
theorem gs_univariate_exists {f : (Fin n → ℝ) → Fin n → ℝ} {xs : Fin n → ℝ} {ε K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hC : CarnahanCondition f xs ε K) (hroot : f xs = 0)
    {y : Fin n → ℝ} (hy : y ∈ Metric.ball xs ε) (i : Fin n) :
    ∃ t, |t - xs i| ≤ ‖y - xs‖ ∧ f (Function.update y i t) i = 0 := by
  set ρ := ‖y - xs‖
  have hρ : ρ < ε := by simpa [ρ, dist_eq_norm] using hy
  have hxs : xs ∈ Metric.ball xs ε := Metric.mem_ball_self (Metric.pos_of_mem_ball hy)
  have hmem : ∀ t ∈ Set.Icc (xs i - ρ) (xs i + ρ), Function.update y i t ∈ Metric.ball xs ε ∧
      ‖Function.update y i t - xs‖ ≤ ρ := by
    intro t ht
    have hle : ‖Function.update y i t - xs‖ ≤ ρ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => ?_)
      by_cases hj : j = i
      · subst hj
        simp only [Pi.sub_apply, Function.update_self, Real.norm_eq_abs]
        exact abs_sub_le_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · have : ‖(y - xs) j‖ ≤ ρ := norm_le_pi_norm _ j
        simpa [Function.update_of_ne hj] using this
    exact ⟨by simpa [dist_eq_norm] using lt_of_le_of_lt hle hρ, hle⟩
  -- `h t = fᵢ(update y i t)` is continuous on the interval and changes sign there
  set h : ℝ → ℝ := fun t => f (Function.update y i t) i
  have hcont : ContinuousOn h (Set.Icc (xs i - ρ) (xs i + ρ)) := by
    have hfc : ContinuousOn f (Metric.ball xs ε) :=
      fun x hx => (hC.1 x hx).continuousAt.continuousWithinAt
    have hup : Continuous (fun t : ℝ => Function.update y i t) := by fun_prop
    have := (hfc.comp hup.continuousOn (fun t ht => (hmem t ht).1))
    exact (continuous_apply i).comp_continuousOn this
  have hF : ∀ t ∈ Set.Icc (xs i - ρ) (xs i + ρ), |t - h t - xs i| ≤ ρ := by
    intro t ht
    have hL := carnahan_lipschitz hK0 hC (hmem t ht).1 hxs
    rw [hroot, sub_zero] at hL
    calc |t - h t - xs i| = ‖((Function.update y i t - f (Function.update y i t)) - xs) i‖ := by
          simp [h, Real.norm_eq_abs]
      _ ≤ ‖(Function.update y i t - f (Function.update y i t)) - xs‖ := norm_le_pi_norm _ i
      _ ≤ K * ‖Function.update y i t - xs‖ := hL
      _ ≤ 1 * ρ := mul_le_mul hK1.le (hmem t ht).2 (norm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hlo : xs i - ρ ∈ Set.Icc (xs i - ρ) (xs i + ρ) := ⟨le_rfl, by linarith⟩
  have hhi : xs i + ρ ∈ Set.Icc (xs i - ρ) (xs i + ρ) := ⟨by linarith, le_rfl⟩
  have h1 : h (xs i - ρ) ≤ 0 := by
    have := (abs_le.1 (hF _ hlo)).1; linarith
  have h2 : 0 ≤ h (xs i + ρ) := by
    have := (abs_le.1 (hF _ hhi)).2; linarith
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc (by linarith) hcont ⟨h1, h2⟩
  exact ⟨t, abs_sub_le_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩, hzero⟩

open Classical in
/-- HM, p. 819: the exact Gauss–Seidel rule: `xᵢ ← t` for a solution `t` of
`fᵢ(y₁, …, t, …, yₙ) = 0` with `|t − x*ᵢ| ≤ ‖y − x*‖` when one exists (else `yᵢ`). -/
noncomputable def gsExact (f : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) :
    Fin n → (Fin n → ℝ) → ℝ :=
  fun i y => if h : ∃ t, |t - xs i| ≤ ‖y - xs‖ ∧ f (Function.update y i t) i = 0
    then Classical.choose h else y i

/-- HM, p. 819, corrected: under Carnahan's condition with `K < 1`, the Gauss–Seidel iterations
with exact univariate solves from every `x⁰ ∈ N(x*, ε)` are well defined (`gs_univariate_exists`)
and converge to `x*`, with error at most `Kˢ‖x⁰ − x*‖`. -/
theorem gauss_seidel_converges_exact {f : (Fin n → ℝ) → Fin n → ℝ} {xs : Fin n → ℝ}
    {ε K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1) (hC : CarnahanCondition f xs ε K) (hroot : f xs = 0)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ Metric.ball xs ε) :
    (∀ s, ‖(gsSweep (gsExact f xs))^[s] x0 - xs‖ ≤ K ^ s * ‖x0 - xs‖) ∧
      Tendsto (fun s => (gsSweep (gsExact f xs))^[s] x0) atTop (𝓝 xs) := by
  refine gs_iterate_converges hK0 hK1 (fun i y hy => ?_) hx0
  have hex := gs_univariate_exists hK0 hK1 hC hroot hy i
  have hρ : ‖y - xs‖ < ε := by simpa [dist_eq_norm] using hy
  have hval : gsExact f xs i y = Classical.choose hex := by
    simp only [gsExact, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  rw [hval]
  refine gs_exact_coord hK0 hK1 hC hroot ?_ hspec.2
  have hle : ‖Function.update y i (Classical.choose hex) - xs‖ ≤ ‖y - xs‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simpa [Real.norm_eq_abs] using hspec.1
    · simpa [Function.update_of_ne hj] using norm_le_pi_norm (y - xs) j
  simpa [dist_eq_norm] using lt_of_le_of_lt hle hρ

end HM.NonlinearEquations
