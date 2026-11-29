/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMNonlinearEquations.SingleEquations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local convergence of the secant method

HM, (15.11), p. 818 and footnote 2 (Dennis and Schnabel 1983, Theorem 2.6.3): the secant
iteration `x^{s+2} = xˢ − (x^{s+1} − xˢ)f(xˢ)/(f(x^{s+1}) − f(xˢ))` converges "under suitable
conditions". Proved here: if near the zero `x*` the derivative `f′` is Lipschitz with constant
`L` and bounded away from zero, `|f′| ≥ m > 0`, then each step obeys
`|e_{s+2}| ≤ (2L/m)|e_s| max{|e_s|, |e_{s+1}|}` (`secant_step_bound`), and from any two distinct
starting points close enough to `x*` the iterations are well defined (consecutive iterates
differ until they reach `x*`) and converge to `x*` (`eq_15_11_converges`).

The bound is the two-step superlinear estimate behind the order `(1 + √5)/2`; the order itself is
not formalised.
-/

namespace HM.NonlinearEquations

open Filter Topology

/-- Mean value step used by the secant analysis: for `u < v` in the ball where `f′` is the
derivative, `f(v) − f(u) = f′(ξ)(v − u)` with `ξ` between `u` and `v`. -/
theorem secant_mvt {f f' : ℝ → ℝ} {xs r : ℝ}
    (hd : ∀ x ∈ Metric.ball xs r, HasDerivAt f (f' x) x) {u v : ℝ}
    (hu : u ∈ Metric.ball xs r) (hv : v ∈ Metric.ball xs r) (huv : u < v) :
    ∃ ξ ∈ Set.Ioo u v, ξ ∈ Metric.ball xs r ∧ f v - f u = f' ξ * (v - u) := by
  have hsub : Set.Icc u v ⊆ Metric.ball xs r := by
    rw [Real.ball_eq_Ioo] at hu hv ⊢
    exact fun t ht => ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hv.2⟩
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f' huv
    (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (hsub (Set.Ioo_subset_Icc_self ht)))
  refine ⟨ξ, hξ, hsub (Set.Ioo_subset_Icc_self hξ), ?_⟩
  rw [heq]
  field_simp [(sub_pos.2 huv).ne']

/-- The secant step, symmetric form of `secant_mvt`: for `u ≠ v` in the ball,
`f(v) − f(u) = f′(ξ)(v − u)` with `|ξ − x*| ≤ max{|u − x*|, |v − x*|}`. -/
theorem secant_mvt' {f f' : ℝ → ℝ} {xs r : ℝ}
    (hd : ∀ x ∈ Metric.ball xs r, HasDerivAt f (f' x) x) {u v : ℝ}
    (hu : u ∈ Metric.ball xs r) (hv : v ∈ Metric.ball xs r) (huv : u ≠ v) :
    ∃ ξ ∈ Metric.ball xs r, |ξ - xs| ≤ max |u - xs| |v - xs| ∧ f v - f u = f' ξ * (v - u) := by
  rcases lt_or_gt_of_ne huv with h | h
  · obtain ⟨ξ, hξ, hb, heq⟩ := secant_mvt hd hu hv h
    refine ⟨ξ, hb, ?_, heq⟩
    rw [abs_le]
    constructor
    · have := neg_abs_le (u - xs); have := le_max_left |u - xs| |v - xs|; linarith [hξ.1]
    · have := le_abs_self (v - xs); have := le_max_right |u - xs| |v - xs|; linarith [hξ.2]
  · obtain ⟨ξ, hξ, hb, heq⟩ := secant_mvt hd hv hu h
    refine ⟨ξ, hb, ?_, by linear_combination -heq⟩
    rw [abs_le]
    constructor
    · have := neg_abs_le (v - xs); have := le_max_right |u - xs| |v - xs|; linarith [hξ.1]
    · have := le_abs_self (u - xs); have := le_max_left |u - xs| |v - xs|; linarith [hξ.2]

/-- HM, (15.11), p. 818 (one step): if on `N(x*, r)` the derivative `f′` is Lipschitz with
constant `L` and `|f′| ≥ m > 0`, and `a, b ∈ N(x*, r)` are distinct or both equal to `x*`, then
the secant step `c` obeys `|c − x*| ≤ (2L/m)|a − x*| max{|a − x*|, |b − x*|}`, and `b, c` are
again distinct or both equal to `x*`. -/
theorem secant_step_bound {f f' : ℝ → ℝ} {xs r L m : ℝ} (hm : 0 < m) (hL0 : 0 ≤ L)
    (hd : ∀ x ∈ Metric.ball xs r, HasDerivAt f (f' x) x)
    (hL : ∀ u ∈ Metric.ball xs r, ∀ v ∈ Metric.ball xs r, |f' u - f' v| ≤ L * |u - v|)
    (hmin : ∀ u ∈ Metric.ball xs r, m ≤ |f' u|) (hroot : f xs = 0) {a b : ℝ}
    (ha : a ∈ Metric.ball xs r) (hb : b ∈ Metric.ball xs r) (hab : a ≠ b ∨ (a = xs ∧ b = xs)) :
    |secantStep f a b - xs| ≤ 2 * L / m * |a - xs| * max |a - xs| |b - xs| ∧
      (b ≠ secantStep f a b ∨ (b = xs ∧ secantStep f a b = xs)) := by
  have hxs : xs ∈ Metric.ball xs r := Metric.mem_ball_self (Metric.pos_of_mem_ball ha)
  have hRHS : 0 ≤ 2 * L / m * |a - xs| * max |a - xs| |b - xs| := by
    have : 0 ≤ max |a - xs| |b - xs| := le_max_of_le_left (abs_nonneg _)
    positivity
  -- `f` vanishes in the ball only at `x*`
  have hinj : ∀ u ∈ Metric.ball xs r, f u = 0 → u = xs := by
    intro u hu hfu
    by_contra hne
    obtain ⟨ξ, hξ, _, heq⟩ := secant_mvt' hd hxs hu (Ne.symm hne)
    rw [hfu, hroot, sub_zero] at heq
    have hf'ξ : f' ξ ≠ 0 := fun h0 => by have := hmin ξ hξ; rw [h0, abs_zero] at this; linarith
    exact hne (sub_eq_zero.1 ((mul_eq_zero.1 heq.symm).resolve_left hf'ξ))
  rcases hab with hne | ⟨hax, hbx⟩
  swap
  · have : secantStep f a b = xs := by rw [hax, hbx]; simp [secantStep]
    rw [this, sub_self, abs_zero]
    exact ⟨hRHS, Or.inr ⟨hbx, rfl⟩⟩
  obtain ⟨ξ1, hξ1, hξ1b, heq1⟩ := secant_mvt' hd ha hb hne
  have hf1 : f' ξ1 ≠ 0 := fun h0 => by have := hmin ξ1 hξ1; rw [h0, abs_zero] at this; linarith
  have hfab : f b - f a ≠ 0 := by
    rw [heq1]; exact mul_ne_zero hf1 (sub_ne_zero.2 (Ne.symm hne))
  constructor
  · by_cases hax : a = xs
    · have : secantStep f a b = a := by simp [secantStep, hax, hroot]
      rw [this]
      calc |a - xs| = 0 := by rw [hax, sub_self, abs_zero]
        _ ≤ _ := hRHS
    obtain ⟨ξ2, hξ2, hξ2b, heq2⟩ := secant_mvt' hd hxs ha (Ne.symm hax)
    rw [hroot, sub_zero] at heq2
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hξ2b
    have hc : secantStep f a b - xs = (a - xs) * (f' ξ1 - f' ξ2) / f' ξ1 := by
      unfold secantStep
      rw [heq1, heq2]
      field_simp [sub_ne_zero.2 (Ne.symm hne)]
      ring
    rw [hc, abs_div, abs_mul]
    have hξ : |ξ1 - ξ2| ≤ 2 * max |a - xs| |b - xs| := by
      calc |ξ1 - ξ2| ≤ |ξ1 - xs| + |ξ2 - xs| := by
            have := abs_sub_le ξ1 xs ξ2; rwa [abs_sub_comm xs ξ2] at this
        _ ≤ max |a - xs| |b - xs| + max |a - xs| |b - xs| :=
            add_le_add hξ1b (hξ2b.trans (le_max_left _ _))
        _ = 2 * max |a - xs| |b - xs| := by ring
    have h1 := hL ξ1 hξ1 ξ2 hξ2
    have hm1 := hmin ξ1 hξ1
    rw [div_le_iff₀ (lt_of_lt_of_le hm hm1)]
    have hM : 0 ≤ max |a - xs| |b - xs| := le_max_of_le_left (abs_nonneg _)
    calc |a - xs| * |f' ξ1 - f' ξ2| ≤ |a - xs| * (L * (2 * max |a - xs| |b - xs|)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hξ hL0))
            (abs_nonneg _)
      _ = 2 * L / m * |a - xs| * max |a - xs| |b - xs| * m := by field_simp
      _ ≤ 2 * L / m * |a - xs| * max |a - xs| |b - xs| * |f' ξ1| :=
          mul_le_mul_of_nonneg_left hm1 hRHS
  · by_cases hbx : b = xs
    · right
      refine ⟨hbx, ?_⟩
      rw [eq_15_11 f (sub_ne_zero.1 hfab), hbx, hroot, mul_zero, sub_zero]
    · left
      intro hbc
      rw [eq_15_11 f (sub_ne_zero.1 hfab)] at hbc
      have h0 : (b - a) / (f b - f a) * f b = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h
      · rcases div_eq_zero_iff.1 h with h' | h'
        · exact hne (sub_eq_zero.1 h').symm
        · exact hfab h'
      · exact hbx (hinj b hb h)

/-- HM, (15.11), p. 818 and footnote 2: if near the zero `x*` of `f` the derivative `f′` is
Lipschitz with constant `L` and `|f′| ≥ m > 0` (on `N(x*, r)`), there is `δ > 0` such that from
any distinct `x⁰, x¹ ∈ N(x*, δ)` the secant iterations (15.11) stay in `N(x*, δ)`, are well
defined (consecutive iterates differ until they reach `x*`), obey
`|e_{s+2}| ≤ (2L/m)|e_s| max{|e_s|, |e_{s+1}|}`, and converge to `x*`. -/
theorem eq_15_11_converges {f f' : ℝ → ℝ} {xs r L m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hL0 : 0 ≤ L) (hd : ∀ x ∈ Metric.ball xs r, HasDerivAt f (f' x) x)
    (hL : ∀ u ∈ Metric.ball xs r, ∀ v ∈ Metric.ball xs r, |f' u - f' v| ≤ L * |u - v|)
    (hmin : ∀ u ∈ Metric.ball xs r, m ≤ |f' u|) (hroot : f xs = 0) :
    ∃ δ > 0, ∀ x : ℕ → ℝ, x 0 ∈ Metric.ball xs δ → x 1 ∈ Metric.ball xs δ → x 0 ≠ x 1 →
      (∀ s, x (s + 2) = secantStep f (x s) (x (s + 1))) →
      (∀ s, x s ∈ Metric.ball xs δ ∧ (x s ≠ x (s + 1) ∨ (x s = xs ∧ x (s + 1) = xs))) ∧
      (∀ s, |x (s + 2) - xs| ≤ 2 * L / m * |x s - xs| * max |x s - xs| |x (s + 1) - xs|) ∧
      Tendsto x atTop (𝓝 xs) := by
  set K := 2 * L / m
  set δ := min r (m / (4 * L + 1))
  have hδ0 : 0 < δ := lt_min hr (by positivity)
  have hδr : δ ≤ r := min_le_left _ _
  have hK0 : 0 ≤ K := by positivity
  have hKδ : K * δ ≤ 1 / 2 := by
    have h1 : δ ≤ m / (4 * L + 1) := min_le_right _ _
    calc K * δ ≤ K * (m / (4 * L + 1)) := mul_le_mul_of_nonneg_left h1 hK0
      _ = 2 * L / (4 * L + 1) := by simp only [K]; field_simp
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨δ, hδ0, fun x hx0 hx1 hne hrec => ?_⟩
  have hball : ∀ {u}, u ∈ Metric.ball xs δ → u ∈ Metric.ball xs r :=
    fun hu => Metric.ball_subset_ball hδr hu
  have habs : ∀ {u}, u ∈ Metric.ball xs δ ↔ |u - xs| < δ := by
    intro u; rw [Metric.mem_ball, Real.dist_eq]
  -- invariant: two consecutive iterates in the ball, distinct or both `x*`
  have inv : ∀ s, x s ∈ Metric.ball xs δ ∧ x (s + 1) ∈ Metric.ball xs δ ∧
      (x s ≠ x (s + 1) ∨ (x s = xs ∧ x (s + 1) = xs)) := by
    intro s
    induction s with
    | zero => exact ⟨hx0, hx1, Or.inl hne⟩
    | succ s ih =>
      obtain ⟨h0, h1, hP⟩ := ih
      have hstep := secant_step_bound hm hL0 hd hL hmin hroot (hball h0) (hball h1) hP
      rw [← hrec s] at hstep
      refine ⟨h1, ?_, hstep.2⟩
      rw [habs]
      have hM : max |x s - xs| |x (s + 1) - xs| < δ :=
        max_lt (habs.1 h0) (habs.1 h1)
      calc |x (s + 2) - xs| ≤ K * |x s - xs| * max |x s - xs| |x (s + 1) - xs| := hstep.1
        _ ≤ K * |x s - xs| * δ := mul_le_mul_of_nonneg_left hM.le (by positivity)
        _ = (K * δ) * |x s - xs| := by ring
        _ ≤ 1 / 2 * |x s - xs| := mul_le_mul_of_nonneg_right hKδ (abs_nonneg _)
        _ < δ := by linarith [habs.1 h0]
  have hbound : ∀ s, |x (s + 2) - xs| ≤ K * |x s - xs| * max |x s - xs| |x (s + 1) - xs| := by
    intro s
    have h := (secant_step_bound hm hL0 hd hL hmin hroot (hball (inv s).1) (hball (inv s).2.1)
      (inv s).2.2).1
    rwa [← hrec s] at h
  refine ⟨fun s => ⟨(inv s).1, (inv s).2.2⟩, hbound, ?_⟩
  -- `M_s = max{|e_s|, |e_{s+1}|}` halves every two steps
  set M : ℕ → ℝ := fun s => max |x s - xs| |x (s + 1) - xs|
  have hhalf : ∀ s, |x (s + 2) - xs| ≤ M s / 2 := by
    intro s
    have hM : M s < δ := max_lt (habs.1 (inv s).1) (habs.1 (inv s).2.1)
    have hMnn : 0 ≤ M s := le_max_of_le_left (abs_nonneg _)
    have hle : |x s - xs| ≤ M s := le_max_left _ _
    have h1 : |x s - xs| * M s ≤ M s * δ := mul_le_mul hle hM.le hMnn hMnn
    calc |x (s + 2) - xs| ≤ K * |x s - xs| * M s := hbound s
      _ = K * (|x s - xs| * M s) := by ring
      _ ≤ K * (M s * δ) := mul_le_mul_of_nonneg_left h1 hK0
      _ = (K * δ) * M s := by ring
      _ ≤ 1 / 2 * M s := mul_le_mul_of_nonneg_right hKδ hMnn
      _ = M s / 2 := by ring
  have hM1 : ∀ s, M (s + 1) ≤ M s := by
    intro s
    refine max_le (le_max_right _ _) ((hhalf s).trans ?_)
    have : 0 ≤ M s := le_max_of_le_left (abs_nonneg _)
    linarith
  have hM2 : ∀ s, M (s + 2) ≤ M s / 2 := by
    intro s
    refine max_le (hhalf s) ((hhalf (s + 1)).trans ?_)
    linarith [hM1 s]
  have hgeo : ∀ k, M (2 * k) ≤ M 0 * (1 / 2) ^ k ∧ M (2 * k + 1) ≤ M 0 * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp [hM1 0]
    | succ k ih =>
      have e : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [e, pow_succ]
      refine ⟨(hM2 _).trans (by linarith [ih.1]), ?_⟩
      have h := hM2 (2 * k + 1)
      rw [show 2 * k + 1 + 2 = 2 * k + 2 + 1 by ring] at h
      exact h.trans (by linarith [ih.2])
  have hs : ∀ s, |x s - xs| ≤ M 0 * (1 / 2) ^ (s / 2) := by
    intro s
    have hle : |x s - xs| ≤ M s := le_max_left _ _
    rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hs2 : s = 2 * k := by omega
      have : s / 2 = k := by omega
      rw [this]
      have h := (hgeo k).1
      rw [← hs2] at h
      exact hle.trans h
    · have hs2 : s = 2 * k + 1 := by omega
      have : s / 2 = k := by omega
      rw [this]
      have h := (hgeo k).2
      rw [← hs2] at h
      exact hle.trans h
  have hlim : Tendsto (fun s : ℕ => M 0 * (1 / 2 : ℝ) ^ (s / 2)) atTop (𝓝 0) := by
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (Nat.tendsto_div_const_atTop (n := 2) (by norm_num))
    have h3 := h2.const_mul (M 0)
    rw [mul_zero] at h3
    exact h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => (Real.norm_eq_abs _).le.trans (hs s)) hlim

end HM.NonlinearEquations
