/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Accumulated earnings and the Huggett–Ventura pension schedule

Heer and Maußner (HM), §11.2.1, (11.4), (11.26) and footnote 8, pp. 632 and 642; §11.2.3,
p. 667; Appendices A.11–A.12, pp. 715–718.

* `accEarn`, `eq_11_4_mean`: the accounting recursion (11.4) for working ages,
  `x^{s+1} = ((s − 1)x^s + ε(s, e, θ)Awl^s)/s` with `x¹ = 0`, makes `x^{s+1}` the average of the
  first `s` gross earnings.
* `fn8_retirement_constant`: during retirement `x^{s+1}_{t+1} = (1 + g_A)x^s_t`; with
  `A_{t+1} = (1 + g_A)A_t` the detrended `x̃ = x/A` is constant (footnote 8).
* `eq_A_12_1d`: dividing (11.4) by `A_{t+1} = (1 + g_A)A_t` gives (A.12.1d),
  `x̃′ = ((s − 1)x̃ + ȳ^seθwl)/((1 + g_A)s)`; `eq_A_12_1d_deriv`: `∂x̃′/∂l = ȳ^seθw/((1 + g_A)s)`.
* `appendix_11_net_earnings_differs`: the sequence form in A.11 (p. 715) accumulates *net*
  earnings `(1 − τ^l − τ^p)ȳeθAwl`, which differs from (11.4), (A.11.1) and (A.12.1d) (gross
  earnings) whenever `τ^l + τ^p ≠ 0` and earnings are nonzero (correction).
* `p667_spacing`: the increase of `x̃` at age 41 from `Δl = 0.02` is
  `0.3679 · 0.02/40 = 1.8395·10⁻⁴`, the spacing behind `n_x = 16,310` on `[0, 3]`, not the
  printed `4.60·10⁻⁵` (which would need about 65,000 points) (correction).
* `penHV`, `eq_11_26_min`, `eq_11_26_concave`, `eq_11_26_monotone`, `eq_11_26_continuous`,
  `eq_11_26_slope_*`: the pension schedule (11.26) is the minimum of three affine functions, so
  it is concave, nondecreasing and continuous, with marginal benefit rates `0.9`, `0.32` and
  `0.15` on the three brackets.
-/

namespace HM.OLGUncertainty

open Finset

/-! ### Accumulated earnings (11.4) -/

/-- HM, (11.4), p. 632: accumulated average earnings during working life. `accEarn y n` is
`x^{n+1}` for gross earnings `y s = ε(s, e, θ)A_tw_tl^s_t` at age `s`: `x¹ = 0` and
`x^{s+1} = ((s − 1)x^s + y^s)/s`. -/
noncomputable def accEarn (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (n * accEarn y n + y (n + 1)) / (n + 1)

/-- HM, (11.4), p. 632: `x^{s+1} = ((s − 1)x^s + y^s)/s` with `x¹ = 0`. -/
theorem eq_11_4 (y : ℕ → ℝ) (s : ℕ) :
    accEarn y (s + 1)
      = ((((s + 1 : ℕ) : ℝ) - 1) * accEarn y s + y (s + 1)) / ((s + 1 : ℕ) : ℝ) := by
  simp only [accEarn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- HM, (11.4), p. 632: `x^{s+1}` is the average of the first `s` gross earnings,
`x^{s+1} = (1/s)Σ_{j=1}^{s} y^j`. -/
theorem eq_11_4_mean (y : ℕ → ℝ) (s : ℕ) :
    accEarn y s = (∑ j ∈ range s, y (j + 1)) / s := by
  induction s with
  | zero => simp [accEarn]
  | succ n ih =>
    rw [accEarn, ih, sum_range_succ]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      push_cast
      field_simp

/-- HM, (11.4) and footnote 8, p. 632: during retirement `x^{s+1}_{t+1} = (1 + g_A)x^s_t`, and
with `A_{t+1} = (1 + g_A)A_t` the detrended accumulated earnings `x̃ = x/A` stay constant. -/
theorem fn8_retirement_constant {g : ℝ} (hg : 0 < 1 + g) {x A : ℕ → ℝ}
    (hx : ∀ k, x (k + 1) = (1 + g) * x k) (hAk : ∀ k, A (k + 1) = (1 + g) * A k) (k : ℕ) :
    x k / A k = x 0 / A 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hx, hAk, mul_div_mul_left _ _ hg.ne', ih]

/-- **HM, (A.12.1d), p. 718**, derived from (11.4): with `x′ = ((s − 1)x + ȳ^seθAwl)/s`,
`x̃ = x/A` and `A′ = (1 + g_A)A`, `x̃′ = ((s − 1)x̃ + ȳ^seθwl)/((1 + g_A)s)`. -/
theorem eq_A_12_1d {g A x ε w l : ℝ} (s : ℝ) (hg : 1 + g ≠ 0) (hA : A ≠ 0) (hs : s ≠ 0) :
    ((s - 1) * x + ε * A * w * l) / s / ((1 + g) * A)
      = ((s - 1) * (x / A) + ε * w * l) / ((1 + g) * s) := by
  field_simp

/-- HM, (A.12.3) and (11.38): `∂x̃′/∂l = ȳ^seθw/((1 + g_A)s)`. -/
theorem eq_A_12_1d_deriv (g x ε w s l : ℝ) :
    HasDerivAt (fun l => ((s - 1) * x + ε * w * l) / ((1 + g) * s)) (ε * w / ((1 + g) * s)) l := by
  have := (((hasDerivAt_id l).const_mul (ε * w)).const_add ((s - 1) * x)).div_const
    ((1 + g) * s)
  simpa using this

/-- HM, A.11, p. 715 (correction): the recursion printed there accumulates net earnings
`(1 − τ^l − τ^p)ȳeθAwl`; for `τ^l + τ^p ≠ 0` and nonzero earnings `E` it differs from (11.4),
(A.11.1) and (A.12.1d), which accumulate gross earnings. -/
theorem appendix_11_net_earnings_differs {s x τ E : ℝ} (hs : s ≠ 0) (hτ : τ ≠ 0) (hE : E ≠ 0) :
    ((s - 1) * x + (1 - τ) * E) / s ≠ ((s - 1) * x + E) / s := by
  intro h
  rw [div_left_inj' hs] at h
  exact hτ (by
    have : τ * E = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 hE)

/-- HM, p. 667 (correction): the increase in `x̃` at age 41 from `Δl = 0.02` at
`ε(s, e, θ)w = 0.3679` is `0.3679 · 0.02/40 = 1.8395·10⁻⁴`, not `4.60·10⁻⁵`; on `[0, 3]` it
needs `3/1.8395·10⁻⁴ ≈ 16,309` points (the printed `n_x = 16,310`), while the printed spacing
would need more than `65,000`. -/
theorem p667_spacing :
    (0.3679 : ℝ) * 0.02 / 40 = 0.00018395 ∧ (0.00018395 : ℝ) ≠ 4.60e-5 ∧
      16308 < (3 : ℝ) / 0.00018395 ∧ (3 : ℝ) / 0.00018395 < 16310 ∧
      65000 < (3 : ℝ) / 4.60e-5 := by
  norm_num

/-- HM, pp. 652, 664 and 667: the grid counts `45·2·5·1000 + 25·1000 = 475,000`,
`45·2·5·200·10 + 25·200·10 = 950,000`, and with `n_x = 16,310` about `1.55·10⁹` points. -/
theorem p652_p664_grid_counts :
    45 * 2 * 5 * 1000 + 25 * 1000 = 475000 ∧ 45 * 2 * 5 * 200 * 10 + 25 * 200 * 10 = 950000 ∧
      45 * 2 * 5 * 200 * 16310 + 25 * 200 * 16310 = 1549450000 := by
  norm_num

/-! ### The Huggett–Ventura pension schedule (11.26) -/

/-- HM, (11.26), p. 642: pensions as a piecewise linear function of average past earnings `x̃`,
with bend points `0.2x̄` and `1.24x̄` and marginal rates `0.9`, `0.32`, `0.15`. -/
noncomputable def penHV (pmin xbar x : ℝ) : ℝ :=
  if x ≤ 0.2 * xbar then pmin + 0.9 * x
  else if x ≤ 1.24 * xbar then pmin + 0.9 * (0.2 * xbar) + 0.32 * (x - 0.2 * xbar)
  else pmin + 0.9 * (0.2 * xbar) + 0.32 * (1.24 * xbar - 0.2 * xbar) + 0.15 * (x - 1.24 * xbar)

/-- HM, (11.26), p. 642: for `x̄ ≥ 0` the schedule is the minimum of its three affine pieces. -/
theorem eq_11_26_min {pmin xbar : ℝ} (hx : 0 ≤ xbar) (x : ℝ) :
    penHV pmin xbar x = min (pmin + 0.9 * x) (min
      (pmin + 0.9 * (0.2 * xbar) + 0.32 * (x - 0.2 * xbar))
      (pmin + 0.9 * (0.2 * xbar) + 0.32 * (1.24 * xbar - 0.2 * xbar)
        + 0.15 * (x - 1.24 * xbar))) := by
  unfold penHV
  split_ifs with h1 h2
  · rw [min_eq_left (le_min (by linarith) (by linarith))]
  · rw [min_eq_right (le_trans (min_le_left _ _) (by linarith)), min_eq_left (by linarith)]
  · rw [min_eq_right (le_trans (min_le_right _ _) (by linarith)), min_eq_right (by linarith)]

/-- HM, p. 642: "the marginal benefit rate declines with average earnings": the schedule is
concave. -/
theorem eq_11_26_concave {pmin xbar : ℝ} (hx : 0 ≤ xbar) :
    ConcaveOn ℝ Set.univ (penHV pmin xbar) := by
  have haff : ∀ a b : ℝ, ConcaveOn ℝ Set.univ (fun x : ℝ => a + b * x) := fun a b =>
    ⟨convex_univ, fun x _ y _ p q _ _ hpq => by
      simp only [smul_eq_mul]
      have : q = 1 - p := by linarith
      subst this
      nlinarith⟩
  have h := (haff (pmin) 0.9).inf ((haff (pmin + 0.9 * (0.2 * xbar) - 0.32 * (0.2 * xbar)) 0.32).inf
    (haff (pmin + 0.9 * (0.2 * xbar) + 0.32 * (1.24 * xbar - 0.2 * xbar) - 0.15 * (1.24 * xbar))
      0.15))
  refine h.congr fun x _ => ?_
  simp only [Pi.inf_apply]
  rw [eq_11_26_min hx]
  congr 2 <;> ring

/-- HM, (11.26): the schedule is nondecreasing in `x̃`. -/
theorem eq_11_26_monotone {pmin xbar : ℝ} (hx : 0 ≤ xbar) : Monotone (penHV pmin xbar) := by
  intro a b hab
  rw [eq_11_26_min hx, eq_11_26_min hx]
  gcongr

/-- HM, (11.26): the schedule is continuous (the pieces agree at the bend points). -/
theorem eq_11_26_continuous {pmin xbar : ℝ} (hx : 0 ≤ xbar) : Continuous (penHV pmin xbar) := by
  have : penHV pmin xbar = fun x => min (pmin + 0.9 * x) (min
      (pmin + 0.9 * (0.2 * xbar) + 0.32 * (x - 0.2 * xbar))
      (pmin + 0.9 * (0.2 * xbar) + 0.32 * (1.24 * xbar - 0.2 * xbar)
        + 0.15 * (x - 1.24 * xbar))) := funext (eq_11_26_min hx)
  rw [this]
  fun_prop

/-- HM, p. 642: "she receives 90% of the first 20% of `x̄`": slope `0.9` below `0.2x̄`. -/
theorem eq_11_26_slope_low {pmin xbar x : ℝ} (h : x < 0.2 * xbar) :
    HasDerivAt (penHV pmin xbar) 0.9 x := by
  have hd : HasDerivAt (fun x => pmin + 0.9 * x) 0.9 x := by
    simpa using ((hasDerivAt_id x).const_mul 0.9).const_add pmin
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with y hy
  simp only [penHV, Set.mem_Iio.1 hy |>.le, ite_true]

/-- HM, p. 642: "32% of the next 104% of `x̄`": slope `0.32` on `(0.2x̄, 1.24x̄)`. -/
theorem eq_11_26_slope_mid {pmin xbar x : ℝ} (h1 : 0.2 * xbar < x) (h2 : x < 1.24 * xbar) :
    HasDerivAt (penHV pmin xbar) 0.32 x := by
  have hd : HasDerivAt (fun x => pmin + 0.9 * (0.2 * xbar) + 0.32 * (x - 0.2 * xbar)) 0.32 x := by
    simpa using (((hasDerivAt_id x).sub_const (0.2 * xbar)).const_mul 0.32).const_add
      (pmin + 0.9 * (0.2 * xbar))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  have hy1 : ¬ y ≤ 0.2 * xbar := not_le.2 hy.1
  simp only [penHV, hy1, hy.2.le, ite_true, ite_false]

/-- HM, p. 642: "15% of the remaining earnings": slope `0.15` above `1.24x̄`. -/
theorem eq_11_26_slope_high {pmin xbar x : ℝ} (hx : 0 ≤ xbar) (h : 1.24 * xbar < x) :
    HasDerivAt (penHV pmin xbar) 0.15 x := by
  have hd : HasDerivAt (fun x => pmin + 0.9 * (0.2 * xbar) + 0.32 * (1.24 * xbar - 0.2 * xbar)
      + 0.15 * (x - 1.24 * xbar)) 0.15 x := by
    simpa using (((hasDerivAt_id x).sub_const (1.24 * xbar)).const_mul 0.15).const_add
      (pmin + 0.9 * (0.2 * xbar) + 0.32 * (1.24 * xbar - 0.2 * xbar))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with y hy
  have hy1 : ¬ y ≤ 0.2 * xbar := by simp only [Set.mem_Ioi] at hy; intro; linarith
  have hy2 : ¬ y ≤ 1.24 * xbar := not_le.2 hy
  simp only [penHV, hy1, hy2, ite_false]

end HM.OLGUncertainty
