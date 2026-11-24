import HMOLGPerfectForesight.Utility
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import HMOLGPerfectForesight.Laffer
import IncompleteMarkets.SLPEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import HMDifferenceEquations.Discretization
import HMDifferenceEquations.MarkovChains
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import HMOLGPerfectForesight.Demographics
import HMOLGPerfectForesight.Bequests
import Mathlib.Data.Fin.VecNotation
import IncompleteMarkets.BWKrusellSmith
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Preferences, survival and the detrended objective

Heer and Maußner (HM), §11.2.1, (11.2)–(11.3) and footnote 6, pp. 630–631, and Appendix A.11,
pp. 715–717. The instantaneous utility (11.3), `u(c, 1 − l) = (c^γ(1 − l)^{1−γ})^{1−η}/(1 − η)`, is
Chapter 10's `HM.OLGPerfectForesight.cdUtil` (labour `l` as argument).

* `cdUtil_homogeneous`: `u(Ac, 1 − l) = A^{γ(1−η)}u(c, 1 − l)`, the homogeneity behind the
  detrending of A.11.
* `survProb`, `survProb_succ`, `survProb_succ'`: the conditional survival probabilities
  `ψ^{s,s+i}` of A.11 (`ψ^{s,s} = 1`, `ψ^{s,s+i+1} = ψ^{s,s+i}φ^{s+i}`), also
  `ψ^{s,s+i+1} = φ^sψ^{s+1,s+1+i}`.
* `appendix_11_detrended_objective`: with `A_{t+i} = (1 + g_A)^iA_t`, the objective in levels
  equals `A_t^{γ(1−η)}` times the objective in detrended consumption with discount factor
  `β̃ = β(1 + g_A)^{γ(1−η)}` (the step from `U^s_t` to `ũ^s_t`); `eq_11_2_detrended` is the
  special case `s = 1` of (11.2).
* `appendix_11_recursive`: the finite sum `ũ^s = Σ_i β̃^iψ^{s,s+i}u^{s+i}` satisfies
  `ũ^s = u^s + β̃φ^sũ^{s+1}` (the recursive form (A.11.1), along any realised path; the
  expectation is linear).
* `fn6_log_marginal_utility`, `fn6_ies`: at fixed leisure, `d ln u_c/d ln c = γ(1 − η) − 1`, so
  the intertemporal elasticity of substitution is `1/(1 − γ(1 − η))` (footnote 6).
* `cdUtil_index_strictMono`: `z ↦ z^{1−η}/(1 − η)` is strictly increasing on `(0, ∞)` for
  `η ≠ 1`, so maximising `u` is maximising the Cobb–Douglas index `c^γ(1 − l)^{1−γ}`.
-/

namespace HM.OLGUncertainty

open Finset Real HM.OLGPerfectForesight

/-- HM, (11.3) and A.11, p. 716: `u(Ac, 1 − l) = A^{γ(1−η)}u(c, 1 − l)` for `A > 0`. -/
theorem cdUtil_homogeneous {γ η A c l : ℝ} (hA : 0 < A) (hc : 0 ≤ c) (hl : l ≤ 1) :
    cdUtil γ η (A * c) l = A ^ (γ * (1 - η)) * cdUtil γ η c l := by
  rw [cdUtil_eq (mul_nonneg hA.le hc) hl, cdUtil_eq hc hl,
    Real.mul_rpow hA.le hc]
  ring

/-- HM, A.11, p. 715: the conditional survival probability `ψ^{s,s+i}` from age `s` to `s + i`
(stationary survival `φ^j` from age `j` to `j + 1`): `Π_{j<i} φ^{s+j}`. -/
noncomputable def survProb (φ : ℕ → ℝ) (s i : ℕ) : ℝ := ∏ j ∈ range i, φ (s + j)

/-- HM, A.11, p. 715: `ψ^{s,s} = 1`. -/
theorem survProb_zero (φ : ℕ → ℝ) (s : ℕ) : survProb φ s 0 = 1 := by simp [survProb]

/-- HM, A.11, p. 715: the recursion `ψ^{s,s+i+1} = ψ^{s,s+i}φ^{s+i}`. -/
theorem survProb_succ (φ : ℕ → ℝ) (s i : ℕ) :
    survProb φ s (i + 1) = survProb φ s i * φ (s + i) := by
  simp [survProb, prod_range_succ]

/-- The forward form `ψ^{s,s+i+1} = φ^sψ^{s+1,s+1+i}`. -/
theorem survProb_succ' (φ : ℕ → ℝ) (s i : ℕ) :
    survProb φ s (i + 1) = φ s * survProb φ (s + 1) i := by
  simp only [survProb, prod_range_succ']
  rw [mul_comm]
  congr 1
  · exact prod_congr rfl fun j _ => by rw [add_assoc, add_comm j 1]

/-- **HM, A.11, p. 716.** If aggregate productivity grows as `A_{t+i} = (1 + g_A)^iA_t` and
`c^{s+i}_{t+i} = A_{t+i}c̃^{s+i}_{t+i}`, the expected-utility sum of the `s`-year-old,
`Σ_{i ≤ N} β^iψ^{s,s+i}u(c_{t+i}, 1 − l_{t+i})`, equals
`A_t^{γ(1−η)}Σ_{i ≤ N} β̃^iψ^{s,s+i}u(c̃_{t+i}, 1 − l_{t+i})` with `β̃ = β(1 + g_A)^{γ(1−η)}`. -/
theorem appendix_11_detrended_objective {γ η β g At : ℝ} (hg : 0 < 1 + g) (hA : 0 < At)
    (φ : ℕ → ℝ) (s N : ℕ) {ct l : ℕ → ℝ} (hc : ∀ i, 0 ≤ ct i) (hl : ∀ i, l i ≤ 1) :
    ∑ i ∈ range N, β ^ i * survProb φ s i * cdUtil γ η ((1 + g) ^ i * At * ct i) (l i)
      = At ^ (γ * (1 - η)) * ∑ i ∈ range N, (β * (1 + g) ^ (γ * (1 - η))) ^ i
          * survProb φ s i * cdUtil γ η (ct i) (l i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hAi : 0 < (1 + g) ^ i * At := mul_pos (pow_pos hg i) hA
  have key : ((1 + g) ^ i) ^ (γ * (1 - η)) = ((1 + g) ^ (γ * (1 - η))) ^ i := by
    rw [← Real.rpow_natCast (1 + g) i, ← Real.rpow_mul hg.le, mul_comm, Real.rpow_mul hg.le,
      Real.rpow_natCast]
  rw [cdUtil_homogeneous hAi (hc i) (hl i), Real.mul_rpow (pow_pos hg i).le hA.le, key, mul_pow]
  ring

/-- HM, (11.2), p. 630, detrended: the objective of the newborn (`s = 1`) in levels,
`Σ_{s=1}^{T} β^{s−1}(Π_{j=1}^{s} φ^{j−1})u(c^s_{t+s−1}, 1 − l^s_{t+s−1})` with `φ^0 = 1`, is
`A_t^{γ(1−η)}` times the detrended objective with discount factor `β̃` (survival written as
`ψ^{1,s}`). -/
theorem eq_11_2_detrended {γ η β g At : ℝ} (hg : 0 < 1 + g) (hA : 0 < At) (φ : ℕ → ℝ)
    (T : ℕ) {ct l : ℕ → ℝ} (hc : ∀ i, 0 ≤ ct i) (hl : ∀ i, l i ≤ 1) :
    ∑ i ∈ range T, β ^ i * survProb φ 1 i * cdUtil γ η ((1 + g) ^ i * At * ct i) (l i)
      = At ^ (γ * (1 - η)) * ∑ i ∈ range T, (β * (1 + g) ^ (γ * (1 - η))) ^ i
          * survProb φ 1 i * cdUtil γ η (ct i) (l i) :=
  appendix_11_detrended_objective hg hA φ 1 T hc hl

/-- **HM, A.11, p. 716, and (A.11.1), p. 717.** Along a realised path of period utilities
`u(s + i)`, the sum `ũ^s = Σ_{i ≤ N} β̃^iψ^{s,s+i}u^{s+i}` satisfies the recursion
`ũ^s = u^s + β̃φ^sũ^{s+1}` (with one term fewer for `s + 1`). -/
theorem appendix_11_recursive (bt : ℝ) (φ u : ℕ → ℝ) (s N : ℕ) :
    ∑ i ∈ range (N + 1), bt ^ i * survProb φ s i * u (s + i)
      = u s + bt * φ s * ∑ i ∈ range N, bt ^ i * survProb φ (s + 1) i * u (s + 1 + i) := by
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, survProb_zero, one_mul, add_zero, survProb_succ']
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show s + (i + 1) = s + 1 + i by ring]
  ring

/-- HM, footnote 6, p. 631: at fixed leisure, the logarithm of marginal utility
`u_c = γc^{γ(1−η)−1}(1 − l)^{(1−γ)(1−η)}` has slope `γ(1 − η) − 1` in `ln c`:
`d/dx ln u_c(eˣ, l) = γ(1 − η) − 1`. -/
theorem fn6_log_marginal_utility {γ η l : ℝ} (hγ : 0 < γ) (hl : l < 1) (x : ℝ) :
    HasDerivAt (fun x => Real.log (γ * (Real.exp x ^ (γ * (1 - η) - 1)
      * (1 - l) ^ ((1 - γ) * (1 - η))))) (γ * (1 - η) - 1) x := by
  have hpos : 0 < (1 - l) ^ ((1 - γ) * (1 - η)) := Real.rpow_pos_of_pos (sub_pos.2 hl) _
  have heq : (fun x => Real.log (γ * (Real.exp x ^ (γ * (1 - η) - 1)
      * (1 - l) ^ ((1 - γ) * (1 - η))))) = fun x => Real.log γ + (γ * (1 - η) - 1) * x
        + Real.log ((1 - l) ^ ((1 - γ) * (1 - η))) := by
    funext x
    rw [Real.log_mul hγ.ne' (mul_pos (Real.rpow_pos_of_pos (Real.exp_pos x) _) hpos).ne',
      Real.log_mul (Real.rpow_pos_of_pos (Real.exp_pos x) _).ne' hpos.ne',
      Real.log_rpow (Real.exp_pos x), Real.log_exp]
    ring
  rw [heq]
  have := ((hasDerivAt_id x).const_mul (γ * (1 - η) - 1)).const_add (Real.log γ)
  simpa using this.add_const (Real.log ((1 - l) ^ ((1 - γ) * (1 - η))))

/-- HM, footnote 6, p. 631: the intertemporal elasticity of substitution of consumption,
`−1/(d ln u_c/d ln c)`, is `1/(1 − γ(1 − η))` (with `γ(1 − η) ≠ 1`). -/
theorem fn6_ies {γ η l : ℝ} (hγ : 0 < γ) (hl : l < 1) (x : ℝ) :
    -1 / deriv (fun x => Real.log (γ * (Real.exp x ^ (γ * (1 - η) - 1)
      * (1 - l) ^ ((1 - γ) * (1 - η))))) x = 1 / (1 - γ * (1 - η)) := by
  rw [(fn6_log_marginal_utility (η := η) hγ hl x).deriv,
    show (1 - γ * (1 - η)) = -(γ * (1 - η) - 1) by ring, div_neg, neg_div]

/-- Maximising `u` maximises the index: for `η ≠ 1`, `z ↦ z^{1−η}/(1 − η)` is strictly
increasing on `(0, ∞)`. -/
theorem cdUtil_index_strictMono {η : ℝ} (hη : η ≠ 1) :
    StrictMonoOn (fun z : ℝ => z ^ (1 - η) / (1 - η)) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  rcases lt_or_gt_of_ne hη with h | h
  · have h1 : 0 < 1 - η := by linarith
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow ha.le hab h1) h1
  · have h1 : 1 - η < 0 := by linarith
    exact (div_lt_div_right_of_neg h1).2 (Real.rpow_lt_rpow_of_neg ha hab h1)

end HM.OLGUncertainty

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The household's budget, terminal period and labour supply

Heer and Maußner (HM), §11.2.1, (11.6), (11.14), (11.19), pp. 632–637; §11.2.2, (11.32)–(11.35),
pp. 647–649; §11.3.2, Example 11.3.1, (11.40)–(11.41), (11.52)–(11.53), pp. 675–679; §11.3.4,
(11.61), p. 700.

* `eq_11_19`: equal first-order conditions for capital and bonds give
  `r^b = (1 − τ^k)(r − δ)` (via Chapter 10's `eq_10_23_no_arbitrage`).
* `eq_11_14`: with `a = k + b` and `R^b = 1 + (1 − τ^k)(r − δ)`, dividing the budget (11.6) by
  `A_t` (`A_{t+1} = (1 + g_A)A_t`) gives the stationary budget (11.14).
* `eq_11_32`, `eq_11_33`: in the last period `ã^{T+1} = 0`, so
  `c̃^T = (p̃en + [1 + (1 − τ^k)(r − δ)]ã^T + t̃r)/(1 + τ^c)` and `ṽ^T = (c̃^T)^{γ(1−η)}/(1 − η)`.
* `eq_11_34_ratio`, `eq_11_35`, `eq_11_35_converse`: the labour condition (11.34) and the
  budget give the closed form (11.35), `l = γ − (1 − γ)M/W` with
  `M = [1 + (1 − τ^k)(r − δ)]ã + t̃r − (1 + g_A)ã′` and `W = (1 − τ^l − τ^p)εw`; the consumption
  tax cancels.
* `labour_index_le`, `eq_11_35_constrained`, `eq_11_61a`: with the bounds `0 ≤ l ≤ l_max < 1`
  (p. 649), the clipped value `min l_max (max 0 (γ − (1 − γ)M/W))` maximises utility over the
  admissible hours, and with only `l ≥ 0` (11.61a) the value `max 0 (γ − (1 − γ)M/W)` does
  (`eq_11_61a`): the clipping in the text is the Kuhn–Tucker solution.
* `eq_11_52_worker`, `eq_11_52_retiree`, `eq_11_53a`, `eq_11_53b`: the stationary budget and
  first-order conditions of Example 11.3.1. **Correction**: in (11.53b) as printed the factor
  `(1 + g_A)` multiplies current consumption, `((1 + g_A)c̃^s_t)^{γ(1−η)−1}`; dividing the Euler
  equation in levels by `A_t^{γ(1−η)−1}` puts it on next period's consumption
  (`eq_11_53b`), and the printed form is not equivalent for `g_A ≠ 0`, `γ(1 − η) ≠ 1`
  (`eq_11_53b_printed_counterexample`).
-/

namespace HM.OLGUncertainty

open Real HM.OLGPerfectForesight

/-- HM, (11.19), p. 637: if the first-order conditions for capital and bonds hold with the same
multiplier, `r^b = R^b − 1 = (1 − τ^k)(r − δ)` (Chapter 10's no-arbitrage condition). -/
theorem eq_11_19 {lam lam' β φ τk r δ Rb : ℝ} (h : β * φ * lam' ≠ 0)
    (hc : 0 = lam - β * φ * lam' * (1 + (1 - τk) * (r - δ)))
    (hd : 0 = lam - β * φ * lam' * Rb) : Rb - 1 = (1 - τk) * (r - δ) := by
  rw [eq_10_23_no_arbitrage h hc hd]
  ring

/-- **HM, (11.14), p. 635.** The budget (11.6) in levels,
`(1 + τ^c)c + k′ + b′ = y + (1 − τ^k)(r − δ)k + k + R^b b + tr`, with `R^b = 1 + (1 − τ^k)(r − δ)`,
`a = k + b`, `x = Ax̃` for `x ∈ {c, y, a, tr}` and next-period assets `a′ = (1 + g_A)Aã′`, is
the stationary budget `0 = ỹ + [1 + (1 − τ^k)(r − δ)]ã + t̃r − (1 + τ^c)c̃ − (1 + g_A)ã′`. -/
theorem eq_11_14 {A g τc τk r δ Rb ct yt av tr av' k b k' b' : ℝ} (hA : A ≠ 0)
    (hRb : Rb = 1 + (1 - τk) * (r - δ)) (ha : A * av = k + b)
    (ha' : (1 + g) * A * av' = k' + b')
    (hbud : (1 + τc) * (A * ct) + k' + b' = A * yt + (1 - τk) * (r - δ) * k + k + Rb * b + A * tr) :
    0 = yt + (1 + (1 - τk) * (r - δ)) * av + tr - (1 + τc) * ct - (1 + g) * av' := by
  have h : A * (yt + (1 + (1 - τk) * (r - δ)) * av + tr - (1 + τc) * ct - (1 + g) * av') = 0 := by
    rw [hRb] at hbud
    linear_combination (1 + (1 - τk) * (r - δ)) * ha - ha' - hbud
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 hA
  · exact h1.symm

/-- HM, (11.33), p. 647: in the last period `ã^{T+1} = 0`, so the stationary budget gives
`c̃^T = (p̃en + [1 + (1 − τ^k)(r − δ)]ã^T + t̃r)/(1 + τ^c)`. -/
theorem eq_11_33 {g τc τk r δ pen av tr ct : ℝ} (hτ : 1 + τc ≠ 0)
    (hbud : 0 = pen + (1 + (1 - τk) * (r - δ)) * av + tr - (1 + τc) * ct - (1 + g) * 0) :
    ct = (pen + (1 + (1 - τk) * (r - δ)) * av + tr) / (1 + τc) := by
  field_simp
  linarith

/-- HM, (11.32), p. 647: the value in the last period, with no work (`l = 0`), is
`u(c̃^T, 1) = (c̃^T)^{γ(1−η)}/(1 − η)`. -/
theorem eq_11_32 {γ η c : ℝ} (hc : 0 ≤ c) : cdUtil γ η c 0 = c ^ (γ * (1 - η)) / (1 - η) := by
  rw [cdUtil_eq hc (by norm_num)]
  simp

/-- HM, (11.34), p. 648: for the utility (11.3) the marginal rate of substitution between leisure
and consumption is `u_{1−l}/u_c = ((1 − γ)/γ)c̃/(1 − l)` (Chapter 10's `eq_10_53a_ratio`); (11.34)
equates it to the net wage `(1 − τ^l − τ^p)εw/(1 + τ^c)`. -/
theorem eq_11_34_ratio {γ η c l : ℝ} (hγ : γ ≠ 0) (hc : 0 < c) (hl : l < 1) :
    (1 - γ) * (c ^ (γ * (1 - η)) * (1 - l) ^ ((1 - γ) * (1 - η) - 1)) /
      (γ * (c ^ (γ * (1 - η) - 1) * (1 - l) ^ ((1 - γ) * (1 - η))))
      = (1 - γ) / γ * (c / (1 - l)) :=
  eq_10_53a_ratio hγ hc hl

/-- **HM, (11.35), p. 649.** If the labour condition (11.34),
`W/(1 + τ^c) = ((1 − γ)/γ)c̃/(1 − l)` with `W = (1 − τ^l − τ^p)εw > 0`, and the budget
`(1 + τ^c)c̃ = Wl + M` hold, then `l = γ − (1 − γ)M/W` (the consumption tax cancels). -/
theorem eq_11_35 {γ τc W M c l : ℝ} (hγ : γ ≠ 0) (hτ : 1 + τc ≠ 0) (hW : W ≠ 0) (hl : l ≠ 1)
    (hfoc : W / (1 + τc) = (1 - γ) / γ * (c / (1 - l))) (hbud : (1 + τc) * c = W * l + M) :
    l = γ - (1 - γ) * M / W := by
  have h1 : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm hl)
  have hc : c = (W * l + M) / (1 + τc) := by field_simp; linarith
  rw [hc] at hfoc
  field_simp at hfoc
  field_simp
  linear_combination -hfoc

/-- HM, (11.35), p. 649, conversely: the closed form and the budget satisfy (11.34). -/
theorem eq_11_35_converse {γ τc W M c l : ℝ} (hγ : γ ≠ 0) (hτ : 1 + τc ≠ 0) (hW : W ≠ 0)
    (hl : l ≠ 1) (h35 : l = γ - (1 - γ) * M / W) (hbud : (1 + τc) * c = W * l + M) :
    W / (1 + τc) = (1 - γ) / γ * (c / (1 - l)) := by
  have h1 : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm hl)
  have hc : c = (W * l + M) / (1 + τc) := by field_simp; linarith
  have key : (1 - γ) * (W * l + M) = γ * W * (1 - l) := by rw [h35]; field_simp; ring
  rw [hc]
  field_simp
  linear_combination (-(1 : ℝ)) * key

/-- The static labour index `γ ln(Wl + M) + (1 − γ)ln(1 − l)`: the logarithm of the
Cobb–Douglas index `(Wl + M)^γ(1 − l)^{1−γ}`. -/
noncomputable def labourIndex (γ W M l : ℝ) : ℝ :=
  γ * Real.log (W * l + M) + (1 - γ) * Real.log (1 - l)

/-- The Kuhn–Tucker step behind (11.35) and (11.61a): if `l⋆ < 1`, `Wl⋆ + M > 0` and `l⋆` is the
projection of the unconstrained solution `l_u = γ − (1 − γ)M/W` on the feasible set in the sense
`(l − l⋆)(l_u − l⋆) ≤ 0`, then `l⋆` maximises the labour index at every feasible `l < 1`. -/
theorem labour_index_le {γ W M l ls : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hW : 0 < W) (hls : ls < 1)
    (hcs : 0 < W * ls + M) (hl : l < 1) (hc : 0 < W * l + M)
    (hproj : (l - ls) * (γ - (1 - γ) * M / W - ls) ≤ 0) :
    labourIndex γ W M l ≤ labourIndex γ W M ls := by
  unfold labourIndex
  have h1 : 0 < 1 - ls := sub_pos.2 hls
  have h2 : 0 < 1 - l := sub_pos.2 hl
  have hlog1 : Real.log (W * l + M) - Real.log (W * ls + M) ≤ (W * l + M) / (W * ls + M) - 1 := by
    rw [← Real.log_div hc.ne' hcs.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hc hcs)
  have hlog2 : Real.log (1 - l) - Real.log (1 - ls) ≤ (1 - l) / (1 - ls) - 1 := by
    rw [← Real.log_div h2.ne' h1.ne']
    exact Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have hkey : γ * ((W * l + M) / (W * ls + M) - 1) + (1 - γ) * ((1 - l) / (1 - ls) - 1)
      = (l - ls) * (γ - (1 - γ) * M / W - ls) * (W / ((W * ls + M) * (1 - ls))) := by
    field_simp
    ring
  have hneg : (l - ls) * (γ - (1 - γ) * M / W - ls) * (W / ((W * ls + M) * (1 - ls))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hproj (div_nonneg hW.le (mul_pos hcs h1).le)
  nlinarith [mul_le_mul_of_nonneg_left hlog1 hγ0.le,
    mul_le_mul_of_nonneg_left hlog2 (sub_pos.2 hγ1).le]

/-- **HM, (11.35) with the bounds of p. 649.** With hours restricted to `[0, l_max]`,
`l_max < 1`, and `Wl_max + M > 0`, the clipped value `l⋆ = min l_max (max 0 l_u)`,
`l_u = γ − (1 − γ)M/W`, maximises the labour index over all admissible hours. -/
theorem eq_11_35_constrained {γ W M lmax l : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hW : 0 < W)
    (hlmax0 : 0 ≤ lmax) (hlmax : lmax < 1) (hfeas : 0 < W * lmax + M) (hl0 : 0 ≤ l)
    (hl1 : l ≤ lmax) (hc : 0 < W * l + M) :
    labourIndex γ W M l ≤ labourIndex γ W M (min lmax (max 0 (γ - (1 - γ) * M / W))) := by
  set lu := γ - (1 - γ) * M / W with hlu
  have hWlu : W * lu + M = γ * (W + M) := by rw [hlu]; field_simp; ring
  refine labour_index_le hγ0 hγ1 hW (lt_of_le_of_lt (min_le_left _ _) hlmax) ?_
    (lt_of_le_of_lt hl1 hlmax) hc ?_
  · rcases le_total lmax (max 0 lu) with h | h
    · rw [min_eq_left h]; exact hfeas
    · rw [min_eq_right h]
      rcases le_total lu 0 with h' | h'
      · rw [max_eq_left h']
        have : 0 ≤ M := by
          have : γ * W ≤ (1 - γ) * M := by
            have := h'; rw [hlu, sub_nonpos, le_div_iff₀ hW] at this; linarith
          nlinarith
        rcases this.lt_or_eq with hM | hM
        · simpa using hM
        · -- `M = 0` forces `γW ≤ 0`, impossible
          exfalso
          have : γ * W ≤ (1 - γ) * M := by
            have := h'; rw [hlu, sub_nonpos, le_div_iff₀ hW] at this; linarith
          rw [← hM] at this; nlinarith
      · rw [max_eq_right h', hWlu]
        have : 0 < W + M := by nlinarith
        positivity
  · rcases le_total lmax (max 0 lu) with h | h
    · rw [min_eq_left h]
      have : lmax ≤ lu ∨ lmax = 0 := by
        rcases le_total lu 0 with h' | h'
        · rw [max_eq_left h'] at h; right; linarith
        · rw [max_eq_right h'] at h; left; exact h
      rcases this with h' | h'
      · nlinarith
      · have : l = 0 := by linarith
        subst this; rw [h']; simp
    · rw [min_eq_right h]
      rcases le_total lu 0 with h' | h'
      · rw [max_eq_left h']; nlinarith
      · rw [max_eq_right h', ← hlu]; simp

/-- **HM, (11.61a), p. 700.** With only the constraint `l ≥ 0` (and `W + M > 0`), the clipped
value `max{0, γ − (1 − γ)M/W}` maximises the labour index over all `l ∈ [0, 1)` with positive
consumption: setting a negative solution to zero is the Kuhn–Tucker solution. -/
theorem eq_11_61a {γ W M l : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hW : 0 < W) (hWM : 0 < W + M)
    (hl0 : 0 ≤ l) (hl1 : l < 1) (hc : 0 < W * l + M) :
    labourIndex γ W M l ≤ labourIndex γ W M (max 0 (γ - (1 - γ) * M / W)) := by
  set lu := γ - (1 - γ) * M / W with hlu
  have hWlu : W * lu + M = γ * (W + M) := by rw [hlu]; field_simp; ring
  have hlu1 : lu < 1 := by
    rw [hlu, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hW] at *
    nlinarith
  rcases le_total lu 0 with h | h
  · rw [max_eq_left h]
    have hM : 0 < M := by
      have : γ * W ≤ (1 - γ) * M := by
        have := h; rw [hlu, sub_nonpos, le_div_iff₀ hW] at this; linarith
      by_contra hM; push Not at hM; nlinarith
    exact labour_index_le hγ0 hγ1 hW (by norm_num) (by simpa using hM) hl1 hc (by nlinarith)
  · rw [max_eq_right h]
    exact labour_index_le hγ0 hγ1 hW hlu1 (by rw [hWlu]; positivity) hl1 hc (by rw [← hlu]; simp)

/-! ### Example 11.3.1: stationary budget and first-order conditions -/

/-- **HM, (11.52), p. 679, workers**, from (11.40): dividing
`k^{s+1}_{t+1} = [1 + (1 − τ^k)r]k^s + (1 − τ^l − τ^p)wAȳ^sl^s + tr − (1 + τ^c)c^s` by `A_t`
(`k^{s+1}_{t+1} = (1 + g_A)A_tk̃^{s+1}_{t+1}`) gives
`(1 + τ^c)c̃ + (1 + g_A)k̃′ − [1 + (1 − τ^k)r]k̃ = (1 − τ^l − τ^p)wȳ^sl + t̃r`. -/
theorem eq_11_52_worker {A g τc τk τl τp r w y l kt kt' ct tr : ℝ} (hA : A ≠ 0)
    (h40 : (1 + g) * A * kt' = (1 + (1 - τk) * r) * (A * kt) + (1 - τl - τp) * w * A * y * l
      + A * tr - (1 + τc) * (A * ct)) :
    (1 + τc) * ct + (1 + g) * kt' - (1 + (1 - τk) * r) * kt = (1 - τl - τp) * w * y * l + tr := by
  have : A * ((1 + τc) * ct + (1 + g) * kt' - (1 + (1 - τk) * r) * kt
      - ((1 - τl - τp) * w * y * l + tr)) = 0 := by linear_combination h40
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hA
  · linarith

/-- HM, (11.52), p. 679, retirees, from (11.41). -/
theorem eq_11_52_retiree {A g τc τk r kt kt' ct pen tr : ℝ} (hA : A ≠ 0)
    (h41 : (1 + g) * A * kt' = (1 + (1 - τk) * r) * (A * kt) + A * pen + A * tr
      - (1 + τc) * (A * ct)) :
    (1 + τc) * ct + (1 + g) * kt' - (1 + (1 - τk) * r) * kt = pen + tr := by
  have : A * ((1 + τc) * ct + (1 + g) * kt' - (1 + (1 - τk) * r) * kt - (pen + tr)) = 0 := by
    linear_combination h41
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hA
  · linarith

/-- **HM, (11.53a), p. 679.** The labour condition in levels,
`((1 − γ)/γ)c/(1 − l) = (1 − τ^l − τ^p)wAȳ^s/(1 + τ^c)` with `c = Ac̃`, is
`(1 − τ^l − τ^p)wȳ^s(1 − l) = ((1 − γ)/γ)(1 + τ^c)c̃`. -/
theorem eq_11_53a {A γ τc τl τp w y l ct : ℝ} (hA : A ≠ 0) (hγ : γ ≠ 0) (hτ : 1 + τc ≠ 0)
    (hl : 1 - l ≠ 0)
    (hfoc : (1 - γ) / γ * (A * ct / (1 - l)) = (1 - τl - τp) * w * A * y / (1 + τc)) :
    (1 - τl - τp) * w * y * (1 - l) = (1 - γ) / γ * (1 + τc) * ct := by
  field_simp at hfoc ⊢
  linear_combination -hfoc

/-- **HM, (11.53b), p. 679, corrected.** The Euler equation in levels (deterministic paths),
`c^e(1 − l)^f = βφ^s[1 + (1 − τ^k)r′]c′^e(1 − l′)^f` with `e = γ(1 − η) − 1`,
`f = (1 − γ)(1 − η)`, `c = A_tc̃` and `c′ = (1 + g_A)A_tc̃′`, is
`c̃^e(1 − l)^f = βφ^s[1 + (1 − τ^k)r′]((1 + g_A)c̃′)^e(1 − l′)^f`: the growth factor belongs to
next period's consumption. -/
theorem eq_11_53b {A g e f β φ R ct ct' l l' : ℝ} (hA : 0 < A) (hg : 0 < 1 + g) (hc : 0 ≤ ct)
    (hc' : 0 ≤ ct')
    (heul : (A * ct) ^ e * (1 - l) ^ f = β * φ * R * (((1 + g) * A * ct') ^ e * (1 - l') ^ f)) :
    ct ^ e * (1 - l) ^ f = β * φ * R * (((1 + g) * ct') ^ e * (1 - l') ^ f) := by
  rw [Real.mul_rpow hA.le hc, show (1 + g) * A * ct' = A * ((1 + g) * ct') by ring,
    Real.mul_rpow hA.le (mul_nonneg hg.le hc')] at heul
  have hAe : 0 < A ^ e := Real.rpow_pos_of_pos hA e
  have : A ^ e * (ct ^ e * (1 - l) ^ f - β * φ * R * (((1 + g) * ct') ^ e * (1 - l') ^ f)) = 0 := by
    linear_combination heul
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hAe.ne'
  · linarith

/-- HM, (11.53b), p. 679 (correction): the printed form
`((1 + g_A)c̃)^e(1 − l)^f = βφ[1 + (1 − τ^k)r′]c̃′^e(1 − l′)^f` is not equivalent to the corrected
one: for every `g_A > 0` and `e ≠ 0` there are `c̃ = c̃′ = 1`, `l = l′ = 0` and a gross return
`βφR = (1 + g_A)^{−e}` for which the corrected equation holds and the printed one fails. -/
theorem eq_11_53b_printed_counterexample {g e : ℝ} (hg : 0 < g) (he : e ≠ 0) :
    ∃ bR : ℝ, (1 : ℝ) ^ e * (1 - 0) ^ (0 : ℝ) = bR * (((1 + g) * 1) ^ e * (1 - 0) ^ (0 : ℝ)) ∧
      ((1 + g) * 1) ^ e * (1 - 0) ^ (0 : ℝ) ≠ bR * ((1 : ℝ) ^ e * (1 - 0) ^ (0 : ℝ)) := by
  have hpos : 0 < (1 + g) ^ e := Real.rpow_pos_of_pos (by linarith) e
  have hne : (1 + g) ^ e ≠ 1 := by
    intro h
    have := congrArg Real.log h
    rw [Real.log_rpow (by linarith), Real.log_one] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact he h1
    · have : (1 : ℝ) < 1 + g := by linarith
      exact (Real.log_pos this).ne' h1
  refine ⟨1 / (1 + g) ^ e, ?_, ?_⟩
  · simp only [Real.one_rpow, mul_one, sub_zero, Real.rpow_zero]
    field_simp
  · simp only [Real.one_rpow, mul_one, sub_zero, Real.rpow_zero]
    intro h
    field_simp at h
    have : ((1 + g) ^ e - 1) * ((1 + g) ^ e + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hne (by linarith)
    · linarith

end HM.OLGUncertainty

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# First-order conditions and the envelope theorem (Appendix A.12)

Heer and Maußner (HM), Appendix A.12, (A.12.1)–(A.12.3), pp. 718–719, with (11.36), p. 650, and
(11.38), p. 665. The stationary problem of the `s`-year-old (A.12.1a) maximises
`u(c̃, 1 − l) + β̃φ^sV(ã′, x̃′)` over `(c̃, l)` where `V(ã′, x̃′) = E_{z̃}ṽ(z̃′)` is the expected
continuation value, `ã′ = (Wl + Rã + t̃r − (1 + τ^c)c̃)/(1 + g_A)` (A.12.1b) with
`W = (1 − τ^l − τ^p)ȳ^seθw`, `R = 1 + (1 − τ^k)(r − δ)`, and
`x̃′ = ((s − 1)x̃ + El)/((1 + g_A)s)` (A.12.1d) with `E = ȳ^seθw`.

**Differentiability.** The book differentiates `ṽ` without justification (and under a
borrowing limit and the earnings-indexed pension, concavity of `ṽ` is not automatic). Here the
first-order conditions assume that `V` is (Fréchet) differentiable at the chosen `(ã′, x̃′)`, and
the envelope step assumes either differentiability of the value function at `ã`
(`appendix_12_envelope`) or its concavity, in which case differentiability follows from
Benveniste and Scheinkman (Miao's `Miao.IncompleteMarkets.theorem_4_10`,
`appendix_12_envelope_concave`). The hypotheses have proved instances:
* the last-period value `ṽ^T(ã) = u((p̃en + Rã + t̃r)/(1 + τ^c), 1)` is differentiable with the
  envelope derivative `u_cR/(1 + τ^c)` (`appendix_12_envelope_terminal`);
* for the retiree at `T − 1` with this continuation (`γ = 1/2`, `η = 3`, unit prices) the
  consumption choice `c̃ = 1` is an interior maximum and the continuation is differentiable
  (`appendix_12_instance_retiree`), so the Euler equation holds there;
* in the earnings-indexed case the continuation of a worker entering retirement,
  `(ã′, x̃′) ↦ u((p̃en(x̃′) + Rã′ + t̃r)/(1 + τ^c), 1)` with the Huggett–Ventura schedule (11.26),
  is differentiable at every `x̃′` inside a bracket (`appendix_12_instance_pension`).

Results: `appendix_12_foc_c` (A.12.2), `appendix_12_foc_l` (A.12.3), `appendix_12_envelope`
(the envelope condition), `eq_11_36` (the Euler equation and residual (11.36)), `eq_11_38`
(the labour condition with the pension term) and `appendix_12_static_labour` (the lump-sum
case, (11.34)).
-/

namespace HM.OLGUncertainty

open Filter Topology HM.OLGPerfectForesight

/-- The parameters of the stationary problem (A.12.1): utility `γ, η`, the discount factor
`β̃` (`bt`), survival `φ^s`, the gross return `R = 1 + (1 − τ^k)(r − δ)`, transfers `t̃r`, the
consumption tax `τ^c`, growth `g_A`, the net wage rate `W = (1 − τ^l − τ^p)ȳ^seθw`, the gross
wage rate `E = ȳ^seθw` and age `s`. -/
structure A12Data where
  γ : ℝ
  η : ℝ
  bt : ℝ
  φ : ℝ
  R : ℝ
  tr : ℝ
  τc : ℝ
  g : ℝ
  W : ℝ
  E : ℝ
  s : ℝ

namespace A12Data

variable (P : A12Data)

/-- HM, (A.12.1b), p. 718: next-period assets `ã′ = (Wl + Rã + t̃r − (1 + τ^c)c̃)/(1 + g_A)`. -/
noncomputable def nextA (a c l : ℝ) : ℝ := (P.W * l + P.R * a + P.tr - (1 + P.τc) * c) / (1 + P.g)

/-- HM, (A.12.1d), p. 718: next-period accumulated earnings
`x̃′ = ((s − 1)x̃ + El)/((1 + g_A)s)`. -/
noncomputable def nextX (x l : ℝ) : ℝ := ((P.s - 1) * x + P.E * l) / ((1 + P.g) * P.s)

/-- HM, (A.12.1a), p. 718: the right-hand side of the Bellman equation,
`u(c̃, 1 − l) + β̃φ^sV(ã′, x̃′)`. -/
noncomputable def rhs (V : ℝ → ℝ → ℝ) (a x c l : ℝ) : ℝ :=
  cdUtil P.γ P.η c l + P.bt * P.φ * V (P.nextA a c l) (P.nextX x l)

end A12Data

/-- A continuous linear functional on `ℝ × ℝ` in terms of its partial derivatives. -/
theorem a12_linear_apply (L : ℝ × ℝ →L[ℝ] ℝ) (v1 v2 : ℝ) :
    L (v1, v2) = v1 * L (1, 0) + v2 * L (0, 1) := by
  have : ((v1, v2) : ℝ × ℝ) = v1 • ((1 : ℝ), (0 : ℝ)) + v2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **HM, (A.12.2), p. 718.** At an interior optimum `(c̃, l)` (a local maximum in `c̃`) with
`c̃ > 0`, `l < 1`, if the continuation `V` is differentiable at `(ã′, x̃′)` with partial
derivative `V_a = L(1, 0)` in `ã′`, then `0 = u_c − β̃φ^sV_a(1 + τ^c)/(1 + g_A)`, where
`u_c = γc̃^{γ(1−η)−1}(1 − l)^{(1−γ)(1−η)}`. -/
theorem appendix_12_foc_c (P : A12Data) {V : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {a x c l : ℝ}
    (hη : P.η ≠ 1) (hc : 0 < c) (hl : l < 1)
    (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (P.nextA a c l, P.nextX x l))
    (hmax : IsLocalMax (fun c => P.rhs V a x c l) c) :
    0 = P.γ * (c ^ (P.γ * (1 - P.η) - 1) * (1 - l) ^ ((1 - P.γ) * (1 - P.η)))
      - P.bt * P.φ * L (1, 0) * (1 + P.τc) / (1 + P.g) := by
  have hcurve : HasDerivAt (fun c => (P.nextA a c l, P.nextX x l))
      (-(1 + P.τc) / (1 + P.g), 0) c := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have := (((hasDerivAt_id c).const_mul (1 + P.τc)).const_sub
      (P.W * l + P.R * a + P.tr)).div_const (1 + P.g)
    simpa [A12Data.nextA, neg_div] using this
  have hcomp := hV.comp_hasDerivAt c hcurve
  have hd : HasDerivAt (fun c => P.rhs V a x c l)
      (P.γ * (c ^ (P.γ * (1 - P.η) - 1) * (1 - l) ^ ((1 - P.γ) * (1 - P.η)))
        + P.bt * P.φ * L (-(1 + P.τc) / (1 + P.g), 0)) c :=
    (cdUtil_hasDerivAt_c hη hc hl).add (hcomp.const_mul (P.bt * P.φ))
  have h0 := hmax.hasDerivAt_eq_zero hd
  rw [a12_linear_apply] at h0
  linear_combination -h0

/-- **HM, (A.12.3), p. 718.** At an interior optimum (a local maximum in `l`), with `V`
differentiable at `(ã′, x̃′)` with partials `V_a = L(1, 0)`, `V_x = L(0, 1)`:
`0 = −u_{1−l} + β̃φ^sV_aW/(1 + g_A) + β̃φ^sV_xE/((1 + g_A)s)`, where
`u_{1−l} = (1 − γ)c̃^{γ(1−η)}(1 − l)^{(1−γ)(1−η)−1}`. -/
theorem appendix_12_foc_l (P : A12Data) {V : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {a x c l : ℝ}
    (hη : P.η ≠ 1) (hc : 0 < c) (hl : l < 1)
    (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (P.nextA a c l, P.nextX x l))
    (hmax : IsLocalMax (fun l => P.rhs V a x c l) l) :
    0 = -((1 - P.γ) * (c ^ (P.γ * (1 - P.η)) * (1 - l) ^ ((1 - P.γ) * (1 - P.η) - 1)))
      + P.bt * P.φ * L (1, 0) * P.W / (1 + P.g)
      + P.bt * P.φ * L (0, 1) * P.E / ((1 + P.g) * P.s) := by
  have hcurve : HasDerivAt (fun l => (P.nextA a c l, P.nextX x l))
      (P.W / (1 + P.g), P.E / ((1 + P.g) * P.s)) l := by
    refine HasDerivAt.prodMk ?_ ?_
    · have := ((((hasDerivAt_id l).const_mul P.W).add_const (P.R * a + P.tr)).sub_const
        ((1 + P.τc) * c)).div_const (1 + P.g)
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun l' => ?_)).congr_deriv
        (by simp)
      simp only [A12Data.nextA, id]
      ring
    · have := (((hasDerivAt_id l).const_mul P.E).const_add ((P.s - 1) * x)).div_const
        ((1 + P.g) * P.s)
      convert this using 1
      · funext l'; simp [A12Data.nextX]
      · ring
  have hcomp := hV.comp_hasDerivAt l hcurve
  have hd : HasDerivAt (fun l => P.rhs V a x c l)
      (-((1 - P.γ) * (c ^ (P.γ * (1 - P.η)) * (1 - l) ^ ((1 - P.γ) * (1 - P.η) - 1)))
        + P.bt * P.φ * L (P.W / (1 + P.g), P.E / ((1 + P.g) * P.s))) l :=
    (cdUtil_hasDerivAt_l hη hc hl).add (hcomp.const_mul (P.bt * P.φ))
  have h0 := hmax.hasDerivAt_eq_zero hd
  rw [a12_linear_apply] at h0
  linear_combination (-1 : ℝ) * h0

/-- The derivative of the right-hand side in current assets `ã` at fixed choices:
`β̃φ^sV_aR/(1 + g_A)`. -/
theorem a12_rhs_hasDerivAt_a (P : A12Data) {V : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {a x c l : ℝ}
    (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (P.nextA a c l, P.nextX x l)) :
    HasDerivAt (fun a => P.rhs V a x c l) (P.bt * P.φ * L (1, 0) * P.R / (1 + P.g)) a := by
  have hcurve : HasDerivAt (fun a => (P.nextA a c l, P.nextX x l)) (P.R / (1 + P.g), 0) a := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have := ((((hasDerivAt_id a).const_mul P.R).const_add (P.W * l)).add_const P.tr).sub_const
      ((1 + P.τc) * c) |>.div_const (1 + P.g)
    simpa [A12Data.nextA] using this
  have hd := ((hV.comp_hasDerivAt a hcurve).const_mul (P.bt * P.φ)).const_add
    (cdUtil P.γ P.η c l)
  refine hd.congr_deriv ?_
  rw [a12_linear_apply]
  ring

/-- **HM, A.12, p. 718 (envelope step).** If the value function `ṽ` lies above the right-hand
side at the fixed optimal choices `(c̃, l)` near `ã` (it is the maximum) with equality at `ã`,
and `ṽ` is differentiable at `ã`, then `∂ṽ/∂ã = β̃φ^sV_aR/(1 + g_A)`. -/
theorem appendix_12_envelope (P : A12Data) {V : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {v : ℝ → ℝ}
    {a x c l d : ℝ}
    (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (P.nextA a c l, P.nextX x l))
    (hge : ∀ᶠ a' in 𝓝 a, P.rhs V a' x c l ≤ v a') (heq : v a = P.rhs V a x c l)
    (hv : HasDerivAt v d a) : d = P.bt * P.φ * L (1, 0) * P.R / (1 + P.g) := by
  have hmin : IsLocalMin (fun a' => v a' - P.rhs V a' x c l) a := by
    filter_upwards [hge] with a' h
    simp only [heq, sub_self]
    linarith
  have h0 := hmin.hasDerivAt_eq_zero (hv.sub (a12_rhs_hasDerivAt_a P hV))
  linarith

/-- **HM, A.12, p. 718, via Benveniste–Scheinkman.** If `ṽ` is concave on a neighbourhood of
`ã`, lies above the right-hand side at the fixed optimal choices with equality at `ã`, then `ṽ`
is differentiable at `ã` with `∂ṽ/∂ã = β̃φ^sV_aR/(1 + g_A)` (Miao's `theorem_4_10`). -/
theorem appendix_12_envelope_concave (P : A12Data) {V : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    {v : ℝ → ℝ} {X : Set ℝ} {a x c l : ℝ}
    (hV : HasFDerivAt (fun p : ℝ × ℝ => V p.1 p.2) L (P.nextA a c l, P.nextX x l))
    (hconc : ConcaveOn ℝ X v) (hX : X ∈ 𝓝 a)
    (hge : ∀ᶠ a' in 𝓝 a, P.rhs V a' x c l ≤ v a') (heq : v a = P.rhs V a x c l) :
    HasDerivAt v (P.bt * P.φ * L (1, 0) * P.R / (1 + P.g)) a := by
  have hW := (a12_rhs_hasDerivAt_a P (a := a) (x := x) (c := c) (l := l) hV).hasFDerivAt
  simpa using (Miao.IncompleteMarkets.theorem_4_10 hconc hX hW heq.symm hge).hasDerivAt

/-- **HM, A.12, p. 719: `∂ṽ/∂ã = u_cR/(1 + τ^c)`.** Combining the envelope step with (A.12.2). -/
theorem appendix_12_envelope_uc (P : A12Data) {Va uc d : ℝ} (hg : 1 + P.g ≠ 0)
    (hτ : 1 + P.τc ≠ 0) (h2 : 0 = uc - P.bt * P.φ * Va * (1 + P.τc) / (1 + P.g))
    (henv : d = P.bt * P.φ * Va * P.R / (1 + P.g)) : d = uc * P.R / (1 + P.τc) := by
  have huc : uc = P.bt * P.φ * Va * (1 + P.τc) / (1 + P.g) := by linarith
  rw [henv, huc]
  field_simp

/-- **HM, (11.36), p. 650, and A.12, p. 719: the Euler equation.** If (A.12.2) holds,
`0 = u_c − β̃φ^sV_a(1 + τ^c)/(1 + g_A)` with `β̃ = β(1 + g_A)^{γ(1−η)}`, and next period's
envelope condition gives `V_a = Σ_{θ′} Prob(θ′|θ)u′_c(θ′)R/(1 + τ^c)`, then
`u_c = β(1 + g_A)^{γ(1−η)−1}φ^sR Σ_{θ′} Prob(θ′|θ)u′_c(θ′)`: the residual (11.36) is zero. -/
theorem eq_11_36 {ι : Type*} (S : Finset ι) {β φ R τc g e uc Va : ℝ} {p uc' : ι → ℝ}
    (hg : 0 < 1 + g) (hτ : 1 + τc ≠ 0)
    (h2 : 0 = uc - β * (1 + g) ^ e * φ * Va * (1 + τc) / (1 + g))
    (hVa : Va = ∑ j ∈ S, p j * (uc' j * R / (1 + τc))) :
    uc = β * (1 + g) ^ (e - 1) * φ * R * ∑ j ∈ S, p j * uc' j := by
  subst hVa
  rw [Real.rpow_sub_one hg.ne']
  have hsum : ∑ j ∈ S, p j * (uc' j * R / (1 + τc)) = R / (1 + τc) * ∑ j ∈ S, p j * uc' j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum] at h2
  field_simp at h2 ⊢
  linear_combination -h2

/-- HM, (11.36), p. 650: the residual `R(ã) = 1 − u_c/(β(1 + g_A)^{γ(1−η)−1}(1 + r^b)φ^sE u′_c)`
vanishes exactly when the Euler equation holds (for a nonzero denominator). -/
theorem eq_11_36_residual {uc D : ℝ} (hD : D ≠ 0) : 1 - uc / D = 0 ↔ uc = D := by
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hD]

/-- **HM, (11.38), p. 665, from (A.12.2)–(A.12.3), p. 719.** Eliminating `V_a` gives
`u_{1−l} = u_cW/(1 + τ^c) + β(1 + g_A)^{γ(1−η)−1}φ^sV_xE/s` with `β̃ = β(1 + g_A)^{γ(1−η)}`. -/
theorem eq_11_38 {β φ τc g e W E s uc ul Va Vx : ℝ} (hg : 0 < 1 + g) (hτ : 1 + τc ≠ 0)
    (hs : s ≠ 0) (h2 : 0 = uc - β * (1 + g) ^ e * φ * Va * (1 + τc) / (1 + g))
    (h3 : 0 = -ul + β * (1 + g) ^ e * φ * Va * W / (1 + g)
      + β * (1 + g) ^ e * φ * Vx * E / ((1 + g) * s)) :
    ul = uc * W / (1 + τc) + β * (1 + g) ^ (e - 1) * φ * Vx * E / s := by
  rw [Real.rpow_sub_one hg.ne']
  have huc : uc = β * (1 + g) ^ e * φ * Va * (1 + τc) / (1 + g) := by linarith
  rw [huc]
  have hg' : (1 + g) ≠ 0 := hg.ne'
  field_simp at h3 ⊢
  linear_combination h3

/-- HM, A.12, p. 719: with pensions independent of earnings (`V_x = 0`) the labour condition
is static, `u_{1−l}/u_c = W/(1 + τ^c)` (11.34). -/
theorem appendix_12_static_labour {β φ τc g e W E s uc ul Va : ℝ} (hg : 0 < 1 + g)
    (hτ : 1 + τc ≠ 0) (hs : s ≠ 0) (huc : uc ≠ 0)
    (h2 : 0 = uc - β * (1 + g) ^ e * φ * Va * (1 + τc) / (1 + g))
    (h3 : 0 = -ul + β * (1 + g) ^ e * φ * Va * W / (1 + g)
      + β * (1 + g) ^ e * φ * 0 * E / ((1 + g) * s)) :
    ul / uc = W / (1 + τc) := by
  rw [eq_11_38 hg hτ hs h2 h3, mul_zero, zero_mul, zero_div, add_zero]
  field_simp

/-! ### Instances of the differentiability hypotheses -/

/-- **Instance: the last period.** `ṽ^T(ã) = u((p̃en + Rã + t̃r)/(1 + τ^c), 1)` ((11.32)–(11.33))
is differentiable at every `ã` with positive consumption, with the envelope derivative
`u_c(c̃^T, 1)R/(1 + τ^c)`. -/
theorem appendix_12_envelope_terminal {γ η R pen tr τc a : ℝ} (hη : η ≠ 1)
    (hc : 0 < (pen + R * a + tr) / (1 + τc)) :
    HasDerivAt (fun a => cdUtil γ η ((pen + R * a + tr) / (1 + τc)) 0)
      (γ * (((pen + R * a + tr) / (1 + τc)) ^ (γ * (1 - η) - 1) * (1 - 0) ^ ((1 - γ) * (1 - η)))
        * (R / (1 + τc))) a := by
  have hin : HasDerivAt (fun a => (pen + R * a + tr) / (1 + τc)) (R / (1 + τc)) a := by
    have := (((hasDerivAt_id a).const_mul R).const_add pen).add_const tr |>.div_const (1 + τc)
    simpa using this
  exact (cdUtil_hasDerivAt_c (l := 0) hη hc (by norm_num)).comp a hin

/-- The utility of the instance: for `γ = 1/2`, `η = 3`, `u(c, 1) = −1/(2c)`. -/
theorem a12_instance_util {c : ℝ} (hc : 0 < c) : cdUtil (1 / 2) 3 c 0 = -(1 / (2 * c)) := by
  rw [cdUtil_eq hc.le (by norm_num)]
  norm_num
  rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  field_simp

/-- **Instance: the retiree at `T − 1`.** With `γ = 1/2`, `η = 3`, `β̃φ = 1`, `R = 1`,
`τ^c = 0`, `g_A = 0`, `p̃en + t̃r = 0`, wealth `ã = 2` and continuation
`V(ã′, x̃′) = ṽ^T(ã′) = u(ã′, 1)`, the choice `c̃ = 1` (with `l = 0`) is a local maximum of the
right-hand side and `V` is differentiable at `(ã′, x̃′) = (1, 0)`: the hypotheses of
`appendix_12_foc_c` and of `appendix_12_envelope` are met. -/
theorem appendix_12_instance_retiree :
    let P : A12Data := ⟨1 / 2, 3, 1, 1, 1, 0, 0, 0, 0, 0, 1⟩
    let V : ℝ → ℝ → ℝ := fun a' _ => cdUtil (1 / 2) 3 a' 0
    IsLocalMax (fun c => P.rhs V 2 0 c 0) 1 ∧
      P.nextA 2 1 0 = 1 ∧ P.nextX 0 0 = 0 ∧
      DifferentiableAt ℝ (fun p : ℝ × ℝ => V p.1 p.2) (P.nextA 2 1 0, P.nextX 0 0) := by
  intro P V
  have hA : ∀ c, P.nextA 2 c 0 = 2 - c := fun c => by
    simp only [A12Data.nextA, P]; ring
  have hX : P.nextX 0 0 = 0 := by simp [A12Data.nextX, P]
  refine ⟨?_, by rw [hA]; norm_num, hX, ?_⟩
  · have hnb : Set.Ioo (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hnb] with c hc
    simp only [A12Data.rhs, hA, V, P]
    rw [a12_instance_util hc.1, a12_instance_util (by linarith [hc.2] : (0 : ℝ) < 2 - c),
      a12_instance_util (by norm_num : (0 : ℝ) < 1),
      show (2 : ℝ) - 1 = 1 by norm_num, a12_instance_util (by norm_num : (0 : ℝ) < 1)]
    have h1 : 0 < c := hc.1
    have h2 : 0 < 2 - c := by linarith [hc.2]
    rw [show -(1 / (2 * c)) + 1 * 1 * -(1 / (2 * (2 - c))) = -(1 / (c * (2 - c))) by
      field_simp; ring]
    have : c * (2 - c) ≤ 1 := by nlinarith [sq_nonneg (c - 1)]
    have hp : 0 < c * (2 - c) := mul_pos h1 h2
    have key : 1 ≤ 1 / (c * (2 - c)) := by rw [le_div_iff₀ hp]; linarith
    have hr : -(1 / (2 * 1 : ℝ)) + 1 * 1 * -(1 / (2 * 1)) = -1 := by norm_num
    rw [hr]
    linarith
  · rw [hA, hX, show (2 : ℝ) - 1 = 1 by norm_num]
    have hd := cdUtil_hasDerivAt_c (γ := (1 : ℝ) / 2) (η := (3 : ℝ)) (c := (1 : ℝ)) (l := (0 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1) ((1 : ℝ), (0 : ℝ)) :=
      differentiableAt_id.fst
    exact hd.differentiableAt.comp ((1 : ℝ), (0 : ℝ)) hfst

/-- **Instance: the earnings-indexed pension.** The continuation of a worker entering retirement,
`(ã′, x̃′) ↦ u((p̃en(x̃′) + Rã′ + t̃r)/(1 + τ^c), 1)` with the schedule (11.26), is differentiable
at every point with positive consumption and `x̃′` strictly inside the middle bracket
`(0.2x̄, 1.24x̄)`, so `V_x` in (11.38) exists there. -/
theorem appendix_12_instance_pension {γ η R tr τc pmin xbar a x : ℝ} (hη : η ≠ 1)
    (h1 : 0.2 * xbar < x) (h2 : x < 1.24 * xbar)
    (hc : 0 < (penHV pmin xbar x + R * a + tr) / (1 + τc)) :
    DifferentiableAt ℝ
      (fun p : ℝ × ℝ => cdUtil γ η ((penHV pmin xbar p.2 + R * p.1 + tr) / (1 + τc)) 0) (a, x) := by
  set f : ℝ × ℝ → ℝ := fun p => (pmin + 0.9 * (0.2 * xbar) + 0.32 * (p.2 - 0.2 * xbar)
    + R * p.1 + tr) / (1 + τc) with hf
  have hfx : f (a, x) = (penHV pmin xbar x + R * a + tr) / (1 + τc) := by
    have : penHV pmin xbar x = pmin + 0.9 * (0.2 * xbar) + 0.32 * (x - 0.2 * xbar) := by
      simp only [penHV, not_le.2 h1, h2.le, ite_true, ite_false]
    rw [this]
  have hfd : DifferentiableAt ℝ f (a, x) := by rw [hf]; fun_prop
  have hu : DifferentiableAt ℝ (fun c => cdUtil γ η c 0) (f (a, x)) := by
    rw [hfx]
    exact (cdUtil_hasDerivAt_c (l := 0) hη hc (by norm_num)).differentiableAt
  have hcomp : DifferentiableAt ℝ (fun p => cdUtil γ η (f p) 0) (a, x) := hu.comp (a, x) hfd
  refine hcomp.congr_of_eventuallyEq ?_
  have hnb : {p : ℝ × ℝ | 0.2 * xbar < p.2 ∧ p.2 < 1.24 * xbar} ∈ 𝓝 (a, x) := by
    have ho : IsOpen {p : ℝ × ℝ | 0.2 * xbar < p.2 ∧ p.2 < 1.24 * xbar} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    exact ho.mem_nhds ⟨h1, h2⟩
  filter_upwards [hnb] with p hp
  have : penHV pmin xbar p.2 = pmin + 0.9 * (0.2 * xbar) + 0.32 * (p.2 - 0.2 * xbar) := by
    simp only [penHV, not_le.2 hp.1, hp.2.le, ite_true, ite_false]
  simp only [hf, this]

end HM.OLGUncertainty

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Gini coefficient across cohorts (11.54)

Heer and Maußner (HM), §11.3.2, (11.54), p. 683: with cohort weights `μ^s` (summing to one)
and holdings `k^s`, `Gini = 1 − Σ_s μ^s(S_{s−1} + S_s)/S_T`, `S_s = Σ_{j≤s} μ^jk^j`, `S_0 = 0`
(the trapezoid rule for the area under the Lorenz curve, compare (8.16)). Cohorts are indexed
`0, …, T − 1` here.

* `gini_trapezoid_identity`: `Σ_s μ^s(S_{s−1} + S_s) + Σ_{j<s} μ^sμ^j(k^s − k^j) = S_T Σ_s μ^s`.
* `eq_11_54_signed`: hence (11.54) equals `Σ_{j<s} μ^sμ^j(k^s − k^j)/S_T` for any order of the
  cohorts.
* `eq_11_54_sorted`: if the cohorts are ordered by `k` (nondecreasing), (11.54) is the standard
  Gini coefficient `Σ_s Σ_j μ^sμ^j|k^s − k^j|/(2S_T)` (half the relative mean difference), and it
  is nonnegative (`eq_11_54_nonneg`).
* `eq_11_54_by_age_counterexample` (correction): ordered by age, as written, the formula can be
  negative (two equal cohorts with `k = (1, 0)` give `−1/2`); since wealth is hump-shaped in
  age, the cohorts must be sorted by `k^s` first.
-/

namespace HM.OLGUncertainty

open Finset

/-- Accumulated holdings `S_n = Σ_{j<n} μ^jk^j`. -/
def giniS (μ k : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, μ j * k j

/-- HM, (11.54), p. 683, as printed: `1 − Σ_{s<T} μ^s(S_s + S_{s+1})/S_T` (zero-based). -/
noncomputable def giniPrinted (μ k : ℕ → ℝ) (T : ℕ) : ℝ :=
  1 - (∑ s ∈ range T, μ s * (giniS μ k s + giniS μ k (s + 1))) / giniS μ k T

/-- The signed pair sum `Σ_{s<T} Σ_{j<s} μ^sμ^j(k^s − k^j)`. -/
def giniPairs (μ k : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ s ∈ range T, ∑ j ∈ range s, μ s * μ j * (k s - k j)

/-- The trapezoid sum of (11.54) plus the signed pair sum is `S_T Σ_s μ^s`. -/
theorem gini_trapezoid_identity (μ k : ℕ → ℝ) (T : ℕ) :
    ∑ s ∈ range T, μ s * (giniS μ k s + giniS μ k (s + 1)) + giniPairs μ k T
      = giniS μ k T * ∑ s ∈ range T, μ s := by
  induction T with
  | zero => simp [giniPairs, giniS]
  | succ T ih =>
    have hP : ∑ j ∈ range T, μ T * μ j * (k T - k j)
        = μ T * k T * ∑ j ∈ range T, μ j - μ T * giniS μ k T := by
      unfold giniS
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    simp only [giniPairs, sum_range_succ] at ih ⊢
    rw [hP]
    simp only [giniS, sum_range_succ] at ih ⊢
    linear_combination ih

/-- **HM, (11.54), p. 683.** With weights summing to one and `S_T ≠ 0`, the printed formula is
`Σ_{j<s} μ^sμ^j(k^s − k^j)/S_T`. -/
theorem eq_11_54_signed {μ k : ℕ → ℝ} {T : ℕ} (hμ : ∑ s ∈ range T, μ s = 1)
    (hS : giniS μ k T ≠ 0) : giniPrinted μ k T = giniPairs μ k T / giniS μ k T := by
  have h := gini_trapezoid_identity μ k T
  rw [hμ, mul_one] at h
  unfold giniPrinted
  field_simp
  linarith

/-- The absolute pair sum is twice the signed one when `k` is nondecreasing on `[0, T)`. -/
theorem gini_abs_pairs {μ k : ℕ → ℝ} {T : ℕ} (hsort : ∀ j s, j ≤ s → s < T → k j ≤ k s) :
    ∑ s ∈ range T, ∑ j ∈ range T, μ s * μ j * |k s - k j| = 2 * giniPairs μ k T := by
  induction T with
  | zero => simp [giniPairs]
  | succ T ih =>
    have ih' := ih fun j s hjs hs => hsort j s hjs (by omega)
    have hrow : ∀ j ∈ range T, μ T * μ j * |k T - k j| = μ T * μ j * (k T - k j) := by
      intro j hj
      rw [abs_of_nonneg (sub_nonneg.2 (hsort j T (mem_range.1 hj).le (by omega)))]
    have hcol : ∀ s ∈ range T, μ s * μ T * |k s - k T| = μ T * μ s * (k T - k s) := by
      intro s hs
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hsort s T (mem_range.1 hs).le (by omega)))]
      ring
    rw [sum_range_succ]
    simp only [sum_range_succ]
    rw [sum_add_distrib, ih', sum_congr rfl hrow, sum_congr rfl hcol]
    simp only [giniPairs, sum_range_succ, sub_self, abs_zero, mul_zero, add_zero]
    ring

/-- **HM, (11.54), p. 683, with the cohorts sorted by `k`.** If `k` is nondecreasing, the
weights sum to one and `S_T ≠ 0`, (11.54) is the Gini coefficient
`Σ_s Σ_j μ^sμ^j|k^s − k^j|/(2S_T)`. -/
theorem eq_11_54_sorted {μ k : ℕ → ℝ} {T : ℕ} (hμ : ∑ s ∈ range T, μ s = 1)
    (hS : giniS μ k T ≠ 0) (hsort : ∀ j s, j ≤ s → s < T → k j ≤ k s) :
    giniPrinted μ k T
      = (∑ s ∈ range T, ∑ j ∈ range T, μ s * μ j * |k s - k j|) / (2 * giniS μ k T) := by
  rw [eq_11_54_signed hμ hS, gini_abs_pairs hsort]
  field_simp

/-- HM, (11.54): with sorted holdings, nonnegative weights and `S_T > 0` the coefficient is
nonnegative. -/
theorem eq_11_54_nonneg {μ k : ℕ → ℝ} {T : ℕ} (hμ : ∑ s ∈ range T, μ s = 1)
    (hμ0 : ∀ s, 0 ≤ μ s) (hS : 0 < giniS μ k T) (hsort : ∀ j s, j ≤ s → s < T → k j ≤ k s) :
    0 ≤ giniPrinted μ k T := by
  rw [eq_11_54_sorted hμ hS.ne' hsort]
  refine div_nonneg (sum_nonneg fun s _ => sum_nonneg fun j _ => ?_) (by positivity)
  exact mul_nonneg (mul_nonneg (hμ0 s) (hμ0 j)) (abs_nonneg _)

/-- **HM, (11.54), p. 683 (correction).** Ordered by age, as written, the formula need not be a
Gini coefficient: two equal cohorts with holdings `(1, 0)` (the older one poorer, as after the
wealth peak) give `−1/2`. -/
theorem eq_11_54_by_age_counterexample :
    giniPrinted (fun _ => 1 / 2) (fun s => if s = 0 then 1 else 0) 2 = -1 / 2 := by
  simp [giniPrinted, giniS, sum_range_succ]
  norm_num

end HM.OLGUncertainty

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Idiosyncratic and aggregate shocks

Heer and Maußner (HM), §11.2.1, (11.24)–(11.25), pp. 640–641; §11.3.3, p. 690 with footnote 71;
§11.3.4, (11.55)–(11.59), pp. 695–698 and p. 711; Appendix A.13, p. 720.

* **The log-normal earnings process** (p. 640): if `ln θ₁ ~ N(m, v)` and
  `ln θ′ = ρ ln θ + ξ` with `ξ ~ N(0, σ²_ξ)` independent of `ln θ`, every `ln θ_s` is normal
  (`p640_lognormal_preserved`).
* **The grid** (p. 641): its end points `±0.7576` are `±σ_ξ/√(1 − ρ²)` with `ρ = 0.96`,
  `σ²_ξ = 0.045` (`p641_grid_halfwidth`), not `±mσ_{y¹} = ±0.38` as stated (correction).
* **Tauchen symmetry and (11.25)**: a Tauchen chain on a grid symmetric about zero with a
  symmetric distribution function is centro-symmetric, `P(i, j) = P(n − 1 − i, n − 1 − j)`
  (`tauchen_centrosymmetric`); the standard normal distribution function is symmetric
  (`stdNormalCdf_neg`), so the book's Tauchen matrices are centro-symmetric
  (`hmTauchen_centrosymmetric`). In particular the middle row of a five-state Tauchen matrix
  has equal first and last entries, so the printed row 3 of (11.25), `0.0037, …, 0.0033`, is
  not a Tauchen matrix for any parameters (`eq_11_25_printed_not_tauchen`, correction).
* **Appendix A.13**: a sum of independent Gaussian innovations is Gaussian with the sum of the
  variances (`gaussian_weighted_sum`); point sampling a quarterly AR(1) every four quarters
  gives `z_{T+1} = ρ_q⁴z_T + ε_T` with `ε_T = ρ_q³ε₁ + ρ_q²ε₂ + ρ_qε₃ + ε₄`
  (`appendix_13_sampling`), `ε_T ~ N(0, (1 + ρ_q² + ρ_q⁴ + ρ_q⁶)σ_q²)` (`appendix_13_law`), with
  the printed values `ρ = 0.814`, `σ = 0.0142` and, for government spending, `0.573`, `0.0266`
  (`appendix_13_values`). The intermediate line `var(ε^q(1 + ρ + ρ² + ρ³))` is not the variance
  (`appendix_13_intermediate_line_wrong`), and the quarterly persistence on p. 690 is `0.95`,
  not `0.96` (`p690_quarterly_rho`) (corrections).
* **Footnote 71**: `1.00754^{1/4} − 1 ≈ 0.1880%`, below `n/4 = 0.1885%` (Bernoulli,
  `fn71_quarterly_growth`).
* **The two-state chains (11.58)–(11.59)**: stationary `(1/2, 1/2)`, mean technology one, the
  expected duration of a boom or recession `1/(1 − 2/3) = 3` years, a cycle of six years
  (`eq_11_58_stationary`, `eq_11_58_mean`, `markov_expected_duration`, `eq_11_58_cycle`); the
  productivity chain keeps half of every cohort in each state when newborns are split equally
  (`eq_11_59_halves`), and `e₁θ₁ȳ¹ = 0.247` (`p711_lowest_productivity`).
-/

namespace HM.OLGUncertainty

open Finset ProbabilityTheory MeasureTheory
open scoped NNReal

/-! ### The standard normal distribution function is symmetric -/

/-- `Φ(−t) = 1 − Φ(t)` for the standard normal distribution function. -/
theorem stdNormalCdf_neg (t : ℝ) :
    HM.DifferenceEquations.stdNormalCdf (-t) = 1 - HM.DifferenceEquations.stdNormalCdf t := by
  have hna := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  unfold HM.DifferenceEquations.stdNormalCdf
  rw [cdf_eq_real, cdf_eq_real]
  have h1 : (gaussianReal 0 1).real (Set.Iic (-t)) = (gaussianReal 0 1).real (Set.Ici t) := by
    conv_lhs => rw [show gaussianReal (0 : ℝ) 1 = (gaussianReal 0 1).map (fun x => -x) by
      rw [gaussianReal_map_neg, neg_zero]]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x; simp
  have h2 : (gaussianReal 0 1).real (Set.Iio t) = (gaussianReal 0 1).real (Set.Iic t) :=
    measureReal_congr Iio_ae_eq_Iic
  rw [h1, ← h2, ← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]

/-! ### Tauchen matrices on symmetric grids -/

/-- A Tauchen chain on a grid symmetric about zero (`x_{n−1−j} = −x_j`) with a symmetric
distribution function (`F(−t) = 1 − F(t)`) is centro-symmetric:
`P(n − 1 − i, n − 1 − j) = P(i, j)`. -/
theorem tauchen_centrosymmetric (m : SargentStachurski.MarkovDynamics.Tauchen)
    (hF : ∀ t, m.F (-t) = 1 - m.F t) (hx : ∀ j, j ≤ m.n - 1 → m.x (m.n - 1 - j) = -m.x j)
    {i j : ℕ} (hi : i ≤ m.n - 1) (hj : j ≤ m.n - 1) :
    m.Pnat (m.n - 1 - i) (m.n - 1 - j) = m.Pnat i j := by
  have h2 := m.two_le_n
  have hxi := hx i hi
  by_cases hj0 : j = 0
  · subst hj0
    have h0 := hx 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at h0
    rw [Nat.sub_zero, m.Pnat_last, m.Pnat_zero, h0, hxi,
      show -m.x 0 - m.ρ * -m.x i - m.s / 2 = -(m.x 0 - m.ρ * m.x i + m.s / 2) by ring, hF]
    ring
  by_cases hjn : j = m.n - 1
  · subst hjn
    rw [Nat.sub_self, m.Pnat_zero, m.Pnat_last]
    have h0 : m.x 0 = -m.x (m.n - 1) := by
      have := hx (m.n - 1) le_rfl
      rw [Nat.sub_self] at this
      exact this
    rw [h0, hxi, show -m.x (m.n - 1) - m.ρ * -m.x i + m.s / 2
      = -(m.x (m.n - 1) - m.ρ * m.x i - m.s / 2) by ring, hF]
  · have hj0' : m.n - 1 - j ≠ 0 := by omega
    have hjn' : m.n - 1 - j ≠ m.n - 1 := by omega
    rw [m.Pnat_mid _ _ hj0' hjn', m.Pnat_mid _ _ hj0 hjn, hx j hj, hxi,
      show -m.x j - m.ρ * -m.x i + m.s / 2 = -(m.x j - m.ρ * m.x i - m.s / 2) by ring,
      show -m.x j - m.ρ * -m.x i - m.s / 2 = -(m.x j - m.ρ * m.x i + m.s / 2) by ring, hF, hF]
    ring

/-- HM, Algorithm 16.4.1 as used for (11.25): the book's Tauchen matrices are centro-symmetric,
`P(n − 1 − i, n − 1 − j) = P(i, j)`. -/
theorem hmTauchen_centrosymmetric {ρ σ lam : ℝ} {n : ℕ} {hn : 2 ≤ n} {hρ : |ρ| < 1}
    {hσ : 0 < σ} {hlam : 0 < lam} {i j : ℕ} (hi : i ≤ n - 1) (hj : j ≤ n - 1) :
    (HM.DifferenceEquations.hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat (n - 1 - i) (n - 1 - j)
      = (HM.DifferenceEquations.hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat i j := by
  have hgrid := (HM.DifferenceEquations.algorithm_16_4_1_grid (ρ := ρ) (σ := σ) (lam := lam)
    (n := n) (hn := hn) (hρ := hρ) (hσ := hσ) (hlam := hlam)).2.2
  refine tauchen_centrosymmetric _ (fun t => ?_) (fun j hj => ?_) hi hj
  · simp only [HM.DifferenceEquations.hmTauchen, neg_div]
    exact stdNormalCdf_neg _
  · have hnn : (HM.DifferenceEquations.hmTauchen ρ σ lam n hn hρ hσ hlam).n = n := rfl
    rw [hnn] at hj ⊢
    have := hgrid j hj
    linarith

/-- **HM, (11.25), p. 641 (correction).** In any five-state Tauchen matrix of Algorithm 16.4.1
the middle row has equal first and last entries; the printed row 3 `(0.0037, 0.1823, 0.6281,
0.1823, 0.0033)` is therefore not a Tauchen matrix (the computed entry is `0.0037` on both
sides). -/
theorem eq_11_25_printed_not_tauchen {ρ σ lam : ℝ} {hn : 2 ≤ 5} {hρ : |ρ| < 1} {hσ : 0 < σ}
    {hlam : 0 < lam} :
    ¬ ((HM.DifferenceEquations.hmTauchen ρ σ lam 5 hn hρ hσ hlam).Pnat 2 0 = 0.0037 ∧
      (HM.DifferenceEquations.hmTauchen ρ σ lam 5 hn hρ hσ hlam).Pnat 2 4 = 0.0033) := by
  rintro ⟨h1, h2⟩
  have := hmTauchen_centrosymmetric (ρ := ρ) (σ := σ) (lam := lam) (n := 5) (hn := hn) (hρ := hρ)
    (hσ := hσ) (hlam := hlam) (i := 2) (j := 0) (by norm_num) (by norm_num)
  norm_num at this
  rw [this, h1] at h2
  norm_num at h2

/-- **HM, p. 641 (correction).** The printed grid end points `±0.7576` equal
`±σ_ξ/√(1 − ρ²)` for Huggett's `ρ = 0.96`, `σ²_ξ = 0.045` (the unconditional standard deviation
of (11.24), (16.16)); they are not `±mσ_{y¹} = ±0.38` with `m = 1` as stated. -/
theorem p641_grid_halfwidth :
    0.7575 < HM.DifferenceEquations.sigmaY 0.96 (Real.sqrt 0.045) ∧
      HM.DifferenceEquations.sigmaY 0.96 (Real.sqrt 0.045) < 0.7577 ∧
      HM.DifferenceEquations.sigmaY 0.96 (Real.sqrt 0.045) ≠ 1 * 0.38 := by
  have h : HM.DifferenceEquations.sigmaY 0.96 (Real.sqrt 0.045) = Real.sqrt (0.045 / 0.0784) := by
    unfold HM.DifferenceEquations.sigmaY
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 0.0784)]
    norm_num
  rw [h]
  have h1 : 0.7575 < Real.sqrt (0.045 / 0.0784) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (0.045 / 0.0784) < 0.7577 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨h1, h2, ?_⟩
  intro h3
  linarith

/-! ### Gaussian sums: the log-normal process and Appendix A.13 -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **HM, p. 640: "the log efficiency of subsequent agents will continue to be normally
distributed".** If `ln θ₀ ~ N(m, v)`, `ln θ_{k+1} = ρ ln θ_k + ξ_k` with `ξ_k ~ N(0, s)` and
`ξ_k` independent of `ln θ_k`, then every `ln θ_k` is normal, with mean `ρ^k m`. -/
theorem p640_lognormal_preserved [IsProbabilityMeasure P] {X ξ : ℕ → Ω → ℝ} {ρ m : ℝ}
    {v s : ℝ≥0} (h0 : HasLaw (X 0) (gaussianReal m v) P)
    (hξ : ∀ k, HasLaw (ξ k) (gaussianReal 0 s) P) (hind : ∀ k, IndepFun (X k) (ξ k) P)
    (hX : ∀ k, X (k + 1) = fun ω => ρ * X k ω + ξ k ω) (k : ℕ) :
    ∃ w : ℝ≥0, HasLaw (X k) (gaussianReal (ρ ^ k * m) w) P := by
  induction k with
  | zero => exact ⟨v, by simpa using h0⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have hρX := gaussianReal_const_mul hw ρ
    have hI : IndepFun (fun ω => ρ * X k ω) (ξ k) P :=
      (hind k).comp (measurable_const_mul ρ) measurable_id
    refine ⟨NNReal.mk (ρ ^ 2) (sq_nonneg ρ) * w + s, ?_⟩
    rw [hX k]
    refine ⟨hρX.aemeasurable.add (hξ k).aemeasurable, ?_⟩
    have := gaussianReal_add_gaussianReal_of_indepFun hI hρX (hξ k)
    rw [add_zero] at this
    convert this using 2
    ring

/-- **HM, A.13, p. 720.** If the innovations `ε_j` are independent with `ε_j ~ N(0, v)`, then
`Σ_{j<k} c_jε_j ~ N(0, Σ_{j<k} c_j²v)`. -/
theorem gaussian_weighted_sum [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hind : iIndepFun ε P)
    (hmeas : ∀ j, Measurable (ε j)) {v : ℝ≥0} (hlaw : ∀ j, HasLaw (ε j) (gaussianReal 0 v) P)
    (c : ℕ → ℝ) (k : ℕ) :
    HasLaw (∑ j ∈ range k, fun ω => c j * ε j ω)
      (gaussianReal 0 (∑ j ∈ range k, (NNReal.mk (c j ^ 2) (sq_nonneg (c j)) * v))) P := by
  have hind' : iIndepFun (fun j ω => c j * ε j ω) P :=
    hind.comp (fun j x => c j * x) (fun j => measurable_const_mul (c j))
  have hmeas' : ∀ j, Measurable (fun ω => c j * ε j ω) := fun j => (hmeas j).const_mul (c j)
  induction k with
  | zero =>
    simp only [range_zero, sum_empty]
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_zero_var]
    exact Measure.map_const _ _ |>.trans (by simp; rfl)
  | succ k ih =>
    have hX := gaussianReal_const_mul (hlaw k) (c k)
    have hI := hind'.indepFun_finsetSum_of_notMem hmeas' (s := range k) (i := k) (by simp)
    rw [sum_range_succ, sum_range_succ]
    refine ⟨(ih.aemeasurable.add hX.aemeasurable), ?_⟩
    have hX' : HasLaw (fun ω => c k * ε k ω)
        (gaussianReal 0 (NNReal.mk (c k ^ 2) (sq_nonneg (c k)) * v)) P := by simpa using hX
    exact gaussianReal_add_gaussianReal_of_indepFun hI ih hX' |>.trans (by rw [add_zero])

/-- **HM, A.13, p. 720: point sampling.** Iterating `z_{t+1} = ρ_qz_t + ε_{t+1}` four times,
`z_{t+4} = ρ_q⁴z_t + ρ_q³ε_{t+1} + ρ_q²ε_{t+2} + ρ_qε_{t+3} + ε_{t+4}`: the annual process has
`ρ = ρ_q⁴` and innovation `ε_T = Σ_{j<4} ρ_q^{3−j}ε_{t+1+j}`. -/
theorem appendix_13_sampling {ρq : ℝ} {z ε : ℕ → ℝ} (hz : ∀ t, z (t + 1) = ρq * z t + ε (t + 1))
    (t : ℕ) :
    z (t + 4) = ρq ^ 4 * z t + ∑ j ∈ range 4, ρq ^ (3 - j) * ε (t + 1 + j) := by
  simp only [sum_range_succ, sum_range_zero]
  rw [show t + 4 = t + 3 + 1 by ring, hz, show t + 3 = t + 2 + 1 by ring, hz,
    show t + 2 = t + 1 + 1 by ring, hz, hz]
  norm_num
  ring

/-- **HM, A.13, p. 720: the annual innovation.** With independent `N(0, σ_q²)` quarterly
innovations, `ε_T = Σ_{j<4} ρ_q^{3−j}ε_j ~ N(0, (1 + ρ_q² + ρ_q⁴ + ρ_q⁶)σ_q²)`. -/
theorem appendix_13_law [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hind : iIndepFun ε P)
    (hmeas : ∀ j, Measurable (ε j)) {v : ℝ≥0} (hlaw : ∀ j, HasLaw (ε j) (gaussianReal 0 v) P)
    (ρq : ℝ) :
    ∃ w : ℝ≥0, (w : ℝ) = (1 + ρq ^ 2 + ρq ^ 4 + ρq ^ 6) * v ∧
      HasLaw (∑ j ∈ range 4, fun ω => ρq ^ (3 - j) * ε j ω) (gaussianReal 0 w) P := by
  refine ⟨_, ?_, gaussian_weighted_sum hind hmeas hlaw (fun j => ρq ^ (3 - j)) 4⟩
  simp only [sum_range_succ, sum_range_zero, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
  norm_num
  ring

/-- HM, A.13 and p. 690: for `(ρ_q, σ_q) = (0.95, 0.00763)`, `ρ = 0.95⁴ = 0.8145…` (printed
`0.814` and `0.815`) and `σ = √(1 + ρ_q² + ρ_q⁴ + ρ_q⁶)·σ_q ∈ (0.01417, 0.01418)` (printed
`0.0142`); for government spending `(0.87, 0.016)`: `0.87⁴ = 0.5729…` (`0.573`) and
`σ_G ∈ (0.02659, 0.0266)` (`0.0266`). -/
theorem appendix_13_values :
    (0.95 : ℝ) ^ 4 = 0.81450625 ∧
      0.01417 < Real.sqrt (1 + 0.95 ^ 2 + 0.95 ^ 4 + 0.95 ^ 6) * 0.00763 ∧
      Real.sqrt (1 + 0.95 ^ 2 + 0.95 ^ 4 + 0.95 ^ 6) * 0.00763 < 0.01418 ∧
      (0.87 : ℝ) ^ 4 = 0.57289761 ∧
      0.02659 < Real.sqrt (1 + 0.87 ^ 2 + 0.87 ^ 4 + 0.87 ^ 6) * 0.016 ∧
      Real.sqrt (1 + 0.87 ^ 2 + 0.87 ^ 4 + 0.87 ^ 6) * 0.016 < 0.0266 := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [← div_lt_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  · rw [← lt_div_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [← div_lt_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  · rw [← lt_div_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num

/-- HM, A.13, p. 720 (correction): the intermediate line `var(ε^q(1 + ρ_q + ρ_q² + ρ_q³))` is
not the variance of `ε_T`: `(1 + ρ + ρ² + ρ³)² ≠ 1 + ρ² + ρ⁴ + ρ⁶` at `ρ = 0.95` (the final
formula is right). -/
theorem appendix_13_intermediate_line_wrong :
    ((1 : ℝ) + 0.95 + 0.95 ^ 2 + 0.95 ^ 3) ^ 2 ≠ 1 + 0.95 ^ 2 + 0.95 ^ 4 + 0.95 ^ 6 := by
  norm_num

/-- HM, p. 690 (correction): the quarterly persistence is `0.95` (as in Example 11.3.1 and
A.13): `0.95⁴ = 0.8145`, while the printed `ρ_Z = 0.96` would give `0.96⁴ = 0.8493`, not the
printed annual `0.815`. -/
theorem p690_quarterly_rho : (0.96 : ℝ) ^ 4 = 0.84934656 ∧ (0.84934656 : ℝ) - 0.815 > 0.03 ∧
    |(0.95 : ℝ) ^ 4 - 0.815| < 0.001 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

/-- HM, footnote 71, p. 690: the quarterly population growth rate `1.00754^{1/4} − 1` lies in
`(0.1879%, 0.1880%)` (printed `0.1880%`), below the linear approximation `0.754%/4 = 0.1885%`
used in the text (Bernoulli's inequality). -/
theorem fn71_quarterly_growth :
    0.001879 < (1.00754 : ℝ) ^ ((1 : ℝ) / 4) - 1 ∧ (1.00754 : ℝ) ^ ((1 : ℝ) / 4) - 1 < 0.00188 ∧
      (1.00754 : ℝ) ^ ((1 : ℝ) / 4) - 1 ≤ 0.00754 / 4 := by
  set x := (1.00754 : ℝ) ^ ((1 : ℝ) / 4) with hxdef
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
  have hx4 : x ^ 4 = 1.00754 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlow : (1.001879 : ℝ) < x := by
    by_contra h
    push Not at h
    have : x ^ 4 ≤ 1.001879 ^ 4 := pow_le_pow_left₀ hx0 h 4
    rw [hx4] at this
    norm_num at this
  have hup : x < 1.00188 := by
    by_contra h
    push Not at h
    have : (1.00188 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    rw [hx4] at this
    norm_num at this
  refine ⟨by linarith, by linarith, ?_⟩
  have := rpow_one_add_le_one_add_mul_self (s := 0.00754) (by norm_num)
    (p := 1 / 4) (by norm_num) (by norm_num)
  rw [hxdef]
  norm_num at this ⊢
  linarith

/-! ### The two-state chains (11.57)–(11.59) -/

/-- HM, (11.58), p. 697: the symmetric technology chain `[2/3, 1/3; 1/3, 2/3]` has stationary
distribution `(1/2, 1/2)` (Chapter 16's `twoState_stationary`). -/
theorem eq_11_58_stationary :
    Matrix.vecMul ![(1 : ℝ) / 2, 1 / 2] (HM.DifferenceEquations.twoState (1 / 3) (1 / 3))
      = ![1 / 2, 1 / 2] := by
  have := HM.DifferenceEquations.twoState_stationary (a := (1 : ℝ) / 3) (b := 1 / 3) (by norm_num)
  norm_num at this ⊢
  exact this

/-- HM, p. 697: "the mean `Z̄` is equal to one" for `(Z_b, Z_g) = (0.98, 1.02)` under the
stationary distribution `(1/2, 1/2)`. -/
theorem eq_11_58_mean : (1 / 2 : ℝ) * 0.98 + 1 / 2 * 1.02 = 1 := by norm_num

/-- The expected duration of a spell of a state that persists with probability `p ∈ [0, 1)`:
`Σ_{k≥0} (k + 1)p^k(1 − p) = 1/(1 − p)`. -/
theorem markov_expected_duration {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * p ^ k * (1 - p)) (1 / (1 - p)) := by
  have hn : ‖p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hp0]; exact hp1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_geometric_of_lt_one hp0 hp1
  have h3 := (h1.add h2).mul_right (1 - p)
  have hne : (1 - p) ≠ 0 := by linarith
  convert h3 using 1
  · funext k; ring
  · field_simp; ring

/-- **HM, p. 697: "the average duration of one cycle is equal to 6 years"** under (11.58): each
state lasts `1/(1 − 2/3) = 3` years on average, a boom and a recession six. -/
theorem eq_11_58_cycle :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * (2 / 3) ^ k * (1 - 2 / 3)) 3 ∧ (3 : ℝ) + 3 = 6 := by
  refine ⟨?_, by norm_num⟩
  have := markov_expected_duration (p := 2 / 3) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

/-- **HM, (11.59), p. 698, and p. 708.** For the productivity chain `[0.98, 0.02; 0.02, 0.98]`,
if newborns are split equally between `θ₁` and `θ₂`, every cohort is split equally at every age
(the shares are stationary), as the text's distribution approach guarantees. -/
theorem eq_11_59_halves (s : ℕ) :
    Matrix.vecMul ![(1 : ℝ) / 2, 1 / 2] (HM.DifferenceEquations.twoState 0.02 0.02 ^ s)
      = ![1 / 2, 1 / 2] := by
  have h := HM.DifferenceEquations.twoState_stationary (a := (0.02 : ℝ)) (b := 0.02) (by norm_num)
  have h' : Matrix.vecMul ![(1 : ℝ) / 2, 1 / 2] (HM.DifferenceEquations.twoState 0.02 0.02)
      = ![1 / 2, 1 / 2] := by
    norm_num at h ⊢; exact h
  exact HM.DifferenceEquations.vecMul_pow_of_stationary _ _ h' s

/-- HM, pp. 697–698 and p. 711: the permanent and idiosyncratic components average one,
`(0.57 + 1.43)/2 = (0.727 + 1.273)/2 = 1`, and the least productive newborn has
`e₁θ₁ȳ¹ = 0.727 · 0.57 · 0.596 ≈ 0.247`. -/
theorem p711_lowest_productivity :
    ((0.57 : ℝ) + 1.43) / 2 = 1 ∧ ((0.727 : ℝ) + 1.273) / 2 = 1 ∧
      |(0.727 : ℝ) * 0.57 * 0.596 - 0.247| < 0.0001 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

end HM.OLGUncertainty

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Age shares, the distribution on a grid, bequests and aggregation

Heer and Maußner (HM), §11.2.1, equilibrium items 1–11, (11.15)–(11.23), pp. 636–638; §11.2.2,
(11.27)–(11.31), (11.37) and Steps 5–6, pp. 644–654; §11.3.4, the distribution step, pp. 701–702
and 706–707.

* Age shares: (11.27) and (11.28) are Chapter 10's `ageShare_sum` and `ageShare_recursion`
  (`eq_11_27`, `eq_11_28`); (11.28) follows from (11.29)–(11.30) (`eq_11_28_derivation`, via
  `eq_10_18`).
* The distribution step: `cohortNext` moves the measure of age `s` to age `s + 1` with survival
  `φ^s/(1 + n)`, the Markov chain `Prob(θ′|θ)` and lottery weights `w(ã′, ·)` on the grid
  (the "SET" pseudocode of p. 702). It scales total mass by `φ^s/(1 + n)`
  (`cohortNext_mass`) and, for any policy, preserves the mean of next-period assets exactly
  when the lottery is mean-preserving (`lottery_mean_exact`). The two-point lottery of p. 653 is
  a probability with mean `ã′` (`linLottery_sum`, `linLottery_mean`, `linLottery_nonneg`); an
  instance of the hypotheses is `lottery_instance`. So the remark on p. 702 that the mean is
  exact "only if `k̃′` were a linear function of `k̃`" does not concern the lottery step (it can
  only refer to approximating a continuous distribution by grid masses).
* Newborns (item 11, p. 638, and p. 652): mass `µ¹` at zero wealth (`newborn_mass`); the
  numbers of p. 653 (`p653_example`).
* Bequests (11.21): from Appendix A.10 (Chapter 10's `appendix_10_bequests`) accidental bequests
  in the distribution form are `B̃eq/(1 + g_A) = Σ_{s=1}^{T} Σ (1 − φ^s)ã′f` (`eq_11_21`), summing
  from age 1. The printed sum from `s = 2` omits the bequests of the youngest cohort
  (`eq_11_21_printed_misses_age_one`), which are positive at the book's own numbers
  (`p653_age_one_bequest_pos`) (correction).
* Aggregation: (11.37) `K̃ = Ω̃ − B̃`, and the steady-state form of (11.22) used on p. 654
  (`eq_11_22_steady_state`).
-/

namespace HM.OLGUncertainty

open Finset HM.OLGPerfectForesight

/-! ### Age shares -/

/-- HM, (11.27), p. 644: the normalised cohort shares sum to one (Chapter 10's
`ageShare_sum`). -/
theorem eq_11_27 {φ : ℕ → ℝ} {n : ℝ} {T : ℕ} (hφ : ∀ s, 0 < φ s) (hn : 0 < 1 + n) (hT : 0 < T) :
    ∑ s ∈ range T, ageShare φ n T s = 1 :=
  ageShare_sum hφ hn hT

/-- HM, (11.28), p. 645: `µ^{s+1} = φ^sµ^s/(1 + n)` (Chapter 10's `ageShare_recursion`). -/
theorem eq_11_28 (φ : ℕ → ℝ) (n : ℝ) (T s : ℕ) :
    ageShare φ n T (s + 1) = φ (s + 1) * ageShare φ n T s / (1 + n) :=
  ageShare_recursion φ n T s

/-- HM, (11.28)–(11.30), p. 645: from `N^s_t = φ^{s−1}N^{s−1}_{t−1}` (11.30) and
`N_t = (1 + n)N_{t−1}`, the shares satisfy `µ^s_t = φ^{s−1}µ^{s−1}_{t−1}/(1 + n)`. -/
theorem eq_11_28_derivation {Ns Ns1 N N1 φ n : ℝ} (hN1 : N1 ≠ 0) (hn : 1 + n ≠ 0)
    (h30 : Ns = φ * Ns1) (hpop : N = (1 + n) * N1) : Ns / N = φ * (Ns1 / N1) / (1 + n) :=
  eq_10_18 hN1 hn h30 hpop

/-! ### The distribution step with lotteries -/

variable {E Θ G : Type*} [Fintype E] [Fintype Θ] [Fintype G]

/-- HM, p. 653 and the "SET" pseudocode of p. 702: the measure at age `s + 1` from the measure
`f` at age `s`: `f′(e, θ′, i) = φ^s/(1 + n) Σ_{θ,j} Prob(θ′|θ)f(e, θ, j)w(ã′(e, θ, j), i)`, where
`w(ã′, i)` is the lottery weight that next-period wealth `ã′` puts on grid point `i`. -/
noncomputable def cohortNext (φ n : ℝ) (Pθ : Θ → Θ → ℝ) (pol : E → Θ → G → ℝ) (w : ℝ → G → ℝ)
    (f : E → Θ → G → ℝ) : E → Θ → G → ℝ :=
  fun e θ' i => φ / (1 + n) * ∑ θ, ∑ j, Pθ θ θ' * f e θ j * w (pol e θ j) i

/-- Reordering the four sums of the distribution step. -/
theorem cohort_sum_swap {X : Θ → G → Θ → G → ℝ} :
    ∑ θ', ∑ i, ∑ θ, ∑ j, X θ' i θ j = ∑ θ, ∑ j, ∑ θ', ∑ i, X θ' i θ j := by
  calc ∑ θ', ∑ i, ∑ θ, ∑ j, X θ' i θ j = ∑ θ', ∑ θ, ∑ i, ∑ j, X θ' i θ j :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ θ, ∑ θ', ∑ i, ∑ j, X θ' i θ j := sum_comm
    _ = ∑ θ, ∑ θ', ∑ j, ∑ i, X θ' i θ j :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ θ, ∑ j, ∑ θ', ∑ i, X θ' i θ j := sum_congr rfl fun _ _ => sum_comm

/-- HM, pp. 653 and 702: the step multiplies the total mass by `φ^s/(1 + n)` (rows of the
transition matrix and lottery weights sum to one). -/
theorem cohortNext_mass {φ n : ℝ} {Pθ : Θ → Θ → ℝ} {pol : E → Θ → G → ℝ} {w : ℝ → G → ℝ}
    (hP : ∀ θ, ∑ θ', Pθ θ θ' = 1) (hw : ∀ x, ∑ i, w x i = 1) (f : E → Θ → G → ℝ) :
    ∑ e, ∑ θ', ∑ i, cohortNext φ n Pθ pol w f e θ' i = φ / (1 + n) * ∑ e, ∑ θ, ∑ j, f e θ j := by
  simp only [cohortNext, ← mul_sum]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [cohort_sum_swap (X := fun θ' i θ j => Pθ θ θ' * f e θ j * w (pol e θ j) i)]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun j _ => ?_
  simp only [← mul_sum, ← sum_mul, hw, mul_one, hP, one_mul]

/-- **HM, p. 702 (the lottery is exact for the mean).** If the lottery weights reproduce the
mean, `Σ_i w(x, i)a_i = x`, the next-period distribution has mean assets
`Σ a_i f′ = φ^s/(1 + n) Σ f(e, θ, j)ã′(e, θ, j)` for any policy `ã′`, linear or not. -/
theorem lottery_mean_exact {φ n : ℝ} {Pθ : Θ → Θ → ℝ} {pol : E → Θ → G → ℝ} {w : ℝ → G → ℝ}
    {grid : G → ℝ} (hP : ∀ θ, ∑ θ', Pθ θ θ' = 1) (hwm : ∀ x, ∑ i, w x i * grid i = x)
    (f : E → Θ → G → ℝ) :
    ∑ e, ∑ θ', ∑ i, grid i * cohortNext φ n Pθ pol w f e θ' i
      = φ / (1 + n) * ∑ e, ∑ θ, ∑ j, f e θ j * pol e θ j := by
  simp only [cohortNext, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [cohort_sum_swap (X := fun θ' i θ j => grid i * (φ / (1 + n) *
    (Pθ θ θ' * f e θ j * w (pol e θ j) i)))]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun j _ => ?_
  have h1 : ∀ θ', ∑ i, grid i * (φ / (1 + n) * (Pθ θ θ' * f e θ j * w (pol e θ j) i))
      = φ / (1 + n) * (Pθ θ θ' * f e θ j) * ∑ i, w (pol e θ j) i * grid i := by
    intro θ'
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [h1, hwm]
  have h2 : ∑ θ', φ / (1 + n) * (Pθ θ θ' * f e θ j) * pol e θ j
      = φ / (1 + n) * f e θ j * pol e θ j * ∑ θ', Pθ θ θ' := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [h2, hP]
  ring

/-- HM, p. 653: the two-point lottery between adjacent grid points `a_k < a_{k+1}` puts
`(a_{k+1} − ã′)/(a_{k+1} − a_k)` on `a_k` and `(ã′ − a_k)/(a_{k+1} − a_k)` on `a_{k+1}`. -/
noncomputable def linLottery (ak ak1 x : ℝ) : ℝ × ℝ :=
  ((ak1 - x) / (ak1 - ak), (x - ak) / (ak1 - ak))

/-- The two weights sum to one. -/
theorem linLottery_sum {ak ak1 : ℝ} (h : ak < ak1) (x : ℝ) :
    (linLottery ak ak1 x).1 + (linLottery ak ak1 x).2 = 1 := by
  have : ak1 - ak ≠ 0 := by linarith
  simp only [linLottery]
  field_simp
  ring

/-- The lottery has mean `ã′`. -/
theorem linLottery_mean {ak ak1 : ℝ} (h : ak < ak1) (x : ℝ) :
    (linLottery ak ak1 x).1 * ak + (linLottery ak ak1 x).2 * ak1 = x := by
  have : ak1 - ak ≠ 0 := by linarith
  simp only [linLottery]
  field_simp
  ring

/-- For `ã′ ∈ [a_k, a_{k+1}]` the weights are probabilities. -/
theorem linLottery_nonneg {ak ak1 x : ℝ} (h : ak < ak1) (hx : x ∈ Set.Icc ak ak1) :
    0 ≤ (linLottery ak ak1 x).1 ∧ 0 ≤ (linLottery ak ak1 x).2 := by
  simp only [linLottery]
  exact ⟨div_nonneg (by linarith [hx.2]) (by linarith),
    div_nonneg (by linarith [hx.1]) (by linarith)⟩

/-- An instance of the lottery hypotheses: on the grid `{0, 1}` the weights `(1 − x, x)` sum to
one and have mean `x` (they are the two-point lottery `linLottery 0 1 x`). -/
theorem lottery_instance (x : ℝ) :
    ∑ i : Fin 2, ![1 - x, x] i = 1 ∧ ∑ i : Fin 2, ![1 - x, x] i * ![(0 : ℝ), 1] i = x ∧
      linLottery 0 1 x = (1 - x, x) := by
  refine ⟨by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two], ?_⟩
  simp [linLottery]

/-- HM, item 11, p. 638, and p. 652: newborns have measure `µ¹ν(θ)π(e)` at zero wealth and none
elsewhere; their total mass is `µ¹` when `Σν = Σπ = 1`. -/
theorem newborn_mass [DecidableEq G] {mu1 : ℝ} {ν : Θ → ℝ} {π : E → ℝ} (g0 : G)
    (hν : ∑ θ, ν θ = 1) (hπ : ∑ e, π e = 1) :
    ∑ e, ∑ θ, ∑ i, (if i = g0 then mu1 * ν θ * π e else 0) = mu1 := by
  simp only [sum_ite_eq', mem_univ, ite_true]
  have h : ∀ e θ, mu1 * ν θ * π e = π e * (mu1 * ν θ) := fun _ _ => by ring
  simp only [h, ← mul_sum, hν, mul_one, ← sum_mul, hπ, one_mul]

/-- HM, pp. 652–653: the worked example: the low-skilled newborn with `θ₄` has measure
`µ¹ν(θ₄)/2 = 0.02118 · 0.2010/2 ≈ 0.00213`; next period's measure is
`0.002129 · φ¹/(1 + n) = 0.002129 · 0.9992/1.00754 ≈ 0.002111`, and `1/(1 + n) ≈ 0.9925`. -/
theorem p653_example :
    0.002128 < (0.02118 : ℝ) * 0.2010 / 2 ∧ (0.02118 : ℝ) * 0.2010 / 2 < 0.00213 ∧
      0.002111 < (0.002129 : ℝ) * 0.9992 / 1.00754 ∧
      (0.002129 : ℝ) * 0.9992 / 1.00754 < 0.0021115 ∧
      0.99251 < (1 : ℝ) / 1.00754 ∧ (1 : ℝ) / 1.00754 < 0.99253 := by
  norm_num

/-! ### Accidental bequests (11.21) -/

variable {X : Type*} [Fintype X]

/-- **HM, (11.21), p. 637, corrected.** Appendix A.10 (Chapter 10's `appendix_10_bequests`,
derived from the budgets, the government budget and the goods market) gives
`B̃eq = (1 + g_A)Σ_{s=1}^{T} µ^s(1 − φ^s)(k̃′^s + b̃′^s)`. If the age-`s` holdings aggregate the
distribution, `µ^s(k̃′^s + b̃′^s) = Σ_x ã′(s, x)f(s, x)`, then
`B̃eq/(1 + g_A) = Σ_{s=1}^{T} Σ_x (1 − φ^s)ã′(s, x)f(s, x)`, summing from age one. -/
theorem eq_11_21 {T : ℕ} {g Beq : ℝ} (hg : 1 + g ≠ 0) {μ φ kn bn : ℕ → ℝ} {f apol : ℕ → X → ℝ}
    (hA10 : Beq = (1 + g) * ∑ s ∈ range T, μ (s + 1) * (1 - φ (s + 1)) * (kn (s + 1) + bn (s + 1)))
    (hagg : ∀ s, μ s * (kn s + bn s) = ∑ x, apol s x * f s x) :
    Beq / (1 + g) = ∑ s ∈ range T, ∑ x, (1 - φ (s + 1)) * apol (s + 1) x * f (s + 1) x := by
  rw [hA10, mul_div_cancel_left₀ _ hg]
  refine sum_congr rfl fun s _ => ?_
  rw [show μ (s + 1) * (1 - φ (s + 1)) * (kn (s + 1) + bn (s + 1))
      = (1 - φ (s + 1)) * (μ (s + 1) * (kn (s + 1) + bn (s + 1))) by ring, hagg, mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- HM, (11.21), p. 637 (correction): the printed sum starts at `s = 2`; it falls short of the
correct sum by the bequests of the youngest cohort, `(1 − φ¹)Σ_x ã′(1, x)f(1, x)`. -/
theorem eq_11_21_printed_misses_age_one {T : ℕ} (hT : 1 ≤ T) {φ : ℕ → ℝ} {f apol : ℕ → X → ℝ} :
    ∑ s ∈ range T, ∑ x, (1 - φ (s + 1)) * apol (s + 1) x * f (s + 1) x
      = ∑ x, (1 - φ 1) * apol 1 x * f 1 x
        + ∑ s ∈ Ico 1 T, ∑ x, (1 - φ (s + 1)) * apol (s + 1) x * f (s + 1) x := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]

/-- HM, pp. 652–653 (the omitted term is positive at the book's numbers): the age-1 household
with measure `0.002129` saves `ã′ = 0.008365` and survives with `φ¹ = 0.9992`, contributing
`(1 − 0.9992) · 0.008365 · 0.002129 > 0` to bequests. -/
theorem p653_age_one_bequest_pos : 0 < (1 - (0.9992 : ℝ)) * 0.008365 * 0.002129 := by norm_num

/-! ### Aggregation -/

/-- HM, (11.20) and (11.37), p. 654: capital-market clearing `Ω̃ = B̃ + K̃` gives `K̃ = Ω̃ − B̃`. -/
theorem eq_11_37 {Om B K : ℝ} (h : Om = B + K) : K = Om - B := by linarith

/-- HM, (11.22) and p. 654: in the stationary equilibrium (`K̃′ = K̃`), goods-market clearing
reads `Ỹ = C̃ + G̃ + [(1 + n)(1 + g_A) − (1 − δ)]K̃`; by Walras' law it is implied by the other
conditions (Chapter 10's `appendix_10_aggregate_identity`). -/
theorem eq_11_22_steady_state {Y C Gv K K' n g δ : ℝ} (hK : K' = K)
    (h22 : Y = C + Gv + (1 + g) * (1 + n) * K' - (1 - δ) * K) :
    Y = C + Gv + ((1 + n) * (1 + g) - (1 - δ)) * K := by
  rw [h22, hK]; ring

/-- HM, Algorithm 11.2.1, Step 7, pp. 654–655: the damped update `x ↦ 0.2F(x) + 0.8x` of the
aggregates has exactly the fixed points of `F` (the book claims no convergence). -/
theorem algorithm_11_2_1_damped_fixed_iff {F : ℝ → ℝ} {x : ℝ} :
    0.2 * F x + 0.8 * x = x ↔ F x = x := by
  constructor <;> intro h <;> linarith

/-- HM, p. 656: `B̃ = Ω̃ − K̃ = 1.824 − 1.486 = 0.338`, capital is `81.5%` of wealth, and the
demand shares `51.3% + 18.0% + 30.7%` add to one (p. 657). -/
theorem p656_aggregates :
    (1.824 : ℝ) - 1.486 = 0.338 ∧ |(1.486 : ℝ) / 1.824 - 0.815| < 0.001 ∧
      (0.513 : ℝ) + 0.180 + 0.307 = 1 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [abs_lt]; constructor <;> norm_num

end HM.OLGUncertainty

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Krusell–Smith algorithm for the OLG model (§11.3.4)

Heer and Maußner (HM), §11.3.4, Algorithm 11.3.1, (11.55)–(11.65), pp. 693–708.

* **Aggregate state** (footnotes 77 and 86): with employment given by `L̃ = g_L(Z, K̃)` and
  pensions tied to the steady-state hours `l̄`, factor prices and pensions are functions of
  `(Z, K̃)` (`ksPrices`, `ks_olg_state_sufficient`).
* **Laws of motion** (11.63)–(11.65): the regime-dummy specification
  `y = ω₀ + ω₁x + ω₂1_{Z=Z_b} + ω₃1_{Z=Z_b}x` is the pair of regime-wise linear laws with
  intercepts `ω₀, ω₀ + ω₂` and slopes `ω₁, ω₁ + ω₃` (`lawDummy_good`, `lawDummy_bad`,
  `lawDummy_of_regimes`).
* **Algorithm 11.3.1 as a map** (Steps 3–6): for a FIXED simulated shock path `Z_t` and sample
  `[T₀, T)`, `ksOLGUpdate` regresses (by OLS within each regime, Miao's `bw_olsIntercept`,
  `bw_olsSlope`) `ln K̃_{t+1}` and `ln L̃_t` on `ln K̃_t` and `T̃r_t` on `K̃_t` on the paths
  simulated under the current coefficients, and returns the coefficients in dummy form.
  The book's equilibrium is a fixed point of this update (`ksOLGEquilibrium`). The damped
  update of Step 6 (weight `λ = 0.3`) has the same fixed points (`ksOLG_damped_fixed_iff`), and
  if the simulated paths obey the perceived laws exactly (with variation of `ln K̃_t` in each
  regime) the coefficients are a fixed point (`ksOLG_fixed_point_of_exact`, via Miao's
  `bw_ols_exact`).
* **Correction, ω_K (p. 705)**: read in the order of (11.63), the printed
  `ω_K = (0.0412, 0.0175, 0.9251, −0.0070)` maps every `K̃ ∈ [1.456, 2.184]` in good times to
  `K̃′ < 1.456`, contradicting the stated range of the simulation
  (`p705_omegaK_printed_inconsistent`); with the second and third entries swapped both regime
  fixed points lie in the range (`p705_omegaK_swapped_consistent`).
* **The Euler residual (11.60)**: the residual vanishes at the Euler equation (11.36) only if
  next period's consumption `c′` is read as `(1 + g_A)c̃′` (`eq_11_60_iff`, by homogeneity of
  `u_c`); with detrended `c̃′`, as the surrounding text suggests, it omits the factor
  `(1 + g_A)^{γ(1−η)−1}` (`eq_11_60_detrended_reading_counterexample`).
* **The corner test on p. 700 (correction)**: the text sets `k̃′ = 0` "if `rf(z̃) < 0`" at
  `k̃′ = 0`. With `rf = u_c − βφ^sE[u′_c](1 + (1 − τ^k)r)` the objective has slope proportional to
  `−rf` in `k̃′`, so `rf(0) < 0` means saving pays and `k̃′ = 0` is NOT optimal
  (`p700_negative_residual_not_corner`, with a concrete instance
  `p700_corner_test_counterexample`); the correct test is `rf(0) ≥ 0`, sufficient for a concave
  objective (`p700_corner_test_corrected`).
* `p706_grid_count` (correction): `70 · 2 · 2 · 50 · 2 · 7 = 196,000`, not `28,000`.
-/

namespace HM.OLGUncertainty

open Finset Filter Topology HM.OLGPerfectForesight Miao.IncompleteMarkets

/-! ### Prices as functions of the aggregate state -/

/-- HM, (11.44) and §11.3.4, items 2 and 4: wage, interest rate and pension at aggregate state
`(Z, K̃)` with employment `L̃ = g_L(Z, K̃)`: `w = (1 − α)ZK̃^αL̃^{−α}`,
`r = αZK̃^{α−1}L̃^{1−α} − δ`,
`p̃en = repl·(1 − τ^l − τ^p)wl̄` with the steady-state hours `l̄` (case 1). -/
noncomputable def ksPrices {Z : Type*} (zval : Z → ℝ) (α δ repl τ lbar : ℝ) (gL : Z → ℝ → ℝ)
    (z : Z) (K : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - α) * zval z * K ^ α * gL z K ^ (-α),
    α * zval z * K ^ (α - 1) * gL z K ^ (1 - α) - δ,
    repl * (1 - τ) * ((1 - α) * zval z * K ^ α * gL z K ^ (-α)) * lbar)

/-- **HM, footnotes 77 and 86, pp. 696 and 704.** Since employment is a function of `(Z, K̃)`
and pensions use the fixed steady-state hours `l̄`, two dates with the same `(Z_t, K̃_t)` have
the same wage, interest rate and pension: `(Z, K̃)` is a sufficient aggregate state for the
household. -/
theorem ks_olg_state_sufficient {Z : Type*} (zval : Z → ℝ) (α δ repl τ lbar : ℝ)
    (gL : Z → ℝ → ℝ) {zs : ℕ → Z} {K : ℕ → ℝ} {t t' : ℕ} (hz : zs t = zs t') (hK : K t = K t') :
    ksPrices zval α δ repl τ lbar gL (zs t) (K t)
      = ksPrices zval α δ repl τ lbar gL (zs t') (K t') := by
  rw [hz, hK]

/-! ### Laws of motion with regime dummies (11.63)–(11.65) -/

/-- HM, (11.63)–(11.65), p. 704: `y = ω₀ + ω₁x + ω₂1_{Z=Z_b} + ω₃1_{Z=Z_b}x` (with
`x = ln K̃_t`, `y = ln K̃_{t+1}` or `ln L̃_t`, and `x = K̃_t`, `y = T̃r_t` for transfers). -/
def lawDummy (ω : Fin 4 → ℝ) (bad : Prop) [Decidable bad] (x : ℝ) : ℝ :=
  ω 0 + ω 1 * x + (if bad then ω 2 + ω 3 * x else 0)

/-- In good times the law has intercept `ω₀` and slope `ω₁`. -/
theorem lawDummy_good (ω : Fin 4 → ℝ) (x : ℝ) : lawDummy ω False x = ω 0 + ω 1 * x := by
  simp [lawDummy]

/-- In bad times the law has intercept `ω₀ + ω₂` and slope `ω₁ + ω₃`. -/
theorem lawDummy_bad (ω : Fin 4 → ℝ) (x : ℝ) :
    lawDummy ω True x = (ω 0 + ω 2) + (ω 1 + ω 3) * x := by
  simp [lawDummy]; ring

/-- The dummy coefficients of the regime laws `(b₀^g, b₁^g)` and `(b₀^b, b₁^b)`. -/
def toDummy (b0g b1g b0b b1b : ℝ) : Fin 4 → ℝ := ![b0g, b1g, b0b - b0g, b1b - b1g]

/-- The regime-wise laws are the dummy law with `toDummy` coefficients. -/
theorem lawDummy_of_regimes (b0g b1g b0b b1b x : ℝ) :
    lawDummy (toDummy b0g b1g b0b b1b) False x = b0g + b1g * x ∧
      lawDummy (toDummy b0g b1g b0b b1b) True x = b0b + b1b * x := by
  refine ⟨by simp [lawDummy, toDummy], by simp [lawDummy, toDummy]; ring⟩

/-- `toDummy` recovers dummy coefficients from their regime laws. -/
theorem toDummy_regimes (ω : Fin 4 → ℝ) : toDummy (ω 0) (ω 1) (ω 0 + ω 2) (ω 1 + ω 3) = ω := by
  ext i
  fin_cases i <;> simp [toDummy]

/-! ### Algorithm 11.3.1 as a fixed-point problem for a fixed shock path -/

variable {Z : Type*} [DecidableEq Z]

/-- The coefficients of the three laws `(ω_K, ω_L, ω_Tr)`. -/
abbrev KSCoeffs := (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ)

/-- The periods of the sample `[T₀, T)` in the bad (`b = true`) or good regime. -/
noncomputable def ksRegimeSample (zs : ℕ → Z) (zb : Z) (T0 T : ℕ) (b : Bool) : Finset ℕ :=
  (Finset.Ico T0 T).filter fun t => (zs t = zb) = (b = true)

/-- Regress `y` on `x` within each regime and return dummy coefficients (Step 5). -/
noncomputable def ksRegimeOLS (zs : ℕ → Z) (zb : Z) (T0 T : ℕ) (x y : ℕ → ℝ) : Fin 4 → ℝ :=
  toDummy (bw_olsIntercept (ksRegimeSample zs zb T0 T false) x y)
    (bw_olsSlope (ksRegimeSample zs zb T0 T false) x y)
    (bw_olsIntercept (ksRegimeSample zs zb T0 T true) x y)
    (bw_olsSlope (ksRegimeSample zs zb T0 T true) x y)

/-- **HM, Algorithm 11.3.1, Steps 3–5, pp. 698–708, for a fixed shock path `Z_t`.** `sim ω`
returns the paths `(K̃_t, L̃_t, T̃r_t)` obtained by solving the household problem under the laws
`ω` (Step 3) and simulating the distribution (Step 4); the update regresses (Step 5)
`ln K̃_{t+1}` and `ln L̃_t` on `ln K̃_t`, and `T̃r_t` on `K̃_t`, within each regime. -/
noncomputable def ksOLGUpdate (sim : KSCoeffs → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (zs : ℕ → Z)
    (zb : Z) (T0 T : ℕ) (ω : KSCoeffs) : KSCoeffs :=
  (ksRegimeOLS zs zb T0 T (fun t => Real.log ((sim ω).1 t)) (fun t => Real.log ((sim ω).1 (t + 1))),
    ksRegimeOLS zs zb T0 T (fun t => Real.log ((sim ω).1 t)) (fun t => Real.log ((sim ω).2.1 t)),
    ksRegimeOLS zs zb T0 T (fun t => (sim ω).1 t) (fun t => (sim ω).2.2 t))

/-- **HM, Algorithm 11.3.1, Step 6: the equilibrium for the fixed shock path** is a fixed point
of the update: the perceived laws reproduce themselves in the simulated data. -/
def ksOLGEquilibrium (sim : KSCoeffs → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (zs : ℕ → Z) (zb : Z)
    (T0 T : ℕ) (ω : KSCoeffs) : Prop :=
  ksOLGUpdate sim zs zb T0 T ω = ω

/-- HM, p. 708: "We update the coefficients by 30% in each outer loop": `ω ↦ ω + λ(U(ω) − ω)`. -/
noncomputable def ksOLGDamped (lam : ℝ) (sim : KSCoeffs → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ))
    (zs : ℕ → Z) (zb : Z) (T0 T : ℕ) (ω : KSCoeffs) : KSCoeffs :=
  ω + lam • (ksOLGUpdate sim zs zb T0 T ω - ω)

/-- HM, p. 708: for `λ ≠ 0` (the book uses `λ = 0.3`) the damped update has exactly the fixed
points of the update, i.e. the equilibria. -/
theorem ksOLG_damped_fixed_iff {lam : ℝ} (hlam : lam ≠ 0)
    (sim : KSCoeffs → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (zs : ℕ → Z) (zb : Z) (T0 T : ℕ)
    (ω : KSCoeffs) :
    ksOLGDamped lam sim zs zb T0 T ω = ω ↔ ksOLGEquilibrium sim zs zb T0 T ω := by
  unfold ksOLGDamped ksOLGEquilibrium
  constructor
  · intro h
    have h1 : lam • (ksOLGUpdate sim zs zb T0 T ω - ω) = 0 := by
      have := congrArg (fun v => v - ω) h
      simpa using this
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hlam
    · exact sub_eq_zero.1 h2
  · intro h
    rw [h, sub_self, smul_zero, add_zero]

/-- Regime-wise OLS returns the regime coefficients of an exact dummy law. -/
theorem ksRegimeOLS_exact {zs : ℕ → Z} {zb : Z} {T0 T : ℕ} {x y : ℕ → ℝ} {ω : Fin 4 → ℝ}
    (hlaw : ∀ t, T0 ≤ t → t < T → y t = lawDummy ω (zs t = zb) (x t))
    (hvar : ∀ b, ∑ t ∈ ksRegimeSample zs zb T0 T b,
      (x t - bw_mean (ksRegimeSample zs zb T0 T b) x) ^ 2 ≠ 0) :
    ksRegimeOLS zs zb T0 T x y = ω := by
  have hg : ∀ t ∈ ksRegimeSample zs zb T0 T false, y t = ω 0 + ω 1 * x t := by
    intro t ht
    simp only [ksRegimeSample, Finset.mem_filter, Finset.mem_Ico] at ht
    rw [hlaw t ht.1.1 ht.1.2]
    have : ¬ zs t = zb := by simpa using ht.2
    simp [lawDummy, this]
  have hb : ∀ t ∈ ksRegimeSample zs zb T0 T true, y t = (ω 0 + ω 2) + (ω 1 + ω 3) * x t := by
    intro t ht
    simp only [ksRegimeSample, Finset.mem_filter, Finset.mem_Ico] at ht
    rw [hlaw t ht.1.1 ht.1.2]
    have : zs t = zb := by simpa using ht.2
    simp [lawDummy, this]; ring
  obtain ⟨hg1, hg0⟩ := bw_ols_exact hg (hvar false)
  obtain ⟨hb1, hb0⟩ := bw_ols_exact hb (hvar true)
  unfold ksRegimeOLS
  rw [hg1, hg0, hb1, hb0, toDummy_regimes]

/-- **HM, pp. 705–708: exact laws give an equilibrium.** If the paths simulated under `ω`
obey the perceived laws (11.63)–(11.65) exactly on the sample and `ln K̃_t` (respectively
`K̃_t`) varies within each regime, then `ω` is a fixed point of the update. -/
theorem ksOLG_fixed_point_of_exact {sim : KSCoeffs → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)}
    {zs : ℕ → Z} {zb : Z} {T0 T : ℕ} {ω : KSCoeffs}
    (hK : ∀ t, T0 ≤ t → t < T →
      Real.log ((sim ω).1 (t + 1)) = lawDummy ω.1 (zs t = zb) (Real.log ((sim ω).1 t)))
    (hL : ∀ t, T0 ≤ t → t < T →
      Real.log ((sim ω).2.1 t) = lawDummy ω.2.1 (zs t = zb) (Real.log ((sim ω).1 t)))
    (hTr : ∀ t, T0 ≤ t → t < T → (sim ω).2.2 t = lawDummy ω.2.2 (zs t = zb) ((sim ω).1 t))
    (hvarlog : ∀ b, ∑ t ∈ ksRegimeSample zs zb T0 T b, (Real.log ((sim ω).1 t)
      - bw_mean (ksRegimeSample zs zb T0 T b) (fun t => Real.log ((sim ω).1 t))) ^ 2 ≠ 0)
    (hvarlev : ∀ b, ∑ t ∈ ksRegimeSample zs zb T0 T b, ((sim ω).1 t
      - bw_mean (ksRegimeSample zs zb T0 T b) (fun t => (sim ω).1 t)) ^ 2 ≠ 0) :
    ksOLGEquilibrium sim zs zb T0 T ω := by
  unfold ksOLGEquilibrium ksOLGUpdate
  rw [ksRegimeOLS_exact hK hvarlog, ksRegimeOLS_exact hL hvarlog,
    ksRegimeOLS_exact hTr hvarlev]

/-! ### The printed coefficients `ω_K` (p. 705) -/

/-- `exp x ≤ 1/(1 − x)` for `x < 1`. -/
theorem ks_exp_le_inv {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  calc Real.exp x = 1 / Real.exp (-x) := by rw [Real.exp_neg, one_div, inv_inv]
    _ ≤ 1 / (1 - x) := one_div_le_one_div_of_le hpos h

/-- `exp x ≤ (1/(1 − x/8))⁸` for `x < 8`. -/
theorem ks_exp_le_inv8 {x : ℝ} (hx : x < 8) : Real.exp x ≤ (1 / (1 - x / 8)) ^ 8 := by
  have h := ks_exp_le_inv (x := x / 8) (by linarith)
  rw [show x = ((8 : ℕ) : ℝ) * (x / 8) by push_cast; ring, Real.exp_nat_mul]
  have h8 : ((8 : ℕ) : ℝ) * (x / 8) / 8 = x / 8 := by push_cast; ring
  rw [h8]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h 8

/-- **HM, p. 705 (correction).** Read in the order of (11.63), the printed
`ω_K = (0.0412, 0.0175, 0.9251, −0.0070)` gives in good times
`K̃′ = exp(0.0412 + 0.0175 ln K̃) < 1.456` for every `K̃ ∈ [1.456, 2.184]`: the simulated capital
would leave the interval `[1.456, 2.184]` in which the text says it always stays. -/
theorem p705_omegaK_printed_inconsistent {K : ℝ} (hK : K ∈ Set.Icc (1.456 : ℝ) 2.184) :
    Real.exp (lawDummy ![0.0412, 0.0175, 0.9251, -0.0070] False (Real.log K)) < 1.456 := by
  rw [lawDummy_good]
  have hlog : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos (by linarith [hK.1])
  have hx : (![0.0412, 0.0175, 0.9251, -0.0070] : Fin 4 → ℝ) 0
      + (![0.0412, 0.0175, 0.9251, -0.0070] : Fin 4 → ℝ) 1 * Real.log K
      ≤ 0.0412 + 0.0175 * 1.184 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hK.2]
  calc Real.exp _ ≤ Real.exp (0.0412 + 0.0175 * 1.184) := Real.exp_le_exp.2 hx
    _ ≤ 1 / (1 - (0.0412 + 0.0175 * 1.184)) := ks_exp_le_inv (by norm_num)
    _ < 1.456 := by norm_num

/-- HM, p. 705: with the second and third entries swapped,
`ω_K = (0.0412, 0.9251, 0.0175, −0.0070)`, the regime laws have fixed points
`K̃_g = exp(0.0412/(1 − 0.9251)) ≈ 1.73` and `K̃_b = exp(0.0587/(1 − 0.9181)) ≈ 2.05`, both in the
stated range `[1.456, 2.184]`. -/
theorem p705_omegaK_swapped_consistent :
    let ω : Fin 4 → ℝ := ![0.0412, 0.9251, 0.0175, -0.0070]
    let Kg := Real.exp (0.0412 / (1 - 0.9251))
    let Kb := Real.exp ((0.0412 + 0.0175) / (1 - (0.9251 - 0.0070)))
    lawDummy ω False (Real.log Kg) = Real.log Kg ∧ lawDummy ω True (Real.log Kb) = Real.log Kb ∧
      1.456 < Kg ∧ Kg < 2.184 ∧ 1.456 < Kb ∧ Kb < 2.184 := by
  intro ω Kg Kb
  have hg := Real.add_one_le_exp (0.0412 / (1 - 0.9251))
  have hb := Real.add_one_le_exp ((0.0412 + 0.0175) / (1 - (0.9251 - 0.0070)))
  have hg' := ks_exp_le_inv8 (x := 0.0412 / (1 - 0.9251)) (by norm_num)
  have hb' := ks_exp_le_inv8 (x := (0.0412 + 0.0175) / (1 - (0.9251 - 0.0070))) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Kg, ω, lawDummy_good, Real.log_exp, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · simp only [Kb, ω, lawDummy_bad, Real.log_exp]
    simp
    field_simp
    ring
  · simp only [Kg]; norm_num at hg ⊢; linarith
  · simp only [Kg]; norm_num at hg' ⊢; linarith
  · simp only [Kb]; norm_num at hb ⊢; linarith
  · simp only [Kb]; norm_num at hb' ⊢; linarith

/-! ### The Euler residual (11.60) and the corner test of p. 700 -/

/-- Marginal utility is homogeneous: `u_c((1 + g_A)c̃, l) = (1 + g_A)^{γ(1−η)−1}u_c(c̃, l)` with
`u_c(c, l) = γc^{γ(1−η)−1}(1 − l)^{(1−γ)(1−η)}`. -/
theorem uc_homogeneous {γ η g c l : ℝ} (hg : 0 < 1 + g) (hc : 0 ≤ c) :
    γ * (((1 + g) * c) ^ (γ * (1 - η) - 1) * (1 - l) ^ ((1 - γ) * (1 - η)))
      = (1 + g) ^ (γ * (1 - η) - 1)
        * (γ * (c ^ (γ * (1 - η) - 1) * (1 - l) ^ ((1 - γ) * (1 - η)))) := by
  rw [Real.mul_rpow hg.le hc]
  ring

/-- **HM, (11.60), p. 700.** Reading next period's consumption as `c′ = (1 + g_A)c̃′`
(consumption in units of current productivity), the residual
`u_c(c̃, l) − βφ^sE[u_c(c′, l′)](1 + (1 − τ^k)r)` vanishes iff the Euler equation (11.36),
`u_c(c̃, l) = β(1 + g_A)^{γ(1−η)−1}φ^s(1 + (1 − τ^k)r)E[u_c(c̃′, l′)]`, holds. -/
theorem eq_11_60_iff {ι : Type*} (S : Finset ι) {γ η g β φ R uc : ℝ} {p c' l' : ι → ℝ}
    (hg : 0 < 1 + g) (hc : ∀ j, 0 ≤ c' j) :
    uc - β * φ * (∑ j ∈ S, p j * (γ * (((1 + g) * c' j) ^ (γ * (1 - η) - 1)
        * (1 - l' j) ^ ((1 - γ) * (1 - η))))) * R = 0 ↔
      uc = β * (1 + g) ^ (γ * (1 - η) - 1) * φ * R
        * ∑ j ∈ S, p j * (γ * (c' j ^ (γ * (1 - η) - 1) * (1 - l' j) ^ ((1 - γ) * (1 - η)))) := by
  simp only [uc_homogeneous hg (hc _)]
  rw [sub_eq_zero]
  have : ∑ j ∈ S, p j * ((1 + g) ^ (γ * (1 - η) - 1)
      * (γ * (c' j ^ (γ * (1 - η) - 1) * (1 - l' j) ^ ((1 - γ) * (1 - η)))))
      = (1 + g) ^ (γ * (1 - η) - 1) * ∑ j ∈ S, p j * (γ * (c' j ^ (γ * (1 - η) - 1)
        * (1 - l' j) ^ ((1 - γ) * (1 - η)))) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this]
  constructor <;> intro h <;> rw [h] <;> ring

/-- HM, (11.60), p. 700 (correction): with detrended next-period consumption `c̃′` in place of
`c′`, the residual lacks the factor `(1 + g_A)^{γ(1−η)−1}` of (11.36): for `g_A > 0` and
`γ(1 − η) ≠ 1` there is a gross return at which (11.36) holds (`c̃ = c̃′`, `l = l′`, marginal
utility `u > 0`) and the residual is not zero. -/
theorem eq_11_60_detrended_reading_counterexample {g e u : ℝ} (hg : 0 < g) (he : e ≠ 0)
    (hu : 0 < u) : ∃ bR : ℝ, u = bR * (1 + g) ^ e * u ∧ u - bR * u ≠ 0 := by
  have hpos : 0 < (1 + g) ^ e := Real.rpow_pos_of_pos (by linarith) e
  have hne : (1 + g) ^ e ≠ 1 := by
    intro h
    have := congrArg Real.log h
    rw [Real.log_rpow (by linarith), Real.log_one] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact he h1
    · exact (Real.log_pos (by linarith : (1 : ℝ) < 1 + g)).ne' h1
  refine ⟨1 / (1 + g) ^ e, by field_simp, ?_⟩
  intro h
  have : u * (1 - 1 / (1 + g) ^ e) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · apply hne
    field_simp at h1
    linarith

/-- **HM, p. 700 (correction): a negative residual at `k̃′ = 0` rules out the corner.** If the
objective `G(k̃′)` has derivative `−κ·rf(0)` at `0` with `κ > 0` (the residual (11.60) times the
positive factor `(1 + g_A)/(1 + τ^c)`), and `rf(0) < 0`, then saving a little is strictly better:
there is `k̃′ > 0` with `G(k̃′) > G(0)`. The text's rule "if `rf(z̃) < 0`, `k̃′ = 0`" is
reversed. -/
theorem p700_negative_residual_not_corner {G : ℝ → ℝ} {κ rf0 : ℝ} (hκ : 0 < κ) (hrf : rf0 < 0)
    (hG : HasDerivAt G (-κ * rf0) 0) : ∃ k, 0 < k ∧ G 0 < G k := by
  have hpos : 0 < -κ * rf0 := by nlinarith
  have ht := hG.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (G (0 + t) - G 0) :=
    ht.eventually (lt_mem_nhds hpos)
  obtain ⟨t, ht1, ht2⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht2 : 0 < t := ht2
  refine ⟨t, ht2, ?_⟩
  rw [smul_eq_mul, zero_add] at ht1
  have := (mul_pos_iff_of_pos_left (inv_pos.2 ht2)).1 ht1
  linarith

/-- HM, p. 700, corrected: if the objective is concave on `[0, K]` and `rf(0) ≥ 0` (so its slope
`−κ·rf(0)` at `0` is nonpositive), then `k̃′ = 0` is optimal on `[0, K]`. -/
theorem p700_corner_test_corrected {G : ℝ → ℝ} {κ rf0 K : ℝ} (hκ : 0 < κ) (hrf : 0 ≤ rf0)
    (hconc : ConcaveOn ℝ (Set.Icc 0 K) G) (hG : HasDerivAt G (-κ * rf0) 0) :
    ∀ k ∈ Set.Icc 0 K, G k ≤ G 0 := by
  intro k hk
  rcases hk.1.eq_or_lt with h | h
  · rw [← h]
  · have hs := hconc.slope_le_of_hasDerivAt ⟨le_rfl, hk.1.trans hk.2⟩ hk h hG
    rw [slope_def_field, sub_zero] at hs
    have : (G k - G 0) / k ≤ 0 := hs.trans (by nlinarith)
    have := (div_nonpos_iff.1 this)
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith

/-- **HM, p. 700: a concrete instance of the reversed test.** For the retiree with utility (11.3)
(`γ = 1/2`, `η = 3`, so `u(c, 1) = −1/(2c)`, `u_c = c^{−2}/2`), resources `2`, `βφ^sR = 1`,
`g_A = τ^c = 0` and next-period income `1/10`, the residual at `k̃′ = 0` is
`u_c(2) − u_c(1/10) = 1/8 − 50 < 0`, yet `k̃′ = 0.95` beats `k̃′ = 0`. -/
theorem p700_corner_test_counterexample :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-2 : ℝ) - 1 / 2 * (1 / 10 : ℝ) ^ (-2 : ℝ) < 0 ∧
      cdUtil (1 / 2) 3 (2 - 0) 0 + cdUtil (1 / 2) 3 (0 + 1 / 10) 0
        < cdUtil (1 / 2) 3 (2 - 0.95) 0 + cdUtil (1 / 2) 3 (0.95 + 1 / 10) 0 := by
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_two, Real.rpow_two]
    norm_num
  · rw [a12_instance_util (by norm_num), a12_instance_util (by norm_num),
      a12_instance_util (by norm_num), a12_instance_util (by norm_num)]
    norm_num

/-- HM, p. 706 (correction): the number of grid points is
`70 · 2 · 2 · 50 · 2 · 7 = 196,000`, not `28,000`. -/
theorem p706_grid_count : 70 * 2 * 2 * 50 * 2 * 7 = 196000 ∧ 70 * 2 * 2 * 50 * 2 * 7 ≠ 28000 := by
  norm_num

/-- HM, pp. 699 and 705: the initial employment `L̃ = 0.78 · 0.30 = 0.234` and the grid for
aggregate capital `[0.8K̃, 1.2K̃] = [1.456, 2.184]` around `K̃ = 1.820`. -/
theorem p699_p705_numbers :
    (0.78 : ℝ) * 0.30 = 0.234 ∧ (0.8 : ℝ) * 1.820 = 1.456 ∧ (1.2 : ℝ) * 1.820 = 2.184 := by
  norm_num

/-- HM, p. 673: with two technology values, the number of shock histories of length `n` is
`2^n`. -/
theorem p673_shock_paths (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- HM, pp. 679–685, Example 11.3.1: the steady state has `180 + 279 + 1 + 1 + 3 = 464`
equations (labour conditions, Euler equations, the two budgets, three aggregation conditions)
in `279 + 180 + 1 + 1 + 3 = 464` unknowns; the dynamic system has `280` states, `280 + 180 + 13 =
473` controls and `2` shocks, `755` equations in all; local determinacy requires
`280 + 2 = 282` stable eigenvalues (Blanchard–Kahn). -/
theorem p680_p685_counts :
    180 + 279 + 1 + 1 + 3 = 464 ∧ 279 + 180 + 1 + 1 + 3 = 464 ∧ 280 + 180 + 13 = 473 ∧
      280 + 473 + 2 = 755 ∧ 280 + 2 = 282 := by
  norm_num

end HM.OLGUncertainty

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# End-of-chapter Problems 11.1–11.5

Heer and Maußner (HM), Problems 11.1–11.5, pp. 721–724: the analytic parts. The computations
(recalibrations, Ginis, impulse responses, second moments) are not formalised.

* **Problem 11.1(4), perfect annuities**: survivors receive `R k/φ^s`; the intermediaries pay out
  exactly the cohort's gross assets (zero profit), and the premium over `R k` paid to survivors
  equals the assets of the deceased, which the government no longer collects
  (`problem_11_1_annuity_zero_profit`, `problem_11_1_annuity_premium`).
* **Problem 11.1(5), bequests**: `ω(beq) = ω₀beq^{1−η}/(1 − η)` has `ω′ = ω₀beq^{−η}`
  (`problem_11_1_bequest_deriv`), and the last-period choice between consumption and bequests
  satisfies `u_c = β(1 + τ^c)ω′(beq)` at an interior optimum (`problem_11_1_bequest_foc`).
* **Problem 11.1(6), Trabandt–Uhlig utility**: the marginal rate of substitution
  `−u_l/u_c = κη(1 + 1/ϕ)c l^{1/ϕ}/(1 − κ(1 − η)l^{1+1/ϕ})` (`problem_11_1_tu_mrs`, from Chapter
  10's `tuUtil_hasDerivAt_c`, `tuUtil_hasDerivAt_l`).
* **Problem 11.3, Krusell–Ohanian–Ríos-Rull–Violante (P.11.3.1)**: constant returns to scale
  (`problem_11_3_crs`); the wages of unskilled and skilled labour (`problem_11_3_wage_low`,
  `problem_11_3_wage_high`) and the skill premium
  `w_H/w_L = ((1 − μ)(1 − α)/µ)X^{σ/ρ−1}H^{ρ−1}/L^{σ−1}`, `X = αK^ρ + (1 − α)H^ρ`
  (`problem_11_3_skill_premium`); for `σ > ρ` the premium strictly increases with capital —
  capital–skill complementarity — and for `σ < ρ` it decreases
  (`problem_11_3_complementarity`, `problem_11_3_substitutability`); the KORV elasticities
  `1/(1 − ρ) = 0.67`, `1/(1 − σ) = 1.67` give `σ > ρ` (`problem_11_3_korv_parameters`); the
  lagged pension indexation of item 2 (`problem_11_3_pension_indexation`).
* **Problem 11.4**: quarterly depreciation `δ_q = 1 − (1 − δ)^{1/4}` and discount factor
  `β_q = β^{1/4}` compound to the annual ones (`problem_11_4_quarterly`).
* **Problem 11.5**: the AR(1) for `ln G̃_t` has stationary mean `ln G̃`
  (`problem_11_5_mean`), and the middle point of a three-point Tauchen grid is that mean
  (`problem_11_5_middle_point`).
* Problem 11.2 (Newton on (11.38) between grid points) is computational; the condition it solves
  is `eq_11_38`.
-/

namespace HM.OLGUncertainty

open Real Filter Topology HM.OLGPerfectForesight

/-! ### Problem 11.1 -/

/-- **HM, Problem 11.1(4), p. 721: zero profits of perfect annuities.** A cohort of mass `N`
holding assets `k` with gross return `R`: the `φN` survivors each receive `Rk/φ`, in total the
cohort's gross assets `NRk`. -/
theorem problem_11_1_annuity_zero_profit {φ N R k : ℝ} (hφ : φ ≠ 0) :
    φ * N * (R * k / φ) = N * (R * k) := by
  field_simp

/-- HM, Problem 11.1(4): the survivors' premium over the market return equals the gross assets
of the deceased, `φN(Rk/φ − Rk) = (1 − φ)NRk`, so accidental bequests vanish (`Beq = 0`). -/
theorem problem_11_1_annuity_premium {φ N R k : ℝ} (hφ : φ ≠ 0) :
    φ * N * (R * k / φ - R * k) = (1 - φ) * N * (R * k) := by
  field_simp

/-- **HM, Problem 11.1(5), p. 721.** The bequest utility `ω(beq) = ω₀beq^{1−η}/(1 − η)` has
marginal utility `ω₀beq^{−η}`. -/
theorem problem_11_1_bequest_deriv {ω0 η beq : ℝ} (hη : η ≠ 1) (hb : 0 < beq) :
    HasDerivAt (fun b => ω0 * b ^ (1 - η) / (1 - η)) (ω0 * beq ^ (-η)) beq := by
  have hη' : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hb.ne')).const_mul ω0).div_const
    (1 - η)
  refine h.congr_deriv ?_
  rw [show 1 - η - 1 = -η by ring]
  field_simp

/-- HM, Problem 11.1(5): in the last period, with resources `M` split as
`(1 + τ^c)c + beq = M`, an interior optimum of `u(c, 1) + βω(beq)` satisfies
`u_c(c, 1) = β(1 + τ^c)ω₀beq^{−η}`. -/
theorem problem_11_1_bequest_foc {γ η ω0 β τc M c : ℝ} (hη : η ≠ 1) (hc : 0 < c)
    (hb : 0 < M - (1 + τc) * c)
    (hmax : IsLocalMax (fun c => cdUtil γ η c 0 + β * (ω0 * (M - (1 + τc) * c) ^ (1 - η) / (1 - η)))
      c) :
    γ * (c ^ (γ * (1 - η) - 1) * (1 - 0) ^ ((1 - γ) * (1 - η)))
      = β * (1 + τc) * (ω0 * (M - (1 + τc) * c) ^ (-η)) := by
  have hin : HasDerivAt (fun c => M - (1 + τc) * c) (-(1 + τc)) c := by
    simpa using ((hasDerivAt_id c).const_mul (1 + τc)).const_sub M
  have hω := (problem_11_1_bequest_deriv (ω0 := ω0) hη hb).comp c hin
  have hd := (cdUtil_hasDerivAt_c (γ := γ) (l := 0) hη hc (by norm_num)).add (hω.const_mul β)
  have h0 := hmax.hasDerivAt_eq_zero hd
  linarith

/-- **HM, Problem 11.1(6), p. 722: the Trabandt–Uhlig labour condition.** With
`X = 1 − κ(1 − η)l^{1+1/ϕ} > 0`, the ratio of `−u_l` to `u_c` (Chapter 10's derivatives) is
`κη(1 + 1/ϕ)c l^{1/ϕ}/X`. -/
theorem problem_11_1_tu_mrs {κ η ϕ c l : ℝ} (hc : 0 < c)
    (hX : 0 < 1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) :
    (κ * η * (1 + 1 / ϕ) * c ^ (1 - η) * (1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) ^ (η - 1)
        * l ^ (1 / ϕ)) / (c ^ (-η) * (1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) ^ η)
      = κ * η * (1 + 1 / ϕ) * c * l ^ (1 / ϕ) / (1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)) := by
  set X := 1 - κ * (1 - η) * l ^ (1 + 1 / ϕ)
  rw [Real.rpow_sub_one hX.ne', Real.rpow_neg hc.le, show (1 : ℝ) - η = 1 + -η by ring,
    Real.rpow_add hc, Real.rpow_one, Real.rpow_neg hc.le]
  have h1 : 0 < c ^ η := Real.rpow_pos_of_pos hc η
  have h2 : 0 < X ^ η := Real.rpow_pos_of_pos hX η
  field_simp

/-! ### Problem 11.3: the nested CES technology of Krusell, Ohanian, Ríos-Rull and Violante -/

/-- HM, (P.11.3.1), p. 723: `Y = Z[µL^σ + (1 − µ)(αK^ρ + (1 − α)H^ρ)^{σ/ρ}]^{1/σ}` with unskilled
labour `L`, capital `K` and skilled labour `H`. -/
noncomputable def korvY (Z μ α σ ρ K L H : ℝ) : ℝ :=
  Z * (μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ)) ^ (1 / σ)

/-- **HM, Problem 11.3: (P.11.3.1) has constant returns to scale.** -/
theorem problem_11_3_crs {Z μ α σ ρ K L H t : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hK : 0 < K) (hL : 0 < L) (hH : 0 < H) (ht : 0 < t) :
    korvY Z μ α σ ρ (t * K) (t * L) (t * H) = t * korvY Z μ α σ ρ K L H := by
  unfold korvY
  have hX : 0 ≤ α * K ^ ρ + (1 - α) * H ^ ρ := by
    have := Real.rpow_pos_of_pos hK ρ; have := Real.rpow_pos_of_pos hH ρ
    nlinarith
  have hQ : 0 ≤ μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ) := by
    have := Real.rpow_pos_of_pos hL σ; have := Real.rpow_nonneg hX (σ / ρ)
    nlinarith
  rw [Real.mul_rpow ht.le hK.le, Real.mul_rpow ht.le hL.le, Real.mul_rpow ht.le hH.le,
    show α * (t ^ ρ * K ^ ρ) + (1 - α) * (t ^ ρ * H ^ ρ)
      = t ^ ρ * (α * K ^ ρ + (1 - α) * H ^ ρ) by ring,
    Real.mul_rpow (Real.rpow_nonneg ht.le _) hX, ← Real.rpow_mul ht.le,
    mul_div_cancel₀ σ hρ,
    show μ * (t ^ σ * L ^ σ) + (1 - μ) * (t ^ σ * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ))
      = t ^ σ * (μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ)) by ring,
    Real.mul_rpow (Real.rpow_nonneg ht.le _) hQ, ← Real.rpow_mul ht.le, mul_one_div_cancel hσ,
    Real.rpow_one]
  ring

/-- **HM, Problem 11.3: the wage of unskilled labour** `w_L = ∂Y/∂L = Zµ L^{σ−1}Q^{1/σ−1}`,
`Q = µL^σ + (1 − µ)X^{σ/ρ}`. -/
theorem problem_11_3_wage_low {Z μ α σ ρ K L H : ℝ} (hσ : σ ≠ 0) (hL : 0 < L)
    (hQ : 0 < μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ)) :
    HasDerivAt (fun L => korvY Z μ α σ ρ K L H)
      (Z * (μ * L ^ (σ - 1)) * (μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ))
        ^ (1 / σ - 1)) L := by
  unfold korvY
  have hQd := ((Real.hasDerivAt_rpow_const (p := σ) (Or.inl hL.ne')).const_mul μ).add_const
    ((1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ))
  have h := (hQd.rpow_const (p := 1 / σ) (Or.inl hQ.ne')).const_mul Z
  refine h.congr_deriv ?_
  field_simp

/-- **HM, Problem 11.3: the wage of skilled labour**
`w_H = ∂Y/∂H = ZQ^{1/σ−1}(1 − µ)(1 − α)X^{σ/ρ−1}H^{ρ−1}`, `X = αK^ρ + (1 − α)H^ρ`. -/
theorem problem_11_3_wage_high {Z μ α σ ρ K L H : ℝ} (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hH : 0 < H)
    (hX : 0 < α * K ^ ρ + (1 - α) * H ^ ρ)
    (hQ : 0 < μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ)) :
    HasDerivAt (fun H => korvY Z μ α σ ρ K L H)
      (Z * (μ * L ^ σ + (1 - μ) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ)) ^ (1 / σ - 1)
        * ((1 - μ) * (1 - α) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1) * H ^ (ρ - 1))) H := by
  unfold korvY
  have hXd := ((Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hH.ne')).const_mul (1 - α)).const_add
    (α * K ^ ρ)
  have hXp := hXd.rpow_const (p := σ / ρ) (Or.inl hX.ne')
  have hQd := (hXp.const_mul (1 - μ)).const_add (μ * L ^ σ)
  have h := (hQd.rpow_const (p := 1 / σ) (Or.inl hQ.ne')).const_mul Z
  refine h.congr_deriv ?_
  field_simp

/-- HM, Problem 11.3: the skill premium `w_H/w_L`. -/
noncomputable def korvPremium (μ α σ ρ K L H : ℝ) : ℝ :=
  (1 - μ) * (1 - α) / μ * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1) * H ^ (ρ - 1) / L ^ (σ - 1)

/-- **HM, Problem 11.3: the skill premium** is the ratio of the two wages,
`w_H/w_L = ((1 − µ)(1 − α)/µ)X^{σ/ρ−1}H^{ρ−1}/L^{σ−1}` (independent of `Z`). -/
theorem problem_11_3_skill_premium {Z μ α σ ρ K L H Q : ℝ} (hZ : Z ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) (hQ : 0 < Q) :
    Z * Q ^ (1 / σ - 1) * ((1 - μ) * (1 - α) * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1)
        * H ^ (ρ - 1)) / (Z * (μ * L ^ (σ - 1)) * Q ^ (1 / σ - 1))
      = korvPremium μ α σ ρ K L H := by
  have h1 : 0 < Q ^ (1 / σ - 1) := Real.rpow_pos_of_pos hQ _
  have h2 : 0 < L ^ (σ - 1) := Real.rpow_pos_of_pos hL _
  unfold korvPremium
  field_simp

/-- The derivative of the premium in capital: `C·α(σ − ρ)K^{ρ−1}X^{σ/ρ−2}` with
`C = (1 − µ)(1 − α)H^{ρ−1}/(µL^{σ−1})`. -/
theorem korvPremium_hasDerivAt {μ α σ ρ K L H : ℝ} (hK : 0 < K)
    (hX : 0 < α * K ^ ρ + (1 - α) * H ^ ρ) :
    HasDerivAt (fun K => korvPremium μ α σ ρ K L H)
      ((1 - μ) * (1 - α) / μ * (α * (ρ * K ^ (ρ - 1)) * (σ / ρ - 1)
        * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1 - 1)) * H ^ (ρ - 1) / L ^ (σ - 1)) K := by
  unfold korvPremium
  have hXd := ((Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hK.ne')).const_mul α).add_const
    ((1 - α) * H ^ ρ)
  have hXp := hXd.rpow_const (p := σ / ρ - 1) (Or.inl hX.ne')
  exact ((hXp.const_mul ((1 - μ) * (1 - α) / μ)).mul_const (H ^ (ρ - 1))).div_const
    (L ^ (σ - 1))

/-- **HM, Problem 11.3, p. 723: "If `σ > ρ`, capital is more complementary with skilled labor
than with unskilled labor"**: the skill premium strictly increases with capital. -/
theorem problem_11_3_complementarity {μ α σ ρ L H : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hH : 0 < H) (hρ : ρ ≠ 0) (hσρ : ρ < σ) :
    StrictMonoOn (fun K => korvPremium μ α σ ρ K L H) (Set.Ioi 0) := by
  have hX : ∀ K : ℝ, 0 < K → 0 < α * K ^ ρ + (1 - α) * H ^ ρ := fun K hK => by
    have := Real.rpow_pos_of_pos hK ρ; have := Real.rpow_pos_of_pos hH ρ; nlinarith
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun K hK =>
    (korvPremium_hasDerivAt hK (hX K hK)).continuousAt.continuousWithinAt) fun K hK => ?_
  rw [interior_Ioi] at hK
  rw [(korvPremium_hasDerivAt hK (hX K hK)).deriv]
  have hsign : α * (ρ * K ^ (ρ - 1)) * (σ / ρ - 1) = α * K ^ (ρ - 1) * (σ - ρ) := by
    field_simp
  rw [hsign]
  have := Real.rpow_pos_of_pos hK (ρ - 1)
  have := Real.rpow_pos_of_pos (hX K hK) (σ / ρ - 1 - 1)
  have := Real.rpow_pos_of_pos hH (ρ - 1)
  have := Real.rpow_pos_of_pos hL (σ - 1)
  have : 0 < (1 - μ) * (1 - α) / μ := by
    apply div_pos (mul_pos (by linarith) (by linarith)) hμ0
  have : 0 < σ - ρ := by linarith
  positivity

/-- HM, Problem 11.3: for `σ < ρ` the premium strictly decreases with capital. -/
theorem problem_11_3_substitutability {μ α σ ρ L H : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hH : 0 < H) (hρ : ρ ≠ 0) (hσρ : σ < ρ) :
    StrictAntiOn (fun K => korvPremium μ α σ ρ K L H) (Set.Ioi 0) := by
  have hX : ∀ K : ℝ, 0 < K → 0 < α * K ^ ρ + (1 - α) * H ^ ρ := fun K hK => by
    have := Real.rpow_pos_of_pos hK ρ; have := Real.rpow_pos_of_pos hH ρ; nlinarith
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun K hK =>
    (korvPremium_hasDerivAt hK (hX K hK)).continuousAt.continuousWithinAt) fun K hK => ?_
  rw [interior_Ioi] at hK
  rw [(korvPremium_hasDerivAt hK (hX K hK)).deriv]
  have hsign : α * (ρ * K ^ (ρ - 1)) * (σ / ρ - 1) = -(α * K ^ (ρ - 1) * (ρ - σ)) := by
    field_simp
    ring
  rw [hsign]
  have h1 := Real.rpow_pos_of_pos hK (ρ - 1)
  have h2 := Real.rpow_pos_of_pos (hX K hK) (σ / ρ - 1 - 1)
  have h3 := Real.rpow_pos_of_pos hH (ρ - 1)
  have h4 := Real.rpow_pos_of_pos hL (σ - 1)
  have h5 : 0 < (1 - μ) * (1 - α) / μ := by
    apply div_pos (mul_pos (by linarith) (by linarith)) hμ0
  have h6 : 0 < ρ - σ := by linarith
  have : 0 < (1 - μ) * (1 - α) / μ * (α * K ^ (ρ - 1) * (ρ - σ)
      * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1 - 1)) * H ^ (ρ - 1) / L ^ (σ - 1) := by
    positivity
  have heq : (1 - μ) * (1 - α) / μ * (-(α * K ^ (ρ - 1) * (ρ - σ))
      * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1 - 1)) * H ^ (ρ - 1) / L ^ (σ - 1)
      = -((1 - μ) * (1 - α) / μ * (α * K ^ (ρ - 1) * (ρ - σ)
      * (α * K ^ ρ + (1 - α) * H ^ ρ) ^ (σ / ρ - 1 - 1)) * H ^ (ρ - 1) / L ^ (σ - 1)) := by ring
  rw [heq]
  linarith

/-- HM, Problem 11.3, p. 723: the KORV elasticities `1/(1 − ρ) = 0.67` and `1/(1 − σ) = 1.67`
give `ρ = 1 − 1/0.67 < 0 < σ = 1 − 1/1.67`, so `σ > ρ`: capital–skill complementarity. -/
theorem problem_11_3_korv_parameters :
    1 / (1 - (1 - 1 / 0.67 : ℝ)) = 0.67 ∧ 1 / (1 - (1 - 1 / 1.67 : ℝ)) = 1.67 ∧
      (1 - 1 / 0.67 : ℝ) < 0 ∧ 0 < (1 - 1 / 1.67 : ℝ) ∧ (1 - 1 / 0.67 : ℝ) < 1 - 1 / 1.67 := by
  norm_num

/-- HM, Problem 11.3, item 2: `(p̃en_t − p̃en)/p̃en = (w_{t−1} − w)/w` is
`p̃en_t = p̃en·w_{t−1}/w`. -/
theorem problem_11_3_pension_indexation {pen pent w wlag : ℝ} (hpen : pen ≠ 0) (hw : w ≠ 0) :
    (pent - pen) / pen = (wlag - w) / w ↔ pent = pen * wlag / w := by
  rw [div_eq_div_iff hpen hw]
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp

/-! ### Problems 11.4 and 11.5 -/

/-- **HM, Problem 11.4: recalibration to quarters.** `δ_q = 1 − (1 − δ)^{1/4}` and
`β_q = β^{1/4}` compound to the annual rates: `(1 − δ_q)⁴ = 1 − δ`, `β_q⁴ = β`. -/
theorem problem_11_4_quarterly {δ β : ℝ} (hδ : δ ≤ 1) (hβ : 0 ≤ β) :
    (1 - (1 - (1 - δ) ^ ((1 : ℝ) / 4))) ^ 4 = 1 - δ ∧ (β ^ ((1 : ℝ) / 4)) ^ 4 = β := by
  constructor
  · rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]
    norm_num

/-- **HM, Problem 11.5, p. 724.** The process `ln G̃_t = ρ ln G̃_{t−1} + (1 − ρ)ln G̃ + ε_t` has the
stationary mean `ln G̃`: `m = ρm + (1 − ρ)ln G̃` iff `m = ln G̃` (`ρ ≠ 1`). -/
theorem problem_11_5_mean {ρ m lG : ℝ} (hρ : ρ ≠ 1) : m = ρ * m + (1 - ρ) * lG ↔ m = lG := by
  constructor
  · intro h
    have : (1 - ρ) * (m - lG) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (by linarith : ρ = 1) hρ
    · linarith
  · intro h; rw [h]; ring

/-- **HM, Problem 11.5(3)**: "Let the middle point correspond to the one in the nonstochastic
steady state": the middle point of a three-point Tauchen grid (Algorithm 16.4.1) is the mean
`0` of the (demeaned) process. -/
theorem problem_11_5_middle_point {ρ σ lam : ℝ} {hn : 2 ≤ 3} {hρ : |ρ| < 1} {hσ : 0 < σ}
    {hlam : 0 < lam} : (HM.DifferenceEquations.hmTauchen ρ σ lam 3 hn hρ hσ hlam).x 1 = 0 := by
  have h := (HM.DifferenceEquations.algorithm_16_4_1_grid (ρ := ρ) (σ := σ) (lam := lam) (n := 3)
    (hn := hn) (hρ := hρ) (hσ := hσ) (hlam := hlam)).2.2 1 (by norm_num)
  norm_num at h
  linarith

end HM.OLGUncertainty

set_option linter.style.longLine false
#print axioms HM.OLGUncertainty.cdUtil_homogeneous
#print axioms HM.OLGUncertainty.survProb
#print axioms HM.OLGUncertainty.survProb_zero
#print axioms HM.OLGUncertainty.survProb_succ
#print axioms HM.OLGUncertainty.survProb_succ'
#print axioms HM.OLGUncertainty.appendix_11_detrended_objective
#print axioms HM.OLGUncertainty.eq_11_2_detrended
#print axioms HM.OLGUncertainty.appendix_11_recursive
#print axioms HM.OLGUncertainty.fn6_log_marginal_utility
#print axioms HM.OLGUncertainty.fn6_ies
#print axioms HM.OLGUncertainty.cdUtil_index_strictMono
#print axioms HM.OLGUncertainty.accEarn
#print axioms HM.OLGUncertainty.eq_11_4
#print axioms HM.OLGUncertainty.eq_11_4_mean
#print axioms HM.OLGUncertainty.fn8_retirement_constant
#print axioms HM.OLGUncertainty.eq_A_12_1d
#print axioms HM.OLGUncertainty.eq_A_12_1d_deriv
#print axioms HM.OLGUncertainty.appendix_11_net_earnings_differs
#print axioms HM.OLGUncertainty.p667_spacing
#print axioms HM.OLGUncertainty.p652_p664_grid_counts
#print axioms HM.OLGUncertainty.penHV
#print axioms HM.OLGUncertainty.eq_11_26_min
#print axioms HM.OLGUncertainty.eq_11_26_concave
#print axioms HM.OLGUncertainty.eq_11_26_monotone
#print axioms HM.OLGUncertainty.eq_11_26_continuous
#print axioms HM.OLGUncertainty.eq_11_26_slope_low
#print axioms HM.OLGUncertainty.eq_11_26_slope_mid
#print axioms HM.OLGUncertainty.eq_11_26_slope_high
#print axioms HM.OLGUncertainty.eq_11_19
#print axioms HM.OLGUncertainty.eq_11_14
#print axioms HM.OLGUncertainty.eq_11_33
#print axioms HM.OLGUncertainty.eq_11_32
#print axioms HM.OLGUncertainty.eq_11_34_ratio
#print axioms HM.OLGUncertainty.eq_11_35
#print axioms HM.OLGUncertainty.eq_11_35_converse
#print axioms HM.OLGUncertainty.labourIndex
#print axioms HM.OLGUncertainty.labour_index_le
#print axioms HM.OLGUncertainty.eq_11_35_constrained
#print axioms HM.OLGUncertainty.eq_11_61a
#print axioms HM.OLGUncertainty.eq_11_52_worker
#print axioms HM.OLGUncertainty.eq_11_52_retiree
#print axioms HM.OLGUncertainty.eq_11_53a
#print axioms HM.OLGUncertainty.eq_11_53b
#print axioms HM.OLGUncertainty.eq_11_53b_printed_counterexample
#print axioms HM.OLGUncertainty.A12Data
#print axioms HM.OLGUncertainty.A12Data.mk
#print axioms HM.OLGUncertainty.A12Data.γ
#print axioms HM.OLGUncertainty.A12Data.η
#print axioms HM.OLGUncertainty.A12Data.bt
#print axioms HM.OLGUncertainty.A12Data.φ
#print axioms HM.OLGUncertainty.A12Data.R
#print axioms HM.OLGUncertainty.A12Data.tr
#print axioms HM.OLGUncertainty.A12Data.τc
#print axioms HM.OLGUncertainty.A12Data.g
#print axioms HM.OLGUncertainty.A12Data.W
#print axioms HM.OLGUncertainty.A12Data.E
#print axioms HM.OLGUncertainty.A12Data.s
#print axioms HM.OLGUncertainty.A12Data.nextA
#print axioms HM.OLGUncertainty.A12Data.nextX
#print axioms HM.OLGUncertainty.A12Data.rhs
#print axioms HM.OLGUncertainty.a12_linear_apply
#print axioms HM.OLGUncertainty.appendix_12_foc_c
#print axioms HM.OLGUncertainty.appendix_12_foc_l
#print axioms HM.OLGUncertainty.a12_rhs_hasDerivAt_a
#print axioms HM.OLGUncertainty.appendix_12_envelope
#print axioms HM.OLGUncertainty.appendix_12_envelope_concave
#print axioms HM.OLGUncertainty.appendix_12_envelope_uc
#print axioms HM.OLGUncertainty.eq_11_36
#print axioms HM.OLGUncertainty.eq_11_36_residual
#print axioms HM.OLGUncertainty.eq_11_38
#print axioms HM.OLGUncertainty.appendix_12_static_labour
#print axioms HM.OLGUncertainty.appendix_12_envelope_terminal
#print axioms HM.OLGUncertainty.a12_instance_util
#print axioms HM.OLGUncertainty.appendix_12_instance_retiree
#print axioms HM.OLGUncertainty.appendix_12_instance_pension
#print axioms HM.OLGUncertainty.giniS
#print axioms HM.OLGUncertainty.giniPrinted
#print axioms HM.OLGUncertainty.giniPairs
#print axioms HM.OLGUncertainty.gini_trapezoid_identity
#print axioms HM.OLGUncertainty.eq_11_54_signed
#print axioms HM.OLGUncertainty.gini_abs_pairs
#print axioms HM.OLGUncertainty.eq_11_54_sorted
#print axioms HM.OLGUncertainty.eq_11_54_nonneg
#print axioms HM.OLGUncertainty.eq_11_54_by_age_counterexample
#print axioms HM.OLGUncertainty.stdNormalCdf_neg
#print axioms HM.OLGUncertainty.tauchen_centrosymmetric
#print axioms HM.OLGUncertainty.hmTauchen_centrosymmetric
#print axioms HM.OLGUncertainty.eq_11_25_printed_not_tauchen
#print axioms HM.OLGUncertainty.p641_grid_halfwidth
#print axioms HM.OLGUncertainty.p640_lognormal_preserved
#print axioms HM.OLGUncertainty.gaussian_weighted_sum
#print axioms HM.OLGUncertainty.appendix_13_sampling
#print axioms HM.OLGUncertainty.appendix_13_law
#print axioms HM.OLGUncertainty.appendix_13_values
#print axioms HM.OLGUncertainty.appendix_13_intermediate_line_wrong
#print axioms HM.OLGUncertainty.p690_quarterly_rho
#print axioms HM.OLGUncertainty.fn71_quarterly_growth
#print axioms HM.OLGUncertainty.eq_11_58_stationary
#print axioms HM.OLGUncertainty.eq_11_58_mean
#print axioms HM.OLGUncertainty.markov_expected_duration
#print axioms HM.OLGUncertainty.eq_11_58_cycle
#print axioms HM.OLGUncertainty.eq_11_59_halves
#print axioms HM.OLGUncertainty.p711_lowest_productivity
#print axioms HM.OLGUncertainty.eq_11_27
#print axioms HM.OLGUncertainty.eq_11_28
#print axioms HM.OLGUncertainty.eq_11_28_derivation
#print axioms HM.OLGUncertainty.cohortNext
#print axioms HM.OLGUncertainty.cohort_sum_swap
#print axioms HM.OLGUncertainty.cohortNext_mass
#print axioms HM.OLGUncertainty.lottery_mean_exact
#print axioms HM.OLGUncertainty.linLottery
#print axioms HM.OLGUncertainty.linLottery_sum
#print axioms HM.OLGUncertainty.linLottery_mean
#print axioms HM.OLGUncertainty.linLottery_nonneg
#print axioms HM.OLGUncertainty.lottery_instance
#print axioms HM.OLGUncertainty.newborn_mass
#print axioms HM.OLGUncertainty.p653_example
#print axioms HM.OLGUncertainty.eq_11_21
#print axioms HM.OLGUncertainty.eq_11_21_printed_misses_age_one
#print axioms HM.OLGUncertainty.p653_age_one_bequest_pos
#print axioms HM.OLGUncertainty.eq_11_37
#print axioms HM.OLGUncertainty.eq_11_22_steady_state
#print axioms HM.OLGUncertainty.algorithm_11_2_1_damped_fixed_iff
#print axioms HM.OLGUncertainty.p656_aggregates
#print axioms HM.OLGUncertainty.ksPrices
#print axioms HM.OLGUncertainty.ks_olg_state_sufficient
#print axioms HM.OLGUncertainty.lawDummy
#print axioms HM.OLGUncertainty.lawDummy_good
#print axioms HM.OLGUncertainty.lawDummy_bad
#print axioms HM.OLGUncertainty.toDummy
#print axioms HM.OLGUncertainty.lawDummy_of_regimes
#print axioms HM.OLGUncertainty.toDummy_regimes
#print axioms HM.OLGUncertainty.KSCoeffs
#print axioms HM.OLGUncertainty.ksRegimeSample
#print axioms HM.OLGUncertainty.ksRegimeOLS
#print axioms HM.OLGUncertainty.ksOLGUpdate
#print axioms HM.OLGUncertainty.ksOLGEquilibrium
#print axioms HM.OLGUncertainty.ksOLGDamped
#print axioms HM.OLGUncertainty.ksOLG_damped_fixed_iff
#print axioms HM.OLGUncertainty.ksRegimeOLS_exact
#print axioms HM.OLGUncertainty.ksOLG_fixed_point_of_exact
#print axioms HM.OLGUncertainty.ks_exp_le_inv
#print axioms HM.OLGUncertainty.ks_exp_le_inv8
#print axioms HM.OLGUncertainty.p705_omegaK_printed_inconsistent
#print axioms HM.OLGUncertainty.p705_omegaK_swapped_consistent
#print axioms HM.OLGUncertainty.uc_homogeneous
#print axioms HM.OLGUncertainty.eq_11_60_iff
#print axioms HM.OLGUncertainty.eq_11_60_detrended_reading_counterexample
#print axioms HM.OLGUncertainty.p700_negative_residual_not_corner
#print axioms HM.OLGUncertainty.p700_corner_test_corrected
#print axioms HM.OLGUncertainty.p700_corner_test_counterexample
#print axioms HM.OLGUncertainty.p706_grid_count
#print axioms HM.OLGUncertainty.p699_p705_numbers
#print axioms HM.OLGUncertainty.p673_shock_paths
#print axioms HM.OLGUncertainty.p680_p685_counts
#print axioms HM.OLGUncertainty.problem_11_1_annuity_zero_profit
#print axioms HM.OLGUncertainty.problem_11_1_annuity_premium
#print axioms HM.OLGUncertainty.problem_11_1_bequest_deriv
#print axioms HM.OLGUncertainty.problem_11_1_bequest_foc
#print axioms HM.OLGUncertainty.problem_11_1_tu_mrs
#print axioms HM.OLGUncertainty.korvY
#print axioms HM.OLGUncertainty.problem_11_3_crs
#print axioms HM.OLGUncertainty.problem_11_3_wage_low
#print axioms HM.OLGUncertainty.problem_11_3_wage_high
#print axioms HM.OLGUncertainty.korvPremium
#print axioms HM.OLGUncertainty.problem_11_3_skill_premium
#print axioms HM.OLGUncertainty.korvPremium_hasDerivAt
#print axioms HM.OLGUncertainty.problem_11_3_complementarity
#print axioms HM.OLGUncertainty.problem_11_3_substitutability
#print axioms HM.OLGUncertainty.problem_11_3_korv_parameters
#print axioms HM.OLGUncertainty.problem_11_3_pension_indexation
#print axioms HM.OLGUncertainty.problem_11_4_quarterly
#print axioms HM.OLGUncertainty.problem_11_5_mean
#print axioms HM.OLGUncertainty.problem_11_5_middle_point
