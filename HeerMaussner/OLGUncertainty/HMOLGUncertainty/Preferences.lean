/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMOLGPerfectForesight.Utility
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin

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
