import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import BFYFiniteStateMFG.ODE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import BFYFiniteStateMFG.Forward
import Mathlib.Analysis.MeanInequalities
import SetValuedFixedPoints.Schauder
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The truncations of the regularised problem (10.42)

Bensoussan, Frehse and Yam (2013), Section 10.4, p. 117 (and pp. 118–120). The existence proof
regularises the system with

  `H_ε(x, q) = H(x, q) / (1 + ε|q|²)`,  `G_ε(x, q) = G(x, q) / (1 + ε|q|)`,
  `β_ε(m) = m / (1 + ε|m|)`,  `β_ε⁺(m) = m⁺ / (1 + ε|m|)`,

and `f_{0,ε}(x, m) = f₀(x, β_ε(m))`, `h_ε(x, m) = h(x, β_ε(m))`. Proved here, level (a):
* `β_ε` shrinks (`|β_ε(m)| ≤ |m|`), is bounded by `1/ε`, is `1`-Lipschitz and tends to the
  identity as `ε → 0` (`at_abs_beta_le`, `at_abs_beta_le_inv`, `at_beta_lipschitz`,
  `at_beta_tendsto`); summed over a finite set it does not increase the `L¹` norm
  (`at_sum_abs_beta_le`), which is why `f_{0,ε}` and `h_ε` are bounded by `k₀(1)` on p. 118;
* `β_ε⁺` is nonnegative, vanishes on `m ≤ 0`, equals `β_ε` on `m ≥ 0`, is `β_ε` of the
  positive part and so `1`-Lipschitz, and annihilates the negative part (`at_betaPlus_nonneg`,
  `at_betaPlus_of_nonpos`, `at_betaPlus_of_nonneg`, `at_betaPlus_eq_beta_pos`,
  `at_betaPlus_lipschitz`, `at_betaPlus_mul_negPart`): the last is the reason the right-hand
  side of (10.46) vanishes when tested with `(m_ε)⁻` (p. 118);
* `H_ε` keeps the quadratic growth (10.9) uniformly in `ε`, is bounded for each `ε > 0` and tends
  to `H` (`at_Heps_growth`, `at_Heps_bounded`, `at_Heps_tendsto`); likewise `G_ε` keeps
  `|G|² ≤ K|q|² + K` and is bounded (`at_Geps_sq_growth`, `at_Geps_sq_bounded`,
  `at_Geps_tendsto`).
-/

namespace BFY.AnalyticTechniques

open Filter Topology

/-- BFY, (10.42), p. 117: `β_ε(m) = m / (1 + ε|m|)`. -/
noncomputable def at_beta (ε m : ℝ) : ℝ := m / (1 + ε * |m|)

/-- BFY, (10.42), p. 117: `β_ε⁺(m) = m⁺ / (1 + ε|m|)`. -/
noncomputable def at_betaPlus (ε m : ℝ) : ℝ := max m 0 / (1 + ε * |m|)

/-- BFY, (10.42), p. 117: `H_ε(q) = H(q) / (1 + ε|q|²)`. -/
noncomputable def at_Heps {E : Type*} [NormedAddCommGroup E] (ε : ℝ) (H : E → ℝ) (q : E) : ℝ :=
  H q / (1 + ε * ‖q‖ ^ 2)

/-- BFY, (10.42), p. 117: `G_ε(q) = G(q) / (1 + ε|q|)`. -/
noncomputable def at_Geps {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ε : ℝ) (G : E → F) (q : E) : F :=
  (1 + ε * ‖q‖)⁻¹ • G q

/-- Positivity of the denominators `1 + εr` (helper). -/
theorem at_one_add_pos {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) : 0 < 1 + ε * r := by positivity

/-- BFY, (10.42), p. 117 [level (a)]: `|β_ε(m)| ≤ |m|` for `ε ≥ 0`. -/
theorem at_abs_beta_le {ε : ℝ} (hε : 0 ≤ ε) (m : ℝ) : |at_beta ε m| ≤ |m| := by
  have hd := at_one_add_pos hε (abs_nonneg m)
  rw [at_beta, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  nlinarith [abs_nonneg m, mul_nonneg hε (abs_nonneg m)]

/-- BFY, (10.42), p. 117 [level (a)]: `|β_ε(m)| ≤ 1/ε` for `ε > 0`. -/
theorem at_abs_beta_le_inv {ε : ℝ} (hε : 0 < ε) (m : ℝ) : |at_beta ε m| ≤ 1 / ε := by
  have hd := at_one_add_pos hε.le (abs_nonneg m)
  rw [at_beta, abs_div, abs_of_pos hd, div_le_div_iff₀ hd hε]
  nlinarith [abs_nonneg m]

/-- BFY, (10.42), p. 117 [level (a)]: `β_ε` is `1`-Lipschitz for `ε ≥ 0`. -/
theorem at_beta_lipschitz {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) :
    |at_beta ε a - at_beta ε b| ≤ |a - b| := by
  have ha := at_one_add_pos hε (abs_nonneg a)
  have hb := at_one_add_pos hε (abs_nonneg b)
  rw [at_beta, at_beta, div_sub_div _ _ ha.ne' hb.ne', abs_div, abs_of_pos (mul_pos ha hb),
    div_le_iff₀ (mul_pos ha hb)]
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x + y + 2 * ε * x * y ≤ (x + y) * ((1 + ε * x) * (1 + ε * y)) := by
    intro x y hx hy
    nlinarith [mul_nonneg hε (sq_nonneg x), mul_nonneg hε (sq_nonneg y),
      mul_nonneg (mul_nonneg hε hε) (mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy))]
  rcases le_total 0 a with h1 | h1 <;> rcases le_total 0 b with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]
    have : a * (1 + ε * b) - (1 + ε * a) * b = a - b := by ring
    rw [this]
    nlinarith [abs_nonneg (a - b), mul_nonneg hε h1, mul_nonneg hε h2,
      mul_nonneg (mul_nonneg hε h1) (mul_nonneg hε h2)]
  · obtain ⟨c, hc, rfl⟩ : ∃ c, 0 ≤ c ∧ b = -c := ⟨-b, by linarith, by ring⟩
    rw [abs_of_nonneg h1, abs_neg, abs_of_nonneg hc]
    have : a * (1 + ε * c) - (1 + ε * a) * -c = a + c + 2 * ε * a * c := by ring
    rw [this, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
    have := key a c h1 hc
    linarith
  · obtain ⟨c, hc, rfl⟩ : ∃ c, 0 ≤ c ∧ a = -c := ⟨-a, by linarith, by ring⟩
    rw [abs_of_nonneg h2, abs_neg, abs_of_nonneg hc]
    have : -c * (1 + ε * b) - (1 + ε * c) * b = -(c + b + 2 * ε * c * b) := by ring
    rw [this, abs_neg, abs_of_nonneg (by positivity), abs_of_nonpos (by linarith),
      neg_sub]
    have := key c b hc h2
    linarith
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]
    have : a * (1 + ε * -b) - (1 + ε * -a) * b = a - b := by ring
    rw [this]
    nlinarith [abs_nonneg (a - b), mul_nonneg hε (by linarith : 0 ≤ -a),
      mul_nonneg hε (by linarith : 0 ≤ -b),
      mul_nonneg (mul_nonneg hε (by linarith : 0 ≤ -a)) (mul_nonneg hε (by linarith : 0 ≤ -b))]

/-- BFY, (10.42), p. 117 [level (a)]: `β_ε(m) → m` as `ε → 0`. -/
theorem at_beta_tendsto (m : ℝ) : Tendsto (fun ε => at_beta ε m) (𝓝 0) (𝓝 m) := by
  have h : Tendsto (fun ε : ℝ => m / (1 + ε * |m|)) (𝓝 0) (𝓝 (m / (1 + 0 * |m|))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)))
      (by simp)
  simpa [at_beta] using h

/-- BFY, p. 118 [level (a)]: `∑ₓ |β_ε(m(x))| ≤ ∑ₓ |m(x)|`, so `‖β_ε(m)‖_{L¹} ≤ ‖m‖_{L¹}` and
`f_{0,ε}`, `h_ε` inherit the bound `k₀(‖m‖)`. -/
theorem at_sum_abs_beta_le {X : Type*} [Fintype X] {ε : ℝ} (hε : 0 ≤ ε) (m : X → ℝ) :
    ∑ x, |at_beta ε (m x)| ≤ ∑ x, |m x| :=
  Finset.sum_le_sum fun x _ => at_abs_beta_le hε (m x)

/-- BFY, (10.42), p. 117 [level (a)]: `β_ε⁺(m) ≥ 0`. -/
theorem at_betaPlus_nonneg {ε : ℝ} (hε : 0 ≤ ε) (m : ℝ) : 0 ≤ at_betaPlus ε m :=
  div_nonneg (le_max_right _ _) (at_one_add_pos hε (abs_nonneg m)).le

/-- BFY, (10.42), p. 117 [level (a)]: `β_ε⁺(m) = 0` for `m ≤ 0`. -/
theorem at_betaPlus_of_nonpos (ε : ℝ) {m : ℝ} (hm : m ≤ 0) : at_betaPlus ε m = 0 := by
  rw [at_betaPlus, max_eq_right hm, zero_div]

/-- BFY, (10.42), p. 117 [level (a)]: `β_ε⁺(m) = β_ε(m)` for `m ≥ 0`. -/
theorem at_betaPlus_of_nonneg (ε : ℝ) {m : ℝ} (hm : 0 ≤ m) : at_betaPlus ε m = at_beta ε m := by
  rw [at_betaPlus, at_beta, max_eq_left hm]

/-- BFY, (10.42), p. 117 [level (a)]: `β_ε⁺(m) = β_ε(m⁺)`. -/
theorem at_betaPlus_eq_beta_pos (ε m : ℝ) : at_betaPlus ε m = at_beta ε (max m 0) := by
  rcases le_total 0 m with h | h
  · rw [at_betaPlus_of_nonneg ε h, max_eq_left h]
  · rw [at_betaPlus_of_nonpos ε h, max_eq_right h, at_beta, zero_div]

/-- BFY, (10.42), p. 117 [level (a)]: `β_ε⁺` is `1`-Lipschitz for `ε ≥ 0`. -/
theorem at_betaPlus_lipschitz {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) :
    |at_betaPlus ε a - at_betaPlus ε b| ≤ |a - b| := by
  rw [at_betaPlus_eq_beta_pos, at_betaPlus_eq_beta_pos]
  exact (at_beta_lipschitz hε _ _).trans (abs_max_sub_max_le_abs _ _ _)

/-- BFY, p. 118 [level (a)]: `β_ε⁺(m) · m⁻ = 0` (with `m⁻ = min(m, 0)`), so the right-hand side
of (10.46) vanishes when tested with the negative part of `m_ε`. -/
theorem at_betaPlus_mul_negPart (ε m : ℝ) : at_betaPlus ε m * min m 0 = 0 := by
  rcases le_total 0 m with h | h
  · rw [min_eq_right h, mul_zero]
  · rw [at_betaPlus_of_nonpos ε h, zero_mul]

variable {E : Type*} [NormedAddCommGroup E]

/-- BFY, (10.42) and (10.9), pp. 100, 117 [level (a)]: `H_ε` satisfies the growth bound
`|H_ε(q)| ≤ K|q|² + K` of `H`, uniformly in `ε ≥ 0`. -/
theorem at_Heps_growth {H : E → ℝ} {K ε : ℝ} (hε : 0 ≤ ε)
    (hH : ∀ q, |H q| ≤ K * ‖q‖ ^ 2 + K) (q : E) : |at_Heps ε H q| ≤ K * ‖q‖ ^ 2 + K := by
  have hd := at_one_add_pos hε (sq_nonneg ‖q‖)
  have hK : 0 ≤ K * ‖q‖ ^ 2 + K := (abs_nonneg _).trans (hH q)
  rw [at_Heps, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  nlinarith [hH q, mul_nonneg hK (mul_nonneg hε (sq_nonneg ‖q‖))]

/-- BFY, (10.42), p. 117 [level (a)]: for `ε > 0`, `|H_ε(q)| ≤ K/ε + K`: the truncated
Hamiltonian is bounded. -/
theorem at_Heps_bounded {H : E → ℝ} {K ε : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hH : ∀ q, |H q| ≤ K * ‖q‖ ^ 2 + K) (q : E) : |at_Heps ε H q| ≤ K / ε + K := by
  have hd := at_one_add_pos hε.le (sq_nonneg ‖q‖)
  rw [at_Heps, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have h1 : K * ‖q‖ ^ 2 = K / ε * (ε * ‖q‖ ^ 2) := by field_simp
  nlinarith [hH q, div_nonneg hK hε.le, mul_nonneg hK (mul_nonneg hε.le (sq_nonneg ‖q‖)),
    mul_nonneg (div_nonneg hK hε.le) (sq_nonneg ‖q‖)]

/-- BFY, (10.42), p. 117 [level (a)]: `H_ε(q) → H(q)` as `ε → 0`. -/
theorem at_Heps_tendsto (H : E → ℝ) (q : E) :
    Tendsto (fun ε => at_Heps ε H q) (𝓝 0) (𝓝 (H q)) := by
  have h : Tendsto (fun ε : ℝ => H q / (1 + ε * ‖q‖ ^ 2)) (𝓝 0)
      (𝓝 (H q / (1 + 0 * ‖q‖ ^ 2))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)))
      (by simp)
  simpa [at_Heps] using h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The norm of `G_ε(q)` (helper). -/
theorem at_norm_Geps {G : E → F} {ε : ℝ} (hε : 0 ≤ ε) (q : E) :
    ‖at_Geps ε G q‖ = ‖G q‖ / (1 + ε * ‖q‖) := by
  have hd := at_one_add_pos hε (norm_nonneg q)
  rw [at_Geps, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, inv_mul_eq_div]

/-- BFY, (10.42) and (10.9), pp. 100, 117 [level (a)]: `G_ε` satisfies the growth bound
`|G_ε(q)|² ≤ K|q|² + K` of `G`, uniformly in `ε ≥ 0`. -/
theorem at_Geps_sq_growth {G : E → F} {K ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ q, ‖G q‖ ^ 2 ≤ K * ‖q‖ ^ 2 + K) (q : E) :
    ‖at_Geps ε G q‖ ^ 2 ≤ K * ‖q‖ ^ 2 + K := by
  have hd := at_one_add_pos hε (norm_nonneg q)
  have h1 : 1 ≤ (1 + ε * ‖q‖) ^ 2 := one_le_pow₀ (by nlinarith [mul_nonneg hε (norm_nonneg q)])
  rw [at_norm_Geps hε, div_pow, div_le_iff₀ (by positivity)]
  have hK : 0 ≤ K * ‖q‖ ^ 2 + K := (sq_nonneg _).trans (hG q)
  nlinarith [hG q, mul_le_mul_of_nonneg_left h1 hK]

/-- BFY, (10.42), p. 117 [level (a)]: for `ε > 0`, `|G_ε(q)|² ≤ K (1/ε + 1)²`: the truncated
drift is bounded. -/
theorem at_Geps_sq_bounded {G : E → F} {K ε : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hG : ∀ q, ‖G q‖ ^ 2 ≤ K * ‖q‖ ^ 2 + K) (q : E) :
    ‖at_Geps ε G q‖ ^ 2 ≤ K * (1 / ε + 1) ^ 2 := by
  have hd := at_one_add_pos hε.le (norm_nonneg q)
  rw [at_norm_Geps hε.le, div_pow, div_le_iff₀ (by positivity)]
  have hr := norm_nonneg q
  have h1 : ‖q‖ + 1 ≤ (1 / ε + 1) * (1 + ε * ‖q‖) := by
    have : (1 / ε + 1) * (1 + ε * ‖q‖) = 1 / ε + ‖q‖ + 1 + ε * ‖q‖ := by field_simp; ring
    rw [this]
    nlinarith [one_div_pos.2 hε, mul_nonneg hε.le hr]
  have h2 : ‖q‖ ^ 2 + 1 ≤ ((1 / ε + 1) * (1 + ε * ‖q‖)) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h1 2]
  calc ‖G q‖ ^ 2 ≤ K * (‖q‖ ^ 2 + 1) := by nlinarith [hG q]
    _ ≤ K * ((1 / ε + 1) * (1 + ε * ‖q‖)) ^ 2 := mul_le_mul_of_nonneg_left h2 hK
    _ = K * (1 / ε + 1) ^ 2 * (1 + ε * ‖q‖) ^ 2 := by ring

/-- BFY, (10.42), p. 117 [level (a)]: `G_ε(q) → G(q)` as `ε → 0`. -/
theorem at_Geps_tendsto (G : E → F) (q : E) :
    Tendsto (fun ε => at_Geps ε G q) (𝓝 0) (𝓝 (G q)) := by
  have h : Tendsto (fun ε : ℝ => (1 + ε * ‖q‖)⁻¹) (𝓝 0) (𝓝 (1 + 0 * ‖q‖)⁻¹) :=
    ((tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds))).inv₀ (by simp)
  have h2 := h.smul_const (G q)
  simpa [at_Geps] using h2

end BFY.AnalyticTechniques

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The numerics of Moser's iteration (10.37)–(10.39)

Bensoussan, Frehse and Yam (2013), Section 10.3.2, pp. 113–115 (proof of Proposition 13). All
results here are real-number statements and are proved fully [level (a)]:
* (10.37) from (10.36) and the interpolation inequality: if `Y + Z ≤ βp²I` and `W ≤ Y^{2/n} Z`,
  then `W ≤ (βp²)^{1+2/n} I^{1+2/n}` (`eq_10_37`);
* (10.38), the `p`-th root form `W^{1/(p(1+2/n))} ≤ β^{1/p} p^{2/p} I^{1/p}` (`eq_10_38`);
* the bounds of p. 114: `A^{(p-2)/p} ≤ max(1, A)` and `V^{2/p} ≤ max(1, V)` for `p ≥ 2`
  (`at_rpow_sub_two_div_le_max`, `at_rpow_two_div_le_max`); the printed factor
  "`1 + max(1 + T|O|)`" is a misprint for `1 + max(1, T|O|)` (`at_p114_corrected`); the literal
  reading `1 + (1 + T|O|)` is also an upper bound (`at_p114_printed`);
  `max(1, A)^{1/p} = max(1, A^{1/p})` (`at_max_one_rpow`);
* (10.39): `x ≤ c max(1, y)` with `c ≥ 1` gives `max(1, x) ≤ c max(1, y)` (`eq_10_39`), and
  `c = β^{1/p} p^{2/p} ≥ 1` ("1 is smaller than the right-hand side", `at_one_le_moser_factor`);
  the whole step from (10.38) to (10.39) with the constant modified (`at_moser_step`);
* the iteration: with `p_j = 2aʲ`, `a > 1`, the series `∑ 1/p_h` and `∑ 2 log p_h / p_h`
  converge (`at_summable_inv_moserP`, `at_summable_log_moserP`), and
  `z_{j+1} ≤ β^{1/p_j} p_j^{2/p_j} z_j` gives
  `z_j ≤ z₀ β^{∑_{h<j} 1/p_h} exp(∑_{h<j} 2 log p_h/p_h)` (`at_moser_partial`), hence the book's
  bound `z_j ≤ z₀ β^{∑_h 1/p_h} exp(∑_h 2 log p_h/p_h)` (`at_moser_bound`) and boundedness of
  `(z_j)` (`at_moser_bounded`).
-/

namespace BFY.AnalyticTechniques

open Real Finset

/-- BFY, p. 114: the Moser exponents `p_j = 2aʲ`. -/
noncomputable def at_moserP (a : ℝ) (j : ℕ) : ℝ := 2 * a ^ j

/-- BFY, p. 114 [level (a)]: `p_j > 0` for `a > 0`. -/
theorem at_moserP_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < at_moserP a j := by
  unfold at_moserP; positivity

/-- BFY, p. 114 [level (a)]: `p_j ≥ 2` for `a ≥ 1`. -/
theorem at_two_le_moserP {a : ℝ} (ha : 1 ≤ a) (j : ℕ) : 2 ≤ at_moserP a j := by
  unfold at_moserP
  nlinarith [one_le_pow₀ ha (n := j)]

/-- BFY, p. 114 [level (a)]: `p_{j+1} = p_j a`, so (10.39) passes from `L^{p_j}` to
`L^{p_{j+1}}`. -/
theorem at_moserP_succ (a : ℝ) (j : ℕ) : at_moserP a (j + 1) = at_moserP a j * a := by
  unfold at_moserP; ring

/-- BFY, p. 115 [level (a)]: `∑_h 1/p_h` converges for `a > 1`. -/
theorem at_summable_inv_moserP {a : ℝ} (ha : 1 < a) :
    Summable (fun h => 1 / at_moserP a h) := by
  have ha0 : 0 < a := by linarith
  have hr : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hs := (summable_geometric_of_lt_one (inv_nonneg.2 ha0.le) hr).mul_left (1 / 2)
  refine hs.congr fun h => ?_
  unfold at_moserP
  rw [inv_pow]
  field_simp

/-- BFY, p. 115 [level (a)]: `∑_h 2 log p_h / p_h` converges for `a > 1`. -/
theorem at_summable_log_moserP {a : ℝ} (ha : 1 < a) :
    Summable (fun h => 2 * Real.log (at_moserP a h) / at_moserP a h) := by
  have ha0 : 0 < a := by linarith
  have hr : ‖a⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha0)]
    exact inv_lt_one_of_one_lt₀ ha
  have h1 := (summable_geometric_of_lt_one (inv_nonneg.2 ha0.le)
    (inv_lt_one_of_one_lt₀ ha)).mul_left (Real.log 2)
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (Real.log a)
  refine (h1.add h2).congr fun h => ?_
  unfold at_moserP
  rw [Real.log_mul (by norm_num) (pow_pos ha0 h).ne', Real.log_pow, inv_pow, pow_one]
  field_simp

/-- BFY, p. 115 [level (a)]: Moser's iteration, finite form. If `β > 0` and
`z_{j+1} ≤ β^{1/p_j} p_j^{2/p_j} z_j` with `p_j = 2aʲ`, `a > 0`, then
`z_j ≤ z₀ β^{∑_{h<j} 1/p_h} exp(∑_{h<j} 2 log p_h / p_h)`. -/
theorem at_moser_partial {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {z : ℕ → ℝ}
    (h : ∀ j, z (j + 1) ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) * z j)
    (j : ℕ) :
    z j ≤ z 0 * β ^ (∑ h ∈ range j, 1 / at_moserP a h) *
      exp (∑ h ∈ range j, 2 * Real.log (at_moserP a h) / at_moserP a h) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp := at_moserP_pos ha j
    have hc : 0 ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) := by positivity
    calc z (j + 1) ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) * z j := h j
      _ ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) *
          (z 0 * β ^ (∑ h ∈ range j, 1 / at_moserP a h) *
            exp (∑ h ∈ range j, 2 * Real.log (at_moserP a h) / at_moserP a h)) :=
          mul_le_mul_of_nonneg_left ih hc
      _ = z 0 * β ^ (∑ h ∈ range (j + 1), 1 / at_moserP a h) *
            exp (∑ h ∈ range (j + 1), 2 * Real.log (at_moserP a h) / at_moserP a h) := by
          rw [sum_range_succ, sum_range_succ, rpow_add hβ, exp_add,
            rpow_def_of_pos hp (2 / at_moserP a j)]
          have : Real.log (at_moserP a j) * (2 / at_moserP a j) =
              2 * Real.log (at_moserP a j) / at_moserP a j := by ring
          rw [this]
          ring

/-- BFY, p. 115 [level (a)]: Moser's iteration, the book's bound. With `p_j = 2aʲ`, `a > 1`,
`β ≥ 1`, `z_j ≥ 0` and `z_{j+1} ≤ β^{1/p_j} p_j^{2/p_j} z_j`,
`z_j ≤ z₀ β^{∑_{h ≥ 0} 1/p_h} exp(∑_{h ≥ 0} 2 log p_h / p_h)` for every `j`. -/
theorem at_moser_bound {a β : ℝ} (ha : 1 < a) (hβ : 1 ≤ β) {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j)
    (h : ∀ j, z (j + 1) ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) * z j)
    (j : ℕ) :
    z j ≤ z 0 * β ^ (∑' h, 1 / at_moserP a h) *
      exp (∑' h, 2 * Real.log (at_moserP a h) / at_moserP a h) := by
  have ha0 : 0 < a := by linarith
  refine (at_moser_partial ha0 (by linarith) h j).trans ?_
  have hp : ∀ h, 0 < at_moserP a h := at_moserP_pos ha0
  have h1 : ∑ h ∈ range j, 1 / at_moserP a h ≤ ∑' h, 1 / at_moserP a h :=
    (at_summable_inv_moserP ha).sum_le_tsum _ fun h _ => (one_div_pos.2 (hp h)).le
  have h2 : ∑ h ∈ range j, 2 * Real.log (at_moserP a h) / at_moserP a h ≤
      ∑' h, 2 * Real.log (at_moserP a h) / at_moserP a h :=
    (at_summable_log_moserP ha).sum_le_tsum _ fun h _ => div_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [at_two_le_moserP ha.le h])))
      (hp h).le
  have hb1 := rpow_le_rpow_of_exponent_le hβ h1
  have hz0 := hz 0
  have hb0 : 0 ≤ β ^ (∑ h ∈ range j, 1 / at_moserP a h) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 hz0) (exp_le_exp.2 h2) (exp_pos _).le
    (mul_nonneg hz0 (by positivity))

/-- BFY, p. 115 [level (a)]: under the hypotheses of `at_moser_bound`, `(z_j)` is bounded. -/
theorem at_moser_bounded {a β : ℝ} (ha : 1 < a) (hβ : 1 ≤ β) {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j)
    (h : ∀ j, z (j + 1) ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) * z j) :
    ∃ B, ∀ j, z j ≤ B :=
  ⟨_, at_moser_bound ha hβ hz h⟩

/-- BFY, (10.37), p. 114 [level (a)]: with `Y = sup_t ∫|π|^p`,
`Z = ∫₀ᵀ (∫|π|^{pn/(n-2)})^{(n-2)/n} dt`, `W = ∫₀ᵀ∫|π|^{p(1+2/n)}` and
`I = ∫₀ᵀ∫|π|^{p-2}(1+|π|²)`, (10.36) `Y + Z ≤ βp²I` and the interpolation inequality
`W ≤ Y^{2/n} Z` give `W ≤ (βp²)^{1+2/n} I^{1+2/n}`. -/
theorem eq_10_37 {n β p Y Z W I : ℝ} (hn : 0 < n) (hβ : 0 ≤ β) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hI : 0 ≤ I) (h36 : Y + Z ≤ β * p ^ 2 * I) (hW : W ≤ Y ^ (2 / n) * Z) :
    W ≤ (β * p ^ 2) ^ (1 + 2 / n) * I ^ (1 + 2 / n) := by
  have hR : 0 ≤ β * p ^ 2 * I := by positivity
  have h1 : Y ^ (2 / n) ≤ (β * p ^ 2 * I) ^ (2 / n) :=
    rpow_le_rpow hY (by linarith) (by positivity)
  have hpos : (1 : ℝ) + 2 / n ≠ 0 := by positivity
  rw [← mul_rpow (by positivity) hI, rpow_add' hR hpos, rpow_one]
  calc W ≤ Y ^ (2 / n) * Z := hW
    _ ≤ (β * p ^ 2 * I) ^ (2 / n) * (β * p ^ 2 * I) :=
        mul_le_mul h1 (by linarith) hZ (by positivity)
    _ = β * p ^ 2 * I * (β * p ^ 2 * I) ^ (2 / n) := by ring

/-- BFY, (10.38), p. 114 [level (a)]: (10.37) in root form,
`W^{1/(p(1+2/n))} ≤ β^{1/p} p^{2/p} I^{1/p}`, i.e.
`‖π‖_{L^{p(1+2/n)}} ≤ β^{1/p} p^{2/p} [∫∫|π|^{p-2}(1+|π|²)]^{1/p}`. -/
theorem eq_10_38 {n β p W I : ℝ} (hn : 0 < n) (hβ : 0 ≤ β) (hp : 0 < p) (hW : 0 ≤ W)
    (hI : 0 ≤ I) (h37 : W ≤ (β * p ^ 2) ^ (1 + 2 / n) * I ^ (1 + 2 / n)) :
    W ^ (1 / (p * (1 + 2 / n))) ≤ β ^ (1 / p) * p ^ (2 / p) * I ^ (1 / p) := by
  have ha : 0 < 1 + 2 / n := by positivity
  have hR : 0 ≤ β * p ^ 2 * I := by positivity
  rw [← mul_rpow (by positivity) hI] at h37
  have h1 : W ^ (1 / (p * (1 + 2 / n))) ≤
      ((β * p ^ 2 * I) ^ (1 + 2 / n)) ^ (1 / (p * (1 + 2 / n))) :=
    rpow_le_rpow hW h37 (by positivity)
  rw [← rpow_mul hR] at h1
  have he : (1 + 2 / n) * (1 / (p * (1 + 2 / n))) = 1 / p := by field_simp
  rw [he, mul_rpow (by positivity) hI, mul_rpow hβ (by positivity)] at h1
  have hp2 : (p ^ 2) ^ (1 / p) = p ^ (2 / p) := by
    rw [← rpow_natCast, ← rpow_mul hp.le]
    congr 1
    push_cast
    ring
  rwa [hp2] at h1

/-- BFY, p. 114 [level (a)]: `A^{(p-2)/p} ≤ max(1, A)` for `A ≥ 0`, `p ≥ 2`. -/
theorem at_rpow_sub_two_div_le_max {A p : ℝ} (hA : 0 ≤ A) (hp : 2 ≤ p) :
    A ^ ((p - 2) / p) ≤ max 1 A := by
  have hp0 : 0 < p := by linarith
  have he0 : 0 ≤ (p - 2) / p := div_nonneg (by linarith) hp0.le
  have he1 : (p - 2) / p ≤ 1 := by rw [div_le_one hp0]; linarith
  rcases le_total A 1 with h | h
  · exact (rpow_le_one hA h he0).trans (le_max_left _ _)
  · calc A ^ ((p - 2) / p) ≤ A ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h he1
      _ = A := rpow_one A
      _ ≤ max 1 A := le_max_right _ _

/-- BFY, p. 114 [level (a)]: `V^{2/p} ≤ max(1, V)` for `V ≥ 0`, `p ≥ 2` (here `V = T|O|`). -/
theorem at_rpow_two_div_le_max {V p : ℝ} (hV : 0 ≤ V) (hp : 2 ≤ p) :
    V ^ (2 / p) ≤ max 1 V := by
  have hp0 : 0 < p := by linarith
  have he0 : 0 ≤ 2 / p := by positivity
  have he1 : 2 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  rcases le_total V 1 with h | h
  · exact (rpow_le_one hV h he0).trans (le_max_left _ _)
  · calc V ^ (2 / p) ≤ V ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h he1
      _ = V := rpow_one V
      _ ≤ max 1 V := le_max_right _ _

/-- BFY, p. 114 [level (a)], corrected: `1 + (T|O|)^{2/p} ≤ 1 + max(1, T|O|)` for `p ≥ 2`; the
book prints `1 + max(1 + T|O|)`. -/
theorem at_p114_corrected {V p : ℝ} (hV : 0 ≤ V) (hp : 2 ≤ p) :
    1 + V ^ (2 / p) ≤ 1 + max 1 V := by
  linarith [at_rpow_two_div_le_max hV hp]

/-- BFY, p. 114 [level (a)]: the printed `1 + max(1 + T|O|)`, read as `1 + (1 + T|O|)`, is also
an upper bound for `1 + (T|O|)^{2/p}` (weaker than the corrected one). -/
theorem at_p114_printed {V p : ℝ} (hV : 0 ≤ V) (hp : 2 ≤ p) :
    1 + V ^ (2 / p) ≤ 1 + (1 + V) := by
  have := at_rpow_two_div_le_max hV hp
  have : max 1 V ≤ 1 + V := max_le (by linarith) (by linarith)
  linarith

/-- BFY, p. 114 [level (a)]: `max(1, A)^{1/p} = max(1, A^{1/p})` for `A ≥ 0`, `p > 0`. -/
theorem at_max_one_rpow {A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) :
    (max 1 A) ^ (1 / p) = max 1 (A ^ (1 / p)) := by
  have he : 0 ≤ 1 / p := by positivity
  rcases le_total A 1 with h | h
  · rw [max_eq_left h, one_rpow, max_eq_left (rpow_le_one hA h he)]
  · rw [max_eq_right h, max_eq_right (one_le_rpow h he)]

/-- BFY, (10.39), p. 114 [level (a)]: if `x ≤ c max(1, y)` and `c ≥ 1`, then
`max(1, x) ≤ c max(1, y)` ("since 1 is smaller than the right-hand side"). -/
theorem eq_10_39 {x y c : ℝ} (hc : 1 ≤ c) (h : x ≤ c * max 1 y) : max 1 x ≤ c * max 1 y :=
  max_le (by nlinarith [le_max_left 1 y]) h

/-- BFY, p. 114 [level (a)]: `β^{1/p} p^{2/p} ≥ 1` for `β ≥ 1`, `p ≥ 1`. -/
theorem at_one_le_moser_factor {β p : ℝ} (hβ : 1 ≤ β) (hp : 1 ≤ p) :
    1 ≤ β ^ (1 / p) * p ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have h1 : 1 ≤ β ^ (1 / p) := one_le_rpow hβ (by positivity)
  have h2 : 1 ≤ p ^ (2 / p) := one_le_rpow hp (by positivity)
  nlinarith

/-- BFY, pp. 114–115 [level (a)]: the step from (10.38) to (10.39) with the constant modified.
If `A_q^{1/q} ≤ β^{1/p} p^{2/p} I^{1/p}` (10.38) and `I ≤ max(1, A_p) C` with `C ≥ 1` (p. 114),
then `max(1, A_q^{1/q}) ≤ (βC)^{1/p} p^{2/p} max(1, A_p^{1/p})`: this is (10.39) with
`β` replaced by `βC`, i.e. `z_{j+1} ≤ (βC)^{1/p_j} p_j^{2/p_j} z_j` for
`z_j = max(1, ‖π‖_{L^{p_j}})`. -/
theorem at_moser_step {β p q Ap Aq I C : ℝ} (hβ : 1 ≤ β) (hp : 2 ≤ p) (hAp : 0 ≤ Ap)
    (hI : 0 ≤ I) (hC : 1 ≤ C) (h38 : Aq ^ (1 / q) ≤ β ^ (1 / p) * p ^ (2 / p) * I ^ (1 / p))
    (hIC : I ≤ max 1 Ap * C) :
    max 1 (Aq ^ (1 / q)) ≤ (β * C) ^ (1 / p) * p ^ (2 / p) * max 1 (Ap ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hM : 0 ≤ max 1 Ap := le_trans zero_le_one (le_max_left _ _)
  have h1 : I ^ (1 / p) ≤ max 1 (Ap ^ (1 / p)) * C ^ (1 / p) := by
    calc I ^ (1 / p) ≤ (max 1 Ap * C) ^ (1 / p) := rpow_le_rpow hI hIC (by positivity)
      _ = max 1 (Ap ^ (1 / p)) * C ^ (1 / p) := by
        rw [mul_rpow hM hC0, at_max_one_rpow hAp hp0]
  have hc : 1 ≤ (β * C) ^ (1 / p) * p ^ (2 / p) :=
    at_one_le_moser_factor (by nlinarith) (by linarith)
  refine eq_10_39 hc ?_
  have hb : 0 ≤ β ^ (1 / p) * p ^ (2 / p) := by positivity
  calc Aq ^ (1 / q) ≤ β ^ (1 / p) * p ^ (2 / p) * I ^ (1 / p) := h38
    _ ≤ β ^ (1 / p) * p ^ (2 / p) * (max 1 (Ap ^ (1 / p)) * C ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left h1 hb
    _ = (β * C) ^ (1 / p) * p ^ (2 / p) * max 1 (Ap ^ (1 / p)) := by
        rw [mul_rpow (by linarith) hC0]; ring

end BFY.AnalyticTechniques

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Energy estimates in time: (10.36) and Proposition 12

Bensoussan, Frehse and Yam (2013), Sections 10.3.1–10.3.2, pp. 110–113.

* (10.35) ⇒ (10.36) [level (a)]: if `J(0) = 0`, `J ≥ 0` and `J' + S ≤ R` on `[0, T]` with
  `S, R ≥ 0` continuous, then `J(t) + ∫₀ᵀ S ≤ 2∫₀ᵀ R` for every `t` ("we deduce easily (modifying
  β)", p. 113; the modification is the factor 2) (`eq_10_36`).
* Proposition 12 [level (b)]: the energy estimate (10.29). Testing (10.28) with `φ = m(t)` gives,
  through the Lions–Magenes formula `d/dt‖m‖²_{L²} = 2⟨ṁ, m⟩` (absent from Mathlib) and the
  ellipticity (10.5), the differential inequality
  `e' + 2α d ≤ 2g √e √d` for `e(t) = ‖m(t)‖²_{L²}`, `d(t) = ‖Dm(t)‖²_{L²}`, `g` a bound for
  `|G̃|`. We take this inequality as the hypothesis and prove the conclusion with Grönwall:
  `e(t) ≤ e(0) e^{(g²/α)t}` (the `L^∞(L²)` part) and
  `α∫₀ᵀ d ≤ e(0)(1 + (g²/α)T e^{(g²/α)T})` (the `L²(W^{1,2})` part) (`prop_10_12`).
  Proved instance (`at_prop12_instance`): `m(x, t) = e^{−t} cos x` solves the heat equation
  `m_t = m_xx` on `(0, π)` with the Neumann condition (`a = 1`, `G = 0`), and its energies
  `e(t) = d(t) = (π/2)e^{−2t}` satisfy the hypothesis with `α = 1`, `g = 0`.
-/

namespace BFY.AnalyticTechniques

open Real Set intervalIntegral

/-- A function with nonpositive derivative within `[0, T]` lies below its value at `0` (helper,
from Mathlib's `image_le_of_deriv_right_le_deriv_boundary`). -/
theorem at_le_of_deriv_nonpos {F F' : ℝ → ℝ} {T : ℝ}
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (F' t) (Icc 0 T) t)
    (hF' : ∀ t ∈ Icc 0 T, F' t ≤ 0) : ∀ t ∈ Icc 0 T, F t ≤ F 0 := by
  intro t ht
  exact image_le_of_deriv_right_le_deriv_boundary (f := F) (B := fun _ => F 0)
    (B' := fun _ => 0) (fun s hs => (hF s hs).continuousWithinAt)
    (fun s hs => BFY.FiniteStateMFG.fsm_hasDerivWithinAt_Ici hs (hF s (Ico_subset_Icc_self hs)))
    le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun s hs => hF' s (Ico_subset_Icc_self hs)) ht

/-- The derivative of `t ↦ ∫₀ᵗ S` within `[0, T]` for continuous `S` (helper). -/
theorem at_hasDerivWithinAt_integral {S : ℝ → ℝ} (hS : Continuous S) (T t : ℝ) :
    HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, S s) (S t) (Icc 0 T) t :=
  (hS.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt

/-- `∫₀ᵗ R ≤ ∫₀ᵀ R` for `R ≥ 0` on `[0, T]`, `t ∈ [0, T]` (helper). -/
theorem at_integral_le_of_nonneg {R : ℝ → ℝ} (hR : Continuous R) {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hR0 : ∀ s ∈ Icc 0 T, 0 ≤ R s) : ∫ s in (0 : ℝ)..t, R s ≤ ∫ s in (0 : ℝ)..T, R s := by
  rw [← integral_add_adjacent_intervals (hR.intervalIntegrable 0 t) (hR.intervalIntegrable t T)]
  have : 0 ≤ ∫ s in t..T, R s :=
    integral_nonneg ht.2 fun s hs => hR0 s ⟨ht.1.trans hs.1, hs.2⟩
  linarith

/-- BFY, (10.36), p. 113 [level (a)]: from (10.35). With `J(t) = ∫|π(t)|^p`,
`S(t) = (∫|π(t)|^{pn/(n−2)})^{(n−2)/n}` and `R(t) = βp²∫|π(t)|^{p−2}(1 + |π(t)|²)`: if `J(0) = 0`,
`J ≥ 0`, `S, R ≥ 0` are continuous and `J' + S ≤ R` on `[0, T]` (10.35), then
`J(t) + ∫₀ᵀ S ≤ 2∫₀ᵀ R` for every `t ∈ [0, T]`, i.e. (10.36) with `β` replaced by `2β`. -/
theorem eq_10_36 {J J' S R : ℝ → ℝ} {T : ℝ} (hJ : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt J (J' t) (Icc 0 T) t) (hJ00 : J 0 = 0) (hJ0 : ∀ t ∈ Icc 0 T, 0 ≤ J t)
    (hS : Continuous S) (hR : Continuous R) (hS0 : ∀ t ∈ Icc 0 T, 0 ≤ S t)
    (hR0 : ∀ t ∈ Icc 0 T, 0 ≤ R t) (h35 : ∀ t ∈ Icc 0 T, J' t + S t ≤ R t) :
    ∀ t ∈ Icc 0 T, J t + ∫ s in (0 : ℝ)..T, S s ≤ 2 * ∫ s in (0 : ℝ)..T, R s := by
  set G : ℝ → ℝ := fun u => J u + (∫ s in (0 : ℝ)..u, S s) - ∫ s in (0 : ℝ)..u, R s
  have hG : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (J' t + S t - R t) (Icc 0 T) t := fun t ht =>
    ((hJ t ht).add (at_hasDerivWithinAt_integral hS T t)).sub
      (at_hasDerivWithinAt_integral hR T t)
  have hle := at_le_of_deriv_nonpos hG fun t ht => by linarith [h35 t ht]
  have hG0 : G 0 = 0 := by simp [G, hJ00]
  have hkey : ∀ t ∈ Icc 0 T, J t + ∫ s in (0 : ℝ)..t, S s ≤ ∫ s in (0 : ℝ)..t, R s :=
    fun t ht => by have := hle t ht; simp only [G, hG0] at this; linarith
  intro t ht
  have hT' : T ∈ Icc 0 T := ⟨ht.1.trans ht.2, le_rfl⟩
  have h1 := hkey t ht
  have h2 := hkey T hT'
  have hSt : 0 ≤ ∫ s in (0 : ℝ)..t, S s :=
    integral_nonneg ht.1 fun s hs => hS0 s ⟨hs.1, hs.2.trans ht.2⟩
  have hRt := at_integral_le_of_nonneg hR ht hR0
  linarith [hJ0 T hT']

/-- BFY, Proposition 12, pp. 110–111 [level (b)]: the energy estimate (10.29). Let
`e(t) = ‖m(t)‖²_{L²}` and `d(t) = ‖Dm(t)‖²_{L²}`. Assume the differential inequality that testing
(10.28) with `φ = m(t)` yields through the Lions–Magenes formula, the ellipticity constant `α` and a
bound `g` for the drift `|G̃|`: `e' + 2αd ≤ 2g√e√d` on `[0, T]`. Then
`‖m(t)‖²_{L²} ≤ ‖m₀‖²_{L²} e^{(g²/α)t}` and `α ∫₀ᵀ ‖Dm‖²_{L²} ≤ ‖m₀‖²(1 + (g²/α)T e^{(g²/α)T})`. -/
theorem prop_10_12 {e e' d : ℝ → ℝ} {α g T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (he : ∀ t ∈ Icc 0 T, HasDerivWithinAt e (e' t) (Icc 0 T) t)
    (he0 : ∀ t ∈ Icc 0 T, 0 ≤ e t) (hd : Continuous d) (hd0 : ∀ t ∈ Icc 0 T, 0 ≤ d t)
    (henergy : ∀ t ∈ Icc 0 T, e' t + 2 * α * d t ≤ 2 * g * √(e t) * √(d t)) :
    (∀ t ∈ Icc 0 T, e t ≤ e 0 * exp (g ^ 2 / α * t)) ∧
      α * ∫ t in (0 : ℝ)..T, d t ≤ e 0 * (1 + g ^ 2 / α * T * exp (g ^ 2 / α * T)) := by
  set k := g ^ 2 / α with hk_def
  have hk : 0 ≤ k := by positivity
  have hαk : α * k = g ^ 2 := by rw [hk_def]; field_simp
  -- Young: `2g√e√d ≤ αd + ke`
  have hY : ∀ t ∈ Icc 0 T, e' t + α * d t ≤ k * e t := by
    intro t ht
    have hse := Real.sq_sqrt (he0 t ht)
    have hsd := Real.sq_sqrt (hd0 t ht)
    have hexp : (α * √(d t) - g * √(e t)) ^ 2 =
        α ^ 2 * d t - α * (2 * g * √(e t) * √(d t)) + g ^ 2 * e t := by
      rw [sub_sq, mul_pow, mul_pow, hse, hsd]; ring
    have h2 : α * (2 * g * √(e t) * √(d t)) ≤ α * (α * d t + k * e t) := by
      have : α * (α * d t + k * e t) = α ^ 2 * d t + g ^ 2 * e t := by
        rw [mul_add, ← mul_assoc α k, hαk]; ring
      nlinarith [sq_nonneg (α * √(d t) - g * √(e t))]
    have h3 := le_of_mul_le_mul_left h2 hα
    linarith [henergy t ht]
  have hbound : ∀ t ∈ Icc 0 T, e t ≤ e 0 * exp (k * t) := by
    have hg := le_gronwallBound_of_liminf_deriv_right_le (f := e) (f' := e') (δ := e 0) (K := k)
      (ε := 0) (a := 0) (b := T) (fun t ht => (he t ht).continuousWithinAt)
      (fun t ht r hr => (BFY.FiniteStateMFG.fsm_hasDerivWithinAt_Ici ht
        (he t (Ico_subset_Icc_self ht))).liminf_right_slope_le hr) le_rfl
      (fun t ht => by
        have := hY t (Ico_subset_Icc_self ht)
        have := hd0 t (Ico_subset_Icc_self ht)
        nlinarith)
    intro t ht
    have := hg t ht
    rwa [gronwallBound_ε0, sub_zero] at this
  refine ⟨hbound, ?_⟩
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  set M := k * (e 0 * exp (k * T)) with hM_def
  have hM : ∀ t ∈ Icc 0 T, k * e t ≤ M := fun t ht =>
    mul_le_mul_of_nonneg_left ((hbound t ht).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hk)) (he0 0 hT0))) hk
  set G : ℝ → ℝ := fun u => e u + α * (∫ s in (0 : ℝ)..u, d s) - M * u
  have hG : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (e' t + α * d t - M * 1) (Icc 0 T) t :=
    fun t ht => ((he t ht).add ((at_hasDerivWithinAt_integral hd T t).const_mul α)).sub
      ((hasDerivWithinAt_id t _).const_mul M)
  have hle := at_le_of_deriv_nonpos hG fun t ht => by linarith [hY t ht, hM t ht]
  have h := hle T ⟨hT, le_rfl⟩
  simp only [G, integral_same, mul_zero, sub_zero, add_zero] at h
  have := he0 T ⟨hT, le_rfl⟩
  have e1 : e 0 * (1 + k * T * exp (k * T)) = e 0 + M * T := by rw [hM_def]; ring
  rw [e1]
  linarith

/-- BFY, Proposition 12, p. 110 [level (b)]: a proved instance of the hypotheses of
`prop_10_12`. On `O = (0, π)`, `m(x, t) = e^{−t} cos x` satisfies `∂ₜm = −m = ∂ₓₓm` (the heat
equation, `a = 1`, `G = 0`) and the Neumann condition `∂ₓm = 0` at `x = 0, π`; its energies
`e(t) = ∫₀^π m² = (π/2)e^{−2t}` and `d(t) = ∫₀^π (∂ₓm)² = (π/2)e^{−2t}` satisfy
`e' + 2·1·d ≤ 2·0·√e√d` (with equality), i.e. the hypothesis with `α = 1`, `g = 0`. -/
theorem at_prop12_instance (T : ℝ) :
    (∀ x t : ℝ, HasDerivAt (fun s => exp (-s) * cos x) (-(exp (-t) * cos x)) t) ∧
    (∀ x t : ℝ, HasDerivAt (fun y => exp (-t) * cos y) (-(exp (-t) * sin x)) x) ∧
    (∀ x t : ℝ, HasDerivAt (fun y => -(exp (-t) * sin y)) (-(exp (-t) * cos x)) x) ∧
    (∀ t : ℝ, -(exp (-t) * sin 0) = 0 ∧ -(exp (-t) * sin Real.pi) = 0) ∧
    (fun t => ∫ x in (0 : ℝ)..Real.pi, (exp (-t) * cos x) ^ 2) =
      (fun t => Real.pi / 2 * exp (-2 * t)) ∧
    (fun t => ∫ x in (0 : ℝ)..Real.pi, (-(exp (-t) * sin x)) ^ 2) =
      (fun t => Real.pi / 2 * exp (-2 * t)) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => Real.pi / 2 * exp (-2 * t))
      (-(Real.pi * exp (-2 * t))) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, -(Real.pi * exp (-2 * t)) + 2 * 1 * (Real.pi / 2 * exp (-2 * t)) ≤
      2 * 0 * √(Real.pi / 2 * exp (-2 * t)) * √(Real.pi / 2 * exp (-2 * t))) := by
  have hsq : ∀ t : ℝ, exp (-t) ^ 2 = exp (-2 * t) := fun t => by
    rw [sq, ← exp_add]; ring_nf
  refine ⟨fun x t => ?_, fun x t => ?_, fun x t => ?_, fun t => ?_, ?_, ?_, fun t _ => ?_,
    fun t _ => ?_⟩
  · have := ((hasDerivAt_neg t).exp).mul_const (cos x)
    simpa using this
  · have := (hasDerivAt_cos x).const_mul (exp (-t))
    simpa using this
  · have := ((hasDerivAt_sin x).const_mul (exp (-t))).neg
    exact this
  · simp
  · funext t
    simp only [mul_pow, intervalIntegral.integral_const_mul, integral_cos_sq, hsq]
    simp
    ring
  · funext t
    simp only [neg_sq, mul_pow, intervalIntegral.integral_const_mul, integral_sin_sq, hsq]
    simp
    ring
  · have := (((hasDerivAt_id' t).const_mul (-2)).exp).const_mul (Real.pi / 2)
    convert this.hasDerivWithinAt using 1
    ring
  · simp only [zero_mul, mul_zero]
    linarith


end BFY.AnalyticTechniques

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Proposition 13: the `L^∞` bound by Moser's iteration

Bensoussan, Frehse and Yam (2013), Section 10.3.2, pp. 111–115. Proposition 13 bounds the
solution `π = m − m̃` of (10.34) in `L^∞(O × (0, T))` by testing with `|π|^{p−2}π`, estimating, and
iterating over `p_j = 2aʲ`, `a = 1 + 2/n`.

Level (a) here: the elementary inequalities of the proof.
* Young's absorption ("by standard estimation", p. 112), pointwise and integrated
  (`at_young_pointwise`, `prop_13_young`);
* the chain-rule identity `|D|π||²|π|^{p−2} = (4/p²)|D(|π|^{p/2})|²` for a smooth positive
  function (`prop_13_chain_rule`);
* Hölder's inequality, from Mathlib's `integral_mul_le_Lp_mul_Lq_of_nonneg`, in the two forms the
  proof uses: `∫|π|^{p−2} ≤ (∫|π|^p)^{(p−2)/p} (T|O|)^{2/p}` (`prop_13_holder`, p. 114) and the
  interpolation inequality before (10.37) (`prop_13_interpolation`, for one time slice, and
  `prop_13_interpolation_time`, integrated in time with the supremum);
* the bound `∫|π|^{p−2}(1 + |π|²) ≤ max(1, ∫|π|^p)(1 + max(1, T|O|))` of p. 114
  (`prop_13_holder_max`);
* "letting `j → ∞`" (p. 115): bounded `L^{p_j}` norms with `p_j → ∞` on a finite measure space
  bound the function almost everywhere (`at_ae_le_of_lp_bounded`).

Level (b): Proposition 13 itself (`prop_10_13`). The energy inequality (10.35) comes from testing
the weak form (10.34) with `|π|^{p−2}π`, which needs the chain rule in Sobolev spaces and the
Sobolev–Poincaré inequality on `O`, neither available in Mathlib; time integration turns it into
(10.36) (`eq_10_36` in `BFYAnalyticTechniques.Energy`), and with the interpolation inequality
into (10.37) (`eq_10_37`; the whole chain for real functions of time is
`eq_10_37_of_10_35`). We take (10.37) for every `p_j` as the hypothesis, on a finite
measure space standing for `O × (0, T)` (so `T|O|` is its total mass), and prove the conclusion:
`|π| ≤ max(1, ‖π‖_{L²}) (β(1 + max(1, T|O|)))^{∑ 1/p_h} exp(∑ 2 log p_h/p_h)` almost everywhere.
The hypotheses hold for every constant function on a probability space (`at_prop13_instance`).

The book assumes "the assumptions of Proposition 14", which is stated after Proposition 13 and uses
its conclusion; the intended hypotheses are those of Proposition 12 with `m₀ ∈ L^∞` (see the
corrections).
-/

namespace BFY.AnalyticTechniques

open MeasureTheory Real Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `f ∈ L^P` from integrability of `f^P` for a nonnegative `f` (helper for Hölder). -/
theorem at_memLp_of_integrable_rpow {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) {P : ℝ} (hP : 0 < P) (hi : Integrable (fun x => f x ^ P) μ) :
    MemLp f (ENNReal.ofReal P) μ := by
  have hq0 : ENNReal.ofReal P ≠ 0 := by simpa using hP
  refine (memLp_norm_rpow_iff hf hq0 ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.div_self hq0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable]
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 x), ENNReal.toReal_ofReal hP.le]

/-- BFY, p. 112 [level (a)]: Young's absorption, pointwise:
`c(r + 1)g ≤ (α/2)g² + (c²/α)(1 + r²)` for `α > 0` (`r = |π|`, `g = |D|π||`). -/
theorem at_young_pointwise {α c r g : ℝ} (hα : 0 < α) :
    c * (r + 1) * g ≤ α / 2 * g ^ 2 + c ^ 2 / α * (1 + r ^ 2) := by
  have h1 : c * (r + 1) * g ≤ α / 2 * g ^ 2 + c ^ 2 / (2 * α) * (r + 1) ^ 2 := by
    have h : 0 ≤ (α * g - c * (r + 1)) ^ 2 / (2 * α) := by positivity
    have e : α / 2 * g ^ 2 + c ^ 2 / (2 * α) * (r + 1) ^ 2 - c * (r + 1) * g =
        (α * g - c * (r + 1)) ^ 2 / (2 * α) := by field_simp; ring
    linarith
  have h2 : c ^ 2 / (2 * α) * (r + 1) ^ 2 ≤ c ^ 2 / α * (1 + r ^ 2) := by
    have e : c ^ 2 / α * (1 + r ^ 2) - c ^ 2 / (2 * α) * (r + 1) ^ 2 =
        c ^ 2 / (2 * α) * (r - 1) ^ 2 := by field_simp; ring
    have : 0 ≤ c ^ 2 / (2 * α) * (r - 1) ^ 2 := by positivity
    linarith
  linarith

/-- BFY, p. 112 [level (a)]: Young's absorption ("by standard estimation"). If
`(1/p) J' + (p−1)α ∫ g²r^{p−2} ≤ (p−1)c ∫ r^{p−2}(r+1)g` (the inequality after testing (10.34) with
`|π|^{p−2}π`, with `r = |π|`, `g = |D|π||`), then
`(1/p) J' + (p−1)(α/2) ∫ g²r^{p−2} ≤ (p−1)(c²/α) ∫ r^{p−2}(1 + r²)`. -/
theorem prop_13_young {r g : α → ℝ} {p α c D : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    (hr : ∀ x, 0 ≤ r x)
    (hi1 : Integrable (fun x => c * (r x ^ (p - 2) * (r x + 1) * g x)) μ)
    (hi2 : Integrable (fun x => g x ^ 2 * r x ^ (p - 2)) μ)
    (hi3 : Integrable (fun x => r x ^ (p - 2) * (1 + r x ^ 2)) μ)
    (h : 1 / p * D + (p - 1) * α * ∫ x, g x ^ 2 * r x ^ (p - 2) ∂μ ≤
      (p - 1) * c * ∫ x, r x ^ (p - 2) * (r x + 1) * g x ∂μ) :
    1 / p * D + (p - 1) * (α / 2) * ∫ x, g x ^ 2 * r x ^ (p - 2) ∂μ ≤
      (p - 1) * (c ^ 2 / α) * ∫ x, r x ^ (p - 2) * (1 + r x ^ 2) ∂μ := by
  have hmono : ∫ x, c * (r x ^ (p - 2) * (r x + 1) * g x) ∂μ ≤
      ∫ x, (α / 2 * (g x ^ 2 * r x ^ (p - 2)) +
        c ^ 2 / α * (r x ^ (p - 2) * (1 + r x ^ 2))) ∂μ := by
    refine integral_mono hi1 ((hi2.const_mul _).add (hi3.const_mul _)) fun x => ?_
    have hrp : 0 ≤ r x ^ (p - 2) := rpow_nonneg (hr x) _
    have := mul_le_mul_of_nonneg_left (at_young_pointwise (c := c) (r := r x) (g := g x) hα) hrp
    simp only
    nlinarith
  rw [integral_add (hi2.const_mul _) (hi3.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hmono
  have hp1 : 0 ≤ p - 1 := by linarith
  have := mul_le_mul_of_nonneg_left hmono hp1
  nlinarith

/-- BFY, p. 112 [level (a)]: the chain-rule identity `|D|π||²|π|^{p−2} = (4/p²)|D|π|^{p/2}|²`,
for a function `f > 0` differentiable at `x`: the derivative of `f^{p/2}` is
`(p/2) f^{p/2−1} Df`, and `‖Df‖² f^{p−2} = (4/p²)‖D(f^{p/2})‖²`. -/
theorem prop_13_chain_rule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E} {p : ℝ} (hf : HasFDerivAt f f' x) (hfx : 0 < f x) (hp : 0 < p) :
    HasFDerivAt (fun y => f y ^ (p / 2)) ((p / 2 * f x ^ (p / 2 - 1)) • f') x ∧
      ‖f'‖ ^ 2 * f x ^ (p - 2) = 4 / p ^ 2 * ‖(p / 2 * f x ^ (p / 2 - 1)) • f'‖ ^ 2 := by
  refine ⟨hf.rpow_const (Or.inl hfx.ne'), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, mul_pow]
  have h2 : (f x ^ (p / 2 - 1)) ^ 2 = f x ^ (p - 2) := by
    rw [← rpow_natCast, ← rpow_mul hfx.le]
    congr 1
    push_cast
    ring
  rw [h2]
  field_simp
  ring

/-- BFY, p. 114 [level (a)]: Hölder's inequality
`∫|π|^{p−2} ≤ (∫|π|^p)^{(p−2)/p} (T|O|)^{2/p}` on a finite measure space of total mass
`T|O|`, for `p > 2`. -/
theorem prop_13_holder [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 2 < p) (hi : Integrable (fun x => f x ^ p) μ) :
    ∫ x, f x ^ (p - 2) ∂μ ≤ (∫ x, f x ^ p ∂μ) ^ ((p - 2) / p) * μ.real Set.univ ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < (p - 2) / p := div_pos (by linarith) hp0
  have hb : 0 < 2 / p := by positivity
  have hab : (p - 2) / p + 2 / p = 1 := by field_simp; ring
  have hH := holderConjugate_one_div ha hb hab
  have hF0 : ∀ x, 0 ≤ f x ^ (p - 2) := fun x => rpow_nonneg (hf0 x) _
  have hFP : ∀ x, (f x ^ (p - 2)) ^ (1 / ((p - 2) / p)) = f x ^ p := fun x => by
    rw [← rpow_mul (hf0 x)]
    congr 1
    have : p - 2 ≠ 0 := by linarith
    field_simp
  have hFm : MemLp (fun x => f x ^ (p - 2)) (ENNReal.ofReal (1 / ((p - 2) / p))) μ := by
    refine at_memLp_of_integrable_rpow (hf.aemeasurable.pow_const _).aestronglyMeasurable hF0
      (by positivity) ?_
    simpa only [hFP] using hi
  have hGm : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal (1 / (2 / p))) μ := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hH (Eventually.of_forall hF0)
    (Eventually.of_forall fun _ => zero_le_one) hFm hGm
  simp only [mul_one, one_rpow, integral_const, smul_eq_mul, one_div_one_div, hFP] at h
  exact h

/-- BFY, p. 113 [level (a)]: the interpolation inequality before (10.37), for one time slice:
for `n > 2`, `∫|π|^{p(1+2/n)} ≤ (∫|π|^p)^{2/n} (∫|π|^{pn/(n−2)})^{(n−2)/n}`
(Hölder with exponents `n/(n−2)` and `n/2`). -/
theorem prop_13_interpolation {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hf0 : ∀ x, 0 ≤ f x)
    {p n : ℝ} (hp : 0 < p) (hn : 2 < n) (hi1 : Integrable (fun x => f x ^ p) μ)
    (hi2 : Integrable (fun x => f x ^ (p * n / (n - 2))) μ) :
    ∫ x, f x ^ (p * (1 + 2 / n)) ∂μ ≤
      (∫ x, f x ^ p ∂μ) ^ (2 / n) * (∫ x, f x ^ (p * n / (n - 2)) ∂μ) ^ ((n - 2) / n) := by
  have hn0 : 0 < n := by linarith
  have ha : 0 < (n - 2) / n := div_pos (by linarith) hn0
  have hb : 0 < 2 / n := by positivity
  have hab : (n - 2) / n + 2 / n = 1 := by field_simp; ring
  have hH := holderConjugate_one_div ha hb hab
  have hF0 : ∀ x, 0 ≤ f x ^ p := fun x => rpow_nonneg (hf0 x) _
  have hG0 : ∀ x, 0 ≤ f x ^ (2 * p / n) := fun x => rpow_nonneg (hf0 x) _
  have hFP : ∀ x, (f x ^ p) ^ (1 / ((n - 2) / n)) = f x ^ (p * n / (n - 2)) := fun x => by
    rw [← rpow_mul (hf0 x)]
    congr 1
    have : n - 2 ≠ 0 := by linarith
    field_simp
  have hGQ : ∀ x, (f x ^ (2 * p / n)) ^ (1 / (2 / n)) = f x ^ p := fun x => by
    rw [← rpow_mul (hf0 x)]
    congr 1
    field_simp
  have hFm : MemLp (fun x => f x ^ p) (ENNReal.ofReal (1 / ((n - 2) / n))) μ := by
    refine at_memLp_of_integrable_rpow (hf.aemeasurable.pow_const _).aestronglyMeasurable hF0
      (by positivity) ?_
    simpa only [hFP] using hi2
  have hGm : MemLp (fun x => f x ^ (2 * p / n)) (ENNReal.ofReal (1 / (2 / n))) μ := by
    refine at_memLp_of_integrable_rpow (hf.aemeasurable.pow_const _).aestronglyMeasurable hG0
      (by positivity) ?_
    simpa only [hGQ] using hi1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hH (Eventually.of_forall hF0)
    (Eventually.of_forall hG0) hFm hGm
  simp only [hFP, hGQ, one_div_one_div] at h
  have hprod : ∀ x, f x ^ p * f x ^ (2 * p / n) = f x ^ (p * (1 + 2 / n)) := fun x => by
    rw [← rpow_add' (hf0 x) (by positivity)]
    congr 1
    ring
  simp only [hprod] at h
  linarith [mul_comm ((∫ x, f x ^ (p * n / (n - 2)) ∂μ) ^ ((n - 2) / n))
    ((∫ x, f x ^ p ∂μ) ^ (2 / n))]

/-- BFY, p. 113 [level (a)]: the interpolation inequality before (10.37), integrated in time:
if for each `t ∈ [0, T]`, `w(t) ≤ y(t)^{2/n} z(t)` (the slice inequality
`prop_13_interpolation`), `0 ≤ y(t) ≤ Y` (`Y = sup_t ∫|π(t)|^p`) and `z(t) ≥ 0`, then
`∫₀ᵀ w ≤ Y^{2/n} ∫₀ᵀ z`. -/
theorem prop_13_interpolation_time {w y z : ℝ → ℝ} {T n Y : ℝ} (hT : 0 ≤ T) (hn : 0 < n)
    (hw : IntervalIntegrable w MeasureTheory.volume 0 T)
    (hz : IntervalIntegrable z MeasureTheory.volume 0 T)
    (hslice : ∀ t ∈ Set.Icc 0 T, w t ≤ y t ^ (2 / n) * z t)
    (hy : ∀ t ∈ Set.Icc 0 T, 0 ≤ y t ∧ y t ≤ Y) (hz0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t) :
    ∫ t in (0 : ℝ)..T, w t ≤ Y ^ (2 / n) * ∫ t in (0 : ℝ)..T, z t := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT hw (hz.const_mul _) fun t ht => ?_
  refine (hslice t ht).trans (mul_le_mul_of_nonneg_right ?_ (hz0 t ht))
  exact rpow_le_rpow (hy t ht).1 (hy t ht).2 (by positivity)

/-- BFY, (10.35)–(10.37), pp. 113–114 [level (a)]: the chain from the energy inequality to
(10.37), for real functions of time. With `J(t) = ∫|π(t)|^p` (`J(0) = 0`),
`S(t) = (∫|π(t)|^{pn/(n−2)})^{(n−2)/n}`, `R(t) = βp²∫|π(t)|^{p−2}(1 + |π(t)|²)` and
`W(t) = ∫|π(t)|^{p(1+2/n)}`: if `J' + S ≤ R` on `[0, T]` (10.35) and `W ≤ J^{2/n} S` (the slice
interpolation `prop_13_interpolation`), then `∫₀ᵀ W ≤ (2∫₀ᵀ R)^{1+2/n}`, i.e. (10.37) with `β`
replaced by `2β`. -/
theorem eq_10_37_of_10_35 {J J' S R W : ℝ → ℝ} {T n : ℝ} (hT : 0 ≤ T) (hn : 0 < n)
    (hJ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt J (J' t) (Set.Icc 0 T) t) (hJ00 : J 0 = 0)
    (hJ0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ J t) (hS : Continuous S) (hR : Continuous R)
    (hW : Continuous W) (hS0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ S t) (hR0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ R t)
    (h35 : ∀ t ∈ Set.Icc 0 T, J' t + S t ≤ R t)
    (hslice : ∀ t ∈ Set.Icc 0 T, W t ≤ J t ^ (2 / n) * S t) :
    ∫ t in (0 : ℝ)..T, W t ≤ (2 * ∫ t in (0 : ℝ)..T, R t) ^ (1 + 2 / n) := by
  have h36 := eq_10_36 hJ hJ00 hJ0 hS hR hS0 hR0 h35
  set Rb := 2 * ∫ t in (0 : ℝ)..T, R t with hRb
  have hSint : 0 ≤ ∫ t in (0 : ℝ)..T, S t := intervalIntegral.integral_nonneg hT hS0
  have hT0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hJb : ∀ t ∈ Set.Icc 0 T, J t ≤ Rb := fun t ht => by linarith [h36 t ht]
  have hSb : ∫ t in (0 : ℝ)..T, S t ≤ Rb := by linarith [h36 0 hT0, hJ0 0 hT0]
  have hRb0 : 0 ≤ Rb := hSint.trans hSb
  have h1 := prop_13_interpolation_time hT hn (hW.intervalIntegrable 0 T)
    (hS.intervalIntegrable 0 T) hslice (fun t ht => ⟨hJ0 t ht, hJb t ht⟩) hS0
  have hpos : (1 : ℝ) + 2 / n ≠ 0 := by positivity
  rw [rpow_add' hRb0 hpos, rpow_one]
  calc ∫ t in (0 : ℝ)..T, W t ≤ Rb ^ (2 / n) * ∫ t in (0 : ℝ)..T, S t := h1
    _ ≤ Rb ^ (2 / n) * Rb := mul_le_mul_of_nonneg_left hSb (by positivity)
    _ = Rb * Rb ^ (2 / n) := by ring

/-- BFY, p. 114 [level (a)]: for `p ≥ 2`, on a finite measure space of total mass `V = T|O|`,
`∫|π|^{p−2}(1 + |π|²) ≤ max(1, ∫|π|^p) (1 + max(1, T|O|))`. -/
theorem prop_13_holder_max [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 2 ≤ p) (hi : Integrable (fun x => f x ^ p) μ)
    (hi2 : Integrable (fun x => f x ^ (p - 2)) μ) :
    ∫ x, f x ^ (p - 2) * (1 + f x ^ 2) ∂μ ≤
      max 1 (∫ x, f x ^ p ∂μ) * (1 + max 1 (μ.real Set.univ)) := by
  have hsplit : ∀ x, f x ^ (p - 2) * (1 + f x ^ 2) = f x ^ (p - 2) + f x ^ p := fun x => by
    rw [mul_add, mul_one, ← rpow_natCast, ← rpow_add' (hf0 x) (by norm_num; linarith)]
    norm_num
  simp only [hsplit]
  rw [integral_add hi2 hi]
  set A := ∫ x, f x ^ p ∂μ
  set V := μ.real Set.univ
  have hA0 : 0 ≤ A := integral_nonneg fun x => rpow_nonneg (hf0 x) _
  have hV0 : 0 ≤ V := measureReal_nonneg
  have h1 : ∫ x, f x ^ (p - 2) ∂μ ≤ max 1 A * max 1 V := by
    rcases eq_or_lt_of_le hp with h | h
    · subst h
      simp only [sub_self, rpow_zero, integral_const, smul_eq_mul, mul_one]
      exact (le_max_right 1 V).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · refine (prop_13_holder hf hf0 h hi).trans ?_
      exact mul_le_mul (at_rpow_sub_two_div_le_max hA0 hp) (at_rpow_two_div_le_max hV0 hp)
        (by positivity) (by positivity)
  nlinarith [le_max_right 1 A]

/-- BFY, p. 115 [level (a)]: "letting `j → ∞`". On a finite measure space, if
`(∫|f|^{q_j})^{1/q_j} ≤ B` for exponents `q_j > 0` tending to `∞`, then `|f| ≤ B` almost
everywhere. -/
theorem at_ae_le_of_lp_bounded [IsFiniteMeasure μ] {f : α → ℝ} {q : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hq : ∀ j, 0 < q j) (hqt : Tendsto q atTop atTop)
    (hi : ∀ j, Integrable (fun x => |f x| ^ q j) μ)
    (hbd : ∀ j, (∫ x, |f x| ^ q j ∂μ) ^ (1 / q j) ≤ B) : ∀ᵐ x ∂μ, |f x| ≤ B := by
  -- each level set `{B + δ ≤ |f|}` is null
  have hnull : ∀ δ : ℝ, 0 < δ → μ {x | B + δ ≤ |f x|} = 0 := by
    intro δ hδ
    have hBd : 0 < B + δ := by linarith
    set r := B / (B + δ)
    have hr0 : 0 ≤ r := div_nonneg hB hBd.le
    have hr1 : r < 1 := (div_lt_one hBd).2 (by linarith)
    have hle : ∀ j, μ.real {x | B + δ ≤ |f x|} ≤ r ^ q j := by
      intro j
      have hI0 : 0 ≤ ∫ x, |f x| ^ q j ∂μ := integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _
      have hI : ∫ x, |f x| ^ q j ∂μ ≤ B ^ q j := by
        have := rpow_le_rpow (by positivity) (hbd j) (hq j).le
        rwa [← rpow_mul hI0, one_div_mul_cancel (hq j).ne', rpow_one] at this
      have hcheb := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => rpow_nonneg (abs_nonneg (f x)) (q j)) (hi j)
        ((B + δ) ^ q j)
      have hsub : {x | B + δ ≤ |f x|} ⊆ {x | (B + δ) ^ q j ≤ |f x| ^ q j} := fun x hx =>
        rpow_le_rpow hBd.le hx (hq j).le
      have hpos : 0 < (B + δ) ^ q j := rpow_pos_of_pos hBd _
      have hm := measureReal_mono (μ := μ) hsub
      have : (B + δ) ^ q j * μ.real {x | B + δ ≤ |f x|} ≤ B ^ q j := by
        nlinarith [mul_le_mul_of_nonneg_left hm hpos.le]
      rw [div_rpow hB hBd.le, le_div_iff₀ hpos]
      linarith
    have ht : Tendsto (fun j => r ^ q j) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one r (by linarith) hr1).comp hqt
    have h0 : μ.real {x | B + δ ≤ |f x|} ≤ 0 := ge_of_tendsto' ht hle
    exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)
  have hU : {x | ¬ |f x| ≤ B} ⊆ ⋃ k : ℕ, {x | B + 1 / ((k : ℝ) + 1) ≤ |f x|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_le] at hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
    exact Set.mem_iUnion.2 ⟨k, by simp only [Set.mem_ofPred_eq]; linarith⟩
  rw [ae_iff]
  exact measure_mono_null hU (measure_iUnion_null fun k => hnull _ (by positivity))

/-- BFY, Proposition 13, pp. 112–115 [level (b)]. On a finite measure space (standing for
`O × (0, T)`, total mass `T|O|`), let `a = 1 + 2/n` with `n > 2`, `p_j = 2aʲ`, `β ≥ 1`, and let
`π` have all moments `∫|π|^q`, `q ≥ 0`, finite. If (10.37) holds for every `p_j`,
`∫|π|^{p_j a} ≤ (βp_j²)^a (∫|π|^{p_j−2}(1 + |π|²))^a`, then almost everywhere
`|π| ≤ max(1, ‖π‖_{L²}) (β(1 + max(1, T|O|)))^{∑ 1/p_h} exp(∑ 2 log p_h/p_h)`. -/
theorem prop_10_13 [IsFiniteMeasure μ] {w : α → ℝ} (hw : AEStronglyMeasurable w μ)
    {n β : ℝ} (hn : 2 < n) (hβ : 1 ≤ β)
    (hint : ∀ q : ℝ, 0 ≤ q → Integrable (fun x => |w x| ^ q) μ)
    (h37 : ∀ j : ℕ, ∫ x, |w x| ^ (at_moserP (1 + 2 / n) j * (1 + 2 / n)) ∂μ ≤
      (β * at_moserP (1 + 2 / n) j ^ 2) ^ (1 + 2 / n) *
        (∫ x, |w x| ^ (at_moserP (1 + 2 / n) j - 2) * (1 + |w x| ^ 2) ∂μ) ^ (1 + 2 / n)) :
    ∀ᵐ x ∂μ, |w x| ≤ max 1 ((∫ x, |w x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) *
      (β * (1 + max 1 (μ.real Set.univ))) ^ (∑' h, 1 / at_moserP (1 + 2 / n) h) *
      exp (∑' h, 2 * Real.log (at_moserP (1 + 2 / n) h) / at_moserP (1 + 2 / n) h) := by
  set a : ℝ := 1 + 2 / n with ha_def
  have hn0 : 0 < n := by linarith
  have ha1 : 1 < a := by rw [ha_def]; linarith [div_pos two_pos hn0]
  have ha0 : 0 < a := by linarith
  set p : ℕ → ℝ := at_moserP a with hp_def
  have hp2 : ∀ j, 2 ≤ p j := at_two_le_moserP ha1.le
  have hp0 : ∀ j, 0 < p j := at_moserP_pos ha0
  set V := μ.real Set.univ
  set C : ℝ := 1 + max 1 V with hC_def
  have hC : 1 ≤ C := by rw [hC_def]; linarith [le_max_left 1 V]
  set A : ℕ → ℝ := fun j => ∫ x, |w x| ^ p j ∂μ with hA_def
  have hA0 : ∀ j, 0 ≤ A j := fun j => integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _
  set z : ℕ → ℝ := fun j => max 1 (A j ^ (1 / p j)) with hz_def
  have habs : AEStronglyMeasurable (fun x => |w x|) μ := hw.norm
  -- the step (10.38) ⇒ (10.39)
  have hstep : ∀ j, z (j + 1) ≤ (β * C) ^ (1 / p j) * p j ^ (2 / p j) * z j := by
    intro j
    set I := ∫ x, |w x| ^ (p j - 2) * (1 + |w x| ^ 2) ∂μ
    have hI0 : 0 ≤ I := integral_nonneg fun x =>
      mul_nonneg (rpow_nonneg (abs_nonneg _) _) (by positivity)
    have hIC : I ≤ max 1 (A j) * C :=
      prop_13_holder_max habs (fun x => abs_nonneg _) (hp2 j) (hint _ (hp0 j).le)
        (hint _ (by linarith [hp2 j]))
    have hW0 : 0 ≤ ∫ x, |w x| ^ (p j * a) ∂μ :=
      integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _
    have h38 := eq_10_38 hn0 (by linarith) (hp0 j) hW0 hI0 (h37 j)
    have hsucc : p (j + 1) = p j * a := at_moserP_succ a j
    have h38' : A (j + 1) ^ (1 / p (j + 1)) ≤ β ^ (1 / p j) * p j ^ (2 / p j) * I ^ (1 / p j) := by
      simp only [hA_def, hsucc]
      exact h38
    exact at_moser_step hβ (hp2 j) (hA0 j) hI0 hC h38' hIC
  have hz0 : ∀ j, 0 ≤ z j := fun j => le_trans zero_le_one (le_max_left _ _)
  have hbound := at_moser_bound ha1 (by nlinarith : 1 ≤ β * C) hz0 hstep
  set Bd := z 0 * (β * C) ^ (∑' h, 1 / p h) *
    exp (∑' h, 2 * Real.log (p h) / p h) with hBd
  have hBd0 : 0 ≤ Bd := le_trans (hz0 0) (hbound 0)
  have hqt : Tendsto p atTop atTop := by
    simp only [hp_def]
    exact (tendsto_pow_atTop_atTop_of_one_lt ha1).const_mul_atTop two_pos
  have hfin := at_ae_le_of_lp_bounded (f := w) hBd0 hp0 hqt (fun j => hint _ (hp0 j).le)
    (fun j => (le_max_right _ _).trans (hbound j))
  have hp00 : p 0 = 2 := by simp [hp_def, at_moserP]
  have hz00 : z 0 = max 1 ((∫ x, |w x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) := by
    simp only [hz_def, hA_def, hp00]
  rw [hz00] at hBd
  rw [hBd] at hfin
  exact hfin

/-- BFY, Proposition 13, p. 112 [level (b)]: the hypotheses of `prop_10_13` are satisfiable by a
nonzero function: on any probability space, a constant `π ≡ c` has all moments and satisfies
(10.37) for every `p_j` when `β ≥ 1`. -/
theorem at_prop13_instance [IsProbabilityMeasure μ] (c : ℝ) {n β : ℝ} (hn : 2 < n)
    (hβ : 1 ≤ β) :
    (∀ q : ℝ, 0 ≤ q → Integrable (fun _ : α => |c| ^ q) μ) ∧
    ∀ j : ℕ, ∫ _ : α, |c| ^ (at_moserP (1 + 2 / n) j * (1 + 2 / n)) ∂μ ≤
      (β * at_moserP (1 + 2 / n) j ^ 2) ^ (1 + 2 / n) *
        (∫ _ : α, |c| ^ (at_moserP (1 + 2 / n) j - 2) * (1 + |c| ^ 2) ∂μ) ^ (1 + 2 / n) := by
  refine ⟨fun q _ => integrable_const _, fun j => ?_⟩
  have hn0 : 0 < n := by linarith
  have ha : 0 < 1 + 2 / n := by positivity
  set p := at_moserP (1 + 2 / n) j
  have hp2 : 2 ≤ p := at_two_le_moserP (by linarith [div_pos two_pos hn0]) j
  simp only [integral_const, probReal_univ, one_smul]
  have hc := abs_nonneg c
  have h1 : |c| ^ p ≤ β * p ^ 2 * (|c| ^ (p - 2) * (1 + |c| ^ 2)) := by
    have hsplit : |c| ^ p = |c| ^ (p - 2) * |c| ^ 2 := by
      rw [← rpow_natCast, ← rpow_add' hc (by norm_num; linarith)]
      norm_num
    have hq : 0 ≤ |c| ^ (p - 2) := rpow_nonneg hc _
    have hbp : 1 ≤ β * p ^ 2 := by nlinarith
    rw [hsplit]
    calc |c| ^ (p - 2) * |c| ^ 2 ≤ |c| ^ (p - 2) * (1 + |c| ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hq
      _ ≤ β * p ^ 2 * (|c| ^ (p - 2) * (1 + |c| ^ 2)) :=
          le_mul_of_one_le_left (by positivity) hbp
  rw [rpow_mul hc, ← mul_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow (rpow_nonneg hc _) h1 ha.le

end BFY.AnalyticTechniques

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Maximum principle, positivity, mass and `L^p` bounds on a finite state space

Bensoussan, Frehse and Yam (2013), Sections 10.2.1, 10.3.2, 10.3.4 and 10.4, pp. 102, 111, 116,
118. In the finite-state setting of the tool project `FiniteStateMFG` the operator
`−∂ₜ + A − G̃·D` of the book becomes `−∂ₜ − Q(t)` with `Q(t)` an intensity matrix (the generator
of the controlled chain), and the Fokker–Planck equation becomes `ṁ = mA(t)`.

* A positivity principle for quasi-positive Lipschitz fields (`at_nonneg_of_quasiPositive`), by
  the positive-part device of `fsm_fp_nonneg`; its backward linear case
  `−u̇ = Q(t)u + f(t)`, `f ≥ 0`, `u(T) ≥ 0` ⇒ `u ≥ 0` (`at_bw_nonneg`).
* **Proposition 7** (p. 102). The book's proof ends with
  `|u(x₀, t₀)| ≤ max(sup|u(x, T)|, KT)`, which is false: `u = c + K(T − t)` satisfies
  `−u_t + Au = K` and `|u(T)| = c` but `u(0) = c + KT` (`prop_10_7_printed_false`, in the
  diffusion setting and on one state). The maximum principle gives
  `|u(x, t)| ≤ sup|u(T)| + K(T − t) ≤ sup|u(T)| + KT`, and (10.16) is unaffected. Level (b):
  `at_MaxPrinciple` packages the weak maximum principle the book invokes (for classical solutions
  with the Neumann condition, which needs Hopf's lemma, absent from Mathlib) and `prop_10_7`,
  `prop_10_7_K0` prove the corrected bound from it. Level (a): the finite-state operator
  `−u̇ − Qu` satisfies it (`at_discMaxPrinciple`), giving `prop_10_7_discrete`.
* (10.32) (p. 111) for a doubly stochastic generator (zero row and column sums; the finite-state
  form of (10.31)): `∑ m(t)^p ≤ ∑ m₀^p` for `p ≥ 1` (`eq_10_32_lp`) and
  `0 ≤ m(t) ≤ max m₀` (`eq_10_32`). The intermediate claim `‖m‖_{L^∞(L^p)} ≤ ‖m₀‖_{L^∞}` is false
  (`eq_10_32_printed_false`); it should read `‖m₀‖_{L^p}`.
* Corollary 16 (p. 116): mass conservation and the `L^∞(L¹)` bound (`cor_10_16_discrete`).
* Proposition 18 (p. 118): the regularised forward equation `ṁ = mA + β_ε⁺(m)D` has a solution,
  which is nonnegative and conserves mass (`prop_10_18_discrete`).
-/

namespace BFY.AnalyticTechniques

open Set Matrix BFY.FiniteStateMFG SargentStachurski.ContinuousTime
open scoped NNReal

variable {X : Type*} [Fintype X]

/-- **Positivity for quasi-positive fields** [level (a)]: if `F(t, ·)` is Lipschitz, `F(·, w)`
continuous on `[0, T]`, and `F(t, w)ₓ ≥ 0` whenever `w ≥ 0` and `wₓ = 0`, then every solution of
`ṁ = F(t, m)` with `m(0) ≥ 0` stays nonnegative on `[0, T]`. -/
theorem at_nonneg_of_quasiPositive {F : ℝ → (X → ℝ) → (X → ℝ)} {T : ℝ} (hT : 0 ≤ T)
    {K : ℝ≥0} (hcont : ∀ w, ContinuousOn (F · w) (Icc 0 T))
    (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t))
    (hqp : ∀ t ∈ Icc 0 T, ∀ w : X → ℝ, (∀ y, 0 ≤ w y) → ∀ x, w x = 0 → 0 ≤ F t w x)
    {m : ℝ → X → ℝ} (hm : fsm_IsSol F T m) (h0 : ∀ x, 0 ≤ m 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x := by
  set G : ℝ → (X → ℝ) → (X → ℝ) := fun t w => F t (fsm_pos w) with hG
  have hGc : ∀ w, ContinuousOn (G · w) (Icc 0 T) := fun w => hcont _
  have hGl : ∀ t ∈ Icc 0 T, LipschitzWith K (G t) := fun t ht => by
    have := (hlip t ht).comp fsm_pos_lipschitz
    rwa [mul_one] at this
  obtain ⟨β, hβ0, hβ⟩ := fsm_ode_exists hT hGc hGl (m 0)
  have hβnn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ β t x := by
    intro t ht x
    refine fsm_nonneg_of_deriv (g := fun s => β s x)
      (fun s hs => (hasDerivWithinAt_pi.1 (hβ s hs)) x) (by rw [hβ0]; exact h0 x)
      (fun s hs hneg => ?_) t ht
    exact hqp s hs _ (fun y => le_max_right _ _) x (max_eq_right hneg.le)
  have hβsol : fsm_IsSol F T β := by
    intro t ht
    have h := hβ t ht
    have hp : fsm_pos (β t) = β t := funext fun x => max_eq_left (hβnn t ht x)
    simp only [hG, hp] at h
    exact h
  have heq := fsm_ode_unique hlip hm hβsol hβ0.symm
  intro t ht x
  rw [heq ht]
  exact hβnn t ht x

/-- The backward field `w ↦ −(Q(t)w + f(t))`: `u` solves `−u̇ = Q(t)u + f(t)`. -/
def at_bwField (Q : ℝ → Matrix X X ℝ) (f : ℝ → X → ℝ) (t : ℝ) (w : X → ℝ) : X → ℝ :=
  -(Q t *ᵥ w + f t)

/-- **Comparison for the backward equation** [level (a)]: if `Q(t)` has nonnegative off-diagonal
entries, `Q` and `f` are continuous, `f ≥ 0` and `u(T) ≥ 0`, then the solution of
`−u̇ = Q(t)u + f(t)` is nonnegative on `[0, T]`. -/
theorem at_bw_nonneg {Q : ℝ → Matrix X X ℝ} {f : ℝ → X → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hoff : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ Q t x y)
    (hQ : ∀ x y, ContinuousOn (fun t => Q t x y) (Icc 0 T))
    (hf : ∀ x, ContinuousOn (fun t => f t x) (Icc 0 T)) (hf0 : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ f t x)
    {u : ℝ → X → ℝ} (hu : fsm_IsSol (at_bwField Q f) T u) (hT0 : ∀ x, 0 ≤ u T x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ u t x := by
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  set A : ℝ → Matrix X X ℝ := fun s => (Q (T - s))ᵀ with hA
  have hAc : ∀ x y, ContinuousOn (fun s => A s x y) (Icc 0 T) := fun x y =>
    (hQ y x).comp (continuousOn_const.sub continuousOn_id) hmaps
  obtain ⟨K, hK⟩ := fsm_fpField_lipschitz hAc
  set F : ℝ → (X → ℝ) → (X → ℝ) := fun s w => fsm_fpField A s w + f (T - s) with hF
  have hFc : ∀ w, ContinuousOn (F · w) (Icc 0 T) := fun w =>
    (fsm_fpField_continuousOn hAc w).add (continuousOn_pi.2 fun x =>
      (hf x).comp (continuousOn_const.sub continuousOn_id) hmaps)
  have hFl : ∀ s ∈ Icc 0 T, LipschitzWith K (F s) := fun s hs => by
    have := (hK s hs).add (LipschitzWith.const (f (T - s)))
    rwa [add_zero] at this
  have hv : fsm_IsSol F T (fun s => u (T - s)) := by
    intro s hs
    have h := fsm_hasDerivWithinAt_reverse (α' := fun t => at_bwField Q f t (u t)) hu s hs
    convert h using 1
    simp only [hF, fsm_fpField, hA, vecMul_transpose, at_bwField, neg_neg]
  have hqp : ∀ s ∈ Icc 0 T, ∀ w : X → ℝ, (∀ y, 0 ≤ w y) → ∀ x, w x = 0 → 0 ≤ F s w x := by
    intro s hs w hw x hx
    simp only [hF, fsm_fpField, hA, vecMul_transpose, Pi.add_apply, mulVec, dotProduct]
    refine add_nonneg (Finset.sum_nonneg fun y _ => ?_) (hf0 _ (hmaps hs) x)
    by_cases hxy : x = y
    · rw [← hxy, hx, mul_zero]
    · exact mul_nonneg (hoff _ (hmaps hs) x y hxy) (hw y)
  have hvn := at_nonneg_of_quasiPositive hT hFc hFl hqp hv (by simpa using hT0)
  intro t ht x
  have := hvn (T - t) (hmaps ht) x
  simpa using this

/-- BFY, Proposition 7, p. 102 [level (b)]: the weak maximum principle that the proof of
Proposition 7 invokes, for the linear operator `L = −∂ₜ + A − G̃·D` on admissible functions
(classical `C^{2,1}` solutions with the Neumann condition (10.6)) on `S × [0, T]`: admissible
functions are closed under `w ↦ c + K(T − t) ± w`, `L` maps these to `K ± Lw` (`A` and `G̃·D`
annihilate functions of `t` alone), and `Lw ≥ 0`, `w(T) ≥ 0` imply `w ≥ 0`. -/
structure at_MaxPrinciple (S : Type*) (T : ℝ) where
  /-- The admissible functions. -/
  adm : Set (S → ℝ → ℝ)
  /-- The operator `−∂ₜ + A − G̃·D`. -/
  L : (S → ℝ → ℝ) → S → ℝ → ℝ
  adm_sub : ∀ u ∈ adm, ∀ c K : ℝ, (fun x t => c + K * (T - t) - u x t) ∈ adm
  adm_add : ∀ u ∈ adm, ∀ c K : ℝ, (fun x t => c + K * (T - t) + u x t) ∈ adm
  L_sub : ∀ u ∈ adm, ∀ c K : ℝ, ∀ x, ∀ t ∈ Icc 0 T,
    L (fun x t => c + K * (T - t) - u x t) x t = K - L u x t
  L_add : ∀ u ∈ adm, ∀ c K : ℝ, ∀ x, ∀ t ∈ Icc 0 T,
    L (fun x t => c + K * (T - t) + u x t) x t = K + L u x t
  maxp : ∀ w ∈ adm, (∀ x, ∀ t ∈ Icc 0 T, 0 ≤ L w x t) → (∀ x, 0 ≤ w x T) →
    ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ w x t

/-- BFY, Proposition 7, p. 102 [level (b)], corrected: if `−u_t + Au − G̃·Du = Kσ` with
`|σ| ≤ 1`, i.e. `|Lu| ≤ K`, and `|u(x, T)| ≤ c`, then `|u(x, t)| ≤ c + K(T − t)`. -/
theorem prop_10_7 {S : Type*} {T : ℝ} (P : at_MaxPrinciple S T) {u : S → ℝ → ℝ}
    (hu : u ∈ P.adm) {c K : ℝ} (hL : ∀ x, ∀ t ∈ Icc 0 T, |P.L u x t| ≤ K)
    (hc : ∀ x, |u x T| ≤ c) : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ c + K * (T - t) := by
  intro x t ht
  have h1 := P.maxp _ (P.adm_sub u hu c K)
    (fun y s hs => by rw [P.L_sub u hu c K y s hs]; linarith [(abs_le.1 (hL y s hs)).2])
    (fun y => by simp only [sub_self, mul_zero, add_zero]; linarith [(abs_le.1 (hc y)).2])
    x t ht
  have h2 := P.maxp _ (P.adm_add u hu c K)
    (fun y s hs => by rw [P.L_add u hu c K y s hs]; linarith [(abs_le.1 (hL y s hs)).1])
    (fun y => by simp only [sub_self, mul_zero, add_zero]; linarith [(abs_le.1 (hc y)).1])
    x t ht
  rw [abs_le]
  constructor <;> linarith

/-- BFY, (10.16), p. 102 [level (b)]: `‖u‖_{L^∞(L^∞)} ≤ K₀` with `K₀ = sup|u(T)| + KT`. -/
theorem prop_10_7_K0 {S : Type*} {T : ℝ} (P : at_MaxPrinciple S T) {u : S → ℝ → ℝ}
    (hu : u ∈ P.adm) {c K : ℝ} (hK : 0 ≤ K) (hL : ∀ x, ∀ t ∈ Icc 0 T, |P.L u x t| ≤ K)
    (hc : ∀ x, |u x T| ≤ c) : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ c + K * T := fun x t ht =>
  (prop_10_7 P hu hL hc x t ht).trans (by nlinarith [ht.1])

/-- The admissible functions of the finite-state instance: continuously differentiable in time
on `[0, T]`. -/
def at_discAdm (T : ℝ) : Set (X → ℝ → ℝ) :=
  {u | ∃ u' : X → ℝ → ℝ, (∀ x, ContinuousOn (u' x) (Icc 0 T)) ∧
    ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u x) (u' x t) (Icc 0 T) t}

/-- The finite-state operator `Lu = −u̇ − Q(t)u`. -/
noncomputable def at_discL (Q : ℝ → Matrix X X ℝ) (T : ℝ) (u : X → ℝ → ℝ) (x : X) (t : ℝ) :
    ℝ :=
  -derivWithin (u x) (Icc 0 T) t - ∑ y, Q t x y * u y t

omit [Fintype X] in
/-- The shifted functions `c + K(T − t) ± u` have the derivatives `−K ± u'` (helper). -/
theorem at_hasDerivWithinAt_shift {u : X → ℝ → ℝ} {u' : X → ℝ → ℝ} {T c K σ : ℝ} {x : X}
    {t : ℝ} (h : HasDerivWithinAt (u x) (u' x t) (Icc 0 T) t) :
    HasDerivWithinAt (fun s => c + K * (T - s) + σ * u x s) (-K + σ * u' x t) (Icc 0 T) t := by
  have h2 := (((((hasDerivAt_id' t).hasDerivWithinAt (s := Icc 0 T)).const_sub T).const_mul
    K).const_add c).add (h.const_mul σ)
  convert h2 using 1
  ring

omit [Fintype X] in
/-- The shifted functions are admissible (helper). -/
theorem at_discAdm_shift {T : ℝ} {u : X → ℝ → ℝ} (hu : u ∈ at_discAdm (X := X) T)
    (c K σ : ℝ) : (fun x t => c + K * (T - t) + σ * u x t) ∈ at_discAdm (X := X) T := by
  obtain ⟨u', hc, hd⟩ := hu
  exact ⟨fun x t => -K + σ * u' x t, fun x => continuousOn_const.add
    (continuousOn_const.mul (hc x)), fun x t ht => at_hasDerivWithinAt_shift (hd x t ht)⟩

/-- `L(c + K(T − t) + σu) = K + σLu` for the finite-state operator (helper). -/
theorem at_discL_shift {Q : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 < T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (Q t)) {u : X → ℝ → ℝ}
    (hu : u ∈ at_discAdm (X := X) T) (c K σ : ℝ) (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    at_discL Q T (fun x t => c + K * (T - t) + σ * u x t) x t = K + σ * at_discL Q T u x t := by
  obtain ⟨u', _, hd⟩ := hu
  have hU := uniqueDiffOn_Icc hT t ht
  simp only [at_discL]
  rw [(at_hasDerivWithinAt_shift (c := c) (K := K) (σ := σ) (hd x t ht)).derivWithin hU,
    (hd x t ht).derivWithin hU]
  have hrow := (hgen t ht).2 x
  have e : ∑ y, Q t x y * (c + K * (T - t) + σ * u y t) =
      (c + K * (T - t)) * ∑ y, Q t x y + σ * ∑ y, Q t x y * u y t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, hrow]
  ring

/-- The finite-state weak maximum principle (helper): an admissible `w` with `−ẇ − Qw ≥ 0` and
`w(T) ≥ 0` is nonnegative on `[0, T]`. -/
theorem at_disc_maxp {Q : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 < T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (Q t))
    (hQ : ∀ x y, ContinuousOn (fun t => Q t x y) (Icc 0 T)) {w : X → ℝ → ℝ}
    (hw : w ∈ at_discAdm (X := X) T) (hL : ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ at_discL Q T w x t)
    (hwT : ∀ x, 0 ≤ w x T) : ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ w x t := by
  obtain ⟨w', hc, hd⟩ := hw
  set g : ℝ → X → ℝ := fun t x => -w' x t - ∑ y, Q t x y * w y t with hg
  have hgL : ∀ t ∈ Icc 0 T, ∀ x, g t x = at_discL Q T w x t := fun t ht x => by
    simp only [hg, at_discL, (hd x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
  have hwc : ∀ y, ContinuousOn (w y) (Icc 0 T) := fun y t ht => (hd y t ht).continuousWithinAt
  have hgc : ∀ x, ContinuousOn (fun t => g t x) (Icc 0 T) := fun x =>
    (hc x).neg.sub (continuousOn_finsetSum _ fun y _ => (hQ x y).mul (hwc y))
  have hsol : fsm_IsSol (at_bwField Q g) T (fun t x => w x t) := by
    intro t ht
    refine hasDerivWithinAt_pi.2 fun x => ?_
    convert hd x t ht using 1
    simp only [at_bwField, hg, Pi.neg_apply, Pi.add_apply, mulVec, dotProduct]
    ring
  have h := at_bw_nonneg hT.le (fun t ht x y hxy => (hgen t ht).1 x y hxy) hQ hgc
    (fun t ht x => by rw [hgL t ht x]; exact hL x t ht) hsol hwT
  intro x t ht
  exact h t ht x

/-- BFY, Proposition 7, p. 102 [level (a)]: the finite-state operator `−u̇ − Q(t)u`, with `Q(t)`
an intensity matrix continuous in `t`, satisfies the weak maximum principle `at_MaxPrinciple` on
functions continuously differentiable in time. -/
noncomputable def at_discMaxPrinciple {Q : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 < T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (Q t))
    (hQ : ∀ x y, ContinuousOn (fun t => Q t x y) (Icc 0 T)) : at_MaxPrinciple X T where
  adm := at_discAdm T
  L := at_discL Q T
  adm_sub u hu c K := by
    have := at_discAdm_shift hu c K (-1)
    simpa [neg_one_mul, ← sub_eq_add_neg] using this
  adm_add u hu c K := by
    have := at_discAdm_shift hu c K 1
    simpa using this
  L_sub u hu c K x t ht := by
    have := at_discL_shift hT hgen hu c K (-1) x ht
    simpa [neg_one_mul, ← sub_eq_add_neg] using this
  L_add u hu c K x t ht := by
    have := at_discL_shift hT hgen hu c K 1 x ht
    simpa using this
  maxp w hw hL hwT := at_disc_maxp hT hgen hQ hw hL hwT

/-- BFY, Proposition 7, p. 102 [level (a)], finite-state form, corrected: if `u` is continuously
differentiable in time with derivative `u'`, `|−u' − Q(t)u| ≤ K` on `[0, T]` and `|u(T)| ≤ c`,
then `|u(x, t)| ≤ c + K(T − t)`. -/
theorem prop_10_7_discrete {Q : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 < T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (Q t))
    (hQ : ∀ x y, ContinuousOn (fun t => Q t x y) (Icc 0 T)) {u u' : X → ℝ → ℝ}
    (hc' : ∀ x, ContinuousOn (u' x) (Icc 0 T))
    (hd : ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u x) (u' x t) (Icc 0 T) t) {c K : ℝ}
    (hL : ∀ x, ∀ t ∈ Icc 0 T, |-u' x t - ∑ y, Q t x y * u y t| ≤ K)
    (hc : ∀ x, |u x T| ≤ c) : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ c + K * (T - t) := by
  refine prop_10_7 (at_discMaxPrinciple hT hgen hQ) ⟨u', hc', hd⟩ (fun x t ht => ?_) hc
  change |at_discL Q T u x t| ≤ K
  rw [at_discL, (hd x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
  exact hL x t ht

/-- BFY, Proposition 7, p. 102 [level (a)]: the printed bound
`|u(x₀, t₀)| ≤ max(sup|u(x, T)|, KT)` is false. For `c, K, T > 0`, `u(x, t) = c + K(T − t)`
(any `x ∈ E`) has `∂ₜu = −K` and `Dₓu = 0`, so `−u_t + Au = K = K|Du|² + Kσ` with `σ = 1`, and
`|u(T)| = c`, but `|u(x, 0)| = c + KT > max(c, KT)`. -/
theorem prop_10_7_printed_false {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c K T : ℝ} (hc : 0 < c) (hK : 0 < K) (hT : 0 < T) :
    (∀ t : ℝ, HasDerivAt (fun s => c + K * (T - s)) (-K) t) ∧
    (∀ (t : ℝ) (x : E), HasFDerivAt (fun _ : E => c + K * (T - t)) (0 : E →L[ℝ] ℝ) x) ∧
    |c + K * (T - T)| = c ∧ max c (K * T) < |c + K * (T - 0)| := by
  refine ⟨fun t => ?_, fun t x => hasFDerivAt_const _ x, ?_, ?_⟩
  · have := (((hasDerivAt_id' t).const_sub T).const_mul K).const_add c
    convert this using 1
    ring
  · rw [sub_self, mul_zero, add_zero, abs_of_pos hc]
  · rw [sub_zero, abs_of_pos (by positivity)]
    exact max_lt (by nlinarith) (by linarith)

/-- The finite-state instance with one state and `Q = 0` (helper for the counterexample). -/
noncomputable def at_oneStateMP {T : ℝ} (hT : 0 < T) : at_MaxPrinciple Unit T :=
  at_discMaxPrinciple (X := Unit) (Q := fun _ => 0) hT
    (fun _ _ => ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩) (fun _ _ => continuousOn_const)

/-- BFY, Proposition 7, p. 102 [level (a)]: the counterexample inside the finite-state instance:
on one state with `Q = 0`, `u(t) = c + K(T − t)` is admissible, `|Lu| ≤ K`, `|u(T)| ≤ c`, and
`|u(0)| > max(c, KT)`. -/
theorem prop_10_7_printed_false_discrete {c K T : ℝ} (hc : 0 < c) (hK : 0 < K) (hT : 0 < T) :
    (fun (_ : Unit) t => c + K * (T - t)) ∈ (at_oneStateMP hT).adm ∧
      (∀ x, ∀ t ∈ Icc 0 T, |(at_oneStateMP hT).L (fun _ t => c + K * (T - t)) x t| ≤ K) ∧
      |c + K * (T - T)| ≤ c ∧ max c (K * T) < |c + K * (T - 0)| := by
  have hd : ∀ (x : Unit), ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ((fun (_ : Unit) t => c + K * (T - t)) x) ((fun _ _ => -K) x t)
        (Icc 0 T) t := fun x t _ => by
    have := (((hasDerivAt_id' t).const_sub T).const_mul K).const_add c
    convert this.hasDerivWithinAt using 1
    beta_reduce
    ring
  have h := (prop_10_7_printed_false (E := ℝ) hc hK hT).2.2
  refine ⟨⟨fun _ _ => -K, fun _ => continuousOn_const, hd⟩, fun x t ht => ?_, h.1.le, h.2⟩
  unfold at_oneStateMP at_discMaxPrinciple
  dsimp only
  rw [at_discL, (hd x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
  simp [abs_of_pos hK]

end BFY.AnalyticTechniques

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Bounds for the forward equation on a finite state space: (10.32), Corollary 16, Proposition 18

Bensoussan, Frehse and Yam (2013), Sections 10.3.2, 10.3.4 and 10.4, pp. 111, 116, 118, in the
finite-state setting of `FiniteStateMFG` (forward equation `ṁ = mA(t)`, `A(t)` an intensity
matrix), all at level (a).

* (10.31)–(10.32), p. 111. The condition (10.31) `∑ₖ ∂ₖa_{kl} − G_l = 0` makes the
  Fokker–Planck operator preserve the uniform density; on a finite state space this is a doubly
  stochastic generator (zero row and column sums). Then `∑ₓ m(t)ₓ^p ≤ ∑ₓ m₀ₓ^p` for `p ≥ 1`
  (`eq_10_32_lp`, from `mₓm_y^{p−1} ≤ (1/p)mₓ^p + (1 − 1/p)m_y^p`, `at_vecMul_rpow_le`) and
  `0 ≤ m(t) ≤ max m₀` (`eq_10_32`, directly: `max m₀ − m` solves the same equation). The text's
  intermediate step `‖m‖_{L^∞(L^p)} ≤ ‖m₀‖_{L^∞}` is false (`eq_10_32_printed_false`: two states,
  `A = 0`, `m ≡ 1`, `p = 2`); it should read `‖m₀‖_{L^p}`.
* Corollary 16, p. 116: a solution started at a probability vector stays one, which gives the
  `L^∞(L¹)` bound used in Theorem 15 (`cor_10_16_discrete`).
* Proposition 18, p. 118: the regularised forward equation `ṁ = mA(t) + β_ε⁺(m)D(t)` (the drift
  acting through `β_ε⁺`, as in (10.44)) has a solution on `[0, T]`, which is nonnegative and
  conserves mass (`prop_10_18_discrete`).
-/

namespace BFY.AnalyticTechniques

open Set Matrix BFY.FiniteStateMFG SargentStachurski.ContinuousTime
open scoped NNReal

variable {X : Type*} [Fintype X]

omit [Fintype X] in
/-- Weighted AM–GM for the `L^p` estimate:
`a b^{p−1} ≤ (1/p)a^p + (1 − 1/p)b^p` for `a, b ≥ 0`, `p ≥ 1`. -/
theorem at_young_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a * b ^ (p - 1) ≤ p⁻¹ * a ^ p + (1 - p⁻¹) * b ^ p := by
  have hp0 : 0 < p := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := p⁻¹) (w₂ := 1 - p⁻¹)
    (p₁ := a ^ p) (p₂ := b ^ p) (inv_nonneg.2 hp0.le)
    (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hp)
    (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) (by ring)
  rw [Real.rpow_rpow_inv ha hp0.ne', ← Real.rpow_mul hb] at h
  have e : p * (1 - p⁻¹) = p - 1 := by field_simp
  rwa [e] at h

/-- BFY, (10.32), p. 111 [level (a)], the key inequality: for a doubly stochastic generator `A`
and `w ≥ 0`, `p ≥ 1`, `∑_y (wA)_y · p · w_y^{p−1} ≤ 0`, i.e. `d/dt ∑ m^p ≤ 0`. -/
theorem at_vecMul_rpow_le {A : Matrix X X ℝ} (hA : IsIntensity A) (hcol : ∀ y, ∑ x, A x y = 0)
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {p : ℝ} (hp : 1 ≤ p) :
    ∑ y, (w ᵥ* A) y * p * w y ^ (p - 1) ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have hterm : ∀ x y, A x y * (w x * w y ^ (p - 1)) ≤
      A x y * (p⁻¹ * w x ^ p + (1 - p⁻¹) * w y ^ p) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have : w x * w x ^ (p - 1) = w x ^ p := by
        rw [← Real.rpow_one_add' (hw x) (by linarith)]
        ring_nf
      rw [this]
      apply le_of_eq
      ring
    · exact mul_le_mul_of_nonneg_left (at_young_rpow (hw x) (hw y) hp) (hA.1 x y hxy)
  have hsum : ∑ y, ∑ x, A x y * (p⁻¹ * w x ^ p + (1 - p⁻¹) * w y ^ p) = 0 := by
    have e : ∀ y x, A x y * (p⁻¹ * w x ^ p + (1 - p⁻¹) * w y ^ p) =
        p⁻¹ * w x ^ p * A x y + (1 - p⁻¹) * w y ^ p * A x y := fun y x => by ring
    simp_rw [e, Finset.sum_add_distrib]
    have h1 : ∑ y, ∑ x, p⁻¹ * w x ^ p * A x y = 0 := by
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, hA.2]
    have h2 : ∑ y, ∑ x, (1 - p⁻¹) * w y ^ p * A x y = 0 := by
      simp [← Finset.mul_sum, hcol]
    rw [h1, h2, add_zero]
  have e2 : ∑ y, (w ᵥ* A) y * p * w y ^ (p - 1) =
      p * ∑ y, ∑ x, A x y * (w x * w y ^ (p - 1)) := by
    simp only [vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [e2]
  have : ∑ y, ∑ x, A x y * (w x * w y ^ (p - 1)) ≤ 0 :=
    (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => hterm x y).trans hsum.le
  nlinarith

/-- BFY, (10.32), p. 111 [level (a)]: under (10.31) (a doubly stochastic generator),
`∑ₓ m(t)ₓ^p ≤ ∑ₓ m₀ₓ^p` for every `p ≥ 1`: `‖m(t)‖_{L^p} ≤ ‖m₀‖_{L^p}`. -/
theorem eq_10_32_lp {A : ℝ → Matrix X X ℝ} {T p : ℝ} (hT : 0 ≤ T) (hp : 1 ≤ p)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t)) (hcol : ∀ t ∈ Icc 0 T, ∀ y, ∑ x, A t x y = 0)
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (h0 : ∀ x, 0 ≤ m 0 x) :
    ∀ t ∈ Icc 0 T, ∑ x, m t x ^ p ≤ ∑ x, m 0 x ^ p := by
  have hnn := fsm_fp_nonneg hT hgen hA hm h0
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => ∑ x, m s x ^ p)
      (∑ x, (m t ᵥ* A t) x * p * m t x ^ (p - 1)) (Icc 0 T) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun x _ =>
      ((hasDerivWithinAt_pi.1 (hm t ht)) x).rpow_const (Or.inr hp)
  exact at_le_of_deriv_nonpos hd fun t ht =>
    at_vecMul_rpow_le (hgen t ht) (hcol t ht) (hnn t ht) hp

/-- BFY, (10.32), p. 111 [level (a)]: under (10.31) (a doubly stochastic generator),
`0 ≤ m(t) ≤ M` whenever `0 ≤ m₀ ≤ M`: `‖m‖_{L^∞(L^∞)} ≤ ‖m₀‖_{L^∞}`. -/
theorem eq_10_32 {A : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t)) (hcol : ∀ t ∈ Icc 0 T, ∀ y, ∑ x, A t x y = 0)
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (h0 : ∀ x, 0 ≤ m 0 x) {M : ℝ}
    (hM : ∀ x, m 0 x ≤ M) : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x ∧ m t x ≤ M := by
  have hnn := fsm_fp_nonneg hT hgen hA hm h0
  have hn : fsm_IsSol (fsm_fpField A) T (fun t x => M - m t x) := by
    intro t ht
    have h := (hasDerivWithinAt_const t (Icc 0 T) (fun _ : X => M)).sub (hm t ht)
    convert h using 1
    funext y
    simp only [fsm_fpField, vecMul, dotProduct, Pi.sub_apply, zero_sub, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hcol t ht y, mul_zero, Pi.zero_apply]
  have hn0 := fsm_fp_nonneg hT hgen hA hn fun x => sub_nonneg.2 (hM x)
  intro t ht x
  exact ⟨hnn t ht x, by linarith [hn0 t ht x]⟩

/-- BFY, p. 111 [level (a)]: the printed intermediate bound `‖m‖_{L^∞(L^p)} ≤ ‖m₀‖_{L^∞}` is
false. Two states, `A = 0` (doubly stochastic), `m ≡ 1`: `‖m₀‖_{L^∞} = 1` but
`‖m(t)‖_{L²} = √2 > 1`. -/
theorem eq_10_32_printed_false :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
    let m : ℝ → Fin 2 → ℝ := fun _ _ => 1
    (∀ t, IsIntensity (A t)) ∧ (∀ t y, ∑ x, A t x y = 0) ∧ fsm_IsSol (fsm_fpField A) 1 m ∧
      (∀ x, |m 0 x| ≤ 1) ∧ 1 < (∑ x, m 1 x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  intro A m
  refine ⟨fun _ => ⟨fun _ _ _ => le_rfl, fun _ => by simp [A]⟩, fun _ _ => by simp [A],
    fun t _ => ?_, fun _ => by simp [m], ?_⟩
  · have h := hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (fun _ : Fin 2 => (1 : ℝ))
    convert h using 1
    funext y
    simp [fsm_fpField, A]
  · simp only [m, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-- BFY, Corollary 16, p. 116 [level (a)]: a solution of the forward equation started at a
probability vector has `∑ₓ m(t)ₓ = 1` and `∑ₓ |m(t)ₓ| = 1` for all `t ∈ [0, T]` (mass
conservation, hence the `L^∞(L¹)` bound). -/
theorem cor_10_16_discrete {A : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t))
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (h0 : IsDistribution (m 0)) :
    ∀ t ∈ Icc 0 T, ∑ x, m t x = 1 ∧ ∑ x, |m t x| = 1 := by
  intro t ht
  have hd := fsm_fp_isDistribution hT hgen hA hm h0 t ht
  refine ⟨hd.sum_eq_one, ?_⟩
  rw [← hd.sum_eq_one]
  exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hd.nonneg x)

/-- The componentwise truncation `w ↦ β_ε⁺(w)` is `1`-Lipschitz in the sup norm (helper). -/
theorem at_betaPlusVec_lipschitz {ε : ℝ} (hε : 0 ≤ ε) :
    LipschitzWith 1 (fun w : X → ℝ => fun x => at_betaPlus ε (w x)) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun x => ?_
  rw [Real.dist_eq]
  exact (at_betaPlus_lipschitz hε _ _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist v w x)

/-- BFY, (10.44), p. 117: the finite-state regularised forward field
`m ↦ mA(t) + β_ε⁺(m)D(t)` (diffusion `A`, drift `D` acting on `β_ε⁺(m)`). -/
noncomputable def at_regField (ε : ℝ) (A D : ℝ → Matrix X X ℝ) (t : ℝ) (w : X → ℝ) : X → ℝ :=
  w ᵥ* A t + (fun x => at_betaPlus ε (w x)) ᵥ* D t

/-- BFY, Proposition 18, p. 118 [level (a)], finite-state form: for `ε ≥ 0`, intensity matrices
`A(t)`, `D(t)` continuous on `[0, T]` and `m₀ ≥ 0`, the regularised forward equation
`ṁ = mA(t) + β_ε⁺(m)D(t)`, `m(0) = m₀` has a solution on `[0, T]`; it is nonnegative and
conserves mass (`∑ₓ m(t)ₓ = ∑ₓ m₀ₓ`). -/
theorem prop_10_18_discrete {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) {A D : ℝ → Matrix X X ℝ}
    (hgenA : ∀ t ∈ Icc 0 T, IsIntensity (A t)) (hgenD : ∀ t ∈ Icc 0 T, IsIntensity (D t))
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T))
    (hD : ∀ x y, ContinuousOn (fun t => D t x y) (Icc 0 T)) (m₀ : X → ℝ)
    (h0 : ∀ x, 0 ≤ m₀ x) :
    ∃ m : ℝ → X → ℝ, m 0 = m₀ ∧ fsm_IsSol (at_regField ε A D) T m ∧
      (∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x) ∧ ∀ t ∈ Icc 0 T, ∑ x, m t x = ∑ x, m₀ x := by
  obtain ⟨KA, hKA⟩ := fsm_fpField_lipschitz hA
  obtain ⟨KD, hKD⟩ := fsm_fpField_lipschitz hD
  have hc : ∀ w, ContinuousOn (at_regField ε A D · w) (Icc 0 T) := fun w =>
    (fsm_fpField_continuousOn hA w).add (fsm_fpField_continuousOn hD _)
  have hl : ∀ t ∈ Icc 0 T, LipschitzWith (KA + KD * 1) (at_regField ε A D t) := fun t ht =>
    (hKA t ht).add ((hKD t ht).comp (at_betaPlusVec_lipschitz hε))
  obtain ⟨m, hm0, hm⟩ := fsm_ode_exists hT hc hl m₀
  have hqp : ∀ t ∈ Icc 0 T, ∀ w : X → ℝ, (∀ y, 0 ≤ w y) → ∀ x, w x = 0 →
      0 ≤ at_regField ε A D t w x := by
    intro t ht w hw x hx
    simp only [at_regField, Pi.add_apply, vecMul, dotProduct]
    refine add_nonneg (Finset.sum_nonneg fun y _ => ?_) (Finset.sum_nonneg fun y _ => ?_)
    · by_cases hxy : y = x
      · rw [hxy, hx, zero_mul]
      · exact mul_nonneg (hw y) ((hgenA t ht).1 y x hxy)
    · by_cases hxy : y = x
      · rw [hxy, hx, at_betaPlus_of_nonpos ε le_rfl, zero_mul]
      · exact mul_nonneg (at_betaPlus_nonneg hε _) ((hgenD t ht).1 y x hxy)
  refine ⟨m, hm0, hm, at_nonneg_of_quasiPositive hT hc hl hqp hm (by rw [hm0]; exact h0),
    fun t ht => ?_⟩
  rw [← hm0]
  refine fsm_const_of_deriv_zero (g := fun s => ∑ x, m s x) (fun s hs => ?_) t ht
  have h := fsm_hasDerivWithinAt_sum (hm s hs)
  simp only [at_regField, Pi.add_apply, Finset.sum_add_distrib,
    fsm_sum_vecMul_eq_zero (hgenA s hs), fsm_sum_vecMul_eq_zero (hgenD s hs), add_zero] at h
  exact h

end BFY.AnalyticTechniques

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Galerkin step: existence for the forward–backward system (10.50)–(10.51)

Bensoussan, Frehse and Yam (2013), Section 10.4, pp. 120–122. For a fixed number `R` of basis
functions the Galerkin coefficients `c(t)` (of `u`) and `b(t)` (of `m`) solve the coupled system

  `−ċ + Mc = Φ(t, c, b)`, `c(T) = h(b(T))`;  `ḃ + Nb = Ψ(t, c, b)`, `b(0) = b₀`,

backward in `c` and forward in `b`, with `M`, `N` the stiffness matrices
`(D_k(a_{kl}φ_r), D_lφ_ρ)` and `(D_lφ_r, a_{kl}D_kφ_ρ)` and `Φ`, `Ψ`, `h` bounded and continuous
(p. 122: "`Φ(u^R, m^R)` and `Ψ(u^R, m^R)` are bounded by an absolute constant"). The book: "one
uses a fixed-point argument … a map from a compact subset of `(C[0, T])^R × (C[0, T])^R` into
itself. The compactness is provided by the Arzelà–Ascoli theorem. The map is continuous."

Proved here, level (a), on any finite-dimensional real normed space `V` (`V = ℝ^{NR}` in the
book): the system has a solution (`eq_10_50_51`; book form with matrices `eq_10_50_51_matrix`).
The fixed-point map sends a pair `(c̄, b̄)` of continuous functions on `[0, T]` to

  `c(t) = h(b̄(T)) + ∫_T^t (Mc̄ − Φ(s, c̄, b̄)) ds`,  `b(t) = b₀ + ∫₀ᵗ (Ψ(s, c̄, b̄) − Nb̄) ds`,

whose fixed points are exactly the solutions. Departure from the book's map (which solves the two
linear equations with the right-hand sides frozen): ours freezes the linear terms too, and
compensates by the exponential weights `|c(t)| ≤ ρe^{λ(T−t)}`, `|b(t)| ≤ ρe^{λt}` with
`λ = 2(‖M‖ + ‖N‖) + 1`; the set of pairs with these bounds and a common Lipschitz constant is
convex, closed and, by Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`), compact
(`at_galSet_convex`, `at_galSet_isClosed`, `at_galSet_isCompact`); the map sends it into itself
(`at_galMap_mapsTo`) and is continuous on it by uniform continuity of `Φ`, `Ψ`, `h` on compact
sets (`at_galMap_continuousOn`). Schauder's theorem (`DPExtensions.SetValuedFixedPoints.schauder`)
gives the fixed point.
-/

namespace BFY.AnalyticTechniques

open Set Real BoundedContinuousFunction intervalIntegral Metric
open scoped NNReal Interval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The extension of a function on `[0, T]` to `ℝ`, constant outside `[0, T]`. -/
noncomputable def at_ext {T : ℝ} (hT : 0 ≤ T) (f : Icc (0 : ℝ) T →ᵇ V) : ℝ → V :=
  IccExtend hT f

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The extension is continuous (helper). -/
theorem at_ext_continuous {T : ℝ} (hT : 0 ≤ T) (f : Icc (0 : ℝ) T →ᵇ V) :
    Continuous (at_ext hT f) :=
  f.continuous.Icc_extend'

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The extension agrees with `f` on `[0, T]` (helper). -/
theorem at_ext_of_mem {T : ℝ} (hT : 0 ≤ T) (f : Icc (0 : ℝ) T →ᵇ V) {s : ℝ}
    (hs : s ∈ Icc 0 T) : at_ext hT f s = f ⟨s, hs⟩ :=
  IccExtend_of_mem _ _ hs

/-- Primitives of continuous functions are continuous (helper). -/
theorem at_continuous_primitive {g : ℝ → V} (hg : Continuous g) (a : ℝ) :
    Continuous fun b => ∫ x in a..b, g x :=
  continuous_iff_continuousAt.2 fun b =>
    (hg.integral_hasStrictDerivAt a b).hasDerivAt.continuousAt

/-- The integrand `Mc̄ − Φ(s, c̄, b̄)` of the backward equation (10.50). -/
noncomputable def at_galIc {T : ℝ} (hT : 0 ≤ T) (M : V →L[ℝ] V) (Φ : C(ℝ × (V × V), V))
    (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) (s : ℝ) : V :=
  M (at_ext hT f.1 s) - Φ (s, (at_ext hT f.1 s, at_ext hT f.2 s))

/-- The integrand `Ψ(s, c̄, b̄) − Nb̄` of the forward equation (10.51). -/
noncomputable def at_galIb {T : ℝ} (hT : 0 ≤ T) (N : V →L[ℝ] V) (Ψ : C(ℝ × (V × V), V))
    (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) (s : ℝ) : V :=
  Ψ (s, (at_ext hT f.1 s, at_ext hT f.2 s)) - N (at_ext hT f.2 s)

omit [FiniteDimensional ℝ V] in
/-- The integrand of (10.50) is continuous (helper). -/
theorem at_galIc_continuous {T : ℝ} (hT : 0 ≤ T) (M : V →L[ℝ] V) (Φ : C(ℝ × (V × V), V))
    (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) : Continuous (at_galIc hT M Φ f) :=
  (M.continuous.comp (at_ext_continuous hT f.1)).sub (Φ.continuous.comp
    (continuous_id.prodMk ((at_ext_continuous hT f.1).prodMk (at_ext_continuous hT f.2))))

omit [FiniteDimensional ℝ V] in
/-- The integrand of (10.51) is continuous (helper). -/
theorem at_galIb_continuous {T : ℝ} (hT : 0 ≤ T) (N : V →L[ℝ] V) (Ψ : C(ℝ × (V × V), V))
    (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) : Continuous (at_galIb hT N Ψ f) :=
  (Ψ.continuous.comp (continuous_id.prodMk ((at_ext_continuous hT f.1).prodMk
    (at_ext_continuous hT f.2)))).sub (N.continuous.comp (at_ext_continuous hT f.2))

/-- The new backward coefficient `c(t) = h(b̄(T)) + ∫_T^t (Mc̄ − Φ(s, c̄, b̄)) ds`. -/
noncomputable def at_galCf {T : ℝ} (hT : 0 ≤ T) (M : V →L[ℝ] V) (Φ : C(ℝ × (V × V), V))
    (h : C(V, V)) (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) (t : ℝ) : V :=
  h (f.2 ⟨T, right_mem_Icc.2 hT⟩) + ∫ s in T..t, at_galIc hT M Φ f s

/-- The new forward coefficient `b(t) = b₀ + ∫₀ᵗ (Ψ(s, c̄, b̄) − Nb̄) ds`. -/
noncomputable def at_galBf {T : ℝ} (hT : 0 ≤ T) (N : V →L[ℝ] V) (Ψ : C(ℝ × (V × V), V))
    (b₀ : V) (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) (t : ℝ) : V :=
  b₀ + ∫ s in (0 : ℝ)..t, at_galIb hT N Ψ f s

/-- BFY, p. 122: the fixed-point map of the Galerkin step on pairs of continuous functions on
`[0, T]`. -/
noncomputable def at_galMap {T : ℝ} (hT : 0 ≤ T) (M N : V →L[ℝ] V) (Φ Ψ : C(ℝ × (V × V), V))
    (h : C(V, V)) (b₀ : V) (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) :
    (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V) :=
  (mkOfCompact ⟨fun t => at_galCf hT M Φ h f t, (continuous_const.add
    (at_continuous_primitive (at_galIc_continuous hT M Φ f) T)).comp continuous_subtype_val⟩,
   mkOfCompact ⟨fun t => at_galBf hT N Ψ b₀ f t, (continuous_const.add
    (at_continuous_primitive (at_galIb_continuous hT N Ψ f) 0)).comp continuous_subtype_val⟩)

/-- BFY, p. 122: the convex set on which the Galerkin map is a self-map: weighted bounds
`|c(t)| ≤ ρe^{λ(T−t)}`, `|b(t)| ≤ ρe^{λt}` and a common Lipschitz constant `L`. -/
def at_galSet (T ρ lam L : ℝ) : Set ((Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) :=
  {f | (∀ t : Icc (0 : ℝ) T, ‖f.1 t‖ ≤ ρ * exp (lam * (T - t)) ∧ ‖f.2 t‖ ≤ ρ * exp (lam * t)) ∧
    ∀ s t : Icc (0 : ℝ) T,
      ‖f.1 s - f.1 t‖ ≤ L * |(s : ℝ) - t| ∧ ‖f.2 s - f.2 t‖ ≤ L * |(s : ℝ) - t|}

omit [FiniteDimensional ℝ V] in
/-- The Galerkin set is convex (helper). -/
theorem at_galSet_convex {T ρ lam L : ℝ} : Convex ℝ (at_galSet (V := V) T ρ lam L) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun t => ⟨?_, ?_⟩, fun s t => ⟨?_, ?_⟩⟩
  · calc ‖(a • f + b • g).1 t‖ = ‖a • f.1 t + b • g.1 t‖ := rfl
      _ ≤ a * ‖f.1 t‖ + b * ‖g.1 t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (ρ * exp (lam * (T - t))) + b * (ρ * exp (lam * (T - t))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 t).1 ha)
            (mul_le_mul_of_nonneg_left (hg.1 t).1 hb)
      _ = ρ * exp (lam * (T - t)) := by rw [← add_mul, hab, one_mul]
  · calc ‖(a • f + b • g).2 t‖ = ‖a • f.2 t + b • g.2 t‖ := rfl
      _ ≤ a * ‖f.2 t‖ + b * ‖g.2 t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (ρ * exp (lam * t)) + b * (ρ * exp (lam * t)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 t).2 ha)
            (mul_le_mul_of_nonneg_left (hg.1 t).2 hb)
      _ = ρ * exp (lam * t) := by rw [← add_mul, hab, one_mul]
  · calc ‖(a • f + b • g).1 s - (a • f + b • g).1 t‖ =
          ‖a • (f.1 s - f.1 t) + b • (g.1 s - g.1 t)‖ := by
          congr 1
          change a • f.1 s + b • g.1 s - (a • f.1 t + b • g.1 t) = _
          rw [smul_sub, smul_sub]; abel
      _ ≤ a * ‖f.1 s - f.1 t‖ + b * ‖g.1 s - g.1 t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (L * |(s : ℝ) - t|) + b * (L * |(s : ℝ) - t|) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.2 s t).1 ha)
            (mul_le_mul_of_nonneg_left (hg.2 s t).1 hb)
      _ = L * |(s : ℝ) - t| := by rw [← add_mul, hab, one_mul]
  · calc ‖(a • f + b • g).2 s - (a • f + b • g).2 t‖ =
          ‖a • (f.2 s - f.2 t) + b • (g.2 s - g.2 t)‖ := by
          congr 1
          change a • f.2 s + b • g.2 s - (a • f.2 t + b • g.2 t) = _
          rw [smul_sub, smul_sub]; abel
      _ ≤ a * ‖f.2 s - f.2 t‖ + b * ‖g.2 s - g.2 t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (L * |(s : ℝ) - t|) + b * (L * |(s : ℝ) - t|) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.2 s t).2 ha)
            (mul_le_mul_of_nonneg_left (hg.2 s t).2 hb)
      _ = L * |(s : ℝ) - t| := by rw [← add_mul, hab, one_mul]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The Galerkin set is closed (helper). -/
theorem at_galSet_isClosed {T ρ lam L : ℝ} : IsClosed (at_galSet (V := V) T ρ lam L) := by
  have hev : ∀ t : Icc (0 : ℝ) T, Continuous fun g : Icc (0 : ℝ) T →ᵇ V => g t :=
    fun t => (continuous_apply t).comp continuous_coe
  have e : at_galSet (V := V) T ρ lam L =
      (⋂ t : Icc (0 : ℝ) T, {f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V) |
        ‖f.1 t‖ ≤ ρ * exp (lam * (T - t))} ∩ {f | ‖f.2 t‖ ≤ ρ * exp (lam * t)}) ∩
      ⋂ s : Icc (0 : ℝ) T, ⋂ t : Icc (0 : ℝ) T, {f : (Icc (0 : ℝ) T →ᵇ V) ×
        (Icc (0 : ℝ) T →ᵇ V) | ‖f.1 s - f.1 t‖ ≤ L * |(s : ℝ) - t|} ∩
        {f | ‖f.2 s - f.2 t‖ ≤ L * |(s : ℝ) - t|} := by
    ext f
    simp only [at_galSet, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun t => IsClosed.inter ?_ ?_)
    (isClosed_iInter fun s => isClosed_iInter fun t => IsClosed.inter ?_ ?_)
  · exact isClosed_le (continuous_norm.comp ((hev t).comp continuous_fst)) continuous_const
  · exact isClosed_le (continuous_norm.comp ((hev t).comp continuous_snd)) continuous_const
  · exact isClosed_le (continuous_norm.comp (((hev s).comp continuous_fst).sub
      ((hev t).comp continuous_fst))) continuous_const
  · exact isClosed_le (continuous_norm.comp (((hev s).comp continuous_snd).sub
      ((hev t).comp continuous_snd))) continuous_const

/-- The bounded Lipschitz functions on `[0, T]` have compact closure (Arzelà–Ascoli; helper). -/
theorem at_isCompact_closure_lip {T R L : ℝ} :
    IsCompact (closure {g : Icc (0 : ℝ) T →ᵇ V | (∀ t, ‖g t‖ ≤ R) ∧
      ∀ s t : Icc (0 : ℝ) T, ‖g s - g t‖ ≤ L * |(s : ℝ) - t|}) := by
  refine arzela_ascoli (closedBall 0 R) (isCompact_closedBall 0 R) _
    (fun g t hg => mem_closedBall_zero_iff.2 (hg.1 t)) ?_
  refine (LipschitzWith.uniformEquicontinuous _ (Real.toNNReal L) fun g => ?_).equicontinuous
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
  exact (g.2.2 s t).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))

/-- The Galerkin set is compact (helper). -/
theorem at_galSet_isCompact {T ρ lam L : ℝ} (hlam : 0 ≤ lam) :
    IsCompact (at_galSet (V := V) T ρ lam L) := by
  set R := |ρ| * exp (lam * T)
  set A := {g : Icc (0 : ℝ) T →ᵇ V | (∀ t, ‖g t‖ ≤ R) ∧
      ∀ s t : Icc (0 : ℝ) T, ‖g s - g t‖ ≤ L * |(s : ℝ) - t|}
  have hc : IsCompact (closure A ×ˢ closure A) :=
    at_isCompact_closure_lip.prod at_isCompact_closure_lip
  refine hc.of_isClosed_subset at_galSet_isClosed fun f hf => ⟨subset_closure ⟨fun t => ?_,
    fun s t => (hf.2 s t).1⟩, subset_closure ⟨fun t => ?_, fun s t => (hf.2 s t).2⟩⟩
  · refine (hf.1 t).1.trans (mul_le_mul (le_abs_self ρ) (exp_le_exp.2 ?_) (exp_pos _).le
      (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith [t.2.1]) hlam
  · refine (hf.1 t).2.trans (mul_le_mul (le_abs_self ρ) (exp_le_exp.2 ?_) (exp_pos _).le
      (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left t.2.2 hlam

/-- `∫_t^T (A e^{λ(T−s)} + B) ds = (A/λ)(e^{λ(T−t)} − 1) + B(T − t)` (helper). -/
theorem at_integral_exp_left {A B lam T t : ℝ} (hlam : lam ≠ 0) :
    ∫ s in t..T, (A * exp (lam * (T - s)) + B) =
      A / lam * (exp (lam * (T - t)) - 1) + B * (T - t) := by
  have hd : ∀ x ∈ uIcc t T, HasDerivAt (fun s => -(A / lam) * exp (lam * (T - s)) + B * s)
      (A * exp (lam * (T - x)) + B) x := by
    intro x _
    have h1 := ((((hasDerivAt_id' x).const_sub T).const_mul lam).exp.const_mul
      (-(A / lam))).add ((hasDerivAt_id' x).const_mul B)
    convert h1 using 1
    field_simp
  have hc : Continuous fun s => A * exp (lam * (T - s)) + B := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable t T)]
  simp only [sub_self, mul_zero, exp_zero]
  ring

/-- `∫₀ᵗ (B + A e^{λs}) ds = Bt + (A/λ)(e^{λt} − 1)` (helper). -/
theorem at_integral_exp_right {A B lam t : ℝ} (hlam : lam ≠ 0) :
    ∫ s in (0 : ℝ)..t, (B + A * exp (lam * s)) = B * t + A / lam * (exp (lam * t) - 1) := by
  have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun s => B * s + A / lam * exp (lam * s))
      (B + A * exp (lam * x)) x := by
    intro x _
    have h1 := ((hasDerivAt_id' x).const_mul B).add
      ((((hasDerivAt_id' x).const_mul lam).exp).const_mul (A / lam))
    convert h1 using 1
    field_simp
  have hc : Continuous fun s => B + A * exp (lam * s) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)]
  simp only [mul_zero, exp_zero]
  ring

/-- BFY, p. 122: the weight `λ = 2(‖M‖ + ‖N‖) + 1` of the Galerkin set. -/
noncomputable def at_galLam (M N : V →L[ℝ] V) : ℝ := 2 * (‖M‖ + ‖N‖) + 1

/-- BFY, p. 122: the radius `ρ = 2(B_h + BT + ‖b₀‖) + 1` of the Galerkin set. -/
noncomputable def at_galRho (T B Bh : ℝ) (b₀ : V) : ℝ := 2 * (Bh + B * T + ‖b₀‖) + 1

/-- BFY, p. 122: the Lipschitz constant `(‖M‖ + ‖N‖)ρe^{λT} + B` of the Galerkin set. -/
noncomputable def at_galLip (T B ρ lam : ℝ) (M N : V →L[ℝ] V) : ℝ :=
  (‖M‖ + ‖N‖) * (ρ * exp (lam * T)) + B

/-- BFY, p. 122 [level (a)]: the Galerkin map sends the set `at_galSet` with the constants
`at_galRho`, `at_galLam`, `at_galLip` into itself ("a map from a compact subset … into
itself"). -/
theorem at_galMap_mapsTo {T : ℝ} (hT : 0 ≤ T) (M N : V →L[ℝ] V) (Φ Ψ : C(ℝ × (V × V), V))
    (h : C(V, V)) (b₀ : V) {B Bh : ℝ} (hΦ : ∀ z, ‖Φ z‖ ≤ B) (hΨ : ∀ z, ‖Ψ z‖ ≤ B)
    (hh : ∀ v, ‖h v‖ ≤ Bh) :
    MapsTo (at_galMap hT M N Φ Ψ h b₀)
      (at_galSet T (at_galRho T B Bh b₀) (at_galLam M N)
        (at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N))
      (at_galSet T (at_galRho T B Bh b₀) (at_galLam M N)
        (at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N)) := by
  set ρ := at_galRho T B Bh b₀ with hρ
  set lam := at_galLam M N with hlam
  set L := at_galLip T B ρ lam M N with hL
  have hB : 0 ≤ B := (norm_nonneg _).trans (hΦ 0)
  have hBh : 0 ≤ Bh := (norm_nonneg _).trans (hh 0)
  have hM := norm_nonneg M
  have hN := norm_nonneg N
  have hlam0 : 0 < lam := by rw [hlam, at_galLam]; positivity
  have hρ0 : 0 < ρ := by rw [hρ, at_galRho]; positivity
  intro f hf
  have he1 : ∀ s ∈ Icc 0 T, ‖at_ext hT f.1 s‖ ≤ ρ * exp (lam * (T - s)) := fun s hs => by
    rw [at_ext_of_mem hT _ hs]; exact (hf.1 ⟨s, hs⟩).1
  have he2 : ∀ s ∈ Icc 0 T, ‖at_ext hT f.2 s‖ ≤ ρ * exp (lam * s) := fun s hs => by
    rw [at_ext_of_mem hT _ hs]; exact (hf.1 ⟨s, hs⟩).2
  have hIc : ∀ s ∈ Icc 0 T, ‖at_galIc hT M Φ f s‖ ≤ ‖M‖ * ρ * exp (lam * (T - s)) + B :=
    fun s hs => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hΦ _))
      rw [mul_assoc]
      exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he1 s hs) hM)
  have hIb : ∀ s ∈ Icc 0 T, ‖at_galIb hT N Ψ f s‖ ≤ B + ‖N‖ * ρ * exp (lam * s) :=
    fun s hs => by
      refine (norm_sub_le _ _).trans (add_le_add (hΨ _) ?_)
      rw [mul_assoc]
      exact (N.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he2 s hs) hN)
  have hE1 : ∀ s ∈ Icc 0 T, exp (lam * (T - s)) ≤ exp (lam * T) := fun s hs =>
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hlam0.le)
  have hE2 : ∀ s ∈ Icc 0 T, exp (lam * s) ≤ exp (lam * T) := fun s hs =>
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hlam0.le)
  have hIcL : ∀ s ∈ Icc 0 T, ‖at_galIc hT M Φ f s‖ ≤ L := fun s hs => by
    refine (hIc s hs).trans ?_
    rw [hL, at_galLip, mul_assoc]
    have := mul_le_mul_of_nonneg_left (hE1 s hs) hρ0.le
    have h1 := mul_le_mul_of_nonneg_left this hM
    have h2 : ‖M‖ * (ρ * exp (lam * T)) ≤ (‖M‖ + ‖N‖) * (ρ * exp (lam * T)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hIbL : ∀ s ∈ Icc 0 T, ‖at_galIb hT N Ψ f s‖ ≤ L := fun s hs => by
    refine (hIb s hs).trans ?_
    rw [hL, at_galLip, mul_assoc]
    have := mul_le_mul_of_nonneg_left (hE2 s hs) hρ0.le
    have h1 := mul_le_mul_of_nonneg_left this hN
    have h2 : ‖N‖ * (ρ * exp (lam * T)) ≤ (‖M‖ + ‖N‖) * (ρ * exp (lam * T)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMl : ‖M‖ / lam ≤ 1 / 2 := by
    rw [div_le_iff₀ hlam0, hlam, at_galLam]; linarith
  have hNl : ‖N‖ / lam ≤ 1 / 2 := by
    rw [div_le_iff₀ hlam0, hlam, at_galLam]; linarith
  have hsub : ∀ s t : Icc (0 : ℝ) T, ∀ x ∈ Ι (t : ℝ) s, x ∈ Icc 0 T := fun s t x hx =>
    uIcc_subset_Icc t.2 s.2 (uIoc_subset_uIcc hx)
  refine ⟨fun t => ⟨?_, ?_⟩, fun s t => ⟨?_, ?_⟩⟩
  · change ‖at_galCf hT M Φ h f t‖ ≤ ρ * exp (lam * (T - t))
    have hint : ‖∫ s in (t : ℝ)..T, at_galIc hT M Φ f s‖ ≤
        ∫ s in (t : ℝ)..T, (‖M‖ * ρ * exp (lam * (T - s)) + B) := by
      refine norm_integral_le_of_norm_le t.2.2 (Filter.Eventually.of_forall fun s hs =>
        hIc s ⟨t.2.1.trans hs.1.le, hs.2⟩) ?_
      exact (by fun_prop : Continuous fun s => ‖M‖ * ρ * exp (lam * (T - s)) + B)
        |>.intervalIntegrable _ _
    rw [at_integral_exp_left hlam0.ne'] at hint
    have hE : 1 ≤ exp (lam * (T - t)) := one_le_exp (mul_nonneg hlam0.le (by linarith [t.2.2]))
    have hk : ‖M‖ * ρ / lam * (exp (lam * (T - t)) - 1) ≤ ρ / 2 * (exp (lam * (T - t)) - 1) := by
      rw [mul_comm ‖M‖ ρ, mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hMl hρ0.le
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hρB : Bh + B * (T - t) ≤ ρ / 2 := by
      rw [hρ, at_galRho]
      nlinarith [norm_nonneg b₀, mul_nonneg hB t.2.1]
    calc ‖at_galCf hT M Φ h f t‖
        ≤ ‖h (f.2 ⟨T, right_mem_Icc.2 hT⟩)‖ + ‖∫ s in T..(t : ℝ), at_galIc hT M Φ f s‖ :=
          norm_add_le _ _
      _ = ‖h (f.2 ⟨T, right_mem_Icc.2 hT⟩)‖ + ‖∫ s in (t : ℝ)..T, at_galIc hT M Φ f s‖ := by
          rw [integral_symm, norm_neg]
      _ ≤ ρ * exp (lam * (T - t)) := by nlinarith [hh (f.2 ⟨T, right_mem_Icc.2 hT⟩)]
  · change ‖at_galBf hT N Ψ b₀ f t‖ ≤ ρ * exp (lam * t)
    have hint : ‖∫ s in (0 : ℝ)..t, at_galIb hT N Ψ f s‖ ≤
        ∫ s in (0 : ℝ)..t, (B + ‖N‖ * ρ * exp (lam * s)) := by
      refine norm_integral_le_of_norm_le t.2.1 (Filter.Eventually.of_forall fun s hs =>
        hIb s ⟨hs.1.le, hs.2.trans t.2.2⟩) ?_
      exact (by fun_prop : Continuous fun s => B + ‖N‖ * ρ * exp (lam * s))
        |>.intervalIntegrable _ _
    rw [at_integral_exp_right hlam0.ne'] at hint
    have hE : 1 ≤ exp (lam * t) := one_le_exp (mul_nonneg hlam0.le t.2.1)
    have hk : ‖N‖ * ρ / lam * (exp (lam * t) - 1) ≤ ρ / 2 * (exp (lam * t) - 1) := by
      rw [mul_comm ‖N‖ ρ, mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hNl hρ0.le
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hρB : ‖b₀‖ + B * t ≤ ρ / 2 := by
      rw [hρ, at_galRho]
      nlinarith [mul_le_mul_of_nonneg_left t.2.2 hB]
    calc ‖at_galBf hT N Ψ b₀ f t‖ ≤ ‖b₀‖ + ‖∫ s in (0 : ℝ)..t, at_galIb hT N Ψ f s‖ :=
          norm_add_le _ _
      _ ≤ ρ * exp (lam * t) := by nlinarith
  · change ‖at_galCf hT M Φ h f s - at_galCf hT M Φ h f t‖ ≤ L * |(s : ℝ) - t|
    have hc := (at_galIc_continuous hT M Φ f).intervalIntegrable (μ := MeasureTheory.volume)
    rw [at_galCf, at_galCf, add_sub_add_left_eq_sub, integral_interval_sub_left (hc _ _) (hc _ _)]
    exact norm_integral_le_of_norm_le_const fun x hx => hIcL x (hsub s t x hx)
  · change ‖at_galBf hT N Ψ b₀ f s - at_galBf hT N Ψ b₀ f t‖ ≤ L * |(s : ℝ) - t|
    have hc := (at_galIb_continuous hT N Ψ f).intervalIntegrable (μ := MeasureTheory.volume)
    rw [at_galBf, at_galBf, add_sub_add_left_eq_sub, integral_interval_sub_left (hc _ _) (hc _ _)]
    exact norm_integral_le_of_norm_le_const fun x hx => hIbL x (hsub s t x hx)


/-- BFY, p. 122 [level (a)]: the Galerkin map is continuous on the set `at_galSet` ("the map
is continuous"), by uniform continuity of `Φ`, `Ψ` and `h` on compact sets. -/
theorem at_galMap_continuousOn {T : ℝ} (hT : 0 ≤ T) (M N : V →L[ℝ] V)
    (Φ Ψ : C(ℝ × (V × V), V)) (h : C(V, V)) (b₀ : V) {ρ lam L : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn (at_galMap hT M N Φ Ψ h b₀) (at_galSet T ρ lam L) := by
  set R := |ρ| * exp (lam * T)
  set S : Set (ℝ × (V × V)) := Icc 0 T ×ˢ (closedBall 0 R ×ˢ closedBall 0 R)
  have hS : IsCompact S :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have uΦ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous Φ.continuous.continuousOn)
  have uΨ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous Ψ.continuous.continuousOn)
  have uh := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : V) R).uniformContinuousOn_of_continuous h.continuous.continuousOn)
  -- values of members of the set lie in the ball of radius `R`
  have hR1 : ∀ f ∈ at_galSet (V := V) T ρ lam L, ∀ t : Icc (0 : ℝ) T, f.1 t ∈ closedBall 0 R :=
    fun f hf t => mem_closedBall_zero_iff.2 ((hf.1 t).1.trans (mul_le_mul (le_abs_self ρ)
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [t.2.1]) hlam)) (exp_pos _).le
      (abs_nonneg _)))
  have hR2 : ∀ f ∈ at_galSet (V := V) T ρ lam L, ∀ t : Icc (0 : ℝ) T, f.2 t ∈ closedBall 0 R :=
    fun f hf t => mem_closedBall_zero_iff.2 ((hf.1 t).2.trans (mul_le_mul (le_abs_self ρ)
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left t.2.2 hlam)) (exp_pos _).le (abs_nonneg _)))
  have hmemS : ∀ f ∈ at_galSet (V := V) T ρ lam L, ∀ s ∈ Icc 0 T,
      (s, (at_ext hT f.1 s, at_ext hT f.2 s)) ∈ S := fun f hf s hs => by
    rw [at_ext_of_mem hT _ hs, at_ext_of_mem hT _ hs]
    exact ⟨hs, hR1 f hf _, hR2 f hf _⟩
  have hsubT : ∀ t : Icc (0 : ℝ) T, ∀ x ∈ Ι (T : ℝ) t, x ∈ Icc 0 T := fun t x hx =>
    uIcc_subset_Icc (right_mem_Icc.2 hT) t.2 (uIoc_subset_uIcc hx)
  have hsub0 : ∀ t : Icc (0 : ℝ) T, ∀ x ∈ Ι (0 : ℝ) t, x ∈ Icc 0 T := fun t x hx =>
    uIcc_subset_Icc (left_mem_Icc.2 hT) t.2 (uIoc_subset_uIcc hx)
  rw [Metric.continuousOn_iff]
  intro f hf ε hε
  set η := ε / (8 * (T + 1)) with hη_def
  have hη : 0 < η := by positivity
  set κ := ‖M‖ + ‖N‖ + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨δ1, hδ1, H1⟩ := uΦ η hη
  obtain ⟨δ2, hδ2, H2⟩ := uΨ η hη
  obtain ⟨δ3, hδ3, H3⟩ := uh (ε / 4) (by positivity)
  set δ := min (min δ1 δ2) (min δ3 (η / κ)) with hδ_def
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun g hg hgf => ?_⟩
  have hd1 : ∀ t : Icc (0 : ℝ) T, dist (g.1 t) (f.1 t) < δ := fun t =>
    lt_of_le_of_lt ((dist_coe_le_dist t).trans (le_max_left _ _)) hgf
  have hd2 : ∀ t : Icc (0 : ℝ) T, dist (g.2 t) (f.2 t) < δ := fun t =>
    lt_of_le_of_lt ((dist_coe_le_dist t).trans (le_max_right _ _)) hgf
  have hδle1 : δ ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδle2 : δ ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδle3 : δ ≤ δ3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδle4 : δ ≤ η / κ := (min_le_right _ _).trans (min_le_right _ _)
  -- closeness of the arguments of `Φ`, `Ψ`
  have harg : ∀ s ∈ Icc 0 T, dist (s, (at_ext hT g.1 s, at_ext hT g.2 s))
      (s, (at_ext hT f.1 s, at_ext hT f.2 s)) < δ := fun s hs => by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, at_ext_of_mem hT _ hs, at_ext_of_mem hT _ hs,
      at_ext_of_mem hT _ hs, at_ext_of_mem hT _ hs]
    exact max_lt hδ (max_lt (hd1 _) (hd2 _))
  have hMκ : ‖M‖ * (η / κ) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ hκ0, hκ]
    nlinarith [norm_nonneg N, norm_nonneg M]
  have hNκ : ‖N‖ * (η / κ) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ hκ0, hκ]
    nlinarith [norm_nonneg N, norm_nonneg M]
  have hIc : ∀ s ∈ Icc 0 T, ‖at_galIc hT M Φ g s - at_galIc hT M Φ f s‖ ≤ 2 * η := by
    intro s hs
    have e : at_galIc hT M Φ g s - at_galIc hT M Φ f s =
        M (at_ext hT g.1 s - at_ext hT f.1 s) -
          (Φ (s, (at_ext hT g.1 s, at_ext hT g.2 s)) - Φ (s, (at_ext hT f.1 s, at_ext hT f.2 s)))
        := by simp only [at_galIc, map_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖M (at_ext hT g.1 s - at_ext hT f.1 s)‖ ≤ η := by
      refine (M.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans hMκ)
      rw [← dist_eq_norm, at_ext_of_mem hT _ hs, at_ext_of_mem hT _ hs]
      exact ((hd1 _).trans_le hδle4).le
    have h2 := H1 _ (hmemS g hg s hs) _ (hmemS f hf s hs) ((harg s hs).trans_le hδle1)
    rw [dist_eq_norm] at h2
    linarith
  have hIb : ∀ s ∈ Icc 0 T, ‖at_galIb hT N Ψ g s - at_galIb hT N Ψ f s‖ ≤ 2 * η := by
    intro s hs
    have e : at_galIb hT N Ψ g s - at_galIb hT N Ψ f s =
        (Ψ (s, (at_ext hT g.1 s, at_ext hT g.2 s)) - Ψ (s, (at_ext hT f.1 s, at_ext hT f.2 s))) -
          N (at_ext hT g.2 s - at_ext hT f.2 s) := by simp only [at_galIb, map_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖N (at_ext hT g.2 s - at_ext hT f.2 s)‖ ≤ η := by
      refine (N.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans hNκ)
      rw [← dist_eq_norm, at_ext_of_mem hT _ hs, at_ext_of_mem hT _ hs]
      exact ((hd2 _).trans_le hδle4).le
    have h2 := H2 _ (hmemS g hg s hs) _ (hmemS f hf s hs) ((harg s hs).trans_le hδle2)
    rw [dist_eq_norm] at h2
    linarith
  have hηT : 2 * η * T ≤ ε / 4 := by
    rw [hη_def]
    rw [show 2 * (ε / (8 * (T + 1))) * T = ε / 4 * (T / (T + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  have hTT : ∀ t : Icc (0 : ℝ) T, |(t : ℝ) - T| ≤ T := fun t => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [t.2.2])]; linarith [t.2.1]
  have hT0 : ∀ t : Icc (0 : ℝ) T, |(t : ℝ) - 0| ≤ T := fun t => by
    rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
  have hc1 : dist (at_galMap hT M N Φ Ψ h b₀ g).1 (at_galMap hT M N Φ Ψ h b₀ f).1 ≤ ε / 2 := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    change dist (at_galCf hT M Φ h g t) (at_galCf hT M Φ h f t) ≤ ε / 2
    have hcg := (at_galIc_continuous hT M Φ g).intervalIntegrable (μ := MeasureTheory.volume)
    have hcf := (at_galIc_continuous hT M Φ f).intervalIntegrable (μ := MeasureTheory.volume)
    rw [dist_eq_norm, at_galCf, at_galCf, add_sub_add_comm, ← integral_sub (hcg _ _) (hcf _ _)]
    refine (norm_add_le _ _).trans ?_
    have h3 := H3 _ (hR2 g hg ⟨T, right_mem_Icc.2 hT⟩) _ (hR2 f hf ⟨T, right_mem_Icc.2 hT⟩)
      ((hd2 ⟨T, right_mem_Icc.2 hT⟩).trans_le hδle3)
    rw [dist_eq_norm] at h3
    have h4 := norm_integral_le_of_norm_le_const fun x hx => hIc x (hsubT t x hx)
    have h5 : 2 * η * |(t : ℝ) - T| ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left (hTT t) (by positivity)).trans hηT
    linarith
  have hb1 : dist (at_galMap hT M N Φ Ψ h b₀ g).2 (at_galMap hT M N Φ Ψ h b₀ f).2 ≤ ε / 2 := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    change dist (at_galBf hT N Ψ b₀ g t) (at_galBf hT N Ψ b₀ f t) ≤ ε / 2
    have hcg := (at_galIb_continuous hT N Ψ g).intervalIntegrable (μ := MeasureTheory.volume)
    have hcf := (at_galIb_continuous hT N Ψ f).intervalIntegrable (μ := MeasureTheory.volume)
    rw [dist_eq_norm, at_galBf, at_galBf, add_sub_add_left_eq_sub,
      ← integral_sub (hcg _ _) (hcf _ _)]
    have h4 := norm_integral_le_of_norm_le_const fun x hx => hIb x (hsub0 t x hx)
    have h5 : 2 * η * |(t : ℝ) - 0| ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left (hT0 t) (by positivity)).trans hηT
    linarith
  rw [Prod.dist_eq]
  exact lt_of_le_of_lt (max_le hc1 hb1) (by linarith)

/-- BFY, (10.50)–(10.51), pp. 121–122 [level (a)]: the Galerkin step. On a finite-dimensional
real normed space `V`, for continuous linear `M`, `N`, bounded continuous `Φ`, `Ψ`, `h` and any
`b₀`, the forward–backward system `−ċ + Mc = Φ(t, c, b)`, `c(T) = h(b(T))`,
`ḃ + Nb = Ψ(t, c, b)`, `b(0) = b₀` has a solution on `[0, T]`. -/
theorem eq_10_50_51 {T : ℝ} (hT : 0 ≤ T) (M N : V →L[ℝ] V) (Φ Ψ : C(ℝ × (V × V), V))
    (h : C(V, V)) (b₀ : V) {B Bh : ℝ} (hΦ : ∀ z, ‖Φ z‖ ≤ B) (hΨ : ∀ z, ‖Ψ z‖ ≤ B)
    (hh : ∀ v, ‖h v‖ ≤ Bh) :
    ∃ c b : ℝ → V, c T = h (b T) ∧ b 0 = b₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt c (M (c t) - Φ (t, (c t, b t))) (Icc 0 T) t ∧
      HasDerivWithinAt b (Ψ (t, (c t, b t)) - N (b t)) (Icc 0 T) t := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hΦ 0)
  have hlam : 0 ≤ at_galLam M N := by rw [at_galLam]; positivity
  have hρ : 0 ≤ at_galRho T B Bh b₀ := by
    rw [at_galRho]; have := (norm_nonneg _).trans (hh 0); positivity
  have hL : 0 ≤ at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N := by
    rw [at_galLip]; positivity
  have h0 : (0 : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) ∈
      at_galSet T (at_galRho T B Bh b₀) (at_galLam M N)
        (at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N) := by
    refine ⟨fun t => ⟨?_, ?_⟩, fun s t => ⟨?_, ?_⟩⟩
    · change ‖(0 : Icc (0 : ℝ) T →ᵇ V) t‖ ≤ _
      rw [BoundedContinuousFunction.coe_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hρ (exp_pos _).le
    · change ‖(0 : Icc (0 : ℝ) T →ᵇ V) t‖ ≤ _
      rw [BoundedContinuousFunction.coe_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hρ (exp_pos _).le
    · change ‖(0 : Icc (0 : ℝ) T →ᵇ V) s - (0 : Icc (0 : ℝ) T →ᵇ V) t‖ ≤ _
      simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_self, norm_zero]
      exact mul_nonneg hL (abs_nonneg _)
    · change ‖(0 : Icc (0 : ℝ) T →ᵇ V) s - (0 : Icc (0 : ℝ) T →ᵇ V) t‖ ≤ _
      simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_self, norm_zero]
      exact mul_nonneg hL (abs_nonneg _)
  have hK := at_galSet_isCompact (V := V) (T := T) (ρ := at_galRho T B Bh b₀)
    (L := at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N) hlam
  have hKc := at_galSet_convex (V := V) (T := T) (ρ := at_galRho T B Bh b₀)
    (lam := at_galLam M N) (L := at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N)
  have hcont := at_galMap_continuousOn hT M N Φ Ψ h b₀ (ρ := at_galRho T B Bh b₀)
    (L := at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N) hlam
  obtain ⟨f, -, hfix⟩ := DPExtensions.SetValuedFixedPoints.schauder hK hKc ⟨0, h0⟩ hcont
    (at_galMap_mapsTo hT M N Φ Ψ h b₀ hΦ hΨ hh)
  have hc1 : ∀ s ∈ Icc 0 T, at_ext hT f.1 s = at_galCf hT M Φ h f s := fun s hs => by
    rw [at_ext_of_mem hT _ hs]
    exact (congrArg (fun p => p.1 ⟨s, hs⟩) hfix).symm
  have hb1 : ∀ s ∈ Icc 0 T, at_ext hT f.2 s = at_galBf hT N Ψ b₀ f s := fun s hs => by
    rw [at_ext_of_mem hT _ hs]
    exact (congrArg (fun p => p.2 ⟨s, hs⟩) hfix).symm
  refine ⟨at_galCf hT M Φ h f, at_galBf hT N Ψ b₀ f, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · rw [at_galCf, integral_same, add_zero, ← hb1 T (right_mem_Icc.2 hT),
      at_ext_of_mem hT _ (right_mem_Icc.2 hT)]
  · rw [at_galBf, integral_same, add_zero]
  · have hd := (((at_galIc_continuous hT M Φ f).integral_hasStrictDerivAt T t).hasDerivAt
      ).const_add (h (f.2 ⟨T, right_mem_Icc.2 hT⟩))
    have e : at_galIc hT M Φ f t =
        M (at_galCf hT M Φ h f t) - Φ (t, (at_galCf hT M Φ h f t, at_galBf hT N Ψ b₀ f t)) := by
      rw [at_galIc, hc1 t ht, hb1 t ht]
    rw [← e]
    exact hd.hasDerivWithinAt
  · have hd := (((at_galIb_continuous hT N Ψ f).integral_hasStrictDerivAt 0 t).hasDerivAt
      ).const_add b₀
    have e : at_galIb hT N Ψ f t =
        Ψ (t, (at_galCf hT M Φ h f t, at_galBf hT N Ψ b₀ f t)) - N (at_galBf hT N Ψ b₀ f t) := by
      rw [at_galIb, hc1 t ht, hb1 t ht]
    rw [← e]
    exact hd.hasDerivWithinAt

/-- BFY, (10.50)–(10.51), p. 121 [level (a)], in the book's matrix form: for matrices `M`, `N`
on `ℝ^X` (`X` finite, e.g. populations × basis functions) and bounded continuous `Φ`, `Ψ`, `h`,
the system `−ċ + Mc = Φ(t, c, b)`, `c(T) = h(b(T))`, `ḃ + Nb = Ψ(t, c, b)`, `b(0) = b₀` has a
solution on `[0, T]`. -/
theorem eq_10_50_51_matrix {X : Type*} [Fintype X] {T : ℝ} (hT : 0 ≤ T)
    (M N : Matrix X X ℝ) (Φ Ψ : C(ℝ × ((X → ℝ) × (X → ℝ)), X → ℝ)) (h : C(X → ℝ, X → ℝ))
    (b₀ : X → ℝ) {B Bh : ℝ} (hΦ : ∀ z, ‖Φ z‖ ≤ B) (hΨ : ∀ z, ‖Ψ z‖ ≤ B)
    (hh : ∀ v, ‖h v‖ ≤ Bh) :
    ∃ c b : ℝ → X → ℝ, c T = h (b T) ∧ b 0 = b₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt c (M.mulVec (c t) - Φ (t, (c t, b t))) (Icc 0 T) t ∧
      HasDerivWithinAt b (Ψ (t, (c t, b t)) - N.mulVec (b t)) (Icc 0 T) t :=
  eq_10_50_51 hT (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M))
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)) Φ Ψ h b₀ hΦ hΨ hh


end BFY.AnalyticTechniques

set_option linter.style.longLine false
#print axioms BFY.AnalyticTechniques.at_beta
#print axioms BFY.AnalyticTechniques.at_betaPlus
#print axioms BFY.AnalyticTechniques.at_Heps
#print axioms BFY.AnalyticTechniques.at_Geps
#print axioms BFY.AnalyticTechniques.at_one_add_pos
#print axioms BFY.AnalyticTechniques.at_abs_beta_le
#print axioms BFY.AnalyticTechniques.at_abs_beta_le_inv
#print axioms BFY.AnalyticTechniques.at_beta_lipschitz
#print axioms BFY.AnalyticTechniques.at_beta_tendsto
#print axioms BFY.AnalyticTechniques.at_sum_abs_beta_le
#print axioms BFY.AnalyticTechniques.at_betaPlus_nonneg
#print axioms BFY.AnalyticTechniques.at_betaPlus_of_nonpos
#print axioms BFY.AnalyticTechniques.at_betaPlus_of_nonneg
#print axioms BFY.AnalyticTechniques.at_betaPlus_eq_beta_pos
#print axioms BFY.AnalyticTechniques.at_betaPlus_lipschitz
#print axioms BFY.AnalyticTechniques.at_betaPlus_mul_negPart
#print axioms BFY.AnalyticTechniques.at_Heps_growth
#print axioms BFY.AnalyticTechniques.at_Heps_bounded
#print axioms BFY.AnalyticTechniques.at_Heps_tendsto
#print axioms BFY.AnalyticTechniques.at_norm_Geps
#print axioms BFY.AnalyticTechniques.at_Geps_sq_growth
#print axioms BFY.AnalyticTechniques.at_Geps_sq_bounded
#print axioms BFY.AnalyticTechniques.at_Geps_tendsto
#print axioms BFY.AnalyticTechniques.at_moserP
#print axioms BFY.AnalyticTechniques.at_moserP_pos
#print axioms BFY.AnalyticTechniques.at_two_le_moserP
#print axioms BFY.AnalyticTechniques.at_moserP_succ
#print axioms BFY.AnalyticTechniques.at_summable_inv_moserP
#print axioms BFY.AnalyticTechniques.at_summable_log_moserP
#print axioms BFY.AnalyticTechniques.at_moser_partial
#print axioms BFY.AnalyticTechniques.at_moser_bound
#print axioms BFY.AnalyticTechniques.at_moser_bounded
#print axioms BFY.AnalyticTechniques.eq_10_37
#print axioms BFY.AnalyticTechniques.eq_10_38
#print axioms BFY.AnalyticTechniques.at_rpow_sub_two_div_le_max
#print axioms BFY.AnalyticTechniques.at_rpow_two_div_le_max
#print axioms BFY.AnalyticTechniques.at_p114_corrected
#print axioms BFY.AnalyticTechniques.at_p114_printed
#print axioms BFY.AnalyticTechniques.at_max_one_rpow
#print axioms BFY.AnalyticTechniques.eq_10_39
#print axioms BFY.AnalyticTechniques.at_one_le_moser_factor
#print axioms BFY.AnalyticTechniques.at_moser_step
#print axioms BFY.AnalyticTechniques.at_le_of_deriv_nonpos
#print axioms BFY.AnalyticTechniques.at_hasDerivWithinAt_integral
#print axioms BFY.AnalyticTechniques.at_integral_le_of_nonneg
#print axioms BFY.AnalyticTechniques.eq_10_36
#print axioms BFY.AnalyticTechniques.prop_10_12
#print axioms BFY.AnalyticTechniques.at_prop12_instance
#print axioms BFY.AnalyticTechniques.at_memLp_of_integrable_rpow
#print axioms BFY.AnalyticTechniques.at_young_pointwise
#print axioms BFY.AnalyticTechniques.prop_13_young
#print axioms BFY.AnalyticTechniques.prop_13_chain_rule
#print axioms BFY.AnalyticTechniques.prop_13_holder
#print axioms BFY.AnalyticTechniques.prop_13_interpolation
#print axioms BFY.AnalyticTechniques.prop_13_interpolation_time
#print axioms BFY.AnalyticTechniques.eq_10_37_of_10_35
#print axioms BFY.AnalyticTechniques.prop_13_holder_max
#print axioms BFY.AnalyticTechniques.at_ae_le_of_lp_bounded
#print axioms BFY.AnalyticTechniques.prop_10_13
#print axioms BFY.AnalyticTechniques.at_prop13_instance
#print axioms BFY.AnalyticTechniques.at_nonneg_of_quasiPositive
#print axioms BFY.AnalyticTechniques.at_bwField
#print axioms BFY.AnalyticTechniques.at_bw_nonneg
#print axioms BFY.AnalyticTechniques.at_MaxPrinciple
#print axioms BFY.AnalyticTechniques.at_MaxPrinciple.mk
#print axioms BFY.AnalyticTechniques.at_MaxPrinciple.adm
#print axioms BFY.AnalyticTechniques.at_MaxPrinciple.L
#print axioms BFY.AnalyticTechniques.at_MaxPrinciple.adm_sub
#print axioms BFY.AnalyticTechniques.at_MaxPrinciple.adm_add
#print axioms BFY.AnalyticTechniques.at_MaxPrinciple.L_sub
#print axioms BFY.AnalyticTechniques.at_MaxPrinciple.L_add
#print axioms BFY.AnalyticTechniques.at_MaxPrinciple.maxp
#print axioms BFY.AnalyticTechniques.prop_10_7
#print axioms BFY.AnalyticTechniques.prop_10_7_K0
#print axioms BFY.AnalyticTechniques.at_discAdm
#print axioms BFY.AnalyticTechniques.at_discL
#print axioms BFY.AnalyticTechniques.at_hasDerivWithinAt_shift
#print axioms BFY.AnalyticTechniques.at_discAdm_shift
#print axioms BFY.AnalyticTechniques.at_discL_shift
#print axioms BFY.AnalyticTechniques.at_disc_maxp
#print axioms BFY.AnalyticTechniques.at_discMaxPrinciple
#print axioms BFY.AnalyticTechniques.prop_10_7_discrete
#print axioms BFY.AnalyticTechniques.prop_10_7_printed_false
#print axioms BFY.AnalyticTechniques.at_oneStateMP
#print axioms BFY.AnalyticTechniques.prop_10_7_printed_false_discrete
#print axioms BFY.AnalyticTechniques.at_young_rpow
#print axioms BFY.AnalyticTechniques.at_vecMul_rpow_le
#print axioms BFY.AnalyticTechniques.eq_10_32_lp
#print axioms BFY.AnalyticTechniques.eq_10_32
#print axioms BFY.AnalyticTechniques.eq_10_32_printed_false
#print axioms BFY.AnalyticTechniques.cor_10_16_discrete
#print axioms BFY.AnalyticTechniques.at_betaPlusVec_lipschitz
#print axioms BFY.AnalyticTechniques.at_regField
#print axioms BFY.AnalyticTechniques.prop_10_18_discrete
#print axioms BFY.AnalyticTechniques.at_ext
#print axioms BFY.AnalyticTechniques.at_ext_continuous
#print axioms BFY.AnalyticTechniques.at_ext_of_mem
#print axioms BFY.AnalyticTechniques.at_continuous_primitive
#print axioms BFY.AnalyticTechniques.at_galIc
#print axioms BFY.AnalyticTechniques.at_galIb
#print axioms BFY.AnalyticTechniques.at_galIc_continuous
#print axioms BFY.AnalyticTechniques.at_galIb_continuous
#print axioms BFY.AnalyticTechniques.at_galCf
#print axioms BFY.AnalyticTechniques.at_galBf
#print axioms BFY.AnalyticTechniques.at_galMap
#print axioms BFY.AnalyticTechniques.at_galSet
#print axioms BFY.AnalyticTechniques.at_galSet_convex
#print axioms BFY.AnalyticTechniques.at_galSet_isClosed
#print axioms BFY.AnalyticTechniques.at_isCompact_closure_lip
#print axioms BFY.AnalyticTechniques.at_galSet_isCompact
#print axioms BFY.AnalyticTechniques.at_integral_exp_left
#print axioms BFY.AnalyticTechniques.at_integral_exp_right
#print axioms BFY.AnalyticTechniques.at_galLam
#print axioms BFY.AnalyticTechniques.at_galRho
#print axioms BFY.AnalyticTechniques.at_galLip
#print axioms BFY.AnalyticTechniques.at_galMap_mapsTo
#print axioms BFY.AnalyticTechniques.at_galMap_continuousOn
#print axioms BFY.AnalyticTechniques.eq_10_50_51
#print axioms BFY.AnalyticTechniques.eq_10_50_51_matrix
