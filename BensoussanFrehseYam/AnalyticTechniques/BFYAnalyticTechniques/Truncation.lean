/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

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
