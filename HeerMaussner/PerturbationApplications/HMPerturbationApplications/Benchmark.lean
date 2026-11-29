/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# The benchmark business cycle model: Euler equation residuals

HM, §4.4, pp. 176–181. The Euler equation residual of a perturbation solution at a grid point
`(kᵢ, zⱼ)` is the relative change `c^h/ĥ^c(kᵢ, zⱼ) − 1` in consumption that solves the Euler
equation (1.64h): `rhs = c^{−η}(1 − L)^{θ(1−η)}` with the right-hand side `rhs` computed from the
solution.

* `euler_ch`, `euler_ch_unique`: the hypothetical consumption `c^h = (rhs/(1 − L)^{θ(1−η)})^{−1/η}`
  solves `rhs = c^{−η}(1 − L)^{θ(1−η)}`, uniquely among positive values.
* `euler_residual_zero_iff`: the residual vanishes iff the policy function satisfies the Euler
  equation.
* `table_4_1_ratios`, `table_4_1_percent`: the text's arithmetic on Table 4.1 (the first-order
  residual is about 24 times the second-order one, which is about 18 times the third-order one;
  0.13 and 0.42 percent; less than 0.0042 percent), from the printed entries.
* `table_4_1_grid_label`: **correction**: the printed grid label `[0.05k, 1.05k]` is not the
  interval of `±5` percent around `k` described in the text (it is `[0.95k, 1.05k]`).

Tables 4.2–4.3 (German data and model moments) and the distance scores are numerical and not
formalised.
-/

namespace HM.PerturbationApplications

/-- HM, p. 177: the hypothetical consumption `c^h` that meets the Euler equation (1.64h),
`rhs = c^{−η}(1 − L)^{θ(1−η)}`. -/
noncomputable def eulerCh (η θ L rhs : ℝ) : ℝ := (rhs / (1 - L) ^ (θ * (1 - η))) ^ (-1 / η)

/-- HM, p. 177: `c^h` solves `rhs = (c^h)^{−η}(1 − L)^{θ(1−η)}`. -/
theorem euler_ch {η θ L rhs : ℝ} (hη : 0 < η) (hL : L < 1) (hr : 0 < rhs) :
    0 < eulerCh η θ L rhs ∧ eulerCh η θ L rhs ^ (-η) * (1 - L) ^ (θ * (1 - η)) = rhs := by
  have h1 : 0 < (1 - L) ^ (θ * (1 - η)) := Real.rpow_pos_of_pos (by linarith) _
  have hq : 0 < rhs / (1 - L) ^ (θ * (1 - η)) := div_pos hr h1
  refine ⟨Real.rpow_pos_of_pos hq _, ?_⟩
  unfold eulerCh
  rw [← Real.rpow_mul hq.le, show -1 / η * -η = 1 by field_simp, Real.rpow_one]
  field_simp

/-- HM, p. 177: `c^h` is the only positive solution of `rhs = c^{−η}(1 − L)^{θ(1−η)}`. -/
theorem euler_ch_unique {η θ L rhs c : ℝ} (hη : 0 < η) (hL : L < 1) (hc : 0 < c)
    (h : c ^ (-η) * (1 - L) ^ (θ * (1 - η)) = rhs) : c = eulerCh η θ L rhs := by
  have h1 : 0 < (1 - L) ^ (θ * (1 - η)) := Real.rpow_pos_of_pos (by linarith) _
  unfold eulerCh
  rw [← h, mul_div_cancel_right₀ _ h1.ne', ← Real.rpow_mul hc.le,
    show -η * (-1 / η) = 1 by field_simp, Real.rpow_one]

/-- HM, p. 177: the Euler equation residual `c^h/ĥ^c − 1` vanishes iff the policy value `ĥ^c`
satisfies the Euler equation. -/
theorem euler_residual_zero_iff {η θ L rhs c : ℝ} (hη : 0 < η) (hL : L < 1) (hr : 0 < rhs)
    (hc : 0 < c) :
    eulerCh η θ L rhs / c - 1 = 0 ↔ c ^ (-η) * (1 - L) ^ (θ * (1 - η)) = rhs := by
  rw [sub_eq_zero, div_eq_one_iff_eq hc.ne']
  constructor
  · intro h; rw [← h]; exact (euler_ch hη hL hr).2
  · intro h; exact (euler_ch_unique hη hL hc h).symm

/-- HM, p. 178: on the smallest grid the first-order residual is "approximately 24 times" the
second-order one, which is "approximately 18 times" the third-order one (Table 4.1). -/
theorem table_4_1_ratios :
    (23.9 : ℝ) < 1.265e-3 / 5.279e-5 ∧ (1.265e-3 / 5.279e-5 : ℝ) < 24 ∧
      (17.8 : ℝ) < 5.279e-5 / 2.960e-6 ∧ (5.279e-5 / 2.960e-6 : ℝ) < 17.9 := by
  norm_num

/-- HM, p. 178: the residuals in percent: about `0.13` (first order, smallest grid), about `0.42`
(first order, largest grid), and less than `0.0042` percent (third order, largest grid). -/
theorem table_4_1_percent :
    |100 * (1.265e-3 : ℝ) - 0.13| < 0.005 ∧ |100 * (4.228e-3 : ℝ) - 0.42| < 0.005 ∧
      100 * (4.181e-5 : ℝ) < 0.0042 := by
  norm_num [abs_lt]

/-- HM, Table 4.1, p. 178, **correction**: the grid labelled `[0.05k, 1.05k]` is not the interval
"between `±5` percent of the stationary capital `k`" (`[0.95k, 1.05k]`): its lower end differs. -/
theorem table_4_1_grid_label {k : ℝ} (hk : 0 < k) : 0.05 * k ≠ 0.95 * k := by
  intro h; linarith

end HM.PerturbationApplications
