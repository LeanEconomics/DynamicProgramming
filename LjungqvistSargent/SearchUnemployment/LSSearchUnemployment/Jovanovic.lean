/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.GaussianSmoothing

/-!
# Jovanovic's matching model: recursive formulation (LS §6.8.1, pp. 191–195)

Here `F(·|m₀, σ₁²) = N(m₀, σ₁²)` (variance `s1`) and `G(·|µ, K₀σ₀²) = N(µ, K₀σ₀²)` (variance
`sG`), as derived in (6.8.2)–(6.8.3).

* (6.8.4)–(6.8.5): `J(θ) = max{θ/(1 − β), βQ}` is the unique solution of
  `J(θ) = max{θ + βJ(θ), βQ}` (`eq_6_8_4`), with reservation match `θ̄ = β(1 − β)Q`
  (`eq_6_8_5`).
* (6.8.6)–(6.8.8): `V(m₀) = max{m₀ + β∫J dF(·|m₀, σ₁²), βQ}` (`jovV`); the first term `A` is
  continuous and strictly increasing (`jov_A_strictMono`), so there is a unique reservation wage
  `m̄₀` with `A(m̄₀) = βQ` (`eq_6_8_8`) and `V` has the form (6.8.7) (`eq_6_8_7`).
* (6.8.11)–(6.8.12): `θ̄ − m̄₀ = β/(1 − β) ∫_{θ̄}^∞ (θ′ − θ̄) dF(θ′|m̄₀, σ₁²)` (`eq_6_8_11`), so
  `θ̄ > m̄₀` (`eq_6_8_12`); (6.8.10) is the identity `eq_6_8_10`.
* (6.8.13): `Q = ∫V dG` has a unique solution, the fixed point of a `β`-contraction
  (`jovPhi_contracting`, `jovQ`); (6.8.14)–(6.8.17) then hold together (`eq_6_8_14_17`).
* The functional equation `V = TV` of p. 194 (`jovT`): `T` is monotone and satisfies
  `T(V + c) ≤ TV + βc` (`jov_T_mono`, `jov_T_disc`), Blackwell's conditions. But its fixed point
  is unbounded (`jov_Vstar_unbounded`), so Blackwell's theorem on bounded functions does not
  apply. Instead `T` is a contraction in the weighted sup norm `sup |V(m)|/(κ + |m|)`: if
  `|V − V′| ≤ D(κ + |m|)` then `|TV − TV′| ≤ ρD(κ + |m|)` with `ρ = β(κ + E|m₀|)/κ`, and `ρ < 1`
  once `κ > βE|m₀|/(1 − β)` (`jov_T_weighted`, `jov_rho_lt_one`). Successive approximations
  converge to `V*` at rate `ρⁿ` in that norm (`jov_T_iterate`), and `V*` is the unique
  integrable fixed point (`jov_T_fixed`, `jov_T_unique`).

Correction (p. 195). The text invokes Blackwell's conditions for "a unique continuous solution";
`V` grows linearly in `m₀ ∈ ℝ`, so the weighted norm is needed (decision 5 of the proposal).
-/

namespace LS.SearchUnemployment

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

/-- (6.8.4): `J(θ) = max{θ/(1 − β), βQ}`. -/
noncomputable def jovJ (β Q θ : ℝ) : ℝ := max (θ / (1 - β)) (β * Q)

/-- `A(m₀) = m₀ + β∫J(θ′) dF(θ′|m₀, σ₁²)`, the value of accepting `m₀`. -/
noncomputable def jovA (β : ℝ) (s1 : ℝ≥0) (Q m : ℝ) : ℝ :=
  m + β * ∫ θ, jovJ β Q θ ∂(gaussianReal m s1)

/-- (6.8.7): `V(m₀) = max{A(m₀), βQ}`. -/
noncomputable def jovV (β : ℝ) (s1 : ℝ≥0) (Q m : ℝ) : ℝ := max (jovA β s1 Q m) (β * Q)

/-- **(6.8.4)** (LS, p. 191): `J` is the unique solution of `J(θ) = max{θ + βJ(θ), βQ}`. -/
theorem eq_6_8_4 {β : ℝ} (hβ1 : β < 1) (Q θ x : ℝ) :
    x = max (θ + β * x) (β * Q) ↔ x = jovJ β Q θ :=
  fire_scalar hβ1

/-- **(6.8.5)** (LS, p. 191): with `θ̄ = β(1 − β)Q`, `θ̄/(1 − β) = βQ`, and `J(θ) = θ/(1 − β)` for
`θ ≥ θ̄`, `J(θ) = βQ` for `θ ≤ θ̄`. -/
theorem eq_6_8_5 {β : ℝ} (hβ1 : β < 1) (Q : ℝ) :
    β * (1 - β) * Q / (1 - β) = β * Q ∧
      (∀ θ, β * (1 - β) * Q ≤ θ → jovJ β Q θ = θ / (1 - β)) ∧
        ∀ θ, θ ≤ β * (1 - β) * Q → jovJ β Q θ = β * Q := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h1 : β * (1 - β) * Q / (1 - β) = β * Q := by field_simp
  refine ⟨h1, fun θ h => max_eq_left ?_, fun θ h => max_eq_right ?_⟩
  · rw [← h1]
    exact div_le_div_of_nonneg_right h hp.le
  · rw [← h1]
    exact div_le_div_of_nonneg_right h hp.le

theorem jov_J_lip {β : ℝ} (hβ1 : β < 1) (Q : ℝ) :
    LipschitzWith (1 / (1 - β)).toNNReal (jovJ β Q) :=
  LipschitzWith.of_dist_le_mul fun θ θ' => by
    have hp : 0 < 1 - β := sub_pos.2 hβ1
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), jovJ, jovJ]
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    rw [← sub_div, abs_div, abs_of_pos hp]
    ring

theorem jov_J_mono {β : ℝ} (hβ1 : β < 1) (Q : ℝ) : Monotone (jovJ β Q) := fun _ _ h =>
  max_le_max (div_le_div_of_nonneg_right h (sub_pos.2 hβ1).le) le_rfl

theorem jov_J_Q {β : ℝ} (hβ0 : 0 ≤ β) (Q Q' θ : ℝ) :
    |jovJ β Q θ - jovJ β Q' θ| ≤ β * |Q - Q'| := by
  rw [jovJ, jovJ, max_comm, max_comm (θ / (1 - β))]
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]

theorem jov_A_lip {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q : ℝ) :
    LipschitzWith (1 / (1 - β)).toNNReal (jovA β s1 Q) :=
  LipschitzWith.of_dist_le_mul fun m m' => by
    have hp : 0 < 1 - β := sub_pos.2 hβ1
    have h := (gs_lip (jov_J_lip hβ1 Q) s1).dist_le_mul m m'
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), jovA, jovA]
    have e : m + β * ∫ θ, jovJ β Q θ ∂(gaussianReal m s1) -
        (m' + β * ∫ θ, jovJ β Q θ ∂(gaussianReal m' s1)) = (m - m') + β *
          (∫ θ, jovJ β Q θ ∂(gaussianReal m s1) - ∫ θ, jovJ β Q θ ∂(gaussianReal m' s1)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hβ0]
    have e2 : 1 / (1 - β) * |m - m'| = |m - m'| + β * (1 / (1 - β) * |m - m'|) := by
      field_simp
      ring
    rw [e2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hβ0)

/-- LS, p. 192: both terms of `A` increase with `m₀`, so `A` is strictly increasing. -/
theorem jov_A_strictMono {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q : ℝ) :
    StrictMono (jovA β s1 Q) := fun m m' h => by
  have := gs_mono (jov_J_lip hβ1 Q) (jov_J_mono hβ1 Q) s1 h.le
  exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left this hβ0)

theorem jov_A_Q {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q Q' m : ℝ) :
    |jovA β s1 Q m - jovA β s1 Q' m| ≤ β * (β * |Q - Q'|) := by
  rw [jovA, jovA, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left (gs_diff_le (jov_J_lip hβ1 Q) (jov_J_lip hβ1 Q')
    (jov_J_Q hβ0 Q Q') m s1) hβ0

theorem jov_V_Q {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q Q' m : ℝ) :
    |jovV β s1 Q m - jovV β s1 Q' m| ≤ β * |Q - Q'| := by
  rw [jovV, jovV]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (jov_A_Q hβ0 hβ1 s1 Q Q' m).trans ?_
    exact mul_le_of_le_one_left (mul_nonneg hβ0 (abs_nonneg _)) hβ1.le
  · rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]

theorem jov_V_lip {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q : ℝ) :
    LipschitzWith (1 / (1 - β)).toNNReal (jovV β s1 Q) :=
  LipschitzWith.of_dist_le_mul fun m m' => by
    rw [Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← Real.dist_eq]
    exact (jov_A_lip hβ0 hβ1 s1 Q).dist_le_mul m m'

/-- **(6.8.8)** (LS, p. 192): there is a unique reservation wage `m̄₀` with
`m̄₀ + β∫J dF(·|m̄₀, σ₁²) = βQ`. -/
theorem eq_6_8_8 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q : ℝ) :
    ∃! mb, jovA β s1 Q mb = β * Q := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hcont : Continuous (jovA β s1 Q) := (jov_A_lip hβ0 hβ1 s1 Q).continuous
  -- lower bound: `J ≥ βQ`
  have hlow : ∀ m, m + β * (β * Q) ≤ jovA β s1 Q m := fun m => by
    rw [jovA]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
    have := integral_mono (integrable_const (β * Q)) (gs_integrable_lip (m := m) (v := s1)
      (jov_J_lip hβ1 Q)) fun θ => le_max_right (θ / (1 - β)) (β * Q)
    simpa using this
  -- upper bound for `m ≤ 0`
  set C := ∫ z, (max z 0 / (1 - β) + |β * Q|) ∂(gaussianReal 0 s1)
  have hup : ∀ m ≤ 0, jovA β s1 Q m ≤ m + β * C := fun m hm => by
    rw [jovA, gs_shift (jov_J_lip hβ1 Q).continuous]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
    refine integral_mono (gs_integrable_lip (gs_lip_shift (jov_J_lip hβ1 Q) m))
      ((((gs_integrable_id 0 s1).sup (integrable_const 0)).div_const _).add
        (integrable_const _)) fun z => ?_
    simp only [jovJ]
    refine max_le ?_ ?_
    · have : (m + z) / (1 - β) ≤ max z 0 / (1 - β) :=
        div_le_div_of_nonneg_right ((by linarith : m + z ≤ z).trans (le_max_left _ _)) hp.le
      linarith [abs_nonneg (β * Q)]
    · have : 0 ≤ max z 0 / (1 - β) := div_nonneg (le_max_right _ _) hp.le
      linarith [le_abs_self (β * Q)]
  set a := min 0 (β * Q - β * C)
  set b := β * Q - β * (β * Q)
  have ha : jovA β s1 Q a ≤ β * Q := by
    have := hup a (min_le_left _ _)
    have : a ≤ β * Q - β * C := min_le_right _ _
    linarith
  have hb : β * Q ≤ jovA β s1 Q b := by
    have := hlow b
    simp only [b] at this ⊢
    linarith
  obtain ⟨mb, -, hmb⟩ := intermediate_value_uIcc hcont.continuousOn
    (show β * Q ∈ uIcc (jovA β s1 Q a) (jovA β s1 Q b) from by
      rw [uIcc_of_le (ha.trans hb)]
      exact ⟨ha, hb⟩)
  exact ⟨mb, hmb, fun y hy => (jov_A_strictMono hβ0 hβ1 s1 Q).injective (hy.trans hmb.symm)⟩

/-- **(6.8.7)** (LS, p. 192): `V(m₀) = A(m₀)` for `m₀ ≥ m̄₀` and `V(m₀) = βQ` for `m₀ ≤ m̄₀`. -/
theorem eq_6_8_7 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) {Q mb : ℝ}
    (hmb : jovA β s1 Q mb = β * Q) :
    (∀ m, mb ≤ m → jovV β s1 Q m = jovA β s1 Q m) ∧ ∀ m, m ≤ mb → jovV β s1 Q m = β * Q := by
  have hm := (jov_A_strictMono hβ0 hβ1 s1 Q).monotone
  refine ⟨fun m h => max_eq_left ?_, fun m h => max_eq_right ?_⟩
  · rw [← hmb]
    exact hm h
  · rw [← hmb]
    exact hm h

/-- (6.8.10) (LS, p. 193): `θ̄ = θ̄F + (1/(1 − β) − β/(1 − β))θ̄(1 − F)` for any value `F`. -/
theorem eq_6_8_10 {β : ℝ} (hβ1 : β < 1) (θb F : ℝ) :
    θb = θb * F + (1 / (1 - β) - β / (1 - β)) * (θb * (1 - F)) := by
  have hp : (1 : ℝ) - β ≠ 0 := (sub_pos.2 hβ1).ne'
  field_simp
  ring

/-- **(6.8.11)** (LS, p. 193): at the reservation wage,
`θ̄ − m̄₀ = β/(1 − β) ∫ (θ′ − θ̄)⁺ dF(θ′|m̄₀, σ₁²)`, `θ̄ = β(1 − β)Q`. -/
theorem eq_6_8_11 {β : ℝ} (hβ1 : β < 1) (s1 : ℝ≥0) {Q mb : ℝ}
    (hmb : jovA β s1 Q mb = β * Q) :
    β * (1 - β) * Q - mb =
      β / (1 - β) * ∫ θ, max (θ - β * (1 - β) * Q) 0 ∂(gaussianReal mb s1) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hsplit : ∀ θ, jovJ β Q θ = β * Q + max (θ - β * (1 - β) * Q) 0 / (1 - β) := fun θ => by
    rw [jovJ, mc_max_split hβ1]
    ring_nf
  have hI : Integrable (fun θ => max (θ - β * (1 - β) * Q) 0) (gaussianReal mb s1) :=
    ((gs_integrable_id mb s1).sub (integrable_const _)).sup (integrable_const 0)
  rw [jovA] at hmb
  simp_rw [hsplit] at hmb
  rw [integral_add (integrable_const _) (hI.div_const _), integral_div] at hmb
  simp only [integral_const, probReal_univ, one_smul] at hmb
  set I := ∫ θ, max (θ - β * (1 - β) * Q) 0 ∂(gaussianReal mb s1)
  have e : β * (β * Q + I / (1 - β)) = β * (β * Q) + β / (1 - β) * I := by ring
  linarith

/-- **(6.8.12)** (LS, p. 193): for `β > 0` and `σ₁² > 0`, `θ̄ > m̄₀`: the worker becomes choosier
with tenure. -/
theorem eq_6_8_12 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {s1 : ℝ≥0} (hs1 : s1 ≠ 0) {Q mb : ℝ}
    (hmb : jovA β s1 Q mb = β * Q) : mb < β * (1 - β) * Q := by
  have h := eq_6_8_11 hβ1 s1 hmb
  have hpos := gs_posPart_pos (m := mb) hs1 (β * (1 - β) * Q)
  have : 0 < β / (1 - β) * ∫ θ, max (θ - β * (1 - β) * Q) 0 ∂(gaussianReal mb s1) :=
    mul_pos (div_pos hβ0 (sub_pos.2 hβ1)) hpos
  linarith

/-- (6.8.13): `Q ↦ ∫ V_Q dG(·|µ, K₀σ₀²)`. -/
noncomputable def jovPhi (β : ℝ) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) (Q : ℝ) : ℝ :=
  ∫ m, jovV β s1 Q m ∂(gaussianReal μ sG)

/-- LS, p. 194: the map (6.8.13) is a `β`-contraction. -/
theorem jovPhi_contracting {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) :
    ContractingWith ⟨β, hβ0⟩ (jovPhi β s1 μ sG) :=
  ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => by
    rw [Real.dist_eq, Real.dist_eq]
    exact gs_diff_le (jov_V_lip hβ0 hβ1 s1 Q) (jov_V_lip hβ0 hβ1 s1 Q')
      (jov_V_Q hβ0 hβ1 s1 Q Q') μ sG⟩

/-- The value `Q` of an unemployed worker, the unique solution of (6.8.13). -/
noncomputable def jovQ {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) : ℝ :=
  ContractingWith.fixedPoint _ (jovPhi_contracting hβ0 hβ1 s1 μ sG)

/-- **(6.8.14)–(6.8.17)** (LS, p. 194): with `Q` the fixed point of (6.8.13), `θ̄ = β(1 − β)Q` and
`m̄₀` the root of (6.8.8), `J` solves (6.8.14), `V` has the form (6.8.15), (6.8.16) holds, and
`Q = ∫V dG`; and `Q` is the only value for which (6.8.17) holds. -/
theorem eq_6_8_14_17 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) :
    let Q := jovQ hβ0 hβ1 s1 μ sG
    ∃ mb, jovA β s1 Q mb = β * Q ∧
      (∀ θ, jovJ β Q θ = max (θ + β * jovJ β Q θ) (β * Q)) ∧
      (∀ m, mb ≤ m → jovV β s1 Q m = jovA β s1 Q m) ∧
      (∀ m, m ≤ mb → jovV β s1 Q m = β * Q) ∧
      β * (1 - β) * Q - mb =
        β / (1 - β) * ∫ θ, max (θ - β * (1 - β) * Q) 0 ∂(gaussianReal mb s1) ∧
      Q = ∫ m, jovV β s1 Q m ∂(gaussianReal μ sG) ∧
      ∀ Q', Q' = ∫ m, jovV β s1 Q' m ∂(gaussianReal μ sG) → Q' = Q := by
  intro Q
  obtain ⟨mb, hmb, -⟩ := eq_6_8_8 hβ0 hβ1 s1 Q
  obtain ⟨h7a, h7b⟩ := eq_6_8_7 hβ0 hβ1 s1 hmb
  refine ⟨mb, hmb, fun θ => (eq_6_8_4 hβ1 Q θ _).2 rfl, h7a, h7b, eq_6_8_11 hβ1 s1 hmb,
    (ContractingWith.fixedPoint_isFixedPt (jovPhi_contracting hβ0 hβ1 s1 μ sG)).symm,
    fun Q' h => ContractingWith.fixedPoint_unique (jovPhi_contracting hβ0 hβ1 s1 μ sG) h.symm⟩

/-- The operator `T` of p. 194:
`(TV)(m₀) = max{m₀ + β∫ max{θ/(1 − β), β∫V dG} dF(θ|m₀, σ₁²), β∫V dG}`. -/
noncomputable def jovT (β : ℝ) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) (V : ℝ → ℝ) (m : ℝ) : ℝ :=
  jovV β s1 (∫ x, V x ∂(gaussianReal μ sG)) m

theorem jovT_apply (β : ℝ) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) (V : ℝ → ℝ) (m : ℝ) :
    jovT β s1 μ sG V m = max (m + β * ∫ θ, max (θ / (1 - β))
      (β * ∫ x, V x ∂(gaussianReal μ sG)) ∂(gaussianReal m s1))
        (β * ∫ x, V x ∂(gaussianReal μ sG)) := rfl

/-- LS, p. 195, Blackwell's condition (1): `T` is monotone. -/
theorem jov_T_mono {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    {V V' : ℝ → ℝ} (hV : Integrable V (gaussianReal μ sG)) (hV' : Integrable V' (gaussianReal μ sG))
    (h : ∀ m, V m ≤ V' m) (m : ℝ) : jovT β s1 μ sG V m ≤ jovT β s1 μ sG V' m := by
  have hQ := integral_mono hV hV' h
  have hJ : ∀ θ, jovJ β (∫ x, V x ∂(gaussianReal μ sG)) θ ≤
      jovJ β (∫ x, V' x ∂(gaussianReal μ sG)) θ := fun θ =>
    max_le_max le_rfl (mul_le_mul_of_nonneg_left hQ hβ0)
  refine max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (integral_mono (gs_integrable_lip (jov_J_lip hβ1 _)) (gs_integrable_lip (jov_J_lip hβ1 _)) hJ)
    hβ0)) (mul_le_mul_of_nonneg_left hQ hβ0)

/-- LS, p. 195, Blackwell's condition (2): `T(V + c) ≤ TV + βc` for `c ≥ 0`. -/
theorem jov_T_disc {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    {V : ℝ → ℝ} (hV : Integrable V (gaussianReal μ sG)) {c : ℝ} (hc : 0 ≤ c) (m : ℝ) :
    jovT β s1 μ sG (fun x => V x + c) m ≤ jovT β s1 μ sG V m + β * c := by
  set Q := ∫ x, V x ∂(gaussianReal μ sG)
  have hQ : ∫ x, (V x + c) ∂(gaussianReal μ sG) = Q + c := by
    rw [integral_add hV (integrable_const c)]
    simp [Q]
  rw [jovT, jovT, hQ]
  have h := jov_V_Q hβ0 hβ1 s1 (Q + c) Q m
  rw [add_sub_cancel_left, abs_of_nonneg hc] at h
  linarith [le_abs_self (jovV β s1 (Q + c) m - jovV β s1 Q m)]

/-- The solution `V*` of the functional equation. -/
noncomputable def jovVstar {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    (m : ℝ) : ℝ :=
  jovV β s1 (jovQ hβ0 hβ1 s1 μ sG) m

/-- LS, p. 195: `V*` is a continuous fixed point of `T`. -/
theorem jov_T_fixed {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) :
    jovT β s1 μ sG (jovVstar hβ0 hβ1 s1 μ sG) = jovVstar hβ0 hβ1 s1 μ sG ∧
      Continuous (jovVstar hβ0 hβ1 s1 μ sG) := by
  refine ⟨funext fun m => ?_, (jov_V_lip hβ0 hβ1 s1 _).continuous⟩
  have h : jovPhi β s1 μ sG (jovQ hβ0 hβ1 s1 μ sG) = jovQ hβ0 hβ1 s1 μ sG :=
    ContractingWith.fixedPoint_isFixedPt (jovPhi_contracting hβ0 hβ1 s1 μ sG)
  rw [jovT, jovVstar]
  congr 1

/-- LS, p. 195: `V*` is the only fixed point of `T` among functions integrable against `G`. -/
theorem jov_T_unique {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    {V : ℝ → ℝ} (hV : jovT β s1 μ sG V = V) : V = jovVstar hβ0 hβ1 s1 μ sG := by
  set Q := ∫ x, V x ∂(gaussianReal μ sG)
  have hfix : jovPhi β s1 μ sG Q = Q := by
    rw [jovPhi]
    conv_rhs => rw [show Q = ∫ x, V x ∂(gaussianReal μ sG) from rfl, ← hV]
    rfl
  have hQ : Q = jovQ hβ0 hβ1 s1 μ sG :=
    ContractingWith.fixedPoint_unique (jovPhi_contracting hβ0 hβ1 s1 μ sG) hfix
  rw [← hV]
  funext m
  rw [jovT, jovVstar, ← hQ]

/-- Correction (LS, p. 195): `V*` is unbounded above, so it does not lie in the space of bounded
functions on which Blackwell's theorem gives a unique solution. -/
theorem jov_Vstar_unbounded {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) :
    ¬ BddAbove (Set.range (jovVstar hβ0 hβ1 s1 μ sG)) := by
  rintro ⟨M, hM⟩
  set Q := jovQ hβ0 hβ1 s1 μ sG
  have hlow : ∀ m, m + β * (β * Q) ≤ jovVstar hβ0 hβ1 s1 μ sG m := fun m => by
    refine le_trans ?_ (le_max_left _ _)
    rw [jovA]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
    have := integral_mono (integrable_const (β * Q)) (gs_integrable_lip (m := m) (v := s1)
      (jov_J_lip hβ1 Q)) fun θ => le_max_right (θ / (1 - β)) (β * Q)
    simpa using this
  have := hM ⟨M - β * (β * Q) + 1, rfl⟩
  have := hlow (M - β * (β * Q) + 1)
  linarith

/-- **Weighted-norm contraction** (decision 5): with weight `κ + |m|`, `κ > 0`, if
`|V(m) − V′(m)| ≤ D(κ + |m|)` for all `m`, then
`|TV(m) − TV′(m)| ≤ ρD(κ + |m|)` with `ρ = β(κ + ∫|x| dG)/κ`. -/
theorem jov_T_weighted {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    {κ D : ℝ} (hκ : 0 < κ) {V V' : ℝ → ℝ} (hV : Integrable V (gaussianReal μ sG))
    (hV' : Integrable V' (gaussianReal μ sG)) (hD : ∀ m, |V m - V' m| ≤ D * (κ + |m|)) (m : ℝ) :
    |jovT β s1 μ sG V m - jovT β s1 μ sG V' m| ≤
      β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ * D * (κ + |m|) := by
  have hE : 0 ≤ ∫ x, |x| ∂(gaussianReal μ sG) := integral_nonneg fun _ => abs_nonneg _
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans (hD 0)
    simp only [abs_zero, add_zero] at this
    exact nonneg_of_mul_nonneg_left this hκ
  have hint : |∫ x, V x ∂(gaussianReal μ sG) - ∫ x, V' x ∂(gaussianReal μ sG)| ≤
      D * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) := by
    rw [← integral_sub hV hV']
    refine (abs_integral_le_integral_abs).trans ?_
    have hb : Integrable (fun x => D * (κ + |x|)) (gaussianReal μ sG) :=
      ((integrable_const κ).add (gs_integrable_id μ sG).abs).const_mul D
    calc ∫ x, |V x - V' x| ∂(gaussianReal μ sG) ≤ ∫ x, D * (κ + |x|) ∂(gaussianReal μ sG) :=
          integral_mono (hV.sub hV').abs hb hD
      _ = D * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) := by
          have habs : Integrable (fun x : ℝ => |x|) (gaussianReal μ sG) :=
            (gs_integrable_id μ sG).abs
          rw [integral_const_mul, integral_add (integrable_const κ) habs]
          simp
  have h1 := jov_V_Q hβ0 hβ1 s1 (∫ x, V x ∂(gaussianReal μ sG))
    (∫ x, V' x ∂(gaussianReal μ sG)) m
  rw [jovT, jovT]
  refine h1.trans ?_
  have h2 : β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ * D * (κ + |m|) ≥
      β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ * D * κ :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg m])
      (mul_nonneg (div_nonneg (mul_nonneg hβ0 (by linarith)) hκ.le) hD0)
  have h3 : β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ * D * κ =
      β * (D * (κ + ∫ x, |x| ∂(gaussianReal μ sG))) := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hint hβ0]

/-- The weighted contraction modulus `ρ = β(κ + E|m₀|)/κ` is below one once
`κ > βE|m₀|/(1 − β)`. -/
theorem jov_rho_lt_one {β κ E : ℝ} (hβ1 : β < 1) (hκ : 0 < κ) (hκE : β * E / (1 - β) < κ) :
    β * (κ + E) / κ < 1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [div_lt_one hκ]
  rw [div_lt_iff₀ hp] at hκE
  linarith

/-- LS, p. 195 (successive approximations in the weighted norm): if `V₀` is integrable against
`G` and `|V₀ − V*| ≤ D(κ + |m|)`, then `|TⁿV₀ − V*| ≤ ρⁿD(κ + |m|)`, so with `ρ < 1` the
iterates converge to `V*`. -/
theorem jov_T_iterate {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∀ {V : ℝ → ℝ} {D : ℝ}, Integrable V (gaussianReal μ sG) →
      (∀ m, |V m - jovVstar hβ0 hβ1 s1 μ sG m| ≤ D * (κ + |m|)) →
        ∀ m, |(jovT β s1 μ sG)^[n] V m - jovVstar hβ0 hβ1 s1 μ sG m| ≤
          (β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ) ^ n * D * (κ + |m|) := by
  set ρ := β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ
  have hVs : Integrable (jovVstar hβ0 hβ1 s1 μ sG) (gaussianReal μ sG) :=
    gs_integrable_lip (jov_V_lip hβ0 hβ1 s1 _)
  induction n with
  | zero => intro V D _ hD m; simpa using hD m
  | succ n ih =>
    intro V D hV hD m
    rw [Function.iterate_succ_apply]
    have hTV : Integrable (jovT β s1 μ sG V) (gaussianReal μ sG) :=
      gs_integrable_lip (jov_V_lip hβ0 hβ1 s1 _)
    have hstep : ∀ m, |jovT β s1 μ sG V m - jovVstar hβ0 hβ1 s1 μ sG m| ≤ (ρ * D) * (κ + |m|) :=
      fun m => by
        have := jov_T_weighted hβ0 hβ1 s1 μ sG hκ hV hVs hD m
        rw [(jov_T_fixed hβ0 hβ1 s1 μ sG).1] at this
        calc _ ≤ ρ * D * (κ + |m|) := this
          _ = _ := by ring
    have := ih hTV hstep m
    calc _ ≤ ρ ^ n * (ρ * D) * (κ + |m|) := this
      _ = ρ ^ (n + 1) * D * (κ + |m|) := by ring

end LS.SearchUnemployment
