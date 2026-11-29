/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Firing

/-!
# A model of career choice (LS §6.5, pp. 173–177)

Neal's model: careers `θ ∼ F` and jobs `ε ∼ G` (probability measures `μF`, `μG` on `ℝ` with
integrable means), earnings `θ + ε`, and the Bellman equation (6.5.1)
`v(θ, ε) = max{θ + ε + βv(θ, ε), C(θ), Q}` with
`C(θ) = θ + ∫[ε′ + βv(θ, ε′)] dG` (new job) and `Q = ∫∫[θ′ + ε′ + βv(θ′, ε′)] dG dF` (new life).

The solution is built from two scalar fixed points, which is how the text reasons about `C`
and `Q`.

* For fixed `θ` and `Q`, the value `M(θ, Q) = max{C(θ), Q}` of not staying is the fixed point of
  the `β`-contraction `M ↦ max{θ + ∫[ε′ + β max{(θ + ε′)/(1 − β), M}] dG, Q}` (`nealM`); it is
  `1`-Lipschitz in `Q`, Lipschitz and nondecreasing in `θ`.
* `Q` is the fixed point of the `β`-contraction `Q ↦ ∫ C_Q(θ′) dF` (`nealQ`), and
  `v(θ, ε) = max{(θ + ε)/(1 − β), M(θ, Q)}` (`nealV`) solves (6.5.1) (`eq_6_5_1`), is its only
  solution (`neal_bellman_unique`), and is nondecreasing in `θ` and in `ε` (`neal_v_mono`).
* (6.5.2): staying put is optimal iff `(θ + ε)/(1 − β) ≥ max{C(θ), Q}`, and then
  `v = (θ + ε)/(1 − β)` (`eq_6_5_2`); equivalently `ε ≥ ε̄(θ) =
  max{(1 − β)C(θ) − θ, (1 − β)Q − θ}` (`neal_epsbar`). In the new-life region `v = Q`
  (`neal_newlife`).
* (6.5.3)–(6.5.4): `C` is continuous and strictly increasing (`neal_C_strictMono`,
  `neal_C_continuous`), so the careers retained, `C(θ) ≥ Q`, are those `θ ≥ θ̄` with
  `C(θ̄) = Q` (`eq_6_5_4`), and `θ̄` exists when `C` crosses `Q` (`neal_thetabar_exists`).
* (6.5.5): `J(ε) = max{ε/(1 − β), ε + β∫J dG}` has at most one integrable solution
  (`neal_J_unique`); for every retained career, `J(ε) = ε + β[v(θ, ε) − θ/(1 − β)]` solves it,
  `C(θ) = θ/(1 − β) + ∫J dG` and `ε̄(θ) = (1 − β)∫J dG` (`eq_6_5_5`), so the reservation job
  `ε̄` does not depend on `θ ≥ θ̄` (`neal_epsbar_indep`).

Departure. The text solves (6.5.4) for `θ̄` without conditions; a root needs `C` to cross `Q`
(`C` is continuous and strictly increasing, so the root is unique when it exists).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set
open SargentStachurski.AdditionalApplications (fixedPoint_ge_of_le)

variable {μF μG : Measure ℝ} [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]

/-- The value of drawing a new job while keeping `θ`, given the value `M` of not staying:
`a(θ, M) = θ + ∫[ε′ + β max{(θ + ε′)/(1 − β), M}] dG`. -/
noncomputable def nealA (μG : Measure ℝ) (β θ M : ℝ) : ℝ :=
  θ + ∫ e, (e + β * max ((θ + e) / (1 - β)) M) ∂μG

theorem neal_integrable (hG : Integrable id μG) (β θ M : ℝ) :
    Integrable (fun e => e + β * max ((θ + e) / (1 - β)) M) μG :=
  hG.add (((((integrable_const θ).add hG).div_const _).sup (integrable_const M)).const_mul β)

theorem neal_A_diff (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ θ' M M' : ℝ) :
    |nealA μG β θ M - nealA μG β θ' M'| ≤ |θ - θ'| / (1 - β) + β * |M - M'| := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hI : |∫ e, (e + β * max ((θ + e) / (1 - β)) M) ∂μG -
      ∫ e, (e + β * max ((θ' + e) / (1 - β)) M') ∂μG| ≤
        β * (|θ - θ'| / (1 - β) + |M - M'|) := by
    rw [← integral_sub (neal_integrable hG β θ M) (neal_integrable hG β θ' M')]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ e, |e + β * max ((θ + e) / (1 - β)) M - (e + β * max ((θ' + e) / (1 - β)) M')| ∂μG
        ≤ ∫ _, β * (|θ - θ'| / (1 - β) + |M - M'|) ∂μG := integral_mono
          ((neal_integrable hG β θ M).sub (neal_integrable hG β θ' M')).abs
          (integrable_const _) fun e => by
            have e1 : e + β * max ((θ + e) / (1 - β)) M - (e + β * max ((θ' + e) / (1 - β)) M')
                = β * (max ((θ + e) / (1 - β)) M - max ((θ' + e) / (1 - β)) M') := by ring
            rw [e1, abs_mul, abs_of_nonneg hβ0]
            refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans ?_) hβ0
            have e2 : (θ + e) / (1 - β) - (θ' + e) / (1 - β) = (θ - θ') / (1 - β) := by ring
            rw [e2, abs_div, abs_of_pos hp]
            exact max_le (le_add_of_nonneg_right (abs_nonneg _))
              (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) hp.le))
      _ = β * (|θ - θ'| / (1 - β) + |M - M'|) := by simp
  have e3 : nealA μG β θ M - nealA μG β θ' M' = (θ - θ') +
      (∫ e, (e + β * max ((θ + e) / (1 - β)) M) ∂μG -
        ∫ e, (e + β * max ((θ' + e) / (1 - β)) M') ∂μG) := by
    rw [nealA, nealA]
    ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  have e4 : |θ - θ'| + β * (|θ - θ'| / (1 - β) + |M - M'|) =
      |θ - θ'| / (1 - β) + β * |M - M'| := by
    field_simp
    ring
  linarith

theorem neal_A_mono (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {θ θ' M M' : ℝ}
    (hθ : θ ≤ θ') (hM : M ≤ M') : nealA μG β θ M ≤ nealA μG β θ' M' := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine add_le_add hθ (integral_mono (neal_integrable hG β θ M) (neal_integrable hG β θ' M')
    fun e => add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max ?_ hM) hβ0))
  exact div_le_div_of_nonneg_right (by linarith) hp.le

/-- The map `M ↦ max{a(θ, M), Q}` is a `β`-contraction. -/
theorem neal_contracting (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (Q θ : ℝ) : ContractingWith ⟨β, hβ0⟩ (fun M => max (nealA μG β θ M) Q) :=
  ⟨hβ1, LipschitzWith.of_dist_le_mul fun M M' => by
    rw [Real.dist_eq, Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := neal_A_diff hG hβ0 hβ1 θ θ M M'
    simp only [sub_self, abs_zero, zero_div, zero_add] at this
    exact this⟩

/-- `M(θ, Q) = max{C(θ), Q}`, the value of not staying put. -/
noncomputable def nealM (μG : Measure ℝ) [IsProbabilityMeasure μG] (hG : Integrable id μG)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q θ : ℝ) : ℝ :=
  ContractingWith.fixedPoint _ (neal_contracting hG hβ0 hβ1 Q θ)

theorem nealM_eq (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q θ : ℝ) :
    max (nealA μG β θ (nealM μG hG hβ0 hβ1 Q θ)) Q = nealM μG hG hβ0 hβ1 Q θ :=
  ContractingWith.fixedPoint_isFixedPt (neal_contracting hG hβ0 hβ1 Q θ)

theorem nealM_unique (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {Q θ M : ℝ}
    (h : max (nealA μG β θ M) Q = M) : M = nealM μG hG hβ0 hβ1 Q θ :=
  ContractingWith.fixedPoint_unique (neal_contracting hG hβ0 hβ1 Q θ) h

/-- `M(θ, ·)` is `1`-Lipschitz. -/
theorem nealM_lip_Q (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q Q' θ : ℝ) :
    |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q' θ| ≤ |Q - Q'| := by
  have h1 : |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q' θ| ≤
      max (β * |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q' θ|) |Q - Q'| := by
    conv_lhs => rw [← nealM_eq hG hβ0 hβ1 Q θ, ← nealM_eq hG hβ0 hβ1 Q' θ]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max ?_ le_rfl)
    have := neal_A_diff hG hβ0 hβ1 θ θ (nealM μG hG hβ0 hβ1 Q θ) (nealM μG hG hβ0 hβ1 Q' θ)
    simpa using this
  by_contra hlt
  have hlt' := not_le.1 hlt
  rcases le_total (β * |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q' θ|) |Q - Q'| with h | h
  · rw [max_eq_right h] at h1
    linarith
  · rw [max_eq_left h] at h1
    have : 0 < |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q' θ| :=
      lt_of_le_of_lt (abs_nonneg _) hlt'
    nlinarith

/-- `M(·, Q)` is Lipschitz with constant `1/(1 − β)²`. -/
theorem nealM_lip_θ (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q θ θ' : ℝ) :
    |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q θ'| ≤ |θ - θ'| / (1 - β) ^ 2 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h1 : |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q θ'| ≤ |θ - θ'| / (1 - β) +
      β * |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q θ'| := by
    conv_lhs => rw [← nealM_eq hG hβ0 hβ1 Q θ, ← nealM_eq hG hβ0 hβ1 Q θ']
    exact (abs_max_sub_max_le_abs _ _ _).trans (neal_A_diff hG hβ0 hβ1 θ θ' _ _)
  have h2 : (1 - β) * |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q θ'| ≤
      |θ - θ'| / (1 - β) := by linarith
  rw [le_div_iff₀ (pow_pos hp 2)]
  have := mul_le_mul_of_nonneg_left h2 hp.le
  have e : (1 - β) * (|θ - θ'| / (1 - β)) = |θ - θ'| := by field_simp
  nlinarith

theorem nealM_mono_θ (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q : ℝ) :
    Monotone (nealM μG hG hβ0 hβ1 Q) := fun θ θ' hθ =>
  fixedPoint_ge_of_le (neal_contracting hG hβ0 hβ1 Q θ')
    (fun _ _ hM => max_le_max (neal_A_mono hG hβ0 hβ1 le_rfl hM) le_rfl)
    (fun _ => max_le_max (neal_A_mono hG hβ0 hβ1 hθ le_rfl) le_rfl) (nealM_eq hG hβ0 hβ1 Q θ)

/-- The value of a new job with career `θ`, `C_Q(θ) = a(θ, M(θ, Q))`. -/
noncomputable def nealCQ (μG : Measure ℝ) [IsProbabilityMeasure μG] (hG : Integrable id μG)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q θ : ℝ) : ℝ :=
  nealA μG β θ (nealM μG hG hβ0 hβ1 Q θ)

theorem nealCQ_lip (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q : ℝ) :
    LipschitzWith ⟨2 / (1 - β) ^ 2, by have := sub_pos.2 hβ1; positivity⟩
      (nealCQ μG hG hβ0 hβ1 Q) := LipschitzWith.of_dist_le_mul fun θ θ' => by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ 2 / (1 - β) ^ 2 * |θ - θ'|
  refine (neal_A_diff hG hβ0 hβ1 θ θ' _ _).trans ?_
  have h1 := nealM_lip_θ hG hβ0 hβ1 Q θ θ'
  have h2 : |θ - θ'| / (1 - β) ≤ |θ - θ'| / (1 - β) ^ 2 := by
    refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hp 2) ?_
    nlinarith
  have h3 : β * |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q θ'| ≤
      |θ - θ'| / (1 - β) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hβ0
    have h4 : β * (|θ - θ'| / (1 - β) ^ 2) ≤ |θ - θ'| / (1 - β) ^ 2 :=
      mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (pow_pos hp 2).le) hβ1.le
    linarith
  have e : 2 / (1 - β) ^ 2 * |θ - θ'| = |θ - θ'| / (1 - β) ^ 2 + |θ - θ'| / (1 - β) ^ 2 := by
    ring
  linarith

theorem neal_integrable_of_lipschitz {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable id μ)
    {K : NNReal} {f : ℝ → ℝ} (hf : LipschitzWith K f) : Integrable f μ := by
  refine Integrable.mono' (g := fun x => |f 0| + K * |x|)
    ((integrable_const _).add (hi.abs.const_mul _))
    hf.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have := hf.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
  rw [Real.norm_eq_abs]
  have h := abs_sub_abs_le_abs_sub (f x) (f 0)
  linarith

/-- The map `Q ↦ ∫ C_Q(θ′) dF(θ′)` whose fixed point is the value of a new life. -/
noncomputable def nealPhi (μF μG : Measure ℝ) [IsProbabilityMeasure μG] (hG : Integrable id μG)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q : ℝ) : ℝ :=
  ∫ θ, nealCQ μG hG hβ0 hβ1 Q θ ∂μF

theorem nealPhi_contracting (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ContractingWith ⟨β, hβ0⟩ (nealPhi μF μG hG hβ0 hβ1) :=
  ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => by
    rw [Real.dist_eq, Real.dist_eq, nealPhi, nealPhi,
      ← integral_sub (neal_integrable_of_lipschitz hF (nealCQ_lip hG hβ0 hβ1 Q))
        (neal_integrable_of_lipschitz hF (nealCQ_lip hG hβ0 hβ1 Q'))]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ θ, |nealCQ μG hG hβ0 hβ1 Q θ - nealCQ μG hG hβ0 hβ1 Q' θ| ∂μF
        ≤ ∫ _, β * |Q - Q'| ∂μF := integral_mono
          ((neal_integrable_of_lipschitz hF (nealCQ_lip hG hβ0 hβ1 Q)).sub
            (neal_integrable_of_lipschitz hF (nealCQ_lip hG hβ0 hβ1 Q'))).abs
          (integrable_const _) fun θ => by
            refine (neal_A_diff hG hβ0 hβ1 θ θ _ _).trans ?_
            simpa using mul_le_mul_of_nonneg_left (nealM_lip_Q hG hβ0 hβ1 Q Q' θ) hβ0
      _ = β * |Q - Q'| := by simp
      _ = _ := rfl⟩

/-- The value of drawing a new career-job pair, `Q`. -/
noncomputable def nealQ (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ℝ :=
  ContractingWith.fixedPoint _ (nealPhi_contracting hF hG hβ0 hβ1)

/-- The value function `v(θ, ε) = max{(θ + ε)/(1 − β), M(θ, Q)}`. -/
noncomputable def nealV (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ e : ℝ) : ℝ :=
  max ((θ + e) / (1 - β)) (nealM μG hG hβ0 hβ1 (nealQ μF μG hF hG hβ0 hβ1) θ)

/-- `C(θ) = θ + ∫[ε′ + βv(θ, ε′)] dG(ε′)`, the value of keeping `θ` and drawing a new job. -/
noncomputable def nealC (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ : ℝ) : ℝ :=
  θ + ∫ e, (e + β * nealV μF μG hF hG hβ0 hβ1 θ e) ∂μG

theorem nealC_eq (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ : ℝ) :
    nealC μF μG hF hG hβ0 hβ1 θ = nealCQ μG hG hβ0 hβ1 (nealQ μF μG hF hG hβ0 hβ1) θ := rfl

theorem nealM_eq_max (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ : ℝ) :
    nealM μG hG hβ0 hβ1 (nealQ μF μG hF hG hβ0 hβ1) θ =
      max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) :=
  (nealM_eq hG hβ0 hβ1 _ θ).symm

theorem nealQ_eq (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    nealQ μF μG hF hG hβ0 hβ1 = ∫ θ, ∫ e, (θ + e + β * nealV μF μG hF hG hβ0 hβ1 θ e) ∂μG ∂μF := by
  have h : nealPhi μF μG hG hβ0 hβ1 (nealQ μF μG hF hG hβ0 hβ1) = nealQ μF μG hF hG hβ0 hβ1 :=
    ContractingWith.fixedPoint_isFixedPt (nealPhi_contracting hF hG hβ0 hβ1)
  rw [← h, nealPhi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  change θ + ∫ e, (e + β * nealV μF μG hF hG hβ0 hβ1 θ e) ∂μG =
    ∫ e, (θ + e + β * nealV μF μG hF hG hβ0 hβ1 θ e) ∂μG
  have hI : Integrable (fun e => e + β * nealV μF μG hF hG hβ0 hβ1 θ e) μG :=
    neal_integrable hG β θ (nealM μG hG hβ0 hβ1 (nealQ μF μG hF hG hβ0 hβ1) θ)
  have : ∫ e, (θ + e + β * nealV μF μG hF hG hβ0 hβ1 θ e) ∂μG =
      ∫ e, (θ + (e + β * nealV μF μG hF hG hβ0 hβ1 θ e)) ∂μG := by
    congr 1
    funext e
    ring
  rw [this, integral_add (integrable_const θ) hI]
  simp

/-- **(6.5.1)** (LS, p. 173): `v` solves Neal's Bellman equation
`v(θ, ε) = max{θ + ε + βv(θ, ε), θ + ∫[ε′ + βv(θ, ε′)] dG, ∫∫[θ′ + ε′ + βv(θ′, ε′)] dG dF}`. -/
theorem eq_6_5_1 (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ e : ℝ) :
    nealV μF μG hF hG hβ0 hβ1 θ e =
      max (max (θ + e + β * nealV μF μG hF hG hβ0 hβ1 θ e) (nealC μF μG hF hG hβ0 hβ1 θ))
        (∫ θ', ∫ e', (θ' + e' + β * nealV μF μG hF hG hβ0 hβ1 θ' e') ∂μG ∂μF) := by
  rw [← nealQ_eq, max_assoc, ← nealM_eq_max]
  exact (fire_scalar hβ1).2 rfl

/-- LS, p. 173: (6.5.1) has no other solution: any `v` satisfying it equals `nealV`. -/
theorem neal_bellman_unique (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {v : ℝ → ℝ → ℝ}
    (hb : ∀ θ e, v θ e = max (max (θ + e + β * v θ e) (θ + ∫ e', (e' + β * v θ e') ∂μG))
      (∫ θ', ∫ e', (θ' + e' + β * v θ' e') ∂μG ∂μF)) :
    v = nealV μF μG hF hG hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set Q := ∫ θ', ∫ e', (θ' + e' + β * v θ' e') ∂μG ∂μF
  set Cv : ℝ → ℝ := fun θ => θ + ∫ e', (e' + β * v θ e') ∂μG
  have hform : ∀ θ e, v θ e = max ((θ + e) / (1 - β)) (max (Cv θ) Q) := fun θ e => by
    have := hb θ e
    rw [max_assoc] at this
    exact (fire_scalar hβ1).1 this
  have hM : ∀ θ, max (Cv θ) Q = nealM μG hG hβ0 hβ1 Q θ := fun θ => by
    refine nealM_unique hG hβ0 hβ1 ?_
    congr 1
    change θ + ∫ e', (e' + β * max ((θ + e') / (1 - β)) (max (Cv θ) Q)) ∂μG = Cv θ
    simp only [Cv]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    change _ = e + β * v θ e
    rw [hform θ e]
  have hv : ∀ θ e, v θ e = max ((θ + e) / (1 - β)) (nealM μG hG hβ0 hβ1 Q θ) := fun θ e => by
    rw [hform, hM]
  have hC : ∀ θ, Cv θ = nealCQ μG hG hβ0 hβ1 Q θ := fun θ => by
    simp only [Cv, nealCQ, nealA]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    change e + β * v θ e = _
    rw [hv]
  have hQ : nealPhi μF μG hG hβ0 hβ1 Q = Q := by
    rw [nealPhi]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_))
    change nealCQ μG hG hβ0 hβ1 Q θ = ∫ e', (θ + e' + β * v θ e') ∂μG
    rw [← hC]
    have hI : Integrable (fun e' => e' + β * v θ e') μG := by
      have := neal_integrable hG β θ (nealM μG hG hβ0 hβ1 Q θ)
      refine this.congr (Filter.Eventually.of_forall fun e => ?_)
      change _ = e + β * v θ e
      rw [hv]
    have : ∫ e', (θ + e' + β * v θ e') ∂μG = ∫ e', (θ + (e' + β * v θ e')) ∂μG := by
      congr 1
      funext e
      ring
    rw [this, integral_add (integrable_const θ) hI]
    simp [Cv]
  have hQQ : Q = nealQ μF μG hF hG hβ0 hβ1 :=
    ContractingWith.fixedPoint_unique (nealPhi_contracting hF hG hβ0 hβ1) hQ
  funext θ e
  rw [hv, nealV, ← hQQ]

/-- LS, p. 173: the value function is nondecreasing in `θ` and in `ε`. -/
theorem neal_v_mono (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    (∀ e, Monotone fun θ => nealV μF μG hF hG hβ0 hβ1 θ e) ∧
      ∀ θ, Monotone (nealV μF μG hF hG hβ0 hβ1 θ) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨fun e θ θ' h => max_le_max (div_le_div_of_nonneg_right (by linarith) hp.le)
    (nealM_mono_θ hG hβ0 hβ1 _ h), fun θ e e' h =>
      max_le_max (div_le_div_of_nonneg_right (by linarith) hp.le) le_rfl⟩

theorem neal_v_form (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ e : ℝ) :
    nealV μF μG hF hG hβ0 hβ1 θ e = max ((θ + e) / (1 - β))
      (max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1)) := by
  rw [nealV, nealM_eq_max]

/-- **(6.5.2)** (LS, p. 174): staying put is optimal, `θ + ε + βv(θ, ε) ≥ max{C(θ), Q}`, iff
`(θ + ε)/(1 − β) ≥ max{C(θ), Q}`, and then `v(θ, ε) = (θ + ε)/(1 − β)`. -/
theorem eq_6_5_2 (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ e : ℝ) :
    (max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) ≤
        θ + e + β * nealV μF μG hF hG hβ0 hβ1 θ e ↔
      max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) ≤ (θ + e) / (1 - β)) ∧
      (max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) ≤ (θ + e) / (1 - β) →
        nealV μF μG hF hG hβ0 hβ1 θ e = (θ + e) / (1 - β)) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set m := max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1)
  have hv := neal_v_form hF hG hβ0 hβ1 θ e
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => by rw [hv, max_eq_left h]⟩
  · by_contra hlt'
    have hlt := not_le.1 hlt'
    rw [max_eq_right hlt.le] at hv
    rw [hv] at h
    rw [div_lt_iff₀ hp] at hlt
    nlinarith
  · rw [hv, max_eq_left h]
    have : θ + e + β * ((θ + e) / (1 - β)) = (θ + e) / (1 - β) := by
      field_simp
      ring
    rw [this]
    exact h

/-- LS, p. 175: stay put iff `ε ≥ ε̄(θ) = max{(1 − β)C(θ) − θ, (1 − β)Q − θ}`. -/
theorem neal_epsbar (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ e : ℝ) :
    max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) ≤ (θ + e) / (1 - β) ↔
      max ((1 - β) * nealC μF μG hF hG hβ0 hβ1 θ - θ)
        ((1 - β) * nealQ μF μG hF hG hβ0 hβ1 - θ) ≤ e := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [max_le_iff, max_le_iff, le_div_iff₀ hp, le_div_iff₀ hp]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- LS, p. 176: in the new-life region, `Q ≥ max{(θ + ε)/(1 − β), C(θ)}`, the value is the
constant `Q`. -/
theorem neal_newlife (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {θ e : ℝ}
    (h : max ((θ + e) / (1 - β)) (nealC μF μG hF hG hβ0 hβ1 θ) ≤ nealQ μF μG hF hG hβ0 hβ1) :
    nealV μF μG hF hG hβ0 hβ1 θ e = nealQ μF μG hF hG hβ0 hβ1 := by
  rw [neal_v_form, ← max_assoc]
  exact max_eq_right h

/-- (6.5.3) (LS, p. 175): `C` is strictly increasing. -/
theorem neal_C_strictMono (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : StrictMono (nealC μF μG hF hG hβ0 hβ1) := fun θ θ' h => by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [nealC_eq, nealC_eq, nealCQ, nealCQ, nealA, nealA]
  refine add_lt_add_of_lt_of_le h (integral_mono (neal_integrable hG β θ _)
    (neal_integrable hG β θ' _) fun e => add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (max_le_max ?_ (nealM_mono_θ hG hβ0 hβ1 _ h.le)) hβ0))
  exact div_le_div_of_nonneg_right (by linarith) hp.le

theorem neal_C_continuous (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : Continuous (nealC μF μG hF hG hβ0 hβ1) :=
  (nealCQ_lip hG hβ0 hβ1 _).continuous

/-- **(6.5.4)** (LS, p. 176): if `C(θ̄) = Q`, the careers retained, `C(θ) ≥ Q` (6.5.3), are
exactly those with `θ ≥ θ̄`, independently of `ε`. -/
theorem eq_6_5_4 (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {θb : ℝ} (hθb : nealC μF μG hF hG hβ0 hβ1 θb = nealQ μF μG hF hG hβ0 hβ1)
    (θ : ℝ) : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ ↔ θb ≤ θ := by
  rw [← hθb]
  exact (neal_C_strictMono hF hG hβ0 hβ1).le_iff_le

/-- LS, p. 176: `θ̄` exists when `C` crosses `Q`: if `C(a) ≤ Q ≤ C(b)` with `a ≤ b`, then
`C(θ̄) = Q` for some `θ̄ ∈ [a, b]`. -/
theorem neal_thetabar_exists (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {a b : ℝ} (hab : a ≤ b)
    (ha : nealC μF μG hF hG hβ0 hβ1 a ≤ nealQ μF μG hF hG hβ0 hβ1)
    (hb : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 b) :
    ∃ θb ∈ Icc a b, nealC μF μG hF hG hβ0 hβ1 θb = nealQ μF μG hF hG hβ0 hβ1 :=
  intermediate_value_Icc hab (neal_C_continuous hF hG hβ0 hβ1).continuousOn ⟨ha, hb⟩

/-- LS, p. 176: the Bellman equation (6.5.5), `J(ε) = max{ε/(1 − β), ε + β∫J dG}`, has at most
one integrable solution. -/
theorem neal_J_unique {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {J₁ J₂ : ℝ → ℝ}
    (hi₁ : Integrable J₁ μG) (hi₂ : Integrable J₂ μG)
    (h₁ : ∀ e, J₁ e = max (e / (1 - β)) (e + β * ∫ x, J₁ x ∂μG))
    (h₂ : ∀ e, J₂ e = max (e / (1 - β)) (e + β * ∫ x, J₂ x ∂μG)) : J₁ = J₂ := by
  set K₁ := ∫ x, J₁ x ∂μG
  set K₂ := ∫ x, J₂ x ∂μG
  have hpt : ∀ e, |J₁ e - J₂ e| ≤ β * |K₁ - K₂| := fun e => by
    rw [h₁ e, h₂ e]
    refine (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  have hK : |K₁ - K₂| ≤ β * |K₁ - K₂| := by
    calc |K₁ - K₂| = |∫ x, (J₁ x - J₂ x) ∂μG| := by rw [integral_sub hi₁ hi₂]
      _ ≤ ∫ x, |J₁ x - J₂ x| ∂μG := abs_integral_le_integral_abs
      _ ≤ ∫ _, β * |K₁ - K₂| ∂μG := integral_mono (hi₁.sub hi₂).abs (integrable_const _) hpt
      _ = β * |K₁ - K₂| := by simp
  have h0 : |K₁ - K₂| = 0 := by
    have := abs_nonneg (K₁ - K₂)
    nlinarith
  funext e
  have := hpt e
  rw [h0, mul_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- `J(ε) = ε + β[v(θ, ε) − θ/(1 − β)]`, the value of a worker who keeps `θ` forever and has
just drawn job `ε`. -/
noncomputable def nealJ (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ e : ℝ) : ℝ :=
  e + β * (nealV μF μG hF hG hβ0 hβ1 θ e - θ / (1 - β))

/-- **(6.5.5)** (LS, p. 176): for a retained career, `C(θ) ≥ Q`, the function
`J(ε) = ε + β[v(θ, ε) − θ/(1 − β)]` solves `J(ε) = max{ε/(1 − β), ε + β∫J dG}`,
`C(θ) = θ/(1 − β) + ∫J dG`, and the stay-put cutoff is `ε̄(θ) = (1 − β)∫J dG`, the reservation
job of (6.5.5): `J(ε) = ε/(1 − β)` iff `ε ≥ ε̄`. -/
theorem eq_6_5_5 (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {θ : ℝ}
    (hθ : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ) :
    let J := nealJ μF μG hF hG hβ0 hβ1 θ
    Integrable J μG ∧ (∀ e, J e = max (e / (1 - β)) (e + β * ∫ x, J x ∂μG)) ∧
      nealC μF μG hF hG hβ0 hβ1 θ = θ / (1 - β) + ∫ x, J x ∂μG ∧
        max ((1 - β) * nealC μF μG hF hG hβ0 hβ1 θ - θ)
          ((1 - β) * nealQ μF μG hF hG hβ0 hβ1 - θ) = (1 - β) * ∫ x, J x ∂μG := by
  intro J
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set C := nealC μF μG hF hG hβ0 hβ1 θ
  have hv : ∀ e, nealV μF μG hF hG hβ0 hβ1 θ e = max ((θ + e) / (1 - β)) C := fun e => by
    rw [neal_v_form, max_eq_left hθ]
  have hJ : ∀ e, J e = e + β * max (e / (1 - β)) (C - θ / (1 - β)) := fun e => by
    change e + β * (nealV μF μG hF hG hβ0 hβ1 θ e - θ / (1 - β)) = _
    rw [hv, ← max_sub_sub_right,
      show (θ + e) / (1 - β) - θ / (1 - β) = e / (1 - β) by ring]
  have hI : Integrable J μG := by
    refine ((hG.add (((hG.div_const (1 - β)).sup (integrable_const (C - θ / (1 - β)))).const_mul
      β))).congr (Filter.Eventually.of_forall fun e => ?_)
    rw [hJ]
    rfl
  have hK : ∫ x, J x ∂μG = C - θ / (1 - β) := by
    have hI2 : Integrable (fun e => e + β * nealV μF μG hF hG hβ0 hβ1 θ e) μG := by
      refine (neal_integrable hG β θ C).congr (Filter.Eventually.of_forall fun e => ?_)
      change _ = e + β * nealV μF μG hF hG hβ0 hβ1 θ e
      rw [hv]
    have : ∫ x, J x ∂μG =
        ∫ x, ((x + β * nealV μF μG hF hG hβ0 hβ1 θ x) - β * (θ / (1 - β))) ∂μG := by
      congr 1
      funext x
      change x + β * (nealV μF μG hF hG hβ0 hβ1 θ x - θ / (1 - β)) = _
      ring
    rw [this, integral_sub hI2 (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    have hC : C = θ + ∫ x, (x + β * nealV μF μG hF hG hβ0 hβ1 θ x) ∂μG := rfl
    have e2 : θ / (1 - β) = θ + β * (θ / (1 - β)) := by field_simp; ring
    linarith
  refine ⟨hI, fun e => ?_, by rw [hK]; ring, ?_⟩
  · rw [hJ, hK]
    rcases le_total (e / (1 - β)) (C - θ / (1 - β)) with h | h
    · rw [max_eq_right h, max_eq_right]
      have : e + β * (e / (1 - β)) = e / (1 - β) := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_left h hβ0]
    · rw [max_eq_left h, max_eq_left]
      · field_simp
        ring
      · have : e + β * (e / (1 - β)) = e / (1 - β) := by field_simp; ring
        linarith [mul_le_mul_of_nonneg_left h hβ0]
  · rw [hK, max_eq_left (by nlinarith)]
    field_simp

/-- LS, p. 176: the reservation job `ε̄` is the same for all retained careers `θ ≥ θ̄`, and so is
`J`: the absence of `θ` from (6.5.5). -/
theorem neal_epsbar_indep (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {θ₁ θ₂ : ℝ}
    (h₁ : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ₁)
    (h₂ : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ₂) :
    nealJ μF μG hF hG hβ0 hβ1 θ₁ = nealJ μF μG hF hG hβ0 hβ1 θ₂ ∧
      max ((1 - β) * nealC μF μG hF hG hβ0 hβ1 θ₁ - θ₁)
          ((1 - β) * nealQ μF μG hF hG hβ0 hβ1 - θ₁) =
        max ((1 - β) * nealC μF μG hF hG hβ0 hβ1 θ₂ - θ₂)
          ((1 - β) * nealQ μF μG hF hG hβ0 hβ1 - θ₂) := by
  obtain ⟨hi₁, hb₁, -, he₁⟩ := eq_6_5_5 hF hG hβ0 hβ1 h₁
  obtain ⟨hi₂, hb₂, -, he₂⟩ := eq_6_5_5 hF hG hβ0 hβ1 h₂
  have hJ := neal_J_unique hβ0 hβ1 hi₁ hi₂ hb₁ hb₂
  refine ⟨hJ, ?_⟩
  rw [he₁, he₂, hJ]

end LS.SearchUnemployment
