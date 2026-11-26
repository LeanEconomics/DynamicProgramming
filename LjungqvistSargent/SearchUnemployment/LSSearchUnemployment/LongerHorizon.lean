/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Jovanovic

/-!
# A longer horizon version of Jovanovic's model (LS §6.9, pp. 197–199)

* (6.9.1): the scalar Kalman filter `K_t = Σ_t/(Σ_t + R)`, `Σ_{t+1} = Σ_tR/(Σ_t + R)`
  (`lhSigma`): `Σ_t > 0`, `1/Σ_{t+1} = 1/R + 1/Σ_t` with `R = σ_u²` (`lh_sigma_inv`; the text
  prints `σ_a²`), `Σ_t = Σ₀R/(R + tΣ₀)` (`lh_sigma_closed`), so `Σ_t` decreases strictly to `0`
  (`lh_sigma_strictAnti`, `lh_sigma_tendsto`). The estimates `m_t = (1 − K_t)m_{t−1} + K_ty_t`
  are the precision-weighted averages `Σ_{t+1}(µ/Σ₀ + Σ_{s ≤ t} y_s/R)` (`lh_mean_closed`), and
  `K_{t+1}Σ_{t+1} = Σ_{t+1} − Σ_{t+2}`, the variance of `m_{t+1}` given `yᵗ` (`lh_var_decomp`).
* (6.9.2)–(6.9.4): backward induction `v_{T+1} = J`, `v_t(m) = max{m + β∫v_{t+1} dN(m, s_t), βQ}`
  (`lhW`, `lhW_succ`), for any variances `s_t` (the text's `Σ_{T+1}` and `K_{t+1}Σ_{t+1}`,
  `lhVar`). Each `v_t` is nondecreasing, `1/(1 − β)`-Lipschitz, at least `βQ`, and
  `β`-Lipschitz in `Q` (`lhW_props`).
* (6.9.6): each period has a unique reservation wage `m̄_t`, for every `t = 0, …, T`
  (`eq_6_9_6`), and `m̄_{T+1} = θ̄ = β(1 − β)Q` (`eq_6_8_5`).
* (6.9.5) and the algorithm on p. 199: `Q ↦ ∫ v₀ dN(µ, K₀Σ₀)` is a `β`-contraction
  (`lh_Qmap_contracting`), so `Q` exists and is unique; the relaxed iteration
  `Q_{i+1} = gQ_i + (1 − g)Q̃_i`, `g ∈ [0, 1)`, is a `(g + (1 − g)β)`-contraction with the same
  fixed point, and converges to it (`lh_algorithm`).

Corrections. Step c of the algorithm should evaluate (6.9.5) with `v₀`, not `v₁` (the map above
uses `v₀`). (6.9.6) should run over `t = 0, …, T − 1` (`m̄₀` is needed). The recursion for the
precision is `(Σ_{t+1})⁻¹ = (σ_u²)⁻¹ + (Σ_t)⁻¹`.
-/

namespace LS.SearchUnemployment

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

/-- (6.9.1c): `Σ₀` given, `Σ_{t+1} = Σ_tR/(Σ_t + R)`. -/
noncomputable def lhSigma (S0 R : ℝ) : ℕ → ℝ
  | 0 => S0
  | t + 1 => lhSigma S0 R t * R / (lhSigma S0 R t + R)

/-- (6.9.1b): the Kalman gain `K_t = Σ_t/(Σ_t + R)`. -/
noncomputable def lhGain (S0 R : ℝ) (t : ℕ) : ℝ := lhSigma S0 R t / (lhSigma S0 R t + R)

theorem lh_sigma_pos {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (t : ℕ) : 0 < lhSigma S0 R t := by
  induction t with
  | zero => exact h0
  | succ t ih => exact div_pos (mul_pos ih hR) (add_pos ih hR)

/-- LS, p. 199 (corrected): `(Σ_{t+1})⁻¹ = R⁻¹ + (Σ_t)⁻¹` with `R = σ_u²`. -/
theorem lh_sigma_inv {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (t : ℕ) :
    (lhSigma S0 R (t + 1))⁻¹ = R⁻¹ + (lhSigma S0 R t)⁻¹ := by
  have h := lh_sigma_pos h0 hR t
  rw [lhSigma]
  field_simp

/-- LS, p. 199: `Σ_t = Σ₀R/(R + tΣ₀)`. -/
theorem lh_sigma_closed {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (t : ℕ) :
    lhSigma S0 R t = S0 * R / (R + t * S0) := by
  induction t with
  | zero => simp [lhSigma, hR.ne']
  | succ t ih =>
    rw [lhSigma, ih]
    have h1 : 0 < R + t * S0 := by positivity
    have h2 : 0 < R + (t + 1) * S0 := by positivity
    push_cast
    field_simp
    ring

/-- LS, p. 199: `Σ_{t+1} < Σ_t`. -/
theorem lh_sigma_strictAnti {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) :
    StrictAnti (lhSigma S0 R) := strictAnti_nat_of_succ_lt fun t => by
  have h := lh_sigma_pos h0 hR t
  rw [lhSigma, div_lt_iff₀ (add_pos h hR)]
  nlinarith

/-- LS, p. 199: `Σ_t → 0`: the match is eventually learned. -/
theorem lh_sigma_tendsto {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) :
    Tendsto (lhSigma S0 R) atTop (𝓝 0) := by
  have e : lhSigma S0 R = fun t : ℕ => S0 * R / (R + t * S0) :=
    funext (lh_sigma_closed h0 hR)
  rw [e]
  have h : Tendsto (fun t : ℕ => R + t * S0) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop).atTop_mul_const h0)
  simpa [div_eq_mul_inv] using h.inv_tendsto_atTop.const_mul (S0 * R)

/-- (6.9.1a): `m_{−1} = µ` (index `0`) and `m_t = (1 − K_t)m_{t−1} + K_ty_t` (index `t + 1`). -/
noncomputable def lhMean (S0 R μ : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => μ
  | t + 1 => (1 - lhGain S0 R t) * lhMean S0 R μ y t + lhGain S0 R t * y t

/-- (6.9.1a) (LS, p. 197): the recursive estimate is the precision-weighted average,
`m_{t−1} = Σ_t(µ/Σ₀ + ∑_{s < t} y_s/R)`. -/
theorem lh_mean_closed {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (μ : ℝ) (y : ℕ → ℝ) (t : ℕ) :
    lhMean S0 R μ y t =
      lhSigma S0 R t * (μ / S0 + (∑ s ∈ Finset.range t, y s) / R) := by
  induction t with
  | zero =>
    simp only [lhMean, lhSigma, Finset.range_zero, Finset.sum_empty, zero_div, add_zero]
    field_simp
  | succ t ih =>
    have h := lh_sigma_pos h0 hR t
    rw [lhMean, ih, lhGain, Finset.sum_range_succ, lhSigma]
    field_simp
    ring

/-- LS, p. 198: `m_{t+1} ∼ N(m_t, K_{t+1}Σ_{t+1})` given `yᵗ`: the variance is
`K_{t+1}Σ_{t+1} = Σ_{t+1} − Σ_{t+2}`, the drop in the conditional variance of `θ`. -/
theorem lh_var_decomp {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (t : ℕ) :
    lhGain S0 R (t + 1) * lhSigma S0 R (t + 1) = lhSigma S0 R (t + 1) - lhSigma S0 R (t + 2) := by
  have h := lh_sigma_pos h0 hR (t + 1)
  have e : lhSigma S0 R (t + 2) = lhSigma S0 R (t + 1) * R / (lhSigma S0 R (t + 1) + R) := rfl
  rw [lhGain, e]
  field_simp
  ring

/-- The variances of the text: `Σ_{T+1}` for `v_T` (step `0`) and `K_{t+1}Σ_{t+1}` for `v_t`,
`t = T − j` (step `j ≥ 1`). -/
noncomputable def lhVar (S0 R : ℝ) (T j : ℕ) : ℝ≥0 :=
  if j = 0 then (lhSigma S0 R (T + 1)).toNNReal
  else (lhGain S0 R (T - j + 1) * lhSigma S0 R (T - j + 1)).toNNReal

/-- LS, p. 198: for `Σ₀, R > 0` the variances are the Kalman values: `Σ_{T+1}` at step `0` and
`K_{t+1}Σ_{t+1}`, `t = T − j`, at step `j ≥ 1`, all positive. -/
theorem lh_var_coe {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (T : ℕ) :
    ((lhVar S0 R T 0 : ℝ) = lhSigma S0 R (T + 1) ∧ 0 < lhSigma S0 R (T + 1)) ∧
      ∀ j, j ≠ 0 → (lhVar S0 R T j : ℝ) = lhGain S0 R (T - j + 1) * lhSigma S0 R (T - j + 1) ∧
        0 < lhGain S0 R (T - j + 1) * lhSigma S0 R (T - j + 1) := by
  have hpos : ∀ t, 0 < lhGain S0 R t * lhSigma S0 R t := fun t => by
    have h := lh_sigma_pos h0 hR t
    exact mul_pos (div_pos h (add_pos h hR)) h
  refine ⟨⟨?_, lh_sigma_pos h0 hR _⟩, fun j hj => ⟨?_, hpos _⟩⟩
  · simp [lhVar, (lh_sigma_pos h0 hR (T + 1)).le]
  · simp [lhVar, hj, (hpos (T - j + 1)).le]

/-- (6.9.2)–(6.9.4): `lhW s Q 0 = v_{T+1} = J` and
`lhW s Q (j + 1) = v_{T−j}`, `v(m) = max{m + β∫v′ dN(m, s_j), βQ}`. -/
noncomputable def lhW (β : ℝ) (s : ℕ → ℝ≥0) (Q : ℝ) : ℕ → ℝ → ℝ
  | 0 => jovJ β Q
  | j + 1 => fun m => max (m + β * ∫ x, lhW β s Q j x ∂(gaussianReal m (s j))) (β * Q)

theorem lhW_succ (β : ℝ) (s : ℕ → ℝ≥0) (Q : ℝ) (j : ℕ) (m : ℝ) :
    lhW β s Q (j + 1) m = max (m + β * ∫ x, lhW β s Q j x ∂(gaussianReal m (s j))) (β * Q) :=
  rfl

/-- (6.9.2)–(6.9.4): every `v_t` is `1/(1 − β)`-Lipschitz, nondecreasing, at least `βQ`, and
`β`-Lipschitz in `Q`. -/
theorem lhW_props {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : ℕ → ℝ≥0) (j : ℕ) :
    ∀ Q, LipschitzWith (1 / (1 - β)).toNNReal (lhW β s Q j) ∧ Monotone (lhW β s Q j) ∧
      (∀ m, β * Q ≤ lhW β s Q j m) ∧ ∀ Q' m, |lhW β s Q j m - lhW β s Q' j m| ≤ β * |Q - Q'| := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  induction j with
  | zero =>
    intro Q
    exact ⟨jov_J_lip hβ1 Q, jov_J_mono hβ1 Q, fun m => le_max_right _ _,
      fun Q' m => jov_J_Q hβ0 Q Q' m⟩
  | succ j ih =>
    intro Q
    obtain ⟨hL, hM, -, -⟩ := ih Q
    refine ⟨LipschitzWith.of_dist_le_mul fun m m' => ?_, fun m m' h => ?_,
      fun m => le_max_right _ _, fun Q' m => ?_⟩
    · have h := (gs_lip hL (s j)).dist_le_mul m m'
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), lhW_succ, lhW_succ]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have e : m + β * ∫ x, lhW β s Q j x ∂(gaussianReal m (s j)) -
          (m' + β * ∫ x, lhW β s Q j x ∂(gaussianReal m' (s j))) = (m - m') + β *
            (∫ x, lhW β s Q j x ∂(gaussianReal m (s j)) -
              ∫ x, lhW β s Q j x ∂(gaussianReal m' (s j))) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hβ0]
      have e2 : 1 / (1 - β) * |m - m'| = |m - m'| + β * (1 / (1 - β) * |m - m'|) := by
        field_simp
        ring
      rw [e2]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hβ0)
    · rw [lhW_succ, lhW_succ]
      exact max_le_max (add_le_add h (mul_le_mul_of_nonneg_left (gs_mono hL hM (s j) h) hβ0))
        le_rfl
    · obtain ⟨hL', -, -, -⟩ := ih Q'
      obtain ⟨-, -, -, hQ⟩ := ih Q
      rw [lhW_succ, lhW_succ]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
        refine (mul_le_mul_of_nonneg_left (gs_diff_le hL hL' (hQ Q') m (s j)) hβ0).trans ?_
        exact mul_le_of_le_one_left (mul_nonneg hβ0 (abs_nonneg _)) hβ1.le
      · rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]

/-- A root lemma: if `f` is Lipschitz, nondecreasing and `f ≥ b`, then
`A(m) = m + β∫f dN(m, s)` takes every value exactly once. -/
theorem lh_root {β : ℝ} (hβ0 : 0 ≤ β) {s : ℝ≥0} {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f)
    (hm : Monotone f) {b : ℝ} (hb : ∀ x, b ≤ f x) (target : ℝ) :
    ∃! mb, mb + β * ∫ x, f x ∂(gaussianReal mb s) = target := by
  set A := fun m => m + β * ∫ x, f x ∂(gaussianReal m s)
  have hsm : StrictMono A := fun m m' h =>
    add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (gs_mono hf hm s h.le) hβ0)
  have hcont : Continuous A :=
    continuous_id.add (continuous_const.mul (gs_lip hf s).continuous)
  have hlow : ∀ m, m + β * b ≤ A m := fun m => by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
    have := integral_mono (integrable_const b) (gs_integrable_lip (m := m) (v := s) hf) hb
    simpa using this
  set C := ∫ z, f z ∂(gaussianReal 0 s)
  have hup : ∀ m ≤ 0, A m ≤ m + β * C := fun m hm0 => by
    simp only [A]
    rw [gs_shift hf.continuous]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
    exact integral_mono (gs_integrable_lip (gs_lip_shift hf m)) (gs_integrable_lip hf)
      fun z => hm (by linarith)
  set a := min 0 (target - β * C)
  set c := target - β * b
  have ha : A a ≤ target := by
    have := hup a (min_le_left _ _)
    have : a ≤ target - β * C := min_le_right _ _
    linarith
  have hc : target ≤ A c := by
    have := hlow c
    simp only [c] at this ⊢
    linarith
  obtain ⟨mb, -, hmb⟩ := intermediate_value_uIcc hcont.continuousOn
    (show target ∈ uIcc (A a) (A c) from by
      rw [uIcc_of_le (ha.trans hc)]
      exact ⟨ha, hc⟩)
  exact ⟨mb, hmb, fun y hy => hsm.injective (hy.trans hmb.symm)⟩

/-- **(6.9.6)** (LS, p. 198): every period `t = 0, …, T` (step `j = T − t`) has a unique
reservation wage `m̄_t` with `m̄_t + β∫v_{t+1} dN(m̄_t, s_t) = βQ`, and `v_t(m) = βQ` below it,
`v_t(m) = m + β∫v_{t+1} dN(m, s_t)` above it. -/
theorem eq_6_9_6 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : ℕ → ℝ≥0) (Q : ℝ) (j : ℕ) :
    ∃ mb, (mb + β * ∫ x, lhW β s Q j x ∂(gaussianReal mb (s j)) = β * Q ∧
      ∀ y, y + β * ∫ x, lhW β s Q j x ∂(gaussianReal y (s j)) = β * Q → y = mb) ∧
      (∀ m, m ≤ mb → lhW β s Q (j + 1) m = β * Q) ∧
      ∀ m, mb ≤ m → lhW β s Q (j + 1) m = m + β * ∫ x, lhW β s Q j x ∂(gaussianReal m (s j)) := by
  obtain ⟨hL, hM, hb, -⟩ := lhW_props hβ0 hβ1 s j Q
  obtain ⟨mb, hmb, huniq⟩ := lh_root hβ0 (s := s j) hL hM hb (β * Q)
  have hmono : Monotone fun m => m + β * ∫ x, lhW β s Q j x ∂(gaussianReal m (s j)) :=
    fun m m' h => add_le_add h (mul_le_mul_of_nonneg_left (gs_mono hL hM (s j) h) hβ0)
  refine ⟨mb, ⟨hmb, huniq⟩, fun m h => max_eq_right ?_, fun m h => max_eq_left ?_⟩
  · rw [← hmb]
    exact hmono h
  · rw [← hmb]
    exact hmono h

/-- (6.9.5): `Q̃(Q) = ∫ v₀ dN(µ, K₀Σ₀)`, with `v₀ = lhW s Q (T + 1)`. -/
noncomputable def lhQmap (β : ℝ) (s : ℕ → ℝ≥0) (T : ℕ) (μ : ℝ) (sG : ℝ≥0) (Q : ℝ) : ℝ :=
  ∫ m, lhW β s Q (T + 1) m ∂(gaussianReal μ sG)

/-- **(6.9.5)** (LS, p. 198): `Q ↦ ∫ v₀ dN(µ, K₀Σ₀)` is a `β`-contraction, so (6.9.2)–(6.9.5)
have a unique solution `Q`. -/
theorem lh_Qmap_contracting {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : ℕ → ℝ≥0) (T : ℕ) (μ : ℝ)
    (sG : ℝ≥0) : ContractingWith ⟨β, hβ0⟩ (lhQmap β s T μ sG) :=
  ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => by
    rw [Real.dist_eq, Real.dist_eq]
    exact gs_diff_le (lhW_props hβ0 hβ1 s (T + 1) Q).1 (lhW_props hβ0 hβ1 s (T + 1) Q').1
      ((lhW_props hβ0 hβ1 s (T + 1) Q).2.2.2 Q') μ sG⟩

/-- The algorithm on p. 199: for a relaxation parameter `g ∈ [0, 1)`, the map
`Q ↦ gQ + (1 − g)Q̃(Q)` is a `(g + (1 − g)β)`-contraction whose fixed points are those of `Q̃`,
and its iterates converge to the unique solution `Q` from any guess. -/
theorem lh_algorithm {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : ℕ → ℝ≥0) (T : ℕ) (μ : ℝ)
    (sG : ℝ≥0) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    (∀ Q Q', |(g * Q + (1 - g) * lhQmap β s T μ sG Q) - (g * Q' + (1 - g) * lhQmap β s T μ sG Q')|
      ≤ (g + (1 - g) * β) * |Q - Q'|) ∧ g + (1 - g) * β < 1 ∧
      (∀ Q, g * Q + (1 - g) * lhQmap β s T μ sG Q = Q ↔ lhQmap β s T μ sG Q = Q) ∧
      ∀ Q₁, Tendsto (fun i => (fun Q => g * Q + (1 - g) * lhQmap β s T μ sG Q)^[i] Q₁) atTop
        (𝓝 (ContractingWith.fixedPoint _ (lh_Qmap_contracting hβ0 hβ1 s T μ sG))) := by
  have hc := lh_Qmap_contracting hβ0 hβ1 s T μ sG
  have hlip : ∀ Q Q', |(g * Q + (1 - g) * lhQmap β s T μ sG Q) -
      (g * Q' + (1 - g) * lhQmap β s T μ sG Q')| ≤ (g + (1 - g) * β) * |Q - Q'| := fun Q Q' => by
    have h := hc.2.dist_le_mul Q Q'
    rw [Real.dist_eq, Real.dist_eq] at h
    change _ ≤ β * _ at h
    have e : (g * Q + (1 - g) * lhQmap β s T μ sG Q) - (g * Q' + (1 - g) * lhQmap β s T μ sG Q') =
        g * (Q - Q') + (1 - g) * (lhQmap β s T μ sG Q - lhQmap β s T μ sG Q') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hg0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - g)]
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 - g)]
  have hρ : g + (1 - g) * β < 1 := by nlinarith
  have hρ0 : 0 ≤ g + (1 - g) * β := by nlinarith
  have hfix : ∀ Q, g * Q + (1 - g) * lhQmap β s T μ sG Q = Q ↔ lhQmap β s T μ sG Q = Q :=
    fun Q => by
      have h1 : (1 : ℝ) - g ≠ 0 := by linarith
      constructor
      · intro h
        have : (1 - g) * (lhQmap β s T μ sG Q - Q) = 0 := by linarith
        rcases mul_eq_zero.1 this with h2 | h2
        · exact absurd h2 h1
        · linarith
      · intro h
        rw [h]
        ring
  refine ⟨hlip, hρ, hfix, fun Q₁ => ?_⟩
  have hc' : ContractingWith ⟨g + (1 - g) * β, hρ0⟩
      (fun Q => g * Q + (1 - g) * lhQmap β s T μ sG Q) :=
    ⟨hρ, LipschitzWith.of_dist_le_mul fun Q Q' => by
      rw [Real.dist_eq, Real.dist_eq]
      exact hlip Q Q'⟩
  have hsame : ContractingWith.fixedPoint _ hc' = ContractingWith.fixedPoint _ hc := by
    refine ContractingWith.fixedPoint_unique hc ?_
    exact (hfix _).1 (ContractingWith.fixedPoint_isFixedPt hc')
  rw [← hsame]
  exact ContractingWith.tendsto_iterate_fixedPoint hc' Q₁

end LS.SearchUnemployment
