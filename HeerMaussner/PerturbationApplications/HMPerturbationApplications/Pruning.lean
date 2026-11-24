/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Algebra.Field.GeomSum
import RationalExpectations.LinearSystems
import HMPerturbationApplications.Moments

/-!
# Pruning: stability of the pruned second- and third-order systems

HM, §4.2.4 ("Pruning: inducing stationarity"), pp. 166–169, after Andreasen, Fernández-Villaverde
and Rubio-Ramírez (2018). The state is split into first-, second- and third-order components;
each obeys a linear recursion `x_{t+1} = h x_t + u_t` with the stable matrix `h = h^x_x` (or the
stable `H^w_w`), driven by inputs built from the lower-order components:
`u^s_t = ½(I ⊗ w̄^{fᵀ}_t)h_ww w̄^f_t + ½h_σσ` (4.24c) and
`u^r_t = (I ⊗ w̄^{fᵀ}_t)h_wwx w̄ˢ_t + (1/6)(I ⊗ w̄^{fᵀ} ⊗ w̄^{fᵀ})h_www w̄^f_t + ½(I ⊗ w̄^{fᵀ})h_σσw
+ (1/6)h_σσσ` (4.24e).

The book's claim ("`x̄ˢ` cannot diverge", "the processes … are stable") is proved here as
boundedness of all moments of the given order (mean-square stability for `p = 2`), which is the
precise content of the argument (the strict stationarity of the pruned process needs its
starting distribution and is not claimed).

* `pruned_iterate`: `x_t = h^tx_0 + Σ_{s<t}h^{t−1−s}u_s`.
* `pruned_linear_bounded`: if `‖h^kz‖ ≤ Ka^k‖z‖` (`a < 1`, which holds for every matrix with
  eigenvalues inside the unit circle, Miao's `hasGeomDecay_of_isStableMatrix`) and the inputs
  are bounded in `L^p`, the solution is bounded in `L^p`: `‖x_t‖_p ≤ K‖x_0‖_p + KB/(1 − a)`. It
  covers the first-order system (4.24a)–(4.24b) (inputs: the shocks).
* `fn_8_symm`, `fn_9_cross`: the symmetric-Hessian identities of footnotes 8 and 9.
* `quadTerm_norm_le`, `quad_input_bounded`, `eq_4_24c_bounded`: the second-order input is
  bounded in `L^p` when `w̄^f` is bounded in `L^{2p}`, hence `x̄ˢ` is bounded in `L^p`.
* `cubicInput`, `cubicInput_norm_le`, `cubic_input_bounded`, `eq_4_24e_bounded`: the
  third-order input is bounded in `L^p` when `w̄^f` is bounded in `L^{3p}` (and `L^{2p}`, `L^p`) and
  `w̄ˢ` in `L^{2p}`, hence `x̄^r` is bounded in `L^p`.
-/

namespace HM.PerturbationApplications

open MeasureTheory Matrix Finset
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- HM, (4.24c)/(4.24e), p. 168: the solution of `x_{t+1} = hx_t + u_t` is
`x_t = h^tx_0 + Σ_{s<t}h^{t−1−s}u_s`. -/
theorem pruned_iterate (h : Matrix ι ι ℝ) (x u : ℕ → ι → ℝ)
    (hrec : ∀ t, x (t + 1) = h *ᵥ x t + u t) (t : ℕ) :
    x t = (h ^ t) *ᵥ x 0 + ∑ s ∈ range t, (h ^ (t - 1 - s)) *ᵥ u s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hrec t, ih, mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_sum, sum_range_succ,
      show t + 1 - 1 - t = 0 by omega, pow_zero, one_mulVec, add_assoc]
    congr 2
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [mulVec_mulVec, ← pow_succ']
    congr 2
    omega

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [DecidableEq ι] in
theorem aesm_mulVec (A : Matrix ι ι ℝ) {v : Ω → ι → ℝ} (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun ω => A *ᵥ v ω) μ :=
  (Continuous.matrix_mulVec continuous_const continuous_id).comp_aestronglyMeasurable hv

/-- HM, p. 168 ("the system … constitutes a stable first-order stochastic difference
equation", "`x̄ˢ_t` cannot diverge"): if `‖h^kz‖ ≤ Ka^k‖z‖` with `0 ≤ a < 1` and the inputs `u_t`
are bounded in `L^p` (`p ≥ 1`) by `b`, the solution of `x_{t+1} = hx_t + u_t` is bounded in
`L^p`: `‖x_t‖_p ≤ Kb₀ + Kb/(1 − a)`. -/
theorem pruned_linear_bounded {p : ℝ≥0∞} (hp : 1 ≤ p) (h : Matrix ι ι ℝ) {K a : ℝ}
    (hdec : Miao.RationalExpectations.HasGeomDecay h K a) (x u : ℕ → Ω → ι → ℝ)
    (hrec : ∀ t ω, x (t + 1) ω = h *ᵥ x t ω + u t ω) (hx0 : AEStronglyMeasurable (x 0) μ)
    (hu : ∀ t, AEStronglyMeasurable (u t) μ) {b0 b : ℝ} (hb0 : 0 ≤ b0) (hb : 0 ≤ b)
    (hB0 : eLpNorm (x 0) p μ ≤ ENNReal.ofReal b0) (hB : ∀ t, eLpNorm (u t) p μ ≤ ENNReal.ofReal b)
    (t : ℕ) : eLpNorm (x t) p μ ≤ ENNReal.ofReal (K * b0 + K * b / (1 - a)) := by
  obtain ⟨ha0, ha1, hK0, hk⟩ := hdec
  have hx : x t = (fun ω => (h ^ t) *ᵥ x 0 ω) + ∑ s ∈ range t, fun ω => (h ^ (t - 1 - s)) *ᵥ u s ω
      := by
    funext ω
    rw [pruned_iterate h (fun t => x t ω) (fun t => u t ω) (fun t => hrec t ω) t]
    simp [Finset.sum_apply]
  have hterm : ∀ (m : ℕ) (v : Ω → ι → ℝ) (c : ℝ), AEStronglyMeasurable v μ →
      eLpNorm v p μ ≤ ENNReal.ofReal c →
        eLpNorm (fun ω => (h ^ m) *ᵥ v ω) p μ ≤ ENNReal.ofReal (K * a ^ m * c) := by
    intro m v c hv hc
    have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aesm_mulVec (h ^ m) hv)
      (Filter.Eventually.of_forall fun ω => hk m (v ω)) p
    refine h1.trans ?_
    have hKa : 0 ≤ K * a ^ m := mul_nonneg hK0 (pow_nonneg ha0 m)
    rw [ENNReal.ofReal_mul hKa]
    exact mul_le_mul_right hc _
  have hsum : ∑ s ∈ range t, a ^ (t - 1 - s) ≤ 1 / (1 - a) := by
    rw [sum_range_reflect (fun j => a ^ j) t, geom_sum_eq (ne_of_lt ha1) t]
    have e : (a ^ t - 1) / (a - 1) = (1 - a ^ t) / (1 - a) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg ha0 t]) (by linarith)
  rw [hx]
  refine (eLpNorm_add_le hp).trans ?_
  refine (add_le_add (hterm t _ b0 hx0 hB0) ((eLpNorm_sum_le hp).trans
    (sum_le_sum fun s _ => hterm _ _ b (hu s) (hB s)))).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg (mul_nonneg hK0 (pow_nonneg ha0 _)) hb,
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hK0 (pow_nonneg ha0 _)) hb0)
      (sum_nonneg fun s _ => mul_nonneg (mul_nonneg hK0 (pow_nonneg ha0 _)) hb)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∑ s ∈ range t, K * a ^ (t - 1 - s) * b = K * b * ∑ s ∈ range t, a ^ (t - 1 - s) := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  rw [e]
  have h1 : K * a ^ t * b0 ≤ K * b0 := by
    have := pow_le_one₀ ha0 ha1.le (n := t)
    nlinarith [mul_nonneg hK0 hb0]
  have h2 : K * b * ∑ s ∈ range t, a ^ (t - 1 - s) ≤ K * b * (1 / (1 - a)) :=
    mul_le_mul_of_nonneg_left hsum (mul_nonneg hK0 hb)
  have h3 : K * b * (1 / (1 - a)) = K * b / (1 - a) := by ring
  linarith

omit [DecidableEq ι] in
/-- HM, footnote 8, p. 168: for symmetric `H`,
`½w_fᵀHwₛ + ½wₛᵀHw_f = w_fᵀHwₛ`. -/
theorem fn_8_symm (H : Matrix ι ι ℝ) (hH : Hᵀ = H) (wf ws : ι → ℝ) :
    (1 / 2 : ℝ) * (wf ⬝ᵥ (H *ᵥ ws)) + (1 / 2 : ℝ) * (ws ⬝ᵥ (H *ᵥ wf)) = wf ⬝ᵥ (H *ᵥ ws) := by
  have : ws ⬝ᵥ (H *ᵥ wf) = wf ⬝ᵥ (H *ᵥ ws) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  rw [this]; ring

omit [DecidableEq ι] in
/-- HM, footnote 9, p. 169: for symmetric `H`, the part of
`(w_f + wₛ)ᵀH(w_f + wₛ)` of order less than four is `w_fᵀHw_f + 2w_fᵀHwₛ` (the remainder
`wₛᵀHwₛ` is of fourth order). -/
theorem fn_9_cross (H : Matrix ι ι ℝ) (hH : Hᵀ = H) (wf ws : ι → ℝ) :
    (wf + ws) ⬝ᵥ (H *ᵥ (wf + ws)) =
      wf ⬝ᵥ (H *ᵥ wf) + 2 * (wf ⬝ᵥ (H *ᵥ ws)) + ws ⬝ᵥ (H *ᵥ ws) := by
  have : ws ⬝ᵥ (H *ᵥ wf) = wf ⬝ᵥ (H *ᵥ ws) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, this]
  ring

omit [DecidableEq ι] in
/-- The sup-norm bound `|Σ_{a,b}H_{ab}v_av_b| ≤ (Σ_{a,b}|H_{ab}|)‖v‖²`. -/
theorem quadForm_abs_le (H : Matrix ι ι ℝ) (v : ι → ℝ) :
    |v ⬝ᵥ (H *ᵥ v)| ≤ (∑ a, ∑ b, |H a b|) * ‖v‖ ^ 2 := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have ha := norm_le_pi_norm v a
  have hb := norm_le_pi_norm v b
  rw [Real.norm_eq_abs] at ha hb
  have : |v a| * |v b| ≤ ‖v‖ ^ 2 := by
    rw [sq]; exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
  nlinarith [abs_nonneg (H a b), abs_nonneg (v a), abs_nonneg (v b)]

omit [DecidableEq ι] in
/-- The second-order input `½(I ⊗ wᵀ)h_ww w + ½h_σσ` of (4.24c) is bounded by `C‖w‖² + c`. -/
theorem quadTerm_norm_le {κ : Type*} [Fintype κ] (Hq : κ → Matrix ι ι ℝ) (hσ : κ → ℝ)
    (v : ι → ℝ) :
    ‖(1 / 2 : ℝ) • quadTerm Hq v + (1 / 2 : ℝ) • hσ‖ ≤
      (1 / 2) * (∑ i, ∑ a, ∑ b, |Hq i a b|) * ‖v‖ ^ 2 + (1 / 2) * ‖hσ‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hq : ‖quadTerm Hq v‖ ≤ (∑ i, ∑ a, ∑ b, |Hq i a b|) * ‖v‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine (quadForm_abs_le (Hq i) v).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact single_le_sum (f := fun i => ∑ a, ∑ b, |Hq i a b|)
      (fun j _ => by positivity) (mem_univ i)
  nlinarith

omit [DecidableEq ι] in
/-- An `L^p` bound for inputs dominated by `C‖w‖² + c`: `‖u‖_p ≤ C‖w‖_{2p}² + c` (on a
probability space, `1 ≤ p`). -/
theorem quad_input_bounded [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {E : Type*} [NormedAddCommGroup E] {u : Ω → E} {w : Ω → ι → ℝ} (hu : AEStronglyMeasurable u μ)
    (hw : AEStronglyMeasurable w μ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hpt' : ∀ ω, ‖u ω‖ ≤ C * ‖w ω‖ ^ 2 + c) :
    eLpNorm u p μ ≤ ENNReal.ofReal C * eLpNorm w (p * 2) μ ^ (2 : ℝ) + ENNReal.ofReal c := by
  have h1 : eLpNorm u p μ ≤ eLpNorm (fun ω => C * ‖w ω‖ ^ (2 : ℝ) + c) p μ :=
    eLpNorm_mono_ae_real hu (Filter.Eventually.of_forall fun ω => by
      rw [Real.rpow_two]; exact hpt' ω)
  refine h1.trans ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_))
  · have h2 : eLpNorm (fun ω => C * ‖w ω‖ ^ (2 : ℝ)) p μ ≤
        ENNReal.ofReal C * eLpNorm (fun ω => ‖w ω‖ ^ (2 : ℝ)) p μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hw.norm.pow 2).congr (Filter.Eventually.of_forall
        fun ω => by simp only [Pi.pow_apply, Real.rpow_two]) |>.const_mul C)
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]) p
    rw [eLpNorm_norm_rpow w hw (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] at h2
    exact h2
  · rw [eLpNorm_const _ (by positivity) (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_eq_ofReal hc]

/-- HM, (4.24c), p. 168, **mean-square stability of the pruned second-order system**: if
`‖h^kz‖ ≤ Ka^k‖z‖` (`a < 1`), the first-order component `w̄^f_t` is bounded in `L^{2p}` and
`x̄ˢ_{t+1} = hx̄ˢ_t + ½(I ⊗ w̄^{fᵀ}_t)h_ww w̄^f_t + ½h_σσ` with `x̄ˢ_0 ∈ L^p`, then `x̄ˢ_t` is
bounded in `L^p` (`1 ≤ p`; `p = 2`: bounded second moments). -/
theorem eq_4_24c_bounded [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : Matrix ι ι ℝ) {K a : ℝ}
    (hdec : Miao.RationalExpectations.HasGeomDecay h K a) (Hq : ι → Matrix κ κ ℝ) (hσ : ι → ℝ)
    (wf : ℕ → Ω → κ → ℝ) (xs : ℕ → Ω → ι → ℝ) (hwf : ∀ t, AEStronglyMeasurable (wf t) μ)
    (hx0 : AEStronglyMeasurable (xs 0) μ) {W b0 : ℝ} (hW : 0 ≤ W) (hb0 : 0 ≤ b0)
    (hWb : ∀ t, eLpNorm (wf t) (p * 2) μ ≤ ENNReal.ofReal W)
    (hB0 : eLpNorm (xs 0) p μ ≤ ENNReal.ofReal b0)
    (hrec : ∀ t ω, xs (t + 1) ω =
      h *ᵥ xs t ω + ((1 / 2 : ℝ) • quadTerm Hq (wf t ω) + (1 / 2 : ℝ) • hσ)) :
    ∃ M : ℝ, ∀ t, eLpNorm (xs t) p μ ≤ ENNReal.ofReal M := by
  set C := (1 / 2) * (∑ i, ∑ a, ∑ b, |Hq i a b|) with hCdef
  set c := (1 / 2) * ‖hσ‖ with hcdef
  have hC : 0 ≤ C := by positivity
  have hc : 0 ≤ c := by positivity
  have hmeas : ∀ t, AEStronglyMeasurable
      (fun ω => (1 / 2 : ℝ) • quadTerm Hq (wf t ω) + (1 / 2 : ℝ) • hσ) μ := fun t => by
    have hq : Continuous (fun v : κ → ℝ => (1 / 2 : ℝ) • quadTerm Hq v + (1 / 2 : ℝ) • hσ) := by
      unfold quadTerm; fun_prop
    exact hq.comp_aestronglyMeasurable (hwf t)
  have hb : ∀ t, eLpNorm (fun ω => (1 / 2 : ℝ) • quadTerm Hq (wf t ω) + (1 / 2 : ℝ) • hσ) p μ ≤
      ENNReal.ofReal (C * W ^ 2 + c) := fun t => by
    refine (quad_input_bounded hp (hmeas t) (hwf t) hC hc
      fun ω => quadTerm_norm_le Hq hσ (wf t ω)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_mul hC]
    gcongr
    calc eLpNorm (wf t) (p * 2) μ ^ (2 : ℝ) ≤ ENNReal.ofReal W ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (hWb t) (by norm_num)
      _ = ENNReal.ofReal (W ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hW (by norm_num), Real.rpow_two]
  exact ⟨_, pruned_linear_bounded hp h hdec xs _ hrec hx0 hmeas hb0 (by positivity) hB0 hb⟩

/-- The third-order input of (4.24e): its `i`-th entry is
`w_fᵀH^iwₛ + (1/6)Σ_{a,b,c}T^i_{abc}w_{f,a}w_{f,b}w_{f,c} + ½Σ_aG^i_aw_{f,a} + (1/6)h^i_σσσ`, i.e.
`(I ⊗ w_fᵀ)h_wwx wₛ + (1/6)(I ⊗ w_fᵀ ⊗ w_fᵀ)h_www w_f + ½(I ⊗ w_fᵀ)h_σσw + (1/6)h_σσσ`. -/
noncomputable def cubicInput {κ : Type*} [Fintype κ] (Hx : ι → Matrix κ κ ℝ) (T : ι → κ → κ → κ → ℝ)
    (G : ι → κ → ℝ) (h3 : ι → ℝ) (wf ws : κ → ℝ) : ι → ℝ :=
  fun i => wf ⬝ᵥ (Hx i *ᵥ ws) + (1 / 6) * ∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c +
    (1 / 2) * ∑ a, G i a * wf a + (1 / 6) * h3 i

omit [DecidableEq ι] in
/-- The third-order input is bounded by `C₁‖w_f‖‖wₛ‖ + C₂‖w_f‖³ + C₃‖w_f‖ + C₄`. -/
theorem cubicInput_norm_le {κ : Type*} [Fintype κ] (Hx : ι → Matrix κ κ ℝ)
    (T : ι → κ → κ → κ → ℝ) (G : ι → κ → ℝ) (h3 : ι → ℝ) (wf ws : κ → ℝ) :
    ‖cubicInput Hx T G h3 wf ws‖ ≤ (∑ i, ∑ a, ∑ b, |Hx i a b|) * (‖wf‖ * ‖ws‖) +
      (1 / 6) * (∑ i, ∑ a, ∑ b, ∑ c, |T i a b c|) * ‖wf‖ ^ 3 +
        (1 / 2) * (∑ i, ∑ a, |G i a|) * ‖wf‖ + (1 / 6) * ‖h3‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hfa : ∀ a, |wf a| ≤ ‖wf‖ := fun a => by
    have := norm_le_pi_norm wf a; rwa [Real.norm_eq_abs] at this
  have hsb : ∀ b, |ws b| ≤ ‖ws‖ := fun b => by
    have := norm_le_pi_norm ws b; rwa [Real.norm_eq_abs] at this
  have hsum : ∀ (f : ι → ℝ), (∀ j, 0 ≤ f j) → f i ≤ ∑ j, f j := fun f hf =>
    single_le_sum (fun j _ => hf j) (mem_univ i)
  have t1 : |wf ⬝ᵥ (Hx i *ᵥ ws)| ≤ (∑ a, ∑ b, |Hx i a b|) * (‖wf‖ * ‖ws‖) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]
    have : |wf a| * |ws b| ≤ ‖wf‖ * ‖ws‖ :=
      mul_le_mul (hfa a) (hsb b) (abs_nonneg _) (norm_nonneg _)
    nlinarith [abs_nonneg (Hx i a b), abs_nonneg (wf a), abs_nonneg (ws b)]
  have t2 : |∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c| ≤
      (∑ a, ∑ b, ∑ c, |T i a b c|) * ‖wf‖ ^ 3 := by
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    rw [abs_mul, abs_mul, abs_mul]
    have h2 : |wf a| * |wf b| ≤ ‖wf‖ * ‖wf‖ :=
      mul_le_mul (hfa a) (hfa b) (abs_nonneg _) (norm_nonneg _)
    have h3' : |wf a| * |wf b| * |wf c| ≤ ‖wf‖ ^ 3 := by
      rw [pow_three, ← mul_assoc]
      exact mul_le_mul h2 (hfa c) (abs_nonneg _) (by positivity)
    nlinarith [abs_nonneg (T i a b c), mul_nonneg (mul_nonneg (abs_nonneg (wf a))
      (abs_nonneg (wf b))) (abs_nonneg (wf c))]
  have t3 : |∑ a, G i a * wf a| ≤ (∑ a, |G i a|) * ‖wf‖ := by
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfa a) (abs_nonneg _)
  have t4 : |h3 i| ≤ ‖h3‖ := by
    have := norm_le_pi_norm h3 i; rwa [Real.norm_eq_abs] at this
  have s1 := hsum (fun j => ∑ a, ∑ b, |Hx j a b|) fun j => by positivity
  have s2 := hsum (fun j => ∑ a, ∑ b, ∑ c, |T j a b c|) fun j => by positivity
  have s3 := hsum (fun j => ∑ a, |G j a|) fun j => by positivity
  rw [Real.norm_eq_abs]
  unfold cubicInput
  have hn1 : 0 ≤ ‖wf‖ * ‖ws‖ := by positivity
  have hn3 : 0 ≤ ‖wf‖ ^ 3 := by positivity
  calc |wf ⬝ᵥ (Hx i *ᵥ ws) + (1 / 6) * ∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c +
        (1 / 2) * ∑ a, G i a * wf a + (1 / 6) * h3 i|
      ≤ |wf ⬝ᵥ (Hx i *ᵥ ws)| + (1 / 6) * |∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c| +
        (1 / 2) * |∑ a, G i a * wf a| + (1 / 6) * |h3 i| := by
        have e1 := abs_add_le (wf ⬝ᵥ (Hx i *ᵥ ws) +
          (1 / 6) * ∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c +
          (1 / 2) * ∑ a, G i a * wf a) ((1 / 6) * h3 i)
        have e2 := abs_add_le (wf ⬝ᵥ (Hx i *ᵥ ws) +
          (1 / 6) * ∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c) ((1 / 2) * ∑ a, G i a * wf a)
        have e3 := abs_add_le (wf ⬝ᵥ (Hx i *ᵥ ws))
          ((1 / 6) * ∑ a, ∑ b, ∑ c, T i a b c * wf a * wf b * wf c)
        have c6 : ∀ y : ℝ, |(1 / 6 : ℝ) * y| = (1 / 6) * |y| := fun y => by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
        have c2 : ∀ y : ℝ, |(1 / 2 : ℝ) * y| = (1 / 2) * |y| := fun y => by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        rw [c6] at e1 e3
        rw [c2] at e2
        linarith
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right s1 hn1
        have := mul_le_mul_of_nonneg_right s2 hn3
        have := mul_le_mul_of_nonneg_right s3 (norm_nonneg wf)
        nlinarith

/-- An `L^p` bound for inputs dominated by `C₁‖f‖‖g‖ + C₂‖f‖³ + C₃‖f‖ + C₄`, by Hölder's
inequality: `‖u‖_p ≤ C₁‖f‖_{2p}‖g‖_{2p} + C₂‖f‖_{3p}³ + C₃‖f‖_p + C₄`. -/
theorem cubic_input_bounded [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {u : Ω → E} {f : Ω → F} {g : Ω → G} (hu : AEStronglyMeasurable u μ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {C1 C2 C3 C4 : ℝ}
    (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) (h3 : 0 ≤ C3) (h4 : 0 ≤ C4)
    (hpt' : ∀ ω, ‖u ω‖ ≤ C1 * (‖f ω‖ * ‖g ω‖) + C2 * ‖f ω‖ ^ 3 + C3 * ‖f ω‖ + C4) :
    eLpNorm u p μ ≤ ENNReal.ofReal C1 * (eLpNorm f (2 * p) μ * eLpNorm g (2 * p) μ) +
      ENNReal.ofReal C2 * eLpNorm f (p * 3) μ ^ (3 : ℝ) + ENNReal.ofReal C3 * eLpNorm f p μ +
        ENNReal.ofReal C4 := by
  have hm1 : AEStronglyMeasurable (fun ω => ‖f ω‖ * ‖g ω‖) μ := hf.norm.mul hg.norm
  have hm2 : AEStronglyMeasurable (fun ω => ‖f ω‖ ^ (3 : ℝ)) μ :=
    hf.norm.pow 3 |>.congr (Filter.Eventually.of_forall fun ω => by
      simp)
  have hle : eLpNorm u p μ ≤ eLpNorm (fun ω => C1 * (‖f ω‖ * ‖g ω‖) + C2 * ‖f ω‖ ^ (3 : ℝ) +
      C3 * ‖f ω‖ + C4) p μ :=
    eLpNorm_mono_ae_real hu (Filter.Eventually.of_forall fun ω => by
      have := hpt' ω
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact this)
  refine hle.trans ((eLpNorm_add_le hp).trans (add_le_add ((eLpNorm_add_le hp).trans
    (add_le_add ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_)) ?_)) ?_))
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun ω => ‖f ω‖ * ‖g ω‖) (c := C1)
      (hm1.const_mul C1) (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs C1, abs_of_nonneg h1]) p).trans ?_
    gcongr
    have hT : ENNReal.HolderTriple (2 * p) (2 * p) p := by
      constructor
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (μ := μ) (p := 2 * p) (q := 2 * p) (r := p)
      (fun x y : ℝ => x * y) 1 (by fun_prop) hf.norm hg.norm
      (Filter.Eventually.of_forall fun ω => by rw [nnnorm_mul, one_mul])
    rw [ENNReal.coe_one, one_mul, eLpNorm_norm f hf, eLpNorm_norm g hg] at this
    exact this
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun ω => ‖f ω‖ ^ (3 : ℝ)) (c := C2)
      (hm2.const_mul C2) (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs C2, abs_of_nonneg h2]) p).trans ?_
    rw [eLpNorm_norm_rpow f hf (by norm_num : (0 : ℝ) < 3),
      show ENNReal.ofReal 3 = 3 by norm_num]
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun ω => ‖f ω‖) (c := C3)
      (hf.norm.const_mul C3) (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs C3, abs_of_nonneg h3]) p).trans ?_
    rw [eLpNorm_norm f hf]
  · rw [eLpNorm_const _ (by positivity) (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_eq_ofReal h4]

/-- HM, (4.24e), p. 168, **mean-square stability of the pruned third-order system**: with
`‖h^kz‖ ≤ Ka^k‖z‖` (`a < 1`), `w̄^f` bounded in `L^p`, `L^{2p}` and `L^{3p}`, the second-order
component `w̄ˢ` bounded in `L^{2p}` (by `eq_4_24c_bounded` at `2p`, from `w̄^f` bounded in
`L^{4p}`), and `x̄^r_0 ∈ L^p`, the third-order component `x̄^r_t` is bounded in `L^p`. -/
theorem eq_4_24e_bounded [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : Matrix ι ι ℝ) {K a : ℝ}
    (hdec : Miao.RationalExpectations.HasGeomDecay h K a) (Hx : ι → Matrix κ κ ℝ)
    (T : ι → κ → κ → κ → ℝ) (G : ι → κ → ℝ) (h3 : ι → ℝ) (wf ws : ℕ → Ω → κ → ℝ)
    (xr : ℕ → Ω → ι → ℝ) (hwf : ∀ t, AEStronglyMeasurable (wf t) μ)
    (hws : ∀ t, AEStronglyMeasurable (ws t) μ) (hx0 : AEStronglyMeasurable (xr 0) μ)
    {W1 W2 W3 S b0 : ℝ} (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2) (hW3 : 0 ≤ W3) (hS : 0 ≤ S)
    (hb0 : 0 ≤ b0) (hf1 : ∀ t, eLpNorm (wf t) p μ ≤ ENNReal.ofReal W1)
    (hf2 : ∀ t, eLpNorm (wf t) (2 * p) μ ≤ ENNReal.ofReal W2)
    (hf3 : ∀ t, eLpNorm (wf t) (p * 3) μ ≤ ENNReal.ofReal W3)
    (hs2 : ∀ t, eLpNorm (ws t) (2 * p) μ ≤ ENNReal.ofReal S)
    (hB0 : eLpNorm (xr 0) p μ ≤ ENNReal.ofReal b0)
    (hrec : ∀ t ω, xr (t + 1) ω = h *ᵥ xr t ω + cubicInput Hx T G h3 (wf t ω) (ws t ω)) :
    ∃ M : ℝ, ∀ t, eLpNorm (xr t) p μ ≤ ENNReal.ofReal M := by
  set C1 := ∑ i, ∑ a, ∑ b, |Hx i a b|
  set C2 := (1 / 6) * (∑ i, ∑ a, ∑ b, ∑ c, |T i a b c|)
  set C3 := (1 / 2) * (∑ i, ∑ a, |G i a|)
  set C4 := (1 / 6) * ‖h3‖
  have h1 : 0 ≤ C1 := by positivity
  have h2 : 0 ≤ C2 := by positivity
  have h3' : 0 ≤ C3 := by positivity
  have h4 : 0 ≤ C4 := by positivity
  have hmeas : ∀ t, AEStronglyMeasurable (fun ω => cubicInput Hx T G h3 (wf t ω) (ws t ω)) μ :=
    fun t => by
      have hq : Continuous (Function.uncurry (cubicInput Hx T G h3)) := by
        unfold cubicInput Function.uncurry; fun_prop
      exact hq.comp_aestronglyMeasurable₂ (hwf t) (hws t)
  have hb : ∀ t, eLpNorm (fun ω => cubicInput Hx T G h3 (wf t ω) (ws t ω)) p μ ≤
      ENNReal.ofReal (C1 * (W2 * S) + C2 * W3 ^ 3 + C3 * W1 + C4) := fun t => by
    refine (cubic_input_bounded hp (hmeas t) (hwf t) (hws t) h1 h2 h3' h4
      fun ω => cubicInput_norm_le Hx T G h3 (wf t ω) (ws t ω)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) h4, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul h1,
      ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h3', ENNReal.ofReal_mul hW2]
    gcongr
    · exact hf2 t
    · exact hs2 t
    · calc eLpNorm (wf t) (p * 3) μ ^ (3 : ℝ) ≤ ENNReal.ofReal W3 ^ (3 : ℝ) :=
            ENNReal.rpow_le_rpow (hf3 t) (by norm_num)
        _ = ENNReal.ofReal (W3 ^ 3) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hW3 (by norm_num),
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · exact hf1 t
  exact ⟨_, pruned_linear_bounded hp h hdec xr _ hrec hx0 hmeas hb0 (by positivity) hB0 hb⟩

end HM.PerturbationApplications
