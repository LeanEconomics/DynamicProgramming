/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.SaddlePath
import AKMMDynamicOptimization.ValueFunctionExamples
import AKMMDynamicOptimization.SaddlePathExistence

/-!
# Example 1.3.1 and Appendix A.1: logarithmic utility and Cobb–Douglas technology

HM, Example 1.3.1 (p. 15), (1.20) and Figure 1.4 (p. 21), Appendix A.1 (pp. 68–69). With
`u(C) = ln C` and `f(K) = K^α`:

* **Value function iteration from `v₀ = 0`** (A.1). `v₁(K) = α ln K`, attained at `K′ = 0`
  (`appendix_a_1_first_step`). If `v_s(K) = b_s ln K + A_{s−1}` with
  `b_s = α ∑_{i<s} (αβ)ⁱ`, the next step is attained at
  `K′ = (∑_{i=1}^{s} (αβ)ⁱ / ∑_{i=0}^{s} (αβ)ⁱ) K^α` and gives
  `v_{s+1}(K) = b_{s+1} ln K + A_s` with `A_s = ln(1/(1 + βb_s)) + βb_s ln(βb_s/(1 + βb_s)) +
  βA_{s−1}` (`appendix_a_1_step`).
* **The limit**: the policy coefficients converge to `αβ` (`appendix_a_1_policy_limit`), and
  `v_s(K) → v(K) = a + b ln K` for every `K > 0` (`appendix_a_1_value_limit`), using a lemma on
  linear recursions with convergent forcing (`lx_linear_rec_tendsto`).
* **Undetermined coefficients**: `b = α(1 + βb)` and the constant equation force
  `b = α/(1 − αβ)` and `a = (ln(1 − αβ) + αβ/(1 − αβ) ln αβ)/(1 − β)`
  (`appendix_a_1_coefficients`), and `v = a + b ln K` solves the Bellman equation (1.16) with
  policy `K′ = αβK^α` (`example_1_3_1`, from AKMM Example 4.7 with `A = 1`).
* **(1.20) is the saddle path** (`eq_1_20_saddle`, from AKMM): a solution of (1.19) converges iff
  `C₀ = (1 − αβ)K₀^α`; above, capital becomes nonpositive in finite time; below, the
  transversality expression diverges.
* **Figure 1.4**: under `K_{t+1} = αβK_t^α`, `K_t → K* = (αβ)^{1/(1−α)}`
  (`fig_1_4_converges`).
-/

namespace HM.BasicModels

open Filter Topology

/-- The coefficient `b_s = α ∑_{i<s} (αβ)ⁱ` of `ln K` in the `s`-th value-function iterate
(HM, Appendix A.1, p. 68). -/
noncomputable def lxB (α β : ℝ) (s : ℕ) : ℝ := α * ∑ i ∈ Finset.range s, (α * β) ^ i

/-- The constant `g(b) = ln(1/(1 + βb)) + βb ln(βb/(1 + βb))` produced by one Bellman step
(HM, Appendix A.1, pp. 68–69). -/
noncomputable def lxG (β b : ℝ) : ℝ :=
  Real.log (1 / (1 + β * b)) + β * b * Real.log (β * b / (1 + β * b))

/-- The constants `A_s` of Appendix A.1 (p. 68): `A₀ = 0`, `A_{s+1} = g(b_{s+1}) + βA_s`. -/
noncomputable def lxA (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | s + 1 => lxG β (lxB α β (s + 1)) + β * lxA α β s

/-- The value-function iterates `v₀ = 0`, `v_{s+1}(K) = b_{s+1} ln K + A_s` (HM, A.1). -/
noncomputable def lxV (α β : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | s + 1 => fun K => lxB α β (s + 1) * Real.log K + lxA α β s

/-- HM, Appendix A.1, p. 68: **the first step.** `v₁(K) = max_{0 ≤ K′ < K^α} ln(K^α − K′)`
is attained at `K′ = 0` and equals `α ln K = b₁ ln K + A₀`. -/
theorem appendix_a_1_first_step {α β K : ℝ} (hK : 0 < K) :
    (∀ K' ∈ Set.Ico 0 (K ^ α), Real.log (K ^ α - K') + β * lxV α β 0 K' ≤ lxV α β 1 K) ∧
      Real.log (K ^ α - 0) + β * lxV α β 0 0 = lxV α β 1 K ∧ lxV α β 1 K = α * Real.log K := by
  obtain ⟨h1, h2⟩ := AKMM.DynamicOptimization.eq_4_23 (A := 1) (α := α) one_pos hK
  simp only [one_mul, Real.log_one, zero_add] at h1 h2
  have hv1 : lxV α β 1 K = α * Real.log K := by simp [lxV, lxB, lxA]
  have e0 : ∀ x, lxV α β 0 x = 0 := fun _ => rfl
  refine ⟨fun K' hK' => ?_, ?_, hv1⟩
  · rw [e0, mul_zero, add_zero, hv1, ← h2]; exact h1 K' hK'
  · rw [e0, mul_zero, add_zero, hv1, h2]

/-- `β b_s = ∑_{i=1}^{s} (αβ)ⁱ` and `b_{s+1} = α(1 + βb_s)` (HM, A.1, p. 68). -/
theorem appendix_a_1_coeff (α β : ℝ) (s : ℕ) :
    β * lxB α β s = ∑ i ∈ Finset.range s, (α * β) ^ (i + 1) ∧
      lxB α β (s + 1) = α * (1 + β * lxB α β s) := by
  have h1 : β * lxB α β s = ∑ i ∈ Finset.range s, (α * β) ^ (i + 1) := by
    simp only [lxB, Finset.mul_sum, pow_succ]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [lxB, Finset.sum_range_succ', pow_zero]
  ring

/-- HM, Appendix A.1, p. 68: **one step of value function iteration.** For `s ≥ 1`, if
`v_s(K) = b_s ln K + A_{s−1}`, then `max_{0<K′<K^α} ln(K^α − K′) + βv_s(K′)` is attained at
`K′ = p K^α` with `p = ∑_{i=1}^{s} (αβ)ⁱ / ∑_{i=0}^{s} (αβ)ⁱ`, and its value is
`v_{s+1}(K) = b_{s+1} ln K + A_s`. -/
theorem appendix_a_1_step {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 0 < K) (s : ℕ) :
    (∀ K' ∈ Set.Ioo 0 (K ^ α),
        Real.log (K ^ α - K') + β * lxV α β (s + 1) K' ≤ lxV α β (s + 2) K) ∧
      Real.log (K ^ α - (∑ i ∈ Finset.Ico 1 (s + 2), (α * β) ^ i) /
          (∑ i ∈ Finset.range (s + 2), (α * β) ^ i) * K ^ α) +
        β * lxV α β (s + 1) ((∑ i ∈ Finset.Ico 1 (s + 2), (α * β) ^ i) /
          (∑ i ∈ Finset.range (s + 2), (α * β) ^ i) * K ^ α) = lxV α β (s + 2) K := by
  have hq : 0 < α * β := mul_pos hα hβ
  have hb : 0 < lxB α β (s + 1) := by
    unfold lxB
    exact mul_pos hα (Finset.sum_pos (fun i _ => pow_pos hq i) (by simp))
  obtain ⟨h1, h2⟩ := AKMM.DynamicOptimization.example_4_7_iterate (A := 1) (α := α)
    (a' := lxA α β s) one_pos hβ hb hK
  obtain ⟨hc1, hc2⟩ := appendix_a_1_coeff α β (s + 1)
  set b := lxB α β (s + 1) with hbdef
  have hB : 0 < β * b := mul_pos hβ hb
  -- the policy coefficient
  have hp : (∑ i ∈ Finset.Ico 1 (s + 2), (α * β) ^ i) /
      (∑ i ∈ Finset.range (s + 2), (α * β) ^ i) = β * b / (1 + β * b) := by
    have hn : ∑ i ∈ Finset.Ico 1 (s + 2), (α * β) ^ i = β * b := by
      rw [Finset.sum_Ico_eq_sum_range, hc1]
      exact Finset.sum_congr (by simp) fun i _ => by rw [add_comm]
    have hd : ∑ i ∈ Finset.range (s + 2), (α * β) ^ i = 1 + β * b := by
      rw [Finset.sum_range_succ', hc1, pow_zero, add_comm]
    rw [hn, hd]
  have hvs : ∀ x, lxV α β (s + 1) x = lxA α β s + b * Real.log x := fun x => by
    simp only [lxV, hbdef]; ring
  have hvs2 : lxV α β (s + 2) K = Real.log (1 - β * b * 1 / (1 + β * b)) + β * lxA α β s +
      β * b * Real.log (β * b * 1 / (1 + β * b)) + α * (1 + β * b) * Real.log K := by
    have e1 : lxV α β (s + 2) K = lxB α β (s + 2) * Real.log K + lxA α β (s + 1) := rfl
    have e2 : lxA α β (s + 1) = lxG β b + β * lxA α β s := rfl
    have e3 : (1 : ℝ) - β * b * 1 / (1 + β * b) = 1 / (1 + β * b) := by
      field_simp; ring
    rw [e1, e2, hc2, e3, lxG]
    simp only [mul_one]
    ring
  simp only [one_mul] at h1 h2
  refine ⟨fun K' hK' => ?_, ?_⟩
  · rw [hvs, hvs2, ← h2]
    exact h1 K' hK'
  · have e4 : β * b / (1 + β * b) * K ^ α = β * b * K ^ α / (1 + β * b) := by ring
    rw [hp, e4, hvs, hvs2, ← h2]

/-- HM, Appendix A.1, p. 68: **the policy coefficients converge**,
`∑_{i=1}^{s} (αβ)ⁱ / ∑_{i=0}^{s} (αβ)ⁱ → αβ`, so the policies converge to (1.20)
`K′ = αβK^α`. -/
theorem appendix_a_1_policy_limit {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq1 : α * β < 1) :
    Tendsto (fun s : ℕ => (∑ i ∈ Finset.Ico 1 (s + 1), (α * β) ^ i) /
      (∑ i ∈ Finset.range (s + 1), (α * β) ^ i)) atTop (𝓝 (α * β)) := by
  have hq : 0 < α * β := mul_pos hα hβ
  have hD : Tendsto (fun s : ℕ => ∑ i ∈ Finset.range (s + 1), (α * β) ^ i) atTop
      (𝓝 (1 - α * β)⁻¹) :=
    (hasSum_geometric_of_lt_one hq.le hq1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hne : (1 - α * β)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  have hlim := (hD.sub_const 1).div hD hne
  have hval : ((1 - α * β)⁻¹ - 1) / (1 - α * β)⁻¹ = α * β := by
    have : 1 - α * β ≠ 0 := by linarith
    field_simp; ring
  rw [hval] at hlim
  refine hlim.congr fun s => ?_
  simp only [Pi.div_apply]
  have hn : ∑ i ∈ Finset.Ico 1 (s + 1), (α * β) ^ i =
      ∑ i ∈ Finset.range (s + 1), (α * β) ^ i - 1 := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ' (fun i => (α * β) ^ i), pow_zero,
      Nat.add_sub_cancel, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  rw [hn]

/-- A linear recursion with convergent forcing: if `x_{n+1} = c_n + βx_n` with `0 ≤ β < 1` and
`c_n → c`, then `x_n → c/(1 − β)` (used for the constants `A_s` of HM, Appendix A.1). -/
theorem lx_linear_rec_tendsto {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x c : ℕ → ℝ} {cl : ℝ}
    (hrec : ∀ n, x (n + 1) = c n + β * x n) (hc : Tendsto c atTop (𝓝 cl)) :
    Tendsto x atTop (𝓝 (cl / (1 - β))) := by
  set L := cl / (1 - β) with hL
  have h1β : 0 < 1 - β := by linarith
  have hLeq : L = cl + β * L := by rw [hL]; field_simp; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc (ε * (1 - β) / 2) (by positivity)
  have hbound : ∀ m, |x (N + m) - L| ≤ β ^ m * |x N - L| + ε / 2 := fun m => by
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have hcN := hN (N + m) (by omega)
      rw [Real.dist_eq] at hcN
      have he : x (N + (m + 1)) - L = (c (N + m) - cl) + β * (x (N + m) - L) := by
        rw [← add_assoc, hrec]; linarith [hLeq]
      rw [he]
      calc |c (N + m) - cl + β * (x (N + m) - L)|
          ≤ |c (N + m) - cl| + |β * (x (N + m) - L)| := abs_add_le _ _
        _ = |c (N + m) - cl| + β * |x (N + m) - L| := by rw [abs_mul, abs_of_nonneg hβ0]
        _ ≤ ε * (1 - β) / 2 + β * (β ^ m * |x N - L| + ε / 2) := by
            gcongr
        _ = β ^ (m + 1) * |x N - L| + ε / 2 := by ring
  have hpow : Tendsto (fun m : ℕ => β ^ m * |x N - L|) atTop (𝓝 (0 * |x N - L|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const _
  rw [zero_mul] at hpow
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N + M, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = N + m := ⟨n - N, by omega⟩
  rw [Real.dist_eq]
  have := hbound m
  have := hM m (by omega)
  linarith

/-- HM, Appendix A.1, pp. 68–69: **value function iteration converges** in Example 1.3.1. For
`0 < α, β < 1` and every `K > 0`, `v_s(K) → a + b ln K` with `b = α/(1 − αβ)` and
`a = (ln(1 − αβ) + αβ/(1 − αβ) ln αβ)/(1 − β)`. -/
theorem appendix_a_1_value_limit {α β K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    Tendsto (fun s => lxV α β (s + 1) K) atTop
      (𝓝 (1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) +
        α / (1 - α * β) * Real.log K)) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  set b := α / (1 - α * β) with hbdef
  have hbpos : 0 < b := div_pos hα0 h1q
  have hB : Tendsto (fun s => lxB α β (s + 1)) atTop (𝓝 b) := by
    have := ((hasSum_geometric_of_lt_one hq.le hq1).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).const_mul α
    simpa [lxB, hbdef, div_eq_mul_inv] using this
  -- continuity of `g` at `b`
  have hβb : 0 < 1 + β * b := by positivity
  have hgc : ContinuousAt (lxG β) b := by
    unfold lxG
    have h1 : ContinuousAt (fun y : ℝ => 1 + β * y) b := by fun_prop
    refine ContinuousAt.add ?_ ?_
    · exact ((continuousAt_const.div h1 hβb.ne').log (one_div_pos.2 hβb).ne')
    · refine (continuousAt_const.mul continuousAt_id).mul ?_
      exact ((continuousAt_const.mul continuousAt_id).div h1 hβb.ne').log
        (div_pos (mul_pos hβ0 hbpos) hβb).ne'
  have hG : Tendsto (fun s => lxG β (lxB α β (s + 1))) atTop (𝓝 (lxG β b)) :=
    hgc.tendsto.comp hB
  have hA := lx_linear_rec_tendsto hβ0.le hβ1 (x := lxA α β)
    (c := fun s => lxG β (lxB α β (s + 1))) (fun n => rfl) hG
  have hgb : lxG β b / (1 - β) =
      1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) := by
    have e1 : β * b = α * β / (1 - α * β) := by rw [hbdef]; ring
    have e2 : 1 + β * b = 1 / (1 - α * β) := by rw [e1]; field_simp; ring
    have e3 : β * b / (1 + β * b) = α * β := by rw [e2, e1]; field_simp
    rw [lxG, e3, e2, one_div_one_div, e1]
    ring
  rw [hgb] at hA
  have h := hA.add (hB.mul_const (Real.log K))
  refine h.congr fun s => ?_
  simp only [lxV]
  ring

/-- HM, Appendix A.1, p. 69: **undetermined coefficients.** If `v = a + b ln K` reproduces itself
under the Bellman step, i.e. `b = α(1 + βb)` and `a = βa + ln(1/(1 + βb)) + βb ln(βb/(1 + βb))`,
then `b = α/(1 − αβ)` and `a = (ln(1 − αβ) + αβ/(1 − αβ) ln αβ)/(1 − β)`. -/
theorem appendix_a_1_coefficients {α β a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hb : b = α * (1 + β * b))
    (ha : a = β * a + Real.log (1 / (1 + β * b)) + β * b * Real.log (β * b / (1 + β * b))) :
    b = α / (1 - α * β) ∧
      a = 1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) := by
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 1 - α * β ≠ 0 := by linarith
  have hb' : b = α / (1 - α * β) := by
    rw [eq_div_iff h1q]; linarith
  refine ⟨hb', ?_⟩
  have e1 : β * b = α * β / (1 - α * β) := by rw [hb']; ring
  have e2 : 1 + β * b = 1 / (1 - α * β) := by rw [e1]; field_simp; ring
  have e3 : β * b / (1 + β * b) = α * β := by rw [e2, e1]; field_simp
  rw [e3, e2, one_div_one_div, e1] at ha
  have h1β : 1 - β ≠ 0 := by linarith
  have h2 : a * (1 - β) = Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β) := by
    linarith
  rw [← h2]
  field_simp

/-- HM, Example 1.3.1, p. 15: with `u = ln`, `f(K) = K^α`, `v(K) = a + b ln K`, where
`a = (ln(1 − αβ) + αβ/(1 − αβ) ln αβ)/(1 − β)` and `b = α/(1 − αβ)`, solves the Bellman
equation (1.16): `ln(K^α − K′) + βv(K′) ≤ v(K)` for all `0 < K′ < K^α`, with equality at the
policy (1.20) `K′ = αβK^α`. From AKMM Example 4.7 with `A = 1`. -/
theorem example_1_3_1 {α β K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K) :
    (∀ K' ∈ Set.Ioo 0 (K ^ α), Real.log (K ^ α - K') + β * (1 / (1 - β) *
        (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) +
        α / (1 - α * β) * Real.log K') ≤
      1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) +
        α / (1 - α * β) * Real.log K) ∧
    Real.log (K ^ α - α * β * K ^ α) + β * (1 / (1 - β) *
        (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) +
        α / (1 - α * β) * Real.log (α * β * K ^ α)) =
      1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) +
        α / (1 - α * β) * Real.log K := by
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 1 - α * β ≠ 0 := by linarith
  have ha : (1 / (1 - β)) * (1 / (1 - α * β)) * (Real.log 1 + (1 - α * β) *
      Real.log (1 - α * β) + α * β * Real.log (α * β)) =
      1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) := by
    have h1β : 1 - β ≠ 0 := by linarith
    have h1q' : 1 - β * α ≠ 0 := by rw [mul_comm]; exact h1q
    rw [Real.log_one]; field_simp; ring
  obtain ⟨h1, h2⟩ := AKMM.DynamicOptimization.example_4_7 (A := 1) one_pos hα0 hα1 hβ0 hβ1 hK
  simp only [one_mul, mul_one] at h1 h2
  rw [ha] at h1 h2
  exact ⟨h1, h2⟩

/-- HM, (1.20) and §1.3.4, pp. 20–21: **the policy (1.20) is the saddle path** in Example 1.3.1.
For a solution of (1.19) with `u = ln`, `f(K) = K^α` (`δ = 1`), positive consumption and
`K₀ > 0`: if capital stays positive, the path converges to `(K*, C*)`,
`K* = (αβ)^{1/(1−α)}`, iff `C₀ = (1 − αβ)K₀^α`, i.e. `K₁ = αβK₀^α`; if `C₀` is above, capital
becomes nonpositive in finite time; if below, `C_t → 0` and the transversality expression
diverges. From AKMM (`saddle_logCobbDouglas`, `A = 1`). -/
theorem eq_1_20_saddle {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    {k c : ℕ → ℝ}
    (hs : AKMM.DynamicOptimization.saddleSystem (fun x => 1 * x ^ α)
      (fun x => α * 1 * x ^ (α - 1)) (fun x => 1 / x) β 1 k c)
    (hc : ∀ t, 0 < c t) (hk0 : 0 < k 0) :
    ((∀ t, 0 < k t) → ((Tendsto k atTop (𝓝 ((α * β * 1) ^ (1 / (1 - α)))) ∧
        Tendsto c atTop (𝓝 ((1 - α * β) * 1 * ((α * β * 1) ^ (1 / (1 - α))) ^ α))) ↔
        c 0 = (1 - α * β) * 1 * k 0 ^ α)) ∧
      ((1 - α * β) * 1 * k 0 ^ α < c 0 → ∃ T, (∀ s, s ≤ T → 0 < k s) ∧ k (T + 1) ≤ 0) ∧
      ((∀ t, 0 < k t) → c 0 < (1 - α * β) * 1 * k 0 ^ α →
        Tendsto c atTop (𝓝 0) ∧
        Tendsto (fun t => β ^ (t + 1) * (1 / c (t + 1)) *
          (α * 1 * k (t + 1) ^ (α - 1) + 1 - 1) * k (t + 1)) atTop atTop) :=
  AKMM.DynamicOptimization.saddle_logCobbDouglas one_pos hα0 hα1 hβ0 hβ1 hs hc hk0

/-- HM, Figure 1.4, p. 21: under (1.20) `K_{t+1} = αβK_t^α` capital converges to the stationary
stock `K* = (αβ)^{1/(1−α)}` from any `K₀ > 0`, and `K*` is the fixed point of (1.20). -/
theorem fig_1_4_converges {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {K : ℕ → ℝ}
    (hK0 : 0 < K 0) (hK : ∀ t, K (t + 1) = α * β * K t ^ α) :
    α * β * ((α * β) ^ (1 / (1 - α))) ^ α = (α * β) ^ (1 / (1 - α)) ∧
      Tendsto K atTop (𝓝 ((α * β) ^ (1 / (1 - α)))) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  set Ks := (α * β) ^ (1 / (1 - α)) with hKs
  have hKspos : 0 < Ks := Real.rpow_pos_of_pos hq _
  have hlogKs : Real.log Ks = Real.log (α * β) / (1 - α) := by
    rw [hKs, Real.log_rpow hq]; ring
  have h1α : 1 - α ≠ 0 := by linarith
  have hfix : α * β * Ks ^ α = Ks := by
    have h1 : Real.log (α * β * Ks ^ α) = Real.log Ks := by
      rw [Real.log_mul hq.ne' (Real.rpow_pos_of_pos hKspos _).ne', Real.log_rpow hKspos,
        hlogKs]
      field_simp; ring
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos hq (Real.rpow_pos_of_pos hKspos _)))
      (Set.mem_Ioi.2 hKspos) h1
  refine ⟨hfix, ?_⟩
  have hpos : ∀ t, 0 < K t := fun t => by
    induction t with
    | zero => exact hK0
    | succ t ih => rw [hK]; exact mul_pos hq (Real.rpow_pos_of_pos ih _)
  have hlog : ∀ t, Real.log (K t) - Real.log Ks = α ^ t * (Real.log (K 0) - Real.log Ks) :=
    fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, mul_comm (α ^ t) α, mul_assoc, ← ih, hK,
        Real.log_mul hq.ne' (Real.rpow_pos_of_pos (hpos t) _).ne', Real.log_rpow (hpos t),
        hlogKs]
      field_simp; ring
  have h1 : Tendsto (fun t => α ^ t * (Real.log (K 0) - Real.log Ks)) atTop
      (𝓝 (0 * (Real.log (K 0) - Real.log Ks))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const _
  rw [zero_mul] at h1
  have h2 : Tendsto (fun t => Real.exp (Real.log (K t) - Real.log Ks + Real.log Ks)) atTop
      (𝓝 (Real.exp (0 + Real.log Ks))) :=
    (Real.continuous_exp.tendsto _).comp ((h1.congr fun t => (hlog t).symm).add_const _)
  rw [zero_add, Real.exp_log hKspos] at h2
  exact h2.congr fun t => by rw [sub_add_cancel, Real.exp_log (hpos t)]

end HM.BasicModels
