/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFunctionalAnalysis.LpIntervalMetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The sequence `tⁿ` in `C[0, 1]`

LS, Appendix A.1, pp. 1375–1376: the two examples illustrating Cauchy sequences.

* `eq_d2_powSeq`: `d₂(tⁿ, tᵐ)² = 1/(2n + 1) + 1/(2m + 1) − 2/(m + n + 1)`, as printed.
* `powSeq_isCauchy_d2`: `{tⁿ}` is Cauchy in `(C[0, 1], d₂)`, as the book says.
* `powSeq_tendsto_pointwise`, `not_exists_continuous_pointwise_limit`: `tⁿ` converges pointwise
  to `x₀ = 1_{t = 1}`, which is not continuous.
* **Correction.** `powSeq_converges_zero_d2`, `powSeq_d2_limit_eq_zero`: in `(C[0, 1], d₂)` the
  sequence converges to the zero function, `d₂(tⁿ, 0) = (2n + 1)^{−1/2} → 0`, which is
  continuous. The book's conclusion that the limit "does not belong to" the space, and that this
  example shows `(C[0, 1], d₂)` incomplete, is wrong: the `d₂` limit is not the pointwise limit.
  The space is nevertheless incomplete (`LSFunctionalAnalysis.not_isComplete_distLp`).
* `iSup_dist_powSeq`: for each `m`, `sup_n sup_t |tⁿ − tᵐ| = 1`, as printed;
  `powSeq_not_cauchySeq`: `{tⁿ}` is not Cauchy in `(C[0, 1], d_∞)`, since
  `d_∞(t^N, t^{2N}) ≥ 1/4` for every `N ≥ 1`.
* **Correction.** `powSeq_sup_ne_lim`: the parenthetical chain on p. 1375 replaces `sup_n` by
  `lim_n` for fixed `t`; these differ (`m = 3`, `t = 1/2`: the `n = 1` term is `3/8`, the limit
  `1/8`). Only the final value `1` is right.
-/

open Set Filter Topology MeasureTheory intervalIntegral

namespace LS.FunctionalAnalysis

/-- LS, p. 1375: the functions `xₙ(t) = tⁿ` in `C[0, 1]`. -/
def powSeq (n : ℕ) : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t => (t : ℝ) ^ n, by fun_prop⟩

theorem powSeq_apply (n : ℕ) (t : Icc (0 : ℝ) 1) : powSeq n t = (t : ℝ) ^ n := rfl

open StokeyLucasPrescott.MathematicalPreliminaries in
theorem lsfa_ext_powSeq (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ext zero_le_one (powSeq n) t = t ^ n := by
  rw [ext_of_mem zero_le_one _ ht]
  rfl

/-- `∫₀¹ tᵏ dt = 1/(k + 1)`. -/
theorem lsfa_integral_pow_01 (k : ℕ) : ∫ t in (0 : ℝ)..1, t ^ k = 1 / (k + 1) := by
  rw [integral_pow]
  simp

/-- `(I^{1/2})² = I` for `I ≥ 0`. -/
theorem lsfa_rpow_half_sq {I : ℝ} (hI : 0 ≤ I) : (I ^ (1 / 2 : ℝ)) ^ 2 = I := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hI]
  norm_num

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- LS, p. 1375: `d₂(tᵐ, tⁿ)² = ∫₀¹ (tⁿ − tᵐ)² dt = 1/(2n + 1) + 1/(2m + 1) − 2/(m + n + 1)`. -/
theorem eq_d2_powSeq (n m : ℕ) :
    distLp 2 zero_le_one (powSeq n) (powSeq m) ^ 2 =
      1 / (2 * n + 1) + 1 / (2 * m + 1) - 2 / (m + n + 1) := by
  have hI : ∫ t in (0 : ℝ)..1, |ext zero_le_one (powSeq n) t - ext zero_le_one (powSeq m) t| ^
      (2 : ℝ) = ∫ t in (0 : ℝ)..1, (t ^ (2 * n) - 2 * t ^ (n + m) + t ^ (2 * m)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [lsfa_ext_powSeq n ht, lsfa_ext_powSeq m ht, Real.rpow_two, sq_abs]
    ring
  have hc : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => t ^ k) volume 0 1 :=
    fun k => (continuous_pow k).intervalIntegrable 0 1
  have hval : ∫ t in (0 : ℝ)..1, (t ^ (2 * n) - 2 * t ^ (n + m) + t ^ (2 * m)) =
      1 / (2 * n + 1) + 1 / (2 * m + 1) - 2 / (m + n + 1) := by
    rw [intervalIntegral.integral_add ((hc _).sub ((hc _).const_mul 2)) (hc _),
      intervalIntegral.integral_sub (hc _) ((hc _).const_mul 2),
      intervalIntegral.integral_const_mul, lsfa_integral_pow_01, lsfa_integral_pow_01,
      lsfa_integral_pow_01]
    push_cast
    ring
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1,
      |ext zero_le_one (powSeq n) t - ext zero_le_one (powSeq m) t| ^ (2 : ℝ) :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.rpow_nonneg (abs_nonneg _) _
  unfold distLp
  rw [lsfa_rpow_half_sq hnn, hI, hval]

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- `d₂(tⁿ, 0)² = 1/(2n + 1)`. -/
theorem lsfa_d2_powSeq_zero (n : ℕ) :
    distLp 2 zero_le_one (powSeq n) 0 ^ 2 = 1 / (2 * n + 1) := by
  have hI : ∫ t in (0 : ℝ)..1, |ext zero_le_one (powSeq n) t - ext zero_le_one 0 t| ^ (2 : ℝ) =
      ∫ t in (0 : ℝ)..1, t ^ (2 * n) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [lsfa_ext_powSeq n ht, ext_of_mem zero_le_one _ ht, Real.rpow_two, sq_abs]
    simp only [ContinuousMap.zero_apply, sub_zero]
    ring
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1,
      |ext zero_le_one (powSeq n) t - ext zero_le_one 0 t| ^ (2 : ℝ) :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.rpow_nonneg (abs_nonneg _) _
  unfold distLp
  rw [lsfa_rpow_half_sq hnn, hI, lsfa_integral_pow_01]
  push_cast
  ring

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- **Correction** (LS, p. 1375): in `(C[0, 1], d₂)` the sequence `tⁿ` converges to the zero
function, a point of the space. -/
theorem powSeq_converges_zero_d2 : Converges (distLp 2 zero_le_one) powSeq 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨N, fun n hn => ?_⟩
  have hd0 : 0 ≤ distLp 2 zero_le_one (powSeq n) 0 :=
    (example_A_5 (by norm_num) zero_lt_one).nonneg _ _
  have hsq : distLp 2 zero_le_one (powSeq n) 0 ^ 2 < ε ^ 2 := by
    rw [lsfa_d2_powSeq_zero]
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hε2 : 0 < ε ^ 2 := by positivity
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε2] at hN
    nlinarith
  exact (pow_lt_pow_iff_left₀ hd0 hε.le two_ne_zero).1 hsq

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- LS, p. 1375: `{tⁿ}` is a Cauchy sequence in `(C[0, 1], d₂)` (as a convergent sequence,
Lemma A.1.1). -/
theorem powSeq_isCauchy_d2 : IsCauchy (distLp 2 zero_le_one) powSeq :=
  IsCauchy.of_converges (example_A_5 (by norm_num) zero_lt_one) powSeq_converges_zero_d2

open StokeyLucasPrescott.MathematicalPreliminaries in
/-- **Correction** (LS, p. 1375): every `d₂` limit of `tⁿ` is the zero function, so the
example does not exhibit a Cauchy sequence without a limit in `(C[0, 1], d₂)`. -/
theorem powSeq_d2_limit_eq_zero {x : C(Icc (0 : ℝ) 1, ℝ)}
    (hx : Converges (distLp 2 zero_le_one) powSeq x) : x = 0 :=
  limit_unique (example_A_5 (by norm_num) zero_lt_one) hx powSeq_converges_zero_d2

/-- LS, p. 1375: `tⁿ` converges pointwise on `[0, 1]` to `x₀(t) = 0` for `t < 1`, `x₀(1) = 1`. -/
theorem powSeq_tendsto_pointwise {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => t ^ n) atTop (𝓝 (if t = 1 then 1 else 0)) := by
  split_ifs with h
  · subst h
    simp only [one_pow]
    exact tendsto_const_nhds
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one ht.1 (lt_of_le_of_ne ht.2 h)

/-- LS, p. 1375: the pointwise limit `x₀` is not continuous: no `x ∈ C[0, 1]` equals it. -/
theorem not_exists_continuous_pointwise_limit :
    ¬ ∃ x : C(Icc (0 : ℝ) 1, ℝ), ∀ t, x t = if (t : ℝ) = 1 then 1 else 0 := by
  rintro ⟨x, hx⟩
  set s : ℕ → Icc (0 : ℝ) 1 := fun k => ⟨1 - 1 / ((k : ℝ) + 2), by
    constructor
    · have : 1 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith
    · have : 0 ≤ 1 / ((k : ℝ) + 2) := by positivity
      linarith⟩
  have hs : Tendsto s atTop (𝓝 ⟨1, by norm_num⟩) := by
    rw [tendsto_subtype_rng]
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simp only [sub_zero] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, s]
    ring_nf
  have hlim := (x.continuous.tendsto _).comp hs
  have h1 : x ⟨1, by norm_num⟩ = 1 := by rw [hx]; simp
  have h0 : ∀ k, (x ∘ s) k = 0 := fun k => by
    simp only [Function.comp_apply]
    rw [hx]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hne : (1 : ℝ) - 1 / ((k : ℝ) + 2) ≠ 1 := by linarith
    simp only [s, hne, ↓reduceIte]
  have : Tendsto (x ∘ s) atTop (𝓝 0) := tendsto_const_nhds.congr fun k => (h0 k).symm
  have := tendsto_nhds_unique hlim this
  rw [h1] at this
  exact one_ne_zero this

/-- Both `tⁿ` and `tᵐ` lie in `[0, 1]`, so `d_∞(tⁿ, tᵐ) ≤ 1`. -/
theorem lsfa_dist_powSeq_le_one (n m : ℕ) : dist (powSeq n) (powSeq m) ≤ 1 := by
  refine (ContinuousMap.dist_le zero_le_one).2 fun t => ?_
  rw [Real.dist_eq, powSeq_apply, powSeq_apply]
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  have a1 := pow_nonneg h0 n
  have a2 := pow_le_one₀ h0 h1 (n := n)
  have a3 := pow_nonneg h0 m
  have a4 := pow_le_one₀ h0 h1 (n := m)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- LS, p. 1375: for fixed `m`, `sup_n sup_{0 ≤ t ≤ 1} |tⁿ − tᵐ| = 1`. -/
theorem iSup_dist_powSeq (m : ℕ) : ⨆ n, dist (powSeq n) (powSeq m) = 1 := by
  have hbdd : BddAbove (range fun n => dist (powSeq n) (powSeq m)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact lsfa_dist_powSeq_le_one n m⟩
  refine le_antisymm (ciSup_le fun n => lsfa_dist_powSeq_le_one n m) ?_
  refine le_of_forall_lt fun c hc => ?_
  have key : ∃ n, c < dist (powSeq n) (powSeq m) := by
    rcases lt_or_ge c 0 with hc0 | hc0
    · exact ⟨0, hc0.trans_le dist_nonneg⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨1, lt_of_lt_of_le hc ?_⟩
      have := ContinuousMap.dist_apply_le_dist (f := powSeq 1) (g := powSeq 0)
        (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)
      rw [powSeq_apply, powSeq_apply, Real.dist_eq] at this
      simpa using this
    · have hε : 0 < 1 - c := by linarith
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hδ0 : 0 < (1 - c) / (2 * m) := by positivity
      have hδ1 : (1 - c) / (2 * m) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hber := one_add_mul_le_pow (a := -((1 - c) / (2 * m))) (by linarith) m
      have e : (m : ℝ) * -((1 - c) / (2 * m)) = -((1 - c) / 2) := by
        field_simp
      rw [e] at hber
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε)
        (show 1 + -((1 - c) / (2 * m)) < 1 by linarith)
      refine ⟨n, ?_⟩
      have ht : 1 + -((1 - c) / (2 * m)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have := ContinuousMap.dist_apply_le_dist (f := powSeq n) (g := powSeq m)
        (⟨_, ht⟩ : Icc (0 : ℝ) 1)
      rw [powSeq_apply, powSeq_apply, Real.dist_eq] at this
      have h2 := neg_abs_le ((1 + -((1 - c) / (2 * m))) ^ n - (1 + -((1 - c) / (2 * m))) ^ m)
      linarith
  obtain ⟨n, hn⟩ := key
  exact hn.trans_le (le_ciSup hbdd n)

/-- LS, p. 1375: `{tⁿ}` is **not** a Cauchy sequence in `(C[0, 1], d_∞)`: at
`t = (1/2)^{1/M}`, `|t^M − t^{2M}| = 1/4`. -/
theorem powSeq_not_cauchySeq : ¬ CauchySeq powSeq := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h (1 / 4) (by norm_num)
  have hM : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ht0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / ((N + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have ht1 : (1 / 2 : ℝ) ^ (1 / ((N + 1 : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have htM : ((1 / 2 : ℝ) ^ (1 / ((N + 1 : ℕ) : ℝ))) ^ (N + 1) = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hM,
      Real.rpow_one]
  have hd := hN (N + 1) (by omega) ((N + 1) * 2) (by omega)
  have := ContinuousMap.dist_apply_le_dist (f := powSeq (N + 1)) (g := powSeq ((N + 1) * 2))
    (⟨_, ht0, ht1⟩ : Icc (0 : ℝ) 1)
  rw [powSeq_apply, powSeq_apply, Real.dist_eq, pow_mul, htM] at this
  norm_num at this
  linarith

/-- **Correction** (LS, p. 1375): for fixed `t`, `sup_n |tⁿ − tᵐ|` is not `lim_n |tⁿ − tᵐ|`.
With `m = 3` and `t = 1/2` the limit is `1/8`, but the `n = 1` term is `3/8`. -/
theorem powSeq_sup_ne_lim :
    Tendsto (fun n : ℕ => |(1 / 2 : ℝ) ^ n - (1 / 2) ^ 3|) atTop (𝓝 (1 / 8)) ∧
      1 / 8 < |(1 / 2 : ℝ) ^ 1 - (1 / 2) ^ 3| := by
  constructor
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).sub_const ((1 / 2 : ℝ) ^ 3)
    have h2 := (continuous_abs.tendsto _).comp h
    have h3 : |(0 : ℝ) - (1 / 2) ^ 3| = 1 / 8 := by
      rw [zero_sub, abs_neg, abs_of_pos (by norm_num)]
      norm_num
    rw [h3] at h2
    exact h2
  · norm_num

end LS.FunctionalAnalysis
