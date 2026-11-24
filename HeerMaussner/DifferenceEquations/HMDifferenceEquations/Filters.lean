/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import AKMMRealBusinessCycles.HPFilter
import AKMMRealBusinessCycles.HPLimit
import AKMMRealBusinessCycles.Gains
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Linear filters and the Hodrick–Prescott filter

HM, §16.5, pp. 866–869. Observations are indexed `0, …, T − 1` (the book's `1, …, T`).

**Linear filters (16.17).** `linFilter ψ Y t = Σ_s ψ_s Y_{t−s}`: for absolutely summable weights
and a bounded series the sum converges (`linFilter_summable`) and is bounded by
`sup|Y| · Σ|ψ_s|` (`linFilter_bound`); the filter is linear (`linFilter_add`,
`linFilter_smul`); a one-sided filter (`ψ_s = 0` for `s < 0`) uses only current and past values
(`linFilter_oneSided`).

**The HP filter (16.18)–(16.19).** Reusing AKMM's HP filter (`AKMM.RealBusinessCycles`):
* `hmK`: the `(T − 2) × T` second-difference matrix `K` with rows `(1, −2, 1)` (`hmK_apply`), and
  `KᵀK = DᵀD` (AKMM's padded matrix, `hmK_gram`), so `A = I + λKᵀK` (`hmA`).
* `hmHPObj`: the objective (16.18); it equals AKMM's (`eq_16_18`), and its penalty is `‖Kg‖²`
  (footnote 12, `hm_pen_eq`).
* **(16.19)**: `g` minimises (16.18) iff `Ag = y` (`eq_16_19`); `A` is positive definite
  (`hmA_posDef`), so the trend is unique and equals `A⁻¹y` (`hp_trend_unique`).
* `λ = 0` gives `g = y` (`hp_lambda_zero`); as `λ → ∞` the trend tends to the OLS linear trend
  (`hp_lambda_infty`), which has a constant growth rate (`hp_ols_constant_growth`).
* **Linear-trend invariance** (p. 869 and footnote 13): `(I − A⁻¹)a = λA⁻¹Kᵀ(Ka)` and `Ka = 0`
  for a linear trend `a`, so the cyclical component of `y + a` equals that of `y`
  (`fn_13`, `hp_cycle_linear_invariant`).
* **Corrections.** `A` is pentadiagonal, not tridiagonal: `A_{ij} = 0` for `|i − j| > 2`
  (`hmA_pentadiagonal`) but `A_{13} = λ ≠ 0` (`hmA_not_tridiagonal`). The penalty term is the
  change in the growth rate of the *trend*, not the growth rate of the original series
  (`hp_penalty_not_series_growth`). The filter does not "remove all cycles longer than 32
  quarters, leaving shorter cycles unchanged": the gain of the cyclical filter lies strictly
  between `0` and `1` at every frequency `ω ∈ (0, π]` (`hp_gain_strict`).
-/

namespace HM.DifferenceEquations

open Matrix Finset Filter Topology
open scoped Matrix

/-! ### Linear filters -/

/-- HM, (16.17), p. 867: the linear filter `X_t = Σ_s ψ_s Y_{t−s}`. -/
noncomputable def linFilter (ψ Y : ℤ → ℝ) (t : ℤ) : ℝ := ∑' s, ψ s * Y (t - s)

/-- HM, (16.17): with `Σ|ψ_s| < ∞` and `|Y_t| ≤ M`, the sum defining `X_t` converges. -/
theorem linFilter_summable {ψ Y : ℤ → ℝ} (hψ : Summable fun s => |ψ s|) {M : ℝ}
    (hY : ∀ t, |Y t| ≤ M) (t : ℤ) : Summable fun s => ψ s * Y (t - s) := by
  refine Summable.of_norm_bounded (hψ.mul_right M) fun s => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hY _) (abs_nonneg _)

/-- HM, (16.17): `|X_t| ≤ M Σ|ψ_s|`; the filtered series is bounded. -/
theorem linFilter_bound {ψ Y : ℤ → ℝ} (hψ : Summable fun s => |ψ s|) {M : ℝ}
    (hY : ∀ t, |Y t| ≤ M) (t : ℤ) : |linFilter ψ Y t| ≤ M * ∑' s, |ψ s| := by
  have hs := linFilter_summable hψ hY t
  have hb : ∀ s, |ψ s * Y (t - s)| ≤ M * |ψ s| := fun s => by
    rw [abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hY _) (abs_nonneg _)
  calc |linFilter ψ Y t| ≤ ∑' s, |ψ s * Y (t - s)| := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hs.norm).trans_eq ?_
        simp only [Real.norm_eq_abs]
    _ ≤ ∑' s, M * |ψ s| := hs.abs.tsum_le_tsum hb (hψ.mul_left M)
    _ = M * ∑' s, |ψ s| := tsum_mul_left

/-- HM, (16.17): the filter is additive in the input series. -/
theorem linFilter_add {ψ Y Z : ℤ → ℝ} (hψ : Summable fun s => |ψ s|) {M N : ℝ}
    (hY : ∀ t, |Y t| ≤ M) (hZ : ∀ t, |Z t| ≤ N) (t : ℤ) :
    linFilter ψ (Y + Z) t = linFilter ψ Y t + linFilter ψ Z t := by
  unfold linFilter
  rw [← (linFilter_summable hψ hY t).tsum_add (linFilter_summable hψ hZ t)]
  simp only [Pi.add_apply, mul_add]

/-- HM, (16.17): the filter is homogeneous in the input series. -/
theorem linFilter_smul (ψ Y : ℤ → ℝ) (c : ℝ) (t : ℤ) :
    linFilter ψ (c • Y) t = c * linFilter ψ Y t := by
  unfold linFilter
  rw [← tsum_mul_left]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  funext s
  ring

/-- HM, p. 867: a **one-sided** filter (`ψ_s = 0` for `s < 0`) uses only current and past
values: series that agree up to `t` have the same filtered value at `t`. -/
theorem linFilter_oneSided {ψ Y Y' : ℤ → ℝ} (hψ : ∀ s, s < 0 → ψ s = 0) (t : ℤ)
    (hY : ∀ u, u ≤ t → Y u = Y' u) : linFilter ψ Y t = linFilter ψ Y' t := by
  unfold linFilter
  congr 1
  funext s
  rcases lt_or_ge s 0 with hs | hs
  · rw [hψ s hs, zero_mul, zero_mul]
  · rw [hY (t - s) (by omega)]

/-! ### The HP filter -/

/-- HM, p. 868: the `(T − 2) × T` matrix `K`, row `k` equal to `(…, 1, −2, 1, …)` in columns
`k, k + 1, k + 2` (row `k + 1` of AKMM's padded second-difference matrix). -/
def hmK (T : ℕ) : Matrix (Fin (T - 2)) (Fin T) ℝ := fun k j =>
  AKMM.RealBusinessCycles.hpD T ⟨k.val + 1, by omega⟩ j

/-- HM, p. 868: the entries of `K`. -/
theorem hmK_apply {T : ℕ} (k : Fin (T - 2)) (j : Fin T) :
    hmK T k j = (if j.val = k.val then 1 else 0) + (if j.val = k.val + 1 then -2 else 0) +
      (if j.val = k.val + 2 then 1 else 0) := by
  have hk := k.isLt
  have hc : 1 ≤ k.val + 1 ∧ k.val + 1 + 1 < T := ⟨by omega, by omega⟩
  simp only [hmK, AKMM.RealBusinessCycles.hpD, hc, and_self, ↓reduceIte,
    Nat.add_right_cancel_iff, show k.val + 1 + 1 = k.val + 2 by ring]

/-- `D` has zero rows outside `1 ≤ k ≤ T − 2` and zero entries more than one column away from
the diagonal. -/
theorem hpD_eq_zero {T : ℕ} (k j : Fin T)
    (h : ¬(1 ≤ k.val ∧ k.val + 1 < T) ∨ k.val + 1 < j.val ∨ j.val + 1 < k.val) :
    AKMM.RealBusinessCycles.hpD T k j = 0 := by
  unfold AKMM.RealBusinessCycles.hpD
  split_ifs <;> first | omega | norm_num

/-- HM, p. 868, footnote 11: **`KᵀK = DᵀD`**, so AKMM's `A = DᵀD` is the book's `K′K`. -/
theorem hmK_gram (T : ℕ) : (hmK T)ᵀ * hmK T = AKMM.RealBusinessCycles.hpA T := by
  ext i j
  simp only [AKMM.RealBusinessCycles.hpA, mul_apply, transpose_apply, hmK]
  set g : ℕ → ℝ := fun k => if h : k < T then
    AKMM.RealBusinessCycles.hpD T ⟨k, h⟩ i * AKMM.RealBusinessCycles.hpD T ⟨k, h⟩ j else 0
  have hR : ∑ k : Fin T, AKMM.RealBusinessCycles.hpD T k i * AKMM.RealBusinessCycles.hpD T k j =
      ∑ k ∈ range T, g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    simp [g, k.isLt]
  have hL : ∑ k : Fin (T - 2), AKMM.RealBusinessCycles.hpD T ⟨k.val + 1, by omega⟩ i *
      AKMM.RealBusinessCycles.hpD T ⟨k.val + 1, by omega⟩ j = ∑ k ∈ range (T - 2), g (k + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (k + 1))]
    refine sum_congr rfl fun k _ => ?_
    have : k.val + 1 < T := by omega
    simp [g, this]
  rw [hR, hL]
  rcases lt_or_ge T 2 with hT | hT
  · rw [show T - 2 = 0 by omega, sum_range_zero]
    refine (sum_eq_zero fun k hk => ?_).symm
    have hkT := mem_range.1 hk
    simp only [g, hkT, ↓reduceDIte]
    rw [hpD_eq_zero _ _ (Or.inl (by simp only; omega)), zero_mul]
  · obtain ⟨m, rfl⟩ : ∃ m, T = m + 2 := ⟨T - 2, by omega⟩
    rw [show m + 2 - 2 = m by omega, sum_range_succ', sum_range_succ]
    have h0 : g 0 = 0 := by
      simp only [g, show 0 < m + 2 by omega, ↓reduceDIte]
      rw [hpD_eq_zero _ _ (Or.inl (by simp only; omega)), zero_mul]
    have h1 : g (m + 1) = 0 := by
      simp only [g, show m + 1 < m + 2 by omega, ↓reduceDIte]
      rw [hpD_eq_zero _ _ (Or.inl (by simp only; omega)), zero_mul]
    rw [h0, h1, add_zero, add_zero]

/-- HM, p. 868: `A = I + λK′K`. -/
def hmA (T : ℕ) (lam : ℝ) : Matrix (Fin T) (Fin T) ℝ := 1 + lam • ((hmK T)ᵀ * hmK T)

/-- `A` is AKMM's `I + λDᵀD`. -/
theorem hmA_eq (T : ℕ) (lam : ℝ) : hmA T lam = 1 + lam • AKMM.RealBusinessCycles.hpA T := by
  rw [hmA, hmK_gram]

/-- HM, (16.18), p. 867: the HP objective
`Σ_t (y_t − g_t)² + λ Σ_{t=2}^{T−1} [(g_{t+1} − g_t) − (g_t − g_{t−1})]²`. -/
def hmHPObj (T : ℕ) (lam : ℝ) (y g : Fin T → ℝ) : ℝ :=
  ∑ t, (y t - g t) ^ 2 + lam * ∑ k : Fin (T - 2),
    ((g ⟨k.val + 2, by omega⟩ - g ⟨k.val + 1, by omega⟩) -
      (g ⟨k.val + 1, by omega⟩ - g ⟨k.val, by omega⟩)) ^ 2

/-- `(Kg)_k = g_k − 2g_{k+1} + g_{k+2}`. -/
theorem hmK_mulVec {T : ℕ} (g : Fin T → ℝ) (k : Fin (T - 2)) :
    (hmK T *ᵥ g) k = g ⟨k.val, by omega⟩ - 2 * g ⟨k.val + 1, by omega⟩ +
      g ⟨k.val + 2, by omega⟩ := by
  simp only [mulVec, dotProduct, hmK_apply, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  have e : ∀ c : ℕ, ∀ hc : c < T, ∀ a : ℝ,
      ∑ x : Fin T, (if x.val = c then a * g x else 0) = a * g ⟨c, hc⟩ := fun c hc a => by
    rw [sum_eq_single (⟨c, hc⟩ : Fin T)]
    · simp
    · intro b _ hb
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h) hb
    · simp
  have e1 := e k.val (by omega) 1
  have e2 := e (k.val + 1) (by omega) (-2)
  have e3 := e (k.val + 2) (by omega) 1
  simp only [one_mul] at e1 e3
  rw [e1, e3, e2]
  ring

/-- HM, footnote 12, p. 868: the penalty is `‖Kg‖² = Σ zᵢ²`, `z = Kg`, and it equals AKMM's. -/
theorem hm_pen_eq {T : ℕ} (g : Fin T → ℝ) :
    AKMM.RealBusinessCycles.hpPen T g = ∑ k, (hmK T *ᵥ g) k ^ 2 := by
  rw [AKMM.RealBusinessCycles.hp_pen_eq, ← hmK_gram, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  simp only [dotProduct, sq]

/-- HM, (16.18): the book's objective is AKMM's HP objective. -/
theorem eq_16_18 (T : ℕ) (lam : ℝ) (y g : Fin T → ℝ) :
    hmHPObj T lam y g = AKMM.RealBusinessCycles.hpObj T lam y g := by
  unfold hmHPObj AKMM.RealBusinessCycles.hpObj AKMM.RealBusinessCycles.hpFit
  rw [hm_pen_eq]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [hmK_mulVec]
  ring

/-- **(16.19)** (HM, p. 868): for `λ ≥ 0`, `g` minimises (16.18) iff `Ag = y`,
`A = I + λK′K`. -/
theorem eq_16_19 (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (y g : Fin T → ℝ) :
    (∀ g', hmHPObj T lam y g ≤ hmHPObj T lam y g') ↔ hmA T lam *ᵥ g = y := by
  simp only [eq_16_18, hmA_eq]
  exact AKMM.RealBusinessCycles.eq_14_1 hlam y g

/-- HM, p. 868 and footnote 12: `A = I + λK′K` is positive definite (`λ ≥ 0`). -/
theorem hmA_posDef (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) : (hmA T lam).PosDef := by
  rw [hmA_eq]
  exact AKMM.RealBusinessCycles.hp_posDef T hlam

/-- HM, p. 868: the trend exists, is unique, and is `g = A⁻¹y`. -/
theorem hp_trend_unique (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (y g : Fin T → ℝ) :
    (∀ g', hmHPObj T lam y g ≤ hmHPObj T lam y g') ↔ g = (hmA T lam)⁻¹ *ᵥ y := by
  rw [eq_16_19 T hlam]
  have hu := (hmA_posDef T hlam).isUnit
  have hd := (isUnit_iff_isUnit_det _).1 hu
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]

/-- HM, p. 867: "if `λ` is equal to zero, the obvious solution to (16.18) is `g_t = y_t`". -/
theorem hp_lambda_zero (T : ℕ) (y g : Fin T → ℝ) :
    (∀ g', hmHPObj T 0 y g ≤ hmHPObj T 0 y g') ↔ g = y := by
  rw [eq_16_19 T le_rfl]
  simp [hmA]

/-- HM, p. 868: as `λ → ∞` the trend `A⁻¹y` tends to a linear trend, the OLS line (`T ≥ 2`). -/
theorem hp_lambda_infty {T : ℕ} (hT : 2 ≤ T) (y : Fin T → ℝ) :
    Tendsto (fun lam : ℝ => (hmA T lam)⁻¹ *ᵥ y) atTop
      (𝓝 (AKMM.RealBusinessCycles.hpOLS y)) := by
  simp only [hmA_eq]
  exact AKMM.RealBusinessCycles.hp_limit_ols hT y

/-- HM, p. 868: the limit has a constant growth rate `g_{t+1} − g_t`. -/
theorem hp_ols_constant_growth {T : ℕ} (y : Fin T → ℝ) (t : Fin T) (ht : t.val + 1 < T) :
    AKMM.RealBusinessCycles.hpOLS y ⟨t.val + 1, ht⟩ - AKMM.RealBusinessCycles.hpOLS y t =
      AKMM.RealBusinessCycles.hpOLSb y := by
  simp only [AKMM.RealBusinessCycles.hpOLS]
  push_cast
  ring

/-- A linear trend `a_t = a₁ + a₂t` satisfies `Ka = 0`. -/
theorem hmK_linear {T : ℕ} (a1 a2 : ℝ) :
    hmK T *ᵥ (fun t : Fin T => a1 + a2 * t.val) = 0 := by
  funext k
  rw [hmK_mulVec]
  push_cast
  simp only [Pi.zero_apply]
  ring

/-- HM, footnote 13, p. 869: `(I − A⁻¹)a = A⁻¹(A − I)a = λA⁻¹K′(Ka)`. -/
theorem fn_13 (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (a : Fin T → ℝ) :
    (1 - (hmA T lam)⁻¹) *ᵥ a = lam • ((hmA T lam)⁻¹ *ᵥ ((hmK T)ᵀ *ᵥ (hmK T *ᵥ a))) := by
  have hd := (isUnit_iff_isUnit_det _).1 (hmA_posDef T hlam).isUnit
  have h1 : (1 - (hmA T lam)⁻¹) = (hmA T lam)⁻¹ * (hmA T lam - 1) := by
    rw [mul_sub, nonsing_inv_mul _ hd, mul_one]
  rw [h1, hmA, add_sub_cancel_left, ← mulVec_mulVec, smul_mulVec, ← mulVec_mulVec,
    mulVec_smul]

/-- HM, pp. 858 and 869: **the cyclical component `c = (I − A⁻¹)y` does not change when a linear
trend `a_t = a₁ + a₂t` is added to the series.** -/
theorem hp_cycle_linear_invariant (T : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (y : Fin T → ℝ)
    (a1 a2 : ℝ) :
    (1 - (hmA T lam)⁻¹) *ᵥ (y + fun t => a1 + a2 * t.val) = (1 - (hmA T lam)⁻¹) *ᵥ y := by
  rw [mulVec_add, fn_13 T hlam (fun t => a1 + a2 * t.val), hmK_linear, mulVec_zero, mulVec_zero,
    smul_zero, add_zero]

/-- HM, p. 868, **correction**: `A` is pentadiagonal: `A_{ij} = 0` whenever `|i − j| > 2`. -/
theorem hmA_pentadiagonal (T : ℕ) (lam : ℝ) (i j : Fin T) (h : i.val + 2 < j.val) :
    hmA T lam i j = 0 ∧ hmA T lam j i = 0 := by
  have hne : i ≠ j := fun e => by rw [e] at h; omega
  have hA : ∀ u v : Fin T, (u.val + 2 < v.val ∨ v.val + 2 < u.val) →
      AKMM.RealBusinessCycles.hpA T u v = 0 := fun u v huv => by
    simp only [AKMM.RealBusinessCycles.hpA, mul_apply, transpose_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : k.val + 1 < u.val ∨ u.val + 1 < k.val
    · rw [hpD_eq_zero _ _ (Or.inr hk), zero_mul]
    · rw [hpD_eq_zero k v (Or.inr (by omega)), mul_zero]
  rw [hmA_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    Matrix.one_apply_ne hne.symm, smul_eq_mul, zero_add]
  rw [hA i j (Or.inl h), hA j i (Or.inr h), mul_zero]
  exact ⟨rfl, rfl⟩

/-- HM, p. 868: for `T ≥ 3` the entry `A_{13}` (zero-based `(0, 2)`) is `λ`. -/
theorem hmA_entry_02 {T : ℕ} (hT : 3 ≤ T) (lam : ℝ) :
    hmA T lam ⟨0, by omega⟩ ⟨2, by omega⟩ = lam := by
  have hrow := AKMM.RealBusinessCycles.hp_A_row0 (Pi.single (⟨2, by omega⟩ : Fin T) (1 : ℝ))
    ⟨0, by omega⟩ rfl hT
  rw [mulVec_single_one] at hrow
  have e : ∀ m, AKMM.RealBusinessCycles.hpExt (Pi.single (⟨2, by omega⟩ : Fin T) (1 : ℝ)) m =
      if m = 2 then 1 else 0 := fun m => by
    unfold AKMM.RealBusinessCycles.hpExt
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [Pi.single_apply, ite_eq_right_iff]
      intro h3
      exact absurd (congrArg Fin.val h3) h2
    · omega
    · rfl
  rw [e, e, e] at hrow
  simp only [col_apply] at hrow
  rw [hmA_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by simp [Fin.ext_iff]),
    hrow]
  norm_num

/-- HM, p. 868, **counterexample** to "A is the tridiagonal matrix": for `T ≥ 3` and `λ ≠ 0`,
`A_{13} = λ ≠ 0`, two places off the diagonal. -/
theorem hmA_not_tridiagonal {T : ℕ} (hT : 3 ≤ T) {lam : ℝ} (hlam : lam ≠ 0) :
    hmA T lam ⟨0, by omega⟩ ⟨2, by omega⟩ ≠ 0 := by
  rw [hmA_entry_02 hT]
  exact hlam

/-- HM, p. 867, **correction**: the penalty term `(g_{t+1} − g_t) − (g_t − g_{t−1})` is the
change in the growth rate of the trend `g`; it is not the growth rate of the original series:
for `y = 0` and `g = (0, 0, 1)` the term is `1` while `y` does not grow. -/
theorem hp_penalty_not_series_growth :
    let y : Fin 3 → ℝ := 0
    let g : Fin 3 → ℝ := ![0, 0, 1]
    (g 2 - g 1) - (g 1 - g 0) = 1 ∧ y 2 - y 1 = 0 := by
  simp

/-- HM, p. 869, **correction** to "removes all cycles longer than 32 quarters leaving shorter
cycles unchanged": for `λ > 0` the gain `4λ(1 − cos ω)²/(1 + 4λ(1 − cos ω)²)` of the cyclical
filter lies strictly between `0` and `1` at every frequency `ω ∈ (0, π]`, so no cycle is removed
completely and none is left unchanged. -/
theorem hp_gain_strict {lam : ℝ} (hlam : 0 < lam) {ω : ℝ} (h0 : 0 < ω) (h1 : ω ≤ Real.pi) :
    0 < AKMM.RealBusinessCycles.hpGain lam ω ∧ AKMM.RealBusinessCycles.hpGain lam ω < 1 := by
  have hc := AKMM.RealBusinessCycles.appx_cos_lt_one h0 h1
  refine ⟨?_, (AKMM.RealBusinessCycles.appx_hp_gain_bounds hlam.le ω).2⟩
  unfold AKMM.RealBusinessCycles.hpGain
  positivity

end HM.DifferenceEquations
