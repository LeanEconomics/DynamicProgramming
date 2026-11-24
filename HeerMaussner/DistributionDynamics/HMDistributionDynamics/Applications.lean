/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDistributionDynamics.AggregateRisk
import HMStationaryDistributions.Lottery

/-!
# Applications: costs of business cycles and the income distribution (HM §9.5)

Heer and Maußner (HM), §9.5, pp. 517–540.

İmrohoroğlu (1989a), §9.5.1:
* (9.35) as printed, `[p_uu p_ue; p_eu p_ee] = [0.5 0.5; 0.9565 0.0435]`, has stationary
  unemployment above 65% (`eq_9_35_printed`); with the entries of the second row swapped (as in
  the calibration of p. 493) it is the stated 8% (`eq_9_35_corrected`).
* (9.36) is row-stochastic (`eq_9_36_stochastic`); its exact stationary distribution gives
  unemployment `4.28%` in good and `11.78%` in bad times, as stated, and `8.03%` on average
  (`eq_9_36_stationary`); mean unemployment durations `5/3` periods (10 weeks) and `≈ 2.33`
  periods (14 weeks), and mean phase length 16 periods (24 months) (`eq_9_36_durations`).
* p. 522: average income `0.92 · 1 + 0.08 · 0.25 = 0.94` (`p522_mean_income`).
* The resource identities, pp. 522–524: in a stationary distribution (mean assets constant)
  with budget `a′ = (1 + r(a))a + y − c`, `c̄ = ȳ + mean(r(a)a)` (`p524_budget_mean`): with
  storage `c̄ = ȳ` (`p522_storage_consumption`); with borrowing at `r_b` and lending at `0`,
  `c̄ = ȳ − r_b × (assets borrowed)` (`p524_resource_identity`), and with the book's figures
  `0.940 − 0.01 × 0.510 ∈ [0.9345, 0.9355)`, the printed `c̄ = 0.935` (`p524_numbers`). The
  lottery stationary density keeps mean assets constant (`p522_stationary_mean`).
* The consumption-equivalent welfare measure, pp. 524–525: CRRA utility is homogeneous,
  `W((1 + λ)c) = (1 + λ)^{1−η}W(c)` (`ce_homogeneous`), so the gain `λ` with
  `W((1 + λ)c) = W′` is `(W′/W)^{1/(1−η)} − 1` (`ce_formula`).

Castañeda et al. (1998b), §9.5.2:
* The matrix root `P^{1/n} = VD^{1/n}V⁻¹` of a diagonalisable `P = VDV⁻¹` with nonnegative
  eigenvalues satisfies `(P^{1/n})ⁿ = P` (`eq_9_47_root_pow`) and inherits unit row sums
  (`eq_9_47_root_rowsum`). Footnote 44: it can have negative entries (`fn44_root_negative`), and
  clipping and renormalising it gives a matrix whose square is not `P`
  (`fn44_clipped_not_root`). Mathlib has no real functional calculus for non-symmetric
  matrices; the theorems are stated for the diagonalisable case, which (9.46) is.
* The calibration of pp. 532–533 keeps employment history-independent: the within-regime
  ergodic condition, the good-to-bad and the bad-to-good conditions each give (9.24)
  (`castaneda_within`, `castaneda_gb`, `castaneda_bg`), hence `N_t = N(Z_t)` on every
  technology path (`castaneda_employment_constant`).
* p. 532: `π((u, g)|(u, g)) = 0.4π(g|g)` means unemployment lasts `5/3` periods, 10 weeks
  (`p532_duration`). p. 533: the printed `π₁(ε′|ε)` has first row `(0.9033, 0.09067)` summing
  to `0.99397`; the stated ergodic employment `0.8612` needs `p_eu = 0.0967`
  (`p533_pi1_printed`). (9.46): row 2 sums to `0.99` (`eq_9_46_row_sums`). p. 534:
  "`1/β = 1 + r − δ`" double counts depreciation, since `r` in (9.43) is already net of `δ`
  (`p534_euler_printed`).
-/

namespace HM.DistributionDynamics

open Finset Matrix Real

/-- HM, (9.35), p. 520, printed: with the ordering `[p_uu p_ue; p_eu p_ee]` of (9.34), the
printed matrix `[0.5 0.5; 0.9565 0.0435]` has stationary distribution
`(0.9565, 0.5)/1.4565` over `(u, e)`: unemployment above 65%. -/
theorem eq_9_35_printed :
    vecMul ![0.9565 / (0.5 + 0.9565), 0.5 / (0.5 + 0.9565)]
        (HM.DifferenceEquations.twoState 0.5 0.9565) =
      ![0.9565 / (0.5 + 0.9565), 0.5 / (0.5 + 0.9565)] ∧
    (0.65 : ℝ) < 0.9565 / (0.5 + 0.9565) :=
  ⟨HM.DifferenceEquations.twoState_stationary (by norm_num), by norm_num⟩

/-- HM, (9.35) corrected (as in the calibration of p. 493): `[0.5 0.5; 0.0435 0.9565]` has
stationary unemployment `0.0435/0.5435 ∈ (8.00%, 8.01%)`, the stated 8%. -/
theorem eq_9_35_corrected :
    vecMul ![0.0435 / (0.5 + 0.0435), 0.5 / (0.5 + 0.0435)]
        (HM.DifferenceEquations.twoState 0.5 0.0435) =
      ![0.0435 / (0.5 + 0.0435), 0.5 / (0.5 + 0.0435)] ∧
    (0.08 : ℝ) < 0.0435 / (0.5 + 0.0435) ∧ (0.0435 : ℝ) / (0.5 + 0.0435) < 0.0801 :=
  ⟨HM.DifferenceEquations.twoState_stationary (by norm_num), by norm_num, by norm_num⟩

/-- HM, (9.36), p. 520: the four-state matrix over `(e, g), (u, g), (e, b), (u, b)`. -/
noncomputable def imr_P : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0.9141, 0.0234, 0.0587, 0.0038; 0.5625, 0.3750, 0.0269, 0.0356;
    0.0608, 0.0016, 0.8813, 0.0563; 0.0375, 0.0250, 0.4031, 0.5344]

/-- HM, (9.36): the matrix is row-stochastic. -/
theorem eq_9_36_stochastic : (∀ i j, 0 ≤ imr_P i j) ∧ ∀ i, ∑ j, imr_P i j = 1 := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [imr_P]
  · fin_cases i <;> simp [imr_P, Fin.sum_univ_four] <;> norm_num

/-- The exact stationary distribution of (9.36). -/
noncomputable def imr_pi : Fin 4 → ℝ :=
  ![2521389250 / 5272068649, 225566499 / 10544137298, 2327281250 / 5272068649,
    621229799 / 10544137298]

/-- HM, p. 520: the stationary distribution of (9.36) gives unemployment rates
`u_g ∈ (4.28%, 4.285%)` and `u_b ∈ (11.775%, 11.78%)` (stated: 4.28% and 11.78%), and average
unemployment `∈ (8.03%, 8.04%)` (calibration target: 8%). -/
theorem eq_9_36_stationary :
    vecMul imr_pi imr_P = imr_pi ∧ ∑ i, imr_pi i = 1 ∧
      (0.0428 : ℝ) < imr_pi 1 / (imr_pi 0 + imr_pi 1) ∧
      imr_pi 1 / (imr_pi 0 + imr_pi 1) < 0.04285 ∧
      (0.11775 : ℝ) < imr_pi 3 / (imr_pi 2 + imr_pi 3) ∧
      imr_pi 3 / (imr_pi 2 + imr_pi 3) < 0.1178 ∧
      (0.0803 : ℝ) < imr_pi 1 + imr_pi 3 ∧ imr_pi 1 + imr_pi 3 < 0.0804 := by
  refine ⟨?_, ?_, ?_⟩
  · ext j
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_four, imr_pi, imr_P] <;> norm_num
  · simp [Fin.sum_univ_four, imr_pi]; norm_num
  · simp [imr_pi]; norm_num

/-- HM, p. 519, with (9.36): the conditional probability of staying unemployed is
`0.375/0.9375 = 0.4` in good times, so unemployment lasts `1/(1 − 0.4) = 5/3` periods
(10 weeks of six-week periods); in bad times `0.5344/0.9375` gives a mean duration in
`(2.32, 2.33)` periods (≈ 14 weeks); good and bad times persist with probability `0.9375`, so
they last 16 periods (24 months). -/
theorem eq_9_36_durations :
    (0.375 : ℝ) / 0.9375 = 0.4 ∧ (1 : ℝ) / (1 - 0.4) = 5 / 3 ∧ (5 / 3 : ℝ) * 6 = 10 ∧
      (2.32 : ℝ) < 1 / (1 - 0.5344 / 0.9375) ∧ (1 : ℝ) / (1 - 0.5344 / 0.9375) < 2.33 ∧
      (1 : ℝ) / (1 - 0.9375) = 16 ∧ (16 : ℝ) * 1.5 = 24 := by
  norm_num

/-- HM, p. 522: average income with 8% unemployment and home production `θ = 0.25` is
`ȳ = 0.92 · 1 + 0.08 · 0.25 = 0.94`. -/
theorem p522_mean_income : (0.92 : ℝ) * 1 + 0.08 * 0.25 = 0.94 := by norm_num

/-- HM, pp. 522–524: in a stationary distribution `μ` on a finite set of individual states, with
the budget `a′ = (1 + r(a))a + y − c` and mean assets constant (`Σμa′ = Σμa`), average
consumption is average income plus average interest, `c̄ = ȳ + Σμ r(a)a`. -/
theorem p524_budget_mean {X : Type*} [Fintype X] {μ a a' y c r : X → ℝ}
    (hbud : ∀ x, a' x = (1 + r x) * a x + y x - c x)
    (hstat : ∑ x, μ x * a' x = ∑ x, μ x * a x) :
    ∑ x, μ x * c x = ∑ x, μ x * y x + ∑ x, μ x * (r x * a x) := by
  have h : ∀ x, μ x * c x = μ x * y x + μ x * (r x * a x) + μ x * a x - μ x * a' x :=
    fun x => by rw [hbud]; ring
  simp only [h, sum_sub_distrib, sum_add_distrib, hstat]
  ring

/-- HM, p. 522: in the storage economy (`r = 0`) average consumption equals average income. -/
theorem p522_storage_consumption {X : Type*} [Fintype X] {μ a a' y c : X → ℝ}
    (hbud : ∀ x, a' x = a x + y x - c x) (hstat : ∑ x, μ x * a' x = ∑ x, μ x * a x) :
    ∑ x, μ x * c x = ∑ x, μ x * y x := by
  have := p524_budget_mean (μ := μ) (a := a) (a' := a') (y := y) (c := c) (r := fun _ => 0)
    (fun x => by simp only [hbud]; ring) hstat
  rw [this]; simp

/-- HM, p. 524: with borrowing at `r_b` (`a < 0`) and lending at `r_l = 0`, average
consumption is average income less the borrowing rate times average assets borrowed,
`c̄ = ȳ − r_b Σμ max(−a, 0)`: the intermediation costs are private costs. -/
theorem p524_resource_identity {X : Type*} [Fintype X] {μ a a' y c : X → ℝ} {rb : ℝ}
    (hbud : ∀ x, a' x = (1 + if a x < 0 then rb else 0) * a x + y x - c x)
    (hstat : ∑ x, μ x * a' x = ∑ x, μ x * a x) :
    ∑ x, μ x * c x = ∑ x, μ x * y x - rb * ∑ x, μ x * max (-a x) 0 := by
  rw [p524_budget_mean hbud hstat, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : a x < 0
  · simp only [h, ↓reduceIte, max_eq_left (by linarith : (0 : ℝ) ≤ -a x)]; ring
  · simp only [h, ↓reduceIte, max_eq_right (by linarith : -a x ≤ 0)]; ring

/-- HM, p. 524: with `r_b = 1%` per period, average income `0.940` and average assets borrowed
`0.510`, `ȳ − r_b × 0.510 = 0.9349`, the printed `c̄ = 0.935`. -/
theorem p524_numbers : (0.940 : ℝ) - 0.01 * 0.510 = 0.9349 ∧ (0.9345 : ℝ) ≤ 0.9349 ∧
    (0.9349 : ℝ) < 0.9355 := by norm_num

/-- HM, p. 522: a stationary density of the lottery kernel of Algorithm 8.4.3 keeps mean
assets constant, `Σ f(ε, aᵢ) aᵢ = Σ f(ε, aᵢ) a′(ε, aᵢ)`, as `p524_budget_mean` assumes. -/
theorem p522_stationary_mean {E : Type*} [Fintype E] {n : ℕ}
    {pr : E → E → ℝ} (hpr1 : ∀ e, ∑ e', pr e e' = 1) {a : ℕ → ℝ} (ha : StrictMono a)
    {σ : E → ℕ → ℝ} {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    {f : E × Fin (n + 2) → ℝ} (hf : f ᵥ* HM.StationaryDistributions.lotteryKernel pr a σ J = f) :
    ∑ x, f x * a x.2 = ∑ x, f x * σ x.1 x.2 := by
  have := HM.StationaryDistributions.alg_8_4_3_mean (σ := σ) hpr1 ha hJ f
  rwa [hf] at this

/-- HM, pp. 524–525: CRRA utility `u(c) = c^{1−η}/(1 − η)` is homogeneous, so scaling every
consumption level by `1 + λ > 0` scales any weighted welfare sum `W(c) = Σwᵢu(cᵢ)` by
`(1 + λ)^{1−η}`. -/
theorem ce_homogeneous {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    {η l : ℝ} (hl : 0 ≤ 1 + l) :
    ∑ i ∈ s, w i * (((1 + l) * c i) ^ (1 - η) / (1 - η)) =
      (1 + l) ^ (1 - η) * ∑ i ∈ s, w i * (c i ^ (1 - η) / (1 - η)) := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_rpow hl (hc i hi)]
  ring

/-- HM, pp. 524–525: the consumption-equivalent gain. If welfare `W ≠ 0` scales as
`W((1 + λ)c) = (1 + λ)^{1−η}W(c)` and `W′/W > 0`, `η ≠ 1`, then `W((1 + λ)c) = W′` iff
`λ = (W′/W)^{1/(1−η)} − 1`. -/
theorem ce_formula {W W' η l : ℝ} (hW : W ≠ 0) (hpos : 0 < W' / W) (hη : η ≠ 1)
    (hl : 0 < 1 + l) : (1 + l) ^ (1 - η) * W = W' ↔ l = (W' / W) ^ (1 - η)⁻¹ - 1 := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  constructor
  · intro h
    have hq : (1 + l) ^ (1 - η) = W' / W := by rw [← h]; field_simp
    rw [← hq, rpow_rpow_inv hl.le h1]; ring
  · intro h
    have : 1 + l = (W' / W) ^ (1 - η)⁻¹ := by linarith
    rw [this, rpow_inv_rpow hpos.le h1]
    field_simp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation commutes with powers: `(VDV⁻¹)ᵏ = VDᵏV⁻¹` when `V⁻¹V = 1` and `VV⁻¹ = 1`. -/
theorem mr_conj_pow {V Vi D : Matrix n n ℝ} (h1 : Vi * V = 1) (h2 : V * Vi = 1) (k : ℕ) :
    (V * D * Vi) ^ k = V * D ^ k * Vi := by
  induction k with
  | zero => simp [h2]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc V * D ^ k * Vi * (V * D * Vi) = V * D ^ k * (Vi * V) * D * Vi := by
          simp only [Matrix.mul_assoc]
      _ = V * (D ^ k * D) * Vi := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- HM, (9.47) and (12.31), p. 531: for `P = VDV⁻¹` with nonnegative eigenvalues `dᵢ`, the root
`R = V diag(dᵢ^{1/m}) V⁻¹` satisfies `Rᵐ = P` (`m = 40` turns the 5-year matrix (9.46) into a
six-week one). -/
theorem eq_9_47_root_pow {V Vi : Matrix n n ℝ} (h1 : Vi * V = 1) (h2 : V * Vi = 1) {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) {m : ℕ} (hm : m ≠ 0) :
    (V * diagonal (fun i => d i ^ ((m : ℝ)⁻¹)) * Vi) ^ m = V * diagonal d * Vi := by
  rw [mr_conj_pow h1 h2, diagonal_pow]
  congr
  funext i
  exact rpow_inv_natCast_pow (hd i) hm

/-- HM, (9.47) and footnote 44, p. 531: if `P = VDV⁻¹` has unit row sums, so does its root
`R = VD^{1/m}V⁻¹` (the eigenvalue one is kept, `1^{1/m} = 1`). -/
theorem eq_9_47_root_rowsum {V Vi : Matrix n n ℝ} (h1 : Vi * V = 1) (h2 : V * Vi = 1)
    {d : n → ℝ} (m : ℕ)
    (hP : (V * diagonal d * Vi) *ᵥ (fun _ => 1) = fun _ => 1) :
    (V * diagonal (fun i => d i ^ ((m : ℝ)⁻¹)) * Vi) *ᵥ (fun _ => 1) = fun _ => 1 := by
  set c := Vi *ᵥ (fun _ : n => (1 : ℝ)) with hc
  have hVc : V *ᵥ c = fun _ => 1 := by rw [hc, mulVec_mulVec, h2, one_mulVec]
  have hDc : diagonal d *ᵥ c = c := by
    have e : V *ᵥ (diagonal d *ᵥ c) = V *ᵥ c := by
      rw [hVc, hc, mulVec_mulVec, mulVec_mulVec, hP]
    have := congrArg (fun v => Vi *ᵥ v) e
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, h1, Matrix.one_mul, one_mulVec] using this
  have hD'c : diagonal (fun i => d i ^ ((m : ℝ)⁻¹)) *ᵥ c = c := by
    funext i
    have hi := congrFun hDc i
    rw [mulVec_diagonal] at hi ⊢
    by_cases h0 : c i = 0
    · rw [h0, mul_zero]
    · have : d i = 1 := by
        have := mul_right_cancel₀ h0 (hi.trans (one_mul (c i)).symm)
        exact this
      rw [this, one_rpow, one_mul]
  rw [← mulVec_mulVec, ← hc, ← mulVec_mulVec, hD'c, hVc]

/-- HM, footnote 44, p. 531: the stochastic matrix `P = [1/4 3/4 0; 0 1/9 8/9; 0 0 1]` has
the eigen-decomposition `P = VDV⁻¹` with `D = diag(1/4, 1/9, 1)`; its root
`R = V diag(1/2, 1/3, 1) V⁻¹` (`dᵢ = (1/2)², (1/3)², 1²`) satisfies `R² = P` and has unit row
sums, but `R₁₃ = −2/5 < 0`: the matrix root of a stochastic matrix need not be stochastic. -/
theorem fn44_root_negative :
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 4, 3 / 4, 0; 0, 1 / 9, 8 / 9; 0, 0, 1]
    let V : Matrix (Fin 3) (Fin 3) ℝ := !![1, -27 / 5, 1; 0, 1, 1; 0, 0, 1]
    let Vi : Matrix (Fin 3) (Fin 3) ℝ := !![1, 27 / 5, -32 / 5; 0, 1, -1; 0, 0, 1]
    let R : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, 9 / 10, -2 / 5; 0, 1 / 3, 2 / 3; 0, 0, 1]
    Vi * V = 1 ∧ V * Vi = 1 ∧ P = V * diagonal ![1 / 4, 1 / 9, 1] * Vi ∧
      R = V * diagonal ![1 / 2, 1 / 3, 1] * Vi ∧ (∀ i, (![1 / 2, 1 / 3, 1] i : ℝ) ^ 2 =
        ![1 / 4, 1 / 9, 1] i) ∧ R ^ 2 = P ∧ R *ᵥ (fun _ => 1) = (fun _ => 1) ∧ R 0 2 < 0 := by
  intro P V Vi R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [V, Vi, Matrix.mul_apply, Fin.sum_univ_three]
      <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [V, Vi, Matrix.mul_apply, Fin.sum_univ_three]
      <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, V, Vi, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, V, Vi, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, R, pow_two, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · funext i; fin_cases i <;> simp [R, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · simp [R]; norm_num

/-- HM, footnote 44, p. 531: clipping the negative entry of the root `R` of `fn44_root_negative`
to zero and renormalising the row gives `R̃` with first row `(5/14, 9/14, 0)`, and `R̃² ≠ P`
(`(R̃²)₁₃ = 3/7` but `P₁₃ = 0`): the procedure of `matroot` only approximates the root. -/
theorem fn44_clipped_not_root :
    let Rt : Matrix (Fin 3) (Fin 3) ℝ := !![5 / 14, 9 / 14, 0; 0, 1 / 3, 2 / 3; 0, 0, 1]
    (Rt ^ 2) 0 2 = 3 / 7 ∧ (Rt ^ 2) 0 2 ≠ (!![1 / 4, 3 / 4, 0; 0, 1 / 9, 8 / 9; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℝ) 0 2 := by
  intro Rt
  have h : (Rt ^ 2) 0 2 = 3 / 7 := by
    simp [Rt, pow_two, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  refine ⟨h, ?_⟩
  rw [h]; simp

/-- HM, p. 533: within a regime, `π_i((ε′, Z)|(ε, Z)) = π_i(ε′|ε)π(Z|Z)`; if the unemployment
rate `u = 1 − N_i(Z)` is stationary for `π_i(ε′|ε)`, (9.24) holds for `(Z, Z)`. -/
theorem castaneda_within {p : Bool × Bool → Bool × Bool → ℝ} {pZ : Bool → Bool → ℝ} {z : Bool}
    {quu qeu u : ℝ} (hp : pZ z z ≠ 0) (huu : p (z, false) (z, false) = quu * pZ z z)
    (heu : p (z, true) (z, false) = qeu * pZ z z) (hstat : u * quu + (1 - u) * qeu = u) :
    ar_nextU p pZ u z z = u := by
  unfold ar_nextU
  rw [huu, heu, div_eq_iff hp]
  linear_combination pZ z z * hstat

/-- HM, p. 533: from good to bad times, if the unemployed stay unemployed,
`π_i((u, b)|(u, g)) = π(b|g)`, the employed rows sum to `π(b|g)` and
`N(g)π_i((e, b)|(e, g)) = N(b)π(b|g)`, then (9.24) holds for `(g, b)` with `u = 1 − N`. -/
theorem castaneda_gb {p : Bool × Bool → Bool × Bool → ℝ} {pZ : Bool → Bool → ℝ} {g b : Bool}
    {Ng Nb : ℝ} (hp : pZ g b ≠ 0) (hu : p (g, false) (b, false) = pZ g b)
    (hrow : p (g, true) (b, true) + p (g, true) (b, false) = pZ g b)
    (hN : Ng * p (g, true) (b, true) = Nb * pZ g b) :
    ar_nextU p pZ (1 - Ng) g b = 1 - Nb := by
  unfold ar_nextU
  rw [hu, div_eq_iff hp]
  linear_combination Ng * hrow - hN

/-- HM, p. 533: from bad to good times, if the employed stay employed,
`π_i((u, g)|(e, b)) = 0`, and `(1 − N(g))π(g|b) = π_i((u, g)|(u, b))(1 − N(b))`, then (9.24)
holds for `(b, g)` with `u = 1 − N`. -/
theorem castaneda_bg {p : Bool × Bool → Bool × Bool → ℝ} {pZ : Bool → Bool → ℝ} {g b : Bool}
    {Ng Nb : ℝ} (hp : pZ b g ≠ 0) (he : p (b, true) (g, false) = 0)
    (hN : (1 - Ng) * pZ b g = p (b, false) (g, false) * (1 - Nb)) :
    ar_nextU p pZ (1 - Nb) b g = 1 - Ng := by
  unfold ar_nextU
  rw [he, div_eq_iff hp]
  linear_combination -hN

/-- HM, pp. 529 and 532–533: under the four calibration conditions (within-regime ergodic
employment in both regimes, the good-to-bad and the bad-to-good conditions), the number of
employed agents of a type is `N_t = N(Z_t)` along every technology path started at
`N(Z_0)`: it does not depend on the history of `Z` (`true` = good times). -/
theorem castaneda_employment_constant {p : Bool × Bool → Bool × Bool → ℝ}
    {pZ : Bool → Bool → ℝ} {N : Bool → ℝ}
    (hres : ∀ z z', ar_nextU p pZ (1 - N z) z z' = 1 - N z') (zs : ℕ → Bool) {Nt : ℕ → ℝ}
    (h0 : Nt 0 = N (zs 0))
    (hN : ∀ t, 1 - Nt (t + 1) = ar_nextU p pZ (1 - Nt t) (zs t) (zs (t + 1))) :
    ∀ t, Nt t = N (zs t) := by
  intro t
  have := eq_9_24_path (uZ := fun z => 1 - N z) hres zs (U := fun t => 1 - Nt t)
    (by simp [h0]) hN t
  simp only [sub_right_inj] at this
  exact this

/-- HM, p. 532: `π_i((u, Z^g)|(u, Z^g)) = 0.4π(Z^g|Z^g)` with `π(Z^g|Z^g) = 0.9722` makes the
conditional probability of staying unemployed `0.4`, so unemployment lasts `5/3` six-week
periods, 10 weeks; booms and recessions last `1/0.0278` periods, about 4.5 years. -/
theorem p532_duration : (0.4 : ℝ) * 0.9722 / 0.9722 = 0.4 ∧ (1 : ℝ) / (1 - 0.4) * 6 = 10 ∧
    (4.49 : ℝ) < 1 / 0.0278 / 8 ∧ (1 : ℝ) / 0.0278 / 8 < 4.5 := by
  norm_num

/-- HM, p. 533, printed: the first row `(0.9033, 0.09067)` of `π₁(ε′|ε)` sums to `0.99397`;
the stated ergodic employment `0.8612` follows from `p_eu = 0.0967`, `p_ue = 0.6`
(`0.6/0.6967 ∈ (0.8612, 0.8613)`), while `p_eu = 0.09067` would give more than `0.868`. -/
theorem p533_pi1_printed : (0.9033 : ℝ) + 0.09067 = 0.99397 ∧ (0.9033 : ℝ) + 0.0967 = 1 ∧
    (0.8612 : ℝ) < 0.6 / (0.6 + 0.0967) ∧ (0.6 : ℝ) / (0.6 + 0.0967) < 0.8613 ∧
    (0.868 : ℝ) < 0.6 / (0.6 + 0.09067) := by
  norm_num

/-- HM, (9.46), p. 531: rows 1 and 3–5 of the five-year earnings transition matrix sum to one,
row 2 to `0.99` (rounding in the data). -/
theorem eq_9_46_row_sums : (0.58 : ℝ) + 0.28 + 0.09 + 0.03 + 0.02 = 1 ∧
    (0.22 : ℝ) + 0.44 + 0.22 + 0.08 + 0.03 = 0.99 ∧ (0.10 : ℝ) + 0.15 + 0.43 + 0.23 + 0.09 = 1 ∧
    (0.06 : ℝ) + 0.09 + 0.18 + 0.46 + 0.21 = 1 ∧ (0.06 : ℝ) + 0.02 + 0.06 + 0.21 + 0.65 = 1 := by
  norm_num

/-- HM, p. 534, printed: with `r` net of depreciation as in (9.43), the representative-agent
steady state is `β(1 + r) = 1`; the printed `1/β = 1 + r − δ` is compatible with it only if
`δ = 0`. -/
theorem p534_euler_printed {β r δ : ℝ} (hβ : β ≠ 0) (heuler : β * (1 + r) = 1)
    (hprinted : 1 / β = 1 + r - δ) : δ = 0 := by
  have : 1 + r = 1 / β := by field_simp; linarith
  linarith

end HM.DistributionDynamics
