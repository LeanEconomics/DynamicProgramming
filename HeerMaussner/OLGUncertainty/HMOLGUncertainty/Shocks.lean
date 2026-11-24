/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferenceEquations.Discretization
import HMDifferenceEquations.MarkovChains
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Idiosyncratic and aggregate shocks

Heer and Maußner (HM), §11.2.1, (11.24)–(11.25), pp. 640–641; §11.3.3, p. 690 with footnote 71;
§11.3.4, (11.55)–(11.59), pp. 695–698 and p. 711; Appendix A.13, p. 720.

* **The log-normal earnings process** (p. 640): if `ln θ₁ ~ N(m, v)` and
  `ln θ′ = ρ ln θ + ξ` with `ξ ~ N(0, σ²_ξ)` independent of `ln θ`, every `ln θ_s` is normal
  (`p640_lognormal_preserved`).
* **The grid** (p. 641): its end points `±0.7576` are `±σ_ξ/√(1 − ρ²)` with `ρ = 0.96`,
  `σ²_ξ = 0.045` (`p641_grid_halfwidth`), not `±mσ_{y¹} = ±0.38` as stated (correction).
* **Tauchen symmetry and (11.25)**: a Tauchen chain on a grid symmetric about zero with a
  symmetric distribution function is centro-symmetric, `P(i, j) = P(n − 1 − i, n − 1 − j)`
  (`tauchen_centrosymmetric`); the standard normal distribution function is symmetric
  (`stdNormalCdf_neg`), so the book's Tauchen matrices are centro-symmetric
  (`hmTauchen_centrosymmetric`). In particular the middle row of a five-state Tauchen matrix
  has equal first and last entries, so the printed row 3 of (11.25), `0.0037, …, 0.0033`, is
  not a Tauchen matrix for any parameters (`eq_11_25_printed_not_tauchen`, correction).
* **Appendix A.13**: a sum of independent Gaussian innovations is Gaussian with the sum of the
  variances (`gaussian_weighted_sum`); point sampling a quarterly AR(1) every four quarters
  gives `z_{T+1} = ρ_q⁴z_T + ε_T` with `ε_T = ρ_q³ε₁ + ρ_q²ε₂ + ρ_qε₃ + ε₄`
  (`appendix_13_sampling`), `ε_T ~ N(0, (1 + ρ_q² + ρ_q⁴ + ρ_q⁶)σ_q²)` (`appendix_13_law`), with
  the printed values `ρ = 0.814`, `σ = 0.0142` and, for government spending, `0.573`, `0.0266`
  (`appendix_13_values`). The intermediate line `var(ε^q(1 + ρ + ρ² + ρ³))` is not the variance
  (`appendix_13_intermediate_line_wrong`), and the quarterly persistence on p. 690 is `0.95`,
  not `0.96` (`p690_quarterly_rho`) (corrections).
* **Footnote 71**: `1.00754^{1/4} − 1 ≈ 0.1880%`, below `n/4 = 0.1885%` (Bernoulli,
  `fn71_quarterly_growth`).
* **The two-state chains (11.58)–(11.59)**: stationary `(1/2, 1/2)`, mean technology one, the
  expected duration of a boom or recession `1/(1 − 2/3) = 3` years, a cycle of six years
  (`eq_11_58_stationary`, `eq_11_58_mean`, `markov_expected_duration`, `eq_11_58_cycle`); the
  productivity chain keeps half of every cohort in each state when newborns are split equally
  (`eq_11_59_halves`), and `e₁θ₁ȳ¹ = 0.247` (`p711_lowest_productivity`).
-/

namespace HM.OLGUncertainty

open Finset ProbabilityTheory MeasureTheory
open scoped NNReal

/-! ### The standard normal distribution function is symmetric -/

/-- `Φ(−t) = 1 − Φ(t)` for the standard normal distribution function. -/
theorem stdNormalCdf_neg (t : ℝ) :
    HM.DifferenceEquations.stdNormalCdf (-t) = 1 - HM.DifferenceEquations.stdNormalCdf t := by
  have hna := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  unfold HM.DifferenceEquations.stdNormalCdf
  rw [cdf_eq_real, cdf_eq_real]
  have h1 : (gaussianReal 0 1).real (Set.Iic (-t)) = (gaussianReal 0 1).real (Set.Ici t) := by
    conv_lhs => rw [show gaussianReal (0 : ℝ) 1 = (gaussianReal 0 1).map (fun x => -x) by
      rw [gaussianReal_map_neg, neg_zero]]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x; simp
  have h2 : (gaussianReal 0 1).real (Set.Iio t) = (gaussianReal 0 1).real (Set.Iic t) :=
    measureReal_congr Iio_ae_eq_Iic
  rw [h1, ← h2, ← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]

/-! ### Tauchen matrices on symmetric grids -/

/-- A Tauchen chain on a grid symmetric about zero (`x_{n−1−j} = −x_j`) with a symmetric
distribution function (`F(−t) = 1 − F(t)`) is centro-symmetric:
`P(n − 1 − i, n − 1 − j) = P(i, j)`. -/
theorem tauchen_centrosymmetric (m : SargentStachurski.MarkovDynamics.Tauchen)
    (hF : ∀ t, m.F (-t) = 1 - m.F t) (hx : ∀ j, j ≤ m.n - 1 → m.x (m.n - 1 - j) = -m.x j)
    {i j : ℕ} (hi : i ≤ m.n - 1) (hj : j ≤ m.n - 1) :
    m.Pnat (m.n - 1 - i) (m.n - 1 - j) = m.Pnat i j := by
  have h2 := m.two_le_n
  have hxi := hx i hi
  by_cases hj0 : j = 0
  · subst hj0
    have h0 := hx 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at h0
    rw [Nat.sub_zero, m.Pnat_last, m.Pnat_zero, h0, hxi,
      show -m.x 0 - m.ρ * -m.x i - m.s / 2 = -(m.x 0 - m.ρ * m.x i + m.s / 2) by ring, hF]
    ring
  by_cases hjn : j = m.n - 1
  · subst hjn
    rw [Nat.sub_self, m.Pnat_zero, m.Pnat_last]
    have h0 : m.x 0 = -m.x (m.n - 1) := by
      have := hx (m.n - 1) le_rfl
      rw [Nat.sub_self] at this
      exact this
    rw [h0, hxi, show -m.x (m.n - 1) - m.ρ * -m.x i + m.s / 2
      = -(m.x (m.n - 1) - m.ρ * m.x i - m.s / 2) by ring, hF]
  · have hj0' : m.n - 1 - j ≠ 0 := by omega
    have hjn' : m.n - 1 - j ≠ m.n - 1 := by omega
    rw [m.Pnat_mid _ _ hj0' hjn', m.Pnat_mid _ _ hj0 hjn, hx j hj, hxi,
      show -m.x j - m.ρ * -m.x i + m.s / 2 = -(m.x j - m.ρ * m.x i - m.s / 2) by ring,
      show -m.x j - m.ρ * -m.x i - m.s / 2 = -(m.x j - m.ρ * m.x i + m.s / 2) by ring, hF, hF]
    ring

/-- HM, Algorithm 16.4.1 as used for (11.25): the book's Tauchen matrices are centro-symmetric,
`P(n − 1 − i, n − 1 − j) = P(i, j)`. -/
theorem hmTauchen_centrosymmetric {ρ σ lam : ℝ} {n : ℕ} {hn : 2 ≤ n} {hρ : |ρ| < 1}
    {hσ : 0 < σ} {hlam : 0 < lam} {i j : ℕ} (hi : i ≤ n - 1) (hj : j ≤ n - 1) :
    (HM.DifferenceEquations.hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat (n - 1 - i) (n - 1 - j)
      = (HM.DifferenceEquations.hmTauchen ρ σ lam n hn hρ hσ hlam).Pnat i j := by
  have hgrid := (HM.DifferenceEquations.algorithm_16_4_1_grid (ρ := ρ) (σ := σ) (lam := lam)
    (n := n) (hn := hn) (hρ := hρ) (hσ := hσ) (hlam := hlam)).2.2
  refine tauchen_centrosymmetric _ (fun t => ?_) (fun j hj => ?_) hi hj
  · simp only [HM.DifferenceEquations.hmTauchen, neg_div]
    exact stdNormalCdf_neg _
  · have hnn : (HM.DifferenceEquations.hmTauchen ρ σ lam n hn hρ hσ hlam).n = n := rfl
    rw [hnn] at hj ⊢
    have := hgrid j hj
    linarith

/-- **HM, (11.25), p. 641 (correction).** In any five-state Tauchen matrix of Algorithm 16.4.1
the middle row has equal first and last entries; the printed row 3 `(0.0037, 0.1823, 0.6281,
0.1823, 0.0033)` is therefore not a Tauchen matrix (the computed entry is `0.0037` on both
sides). -/
theorem eq_11_25_printed_not_tauchen {ρ σ lam : ℝ} {hn : 2 ≤ 5} {hρ : |ρ| < 1} {hσ : 0 < σ}
    {hlam : 0 < lam} :
    ¬ ((HM.DifferenceEquations.hmTauchen ρ σ lam 5 hn hρ hσ hlam).Pnat 2 0 = 0.0037 ∧
      (HM.DifferenceEquations.hmTauchen ρ σ lam 5 hn hρ hσ hlam).Pnat 2 4 = 0.0033) := by
  rintro ⟨h1, h2⟩
  have := hmTauchen_centrosymmetric (ρ := ρ) (σ := σ) (lam := lam) (n := 5) (hn := hn) (hρ := hρ)
    (hσ := hσ) (hlam := hlam) (i := 2) (j := 0) (by norm_num) (by norm_num)
  norm_num at this
  rw [this, h1] at h2
  norm_num at h2

/-- **HM, p. 641 (correction).** The printed grid end points `±0.7576` equal
`±σ_ξ/√(1 − ρ²)` for Huggett's `ρ = 0.96`, `σ²_ξ = 0.045` (the unconditional standard deviation
of (11.24), (16.16)); they are not `±mσ_{y¹} = ±0.38` with `m = 1` as stated. -/
theorem p641_grid_halfwidth :
    0.7575 < HM.DifferenceEquations.sigmaY 0.96 (Real.sqrt 0.045) ∧
      HM.DifferenceEquations.sigmaY 0.96 (Real.sqrt 0.045) < 0.7577 ∧
      HM.DifferenceEquations.sigmaY 0.96 (Real.sqrt 0.045) ≠ 1 * 0.38 := by
  have h : HM.DifferenceEquations.sigmaY 0.96 (Real.sqrt 0.045) = Real.sqrt (0.045 / 0.0784) := by
    unfold HM.DifferenceEquations.sigmaY
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 0.0784)]
    norm_num
  rw [h]
  have h1 : 0.7575 < Real.sqrt (0.045 / 0.0784) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (0.045 / 0.0784) < 0.7577 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨h1, h2, ?_⟩
  intro h3
  linarith

/-! ### Gaussian sums: the log-normal process and Appendix A.13 -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **HM, p. 640: "the log efficiency of subsequent agents will continue to be normally
distributed".** If `ln θ₀ ~ N(m, v)`, `ln θ_{k+1} = ρ ln θ_k + ξ_k` with `ξ_k ~ N(0, s)` and
`ξ_k` independent of `ln θ_k`, then every `ln θ_k` is normal, with mean `ρ^k m`. -/
theorem p640_lognormal_preserved [IsProbabilityMeasure P] {X ξ : ℕ → Ω → ℝ} {ρ m : ℝ}
    {v s : ℝ≥0} (h0 : HasLaw (X 0) (gaussianReal m v) P)
    (hξ : ∀ k, HasLaw (ξ k) (gaussianReal 0 s) P) (hind : ∀ k, IndepFun (X k) (ξ k) P)
    (hX : ∀ k, X (k + 1) = fun ω => ρ * X k ω + ξ k ω) (k : ℕ) :
    ∃ w : ℝ≥0, HasLaw (X k) (gaussianReal (ρ ^ k * m) w) P := by
  induction k with
  | zero => exact ⟨v, by simpa using h0⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have hρX := gaussianReal_const_mul hw ρ
    have hI : IndepFun (fun ω => ρ * X k ω) (ξ k) P :=
      (hind k).comp (measurable_const_mul ρ) measurable_id
    refine ⟨NNReal.mk (ρ ^ 2) (sq_nonneg ρ) * w + s, ?_⟩
    rw [hX k]
    refine ⟨hρX.aemeasurable.add (hξ k).aemeasurable, ?_⟩
    have := gaussianReal_add_gaussianReal_of_indepFun hI hρX (hξ k)
    rw [add_zero] at this
    convert this using 2
    ring

/-- **HM, A.13, p. 720.** If the innovations `ε_j` are independent with `ε_j ~ N(0, v)`, then
`Σ_{j<k} c_jε_j ~ N(0, Σ_{j<k} c_j²v)`. -/
theorem gaussian_weighted_sum [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hind : iIndepFun ε P)
    (hmeas : ∀ j, Measurable (ε j)) {v : ℝ≥0} (hlaw : ∀ j, HasLaw (ε j) (gaussianReal 0 v) P)
    (c : ℕ → ℝ) (k : ℕ) :
    HasLaw (∑ j ∈ range k, fun ω => c j * ε j ω)
      (gaussianReal 0 (∑ j ∈ range k, (NNReal.mk (c j ^ 2) (sq_nonneg (c j)) * v))) P := by
  have hind' : iIndepFun (fun j ω => c j * ε j ω) P :=
    hind.comp (fun j x => c j * x) (fun j => measurable_const_mul (c j))
  have hmeas' : ∀ j, Measurable (fun ω => c j * ε j ω) := fun j => (hmeas j).const_mul (c j)
  induction k with
  | zero =>
    simp only [range_zero, sum_empty]
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_zero_var]
    exact Measure.map_const _ _ |>.trans (by simp; rfl)
  | succ k ih =>
    have hX := gaussianReal_const_mul (hlaw k) (c k)
    have hI := hind'.indepFun_finsetSum_of_notMem hmeas' (s := range k) (i := k) (by simp)
    rw [sum_range_succ, sum_range_succ]
    refine ⟨(ih.aemeasurable.add hX.aemeasurable), ?_⟩
    have hX' : HasLaw (fun ω => c k * ε k ω)
        (gaussianReal 0 (NNReal.mk (c k ^ 2) (sq_nonneg (c k)) * v)) P := by simpa using hX
    exact gaussianReal_add_gaussianReal_of_indepFun hI ih hX' |>.trans (by rw [add_zero])

/-- **HM, A.13, p. 720: point sampling.** Iterating `z_{t+1} = ρ_qz_t + ε_{t+1}` four times,
`z_{t+4} = ρ_q⁴z_t + ρ_q³ε_{t+1} + ρ_q²ε_{t+2} + ρ_qε_{t+3} + ε_{t+4}`: the annual process has
`ρ = ρ_q⁴` and innovation `ε_T = Σ_{j<4} ρ_q^{3−j}ε_{t+1+j}`. -/
theorem appendix_13_sampling {ρq : ℝ} {z ε : ℕ → ℝ} (hz : ∀ t, z (t + 1) = ρq * z t + ε (t + 1))
    (t : ℕ) :
    z (t + 4) = ρq ^ 4 * z t + ∑ j ∈ range 4, ρq ^ (3 - j) * ε (t + 1 + j) := by
  simp only [sum_range_succ, sum_range_zero]
  rw [show t + 4 = t + 3 + 1 by ring, hz, show t + 3 = t + 2 + 1 by ring, hz,
    show t + 2 = t + 1 + 1 by ring, hz, hz]
  norm_num
  ring

/-- **HM, A.13, p. 720: the annual innovation.** With independent `N(0, σ_q²)` quarterly
innovations, `ε_T = Σ_{j<4} ρ_q^{3−j}ε_j ~ N(0, (1 + ρ_q² + ρ_q⁴ + ρ_q⁶)σ_q²)`. -/
theorem appendix_13_law [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hind : iIndepFun ε P)
    (hmeas : ∀ j, Measurable (ε j)) {v : ℝ≥0} (hlaw : ∀ j, HasLaw (ε j) (gaussianReal 0 v) P)
    (ρq : ℝ) :
    ∃ w : ℝ≥0, (w : ℝ) = (1 + ρq ^ 2 + ρq ^ 4 + ρq ^ 6) * v ∧
      HasLaw (∑ j ∈ range 4, fun ω => ρq ^ (3 - j) * ε j ω) (gaussianReal 0 w) P := by
  refine ⟨_, ?_, gaussian_weighted_sum hind hmeas hlaw (fun j => ρq ^ (3 - j)) 4⟩
  simp only [sum_range_succ, sum_range_zero, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
  norm_num
  ring

/-- HM, A.13 and p. 690: for `(ρ_q, σ_q) = (0.95, 0.00763)`, `ρ = 0.95⁴ = 0.8145…` (printed
`0.814` and `0.815`) and `σ = √(1 + ρ_q² + ρ_q⁴ + ρ_q⁶)·σ_q ∈ (0.01417, 0.01418)` (printed
`0.0142`); for government spending `(0.87, 0.016)`: `0.87⁴ = 0.5729…` (`0.573`) and
`σ_G ∈ (0.02659, 0.0266)` (`0.0266`). -/
theorem appendix_13_values :
    (0.95 : ℝ) ^ 4 = 0.81450625 ∧
      0.01417 < Real.sqrt (1 + 0.95 ^ 2 + 0.95 ^ 4 + 0.95 ^ 6) * 0.00763 ∧
      Real.sqrt (1 + 0.95 ^ 2 + 0.95 ^ 4 + 0.95 ^ 6) * 0.00763 < 0.01418 ∧
      (0.87 : ℝ) ^ 4 = 0.57289761 ∧
      0.02659 < Real.sqrt (1 + 0.87 ^ 2 + 0.87 ^ 4 + 0.87 ^ 6) * 0.016 ∧
      Real.sqrt (1 + 0.87 ^ 2 + 0.87 ^ 4 + 0.87 ^ 6) * 0.016 < 0.0266 := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [← div_lt_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  · rw [← lt_div_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [← div_lt_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  · rw [← lt_div_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num

/-- HM, A.13, p. 720 (correction): the intermediate line `var(ε^q(1 + ρ_q + ρ_q² + ρ_q³))` is
not the variance of `ε_T`: `(1 + ρ + ρ² + ρ³)² ≠ 1 + ρ² + ρ⁴ + ρ⁶` at `ρ = 0.95` (the final
formula is right). -/
theorem appendix_13_intermediate_line_wrong :
    ((1 : ℝ) + 0.95 + 0.95 ^ 2 + 0.95 ^ 3) ^ 2 ≠ 1 + 0.95 ^ 2 + 0.95 ^ 4 + 0.95 ^ 6 := by
  norm_num

/-- HM, p. 690 (correction): the quarterly persistence is `0.95` (as in Example 11.3.1 and
A.13): `0.95⁴ = 0.8145`, while the printed `ρ_Z = 0.96` would give `0.96⁴ = 0.8493`, not the
printed annual `0.815`. -/
theorem p690_quarterly_rho : (0.96 : ℝ) ^ 4 = 0.84934656 ∧ (0.84934656 : ℝ) - 0.815 > 0.03 ∧
    |(0.95 : ℝ) ^ 4 - 0.815| < 0.001 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

/-- HM, footnote 71, p. 690: the quarterly population growth rate `1.00754^{1/4} − 1` lies in
`(0.1879%, 0.1880%)` (printed `0.1880%`), below the linear approximation `0.754%/4 = 0.1885%`
used in the text (Bernoulli's inequality). -/
theorem fn71_quarterly_growth :
    0.001879 < (1.00754 : ℝ) ^ ((1 : ℝ) / 4) - 1 ∧ (1.00754 : ℝ) ^ ((1 : ℝ) / 4) - 1 < 0.00188 ∧
      (1.00754 : ℝ) ^ ((1 : ℝ) / 4) - 1 ≤ 0.00754 / 4 := by
  set x := (1.00754 : ℝ) ^ ((1 : ℝ) / 4) with hxdef
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
  have hx4 : x ^ 4 = 1.00754 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlow : (1.001879 : ℝ) < x := by
    by_contra h
    push Not at h
    have : x ^ 4 ≤ 1.001879 ^ 4 := pow_le_pow_left₀ hx0 h 4
    rw [hx4] at this
    norm_num at this
  have hup : x < 1.00188 := by
    by_contra h
    push Not at h
    have : (1.00188 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    rw [hx4] at this
    norm_num at this
  refine ⟨by linarith, by linarith, ?_⟩
  have := rpow_one_add_le_one_add_mul_self (s := 0.00754) (by norm_num)
    (p := 1 / 4) (by norm_num) (by norm_num)
  rw [hxdef]
  norm_num at this ⊢
  linarith

/-! ### The two-state chains (11.57)–(11.59) -/

/-- HM, (11.58), p. 697: the symmetric technology chain `[2/3, 1/3; 1/3, 2/3]` has stationary
distribution `(1/2, 1/2)` (Chapter 16's `twoState_stationary`). -/
theorem eq_11_58_stationary :
    Matrix.vecMul ![(1 : ℝ) / 2, 1 / 2] (HM.DifferenceEquations.twoState (1 / 3) (1 / 3))
      = ![1 / 2, 1 / 2] := by
  have := HM.DifferenceEquations.twoState_stationary (a := (1 : ℝ) / 3) (b := 1 / 3) (by norm_num)
  norm_num at this ⊢
  exact this

/-- HM, p. 697: "the mean `Z̄` is equal to one" for `(Z_b, Z_g) = (0.98, 1.02)` under the
stationary distribution `(1/2, 1/2)`. -/
theorem eq_11_58_mean : (1 / 2 : ℝ) * 0.98 + 1 / 2 * 1.02 = 1 := by norm_num

/-- The expected duration of a spell of a state that persists with probability `p ∈ [0, 1)`:
`Σ_{k≥0} (k + 1)p^k(1 − p) = 1/(1 − p)`. -/
theorem markov_expected_duration {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * p ^ k * (1 - p)) (1 / (1 - p)) := by
  have hn : ‖p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hp0]; exact hp1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_geometric_of_lt_one hp0 hp1
  have h3 := (h1.add h2).mul_right (1 - p)
  have hne : (1 - p) ≠ 0 := by linarith
  convert h3 using 1
  · funext k; ring
  · field_simp; ring

/-- **HM, p. 697: "the average duration of one cycle is equal to 6 years"** under (11.58): each
state lasts `1/(1 − 2/3) = 3` years on average, a boom and a recession six. -/
theorem eq_11_58_cycle :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * (2 / 3) ^ k * (1 - 2 / 3)) 3 ∧ (3 : ℝ) + 3 = 6 := by
  refine ⟨?_, by norm_num⟩
  have := markov_expected_duration (p := 2 / 3) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

/-- **HM, (11.59), p. 698, and p. 708.** For the productivity chain `[0.98, 0.02; 0.02, 0.98]`,
if newborns are split equally between `θ₁` and `θ₂`, every cohort is split equally at every age
(the shares are stationary), as the text's distribution approach guarantees. -/
theorem eq_11_59_halves (s : ℕ) :
    Matrix.vecMul ![(1 : ℝ) / 2, 1 / 2] (HM.DifferenceEquations.twoState 0.02 0.02 ^ s)
      = ![1 / 2, 1 / 2] := by
  have h := HM.DifferenceEquations.twoState_stationary (a := (0.02 : ℝ)) (b := 0.02) (by norm_num)
  have h' : Matrix.vecMul ![(1 : ℝ) / 2, 1 / 2] (HM.DifferenceEquations.twoState 0.02 0.02)
      = ![1 / 2, 1 / 2] := by
    norm_num at h ⊢; exact h
  exact HM.DifferenceEquations.vecMul_pow_of_stationary _ _ h' s

/-- HM, pp. 697–698 and p. 711: the permanent and idiosyncratic components average one,
`(0.57 + 1.43)/2 = (0.727 + 1.273)/2 = 1`, and the least productive newborn has
`e₁θ₁ȳ¹ = 0.727 · 0.57 · 0.596 ≈ 0.247`. -/
theorem p711_lowest_productivity :
    ((0.57 : ℝ) + 1.43) / 2 = 1 ∧ ((0.727 : ℝ) + 1.273) / 2 = 1 ∧
      |(0.727 : ℝ) * 0.57 * 0.596 - 0.247| < 0.0001 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

end HM.OLGUncertainty
