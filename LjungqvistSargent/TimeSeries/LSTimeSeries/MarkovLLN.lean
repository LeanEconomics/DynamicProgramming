/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.Ergodicity
import ErgodicTheory.StationaryMarkov

/-!
# Laws of large numbers for Markov chains

Ljungqvist and Sargent (LS), §2.2.7 and §2.3, pp. 36–38 and 41–42.

The finite chain `(P, ψ)` is turned into a Markov kernel `lln_kernel P` and a measure
`lln_measure ψ` on the (discrete) state space, so that the path-space machinery of Miao's
Chapter 4 (`Miao.ErgodicTheory`: the path measure `P_ψ` on `S^ℕ`, the shift, Birkhoff's theorem)
applies.

* The bridge: `lln_isMarkovKernel`, `lln_isProbabilityMeasure`, `lln_isInvariant` (a stationary
  distribution of `P` is an invariant measure of the kernel), `lln_integral`, `lln_ae_pos`, and
  `lln_isErgodicMeasure`: an ergodic chain in the sense of Definition 2.2.3 has an ergodic
  invariant measure (invariant sets have probability zero or one), hence is an extreme point of
  the invariant distributions (`lln_extreme`).
* **Theorem 2.2.3** in corrected form (`theorem_2_2_3`): for a stationary chain,
  `(1/T) Σ_{t<T} y_t` converges with probability one to `E[y₀ | 𝓘]`, the conditional expectation
  given the shift-invariant σ-algebra.
* **Theorem 2.2.5** (`theorem_2_2_5`): for a stationary and ergodic chain, from every state of
  positive probability, `(1/T) Σ_{t=1}^T y_t → E[y₀] = Σᵢ ψᵢȳᵢ` with probability one.
* The example of p. 36 (`lln_identity_paths`): for `P = I` the chain stays where it starts, so the
  sample average converges to `10` from state 1 and to `0` from state 2.
* **Theorem 2.3.1** (`theorem_2_3_1`): the law of large numbers for a stationary ergodic Markov
  process on a general state space, for integrable `y`.

**Corrections.**
* Theorem 2.2.3 (p. 36) names the limit `E[y∞ | x₀]`, "the expectation of `y_s` for `s` very
  large, conditional on the initial state". For a periodic chain this does not exist: for the swap
  chain and `ȳ = (1, 0)`, `E[y_s | x₀ = e₁] = (Pˢȳ)₁` alternates between `1` and `0`
  (`lln_swap_not_tendsto`), although the sample average converges. The correct limit is the
  conditional expectation of `y₀` given the invariant σ-algebra (`theorem_2_2_3`).
* Theorem 2.3.1: ergodicity is taken in the sense of invariant sets (Miao's Definition 3.3.5,
  `IsErgodicMeasure`); for finite chains this follows from the book's Definition 2.2.3
  (`lln_isErgodicMeasure`). The limit holds almost surely for the stationary path measure.
-/

namespace LS.TimeSeries

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open SargentStachurski.MarkovDynamics

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-! ### The kernel and the measures of a finite chain -/

/-- The measure `Σⱼ ψⱼ δⱼ` of a vector `ψ` (a distribution when `ψ` is one). -/
noncomputable def lln_measure (ψ : S → ℝ) : Measure S :=
  ∑ j, ENNReal.ofReal (ψ j) • Measure.dirac j

/-- The Markov kernel `i ↦ Σⱼ P_ij δⱼ` of the transition matrix `P`. -/
noncomputable def lln_kernel (P : Matrix S S ℝ) : Kernel S S where
  toFun i := lln_measure (P i)
  measurable' := Measurable.of_discrete

omit [DecidableEq S] in
theorem lln_measure_singleton (ψ : S → ℝ) (j : S) :
    lln_measure ψ {j} = ENNReal.ofReal (ψ j) := by
  classical
  simp only [lln_measure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton j)]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Set.indicator, hb]
  · simp

omit [DecidableEq S] in
theorem lln_kernel_apply (P : Matrix S S ℝ) (i : S) : lln_kernel P i = lln_measure (P i) := rfl

omit [DecidableEq S] in
omit [DiscreteMeasurableSpace S] in
/-- A distribution gives a probability measure. -/
theorem lln_isProbabilityMeasure {ψ : S → ℝ} (hψ : IsDistribution ψ) :
    IsProbabilityMeasure (lln_measure ψ) := by
  constructor
  simp only [lln_measure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hψ.nonneg j, hψ.sum_eq_one, ENNReal.ofReal_one]

omit [DecidableEq S] in
/-- A stochastic matrix gives a Markov kernel. -/
theorem lln_isMarkovKernel {P : Matrix S S ℝ} (hP : IsMarkov P) : IsMarkovKernel (lln_kernel P) :=
  ⟨fun i => lln_isProbabilityMeasure ⟨hP.nonneg i, hP.rowsum i⟩⟩

omit [DecidableEq S] in
/-- Integrals against `lln_measure ψ` are the finite sums `Σᵢ ψᵢ f(i)`. -/
theorem lln_integral {ψ : S → ℝ} (hψ : IsDistribution ψ) (f : S → ℝ) :
    ∫ x, f x ∂lln_measure ψ = ∑ i, ψ i * f i := by
  have := lln_isProbabilityMeasure hψ
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, measureReal_def, lln_measure_singleton, ENNReal.toReal_ofReal (hψ.nonneg i)]

omit [DecidableEq S] in
/-- A property that holds almost surely under `lln_measure ψ` holds at every state of positive
probability. -/
theorem lln_ae_pos {ψ : S → ℝ} {p : S → Prop} (h : ∀ᵐ x ∂lln_measure ψ, p x) (i : S)
    (hi : 0 < ψ i) : p i := by
  by_contra hne
  rw [ae_iff] at h
  have hle : lln_measure ψ {i} ≤ lln_measure ψ {x | ¬ p x} :=
    measure_mono fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hne
  rw [h, lln_measure_singleton, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  exact absurd hle (not_le.2 hi)

omit [DecidableEq S] in
/-- A stationary distribution of `P` is an invariant measure of the kernel: `P ∘ₘ ψ = ψ`. -/
theorem lln_isInvariant {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ : S → ℝ}
    (hψ : chain_IsStationary P ψ) :
    Miao.ErgodicTheory.IsInvariant (lln_kernel P) (lln_measure ψ) := by
  unfold Miao.ErgodicTheory.IsInvariant
  rw [Measure.ext_iff_singleton]
  intro j
  rw [Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _), lintegral_fintype]
  simp only [lln_kernel_apply, lln_measure_singleton]
  have h : ∑ i, ENNReal.ofReal (P i j) * ENNReal.ofReal (ψ i) = ENNReal.ofReal ((ψ ᵥ* P) j) := by
    simp only [vecMul, dotProduct]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hψ.1.nonneg i) (hP.nonneg i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (hψ.1.nonneg i), mul_comm]
  rw [h, hψ.2]

omit [DecidableEq S] in
/-- An ergodic finite chain (Definition 2.2.3) has an ergodic invariant measure: every
`P`-invariant set has probability `0` or `1`. -/
theorem lln_isErgodicMeasure {P : Matrix S S ℝ} (hP : IsMarkov P) {ψ : S → ℝ}
    (hψ : chain_IsStationary P ψ) (herg : erg_IsErgodic P ψ) :
    Miao.ErgodicTheory.IsErgodicMeasure (lln_kernel P) (lln_measure ψ) := by
  classical
  classical
  intro A ⟨hAm, hA⟩
  have hprob := lln_isProbabilityMeasure hψ.1
  set A' : Finset S := Finset.univ.filter fun i => i ∈ A with hA'
  have hcl : ∀ i ∈ A', ∀ j ∉ A', P i j = 0 := by
    intro i hi j hj
    have hiA : i ∈ A := by simpa [hA'] using hi
    have hjA : j ∉ A := by simpa [hA'] using hj
    have := lln_isProbabilityMeasure (ψ := P i) ⟨hP.nonneg i, hP.rowsum i⟩
    have hc : lln_measure (P i) Aᶜ = 0 :=
      (prob_compl_eq_zero_iff hAm).2 (by simpa [lln_kernel_apply] using hA i hiA)
    have hle : lln_measure (P i) {j} ≤ lln_measure (P i) Aᶜ :=
      measure_mono fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hjA
    rw [hc, lln_measure_singleton, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact le_antisymm hle (hP.nonneg i j)
  have hinv := erg_indicator_invariant hP hψ A' hcl
  by_cases hex : ∃ i ∈ A, 0 < ψ i
  · obtain ⟨i, hiA, hi⟩ := hex
    right
    refine (prob_compl_eq_zero_iff hAm).1 ?_
    have hnull : ∀ j ∈ Aᶜ, ψ j ≤ 0 := by
      intro j hj
      by_contra hpos
      have := herg _ hinv i j hi (not_le.1 hpos)
      have hiA' : i ∈ A' := by simp [hA', hiA]
      have hjA' : j ∉ A' := by simpa [hA'] using hj
      simp [hiA', hjA'] at this
    rw [lln_measure]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ Aᶜ
    · rw [ENNReal.ofReal_eq_zero.2 (hnull j hj), zero_mul]
    · rw [Measure.dirac_apply' _ hAm.compl, Set.indicator_of_notMem hj, mul_zero]
  · left
    push Not at hex
    rw [lln_measure]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ A
    · rw [ENNReal.ofReal_eq_zero.2 (hex j hj), zero_mul]
    · rw [Measure.dirac_apply' _ hAm, Set.indicator_of_notMem hj, mul_zero]

omit [DecidableEq S] in
/-- An ergodic finite chain gives an extreme point of the invariant distributions of the kernel
(Miao, Theorem 4.3.1). -/
theorem lln_extreme {P : Matrix S S ℝ} (hP : IsMarkov P) [IsMarkovKernel (lln_kernel P)]
    {ψ : S → ℝ} (hψ : chain_IsStationary P ψ) (herg : erg_IsErgodic P ψ) :
    lln_measure ψ ∈ Set.extremePoints ENNReal
      (Miao.ErgodicTheory.invariantDistributions (lln_kernel P)) := by
  classical
  have := lln_isProbabilityMeasure hψ.1
  exact (Miao.ErgodicTheory.theorem_4_3_1 (lln_kernel P) (lln_isInvariant hP hψ)).1
    ((Miao.ErgodicTheory.theorem_4_3_1_iff_isErgodicMeasure (lln_kernel P)
      (lln_isInvariant hP hψ)).2 (lln_isErgodicMeasure hP hψ herg))

/-! ### Theorems 2.2.3 and 2.2.5 -/

omit [DecidableEq S] in
/-- **Theorem 2.2.3** (LS, p. 36), corrected: for a stationary chain `(P, ψ)`, with probability
one, `(1/T) Σ_{t<T} y_t` converges to `E[y₀ | 𝓘]`, the conditional expectation of `y₀ = ȳ'x₀`
given the σ-algebra `𝓘` of shift-invariant events of the path space. -/
theorem theorem_2_2_3 {P : Matrix S S ℝ} (hP : IsMarkov P) [IsMarkovKernel (lln_kernel P)]
    {ψ : S → ℝ} (hψ : chain_IsStationary P ψ) (y : S → ℝ) :
    ∀ᵐ ω ∂Miao.ErgodicTheory.pathMeasure (lln_kernel P) (lln_measure ψ),
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, y (ω t)) atTop
        (𝓝 ((Miao.ErgodicTheory.pathMeasure (lln_kernel P) (lln_measure ψ))[
          fun ω => y (ω 0) | MeasurableSpace.invariants (Miao.ErgodicTheory.shift 1)] ω)) := by
  have := lln_isProbabilityMeasure hψ.1
  have := Miao.ErgodicTheory.isProbabilityMeasure_pathMeasure (lln_kernel P) (lln_measure ψ)
  have hmp : MeasurePreserving (Miao.ErgodicTheory.shift (X := S) 1)
      (Miao.ErgodicTheory.pathMeasure (lln_kernel P) (lln_measure ψ))
      (Miao.ErgodicTheory.pathMeasure (lln_kernel P) (lln_measure ψ)) :=
    ⟨Miao.ErgodicTheory.measurable_shift 1, (lln_isInvariant hP hψ).map_shift 1⟩
  have hfm : Measurable fun ω : ℕ → S => y (ω 0) :=
    (Measurable.of_discrete (f := y)).comp (measurable_pi_apply 0)
  have hfi : Integrable (fun ω : ℕ → S => y (ω 0))
      (Miao.ErgodicTheory.pathMeasure (lln_kernel P) (lln_measure ψ)) := by
    obtain ⟨C, hC⟩ : ∃ C, ∀ i, |y i| ≤ C :=
      ⟨∑ i, |y i|, fun i => Finset.single_le_sum (f := fun i => |y i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)⟩
    exact Integrable.of_bound hfm.aestronglyMeasurable C
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  filter_upwards [Miao.ErgodicTheory.theorem_4_1_1 hmp hfm hfi] with ω hω
  refine hω.congr fun T => ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Miao.ErgodicTheory.iterate_shift_one, Miao.ErgodicTheory.shift_apply, add_zero]

omit [DecidableEq S] in
/-- **Theorem 2.2.5** (LS, p. 38): for a stationary and ergodic chain `(P, ψ)` and every initial
state `x₀ = eᵢ` of positive probability, `(1/T) Σ_{t=1}^T y_t → E[y₀] = Σⱼ ψⱼȳⱼ` with probability
one. -/
theorem theorem_2_2_5 {P : Matrix S S ℝ} (hP : IsMarkov P) [IsMarkovKernel (lln_kernel P)]
    {ψ : S → ℝ} (hψ : chain_IsStationary P ψ) (herg : erg_IsErgodic P ψ) (y : S → ℝ) (i : S)
    (hi : 0 < ψ i) :
    ∀ᵐ ω ∂Miao.ErgodicTheory.pathKernel (lln_kernel P) i,
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, y (ω (t + 1))) atTop
        (𝓝 (∑ j, ψ j * y j)) := by
  classical
  have := lln_isProbabilityMeasure hψ.1
  obtain ⟨C, hC⟩ : ∃ C, ∀ i, |y i| ≤ C :=
    ⟨∑ i, |y i|, fun i => Finset.single_le_sum (f := fun i => |y i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)⟩
  have h := Miao.ErgodicTheory.theorem_4_3_2 (lln_kernel P) (lln_isInvariant hP hψ)
    (lln_extreme hP hψ herg) (Measurable.of_discrete (f := y)) hC
  rw [lln_integral hψ.1] at h
  exact lln_ae_pos h i hi

/-- The example of p. 36: for `P = I` with `ȳ = [10 0]'`, starting from state 1 the sample
average converges to `10`, and starting from state 2 to `0`, with probability one. -/
theorem lln_identity_paths [IsMarkovKernel (lln_kernel (1 : Matrix (Fin 2) (Fin 2) ℝ))] :
    (∀ᵐ ω ∂Miao.ErgodicTheory.pathKernel (lln_kernel (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0,
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ![(10 : ℝ), 0] (ω (t + 1)))
        atTop (𝓝 10)) ∧
    (∀ᵐ ω ∂Miao.ErgodicTheory.pathKernel (lln_kernel (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1,
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ![(10 : ℝ), 0] (ω (t + 1)))
        atTop (𝓝 0)) := by
  have hP : IsMarkov (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨fun i j => by by_cases h : i = j <;> simp [one_apply, h],
      fun i => by fin_cases i <;> simp [one_apply]⟩
  constructor
  · have h := theorem_2_2_5 hP (erg_identity_stationary zero_le_one le_rfl)
      ((erg_identity_ergodic_iff zero_le_one le_rfl).2 (Or.inr rfl)) ![10, 0] 0 (by simp)
    simpa [Fin.sum_univ_two] using h
  · have h := theorem_2_2_5 hP (erg_identity_stationary le_rfl zero_le_one)
      ((erg_identity_ergodic_iff le_rfl zero_le_one).2 (Or.inl rfl)) ![10, 0] 1 (by simp)
    simpa [Fin.sum_univ_two] using h

/-- Correction to Theorem 2.2.3 (LS, p. 36): for the swap chain and `ȳ = [1 0]'`, the
conditional expectation `E[y_s | x₀ = e₁] = (Pˢȳ)₁` alternates between `1` and `0`, so the
printed limit `E[y∞ | x₀]` does not exist. -/
theorem lln_swap_not_tendsto :
    ¬ ∃ L, Tendsto (fun s : ℕ => (erg_swap ^ s *ᵥ ![(1 : ℝ), 0]) 0) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hsq : erg_swap ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [erg_swap, sq, mul_apply, Fin.sum_univ_two]
  have hev : ∀ n, (erg_swap ^ (2 * n) *ᵥ ![(1 : ℝ), 0]) 0 = 1 := fun n => by
    rw [pow_mul, hsq, one_pow, one_mulVec]; simp
  have hodd : ∀ n, (erg_swap ^ (2 * n + 1) *ᵥ ![(1 : ℝ), 0]) 0 = 0 := fun n => by
    rw [pow_succ, pow_mul, hsq, one_pow, Matrix.one_mul]
    simp [erg_swap, mulVec, dotProduct]
  have hm1 : StrictMono fun n : ℕ => 2 * n := fun a b h => by simp only; omega
  have hm2 : StrictMono fun n : ℕ => 2 * n + 1 := fun a b h => by simp only; omega
  have h1 : Tendsto (fun n : ℕ => (erg_swap ^ (2 * n) *ᵥ ![(1 : ℝ), 0]) 0) atTop (𝓝 L) :=
    hL.comp hm1.tendsto_atTop
  have h2 : Tendsto (fun n : ℕ => (erg_swap ^ (2 * n + 1) *ᵥ ![(1 : ℝ), 0]) 0) atTop (𝓝 L) :=
    hL.comp hm2.tendsto_atTop
  simp only [hev] at h1
  simp only [hodd] at h2
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h1
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) h2
  linarith

/-! ### Theorem 2.3.1 -/

/-- **Theorem 2.3.1** (LS, p. 42): let `(P, μ)` be a stationary and ergodic Markov process on a
measurable state space and `y` a measurable function with `E|y| < ∞`. Then
`(1/T) Σ_{t<T} y(s_t) → Ey = ∫ y dμ` with probability one under the stationary path measure. -/
theorem theorem_2_3_1 {X : Type*} [MeasurableSpace X] (P : Kernel X X) [IsMarkovKernel P]
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Miao.ErgodicTheory.IsInvariant P μ)
    (herg : Miao.ErgodicTheory.IsErgodicMeasure P μ) {f : X → ℝ} (hf : Measurable f)
    (hfi : Integrable f μ) :
    ∀ᵐ ω ∂Miao.ErgodicTheory.pathMeasure P μ,
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (ω t)) atTop
        (𝓝 (∫ x, f x ∂μ)) := by
  have := Miao.ErgodicTheory.isProbabilityMeasure_pathMeasure P μ
  have herg' := (Miao.ErgodicTheory.theorem_4_3_1_iff_isErgodicMeasure P hμ).2 herg
  have hmp : MeasurePreserving (Miao.ErgodicTheory.shift (X := X) 1)
      (Miao.ErgodicTheory.pathMeasure P μ) (Miao.ErgodicTheory.pathMeasure P μ) :=
    ⟨Miao.ErgodicTheory.measurable_shift 1, hμ.map_shift 1⟩
  have hFm : Measurable fun ω : ℕ → X => f (ω 0) := hf.comp (measurable_pi_apply 0)
  have hmap := Miao.ErgodicTheory.pathMeasure_map_zero P μ
  have hFi : Integrable (fun ω : ℕ → X => f (ω 0)) (Miao.ErgodicTheory.pathMeasure P μ) := by
    have := (integrable_map_measure (f := fun ω : ℕ → X => ω 0) (g := f)
      (by rw [hmap]; exact hf.aestronglyMeasurable) (measurable_pi_apply 0).aemeasurable).1
      (by rw [hmap]; exact hfi)
    exact this
  have hsm : AEStronglyMeasurable f
      (Measure.map (fun ω : ℕ → X => ω 0) (Miao.ErgodicTheory.pathMeasure P μ)) := by
    rw [hmap]; exact hf.aestronglyMeasurable
  have hE : ∫ ω, f (ω 0) ∂Miao.ErgodicTheory.pathMeasure P μ = ∫ x, f x ∂μ := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hsm, hmap]
  have h1 := Miao.ErgodicTheory.theorem_4_1_1_ergodic hmp herg' hFm hFi
  rw [hE] at h1
  filter_upwards [h1] with ω hω
  refine hω.congr fun T => ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Miao.ErgodicTheory.iterate_shift_one, Miao.ErgodicTheory.shift_apply, add_zero]

end LS.TimeSeries
