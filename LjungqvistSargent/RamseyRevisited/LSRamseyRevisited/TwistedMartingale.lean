/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import LSRamseyRevisited.AMSSRecursive

/-!
# The risk-adjusted martingale on the path space (LS §20.3.4, pp. 867–868)

Ljungqvist and Sargent (LS), §20.3.4. Equation (20.3.13) says that `V_x(xₜ, sₜ)` is a
martingale under the twisted transition probabilities `Π̌`. Under quasi-linear preferences
`V_x ≤ 0`, so by the martingale convergence theorem `V_x` converges almost surely (p. 868,
footnote 5). This module puts these statements on the path space `S^ℕ`.

* The path measure is the Ionescu-Tulcea measure `ProbabilityTheory.Kernel.trajMeasure μ₀ κ`. The
  kernel `κ n` gives the law of `sₙ₊₁` given the history `(s₀, …, sₙ)`. It may depend on the
  whole history, as the twisted kernel `Π̌` does, because `u_c` depends on `n(sᵗ)`.
* **The one-step identity is a martingale** (`tm_martingale`). Suppose a function
  `mₙ(s₀, …, sₙ)` of histories satisfies `mₙ(h) = ∫ mₙ₊₁(h, s) κₙ(h, ds)`. Then
  `Mₙ(ω) = mₙ(ω₀, …, ωₙ)` is a martingale for the natural filtration. For a kernel with finite
  weights `q` the identity is `mₙ(h) = ∑ₛ q(s|h)mₙ₊₁(h, s)` (`tm_integral_eq_sum`). This is
  the identity that `eq_20_3_13` gives along a plan.
* Kernels with given finite weights exist (`tmKernel`, `tm_isMarkov`, `tm_tmKernel_real`), so
  the hypotheses can be met, for instance by the twisted matrix `arTwist`.
* **Almost-sure convergence** (`tm_converges`). If the weights `q` satisfy (20.3.13) along the
  plan and `V_x ≤ 0`, as in the quasi-linear remark, then `V_x(xₜ, sₜ)` converges almost
  surely. The proof applies Doob's theorem, in the form `LS.OptimalTaxation.am_doob`, to
  `−V_x ≥ 0`.

The further claim that the limit is zero when `gₜ` is perpetually random is the AMSS `Ψ → 0`
argument, which is beyond the text and deferred (see the source map).
-/

namespace LS.RamseyRevisited

open MeasureTheory ProbabilityTheory Filter Topology

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The history `(s₀, …, sₙ, s)`: the history `h` up to date `n` extended by the state `s`. -/
def tmExt {n : ℕ} (h : Π _ : Finset.Iic n, S) (s : S) : Π _ : Finset.Iic (n + 1), S :=
  fun j => if hj : j.1 ≤ n then h ⟨j.1, Finset.mem_Iic.2 hj⟩ else s

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The restriction of a path to dates `≤ n + 1` is its restriction to dates `≤ n` extended by
`ωₙ₊₁`. -/
theorem tm_frestrictLe_succ (n : ℕ) (ω : ℕ → S) :
    Preorder.frestrictLe (π := fun _ => S) (n + 1) ω =
      tmExt (Preorder.frestrictLe (π := fun _ => S) n ω) (ω (n + 1)) := by
  funext j
  simp only [tmExt, Preorder.frestrictLe_apply]
  split_ifs with hj
  · rfl
  · have h1 : j.1 = n + 1 := by have := Finset.mem_Iic.1 j.2; omega
    rw [h1]

omit [Fintype S] in
/-- **The one-step identity is a martingale** (LS, (20.3.13), p. 867). If
`mₙ(h) = ∫ mₙ₊₁(h, s) κₙ(h, ds)` for every history `h`, the process
`Mₙ(ω) = mₙ(ω₀, …, ωₙ)` is a martingale for the natural filtration under the path measure
`trajMeasure μ₀ κ`. -/
theorem tm_martingale [Finite S] {κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, S) S}
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (m : (n : ℕ) → (Π _ : Finset.Iic n, S) → ℝ)
    (hm : ∀ n h, m n h = ∫ s, m (n + 1) (tmExt h s) ∂(κ n h)) :
    Martingale (fun n ω => m n (Preorder.frestrictLe (π := fun _ => S) n ω))
      Filtration.piLE (Kernel.trajMeasure (X := fun _ => S) μ₀ κ) := by
  have : Fintype S := Fintype.ofFinite S
  set μ := Kernel.trajMeasure (X := fun _ => S) μ₀ κ with hμ
  have hmm : ∀ n, Measurable (m n) := fun n => measurable_of_countable _
  have hfr : ∀ n, Measurable[Filtration.piLE (X := fun _ : ℕ => S) n]
      (Preorder.frestrictLe (π := fun _ => S) n) := by
    intro n
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact comap_measurable _
  have hadp : StronglyAdapted Filtration.piLE
      (fun n ω => m n (Preorder.frestrictLe (π := fun _ => S) n ω)) :=
    fun n => ((hmm n).comp (hfr n)).stronglyMeasurable
  have hint : ∀ n, Integrable (fun ω => m n (Preorder.frestrictLe (π := fun _ => S) n ω)) μ := by
    intro n
    refine Integrable.of_bound ((hmm n).comp
      (Preorder.measurable_frestrictLe n)).aestronglyMeasurable (∑ h, |m n h|)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun h => |m n h|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)
  refine martingale_nat hadp hint fun i => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le i) (hint (i + 1))
    (fun _ _ _ => (hint i).integrableOn) ?_ (hadp i).aestronglyMeasurable
  intro A hA _
  rw [Filtration.piLE_eq_comap_frestrictLe] at hA
  obtain ⟨T, hT, rfl⟩ := hA
  set Φ : (ℕ → S) → (Π _ : Finset.Iic i, S) × S :=
    fun ω => (Preorder.frestrictLe (π := fun _ => S) i ω, ω (i + 1)) with hΦ
  have hΦm : Measurable Φ := (Preorder.measurable_frestrictLe i).prodMk (measurable_pi_apply _)
  set F : (Π _ : Finset.Iic i, S) × S → ℝ := fun p => m (i + 1) (tmExt p.1 p.2) with hF
  have hFm : Measurable F := measurable_of_countable _
  have hpre : (Preorder.frestrictLe (π := fun _ => S) i ⁻¹' T : Set (ℕ → S)) =
      Φ ⁻¹' (T ×ˢ Set.univ) := by
    ext ω; simp [hΦ]
  have hM1 : (fun ω => m (i + 1) (Preorder.frestrictLe (π := fun _ => S) (i + 1) ω)) =
      fun ω => F (Φ ω) := by
    funext ω
    rw [tm_frestrictLe_succ]
  have hc := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => S) (μ₀ := μ₀) (κ := κ) (a := i)
  have hmap := Preorder.measurable_frestrictLe (X := fun _ : ℕ => S) i
  calc ∫ ω in Preorder.frestrictLe i ⁻¹' T, m i (Preorder.frestrictLe i ω) ∂μ
      = ∫ h in T, m i h ∂(μ.map (Preorder.frestrictLe (π := fun _ => S) i)) := by
        rw [setIntegral_map hT (hmm i).aestronglyMeasurable hmap.aemeasurable]
    _ = ∫ h in T, ∫ s, F (h, s) ∂(κ i h) ∂(μ.map (Preorder.frestrictLe (π := fun _ => S) i)) := by
        refine setIntegral_congr_fun hT fun h _ => ?_
        simp only [hF]
        exact hm i h
    _ = ∫ p in T ×ˢ Set.univ, F p ∂((μ.map (Preorder.frestrictLe (π := fun _ => S) i)) ⊗ₘ κ i) := by
        rw [Measure.setIntegral_compProd hT MeasurableSet.univ Integrable.of_finite.integrableOn]
        simp only [Measure.restrict_univ]
    _ = ∫ p in T ×ˢ Set.univ, F p ∂(μ.map Φ) := by rw [hμ, hc]
    _ = ∫ ω in Preorder.frestrictLe i ⁻¹' T,
          m (i + 1) (Preorder.frestrictLe (π := fun _ => S) (i + 1) ω) ∂μ := by
        rw [setIntegral_map (hT.prod MeasurableSet.univ) hFm.aestronglyMeasurable
          hΦm.aemeasurable, ← hpre, hM1]

/-- For a Markov kernel on the finite state space with singleton masses `q(s|h)`, the integral
in `tm_martingale` is the finite sum `∑ₛ q(s|h) f(s)`. -/
theorem tm_integral_eq_sum {α : Type*} [MeasurableSpace α] {κ : Kernel α S} [IsMarkovKernel κ]
    {q : α → S → ℝ} (hq : ∀ a s, (κ a).real {s} = q a s) (f : S → ℝ) (a : α) :
    ∫ s, f s ∂(κ a) = ∑ s, q a s * f s := by
  rw [integral_fintype Integrable.of_finite]
  simp only [hq, smul_eq_mul]

/-- The measure on the finite state space with weights `q(s)`: `∑ₛ q(s)δₛ`. -/
noncomputable def tmMeasure (q : S → ℝ) : Measure S :=
  ∑ s, ENNReal.ofReal (q s) • Measure.dirac s

/-- The kernel of the history-dependent weights `q(·|h)` at date `n`. -/
noncomputable def tmKernel (q : (n : ℕ) → (Π _ : Finset.Iic n, S) → S → ℝ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, S) S :=
  Kernel.ofFunOfCountable fun h => tmMeasure (q n h)

/-- The mass of a singleton under the Dirac sum. -/
theorem tm_measure_singleton (q : S → ℝ) (s : S) :
    tmMeasure q {s} = ENNReal.ofReal (q s) := by
  classical
  simp only [tmMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton s), smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    have hb' : b ∉ ({s} : Set S) := hb
    simp [hb']
  · simp

/-- Weights that are nonnegative and sum to one define a Markov kernel (LS, p. 867, footnote 4:
`Π̌` is a legitimate transition matrix). -/
theorem tm_isMarkov {q : (n : ℕ) → (Π _ : Finset.Iic n, S) → S → ℝ}
    (hq0 : ∀ n h s, 0 ≤ q n h s) (hq1 : ∀ n h, ∑ s, q n h s = 1) (n : ℕ) :
    IsMarkovKernel (tmKernel q n) := by
  classical
  refine ⟨fun h => ⟨?_⟩⟩
  change tmMeasure (q n h) Set.univ = 1
  have : (Set.univ : Set S) = ⋃ s ∈ (Finset.univ : Finset S), {s} := by ext; simp
  rw [this, measure_biUnion_finset (fun a _ b _ hab => by simpa using hab)
    (fun s _ => MeasurableSet.singleton s)]
  simp only [tm_measure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hq0 n h s), hq1, ENNReal.ofReal_one]

/-- The kernel `tmKernel q n` has singleton masses `q(s|h)`. -/
theorem tm_tmKernel_real {q : (n : ℕ) → (Π _ : Finset.Iic n, S) → S → ℝ}
    (hq0 : ∀ n h s, 0 ≤ q n h s) (n : ℕ) (h : Π _ : Finset.Iic n, S) (s : S) :
    (tmKernel q n h).real {s} = q n h s := by
  classical
  simp only [measureReal_def, tmKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]
  rw [tm_measure_singleton, ENNReal.toReal_ofReal (hq0 n h s)]

/-- For any nonnegative weights summing to one (for instance the twisted `Π̌` of `arTwist`
along a plan) there is a family of Markov kernels with exactly these singleton masses, so the
hypotheses of `tm_converges` can be met. -/
theorem tm_kernel_exists {q : (n : ℕ) → (Π _ : Finset.Iic n, S) → S → ℝ}
    (hq0 : ∀ n h s, 0 ≤ q n h s) (hq1 : ∀ n h, ∑ s, q n h s = 1) :
    ∃ κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, S) S,
      (∀ n, IsMarkovKernel (κ n)) ∧ ∀ n h s, (κ n h).real {s} = q n h s :=
  ⟨tmKernel q, tm_isMarkov hq0 hq1, tm_tmKernel_real hq0⟩

/-- **Martingale convergence for `V_x`** (LS, p. 868, footnote 5). Let the history-dependent
weights `q(s|h)` be nonnegative and sum to one (the twisted kernel `Π̌` along the plan). Let
`mₙ(h) = V_x(xₙ(h), sₙ)` satisfy the risk-adjusted martingale identity (20.3.13)
`mₙ(h) = ∑ₛ q(s|h)mₙ₊₁(h, s)` and be nonpositive, as in the quasi-linear remark. Then, almost
surely under the path measure, `V_x(xₜ, sₜ)` converges. -/
theorem tm_converges {κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, S) S}
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    {q : (n : ℕ) → (Π _ : Finset.Iic n, S) → S → ℝ} (hq : ∀ n h s, (κ n h).real {s} = q n h s)
    (m : (n : ℕ) → (Π _ : Finset.Iic n, S) → ℝ)
    (h2013 : ∀ n h, m n h = ∑ s, q n h s * m (n + 1) (tmExt h s)) (hneg : ∀ n h, m n h ≤ 0) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ => S) μ₀ κ), ∃ c,
      Tendsto (fun n => m n (Preorder.frestrictLe (π := fun _ => S) n ω)) atTop (𝓝 c) := by
  have hmart := tm_martingale μ₀ (fun n h => -m n h) fun n h => by
    rw [tm_integral_eq_sum (hq n) _ h, h2013 n h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hconv := LS.OptimalTaxation.am_doob hmart fun n ω => by
    simpa using hneg n (Preorder.frestrictLe (π := fun _ => S) n ω)
  filter_upwards [hconv] with ω ⟨c, hc⟩
  exact ⟨-c, by simpa using hc.neg⟩

end LS.RamseyRevisited
