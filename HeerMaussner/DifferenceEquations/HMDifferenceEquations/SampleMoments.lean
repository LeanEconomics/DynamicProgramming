/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ErgodicTheory.ErgodicTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Sample moments and their consistency

HM, §16.3.1, (16.6)–(16.10), pp. 857–858. A time series is indexed `t = 0, …, T − 1` (the book's
`t = 1, …, T`).

* `sampleMean` (16.6), `sampleCov` (16.9) with `sampleAutocov` (16.7) as the case `x = y`,
  `sampleAutocorr` (16.8) and `sampleCorr` (16.10); `sampleAutocov_zero_nonneg`: `c₀ ≥ 0` (the
  sample variance).
* The book gives no definition of ergodicity. We use the standard one: the process is
  `Y_t = f(θᵗω)` for an ergodic measure-preserving `θ` (Miao, §4.1). Then, for square-integrable
  `f` and `h` (`X_t = h(θᵗω)`):
  - `sampleMean_consistent`: `ȳ → EY₀` almost surely (16.6);
  - `sampleCov_consistent`: `c^{xy}_k → E Y_k X₀ − EY₀ EX₀` a.s. (16.9), so
    `sampleAutocov_consistent`: `c_k → γ_k` (16.7), `sampleAutocorr_consistent`: `r_k → γ_k/γ₀`
    (16.8), and `sampleCorr_consistent` (16.10);
  - the processes are strictly stationary (`ergodic_process_stationary`).
* For an iid process the mean is consistent by the strong law of large numbers
  (`sampleMean_iid_consistent`).
-/

namespace HM.DifferenceEquations

open Filter Topology MeasureTheory ProbabilityTheory Finset

/-- HM, (16.6), p. 857: the time-series mean `ȳ = (1/T)Σ_t y_t`. -/
noncomputable def sampleMean (y : ℕ → ℝ) (T : ℕ) : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ range T, y t

/-- HM, (16.9), p. 858: the sample covariance at lag `k`,
`c^{xy}_k = (1/T)Σ_{t=k+1}^T (y_t − ȳ)(x_{t−k} − x̄)`. -/
noncomputable def sampleCov (y x : ℕ → ℝ) (T k : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Ico k T, (y t - sampleMean y T) * (x (t - k) - sampleMean x T)

/-- HM, (16.7), p. 857: the sample autocovariance
`c_k = (1/T)Σ_{t=k+1}^T (y_t − ȳ)(y_{t−k} − ȳ)`. -/
noncomputable def sampleAutocov (y : ℕ → ℝ) (T k : ℕ) : ℝ := sampleCov y y T k

/-- HM, (16.8), p. 857: the sample autocorrelation `r_k = c_k / c₀`. -/
noncomputable def sampleAutocorr (y : ℕ → ℝ) (T k : ℕ) : ℝ :=
  sampleAutocov y T k / sampleAutocov y T 0

/-- HM, (16.10), p. 858: the sample correlation `r^{xy}_k = c^{xy}_k / √(c^x₀ c^y₀)`. -/
noncomputable def sampleCorr (y x : ℕ → ℝ) (T k : ℕ) : ℝ :=
  sampleCov y x T k / Real.sqrt (sampleAutocov x T 0 * sampleAutocov y T 0)

/-- HM, p. 857: `c₀` is the sample variance `(1/T)Σ(y_t − ȳ)² ≥ 0`. -/
theorem sampleAutocov_zero_nonneg (y : ℕ → ℝ) (T : ℕ) : 0 ≤ sampleAutocov y T 0 := by
  unfold sampleAutocov sampleCov
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg T)) (sum_nonneg fun t _ => ?_)
  rw [Nat.sub_zero]
  exact mul_self_nonneg _

/-! ### Averages -/

/-- Dropping the last `k` terms does not change the limit of a Cesàro mean. -/
theorem cesaro_drop_last {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, a n) atTop (𝓝 L)) (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range (N - k), a n) atTop (𝓝 L) := by
  have h1 := h.comp (tendsto_sub_atTop_nat k)
  have h2 : Tendsto (fun N : ℕ => ((N - k : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have : Tendsto (fun N : ℕ => (1 : ℝ) - k * (N : ℝ)⁻¹) atTop (𝓝 (1 - k * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        |>.const_mul _)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_sub (by omega)]
    field_simp
  have := h2.mul h1
  rw [one_mul] at this
  refine this.congr fun N => ?_
  simp only [Function.comp_apply]
  by_cases hNk : N - k = 0
  · simp [hNk]
  · have : ((N - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hNk
    field_simp

/-- Dropping the first `k` terms does not change the limit of a Cesàro mean. -/
theorem cesaro_drop_first {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, a n) atTop (𝓝 L)) (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Ico k N, a n) atTop (𝓝 L) := by
  have h0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range k, a n) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (∑ n ∈ range k, a n)
  have := h.sub h0
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  rw [← mul_sub, sum_Ico_eq_sub _ hN]

/-! ### Ergodic processes -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → Ω}

/-- HM, (16.6), p. 857, **consistency of the time-series mean**: for an ergodic process
`Y_t = f(θᵗω)` with `E|f| < ∞`, `ȳ → EY₀` almost surely. -/
theorem sampleMean_consistent (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f : Ω → ℝ} (hfm : Measurable f)
    (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleMean (fun t => f (θ^[t] ω)) T) atTop (𝓝 (∫ ω, f ω ∂μ)) :=
  Miao.ErgodicTheory.theorem_4_1_1_ergodic hθ herg hfm hf

/-- HM, (16.9), p. 858, **consistency of the sample covariance**: for ergodic processes
`Y_t = f(θᵗω)`, `X_t = h(θᵗω)` with `f, h ∈ L²`, `c^{xy}_k → E Y_kX₀ − EY₀EX₀`, the covariance
between `Y_t` and `X_{t−k}`, almost surely. -/
theorem sampleCov_consistent (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f h : Ω → ℝ} (hfm : Measurable f)
    (hhm : Measurable h) (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) (k : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleCov (fun t => f (θ^[t] ω)) (fun t => h (θ^[t] ω)) T k)
      atTop (𝓝 (∫ ω, f (θ^[k] ω) * h ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, h ω ∂μ)) := by
  have hθk := hθ.iterate k
  set g : Ω → ℝ := fun ω => f (θ^[k] ω) * h ω
  have hgm : Measurable g := (hfm.comp hθk.measurable).mul hhm
  have hgi : Integrable g μ := (hf.comp_measurePreserving hθk).integrable_mul hh
  have hfi := hf.integrable one_le_two
  have hhi := hh.integrable one_le_two
  filter_upwards [sampleMean_consistent hθ herg hfm hfi, sampleMean_consistent hθ herg hhm hhi,
    Miao.ErgodicTheory.theorem_4_1_1_ergodic hθ herg hgm hgi] with ω hyf hxh hgo
  set y : ℕ → ℝ := fun t => f (θ^[t] ω)
  set x : ℕ → ℝ := fun t => h (θ^[t] ω)
  -- the four averages
  have hA : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Ico k T, y t * x (t - k)) atTop
      (𝓝 (∫ ω, g ω ∂μ)) := by
    refine (cesaro_drop_last hgo k).congr fun T => ?_
    congr 1
    rw [sum_Ico_eq_sum_range]
    refine sum_congr rfl fun s _ => ?_
    simp only [y, x, g, Nat.add_sub_cancel_left]
    rw [Function.iterate_add_apply]
  have hB : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Ico k T, y t) atTop
      (𝓝 (∫ ω, f ω ∂μ)) := cesaro_drop_first hyf k
  have hC : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ Ico k T, x (t - k)) atTop
      (𝓝 (∫ ω, h ω ∂μ)) := by
    refine (cesaro_drop_last hxh k).congr fun T => ?_
    congr 1
    rw [sum_Ico_eq_sum_range]
    refine sum_congr rfl fun s _ => ?_
    simp only [x, Nat.add_sub_cancel_left]
  have hD : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ _t ∈ Ico k T, (1 : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ _n ∈ range N, (1 : ℝ)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by positivity
      simp [this]
    exact cesaro_drop_first h1 k
  have hlim := ((hA.sub (hxh.mul hB)).sub (hyf.mul hC)).add ((hyf.mul hxh).mul hD)
  have hval : ∫ ω, g ω ∂μ - (∫ ω, h ω ∂μ) * (∫ ω, f ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, h ω ∂μ) +
      (∫ ω, f ω ∂μ) * (∫ ω, h ω ∂μ) * 1 = ∫ ω, g ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, h ω ∂μ := by ring
  rw [hval] at hlim
  refine hlim.congr fun T => ?_
  simp only [sampleCov]
  have : ∀ t ∈ Ico k T, (y t - sampleMean y T) * (x (t - k) - sampleMean x T) =
      y t * x (t - k) - sampleMean x T * y t - sampleMean y T * x (t - k) +
        sampleMean y T * sampleMean x T * 1 := fun t _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum]
  simp only [sampleMean]
  ring

/-- HM, (16.7), p. 857, **consistency of the sample autocovariance**: `c_k → γ_k =
EY_kY₀ − (EY₀)²` almost surely, for an ergodic `Y_t = f(θᵗω)` with `f ∈ L²`. -/
theorem sampleAutocov_consistent (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f : Ω → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 μ) (k : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleAutocov (fun t => f (θ^[t] ω)) T k)
      atTop (𝓝 (∫ ω, f (θ^[k] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ)) :=
  sampleCov_consistent hθ herg hfm hfm hf hf k

/-- HM, (16.8), p. 857: the sample autocorrelation is consistent, `r_k → γ_k/γ₀`, when
`γ₀ ≠ 0`. -/
theorem sampleAutocorr_consistent (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f : Ω → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 μ) (k : ℕ)
    (h0 : ∫ ω, f (θ^[0] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleAutocorr (fun t => f (θ^[t] ω)) T k) atTop
      (𝓝 ((∫ ω, f (θ^[k] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ) /
        (∫ ω, f (θ^[0] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ))) := by
  filter_upwards [sampleAutocov_consistent hθ herg hfm hf k,
    sampleAutocov_consistent hθ herg hfm hf 0] with ω hk h0'
  exact hk.div h0' h0

/-- HM, (16.10), p. 858: the sample correlation is consistent, `r^{xy}_k → γ^{xy}_k/√(γ^x₀γ^y₀)`,
when `γ^x₀γ^y₀ ≠ 0`. -/
theorem sampleCorr_consistent (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f h : Ω → ℝ} (hfm : Measurable f)
    (hhm : Measurable h) (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) (k : ℕ)
    (h0 : Real.sqrt ((∫ ω, h (θ^[0] ω) * h ω ∂μ - (∫ ω, h ω ∂μ) * ∫ ω, h ω ∂μ) *
      (∫ ω, f (θ^[0] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ)) ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleCorr (fun t => f (θ^[t] ω)) (fun t => h (θ^[t] ω)) T k)
      atTop (𝓝 ((∫ ω, f (θ^[k] ω) * h ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, h ω ∂μ) /
        Real.sqrt ((∫ ω, h (θ^[0] ω) * h ω ∂μ - (∫ ω, h ω ∂μ) * ∫ ω, h ω ∂μ) *
          (∫ ω, f (θ^[0] ω) * f ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, f ω ∂μ)))) := by
  filter_upwards [sampleCov_consistent hθ herg hfm hhm hf hh k,
    sampleAutocov_consistent hθ herg hhm hh 0, sampleAutocov_consistent hθ herg hfm hf 0]
    with ω hk hx hy
  exact hk.div (hx.mul hy).sqrt h0

omit [IsProbabilityMeasure μ] in
/-- The ergodic processes `Y_t = f(θᵗω)` are strictly stationary: the law of
`(Y_{t+j₁}, …, Y_{t+jₙ})` equals that of `(Y_{j₁}, …, Y_{jₙ})`. -/
theorem ergodic_process_stationary (hθ : MeasurePreserving θ μ μ) {E : Type*}
    [MeasurableSpace E] {f : Ω → E} (hfm : Measurable f) {n : ℕ} (j : Fin n → ℕ) (t : ℕ) :
    μ.map (fun ω k => f (θ^[t + j k] ω)) = μ.map (fun ω k => f (θ^[j k] ω)) := by
  have hg : Measurable fun ω (k : Fin n) => f (θ^[j k] ω) :=
    measurable_pi_iff.2 fun k => hfm.comp (hθ.iterate (j k)).measurable
  have : (fun ω k => f (θ^[t + j k] ω)) = (fun ω k => f (θ^[j k] ω)) ∘ θ^[t] := by
    funext ω k
    rw [Function.comp_apply, add_comm, Function.iterate_add_apply]
  rw [this, ← Measure.map_map hg (hθ.iterate t).measurable, (hθ.iterate t).map_eq]

omit [IsProbabilityMeasure μ] in
/-- HM, p. 857: for an iid process with `E|Y₀| < ∞` the time-series mean is consistent (the
strong law of large numbers). -/
theorem sampleMean_iid_consistent {Y : ℕ → Ω → ℝ} (hint : Integrable (Y 0) μ)
    (hindep : Pairwise fun i j => IndepFun (Y i) (Y j) μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T => sampleMean (fun t => Y t ω) T) atTop (𝓝 (∫ ω, Y 0 ω ∂μ)) := by
  filter_upwards [strong_law_ae Y hint hindep hident] with ω hω
  simpa [sampleMean, smul_eq_mul] using hω

end HM.DifferenceEquations
