/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The law of large numbers on the path space of an i.i.d. event process

Ljungqvist and Sargent (LS), Chapter 8, Appendices B.1 and C.2, pp. 292–300.

Both appendices assume that the events `s_t` are i.i.d. with `Prob(s_t = s) = π(s) > 0` on a
finite set `S`. We model the history space `S^ℕ` with the product measure
`Measure.infinitePi (fun _ ↦ μ)`, where `μ` is the probability measure on `S` with
`μ{s} = π(s)`; a path is `ω : ℕ → S` and `s_t = ω t`.

* `ls_path_lln`: for any `f : S → ℝ`, `(1/n) Σ_{τ<n} f(s_τ) → Σ_s π(s) f(s)` almost surely
  (Mathlib's strong law `strong_law_ae_real`, applied to the coordinates, which are i.i.d. by
  `iIndepFun_infinitePi`).
* `ls_sum_tendsto_atTop_of_avg` and `ls_sum_tendsto_atBot_of_avg`: a sequence whose average
  converges to a strictly positive (negative) limit diverges to `+∞` (`-∞`); so
  `Σ_{τ<n} f(s_τ) → +∞` almost surely when the mean of `f` is positive (`ls_path_sum_atTop`).
-/

namespace LS.CompleteMarkets

open MeasureTheory ProbabilityTheory Filter Topology Finset

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- LS, Appendix B.1, p. 293 (the law of large numbers): if the events `s_τ` are i.i.d. with
law `μ`, then for every `f : S → ℝ`, `(1/n) Σ_{τ<n} f(s_τ) → Σ_s π(s) f(s)` with probability one,
where `π(s) = μ{s}`. -/
theorem ls_path_lln (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ (∑ τ ∈ range n, f (ω τ)) / n) atTop
        (𝓝 (∑ s, μ.real {s} * f s)) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ μ
  have hf : Measurable f := Measurable.of_discrete
  have hev : ∀ i : ℕ, Measurable fun ω : ℕ → S ↦ ω i := fun i ↦ measurable_pi_apply i
  have hmap : ∀ i : ℕ, P.map (fun ω ↦ ω i) = μ := fun i ↦ Measure.infinitePi_map_eval _ i
  have hind : iIndepFun (fun i (ω : ℕ → S) ↦ f (ω i)) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ f) (fun _ ↦ hf)
  have hint0 : Integrable f μ := Integrable.of_finite
  have hint : Integrable (fun ω : ℕ → S ↦ f (ω 0)) P := by
    have : Integrable f (P.map fun ω ↦ ω 0) := by rw [hmap 0]; exact hint0
    exact this.comp_measurable (hev 0)
  have hident : ∀ i : ℕ, IdentDistrib (fun ω : ℕ → S ↦ f (ω i)) (fun ω ↦ f (ω 0)) P P := by
    intro i
    refine ⟨(hf.comp (hev i)).aemeasurable, (hf.comp (hev 0)).aemeasurable, ?_⟩
    have h1 : P.map (fun ω : ℕ → S ↦ f (ω i)) = μ.map f := by
      rw [← hmap i, Measure.map_map hf (hev i)]; rfl
    have h2 : P.map (fun ω : ℕ → S ↦ f (ω 0)) = μ.map f := by
      rw [← hmap 0, Measure.map_map hf (hev 0)]; rfl
    rw [h1, h2]
  have hlaw := strong_law_ae_real (μ := P) (fun i ω ↦ f (ω i)) hint
    (fun i j hij ↦ hind.indepFun hij) hident
  have hmean : ∫ ω, f (ω 0) ∂P = ∑ s, μ.real {s} * f s := by
    have : ∫ ω, f (ω 0) ∂P = ∫ s, f s ∂(P.map fun ω ↦ ω 0) :=
      (integral_map (hev 0).aemeasurable hf.aestronglyMeasurable).symm
    rw [this, hmap 0, integral_fintype hint0]
    simp only [smul_eq_mul]
  rw [hmean] at hlaw
  exact hlaw

/-- A sequence whose running average `a_n / n` converges to a strictly positive limit diverges to
`+∞` (used to pass from the law of large numbers to the divergence of log-likelihood ratios). -/
theorem ls_sum_tendsto_atTop_of_avg {a : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 L)) : Tendsto a atTop atTop := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hprod := hn.atTop_mul_pos hL h
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- A sequence whose running average `a_n / n` converges to a strictly negative limit diverges to
`-∞`. -/
theorem ls_sum_tendsto_atBot_of_avg {a : ℕ → ℝ} {L : ℝ} (hL : L < 0)
    (h : Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 L)) : Tendsto a atTop atBot := by
  have h' : Tendsto (fun n : ℕ ↦ (-a n) / n) atTop (𝓝 (-L)) := by
    have := h.neg
    refine this.congr fun n ↦ ?_
    ring
  exact tendsto_neg_atTop_iff.mp (ls_sum_tendsto_atTop_of_avg (by linarith) h')

/-- LS, Appendix B.1, p. 293: if the mean `Σ_s π(s) f(s)` is strictly positive, then
`Σ_{τ<n} f(s_τ) → +∞` with probability one. -/
theorem ls_path_sum_atTop (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ)
    (hf : 0 < ∑ s, μ.real {s} * f s) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ ∑ τ ∈ range n, f (ω τ)) atTop atTop := by
  filter_upwards [ls_path_lln μ f] with ω hω
  exact ls_sum_tendsto_atTop_of_avg hf hω

end LS.CompleteMarkets
