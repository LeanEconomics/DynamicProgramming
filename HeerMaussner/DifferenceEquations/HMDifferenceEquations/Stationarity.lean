/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Stationary stochastic processes

HM, §16.3.1 and §16.3.3, pp. 856–859, for a process `(Y_t)_{t ∈ ι}` on a probability space
`(Ω, μ)` (`ι = ℤ` in the book).

* `IsStrictlyStationary`: the joint law of `(Y_{t+j₁}, …, Y_{t+jₙ})` does not depend on `t`.
* `IsIID`: independent and identically distributed. **"Obviously, iid processes are
  stationary"** (`iid_isStrictlyStationary`): the joint law of a finite family of distinct
  dates is the product of the common marginal law, whatever the starting date.
* `IsCovStationary`: constant mean `µ` and autocovariances `γ_k = E(Y_t − µ)(Y_{t−k} − µ)`
  depending only on `k`. `IsStrictlyStationary` with finite second moments implies it
  (`covStationary_of_strictlyStationary`), so covariance stationarity is "less demanding";
  `γ_{−k} = γ_k` (`covStationary_gamma_neg`).
* §16.3.3: for a vector process, `Γ_k = E(Y_t − µ)(Y_{t−k} − µ)ᵀ` (`autocovMat`), and for a
  covariance-stationary vector process `Γ(k) = Γ(−k)ᵀ` (`gamma_neg_eq_transpose`).
-/

namespace HM.DifferenceEquations

open MeasureTheory ProbabilityTheory
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} {E : Type*} [MeasurableSpace E]

/-- HM, p. 857: the process is **(strictly) stationary**: the joint law of
`(Y_{t+j₁}, …, Y_{t+jₙ})` depends only on `(j₁, …, jₙ)`, not on `t`. -/
def IsStrictlyStationary [AddZeroClass ι] (μ : Measure Ω) (Y : ι → Ω → E) : Prop :=
  ∀ (n : ℕ) (j : Fin n → ι) (t : ι),
    μ.map (fun ω k => Y (t + j k) ω) = μ.map (fun ω k => Y (j k) ω)

/-- HM, p. 857: the process is **iid**: the `Y_t` are independent and share one law. -/
def IsIID (μ : Measure Ω) (Y : ι → Ω → E) : Prop :=
  iIndepFun Y μ ∧ ∀ s t, IdentDistrib (Y s) (Y t) μ μ

/-- HM, p. 857: **"iid processes are stationary"**. -/
theorem iid_isStrictlyStationary [AddCommGroup ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ι → Ω → E) (hY : ∀ t, Measurable (Y t)) (h : IsIID μ Y) :
    IsStrictlyStationary μ Y := by
  classical
  intro n j t
  set J : Finset ι := Finset.image j Finset.univ
  -- the family of distinct dates `s ∈ J`, shifted by `t`
  have hlaw : ∀ c : ι, μ.map (fun ω (s : J) => Y (c + s) ω) =
      Measure.pi (fun _ : J => μ.map (Y 0)) := by
    intro c
    have hind : iIndepFun (fun s : J => Y (c + s)) μ :=
      Kernel.iIndepFun.precomp (g := fun s : J => c + (s : ι))
        (fun a b hab => Subtype.ext (add_left_cancel hab)) h.1
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun s => (hY _).aemeasurable).1 hind]
    congr 1
    funext s
    exact (h.2 (c + s) 0).map_eq
  have hmem : ∀ k, j k ∈ J := fun k => Finset.mem_image_of_mem j (Finset.mem_univ k)
  set g : (J → E) → Fin n → E := fun z k => z ⟨j k, hmem k⟩
  have hg : Measurable g := measurable_pi_iff.2 fun k => measurable_pi_apply _
  have hZ : ∀ c : ι, Measurable fun ω (s : J) => Y (c + s) ω := fun c =>
    measurable_pi_iff.2 fun s => hY _
  have hcomp : ∀ c : ι, (fun ω k => Y (c + j k) ω) = g ∘ fun ω (s : J) => Y (c + s) ω :=
    fun c => rfl
  have h0 : (fun ω k => Y (j k) ω) = fun ω k => Y (0 + j k) ω := by simp
  rw [h0, hcomp, hcomp, ← Measure.map_map hg (hZ t), ← Measure.map_map hg (hZ 0), hlaw, hlaw]

/-- HM, p. 857: the process is **covariance stationary**: square integrable, with constant mean
`µ` and autocovariances `γ_k = E(Y_t − µ)(Y_{t−k} − µ)` depending only on `k`. -/
def IsCovStationary (μ : Measure Ω) (Y : ℤ → Ω → ℝ) (m : ℝ) (γ : ℤ → ℝ) : Prop :=
  (∀ t, MemLp (Y t) 2 μ) ∧ (∀ t, ∫ ω, Y t ω ∂μ = m) ∧
    ∀ t k, ∫ ω, (Y t ω - m) * (Y (t - k) ω - m) ∂μ = γ k

/-- The integral of a measurable function of `(Y_{t+j₁}, …, Y_{t+jₙ})` does not depend on `t`
for a strictly stationary process. -/
theorem integral_stationary {μ : Measure Ω} {Y : ℤ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (h : IsStrictlyStationary μ Y) {n : ℕ} (j : Fin n → ℤ) (g : (Fin n → ℝ) → ℝ)
    (hg : Measurable g) (t : ℤ) :
    ∫ ω, g (fun k => Y (t + j k) ω) ∂μ = ∫ ω, g (fun k => Y (j k) ω) ∂μ := by
  have hm : ∀ c : ℤ, Measurable fun ω (k : Fin n) => Y (c + j k) ω := fun c =>
    measurable_pi_iff.2 fun k => hY _
  have h0 : (fun ω k => Y (j k) ω) = fun ω (k : Fin n) => Y (0 + j k) ω := by simp
  have e1 := integral_map (μ := μ) (hm t).aemeasurable hg.aestronglyMeasurable
  have e0 := integral_map (μ := μ) (hm 0).aemeasurable hg.aestronglyMeasurable
  have hst := h n j t
  rw [h0] at hst
  simp only [zero_add] at e0 hst
  rw [← e0, ← hst, e1]

/-- HM, p. 857: "a less demanding assumption than stationarity is covariance stationarity": a
strictly stationary process with finite second moments is covariance stationary, with
`µ = EY₀` and `γ_k = E(Y₀ − µ)(Y_{−k} − µ)`. -/
theorem covStationary_of_strictlyStationary {μ : Measure Ω} {Y : ℤ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (h : IsStrictlyStationary μ Y) (h2 : ∀ t, MemLp (Y t) 2 μ) :
    IsCovStationary μ Y (∫ ω, Y 0 ω ∂μ)
      (fun k => ∫ ω, (Y 0 ω - ∫ ω, Y 0 ω ∂μ) * (Y (-k) ω - ∫ ω, Y 0 ω ∂μ) ∂μ) := by
  set m := ∫ ω, Y 0 ω ∂μ
  refine ⟨h2, fun t => ?_, fun t k => ?_⟩
  · have := integral_stationary hY h (fun _ : Fin 1 => (0 : ℤ)) (fun v => v 0)
      (measurable_pi_apply 0) t
    simpa using this
  · have := integral_stationary hY h ![0, -k] (fun v => (v 0 - m) * (v 1 - m))
      (by fun_prop) t
    simpa [sub_eq_add_neg] using this

/-- HM, p. 857: for a covariance-stationary scalar process `γ_{−k} = γ_k`. -/
theorem covStationary_gamma_neg {μ : Measure Ω} {Y : ℤ → Ω → ℝ} {m : ℝ} {γ : ℤ → ℝ}
    (h : IsCovStationary μ Y m γ) (k : ℤ) : γ (-k) = γ k := by
  rw [← h.2.2 0 (-k), ← h.2.2 k k]
  simp only [sub_neg_eq_add, zero_add, sub_self]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

variable {n : Type*}

/-- HM, p. 859: the autocovariance matrix `Γ_k = E(Y_t − µ)(Y_{t−k} − µ)ᵀ` at date `t`. -/
noncomputable def autocovMat (μ : Measure Ω) (Y : ℤ → Ω → n → ℝ) (m : n → ℝ) (t k : ℤ) :
    Matrix n n ℝ :=
  fun i j => ∫ ω, (Y t ω i - m i) * (Y (t - k) ω j - m j) ∂μ

/-- HM, p. 859: a covariance-stationary vector process: constant mean `µ` and `Γ_k` independent
of `t`. -/
def IsCovStationaryVec (μ : Measure Ω) (Y : ℤ → Ω → n → ℝ) (m : n → ℝ)
    (Γ : ℤ → Matrix n n ℝ) : Prop :=
  (∀ t i, MemLp (fun ω => Y t ω i) 2 μ) ∧ (∀ t i, ∫ ω, Y t ω i ∂μ = m i) ∧
    ∀ t k, autocovMat μ Y m t k = Γ k

/-- HM, p. 859: **`Γ(k) = Γ(−k)ᵀ`** for a covariance-stationary vector process. -/
theorem gamma_neg_eq_transpose {μ : Measure Ω} {Y : ℤ → Ω → n → ℝ} {m : n → ℝ}
    {Γ : ℤ → Matrix n n ℝ} (h : IsCovStationaryVec μ Y m Γ) (k : ℤ) : Γ k = (Γ (-k))ᵀ := by
  ext i j
  rw [← h.2.2 k k, ← h.2.2 0 (-k)]
  simp only [autocovMat, Matrix.transpose_apply, sub_neg_eq_add, zero_add, sub_self]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

end HM.DifferenceEquations
