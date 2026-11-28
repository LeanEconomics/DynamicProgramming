/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAggregateLaborSupply.Basic
import LSAggregateLaborSupply.ContinuousTime
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The intensive margin

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.5,
pp. 1332-1336 (Prescott, Rogerson and Wallenius 2009). Hours `n ∈ [0, 1]` produce effective
labour `e(n) = max{n − n̲, 0}` with `n̲ ∈ (0, 1)`; `v` is increasing and convex, `v(0) = 0`.

**A correction.** The budget (31.5.2) and (31.5.8) integrate `n_j − n̲` over all agents,
which charges `−n̲` for every agent who does not work. Effective labour must be counted for
workers only; we use `e(n) = max{n − n̲, 0}`.

* The key inequality: under (31.5.6) and convexity, `v′(n̄)e(n) ≤ v(n)` for every
  `n ∈ [0, 1]` (`im_cost`): `v(n̄)/(n̄ − n̲)` is the least disutility per effective hour.
* **(31.5.3)-(31.5.4), sufficiency.** If `c̄ = w(n̄ − n̲)ψ` and `λ = u′(c̄)` satisfy (31.5.5a)
  and (31.5.5b), every allocation `(c_j, n_j)` of a continuum of agents (any probability space)
  meeting (31.5.2) is worth at most `u(c̄) − ψv(n̄)` (`eq_31_5_3`), attained by sending a set of
  measure `ψ` to work `n̄` (`im_attain`).
* (31.5.5a)-(31.5.6): at an interior optimum of the reduced problem the two first-order
  conditions hold, and dividing gives (31.5.6) (`eq_31_5_5`, `eq_31_5_6`).
* (31.5.7)-(31.5.10): the time-averaging agent's problem is the same problem with
  `P = Lebesgue on [0, 1]` (`eq_31_5_9`).
* An instance: `u = log`, `v(n) = 8n²`, `n̲ = 1/4`, `n̄ = 1/2`, `ψ = 1/2`, `c̄ = w/8`
  (`im_instance`).
* **Prescott taxation (31.5.11)-(31.5.15).** The first-order conditions (31.5.14a,b) and their
  ratio (31.5.15) (`eq_31_5_14`, `eq_31_5_15`); with (31.5.6) and the balanced budget, the plan
  `(n̄, T* = (1 − τ)/v(n̄))` maximises the agent's objective over all `(m, T)`, so the intensive
  margin does not respond to the tax (`im_prescott`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology MeasureTheory

/-- Effective labour `e(n) = max{n − n̲, 0}`. -/
noncomputable def imEff (nl n : ℝ) : ℝ := max (n - nl) 0

/-- **The least cost per effective hour.** If `v ≥ 0` on `[0, 1]`, `v` has the subgradient
`v′(n̄)` at `n̄` and `v′(n̄)(n̄ − n̲) = v(n̄)` (31.5.6), then `v′(n̄)e(n) ≤ v(n)` on `[0, 1]`. -/
theorem im_cost {v : ℝ → ℝ} {nl nb dv : ℝ} (hv0 : ∀ n ∈ Icc (0 : ℝ) 1, 0 ≤ v n)
    (hvsub : ∀ n ∈ Icc (0 : ℝ) 1, v nb + dv * (n - nb) ≤ v n)
    (h56 : dv * (nb - nl) = v nb) {n : ℝ} (hn : n ∈ Icc (0 : ℝ) 1) : dv * imEff nl n ≤ v n := by
  unfold imEff
  rcases le_total (n - nl) 0 with h | h
  · rw [max_eq_right h, mul_zero]; exact hv0 n hn
  · rw [max_eq_left h]
    have := hvsub n hn
    linarith

/-- **(31.5.3)-(31.5.4)**, LS p. 1333: **the planner's problem reduces to `(c̄, n̄, ψ)`.** Let
`c̄ = w(n̄ − n̲)ψ`, let `λ ≥ 0` be a supergradient of `u` at `c̄` on `S`, and let (31.5.5a)
`λw(n̄ − n̲) = v(n̄)` and (31.5.5b) `λw = v′(n̄)` hold with `v′(n̄)` a subgradient of `v ≥ 0`.
Then every allocation with `c_j ∈ S`, `n_j ∈ [0, 1]` and `∫c ≤ w∫e(n)` is worth at most
`u(c̄) − ψv(n̄)`. -/
theorem eq_31_5_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u v : ℝ → ℝ} {S : Set ℝ} {w nl nb ψ cb lam dv : ℝ} {c n : Ω → ℝ}
    (hlam : 0 ≤ lam) (hcb : cb = w * (nb - nl) * ψ)
    (hsup : ∀ x ∈ S, u x ≤ u cb + lam * (x - cb))
    (hv0 : ∀ m ∈ Icc (0 : ℝ) 1, 0 ≤ v m)
    (hvsub : ∀ m ∈ Icc (0 : ℝ) 1, v nb + dv * (m - nb) ≤ v m)
    (h55a : lam * w * (nb - nl) = v nb) (h55b : lam * w = dv)
    (hS : ∀ j, c j ∈ S) (hn : ∀ j, n j ∈ Icc (0 : ℝ) 1)
    (hiu : Integrable (fun j => u (c j)) P) (hic : Integrable c P)
    (hiv : Integrable (fun j => v (n j)) P) (hie : Integrable (fun j => imEff nl (n j)) P)
    (hbud : ∫ j, c j ∂P ≤ w * ∫ j, imEff nl (n j) ∂P) :
    ∫ j, (u (c j) - v (n j)) ∂P ≤ u cb - ψ * v nb := by
  have h56 : dv * (nb - nl) = v nb := by rw [← h55b]; exact h55a
  rw [integral_sub hiu hiv]
  have hU : ∫ j, u (c j) ∂P ≤ u cb + lam * (∫ j, c j ∂P - cb) := by
    have := integral_mono hiu ((integrable_const (u cb - lam * cb)).add (hic.const_mul lam))
      fun j => by
        have := hsup (c j) (hS j)
        simp only [Pi.add_apply]
        linarith
    simp only [Pi.add_apply] at this
    rw [integral_add (integrable_const _) (hic.const_mul lam), integral_const_mul,
      integral_const, probReal_univ, one_smul] at this
    linarith
  have hV : dv * ∫ j, imEff nl (n j) ∂P ≤ ∫ j, v (n j) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (hie.const_mul dv) hiv fun j => im_cost hv0 hvsub h56 (hn j)
  have h1 : lam * ∫ j, c j ∂P ≤ lam * (w * ∫ j, imEff nl (n j) ∂P) :=
    mul_le_mul_of_nonneg_left hbud hlam
  rw [← h55b] at hV
  have h2 : lam * cb = ψ * v nb := by rw [hcb, ← h55a]; ring
  linarith

/-- **Attainment** (LS p. 1333): all agents consume `c̄` and a set `A` of measure `ψ` works
`n̄ > n̲`; the budget holds with equality and the value is `u(c̄) − ψv(n̄)` (`v(0) = 0`). -/
theorem im_attain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u v : ℝ → ℝ} {w nl nb ψ cb : ℝ} {A : Set Ω} (hA : MeasurableSet A) (hPA : P.real A = ψ)
    (hv0 : v 0 = 0) (hnl : 0 ≤ nl) (hnb : nl < nb) (hcb : cb = w * (nb - nl) * ψ) :
    ∫ _j, cb ∂P = w * ∫ j, imEff nl (A.indicator (fun _ => nb) j) ∂P ∧
      ∫ j, (u cb - v (A.indicator (fun _ => nb) j)) ∂P = u cb - ψ * v nb := by
  have he : (fun j => imEff nl (A.indicator (fun _ => nb) j)) =
      A.indicator (fun _ => nb - nl) := by
    funext j
    by_cases hj : j ∈ A
    · simp [hj, imEff, max_eq_left (by linarith : 0 ≤ nb - nl)]
    · simp [hj, imEff, hnl]
  have hv : (fun j => u cb - v (A.indicator (fun _ => nb) j)) =
      fun j => u cb - A.indicator (fun _ => v nb) j := by
    funext j
    by_cases hj : j ∈ A <;> simp [hj, hv0]
  refine ⟨?_, ?_⟩
  · rw [he, integral_indicator hA, setIntegral_const, integral_const, probReal_univ, hPA,
      hcb]
    simp only [smul_eq_mul]; ring
  · rw [hv, integral_sub (integrable_const _) ((integrable_const _).indicator hA),
      integral_indicator hA, setIntegral_const, integral_const, probReal_univ, hPA]
    simp only [smul_eq_mul, one_mul]

/-- **(31.5.5a)-(31.5.5b)**, LS p. 1333: at an interior optimum of
`G(ψ, n̄) = u(ψw(n̄ − n̲)) − ψv(n̄)` (a local maximum in each argument),
`u′(c̄)w(n̄ − n̲) = v(n̄)` and `u′(c̄)wψ = ψv′(n̄)`. -/
theorem eq_31_5_5 {u v : ℝ → ℝ} {w nl nb ψ du dv : ℝ}
    (hu : HasDerivAt u du (ψ * w * (nb - nl))) (hv : HasDerivAt v dv nb)
    (hψ : IsLocalMax (fun p => u (p * w * (nb - nl)) - p * v nb) ψ)
    (hn : IsLocalMax (fun m => u (ψ * w * (m - nl)) - ψ * v m) nb) :
    du * (w * (nb - nl)) = v nb ∧ du * (w * ψ) = ψ * dv := by
  constructor
  · have h1 : HasDerivAt (fun p => p * w * (nb - nl)) (w * (nb - nl)) ψ := by
      have := ((hasDerivAt_id ψ).mul_const w).mul_const (nb - nl)
      simpa using this
    have h2 := (hu.comp ψ h1).sub ((hasDerivAt_id ψ).mul_const (v nb))
    have := hψ.hasDerivAt_eq_zero h2
    simp only [one_mul] at this
    linarith
  · have h1 : HasDerivAt (fun m => ψ * w * (m - nl)) (ψ * w) nb := by
      have := ((hasDerivAt_id nb).sub_const nl).const_mul (ψ * w)
      simpa using this
    have h2 := (hu.comp nb h1).sub (hv.const_mul ψ)
    have := hn.hasDerivAt_eq_zero h2
    linarith

/-- **(31.5.6)**, LS p. 1334: dividing (31.5.5a) by (31.5.5b) (`ψ > 0`, `n̄ > n̲`),
`v′(n̄) = v(n̄)/(n̄ − n̲)`; `n̄` depends on neither `c̄` nor `ψ`. -/
theorem eq_31_5_6 {v : ℝ → ℝ} {w nl nb ψ du dv : ℝ} (hψ : 0 < ψ) (hnb : nl < nb)
    (h55a : du * (w * (nb - nl)) = v nb) (h55b : du * (w * ψ) = ψ * dv) :
    dv = v nb / (nb - nl) := by
  rw [eq_div_iff (by linarith)]
  have : du * w = dv := by
    have := mul_right_cancel₀ hψ.ne' (by linarith : du * w * ψ = dv * ψ)
    exact this
  rw [← this]; linarith

/-- **(31.5.7)-(31.5.10)**, LS p. 1334: **time averaging is the same problem**, with agents
replaced by instants `t ∈ [0, 1]` (`P` = Lebesgue measure on `[0, 1]`): under the hypotheses of
`eq_31_5_3`, every lifetime plan meeting (31.5.8) is worth at most `u(c̄) − Tv(n̄)`, `T = ψ`. -/
theorem eq_31_5_9 {u v : ℝ → ℝ} {S : Set ℝ} {w nl nb T cb lam dv : ℝ} {c n : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hcb : cb = w * (nb - nl) * T)
    (hsup : ∀ x ∈ S, u x ≤ u cb + lam * (x - cb))
    (hv0 : ∀ m ∈ Icc (0 : ℝ) 1, 0 ≤ v m)
    (hvsub : ∀ m ∈ Icc (0 : ℝ) 1, v nb + dv * (m - nb) ≤ v m)
    (h55a : lam * w * (nb - nl) = v nb) (h55b : lam * w = dv)
    (hS : ∀ t, c t ∈ S) (hn : ∀ t, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntegrableOn (fun t => u (c t)) (Icc 0 1)) (hic : IntegrableOn c (Icc 0 1))
    (hiv : IntegrableOn (fun t => v (n t)) (Icc 0 1))
    (hie : IntegrableOn (fun t => imEff nl (n t)) (Icc 0 1))
    (hbud : ∫ t in Icc (0 : ℝ) 1, c t ≤ w * ∫ t in Icc (0 : ℝ) 1, imEff nl (n t)) :
    ∫ t in Icc (0 : ℝ) 1, (u (c t) - v (n t)) ≤ u cb - T * v nb := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  exact eq_31_5_3 hlam hcb hsup hv0 hvsub h55a h55b hS hn hiu hic hiv hie hbud

/-- **An instance** of (31.5.5a)-(31.5.6): `u = log`, `v(n) = 8n²`, `n̲ = 1/4`, `n̄ = 1/2`,
`ψ = 1/2`, `c̄ = w/8`, `λ = 8/w`: `λ` is a supergradient of `log` at `c̄`, `16n̄ = 8` is a
subgradient of `v` at `n̄`, and (31.5.5a), (31.5.5b) hold. -/
theorem im_instance {w : ℝ} (hw : 0 < w) :
    w / 8 = w * (1 / 2 - 1 / 4) * (1 / 2) ∧
    (∀ x ∈ Ioi (0 : ℝ), Real.log x ≤ Real.log (w / 8) + 8 / w * (x - w / 8)) ∧
    (∀ m ∈ Icc (0 : ℝ) 1, 0 ≤ 8 * m ^ 2) ∧
    (∀ m ∈ Icc (0 : ℝ) 1, 8 * (1 / 2) ^ 2 + 8 * (m - 1 / 2) ≤ 8 * m ^ 2) ∧
    8 / w * w * (1 / 2 - 1 / 4) = 8 * (1 / 2 : ℝ) ^ 2 ∧ 8 / w * w = 8 := by
  refine ⟨by ring, fun x hx => ?_, fun m _ => by positivity,
    fun m _ => by nlinarith [sq_nonneg (m - 1 / 2)], by field_simp; norm_num, by field_simp⟩
  have := basic_log_le_tangent hx (div_pos hw (by norm_num : (0 : ℝ) < 8))
  have e : (x - w / 8) / (w / 8) = 8 / w * (x - w / 8) := by field_simp
  linarith

/-- **(31.5.14a)-(31.5.14b)**, LS p. 1335: at an interior optimum of
`log((1 − τ)w(n̄ − n̲)T + x) − Tv(n̄)` (a local maximum in `T` and in `n̄`), with
`I = (1 − τ)w(n̄ − n̲)T + x > 0`: `(1 − τ)w(n̄ − n̲)/I = v(n̄)` and `(1 − τ)wT/I = Tv′(n̄)`. -/
theorem eq_31_5_14 {v : ℝ → ℝ} {τ w nl nb x T dv : ℝ} (hv : HasDerivAt v dv nb)
    (hI : 0 < (1 - τ) * w * (nb - nl) * T + x)
    (hT : IsLocalMax (fun T' => Real.log ((1 - τ) * w * (nb - nl) * T' + x) - T' * v nb) T)
    (hn : IsLocalMax (fun m => Real.log ((1 - τ) * w * (m - nl) * T + x) - T * v m) nb) :
    (1 - τ) * w * (nb - nl) / ((1 - τ) * w * (nb - nl) * T + x) = v nb ∧
      (1 - τ) * w * T / ((1 - τ) * w * (nb - nl) * T + x) = T * dv := by
  constructor
  · have h1 : HasDerivAt (fun T' => (1 - τ) * w * (nb - nl) * T' + x) ((1 - τ) * w * (nb - nl))
        T := by
      simpa using ((hasDerivAt_id T).const_mul ((1 - τ) * w * (nb - nl))).add_const x
    have h2 := (h1.log hI.ne').sub ((hasDerivAt_id T).mul_const (v nb))
    have := hT.hasDerivAt_eq_zero h2
    simp only [one_mul] at this
    linarith
  · have h1 : HasDerivAt (fun m => (1 - τ) * w * (m - nl) * T + x) ((1 - τ) * w * T) nb := by
      have := (((hasDerivAt_id nb).sub_const nl).const_mul ((1 - τ) * w)).mul_const T
      simpa using this.add_const x
    have h2 := (h1.log hI.ne').sub (hv.const_mul T)
    have := hn.hasDerivAt_eq_zero h2
    linarith

/-- **(31.5.15)**, LS p. 1335: dividing (31.5.14a) by (31.5.14b) gives (31.5.6),
`v′(n̄) = v(n̄)/(n̄ − n̲)`, whatever the tax. -/
theorem eq_31_5_15 {v : ℝ → ℝ} {τ w nl nb x T dv : ℝ} (hτ : τ < 1) (hT : 0 < T)
    (hnb : nl < nb) (hI : 0 < (1 - τ) * w * (nb - nl) * T + x)
    (h14a : (1 - τ) * w * (nb - nl) / ((1 - τ) * w * (nb - nl) * T + x) = v nb)
    (h14b : (1 - τ) * w * T / ((1 - τ) * w * (nb - nl) * T + x) = T * dv) :
    dv = v nb / (nb - nl) := by
  have hτ' : 0 < 1 - τ := by linarith
  set I := (1 - τ) * w * (nb - nl) * T + x
  rw [div_eq_iff hI.ne'] at h14a h14b
  rw [eq_div_iff (by linarith)]
  have e1 : (1 - τ) * w = dv * I :=
    mul_left_cancel₀ hT.ne' (by linear_combination h14b)
  have e2 : I * (dv * (nb - nl)) = I * v nb := by linear_combination h14a - (nb - nl) * e1
  exact mul_left_cancel₀ hI.ne' e2

/-- **Prescott taxation with an intensive margin** (LS p. 1335): under (31.5.6) with `v′(n̄)` a
subgradient of `v ≥ 0` and `v(n̄) > 0`, and the balanced budget `x = τw(n̄ − n̲)T*` (31.5.11),
the plan `(n̄, T* = (1 − τ)/v(n̄))` maximises `log((1 − τ)we(m)T + x) − Tv(m)` over all
`m ∈ [0, 1]` and `T ≥ 0` with positive consumption: hours stay at `n̄` and only the career
length responds to `τ`. -/
theorem im_prescott {v : ℝ → ℝ} {τ w nl nb dv : ℝ} (hτ : τ < 1) (hw : 0 < w) (hnb : nl < nb)
    (hv0 : ∀ m ∈ Icc (0 : ℝ) 1, 0 ≤ v m)
    (hvsub : ∀ m ∈ Icc (0 : ℝ) 1, v nb + dv * (m - nb) ≤ v m)
    (h56 : dv * (nb - nl) = v nb) (hvpos : 0 < v nb) {m T : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (hT : 0 ≤ T)
    (hc : 0 < (1 - τ) * w * imEff nl m * T + τ * w * (nb - nl) * ((1 - τ) / v nb)) :
    Real.log ((1 - τ) * w * imEff nl m * T + τ * w * (nb - nl) * ((1 - τ) / v nb)) -
        T * v m ≤
      Real.log ((1 - τ) * w * imEff nl nb * ((1 - τ) / v nb) +
        τ * w * (nb - nl) * ((1 - τ) / v nb)) - (1 - τ) / v nb * v nb := by
  have hτ' : 0 < 1 - τ := by linarith
  have hnbl : 0 < nb - nl := by linarith
  have heff : imEff nl nb = nb - nl := by unfold imEff; rw [max_eq_left hnbl.le]
  have hcost := mul_le_mul_of_nonneg_left (im_cost hv0 hvsub h56 hm) hT
  set x := τ * w * (nb - nl) * ((1 - τ) / v nb) with hx
  set ys := (nb - nl) * ((1 - τ) / v nb) with hys
  have hys0 : 0 < ys := by positivity
  have hsum : x + (1 - τ) * w * ys = w * ys := by rw [hx, hys]; ring
  have hdvys : dv * ys = 1 - τ := by
    rw [hys, ← mul_assoc, h56]; field_simp
  have hmax := basic_logAffine_max (K := 1) (a := x) (b := (1 - τ) * w) (B := dv) (Rh := ys)
    zero_le_one (by rw [hsum]; positivity) (by rw [hsum]; linear_combination (-w) * hdvys)
    (R := imEff nl m * T) (by linarith)
  unfold logAffine at hmax
  rw [heff, show (1 - τ) * w * (nb - nl) * ((1 - τ) / v nb) = (1 - τ) * w * ys by rw [hys]; ring,
    show (1 - τ) / v nb * v nb = dv * ys by rw [hdvys]; field_simp]
  have e1 : (1 - τ) * w * imEff nl m * T + x = x + (1 - τ) * w * (imEff nl m * T) := by ring
  rw [e1, add_comm ((1 - τ) * w * ys) x]
  nlinarith

end LS.AggregateLaborSupply
