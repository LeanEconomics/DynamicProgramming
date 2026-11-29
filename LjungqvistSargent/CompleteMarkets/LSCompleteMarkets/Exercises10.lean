/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.HeterogeneousBeliefs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Exercises 8.22 and 8.23: heterogeneous beliefs again; the recursive Pareto problem

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.22–8.23, pp. 323–325.

Exercise 8.22 (two log consumers with i.i.d. beliefs `αⁱ`, weights `λ, 1 − λ`; consumer 2 knows
the truth, consumer 1 does not):
* (a) the Pareto allocation `ls_logAlloc` gives
  `c²_t = (1 − λ)L²_t/(λ + (1 − λ)L²_t) · y_t`, `L²_t = π²_t/π¹_t` (`exercise_8_22_a`);
* (b) Arrow prices `Q̃(s'|sᵗ) = q⁰_{t+1}/q⁰_t` with `q⁰_t = βᵗ(λπ¹_t + (1 − λ)π²_t)/y_t` are
  `Q̃ = β (y_t/y(s')) (σ¹_t α¹(s') + σ²_t α²(s'))`, `σⁱ_t = cⁱ_t/y_t` the consumption shares
  (`exercise_8_22_b`);
* (c)–(d) almost surely `c¹_t → 0` (Appendix B) and
  `Q̃(s'|sᵗ) − β (y_t/y(s')) α²(s') → 0`: in the tail, prices are those of a representative
  consumer with the true beliefs (`exercise_8_22_c`). The sense is almost-sure convergence on
  the i.i.d. path space; the assumptions are `α² = ` truth, `α¹ ≠ α²`, both positive, `y > 0`.

Exercise 8.23 (the recursive Pareto problem of §8.12 with beliefs `Π¹, Π²`):
* (d) the first-order conditions: the derivative of the Lagrangian in `c_s` is
  `−u₂'(1 − c_s)Π²_s + θ u₁'(c_s)Π¹_s` and in `w_s` it is `βP'(w_s)Π²_s + θβΠ¹_s`
  (`exercise_8_23_d`), so they read `u₂'(1 − c_s)/u₁'(c_s) = θ Π¹_s/Π²_s` and
  `P'(w_s) = −θ Π¹_s/Π²_s`;
* (e) with `P` strictly concave (`P'` strictly decreasing) and `u₁', u₂'` positive and strictly
  decreasing, both `c_s` and `w_s` are strictly increasing in the likelihood ratio `Π¹_s/Π²_s`
  (`exercise_8_23_e`); with the envelope condition `P'(v) = −θ`, states with `Π¹_s/Π²_s > 1` get
  `w_s > v` and states with `Π¹_s/Π²_s < 1` get `w_s < v` (`exercise_8_23_e_envelope`).
* (f) Promised values drift towards the consumer who assigns the higher probability to the
  realised state; along the truth this is the mechanism of Appendix B (narrative, see
  `ls_blume_easley`).

Correction. Exercise 8.23(c) prints the sum as `Σ_{i=s}^S`; it is `Σ_{s=1}^S`.
-/

namespace LS.CompleteMarkets

open MeasureTheory Filter Topology Finset Real

variable {S : Type*} [Fintype S]

omit [Fintype S] in
/-- LS, Exercise 8.22(a), p. 324: in the two-consumer logarithmic allocation with weights
`λ, 1 − λ`, consumer 2 consumes `(1 − λ)L/(λ + (1 − λ)L) · y_t` with `L = π²_t/π¹_t`. -/
theorem exercise_8_22_a {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {bel : Fin 2 → S → ℝ}
    (hbel : ∀ i s, 0 < bel i s) (Y : S → ℝ) (t : ℕ) (ω : ℕ → S) :
    ls_logAlloc ![lam, 1 - lam] bel Y 1 t ω =
      (1 - lam) * (ls_histProb (bel 1) t ω / ls_histProb (bel 0) t ω) /
        (lam + (1 - lam) * (ls_histProb (bel 1) t ω / ls_histProb (bel 0) t ω)) * Y (ω t) := by
  have h0 := ls_histProb_pos (hbel 0) t ω
  have h1 := ls_histProb_pos (hbel 1) t ω
  have : 0 < 1 - lam := by linarith
  simp only [ls_logAlloc, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

/-- LS, Exercise 8.22(b), p. 324: with i.i.d. beliefs, `πⁱ_{t+1} = πⁱ_t αⁱ(s')`, the Arrow price
`Q̃ = q⁰_{t+1}/q⁰_t`, `q⁰_t = βᵗ(λπ¹_t + (1 − λ)π²_t)/y_t`, equals
`β (y_t/y') (σ¹ α¹(s') + σ² α²(s'))` with the shares `σ¹ = λπ¹_t/(λπ¹_t + (1 − λ)π²_t)`,
`σ² = 1 − σ¹`. -/
theorem exercise_8_22_b {β lam p1 p2 a1 a2 yt y' : ℝ} (hβ : 0 < β) (hl0 : 0 < lam)
    (hl1 : lam < 1) (hp1 : 0 < p1) (hp2 : 0 < p2) (hyt : 0 < yt) (hy' : 0 < y') (t : ℕ) :
    β ^ (t + 1) * (lam * (p1 * a1) + (1 - lam) * (p2 * a2)) / y' /
        (β ^ t * (lam * p1 + (1 - lam) * p2) / yt) =
      β * (yt / y') * (lam * p1 / (lam * p1 + (1 - lam) * p2) * a1 +
        (1 - lam) * p2 / (lam * p1 + (1 - lam) * p2) * a2) := by
  have : 0 < 1 - lam := by linarith
  have hd : 0 < lam * p1 + (1 - lam) * p2 := by positivity
  rw [pow_succ]
  field_simp

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- LS, Exercise 8.22(c)–(d), p. 324: if consumer 2's beliefs are the truth and consumer 1's are
not, then almost surely the Arrow prices converge to those of a representative consumer with the
true beliefs: `Q̃_t(s'|sᵗ) − β (y_t/y(s')) α²(s') → 0`, where
`Q̃_t = β (y_t/y(s')) (σ¹_t α¹(s') + σ²_t α²(s'))` and `σⁱ_t = cⁱ_t/y_t`. -/
theorem exercise_8_22_c (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∀ s, 0 < μ.real {s})
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {bel : Fin 2 → S → ℝ} (hbel : ∀ i s, 0 < bel i s)
    (hbel1 : ∀ i, ∑ s, bel i s = 1) (htrue : bel 1 = fun s ↦ μ.real {s})
    (hwrong : bel 0 ≠ fun s ↦ μ.real {s}) {Y : S → ℝ} (hY : ∀ s, 0 < Y s) {β : ℝ} (s' : S) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t ↦ β * (Y (ω t) / Y s') *
          (ls_logAlloc ![lam, 1 - lam] bel Y 0 t ω / Y (ω t) * bel 0 s' +
            ls_logAlloc ![lam, 1 - lam] bel Y 1 t ω / Y (ω t) * bel 1 s') -
          β * (Y (ω t) / Y s') * bel 1 s') atTop (𝓝 0) := by
  have hlam : ∀ i, 0 < (![lam, 1 - lam] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp <;> linarith
  filter_upwards [ls_logAlloc_wrong_beliefs_vanish μ hμ hlam hbel hbel1 hY 1 htrue 0 hwrong]
    with ω hω
  have hlim : Tendsto (fun t ↦ β * (bel 0 s' - bel 1 s') / Y s' *
      ls_logAlloc ![lam, 1 - lam] bel Y 0 t ω) atTop (𝓝 0) := by
    simpa using hω.const_mul (β * (bel 0 s' - bel 1 s') / Y s')
  refine hlim.congr fun t ↦ ?_
  have hfeas := ls_logAlloc_feasible hlam hbel Y t ω
  rw [Fin.sum_univ_two] at hfeas
  have hYt := hY (ω t)
  have hYs := hY s'
  have e1 : ls_logAlloc ![lam, 1 - lam] bel Y 1 t ω =
      Y (ω t) - ls_logAlloc ![lam, 1 - lam] bel Y 0 t ω := by linarith
  rw [e1]
  field_simp
  ring

/-- LS, Exercise 8.23(d), p. 325: the derivatives of the Lagrangian
`Σ_s [u₂(1 − c_s) + βP(w_s)]Π²_s + θ(Σ_s [u₁(c_s) + βw_s]Π¹_s − v)` in `c_s` and `w_s`. -/
theorem exercise_8_23_d {u1 u2 P : ℝ → ℝ} {du1 du2 dP β θ p1 p2 c w : ℝ}
    (h1 : HasDerivAt u1 du1 c) (h2 : HasDerivAt u2 du2 (1 - c)) (hP : HasDerivAt P dP w) :
    HasDerivAt (fun x ↦ (u2 (1 - x) + β * P w) * p2 + θ * ((u1 x + β * w) * p1))
        (-du2 * p2 + θ * du1 * p1) c ∧
      HasDerivAt (fun x ↦ (u2 (1 - c) + β * P x) * p2 + θ * ((u1 c + β * x) * p1))
        (β * dP * p2 + θ * β * p1) w := by
  constructor
  · have hin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) c := by
      simpa using (hasDerivAt_id c).const_sub 1
    have hc : HasDerivAt (fun x ↦ u2 (1 - x)) (du2 * -1) c := h2.comp c hin
    have := ((hc.add_const (β * P w)).mul_const p2).add
      (((h1.add_const (β * w)).mul_const p1).const_mul θ)
    convert this using 1; ring
  · have := (((hP.const_mul β).const_add (u2 (1 - c))).mul_const p2).add
      ((((hasDerivAt_id w).const_mul β).const_add (u1 c)).mul_const p1 |>.const_mul θ)
    convert this using 1
    · funext x; simp only [Pi.add_apply, id]
    · ring

/-- `c ↦ u₂'(1 − c)/u₁'(c)` is strictly increasing when `u₁', u₂'` are positive and strictly
decreasing on `(0, ∞)`, on `0 < c < 1`. -/
theorem ls_ex823_ratio_strictMono {du1 du2 : ℝ → ℝ} (hd1 : ∀ x, 0 < x → 0 < du1 x)
    (hd2 : ∀ x, 0 < x → 0 < du2 x)
    (ha1 : StrictAntiOn du1 (Set.Ioi 0)) (ha2 : StrictAntiOn du2 (Set.Ioi 0)) {c c' : ℝ}
    (hc : 0 < c) (hc' : c' < 1) (hcc : c < c') : du2 (1 - c) / du1 c < du2 (1 - c') / du1 c' := by
  have hc'0 : 0 < c' := hc.trans hcc
  have hc1 : c < 1 := hcc.trans hc'
  have e1 : du1 c' < du1 c := ha1 (Set.mem_Ioi.mpr hc) (Set.mem_Ioi.mpr hc'0) hcc
  have e2 : du2 (1 - c) < du2 (1 - c') :=
    ha2 (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have p1 := hd1 c hc
  have p1' := hd1 c' hc'0
  have p2 := hd2 (1 - c) (by linarith)
  rw [div_lt_div_iff₀ p1 p1']
  nlinarith

/-- LS, Exercise 8.23(e), p. 325: if the first-order conditions
`u₂'(1 − c_s)/u₁'(c_s) = θ r_s` and `P'(w_s) = −θ r_s` (`r_s = Π¹_s/Π²_s`, `θ > 0`) hold at two
states with `r_s < r_{s'}`, with `P'` strictly decreasing and `u₁', u₂'` positive and strictly
decreasing, then `c_s < c_{s'}` and `w_s < w_{s'}`. -/
theorem exercise_8_23_e {du1 du2 dP : ℝ → ℝ} (hd1 : ∀ x, 0 < x → 0 < du1 x)
    (hd2 : ∀ x, 0 < x → 0 < du2 x)
    (ha1 : StrictAntiOn du1 (Set.Ioi 0)) (ha2 : StrictAntiOn du2 (Set.Ioi 0))
    (hP : StrictAnti dP) {θ r r' c c' w w' : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hc1 : c < 1)
    (hc' : 0 < c') (hfc : du2 (1 - c) / du1 c = θ * r)
    (hfc' : du2 (1 - c') / du1 c' = θ * r') (hfw : dP w = -(θ * r)) (hfw' : dP w' = -(θ * r'))
    (hrr : r < r') : c < c' ∧ w < w' := by
  constructor
  · by_contra h
    replace h := not_lt.mp h
    rcases h.eq_or_lt with h | h
    · subst h; nlinarith
    · have := ls_ex823_ratio_strictMono hd1 hd2 ha1 ha2 hc' hc1 h
      nlinarith
  · by_contra h
    replace h := not_lt.mp h
    have := hP.antitone h
    nlinarith

/-- LS, Exercise 8.23(e), p. 325, with the envelope condition `P'(v) = −θ`: a state with
`Π¹_s/Π²_s > 1` gets a continuation value `w_s > v`, one with `Π¹_s/Π²_s < 1` gets `w_s < v`
(`P'` strictly decreasing, `θ > 0`). -/
theorem exercise_8_23_e_envelope {dP : ℝ → ℝ} (hP : StrictAnti dP) {θ r v w : ℝ} (hθ : 0 < θ)
    (henv : dP v = -θ) (hfw : dP w = -(θ * r)) : (1 < r → v < w) ∧ (r < 1 → w < v) := by
  constructor
  · intro hr
    by_contra h; replace h := not_lt.mp h
    have := hP.antitone h
    nlinarith
  · intro hr
    by_contra h; replace h := not_lt.mp h
    have := hP.antitone h
    nlinarith

end LS.CompleteMarkets
