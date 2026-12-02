/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISJobDestruction.Equilibrium
import PISLaborMarket.Capital

/-!
# §2.4: capital, and the cross-section of employed jobs

Pissarides, §2.4, pp. 57–58, (2.42)–(2.50). A job with productivity `x` has `px` efficiency
units and rents capital `pxk`; with a perfect second-hand market the job's net output is
`px[f(k) − (r + δ)k]`.

* `eq_2_42`, `eq_2_43`: the value equation (2.42) is the no-capital equation with output
  `px[f(k) − (r + δ)k]`, and maximising the job value over `k` gives `f′(k) = r + δ`
  (Chapter 1's `eq_1_28`).
* `eq_2_44`, `eq_2_45`, `eq_2_46`, `eq_2_47`, `eq_2_48`: the wage, the affine and option-value
  forms of the job value, and the job creation and job destruction conditions with capital.
* `capital_JCJD_iff`, `capital_existsUnique`: (2.47)–(2.48) are (2.14)–(2.15) with `c` replaced by
  `c/y` and `p` by `py`, `y = f(k) − (r + δ)k`; so the `(R, θ)` block has a unique solution
  ("the properties of the key block of equations ... are still the same as in figure 2.1").
* `capital_crossSection`, `capital_stationary_iff`: the steady-state distribution of
  idiosyncratic productivity across employed jobs. New jobs start at `x = 1` and a shock redraws
  `x` from `G`; the flow balance of every set `B` of productivities is stationary iff the
  employed jobs have mass `G(R)(1 − u)` at `x = 1` (jobs not yet hit by a shock) plus
  `(1 − u)G` restricted to `(R, 1]`.
* `capital_crossSection_integral`, `capital_crossSection_mass`: integrals against it; total
  employment is `1 − u`.
* `eq_2_49_corrected`, `eq_2_50_corrected`: aggregate capital and output are
  `K = L(1 − u)pk[G(R) + ∫_R^1 x dG(x)]` and `Y = L(1 − u)pf(k)[G(R) + ∫_R^1 x dG(x)]`;
  `eq_2_49_50_printed_false`, `eq_2_49_counterexample`: the printed (2.49)–(2.50), without the
  term `G(R)`, are wrong whenever `G(R) > 0`.

Correction: (2.49)–(2.50) omit the atom `G(R)(1 − u)` of jobs at `x = 1`.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (2.42), p. 57: `r[J(x) + pxk] = px[f(k) − δk] − w(x) + λ∫J dG − λJ(x)` iff
`rJ(x) = px[f(k) − (r + δ)k] − w(x) + λ∫J dG − λJ(x)` (the no-capital equation (2.4) with output
`px[f(k) − (r + δ)k]`). -/
theorem eq_2_42 {r lam δ p x k fk w J IJ : ℝ} :
    r * (J + p * x * k) = p * x * (fk - δ * k) - w + lam * IJ - lam * J ↔
      r * J = p * x * (fk - (r + δ) * k) - w + lam * IJ - lam * J := by
  constructor <;> intro h <;> linarith

/-- Pissarides, (2.43), p. 57: "Maximization of job value with respect to capital gives the
familiar condition `f′(k) = r + δ`": for `f` concave with derivative `f′` on `k > 0`, `px > 0`
and `r + λ > 0`, `k₀ > 0` maximises `J = (px[f(k) − (r + δ)k] − w + λ∫J dG)/(r + λ)` iff
`f′(k₀) = r + δ` (Chapter 1's `eq_1_28`). -/
theorem eq_2_43 {f f' : ℝ → ℝ} {r lam δ p x w IJ k₀ : ℝ} (hrl : 0 < r + lam) (hpx : 0 < p * x)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) f) (hd : ∀ k > 0, HasDerivAt f (f' k) k) (hk₀ : 0 < k₀) :
    (∀ k > 0, (p * x * (f k - (r + δ) * k) - w + lam * IJ) / (r + lam) ≤
        (p * x * (f k₀ - (r + δ) * k₀) - w + lam * IJ) / (r + lam)) ↔ f' k₀ = r + δ := by
  have h := Pissarides.LaborMarket.eq_1_28 (δ := δ) (w := w - lam * IJ) hrl hpx hconc hd hk₀
  have e : ∀ a : ℝ, a - w + lam * IJ = a - (w - lam * IJ) := fun a => by ring
  simp only [e]
  exact h

/-- Pissarides, (2.44), p. 57: "the wage-sharing rule gives the wage equation
`w(x) = (1 − β)z + βpx[f(k) − (r + δ)k] + βpcθ`" (from (2.42), (2.5), (2.6) with `V = 0` and
(2.9)). -/
theorem eq_2_44 {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W w : ℝ → ℝ}
    {r lam β p c z θ R U x y : ℝ} (hβ1 : β < 1) (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h42 : r * J x = p * x * y - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h5 : r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U - lam * W x)
    (h6 : ∀ s, W s - U = β * (J s + W s - 0 - U)) (h9 : r * U = z + β / (1 - β) * p * c * θ) :
    w x = (1 - β) * z + β * p * x * y + β * p * c * θ := by
  rw [values_wage_gen (Y := fun x => p * x * y) hβ1 hJ h42 h5 h6 h9]
  ring

/-- Pissarides, (2.45), p. 57: "When this is substituted into (2.42) and use is made of the job
destruction condition, we get `(r + λ)J(x) = (1 − β)p(x − R)[f(k) − (r + δ)k]`." -/
theorem eq_2_45 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam β p c z θ R x y : ℝ}
    (hx : r * J x = p * x * y - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (hR : r * J R = p * R * y - w R + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J R)
    (hwx : w x = (1 - β) * z + β * p * x * y + β * p * c * θ)
    (hwR : w R = (1 - β) * z + β * p * R * y + β * p * c * θ) (hJR : J R = 0) :
    (r + lam) * J x = (1 - β) * p * (x - R) * y := by
  have e1 := values_eq_2_11_gen (Y := fun x => p * x * y) (β := β) (p := p) (c := c) (z := z)
    (θ := θ) hx (by rw [hwx]; ring)
  have e2 := values_eq_2_11_gen (Y := fun x => p * x * y) (β := β) (p := p) (c := c) (z := z)
    (θ := θ) hR (by rw [hwR]; ring)
  rw [values_eq_2_12_gen (Y := fun x => p * x * y) e1 e2 hJR]
  ring

/-- Pissarides, (2.46), p. 58: "Therefore (2.42) becomes `(r + λ)J(x) =
(1 − β)p[f(k) − (r + δ)k][x + (λ/(r + λ))∫_R^1 (s − R)dG(s)] − (1 − β)z − βpcθ`" (from (2.42)
with the wage (2.44) and (2.45) for all `s`). -/
theorem eq_2_46 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam β p c z θ R x y : ℝ} (hrl : r + lam ≠ 0)
    (hx : r * J x = p * x * y - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (hwx : w x = (1 - β) * z + β * p * x * y + β * p * c * θ)
    (h45 : ∀ s, (r + lam) * J s = (1 - β) * p * (s - R) * y) :
    (r + lam) * J x = (1 - β) * p * y * (x + lam / (r + lam) * jd_Phi μ R) - (1 - β) * z -
      β * p * c * θ := by
  have h45' : ∀ s, (r + lam) * J s = (1 - β) * (p * y) * (s - R) := fun s => by
    rw [h45 s]; ring
  rw [values_int_J hrl h45', hwx] at hx
  linear_combination hx

/-- Pissarides, (2.47), p. 58: "The job creation condition, which as before satisfies (2.8), is
derived from (2.45), and it is `(1 − β)((1 − R)/(r + λ))[f(k) − (r + δ)k] = c/q(θ)`." -/
theorem eq_2_47 {J₁ r lam β p c R qθ y : ℝ} (hp : p ≠ 0) (hrl : r + lam ≠ 0) (hq : qθ ≠ 0)
    (h45 : (r + lam) * J₁ = (1 - β) * p * (1 - 1 * R) * y) (h8 : J₁ = p * c / qθ) :
    (1 - β) * ((1 - R) / (r + lam)) * y = c / qθ := by
  rw [h8] at h45
  field_simp
  field_simp at h45
  linear_combination -h45

/-- Pissarides, (2.48), p. 58: "The job destruction condition is derived from (2.46):
`[f(k) − (r + δ)k][R + (λ/(r + λ))∫_R^1 (s − R)dG(s)] = z/p + βcθ/(1 − β)`." -/
theorem eq_2_48 {μ : Measure ℝ} {r lam β p c z θ R y : ℝ} (hp : p ≠ 0) (hβ1 : β < 1)
    (h46 : (r + lam) * 0 = (1 - β) * p * y * (R + lam / (r + lam) * jd_Phi μ R) - (1 - β) * z -
      β * p * c * θ) :
    y * (R + lam / (r + lam) * jd_Phi μ R) = z / p + β / (1 - β) * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [mul_zero] at h46
  have e : y * (R + lam / (r + lam) * jd_Phi μ R) - (z / p + β / (1 - β) * c * θ) =
      ((1 - β) * p * y * (R + lam / (r + lam) * jd_Phi μ R) - (1 - β) * z - β * p * c * θ) /
        ((1 - β) * p) := by
    field_simp
    ring
  rw [← h46, zero_div] at e
  linarith

/-- Pissarides, p. 58: "comparison with (2.15) shows that the only generalization is that
productivity is multiplied by `f(k) − (r + δ)k`": with `y = f(k) − (r + δ)k > 0` and `p > 0`,
(2.47)–(2.48) hold iff (2.14)–(2.15) hold with hiring cost `c/y` and productivity `py`. -/
theorem capital_JCJD_iff {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z R θ y : ℝ} (hp : 0 < p)
    (hy : 0 < y) (hβ1 : β < 1) :
    ((1 - β) * ((1 - R) / (r + lam)) * y = c / q θ ∧
        y * (R + lam / (r + lam) * jd_Phi μ R) = z / p + β / (1 - β) * c * θ) ↔
      (equilibrium_JC q r lam β (c / y) R θ ∧ equilibrium_JD μ r lam β (p * y) (c / y) z R θ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [equilibrium_JD_iff]
  unfold equilibrium_JC
  constructor
  · rintro ⟨h1', h2'⟩
    constructor
    · rw [div_div, mul_comm y, ← div_div, ← h1']; field_simp
    · have : R + lam / (r + lam) * jd_Phi μ R = (z / p + β / (1 - β) * c * θ) / y := by
        rw [← h2']; field_simp
      rw [this]; field_simp
  · rintro ⟨h1', h2'⟩
    constructor
    · rw [show c / q θ = c / y / q θ * y by field_simp, ← h1']; ring
    · rw [h2']; field_simp

/-- Pissarides, p. 58: "the properties of the key block of equations, for job creation and job
destruction, are still the same as in figure 2.1": under the hypotheses of
`equilibrium_existsUnique` (with `z < py`), with `y = f(k) − (r + δ)k > 0`, (2.47)–(2.48) have
exactly one solution `(R, θ)` with `θ > 0`. -/
theorem capital_existsUnique {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z y : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p) (hy : 0 < y)
    (hzp : z / (p * y) < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Filter.Tendsto q (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop) :
    ∃! x : ℝ × ℝ, 0 < x.2 ∧ (1 - β) * ((1 - x.1) / (r + lam)) * y = c / q x.2 ∧
      y * (x.1 + lam / (r + lam) * jd_Phi μ x.1) = z / p + β / (1 - β) * c * x.2 := by
  obtain ⟨x, hx, hu⟩ := equilibrium_existsUnique (p := p * y) (z := z) h1 hint hr hlam hβ0 hβ1
    (div_pos hc hy) hzp hq hanti hcont hinada
  refine ⟨x, ⟨hx.1, (capital_JCJD_iff hp hy hβ1).mpr hx.2⟩, fun x' hx' => hu x' ?_⟩
  exact ⟨hx'.1, (capital_JCJD_iff hp hy hβ1).mp hx'.2⟩

/-- Pissarides, p. 58 (the employed jobs behind (2.49)–(2.50)): the steady-state measure of
idiosyncratic productivity across employed jobs, `(1 − u)G(R)δ_1 + (1 − u)G|_{(R, 1]}`. -/
noncomputable def capital_crossSection (μ : Measure ℝ) (R u : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 - u) * jd_G μ R) • Measure.dirac 1 +
    ENNReal.ofReal (1 - u) • μ.restrict (Set.Ioi R)

/-- Pissarides, pp. 38–40 and 58 (stationarity of the cross-section): new jobs (flow `θq(θ)u`)
start at `x = 1`; every employed job is hit at rate `λ` and redrawn from `G`, continuing iff the
new `x` exceeds `R`. A measure `ν` of employed jobs has stationary flows into and out of every set
`B` of productivities, `θq(θ)u·δ_1(B) + λ(1 − u)μ(B ∩ (R, 1]) = λν(B)`, iff `ν` is
`capital_crossSection μ R u`, when `u` is the steady state `θq(θ)u = λG(R)(1 − u)` (with
`λ > 0`). -/
theorem capital_stationary_iff {μ : Measure ℝ} {ν : Measure ℝ} {lam f R u : ℝ} (hlam : 0 < lam)
    (hss : f * u = lam * jd_G μ R * (1 - u)) :
    (∀ B : Set ℝ, MeasurableSet B → ENNReal.ofReal (f * u) * Measure.dirac 1 B +
        ENNReal.ofReal (lam * (1 - u)) * μ (B ∩ Set.Ioi R) = ENNReal.ofReal lam * ν B) ↔
      ν = capital_crossSection μ R u := by
  have hG : 0 ≤ jd_G μ R := measureReal_nonneg
  have hl0 : ENNReal.ofReal lam ≠ 0 := by simp [hlam]
  have key : ∀ B : Set ℝ, MeasurableSet B → ENNReal.ofReal (f * u) * Measure.dirac 1 B +
      ENNReal.ofReal (lam * (1 - u)) * μ (B ∩ Set.Ioi R) =
      ENNReal.ofReal lam * capital_crossSection μ R u B := by
    intro B hB
    rw [capital_crossSection, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply hB, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul hlam.le, hss]
    congr 2
    ring_nf
  constructor
  · intro h
    ext B hB
    have := (h B hB).symm.trans (key B hB)
    exact (ENNReal.mul_right_inj hl0 ENNReal.ofReal_ne_top).mp this
  · rintro rfl
    exact key

/-- Integrals against the cross-section: for `f` integrable for `G` and `u ≤ 1`,
`∫ f dν = (1 − u)G(R)f(1) + (1 − u)∫_R^1 f dG`. -/
theorem capital_crossSection_integral {μ : Measure ℝ} {R u : ℝ} (hu1 : u ≤ 1) {f : ℝ → ℝ}
    (hf : Integrable f μ) :
    ∫ x, f x ∂capital_crossSection μ R u =
      (1 - u) * jd_G μ R * f 1 + (1 - u) * ∫ x in Set.Ioi R, f x ∂μ := by
  have hG : 0 ≤ jd_G μ R := measureReal_nonneg
  unfold capital_crossSection
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (mul_nonneg (by linarith) hG), ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul, smul_eq_mul]
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact hf.integrableOn.smul_measure ENNReal.ofReal_ne_top

/-- Pissarides, p. 58: total employment in the cross-section is `1 − u`
(`G(R)(1 − u)` at `x = 1` plus `(1 − G(R))(1 − u)` on `(R, 1]`). -/
theorem capital_crossSection_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] {R u : ℝ}
    (hu1 : u ≤ 1) : (capital_crossSection μ R u).real Set.univ = 1 - u := by
  have h := capital_crossSection_integral (μ := μ) (R := R) hu1 (f := fun _ => (1 : ℝ))
    (integrable_const 1)
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
  rw [h]
  have := distribution_G_add μ R
  linear_combination (1 - u) * this

/-- Pissarides, (2.49), p. 58, corrected: with capital `pxk` in a job of productivity `x`,
aggregate capital over the steady-state cross-section of employed jobs (labour force `L`) is
`K = L(1 − u)pk[G(R) + ∫_R^1 x dG(x)]`. -/
theorem eq_2_49_corrected {μ : Measure ℝ} (hint : Integrable (fun s => s) μ) {L R u p k : ℝ}
    (hu1 : u ≤ 1) :
    L * ∫ x, p * x * k ∂capital_crossSection μ R u =
      L * (1 - u) * p * k * (jd_G μ R + ∫ x in Set.Ioi R, x ∂μ) := by
  have hf : Integrable (fun x => p * x * k) μ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hint.const_mul (p * k)
  rw [capital_crossSection_integral hu1 hf]
  have e : ∫ x in Set.Ioi R, p * x * k ∂μ = p * k * ∫ x in Set.Ioi R, x ∂μ := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e]
  ring

/-- Pissarides, (2.50), p. 58, corrected: aggregate output over the cross-section of employed
jobs is `Y = L(1 − u)pf(k)[G(R) + ∫_R^1 x dG(x)]`. -/
theorem eq_2_50_corrected {μ : Measure ℝ} (hint : Integrable (fun s => s) μ) {L R u p fk : ℝ}
    (hu1 : u ≤ 1) :
    L * ∫ x, p * x * fk ∂capital_crossSection μ R u =
      L * (1 - u) * p * fk * (jd_G μ R + ∫ x in Set.Ioi R, x ∂μ) :=
  eq_2_49_corrected hint hu1

/-- Pissarides, (2.49)–(2.50), p. 58, as printed: `K = L(1 − u)pk∫_R^1 x dG(x)` and
`Y = L(1 − u)pf(k)∫_R^1 x dG(x)` differ from the aggregates over the cross-section by
`L(1 − u)pkG(R)` (resp. `L(1 − u)pf(k)G(R)`), so they are wrong whenever `L, p, k > 0`,
`u < 1` and `G(R) > 0` (the jobs still at `x = 1` are omitted). -/
theorem eq_2_49_50_printed_false {μ : Measure ℝ} (hint : Integrable (fun s => s) μ)
    {L R u p k : ℝ} (hL : 0 < L) (hu1 : u < 1) (hp : 0 < p) (hk : 0 < k) (hG : 0 < jd_G μ R) :
    L * (1 - u) * p * k * ∫ x in Set.Ioi R, x ∂μ ≠
      L * ∫ x, p * x * k ∂capital_crossSection μ R u := by
  rw [eq_2_49_corrected hint hu1.le]
  intro h
  have : 0 < L * (1 - u) * p * k * jd_G μ R := by
    have : 0 < 1 - u := by linarith
    positivity
  nlinarith

/-- Pissarides, (2.49), p. 58, counterexample: with `G = ½δ_{1/2} + ½δ_1` and `R = 3/4`, every
employed job has `x = 1`, so `K = L(1 − u)pk`; the printed formula gives `L(1 − u)pk/2`. -/
theorem eq_2_49_counterexample {L u p k : ℝ} (hu1 : u ≤ 1) :
    L * ∫ x, p * x * k ∂capital_crossSection (distribution_twoPoint (1 / 2) (1 / 2)) (3 / 4) u =
        L * (1 - u) * p * k ∧
      L * (1 - u) * p * k *
        ∫ x in Set.Ioi (3 / 4), x ∂distribution_twoPoint (1 / 2) (1 / 2) =
          L * (1 - u) * p * k / 2 := by
  obtain ⟨-, -, hint, -, hG, -, -, hI, -⟩ := distribution_twoPoint_facts (a := 1 / 2) (w := 1 / 2)
    (R := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [eq_2_49_corrected hint hu1, hG, hI]; ring
  · rw [hI]; ring

end Pissarides.JobDestruction
