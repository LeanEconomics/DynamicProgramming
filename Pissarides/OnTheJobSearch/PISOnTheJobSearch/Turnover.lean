/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISJobDestruction.Equilibrium

/-!
# §4.1: exogenous labour turnover

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.1, pp. 95–103. The model of
Chapter 2 with three exogenous flows: entry into the labour force (into unemployment) at rate
`b`, exit (retirement) from employment and unemployment at rate `d`, and quits into
unemployment at rate `λ₀`.

* `eq_4_2`, `eq_4_3`: from the flow equation (4.1) for total unemployment `uL` and labour-force
  growth `L̇/L = b − d`, the unemployment rate satisfies
  `u̇ = [λG(R) + λ₀ + b](1 − u) − θq(θ)u` (a genuine `HasDerivAt` statement for `u = U/L`).
* `eq_4_3_solution`, `eq_4_3_unique`, `eq_4_3_converges`, `eq_4_4`: the explicit solution, its
  uniqueness, global convergence, and the steady state (4.4) (Pissarides Chapter 1's
  `eq_1_3_*`, `eq_1_5`).
* `turnover_beveridge_shift`, `turnover_retirement_differential`: entry and quits shift the
  Beveridge curve out; retirement does not enter (4.3); if retirement from unemployment is
  faster than from employment the steady state is lower (p. 98).
* `eq_4_6`, `eq_4_11`, `eq_4_12`, `eq_4_13`, `eq_4_14`, `eq_4_15`: free entry, the wage
  `w(x) = (1 − β)z + βp(x + cθ)` derived from the value equations (4.7)–(4.10) with the extra
  terms in `λ₀` and `d`, the job value, the reservation property, and the job creation and
  destruction conditions; `turnover_JC_iff`, `turnover_JD_iff`: these are Chapter 2's (2.14) and
  (2.15) with the discount rate `r` replaced by `r + λ₀ + d`, so `turnover_existsUnique` follows
  from Chapter 2.
* `turnover_entry`: the entry rate changes neither `θ` nor `R` nor wages, and raises `u` and
  `v = θu` in the same proportion (p. 100).
* `turnover_theta_discount`: a higher effective discount rate (higher `d`, `λ₀` or `r`) lowers
  equilibrium tightness, globally (p. 101); `turnover_R_ambiguous`: its effect on `R` has either
  sign (two explicit equilibria); `turnover_u_mono`, `turnover_quits_u`: unemployment rises
  with `λ₀` whenever `R` does not fall (Figure 4.1).

Departures: the Nash sharing rule (4.10) is taken as the hypothesis `W(x) − U = βJ(x)/(1 − β)`
(Chapter 2's (2.6) with `V = 0`); `∫_R^1` is the integral over `(R, ∞)` against a probability
measure, as in Chapter 2.
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (4.2), p. 97: if total unemployment `U = uL` follows (4.1),
`d(uL)/dt = [λG(R) + λ₀](1 − u)L + bL − duL − θq(θ)uL`, then the unemployment rate `u = U/L`
satisfies `u̇ = [λG(R) + λ₀](1 − u) + b − du − θq(θ)u − uL̇/L` (for any labour-force path). -/
theorem eq_4_2 {L U : ℝ → ℝ} {lam GR lam0 b d f t L' : ℝ} (hL0 : L t ≠ 0)
    (hL : HasDerivAt L L' t)
    (hU : HasDerivAt U ((lam * GR + lam0) * (L t - U t) + b * L t - d * U t - f * U t) t) :
    HasDerivAt (fun s => U s / L s)
      ((lam * GR + lam0) * (1 - U t / L t) + b - d * (U t / L t) - f * (U t / L t) -
        U t / L t * (L' / L t)) t := by
  convert hU.div hL hL0 using 1
  field_simp

/-- Pissarides, (4.3), p. 97: with labour-force growth `L̇/L = b − d` (entry less exit), the
unemployment rate follows `u̇ = [λG(R) + λ₀ + b](1 − u) − θq(θ)u`; the exit rate `d` drops out. -/
theorem eq_4_3 {L U : ℝ → ℝ} {lam GR lam0 b d f t : ℝ} (hL0 : L t ≠ 0)
    (hL : HasDerivAt L ((b - d) * L t) t)
    (hU : HasDerivAt U ((lam * GR + lam0) * (L t - U t) + b * L t - d * U t - f * U t) t) :
    HasDerivAt (fun s => U s / L s)
      ((lam * GR + lam0 + b) * (1 - U t / L t) - f * (U t / L t)) t := by
  convert eq_4_2 hL0 hL hU using 1
  field_simp
  ring

/-- Pissarides, (4.3), p. 97: with `R`, `θ` constant, `u(t) = u* + (u₀ − u*)e^{−(s + f)t}` solves
`u̇ = s(1 − u) − fu` for the inflow rate `s = λG(R) + λ₀ + b` and `f = θq(θ)`. -/
theorem eq_4_3_solution (lam GR lam0 b f u₀ t : ℝ) (hs : lam * GR + lam0 + b + f ≠ 0) :
    HasDerivAt (fun s => (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f) +
        (u₀ - (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f)) *
          Real.exp (-(lam * GR + lam0 + b + f) * s))
      ((lam * GR + lam0 + b) * (1 - ((lam * GR + lam0 + b) / (lam * GR + lam0 + b + f) +
        (u₀ - (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f)) *
          Real.exp (-(lam * GR + lam0 + b + f) * t))) -
        f * ((lam * GR + lam0 + b) / (lam * GR + lam0 + b + f) +
          (u₀ - (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f)) *
            Real.exp (-(lam * GR + lam0 + b + f) * t))) t :=
  Pissarides.LaborMarket.eq_1_3_solution (lam * GR + lam0 + b) f u₀ t hs

/-- Pissarides, (4.3), p. 97: every solution of `u̇ = [λG(R) + λ₀ + b](1 − u) − θq(θ)u` on
`[0, ∞)` is the explicit one. -/
theorem eq_4_3_unique {lam GR lam0 b f : ℝ} {u : ℝ → ℝ} (hs : lam * GR + lam0 + b + f ≠ 0)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u ((lam * GR + lam0 + b) * (1 - u t) - f * u t) t) {t : ℝ}
    (ht : 0 ≤ t) :
    u t = (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f) +
      (u 0 - (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f)) *
        Real.exp (-(lam * GR + lam0 + b + f) * t) :=
  Pissarides.LaborMarket.eq_1_3_unique hs hu ht

/-- Pissarides, (4.3)–(4.4), pp. 97: with a positive inflow rate and `θq(θ) > 0`, every solution
of (4.3) converges to the steady state (4.4), monotonically in distance. -/
theorem eq_4_3_converges {lam GR lam0 b f : ℝ} {u : ℝ → ℝ} (hs : 0 < lam * GR + lam0 + b)
    (hf : 0 < f)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u ((lam * GR + lam0 + b) * (1 - u t) - f * u t) t) :
    Tendsto u atTop (𝓝 ((lam * GR + lam0 + b) / (lam * GR + lam0 + b + f))) ∧
      AntitoneOn (fun t => |u t - (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f)|)
        (Set.Ici 0) :=
  Pissarides.LaborMarket.eq_1_3_converges hs hf hu

/-- Pissarides, (4.4), p. 97: the steady state of (4.3) is
`u = (λG(R) + λ₀ + b)/(λG(R) + λ₀ + b + θq(θ))`, and it lies in `(0, 1)`. -/
theorem eq_4_4 {lam GR lam0 b f u : ℝ} (hs : 0 < lam * GR + lam0 + b) (hf : 0 < f) :
    ((lam * GR + lam0 + b) * (1 - u) = f * u ↔
        u = (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f)) ∧
      0 < (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f) ∧
        (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f) < 1 :=
  Pissarides.LaborMarket.eq_1_5 hs hf

/-- The steady-state unemployment rate `s/(s + f)` is strictly increasing in the inflow rate `s`
and strictly decreasing in the outflow rate `f` (for `s ≥ 0`, `f > 0`). -/
theorem turnover_u_mono {s s' f f' : ℝ} (hs : 0 ≤ s) (hf' : 0 < f') (hss : s ≤ s') (hff : f' ≤ f)
    (hstrict : s < s' ∨ (0 < s ∧ f' < f)) : s / (s + f) < s' / (s' + f') := by
  have h1 : 0 < s + f := by linarith
  have h2 : 0 < s' + f' := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  rcases hstrict with h | ⟨h0, h⟩
  · nlinarith
  · nlinarith

/-- Pissarides, p. 98: "The rate of quitting into unemployment and the entry rate shift the
Beveridge curve to the right. The retirement rate has no influence on the curve": at given
`R` and `θ` (with `θq(θ) > 0`), the steady state (4.4) is strictly increasing in `b` and in `λ₀`
(the exit rate `d` does not appear in (4.3)). -/
theorem turnover_beveridge_shift {lam GR lam0 lam0' b b' f : ℝ} (hlG : 0 ≤ lam * GR)
    (hlam0 : 0 ≤ lam0) (hb : 0 ≤ b) (hf : 0 < f) (h0 : lam0 ≤ lam0') (hbb : b ≤ b')
    (hne : lam0 < lam0' ∨ b < b') :
    (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f) <
      (lam * GR + lam0' + b') / (lam * GR + lam0' + b' + f) := by
  refine turnover_u_mono (by linarith) hf (by linarith) le_rfl (Or.inl ?_)
  rcases hne with h | h <;> linarith

/-- Pissarides, p. 98 (unequal retirement rates): with exit rate `d_u` from unemployment and
`d_e` from employment, (4.1) becomes `d(uL)/dt = [λG(R) + λ₀](1 − u)L + bL − d_u uL − θq(θ)uL`
and the labour force grows by `L̇ = bL − d_e(1 − u)L − d_u uL`, so the unemployment rate follows
`u̇ = [λG(R) + λ₀ + b](1 − u) − θq(θ)u − (d_u − d_e)u(1 − u)`. -/
theorem turnover_retirement_ode {L U : ℝ → ℝ} {lam GR lam0 b f du de t : ℝ} (hL0 : L t ≠ 0)
    (hL : HasDerivAt L (b * L t - de * (L t - U t) - du * U t) t)
    (hU : HasDerivAt U ((lam * GR + lam0) * (L t - U t) + b * L t - du * U t - f * U t) t) :
    HasDerivAt (fun s => U s / L s)
      ((lam * GR + lam0 + b) * (1 - U t / L t) - f * (U t / L t) -
        (du - de) * (U t / L t) * (1 - U t / L t)) t := by
  convert hU.div hL hL0 using 1
  field_simp
  ring

/-- Pissarides, p. 98: "If the rate of retirements from unemployment is higher than the rate of
retirements from employment, the average retirement rate shifts the Beveridge curve to the
left, implying lower equilibrium unemployment rate at given vacancy rate": for inflow rate
`s > 0`, `θq(θ) = f > 0` and `d_u > d_e`, every steady state `u ∈ [0, 1]` of
`turnover_retirement_ode` lies strictly below `s/(s + f)`, the Beveridge curve (4.4). -/
theorem turnover_retirement_differential {s f du de u : ℝ} (hs : 0 < s) (hf : 0 < f)
    (hd : de < du) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hss : s * (1 - u) - f * u - (du - de) * u * (1 - u) = 0) : u < s / (s + f) := by
  have hsf : 0 < s + f := by linarith
  rw [lt_div_iff₀ hsf]
  by_contra h
  have h' : s ≤ u * (s + f) := not_lt.mp h
  have hp : 0 ≤ (du - de) * u * (1 - u) := by
    have := mul_nonneg hu0 (sub_nonneg.mpr hu1)
    nlinarith
  have e1 : s * (1 - u) - f * u = 0 := by nlinarith
  have e2 : (du - de) * u * (1 - u) = 0 := by linarith
  have hu : u = s / (s + f) := by rw [eq_div_iff hsf.ne']; linarith
  have hu0' : 0 < u := by rw [hu]; positivity
  have hu1' : u < 1 := by rw [hu, div_lt_one hsf]; linarith
  have : 0 < (du - de) * u * (1 - u) :=
    mul_pos (mul_pos (by linarith) hu0') (by linarith)
  linarith

/-- Pissarides, (4.5)–(4.6), p. 98: with `V = 0`, the vacancy equation
`rV = −pc + q(θ)[J(1) − V]` holds iff `J(1) = pc/q(θ)` (Chapter 2's (2.8)). -/
theorem eq_4_6 {r p c qθ J₁ : ℝ} (hq : qθ ≠ 0) :
    r * 0 = -(p * c) + qθ * (J₁ - 0) ↔ J₁ = p * c / qθ :=
  Pissarides.JobDestruction.eq_2_8 hq

/-- Pissarides, (4.9)–(4.10), p. 99: `rU = z + θq(θ)[W(1) − U] − dU`, the sharing rule (4.10) at
`x = 1` and free entry (4.6) give `(r + d)U = z + βpcθ/(1 − β)`. -/
theorem turnover_rU {r d β p c z θ qθ U J₁ W₁ : ℝ} (hβ1 : β < 1) (hq : qθ ≠ 0)
    (h9 : r * U = z + θ * qθ * (W₁ - U) - d * U) (h10 : W₁ - U = β / (1 - β) * J₁)
    (h6 : J₁ = p * c / qθ) : (r + d) * U = z + β / (1 - β) * p * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [h10, h6] at h9
  field_simp at h9 ⊢
  linarith

/-- Pissarides, (4.11), p. 99: "By straightforward substitutions, we find that the Nash wage
equation once again shares the job surplus in fixed proportions ... `w(x) = (1 − β)z +
βp(x + cθ)`": from the firm's value (4.7), the worker's value (4.8), the value of unemployment
(4.9), the sharing rule (4.10) and free entry (4.6). The quit and exit rates cancel. -/
theorem eq_4_11 {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W w : ℝ → ℝ}
    {r lam lam0 d β p c z θ qθ R U x : ℝ} (hβ1 : β < 1) (hq : qθ ≠ 0)
    (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h7 : r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - (lam + lam0 + d) * J x)
    (h8 : r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ - (lam + lam0 + d) * W x +
      (lam * jd_G μ R + lam0) * U)
    (h9 : r * U = z + θ * qθ * (W 1 - U) - d * U)
    (h10 : ∀ s, W s - U = β / (1 - β) * J s) (h6 : J 1 = p * c / qθ) :
    w x = (1 - β) * z + β * p * (x + c * θ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have h10' : ∀ s, (1 - β) * (W s - U) = β * J s := fun s => by
    rw [h10 s]; field_simp
  have hIW := Pissarides.JobDestruction.values_int_W hJ h10'
  have hG := Pissarides.JobDestruction.distribution_G_add μ R
  have hU := turnover_rU hβ1 hq h9 (h10 1) h6
  have hU' : (1 - β) * ((r + d) * U) = (1 - β) * z + β * p * c * θ := by
    rw [hU]; field_simp
  linear_combination (-(1 - β)) * h8 + β * h7 + (r + lam + lam0 + d) * h10' x - lam * hIW -
    lam * (1 - β) * U * hG + hU'

/-- Pissarides, (4.12), p. 99: substituting the wage (4.11) into (4.7),
`(r + λ + λ₀ + d)J(x) = (1 − β)(px − z) − βpcθ + λ∫_R^1 J(s)dG(s)`. -/
theorem eq_4_12 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam lam0 d β p c z θ R x : ℝ}
    (h7 : r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - (lam + lam0 + d) * J x)
    (h11 : w x = (1 - β) * z + β * p * (x + c * θ)) :
    (r + lam + lam0 + d) * J x = (1 - β) * (p * x - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ := by
  rw [h11] at h7
  linear_combination h7

/-- Pissarides, (4.13), p. 100: "Jobs with idiosyncratic productivity `x < R` are destroyed, with
`R` satisfying `J(R) = 0`. ... `J(x) = (1 − β)p(x − R)/(r + λ + λ₀ + d)`"; for `p > 0`, `β < 1` and
`r + λ + λ₀ + d > 0` the job value is strictly increasing, so the reservation property holds:
`J(x) ≥ 0 ↔ x ≥ R`. -/
theorem eq_4_13 {μ : Measure ℝ} {J : ℝ → ℝ} {r lam lam0 d β p c z θ R : ℝ} (hp : 0 < p)
    (hβ1 : β < 1) (hrl : 0 < r + lam + lam0 + d)
    (h12 : ∀ x, (r + lam + lam0 + d) * J x = (1 - β) * (p * x - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ) (hJR : J R = 0) :
    (∀ x, J x = (1 - β) * p * (x - R) / (r + lam + lam0 + d)) ∧ StrictMono J ∧
      ∀ x, 0 ≤ J x ↔ R ≤ x := by
  have hJ : ∀ x, J x = (1 - β) * p * (x - R) / (r + lam + lam0 + d) := fun x => by
    rw [eq_div_iff hrl.ne']
    have e := h12 x
    have eR := h12 R
    rw [hJR] at eR
    linarith
  have hk : 0 < (1 - β) * p := mul_pos (by linarith) hp
  refine ⟨hJ, fun x y hxy => ?_, fun x => ?_⟩
  · rw [hJ, hJ]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hk) hrl
  · rw [hJ, div_nonneg_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · by_contra hc; nlinarith
      · linarith
    · intro h; exact Or.inl ⟨mul_nonneg hk.le (by linarith), hrl.le⟩

/-- Pissarides, (4.14), p. 100: (4.13) at `x = 1` and free entry (4.6) give the job creation
condition `(1 − β)(1 − R)/(r + λ + λ₀ + d) = c/q(θ)`. -/
theorem eq_4_14 {J₁ r lam lam0 d β p c R qθ : ℝ} (hp : p ≠ 0) (hrl : r + lam + lam0 + d ≠ 0)
    (hq : qθ ≠ 0) (h13 : J₁ = (1 - β) * p * (1 - R) / (r + lam + lam0 + d))
    (h6 : J₁ = p * c / qθ) : (1 - β) * (1 - R) / (r + lam + lam0 + d) = c / qθ := by
  rw [h6] at h13
  rw [div_eq_div_iff hrl hq]
  rw [div_eq_div_iff hq hrl] at h13
  apply mul_left_cancel₀ hp
  linear_combination -h13

/-- Pissarides, (4.15), p. 100: (4.12) at `x = R` with the integral of (4.13) gives the job
destruction condition `R − z/p − βcθ/(1 − β) + (λ/(r + λ + λ₀ + d))∫_R^1 (s − R)dG(s) = 0`. -/
theorem eq_4_15 {μ : Measure ℝ} {J : ℝ → ℝ} {r lam lam0 d β p c z θ R : ℝ} (hp : p ≠ 0)
    (hβ1 : β < 1) (hrl : r + lam + lam0 + d ≠ 0)
    (h12 : (r + lam + lam0 + d) * J R = (1 - β) * (p * R - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (h13 : ∀ x, J x = (1 - β) * p * (x - R) / (r + lam + lam0 + d)) :
    R - z / p - β * c / (1 - β) * θ + lam / (r + lam + lam0 + d) * jd_Phi μ R = 0 := by
  have hrl' : (r + lam0 + d) + lam ≠ 0 := by
    rw [show (r + lam0 + d) + lam = r + lam + lam0 + d by ring]; exact hrl
  have hI := Pissarides.JobDestruction.values_int_J (μ := μ) (J := J) (β := β) (A := p) (R := R)
    hrl' fun s => by rw [h13 s]; field_simp; ring
  have hJR : J R = 0 := by rw [h13 R]; simp
  rw [hI, hJR] at h12
  have h := Pissarides.JobDestruction.eq_2_15 (μ := μ) (r := r + lam0 + d) (lam := lam)
    (β := β) (p := p) (c := c) (z := z) (θ := θ) (R := R) hp hβ1 hrl'
    (by linear_combination h12)
  rw [show (r + lam0 + d) + lam = r + lam + lam0 + d by ring] at h
  exact h

/-- Pissarides, (4.14), p. 100: "This equation generalizes equation (2.14)": (4.14) is Chapter 2's
job creation condition with the discount rate `r + λ₀ + d`. -/
theorem turnover_JC_iff {q : ℝ → ℝ} {r lam lam0 d β c R θ : ℝ} :
    (1 - β) * (1 - R) / (r + lam + lam0 + d) = c / q θ ↔
      Pissarides.JobDestruction.equilibrium_JC q (r + lam0 + d) lam β c R θ := by
  unfold Pissarides.JobDestruction.equilibrium_JC
  rw [show r + lam0 + d + lam = r + lam + lam0 + d by ring]

/-- Pissarides, (4.15), p. 101: (4.15) is Chapter 2's job destruction condition (2.15) with the
discount rate `r + λ₀ + d` ("the exit rate is added to the rate of discount"). -/
theorem turnover_JD_iff {μ : Measure ℝ} {r lam lam0 d β p c z R θ : ℝ} :
    R - z / p - β * c / (1 - β) * θ + lam / (r + lam + lam0 + d) * jd_Phi μ R = 0 ↔
      Pissarides.JobDestruction.equilibrium_JD μ (r + lam0 + d) lam β p c z R θ := by
  unfold Pissarides.JobDestruction.equilibrium_JD
  rw [show r + lam0 + d + lam = r + lam + lam0 + d by ring]

/-- Pissarides, p. 100: "Equations (4.14) and (4.15) give the equilibrium market tightness and
reservation productivity": under the hypotheses of Chapter 2's existence and uniqueness theorem
(with `r + λ₀ + d > 0` in place of `r > 0`), there is exactly one `(R, θ)` with `θ > 0`. -/
theorem turnover_existsUnique {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam lam0 d β p c z : ℝ}
    (hr : 0 < r + lam0 + d) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hzp : z / p < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! x : ℝ × ℝ, 0 < x.2 ∧ (1 - β) * (1 - x.1) / (r + lam + lam0 + d) = c / q x.2 ∧
      x.1 - z / p - β * c / (1 - β) * x.2 + lam / (r + lam + lam0 + d) * jd_Phi μ x.1 = 0 := by
  have h := Pissarides.JobDestruction.equilibrium_existsUnique h1 hint hr hlam hβ0 hβ1 hc hzp hq
    hanti hcont hinada
  simp only [← turnover_JC_iff, ← turnover_JD_iff] at h
  exact h

/-- Pissarides, p. 100: "The entry rate shifts only the Beveridge curve ... it does not change the
job creation and job destruction rates, and also has no influence on wages, but increases both
unemployment and vacancies by the same proportion": (4.11), (4.14) and (4.15) do not involve
`b`; at the same `(R, θ)` a higher entry rate strictly raises steady-state unemployment, and
`v = θu` rises in the same proportion. -/
theorem turnover_entry {lam GR lam0 b b' f θ : ℝ} (hlG : 0 ≤ lam * GR) (hlam0 : 0 ≤ lam0)
    (hb : 0 ≤ b) (hf : 0 < f) (hθ : 0 < θ) (hbb : b < b') :
    (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f) <
        (lam * GR + lam0 + b') / (lam * GR + lam0 + b' + f) ∧
      θ * ((lam * GR + lam0 + b') / (lam * GR + lam0 + b' + f)) /
          (θ * ((lam * GR + lam0 + b) / (lam * GR + lam0 + b + f))) =
        ((lam * GR + lam0 + b') / (lam * GR + lam0 + b' + f)) /
          ((lam * GR + lam0 + b) / (lam * GR + lam0 + b + f)) := by
  refine ⟨turnover_beveridge_shift hlG hlam0 hb hf le_rfl hbb.le (Or.inr hbb), ?_⟩
  rw [mul_div_mul_left _ _ hθ.ne']

/-- Pissarides, p. 101: "the overall effect on tightness is negative": if `(R₁, θ₁)` and
`(R₂, θ₂)` solve (4.14)–(4.15) at effective discount rates `ρ₁ < ρ₂` (`ρ = r + λ₀ + d`, so this
covers a higher exit rate `d`, quit rate `λ₀` or interest rate `r`), with `q` positive and
strictly decreasing, then `θ₂ < θ₁`. -/
theorem turnover_theta_discount {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {ρ₁ ρ₂ lam β p c z R₁ R₂ θ₁ θ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂)
    (hC₁ : Pissarides.JobDestruction.equilibrium_JC q ρ₁ lam β c R₁ θ₁)
    (hD₁ : Pissarides.JobDestruction.equilibrium_JD μ ρ₁ lam β p c z R₁ θ₁)
    (hC₂ : Pissarides.JobDestruction.equilibrium_JC q ρ₂ lam β c R₂ θ₂)
    (hD₂ : Pissarides.JobDestruction.equilibrium_JD μ ρ₂ lam β p c z R₂ θ₂) : θ₂ < θ₁ := by
  unfold Pissarides.JobDestruction.equilibrium_JC at hC₁ hC₂
  rw [Pissarides.JobDestruction.equilibrium_JD_iff] at hD₁ hD₂
  have hrl₁ : 0 < ρ₁ + lam := by linarith
  have hrl₂ : 0 < ρ₂ + lam := by linarith
  by_contra h
  have hle : θ₁ ≤ θ₂ := not_lt.mp h
  have hqq : q θ₂ ≤ q θ₁ := by
    rcases hle.lt_or_eq with h' | h'
    · exact (hanti hθ₁ hθ₂ h').le
    · rw [h']
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  -- job creation: `1 − R = (ρ + λ)c/((1 − β)q(θ))`, so `R₂ < R₁`
  have e₁ : 1 - R₁ = (ρ₁ + lam) * c / ((1 - β) * q θ₁) := by
    rw [eq_div_iff (mul_pos (by linarith) hq₁).ne']
    field_simp at hC₁
    linear_combination hC₁
  have e₂ : 1 - R₂ = (ρ₂ + lam) * c / ((1 - β) * q θ₂) := by
    rw [eq_div_iff (mul_pos (by linarith) hq₂).ne']
    field_simp at hC₂
    linear_combination hC₂
  have hR : R₂ < R₁ := by
    have : (ρ₁ + lam) * c / ((1 - β) * q θ₁) < (ρ₂ + lam) * c / ((1 - β) * q θ₂) := by
      rw [div_lt_div_iff₀ (mul_pos (by linarith) hq₁) (mul_pos (by linarith) hq₂)]
      have : 0 < 1 - β := by linarith
      have h3 : (ρ₁ + lam) * c * q θ₂ < (ρ₂ + lam) * c * q θ₁ := by
        have := mul_le_mul_of_nonneg_left hqq (mul_pos hrl₁ hc).le
        have : (ρ₁ + lam) * c * q θ₁ < (ρ₂ + lam) * c * q θ₁ :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hc) hq₁
        linarith
      nlinarith
    linarith
  -- job destruction: `R + (λ/(ρ + λ))Φ(R)` is strictly increasing, and the weight falls in `ρ`
  have ha₂ : lam / (ρ₂ + lam) < 1 := (div_lt_one hrl₂).mpr (by linarith)
  have hmono := Pissarides.JobDestruction.distribution_D_strictMono hint
    (div_nonneg hlam hrl₂.le) ha₂ hR
  have hw : lam / (ρ₂ + lam) ≤ lam / (ρ₁ + lam) :=
    div_le_div_of_nonneg_left hlam hrl₁ (by linarith)
  have hΦ := jd_Phi_nonneg μ R₁
  have hk : β * c / (1 - β) * θ₁ ≤ β * c / (1 - β) * θ₂ :=
    mul_le_mul_of_nonneg_left hle (div_nonneg (mul_pos hβ0 hc).le (by linarith))
  simp only at hmono
  have hw' := mul_le_mul_of_nonneg_right hw hΦ
  linarith

/-- Pissarides, p. 101: "the effect on the reservation productivity is ambiguous because the fall
in tightness pushes the reservation productivity in the opposite direction". With the point mass
at `1`, `q(θ) = 1/θ`, `β = 1/2`, `c = 1`, `z/p = 1/2`: for `λ = 1` raising the effective
discount rate from `1` to `2` raises `R` from `1/3` to `2/5` (`θ` falls from `1/6` to `1/10`);
for `λ = 1/4` raising it from `1/2` to `3/2` lowers `R` from `5/8` to `9/16` (`θ` falls from
`1/4` to `1/8`). -/
theorem turnover_R_ambiguous :
    let μ := Measure.dirac (1 : ℝ)
    let q : ℝ → ℝ := fun θ => θ⁻¹
    (Pissarides.JobDestruction.equilibrium_JC q 1 1 (1 / 2) 1 (1 / 3) (1 / 6) ∧
      Pissarides.JobDestruction.equilibrium_JD μ 1 1 (1 / 2) 1 1 (1 / 2) (1 / 3) (1 / 6) ∧
      Pissarides.JobDestruction.equilibrium_JC q 2 1 (1 / 2) 1 (2 / 5) (1 / 10) ∧
      Pissarides.JobDestruction.equilibrium_JD μ 2 1 (1 / 2) 1 1 (1 / 2) (2 / 5) (1 / 10) ∧
      (1 / 3 : ℝ) < 2 / 5) ∧
    (Pissarides.JobDestruction.equilibrium_JC q (1 / 2) (1 / 4) (1 / 2) 1 (5 / 8) (1 / 4) ∧
      Pissarides.JobDestruction.equilibrium_JD μ (1 / 2) (1 / 4) (1 / 2) 1 1 (1 / 2) (5 / 8)
        (1 / 4) ∧
      Pissarides.JobDestruction.equilibrium_JC q (3 / 2) (1 / 4) (1 / 2) 1 (9 / 16) (1 / 8) ∧
      Pissarides.JobDestruction.equilibrium_JD μ (3 / 2) (1 / 4) (1 / 2) 1 1 (1 / 2) (9 / 16)
        (1 / 8) ∧
      (9 / 16 : ℝ) < 5 / 8) := by
  intro μ q
  simp only [Pissarides.JobDestruction.equilibrium_JC, Pissarides.JobDestruction.equilibrium_JD,
    μ, q, Pissarides.JobDestruction.distribution_dirac_Phi]
  norm_num

/-- Pissarides, p. 101 and Figure 4.1(b): "Higher `λ₀` ... shifting the Beveridge curve to the
right ... In the diagram it is shown as an outward shift, implying an increase in
unemployment": if the quit rate rises (`λ₀ < λ₀'`), tightness falls (`θ'q(θ') ≤ θq(θ)`, by
`turnover_theta_discount`) and `R` does not fall (`G(R) ≤ G(R')`), steady-state unemployment
(4.4) strictly rises. -/
theorem turnover_quits_u {lam GR GR' lam0 lam0' b f f' : ℝ} (hlam : 0 ≤ lam) (hG : 0 ≤ GR)
    (hlam0 : 0 ≤ lam0) (hb : 0 ≤ b) (hf' : 0 < f') (h0 : lam0 < lam0') (hGG : GR ≤ GR')
    (hff : f' ≤ f) :
    (lam * GR + lam0 + b) / (lam * GR + lam0 + b + f) <
      (lam * GR' + lam0' + b) / (lam * GR' + lam0' + b + f') := by
  have := mul_le_mul_of_nonneg_left hGG hlam
  exact turnover_u_mono (by positivity) hf' (by linarith) hff (Or.inl (by linarith))

end Pissarides.OnTheJobSearch
