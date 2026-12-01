import PISJobDestruction.Equilibrium
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §4.2: search on the job

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.2, pp. 103–109. Employed and
unemployed workers search in a common pool; jobs arrive to every searcher at rate `θq(θ)`
(written `f`), where `θ = v/(u + e)`. On-the-job search costs `σ ≥ 0`. For each productivity `x`
the worker's values when searching and not searching are `Wˢ(x)` and `Wⁿˢ(x)`, the firm's are
`Jˢ(x)` and `Jⁿˢ(x)`, and the wages are `wˢ(x)` and `wⁿˢ(x)`. The value equations (4.20), (4.21),
(4.24), (4.25), with `max(Wⁿˢ, Wˢ)` and `max(Jˢ, Jⁿˢ)` inside the integrals over `(R, 1]`, the
sharing rules (4.23) and free entry `Jⁿˢ(1) = pc/q(θ)` are the hypotheses; everything else is
derived from them.

* `eq_4_22`: search is optimal at `x` iff `θq(θ)[Wⁿˢ(1) − Wˢ(x)] ≥ wⁿˢ(x) − wˢ(x) + σ`.
* `search_firm_agrees`: if the worker gains from search, so does the firm (p. 106).
* `search_int_W`: the sharing rules pass through the maximum inside the integral.
* `eq_4_26`, `eq_4_27`, `eq_4_28`, `eq_4_29`: `rU = z + βpcθ/(1 − β)`, the two wage equations
  and the wage gap; `search_wage_gap_pos`: the gap is nonnegative, and positive, whenever some
  active job (`Jˢ(x) ≥ 0`, resp. `> 0`) has search.
* `eq_4_30`, `eq_4_31`, `eq_4_32`, `eq_4_33`: the chain of equivalent search criteria;
  `search_reservation`: search satisfies the reservation property (p. 108); `eq_4_18`: there is
  no search at `x = 1`.
* `eq_4_34_35`, `search_too_little`: the joint-surplus criterion (4.34) is (4.35), the private
  search set is contained in the joint one, and strictly so when `β < 1` (p. 109).

Departure (p. 107): the book calls the wage gap (4.29) "unambiguously positive"; its argument
gives `≥ 0`, with equality possible when the only searching job is the marginal one
(`Jˢ(x) = 0`); strict positivity holds when a job with `Jˢ(x) > 0` searches
(`search_wage_gap_pos`).
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (4.22), p. 105: "Search on the job at productivity `x` takes place when
`Wˢ(x) ≥ Wⁿˢ(x)`, which, from (4.20) and (4.21), requires
`θq(θ)[Wⁿˢ(1) − Wˢ(x)] ≥ wⁿˢ(x) − wˢ(x) + σ`" (for `r + λ > 0`). Here `IW` is the common
integral `∫_R^1 max(Wⁿˢ, Wˢ)dG` and `f = θq(θ)`. -/
theorem eq_4_22 {Ws Wns ws wns : ℝ → ℝ} {r lam σ f GR U IW x : ℝ} (hrl : 0 < r + lam)
    (h20 : r * Ws x = ws x - σ + lam * IW + lam * GR * U - lam * Ws x + f * (Wns 1 - Ws x))
    (h21 : r * Wns x = wns x + lam * IW + lam * GR * U - lam * Wns x) :
    Wns x ≤ Ws x ↔ wns x - ws x + σ ≤ f * (Wns 1 - Ws x) := by
  have e : (r + lam) * (Ws x - Wns x) = ws x - wns x - σ + f * (Wns 1 - Ws x) := by
    linear_combination h20 - h21
  constructor
  · intro h
    have : 0 ≤ (r + lam) * (Ws x - Wns x) := mul_nonneg hrl.le (by linarith)
    linarith
  · intro h
    by_contra hc
    have := mul_neg_of_pos_of_neg hrl (by linarith : Ws x - Wns x < 0)
    linarith

/-- Pissarides, (4.23), p. 106: "Because `β` is a constant between 0 and 1, it follows that if it
is optimal for the worker employed at productivity `x` to search on the job, then the firm is also
made better off by the worker's search, namely `Jˢ(x) ≥ Jⁿˢ(x)`" (and conversely). -/
theorem search_firm_agrees {β U Js Jns Ws Wns : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (h23s : Ws - U = β / (1 - β) * Js) (h23ns : Wns - U = β / (1 - β) * Jns) :
    Wns ≤ Ws ↔ Jns ≤ Js := by
  have hk : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  constructor
  · intro h
    have : β / (1 - β) * Jns ≤ β / (1 - β) * Js := by linarith
    exact le_of_mul_le_mul_left this hk
  · intro h
    have := mul_le_mul_of_nonneg_left h hk.le
    linarith

/-- Pissarides, (4.20)–(4.25), pp. 105–106: the sharing rules (4.23) pass through the maximum:
`(1 − β)∫_R^1 max(Wⁿˢ, Wˢ)dG = (1 − β)Uμ(R, 1] + β∫_R^1 max(Jˢ, Jⁿˢ)dG` (for `0 ≤ β < 1`). -/
theorem search_int_W {μ : Measure ℝ} [IsProbabilityMeasure μ] {Js Jns Ws Wns : ℝ → ℝ}
    {β R U : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hJ : IntegrableOn (fun s => max (Js s) (Jns s)) (Set.Ioi R) μ)
    (h23s : ∀ s, Ws s - U = β / (1 - β) * Js s) (h23ns : ∀ s, Wns s - U = β / (1 - β) * Jns s) :
    (1 - β) * ∫ s in Set.Ioi R, max (Wns s) (Ws s) ∂μ =
      (1 - β) * U * μ.real (Set.Ioi R) + β * ∫ s in Set.Ioi R, max (Js s) (Jns s) ∂μ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hk : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  refine Pissarides.JobDestruction.values_int_W hJ fun s => ?_
  have e : max (Wns s) (Ws s) = U + β / (1 - β) * max (Js s) (Jns s) := by
    rw [mul_max_of_nonneg _ _ hk, add_max, ← h23s, ← h23ns, max_comm]
    ring_nf
  rw [e]
  field_simp
  ring

/-- Pissarides, (4.26), p. 106: "The expected returns from unemployment still satisfy (4.9), with
`d = 0`. Therefore, given the Nash sharing rule applied to new jobs, `rU = z + βpcθ/(1 − β)`"
(the new job is filled at `x = 1`, where there is no search). -/
theorem eq_4_26 {r β p c z θ qθ U Jns1 Wns1 : ℝ} (hβ1 : β < 1) (hq : qθ ≠ 0)
    (h9 : r * U = z + θ * qθ * (Wns1 - U)) (h23 : Wns1 - U = β / (1 - β) * Jns1)
    (h6 : Jns1 = p * c / qθ) : r * U = z + β / (1 - β) * p * c * θ := by
  have h := turnover_rU (r := r) (d := 0) (β := β) (p := p) (c := c) (z := z) (θ := θ)
    (qθ := qθ) (U := U) (J₁ := Jns1) (W₁ := Wns1) hβ1 hq (by rw [h9]; ring) h23 h6
  linarith

/-- Pissarides, (4.27), p. 106: "For jobs where there is no search on the job, the wage equation
is the same as before, `wⁿˢ(x) = (1 − β)z + βp(x + cθ)`": from (4.21), (4.25), the sharing rules
(4.23) and (4.26). -/
theorem eq_4_27 {μ : Measure ℝ} [IsProbabilityMeasure μ] {Js Jns Ws Wns wns : ℝ → ℝ}
    {r lam β p c z θ R U x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hJ : IntegrableOn (fun s => max (Js s) (Jns s)) (Set.Ioi R) μ)
    (h21 : r * Wns x = wns x + lam * ∫ s in Set.Ioi R, max (Wns s) (Ws s) ∂μ +
      lam * jd_G μ R * U - lam * Wns x)
    (h25 : r * Jns x = p * x - wns x + lam * ∫ s in Set.Ioi R, max (Js s) (Jns s) ∂μ -
      lam * Jns x)
    (h23s : ∀ s, Ws s - U = β / (1 - β) * Js s) (h23ns : ∀ s, Wns s - U = β / (1 - β) * Jns s)
    (h26 : r * U = z + β / (1 - β) * p * c * θ) :
    wns x = (1 - β) * z + β * p * (x + c * θ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hIW := search_int_W hβ0 hβ1 hJ h23s h23ns
  have hG := Pissarides.JobDestruction.distribution_G_add μ R
  have hs : (1 - β) * (Wns x - U) = β * Jns x := by rw [h23ns x]; field_simp
  have hU : (1 - β) * (r * U) = (1 - β) * z + β * p * c * θ := by rw [h26]; field_simp
  linear_combination (-(1 - β)) * h21 + β * h25 + (r + lam) * hs - lam * hIW -
    lam * (1 - β) * U * hG + hU

/-- Pissarides, (4.28), p. 107: "For jobs where it is optimal to search, the derived wage equation
implies that the wage rate increases by a fraction `(1 − β)` of the direct cost of search, `σ`,
but falls by the same fraction of the expected return from search, `βpcθ/(1 − β)`:
`wˢ(x) = (1 − β)(z + σ) + βpx`": from (4.20), (4.24), (4.23), free entry and (4.26). -/
theorem eq_4_28 {μ : Measure ℝ} [IsProbabilityMeasure μ] {Js Jns Ws Wns ws : ℝ → ℝ}
    {r lam σ β p c z θ qθ R U x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hq : qθ ≠ 0)
    (hJ : IntegrableOn (fun s => max (Js s) (Jns s)) (Set.Ioi R) μ)
    (h20 : r * Ws x = ws x - σ + lam * ∫ s in Set.Ioi R, max (Wns s) (Ws s) ∂μ +
      lam * jd_G μ R * U - lam * Ws x + θ * qθ * (Wns 1 - Ws x))
    (h24 : r * Js x = p * x - ws x + lam * ∫ s in Set.Ioi R, max (Js s) (Jns s) ∂μ -
      (lam + θ * qθ) * Js x)
    (h23s : ∀ s, Ws s - U = β / (1 - β) * Js s) (h23ns : ∀ s, Wns s - U = β / (1 - β) * Jns s)
    (h6 : Jns 1 = p * c / qθ) (h26 : r * U = z + β / (1 - β) * p * c * θ) :
    ws x = (1 - β) * (z + σ) + β * p * x := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hIW := search_int_W hβ0 hβ1 hJ h23s h23ns
  have hG := Pissarides.JobDestruction.distribution_G_add μ R
  have hs : (1 - β) * (Ws x - U) = β * Js x := by rw [h23s x]; field_simp
  have hns : (1 - β) * (Wns 1 - U) = β * (p * c / qθ) := by rw [h23ns 1, h6]; field_simp
  have hf : θ * qθ * (p * c / qθ) = p * c * θ := by field_simp
  have hU : (1 - β) * (r * U) = (1 - β) * z + β * p * c * θ := by rw [h26]; field_simp
  linear_combination (-(1 - β)) * h20 + β * h24 + (r + lam + θ * qθ) * hs - lam * hIW -
    lam * (1 - β) * U * hG + hU - θ * qθ * hns - β * hf

/-- Pissarides, (4.29), p. 107: "The difference between the two wages at given `x` is
`wⁿˢ(x) − wˢ(x) = (1 − β)(βpcθ/(1 − β) − σ)`." -/
theorem eq_4_29 {β p c z θ σ x wns ws : ℝ} (hβ1 : β < 1)
    (h27 : wns = (1 - β) * z + β * p * (x + c * θ)) (h28 : ws = (1 - β) * (z + σ) + β * p * x) :
    wns - ws = (1 - β) * (β / (1 - β) * p * c * θ - σ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [h27, h28]
  field_simp
  ring

/-- Pissarides, (4.30), p. 107: "Substitution of the two wage equations into the condition for
the optimality of search, (4.22), gives the result that search on the job takes place at
productivity `x` when `Wⁿˢ(1) − Wˢ(x) ≥ βpc/q(θ) + βσ/(θq(θ))`" (for `θq(θ) > 0`). -/
theorem eq_4_30 {Ws Wns ws wns : ℝ → ℝ} {r lam σ β p c z θ qθ GR U IW x : ℝ}
    (hrl : 0 < r + lam) (hθ : 0 < θ) (hq : 0 < qθ)
    (h20 : r * Ws x = ws x - σ + lam * IW + lam * GR * U - lam * Ws x +
      θ * qθ * (Wns 1 - Ws x))
    (h21 : r * Wns x = wns x + lam * IW + lam * GR * U - lam * Wns x)
    (h27 : wns x = (1 - β) * z + β * p * (x + c * θ)) (h28 : ws x = (1 - β) * (z + σ) + β * p * x) :
    Wns x ≤ Ws x ↔ β * (p * c / qθ) + β * (σ / (θ * qθ)) ≤ Wns 1 - Ws x := by
  rw [eq_4_22 hrl h20 h21, h27, h28]
  have hf : 0 < θ * qθ := mul_pos hθ hq
  have e : β * (p * c / qθ) + β * (σ / (θ * qθ)) =
      ((1 - β) * z + β * p * (x + c * θ) - ((1 - β) * (z + σ) + β * p * x) + σ) / (θ * qθ) := by
    field_simp
    ring
  rw [e, div_le_iff₀ hf]
  constructor <;> intro h <;> linarith

/-- Pissarides, (4.31), p. 107: "Rearrangement of (4.30) gives
`Wⁿˢ(1) − U − βpc/q(θ) ≥ βσ/(θq(θ)) + Wˢ(x) − U`." -/
theorem eq_4_31 {β p c σ θ qθ U Ws1 Wsx : ℝ} :
    β * (p * c / qθ) + β * (σ / (θ * qθ)) ≤ Ws1 - Wsx ↔
      β * (σ / (θ * qθ)) + (Wsx - U) ≤ Ws1 - U - β * (p * c / qθ) := by
  constructor <;> intro h <;> linarith

/-- Pissarides, (4.32), p. 107: "application of the sharing rules (4.23) and zero-profit condition
(4.6) gives `βpcθ/(1 − β) ≥ σ + θq(θ)Jˢ(x)/(1 − β)`" (for `0 < β < 1`, `θq(θ) > 0`). -/
theorem eq_4_32 {β p c σ θ qθ U Jsx Wsx Wns1 Jns1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hθ : 0 < θ) (hq : 0 < qθ) (h23s : Wsx - U = β / (1 - β) * Jsx)
    (h23ns : Wns1 - U = β / (1 - β) * Jns1) (h6 : Jns1 = p * c / qθ) :
    β * (σ / (θ * qθ)) + (Wsx - U) ≤ Wns1 - U - β * (p * c / qθ) ↔
      σ + θ * qθ / (1 - β) * Jsx ≤ β / (1 - β) * p * c * θ := by
  have h1 : 0 < 1 - β := by linarith
  have hf : 0 < θ * qθ := mul_pos hθ hq
  rw [h23s, h23ns, h6]
  have hk : 0 < θ * qθ / β := div_pos hf hβ0
  rw [← mul_le_mul_iff_of_pos_left hk]
  have e1 : θ * qθ / β * (β * (σ / (θ * qθ)) + β / (1 - β) * Jsx) =
      σ + θ * qθ / (1 - β) * Jsx := by
    field_simp
  have e2 : θ * qθ / β * (β / (1 - β) * (p * c / qθ) - β * (p * c / qθ)) =
      β / (1 - β) * p * c * θ := by
    field_simp
    ring
  rw [e1, e2]

/-- Pissarides, (4.33), p. 108: "we use the Nash sharing rules and the zero-profit condition for
vacancies in (4.30) to re-write it in the more convenient form:
`Jˢ(x) ≤ βJⁿˢ(1) − (1 − β)σ/(θq(θ))`" (for `β < 1`, `θq(θ) > 0`). -/
theorem eq_4_33 {β p c σ θ qθ Jsx Jns1 : ℝ} (hβ1 : β < 1) (hθ : 0 < θ) (hq : 0 < qθ)
    (h6 : Jns1 = p * c / qθ) :
    σ + θ * qθ / (1 - β) * Jsx ≤ β / (1 - β) * p * c * θ ↔
      Jsx ≤ β * Jns1 - (1 - β) * (σ / (θ * qθ)) := by
  have h1 : 0 < 1 - β := by linarith
  have hf : 0 < θ * qθ := mul_pos hθ hq
  rw [h6]
  have e1 : σ + θ * qθ / (1 - β) * Jsx = θ * qθ / (1 - β) * (Jsx + (1 - β) * (σ / (θ * qθ))) := by
    field_simp
    ring
  have e2 : β / (1 - β) * p * c * θ = θ * qθ / (1 - β) * (β * (p * c / qθ)) := by
    field_simp
  rw [e1, e2, mul_le_mul_iff_of_pos_left (div_pos hf h1)]
  constructor <;> intro h <;> linarith

/-- Pissarides, pp. 107–108: "Since for all active jobs, `Jˢ(x) ≥ 0`, (4.32) gives the required
result, `βpcθ/(1 − β) ≥ σ`. Thus the wage rate received by job seekers is a lower fraction of
their productivity": if search is optimal at some `x` with `Jˢ(x) ≥ 0` then `wⁿˢ(x′) ≥ wˢ(x′)` at
every `x′`; if `Jˢ(x) > 0` the gap is strictly positive. -/
theorem search_wage_gap_pos {β p c σ θ qθ Jsx : ℝ} (hβ1 : β < 1) (hθ : 0 < θ) (hq : 0 < qθ)
    (h32 : σ + θ * qθ / (1 - β) * Jsx ≤ β / (1 - β) * p * c * θ) :
    (0 ≤ Jsx → 0 ≤ (1 - β) * (β / (1 - β) * p * c * θ - σ)) ∧
      (0 < Jsx → 0 < (1 - β) * (β / (1 - β) * p * c * θ - σ)) := by
  have h1 : 0 < 1 - β := by linarith
  have hk : 0 < θ * qθ / (1 - β) := div_pos (mul_pos hθ hq) h1
  refine ⟨fun h => mul_nonneg h1.le ?_, fun h => mul_pos h1 ?_⟩
  · have := mul_nonneg hk.le h; linarith
  · have := mul_pos hk h; linarith

/-- Pissarides, p. 108: "search on the job satisfies the reservation property. With the wage
equation given by (4.28), it trivially follows that `Wˢ′(x) ≥ 0`. The left-hand side of (4.30)
decreases monotonically in `x`, whereas the right-hand side is independent of it": if `Wˢ` is
monotone and search is optimal at `y`, it is optimal at every `x ≤ y`. -/
theorem search_reservation {Ws : ℝ → ℝ} {A Wns1 x y : ℝ} (hW : Monotone Ws) (hxy : x ≤ y)
    (hy : A ≤ Wns1 - Ws y) : A ≤ Wns1 - Ws x := by
  have := hW hxy
  linarith

/-- Pissarides, (4.18), p. 104: "Trivially, at maximum productivity, search on the job is not
optimal, `Wˢ(1) ≤ Wⁿˢ(1)`": by (4.30) search at `x = 1` would need
`0 ≥ βpc/q(θ) + βσ/(θq(θ))`, which fails for `β, p, c > 0`, `σ ≥ 0`; in fact `Wˢ(1) < Wⁿˢ(1)`. -/
theorem eq_4_18 {Ws Wns ws wns : ℝ → ℝ} {r lam σ β p c z θ qθ GR U IW : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hp : 0 < p) (hc : 0 < c) (hσ : 0 ≤ σ)
    (hθ : 0 < θ) (hq : 0 < qθ)
    (h20 : r * Ws 1 = ws 1 - σ + lam * IW + lam * GR * U - lam * Ws 1 +
      θ * qθ * (Wns 1 - Ws 1))
    (h21 : r * Wns 1 = wns 1 + lam * IW + lam * GR * U - lam * Wns 1)
    (h27 : wns 1 = (1 - β) * z + β * p * (1 + c * θ)) (h28 : ws 1 = (1 - β) * (z + σ) + β * p * 1) :
    Ws 1 < Wns 1 := by
  by_contra h
  have h' := (eq_4_30 hrl hθ hq h20 h21 h27 h28).mp (not_lt.mp h)
  have : 0 < β * (p * c / qθ) := mul_pos hβ0 (div_pos (mul_pos hp hc) hq)
  have : 0 ≤ β * (σ / (θ * qθ)) := mul_nonneg hβ0.le (div_nonneg hσ (mul_pos hθ hq).le)
  linarith

/-- Pissarides, (4.34)–(4.35), p. 109: "Social optimality requires that search on the job should
take place at all `x` that satisfy `Wˢ(x) + Jˢ(x) ≤ Wⁿˢ(1) + Jⁿˢ(1) − σ/(θq(θ))`. By the Nash
sharing rules, (4.34) implies that `Jˢ(x) ≤ Jⁿˢ(1) − (1 − β)σ/(θq(θ))`" (an equivalence). -/
theorem eq_4_34_35 {β σ θ qθ U Jsx Wsx Jns1 Wns1 : ℝ} (hβ1 : β < 1)
    (h23s : Wsx - U = β / (1 - β) * Jsx) (h23ns : Wns1 - U = β / (1 - β) * Jns1) :
    Wsx + Jsx ≤ Wns1 + Jns1 - σ / (θ * qθ) ↔ Jsx ≤ Jns1 - (1 - β) * (σ / (θ * qθ)) := by
  have h1 : 0 < 1 - β := by linarith
  have e1 : Wsx + Jsx = U + Jsx / (1 - β) := by
    rw [show Wsx = U + β / (1 - β) * Jsx by linarith]; field_simp; ring
  have e2 : Wns1 + Jns1 = U + Jns1 / (1 - β) := by
    rw [show Wns1 = U + β / (1 - β) * Jns1 by linarith]; field_simp; ring
  rw [e1, e2]
  constructor <;> intro h
  · have : Jsx / (1 - β) ≤ (Jns1 - (1 - β) * (σ / (θ * qθ))) / (1 - β) := by
      rw [sub_div, mul_div_cancel_left₀ _ h1.ne']; linarith
    exact (div_le_div_iff_of_pos_right h1).mp this
  · have : Jsx / (1 - β) ≤ (Jns1 - (1 - β) * (σ / (θ * qθ))) / (1 - β) :=
      div_le_div_of_nonneg_right h h1.le
    rw [sub_div, mul_div_cancel_left₀ _ h1.ne'] at this
    linarith

/-- Pissarides, p. 109: "Comparison with (4.33) shows that there is too little search": with
`Jⁿˢ(1) ≥ 0` and `0 ≤ β ≤ 1`, every `x` where the worker searches ((4.33)) satisfies the joint
criterion (4.35); and if `Jˢ(x) = m(x − R)` is increasing (`m > 0`), `β < 1` and `Jⁿˢ(1) > 0`, the
private cutoff `R + (βJⁿˢ(1) − κ)/m` lies strictly below the joint cutoff `R + (Jⁿˢ(1) − κ)/m`
(`κ = (1 − β)σ/(θq(θ))`), and the jobs strictly between them search only in the joint optimum. -/
theorem search_too_little {β κ Jns1 m R : ℝ} (hβ1 : β < 1) (hJ : 0 < Jns1) (hm : 0 < m) :
    (∀ j : ℝ, j ≤ β * Jns1 - κ → j ≤ Jns1 - κ) ∧
      R + (β * Jns1 - κ) / m < R + (Jns1 - κ) / m ∧
      ∀ x, R + (β * Jns1 - κ) / m < x → x ≤ R + (Jns1 - κ) / m →
        ¬ m * (x - R) ≤ β * Jns1 - κ ∧ m * (x - R) ≤ Jns1 - κ := by
  have hb : β * Jns1 < Jns1 := by nlinarith
  refine ⟨fun j hj => by linarith, ?_, fun x h1 h2 => ⟨fun h => ?_, ?_⟩⟩
  · have := div_lt_div_of_pos_right (by linarith : β * Jns1 - κ < Jns1 - κ) hm
    linarith
  · have : (β * Jns1 - κ) / m < x - R := by linarith
    rw [div_lt_iff₀ hm] at this
    linarith
  · have : x - R ≤ (Jns1 - κ) / m := by linarith
    rw [le_div_iff₀ hm] at this
    linarith

end Pissarides.OnTheJobSearch

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §4.3: the option value of a job with on-the-job search

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.3, pp. 112–113, (4.48)–(4.56). With
`f = θq(θ)`, `a = 1/(r + λ + f)`, `b = 1/(r + λ)` and the net normalised gain from search
`K = βcθ/(1 − β) − σ/p`, the job values on `(R, 1]` are `Jˢ(s) = (1 − β)p·a(s − R)` (4.43) and
`Jⁿˢ(s) = (1 − β)p·b(s − R − K)` (4.49), so the normalised option value of (4.51) is
`Λ = ∫ max(a(s − R), b(s − R − K), 0) dG(s)` (`option_H`, `option_Lam`). The pointwise maximum is
taken over the two linear values, which is the book's `max(Jⁿˢ, Jˢ)` inside the integral.

* `option_h_eq`, `eq_4_51`: when `(b − a)(S − R) = bK` (this is (4.44)) and `S ≥ R`, the integrand
  is `a(s − R)⁺ + (b − a)(s − S)⁺`, so `Λ = aΦ(R) + (b − a)Φ(S)` with Chapter 2's (Miao's)
  `Φ(c) = ∫_c^1 (s − c)dG(s)`; `eq_4_48`: `λ∫_R^1 max(Jⁿˢ, Jˢ)dG = λ(1 − β)pΛ`, and the integral
  splits as `∫_R^S Jˢ dG + ∫_S^1 Jⁿˢ dG`.
* `eq_4_50`, `option_envelope_max`, `option_envelope_deriv`: the printed (4.50), as a function
  `F(S′)` of the split point, equals `aΦ(R) + (b − a)Φ(S′) + ((b − a)(S′ − R) − bK)(1 − G(S′))`;
  it is maximised at the `S` of (4.44), where it equals `Λ`, and its derivative there is zero at
  a non-atom of `G` (the envelope step, "`Λ(.)` is locally independent of `S`").
* `eq_4_52`: `Λ` is antitone in `θ`, strictly when jobs above `R` have positive probability;
  `eq_4_53`, `eq_4_54`, `eq_4_56`: the derivatives in `R` and `σ` (at non-atoms of `G`), and the
  positive slope `1 + λ∂Λ/∂R > 0` of the job destruction curve.
* `option_H_le_shift`, `option_H_sub_le`: the comparison bounds used for uniqueness and the
  comparative statics.

Departure: (4.51) reuses the symbol `Λ` for the normalised option value `Λ/(λ(1 − β)p)`; here
the latter is `option_Lam`. The integral `∫_R^1` is over `(R, ∞)` against a probability measure.
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- The integrand of the normalised option value: `max(a(s − R), b(s − T), 0)`, where `a(s − R)`
and `b(s − T)` are the normalised values of a job at `s` with and without search. -/
def option_h (a b R T s : ℝ) : ℝ := max (max (a * (s - R)) (b * (s - T))) 0

/-- The normalised option value `∫ max(a(s − R), b(s − T), 0) dG(s)`. -/
noncomputable def option_H (μ : Measure ℝ) (a b R T : ℝ) : ℝ := ∫ s, option_h a b R T s ∂μ

/-- Pissarides, (4.51), p. 112: the normalised option value `Λ(R, θ, σ)`, with `f = θq(θ)` and
`K = βcθ/(1 − β) − σ/p`. -/
noncomputable def option_Lam (μ : Measure ℝ) (r lam f K R : ℝ) : ℝ :=
  option_H μ (1 / (r + lam + f)) (1 / (r + lam)) R (R + K)

/-- The integrand is nonnegative. -/
theorem option_h_nonneg (a b R T s : ℝ) : 0 ≤ option_h a b R T s := le_max_right _ _

/-- The integrand is integrable when the productivity distribution has a mean. -/
theorem option_h_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) (a b R T : ℝ) :
    Integrable (fun s => option_h a b R T s) μ := by
  have hA : Integrable (fun s => a * (s - R)) μ := (hint.sub (integrable_const R)).const_mul a
  have hB : Integrable (fun s => b * (s - T)) μ := (hint.sub (integrable_const T)).const_mul b
  refine Integrable.mono' (hA.abs.add hB.abs) ?_ (Eventually.of_forall fun s => ?_)
  · unfold option_h
    exact (((continuous_const.mul (continuous_id.sub continuous_const)).max
      (continuous_const.mul (continuous_id.sub continuous_const))).max
      continuous_const).aestronglyMeasurable
  · simp only [option_h, Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le (max_le ?_ ?_) (by positivity)
    · have := le_abs_self (a * (s - R)); have := abs_nonneg (b * (s - T)); linarith
    · have := le_abs_self (b * (s - T)); have := abs_nonneg (a * (s - R)); linarith

/-- Pissarides, (4.48)–(4.50), p. 112: when `(b − a)(S − R) = b(T − R)` (the search condition
(4.44)), `0 ≤ a ≤ b` and `R ≤ S`, the integrand is `a(s − R)⁺ + (b − a)(s − S)⁺`: the job is worth
more with search on `(R, S]` and without it above `S`. -/
theorem option_h_eq {a b R S T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hRS : R ≤ S)
    (h44 : (b - a) * (S - R) = b * (T - R)) (s : ℝ) :
    option_h a b R T s = a * max (s - R) 0 + (b - a) * max (s - S) 0 := by
  have key : b * (s - T) = a * (s - R) + (b - a) * (s - S) := by linear_combination h44
  unfold option_h
  rw [key]
  rcases le_total s R with h1 | h1
  · have e1 : max (s - R) 0 = 0 := max_eq_right (by linarith)
    have e2 : max (s - S) 0 = 0 := max_eq_right (by linarith)
    have hA : a * (s - R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
    have hB : (b - a) * (s - S) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rw [e1, e2, max_eq_right (max_le hA (by linarith))]
    ring
  · rcases le_total s S with h2 | h2
    · have e1 : max (s - R) 0 = s - R := max_eq_left (by linarith)
      have e2 : max (s - S) 0 = 0 := max_eq_right (by linarith)
      have hA : 0 ≤ a * (s - R) := mul_nonneg ha (by linarith)
      have hB : (b - a) * (s - S) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      rw [e1, e2, max_eq_left (by linarith : a * (s - R) + (b - a) * (s - S) ≤ a * (s - R)),
        max_eq_left hA]
      ring
    · have e1 : max (s - R) 0 = s - R := max_eq_left (by linarith)
      have e2 : max (s - S) 0 = s - S := max_eq_left (by linarith)
      have hA : 0 ≤ a * (s - R) := mul_nonneg ha (by linarith)
      have hB : 0 ≤ (b - a) * (s - S) := mul_nonneg (by linarith) (by linarith)
      rw [e1, e2, max_eq_right (by linarith : a * (s - R) ≤ a * (s - R) + (b - a) * (s - S)),
        max_eq_left (by linarith)]

/-- Pissarides, (4.50)–(4.51), p. 112: under the search condition (4.44),
`Λ = a∫_R^1 (s − R)dG + (b − a)∫_S^1 (s − S)dG = aΦ(R) + (b − a)Φ(S)`. -/
theorem eq_4_51 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {a b R S T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hRS : R ≤ S)
    (h44 : (b - a) * (S - R) = b * (T - R)) :
    option_H μ a b R T = a * jd_Phi μ R + (b - a) * jd_Phi μ S := by
  unfold option_H
  simp only [option_h_eq ha hab hRS h44]
  rw [integral_add ((jd_Phi_integrable hint R).const_mul a)
    ((jd_Phi_integrable hint S).const_mul (b - a)), integral_const_mul, integral_const_mul]
  rfl

/-- Pissarides, (4.48), p. 112: with `Jˢ(s) = κa(s − R)` (4.43) and `Jⁿˢ(s) = κb(s − T)` (4.49),
`κ = (1 − β)p ≥ 0`, `T ≥ R` and `a ≥ 0`: `∫_R^1 max(Jⁿˢ(s), Jˢ(s))dG(s) = κΛ`, and under the search
condition (4.44) (`0 ≤ a ≤ b`, `R ≤ S`) the integral splits as
`∫_R^S Jˢ(s)dG(s) + ∫_S^1 Jⁿˢ(s)dG(s)`. -/
theorem eq_4_48 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {κ a b R S T : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hab : a ≤ b) (hRS : R ≤ S) (hRT : R ≤ T)
    (h44 : (b - a) * (S - R) = b * (T - R)) :
    ∫ s in Set.Ioi R, max (κ * (b * (s - T))) (κ * (a * (s - R))) ∂μ = κ * option_H μ a b R T ∧
      ∫ s in Set.Ioi R, max (κ * (b * (s - T))) (κ * (a * (s - R))) ∂μ =
        (∫ s in Set.Ioc R S, κ * (a * (s - R)) ∂μ) + ∫ s in Set.Ioi S, κ * (b * (s - T)) ∂μ := by
  have hI : ∀ s, max (κ * (b * (s - T))) (κ * (a * (s - R))) =
      κ * max (a * (s - R)) (b * (s - T)) := fun s => by
    rw [mul_max_of_nonneg _ _ hκ, max_comm]
  have hzero : ∀ s ∉ Set.Ioi R, κ * option_h a b R T s = 0 := fun s hs => by
    simp only [Set.mem_Ioi, not_lt] at hs
    unfold option_h
    rw [max_eq_right]; · ring
    refine max_le (mul_nonpos_of_nonneg_of_nonpos ha (by linarith)) ?_
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h1 : ∫ s in Set.Ioi R, max (κ * (b * (s - T))) (κ * (a * (s - R))) ∂μ =
      κ * option_H μ a b R T := by
    unfold option_H
    rw [← integral_const_mul]
    have e : (fun s => κ * option_h a b R T s) =
        (Set.Ioi R).indicator (fun s => κ * option_h a b R T s) := by
      funext s
      by_cases hs : s ∈ Set.Ioi R
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs, hzero s hs]
    rw [e, integral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [hI]
    unfold option_h
    rw [max_eq_left (le_max_of_le_left (mul_nonneg ha (sub_nonneg.mpr (le_of_lt hs))))]
  refine ⟨h1, ?_⟩
  -- the split at `S`
  have hiA : Integrable (fun s => κ * (a * (s - R))) μ :=
    ((hint.sub (integrable_const R)).const_mul a).const_mul κ
  have hiB : Integrable (fun s => κ * (b * (s - T))) μ :=
    ((hint.sub (integrable_const T)).const_mul b).const_mul κ
  have hiM : Integrable (fun s => max (κ * (b * (s - T))) (κ * (a * (s - R)))) μ :=
    hiB.sup hiA
  rw [← Set.Ioc_union_Ioi_eq_Ioi hRS, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hiM.integrableOn hiM.integrableOn]
  have key : ∀ s, b * (s - T) = a * (s - R) + (b - a) * (s - S) := fun s => by
    linear_combination h44
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have : κ * (b * (s - T)) ≤ κ * (a * (s - R)) := by
      rw [key]
      exact mul_le_mul_of_nonneg_left (by
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ b - a)
          (by linarith [hs.2] : s - S ≤ 0)
        linarith) hκ
    exact max_eq_right this
  · refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have : κ * (a * (s - R)) ≤ κ * (b * (s - T)) := by
      rw [key]
      exact mul_le_mul_of_nonneg_left (by
        have := mul_nonneg (by linarith : 0 ≤ b - a) (by linarith [hs.out] : 0 ≤ s - S)
        linarith) hκ
    exact max_eq_left this

/-- A bound complementing Miao's `jd_Phi_gap`: for `c′ ≤ c`,
`Φ(c′) − Φ(c) ≤ (c − c′)μ(c′, ∞)`. -/
theorem option_Phi_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {c c' : ℝ} (h : c' ≤ c) :
    jd_Phi μ c' - jd_Phi μ c ≤ (c - c') * μ.real (Set.Ioi c') := by
  unfold jd_Phi
  rw [← integral_sub (jd_Phi_integrable hint c') (jd_Phi_integrable hint c)]
  have e : ∫ z, (Set.Ioi c').indicator (fun _ => c - c') z ∂μ = (c - c') * μ.real (Set.Ioi c') := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
  rw [← e]
  refine integral_mono ((jd_Phi_integrable hint c').sub (jd_Phi_integrable hint c))
    ((integrable_const _).indicator measurableSet_Ioi) fun z => ?_
  by_cases hz : z ∈ Set.Ioi c'
  · rw [Set.indicator_of_mem hz]
    simp only [Set.mem_Ioi] at hz
    rcases le_total (z - c) 0 with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_right h1]; linarith
    · rw [max_eq_left (by linarith), max_eq_left h1]; linarith
  · rw [Set.indicator_of_notMem hz]
    simp only [Set.mem_Ioi, not_lt] at hz
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    simp

/-- `∫_{S′}^1 (s − R)dG(s) = Φ(S′) + (S′ − R)(1 − G(S′))`. -/
theorem option_int_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) (R S' : ℝ) :
    ∫ s in Set.Ioi S', (s - R) ∂μ = jd_Phi μ S' + (S' - R) * μ.real (Set.Ioi S') := by
  rw [jd_Phi_eq_setIntegral]
  have e : (fun s : ℝ => s - R) = fun s => (s - S') + (S' - R) := by funext s; ring
  have h1 : Integrable (fun s : ℝ => s - S') (μ.restrict (Set.Ioi S')) :=
    (hint.sub (integrable_const S')).integrableOn
  rw [e, integral_add (f := fun s => s - S') (g := fun _ => S' - R) h1 (integrable_const _),
    setIntegral_const, smul_eq_mul, mul_comm]

/-- Pissarides, (4.50), p. 112, as a function of the split point `S′`: the normalised option
value `a∫_R^{S′}(s − R)dG + b∫_{S′}^1 (s − R)dG − bK(1 − G(S′))` (divided by `λ(1 − β)p`). -/
noncomputable def option_F (μ : Measure ℝ) (a b K R S' : ℝ) : ℝ :=
  a * (∫ s in Set.Ioc R S', (s - R) ∂μ) + b * (∫ s in Set.Ioi S', (s - R) ∂μ) -
    b * K * μ.real (Set.Ioi S')

/-- Pissarides, (4.50), p. 112: for `R ≤ S′`, the printed expression equals
`aΦ(R) + (b − a)Φ(S′) + ((b − a)(S′ − R) − bK)(1 − G(S′))`. -/
theorem eq_4_50 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {a b K R S' : ℝ} (hRS : R ≤ S') :
    option_F μ a b K R S' = a * jd_Phi μ R + (b - a) * jd_Phi μ S' +
      ((b - a) * (S' - R) - b * K) * μ.real (Set.Ioi S') := by
  have hi : IntegrableOn (fun s : ℝ => s - R) Set.univ μ :=
    (hint.sub (integrable_const R)).integrableOn
  have hsplit : ∫ s in Set.Ioi R, (s - R) ∂μ =
      (∫ s in Set.Ioc R S', (s - R) ∂μ) + ∫ s in Set.Ioi S', (s - R) ∂μ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hRS, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hi.mono_set (Set.subset_univ _)) (hi.mono_set (Set.subset_univ _))]
  have hR : jd_Phi μ R = ∫ s in Set.Ioi R, (s - R) ∂μ := jd_Phi_eq_setIntegral μ R
  have hS := option_int_Ioi hint R S'
  unfold option_F
  rw [hS]
  have : ∫ s in Set.Ioc R S', (s - R) ∂μ =
      jd_Phi μ R - (jd_Phi μ S' + (S' - R) * μ.real (Set.Ioi S')) := by
    rw [hR, hsplit, hS]; ring
  rw [this]
  ring

/-- Pissarides, p. 112 ("Noting (4.44), we establish that `Λ(.)` is locally independent of `S`, by
the envelope theorem"): when `S` satisfies the search condition (4.44), `(b − a)(S − R) = bK`, with
`0 ≤ a ≤ b` and `R ≤ S`, the expression (4.50) is maximised over split points `S′ ≥ R` at `S`, where
it equals `Λ = aΦ(R) + (b − a)Φ(S)`. -/
theorem option_envelope_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a b K R S S' : ℝ} (hab : a ≤ b) (hRS : R ≤ S)
    (hRS' : R ≤ S') (h44 : (b - a) * (S - R) = b * K) :
    option_F μ a b K R S = a * jd_Phi μ R + (b - a) * jd_Phi μ S ∧
      option_F μ a b K R S' ≤ option_F μ a b K R S := by
  rw [eq_4_50 hint hRS, eq_4_50 hint hRS', h44]
  refine ⟨by ring, ?_⟩
  have hba : 0 ≤ b - a := by linarith
  have key : jd_Phi μ S' + (S' - S) * μ.real (Set.Ioi S') ≤ jd_Phi μ S := by
    rcases le_total S S' with h | h
    · have := jd_Phi_gap hint h; linarith
    · have := option_Phi_sub_le hint h; linarith
  have e : (b - a) * (S' - R) - b * K = (b - a) * (S' - S) := by linear_combination h44
  rw [e]
  have := mul_le_mul_of_nonneg_left key hba
  nlinarith

/-- The tail probability `μ(S′, ∞)` is continuous at a point `S` without an atom. -/
theorem option_tail_continuousAt {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : ℝ}
    (hS : μ {S} = 0) : Tendsto (fun r => μ.real (Set.Icc (S - r) (S + r))) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := μ) (s := fun r => Set.Icc (S - r) (S + r))
    (a := (0 : ℝ)) (fun r _ => measurableSet_Icc.nullMeasurableSet)
    (fun i j _ hij => Set.Icc_subset_Icc (by linarith) (by linarith))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hint' : (⋂ r > (0 : ℝ), Set.Icc (S - r) (S + r)) = {S} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · intro hz
      by_contra hne
      have hpos : 0 < |z - S| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have := hz (|z - S| / 2) (by linarith)
      rcases le_total 0 (z - S) with h1 | h1
      · rw [abs_of_nonneg h1] at hpos this; linarith [this.2]
      · rw [abs_of_nonpos h1] at hpos this; linarith [this.1]
    · rintro rfl r hr
      constructor <;> linarith
  rw [hint', hS] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [Function.comp_def, measureReal_def] using h2

/-- Pissarides, p. 112 (the envelope theorem): at a point `S` without an atom, the derivative of
(4.50) with respect to the split point vanishes at the `S` of (4.44): `F′(S) = 0`. (The bound
`0 ≤ F(S) − F(S + h) ≤ (b − a)|h|μ[S − |h|, S + |h|]` is second order.) -/
theorem option_envelope_deriv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a b K R S : ℝ} (hab : a ≤ b) (hRS : R < S)
    (h44 : (b - a) * (S - R) = b * K) (hS : μ {S} = 0) :
    HasDerivAt (fun S' => option_F μ a b K R S') 0 S := by
  set g : ℝ → ℝ := fun r => μ.real (Set.Icc (S - r) (S + r)) with hg
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := option_tail_continuousAt hS
  have hba : 0 ≤ b - a := by linarith
  -- the second-order bound
  have hbound : ∀ h : ℝ, R ≤ S + h →
      |option_F μ a b K R (S + h) - option_F μ a b K R S| ≤ (b - a) * (|h| * g |h|) := by
    intro h hRh
    rw [eq_4_50 hint hRh, eq_4_50 hint hRS.le]
    have e : (b - a) * (S + h - R) - b * K = (b - a) * h := by linear_combination h44
    have e2 : (b - a) * (S - R) - b * K = 0 := by linear_combination h44
    rw [e, e2]
    have hD : a * jd_Phi μ R + (b - a) * jd_Phi μ (S + h) + (b - a) * h * μ.real (Set.Ioi (S + h)) -
        (a * jd_Phi μ R + (b - a) * jd_Phi μ S + 0 * μ.real (Set.Ioi S)) =
        (b - a) * (jd_Phi μ (S + h) - jd_Phi μ S + h * μ.real (Set.Ioi (S + h))) := by ring
    rw [hD, abs_mul, abs_of_nonneg hba]
    refine mul_le_mul_of_nonneg_left ?_ hba
    have hgm : ∀ {u v : ℝ}, S - |h| ≤ u → v ≤ S + |h| → μ.real (Set.Ioc u v) ≤ g |h| :=
      fun hu hv => measureReal_mono (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rcases le_total 0 h with h0 | h0
    · -- `h ≥ 0`
      have hl := jd_Phi_gap hint (by linarith : S ≤ S + h)
      have hu := option_Phi_sub_le hint (by linarith : S ≤ S + h)
      have hsplit : μ.real (Set.Ioi S) = μ.real (Set.Ioc S (S + h)) + μ.real (Set.Ioi (S + h)) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : S ≤ S + h),
          measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
      have hgm' := hgm (u := S) (v := S + h) (by linarith [abs_nonneg h])
        (by rw [abs_of_nonneg h0])
      have hG0 : 0 ≤ μ.real (Set.Ioc S (S + h)) := measureReal_nonneg
      have hp := mul_le_mul_of_nonneg_left hgm' h0
      generalize g |h| = G at hp ⊢
      rw [abs_of_nonneg h0, abs_le]
      have : 0 ≤ h * μ.real (Set.Ioc S (S + h)) := mul_nonneg h0 hG0
      constructor
      · nlinarith
      · nlinarith
    · -- `h ≤ 0`
      have hl := jd_Phi_gap hint (by linarith : S + h ≤ S)
      have hu := option_Phi_sub_le hint (by linarith : S + h ≤ S)
      have hsplit : μ.real (Set.Ioi (S + h)) =
          μ.real (Set.Ioc (S + h) S) + μ.real (Set.Ioi S) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : S + h ≤ S),
          measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
      have hgm' := hgm (u := S + h) (v := S) (by rw [abs_of_nonpos h0]; linarith)
        (by linarith [abs_nonneg h])
      have hG0 : 0 ≤ μ.real (Set.Ioc (S + h) S) := measureReal_nonneg
      have hp := mul_le_mul_of_nonneg_left hgm' (neg_nonneg.mpr h0)
      generalize g |h| = G at hp ⊢
      rw [abs_of_nonpos h0, abs_le]
      have : 0 ≤ -h * μ.real (Set.Ioc (S + h) S) := mul_nonneg (neg_nonneg.mpr h0) hG0
      constructor
      · nlinarith
      · nlinarith
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hbe : 0 < (b - a) + 1 := by linarith
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / ((b - a) + 1) by positivity))
  obtain ⟨r₀, hr₀, hr₀pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr₀pos : (0 : ℝ) < r₀ := hr₀pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hr₀pos (sub_pos.mpr hRS))] with h hh
  have hh' : |h| < min r₀ (S - R) := by simpa [Real.dist_eq] using hh
  have hRh : R ≤ S + h := by
    have := neg_abs_le h
    have := min_le_right r₀ (S - R)
    linarith
  have hgle : g |h| ≤ g r₀ := measureReal_mono (Set.Icc_subset_Icc
    (by linarith [min_le_left r₀ (S - R)]) (by linarith [min_le_left r₀ (S - R)]))
  have hg0 : 0 ≤ g |h| := measureReal_nonneg
  have hgr : g r₀ < ε / ((b - a) + 1) := hr₀
  rw [smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |option_F μ a b K R (S + h) - option_F μ a b K R S| ≤ (b - a) * (|h| * g |h|) :=
        hbound h hRh
    _ ≤ ((b - a) + 1) * (|h| * (ε / ((b - a) + 1))) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith)
          (abs_nonneg h)) (by positivity) hbe.le
    _ = ε * |h| := by field_simp

/-- Pissarides, (4.52), p. 112: `∂Λ/∂θ < 0`. Globally: if the arrival rate of jobs rises
(`a′ ≤ a`, i.e. `θq(θ)` rises) and the gain from search rises (`T ≤ T′`, i.e. `K` rises), the
option value falls; strictly if `a′ < a`, `T < T′`, `b > 0` and `μ(R, ∞) > 0`. -/
theorem eq_4_52 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {a a' b R T T' : ℝ} (ha' : 0 ≤ a') (haa : a' ≤ a) (hb : 0 ≤ b) (hT : T ≤ T') :
    option_H μ a' b R T' ≤ option_H μ a b R T ∧
      (a' < a → T < T' → 0 < b → 0 < μ (Set.Ioi R) →
        option_H μ a' b R T' < option_H μ a b R T) := by
  have hpt : ∀ s, option_h a' b R T' s ≤ option_h a b R T s := fun s => by
    unfold option_h
    refine max_le (max_le ?_ ?_) (le_max_right _ _)
    · rcases le_total s R with h | h
      · exact le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos ha' (by linarith))
      · exact le_max_of_le_left (le_max_of_le_left
          (mul_le_mul_of_nonneg_right haa (by linarith)))
    · exact le_max_of_le_left (le_max_of_le_right
        (mul_le_mul_of_nonneg_left (by linarith) hb))
  refine ⟨integral_mono (option_h_integrable hint _ _ _ _) (option_h_integrable hint _ _ _ _) hpt,
    fun hlt hTT hb0 hpos => ?_⟩
  have hFi : Integrable (fun s => option_h a b R T s - option_h a' b R T' s) μ :=
    (option_h_integrable hint a b R T).sub (option_h_integrable hint a' b R T')
  have hF0 : (0 : ℝ → ℝ) ≤ᵐ[μ] fun s => option_h a b R T s - option_h a' b R T' s :=
    Eventually.of_forall fun s => by simp only [Pi.zero_apply]; linarith [hpt s]
  have hdiff : 0 < ∫ s, (option_h a b R T s - option_h a' b R T' s) ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae hF0 hFi).mpr ?_
    refine lt_of_lt_of_le hpos (measure_mono fun s hs => ?_)
    simp only [Set.mem_Ioi] at hs
    simp only [Function.mem_support]
    have h0 : 0 < a * (s - R) := by
      have : 0 < a := lt_of_le_of_lt ha' hlt
      exact mul_pos this (by linarith)
    have hle : a * (s - R) ≤ option_h a b R T s := le_max_of_le_left (le_max_left _ _)
    have hlt' : option_h a' b R T' s < option_h a b R T s := by
      unfold option_h
      refine max_lt (max_lt ?_ ?_) (by unfold option_h at hle; linarith)
      · unfold option_h at hle
        have := mul_lt_mul_of_pos_right hlt (by linarith : 0 < s - R)
        linarith
      · have := mul_lt_mul_of_pos_left (by linarith : s - T' < s - T) hb0
        exact lt_of_lt_of_le this (le_max_of_le_left (le_max_right _ _))
    linarith
  rw [integral_sub (option_h_integrable hint _ _ _ _) (option_h_integrable hint _ _ _ _)] at hdiff
  unfold option_H
  linarith

/-- Pissarides, (4.53), p. 112: at fixed `θ` and `σ` the search condition (4.44) fixes `S − R = D`,
so `Λ(R) = aΦ(R) + (b − a)Φ(R + D)`; at non-atoms `R` and `S = R + D` of `G`,
`∂Λ/∂R = −(1 − G(S))/(r + λ) − (G(S) − G(R))/(r + λ + θq(θ)) < 0` (here `b = 1/(r + λ)`,
`a = 1/(r + λ + θq(θ))`, written with `1 − G(c) = μ(c, ∞)`). -/
theorem eq_4_53 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {a b D R : ℝ} (hR : μ {R} = 0) (hS : μ {R + D} = 0) :
    HasDerivAt (fun R' => a * jd_Phi μ R' + (b - a) * jd_Phi μ (R' + D))
      (-(b * (1 - jd_G μ (R + D))) - a * (jd_G μ (R + D) - jd_G μ R)) R := by
  have h1 := (jd_Phi_hasDerivAt hint hR).const_mul a
  have h2 : HasDerivAt (fun y => jd_Phi μ (y + D)) (-μ.real (Set.Ioi (R + D))) R :=
    (jd_Phi_hasDerivAt hint hS).comp_add_const R D
  convert h1.add (h2.const_mul (b - a)) using 1
  rw [← jd_one_sub_G μ R, ← jd_one_sub_G μ (R + D)]
  ring

/-- Pissarides, (4.53), p. 112, the sign: `∂Λ/∂R < 0` when `0 < a ≤ b`, given that
`G(S) ≤ 1` and `G(R) < 1` (some shocks lead to continuing jobs). -/
theorem option_dLam_dR_neg {a b GR GS : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS1 : GS ≤ 1) (hR1 : GR < 1) : -(b * (1 - GS)) - a * (GS - GR) < 0 := by
  have h1 : a * (1 - GS) ≤ b * (1 - GS) := mul_le_mul_of_nonneg_right hab (by linarith)
  have h2 : 0 < a * (1 - GR) := mul_pos ha (by linarith)
  nlinarith

/-- Pissarides, (4.54), p. 112: "Also trivially `∂Λ/∂σ = (1 − G(S))/((r + λ)p) > 0`": at fixed `R`
and `θ`, (4.44) gives `S(σ) = R + (r + λ + θq(θ))(βc/((1 − β)q(θ)) − σ/(pθq(θ)))`, and at a non-atom
`S` of `G`, `d/dσ [aΦ(R) + (b − a)Φ(S(σ))] = (1 − G(S))/((r + λ)p)` (with `f = θq(θ) > 0`,
`a = 1/(r + λ + f)`, `b = 1/(r + λ)`). -/
theorem eq_4_54 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {r lam f p k R σ : ℝ} (hrl : 0 < r + lam) (hf : 0 < f) (hp : p ≠ 0)
    (hS : μ {R + (r + lam + f) * (k - σ / p / f)} = 0) :
    HasDerivAt (fun σ' => 1 / (r + lam + f) * jd_Phi μ R +
        (1 / (r + lam) - 1 / (r + lam + f)) * jd_Phi μ (R + (r + lam + f) * (k - σ' / p / f)))
      ((1 - jd_G μ (R + (r + lam + f) * (k - σ / p / f))) / ((r + lam) * p)) σ := by
  have hlin : HasDerivAt (fun σ' => R + (r + lam + f) * (k - σ' / p / f))
      (-((r + lam + f) / (p * f))) σ := by
    have h0 : HasDerivAt (fun σ' : ℝ => σ' / p / f) (1 / p / f) σ :=
      ((hasDerivAt_id σ).div_const p).div_const f
    have := ((h0.const_sub k).const_mul (r + lam + f)).const_add R
    convert this using 1
    field_simp
  have h2 := (jd_Phi_hasDerivAt hint hS).comp σ hlin
  refine ((hasDerivAt_const σ (1 / (r + lam + f) * jd_Phi μ R)).add
    (h2.const_mul (1 / (r + lam) - 1 / (r + lam + f)))).congr_deriv ?_
  rw [← jd_one_sub_G]
  have h3 : 0 < r + lam + f := by linarith
  field_simp
  ring

/-- Pissarides, (4.56), p. 113: "The job destruction condition (4.55) is upward-sloping because by
substitution, `1 + λ∂Λ/∂R > 0`": with `∂Λ/∂R` from (4.53), `λ ≥ 0`, `r > 0`. -/
theorem eq_4_56 {r lam f GR GS : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hf : 0 ≤ f) (hRS : GR ≤ GS)
    (hR0 : 0 ≤ GR) :
    0 < 1 + lam * (-(1 / (r + lam) * (1 - GS)) - 1 / (r + lam + f) * (GS - GR)) := by
  have hrl : 0 < r + lam := by linarith
  have hrf : 0 < r + lam + f := by linarith
  have ha : 1 / (r + lam + f) ≤ 1 / (r + lam) := one_div_le_one_div_of_le hrl (by linarith)
  have hb : lam * (1 / (r + lam)) < 1 := by
    rw [mul_one_div, div_lt_one hrl]; linarith
  have hsum : 1 / (r + lam) * (1 - GS) + 1 / (r + lam + f) * (GS - GR) ≤ 1 / (r + lam) := by
    have := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ GS - GR)
    have : 0 ≤ 1 / (r + lam) * GR := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left hsum hlam
  linarith

/-- The comparison bound behind uniqueness and the comparative statics: if `0 ≤ a′ ≤ a ≤ b`,
`d ≥ 0`, `R − d ≤ R′` and `T − d ≤ T′`, then `Λ(a′, R′, T′) ≤ Λ(a, R, T) + bd` (moving both
thresholds down by at most `d` raises the option value by at most `bd`). -/
theorem option_H_le_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a a' b d R R' T T' : ℝ} (ha' : 0 ≤ a') (haa : a' ≤ a)
    (hab : a ≤ b) (hd : 0 ≤ d) (hR : R - d ≤ R') (hT : T - d ≤ T') :
    option_H μ a' b R' T' ≤ option_H μ a b R T + b * d := by
  have hpt : ∀ s, option_h a' b R' T' s ≤ option_h a b R T s + b * d := fun s => by
    have hb0 : 0 ≤ b := by linarith
    have hbd : 0 ≤ b * d := mul_nonneg hb0 hd
    have hmax : max (a * (s - R)) 0 ≤ option_h a b R T s :=
      max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
    unfold option_h at hmax ⊢
    refine max_le (max_le ?_ ?_) (by linarith [le_max_right (max (a * (s - R)) (b * (s - T))) 0])
    · rcases le_total (s - R') 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos ha' h
        linarith [le_max_right (max (a * (s - R)) (b * (s - T))) 0]
      · have h1 : a' * (s - R') ≤ a * (s - R') := mul_le_mul_of_nonneg_right haa h
        have h2 : a * (s - R') ≤ a * (s - R) + a * d := by nlinarith
        have h3 : a * d ≤ b * d := mul_le_mul_of_nonneg_right hab hd
        have h4 : a * (s - R) ≤ max (a * (s - R)) 0 := le_max_left _ _
        linarith
    · have : b * (s - T') ≤ b * (s - T) + b * d := by nlinarith
      linarith [le_max_right (a * (s - R)) (b * (s - T)),
        le_max_left (max (a * (s - R)) (b * (s - T))) 0]
  unfold option_H
  have := integral_mono (f := fun s => option_h a' b R' T' s)
    (g := fun s => option_h a b R T s + b * d) (option_h_integrable hint a' b R' T')
    ((option_h_integrable hint a b R T).add (integrable_const (b * d))) hpt
  have e : ∫ s, (option_h a b R T s + b * d) ∂μ = ∫ s, option_h a b R T s ∂μ + b * d := by
    rw [integral_add (option_h_integrable hint _ _ _ _) (integrable_const _)]
    simp
  linarith

/-- The bound behind "`S` falls" (`SearchCost`): if `0 ≤ a₁ ≤ a₂` and `R₁ ≤ R₂`, then
`Λ(a₁, R₁, T₁) − Λ(a₂, R₂, T₂) ≤ max(a₂(R₂ − R₁), b(T₂ − T₁))`. -/
theorem option_H_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a₁ a₂ b R₁ R₂ T₁ T₂ : ℝ} (ha₁ : 0 ≤ a₁) (haa : a₁ ≤ a₂)
    (hR : R₁ ≤ R₂) :
    option_H μ a₁ b R₁ T₁ - option_H μ a₂ b R₂ T₂ ≤ max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) := by
  have hM0 : 0 ≤ max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) :=
    le_max_of_le_left (mul_nonneg (by linarith) (by linarith))
  have hpt : ∀ s, option_h a₁ b R₁ T₁ s ≤
      option_h a₂ b R₂ T₂ s + max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) := fun s => by
    have h2a : a₂ * (s - R₂) ≤ option_h a₂ b R₂ T₂ s := le_max_of_le_left (le_max_left _ _)
    have h2b : b * (s - T₂) ≤ option_h a₂ b R₂ T₂ s := le_max_of_le_left (le_max_right _ _)
    have h20 : 0 ≤ option_h a₂ b R₂ T₂ s := le_max_right _ _
    have hMa := le_max_left (a₂ * (R₂ - R₁)) (b * (T₂ - T₁))
    have hMb := le_max_right (a₂ * (R₂ - R₁)) (b * (T₂ - T₁))
    unfold option_h at h2a h2b h20 ⊢
    refine max_le (max_le ?_ ?_) (by linarith)
    · rcases le_total (s - R₁) 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos ha₁ h; linarith
      · have h1 : a₁ * (s - R₁) ≤ a₂ * (s - R₁) := mul_le_mul_of_nonneg_right haa h
        have h3 : a₂ * (s - R₁) = a₂ * (s - R₂) + a₂ * (R₂ - R₁) := by ring
        linarith
    · have : b * (s - T₁) = b * (s - T₂) + b * (T₂ - T₁) := by ring
      linarith
  unfold option_H
  have := integral_mono (f := fun s => option_h a₁ b R₁ T₁ s)
    (g := fun s => option_h a₂ b R₂ T₂ s + max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)))
    (option_h_integrable hint a₁ b R₁ T₁)
    ((option_h_integrable hint a₂ b R₂ T₂).add (integrable_const _)) hpt
  have e : ∫ s, (option_h a₂ b R₂ T₂ s + max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁))) ∂μ =
      ∫ s, option_h a₂ b R₂ T₂ s ∂μ + max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) := by
    rw [integral_add (option_h_integrable hint _ _ _ _) (integrable_const _)]
    simp
  linarith

end Pissarides.OnTheJobSearch

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §4.3: equilibrium with on-the-job search

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.3, pp. 109–114, (4.36)–(4.47) and
(4.55). Throughout `f = θq(θ)`, `K = βcθ/(1 − β) − σ/p` (`eqm_K`), and `S` is the search
reservation productivity of (4.44) (`eqm_S`). The block that determines `(R, θ)` is the job
creation condition (4.47) (`eqm_JC`) and the job destruction condition (4.55) (`eqm_JD`), whose
option value is `option_Lam`; given `(R, θ)`, (4.44) gives `S`.

* `eq_4_36_converges`, `eq_4_37`, `eq_4_38`, `eq_4_39`: the dynamics and steady state of the
  stock `e` of employed job seekers, unemployment, and vacancies `v = θ(u + e)`.
* `eq_4_40`, `eq_4_41`, `eqm_values_increasing`, `eq_4_42`, `eq_4_43`, `eq_4_44`, `eq_4_45`,
  `eq_4_46`, `eq_4_47`, `eq_4_49`, `eq_4_55`: the derivation of the block from the value system.
* `eqm_S_sub_R`, `eqm_h44`, `eqm_S_lt_one`, `eqm_zero_cost_joint`: `S − R = (r + λ + f)K/f`, the
  identity linking (4.44) to the option value, `S < 1` at every `σ ≥ 0` (p. 108), and at zero
  search cost the joint criterion (4.35) holds at every `x ≤ 1` (p. 109).
* `eqm_solution_exists`: conversely, every solution of (4.47) and (4.55) with `K ≥ 0` gives a
  solution of the full value system (4.20)–(4.26), with the `max` inside the integrals, in which
  workers search exactly at `x ≤ S` (a verification theorem for the book's guess-and-verify).
* `eqm_JC_tilde`, `eqm_compare`, `eqm_unique`, `eqm_compare_strict`: in terms of `R − σ/p` the job
  creation condition does not involve `σ`, and the system depends on `z/p` and `σ/p` only. If
  `z/p` and `σ/p` are both weakly higher, equilibrium `θ` is weakly lower and `R − σ/p` weakly
  higher; hence `(R, θ)` is unique (p. 114). `eqm_exists_sigma_zero`,
  `eqm_existsUnique_sigma_zero`: at `σ = 0` an equilibrium exists (and is unique) under explicit
  boundary conditions.
* `eqm_Lam_le`, `eqm_JC_left`: the option value is lower than without on-the-job search, and at
  given `R` the job creation curve lies to the left of (4.14) (p. 113).

Departures: the value equations are taken as hypotheses (as in Chapter 2) and their solution is
exhibited (`eqm_solution_exists`) rather than obtained as a fixed point; uniqueness of `(R, θ)`
is proved by comparing equilibria, not read off a diagram. `θq(θ)` is assumed nondecreasing
(the book's `η < 1`). Existence is proved at `σ = 0` only: for `σ > 0` the book's standing
assumption `S > R` (`K ≥ 0`) restricts `θ` to `θ ≥ (1 − β)σ/(βpc)`, and the boundary behaviour of
the block there is not discussed in the book.
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- The normalised net gain from search `K = βcθ/(1 − β) − σ/p` (the bracket of (4.49)/`p`). -/
noncomputable def eqm_K (β c p σ θ : ℝ) : ℝ := β * c * θ / (1 - β) - σ / p

/-- Pissarides, (4.44), p. 111: the search reservation productivity
`S = R + (r + λ + θq(θ))(βc/((1 − β)q(θ)) − (σ/p)/(θq(θ)))`. -/
noncomputable def eqm_S (q : ℝ → ℝ) (r lam β c p σ R θ : ℝ) : ℝ :=
  R + (r + lam + θ * q θ) * (β / (1 - β) * c / q θ - σ / p / (θ * q θ))

/-- Pissarides, (4.47), p. 111: the job creation condition
`(1 − β)(1 − R)/(r + λ) = c/q(θ) + (βcθ − (1 − β)σ/p)/(r + λ)`. -/
def eqm_JC (q : ℝ → ℝ) (r lam β c p σ R θ : ℝ) : Prop :=
  (1 - β) * (1 - R) / (r + lam) = c / q θ + (β * c * θ - (1 - β) * (σ / p)) / (r + lam)

/-- Pissarides, (4.55), p. 113: the job destruction condition `R + λΛ(R, θ, σ) = (z + σ)/p`. -/
def eqm_JD (μ : Measure ℝ) (q : ℝ → ℝ) (r lam β c p z σ R θ : ℝ) : Prop :=
  R + lam * option_Lam μ r lam (θ * q θ) (eqm_K β c p σ θ) R = (z + σ) / p

/-- Pissarides, (4.36)–(4.37), pp. 109–110: with `u`, `R`, `S`, `θ` constant, every solution of
`ė = λ(1 − u)[G(S) − G(R)] − λe − θq(θ)e` converges to the steady state
`e = λ[G(S) − G(R)](1 − u)/(λ + θq(θ))`, monotonically in distance (for a positive inflow
`s = λ(1 − u)[G(S) − G(R)] < λ + θq(θ)`). -/
theorem eq_4_36_converges {lam f s : ℝ} {e : ℝ → ℝ} (hs : 0 < s) (hsf : s < lam + f)
    (he : ∀ t, 0 ≤ t → HasDerivAt e (s - lam * e t - f * e t) t) :
    Tendsto e atTop (𝓝 (s / (lam + f))) ∧
      AntitoneOn (fun t => |e t - s / (lam + f)|) (Set.Ici 0) := by
  have he' : ∀ t, 0 ≤ t → HasDerivAt e (s * (1 - e t) - (lam + f - s) * e t) t :=
    fun t ht => (he t ht).congr_deriv (by ring)
  have h := Pissarides.LaborMarket.eq_1_3_converges hs (by linarith) he'
  rw [show s + (lam + f - s) = lam + f by ring] at h
  exact h

/-- Pissarides, (4.37), p. 110: "In the steady state `e = λ[G(S) − G(R)](1 − u)/(λ + θq(θ))`". -/
theorem eq_4_37 {lam f u GR GS e : ℝ} (hlf : 0 < lam + f) :
    lam * (1 - u) * (GS - GR) - lam * e - f * e = 0 ↔
      e = lam * (GS - GR) / (lam + f) * (1 - u) := by
  rw [div_mul_eq_mul_div, eq_div_iff hlf.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, (4.38), p. 110: "The evolution of unemployment is given as before by
`u̇ = λG(R)(1 − u) − θq(θ)u`", so (with `R`, `θ` constant) unemployment converges to
`λG(R)/(λG(R) + θq(θ))` whatever the stock of employed job seekers (Chapter 2's (2.2)). -/
theorem eq_4_38 {lam GR f : ℝ} {u : ℝ → ℝ} (hlG : 0 < lam * GR) (hf : 0 < f)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * GR * (1 - u t) - f * u t) t) :
    Tendsto u atTop (𝓝 (lam * GR / (lam * GR + f))) :=
  (Pissarides.LaborMarket.eq_1_3_converges hlG hf hu).1

/-- Pissarides, (4.39), p. 110: with `θ = v/(u + e)` (vacancies per job seeker) and `u + e > 0`,
`v = θ(u + e)`. -/
theorem eq_4_39 {u e v : ℝ} (hue : 0 < u + e) : v = v / (u + e) * (u + e) := by
  field_simp

/-- Pissarides, (4.40), p. 110: substituting the wage (4.27) into (4.25),
`(r + λ)Jⁿˢ(x) = (1 − β)(px − z) − βpcθ + λ∫_R^1 max(Jⁿˢ, Jˢ)dG`. -/
theorem eq_4_40 {Jns wns : ℝ → ℝ} {r lam β p c z θ IJ x : ℝ}
    (h25 : r * Jns x = p * x - wns x + lam * IJ - lam * Jns x)
    (h27 : wns x = (1 - β) * z + β * p * (x + c * θ)) :
    (r + lam) * Jns x = (1 - β) * (p * x - z) - β * p * c * θ + lam * IJ := by
  rw [h27] at h25
  linear_combination h25

/-- Pissarides, (4.41), p. 110: substituting the wage (4.28) into (4.24),
`(r + λ + θq(θ))Jˢ(x) = (1 − β)(px − z − σ) + λ∫_R^1 max(Jⁿˢ, Jˢ)dG`. -/
theorem eq_4_41 {Js ws : ℝ → ℝ} {r lam σ β p z f IJ x : ℝ}
    (h24 : r * Js x = p * x - ws x + lam * IJ - (lam + f) * Js x)
    (h28 : ws x = (1 - β) * (z + σ) + β * p * x) :
    (r + lam + f) * Js x = (1 - β) * (p * x - z - σ) + lam * IJ := by
  rw [h28] at h24
  linear_combination h24

/-- Pissarides, p. 110: "It follows trivially from these expressions that both `Jⁿˢ(x)` and
`Jˢ(x)` are increasing in `x`, confirming the fact that the reservation properties hold for both
`S` and `R`": both are affine with slopes `(1 − β)p/(r + λ)` and `(1 − β)p/(r + λ + θq(θ))`. -/
theorem eqm_values_increasing {Js Jns : ℝ → ℝ} {r lam σ β p c z θ f IJ : ℝ} (hp : 0 < p)
    (hβ1 : β < 1) (hrl : 0 < r + lam) (hf : 0 ≤ f)
    (h40 : ∀ x, (r + lam) * Jns x = (1 - β) * (p * x - z) - β * p * c * θ + lam * IJ)
    (h41 : ∀ x, (r + lam + f) * Js x = (1 - β) * (p * x - z - σ) + lam * IJ) :
    StrictMono Jns ∧ StrictMono Js := by
  have hk : 0 < (1 - β) * p := mul_pos (by linarith) hp
  constructor
  · intro x y hxy
    have e : (r + lam) * (Jns y - Jns x) = (1 - β) * p * (y - x) := by
      linear_combination h40 y - h40 x
    have : 0 < (r + lam) * (Jns y - Jns x) := by rw [e]; exact mul_pos hk (by linarith)
    have := pos_of_mul_pos_right this hrl.le
    linarith
  · intro x y hxy
    have e : (r + lam + f) * (Js y - Js x) = (1 - β) * p * (y - x) := by
      linear_combination h41 y - h41 x
    have : 0 < (r + lam + f) * (Js y - Js x) := by rw [e]; exact mul_pos hk (by linarith)
    have := pos_of_mul_pos_right this (by linarith)
    linarith

/-- Pissarides, (4.42), p. 111: "The expected profit from the job with the reservation
productivity `S` has the property that `Jⁿˢ(S) = Jˢ(S) ≡ J(S)`. Hence (4.40) and (4.41) imply ...
`J(S) = βpc/q(θ) − (1 − β)σ/(θq(θ))`" (for `θ, q(θ) ≠ 0`). -/
theorem eq_4_42 {r lam σ β p c z θ qθ IJ S JS : ℝ} (hθ : θ ≠ 0) (hq : qθ ≠ 0)
    (h40 : (r + lam) * JS = (1 - β) * (p * S - z) - β * p * c * θ + lam * IJ)
    (h41 : (r + lam + θ * qθ) * JS = (1 - β) * (p * S - z - σ) + lam * IJ) :
    JS = β * (p * c / qθ) - (1 - β) * (σ / (θ * qθ)) := by
  have e : θ * qθ * JS = β * p * c * θ - (1 - β) * σ := by linear_combination h41 - h40
  field_simp
  linear_combination e

/-- Pissarides, (4.43), p. 111: "as before, `Jˢ(R) = 0`, so (4.41) implies that for all `x` in the
range `[R, S]`, `Jˢ(x) = (1 − β)p(x − R)/(r + λ + θq(θ))`". -/
theorem eq_4_43 {Js : ℝ → ℝ} {r lam σ β p z f IJ R : ℝ} (hrf : 0 < r + lam + f)
    (h41 : ∀ x, (r + lam + f) * Js x = (1 - β) * (p * x - z - σ) + lam * IJ) (hR : Js R = 0)
    (x : ℝ) : Js x = (1 - β) * p * (x - R) / (r + lam + f) := by
  rw [eq_div_iff hrf.ne']
  have := h41 R
  rw [hR] at this
  linear_combination h41 x - this

/-- Pissarides, (4.44), p. 111: "Combining (4.42) and (4.43) for `x = S`, we get ... the search
reservation threshold `S`: `(S − R)/(r + λ + θq(θ)) = (β/(1 − β))c/q(θ) − (σ/p)/(θq(θ))`". -/
theorem eq_4_44 {r lam σ β p c θ qθ R S JS : ℝ} (hp : p ≠ 0) (hβ1 : β < 1)
    (hrf : r + lam + θ * qθ ≠ 0) (hθ : θ ≠ 0) (hq : qθ ≠ 0)
    (h42 : JS = β * (p * c / qθ) - (1 - β) * (σ / (θ * qθ)))
    (h43 : JS = (1 - β) * p * (S - R) / (r + lam + θ * qθ)) :
    (S - R) / (r + lam + θ * qθ) = β / (1 - β) * (c / qθ) - σ / p / (θ * qθ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : (S - R) / (r + lam + θ * qθ) =
      ((1 - β) * p * (S - R) / (r + lam + θ * qθ)) / ((1 - β) * p) := by
    field_simp
  rw [e, ← h43, h42]
  field_simp

/-- Pissarides, (4.45), p. 111: "From (4.40) we get that
`(r + λ)[Jⁿˢ(1) − J(S)] = (1 − β)p(1 − S)`". -/
theorem eq_4_45 {Jns : ℝ → ℝ} {r lam β p c z θ IJ S : ℝ}
    (h40 : ∀ x, (r + lam) * Jns x = (1 - β) * (p * x - z) - β * p * c * θ + lam * IJ) :
    (r + lam) * (Jns 1 - Jns S) = (1 - β) * p * (1 - S) := by
  linear_combination h40 1 - h40 S

/-- Pissarides, (4.46), p. 111: "Making use of (4.42) and the free entry condition
`Jⁿˢ(1) = pc/q(θ)`, we derive `(1 − S)/(r + λ) = c/q(θ) + (σ/p)/(θq(θ))`". -/
theorem eq_4_46 {r lam σ β p c θ qθ S J1 JS : ℝ} (hp : p ≠ 0) (hβ1 : β < 1) (hrl : r + lam ≠ 0)
    (hθ : θ ≠ 0) (hq : qθ ≠ 0) (h45 : (r + lam) * (J1 - JS) = (1 - β) * p * (1 - S))
    (h42 : JS = β * (p * c / qθ) - (1 - β) * (σ / (θ * qθ))) (h6 : J1 = p * c / qθ) :
    (1 - S) / (r + lam) = c / qθ + σ / p / (θ * qθ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : (1 - S) / (r + lam) = (J1 - JS) / ((1 - β) * p) := by
    rw [div_eq_div_iff hrl (mul_ne_zero h1 hp)]
    linear_combination (-1 : ℝ) * h45
  rw [e, h42, h6]
  field_simp
  ring

/-- Pissarides, (4.47), p. 111: "It can be turned into a more familiar form by making use of the
search condition (4.44)": (4.44) and (4.46) give
`(1 − β)(1 − R)/(r + λ) = c/q(θ) + (βcθ − (1 − β)σ/p)/(r + λ)`. -/
theorem eq_4_47 {q : ℝ → ℝ} {r lam σ β p c θ R S : ℝ} (hβ1 : β < 1) (hrl : 0 < r + lam)
    (hθ : 0 < θ) (hq : 0 < q θ)
    (h44 : (S - R) / (r + lam + θ * q θ) = β / (1 - β) * (c / q θ) - σ / p / (θ * q θ))
    (h46 : (1 - S) / (r + lam) = c / q θ + σ / p / (θ * q θ)) : eqm_JC q r lam β c p σ R θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hrf : 0 < r + lam + θ * q θ := by have := mul_pos hθ hq; linarith
  unfold eqm_JC
  rw [div_eq_iff hrf.ne'] at h44
  rw [div_eq_iff hrl.ne'] at h46
  have e : 1 - R = (1 - S) + (S - R) := by ring
  rw [e, h44, h46]
  field_simp
  ring

/-- Pissarides, (4.49), p. 112: "a similar expression for `Jⁿˢ(x)` derived from (4.40),
`Jⁿˢ(x) = (1 − β)p(x − R)/(r + λ) − ((1 − β)/(r + λ))(βpcθ/(1 − β) − σ)`", using (4.41) at `R`
(`Jˢ(R) = 0`). -/
theorem eq_4_49 {Js Jns : ℝ → ℝ} {r lam σ β p c z θ f IJ R : ℝ} (hβ1 : β < 1)
    (hrl : 0 < r + lam)
    (h40 : ∀ x, (r + lam) * Jns x = (1 - β) * (p * x - z) - β * p * c * θ + lam * IJ)
    (h41 : (r + lam + f) * Js R = (1 - β) * (p * R - z - σ) + lam * IJ) (hR : Js R = 0) (x : ℝ) :
    Jns x = (1 - β) / (r + lam) * p * (x - R) -
      (1 - β) / (r + lam) * (β / (1 - β) * p * c * θ - σ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [hR, mul_zero] at h41
  have := h40 x
  have e : (r + lam) * Jns x = (1 - β) * p * (x - R) - (β * p * c * θ - (1 - β) * σ) := by
    linear_combination this - h41
  rw [show Jns x = (r + lam) * Jns x / (r + lam) by field_simp, e]
  field_simp

/-- Pissarides, (4.55), p. 113: "Making use now of (4.41) and (4.51), we re-write the job
destruction condition `Jˢ(R) = 0` as `R + λΛ(R, θ, σ) = (z + σ)/p`": if (4.41) holds at `R` with
`Jˢ(R) = 0` and the option-value integral is `(1 − β)pΛ` (`eq_4_48`). -/
theorem eq_4_55 {r lam σ β p z f IJ R Lam : ℝ} (hp : p ≠ 0) (hβ1 : β < 1)
    (h41 : (r + lam + f) * 0 = (1 - β) * (p * R - z - σ) + lam * IJ)
    (h48 : IJ = (1 - β) * p * Lam) : R + lam * Lam = (z + σ) / p := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [h48] at h41
  rw [eq_div_iff hp]
  apply mul_left_cancel₀ h1
  linear_combination -h41

/-- Pissarides, (4.44), p. 111: `S − R = (r + λ + θq(θ))K/(θq(θ))` with
`K = βcθ/(1 − β) − σ/p`; so `S ≥ R` iff `K ≥ 0` ("we assume that the cost `σ` is sufficiently
small to imply ... `S > R`", p. 105). -/
theorem eqm_S_sub_R {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hθ : 0 < θ) (hq : 0 < q θ) :
    eqm_S q r lam β c p σ R θ - R = (r + lam + θ * q θ) * eqm_K β c p σ θ / (θ * q θ) := by
  unfold eqm_S eqm_K
  field_simp
  ring

/-- The search condition (4.44) in the form used by the option value: with `a = 1/(r + λ + f)`,
`b = 1/(r + λ)`, `(b − a)(S − R) = bK`. -/
theorem eqm_h44 {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hrl : 0 < r + lam) (hθ : 0 < θ)
    (hq : 0 < q θ) :
    (1 / (r + lam) - 1 / (r + lam + θ * q θ)) * (eqm_S q r lam β c p σ R θ - R) =
      1 / (r + lam) * (R + eqm_K β c p σ θ - R) := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  rw [eqm_S_sub_R hθ hq]
  have : 0 < r + lam + θ * q θ := by linarith
  field_simp
  ring

/-- Pissarides, (4.51), p. 112: in equilibrium (`K ≥ 0`, so `S ≥ R`),
`Λ = Φ(R)/(r + λ + θq(θ)) + (1/(r + λ) − 1/(r + λ + θq(θ)))Φ(S)`. -/
theorem eqm_Lam_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hrl : 0 < r + lam) (hθ : 0 < θ) (hq : 0 < q θ)
    (hK : 0 ≤ eqm_K β c p σ θ) :
    option_Lam μ r lam (θ * q θ) (eqm_K β c p σ θ) R =
      1 / (r + lam + θ * q θ) * jd_Phi μ R +
        (1 / (r + lam) - 1 / (r + lam + θ * q θ)) * jd_Phi μ (eqm_S q r lam β c p σ R θ) := by
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have hrf : 0 < r + lam + θ * q θ := by linarith
  have hab : 1 / (r + lam + θ * q θ) ≤ 1 / (r + lam) :=
    one_div_le_one_div_of_le hrl (by linarith)
  have hRS : R ≤ eqm_S q r lam β c p σ R θ := by
    have := eqm_S_sub_R (r := r) (lam := lam) (β := β) (c := c) (p := p) (σ := σ) (R := R) hθ hq
    have : 0 ≤ (r + lam + θ * q θ) * eqm_K β c p σ θ / (θ * q θ) := by positivity
    linarith
  exact eq_4_51 hint (by positivity) hab hRS (eqm_h44 hrl hθ hq)

/-- Pissarides, p. 113: "The option value now is lower, however, by an amount that depends on
the returns from on-the-job search": in equilibrium (`K ≥ 0`) the normalised option value is at
most the option value `Φ(R)/(r + λ)` of a job without on-the-job search (Chapter 2's (2.15)). -/
theorem eqm_Lam_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hrl : 0 < r + lam) (hθ : 0 < θ) (hq : 0 < q θ)
    (hK : 0 ≤ eqm_K β c p σ θ) :
    option_Lam μ r lam (θ * q θ) (eqm_K β c p σ θ) R ≤ 1 / (r + lam) * jd_Phi μ R := by
  rw [eqm_Lam_eq hint hrl hθ hq hK]
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have hab : 1 / (r + lam + θ * q θ) ≤ 1 / (r + lam) :=
    one_div_le_one_div_of_le hrl (by linarith)
  have hRS : R ≤ eqm_S q r lam β c p σ R θ := by
    have := eqm_S_sub_R (r := r) (lam := lam) (β := β) (c := c) (p := p) (σ := σ) (R := R) hθ hq
    have : 0 ≤ (r + lam + θ * q θ) * eqm_K β c p σ θ / (θ * q θ) := by
      have : 0 < r + lam + θ * q θ := by linarith
      positivity
    linarith
  have hΦ := jd_Phi_antitone hint hRS
  have := mul_le_mul_of_nonneg_left hΦ (by linarith : 0 ≤ 1 / (r + lam) - 1 / (r + lam + θ * q θ))
  linarith

/-- Pissarides, p. 113: "For given `R`, however, the curve now lies to the left of the one without
on-the-job search, namely at given `R`, market tightness is everywhere less": if `(R, θ₀)` solves
the job creation condition without search ((2.14)/(4.14)) and `(R, θ)` solves (4.47) with `K ≥ 0`,
then `θ ≤ θ₀` (for `q` positive and strictly decreasing, `c > 0`, `β < 1`, `r + λ > 0`). -/
theorem eqm_JC_left {q : ℝ → ℝ} {r lam β c p σ R θ θ₀ : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ : 0 < θ)
    (hθ₀ : 0 < θ₀) (hK : 0 ≤ eqm_K β c p σ θ)
    (h14 : Pissarides.JobDestruction.equilibrium_JC q r lam β c R θ₀)
    (h47 : eqm_JC q r lam β c p σ R θ) : θ ≤ θ₀ := by
  unfold Pissarides.JobDestruction.equilibrium_JC at h14
  unfold eqm_JC at h47
  have h1 : 0 < 1 - β := by linarith
  have hKe : β * c * θ - (1 - β) * (σ / p) = (1 - β) * eqm_K β c p σ θ := by
    unfold eqm_K; field_simp
  rw [hKe] at h47
  have hle : c / q θ ≤ c / q θ₀ := by
    have : 0 ≤ (1 - β) * eqm_K β c p σ θ / (r + lam) := by positivity
    linarith
  by_contra hcon
  have hlt : θ₀ < θ := not_le.mp hcon
  have hqq : q θ < q θ₀ := hanti hθ₀ hθ hlt
  have : c / q θ₀ < c / q θ := div_lt_div_of_pos_left hc (hq θ hθ) hqq
  linarith

/-- Pissarides, p. 108: "That is, `S < 1` at all `σ ≥ 0`": by (4.46),
`1 − S = (r + λ)(c/q(θ) + (σ/p)/(θq(θ))) > 0` for `c > 0`, `σ/p ≥ 0`. -/
theorem eqm_S_lt_one {r lam σ p c θ qθ S : ℝ} (hrl : 0 < r + lam) (hc : 0 < c) (hθ : 0 < θ)
    (hq : 0 < qθ) (hσ : 0 ≤ σ / p) (h46 : (1 - S) / (r + lam) = c / qθ + σ / p / (θ * qθ)) :
    S < 1 := by
  have : 0 < c / qθ + σ / p / (θ * qθ) := by
    have := div_pos hc hq
    have : 0 ≤ σ / p / (θ * qθ) := div_nonneg hσ (mul_pos hθ hq).le
    linarith
  rw [← h46] at this
  have := (div_pos_iff_of_pos_right hrl).mp this
  linarith

/-- Pissarides, p. 109: "if the cost of search is zero, all workers in jobs below maximum
productivity should search. But if `β < 1` ... there are some workers with productivity strictly
below maximum that do not search": with `Jˢ(x) = κa(x − R)` and `Jⁿˢ(x) = κb(x − R − K)`, `κ > 0`,
`0 < a < b` and `(b − a)(S − R) = bK`, if `S < 1` then `Jˢ(x) < Jⁿˢ(1)` for every `x ≤ 1` (at
`σ = 0` the joint criterion (4.35) holds everywhere), while privately nobody searches at
`x ∈ (S, 1]` (`Jˢ(x) > Jⁿˢ(x)` fails there). -/
theorem eqm_zero_cost_joint {κ a b R S K : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hab : a < b)
    (h44 : (b - a) * (S - R) = b * K) (hS1 : S < 1) :
    (∀ x, x ≤ 1 → κ * (a * (x - R)) < κ * (b * (1 - (R + K)))) ∧
      ∀ x, S < x → κ * (a * (x - R)) < κ * (b * (x - (R + K))) := by
  have key : ∀ x, b * (x - (R + K)) - a * (x - R) = (b - a) * (x - S) := fun x => by
    linear_combination h44
  constructor
  · intro x hx
    apply mul_lt_mul_of_pos_left _ hκ
    have h1 := key 1
    have : 0 < (b - a) * (1 - S) := mul_pos (by linarith) (by linarith)
    have : a * (x - R) ≤ a * (1 - R) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    linarith
  · intro x hx
    apply mul_lt_mul_of_pos_left _ hκ
    have h1 := key x
    have : 0 < (b - a) * (x - S) := mul_pos (by linarith) (by linarith)
    linarith

/-- Pissarides, (4.47), p. 113, in terms of `R̃ = R − σ/p`: the job creation condition is
`(1 − β)(1 − R̃) = (r + λ)c/q(θ) + βcθ`, which does not involve `σ` (for `r + λ > 0`). -/
theorem eqm_JC_tilde {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hrl : 0 < r + lam) :
    eqm_JC q r lam β c p σ R θ ↔
      (1 - β) * (1 - (R - σ / p)) = (r + lam) * (c / q θ) + β * c * θ := by
  unfold eqm_JC
  have e : c / q θ + (β * c * θ - (1 - β) * (σ / p)) / (r + lam) =
      ((r + lam) * (c / q θ) + (β * c * θ - (1 - β) * (σ / p))) / (r + lam) := by
    field_simp
  rw [e, div_left_inj' hrl.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 113 ("The job creation condition (4.47) gives a negatively sloped curve in
`R, θ` space"): along (4.47) written in `R̃ = R − σ/p`, `θ₁ ≤ θ₂` implies `R̃₂ ≤ R̃₁`, strictly if
`θ₁ < θ₂` (for `q` positive and strictly decreasing, `0 ≤ β < 1`, `c > 0`, `r + λ > 0`). -/
theorem eqm_JC_mono {q : ℝ → ℝ} {r lam β c t₁ t₂ R₁' R₂' : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (hβ0 : 0 ≤ β) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hle : t₁ ≤ t₂)
    (e₁ : (1 - β) * (1 - R₁') = (r + lam) * (c / q t₁) + β * c * t₁)
    (e₂ : (1 - β) * (1 - R₂') = (r + lam) * (c / q t₂) + β * c * t₂) :
    R₂' ≤ R₁' ∧ (t₁ < t₂ → R₂' < R₁') := by
  have h1β : 0 < 1 - β := by linarith
  have hqt₁ := hq t₁ ht₁
  have hqt₂ := hq t₂ ht₂
  have hqq : q t₂ ≤ q t₁ := by
    rcases hle.lt_or_eq with h | h
    · exact (hanti ht₁ ht₂ h).le
    · rw [h]
  have hcq : c / q t₁ ≤ c / q t₂ := div_le_div_of_nonneg_left hc.le hqt₂ hqq
  have hb : β * c * t₁ ≤ β * c * t₂ := mul_le_mul_of_nonneg_left hle (mul_nonneg hβ0 hc.le)
  have hcq' := mul_le_mul_of_nonneg_left hcq hrl.le
  refine ⟨by nlinarith, fun hlt => ?_⟩
  have hcq2 : c / q t₁ < c / q t₂ := div_lt_div_of_pos_left hc hqt₂ (hanti ht₁ ht₂ hlt)
  have := mul_lt_mul_of_pos_left hcq2 hrl
  nlinarith

/-- Pissarides, pp. 113–120 (the comparison behind uniqueness and the comparative statics):
`(R₁, θ₁)` and `(R₂, θ₂)` solve (4.47) and (4.55) at `(p₁, z₁, σ₁)` and `(p₂, z₂, σ₂)` (all else
equal). If `z₁/p₁ ≤ z₂/p₂` and `σ₁/p₁ ≤ σ₂/p₂`, then `θ₂ ≤ θ₁` and `R₁ − σ₁/p₁ ≤ R₂ − σ₂/p₂`.
Hypotheses: `r > 0`, `λ ≥ 0`, `0 ≤ β < 1`, `c > 0`, `q` positive and strictly decreasing and
`θq(θ)` nondecreasing on `θ > 0`. -/
theorem eqm_compare {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p₁ p₂ z₁ z₂ σ₁ σ₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hz : z₁ / p₁ ≤ z₂ / p₂) (hs : σ₁ / p₁ ≤ σ₂ / p₂)
    (hC₁ : eqm_JC q r lam β c p₁ σ₁ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p₁ z₁ σ₁ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p₂ σ₂ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p₂ z₂ σ₂ R₂ θ₂) :
    θ₂ ≤ θ₁ ∧ R₁ - σ₁ / p₁ ≤ R₂ - σ₂ / p₂ := by
  have hrl : 0 < r + lam := by linarith
  have h1β : 0 < 1 - β := by linarith
  rw [eqm_JC_tilde hrl] at hC₁ hC₂
  unfold eqm_JD at hD₁ hD₂
  rw [add_div] at hD₁ hD₂
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have hJC : ∀ {t₁ t₂ R₁' R₂' : ℝ}, 0 < t₁ → 0 < t₂ → t₁ ≤ t₂ →
      (1 - β) * (1 - R₁') = (r + lam) * (c / q t₁) + β * c * t₁ →
      (1 - β) * (1 - R₂') = (r + lam) * (c / q t₂) + β * c * t₂ →
      R₂' ≤ R₁' ∧ (t₁ < t₂ → R₂' < R₁') := fun ht₁ ht₂ hle e₁ e₂ =>
    eqm_JC_mono hrl hβ1 hβ0 hc hq hanti ht₁ ht₂ hle e₁ e₂
  have hθ : θ₂ ≤ θ₁ := by
    by_contra hcon
    have hlt : θ₁ < θ₂ := not_le.mp hcon
    obtain ⟨-, hR⟩ := hJC hθ₁ hθ₂ hlt.le hC₁ hC₂
    have hR := hR hlt
    set d := (R₁ - σ₁ / p₁) - (R₂ - σ₂ / p₂) with hd
    have hd0 : 0 < d := by linarith
    have hff : θ₁ * q θ₁ ≤ θ₂ * q θ₂ := hf hθ₁ hθ₂ hlt.le
    have hf₁ : 0 < θ₁ * q θ₁ := mul_pos hθ₁ hq₁
    have ha : 1 / (r + lam + θ₂ * q θ₂) ≤ 1 / (r + lam + θ₁ * q θ₁) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hab : 1 / (r + lam + θ₁ * q θ₁) ≤ 1 / (r + lam) :=
      one_div_le_one_div_of_le hrl (by linarith)
    have hT : (R₁ + eqm_K β c p₁ σ₁ θ₁) - d ≤ R₂ + eqm_K β c p₂ σ₂ θ₂ := by
      unfold eqm_K
      have : β * c * θ₁ / (1 - β) ≤ β * c * θ₂ / (1 - β) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hβ0 hc.le))
          h1β.le
      linarith
    have hshift := option_H_le_shift hint (by positivity) ha hab hd0.le
      (by linarith : R₁ - d ≤ R₂) hT
    unfold option_Lam at hD₁ hD₂
    have hlb : lam * (1 / (r + lam)) < 1 := by rw [mul_one_div, div_lt_one hrl]; linarith
    have := mul_le_mul_of_nonneg_left hshift hlam
    have : lam * (1 / (r + lam) * d) < d := by
      rw [← mul_assoc]; exact mul_lt_of_lt_one_left hd0 hlb
    nlinarith
  exact ⟨hθ, (hJC hθ₂ hθ₁ hθ hC₂ hC₁).1⟩

/-- Pissarides, p. 114: "the `R, θ` pair is uniquely determined in a diagram similar to figure
2.1": two solutions of (4.47) and (4.55) with `θ > 0` coincide (hypotheses of `eqm_compare`). -/
theorem eqm_unique {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z σ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : eqm_JC q r lam β c p σ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p z σ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p σ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p z σ R₂ θ₂) :
    R₁ = R₂ ∧ θ₁ = θ₂ := by
  obtain ⟨a1, a2⟩ := eqm_compare hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₁ hθ₂ le_rfl le_rfl
    hC₁ hD₁ hC₂ hD₂
  obtain ⟨b1, b2⟩ := eqm_compare hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₂ hθ₁ le_rfl le_rfl
    hC₂ hD₂ hC₁ hD₁
  exact ⟨by linarith, le_antisymm b1 a1⟩

/-- Pissarides, pp. 119–120: with `σ/p` unchanged, a strictly higher `z/p` strictly lowers
equilibrium tightness and strictly raises `R` (hypotheses of `eqm_compare`). -/
theorem eqm_compare_strict {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p₁ p₂ z₁ z₂ σ₁ σ₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hz : z₁ / p₁ < z₂ / p₂) (hs : σ₁ / p₁ = σ₂ / p₂)
    (hC₁ : eqm_JC q r lam β c p₁ σ₁ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p₁ z₁ σ₁ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p₂ σ₂ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p₂ z₂ σ₂ R₂ θ₂) :
    θ₂ < θ₁ ∧ R₁ < R₂ := by
  obtain ⟨hθ, hR⟩ := eqm_compare hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₁ hθ₂ hz.le hs.le
    hC₁ hD₁ hC₂ hD₂
  have hrl : 0 < r + lam := by linarith
  have hθlt : θ₂ < θ₁ := by
    rcases hθ.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [eqm_JC_tilde hrl] at hC₁ hC₂
      rw [h] at hC₂
      have hReq : R₂ - σ₂ / p₂ = R₁ - σ₁ / p₁ := by
        have : (1 - β) * (1 - (R₂ - σ₂ / p₂)) = (1 - β) * (1 - (R₁ - σ₁ / p₁)) := by
          rw [hC₂, hC₁]
        have h1β : (1 - β) ≠ 0 := by linarith
        have := mul_left_cancel₀ h1β this
        linarith
      have hR12 : R₂ = R₁ := by linarith
      have hK : eqm_K β c p₂ σ₂ θ₂ = eqm_K β c p₁ σ₁ θ₁ := by unfold eqm_K; rw [h, hs]
      unfold eqm_JD at hD₁ hD₂
      rw [add_div] at hD₁ hD₂
      rw [hK, hR12, h] at hD₂
      linarith
  refine ⟨hθlt, ?_⟩
  rw [eqm_JC_tilde hrl] at hC₁ hC₂
  have := (eqm_JC_mono hrl hβ1 hβ0 hc hq hanti hθ₂ hθ₁ hθlt.le hC₂ hC₁).2 hθlt
  linarith

/-- Pissarides, pp. 110–114 (the book's guess-and-verify, as a verification theorem): if
`(R, θ)` solves (4.47) and (4.55) with `K = βcθ/(1 − β) − σ/p ≥ 0` (so `S ≥ R`), `r > 0`, `λ ≥ 0`,
`0 < β < 1`, `p > 0`, `θ, q(θ) > 0`, then the job values `Jˢ(x) = (1 − β)p(x − R)/(r + λ + θq(θ))`
and (4.49), the wages (4.27)–(4.28), `rU = z + βpcθ/(1 − β)` and the sharing rules (4.23) solve the
value system (4.20), (4.21), (4.24), (4.25) — with `max(Wⁿˢ, Wˢ)` and `max(Jˢ, Jⁿˢ)` inside the
integrals — together with free entry (4.6), (4.9) at `d = 0`, and `Jˢ(R) = 0`; and workers search
exactly at `x ≤ S`, with `S` from (4.44). -/
theorem eqm_solution_exists {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z σ R θ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hθ : 0 < θ) (hq : 0 < q θ)
    (hK : 0 ≤ eqm_K β c p σ θ) (hC : eqm_JC q r lam β c p σ R θ)
    (hD : eqm_JD μ q r lam β c p z σ R θ) :
    ∃ Js Jns Ws Wns ws wns : ℝ → ℝ, ∃ U : ℝ,
      IntegrableOn (fun s => max (Js s) (Jns s)) (Set.Ioi R) μ ∧
      (∀ x, r * Ws x = ws x - σ + lam * ∫ s in Set.Ioi R, max (Wns s) (Ws s) ∂μ +
        lam * jd_G μ R * U - lam * Ws x + θ * q θ * (Wns 1 - Ws x)) ∧
      (∀ x, r * Wns x = wns x + lam * ∫ s in Set.Ioi R, max (Wns s) (Ws s) ∂μ +
        lam * jd_G μ R * U - lam * Wns x) ∧
      (∀ x, Ws x - U = β / (1 - β) * Js x) ∧ (∀ x, Wns x - U = β / (1 - β) * Jns x) ∧
      (∀ x, r * Js x = p * x - ws x + lam * ∫ s in Set.Ioi R, max (Js s) (Jns s) ∂μ -
        (lam + θ * q θ) * Js x) ∧
      (∀ x, r * Jns x = p * x - wns x + lam * ∫ s in Set.Ioi R, max (Js s) (Jns s) ∂μ -
        lam * Jns x) ∧
      Jns 1 = p * c / q θ ∧ r * U = z + θ * q θ * (Wns 1 - U) ∧ Js R = 0 ∧
      (∀ x, wns x = (1 - β) * z + β * p * (x + c * θ)) ∧
      (∀ x, ws x = (1 - β) * (z + σ) + β * p * x) ∧
      ∀ x, Wns x ≤ Ws x ↔ x ≤ eqm_S q r lam β c p σ R θ := by
  have hrl : 0 < r + lam := by linarith
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have hrf : 0 < r + lam + θ * q θ := by linarith
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / (r + lam + θ * q θ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 / (r + lam) := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = eqm_K β c p σ θ := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = eqm_S q r lam β c p σ R θ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = option_Lam μ r lam (θ * q θ) K R := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = (z + β / (1 - β) * p * c * θ) / r := ⟨_, rfl⟩
  have ha1 : (r + lam + θ * q θ) * a = 1 := by rw [ha]; field_simp
  have hb1 : (r + lam) * b = 1 := by rw [hb]; field_simp
  have ha0 : 0 < a := by rw [ha]; positivity
  have hab : a < b := by rw [ha, hb]; exact one_div_lt_one_div_of_lt hrl (by linarith)
  have hK0 : 0 ≤ K := hKd ▸ hK
  have hKdef : (1 - β) * K = β * c * θ - (1 - β) * (σ / p) := by
    rw [hKd]; unfold eqm_K; field_simp
  have hps : p * (σ / p) = σ := by field_simp
  have h44 : (b - a) * (S - R) = b * (R + K - R) := by
    rw [ha, hb, hSd, hKd]; exact eqm_h44 hrl hθ hq
  have hRS : R ≤ S := by
    have := eqm_S_sub_R (r := r) (lam := lam) (β := β) (c := c) (p := p) (σ := σ) (R := R) hθ hq
    rw [← hSd, ← hKd] at this
    have : 0 ≤ (r + lam + θ * q θ) * K / (θ * q θ) := by positivity
    linarith
  -- the option-value integral
  have hint48 := (eq_4_48 hint (κ := (1 - β) * p) (by positivity) ha0.le hab.le hRS
    (by linarith) h44).1
  have hIJ : ∫ s in Set.Ioi R, max ((1 - β) * p * (a * (s - R)))
      ((1 - β) * p * (b * (s - (R + K)))) ∂μ = (1 - β) * p * L := by
    rw [hL]
    simp only [max_comm ((1 - β) * p * (a * _))]
    rw [hint48]
    unfold option_Lam
    rw [← ha, ← hb]
  have hJD : (1 - β) * p * R + lam * ((1 - β) * p * L) = (1 - β) * (z + σ) := by
    unfold eqm_JD at hD
    rw [← hKd, ← hL] at hD
    have e : (1 - β) * p * (R + lam * L) = (1 - β) * p * ((z + σ) / p) := by rw [hD]
    rw [show (1 - β) * p * ((z + σ) / p) = (1 - β) * (z + σ) by field_simp] at e
    linear_combination e
  have hJC : (1 - β) * p * (b * (1 - (R + K))) = p * c / q θ := by
    unfold eqm_JC at hC
    rw [hb]
    have e : (1 - β) * (1 - (R + K)) = (1 - β) * (1 - R) - (β * c * θ - (1 - β) * (σ / p)) := by
      rw [← hKdef]; ring
    have e2 : (1 - β) * (1 - (R + K)) / (r + lam) = c / q θ := by rw [e, sub_div, hC]; ring
    calc (1 - β) * p * (1 / (r + lam) * (1 - (R + K))) =
        p * ((1 - β) * (1 - (R + K)) / (r + lam)) := by ring
      _ = p * c / q θ := by rw [e2]; ring
  have hIntJ : IntegrableOn (fun s => max ((1 - β) * p * (a * (s - R)))
      ((1 - β) * p * (b * (s - (R + K))))) (Set.Ioi R) μ := by
    refine Integrable.integrableOn ?_
    exact (((hint.sub (integrable_const R)).const_mul a).const_mul _).sup
      (((hint.sub (integrable_const (R + K))).const_mul b).const_mul _)
  have hG := Pissarides.JobDestruction.distribution_G_add μ R
  have hrU : r * U = z + β / (1 - β) * p * c * θ := by rw [hU]; field_simp
  have hkβ : β / (1 - β) * (1 - β) = β := by field_simp
  have hfq : θ * q θ * (p * c / q θ) = p * c * θ := by field_simp
  -- the worker's integral
  have hIW : ∫ s in Set.Ioi R, max (U + β / (1 - β) * ((1 - β) * p * (b * (s - (R + K)))))
      (U + β / (1 - β) * ((1 - β) * p * (a * (s - R)))) ∂μ =
      U * μ.real (Set.Ioi R) + β / (1 - β) * ((1 - β) * p * L) := by
    have h := search_int_W (μ := μ) (Js := fun s => (1 - β) * p * (a * (s - R)))
      (Jns := fun s => (1 - β) * p * (b * (s - (R + K))))
      (Ws := fun s => U + β / (1 - β) * ((1 - β) * p * (a * (s - R))))
      (Wns := fun s => U + β / (1 - β) * ((1 - β) * p * (b * (s - (R + K)))))
      (U := U) hβ0.le hβ1 hIntJ (fun s => by ring) (fun s => by ring)
    rw [hIJ] at h
    have h1 : (1 - β) ≠ 0 := h1β.ne'
    field_simp at h ⊢
    linear_combination h
  refine ⟨fun x => (1 - β) * p * (a * (x - R)), fun x => (1 - β) * p * (b * (x - (R + K))),
    fun x => U + β / (1 - β) * ((1 - β) * p * (a * (x - R))),
    fun x => U + β / (1 - β) * ((1 - β) * p * (b * (x - (R + K)))),
    fun x => (1 - β) * (z + σ) + β * p * x, fun x => (1 - β) * z + β * p * (x + c * θ), U,
    hIntJ, fun x => ?_, fun x => ?_, fun x => by ring, fun x => by ring, fun x => ?_,
    fun x => ?_, hJC, ?_, by simp, fun x => rfl, fun x => rfl, fun x => ?_⟩
  · -- (4.20)
    rw [hIW]
    linear_combination (β / (1 - β) * (1 - β) * p * (x - R)) * ha1 + hrU -
      lam * U * hG - (β / (1 - β)) * hJD - (β / (1 - β) * θ * q θ) * hJC -
      (β / (1 - β)) * hfq + (p * x - z - σ) * hkβ
  · -- (4.21)
    rw [hIW]
    linear_combination (β / (1 - β) * (1 - β) * p * (x - (R + K))) * hb1 + hrU -
      lam * U * hG - (β / (1 - β)) * hJD - (β / (1 - β) * p) * hKdef +
      (β / (1 - β) * (1 - β)) * hps + (p * x - z + p * c * θ) * hkβ
  · -- (4.24)
    rw [hIJ]
    linear_combination ((1 - β) * p * (x - R)) * ha1 - hJD
  · -- (4.25)
    rw [hIJ]
    linear_combination ((1 - β) * p * (x - (R + K))) * hb1 - hJD - p * hKdef + (1 - β) * hps
  · -- (4.9) with `d = 0`
    rw [hrU]
    linear_combination (-(β / (1 - β) * θ * q θ)) * hJC - (β / (1 - β)) * hfq
  · -- search iff `x ≤ S`
    rw [← hSd]
    have hk : 0 < β / (1 - β) := div_pos hβ0 h1β
    have hκ : 0 < (1 - β) * p := mul_pos h1β hp
    have key : b * (x - (R + K)) - a * (x - R) = (b - a) * (x - S) := by
      linear_combination h44
    constructor
    · intro h
      have h' : β / (1 - β) * ((1 - β) * p * (b * (x - (R + K)))) ≤
          β / (1 - β) * ((1 - β) * p * (a * (x - R))) := by linarith
      have h'' := le_of_mul_le_mul_left (le_of_mul_le_mul_left h' hk) hκ
      by_contra hc
      have : 0 < (b - a) * (x - S) := mul_pos (by linarith) (by linarith)
      linarith
    · intro h
      have : (b - a) * (x - S) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h1 : b * (x - (R + K)) ≤ a * (x - R) := by linarith
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hκ.le) hk.le
      linarith

/-- Pissarides, p. 114 (existence, which the book reads off the diagram), at zero search cost:
with support in `[0, 1]`, `r > 0`, `λ ≥ 0`, `0 < β < 1`, `c > 0`, `z/p < 1`, and `q` positive and
continuous on `θ > 0` with `q(θ) → ∞` as `θ → 0⁺`, the block (4.47), (4.55) at `σ = 0` has a
solution with `θ > 0`. -/
theorem eqm_exists_sigma_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p z : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hzp : z / p < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hcont : ContinuousOn q (Set.Ioi 0))
    (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ R θ : ℝ, 0 < θ ∧ eqm_JC q r lam β c p 0 R θ ∧ eqm_JD μ q r lam β c p z 0 R θ := by
  have hrl : 0 < r + lam := by linarith
  have h1β : 0 < 1 - β := by linarith
  set n : ℝ := (r + lam) * c / (1 - β) with hn
  set k : ℝ := β * c / (1 - β) with hk
  have hn0 : 0 < n := by positivity
  have hk0 : 0 < k := by positivity
  set b : ℝ := 1 / (r + lam) with hb
  have hlb : lam * b < 1 := by rw [hb, mul_one_div, div_lt_one hrl]; linarith
  have hb0 : 0 < b := by positivity
  set Rjc : ℝ → ℝ := fun θ => 1 - n / q θ - k * θ with hRjc
  set S : ℝ → ℝ := fun θ => eqm_S q r lam β c p 0 (Rjc θ) θ with hS
  set F : ℝ → ℝ := fun θ => Rjc θ + lam * (1 / (r + lam + θ * q θ) * jd_Phi μ (Rjc θ) +
    (b - 1 / (r + lam + θ * q θ)) * jd_Phi μ (S θ)) - z / p with hF
  have hK : ∀ θ > 0, 0 ≤ eqm_K β c p 0 θ := fun θ hθ => by
    unfold eqm_K; simp only [zero_div, sub_zero]; positivity
  have hJC : ∀ θ > 0, eqm_JC q r lam β c p 0 (Rjc θ) θ := fun θ hθ => by
    rw [eqm_JC_tilde hrl]
    simp only [zero_div, sub_zero, hRjc, hn, hk]
    have := hq θ hθ
    field_simp
    ring
  have hJD : ∀ θ > 0, eqm_JD μ q r lam β c p z 0 (Rjc θ) θ ↔ F θ = 0 := fun θ hθ => by
    unfold eqm_JD
    rw [eqm_Lam_eq hint hrl hθ (hq θ hθ) (hK θ hθ)]
    simp only [hF, add_zero, hS, hb]
    constructor <;> intro h <;> linarith
  -- `F(θ) ≥ R_jc(θ) − z/p` (the option value is nonnegative)
  have hFge : ∀ θ > 0, Rjc θ - z / p ≤ F θ := fun θ hθ => by
    have hL : 0 ≤ option_Lam μ r lam (θ * q θ) (eqm_K β c p 0 θ) (Rjc θ) :=
      integral_nonneg fun s => option_h_nonneg _ _ _ _ s
    rw [eqm_Lam_eq hint hrl hθ (hq θ hθ) (hK θ hθ)] at hL
    simp only [hF, hS, hb]
    nlinarith
  -- `F(θ) ≤ 1 − (1 − λb)kθ − z/p`
  have hFle : ∀ θ > 0, F θ ≤ 1 - (1 - lam * b) * (k * θ) - z / p := fun θ hθ => by
    have hLle := eqm_Lam_le (R := Rjc θ) hint hrl hθ (hq θ hθ) (hK θ hθ)
    rw [eqm_Lam_eq hint hrl hθ (hq θ hθ) (hK θ hθ)] at hLle
    have hR1 : Rjc θ ≤ 1 - k * θ := by
      have := div_pos hn0 (hq θ hθ); simp only [hRjc]; linarith
    have hgap := Pissarides.JobDestruction.distribution_D_gap hint
      (mul_nonneg hlam hb0.le) (le_trans hR1 (by nlinarith : 1 - k * θ ≤ 1))
    rw [Pissarides.JobDestruction.distribution_Phi_eq_zero h1 le_rfl] at hgap
    have := mul_le_mul_of_nonneg_left hLle hlam
    have hkθ : k * θ ≤ 1 - Rjc θ := by linarith
    have := mul_le_mul_of_nonneg_left hkθ (by linarith : 0 ≤ 1 - lam * b)
    simp only [hF, hS, hb] at *
    nlinarith
  -- small `θ`: `R_jc(θ) → 1`
  have hRlim : Tendsto Rjc (𝓝[>] 0) (𝓝 1) := by
    have h := (hinada.inv_tendsto_atTop.const_mul n).const_sub 1
    have h2 : Tendsto (fun θ : ℝ => k * θ) (𝓝[>] 0) (𝓝 (k * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 := h.sub h2
    simp only [mul_zero, sub_zero] at h3
    refine h3.congr' (Eventually.of_forall fun θ => ?_)
    simp only [hRjc, Pi.inv_apply, div_eq_mul_inv]
  obtain ⟨θl, hFl, hθl⟩ :=
    ((hRlim.eventually (lt_mem_nhds (show z / p < 1 by linarith))).and
      self_mem_nhdsWithin).exists
  have hθl : 0 < θl := hθl
  have hFl' : 0 < F θl := by have := hFge θl hθl; linarith
  set θh : ℝ := max θl ((1 - z / p) / ((1 - lam * b) * k)) + 1 with hθh
  have hlh : θl < θh := by have := le_max_left θl ((1 - z / p) / ((1 - lam * b) * k)); linarith
  have hθh0 : 0 < θh := by linarith
  have hFh : F θh < 0 := by
    have hpos : 0 < (1 - lam * b) * k := mul_pos (by linarith) hk0
    have h1' : (1 - z / p) / ((1 - lam * b) * k) < θh := by
      have := le_max_right θl ((1 - z / p) / ((1 - lam * b) * k)); linarith
    rw [div_lt_iff₀ hpos] at h1'
    have := hFle θh hθh0
    nlinarith
  have hsub : Set.Icc θl θh ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hθl hx.1
  have hqc : ContinuousOn q (Set.Icc θl θh) := hcont.mono hsub
  have hqne : ∀ x ∈ Set.Icc θl θh, q x ≠ 0 := fun x hx => (hq x (hsub hx)).ne'
  have hRc : ContinuousOn Rjc (Set.Icc θl θh) :=
    (continuousOn_const.sub (continuousOn_const.div hqc hqne)).sub
      (continuous_const.mul continuous_id).continuousOn
  have hxc : ContinuousOn (fun θ => θ * q θ) (Set.Icc θl θh) := continuousOn_id.mul hqc
  have hane : ∀ x ∈ Set.Icc θl θh, r + lam + x * q x ≠ 0 := fun x hx => by
    have := mul_pos (hsub hx) (hq x (hsub hx)); exact (by linarith : 0 < r + lam + x * q x).ne'
  have hac : ContinuousOn (fun θ => 1 / (r + lam + θ * q θ)) (Set.Icc θl θh) :=
    continuousOn_const.div (continuousOn_const.add hxc) hane
  have hSc : ContinuousOn S (Set.Icc θl θh) := by
    have hxne : ∀ x ∈ Set.Icc θl θh, x * q x ≠ 0 := fun x hx =>
      (mul_pos (hsub hx) (hq x (hsub hx))).ne'
    simp only [hS, eqm_S]
    exact hRc.add ((continuousOn_const.add hxc).mul ((continuousOn_const.div hqc hqne).sub
      (continuousOn_const.div hxc hxne)))
  have hΦ := jd_Phi_continuous (μ := μ) hint
  have hFc : ContinuousOn F (Set.Icc θl θh) :=
    ((hRc.add (continuousOn_const.mul ((hac.mul (hΦ.comp_continuousOn hRc)).add
      ((continuousOn_const.sub hac).mul (hΦ.comp_continuousOn hSc))))).sub continuousOn_const)
  have hmem : (0 : ℝ) ∈ Set.Icc (F θh) (F θl) := ⟨hFh.le, hFl'.le⟩
  obtain ⟨θ, hθI, hθ⟩ := intermediate_value_Icc' hlh.le hFc hmem
  have hθ0 : 0 < θ := hsub hθI
  exact ⟨Rjc θ, θ, hθ0, hJC θ hθ0, (hJD θ hθ0).mpr hθ⟩

/-- Pissarides, p. 114: at zero search cost there is exactly one `(R, θ)` with `θ > 0` solving
(4.47) and (4.55), under the hypotheses of `eqm_exists_sigma_zero` together with `q` strictly
decreasing and `θq(θ)` nondecreasing. -/
theorem eqm_existsUnique_sigma_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : μ (Set.Ioi 1) = 0) (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p z : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hzp : z / p < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hcont : ContinuousOn q (Set.Ioi 0))
    (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! x : ℝ × ℝ, 0 < x.2 ∧ eqm_JC q r lam β c p 0 x.1 x.2 ∧
      eqm_JD μ q r lam β c p z 0 x.1 x.2 := by
  obtain ⟨R, θ, hθ, hC, hD⟩ :=
    eqm_exists_sigma_zero h1 hint hr hlam hβ0 hβ1 hc hzp hq hcont hinada
  refine ⟨(R, θ), ⟨hθ, hC, hD⟩, ?_⟩
  rintro ⟨R', θ'⟩ ⟨hθ', hC', hD'⟩
  obtain ⟨e1, e2⟩ := eqm_unique hint hr hlam hβ0.le hβ1 hc hq hanti hf hθ' hθ hC' hD' hC hD
  simp only at e1 e2
  rw [e1, e2]

end Pissarides.OnTheJobSearch

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §4.4: the cost of search on the job

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.4, pp. 114–119, (4.57)–(4.62). The
comparative statics of the search cost `σ` are proved globally, by comparing two equilibria at
`σ₁ < σ₂` (all else equal), under the hypotheses of `eqm_compare`.

* `eq_4_57`, `eq_4_58`, `eq_4_59`, `eq_4_60`: the steady-state unemployment rate, the fraction of
  employed job seekers, the quit rate, and the fraction in terms of `u`; `cost_fraction_fixed_u`:
  at given `u` the fraction falls with `G(S) − G(R)` falling and `G(R)` rising (p. 117).
* `cost_JC_shift`, `cost_JD_shift`: at given `R` higher `σ` raises `θ` on the job creation curve;
  at given `θ` it raises `R` on the job destruction curve (p. 115, Figure 4.2).
* `cost_theta_R`: `θ` weakly falls and `R` strictly rises; `cost_theta_strict`: `θ` strictly
  falls when jobs in `(R, S)` have positive probability (p. 116).
* `cost_S_falls`: the search reservation productivity `S` strictly falls, for every distribution
  `G` (the book: "we do not know if `S` rises or falls"); `cost_gap_narrows`: hence `S − R`
  narrows (the global form of (4.61)); `eq_4_61`, `eq_4_62`: the book's derivative computation.
* `cost_G_gap`, `cost_quit_falls`, `cost_u_rises`: `G(S) − G(R)` and the job-to-job quit rate
  (4.59) fall, and unemployment (4.57) rises, for every `G`.
* `cost_e_counterexample`: the number of employed job seekers `e` can rise with `σ` (an explicit
  equilibrium pair with a three-point `G`), so the book's "`e` is lower at higher cost" is false
  in general; `cost_e_falls`: it falls when `θq(θ)² ≤ λ²G(R)` at the lower cost.
* `cost_wages`: wages of non-searchers fall and wages of searchers rise with `σ`; the wage gap
  (4.29) narrows (p. 117).
* `cost_beveridge_e`: with `θ = v/(u + e)`, more employed job seekers shift the Beveridge curve
  out (p. 118).

Corrections: (i) `S` falls with `σ` (`cost_S_falls`), so `G(S) − G(R)` and the quit rate fall
for every `G`, which the book's argument (only `S − R` narrows) does not establish; (ii) `e` need
not fall (`cost_e_counterexample`); (iii) (4.61) writes `∂S/∂θ` for the derivative of `S − R`
at fixed `R` (the same number), formalised as `eq_4_62`.
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (4.57), p. 115: "The rate of unemployment is given, as before, by
`u = λG(R)/(λG(R) + θq(θ))`" (the steady state of (4.38)). -/
theorem eq_4_57 {lam GR f u : ℝ} (hlG : 0 < lam * GR) (hf : 0 < f) :
    lam * GR * (1 - u) = f * u ↔ u = lam * GR / (lam * GR + f) :=
  (Pissarides.LaborMarket.eq_1_5 hlG hf).1

/-- Pissarides, (4.58), p. 115: "The fraction of employed workers who search is obtained from
(4.37), `e/(1 − u) = λ[G(S) − G(R)]/(λ + θq(θ))`" (for `u < 1`). -/
theorem eq_4_58 {lam f u GR GS e : ℝ} (hlf : 0 < lam + f) (hu : u < 1)
    (h37 : e = lam * (GS - GR) / (lam + f) * (1 - u)) :
    e / (1 - u) = lam * (GS - GR) / (lam + f) := by
  rw [h37]
  field_simp [show (1 - u) ≠ 0 by linarith]

/-- Pissarides, (4.59), p. 115: "The number of job-to-job quits is `eθq(θ)`, so the quit rate is
`(e/(1 − u))θq(θ) = λ[G(S) − G(R)]θq(θ)/(λ + θq(θ))`". -/
theorem eq_4_59 {lam f u GR GS e : ℝ} (hlf : 0 < lam + f) (hu : u < 1)
    (h37 : e = lam * (GS - GR) / (lam + f) * (1 - u)) :
    e / (1 - u) * f = lam * (GS - GR) * (f / (lam + f)) := by
  rw [eq_4_58 hlf hu h37]
  ring

/-- Pissarides, (4.60), p. 115: "we use (4.57) to substitute `θ` out of (4.58) and write ... in
terms of the reservation productivities and unemployment only:
`e/(1 − u) = [G(S) − G(R)]u/(u + (1 − u)G(R))`" (for `λG(R) > 0`, `θq(θ) > 0`). -/
theorem eq_4_60 {lam f GR GS : ℝ} (hlam : 0 < lam) (hG : 0 < GR) (hf : 0 < f) :
    lam * (GS - GR) / (lam + f) =
      (GS - GR) * (lam * GR / (lam * GR + f)) /
        (lam * GR / (lam * GR + f) + (1 - lam * GR / (lam * GR + f)) * GR) := by
  have h1 : 0 < lam * GR + f := by positivity
  have h2 : 0 < lam + f := by linarith
  have h3 : lam * GR / (lam * GR + f) + (1 - lam * GR / (lam * GR + f)) * GR =
      GR * (lam + f) / (lam * GR + f) := by
    field_simp
    ring
  rw [h3]
  field_simp

/-- Pissarides, p. 117: "(4.60) implies that for given unemployment, the fraction of workers who
search is lower because the difference `G(S) − G(R)` is lower and the job destruction range
`G(R)` higher": `ΔG·u/(u + (1 − u)G(R))` is monotone in `ΔG ≥ 0` and antitone in `G(R) ≥ 0` for
`0 < u < 1`. -/
theorem cost_fraction_fixed_u {u D₁ D₂ G₁ G₂ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hD : D₂ ≤ D₁)
    (hD2 : 0 ≤ D₂) (hG : G₁ ≤ G₂) (hG1 : 0 ≤ G₁) :
    D₂ * u / (u + (1 - u) * G₂) ≤ D₁ * u / (u + (1 - u) * G₁) := by
  have h1 : 0 < u + (1 - u) * G₁ := by have := mul_nonneg (by linarith : 0 ≤ 1 - u) hG1; linarith
  have h2 : u + (1 - u) * G₁ ≤ u + (1 - u) * G₂ := by
    have := mul_le_mul_of_nonneg_left hG (by linarith : 0 ≤ 1 - u); linarith
  calc D₂ * u / (u + (1 - u) * G₂) ≤ D₂ * u / (u + (1 - u) * G₁) :=
        div_le_div_of_nonneg_left (mul_nonneg hD2 hu0.le) h1 h2
    _ ≤ D₁ * u / (u + (1 - u) * G₁) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD hu0.le) h1.le

/-- Pissarides, p. 115 (Figure 4.2, JC to JC′): "For given `R` the job creation condition (4.47)
implies that `θ` is higher when `σ` is higher": if `(R, θ₁)` and `(R, θ₂)` satisfy (4.47) at
`σ₁ < σ₂` (with `p > 0`), then `θ₁ < θ₂`. -/
theorem cost_JC_shift {q : ℝ → ℝ} {r lam β c p σ₁ σ₂ R θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hβ1 : β < 1) (hβ0 : 0 ≤ β) (hc : 0 < c) (hp : 0 < p) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hσ : σ₁ < σ₂)
    (hC₁ : eqm_JC q r lam β c p σ₁ R θ₁) (hC₂ : eqm_JC q r lam β c p σ₂ R θ₂) : θ₁ < θ₂ := by
  rw [eqm_JC_tilde hrl] at hC₁ hC₂
  by_contra h
  have h' : θ₂ ≤ θ₁ := not_lt.mp h
  have := (eqm_JC_mono hrl hβ1 hβ0 hc hq hanti hθ₂ hθ₁ h' hC₂ hC₁).1
  have : σ₁ / p < σ₂ / p := div_lt_div_of_pos_right hσ hp
  linarith

/-- Pissarides, p. 115 (Figure 4.2, JD to JD′): "higher `σ` raises the reservation productivity,
implying more job destruction at given market tightness": if `R₁` and `R₂` satisfy (4.55) at the
same `θ` and `σ₁ < σ₂` (with `p > 0`, `r > 0`, `λ ≥ 0`), then `R₁ < R₂`; in fact
`R₁ − σ₁/p ≤ R₂ − σ₂/p`. -/
theorem cost_JD_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z σ₁ σ₂ R₁ R₂ θ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hp : 0 < p)
    (hθ : 0 < θ) (hq : 0 < q θ) (hσ : σ₁ < σ₂)
    (hD₁ : eqm_JD μ q r lam β c p z σ₁ R₁ θ) (hD₂ : eqm_JD μ q r lam β c p z σ₂ R₂ θ) :
    R₁ - σ₁ / p ≤ R₂ - σ₂ / p ∧ R₁ < R₂ := by
  have hrl : 0 < r + lam := by linarith
  have hs : σ₁ / p < σ₂ / p := div_lt_div_of_pos_right hσ hp
  have hR : R₁ - σ₁ / p ≤ R₂ - σ₂ / p := by
    by_contra hcon
    set d := (R₁ - σ₁ / p) - (R₂ - σ₂ / p) with hd
    have hd0 : 0 < d := by linarith
    have hf : 0 < θ * q θ := mul_pos hθ hq
    have hab : 1 / (r + lam + θ * q θ) ≤ 1 / (r + lam) :=
      one_div_le_one_div_of_le hrl (by linarith)
    have hT : (R₁ + eqm_K β c p σ₁ θ) - d ≤ R₂ + eqm_K β c p σ₂ θ := by
      unfold eqm_K; linarith
    have hshift := option_H_le_shift hint (by positivity) le_rfl hab hd0.le
      (by linarith : R₁ - d ≤ R₂) hT
    unfold eqm_JD option_Lam at hD₁ hD₂
    rw [add_div] at hD₁ hD₂
    have hlb : lam * (1 / (r + lam)) < 1 := by rw [mul_one_div, div_lt_one hrl]; linarith
    have := mul_le_mul_of_nonneg_left hshift hlam
    have : lam * (1 / (r + lam) * d) < d := by
      rw [← mul_assoc]; exact mul_lt_of_lt_one_left hd0 hlb
    nlinarith
  exact ⟨hR, by linarith⟩

/-- Pissarides, p. 116: "The reservation productivity is unambiguously higher when the two shifts
are combined ... higher `σ` also implies lower `θ`": for equilibria at `σ₁ < σ₂` (hypotheses of
`eqm_compare`, `p > 0`), `θ₂ ≤ θ₁`, `R₁ − σ₁/p ≤ R₂ − σ₂/p` and `R₁ < R₂`. -/
theorem cost_theta_R {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z σ₁ σ₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hσ : σ₁ < σ₂)
    (hC₁ : eqm_JC q r lam β c p σ₁ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p z σ₁ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p σ₂ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p z σ₂ R₂ θ₂) :
    θ₂ ≤ θ₁ ∧ R₁ - σ₁ / p ≤ R₂ - σ₂ / p ∧ R₁ < R₂ := by
  have hs : σ₁ / p < σ₂ / p := div_lt_div_of_pos_right hσ hp
  obtain ⟨h1, h2⟩ := eqm_compare hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₁ hθ₂ le_rfl hs.le
    hC₁ hD₁ hC₂ hD₂
  exact ⟨h1, h2, by linarith⟩

/-- Strict comparison of option values in `R`: if `R₁ < R₂`, `0 < a < b`,
`(b − a)(S − R₂) = b(T − R₂)` and `μ(R₂, S) > 0`, then `Λ(a, R₂, T) < Λ(a, R₁, T)`. -/
theorem cost_H_strict_R {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a b R₁ R₂ S T : ℝ} (ha : 0 < a) (hab : a < b)
    (hR : R₁ < R₂) (h44 : (b - a) * (S - R₂) = b * (T - R₂)) (hpos : 0 < μ (Set.Ioo R₂ S)) :
    option_H μ a b R₂ T < option_H μ a b R₁ T := by
  have hpt : ∀ y, option_h a b R₂ T y ≤ option_h a b R₁ T y := fun y => by
    unfold option_h
    refine max_le (max_le ?_ (le_max_of_le_left (le_max_right _ _))) (le_max_right _ _)
    exact le_max_of_le_left (le_max_of_le_left (mul_le_mul_of_nonneg_left (by linarith) ha.le))
  have hFi : Integrable (fun y => option_h a b R₁ T y - option_h a b R₂ T y) μ :=
    (option_h_integrable hint a b R₁ T).sub (option_h_integrable hint a b R₂ T)
  have hF0 : (0 : ℝ → ℝ) ≤ᵐ[μ] fun y => option_h a b R₁ T y - option_h a b R₂ T y :=
    Eventually.of_forall fun y => by simp only [Pi.zero_apply]; linarith [hpt y]
  have hdiff : 0 < ∫ y, (option_h a b R₁ T y - option_h a b R₂ T y) ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae hF0 hFi).mpr ?_
    refine lt_of_lt_of_le hpos (measure_mono fun y hy => ?_)
    simp only [Function.mem_support]
    have key : b * (y - T) = a * (y - R₂) + (b - a) * (y - S) := by linear_combination h44
    have h1 : b * (y - T) < a * (y - R₂) := by
      have := mul_neg_of_pos_of_neg (by linarith : 0 < b - a) (by linarith [hy.2] : y - S < 0)
      linarith
    have h2 : 0 < a * (y - R₂) := mul_pos ha (by linarith [hy.1])
    have e2 : option_h a b R₂ T y = a * (y - R₂) := by
      unfold option_h
      rw [max_eq_left h1.le, max_eq_left h2.le]
    have h3 : a * (y - R₂) < a * (y - R₁) := mul_lt_mul_of_pos_left (by linarith) ha
    have h4 : a * (y - R₁) ≤ option_h a b R₁ T y := le_max_of_le_left (le_max_left _ _)
    linarith
  rw [integral_sub (option_h_integrable hint _ _ _ _) (option_h_integrable hint _ _ _ _)] at hdiff
  unfold option_H
  linarith

/-- Pissarides, p. 116: "Differentiation of (4.44), (4.47), and (4.55) with respect to `σ`
establishes that higher `σ` also implies lower `θ`": strictly, for equilibria at `σ₁ < σ₂`
(hypotheses of `eqm_compare`, `p > 0`, `λ > 0`, `K₂ ≥ 0`), provided jobs in the search range
`(R₂, S₂)` have positive probability. (If no job searches, `σ` does not affect `θ`.) -/
theorem cost_theta_strict {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p z σ₁ σ₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 < lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hσ : σ₁ < σ₂) (hC₁ : eqm_JC q r lam β c p σ₁ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p z σ₁ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p σ₂ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p z σ₂ R₂ θ₂)
    (hpos : 0 < μ (Set.Ioo R₂ (eqm_S q r lam β c p σ₂ R₂ θ₂))) : θ₂ < θ₁ := by
  have hrl : 0 < r + lam := by linarith
  obtain ⟨hθ, hRt, hRR⟩ := cost_theta_R hint hr hlam.le hβ0 hβ1 hc hp hq hanti hf hθ₁ hθ₂ hσ
    hC₁ hD₁ hC₂ hD₂
  rcases hθ.lt_or_eq with h | h
  · exact h
  exfalso
  have hq₂ := hq θ₂ hθ₂
  have hRt' : R₂ - σ₂ / p = R₁ - σ₁ / p := by
    rw [eqm_JC_tilde hrl] at hC₁ hC₂
    rw [h] at hC₂
    have : (1 - β) * (1 - (R₂ - σ₂ / p)) = (1 - β) * (1 - (R₁ - σ₁ / p)) := by rw [hC₂, hC₁]
    have := mul_left_cancel₀ (show (1 - β) ≠ 0 by linarith) this
    linarith
  have hT : R₂ + eqm_K β c p σ₂ θ₂ = R₁ + eqm_K β c p σ₁ θ₁ := by
    unfold eqm_K; rw [h]; linarith
  have hf₂ : 0 < θ₂ * q θ₂ := mul_pos hθ₂ hq₂
  have ha : 0 < 1 / (r + lam + θ₂ * q θ₂) := by positivity
  have hab : 1 / (r + lam + θ₂ * q θ₂) < 1 / (r + lam) :=
    one_div_lt_one_div_of_lt hrl (by linarith)
  have hstrict := cost_H_strict_R hint ha hab hRR (eqm_h44 hrl hθ₂ hq₂) hpos
  rw [hT] at hstrict
  unfold eqm_JD option_Lam at hD₁ hD₂
  rw [hT, h] at hD₂
  rw [h] at hstrict
  rw [add_div] at hD₁ hD₂
  have := mul_lt_mul_of_pos_left hstrict hlam
  linarith

/-- Pissarides, (4.46)–(4.47), p. 111: given the job creation condition, the search reservation
productivity is `S = β + (1 − β)(R − σ/p) + βcθ − (r + λ)(σ/p)/(θq(θ))`. -/
theorem cost_S_formula {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (hθ : 0 < θ) (hq : 0 < q θ) (hC : eqm_JC q r lam β c p σ R θ) :
    eqm_S q r lam β c p σ R θ =
      β + (1 - β) * (R - σ / p) + β * c * θ - (r + lam) * (σ / p) / (θ * q θ) := by
  rw [eqm_JC_tilde hrl] at hC
  have h1 : (1 - β) ≠ 0 := by linarith
  have hcq : (r + lam) * (c / q θ) = (1 - β) * (1 - (R - σ / p)) - β * c * θ := by linarith
  unfold eqm_S
  have e : (r + lam + θ * q θ) * (β / (1 - β) * c / q θ - σ / p / (θ * q θ)) =
      β / (1 - β) * ((r + lam) * (c / q θ)) + β / (1 - β) * c * θ - (r + lam) * (σ / p) /
        (θ * q θ) - σ / p := by
    field_simp
    ring
  rw [e, hcq]
  field_simp
  ring

/-- Pissarides, p. 117 (corrected): "because `R` increases in `σ`, we do not know if `S` rises or
falls in response to a higher `σ`". In fact `S` strictly falls, for every distribution `G`: for
equilibria at `0 ≤ σ₁ < σ₂` (hypotheses of `eqm_compare`, `p > 0`),
`eqm_S(σ₂, R₂, θ₂) < eqm_S(σ₁, R₁, θ₁)`. -/
theorem cost_S_falls {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z σ₁ σ₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂)
    (hC₁ : eqm_JC q r lam β c p σ₁ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p z σ₁ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p σ₂ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p z σ₂ R₂ θ₂) :
    eqm_S q r lam β c p σ₂ R₂ θ₂ < eqm_S q r lam β c p σ₁ R₁ θ₁ := by
  have hrl : 0 < r + lam := by linarith
  obtain ⟨hθ, hRt, hRR⟩ := cost_theta_R hint hr hlam hβ0 hβ1 hc hp hq hanti hf hθ₁ hθ₂ hσ
    hC₁ hD₁ hC₂ hD₂
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have hx₁ : 0 < θ₁ * q θ₁ := mul_pos hθ₁ hq₁
  have hx₂ : 0 < θ₂ * q θ₂ := mul_pos hθ₂ hq₂
  have hxx : θ₂ * q θ₂ ≤ θ₁ * q θ₁ := hf hθ₂ hθ₁ hθ
  rw [cost_S_formula hrl hβ1 hθ₁ hq₁ hC₁, cost_S_formula hrl hβ1 hθ₂ hq₂ hC₂]
  have hs : σ₁ / p < σ₂ / p := div_lt_div_of_pos_right hσ hp
  have hs₁0 : 0 ≤ σ₁ / p := div_nonneg hσ₁ hp.le
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = σ₁ / p := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s, s = σ₂ / p := ⟨_, rfl⟩
  rw [← hs₁, ← hs₂] at hs hRt ⊢
  rw [← hs₁] at hs₁0
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (R₂ - s₂) - (R₁ - s₁) := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := by linarith
  -- the job destruction conditions: `Δ = λ(Λ₁ − Λ₂)`
  unfold eqm_JD option_Lam at hD₁ hD₂
  rw [add_div, ← hs₁] at hD₁
  rw [add_div, ← hs₂] at hD₂
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = 1 / (r + lam + θ₁ * q θ₁) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = 1 / (r + lam + θ₂ * q θ₂) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 / (r + lam) := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T, T = R₁ + eqm_K β c p σ₁ θ₁ := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T, T = R₂ + eqm_K β c p σ₂ θ₂ := ⟨_, rfl⟩
  rw [← ha₁, ← hb, ← hT₁] at hD₁
  rw [← ha₂, ← hb, ← hT₂] at hD₂
  obtain ⟨L₁, hL₁⟩ : ∃ L, L = option_H μ a₁ b R₁ T₁ := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, L = option_H μ a₂ b R₂ T₂ := ⟨_, rfl⟩
  rw [← hL₁] at hD₁
  rw [← hL₂] at hD₂
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have haa : a₁ ≤ a₂ := by
    rw [ha₁, ha₂]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hbound : L₁ - L₂ ≤ max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) := by
    rw [hL₁, hL₂]; exact option_H_sub_le hint ha₁0 haa hRR.le
  have hT : T₂ - T₁ ≤ Δ := by
    rw [hT₁, hT₂, hΔ, hs₁, hs₂]
    unfold eqm_K
    have : β * c * θ₂ / (1 - β) ≤ β * c * θ₁ / (1 - β) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (mul_nonneg hβ0 hc.le))
        (by linarith)
    linarith
  have hJD : Δ = lam * (L₁ - L₂) := by rw [hΔ]; linarith
  -- the key bound `(r + θ₂q(θ₂))Δ ≤ λ(s₂ − s₁)`
  have hkey : (r + θ₂ * q θ₂) * Δ ≤ lam * (s₂ - s₁) := by
    rcases le_total (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) with hm | hm
    · rw [max_eq_right hm] at hbound
      have h1 : Δ ≤ lam * (b * Δ) := by
        have := mul_le_mul_of_nonneg_left (le_trans hbound (mul_le_mul_of_nonneg_left hT hb0)) hlam
        linarith
      have hlb : lam * b < 1 := by rw [hb, mul_one_div, div_lt_one hrl]; linarith
      have hΔle : Δ ≤ 0 := by
        by_contra hc'
        have : lam * (b * Δ) < Δ := by
          rw [← mul_assoc]; exact mul_lt_of_lt_one_left (by linarith) hlb
        linarith
      have : Δ = 0 := le_antisymm hΔle hΔ0
      rw [this, mul_zero]
      exact mul_nonneg hlam (by linarith)
    · rw [max_eq_left hm] at hbound
      have hR21 : R₂ - R₁ = Δ + (s₂ - s₁) := by rw [hΔ]; ring
      rw [hR21] at hbound
      have h1 : Δ ≤ lam * (a₂ * (Δ + (s₂ - s₁))) := by
        have := mul_le_mul_of_nonneg_left hbound hlam
        linarith
      have hra : (r + lam + θ₂ * q θ₂) * a₂ = 1 := by rw [ha₂]; field_simp
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ r + lam + θ₂ * q θ₂)
      have e : (r + lam + θ₂ * q θ₂) * (lam * (a₂ * (Δ + (s₂ - s₁)))) =
          lam * (Δ + (s₂ - s₁)) := by
        rw [show (r + lam + θ₂ * q θ₂) * (lam * (a₂ * (Δ + (s₂ - s₁)))) =
          lam * (Δ + (s₂ - s₁)) * ((r + lam + θ₂ * q θ₂) * a₂) by ring, hra, mul_one]
      rw [e] at h2
      linarith
  -- conclude
  have hrx : 0 < r + θ₂ * q θ₂ := by linarith
  have hd : 0 < s₂ - s₁ := by linarith
  have h5 : Δ ≤ lam * (s₂ - s₁) / (r + θ₂ * q θ₂) := by
    rw [le_div_iff₀ hrx]; linarith
  have h6 : lam * (s₂ - s₁) / (r + θ₂ * q θ₂) ≤ lam * (s₂ - s₁) / (θ₂ * q θ₂) :=
    div_le_div_of_nonneg_left (mul_nonneg hlam hd.le) hx₂ (by linarith)
  have h7 : lam * (s₂ - s₁) / (θ₂ * q θ₂) < (r + lam) * ((s₂ - s₁) / (θ₂ * q θ₂)) := by
    rw [mul_div_assoc']
    exact div_lt_div_of_pos_right (by nlinarith) hx₂
  have hsx : (s₂ - s₁) / (θ₂ * q θ₂) ≤ s₂ / (θ₂ * q θ₂) - s₁ / (θ₁ * q θ₁) := by
    have : s₁ / (θ₁ * q θ₁) ≤ s₁ / (θ₂ * q θ₂) := div_le_div_of_nonneg_left hs₁0 hx₂ hxx
    rw [sub_div]; linarith
  have h8 := mul_le_mul_of_nonneg_left hsx hrl.le
  have h3 : (1 - β) * Δ ≤ Δ := by nlinarith
  have hβc : β * c * θ₂ ≤ β * c * θ₁ := mul_le_mul_of_nonneg_left hθ (mul_nonneg hβ0 hc.le)
  have e1 : (r + lam) * s₂ / (θ₂ * q θ₂) = (r + lam) * (s₂ / (θ₂ * q θ₂)) := by ring
  have e2 : (r + lam) * s₁ / (θ₁ * q θ₁) = (r + lam) * (s₁ / (θ₁ * q θ₁)) := by ring
  rw [e1, e2]
  have hΔ' : (1 - β) * (R₂ - s₂) = (1 - β) * (R₁ - s₁) + (1 - β) * Δ := by rw [hΔ]; ring
  rw [mul_sub (r + lam)] at h8
  linarith

/-- Pissarides, (4.62), pp. 116–117: with
`S − R = (r + λ + θq(θ))(βc/((1 − β)q(θ)) − (σ/p)/(θq(θ)))` from (4.44) and
`q′(θ) = −ηq(θ)/θ` (`η` the elasticity of `q`),
`∂S/∂θ = (βc/(1 − β))(1 + η(r + λ)/(θq(θ))) + (1 − η)(r + λ)(σ/p)/(θ²q(θ))`, which is positive
for `0 ≤ η ≤ 1`, `c > 0`, `0 < β < 1`, `σ/p ≥ 0`, `r + λ > 0`. (The book writes `∂S/∂θ` for this
derivative of `S − R` at fixed `R`.) -/
theorem eq_4_62 {q : ℝ → ℝ} {r lam β c p σ η θ : ℝ} (hθ : 0 < θ) (hq : 0 < q θ) (hβ1 : β < 1)
    (hp : p ≠ 0) (hd : HasDerivAt q (-(η * q θ / θ)) θ) :
    HasDerivAt (fun t => (r + lam + t * q t) * (β / (1 - β) * c / q t - σ / p / (t * q t)))
      (β * c / (1 - β) * (1 + η * (r + lam) / (θ * q θ)) +
        (1 - η) * (r + lam) * (σ / p) / (θ ^ 2 * q θ)) θ := by
  have hx : HasDerivAt (fun t => t * q t) (1 * q θ + θ * (-(η * q θ / θ))) θ :=
    (hasDerivAt_id' θ).mul hd
  have hA := hx.const_add (r + lam)
  have hB1 := (hasDerivAt_const θ (β / (1 - β) * c)).div hd hq.ne'
  have hB2 := (hasDerivAt_const θ (σ / p)).div hx (mul_pos hθ hq).ne'
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : θ ≠ 0 := hθ.ne'
  have h3 : q θ ≠ 0 := hq.ne'
  convert hA.mul (hB1.sub hB2) using 1
  simp only [Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

/-- Pissarides, (4.62), p. 116: "`∂S/∂θ > 0`" under `0 ≤ η ≤ 1`, `β ≥ 0`, `c ≥ 0` with `βc > 0`,
`β < 1`, `σ/p ≥ 0`, `r + λ > 0`, `θq(θ) > 0`. -/
theorem eq_4_62_pos {r lam β c p σ η θ qθ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hσ : 0 ≤ σ / p) (hrl : 0 < r + lam) (hθ : 0 < θ) (hq : 0 < qθ) :
    0 < β * c / (1 - β) * (1 + η * (r + lam) / (θ * qθ)) +
      (1 - η) * (r + lam) * (σ / p) / (θ ^ 2 * qθ) := by
  have h1 : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have h2 : 0 ≤ η * (r + lam) / (θ * qθ) := by positivity
  have h3 : 0 ≤ (1 - η) * (r + lam) * (σ / p) / (θ ^ 2 * qθ) := by
    have : 0 ≤ 1 - η := by linarith
    positivity
  nlinarith

/-- Pissarides, (4.61), p. 116: "we differentiate (4.44) with respect to `σ` to get
`∂(S − R)/∂σ = (∂S/∂θ)(∂θ/∂σ) − ((r + λ + θq(θ))/(θq(θ)))(1/p)`": along a path `θ(σ)` with
derivative `θ′`, the derivative of `S − R`; it is negative when `θ′ ≤ 0` ("the gap between `S` and
`R`, when `σ` is higher, narrows for two reasons"). -/
theorem eq_4_61 {q θf : ℝ → ℝ} {r lam β c p η σ θ' : ℝ} (hθ : 0 < θf σ) (hq : 0 < q (θf σ))
    (hβ1 : β < 1) (hp : p ≠ 0) (hd : HasDerivAt q (-(η * q (θf σ) / θf σ)) (θf σ))
    (hθd : HasDerivAt θf θ' σ) :
    HasDerivAt (fun s => (r + lam + θf s * q (θf s)) *
        (β / (1 - β) * c / q (θf s) - s / p / (θf s * q (θf s))))
      ((β * c / (1 - β) * (1 + η * (r + lam) / (θf σ * q (θf σ))) +
        (1 - η) * (r + lam) * (σ / p) / (θf σ ^ 2 * q (θf σ))) * θ' -
        (r + lam + θf σ * q (θf σ)) / (θf σ * q (θf σ)) * (1 / p)) σ := by
  have hq2 : HasDerivAt (fun s => q (θf s)) (-(η * q (θf σ) / θf σ) * θ') σ := hd.comp σ hθd
  have hx := hθd.mul hq2
  have hA := hx.const_add (r + lam)
  have hB1 := (hasDerivAt_const σ (β / (1 - β) * c)).div hq2 hq.ne'
  have hB2 := ((hasDerivAt_id' σ).div_const p).div hx (mul_pos hθ hq).ne'
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : θf σ ≠ 0 := hθ.ne'
  have h3 : q (θf σ) ≠ 0 := hq.ne'
  convert hA.mul (hB1.sub hB2) using 1
  simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
  field_simp
  ring

/-- Pissarides, (4.61)–(4.62), pp. 116–117, globally: "the gap between `S` and `R`, when `σ` is
higher, narrows": `S₂ − R₂ < S₁ − R₁` (from `cost_S_falls` and `cost_theta_R`). -/
theorem cost_gap_narrows {S₁ S₂ R₁ R₂ : ℝ} (hS : S₂ < S₁) (hR : R₁ < R₂) : S₂ - R₂ < S₁ - R₁ := by
  linarith

/-- Pissarides, p. 117 (corrected): "the difference `G(S) − G(R)` is lower": since `S` falls and `R`
rises, `G(S₂) − G(R₂) ≤ G(S₁) − G(R₁)` for every distribution `G`. -/
theorem cost_G_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] {S₁ S₂ R₁ R₂ : ℝ} (hS : S₂ ≤ S₁)
    (hR : R₁ ≤ R₂) : jd_G μ S₂ - jd_G μ R₂ ≤ jd_G μ S₁ - jd_G μ R₁ := by
  have := jd_G_mono μ hS
  have := jd_G_mono μ hR
  linarith

/-- Pissarides, p. 117: "Finally, and crucially, the job-to-job quit rate, given by (4.59), is
lower": `λΔG·θq(θ)/(λ + θq(θ))` falls when `ΔG = G(S) − G(R) ≥ 0` falls and `θq(θ) > 0` falls
(for `λ ≥ 0`). -/
theorem cost_quit_falls {lam f₁ f₂ D₁ D₂ : ℝ} (hlam : 0 ≤ lam) (hf₂ : 0 < f₂) (hf : f₂ ≤ f₁)
    (hD2 : 0 ≤ D₂) (hD : D₂ ≤ D₁) :
    lam * D₂ * (f₂ / (lam + f₂)) ≤ lam * D₁ * (f₁ / (lam + f₁)) := by
  have h1 : f₂ / (lam + f₂) ≤ f₁ / (lam + f₁) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h0 : 0 ≤ f₂ / (lam + f₂) := div_nonneg hf₂.le (by linarith)
  have := mul_le_mul_of_nonneg_left hD hlam
  calc lam * D₂ * (f₂ / (lam + f₂)) ≤ lam * D₁ * (f₂ / (lam + f₂)) :=
        mul_le_mul_of_nonneg_right this h0
    _ ≤ lam * D₁ * (f₁ / (lam + f₁)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam (le_trans hD2 hD))

/-- Pissarides, p. 117: "Unemployment is higher at higher search costs, by (4.57), because `R` is
higher and `θ` lower": `λG(R)/(λG(R) + θq(θ))` rises when `G(R)` rises and `θq(θ)` falls. -/
theorem cost_u_rises {lam G₁ G₂ f₁ f₂ : ℝ} (hlam : 0 ≤ lam) (hG1 : 0 ≤ G₁) (hG : G₁ ≤ G₂)
    (hf₂ : 0 < f₂) (hf : f₂ ≤ f₁) :
    lam * G₁ / (lam * G₁ + f₁) ≤ lam * G₂ / (lam * G₂ + f₂) := by
  have h1 : 0 ≤ lam * G₁ := mul_nonneg hlam hG1
  have h2 : lam * G₁ ≤ lam * G₂ := mul_le_mul_of_nonneg_left hG hlam
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The steady-state stock of employed job seekers from (4.57)–(4.58):
`e = (1 − u)λ[G(S) − G(R)]/(λ + θq(θ))` with `u = λG(R)/(λG(R) + θq(θ))`. -/
noncomputable def cost_e (μ : Measure ℝ) (lam f R S : ℝ) : ℝ :=
  (1 - lam * jd_G μ R / (lam * jd_G μ R + f)) * (lam * (jd_G μ S - jd_G μ R) / (lam + f))

/-- Pissarides, p. 117 (a sufficient condition for "the number of employees who search on the
job, `e`, is lower at higher cost"): `e = λΔG·f/((λG(R) + f)(λ + f))` falls when `ΔG ≥ 0` falls,
`G(R)` rises and `f = θq(θ) > 0` falls, provided `f₁² ≤ λ²G(R₁)` at the lower cost. -/
theorem cost_e_falls {lam f₁ f₂ D₁ D₂ G₁ G₂ : ℝ} (hlam : 0 < lam) (hG1 : 0 ≤ G₁) (hG : G₁ ≤ G₂)
    (hf₂ : 0 < f₂) (hf : f₂ ≤ f₁) (hD2 : 0 ≤ D₂) (hD : D₂ ≤ D₁)
    (hcond : f₁ ^ 2 ≤ lam ^ 2 * G₁) :
    (1 - lam * G₂ / (lam * G₂ + f₂)) * (lam * D₂ / (lam + f₂)) ≤
      (1 - lam * G₁ / (lam * G₁ + f₁)) * (lam * D₁ / (lam + f₁)) := by
  have hf₁ : 0 < f₁ := by linarith
  have hA : ∀ G f D : ℝ, 0 ≤ G → 0 < f →
      (1 - lam * G / (lam * G + f)) * (lam * D / (lam + f)) =
        lam * D * f / ((lam * G + f) * (lam + f)) := fun G f D hG0 hf0 => by
    have : 0 < lam * G + f := by have := mul_nonneg hlam.le hG0; linarith
    field_simp
    ring
  rw [hA G₂ f₂ D₂ (le_trans hG1 hG) hf₂, hA G₁ f₁ D₁ hG1 hf₁]
  have hp1 : 0 < (lam * G₁ + f₁) * (lam + f₁) := by
    have := mul_nonneg hlam.le hG1; positivity
  have hp2 : 0 < (lam * G₂ + f₂) * (lam + f₂) := by
    have := mul_nonneg hlam.le (le_trans hG1 hG); positivity
  rw [div_le_div_iff₀ hp2 hp1]
  -- `f/((λG + f)(λ + f))` falls in `G` and, when `f₁f₂ ≤ λ²G₁`, rises in `f` on `[f₂, f₁]`
  have hff : f₁ * f₂ ≤ lam ^ 2 * G₁ := by nlinarith
  have key : f₂ * ((lam * G₁ + f₁) * (lam + f₁)) ≤ f₁ * ((lam * G₂ + f₂) * (lam + f₂)) := by
    have e : f₁ * ((lam * G₁ + f₂) * (lam + f₂)) - f₂ * ((lam * G₁ + f₁) * (lam + f₁)) =
        (f₁ - f₂) * (lam ^ 2 * G₁ - f₁ * f₂) := by ring
    have h1 : 0 ≤ (f₁ - f₂) * (lam ^ 2 * G₁ - f₁ * f₂) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : f₁ * ((lam * G₁ + f₂) * (lam + f₂)) ≤ f₁ * ((lam * G₂ + f₂) * (lam + f₂)) := by
      apply mul_le_mul_of_nonneg_left _ hf₁.le
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      have := mul_le_mul_of_nonneg_left hG hlam.le
      linarith
    linarith
  have hD' : lam * D₂ ≤ lam * D₁ := mul_le_mul_of_nonneg_left hD hlam.le
  have hD0 : 0 ≤ lam * D₂ := mul_nonneg hlam.le hD2
  calc lam * D₂ * f₂ * ((lam * G₁ + f₁) * (lam + f₁)) =
      lam * D₂ * (f₂ * ((lam * G₁ + f₁) * (lam + f₁))) := by ring
    _ ≤ lam * D₂ * (f₁ * ((lam * G₂ + f₂) * (lam + f₂))) := mul_le_mul_of_nonneg_left key hD0
    _ ≤ lam * D₁ * (f₁ * ((lam * G₂ + f₂) * (lam + f₂))) :=
        mul_le_mul_of_nonneg_right hD' (by positivity)
    _ = lam * D₁ * f₁ * ((lam * G₂ + f₂) * (lam + f₂)) := by ring

/-- The three-point distribution of `cost_e_counterexample`: atoms at `0`, `1/2` and `1` with
probabilities `123/800`, `517/800` and `1/5`. -/
noncomputable def cost_mu : Measure ℝ :=
  ENNReal.ofReal (123 / 800) • Measure.dirac 0 +
    ENNReal.ofReal (517 / 800) • Measure.dirac (1 / 2) + ENNReal.ofReal (1 / 5) • Measure.dirac 1

/-- Integrals against `cost_mu`. -/
theorem cost_mu_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂cost_mu = 123 / 800 * f 0 + 517 / 800 * f (1 / 2) + 1 / 5 * f 1 := by
  have hi : ∀ a w : ℝ, Integrable f (ENNReal.ofReal w • Measure.dirac a) := fun a w =>
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  unfold cost_mu
  rw [integral_add_measure ((hi 0 _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]

/-- `cost_mu` is a probability measure on `[0, 1]` with a mean. -/
theorem cost_mu_facts :
    IsProbabilityMeasure cost_mu ∧ cost_mu (Set.Iio 0) = 0 ∧ cost_mu (Set.Ioi 1) = 0 ∧
      Integrable (fun s : ℝ => s) cost_mu := by
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [cost_mu, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · simp only [cost_mu, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iio, Set.indicator, Set.mem_Iio]
    norm_num
  · simp only [cost_mu, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator, Set.mem_Ioi]
    norm_num
  · unfold cost_mu
    exact (((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)).add_measure
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

/-- The distribution function of `cost_mu`. -/
theorem cost_mu_G (x : ℝ) :
    jd_G cost_mu x = 123 / 800 * (Set.Iic x).indicator 1 0 +
      517 / 800 * (Set.Iic x).indicator 1 (1 / 2) + 1 / 5 * (Set.Iic x).indicator 1 1 := by
  unfold jd_G
  rw [← integral_indicator_one measurableSet_Iic, cost_mu_integral]

/-- Pissarides, p. 117 (a false claim): "The number of employees who search on the job, `e`, is
lower at higher cost, by virtue of (4.57) and (4.58)". Counterexample: `r = 1/100`, `λ = 1/4`,
`β = 1/2`, `c = 1/40`, `p = 1`, `z = 217/512`, `q(θ) = (13/25)/(10 + θ)` (from the matching function
`m = (13/25)uv/(10u + v)`; `q` positive and strictly decreasing, `θq(θ)` increasing), and the
three-point `cost_mu`. At `σ₁ = 0` the equilibrium is `R₁ = 1/4`, `θ₁ = 10` (`S₁ = 3/4`); at
`σ₂ = 1/20` it is `R₂ = 13/40`, `θ₂ = 19/2` (`S₂ = 2143/3040`), both with `S ≥ R`. Both satisfy
(4.47) and (4.55) (unique by `eqm_unique`), and the steady-state stock of employed job seekers
rises from `e₁ = 13442/48705` to `e₂ = 117876/422951`. -/
theorem cost_e_counterexample :
    let q : ℝ → ℝ := fun θ => 13 / 25 / (10 + θ)
    (∀ θ > 0, 0 < q θ) ∧ StrictAntiOn q (Set.Ioi 0) ∧
      MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0) ∧
      eqm_JC q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 4) 10 ∧
      eqm_JD cost_mu q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (217 / 512) 0 (1 / 4) 10 ∧
      eqm_JC q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (1 / 20) (13 / 40) (19 / 2) ∧
      eqm_JD cost_mu q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (217 / 512) (1 / 20) (13 / 40)
        (19 / 2) ∧
      eqm_S q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 4) 10 = 3 / 4 ∧
      eqm_S q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (1 / 20) (13 / 40) (19 / 2) = 2143 / 3040 ∧
      cost_e cost_mu (1 / 4) (10 * q 10) (1 / 4) (3 / 4) = 13442 / 48705 ∧
      cost_e cost_mu (1 / 4) (19 / 2 * q (19 / 2)) (13 / 40) (2143 / 3040) = 117876 / 422951 ∧
      (13442 / 48705 : ℝ) < 117876 / 422951 := by
  intro q
  have hL : ∀ x K R : ℝ, option_Lam cost_mu (1 / 100) (1 / 4) x K R =
      123 / 800 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) 0 +
      517 / 800 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) (1 / 2) +
      1 / 5 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) 1 :=
    fun x K R => by unfold option_Lam option_H; rw [cost_mu_integral]
  refine ⟨fun θ hθ => by simp only [q]; positivity, fun a ha b hb hab => ?_,
    fun a ha b hb hab => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · simp only [q]
    have : (0 : ℝ) < a := ha
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  · simp only [q]
    have ha' : (0 : ℝ) < a := ha
    have e : ∀ t : ℝ, t * (13 / 25 / (10 + t)) = 13 / 25 * (t / (10 + t)) := fun t => by ring
    rw [e, e]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · simp only [eqm_JC, q]; norm_num
  · unfold eqm_JD; rw [hL]; simp only [q, eqm_K, option_h]; norm_num [max_def]
  · simp only [eqm_JC, q]; norm_num
  · unfold eqm_JD; rw [hL]; simp only [q, eqm_K, option_h]; norm_num [max_def]
  · simp only [eqm_S, q]; norm_num
  · simp only [eqm_S, q]; norm_num
  · simp only [cost_e, cost_mu_G, q, Set.indicator]; norm_num
  · simp only [cost_e, cost_mu_G, q, Set.indicator]; norm_num

/-- Pissarides, p. 117: "When search costs are lower, wages in productivities `x ≥ S`, where there
is no search, rise because of the rise in market tightness. But wages in the productivity range
`R ≤ x < S` are lower by a fraction of the search cost. Thus wage inequality is higher": at
`σ₁ < σ₂` with `θ₂ ≤ θ₁`, `wⁿˢ` (4.27) is weakly higher and `wˢ` (4.28) strictly lower at `σ₁`, and
the gap (4.29) is strictly larger (for `β < 1`, `βpc ≥ 0`). -/
theorem cost_wages {β p c z σ₁ σ₂ θ₁ θ₂ x : ℝ} (hβ1 : β < 1) (hk : 0 ≤ β * p * c)
    (hσ : σ₁ < σ₂) (hθ : θ₂ ≤ θ₁) :
    (1 - β) * z + β * p * (x + c * θ₂) ≤ (1 - β) * z + β * p * (x + c * θ₁) ∧
      (1 - β) * (z + σ₁) + β * p * x < (1 - β) * (z + σ₂) + β * p * x ∧
      β * p * c * θ₂ - (1 - β) * σ₂ < β * p * c * θ₁ - (1 - β) * σ₁ := by
  have h1 : β * p * c * θ₂ ≤ β * p * c * θ₁ := mul_le_mul_of_nonneg_left hθ hk
  have h2 : (1 - β) * σ₁ < (1 - β) * σ₂ := mul_lt_mul_of_pos_left hσ (by linarith)
  refine ⟨by nlinarith, by linarith, by linarith⟩

/-- Pissarides, p. 118: "The Beveridge curve, represented by equation (4.57) with `θ = v/(u + e)`,
... shifts when `e` changes. Higher `e` shifts the Beveridge curve out because the entry of more
employed job seekers in the matching process causes congestion for the unemployed": at given
`v, u > 0`, `e₁ < e₂` lowers `θ = v/(u + e)` and so (with `θq(θ)` nondecreasing) raises the
right-hand side of (4.57). -/
theorem cost_beveridge_e {q : ℝ → ℝ} {lam GR u v e₁ e₂ : ℝ}
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hlG : 0 < lam * GR) (hv : 0 < v)
    (hue : 0 < u + e₁) (he : e₁ < e₂) (hq : 0 < v / (u + e₂) * q (v / (u + e₂))) :
    v / (u + e₂) < v / (u + e₁) ∧
      lam * GR / (lam * GR + v / (u + e₁) * q (v / (u + e₁))) ≤
        lam * GR / (lam * GR + v / (u + e₂) * q (v / (u + e₂))) := by
  have hθ : v / (u + e₂) < v / (u + e₁) := div_lt_div_of_pos_left hv hue (by linarith)
  have h0 : 0 < v / (u + e₂) := div_pos hv (by linarith)
  have hff := hf h0 (lt_trans h0 hθ) hθ.le
  simp only at hff
  refine ⟨hθ, div_le_div_of_nonneg_left hlG.le (by linarith) (by linarith)⟩

end Pissarides.OnTheJobSearch

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §4.5: higher labour productivity

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.5, pp. 119–120. Productivity `p`
enters the block (4.44), (4.47), (4.55) only through `z/p` and `σ/p`.

* `productivity_sigma_zero`: at `σ = 0` the job creation condition does not involve `p` or `z`
  and the job destruction condition involves only `z/p`, so higher `p` has the effects of lower
  `z` (p. 119).
* `productivity_p`: at `σ = 0`, higher `p` (or lower `z`) strictly lowers `R` and raises `θ`;
  `productivity_gap_widens`: the search range `S − R` widens; `productivity_u_falls`:
  unemployment falls (p. 119).
* `productivity_quit_rises`: the quit rate (4.59) rises whenever `G(S) − G(R)` does not fall, in
  particular for the uniform distribution (`productivity_uniform_gap`).
* `productivity_e_counterexample`: the number of employed job seekers `e` can fall when `p`
  rises (an explicit pair of equilibria), so "both the number of workers who search on the job
  and the job-to-job quit rate increase" is false for `e` in general.
* `productivity_wages`: higher `p` raises wages everywhere, more in jobs without search (p. 120).
* `productivity_sigma_pos`: with `σ > 0` higher `p` also lowers `σ/p`, and the effects are
  reinforced: `θ` weakly rises and `R` strictly falls (p. 120).
* `productivity_vacancy_chain`: unemployment depends on `(R, θ)` only, while vacancies
  `v = θ(u + e)` rise one for one with `θ` times the employed job seekers (p. 120).

Not formalised: the remark on the dynamic adjustment path (p. 120), which the book does not
analyse.
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, p. 119: "For `σ = 0`, the influence of productivity on equilibrium is the same as
in the model without on-the-job search. It is also the same as the influence of unemployment
income `z`, but in the opposite direction": at `σ = 0`, (4.47) does not involve `p` or `z`, and
(4.55) depends on `z/p` only. -/
theorem productivity_sigma_zero {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β c p₁ p₂ z₁ z₂ R θ : ℝ}
    (hz : z₁ / p₁ = z₂ / p₂) :
    (eqm_JC q r lam β c p₁ 0 R θ ↔ eqm_JC q r lam β c p₂ 0 R θ) ∧
      (eqm_JD μ q r lam β c p₁ z₁ 0 R θ ↔ eqm_JD μ q r lam β c p₂ z₂ 0 R θ) := by
  have hK : eqm_K β c p₁ 0 θ = eqm_K β c p₂ 0 θ := by unfold eqm_K; simp
  refine ⟨by simp [eqm_JC], ?_⟩
  unfold eqm_JD
  rw [hK, add_zero, add_zero, hz]

/-- Pissarides, p. 119: "For `σ = 0`, either higher `p` or lower `z` shifts the job destruction line
(4.55) down and to the right (figure 4.2). Equilibrium `R` is lower ... and equilibrium `θ` is
higher": for equilibria at `σ = 0` with `z₂/p₂ < z₁/p₁` (hypotheses of `eqm_compare`),
`R₂ < R₁` and `θ₁ < θ₂`. -/
theorem productivity_p {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p₁ p₂ z₁ z₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hz : z₂ / p₂ < z₁ / p₁)
    (hC₁ : eqm_JC q r lam β c p₁ 0 R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p₁ z₁ 0 R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p₂ 0 R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p₂ z₂ 0 R₂ θ₂) :
    R₂ < R₁ ∧ θ₁ < θ₂ := by
  obtain ⟨h1, h2⟩ := eqm_compare_strict hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₂ hθ₁ hz
    (by simp) hC₂ hD₂ hC₁ hD₁
  exact ⟨h2, h1⟩

/-- Pissarides, p. 119: "From (4.44) we also find that the range of productivities over which
search is taking place widens because of the rise in `θ`": at `σ = 0`,
`S − R = (r + λ + θq(θ))βc/((1 − β)q(θ))` is strictly increasing in `θ` (for `q` positive and
strictly decreasing, `θq(θ)` nondecreasing, `0 < β < 1`, `c > 0`, `r + λ > 0`). -/
theorem productivity_gap_widens {q : ℝ → ℝ} {r lam β c p θ₁ θ₂ R₁ R₂ : ℝ} (hrl : 0 < r + lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) :
    eqm_S q r lam β c p 0 R₁ θ₁ - R₁ < eqm_S q r lam β c p 0 R₂ θ₂ - R₂ := by
  have hθ₂ : 0 < θ₂ := by linarith
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have hqq : q θ₂ < q θ₁ := hanti hθ₁ hθ₂ hθ
  have hxx : θ₁ * q θ₁ ≤ θ₂ * q θ₂ := hf hθ₁ hθ₂ hθ.le
  unfold eqm_S
  simp only [zero_div, sub_zero, add_sub_cancel_left]
  have hk : 0 < β / (1 - β) * c := mul_pos (div_pos hβ0 (by linarith)) hc
  have h1 : β / (1 - β) * c / q θ₁ < β / (1 - β) * c / q θ₂ :=
    div_lt_div_of_pos_left hk hq₂ hqq
  have hx₁ : 0 < r + lam + θ₁ * q θ₁ := by have := mul_pos hθ₁ hq₁; linarith
  calc (r + lam + θ₁ * q θ₁) * (β / (1 - β) * c / q θ₁)
      < (r + lam + θ₁ * q θ₁) * (β / (1 - β) * c / q θ₂) := mul_lt_mul_of_pos_left h1 hx₁
    _ ≤ (r + lam + θ₂ * q θ₂) * (β / (1 - β) * c / q θ₂) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hk hq₂).le

/-- Pissarides, p. 119: "Unemployment therefore falls": `λG(R)/(λG(R) + θq(θ))` falls when `G(R)`
falls and `θq(θ)` rises (`cost_u_rises` read in reverse). -/
theorem productivity_u_falls {lam G₁ G₂ f₁ f₂ : ℝ} (hlam : 0 ≤ lam) (hG2 : 0 ≤ G₂)
    (hG : G₂ ≤ G₁) (hf₁ : 0 < f₁) (hf : f₁ ≤ f₂) :
    lam * G₂ / (lam * G₂ + f₂) ≤ lam * G₁ / (lam * G₁ + f₁) :=
  cost_u_rises hlam hG2 hG hf₁ hf

/-- Pissarides, p. 119: "both ... the job-to-job quit rate increase": the quit rate (4.59),
`λ[G(S) − G(R)]θq(θ)/(λ + θq(θ))`, rises when `θq(θ)` rises and `G(S) − G(R) ≥ 0` does not fall. -/
theorem productivity_quit_rises {lam f₁ f₂ D₁ D₂ : ℝ} (hlam : 0 ≤ lam) (hf₁ : 0 < f₁)
    (hf : f₁ ≤ f₂) (hD1 : 0 ≤ D₁) (hD : D₁ ≤ D₂) :
    lam * D₁ * (f₁ / (lam + f₁)) ≤ lam * D₂ * (f₂ / (lam + f₂)) :=
  cost_quit_falls hlam hf₁ hf hD1 hD

/-- Pissarides, p. 119, for the uniform distribution on `[0, 1]`: `G(S) − G(R) = S − R` when
`0 ≤ R ≤ S ≤ 1`, so the widening of `S − R` (`productivity_gap_widens`) raises `G(S) − G(R)`, and
then the quit rate rises (`productivity_quit_rises`). -/
theorem productivity_uniform_gap {R S : ℝ} (hR : 0 ≤ R) (hRS : R ≤ S) (hS : S ≤ 1) :
    jd_G (volume.restrict (Set.Icc (0 : ℝ) 1)) S - jd_G (volume.restrict (Set.Icc (0 : ℝ) 1)) R =
      S - R := by
  have e : ∀ x : ℝ, x ≤ 1 → Set.Iic x ∩ Set.Icc 0 1 = Set.Icc 0 x := fun x h1 => by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h2, h3, -⟩; exact ⟨h3, h2⟩
    · rintro ⟨h2, h3⟩; exact ⟨h3, h2, by linarith⟩
  unfold jd_G
  rw [measureReal_restrict_apply measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
    e S hS, e R (le_trans hRS hS), Real.volume_real_Icc, Real.volume_real_Icc,
    max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- Pissarides, p. 119 (a false claim): "both the number of workers who search on the job and the
job-to-job quit rate increase. Because the rate of employment, `1 − u`, increases, the number of
employed job seekers ... must also be higher". Counterexample with `σ = 0`, the data of
`cost_e_counterexample` and `p = 1`: lowering `z` from `217/512` to `140243/357760` (equivalently,
by `productivity_sigma_zero`, raising `p`) moves the equilibrium from `R₁ = 1/4`, `θ₁ = 10`,
`S₁ = 3/4` to `R₂ = 1/5`, `θ₂ = 11`, `S₂ = 59/80`; no mass of `G` lies between the old and new
thresholds, so `G(S) − G(R)` and `G(R)` are unchanged, the quit rate rises
(`6721/81600 < 73931/877600`) but `e` falls from `13442/48705` to `6210204/22913039`. -/
theorem productivity_e_counterexample :
    let q : ℝ → ℝ := fun θ => 13 / 25 / (10 + θ)
    eqm_JC q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 4) 10 ∧
      eqm_JD cost_mu q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (217 / 512) 0 (1 / 4) 10 ∧
      eqm_JC q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 5) 11 ∧
      eqm_JD cost_mu q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (140243 / 357760) 0 (1 / 5) 11 ∧
      eqm_S q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 4) 10 = 3 / 4 ∧
      eqm_S q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 5) 11 = 59 / 80 ∧
      (1 / 4) * (jd_G cost_mu (3 / 4) - jd_G cost_mu (1 / 4)) *
          (10 * q 10 / (1 / 4 + 10 * q 10)) = 6721 / 81600 ∧
      (1 / 4) * (jd_G cost_mu (59 / 80) - jd_G cost_mu (1 / 5)) *
          (11 * q 11 / (1 / 4 + 11 * q 11)) = 73931 / 877600 ∧
      cost_e cost_mu (1 / 4) (10 * q 10) (1 / 4) (3 / 4) = 13442 / 48705 ∧
      cost_e cost_mu (1 / 4) (11 * q 11) (1 / 5) (59 / 80) = 6210204 / 22913039 ∧
      (6721 / 81600 : ℝ) < 73931 / 877600 ∧ (6210204 / 22913039 : ℝ) < 13442 / 48705 := by
  intro q
  have hL : ∀ x K R : ℝ, option_Lam cost_mu (1 / 100) (1 / 4) x K R =
      123 / 800 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) 0 +
      517 / 800 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) (1 / 2) +
      1 / 5 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) 1 :=
    fun x K R => by unfold option_Lam option_H; rw [cost_mu_integral]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · simp only [eqm_JC, q]; norm_num
  · unfold eqm_JD; rw [hL]; simp only [q, eqm_K, option_h]; norm_num [max_def]
  · simp only [eqm_JC, q]; norm_num
  · unfold eqm_JD; rw [hL]; simp only [q, eqm_K, option_h]; norm_num [max_def]
  · simp only [eqm_S, q]; norm_num
  · simp only [eqm_S, q]; norm_num
  · simp only [cost_mu_G, q, Set.indicator]; norm_num
  · simp only [cost_mu_G, q, Set.indicator]; norm_num
  · simp only [cost_e, cost_mu_G, q, Set.indicator]; norm_num
  · simp only [cost_e, cost_mu_G, q, Set.indicator]; norm_num

/-- Pissarides, p. 120: "higher productivity implies higher wages everywhere, with wages in high
productivity jobs increasing by more": with `p₁ < p₂`, `θ₁ ≤ θ₂`, `β > 0`, `c > 0`, `x ≥ 0`,
`θ₁ > 0`, both wages (4.27) and (4.28) rise, and the rise of `wⁿˢ(x)` exceeds that of `wˢ(x)`. -/
theorem productivity_wages {β c z σ p₁ p₂ θ₁ θ₂ x : ℝ} (hβ0 : 0 < β) (hc : 0 < c) (hx : 0 ≤ x)
    (hθ₁ : 0 < θ₁) (hp : p₁ < p₂) (hp₁ : 0 < p₁) (hθ : θ₁ ≤ θ₂) :
    (1 - β) * z + β * p₁ * (x + c * θ₁) < (1 - β) * z + β * p₂ * (x + c * θ₂) ∧
      (1 - β) * (z + σ) + β * p₁ * x ≤ (1 - β) * (z + σ) + β * p₂ * x ∧
      (1 - β) * (z + σ) + β * p₂ * x - ((1 - β) * (z + σ) + β * p₁ * x) <
        (1 - β) * z + β * p₂ * (x + c * θ₂) - ((1 - β) * z + β * p₁ * (x + c * θ₁)) := by
  have h1 : p₁ * θ₁ < p₂ * θ₂ := by nlinarith
  have h2 : 0 < β * c := mul_pos hβ0 hc
  have h3 : p₁ * x ≤ p₂ * x := mul_le_mul_of_nonneg_right hp.le hx
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- Pissarides, p. 120: "when `σ > 0` and the higher productivity reduces the search costs relative
to the rewards from work, the results described here are reinforced": for `p₁ < p₂` with `z ≥ 0`,
`σ > 0` (so `z/p` weakly and `σ/p` strictly fall), `θ₁ ≤ θ₂` and `R₂ < R₁` (hypotheses of
`eqm_compare`). -/
theorem productivity_sigma_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p₁ p₂ z σ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hz : 0 ≤ z) (hσ : 0 < σ)
    (hC₁ : eqm_JC q r lam β c p₁ σ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p₁ z σ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p₂ σ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p₂ z σ R₂ θ₂) :
    θ₁ ≤ θ₂ ∧ R₂ < R₁ := by
  have hp₂ : 0 < p₂ := by linarith
  have hzp : z / p₂ ≤ z / p₁ := div_le_div_of_nonneg_left hz hp₁ hp.le
  have hsp : σ / p₂ < σ / p₁ := div_lt_div_of_pos_left hσ hp₁ hp
  obtain ⟨h1, h2⟩ := eqm_compare hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₂ hθ₁ hzp hsp.le
    hC₂ hD₂ hC₁ hD₁
  exact ⟨h1, by linarith⟩

/-- Pissarides, p. 120: "because (4.47) and (4.55) are locally independent of `S`, the increased
search activity by the employed ... does not influence the final effect on unemployment (which is
fully determined by `R` and `θ`). It obviously influences the effect that `p` has on vacancies,
because `v = θ(e + u)`": at given `R` and `θ` unemployment (4.57) does not involve `e`, while
vacancies `v = θ(u + e)` rise by `θ` per additional employed job seeker ("vacancy chains"). -/
theorem productivity_vacancy_chain {θ u e₁ e₂ : ℝ} (hθ : 0 < θ) (he : e₁ < e₂) :
    θ * (u + e₂) - θ * (u + e₁) = θ * (e₂ - e₁) ∧ θ * (u + e₁) < θ * (u + e₂) :=
  ⟨by ring, mul_lt_mul_of_pos_left (by linarith) hθ⟩

end Pissarides.OnTheJobSearch

set_option linter.style.longLine false
#print axioms Pissarides.OnTheJobSearch.eq_4_2
#print axioms Pissarides.OnTheJobSearch.eq_4_3
#print axioms Pissarides.OnTheJobSearch.eq_4_3_solution
#print axioms Pissarides.OnTheJobSearch.eq_4_3_unique
#print axioms Pissarides.OnTheJobSearch.eq_4_3_converges
#print axioms Pissarides.OnTheJobSearch.eq_4_4
#print axioms Pissarides.OnTheJobSearch.turnover_u_mono
#print axioms Pissarides.OnTheJobSearch.turnover_beveridge_shift
#print axioms Pissarides.OnTheJobSearch.turnover_retirement_ode
#print axioms Pissarides.OnTheJobSearch.turnover_retirement_differential
#print axioms Pissarides.OnTheJobSearch.eq_4_6
#print axioms Pissarides.OnTheJobSearch.turnover_rU
#print axioms Pissarides.OnTheJobSearch.eq_4_11
#print axioms Pissarides.OnTheJobSearch.eq_4_12
#print axioms Pissarides.OnTheJobSearch.eq_4_13
#print axioms Pissarides.OnTheJobSearch.eq_4_14
#print axioms Pissarides.OnTheJobSearch.eq_4_15
#print axioms Pissarides.OnTheJobSearch.turnover_JC_iff
#print axioms Pissarides.OnTheJobSearch.turnover_JD_iff
#print axioms Pissarides.OnTheJobSearch.turnover_existsUnique
#print axioms Pissarides.OnTheJobSearch.turnover_entry
#print axioms Pissarides.OnTheJobSearch.turnover_theta_discount
#print axioms Pissarides.OnTheJobSearch.turnover_R_ambiguous
#print axioms Pissarides.OnTheJobSearch.turnover_quits_u
#print axioms Pissarides.OnTheJobSearch.eq_4_22
#print axioms Pissarides.OnTheJobSearch.search_firm_agrees
#print axioms Pissarides.OnTheJobSearch.search_int_W
#print axioms Pissarides.OnTheJobSearch.eq_4_26
#print axioms Pissarides.OnTheJobSearch.eq_4_27
#print axioms Pissarides.OnTheJobSearch.eq_4_28
#print axioms Pissarides.OnTheJobSearch.eq_4_29
#print axioms Pissarides.OnTheJobSearch.eq_4_30
#print axioms Pissarides.OnTheJobSearch.eq_4_31
#print axioms Pissarides.OnTheJobSearch.eq_4_32
#print axioms Pissarides.OnTheJobSearch.eq_4_33
#print axioms Pissarides.OnTheJobSearch.search_wage_gap_pos
#print axioms Pissarides.OnTheJobSearch.search_reservation
#print axioms Pissarides.OnTheJobSearch.eq_4_18
#print axioms Pissarides.OnTheJobSearch.eq_4_34_35
#print axioms Pissarides.OnTheJobSearch.search_too_little
#print axioms Pissarides.OnTheJobSearch.option_h
#print axioms Pissarides.OnTheJobSearch.option_H
#print axioms Pissarides.OnTheJobSearch.option_Lam
#print axioms Pissarides.OnTheJobSearch.option_h_nonneg
#print axioms Pissarides.OnTheJobSearch.option_h_integrable
#print axioms Pissarides.OnTheJobSearch.option_h_eq
#print axioms Pissarides.OnTheJobSearch.eq_4_51
#print axioms Pissarides.OnTheJobSearch.eq_4_48
#print axioms Pissarides.OnTheJobSearch.option_Phi_sub_le
#print axioms Pissarides.OnTheJobSearch.option_int_Ioi
#print axioms Pissarides.OnTheJobSearch.option_F
#print axioms Pissarides.OnTheJobSearch.eq_4_50
#print axioms Pissarides.OnTheJobSearch.option_envelope_max
#print axioms Pissarides.OnTheJobSearch.option_tail_continuousAt
#print axioms Pissarides.OnTheJobSearch.option_envelope_deriv
#print axioms Pissarides.OnTheJobSearch.eq_4_52
#print axioms Pissarides.OnTheJobSearch.eq_4_53
#print axioms Pissarides.OnTheJobSearch.option_dLam_dR_neg
#print axioms Pissarides.OnTheJobSearch.eq_4_54
#print axioms Pissarides.OnTheJobSearch.eq_4_56
#print axioms Pissarides.OnTheJobSearch.option_H_le_shift
#print axioms Pissarides.OnTheJobSearch.option_H_sub_le
#print axioms Pissarides.OnTheJobSearch.eqm_K
#print axioms Pissarides.OnTheJobSearch.eqm_S
#print axioms Pissarides.OnTheJobSearch.eqm_JC
#print axioms Pissarides.OnTheJobSearch.eqm_JD
#print axioms Pissarides.OnTheJobSearch.eq_4_36_converges
#print axioms Pissarides.OnTheJobSearch.eq_4_37
#print axioms Pissarides.OnTheJobSearch.eq_4_38
#print axioms Pissarides.OnTheJobSearch.eq_4_39
#print axioms Pissarides.OnTheJobSearch.eq_4_40
#print axioms Pissarides.OnTheJobSearch.eq_4_41
#print axioms Pissarides.OnTheJobSearch.eqm_values_increasing
#print axioms Pissarides.OnTheJobSearch.eq_4_42
#print axioms Pissarides.OnTheJobSearch.eq_4_43
#print axioms Pissarides.OnTheJobSearch.eq_4_44
#print axioms Pissarides.OnTheJobSearch.eq_4_45
#print axioms Pissarides.OnTheJobSearch.eq_4_46
#print axioms Pissarides.OnTheJobSearch.eq_4_47
#print axioms Pissarides.OnTheJobSearch.eq_4_49
#print axioms Pissarides.OnTheJobSearch.eq_4_55
#print axioms Pissarides.OnTheJobSearch.eqm_S_sub_R
#print axioms Pissarides.OnTheJobSearch.eqm_h44
#print axioms Pissarides.OnTheJobSearch.eqm_Lam_eq
#print axioms Pissarides.OnTheJobSearch.eqm_Lam_le
#print axioms Pissarides.OnTheJobSearch.eqm_JC_left
#print axioms Pissarides.OnTheJobSearch.eqm_S_lt_one
#print axioms Pissarides.OnTheJobSearch.eqm_zero_cost_joint
#print axioms Pissarides.OnTheJobSearch.eqm_JC_tilde
#print axioms Pissarides.OnTheJobSearch.eqm_JC_mono
#print axioms Pissarides.OnTheJobSearch.eqm_compare
#print axioms Pissarides.OnTheJobSearch.eqm_unique
#print axioms Pissarides.OnTheJobSearch.eqm_compare_strict
#print axioms Pissarides.OnTheJobSearch.eqm_solution_exists
#print axioms Pissarides.OnTheJobSearch.eqm_exists_sigma_zero
#print axioms Pissarides.OnTheJobSearch.eqm_existsUnique_sigma_zero
#print axioms Pissarides.OnTheJobSearch.eq_4_57
#print axioms Pissarides.OnTheJobSearch.eq_4_58
#print axioms Pissarides.OnTheJobSearch.eq_4_59
#print axioms Pissarides.OnTheJobSearch.eq_4_60
#print axioms Pissarides.OnTheJobSearch.cost_fraction_fixed_u
#print axioms Pissarides.OnTheJobSearch.cost_JC_shift
#print axioms Pissarides.OnTheJobSearch.cost_JD_shift
#print axioms Pissarides.OnTheJobSearch.cost_theta_R
#print axioms Pissarides.OnTheJobSearch.cost_H_strict_R
#print axioms Pissarides.OnTheJobSearch.cost_theta_strict
#print axioms Pissarides.OnTheJobSearch.cost_S_formula
#print axioms Pissarides.OnTheJobSearch.cost_S_falls
#print axioms Pissarides.OnTheJobSearch.eq_4_62
#print axioms Pissarides.OnTheJobSearch.eq_4_62_pos
#print axioms Pissarides.OnTheJobSearch.eq_4_61
#print axioms Pissarides.OnTheJobSearch.cost_gap_narrows
#print axioms Pissarides.OnTheJobSearch.cost_G_gap
#print axioms Pissarides.OnTheJobSearch.cost_quit_falls
#print axioms Pissarides.OnTheJobSearch.cost_u_rises
#print axioms Pissarides.OnTheJobSearch.cost_e
#print axioms Pissarides.OnTheJobSearch.cost_e_falls
#print axioms Pissarides.OnTheJobSearch.cost_mu
#print axioms Pissarides.OnTheJobSearch.cost_mu_integral
#print axioms Pissarides.OnTheJobSearch.cost_mu_facts
#print axioms Pissarides.OnTheJobSearch.cost_mu_G
#print axioms Pissarides.OnTheJobSearch.cost_e_counterexample
#print axioms Pissarides.OnTheJobSearch.cost_wages
#print axioms Pissarides.OnTheJobSearch.cost_beveridge_e
#print axioms Pissarides.OnTheJobSearch.productivity_sigma_zero
#print axioms Pissarides.OnTheJobSearch.productivity_p
#print axioms Pissarides.OnTheJobSearch.productivity_gap_widens
#print axioms Pissarides.OnTheJobSearch.productivity_u_falls
#print axioms Pissarides.OnTheJobSearch.productivity_quit_rises
#print axioms Pissarides.OnTheJobSearch.productivity_uniform_gap
#print axioms Pissarides.OnTheJobSearch.productivity_e_counterexample
#print axioms Pissarides.OnTheJobSearch.productivity_wages
#print axioms Pissarides.OnTheJobSearch.productivity_sigma_pos
#print axioms Pissarides.OnTheJobSearch.productivity_vacancy_chain
