/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISPolicy.Wages
import PISJobDestruction.Equilibrium

/-!
# §9.4: job destruction with policy

Pissarides, §9.4, pp. 213–217. Idiosyncratic productivity `x` is redrawn from `G` (a probability
measure `μ` on `ℝ`, `G(R) = μ(−∞, R]`) at rate `λ`; jobs with `x < R` are destroyed and the firm
pays the firing tax `pF`. The benefit is (9.22), `b = ρ(1 − t)(p + τ)`.

* `eq_9_23`, `eq_9_24`: the outside and inside wages, from the asset values (9.25) and the
  worker's analogue, the Nash rules with shocks and `rU = z + b + β(1 − t)pcθ/(1 − β)`
  (`wages_rU`). The integral terms cancel as in Chapter 2.
* `eq_9_27_28`, `destruction_wage_diff`, `eq_9_29`: the reservation rule `J(R) + pF = 0`, (9.28),
  `w(x) − w(R) = βp(x − R)` and `J(x) = (1 − β)p(x − R)/(r + λ) − pF`.
* `eq_9_30`: the job destruction rule (`destruction_JD`).
* `eq_9_31`, `eq_9_32`, `eq_9_33`: the job creation rule (`destruction_JC`).
* `destruction_JD_iff`, `destruction_JC_iff`, `destruction_free`: (9.30) is Chapter 2's (2.15)
  with `z` replaced by `−k`, `k = a + (1 − ρ)τ − ρp + rpF − z/(1 − t)` (`destruction_k`); (9.33)
  is (2.14) at `R − (r + λ)(H − F)`; without policy they are (2.14)–(2.15) (pp. 216–217).
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.JobDestruction

/-- Pissarides, (9.49), p. 226: the policy term of the job destruction rule,
`k = a + (1 − ρ)τ − ρp + rpF − z/(1 − t)`. -/
noncomputable def destruction_k (r p z t ρ τ a F : ℝ) : ℝ :=
  a + (1 - ρ) * τ - ρ * p + r * p * F - z / (1 - t)

/-- Pissarides, (9.30), p. 216: the job destruction rule
`R + (a + (1 − ρ)τ)/p − ρ + rF − z/(p(1 − t)) − βcθ/(1 − β) + (λ/(r + λ))∫_R^1 (s − R)dG(s) = 0`.
-/
def destruction_JD (μ : Measure ℝ) (r lam β p c z t ρ τ a F R θ : ℝ) : Prop :=
  R + (a + (1 - ρ) * τ) / p - ρ + r * F - z / (p * (1 - t)) - β * c / (1 - β) * θ +
    lam / (r + lam) * jd_Phi μ R = 0

/-- Pissarides, (9.33), p. 216: the job creation rule
`(1 − β)((1 − R)/(r + λ) − F + H) = c/q(θ)`. -/
def destruction_JC (q : ℝ → ℝ) (r lam β c F H R θ : ℝ) : Prop :=
  (1 - β) * ((1 - R) / (r + lam) - F + H) = c / q θ

/-- The integral identity behind (9.23)–(9.24): if `(1 − β)(W(s) − U) = β(1 − t)(J(s) + pF)` for
all `s`, then `(1 − β)∫_R W dG = (1 − β)Uμ(R, ∞) + β(1 − t)(∫_R J dG + pFμ(R, ∞))`. -/
theorem destruction_int_W {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W : ℝ → ℝ}
    {β t p F R U : ℝ} (hJ : IntegrableOn J (Set.Ioi R) μ)
    (hN : ∀ s, (1 - β) * (W s - U) = β * (1 - t) * (J s + p * F - 0)) :
    (1 - β) * ∫ s in Set.Ioi R, W s ∂μ = (1 - β) * U * μ.real (Set.Ioi R) +
      β * (1 - t) * ((∫ s in Set.Ioi R, J s ∂μ) + p * F * μ.real (Set.Ioi R)) := by
  rw [← integral_const_mul]
  have e : (fun s => (1 - β) * W s) =
      fun s => ((1 - β) * U + β * (1 - t) * p * F) + β * (1 - t) * J s := by
    funext s; linear_combination hN s
  rw [e, integral_add (integrable_const _) (hJ.const_mul _), setIntegral_const,
    integral_const_mul, smul_eq_mul]
  ring

/-- Pissarides, (9.24), p. 215: with the job value (9.25)
`rJ(x) = px + a − w(x) + λ∫_R J dG − λG(R)pF − λJ(x)`, the worker's value
`rW(x) = w(x) − T(w(x)) + λ∫_R W dG + λG(R)U − λW(x)`, the inside Nash rule
`(1 − β)(W − U) = β(1 − t)(J + pF)` at every productivity, `rU = z + b + β(1 − t)pcθ/(1 − β)` and
the benefit (9.22), the inside wage is
`w(x) = (1 − β)[z/(1 − t) − (1 − ρ)τ + ρp] + β[x + cθ + rF]p + βa`. -/
theorem eq_9_24 {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W w : ℝ → ℝ}
    {r lam β p c z t ρ τ a F θ R U b x : ℝ} (hβ1 : β < 1) (ht : t < 1)
    (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h25 : r * J x = p * x + a - w x + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J x)
    (hW : r * W x = w x - instruments_T t τ (w x) + lam * ∫ s in Set.Ioi R, W s ∂μ +
      lam * jd_G μ R * U - lam * W x)
    (hN : ∀ s, (1 - β) * (W s - U) = β * (1 - t) * (J s + p * F - 0))
    (hU : r * U = z + b + β * (1 - t) / (1 - β) * p * c * θ)
    (h22 : b = ρ * (1 - t) * (p + τ)) :
    w x = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) + β * (x + c * θ + r * F) * p +
      β * a := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  have hI := destruction_int_W hJ hN
  have hG := distribution_G_add μ R
  rw [eq_9_1] at hW
  have K : (1 - β) * ((1 - t) * (w x + τ) - r * U) =
      β * (1 - t) * (p * x + a - w x + r * p * F) := by
    linear_combination -(1 - β) * hW + β * (1 - t) * h25 + (r + lam) * hN x - lam * hI -
      (lam * (1 - β) * U + lam * β * (1 - t) * p * F) * hG
  have A1 : (1 - β) * (r * U) = (1 - β) * (z + b) + β * (1 - t) * p * c * θ := by
    rw [hU]; field_simp
  have ez : (1 - t) * (z / (1 - t)) = z := by field_simp
  have T : (1 - t) * (w x - ((1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (x + c * θ + r * F) * p + β * a)) = 0 := by
    linear_combination K + A1 + (1 - β) * h22 - (1 - β) * ez
  linarith [(mul_eq_zero.mp T).resolve_left h1t]

/-- Pissarides, (9.23), p. 215: the outside wage at `x = 1`, with the value `J⁰` of a new job
(9.25) at the outside wage (the continuation values are the inside ones) and the outside Nash
rule `(1 − β)(W⁰ − U) = β(1 − t)(J⁰ + pH)`:
`w₀ = (1 − β)[z/(1 − t) − (1 − ρ)τ + ρp] + β[1 + cθ − λF + (r + λ)H]p + βa`. -/
theorem eq_9_23 {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W : ℝ → ℝ}
    {r lam β p c z t ρ τ a F H θ R U b J₀ W₀ w₀ : ℝ} (hβ1 : β < 1) (ht : t < 1)
    (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h25 : r * J₀ = p * 1 + a - w₀ + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J₀)
    (hW : r * W₀ = w₀ - instruments_T t τ w₀ + lam * ∫ s in Set.Ioi R, W s ∂μ +
      lam * jd_G μ R * U - lam * W₀)
    (hN₀ : (1 - β) * (W₀ - U) = β * (1 - t) * (J₀ + p * H - 0))
    (hN : ∀ s, (1 - β) * (W s - U) = β * (1 - t) * (J s + p * F - 0))
    (hU : r * U = z + b + β * (1 - t) / (1 - β) * p * c * θ)
    (h22 : b = ρ * (1 - t) * (p + τ)) :
    w₀ = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (1 + c * θ - lam * F + (r + lam) * H) * p + β * a := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  have hI := destruction_int_W hJ hN
  have hG := distribution_G_add μ R
  rw [eq_9_1] at hW
  have K : (1 - β) * ((1 - t) * (w₀ + τ) - r * U) =
      β * (1 - t) * (p + a - w₀ - lam * p * F + (r + lam) * p * H) := by
    linear_combination -(1 - β) * hW + β * (1 - t) * h25 + (r + lam) * hN₀ - lam * hI -
      (lam * (1 - β) * U + lam * β * (1 - t) * p * F) * hG
  have A1 : (1 - β) * (r * U) = (1 - β) * (z + b) + β * (1 - t) * p * c * θ := by
    rw [hU]; field_simp
  have ez : (1 - t) * (z / (1 - t)) = z := by field_simp
  have T : (1 - t) * (w₀ - ((1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (1 + c * θ - lam * F + (r + lam) * H) * p + β * a)) = 0 := by
    linear_combination K + A1 + (1 - β) * h22 - (1 - β) * ez
  linarith [(mul_eq_zero.mp T).resolve_left h1t]

/-- Pissarides, (9.27)–(9.28), p. 215: "a job ... will be destroyed if `J(x) < −pF`, giving the
reservation productivity equation `J(R) + pF = 0`"; substituting `J(R)` from (9.25) gives
`pR + a − w(R) + λ∫_R J dG + [r + λ(1 − G(R))]pF = 0`. -/
theorem eq_9_27_28 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam p a F R : ℝ}
    (h25 : r * J R = p * R + a - w R + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J R)
    (h27 : J R + p * F = 0) :
    p * R + a - w R + lam * (∫ s in Set.Ioi R, J s ∂μ) +
      (r + lam * (1 - jd_G μ R)) * (p * F) = 0 := by
  have hJR : J R = -(p * F) := by linarith
  rw [hJR] at h25
  linear_combination -h25

/-- Pissarides, p. 215: "`w(x) − w(R) = βp(x − R)`", from (9.24). -/
theorem destruction_wage_diff {w : ℝ → ℝ} {β p c z t ρ τ a F θ r x R : ℝ}
    (hw : ∀ y, w y = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (y + c * θ + r * F) * p + β * a) :
    w x - w R = β * p * (x - R) := by
  rw [hw x, hw R]; ring

/-- Pissarides, (9.29), p. 216: "(9.25) and (9.27) imply that `(r + λ)[J(x) − J(R)] =
(1 − β)p(x − R)`, so `J(x) = (1 − β)p(x − R)/(r + λ) − pF`". -/
theorem eq_9_29 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam β p a F R x : ℝ} (hrl : r + lam ≠ 0)
    (h25 : ∀ y, r * J y = p * y + a - w y + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J y)
    (hdiff : w x - w R = β * p * (x - R)) (h27 : J R + p * F = 0) :
    (r + lam) * (J x - J R) = (1 - β) * p * (x - R) ∧
      J x = (1 - β) * (p * (x - R) / (r + lam)) - p * F := by
  have h1 : (r + lam) * (J x - J R) = (1 - β) * p * (x - R) := by
    linear_combination h25 x - h25 R - hdiff
  refine ⟨h1, ?_⟩
  have hJR : J R = -(p * F) := by linarith
  rw [hJR] at h1
  field_simp
  linear_combination h1

/-- Pissarides, (9.30), p. 216: "substitution of `w(R)` from (9.24) into (9.28) and of `J(s)` from
(9.29) into (9.28) gives the job destruction rule" (9.30). -/
theorem eq_9_30 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {J w : ℝ → ℝ} {r lam β p c z t ρ τ a F R θ : ℝ} (hp : 0 < p) (hβ1 : β < 1) (ht : t < 1)
    (hrl : 0 < r + lam)
    (h28 : p * R + a - w R + lam * (∫ s in Set.Ioi R, J s ∂μ) +
      (r + lam * (1 - jd_G μ R)) * (p * F) = 0)
    (hwR : w R = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) + β * (R + c * θ + r * F) * p +
      β * a)
    (h29 : ∀ s, J s = (1 - β) * (p * (s - R) / (r + lam)) - p * F) :
    destruction_JD μ r lam β p c z t ρ τ a F R θ := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  have hint' : IntegrableOn (fun s => s - R) (Set.Ioi R) μ :=
    (hint.sub (integrable_const R)).integrableOn
  have hIJ : ∫ s in Set.Ioi R, J s ∂μ =
      (1 - β) * p / (r + lam) * jd_Phi μ R - p * F * μ.real (Set.Ioi R) := by
    have e : (fun s => J s) = fun s => (1 - β) * p / (r + lam) * (s - R) + -(p * F) := by
      funext s; rw [h29 s]; ring
    rw [e, integral_add (hint'.const_mul _) (integrable_const _), integral_const_mul,
      setIntegral_const, smul_eq_mul, ← jd_Phi_eq_setIntegral]
    ring
  have hG := distribution_G_add μ R
  rw [hIJ, hwR] at h28
  have key : p * R + a - ((1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (R + c * θ + r * F) * p + β * a) + lam * ((1 - β) * p / (r + lam) * jd_Phi μ R) +
        r * p * F = 0 := by
    linear_combination h28 + lam * p * F * hG
  unfold destruction_JD
  have e : R + (a + (1 - ρ) * τ) / p - ρ + r * F - z / (p * (1 - t)) - β * c / (1 - β) * θ +
      lam / (r + lam) * jd_Phi μ R = (p * R + a - ((1 - β) * (z / (1 - t) - (1 - ρ) * τ +
        ρ * p) + β * (R + c * θ + r * F) * p + β * a) +
          lam * ((1 - β) * p / (r + lam) * jd_Phi μ R) + r * p * F) / ((1 - β) * p) := by
    field_simp
    ring
  rw [e, key, zero_div]

/-- Pissarides, (9.31), p. 216: "Noting from (9.23) and (9.24) that
`w₀ − w(R) = β[1 − R + (r + λ)(H − F)]p`, we obtain from (9.25)
`(r + λ)[J⁰ − J(R)] = (1 − β)(1 − R)p − β(r + λ)(H − F)p`". -/
theorem eq_9_31 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam β p c z t ρ τ a F H θ R J₀ w₀ : ℝ}
    (h25₀ : r * J₀ = p * 1 + a - w₀ + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J₀)
    (h25 : r * J R = p * R + a - w R + lam * ∫ s in Set.Ioi R, J s ∂μ -
      lam * jd_G μ R * (p * F) - lam * J R)
    (h23 : w₀ = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) +
      β * (1 + c * θ - lam * F + (r + lam) * H) * p + β * a)
    (hwR : w R = (1 - β) * (z / (1 - t) - (1 - ρ) * τ + ρ * p) + β * (R + c * θ + r * F) * p +
      β * a) :
    w₀ - w R = β * (1 - R + (r + lam) * (H - F)) * p ∧
      (r + lam) * (J₀ - J R) = (1 - β) * (1 - R) * p - β * (r + lam) * (H - F) * p := by
  have hd : w₀ - w R = β * (1 - R + (r + lam) * (H - F)) * p := by rw [h23, hwR]; ring
  refine ⟨hd, ?_⟩
  linear_combination h25₀ - h25 - hd

/-- Pissarides, (9.32), p. 216: (9.26) `rV = −pc + q(θ)(J⁰ + pH − V)` with `V = 0` gives
`J⁰ = pc/q(θ) − pH`. -/
theorem eq_9_32 {r p c H qθ J₀ : ℝ} (hq : qθ ≠ 0)
    (h26 : r * 0 = -(p * c) + qθ * (J₀ + p * H - 0)) : J₀ = p * c / qθ - p * H := by
  field_simp; linarith

/-- Pissarides, (9.33), p. 216: from (9.31), (9.32) and (9.27), the job creation condition
`(1 − β)((1 − R)/(r + λ) − F + H) = c/q(θ)` (for `p > 0`, `r + λ ≠ 0`). -/
theorem eq_9_33 {q : ℝ → ℝ} {r lam β p c F H R θ J₀ JR : ℝ} (hp : 0 < p) (hrl : r + lam ≠ 0)
    (hq : q θ ≠ 0)
    (h31 : (r + lam) * (J₀ - JR) = (1 - β) * (1 - R) * p - β * (r + lam) * (H - F) * p)
    (h32 : J₀ = p * c / q θ - p * H) (h27 : JR + p * F = 0) :
    destruction_JC q r lam β c F H R θ := by
  unfold destruction_JC
  have hJR : JR = -(p * F) := by linarith
  rw [h32, hJR] at h31
  have hp' := hp.ne'
  field_simp
  field_simp at h31
  linear_combination -h31

/-- Pissarides, p. 216: "The job destruction rule (9.30) generalizes the rule without policy
derived in chapter 2, (2.15)": (9.30) is (2.15) with `z` replaced by `−k`,
`k = a + (1 − ρ)τ − ρp + rpF − z/(1 − t)`. -/
theorem destruction_JD_iff {μ : Measure ℝ} {r lam β p c z t ρ τ a F R θ : ℝ} (hp : p ≠ 0)
    (ht : t < 1) :
    destruction_JD μ r lam β p c z t ρ τ a F R θ ↔
      equilibrium_JD μ r lam β p c (-destruction_k r p z t ρ τ a F) R θ := by
  have h1t : (1 - t) ≠ 0 := by linarith
  unfold destruction_JD equilibrium_JD destruction_k
  have e : R + (a + (1 - ρ) * τ) / p - ρ + r * F - z / (p * (1 - t)) =
      R - -(a + (1 - ρ) * τ - ρ * p + r * p * F - z / (1 - t)) / p := by
    field_simp; ring
  rw [e]

/-- Pissarides, p. 216: "Condition (9.33) generalizes the job creation condition in the absence
of policy, (2.14)": (9.33) at `R` is (2.14) at `R − (r + λ)(H − F)`. -/
theorem destruction_JC_iff {q : ℝ → ℝ} {r lam β c F H R θ : ℝ} (hrl : r + lam ≠ 0) :
    destruction_JC q r lam β c F H R θ ↔
      equilibrium_JC q r lam β c (R - (r + lam) * (H - F)) θ := by
  unfold destruction_JC equilibrium_JC
  have e : (1 - β) * ((1 - R) / (r + lam) - F + H) =
      (1 - β) * (1 - (R - (r + lam) * (H - F))) / (r + lam) := by field_simp; ring
  rw [e]

/-- Pissarides, pp. 216–217: without policy (`a = τ = ρ = F = H = t = 0`), (9.30) and (9.33) are
Chapter 2's (2.15) and (2.14). -/
theorem destruction_free {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z R θ : ℝ} (hp : p ≠ 0)
    (hrl : r + lam ≠ 0) :
    (destruction_JD μ r lam β p c z 0 0 0 0 0 R θ ↔ equilibrium_JD μ r lam β p c z R θ) ∧
      (destruction_JC q r lam β c 0 0 R θ ↔ equilibrium_JC q r lam β c R θ) := by
  constructor
  · rw [destruction_JD_iff hp (by norm_num)]
    unfold destruction_k
    simp only [sub_zero, zero_add, mul_zero, zero_mul, div_one, sub_self]
    rw [show (0 : ℝ) - z = -z by ring, neg_neg]
  · rw [destruction_JC_iff hrl]
    simp

end Pissarides.Policy
