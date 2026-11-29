/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import HMDifferentiationIntegration

/-!
# Residual functions and the deterministic growth model

HM, §5.2.1 (pp. 234–235), §5.3.3 (pp. 248–251) and §5.4 (pp. 256–260).

Proved:
* p. 235: the conditional expectation minimises the mean squared forecast error; in the
  finite-support form, `∑ pⱼ(yⱼ − c)² = ∑ pⱼ(yⱼ − ȳ)² + (c − ȳ)²` with `ȳ = ∑ pⱼyⱼ`, so `ȳ` is
  the unique minimiser (`res_condexp_minimises`);
* p. 250: the Gauss–Hermite evaluation of `rhs` in (5.2a) with nodes `ρz + √2σxᵢ` and weights
  `ω̃ᵢ = ωᵢ/√π` (`res_gauss_hermite`, from (14.31));
* (5.15): the normalised residual `β u'(C') f'(K')/u'(C) − 1` and the unnormalised residual
  `u'(C) − β u'(C') f'(K')` satisfy `R_un = −u'(C) R_norm`, so they have the same zeros when
  `u' > 0` (`eq_5_15_same_zeros`);
* (5.15) as printed evaluates next-period consumption at `f(ĥ(K_{t+1})) − ĥ(ĥ(K_t))`, i.e. at
  `f(K_{t+2})`; it should be `f(ĥ(K_t)) − ĥ(ĥ(K_t))`. In the `AK` model with log utility the
  exact policy has zero corrected residual but nonzero printed residual
  (`eq_5_15_exact_zero`, `eq_5_15_printed_counterexample`);
* §5.4: the steady state `K = (αβ/(1 − β(1 − δ)))^{1/(1−α)}`, `C = K^α − δK` solves (5.20)
  (`dg_steady_state`);
* (5.21): the residual is zero iff the Euler equation (5.20b) holds at `C_t = ĥ(K)`,
  `C_{t+1} = ĥ(K̃)` (`eq_5_21`), and the Euler equation residual of p. 259 is
  `EER = (1 − R)^{−1/η} − 1`, so `EER = 0` iff `R = 0` (`dg_eer_residual`, `dg_eer_zero_iff`);
* p. 249: from (5.1a)–(5.1b) consumption is `c = [(1 − L)^{θ(1−η)}/λ]^{1/η}`; the book prints
  the exponent `η`, which is wrong unless `η = 1` (`res_hours_consumption`,
  `res_hours_printed_counterexample`).
-/

namespace HM.WeightedResiduals

open Real

/-- HM, p. 235: the conditional expectation minimises the expected squared forecast error. For
a finite-support conditional distribution `pⱼ ≥ 0`, `∑ pⱼ = 1`, with mean `ȳ = ∑ pⱼyⱼ`:
`∑ pⱼ(yⱼ − c)² = ∑ pⱼ(yⱼ − ȳ)² + (c − ȳ)²`, so `ȳ` minimises and is the unique minimiser. -/
theorem res_condexp_minimises {n : ℕ} (p y : Fin n → ℝ) (hp : ∑ j, p j = 1) (c : ℝ) :
    ∑ j, p j * (y j - c) ^ 2 =
        ∑ j, p j * (y j - ∑ i, p i * y i) ^ 2 + (c - ∑ i, p i * y i) ^ 2 ∧
      (∑ j, p j * (y j - ∑ i, p i * y i) ^ 2 ≤ ∑ j, p j * (y j - c) ^ 2) ∧
      (∑ j, p j * (y j - c) ^ 2 = ∑ j, p j * (y j - ∑ i, p i * y i) ^ 2 ↔
        c = ∑ i, p i * y i) := by
  set m := ∑ i, p i * y i with hm
  have hid : ∑ j, p j * (y j - c) ^ 2 = ∑ j, p j * (y j - m) ^ 2 + (c - m) ^ 2 := by
    have e : ∀ j, p j * (y j - c) ^ 2 =
        p j * (y j - m) ^ 2 + (c - m) ^ 2 * p j - 2 * (c - m) * (p j * y j - p j * m) := by
      intro j
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp, ← hm]
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    nlinarith [sq_nonneg (c - m)]
  · rw [hid]
    constructor
    · intro h
      have : (c - m) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
    · intro h
      rw [h, sub_self]
      ring

/-- HM, p. 250: with Gauss–Hermite nodes `xᵢ` and weights `ωᵢ` (exact to degree `2m − 1` for
the weight `e^{−x²}`), the expectation over `ε ∼ N(0, σ²)` in (5.2a) of `g(ρz + ε)` is
`π^{−1/2} ∫ g(ρz + √2σy)e^{−y²} dy`, and the rule `∑ᵢ ω̃ᵢ g(ρz + √2σxᵢ)`, `ω̃ᵢ = ωᵢ/√π`, is exact
for polynomial `g` of degree `< 2m` (from (14.31)). -/
theorem res_gauss_hermite (ρz : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) {m : ℕ} {ω x : Fin m → ℝ}
    (hG : Miao.NumericalMethods.nqIsGaussRule MeasureTheory.volume (fun y => Real.exp (-y ^ 2))
      ω x) :
    (∫ e, g e ∂(ProbabilityTheory.gaussianReal ρz (Real.toNNReal (σ ^ 2))) =
      (√π)⁻¹ * ∫ y, g (√2 * σ * y + ρz) * Real.exp (-y ^ 2)) ∧
    ∀ q : Polynomial ℝ, q.natDegree < 2 * m →
      ∫ e, q.eval e ∂(ProbabilityTheory.gaussianReal ρz (Real.toNNReal (σ ^ 2))) =
        ∑ i, ω i / √π * q.eval (ρz + √2 * σ * x i) :=
  HM.DifferentiationIntegration.eq_14_31 ρz hσ g hG

/-- **HM, (5.15)**, p. 249: the normalised residual `β u'(C') f'(K')/u'(C) − 1` and the
unnormalised one `u'(C) − β u'(C') f'(K')` satisfy `R_un = −u'(C) · R_norm`; hence, when
`u'(C) > 0`, they vanish at the same points. -/
theorem eq_5_15_same_zeros {β up up' fp : ℝ} (hup : 0 < up) :
    up - β * up' * fp = -up * (β * up' / up * fp - 1) ∧
      (up - β * up' * fp = 0 ↔ β * up' / up * fp - 1 = 0) := by
  have h : up - β * up' * fp = -up * (β * up' / up * fp - 1) := by
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor
  · intro h0
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hup.ne')
  · intro h0
    rw [h0, mul_zero]

/-- The corrected residual (5.15) of a capital policy `h`: next-period consumption is
`f(h(K)) − h(h(K))`. -/
noncomputable def resEuler (β : ℝ) (u' f f' h : ℝ → ℝ) (K : ℝ) : ℝ :=
  β * u' (f (h K) - h (h K)) / u' (f K - h K) * f' (h K) - 1

/-- (5.15) as printed: next-period consumption at `f(h(K_{t+1})) − h(h(K_t))`,
`K_{t+1} = h(K_t)`. -/
noncomputable def resEulerPrinted (β : ℝ) (u' f f' h : ℝ → ℝ) (K : ℝ) : ℝ :=
  β * u' (f (h (h K)) - h (h K)) / u' (f K - h K) * f' (h K) - 1

/-- HM, (5.15), p. 249: in the `AK` model `f(K) = AK` (`A > 1`) with log utility, `u'(C) = 1/C`,
the exact capital policy `h(K) = βAK` has zero (corrected) residual at every `K > 0`. -/
theorem eq_5_15_exact_zero {β A K : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hK : 0 < K) :
    resEuler β (fun C => 1 / C) (fun K => A * K) (fun _ => A) (fun K => β * A * K) K = 0 := by
  simp only [resEuler]
  have h1 : 0 < 1 - β := by linarith
  have hne : A * K - β * A * K ≠ 0 := by
    have : 0 < A * K - β * A * K := by nlinarith [mul_pos hA hK]
    exact this.ne'
  have hne2 : A * (β * A * K) - β * A * (β * A * K) ≠ 0 := by
    have : 0 < A * (β * A * K) - β * A * (β * A * K) := by
      have := mul_pos (mul_pos hβ hA) (mul_pos hA hK)
      nlinarith
    exact this.ne'
  field_simp
  ring

/-- Correction to HM, (5.15), p. 249: the printed residual, which evaluates next-period
consumption at `f(ĥ(K_{t+1})) − ĥ(ĥ(K_t))`, does not vanish at the exact solution: with `A = 3`,
`β = 1/2`, `K = 1` it equals `−1/2`. -/
theorem eq_5_15_printed_counterexample :
    resEuler (1 / 2) (fun C => 1 / C) (fun K => 3 * K) (fun _ => 3) (fun K => 1 / 2 * 3 * K) 1 = 0 ∧
      resEulerPrinted (1 / 2) (fun C => 1 / C) (fun K => 3 * K) (fun _ => 3)
        (fun K => 1 / 2 * 3 * K) 1 = -1 / 2 := by
  refine ⟨eq_5_15_exact_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  simp only [resEulerPrinted]
  norm_num

/-- **HM, §5.4**, p. 257: the steady state `K = (αβ/(1 − β(1 − δ)))^{1/(1−α)}` and
`C = K^α − δK` solve the resource constraint (5.20a) and the Euler equation (5.20b) with
`K_t = K_{t+1} = K`, `C_t = C_{t+1} = C`. -/
theorem dg_steady_state {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 ≤ δ) :
    let K := (α * β / (1 - β * (1 - δ))) ^ (1 / (1 - α))
    0 = K ^ α + (1 - δ) * K - (K ^ α - δ * K) - K ∧
      β * (1 - δ + α * K ^ (α - 1)) - 1 = 0 := by
  intro K
  refine ⟨by ring, ?_⟩
  have hden : 0 < 1 - β * (1 - δ) := by nlinarith
  have hx : 0 < α * β / (1 - β * (1 - δ)) := by positivity
  have h1α : 1 - α ≠ 0 := by linarith
  have hK : K ^ (α - 1) = (α * β / (1 - β * (1 - δ)))⁻¹ := by
    simp only [K]
    rw [← Real.rpow_mul hx.le]
    have : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
    rw [this, Real.rpow_neg_one]
  rw [hK, inv_div]
  field_simp
  ring

/-- **HM, (5.21)**, p. 257: with `K̃ = K^α + (1 − δ)K − ĥ(K)` (5.21a), the residual (5.21b)
`1 − β(ĥ(K)/ĥ(K̃))^η(1 − δ + αK̃^{α−1})` vanishes iff the Euler equation (5.20b) holds at
`C_t = ĥ(K)`, `C_{t+1} = ĥ(K̃)`. -/
theorem eq_5_21 {β η α δ C C' Kt : ℝ} (hC : 0 < C) (hC' : 0 < C') :
    1 - β * (C / C') ^ η * (1 - δ + α * Kt ^ (α - 1)) = 0 ↔
      (C' / C) ^ (-η) * β * (1 - δ + α * Kt ^ (α - 1)) - 1 = 0 := by
  have h : (C / C') ^ η = (C' / C) ^ (-η) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [h]
  constructor <;> intro h' <;> linarith

/-- HM, p. 259: the Euler equation residual `EER = C̃/ĥ(K) − 1` with
`C̃ = ĥ(K̃)[β(1 − δ + αK̃^{α−1})]^{−1/η}` equals `(1 − R)^{−1/η} − 1`, `R` the residual (5.21b). -/
theorem dg_eer_residual {β η C C' Rk : ℝ} (hβ : 0 < β) (hη : 0 < η) (hC : 0 < C)
    (hC' : 0 < C') (hR : 0 < Rk) :
    C' * (β * Rk) ^ (-1 / η) / C - 1 =
      (1 - (1 - β * (C / C') ^ η * Rk)) ^ (-1 / η) - 1 := by
  congr 1
  have hcc : 0 < C / C' := by positivity
  have e1 : β * (C / C') ^ η * Rk = (β * Rk) * (C / C') ^ η := by ring
  rw [sub_sub_cancel, e1, Real.mul_rpow (x := β * Rk) (y := (C / C') ^ η) (by positivity)
      (by positivity),
    ← Real.rpow_mul hcc.le, show η * (-1 / η) = -1 by field_simp, Real.rpow_neg_one, inv_div]
  field_simp

/-- HM, p. 259: the Euler equation residual vanishes iff the residual (5.21b) does. -/
theorem dg_eer_zero_iff {β η C C' Rk : ℝ} (hβ : 0 < β) (hη : 0 < η) (hC : 0 < C)
    (hC' : 0 < C') (hR : 0 < Rk) :
    C' * (β * Rk) ^ (-1 / η) / C - 1 = 0 ↔ 1 - β * (C / C') ^ η * Rk = 0 := by
  rw [dg_eer_residual hβ hη hC hC' hR, sub_sub_cancel]
  have hpos : 0 < β * (C / C') ^ η * Rk := by positivity
  constructor
  · intro h
    have h1 : (β * (C / C') ^ η * Rk) ^ (-1 / η) = 1 := by linarith
    have h2 : ((β * (C / C') ^ η * Rk) ^ (-1 / η)) ^ (-η) = β * (C / C') ^ η * Rk := by
      rw [← Real.rpow_mul hpos.le, show -1 / η * -η = 1 by field_simp, Real.rpow_one]
    rw [h1, Real.one_rpow] at h2
    linarith
  · intro h
    have h1 : β * (C / C') ^ η * Rk = 1 := by linarith
    rw [h1, Real.one_rpow, sub_self]

/-- HM, p. 249 (corrected): from (5.1a) `λ = c^{−η}(1 − L)^{θ(1−η)}`, consumption is
`c = [(1 − L)^{θ(1−η)}/λ]^{1/η}`; combined with (5.1b) the hours equation reads
`[(1 − L)^{θ(1−η)}/h^λ]^{1/η} = ((1 − α)/θ)(1 − L)Z L^{−α}k^α`. -/
theorem res_hours_consumption {c η X lam : ℝ} (hc : 0 < c) (hη : 0 < η) (hX : 0 < X)
    (hlam : lam = c ^ (-η) * X) : c = (X / lam) ^ (1 / η) := by
  have e : X / lam = c ^ η := by
    rw [hlam, Real.rpow_neg hc.le]
    have : 0 < c ^ η := by positivity
    field_simp
  rw [e, ← Real.rpow_mul hc.le, mul_one_div_cancel hη.ne', Real.rpow_one]

/-- Correction to HM, p. 249: the hours equation is printed with the exponent `η` instead of
`1/η`. With `η = 2`, `c = 2`, `(1 − L)^{θ(1−η)} = 1` (so `λ = 1/4`) the printed left side is
`16 ≠ c = 2`. -/
theorem res_hours_printed_counterexample :
    let lam : ℝ := (2 : ℝ) ^ (-(2 : ℝ)) * 1
    (1 / lam) ^ (2 : ℝ) = 16 ∧ (1 / lam) ^ (1 / (2 : ℝ)) = 2 := by
  intro lam
  have hl : lam = 1 / 4 := by
    simp only [lam, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_one]
    norm_num
  rw [hl]
  refine ⟨by norm_num, ?_⟩
  rw [show (1 : ℝ) / (1 / 4) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

end HM.WeightedResiduals
