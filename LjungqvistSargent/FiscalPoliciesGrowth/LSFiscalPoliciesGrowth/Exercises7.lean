/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.Exercises4
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exercises 11.14, 11.16–11.18 (LS, pp. 465–469)

**Exercise 11.14** (CRRA, `f(k) = zk^α`).
* b: at `k̄` the saving rate is `x/f(k) = δk̄/f(k̄) = αδ/(ρ + δ)` (`exercise_11_14_b`);
* c: from `k₀ = k̄/2`, `R̄_{t+1} > 1 + ρ` and consumption rises (`exercise_11_6_d`,
  `exercise_11_6_b_cons`);
* d: with lump-sum `ḡ` the steady-state capital and `R̄` are unchanged and steady-state
  consumption is lower by `ḡ` (`exercise_11_14_d_steady`), but the transition paths differ:
  the same capital path cannot satisfy the CRRA Euler equation in both economies while
  consumption changes (`exercise_11_14_d_paths_differ`).

**Exercise 11.16**: `λ₂` rises with `γ` (`lam2_strictMonoOn`), so the high-`γ` economy
converges more slowly (`exercise_11_7_c`).

**Exercise 11.17** (`g` jumps at `t = 10`, lump-sum taxes).
* unanticipated: before and after the surprise the constant path `k̄` solves the Euler
  equation, and consumption drops by the jump in `g` at `t = 10` (`exercise_11_17_unanticipated`);
* anticipated: the constant path violates the Euler equation at `t = 9`, so consumption and
  capital move before `t = 10` (`exercise_11_17_anticipated`).

**Exercise 11.18** (`∑ βᵗu(c_t − αc_{t−1})`).
* a: the derivative of the objective in `c_t` is `βᵗ[u'(x_t) − αβu'(x_{t+1})]`
  (`exercise_11_18_a`);
* b–c: at an optimal steady state the multiplier is `(1 − αβ)u'((1 − α)c) > 0`, and
  `f'(k) = ρ + δ`, `c = f(k) − δk`, independently of `α` (`exercise_11_18_c`);
* the printed `lim_{c↓0} u'(c) = 0` is false for the stated `u`: `u'(c) → +∞`
  (`exercise_11_18_inada`, `exercise_11_18_printed_false`).
-/

namespace LS.FiscalPoliciesGrowth

open Filter Topology

/-- **Exercise 11.14b** (LS, p. 465): at the steady state `αzk̄^{α−1} = ρ + δ` (`k̄ > 0`,
`α ≠ 0`, `z ≠ 0`) the saving rate is `x/f(k̄) = δk̄/(zk̄^α) = αδ/(ρ + δ)`. -/
theorem exercise_11_14_b {z α ρ δ k : ℝ} (hz : z ≠ 0) (hα : α ≠ 0) (hk : 0 < k)
    (hss : α * z * k ^ (α - 1) = ρ + δ) : δ * k / (z * k ^ α) = α * δ / (ρ + δ) := by
  have hka : k ^ α = k ^ (α - 1) * k := by rw [← Real.rpow_add_one hk.ne', sub_add_cancel]
  have hp : 0 < k ^ (α - 1) := Real.rpow_pos_of_pos hk _
  rw [← hss, hka]
  field_simp

/-- **Exercise 11.14d** (LS, pp. 465–466): lump-sum `ḡ` leaves the steady state unchanged
(`ρ + δ = f'(k̄)` does not involve `g`; `R̄ = 1 + ρ`) and lowers steady-state consumption by
exactly `ḡ`. -/
theorem exercise_11_14_d_steady {ρ δ k g : ℝ} {f f' : ℝ → ℝ} (hρ : -1 < ρ)
    (hss : ρ + δ = f' k) :
    eqRbar f' δ 0 0 0 k = 1 + ρ ∧ eqCons f δ k g k = eqCons f δ k 0 k - g := by
  refine ⟨eq_11_6_10 hρ (by norm_num) ((eq_golden_rule hρ).mpr hss), ?_⟩
  unfold eqCons
  ring

/-- **Exercise 11.14d** (LS, pp. 465–466): if the capital path (hence `R̄_{t+1}`) were the same with
and without lump-sum `ḡ ≠ 0`, the CRRA Euler equations `c_t^{−γ} = βR̄c_{t+1}^{−γ}` and
`(c_t − ḡ)^{−γ} = βR̄(c_{t+1} − ḡ)^{−γ}` (`γ ≠ 0`, all consumptions positive) would force
`c_t = c_{t+1}`. Along the transition from `k̄/2` consumption rises strictly, so the paths of
`k`, `c` and `R̄` differ across the two economies. -/
theorem exercise_11_14_d_paths_differ {β γ Rb ct ct1 g : ℝ} (hγ : γ ≠ 0) (hg : g ≠ 0)
    (hc : 0 < ct - g) (hc1 : 0 < ct1 - g) (hg0 : 0 < g)
    (h1 : ct ^ (-γ) = β * Rb * ct1 ^ (-γ)) (h2 : (ct - g) ^ (-γ) = β * Rb * (ct1 - g) ^ (-γ)) :
    ct = ct1 := by
  have hct : 0 < ct := by linarith
  have hct1 : 0 < ct1 := by linarith
  have hp1 : 0 < ct1 ^ (-γ) := Real.rpow_pos_of_pos hct1 _
  have hp2 : 0 < (ct1 - g) ^ (-γ) := Real.rpow_pos_of_pos hc1 _
  have e : (ct / ct1) ^ (-γ) = ((ct - g) / (ct1 - g)) ^ (-γ) := by
    rw [Real.div_rpow hct.le hct1.le, Real.div_rpow hc.le hc1.le, h1, h2]
    field_simp
  have hinj : ct / ct1 = (ct - g) / (ct1 - g) := Real.rpow_left_injOn (neg_ne_zero.mpr hγ)
    (div_pos hct hct1).le (div_pos hc hc1).le e
  rw [div_eq_div_iff hct1.ne' hc1.ne'] at hinj
  have : g * (ct1 - ct) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hg
  · linarith

/-- **Exercise 11.17** (LS, p. 468), unanticipated jump: at the steady state `ρ + δ = f'(k̄)`
the constant path solves the Euler equation for the old `g` (before `t = 10`) and for the new
`g'` (after the surprise), provided `u'` does not vanish; consumption at `t = 10` drops by
`g' − g`. -/
theorem exercise_11_17_unanticipated {ρ δ k g g' : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hss : ρ + δ = f' k) (hdu : du (eqCons f δ k g k) ≠ 0) (hdu' : du (eqCons f δ k g' k) ≠ 0) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g 0 0 = 0 ∧
      eqH (1 / (1 + ρ)) δ f f' du k k k g' 0 g' 0 0 = 0 ∧
      eqCons f δ k g' k = eqCons f δ k g k - (g' - g) := by
  refine ⟨(exercise_11_1_b hρ hdu).mpr hss, (exercise_11_1_b hρ hdu').mpr hss, ?_⟩
  unfold eqCons
  ring

/-- **Exercise 11.17** (LS, p. 468), anticipated jump: if the jump `g → g' ≠ g` at `t = 10` is
known at `t = 0` and `u'` is injective, the constant path `k̄` (`ρ + δ = f'(k̄)`) violates the
Euler equation at `t = 9`: consumption must start to adjust before the jump. -/
theorem exercise_11_17_anticipated {ρ δ k g g' : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hss : ρ + δ = f' k) (hdu : Function.Injective du) (hg : g ≠ g') :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g' 0 0 ≠ 0 := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have e : eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g' 0 0 =
      du (eqCons f δ k g k) - du (eqCons f δ k g' k) := by
    unfold eqH eqGrossCap
    rw [show f' k - δ = ρ by linarith]
    field_simp
    ring
  rw [e, sub_ne_zero]
  intro h
  have := hdu h
  unfold eqCons at this
  exact hg (by linarith)

/-- **Exercise 11.18a** (LS, p. 469): with `x_t = c_t − αc_{t−1}`, the derivative of
`βᵗu(c_t − αc_{t−1}) + β^{t+1}u(c_{t+1} − αc_t)` in `c_t` is `βᵗ[u'(x_t) − αβu'(x_{t+1})]`;
setting it equal to the multiplier `βᵗλ_t` on feasibility gives the first-order condition. -/
theorem exercise_11_18_a {β α cm c cp : ℝ} {u du : ℝ → ℝ} (t : ℕ)
    (h0 : HasDerivAt u (du (c - α * cm)) (c - α * cm))
    (h1 : HasDerivAt u (du (cp - α * c)) (cp - α * c)) :
    HasDerivAt (fun y => β ^ t * u (y - α * cm) + β ^ (t + 1) * u (cp - α * y))
      (β ^ t * (du (c - α * cm) - α * β * du (cp - α * c))) c := by
  have hx0 : HasDerivAt (fun y => y - α * cm) 1 c := (hasDerivAt_id' c).sub_const _
  have hx1 : HasDerivAt (fun y => cp - α * y) (-α) c :=
    (((hasDerivAt_id' c).const_mul α).const_sub cp).congr_deriv (by ring)
  have a0 := (h0.comp c hx0).const_mul (β ^ t)
  have a1 := (h1.comp c hx1).const_mul (β ^ (t + 1))
  exact (a0.add a1).congr_deriv (by rw [pow_succ]; ring)

/-- **Exercise 11.18b–c** (LS, p. 469): at an optimal steady state, the first-order conditions
`λ = u'(x) − αβu'(x)` (`x = (1 − α)c`) and `λ = βλ(f'(k) + 1 − δ)`, with `u'(x) > 0`,
`α ∈ (−1, 1)`, `β = 1/(1 + ρ) ∈ (0, 1)`, and feasibility `k + c = f(k) + (1 − δ)k`, give
`λ = (1 − αβ)u'(x) > 0`, `f'(k) = ρ + δ` and `c = f(k) − δk`: the steady state does not depend
on `α`. -/
theorem exercise_11_18_c {ρ α δ k c lam dux fk : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hα0 : -1 < α)
    (hα1 : α < 1) (hdu : 0 < dux) (hlam : lam = dux - α * (1 / (1 + ρ)) * dux)
    (heu : lam = 1 / (1 + ρ) * lam * (fk + 1 - δ)) (hfeas : k + c = f k + (1 - δ) * k) :
    0 < lam ∧ fk = ρ + δ ∧ c = f k - δ * k := by
  have hβ0 : 0 < 1 / (1 + ρ) := by positivity
  have hβ1 : 1 / (1 + ρ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hαβ : α * (1 / (1 + ρ)) < 1 := by
    rcases le_or_gt α 0 with h | h
    · nlinarith
    · nlinarith
  have hl : 0 < lam := by
    rw [hlam]
    nlinarith
  refine ⟨hl, ?_, by linarith⟩
  have h1 : 1 + ρ ≠ 0 := by linarith
  have : lam * (1 + ρ) = lam * (fk + 1 - δ) := by
    have e : 1 / (1 + ρ) * lam * (fk + 1 - δ) * (1 + ρ) = lam * (fk + 1 - δ) := by field_simp
    calc lam * (1 + ρ) = 1 / (1 + ρ) * lam * (fk + 1 - δ) * (1 + ρ) := by rw [← heu]
      _ = lam * (fk + 1 - δ) := e
  have := mul_left_cancel₀ hl.ne' this
  linarith

/-- **Exercise 11.18** (LS, p. 469), correct Inada condition: for `u(x) = x^{1−γ}/(1 − γ)` (or
`log x` when `γ = 1`), `u'(x) = x^{−γ}` with `γ > 0`, and `u'(x) → +∞` as `x ↓ 0`. -/
theorem exercise_11_18_inada {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun x : ℝ => x ^ (-γ)) (𝓝[>] 0) atTop :=
  tendsto_rpow_neg_nhdsGT_zero (by linarith)

/-- **Exercise 11.18** (LS, p. 469): the printed condition `lim_{c↓0} u'(c) = 0` is false for
the stated utility: `x^{−γ}` does not tend to `0` as `x ↓ 0` for any `γ > 0`. -/
theorem exercise_11_18_printed_false {γ : ℝ} (hγ : 0 < γ) :
    ¬ Tendsto (fun x : ℝ => x ^ (-γ)) (𝓝[>] 0) (𝓝 0) :=
  not_tendsto_nhds_of_tendsto_atTop (exercise_11_18_inada hγ) 0

end LS.FiscalPoliciesGrowth
