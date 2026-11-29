/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.Exercises1
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Exercises 11.3–11.4: investment-specific change and a capital levy (LS, pp. 453–455)

**Exercise 11.3** (`c_t + x_t ≤ f(k_t)`, `k_{t+1} = (1 − δ)k_t + ψ_t x_t`), so that
`c_t = f(k_t) − (k_{t+1} − (1 − δ)k_t)/ψ_t` (`exPsiCons`).
* a: the planner's first-order condition in `k_{t+1}` (`exercise_11_3_a_foc`); with constant
  `ψ` the steady state is `ψf'(k) = ρ + δ` (`exercise_11_3_a_steady`); a permanent rise in `ψ`
  raises `k` and `c` (`exercise_11_3_a_capital`, `exercise_11_3_a_cons`), and for
  `f(k) = zk^α` it raises `x` (`exercise_11_3_a_invest_cd`);
* b: the state is `(k_t, s_t)` with `s_t = 4 − t` (truncated) the time until the switch:
  `ψ_t` is a function of `s_t` and `s_{t+1} = s_t − 1` (`exercise_11_3_b`);
* c–d: with `q_t = βᵗu'(c_t)`, `η_t = f'(k_t)` and price of installed capital `1/ψ_t`, the
  household's no-arbitrage condition is the planner's Euler equation (`exercise_11_3_d`);
* e: the old steady state is not optimal after the switch: the constant path violates the
  Euler equation at every `t ≥ 4` (`exercise_11_3_e`).

**Exercise 11.4** (`f(k) = Ak^α`, one-time capital levy).
* b: the initial steady state is `exCdSteady A α ρ δ` (`exercise_11_4_b`);
* c: a levy at `T = 0` falls on the given `k₀` and is lump-sum: the constant path `k̄` remains
  an equilibrium with `c = f(k̄) − δk̄ − g > 0` and `R̄ = 1 + ρ` (`exercise_11_4_c_path`), and
  the levy rate solves `φk̄ = ∑ βᵗg`, i.e. `φ = g/((1 − β)k̄)` (`exercise_11_4_c_levy`);
* d: a foreseen levy at `T = 10` multiplies the gross return on `k_{10}` by `1 − φ`, so the
  constant path violates the Euler equation at `t = 9` (`exercise_11_4_d_distorts`); from
  `t = 10` on there are no taxes and the steady state is again `k̄` (`exercise_11_4_b`).
-/

namespace LS.FiscalPoliciesGrowth

/-- Consumption in Exercise 11.3 (LS, p. 453): `c_t = f(k_t) − (k_{t+1} − (1 − δ)k_t)/ψ_t`. -/
noncomputable def exPsiCons (f : ℝ → ℝ) (δ ψ kt kt1 : ℝ) : ℝ := f kt - (kt1 - (1 - δ) * kt) / ψ

/-- **Exercise 11.3a** (LS, p. 453): the derivative of
`βᵗu(c_t) + β^{t+1}u(c_{t+1})` in `k_{t+1}` is
`βᵗ[−u'(c_t)/ψ_t + βu'(c_{t+1})(f'(k_{t+1}) + (1 − δ)/ψ_{t+1})]`; setting it to zero is the
planner's Euler equation. -/
theorem exercise_11_3_a_foc {β δ ψ ψ1 kt kt2 x : ℝ} {u f du : ℝ → ℝ} {f1 : ℝ} (t : ℕ)
    (hu0 : HasDerivAt u (du (exPsiCons f δ ψ kt x)) (exPsiCons f δ ψ kt x))
    (hu1 : HasDerivAt u (du (exPsiCons f δ ψ1 x kt2)) (exPsiCons f δ ψ1 x kt2))
    (hf : HasDerivAt f f1 x) :
    HasDerivAt (fun y => β ^ t * u (exPsiCons f δ ψ kt y) + β ^ (t + 1) *
      u (exPsiCons f δ ψ1 y kt2))
      (β ^ t * (-(du (exPsiCons f δ ψ kt x)) / ψ + β * du (exPsiCons f δ ψ1 x kt2) *
        (f1 + (1 - δ) / ψ1))) x := by
  have hc0 : HasDerivAt (fun y => exPsiCons f δ ψ kt y) (-(1 / ψ)) x :=
    ((((hasDerivAt_id' x).sub_const ((1 - δ) * kt)).div_const ψ).const_sub (f kt)).congr_deriv
      (by ring)
  have hc1 : HasDerivAt (fun y => exPsiCons f δ ψ1 y kt2) (f1 + (1 - δ) / ψ1) x :=
    (hf.sub ((((hasDerivAt_id' x).const_mul (1 - δ)).const_sub kt2).div_const ψ1)).congr_deriv
      (by ring)
  have h0 := (hu0.comp x hc0).const_mul (β ^ t)
  have h1 := (hu1.comp x hc1).const_mul (β ^ (t + 1))
  exact (h0.add h1).congr_deriv (by rw [pow_succ]; ring)

/-- **Exercise 11.3a** (LS, p. 453): with constant `ψ > 0`, `β = 1/(1 + ρ)`, `ρ > −1` and
`u'(c̄) ≠ 0`, the constant path `k` satisfies the Euler equation
`u'(c)/ψ = βu'(c)(f'(k) + (1 − δ)/ψ)` iff `ψf'(k) = ρ + δ`. -/
theorem exercise_11_3_a_steady {ρ δ ψ duc fk : ℝ} (hρ : -1 < ρ) (hψ : 0 < ψ) (hdu : duc ≠ 0) :
    duc / ψ = 1 / (1 + ρ) * duc * (fk + (1 - δ) / ψ) ↔ ψ * fk = ρ + δ := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    have e : fk = (ρ + δ) / ψ := by field_simp; linarith
    rw [e]
    field_simp
    ring

/-- **Exercise 11.3a** (LS, p. 453): a permanent rise `ψ₁ < ψ₂` raises the steady-state
capital stock when `f'` is strictly decreasing and `ρ + δ > 0`. -/
theorem exercise_11_3_a_capital {ρ δ ψ1 ψ2 k1 k2 : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f')
    (hρδ : 0 < ρ + δ) (hψ1 : 0 < ψ1) (hψ : ψ1 < ψ2) (h1 : ψ1 * f' k1 = ρ + δ)
    (h2 : ψ2 * f' k2 = ρ + δ) : k1 < k2 := by
  have hψ2 : 0 < ψ2 := hψ1.trans hψ
  have e1 : f' k1 = (ρ + δ) / ψ1 := by field_simp; linarith
  have e2 : f' k2 = (ρ + δ) / ψ2 := by field_simp; linarith
  have : f' k2 < f' k1 := by
    rw [e1, e2]
    exact div_lt_div_of_pos_left hρδ hψ1 hψ
  exact hf.lt_iff_gt.mp this

/-- **Exercise 11.3a** (LS, p. 453): steady-state consumption `c = f(k) − δk/ψ` rises with `ψ`:
if `f` is concave on `[0, ∞)`, `0 < ψ₁ < ψ₂`, `0 < k₁ < k₂`, `ψ₂f'(k₂) = ρ + δ`, `ρ ≥ 0` and
`δ > 0`, then `c₁ < c₂`. -/
theorem exercise_11_3_a_cons {ρ δ ψ1 ψ2 k1 k2 f2 : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hd : HasDerivAt f f2 k2) (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hψ1 : 0 < ψ1) (hψ : ψ1 < ψ2) (hk1 : 0 < k1) (hk : k1 < k2) (h2 : ψ2 * f2 = ρ + δ) :
    exPsiCons f δ ψ1 k1 k1 < exPsiCons f δ ψ2 k2 k2 := by
  have hψ2 : 0 < ψ2 := hψ1.trans hψ
  have ht := DPExtensions.EulerTransversality.concave_tangent hf
    (Set.mem_Ici.mpr (hk1.trans hk).le) (Set.mem_Ici.mpr hk1.le) hd
  have hc : ∀ ψ k, 0 < ψ → exPsiCons f δ ψ k k = f k - δ * k / ψ := by
    intro ψ k hψ
    unfold exPsiCons
    ring
  rw [hc ψ1 k1 hψ1, hc ψ2 k2 hψ2]
  have hf2 : f2 = (ρ + δ) / ψ2 := by field_simp; linarith
  have hlow : δ / ψ2 * (k2 - k1) ≤ f k2 - f k1 := by
    have : δ / ψ2 ≤ f2 := by rw [hf2]; exact div_le_div_of_nonneg_right (by linarith) hψ2.le
    nlinarith
  have hinv : δ * k1 / ψ2 < δ * k1 / ψ1 := div_lt_div_of_pos_left (by positivity) hψ1 hψ
  have e : δ * k2 / ψ2 = δ / ψ2 * (k2 - k1) + δ * k1 / ψ2 := by ring
  linarith

/-- **Exercise 11.3a** (LS, p. 453), `f(k) = zk^α`: the steady state with `ψ` is
`exCdSteady (zψ) α ρ δ`, and steady-state investment `x = δk/ψ` is strictly increasing in
`ψ > 0`. -/
theorem exercise_11_3_a_invest_cd {z α ρ δ : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρδ : 0 < ρ + δ) (hδ : 0 < δ) :
    StrictMonoOn (fun ψ => δ * exCdSteady (z * ψ) α ρ δ / ψ) (Set.Ioi 0) := by
  have hα : (1 : ℝ) - α ≠ 0 := (by linarith : (0 : ℝ) < 1 - α).ne'
  set C : ℝ := (α * z / (ρ + δ)) ^ (1 / (1 - α))
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have key : ∀ ψ : ℝ, 0 < ψ → δ * exCdSteady (z * ψ) α ρ δ / ψ =
      δ * C * ψ ^ (α / (1 - α)) := by
    intro ψ hψ
    unfold exCdSteady
    rw [show α * (z * ψ) / (ρ + δ) = α * z / (ρ + δ) * ψ by ring,
      Real.mul_rpow (by positivity) hψ.le,
      show α / (1 - α) = 1 / (1 - α) - 1 by field_simp; ring,
      Real.rpow_sub hψ, Real.rpow_one]
    field_simp
    rfl
  intro a ha b hb hab
  simp only [key a ha, key b hb]
  have hexp : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  have := Real.rpow_lt_rpow (le_of_lt ha) hab hexp
  exact mul_lt_mul_of_pos_left this (by positivity)

/-- `ψ_t` of Exercise 11.3 (LS, p. 453): `1` for `t < 4`, `2` for `t ≥ 4`. -/
def exPsi (t : ℕ) : ℝ := if t < 4 then 1 else 2

/-- **Exercise 11.3b** (LS, p. 453): with the clock `s_t = 4 − t` (truncated at `0`), `ψ_t` is a
function of `s_t` (`2` if `s_t = 0`, else `1`) and `s_{t+1} = s_t − 1`; so `(k_t, s_t)` is a
state for the planner's Bellman equation. -/
theorem exercise_11_3_b (t : ℕ) :
    exPsi t = (if 4 - t = 0 then 2 else 1) ∧ 4 - (t + 1) = 4 - t - 1 := by
  refine ⟨?_, by omega⟩
  unfold exPsi
  by_cases h : t < 4
  · have h' : ¬ (4 - t = 0) := by omega
    simp only [h, h', ↓reduceIte]
  · have h' : 4 - t = 0 := by omega
    simp only [h, h', ↓reduceIte]

/-- **Exercise 11.3c–d** (LS, pp. 453–454): with prices `q_t = βᵗu'(c_t)`, rental `η = f'(k)`
and price `1/ψ_t` of a unit of installed capital, the household's no-arbitrage condition
`q_t/ψ_t = q_{t+1}(η_{t+1} + (1 − δ)/ψ_{t+1})` is the planner's Euler equation. -/
theorem exercise_11_3_d {β δ ψ ψ1 dut dut1 η1 qt qt1 : ℝ} (t : ℕ) (hβ : 0 < β)
    (hq : qt = β ^ t * dut) (hq1 : qt1 = β ^ (t + 1) * dut1) :
    qt / ψ = qt1 * (η1 + (1 - δ) / ψ1) ↔ dut / ψ = β * dut1 * (η1 + (1 - δ) / ψ1) := by
  have hb : 0 < β ^ t := pow_pos hβ t
  rw [hq, hq1, pow_succ]
  constructor
  · intro h
    have : β ^ t * (dut / ψ) = β ^ t * (β * dut1 * (η1 + (1 - δ) / ψ1)) := by
      rw [← mul_div_assoc, h]
      ring
    exact mul_left_cancel₀ hb.ne' this
  · intro h
    rw [mul_div_assoc, h]
    ring

/-- **Exercise 11.3e** (LS, p. 454): if `k̄` is the old steady state (`f'(k̄) = ρ + δ`,
`ρ + δ ≠ 0`), the constant path violates the Euler equation for `t ≥ 4` (`ψ = 2`), so the
economy must move away from `k̄`. -/
theorem exercise_11_3_e {ρ δ duc fk : ℝ} (hρ : -1 < ρ) (hρδ : ρ + δ ≠ 0) (hdu : duc ≠ 0)
    (hss : fk = ρ + δ) : duc / 2 ≠ 1 / (1 + ρ) * duc * (fk + (1 - δ) / 2) := by
  intro h
  have := (exercise_11_3_a_steady hρ (by norm_num : (0 : ℝ) < 2) hdu).mp h
  apply hρδ
  linarith

/-- **Exercise 11.4b** (LS, p. 455): with `f(k) = Ak^α`, no taxes, `β = 1/(1 + ρ)`,
`ρ + δ > 0`: a positive `k` is a steady state iff `k = exCdSteady A α ρ δ`. -/
theorem exercise_11_4_b {A α ρ δ k : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : -1 < ρ) (hρδ : 0 < ρ + δ) (hk : 0 < k) :
    1 = 1 / (1 + ρ) * eqGrossCap (fun x => α * A * x ^ (α - 1)) δ 0 k ↔
      k = exCdSteady A α ρ δ := by
  rw [eq_golden_rule hρ]
  constructor
  · intro h
    exact ex_cd_steady_unique hA hα0 hα1 hk h.symm
  · intro h
    rw [h]
    exact (ex_cd_steady hA hα0 hα1 hρδ).2.symm

/-- **Exercise 11.4c** (LS, p. 455): a levy at `T = 0` is lump-sum, so from the old steady
state `k̄` (`ρ + δ = f'(k̄)`) the constant path remains an equilibrium after `g` rises:
`H = 0` at every date, consumption `c = f(k̄) − δk̄ − g` is positive when `g + δk̄ < f(k̄)`, and
`R̄ = 1 + ρ`. -/
theorem exercise_11_4_c_path {ρ δ k g : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : du (eqCons f δ k g k) ≠ 0) (hss : ρ + δ = f' k) (hg : g + δ * k < f k) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g 0 0 = 0 ∧ 0 < eqCons f δ k g k ∧
      eqRbar f' δ 0 0 0 k = 1 + ρ := by
  refine ⟨(exercise_11_1_b hρ hdu).mpr hss, ?_, ?_⟩
  · rw [ex_cons_steady]
    linarith
  · exact eq_11_6_10 hρ (by norm_num) ((eq_golden_rule hρ).mpr hss)

/-- **Exercise 11.4c** (LS, p. 455): at the steady state (`q_t = βᵗ`), the levy at `T = 0`
finances `g` forever iff `φk̄ = ∑ βᵗg`, i.e. `φ = g/((1 − β)k̄)`. -/
theorem exercise_11_4_c_levy {β g φ k : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : k ≠ 0) :
    φ * k = ∑' t : ℕ, β ^ t * g ↔ φ = g / ((1 - β) * k) := by
  rw [exercise_11_2_d_value hβ0 hβ1]
  have h1 : 1 - β ≠ 0 := by linarith
  constructor
  · intro h
    field_simp
    rw [eq_div_iff h1] at h
    linarith
  · intro h
    rw [h]
    field_simp

/-- **Exercise 11.4d** (LS, p. 455): a levy `φ ≠ 0` at `T = 10` multiplies the gross return on
`k_{10}` by `1 − φ`; at the old steady state (`ρ + δ = f'(k̄)`, `u'(c̄) ≠ 0`) the Euler equation
`u'(c_9) = βu'(c_{10})(1 − φ)(f'(k_{10}) + 1 − δ)` fails for the constant path. -/
theorem exercise_11_4_d_distorts {ρ δ φ duc fk : ℝ} (hρ : -1 < ρ) (hφ : φ ≠ 0) (hdu : duc ≠ 0)
    (hss : ρ + δ = fk) : duc ≠ 1 / (1 + ρ) * duc * ((1 - φ) * (fk + 1 - δ)) := by
  intro h
  have h1 : 1 + ρ ≠ 0 := by linarith
  have e : 1 / (1 + ρ) * duc * ((1 - φ) * (fk + 1 - δ)) = duc * (1 - φ) := by
    rw [show fk + 1 - δ = 1 + ρ by linarith]
    field_simp
  rw [e] at h
  have : duc * φ = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact hdu h0
  · exact hφ h0

end LS.FiscalPoliciesGrowth
