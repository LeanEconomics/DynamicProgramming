/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.TaxDoctrines
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exercises 11.1–11.2: tax reforms (LS, pp. 449–452)

The Cobb–Douglas steady state used throughout the exercises: for `f(k) = zk^α`,
`k̄ = (αz/(ρ + δ))^{1/(1−α)}` is the unique positive solution of `αzk^{α−1} = ρ + δ`
(`exCdSteady`, `ex_cd_steady`, `ex_cd_steady_unique`).

**Exercise 11.1** (consumption tax versus lump-sum taxes).
* b: with lump-sum finance the steady state is `ρ + δ = f'(k)` (`exercise_11_1_b`);
* c: only the present value of lump-sum taxes enters the household budget
  (`exercise_11_1_c`);
* d: the constant consumption tax balancing (1) at the old steady state is `τ̄_c = g/c̄`
  (`exercise_11_1_d_tax`), and the old steady state remains an equilibrium path: there is no
  transition (`exercise_11_1_d_steady`);
* e: the delayed tax has the same steady state (`exercise_11_1_e_steady`), but the old steady
  state is no longer an equilibrium path: the Euler equation fails at `t = 9`
  (`exercise_11_1_e_transition`), because `R̄_{10} < 1 + ρ` (`exercise_11_1_e_return`);
* f: the policy of d delivers the constant path, which is optimal among all feasible paths
  (`exercise_11_1_f`), so it is at least as good as e.

**Exercise 11.2** (capital tax versus consumption tax).
* b: steady state `δ + ρ/(1 − τ_k) = f'(k)`, `c = f(k) − δk − g`, `R̄ = 1 + ρ`, and the pre-tax
  net return is `ρ/(1 − τ_k)` (`exercise_11_2_b`);
* c: repealing `τ_k` raises the steady-state capital stock and consumption, leaves `R̄ = 1 + ρ`
  and lowers the pre-tax return to `ρ` (`exercise_11_2_c_capital`, `exercise_11_2_c_cons`,
  `exercise_11_2_c_return`);
* d: the steady-state value is `u(c)/(1 − β)` (`exercise_11_2_d_value`), but from `k̄₀` the new
  steady state cannot be entered at `t = 0`: consumption must first fall below `c̄₁`
  (`exercise_11_2_d_infeasible`), so comparing steady-state utilities ignores the transition.
-/

namespace LS.FiscalPoliciesGrowth

open Filter Topology

/-- The Cobb–Douglas steady state `k̄ = (αz/(ρ + δ))^{1/(1−α)}` (LS, Exercises 11.4–11.14). -/
noncomputable def exCdSteady (z α ρ δ : ℝ) : ℝ := (α * z / (ρ + δ)) ^ (1 / (1 - α))

/-- LS, Exercises 11.4b, 11.5a, 11.6a, 11.7a, 11.14b: for `f(k) = zk^α` with `z > 0`,
`0 < α < 1` and `ρ + δ > 0`, `k̄ = exCdSteady z α ρ δ` is positive and solves
`αzk̄^{α−1} = ρ + δ`. -/
theorem ex_cd_steady {z α ρ δ : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρδ : 0 < ρ + δ) :
    0 < exCdSteady z α ρ δ ∧ α * z * exCdSteady z α ρ δ ^ (α - 1) = ρ + δ := by
  have hs : 0 < α * z / (ρ + δ) := by positivity
  refine ⟨Real.rpow_pos_of_pos hs _, ?_⟩
  unfold exCdSteady
  have hα : (1 : ℝ) - α ≠ 0 := (by linarith : (0 : ℝ) < 1 - α).ne'
  rw [← Real.rpow_mul hs.le, show 1 / (1 - α) * (α - 1) = -1 by field_simp; ring,
    Real.rpow_neg_one]
  field_simp

/-- LS, Exercises 11.4–11.14: every positive solution of `αzk^{α−1} = ρ + δ` is
`exCdSteady z α ρ δ`. -/
theorem ex_cd_steady_unique {z α ρ δ k : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hk : 0 < k) (h : α * z * k ^ (α - 1) = ρ + δ) :
    k = exCdSteady z α ρ δ := by
  have hα : (1 : ℝ) - α ≠ 0 := (by linarith : (0 : ℝ) < 1 - α).ne'
  have hpow : k ^ (α - 1) = (α * z / (ρ + δ))⁻¹ := by
    have : α * z ≠ 0 := by positivity
    rw [inv_div]
    field_simp
    linarith
  unfold exCdSteady
  have hb : α * z / (ρ + δ) = (k ^ (α - 1))⁻¹ := by rw [hpow, inv_inv]
  rw [hb, ← Real.rpow_neg hk.le, ← Real.rpow_mul hk.le,
    show -(α - 1) * (1 / (1 - α)) = 1 by field_simp; ring, Real.rpow_one]

/-- At a steady state, feasibility (11.6.1) gives `c = f(k) − δk − g` (LS, Exercises 11.1–11.18). -/
theorem ex_cons_steady (f : ℝ → ℝ) (δ k g : ℝ) : eqCons f δ k g k = f k - δ * k - g := by
  unfold eqCons
  ring

/-- **Exercise 11.1b** (LS, p. 450): with lump-sum finance (`τ_c = τ_k = 0`), `β = 1/(1 + ρ)`,
`ρ > −1` and `u'(c̄) ≠ 0`, `k` is a steady state iff `ρ + δ = f'(k)`. -/
theorem exercise_11_1_b {ρ δ k g : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : du (eqCons f δ k g k) ≠ 0) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g 0 0 = 0 ↔ ρ + δ = f' k := by
  rw [eq_11_6_6_iff hdu (by norm_num), eq_golden_rule hρ]

/-- **Exercise 11.1c** (LS, p. 450): the timing of lump-sum taxes is irrelevant: two schedules
`τ_h`, `τ'_h` with the same present value give the same household budget set. -/
theorem exercise_11_1_c {q τh τh' inc : ℕ → ℝ} {P S : ℝ} (hP : HasSum (fun t => q t * τh t) P)
    (hP' : HasSum (fun t => q t * τh' t) P) (hinc : Summable fun t => q t * inc t) :
    S ≤ ∑' t, q t * (inc t - τh t) ↔ S ≤ ∑' t, q t * (inc t - τh' t) := by
  rw [doctrine_1_timing hP hP' hinc]

/-- **Exercise 11.1d** (LS, p. 450): at the old steady state (`q_t = βᵗ`, constant `c̄ ≠ 0`)
the constant consumption tax satisfying the government budget (1) is `τ̄_c = g/c̄`. -/
theorem exercise_11_1_d_tax {β τ c g : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : c ≠ 0) :
    ∑' t : ℕ, β ^ t * (τ * c) = ∑' t : ℕ, β ^ t * g ↔ τ = g / c := by
  rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  have h : (1 - β)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  constructor
  · intro h1
    have := mul_left_cancel₀ h h1
    field_simp
    linarith
  · intro h1
    rw [h1, div_mul_cancel₀ g hc]

/-- **Exercise 11.1d** (LS, p. 450): a constant consumption tax `τ̄_c` (`1 + τ̄_c ≠ 0`) imposed
from `t = 0` leaves the old steady state `ρ + δ = f'(k̄₀)` an equilibrium path: the constant
path satisfies `H = 0` at every date, so the new steady state is `k̄₀` and there is no
transition. -/
theorem exercise_11_1_d_steady {ρ δ k g τ : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : du (eqCons f δ k g k) ≠ 0) (hτ : 1 + τ ≠ 0) (hss : ρ + δ = f' k) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g τ g 0 τ = 0 := by
  rw [eq_11_6_6_iff hdu hτ]
  exact (eq_golden_rule hρ).mpr hss

/-- **Exercise 11.1e** (LS, p. 451): the delayed consumption tax has the same steady state as
the lump-sum economy: from `t = 10` on policy is constant, and `H(k, k, k, z, z) = 0` does not
depend on `τ_c`. -/
theorem exercise_11_1_e_steady {ρ δ k g τ : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : du (eqCons f δ k g k) ≠ 0) (hτ : 1 + τ ≠ 0) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g τ g 0 τ = 0 ↔ ρ + δ = f' k := by
  rw [eq_11_6_6_iff hdu hτ, eq_golden_rule hρ]

/-- **Exercise 11.1e** (LS, p. 451): under the delayed tax (`τ_{c9} = 0`, `τ_{c,10} = τ̄ ≠ 0`)
the old steady state is not an equilibrium path: at `t = 9` the constant path gives
`H = u'(c̄)τ̄/(1 + τ̄) ≠ 0`, so the economy has a nontrivial transition. -/
theorem exercise_11_1_e_transition {ρ δ k g τ : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : du (eqCons f δ k g k) ≠ 0) (hτ : 1 + τ ≠ 0) (hτ0 : τ ≠ 0) (hss : ρ + δ = f' k) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g 0 τ ≠ 0 := by
  have hg : 1 / (1 + ρ) * eqGrossCap f' δ 0 k = 1 := ((eq_golden_rule hρ).mpr hss).symm
  have h1 : eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g 0 τ =
      du (eqCons f δ k g k) * τ / (1 + τ) := by
    unfold eqH
    rw [show 1 / (1 + ρ) * (du (eqCons f δ k g k) / (1 + τ)) * eqGrossCap f' δ 0 k =
      du (eqCons f δ k g k) / (1 + τ) * (1 / (1 + ρ) * eqGrossCap f' δ 0 k) by ring, hg]
    field_simp
    ring
  rw [h1]
  exact div_ne_zero (mul_ne_zero hdu hτ0) hτ

/-- **Exercise 11.1e** (LS, p. 451): the rise of `τ_c` at `t = 10` (`0 < τ̄`) lowers
`R̄_{10}` strictly below the untaxed steady-state return `1 + ρ`. -/
theorem exercise_11_1_e_return {ρ δ k τ : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hτ : 0 < τ)
    (hss : ρ + δ = f' k) : eqRbar f' δ 0 τ 0 k < 1 + ρ := by
  have hG : eqGrossCap f' δ 0 k = 1 + ρ := by
    unfold eqGrossCap
    linarith
  rw [← hG]
  exact doctrine_3_rise_lowers (by norm_num) hτ (by rw [hG]; linarith)

/-- **Exercise 11.1f** (LS, p. 451): the constant path `k_t = k̄₀` delivered by policy d is
optimal among all feasible paths from `k̄₀` (with `g` deducted from output), when `u` and `f` are
concave on `[0, ∞)`, `u'(c̄) ≥ 0`, `ρ > 0` and `ρ + δ = f'(k̄₀)`. In particular it is at least as
good as the allocation of policy e. -/
theorem exercise_11_1_f {ρ δ kb g : ℝ} {u f du df : ℝ → ℝ} {k' : ℕ → ℝ} (hρ : 0 < ρ)
    (hu : ConcaveOn ℝ (Set.Ici 0) u) (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hdu : HasDerivAt u (du (eqCons f δ kb g kb)) (eqCons f δ kb g kb))
    (hdf : HasDerivAt f (df kb) kb) (hdu0 : 0 ≤ du (eqCons f δ kb g kb)) (hk : 0 ≤ kb)
    (hc : 0 ≤ eqCons f δ kb g kb) (hss : ρ + δ = df kb)
    (h0 : k' 0 = kb) (hk' : ∀ t, 0 ≤ k' t) (hc' : ∀ t, 0 ≤ eqCons f δ (k' t) g (k' (t + 1)))
    (hs' : Summable fun t => (1 / (1 + ρ)) ^ t * u (eqCons f δ (k' t) g (k' (t + 1)))) :
    ∑' t, (1 / (1 + ρ)) ^ t * u (eqCons f δ (k' t) g (k' (t + 1))) ≤
      ∑' t : ℕ, (1 / (1 + ρ)) ^ t * u (eqCons f δ kb g kb) := by
  have hβ0 : 0 ≤ 1 / (1 + ρ) := by positivity
  have hβ1 : 1 / (1 + ρ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hR : df kb + 1 - δ = 1 + ρ := by linarith
  have key := doctrine_1_planner_optimal (k := fun _ => kb) (g := fun _ => g) (k' := k') hβ0 hu hf
    (fun _ => hdu) (fun _ => hdf) (fun _ => hdu0) (fun _ => by rw [hR]; linarith) (fun _ => hk)
    (fun _ => hc) (fun _ => by rw [hR]; field_simp) ?_ h0 hk' hc' ?_ hs'
  · exact key
  · have ht : Tendsto (fun T : ℕ => (1 / (1 + ρ)) ^ T) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
    have := ht.mul_const (du (eqCons f δ kb g kb) * (df kb + 1 - δ) * kb)
    rw [zero_mul] at this
    refine this.congr (fun T => ?_)
    ring
  · exact (summable_geometric_of_lt_one hβ0 hβ1).mul_right _

/-- **Exercise 11.2b** (LS, p. 452): at a steady state with a constant capital tax `τ_k ≠ 1`,
`β = 1/(1 + ρ)`: `δ + ρ/(1 − τ_k) = f'(k)`, `c = f(k) − δk − g`, `R̄ = 1 + ρ`, and the pre-tax
net return on capital is `f'(k) − δ = ρ/(1 − τ_k)`. -/
theorem exercise_11_2_b {ρ δ τk k g : ℝ} {f f' : ℝ → ℝ} (hρ : -1 < ρ) (hτ : τk ≠ 1)
    (hss : 1 = 1 / (1 + ρ) * eqGrossCap f' δ τk k) :
    δ + ρ / (1 - τk) = f' k ∧ eqCons f δ k g k = f k - δ * k - g ∧
      eqRbar f' δ 0 0 τk k = 1 + ρ ∧ f' k - δ = ρ / (1 - τk) := by
  have h7 := (eq_11_6_7 hρ hτ).mp hss
  exact ⟨h7, ex_cons_steady f δ k g, eq_11_6_10 hρ (by norm_num) hss, by linarith⟩

/-- **Exercise 11.2c** (LS, p. 452): repealing a capital tax `0 < τ_k < 1` raises the
steady-state capital stock (`ρ > 0`, `f'` strictly decreasing). -/
theorem exercise_11_2_c_capital {ρ δ τk k0 k1 : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f')
    (hρ : 0 < ρ) (hτ0 : 0 < τk) (hτ1 : τk < 1) (h0 : δ + ρ / (1 - τk) = f' k0)
    (h1 : ρ + δ = f' k1) : k0 < k1 :=
  doctrine_4_steady_lower hf hρ hτ0 hτ1 (by rw [sub_zero, div_one]; linarith) h0

/-- **Exercise 11.2c** (LS, p. 452): steady-state consumption `f(k) − δk − g` rises with the
capital stock below the golden rule: for `f` concave on `[0, ∞)`, `0 ≤ k₀ < k₁` and
`f'(k₁) > δ`, `c̄(k₀) < c̄(k₁)`. -/
theorem exercise_11_2_c_cons {δ k0 k1 g f1 : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hd : HasDerivAt f f1 k1) (hk0 : 0 ≤ k0) (hlt : k0 < k1) (hδ : δ < f1) :
    eqCons f δ k0 g k0 < eqCons f δ k1 g k1 := by
  have h := DPExtensions.EulerTransversality.concave_tangent hf
    (Set.mem_Ici.mpr (hk0.trans hlt.le)) (Set.mem_Ici.mpr hk0) hd
  rw [ex_cons_steady, ex_cons_steady]
  nlinarith

/-- **Exercise 11.2c** (LS, p. 452): in both steady states `R̄ = 1 + ρ`, while the pre-tax net
return falls from `ρ/(1 − τ_k)` to `ρ` when `0 < τ_k < 1` and `ρ > 0`. -/
theorem exercise_11_2_c_return {ρ τk : ℝ} (hρ : 0 < ρ) (hτ0 : 0 < τk) (hτ1 : τk < 1) :
    ρ < ρ / (1 - τk) := by
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- **Exercise 11.2d** (LS, p. 452): the discounted utility of a constant consumption stream is
`∑ βᵗu(c) = u(c)/(1 − β)`. -/
theorem exercise_11_2_d_value {β uc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' t : ℕ, β ^ t * uc = uc / (1 - β) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  field_simp

/-- **Exercise 11.2d** (LS, p. 452): starting from `k₀ = k̄₀ < k̄₁` with `f` strictly increasing
and `δ < 1`, the new steady state cannot be entered at `t = 0`: choosing `k₁ = k̄₁` leaves
consumption strictly below `c̄₁`. Comparing `u(c̄)/(1 − β)` across steady states ignores this
transition. -/
theorem exercise_11_2_d_infeasible {δ k0 k1 g : ℝ} {f : ℝ → ℝ} (hf : StrictMono f) (hδ : δ < 1)
    (hlt : k0 < k1) : eqCons f δ k0 g k1 < eqCons f δ k1 g k1 := by
  unfold eqCons
  have := hf hlt
  nlinarith

end LS.FiscalPoliciesGrowth
