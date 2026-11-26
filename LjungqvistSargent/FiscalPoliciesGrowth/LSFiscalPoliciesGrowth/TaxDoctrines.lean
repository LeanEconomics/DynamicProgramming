/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.Equilibrium
import EulerTransversality

/-!
# Effects of taxes on equilibrium allocations (LS §11.8, p. 410)

The four doctrines of §11.8 for the inelastic-labour economy of §11.6.

1. **Lump-sum taxes and Ricardian equivalence.** With no distorting taxes the equilibrium Euler
   equation is the planner's Euler equation with `g_t` deducted from output
   (`doctrine_1_euler`); Euler plus transversality are sufficient for the planner's problem, by
   concavity (`doctrine_1_planner_bound`, `doctrine_1_planner_optimal`); and the household's
   budget depends on lump-sum taxes only through their present value (`doctrine_1_timing`).
2. **Constant `τ_c` is not distorting** (`doctrine_2_const_tauc`); with `n = 1`, labour income
   `(1 − τ_n)w_t` is not affected by any household choice, so `τ_n` is lump-sum
   (`doctrine_2_tau_n`).
3. **Variations in `τ_c` distort**: a rise from `t` to `t + 1` lowers `R̄_{t+1}` below the
   untaxed return (`doctrine_3_rise_lowers`), exactly as a capital tax `τ'_k` would
   (`doctrine_3_as_capital_tax`).
4. **Capital taxation distorts**: `r_{t,t+1} = (1 − τ_k)(f' − δ)` differs from `f' − δ`
   (`doctrine_4_rate`), and a positive constant `τ_k` lowers the steady-state capital stock for
   any strictly decreasing `f'` (`doctrine_4_steady_lower`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- **§11.8, doctrine 1** (LS, p. 410): with all distorting taxes zero, the equilibrium Euler
equation (11.6.3) is the planner's Euler equation
`u'(c_t) = βu'(c_{t+1})(f'(k_{t+1}) + 1 − δ)` with `c_t = f(k_t) + (1 − δ)k_t − g_t − k_{t+1}`. -/
theorem doctrine_1_euler {β δ kt kt1 kt2 gt gt1 : ℝ} {f f' du : ℝ → ℝ} :
    eqH β δ f f' du kt kt1 kt2 gt 0 gt1 0 0 = 0 ↔
      du (eqCons f δ kt gt kt1) = β * du (eqCons f δ kt1 gt1 kt2) * (f' kt1 + 1 - δ) := by
  rw [eq_11_6_3 (by norm_num) (by norm_num)]
  unfold eqRbar eqGrossCap
  constructor <;> intro h <;> rw [h] <;> ring

/-- The planner's finite-horizon bound (LS, p. 410): if `u` and `f` are concave on `[0, ∞)`,
`u' ≥ 0`, `f' + 1 − δ ≥ 0` and the planner's Euler equation holds along `k`, then every feasible
`k'` from the same `k₀` with `k'_t ≥ 0` and `c'_t ≥ 0` satisfies
`∑_{t<T} βᵗu(c'_t) ≤ ∑_{t<T} βᵗu(c_t) + β^T u'(c_T)(f'(k_T) + 1 − δ)k_T`. -/
theorem doctrine_1_planner_bound {β δ : ℝ} {u f du df : ℝ → ℝ} {k k' g : ℕ → ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ici 0) u) (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hdu : ∀ t, HasDerivAt u (du (eqCons f δ (k t) (g t) (k (t + 1))))
      (eqCons f δ (k t) (g t) (k (t + 1))))
    (hdf : ∀ t, HasDerivAt f (df (k t)) (k t))
    (hdu0 : ∀ t, 0 ≤ du (eqCons f δ (k t) (g t) (k (t + 1))))
    (hR0 : ∀ t, 0 ≤ df (k t) + 1 - δ)
    (hk : ∀ t, 0 ≤ k t) (hc : ∀ t, 0 ≤ eqCons f δ (k t) (g t) (k (t + 1)))
    (heuler : ∀ t, du (eqCons f δ (k t) (g t) (k (t + 1))) =
      β * du (eqCons f δ (k (t + 1)) (g (t + 1)) (k (t + 2))) * (df (k (t + 1)) + 1 - δ))
    (h0 : k' 0 = k 0) (hk' : ∀ t, 0 ≤ k' t) (hc' : ∀ t, 0 ≤ eqCons f δ (k' t) (g t) (k' (t + 1)))
    (T : ℕ) :
    ∑ t ∈ range T, β ^ t * u (eqCons f δ (k' t) (g t) (k' (t + 1))) ≤
      ∑ t ∈ range T, β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))) +
        β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) * (df (k T) + 1 - δ) * k T := by
  set P : ℕ → ℝ := fun t => β ^ t * du (eqCons f δ (k t) (g t) (k (t + 1))) * (df (k t) + 1 - δ)
  have key : ∀ T, ∑ t ∈ range T, β ^ t * u (eqCons f δ (k' t) (g t) (k' (t + 1))) + P T * k' T ≤
      ∑ t ∈ range T, β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))) + P T * k T := by
    intro T
    induction T with
    | zero => simp [h0]
    | succ T ih =>
      rw [sum_range_succ, sum_range_succ]
      have h1 := DPExtensions.EulerTransversality.concave_tangent hu (Set.mem_Ici.mpr (hc T))
        (Set.mem_Ici.mpr (hc' T)) (hdu T)
      have h2 := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.mpr (hk T))
        (Set.mem_Ici.mpr (hk' T)) (hdf T)
      have hb : 0 ≤ β ^ T := pow_nonneg hβ T
      have hmu : 0 ≤ β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) := mul_nonneg hb (hdu0 T)
      -- one-period inequality
      have hstep : β ^ T * u (eqCons f δ (k' T) (g T) (k' (T + 1))) ≤
          β ^ T * u (eqCons f δ (k T) (g T) (k (T + 1))) +
            β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) *
              ((df (k T) + 1 - δ) * (k' T - k T) - (k' (T + 1) - k (T + 1))) := by
        have hc_diff : eqCons f δ (k' T) (g T) (k' (T + 1)) - eqCons f δ (k T) (g T) (k (T + 1))
            ≤ (df (k T) + 1 - δ) * (k' T - k T) - (k' (T + 1) - k (T + 1)) := by
          unfold eqCons
          nlinarith
        have := mul_le_mul_of_nonneg_left h1 hb
        have h3 := mul_le_mul_of_nonneg_left hc_diff hmu
        nlinarith
      have hlink : β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) = P (T + 1) := by
        simp only [P]
        rw [heuler T, pow_succ]
        ring
      rw [← hlink]
      simp only [P] at ih
      nlinarith [hstep, ih]
  have hT := key T
  have hnn : 0 ≤ P T * k' T := mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hβ T)
    (hdu0 T)) (hR0 T)) (hk' T)
  simp only [P] at hT hnn ⊢
  linarith

/-- **§11.8, doctrine 1** (LS, p. 410): with the transversality condition
`β^T u'(c_T)(f'(k_T) + 1 − δ)k_T → 0`, a path satisfying the planner's Euler equation attains at
least the lifetime utility of every feasible path, when both are summable. -/
theorem doctrine_1_planner_optimal {β δ : ℝ} {u f du df : ℝ → ℝ} {k k' g : ℕ → ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ici 0) u) (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hdu : ∀ t, HasDerivAt u (du (eqCons f δ (k t) (g t) (k (t + 1))))
      (eqCons f δ (k t) (g t) (k (t + 1))))
    (hdf : ∀ t, HasDerivAt f (df (k t)) (k t))
    (hdu0 : ∀ t, 0 ≤ du (eqCons f δ (k t) (g t) (k (t + 1))))
    (hR0 : ∀ t, 0 ≤ df (k t) + 1 - δ)
    (hk : ∀ t, 0 ≤ k t) (hc : ∀ t, 0 ≤ eqCons f δ (k t) (g t) (k (t + 1)))
    (heuler : ∀ t, du (eqCons f δ (k t) (g t) (k (t + 1))) =
      β * du (eqCons f δ (k (t + 1)) (g (t + 1)) (k (t + 2))) * (df (k (t + 1)) + 1 - δ))
    (htvc : Tendsto (fun T => β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) *
      (df (k T) + 1 - δ) * k T) atTop (𝓝 0))
    (h0 : k' 0 = k 0) (hk' : ∀ t, 0 ≤ k' t) (hc' : ∀ t, 0 ≤ eqCons f δ (k' t) (g t) (k' (t + 1)))
    (hs : Summable fun t => β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))))
    (hs' : Summable fun t => β ^ t * u (eqCons f δ (k' t) (g t) (k' (t + 1)))) :
    ∑' t, β ^ t * u (eqCons f δ (k' t) (g t) (k' (t + 1))) ≤
      ∑' t, β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))) := by
  have hb := doctrine_1_planner_bound hβ hu hf hdu hdf hdu0 hR0 hk hc heuler h0 hk' hc'
  have hlim : Tendsto (fun T => ∑ t ∈ range T, β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))) +
      β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) * (df (k T) + 1 - δ) * k T) atTop
      (𝓝 (∑' t, β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))) + 0)) :=
    hs.hasSum.tendsto_sum_nat.add htvc
  rw [add_zero] at hlim
  exact le_of_tendsto_of_tendsto' hs'.hasSum.tendsto_sum_nat hlim hb

/-- **§11.8, doctrine 1** (LS, p. 410): only the present value `∑ q_tτ_{ht}` of lump-sum taxes
enters the household budget, so two lump-sum schedules with the same present value give the same
budget for every plan. -/
theorem doctrine_1_timing {q τh τh' inc : ℕ → ℝ} {P : ℝ} (hP : HasSum (fun t => q t * τh t) P)
    (hP' : HasSum (fun t => q t * τh' t) P) (hinc : Summable fun t => q t * inc t) :
    ∑' t, q t * (inc t - τh t) = ∑' t, q t * (inc t - τh' t) := by
  simp only [mul_sub]
  rw [hinc.tsum_sub hP.summable, hinc.tsum_sub hP'.summable, hP.tsum_eq, hP'.tsum_eq]

/-- **§11.8, doctrine 2** (LS, p. 410): a constant consumption tax `τ_c` (with `1 + τ_c ≠ 0`)
leaves `R̄` and hence the Euler equation (11.6.3) unchanged. -/
theorem doctrine_2_const_tauc {δ τc τk k : ℝ} {f' : ℝ → ℝ} (hτ : 1 + τc ≠ 0) :
    eqRbar f' δ τc τc τk k = eqRbar f' δ 0 0 τk k := by
  unfold eqRbar
  rw [div_self hτ]
  norm_num

/-- **§11.8, doctrine 2** (LS, p. 410): with inelastic labour (`n_t = 1`), the after-tax labour
income `(1 − τ_{nt})w_t n_t` does not depend on any household choice, so `τ_n` acts as a
lump-sum tax: changing `τ_n` changes the budget by a constant independent of the plan. -/
theorem doctrine_2_tau_n {q τn τn' w : ℕ → ℝ} (hs : Summable fun t => q t * (1 - τn t) * w t * 1)
    (hs' : Summable fun t => q t * (1 - τn' t) * w t * 1) (spend : ℝ) :
    spend - ∑' t, q t * (1 - τn' t) * w t * 1 =
      spend - ∑' t, q t * (1 - τn t) * w t * 1 +
        (∑' t, q t * (1 - τn t) * w t * 1 - ∑' t, q t * (1 - τn' t) * w t * 1) := by
  have := hs.tsum_sub hs'
  ring

/-- **§11.8, doctrine 3** (LS, p. 410): if `τ_c` rises from `t` to `t + 1`
(`τ_{c,t+1} > τ_{ct} > −1`) and the untaxed gross return is positive, then `R̄_{t+1}` is strictly
below it. -/
theorem doctrine_3_rise_lowers {δ τct τct1 τk k : ℝ} {f' : ℝ → ℝ} (h0 : 0 < 1 + τct)
    (hrise : τct < τct1) (hG : 0 < eqGrossCap f' δ τk k) :
    eqRbar f' δ τct τct1 τk k < eqGrossCap f' δ τk k := by
  unfold eqRbar
  have h1 : 0 < 1 + τct1 := by linarith
  have : (1 + τct) / (1 + τct1) < 1 := (div_lt_one h1).mpr (by linarith)
  nlinarith

/-- **§11.8, doctrine 3** (LS, p. 410 and p. 416): a change in `τ_c` acts like a capital tax: when
`f'(k) ≠ δ`, `R̄_{t+1}` equals the gross return under the capital tax
`τ'_k = 1 − ((1 + τ_{ct})/(1 + τ_{c,t+1})·[(1 − τ_k)(f'(k) − δ) + 1] − 1)/(f'(k) − δ)`. -/
theorem doctrine_3_as_capital_tax {δ τct τct1 τk k : ℝ} {f' : ℝ → ℝ} (hf : f' k ≠ δ) :
    eqRbar f' δ τct τct1 τk k = eqGrossCap f' δ
      (1 - (eqRbar f' δ τct τct1 τk k - 1) / (f' k - δ)) k := by
  have h : f' k - δ ≠ 0 := sub_ne_zero.mpr hf
  unfold eqGrossCap
  field_simp
  ring

/-- **§11.8, doctrine 4** (LS, p. 410): by (11.6.8g) a capital tax `τ_k ≠ 0` drives a wedge
between the after-tax net return `(1 − τ_k)(f'(k) − δ)` and the net marginal product
`f'(k) − δ ≠ 0`. -/
theorem doctrine_4_rate {δ τk k : ℝ} {f' : ℝ → ℝ} (hτ : τk ≠ 0) (hf : f' k ≠ δ) :
    (1 - τk) * (f' k - δ) ≠ f' k - δ := by
  intro h
  have : τk * (f' k - δ) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hτ h1
  · exact hf (by linarith)

/-- **§11.8, doctrine 4** (LS, p. 410, with (11.6.7)): for strictly decreasing `f'`, `ρ > 0` and
`0 < τ_k < 1`, the steady state with the tax is strictly below the untaxed one. -/
theorem doctrine_4_steady_lower {ρ δ τk k0 kτ : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f') (hρ : 0 < ρ)
    (hτ0 : 0 < τk) (hτ1 : τk < 1) (h0 : δ + ρ / (1 - 0) = f' k0)
    (hτ : δ + ρ / (1 - τk) = f' kτ) : kτ < k0 := by
  have h1 : 0 < 1 - τk := by linarith
  have : ρ < ρ / (1 - τk) := by
    rw [lt_div_iff₀ h1]
    nlinarith
  have hlt : f' k0 < f' kτ := by
    rw [← h0, ← hτ, sub_zero, div_one]
    linarith
  exact (StrictAnti.lt_iff_gt hf).mp hlt

end LS.FiscalPoliciesGrowth
