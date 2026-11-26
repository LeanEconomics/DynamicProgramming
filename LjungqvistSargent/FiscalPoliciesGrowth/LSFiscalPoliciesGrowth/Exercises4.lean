/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.Exercises3
import LSFiscalPoliciesGrowth.Lambda2

/-!
# Exercises 11.7–11.8: a rise in `τ_k`, and trade and growth II (LS, pp. 458–461)

**Exercise 11.7** (CRRA, `f(k) = zk^α`, lump-sum taxes adjust).
* a: `k̄ = exCdSteady z α ρ δ`, `c̄ = zk̄^α − δk̄ − ḡ`, `R̄ = 1 + ρ` (`exercise_11_7_a`);
* b: the new steady state is `k̄_τ = exCdSteady z α (ρ/(1 − τ_k)) δ < k̄`
  (`exercise_11_7_b_steady`); while `k_{t+1} > k̄_τ`, `R̄_{t+1} < 1 + ρ`
  (`exercise_11_7_b_return`) and consumption falls (`exercise_11_7_b_cons`);
* c: in the linear approximation `k_t − k̄_τ = λ₂ᵗ(k₀ − k̄_τ)`, and `λ₂` increases with `γ`, so a
  higher `γ` gives a slower approach (`exercise_11_7_c`);
* d: an increase announced for `t = 10` has the same steady state (`exercise_11_7_b_steady`),
  and the old steady state is abandoned before `t = 10`: the Euler equation fails at `t = 9`
  for the constant path (`exercise_11_7_d_anticipation`).

**Exercise 11.8** (`k₀ > k̄`).
* Part I: above the steady state `R̄_{t+1} < 1 + ρ` (`exercise_11_8_d`) and consumption falls
  (`exercise_11_7_b_cons`); `k̄` and the steady-state `R̄` are as in Exercise 11.6.
* e: with `c_t + βA_{t+1} = A_t`, the budget gives `∑_{t<T} βᵗc_t = A₀ − β^T A_T`
  (`exercise_11_8_e_budget`), the plan `c_t = (1 − β)A₀`, `A_t = A₀` is feasible
  (`exercise_11_8_e_plan`) and optimal under no-Ponzi (`exercise_11_8_e_optimal`);
* g: keeping `k̄` in the technology and selling the rest is feasible with
  `c = (1 − β)(k⁰ − k̄) + f(k̄) − δk̄` (`exercise_11_8_g_plan`); `k̄` maximises
  `f(k) − (ρ + δ)k` (`exercise_11_8_g_kbar`); this beats shutting down
  (`exercise_11_8_g_beats_shutdown`); and the hint: `aε < zε^α` for all small `ε > 0`, for any
  `a > 0` (`exercise_11_8_g_hint`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- **Exercise 11.7a** (LS, p. 459): with `f(k) = zk^α`, lump-sum finance and `ρ > −1`,
`ρ + δ > 0`, the steady state `k̄ = exCdSteady z α ρ δ` satisfies `1 = β(f'(k̄) + 1 − δ)`,
`c̄ = zk̄^α − δk̄ − ḡ` and `R̄ = 1 − δ + f'(k̄) = 1 + ρ`. -/
theorem exercise_11_7_a {z α ρ δ g : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : -1 < ρ) (hρδ : 0 < ρ + δ) :
    1 = 1 / (1 + ρ) * eqGrossCap (fun x => α * z * x ^ (α - 1)) δ 0 (exCdSteady z α ρ δ) ∧
      eqCons (fun x => z * x ^ α) δ (exCdSteady z α ρ δ) g (exCdSteady z α ρ δ) =
        z * exCdSteady z α ρ δ ^ α - δ * exCdSteady z α ρ δ - g ∧
      1 - δ + α * z * exCdSteady z α ρ δ ^ (α - 1) = 1 + ρ := by
  obtain ⟨_, e⟩ := ex_cd_steady hz hα0 hα1 hρδ
  refine ⟨(eq_golden_rule hρ).mpr e.symm, ex_cons_steady _ _ _ _, by linarith⟩

/-- **Exercise 11.7b** (LS, p. 459): with `0 < τ_k < 1` and `ρ > 0`, `δ ≥ 0`, the new steady
state `k̄_τ = exCdSteady z α (ρ/(1 − τ_k)) δ` satisfies `δ + ρ/(1 − τ_k) = f'(k̄_τ)` and lies
strictly below `k̄ = exCdSteady z α ρ δ`. -/
theorem exercise_11_7_b_steady {z α ρ δ τk : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hτ0 : 0 < τk) (hτ1 : τk < 1) :
    δ + ρ / (1 - τk) = α * z * exCdSteady z α (ρ / (1 - τk)) δ ^ (α - 1) ∧
      exCdSteady z α (ρ / (1 - τk)) δ < exCdSteady z α ρ δ := by
  have hlt : ρ < ρ / (1 - τk) := exercise_11_2_c_return hρ hτ0 hτ1
  obtain ⟨h1, e1⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < ρ / (1 - τk) + δ)
  obtain ⟨h2, e2⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < ρ + δ)
  refine ⟨by linarith, ?_⟩
  have hm := ex_cd_marginal_strictAntiOn hz hα0 hα1
  refine (hm.lt_iff_gt (Set.mem_Ioi.mpr h2) (Set.mem_Ioi.mpr h1)).mp ?_
  linarith

/-- **Exercise 11.7b** (LS, p. 459): with `f'` strictly decreasing on `(0, ∞)`, `τ_k < 1` and
the new steady state `δ + ρ/(1 − τ_k) = f'(k̄_τ)`, every `k_{t+1} > k̄_τ > 0` gives
`R̄_{t+1} = (1 − τ_k)(f'(k_{t+1}) − δ) + 1 < 1 + ρ`. -/
theorem exercise_11_7_b_return {ρ δ τk k kb : ℝ} {f' : ℝ → ℝ} (hf : StrictAntiOn f' (Set.Ioi 0))
    (hτ : τk < 1) (hss : δ + ρ / (1 - τk) = f' kb) (hkb : 0 < kb) (hlt : kb < k) :
    eqGrossCap f' δ τk k < 1 + ρ := by
  have h1 : 0 < 1 - τk := by linarith
  have hd := hf hkb (hkb.trans hlt) hlt
  unfold eqGrossCap
  have : (1 - τk) * (f' k - δ) < (1 - τk) * (ρ / (1 - τk)) :=
    mul_lt_mul_of_pos_left (by linarith) h1
  rw [mul_div_cancel₀ ρ h1.ne'] at this
  linarith

/-- **Exercise 11.7b** (LS, p. 459), and Exercise 11.8b: with CRRA marginal utility `c^{−γ}`,
`γ > 0`, the Euler equation `c_t^{−γ} = βc_{t+1}^{−γ}R̄_{t+1}` with `βR̄_{t+1} < 1` implies
`c_{t+1} < c_t`. -/
theorem exercise_11_7_b_cons {β γ ct ct1 Rb : ℝ} (hγ : 0 < γ) (hc : 0 < ct)
    (heu : ct ^ (-γ) = β * ct1 ^ (-γ) * Rb) (hR : β * Rb < 1) : ct1 < ct := by
  refine lt_of_not_ge fun hle => ?_
  have h1 := Real.rpow_le_rpow_of_nonpos hc hle (by linarith : -γ ≤ 0)
  have h3 : 0 < ct1 ^ (-γ) := Real.rpow_pos_of_pos (hc.trans_le hle) _
  have h4 : β * Rb * ct1 ^ (-γ) < 1 * ct1 ^ (-γ) := mul_lt_mul_of_pos_right hR h3
  have h5 : ct ^ (-γ) = β * Rb * ct1 ^ (-γ) := by rw [heu]; ring
  linarith

/-- **Exercise 11.7c** (LS, p. 459; via (11.10.16)): along the linear approximation
`k_t − k̄ = λ₂(γ)ᵗ(k₀ − k̄)`, for `0 < γ < γ'`, `t ≥ 1` and `k₀ ≠ k̄`, the deviation is strictly
smaller under `γ`: a higher curvature `γ` slows the approach to the steady state. -/
theorem exercise_11_7_c {β K γ γ' k0 kb : ℝ} {t : ℕ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ)
    (hγγ : γ < γ') (ht : t ≠ 0) (hk : k0 ≠ kb) :
    |lam2 β K γ ^ t * (k0 - kb)| < |lam2 β K γ' ^ t * (k0 - kb)| := by
  have hl := lam2_strictMonoOn hβ hK (Set.mem_Ioi.mpr hγ) (Set.mem_Ioi.mpr (hγ.trans hγγ)) hγγ
  have hp := pow_lt_pow_left₀ hl (lam2_pos hβ hK hγ).le ht
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos (lam2_pos hβ hK hγ) t),
    abs_of_pos (pow_pos (lam2_pos hβ hK (hγ.trans hγγ)) t)]
  exact mul_lt_mul_of_pos_right hp (abs_pos.mpr (sub_ne_zero.mpr hk))

/-- **Exercise 11.7d** (LS, p. 459): when `τ_k > 0` is announced at `t = 0` to start at
`t = 10`, the constant path at the old steady state (`ρ + δ = f'(k̄)`, `u'(c̄) ≠ 0`, `ρ ≠ 0`)
violates the Euler equation (11.6.2) at `t = 9`: the economy responds before the tax arrives. -/
theorem exercise_11_7_d_anticipation {ρ δ k g τ : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hρ0 : ρ ≠ 0) (hτ : τ ≠ 0) (hdu : du (eqCons f δ k g k) ≠ 0) (hss : ρ + δ = f' k) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g τ 0 ≠ 0 := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have e : eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g τ 0 =
      du (eqCons f δ k g k) * (τ * ρ / (1 + ρ)) := by
    unfold eqH eqGrossCap
    rw [show f' k - δ = ρ by linarith]
    field_simp
    ring
  rw [e]
  exact mul_ne_zero hdu (div_ne_zero (mul_ne_zero hτ hρ0) h1)

/-- **Exercise 11.8d** (LS, p. 460): with `f'` strictly decreasing on `(0, ∞)` and
`ρ + δ = f'(k̄)`, `k_{t+1} > k̄ > 0` gives `R̄_{t+1} = 1 − δ + f'(k_{t+1}) < 1 + ρ`. -/
theorem exercise_11_8_d {ρ δ k kb : ℝ} {f' : ℝ → ℝ} (hf : StrictAntiOn f' (Set.Ioi 0))
    (hss : ρ + δ = f' kb) (hkb : 0 < kb) (hlt : kb < k) : 1 - δ + f' k < 1 + ρ := by
  have := hf hkb (hkb.trans hlt) hlt
  linarith

/-- **Exercise 11.8e** (LS, p. 461): the period budget `c_t + βA_{t+1} = A_t` gives
`∑_{t<T} βᵗc_t = A₀ − β^T A_T`. -/
theorem exercise_11_8_e_budget {β : ℝ} {c A : ℕ → ℝ} (hb : ∀ t, c t + β * A (t + 1) = A t)
    (T : ℕ) : ∑ t ∈ range T, β ^ t * c t = A 0 - β ^ T * A T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih, pow_succ]
    have := hb T
    linear_combination β ^ T * this

/-- **Exercise 11.8e** (LS, p. 461): `c_t = (1 − β)A₀`, `A_t = A₀` satisfies
`c_t + βA_{t+1} = A_t`. -/
theorem exercise_11_8_e_plan (β A0 : ℝ) (t : ℕ) :
    (fun _ : ℕ => (1 - β) * A0) t + β * (fun _ : ℕ => A0) (t + 1) = (fun _ : ℕ => A0) t := by
  ring

/-- **Exercise 11.8e** (LS, p. 461): the constant plan `c̄ = (1 − β)A₀` is optimal. If `u` is
concave on `[0, ∞)` and differentiable at `c̄`, `0 ≤ β < 1`, `A₀ ≥ 0`, and a plan `c_t ≥ 0`
satisfies the
budget with `β^T A_T → 0` (and summable discounted consumption and utility), then
`∑ βᵗu(c_t) ≤ ∑ βᵗu(c̄)`. -/
theorem exercise_11_8_e_optimal {β du0 : ℝ} {u : ℝ → ℝ} {c A : ℕ → ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hu : ConcaveOn ℝ (Set.Ici 0) u) (hA0 : 0 ≤ A 0)
    (hdu : HasDerivAt u du0 ((1 - β) * A 0))
    (hb : ∀ t, c t + β * A (t + 1) = A t) (hnp : Tendsto (fun T => β ^ T * A T) atTop (𝓝 0))
    (hc : ∀ t, 0 ≤ c t) (hs : Summable fun t => β ^ t * c t)
    (hsu : Summable fun t => β ^ t * u (c t)) :
    ∑' t, β ^ t * u (c t) ≤ ∑' t : ℕ, β ^ t * u ((1 - β) * A 0) := by
  set cb : ℝ := (1 - β) * A 0
  have hcb : 0 ≤ cb := mul_nonneg (by linarith) hA0
  -- present value of consumption equals `A₀`
  have hpv : ∑' t, β ^ t * c t = A 0 := by
    have h1 := hs.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun T => ∑ t ∈ range T, β ^ t * c t) atTop (𝓝 (A 0 - 0)) := by
      have := hnp.const_sub (A 0)
      exact this.congr (fun T => (exercise_11_8_e_budget hb T).symm)
    rw [sub_zero] at h2
    exact tendsto_nhds_unique h1 h2
  have hg : Summable fun t : ℕ => β ^ t := summable_geometric_of_lt_one hβ0 hβ1
  have htan : ∀ t, β ^ t * u (c t) ≤ β ^ t * u cb + du0 * (β ^ t * c t) - du0 * (β ^ t * cb) := by
    intro t
    have := DPExtensions.EulerTransversality.concave_tangent hu (Set.mem_Ici.mpr hcb)
      (Set.mem_Ici.mpr (hc t)) hdu
    have hbt : 0 ≤ β ^ t := pow_nonneg hβ0 t
    nlinarith [mul_le_mul_of_nonneg_left this hbt]
  have hsum : Summable fun t => β ^ t * u cb + du0 * (β ^ t * c t) - du0 * (β ^ t * cb) :=
    ((hg.mul_right _).add (hs.mul_left du0)).sub ((hg.mul_right cb).mul_left du0)
  have h1 := hsu.tsum_le_tsum htan hsum
  rw [(hg.mul_right _).add (hs.mul_left du0) |>.tsum_sub ((hg.mul_right cb).mul_left du0),
    (hg.mul_right _).tsum_add (hs.mul_left du0), tsum_mul_left, tsum_mul_left, hpv] at h1
  have hcs : ∑' t : ℕ, β ^ t * cb = A 0 := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
    have : 1 - β ≠ 0 := by linarith
    rw [show cb = (1 - β) * A 0 from rfl]
    field_simp
  rw [hcs] at h1
  linarith

/-- **Exercise 11.8g** (LS, p. 461): keeping `k_t = k̄` and selling `k⁰ − k̄`
(`A₀ = k⁰ − k̄`, `A_t = A₀`) satisfies `c_t + k_{t+1} + βA_{t+1} = A_t + f(k_t) + (1 − δ)k_t`
with `c = (1 − β)(k⁰ − k̄) + f(k̄) − δk̄`. -/
theorem exercise_11_8_g_plan (β δ kb k0 : ℝ) (f : ℝ → ℝ) :
    ((1 - β) * (k0 - kb) + f kb - δ * kb) + kb + β * (k0 - kb) =
      (k0 - kb) + f kb + (1 - δ) * kb := by
  ring

/-- **Exercise 11.8g** (LS, p. 461): with `f` concave on `[0, ∞)` and `f'(k̄) = ρ + δ`,
`k̄ ≥ 0` maximises the net income `f(k) − (ρ + δ)k` of operating the technology over
`k ≥ 0`. -/
theorem exercise_11_8_g_kbar {ρ δ kb k : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hd : HasDerivAt f (ρ + δ) kb) (hkb : 0 ≤ kb) (hk : 0 ≤ k) :
    f k - (ρ + δ) * k ≤ f kb - (ρ + δ) * kb := by
  have := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.mpr hkb)
    (Set.mem_Ici.mpr hk) hd
  linarith

/-- **Exercise 11.8g(ii)** (LS, p. 461): it is optimal not to shut down. With `f` concave on
`[0, ∞)`, `f(0) ≥ 0`, `f'(k̄) = ρ + δ`, `k̄ > 0`, `ρ > 0` and `β = 1/(1 + ρ)`, consumption with
`k̄` kept, `(1 − β)(k⁰ − k̄) + f(k̄) − δk̄`, strictly exceeds `(1 − β)k⁰` from selling
everything. -/
theorem exercise_11_8_g_beats_shutdown {ρ δ kb k0 : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hd : HasDerivAt f (ρ + δ) kb) (hf0 : 0 ≤ f 0)
    (hkb : 0 < kb) (hρ : 0 < ρ) :
    (1 - 1 / (1 + ρ)) * k0 < (1 - 1 / (1 + ρ)) * (k0 - kb) + f kb - δ * kb := by
  have h0 := exercise_11_8_g_kbar hf hd hkb.le le_rfl
  have hβ : 1 - 1 / (1 + ρ) < ρ := by
    rw [one_sub_div (by linarith), div_lt_iff₀ (by linarith)]
    nlinarith
  have : (1 - 1 / (1 + ρ)) * kb < ρ * kb := mul_lt_mul_of_pos_right hβ hkb
  simp only [mul_zero, sub_zero] at h0
  nlinarith

/-- **Exercise 11.8g(ii)**, the hint (LS, p. 461): for `a > 0`, `z > 0` and `α < 1` there is
`ε₀ > 0` with `aε < zε^α` for every `0 < ε < ε₀`. (The per-period cost of `ε` units of capital is
`(ρ + δ)ε`, not `ρε`; the claim holds for every `a > 0`.) -/
theorem exercise_11_8_g_hint {a z α : ℝ} (ha : 0 < a) (hz : 0 < z) (hα1 : α < 1) :
    ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 → a * ε < z * ε ^ α := by
  have hα : α - 1 ≠ 0 := (by linarith : α - 1 < 0).ne
  refine ⟨(a / z) ^ (1 / (α - 1)), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro ε hε hlt
  have h1 := Real.rpow_lt_rpow_of_neg hε hlt (by linarith : α - 1 < 0)
  rw [← Real.rpow_mul (by positivity), show 1 / (α - 1) * (α - 1) = 1 by field_simp,
    Real.rpow_one] at h1
  have h2 : ε ^ α = ε ^ (α - 1) * ε := by
    rw [← Real.rpow_add_one hε.ne', sub_add_cancel]
  rw [h2, div_lt_iff₀ hz] at *
  nlinarith

end LS.FiscalPoliciesGrowth
