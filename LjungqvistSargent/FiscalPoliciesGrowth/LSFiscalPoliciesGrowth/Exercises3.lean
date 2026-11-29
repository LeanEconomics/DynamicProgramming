/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.Exercises2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Exercises 11.5–11.6: the golden rule, a jump in `g`, and trade and growth (LS, pp. 456–458)

Two tools: net output `f(k) − ak` is strictly increasing on `[lo, hi]` when `f' > a` on
`(lo, hi)` (`ex_net_strictMonoOn`), and for `f(k) = zk^α` the marginal product `αzk^{α−1}` is
strictly decreasing on `(0, ∞)` (`ex_cd_marginal_strictAntiOn`).

**Exercise 11.5** (`u = log`, `f(k) = zk^α`, lump-sum taxes).
* a: the steady state is `exCdSteady z α ρ δ` (`exercise_11_4_b` with `A = z`);
* b: the golden rule `k̃ = exCdSteady z α 0 δ` exceeds `k̄` because `ρ > 0`
  (`exercise_11_5_b_capital`), and `c̃ > c̄` (`exercise_11_5_b_cons`): impatience makes the
  planner stop accumulating before net output is maximal;
* c: when `g` jumps to `c̄/2`, `k_t = k̄` for all `t`, `c_t = c̄/2` and `R̄ = 1 + ρ`
  (`exercise_11_5_c`; optimality from `exercise_11_1_f`).

**Exercise 11.6** (CRRA, `f(k) = zk^α`).
* Part I: `k̄ = exCdSteady z α ρ δ`; the steady-state `R̄ = 1 + ρ` (`exercise_11_6_c`); below the
  steady state `R̄_{t+1} > 1 + ρ` (`exercise_11_6_d`) and consumption rises
  (`exercise_11_6_b_cons`).
* Part II (small open economy, `R = β⁻¹`): the bond and capital Euler equations force
  `f'(k_{t+1}) = ρ + δ`, so `k` jumps to `k̄` (`exercise_11_6_open_capital`) and consumption is
  constant (`exercise_11_6_open_cons`); the plan `k_t = k̄`, `B_t = k̄ − k⁰`,
  `c = f(k̄) − δk̄ − ρ(k̄ − k⁰)` is feasible (`exercise_11_6_open_plan`); and welfare is at least as
  high as under any closed-economy plan (`exercise_11_6_welfare`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- Net output `f(k) − ak` is strictly increasing on `[lo, hi]` (`0 < lo`) when `f` has
derivative `f'` on `(0, ∞)` and `f' > a` on `(lo, hi)` (LS, Exercises 11.2, 11.5, 11.13). -/
theorem ex_net_strictMonoOn {f f' : ℝ → ℝ} {a lo hi : ℝ} (hlo : 0 < lo)
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Set.Ioo lo hi, a < f' x) :
    StrictMonoOn (fun x => f x - a * x) (Set.Icc lo hi) := by
  have hd' : ∀ x, 0 < x → HasDerivAt (fun x => f x - a * x) (f' x - a) x := fun x hx =>
    ((hd x hx).sub ((hasDerivAt_id' x).const_mul a)).congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Icc lo hi) ?_ ?_
  · intro x hx
    exact (hd' x (hlo.trans_le hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd' x (hlo.trans hx.1)).deriv]
    linarith [hpos x hx]

/-- For `f(k) = zk^α` (`z > 0`, `0 < α < 1`) the marginal product `αzk^{α−1}` is strictly
decreasing on `(0, ∞)` (LS, Exercises 11.4–11.14). -/
theorem ex_cd_marginal_strictAntiOn {z α : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (fun x => α * z * x ^ (α - 1)) (Set.Ioi 0) := by
  intro a ha b _ hab
  have := Real.rpow_lt_rpow_of_neg ha hab (by linarith : α - 1 < 0)
  exact mul_lt_mul_of_pos_left this (by positivity)

/-- `f(k) = zk^α` has derivative `αzk^{α−1}` at every `k > 0`. -/
theorem ex_cd_hasDerivAt {z α x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => z * x ^ α) (α * z * x ^ (α - 1)) x :=
  ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul z).congr_deriv (by ring)

/-- **Exercise 11.5b** (LS, p. 456): the golden-rule capital stock `k̃ = exCdSteady z α 0 δ`
(`αzk̃^{α−1} = δ`) strictly exceeds the steady state `k̄ = exCdSteady z α ρ δ` when `ρ > 0`. -/
theorem exercise_11_5_b_capital {z α ρ δ : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : 0 < ρ) (hδ : 0 < δ) : exCdSteady z α ρ δ < exCdSteady z α 0 δ := by
  obtain ⟨h1, e1⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < ρ + δ)
  obtain ⟨h2, e2⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < 0 + δ)
  refine lt_of_not_ge fun hle => ?_
  have := Real.rpow_le_rpow_of_nonpos h2 hle (by linarith : α - 1 ≤ 0)
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ α * z)
  linarith

/-- **Exercise 11.5b** (LS, p. 456): golden-rule consumption exceeds steady-state consumption,
`c̄ = f(k̄) − δk̄ < c̃ = f(k̃) − δk̃`, for `f(k) = zk^α` and `ρ > 0`. -/
theorem exercise_11_5_b_cons {z α ρ δ : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    z * exCdSteady z α ρ δ ^ α - δ * exCdSteady z α ρ δ <
      z * exCdSteady z α 0 δ ^ α - δ * exCdSteady z α 0 δ := by
  obtain ⟨h1, _⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < ρ + δ)
  obtain ⟨h2, e2⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < 0 + δ)
  have hlt := exercise_11_5_b_capital hz hα0 hα1 hρ hδ
  have hm := ex_net_strictMonoOn (f := fun x => z * x ^ α) (a := δ) h1
    (fun x hx => ex_cd_hasDerivAt hx) (fun x hx => by
      have := ex_cd_marginal_strictAntiOn hz hα0 hα1 (h1.trans hx.1) h2 hx.2
      simp only at this
      linarith)
  exact hm ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

/-- **Exercise 11.5c** (LS, p. 456): with `u = log` and lump-sum finance, when `g` jumps to
`g = c̄/2` (`c̄ = f(k̄) − δk̄ > 0`) the constant path `k_t = k̄` solves the Euler equation, with
`c_t = c̄/2 > 0` and `R̄_{t+1} = 1 + ρ`. -/
theorem exercise_11_5_c {ρ δ k : ℝ} {f f' : ℝ → ℝ} (hρ : -1 < ρ) (hss : ρ + δ = f' k)
    (hc : 0 < f k - δ * k) :
    eqH (1 / (1 + ρ)) δ f f' (fun c => 1 / c) k k k ((f k - δ * k) / 2) 0
        ((f k - δ * k) / 2) 0 0 = 0 ∧
      eqCons f δ k ((f k - δ * k) / 2) k = (f k - δ * k) / 2 ∧
      eqRbar f' δ 0 0 0 k = 1 + ρ := by
  have hcons : eqCons f δ k ((f k - δ * k) / 2) k = (f k - δ * k) / 2 := by
    rw [ex_cons_steady]
    ring
  have hdu : (fun c : ℝ => 1 / c) (eqCons f δ k ((f k - δ * k) / 2) k) ≠ 0 := by
    simp only [hcons]
    positivity
  obtain ⟨h1, _, h3⟩ := exercise_11_4_c_path hρ hdu hss (by linarith)
  exact ⟨h1, hcons, h3⟩

/-- **Exercise 11.6c** (LS, p. 457): at the closed-economy steady state `ρ + δ = f'(k̄)`,
`R̄ = 1 − δ + f'(k̄) = 1 + ρ`. -/
theorem exercise_11_6_c {ρ δ k : ℝ} {f' : ℝ → ℝ} (hss : ρ + δ = f' k) :
    1 - δ + f' k = 1 + ρ := by
  linarith

/-- **Exercise 11.6d** (LS, p. 457): with `f'` strictly decreasing on `(0, ∞)`, if
`0 < k_{t+1} < k̄` then `R̄_{t+1} = 1 − δ + f'(k_{t+1})` exceeds its steady-state value `1 + ρ`.
-/
theorem exercise_11_6_d {ρ δ k kb : ℝ} {f' : ℝ → ℝ} (hf : StrictAntiOn f' (Set.Ioi 0))
    (hss : ρ + δ = f' kb) (hk : 0 < k) (hlt : k < kb) : 1 + ρ < 1 - δ + f' k := by
  have := hf hk (hk.trans hlt) hlt
  linarith

/-- **Exercise 11.6b** (LS, p. 457): with CRRA marginal utility `c^{−γ}`, `γ > 0`, the Euler
equation `c_t^{−γ} = βc_{t+1}^{−γ}R̄_{t+1}` and `βR̄_{t+1} > 1` imply `c_t < c_{t+1}`:
consumption rises while capital is below the steady state. -/
theorem exercise_11_6_b_cons {β γ ct ct1 Rb : ℝ} (hγ : 0 < γ) (hc1 : 0 < ct1)
    (heu : ct ^ (-γ) = β * ct1 ^ (-γ) * Rb) (hR : 1 < β * Rb) : ct < ct1 := by
  refine lt_of_not_ge fun hle => ?_
  have h1 := Real.rpow_le_rpow_of_nonpos hc1 hle (by linarith : -γ ≤ 0)
  have h2 : 0 < ct1 ^ (-γ) := Real.rpow_pos_of_pos hc1 _
  nlinarith

/-- **Exercise 11.6, Part II** (LS, pp. 457–458): with the world gross rate `R = β⁻¹`, the bond
Euler equation `u'(c_t) = βRu'(c_{t+1})` and the capital Euler equation
`u'(c_t) = βu'(c_{t+1})(f'(k_{t+1}) + 1 − δ)` with `u'(c_{t+1}) ≠ 0` give
`f'(k_{t+1}) = ρ + δ`: capital is at `k̄` at every date, including `k₀`. -/
theorem exercise_11_6_open_capital {ρ δ dut dut1 fk : ℝ} (hρ : -1 < ρ) (hdu : dut1 ≠ 0)
    (hbond : dut = 1 / (1 + ρ) * (1 + ρ) * dut1)
    (hcap : dut = 1 / (1 + ρ) * dut1 * (fk + 1 - δ)) : fk = ρ + δ := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  rw [hbond] at hcap
  field_simp at hcap
  linarith

/-- **Exercise 11.6, Part II** (LS, p. 458): with `R = β⁻¹` the bond Euler equation and a
strictly decreasing `u'` give constant consumption, `c_{t+1} = c_t`. -/
theorem exercise_11_6_open_cons {ρ ct ct1 : ℝ} {du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : Function.Injective du) (hbond : du ct = 1 / (1 + ρ) * (1 + ρ) * du ct1) :
    ct = ct1 := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  apply hdu
  rw [hbond]
  field_simp

/-- **Exercise 11.6, Part II** (LS, p. 458): the plan `k₀ = k⁰ + B_{−1}` with
`B_{−1} = k̄ − k⁰`, `k_t = k̄`, `B_t = B_{−1}` and `c_t = f(k̄) − δk̄ − ρ(k̄ − k⁰)` satisfies
`c_t + k_{t+1} + RB_{t−1} = f(k_t) + (1 − δ)k_t + B_t` with `R = 1 + ρ`. -/
theorem exercise_11_6_open_plan {ρ δ kb k0 : ℝ} {f : ℝ → ℝ} :
    k0 + (kb - k0) = kb ∧
      (f kb - δ * kb - ρ * (kb - k0)) + kb + (1 + ρ) * (kb - k0) =
        f kb + (1 - δ) * kb + (kb - k0) := by
  constructor <;> ring

/-- **Exercise 11.6, Part II** (LS, p. 458): welfare is at least as high in the open economy.
Let `f` be concave on `[0, ∞)` with `f'(k̄) = ρ + δ`, `ρ > 0`, `β = 1/(1 + ρ)`, and `u` concave on
`[0, ∞)` with `u'(c°) ≥ 0` at the open-economy consumption `c° = f(k̄) − δk̄ − ρ(k̄ − k⁰) ≥ 0`.
Then every closed-economy plan `c_t + k_{t+1} = f(k_t) + (1 − δ)k_t`, `k₀ = k⁰`, `k_t ≥ 0`,
`c_t ≥ 0` (with summable discounted consumption and utility) has
`∑ βᵗu(c_t) ≤ ∑ βᵗu(c°)`. -/
theorem exercise_11_6_welfare {ρ δ kb k0 du0 : ℝ} {u f : ℝ → ℝ} {c k : ℕ → ℝ} (hρ : 0 < ρ)
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hdf : HasDerivAt f (ρ + δ) kb) (hkb : 0 ≤ kb)
    (hu : ConcaveOn ℝ (Set.Ici 0) u)
    (hdu : HasDerivAt u du0 (f kb - δ * kb - ρ * (kb - k0))) (hdu0 : 0 ≤ du0)
    (hco : 0 ≤ f kb - δ * kb - ρ * (kb - k0))
    (hfeas : ∀ t, c t + k (t + 1) = f (k t) + (1 - δ) * k t) (h0 : k 0 = k0)
    (hk : ∀ t, 0 ≤ k t) (hc : ∀ t, 0 ≤ c t)
    (hs : Summable fun t => (1 / (1 + ρ)) ^ t * c t)
    (hsu : Summable fun t => (1 / (1 + ρ)) ^ t * u (c t)) :
    ∑' t, (1 / (1 + ρ)) ^ t * u (c t) ≤
      ∑' t : ℕ, (1 / (1 + ρ)) ^ t * u (f kb - δ * kb - ρ * (kb - k0)) := by
  set β : ℝ := 1 / (1 + ρ) with hβ
  set co : ℝ := f kb - δ * kb - ρ * (kb - k0) with hco_def
  set A : ℝ := f kb - (ρ + δ) * kb with hA
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := by rw [hβ, div_lt_one (by linarith)]; linarith
  have hβR : β * (1 + ρ) = 1 := by rw [hβ]; field_simp
  -- finite-horizon present-value bound
  have key : ∀ T, ∑ t ∈ range T, β ^ t * c t + β ^ T * ((1 + ρ) * k T) ≤
      ∑ t ∈ range T, β ^ t * A + (1 + ρ) * k0 := by
    intro T
    induction T with
    | zero => simp [h0]
    | succ T ih =>
      rw [sum_range_succ, sum_range_succ]
      have ht := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.mpr hkb)
        (Set.mem_Ici.mpr (hk T)) hdf
      have hb : 0 ≤ β ^ T := pow_nonneg hβ0 T
      have hstep : β ^ T * c T + β ^ (T + 1) * ((1 + ρ) * k (T + 1)) -
          β ^ T * ((1 + ρ) * k T) ≤ β ^ T * A := by
        have e : β ^ T * c T + β ^ (T + 1) * ((1 + ρ) * k (T + 1)) - β ^ T * ((1 + ρ) * k T) =
            β ^ T * (f (k T) - (ρ + δ) * k T) := by
          rw [pow_succ, show β ^ T * β * ((1 + ρ) * k (T + 1)) =
            β ^ T * (β * (1 + ρ)) * k (T + 1) by ring, hβR]
          have := hfeas T
          linear_combination β ^ T * this
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hb
        rw [hA]
        linarith
      linarith
  -- pass to the limit
  have hlimR : Tendsto (fun T => ∑ t ∈ range T, β ^ t * A + (1 + ρ) * k0) atTop
      (𝓝 ((1 - β)⁻¹ * A + (1 + ρ) * k0)) := by
    have h := ((hasSum_geometric_of_lt_one hβ0 hβ1).mul_right A).tendsto_sum_nat
    exact h.add_const _
  have hpv : ∑' t, β ^ t * c t ≤ (1 - β)⁻¹ * A + (1 + ρ) * k0 := by
    refine le_of_tendsto_of_tendsto' hs.hasSum.tendsto_sum_nat hlimR (fun T => ?_)
    have := key T
    have : 0 ≤ β ^ T * ((1 + ρ) * k T) := mul_nonneg (pow_nonneg hβ0 T)
      (mul_nonneg (by linarith) (hk T))
    linarith
  have hL : (1 - β)⁻¹ * A + (1 + ρ) * k0 = (1 - β)⁻¹ * co := by
    have : ρ ≠ 0 := hρ.ne'
    have e : (1 - β)⁻¹ = (1 + ρ) / ρ := by
      rw [hβ, one_sub_div (by linarith), inv_div, show 1 + ρ - 1 = ρ by ring]
    rw [e, hA, hco_def]
    field_simp
    ring
  rw [hL] at hpv
  -- utility comparison by concavity
  have htan : ∀ t, β ^ t * u (c t) ≤ β ^ t * u co + du0 * (β ^ t * c t) - du0 * (β ^ t * co) := by
    intro t
    have := DPExtensions.EulerTransversality.concave_tangent hu (Set.mem_Ici.mpr hco)
      (Set.mem_Ici.mpr (hc t)) hdu
    have hb : 0 ≤ β ^ t := pow_nonneg hβ0 t
    nlinarith [mul_le_mul_of_nonneg_left this hb]
  have hg : Summable fun t : ℕ => β ^ t := summable_geometric_of_lt_one hβ0 hβ1
  have hsum : Summable fun t => β ^ t * u co + du0 * (β ^ t * c t) - du0 * (β ^ t * co) :=
    ((hg.mul_right _).add (hs.mul_left du0)).sub ((hg.mul_right co).mul_left du0)
  have h1 := hsu.tsum_le_tsum htan hsum
  rw [(hg.mul_right _).add (hs.mul_left du0) |>.tsum_sub ((hg.mul_right co).mul_left du0),
    (hg.mul_right _).tsum_add (hs.mul_left du0), tsum_mul_left, tsum_mul_left, tsum_mul_right,
    tsum_geometric_of_lt_one hβ0 hβ1] at h1
  have hco_sum : ∑' t : ℕ, β ^ t * co = (1 - β)⁻¹ * co := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  rw [hco_sum] at h1
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  have : du0 * ∑' t, β ^ t * c t ≤ du0 * ((1 - β)⁻¹ * co) := mul_le_mul_of_nonneg_left hpv hdu0
  nlinarith

end LS.FiscalPoliciesGrowth
