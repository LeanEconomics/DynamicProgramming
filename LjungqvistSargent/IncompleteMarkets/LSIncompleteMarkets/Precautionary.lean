/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Field.GeomSum

/-!
# §18.14: precautionary savings

Ljungqvist and Sargent (LS), §18.14, pp. 820–822.

* `ps_two_period` (p. 820–821): in the two-period model, if `u′` is strictly decreasing and
  strictly convex (`u‴ > 0`) and next period's income `w₁` is random with mean `w̄₁` and not
  degenerate, the stochastic Euler equation forces strictly more saving than the deterministic
  one, `a₁ˢ > a₁ⁿ`. Strict convexity of `u′` follows from `u‴ > 0` (`ps_strictConvex_of_third`).
* `ps_quadratic_no_precaution` (footnote 18): with quadratic utility (`u′` affine) the two Euler
  equations coincide, so `a₁ˢ = a₁ⁿ`: no precautionary saving.
* `ps_footnote_17`: with `β(1 + r) = 1` and `T` periods left, constant consumption with
  `∑_{t<T} c/(1 + r)^t = Ω` is `c = (r/(1 + r))[1 − (1 + r)^{−T}]^{−1}Ω = MPC_T Ω`.
* `ps_hara_quadratic`, `ps_hara_cara`, `ps_hara_crra` (p. 821): the HARA constant
  `k = u‴u′/u″²` is `0` for quadratic, `1` for CARA and `(γ + 1)/γ > 1` for CRRA utility, with the
  derivatives computed (`ps_cara_derivs`, `ps_crra_derivs`).

The Carroll–Kimball concavity theorem (pp. 821–822) is a cited result, not proved in the text.
-/

namespace LS.IncompleteMarkets

open Finset

/-- LS, p. 821: if `u″ = (u′)′` has a strictly positive derivative `u‴` on `(0, ∞)` (and `u′` is
continuous there), then `u′` is strictly convex on `(0, ∞)`: marginal utility is convex. -/
theorem ps_strictConvex_of_third {du : ℝ → ℝ} (hc : ContinuousOn du (Set.Ioi 0))
    (h3 : ∀ x, 0 < x → 0 < (deriv^[2] du) x) : StrictConvexOn ℝ (Set.Ioi 0) du :=
  strictConvexOn_of_deriv2_pos (convex_Ioi 0) hc fun x hx => h3 x (by
    rw [interior_Ioi] at hx; exact hx)

/-- **LS, pp. 820–821 (the two-period precautionary saving argument)**. Let `u′` be strictly
decreasing and strictly convex on `(0, ∞)`, `β(1 + r) > 0`, `1 + r > 0`, and let next period's
income take the values `w₁ⱼ` with probabilities `pⱼ > 0` and mean `w̄₁`, not all equal. If `a₁ⁿ`
solves the deterministic Euler equation `u′[(1 + r)a₀ + w₀ − a] = β(1 + r)u′[(1 + r)a + w̄₁]` and
`a₁ˢ` the stochastic one `u′[(1 + r)a₀ + w₀ − a] = β(1 + r)E₀u′[(1 + r)a + w₁]` (all
consumptions positive), then `a₁ˢ > a₁ⁿ`. -/
theorem ps_two_period {m : ℕ} {du : ℝ → ℝ} (hanti : StrictAntiOn du (Set.Ioi 0))
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) du) {β R a0 w0 wbar an as : ℝ} (hβR : 0 < β * R)
    (hR : 0 < R) {p w1 : Fin m → ℝ} (hp : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1)
    (hmean : ∑ j, p j * w1 j = wbar) (hnd : ∃ j k, w1 j ≠ w1 k)
    (hc0n : 0 < R * a0 + w0 - an) (hc0s : 0 < R * a0 + w0 - as)
    (hc1n : 0 < R * an + wbar) (hc1s : ∀ j, 0 < R * as + w1 j)
    (heun : du (R * a0 + w0 - an) = β * R * du (R * an + wbar))
    (heus : du (R * a0 + w0 - as) = β * R * ∑ j, p j * du (R * as + w1 j)) :
    an < as := by
  have hsum : ∑ j, p j • (R * as + w1 j) = R * as + wbar := by
    simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← hmean]
    rw [← Finset.sum_mul, hp1]; ring
  have hc1s' : 0 < R * as + wbar := by
    rw [← hsum]
    obtain ⟨j, -⟩ := hnd
    exact Finset.sum_pos (fun j _ => by rw [smul_eq_mul]; exact mul_pos (hp j) (hc1s j))
      ⟨j, Finset.mem_univ _⟩
  -- strict Jensen: `u′(E x) < E u′(x)`
  have hjensen : du (R * as + wbar) < ∑ j, p j * du (R * as + w1 j) := by
    have h := hconv.map_sum_lt (t := Finset.univ) (w := p) (p := fun j => R * as + w1 j)
      (fun j _ => hp j) hp1 (fun j _ => hc1s j) (by
        obtain ⟨j, k, hjk⟩ := hnd
        exact ⟨j, Finset.mem_univ _, k, Finset.mem_univ _, fun h => hjk (by linarith)⟩)
    rw [hsum] at h
    simpa only [smul_eq_mul] using h
  by_contra hle
  have hle : as ≤ an := not_lt.1 hle
  -- `u′(c₀)` is increasing in saving
  have h1 : du (R * a0 + w0 - as) ≤ du (R * a0 + w0 - an) :=
    hanti.antitoneOn hc0n hc0s (by linarith)
  -- `u′(c₁)` is decreasing in saving
  have h2 : du (R * an + wbar) ≤ du (R * as + wbar) :=
    hanti.antitoneOn hc1s' hc1n (by nlinarith)
  have h3 : β * R * du (R * an + wbar) ≤ β * R * du (R * as + wbar) :=
    mul_le_mul_of_nonneg_left h2 hβR.le
  have h4 : β * R * du (R * as + wbar) < β * R * ∑ j, p j * du (R * as + w1 j) :=
    mul_lt_mul_of_pos_left hjensen hβR
  linarith

/-- **LS, footnote 18, p. 822 (quadratic utility: no precautionary saving)**. With
`u′(c) = α − κc`, `κ > 0`, the stochastic Euler equation `E u′[(1 + r)a + w₁] = u′[(1 + r)a + w̄₁]`
coincides with the deterministic one, and its solution is unique; hence `a₁ˢ = a₁ⁿ`. -/
theorem ps_quadratic_no_precaution {m : ℕ} {α κ β R a0 w0 wbar an as : ℝ} (hκ : 0 < κ)
    (hβR : 0 ≤ β * R) (hR : 0 < R) {p w1 : Fin m → ℝ} (hp1 : ∑ j, p j = 1)
    (hmean : ∑ j, p j * w1 j = wbar)
    (heun : α - κ * (R * a0 + w0 - an) = β * R * (α - κ * (R * an + wbar)))
    (heus : α - κ * (R * a0 + w0 - as) = β * R * ∑ j, p j * (α - κ * (R * as + w1 j))) :
    as = an := by
  have hE : ∑ j, p j * (α - κ * (R * as + w1 j)) = α - κ * (R * as + wbar) := by
    have : ∀ j, p j * (α - κ * (R * as + w1 j)) = (α - κ * R * as) * p j - κ * (p j * w1 j) :=
      fun j => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hmean]
    ring
  rw [hE] at heus
  have hcoef : 0 < κ + β * R * κ * R := by positivity
  have : (κ + β * R * κ * R) * (as - an) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- **LS, footnote 17, p. 821**: with `β(1 + r) = 1` and `T ≥ 1` periods left, constant
consumption with `∑_{t<T} c/(1 + r)^t = Ω` is `c = (r/(1 + r))[1 − (1 + r)^{−T}]^{−1}Ω`, so the
marginal propensity to consume `MPC_T` depends only on the horizon `T`. -/
theorem ps_footnote_17 {r c Ω : ℝ} (hr : 0 < r) {T : ℕ} (hT : 1 ≤ T)
    (h : ∑ t ∈ range T, c / (1 + r) ^ t = Ω) :
    c = r / (1 + r) * (1 - ((1 + r) ^ T)⁻¹)⁻¹ * Ω := by
  have h1r : (0 : ℝ) < 1 + r := by linarith
  set q := (1 + r)⁻¹ with hq
  have hq1 : q ≠ 1 := by
    rw [hq]; intro h; rw [inv_eq_one] at h; linarith
  have hqlt : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hqT : q ^ T < 1 := pow_lt_one₀ (inv_pos.2 h1r).le hqlt (by omega)
  have hsum : ∑ t ∈ range T, c / (1 + r) ^ t = c * ((q ^ T - 1) / (q - 1)) := by
    rw [← geom_sum_eq hq1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hq, inv_pow, div_eq_mul_inv]
  rw [hsum] at h
  have hqT' : ((1 + r) ^ T)⁻¹ = q ^ T := by rw [hq, inv_pow]
  rw [hqT', ← h]
  have hr' : r / (1 + r) = 1 - q := by rw [hq]; field_simp; ring
  rw [hr']
  have h1 : q - 1 ≠ 0 := sub_ne_zero.2 hq1
  have h2 : 1 - q ^ T ≠ 0 := by linarith
  have h3 : q ^ T - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **LS, p. 821 (quadratic utility)**: for `u(c) = −(c̄ − c)²/2`, `u′ = c̄ − c`, `u″ = −1`,
`u‴ = 0`, so the HARA constant `k = u‴u′/u″²` is `0`. -/
theorem ps_hara_quadratic (cbar c : ℝ) :
    HasDerivAt (fun x => -(cbar - x) ^ 2 / 2) (cbar - c) c ∧
      HasDerivAt (fun x => cbar - x) (-1) c ∧ HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 c ∧
      0 * (cbar - c) / (-1 : ℝ) ^ 2 = 0 := by
  have h1 : HasDerivAt (fun x : ℝ => cbar - x) (-1) c := by
    simpa using (hasDerivAt_id c).const_sub cbar
  refine ⟨?_, h1, hasDerivAt_const c _, by simp⟩
  have := ((h1.pow 2).neg).div_const 2
  convert this using 1
  push_cast
  ring

/-- The derivatives of CARA utility `u(c) = −e^{−αc}/α`: `u′ = e^{−αc}`, `u″ = −αe^{−αc}`,
`u‴ = α²e^{−αc}`. -/
theorem ps_cara_derivs {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    HasDerivAt (fun x => -Real.exp (-α * x) / α) (Real.exp (-α * c)) c ∧
      HasDerivAt (fun x => Real.exp (-α * x)) (-α * Real.exp (-α * c)) c ∧
      HasDerivAt (fun x => -α * Real.exp (-α * x)) (α ^ 2 * Real.exp (-α * c)) c := by
  have hlin : HasDerivAt (fun x : ℝ => -α * x) (-α) c := by
    simpa using (hasDerivAt_id c).const_mul (-α)
  have he : HasDerivAt (fun x => Real.exp (-α * x)) (Real.exp (-α * c) * (-α)) c :=
    hlin.exp
  refine ⟨?_, ?_, ?_⟩
  · have := (he.neg).div_const α
    convert this using 1
    field_simp
  · convert he using 1; ring
  · convert he.const_mul (-α) using 1; ring

/-- **LS, p. 821 (CARA)**: with `u′ = e^{−αc}`, `u″ = −αe^{−αc}`, `u‴ = α²e^{−αc}`, `k = 1`. -/
theorem ps_hara_cara {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    α ^ 2 * Real.exp (-α * c) * Real.exp (-α * c) / (-α * Real.exp (-α * c)) ^ 2 = 1 := by
  have he : Real.exp (-α * c) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- The derivatives of CRRA marginal utility `u′(c) = c^{−γ}` (`c > 0`):
`u″ = −γc^{−γ−1}`, `u‴ = γ(γ + 1)c^{−γ−2}`. -/
theorem ps_crra_derivs (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x => x ^ (-γ)) (-γ * c ^ (-γ - 1)) c ∧
      HasDerivAt (fun x => -γ * x ^ (-γ - 1)) (γ * (γ + 1) * c ^ (-γ - 2)) c := by
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hc.ne'), ?_⟩
  have h := (Real.hasDerivAt_rpow_const (p := -γ - 1) (Or.inl hc.ne')).const_mul (-γ)
  convert h using 1
  rw [show -γ - 1 - 1 = -γ - 2 by ring]
  ring

/-- **LS, p. 821 (CRRA)**: with `u′ = c^{−γ}`, `u″ = −γc^{−γ−1}`, `u‴ = γ(γ + 1)c^{−γ−2}`,
`k = u‴u′/u″² = (γ + 1)/γ`, which exceeds `1` for `γ > 0`. -/
theorem ps_hara_crra {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    γ * (γ + 1) * c ^ (-γ - 2) * c ^ (-γ) / (-γ * c ^ (-γ - 1)) ^ 2 = (γ + 1) / γ ∧
      1 < (γ + 1) / γ := by
  have e1 : c ^ (-γ - 2) * c ^ (-γ) = (c ^ (-γ - 1)) ^ 2 := by
    rw [← Real.rpow_add hc, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1; push_cast; ring
  have hpos : 0 < c ^ (-γ - 1) := Real.rpow_pos_of_pos hc _
  refine ⟨?_, by rw [lt_div_iff₀ hγ]; linarith⟩
  rw [mul_assoc, e1]
  field_simp

end LS.IncompleteMarkets
