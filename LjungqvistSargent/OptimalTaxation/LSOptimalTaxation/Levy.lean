/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOptimalTaxation.Primal

/-!
# Taxation of initial capital (LS §16.6, pp. 675–676)

Ljungqvist and Sargent (LS), §16.6.

* (16.6.1): the Lagrangian (16.5.8) depends on `τ_0^k` only through `−ΦA`, and
  `∂J/∂τ_0^k = Φu_c(0)F_k(0)k_0`, strictly positive when `Φ > 0` (`eq_16_6_1`).
* The capital levy attains the first best: if an allocation satisfies the planner's conditions
  `u_ℓ = u_cF_n` and `u_c(t) = βu_c(t+1)[F_k(t+1) + 1 − δ]`, the taxes recovered in Step 4 are
  `τ_tⁿ = 0` for all `t` and `τ_t^k = 0` for `t ≥ 1` (`lv_first_best_taxes`); and a suitable
  capital levy `τ_0^k` makes the allocation implementable, so it is a competitive equilibrium
  with no distorting taxes after date 0 (`lv_capital_levy`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- **(16.6.1)** (LS, p. 675): the term `−ΦA(c_0, n_0, τ_0^k, b_0)` of (16.5.8) has derivative
`Φu_c(0)F_k(0)k_0` in `τ_0^k`, which is strictly positive when `Φ`, `u_c(0)`, `F_k(0)` and `k_0`
are. -/
theorem eq_16_6_1 {Φ uc0 Fk0 k0 b0 δ : ℝ} (τ : ℝ) :
    HasDerivAt (fun x => -Φ * (uc0 * (((1 - x) * Fk0 + 1 - δ) * k0 + b0))) (Φ * uc0 * Fk0 * k0)
      τ ∧ (0 < Φ → 0 < uc0 → 0 < Fk0 → 0 < k0 → 0 < Φ * uc0 * Fk0 * k0) := by
  refine ⟨?_, fun h1 h2 h3 h4 => by positivity⟩
  have h : HasDerivAt (fun x : ℝ => (1 - x) * Fk0) ((0 - 1) * Fk0) τ :=
    ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const Fk0
  have h' := ((((h.add_const (1 - δ)).mul_const k0).add_const b0).const_mul uc0).const_mul (-Φ)
  convert h' using 1
  · funext x
    ring
  · ring

/-- LS, p. 676: if the allocation satisfies the planner's conditions `u_ℓ(t) = u_c(t)F_n(t)` and
`u_c(t) = βu_c(t+1)[F_k(t+1) + 1 − δ]`, the taxes of Step 4 vanish: `τ_tⁿ = 0` for all `t` and
`τ_{t+1}^k = 0` for all `t`. -/
theorem lv_first_best_taxes {E : RamseyEconomy} {c n k : ℕ → ℝ} {τk0 : ℝ} (hβ : 0 < E.β)
    (huc : ∀ t, 0 < E.uc (c t) (1 - n t)) (hFk : ∀ t, E.Fk (k t) (n t) ≠ 0)
    (hFn : ∀ t, E.Fn (k t) (n t) ≠ 0)
    (hmrs : ∀ t, E.ul (c t) (1 - n t) = E.uc (c t) (1 - n t) * E.Fn (k t) (n t))
    (heul : ∀ t, E.uc (c t) (1 - n t) =
      E.β * E.uc (c (t + 1)) (1 - n (t + 1)) * (E.Fk (k (t + 1)) (n (t + 1)) + 1 - E.δ)) :
    (∀ t, prTauN E c n k t = 0) ∧ (∀ t, prTauK E c n k τk0 (t + 1) = 0) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · unfold prTauN
    rw [hmrs t]
    field_simp [(huc t).ne', hFn t]
    ring
  · simp only [prTauK, prR]
    have h1 := (huc (t + 1)).ne'
    have hb := hβ.ne'
    rw [heul t]
    field_simp [h1, hb, hFk (t + 1)]
    ring

/-- LS, §16.6, p. 676: the capital levy. If a feasible allocation satisfies the planner's
conditions and the capital transversality condition, the implementability sum converges to some
`X`, and `u_c(0)F_k(0)k_0 ≠ 0`, then for a suitable initial capital tax `τ_0^k` the allocation is
a competitive equilibrium with the given `b_0` and with `τ_tⁿ = 0` for all `t` and `τ_t^k = 0`
for all `t ≥ 1`: all revenue is raised by the levy on `k_0`. -/
theorem lv_capital_levy {E : RamseyEconomy} {c n k g : ℕ → ℝ} {b0 X : ℝ} (hβ : 0 < E.β)
    (huc : ∀ t, 0 < E.uc (c t) (1 - n t)) (hFk : ∀ t, E.Fk (k t) (n t) ≠ 0)
    (hFn : ∀ t, E.Fn (k t) (n t) ≠ 0)
    (hcrs : ∀ t, E.F (k t) (n t) = E.Fk (k t) (n t) * k t + E.Fn (k t) (n t) * n t)
    (hk0 : k 0 ≠ 0) (hfeas : rmFeasible E c n k g)
    (hmrs : ∀ t, E.ul (c t) (1 - n t) = E.uc (c t) (1 - n t) * E.Fn (k t) (n t))
    (heul : ∀ t, E.uc (c t) (1 - n t) =
      E.β * E.uc (c (t + 1)) (1 - n (t + 1)) * (E.Fk (k (t + 1)) (n (t + 1)) + 1 - E.δ))
    (hX : Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c n t) atTop (𝓝 X))
    (htvc : Tendsto (fun T => E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) atTop (𝓝 0)) :
    ∃ τk0 : ℝ, ∃ τk τn b r w R : ℕ → ℝ, rmIsCE E c n k g τk τn b r w R ∧ τk 0 = τk0 ∧
      b 0 = b0 ∧ (∀ t, τn t = 0) ∧ (∀ t, τk (t + 1) = 0) := by
  set u0 := E.uc (c 0) (1 - n 0)
  set F0 := E.Fk (k 0) (n 0)
  have hu0 : u0 ≠ 0 := (huc 0).ne'
  have hF0 : F0 ≠ 0 := hFk 0
  set τ := 1 - (X / u0 - (1 - E.δ) * k 0 - b0) / (F0 * k 0) with hτ
  have hA : prA E c n k τ b0 = X := by
    unfold prA
    rw [hτ]
    field_simp
    ring
  rw [← hA] at hX
  have hi := pr_initial (c := c) (n := n) (k := k) (τk0 := τ) (b0 := b0) hu0
  have ht := lv_first_best_taxes (τk0 := τ) hβ huc hFk hFn hmrs heul
  exact ⟨τ, _, _, _, _, _, _, pr_implementable_ce hβ huc hFk hFn hcrs hfeas hX htvc, hi.2, hi.1,
    ht.1, ht.2⟩

end LS.OptimalTaxation
