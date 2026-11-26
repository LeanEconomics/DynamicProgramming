/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import AKMMWelfare.BalaskoShell

/-!
# The Balasko–Shell criterion

LS, §9.7.1, (9.7.18), pp. 358–359. Balasko and Shell (1980): in the constant-population
overlapping-generations endowment economy, an allocation in which every young agent at `t` has
marginal rate of substitution `1 + rₜ` and all endowments are consumed is Pareto optimal iff
`Σₜ Πₛ₌₁ᵗ (1 + rₛ) = +∞`.

The theorem is proved in the dependency `AKMMWelfare` (`AKMM.Welfare.bs_balasko_shell`, AKMM
§6.4.1) for an Arrow–Debreu equilibrium with one-period prices `qₜ` (date-`t + 1` goods in
date-`t` goods), under curvature conditions that bound indifference curves away from linear and
kinked ones (the book's "neither flat parts nor kinks"). Here we restate it in the book's form:
with `1 + rₜ = 1/qₜ` (by the first-order conditions, the common MRS),
`1/(q₀⋯q_{t−1}) = Πₛ<ₜ (1 + rₛ)` (`ls_inv_seqPrice`), so optimality is equivalent to the
divergence of `Σₜ Πₛ<ₜ(1 + rₛ)` (`eq_9_7_18`); the log-utility instance with endowments in
`[m, M]` (`eq_9_7_18_log`). (The book's sum starts at `t = 1` with `Πₛ₌₁ᵗ`; shifting the index
changes neither convergence nor the conclusion.)

The book's closing remark (p. 359) that, "by applying the Balasko–Shell criterion … or
generalizations of it that allow for a positive net growth rate of population", only
high-return monetary equilibria are optimal is not formalised (the growth generalisation is
beyond the text; for stationary allocations it is `ls_wallace_stationary_optimal_iff`).
-/

namespace LS.OverlappingGenerations

open AKMM.CompetitiveEquilibrium AKMM.Welfare

/-- `1/(q₀⋯q_{t−1}) = Πₛ<ₜ 1/qₛ`. -/
theorem ls_inv_seqPrice (q : ℕ → ℝ) (t : ℕ) :
    1 / seqPrice q t = ∏ s ∈ Finset.range t, (1 / q s) := by
  simp [seqPrice, Finset.prod_inv_distrib]

/-- **The Balasko–Shell criterion (9.7.18)** (LS, p. 359), from `AKMM.Welfare.bs_balasko_shell`.
For an equilibrium satisfying the curvature conditions, with `1 + rₜ = 1/qₜ`, the allocation is
Pareto optimal iff `Σₜ Πₛ<ₜ (1 + rₛ)` diverges. -/
theorem eq_9_7_18 {U : ℕ → ℝ → ℝ → ℝ}
    (hU : ∀ t x x' y, 0 < x → x < x' → 0 < y → U t x y < U t x' y) {ωy ωo q cy co r : ℕ → ℝ}
    {a A δ : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hδ : 0 < δ) (hq : ∀ t, 0 < q t)
    (he : ogADEquilibrium U ωy ωo q cy co) (hcurv : bsCurvBelow U ωy ωo q cy co a)
    (hδc : ∀ t, δ < cy t) (hflat : bsCurvAbove U q cy co A δ) (hr : ∀ t, 1 + r t = 1 / q t) :
    ogParetoOptimal U ωy ωo cy co ↔ ¬ Summable fun t => ∏ s ∈ Finset.range t, (1 + r s) := by
  have e : (fun t => ∏ s ∈ Finset.range t, (1 + r s)) = fun t => 1 / seqPrice q t := by
    ext t; rw [ls_inv_seqPrice]; simp only [hr]
  rw [e]
  exact bs_balasko_shell hU ha hA hδ hq he hcurv hδc hflat

/-- **(9.7.18) for log utility** (LS, p. 359). With `ln c_y + ln c_o`, endowments in `[m, M]`,
`m > 0`, every sequential equilibrium of the endowment economy is Pareto optimal iff
`Σₜ Πₛ<ₜ (1 + rₛ)` diverges, `1 + rₜ = 1/qₜ`. -/
theorem eq_9_7_18_log {ωy ωo cy co a q r : ℕ → ℝ} {m M : ℝ} (hm : 0 < m)
    (hωy : ∀ t, m ≤ ωy t ∧ ωy t ≤ M) (hωo : ∀ t, m ≤ ωo t ∧ ωo t ≤ M) (hq : ∀ t, 0 < q t)
    (he : IsOGEndowEquilibrium 0 Real.log 1 ωy ωo cy co a q) (hr : ∀ t, 1 + r t = 1 / q t) :
    ogParetoOptimal ogLogU ωy ωo cy co ↔
      ¬ Summable fun t => ∏ s ∈ Finset.range t, (1 + r s) := by
  have e : (fun t => ∏ s ∈ Finset.range t, (1 + r s)) = fun t => 1 / seqPrice q t := by
    ext t; rw [ls_inv_seqPrice]; simp only [hr]
  rw [e]
  exact bs_log_equilibrium hm hωy hωo hq he

end LS.OverlappingGenerations
