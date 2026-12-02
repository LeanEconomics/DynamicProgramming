# Corrections and departures: Pissarides Chapter 3

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 3, Long-Run Equilibrium and Balanced Growth, printed pp. 67–91. Lean names are relative
to `Pissarides.BalancedGrowth`. Every book item is located in the [source map](source-map.md).
Each item below was checked against the page images.

## Printed errors

1. **(3.18), p. 72, the coefficient on `cθ`.** The book prints
   `w = β[f(k) − (r + δ)k + (ζ/(1 − ζ))cθ]p`. Substituting (3.17),
   `(1 − β)z = (ζ/(1 − ζ))βpcθ`, into (1.31), `w = (1 − β)z + βp[f(k) − (r + δ)k + cθ]`, adds
   this to the `βpcθ` already in (1.31), so `w = β[f(k) − (r + δ)k + cθ/(1 − ζ)]p`
   (`eq_3_18`; from the asset equations with `z = ζrU`, `eq_3_18_assets`). The printed wage is
   too low by `βpcθ` (`eq_3_18_printed_false`). The slip propagates: to (3.20)
   (`eq_3_19_20`, `eq_3_20_printed_false`), (3.21) (item 2), (3.27) (`eq_3_27`,
   `eq_3_27_printed_false`: the printed residual is `βcθ > 0` at a solution), (3.30)
   (`eq_3_30`, which uses the corrected `income_jc`), the denominator of (3.41) (item 6), and
   (3.48)–(3.52), (3.54), (3.56), where the coefficient `b = βcθ/(1 − ζ)` replaces
   `ζβcθ/(1 − ζ)` (`eq_3_48`, `eq_3_48_printed_false`, `eq_3_49`, `eq_3_51`, `eq_3_52`,
   `eq_3_54`, `eq_3_56_57`). The qualitative results are unaffected, and (3.57) does not
   contain the coefficient.

2. **(3.21), p. 74, a spurious `β`.** Besides item 1, the last term is printed
   `β((r + λ)/q(θ))c`; substituting (3.18) into (3.13) gives `((r + λ)/q(θ))c` (compare (3.27)
   and (3.30)). Corrected: `(1 − β)[f − kf′] − βcθ/(1 − ζ) − ((r + λ)/q(θ))c = 0` (`eq_3_21`).
   At any solution of the corrected equation the printed left-hand side equals
   `βcθ + (1 − β)(r + λ)c/q(θ) > 0` (`eq_3_21_printed_false`).

3. **(3.24), p. 75, `F₂` for `pF₂`.** The Euler condition (3.4) with `p(t) = e^{gt}p₀` gives
   `pF₂ − w − ((r + λ − g)/q(θ))pc = 0` (`eq_3_24`), as in (3.7); (3.26) divides this by `p`
   (`eq_3_25_26`). When the corrected condition holds, the printed one holds only if `p = 1` or
   `F₂ = 0` (`eq_3_24_printed_iff`).

4. **(3.36), p. 80, the first term lacks `(1 − β)`.** Differentiating (3.29)–(3.30) for
   `f(k) = k^α` along a solution path gives a linear system (`eq_3_36_linear`) whose Cramer
   solution (`solow_cramer`) has the sign of
   `α(1 − α)(1 − β)k^α/D + ([α(1 − α + s)k^{α−1} − (g + δ)]/D)(c/q(θ))`,
   `D = αsk^{α−1} − (g + δ) < 0` (`solow_corrected_form`, `eq_3_36`), since `∂/∂k` of
   `(1 − β)(f − kf′)` carries `(1 − β)`. The printed expression exceeds the corrected one by
   `βα(1 − α)k^α/D < 0` (`eq_3_36_printed`). Counterexample to the printed sign
   (`eq_3_36_printed_counterexample`): with `f(k) = k^{1/4}`, `q(θ) = θ^{−1/2}`, `s = 3/5`,
   `δ = 1/5`, `λ = 2/5`, `β = 4/5`, `ζ = 1/2`, `c = 3`, there is a differentiable equilibrium path
   through `(g, k, θ) = (1/4, 1, 1/64)` (constructed with the inverse function theorem from the
   explicit root `y(t)` of the job creation quadratic, `solowcex_root`, `solowcex_derivs`)
   along which `∂θ/∂g > 0`; the corrected expression is `1/64` and the printed one `−31/64`.
   This path also shows that the hypotheses of `eq_3_36` and `eq_3_36_linear` are
   satisfiable. The discrepancy matters only when `r ≤ g` (here `r = 1/20 < g = 1/4`): when
   `r > g`, both expressions are negative (item 5), so the book's conclusions for its own
   numbers stand.

5. **p. 81, "A positive effect, however, is within the range of feasible parameter values."**
   In the Solow closure with Cobb–Douglas `f`, on the branch `D < 0` of KE with `λc/q(θ) > 0`,
   `r = αk^{α−1} − δ > g` forces `α(1 − α + s)k^{α−1} − (g + δ) ≥ 0`, so both the corrected and
   the printed (3.36) are negative and growth lowers tightness (`solow_growth_lowers_theta`).
   A positive effect needs `r ≤ g` (`solow_positive_effect`), which contradicts the maintained
   assumption `g < r` of §3.3 (p. 75). It is attainable with `r < g`
   (`eq_3_36_printed_counterexample`).

6. **(3.41), p. 81, numerator and denominator.** The numerator `(γ − 1)/q(θ)` should be
   `(γ − 1)c/q(θ)` (the `γ`-dependence enters through `((γ − 1)g)c/q(θ)` in (3.30)), and by item
   1 the denominator `ζβc/(1 − ζ)` should be `βc/(1 − ζ)`. Corrected:
   `∂θ/∂g = −[(1 − β)kγ + (γ − 1)c/q(θ)]/[βc/(1 − ζ) + (r + λ − g)cη/(θq(θ))]` (`eq_3_41`).
   Counterexample to the printed formula (`eq_3_41_printed_false`): with `f(k) = k − k²/2`,
   `q(θ) = 1/θ`, `γ = 1/2`, `ρ = 1/20`, `δ = 1/5`, `λ = 1/20`, `β = ζ = 1/2`, `c = 2`, the
   path `k(g) = 3/4 − g/2`, `θ(g) = k(g)²/(8(11/10 − g/2))` solves (3.40) and (3.30)
   (`ramsey_instance`); `θ′(0) = −435/7744`, while the printed formula gives `−365/2816`. The
   sign statements are unaffected (`ramsey_gamma_ge_one`, `ramsey_gamma_threshold`).

7. **(3.54), p. 86, limits of integration.** The book writes
   `J(t, t) = p(t)∫_t^{t+T}[1 − β − (ζ/(1 − ζ))βcθe^{gs}]e^{−(r+λ)s}ds`. From (3.50) with
   `τ = t` the substitution `s ↦ s − t` gives limits `0` and `T` (as in (3.57)):
   `J(t, t) = p(t)∫_0^T [1 − β − be^{gs}]e^{−(r+λ)s}ds` (`eq_3_54`). For every `t > 0` the
   printed expression is strictly smaller than the value of the job whenever that value is
   positive (`eq_3_54_printed_false`).

## False or imprecise claims

8. **p. 76, "The wage equation is, as before, (3.18)".** With growth, `U` grows at `g`, so the
   reservation-wage equation reads `(r − g)U = z + (β/(1 − β))pcθ`. If imputed income is taken
   literally as `z = ζrU` (3.15), then (3.17) and (3.18) hold with `ζ` replaced by
   `ζ̃ = ζr/(r − g)` (`capitalization_z_growth`). They hold as printed (with item 1) if `z` is
   taken from (3.17), as the book does in (3.45). Since `ζ̃` is constant, the balanced-growth
   conclusions are unaffected.

9. **p. 76, "It would also work if the difference `r − g` decreased in `g`".** With an
   endogenous interest rate, `k` follows `f′(k) = r + δ`, so `f − kf′` falls when `r` rises. If
   `r` and `r − g` both rise with `g`, `θ` falls; if `r` does not rise and `r − g` falls, `θ`
   rises (`capitalization_r_minus_g`). A falling `r − g` alone is not enough: with `f = √k`,
   `q(θ) = 1/θ`, `δ = 0`, `λ = 1/200`, `β = 1/400`, `ζ = 1/2`, `c = 1`, moving from
   `(g, r) = (0, 1/25)` to `(1/100, 49/1000)` lowers `r − g` but lowers `θ` from `1995/16` to
   `35625/343` (`capitalization_r_minus_g_counterexample`).

10. **p. 79, "the capital stock must take a value between `k₀` and `k₁`".** (3.29) alone does
    not imply `k ≥ k₀`: for each `θ` below the maximum it has a second root below `k₀` (for
    `f = √k`, `s = g + δ = 1`, both `k = 1/16 < k₀ = 1/4` and `k = 9/16` give
    `sf(k) − (g + δ)k = 3/16`, `solow_KE_two_roots`). The restriction selects the root at which
    the law of motion (3.28) is stable, `∂k̇/∂k = sf′(k) − (g + δ) < 0`
    (`solow_KE_stability`). The results on `[k₀, k₁]` are proved as stated (`solow_KE_range`,
    `solow_KE_slope`, `solow_unique`).

11. **p. 79, "Equilibrium is at the single intersection point of the two curves."** Uniqueness
    on `k ≥ k₀` is proved (`solow_unique`). Existence requires the job creation curve to lie
    below the capital-market curve at `k₀` (as drawn in Figure 3.2); this is not implied by the
    assumptions and existence is not formalised.

12. **p. 80, the classical case.** (3.33) requires `sf′(k) ≠ g + δ`, which holds in the
    Cobb–Douglas case (`D = −(1 − α)(g + δ)`, `eq_3_34`). "`θ` falls" is proved when `s < α`
    (`solow_classical_exceeds_unity`, `solow_classical_theta`).

13. **p. 86, "for given tightness, the optimal life is shorter when the rate of growth is
    higher".** This needs `T > 0` (a job worth creating); then `g₁T₁ = g₂T₂` gives `T₂ < T₁`
    (`creative_life_mono`). Likewise "`J⁰` decreases in `θ` ... and in the growth rate" is
    proved for maximised values with a positive life (`creative_J0_anti`).

## Formalisation choices

14. **Optimal control (decision 6).** The Euler conditions (3.3)–(3.5) are taken as the
    characterisation of the candidate; their necessity is not proved (Mathlib has no Pontryagin
    principle). Sufficiency is proved by a Mangasarian argument for this two-state,
    linear-control problem (`largefirm_mangasarian`): with `F` below its tangent plane, the
    candidate's profit over `[0, T]` is at least any competitor's minus the boundary term
    `x(T)(N(T) − N′(T)) + e^{−rT}(K(T) − K′(T))`. On the steady state (`g = 0`) and on the
    balanced-growth path (`g < r`) the boundary term vanishes against nonnegative competitors,
    so the path is catching-up optimal (`largefirm_optimal_growth`); Cobb–Douglas technology
    satisfies the hypotheses (`largefirm_cd_support`, `largefirm_optimal_cd`). The result
    concerns the problem started from the steady-state (balanced-path) stocks; the book does
    not discuss other initial stocks, and they are not treated.

15. **Comparative statics.** Claims proved "by differentiation" in the book (`∂θ/∂g` in §3.3,
    `∂θ/∂g` and `∂T/∂g` in §3.5, `γ ≥ 1` in §3.4) are proved globally by comparing equilibria
    (`capitalization_theta_g`, `creative_statics_g`, `ramsey_gamma_ge_one`). The derivative
    formulas (3.33), (3.36), (3.41) are proved along differentiable solution paths, with
    satisfiable hypotheses (`solow_classical_instance`, `eq_3_36_printed_counterexample`,
    `ramsey_instance`).

16. **Flows (3.58)–(3.59).** Employment is modelled as the surviving cohorts created in the
    last `T` years, `N(t) = ∫_{t−T}^t C(s)e^{−λ(t − s)}ds`; its derivative is creation minus
    the destruction flow (3.59) (`eq_3_58_59`), and in the steady state the flows balance at
    (3.60) (`eq_3_60`, `creative_steady_flows`).

17. **Existence in §3.2–§3.5.** Existence of tightness solving (3.21), (3.27) and the Ramsey
    (3.30) is obtained from Ch. 1's `equilibrium_theta_exists` by rewriting the job creation
    residual as Ch. 1's `equilibrium_gap` (`income_jc_eq_gap`, `income_jc_exists`); existence
    of `(T, θ)` in §3.5 is proved by the intermediate value theorem (`creative_exists`).
