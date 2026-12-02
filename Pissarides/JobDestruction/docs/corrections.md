# Corrections and departures: Pissarides Chapter 2

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 2, Endogenous Job Destruction, printed pp. 37–66. Lean names are relative to
`Pissarides.JobDestruction`. Every book item is located in the [source map](source-map.md). Each
item below was checked against the page images.

## Printed slips

1. **p. 42, `W(R) < U`.** "since at all productivities `x < R`, `W(R) < U`". The intended
   statement is `W(x) < U` for `x < R`; as printed it is false, because the same paragraph shows
   `W(R) = U`. Proved: `values_W_lt_U` (`W(R) = U`, `W(x) < U` for `x < R`, `W(x) ≥ U` for
   `x ≥ R`); the printed inequality is refuted by `values_W_R_eq_U`.

2. **p. 51, `x̄ ≥ rU`.** "it would shift it up if the restriction was strengthened to `x̄ ≥ rU`,
   the reservation wage of the unemployed". At given `θ`, (2.24) shifts the job destruction curve
   by `x̄ − R − (λ/(r + λ))Φ(R)`, which by (2.15) and (2.9) equals `x̄ − rU/p`; `x̄` is a
   productivity index and `rU` is in output units. The correct condition is `x̄ > rU/p`
   (`shifts_JD_shift`). The printed condition is not sufficient: with `G = ½δ_{1/2} + ½δ_1`,
   `r = λ = 1`, `β = 1/2`, `p = 4/5`, `c = 1`, `z = 29/50`, the point `(R, θ) = (9/10, 1/5)` solves
   (2.15), `rU = 37/50 ≤ x̄ = 3/4`, yet the shift is `−7/40 < 0`
   (`shifts_JD_shift_counterexample`).

3. **(2.49)–(2.50), p. 58, aggregate capital and output.** The book prints
   `K = L(1 − u)pk∫_R^1 x dG(x)` and `Y = L(1 − u)pf(k)∫_R^1 x dG(x)`. These omit the jobs that
   have not yet been hit by a shock and are still at `x = 1`. The steady-state cross-section of
   employed jobs is `(1 − u)G(R)δ_1 + (1 − u)G|_{(R, 1]}`: it is the unique measure whose flow
   balance (new jobs at `x = 1`, shocks at rate `λ` redrawing from `G`) is stationary when `u` is
   at its steady state (`capital_crossSection`, `capital_stationary_iff`), and it has total mass
   `1 − u` (`capital_crossSection_mass`). Hence `K = L(1 − u)pk[G(R) + ∫_R^1 x dG(x)]` and
   `Y = L(1 − u)pf(k)[G(R) + ∫_R^1 x dG(x)]` (`eq_2_49_corrected`, `eq_2_50_corrected`). The
   printed formulas differ by `L(1 − u)pkG(R)` (resp. `pf(k)`), so they are wrong whenever
   `G(R) > 0` (`eq_2_49_50_printed_false`); with `G = ½δ_{1/2} + ½δ_1` and `R = 3/4` the true
   `K` is `L(1 − u)pk` and the printed one half of it (`eq_2_49_counterexample`). The printed
   `∫_R^1 x dG` is not a mean either (its weights sum to `1 − G(R)`); the mean productivity of
   employed jobs is `G(R) + ∫_R^1 x dG`. The phrase "aggregate output `F(L(1 − u), K)`" also
   ignores efficiency units (the labour input is `L(1 − u)p[G(R) + ∫_R^1 x dG]`); no aggregate
   `F` is defined in the text, so this is recorded but not formalised.

4. **p. 60, the interval `(R′, R)`.** In the paragraph on the asymmetry, `R′ > R` and the jobs
   firms "are now willing to keep" lie in `(R, R′)`, printed twice as "`(R′, R)`". No claim is
   affected (`dynamics_jump`, `dynamics_no_jump`, `dynamics_asymmetry`).

## False or imprecise claims

5. **p. 46, the slope of the job destruction curve (2.19).** "The positive slope of the job
   destruction curve in figure 2.1 is not affected by these substitutions." After substituting
   `z = ρE[w | x ≥ R]`, the left-hand side of (2.19) contains `−aE(x | x ≥ R)`,
   `a = ρβ/(1 − ρ(1 − β))`, which can fall faster than `R + (λ/(r + λ))Φ(R)` rises. With
   `G = ½δ_{1/2} + ½δ_1`, `β = 1/2`, `ρ = 2/3`, `r = λ = 1`, `c = 1`, both `(R, θ) = (2/5, 2/15)`
   and `(1/2, 1/12)` solve (2.19), so the curve has a decreasing stretch
   (`equilibrium_eq_2_19_slope_false`). The slope is positive when
   `a(E(x | x > R₂) − E(x | x > R₁)) < (r/(r + λ))(R₂ − R₁)` (`equilibrium_eq_2_19_slope`). The
   claim on p. 49 that the effects of `ρ` follow "easily" from (2.19) and (2.14) is proved under
   the hypothesis that the left-hand side of (2.19) is nondecreasing on `R < 1`
   (`statics_rho`), which holds for the point mass at `1` (`statics_rho_instance`).

6. **(2.28)–(2.29), p. 52, "unambiguously positive".** (2.28) equals
   `∫_0^R (1 − s)dG + (r/(r + λ))∫_R^1 (1 − s)dG`, which is zero for the degenerate distribution
   at `1` (and with `r = 0` only the first term remains). Positivity is proved for `r > 0` and `x̄ < 1`
   (`distribution_eq_2_28_pos`, `shifts_theta_pos`).

7. **(2.38), p. 55, "the weighted average of two numbers less than 1".** The two numbers are
   `1 − G(R)` and `Φ(R)/(1 − R)`; both are at most `1 − G(R)`, which is less than `1` only if
   `G(R) > 0`. With `G(R) = 0` and all mass at `1` the bracket is zero and `∂θ/∂λ = 0`. The sign
   result `∂θ/∂λ < 0` is proved for `G(R) > 0` (some shocks lead to destruction), with `r > 0`
   and `R < 1` (`parameters_lam_theta_neg`).

8. **p. 56, "R reaches a unique maximum at `β = η(θ)`".** The sign argument (`∂R/∂β` has the sign
   of `η(θ) − β`, `parameters_beta_signs`) gives a unique maximum only if `η(θ(β)) − β` changes
   sign once. It is proved, globally and without differentiability, for a constant elasticity
   (`q(θ) = Aθ^{−η}`, the book's benchmark): every equilibrium at `β ≠ η` has a strictly lower `R`
   than the equilibrium at `β = η` (`parameters_beta_max`, through the identity
   `H(R)^η/(1 − R) = (Ac^η/(c(r + λ)))β^η(1 − β)^{1−η}`, `parameters_beta_identity`, and
   `parameters_phi_lt`); for Cobb–Douglas matching and any `G` the maximiser exists
   (`parameters_beta_max_cd`).

## Departures and formalisation choices

9. **Existence of `(R, θ)`.** The book reads uniqueness off Figure 2.1 and does not discuss
   existence. Uniqueness is `equilibrium_unique` (for `r > 0`, `0 < β < 1`, `q` strictly
   decreasing); existence (`equilibrium_exists`) needs `q` positive and continuous with
   `q(θ) → ∞` as `θ → 0⁺`, `r > 0`, `0 < β < 1`, `c > 0` and `z < p`; every equilibrium has
   `R < 1` (`equilibrium_R_lt_one`) and `R > 0` when `z/p ≥ (λ/(r + λ))x̄`
   (`equilibrium_R_pos`). Cobb–Douglas matching satisfies the hypotheses (`equilibrium_cd`).

10. **Reading of `∫_R^1` and `G(R)`.** `G` is a probability measure `μ` with support in
    `[0, 1]`; `G(R) = μ[0, R]` (Miao's `jd_G`) and `∫_R^1` is taken over `(R, 1]`, so a job at
    exactly `R` (where the firm is indifferent, `J(R) = 0`) is destroyed. Without an atom at `R`
    the two readings coincide; the derivative results assume no atom at `R`.

11. **Comparative statics by implicit differentiation.** (2.24)–(2.25), (2.32)–(2.33),
    (2.35)–(2.36) and (2.39)–(2.40) are proved for a solution path `(R(t), θ(t))` that satisfies
    the two conditions near the base point and is differentiable there, with `q` differentiable
    and no atom of `G` at `R` (`eq_2_24_25`, `eq_2_32_33`, `eq_2_35_36`, `eq_2_39_40`); the
    existence of such a path (an implicit-function theorem) is not proved in general, but each set
    of hypotheses is shown to be satisfiable by an explicit example (`shifts_instance`,
    `parameters_instance_r`, `parameters_instance_lam`, `parameters_instance_beta`). The signs are
    then proved for every solution of the linear system, which has exactly one solution
    (`shifts_linear`). The effects of `p`, `z`, an additive shift and mismatch are proved globally
    by comparing two equilibria (`statics_p`, `statics_z`, `statics_additive`,
    `statics_mismatch`).

12. **The Beveridge curve with endogenous `R` (p. 47).** The book assumes that "the direct effect
    of `θ` through the matching function dominates". It is made explicit: the curve slopes down
    exactly when `λG(R(θ))/(θq(θ))` falls with `θ` (`flows_beveridge_downward`).

13. **Strictness conditions.** The steady-state fall in unemployment with `p` needs
    `λG(R) > 0` (otherwise `u = 0` before and after) (`statics_p`, `statics_z`); the productivity
    effect needs `z > 0`, as in Chapter 1; `R` rises strictly with `r` at given `θ` only if
    `λ > 0` and `Φ(R) > 0`, and falls strictly with `λ` only if `Φ(R) > 0` (`equilibrium_R_r`,
    `equilibrium_R_lam`); `∂R/∂h > 0` uses `0 < η < 1`, `β > 0` (`shifts_R_pos`).

14. **§2.5 dynamics.** The dynamics with the cross-sectional distribution of productivity as a
    state, the derivation that `R`, `θ` and `w(x)` are jump variables at their new steady state,
    and the saddle-path claim for `(u, R, θ)` are beyond the text and deferred. The book's
    assertion that `R(t) = R′`, `θ(t) = θ′` for `t ≥ 0` is a hypothesis of `dynamics_u_path`,
    shown satisfiable by `dynamics_jump_instance`; the jump of unemployment is derived from the
    steady-state cross-section of `capital_crossSection` (`dynamics_destroyed`).

15. **Value equations.** (2.4)–(2.7) are the stationary forms of the continuous-time asset
    equations and are taken as hypotheses (as in the book); `values_solution_exists` shows that,
    given (2.15), they have the solution with `J(x) = (1 − β)p(x − R)/(r + λ)`. They are imposed
    for all `x` (the value of continuing at `x` and following the reservation rule thereafter),
    which the reservation property needs for `x < R`.
