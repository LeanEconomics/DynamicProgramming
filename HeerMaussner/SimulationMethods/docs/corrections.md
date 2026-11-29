# Corrections and departures

Heer and Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer, 2024),
Chapter 6. Each item gives what the book prints, what is true, and the Lean names. Page numbers
are the printed ones.

## Errors in the text

1. **AR(1) forecasts, p. 317 (and (6.7a)).** The text prints
   `z_{t+s} = ρ_zˢ + Σ_{i=0}^{s−1} ρ_zⁱε_{t+s−i}` and `E_t z_{t+s} = ρ_zˢ`; the factor `z_t` is
   missing. The correct statements are `z_{t+s} = ρˢz_t + Σ_{i<s} ρⁱε_{t+s−i}` (`ep_ar1_iterate`)
   and `E_t z_{t+s} = ρˢz_t` (`ep_ar1_condexp`, with conditionally mean-zero innovations).
   Counterexample: `z_t = 0`, `ρ = 1/2`, `s = 1` (`ep_printed_forecast_false`). The last factor
   of (6.7a), `αe^{ρ_z^{s+1}}K^{α−1}_{t+s+1}`, has the same slip; `eq_6_7_unique` uses the
   general TFP path `Z_s` (with `Z_s = e^{ρˢz_t}`).
2. **(6.7a)–(6.7b), p. 317, equation count.** (6.7a) is stated for `s = 0, …, T − 1`, which with
   (6.7b) gives `T + 1` equations, but the text speaks of "a system of `T` equations that
   determines `{K_{t+s}}_{s=1}^T`" (the last Euler equation also involves `K_{t+T+1}`). With
   (6.7a) for `s = 0, …, T − 2`, as in (6.11b), the system is square (`eq_6_7_count`); this is
   the system whose solution is the unique optimum (`eq_6_7_unique`).
3. **Algorithm 6.2.1, Step 2.2, p. 321.** The system is described as "`T(n(x) + n(y))`
   equations" in `{x_{t+s}}_{s=1}^T` and `{y_{t+s}}_{s=0}^T`. With the terminal condition
   `x_{t+T} = x̄` it has `T(n(x) + n(y)) + n(x)` equations and `Tn(x) + (T + 1)n(y)` unknowns, so
   it is square only when `n(x) = n(y)` (`algorithm_6_2_1_count`). The application (6.11) drops the
   last Euler equation to obtain a square system (`eq_6_11_count`). The remark that also imposing
   `y_{t+T} = ȳ` gives more equations than unknowns is correct (`algorithm_6_2_1_more_equations`).
4. **Starting values, p. 313.** "To ensure positive consumption at the initial vector, we choose
   … `K_t = φ(K₀^α + (1 − δ)K₀)`." This gives `C₀ = (1 − φ)R₀ > 0` and `C_T > 0`
   (`fh_initial_C0`, `fh_initial_CT`), but for `1 ≤ t < T` it gives `C_t = (φR₀)^α − δφR₀`, which
   is positive iff `δ(φR₀)^{1−α} < 1` (`fh_initial_Ct_iff`). Counterexample: `α = 1/2`, `δ = 1`,
   `K₀ = 16`, `φ = 1/2` give `R₀ = 4` and `C_t = √2 − 2 < 0` (`fh_initial_counterexample`).
5. **Small open economy, p. 331, equation count.** The unknowns `λ_t`, `{k_{t+s}}_{s=1}^{T−1}`,
   `{b_{t+s}}_{s=1}^{T−1}`, `{q_{t+s}}_{s=0}^{T}` are `3T`, but (6.19f)–(6.19g) for
   `t, …, t + T − 1` and (6.19d) for `t, …, t + T` are `3T + 1` equations. With (6.19d) for
   `t, …, t + T − 1` the count is `3T` (`soe_count`).
6. **Problem 6.2, p. 362, consumer budget.** The constraint is printed
   `B_{t+1} − B_t + v_t(S_{t+1} − S_t) = w_tA_tL_t + (1 + r_t)B_t + d_tS_t − C_t`: `B_t` appears both
   on the left and, through `1 + r_t`, on the right. With the firm's identities it gives
   `B' − B = TB + rB + B`, which agrees with (6.13) only if `B = 0`
   (`problem_6_2_budget_printed`). The corrected budget, with `r_tB_t` on the right, aggregates to
   (6.13) (`problem_6_2_budget`).
7. **p. 348, Table 6.4 comparison.** "The ratio of the Euler equation residual of the former
   [neural net, `N = 4`] to the latter [degree `d = 2`] ranges from approximately 2
   (`T = 20,000`) to 0.25 (`T = 10,000`)." From the printed table the ratios are
   `1.424/5.613 ≈ 0.25` (`T = 10,000`), `3.227/16.00 ≈ 0.20` (`T = 20,000`) and
   `3.570/6.565 ≈ 0.54` (`T = 50,000`): the network is always the more accurate and the ratio is
   never near 2 (`gss_table_6_4_ratios`, exact arithmetic on the printed entries).
8. **(6.19c), p. 328, `κ = 0`.** The book allows `κ ∈ ℝ_{≥0} \ {1}`, but for `κ = 0` the function
   (6.18) is linear, (6.15c) fixes `q = 1/φ₁` and does not determine `i`, and `(φ₁q)^{1/κ}` is
   undefined. `eq_6_19c` assumes `κ > 0` (and `q > 0`).

## Slips recorded without a theorem

9. **p. 335.** "These differences are not very sensitive to the choice of the value of the
   parameter `ψ`, unless `ψ` is not close to zero. In this case, the feed-back effect ceases to
   work": the example that follows (`ψ = 0.000742`, close to zero) shows the intended phrase is
   "unless `ψ` is close to zero".
10. **(6.25), p. 338.** The sum runs to `n`; the nodes are `j = 1, …, m` (`gssResidual`).
11. **(6.26), p. 339.** The nodes are written `ρ_zz_t + √2σ_zx_j^{GH}`; the scale is the innovation's
    `σ_ε` of (6.21c), as on p. 346 (`eq_6_26` uses the innovation's `σ`).
12. **p. 352.** The household's objective is printed `E_t Σ_s β^t u(C_{t+s}, L_{t+s})`; the
    discount factor is `β^s`.
13. **p. 354.** "There are no shocks so that `z_t` and `û_t` approach their limits": `û_t` should be
    `µ̂_t`.
14. **p. 334.** "dept elastic" for "debt elastic".
15. **Problem 6.5, pp. 364–365.** The calibration lists "`η = 2.0`, `θ = 0.5`, `η = 0.97`": the second
    `η` is `β`. The production function is written `F(k, nh)` for `F(k, lh)`. The tax rates are
    `τ_l`, `τ_k` in the accumulation equation but `τ_w`, `τ_r` in the government budget and the
    calibration (`problem_6_5_bgp_euler` uses `τ_r`).
16. **Problem 6.6, p. 367.** The Lagrangian contains `D_{M,t+1}` (should be `D_{M,t+s}`) and
    `X_{t+s}` in the home technology (should be `Z_{H,t+s}`).

## Departures

17. **Expectations.** The book's first-order conditions involve `E_t`. The scaling results
    (`eq_6_19de_integrand`, `eq_6_42cde`, `soe_sdf_scaling`) are proved state by state, which
    gives the equivalence of the conditions with expectations by linearity. The forecast
    `E_t z_{t+s}` is a genuine conditional expectation (`ep_ar1_condexp`); the solvency condition
    is proved for a deterministic rate path and, with expectations, for a known rate path
    (`eq_6_14_iff_expectation`), as the text assumes ("the household knows its time path").
18. **The finite-horizon optimum.** The book says (6.3) "is a system of `T` nonlinear equations in
    the `T` unknown capital stocks". We prove that a solution with positive consumption is the
    unique maximiser (`fh_euler_optimal`, `fh_euler_unique`, `eq_6_3_unique`); existence is not
    claimed by the book and is not proved. The tangent inequalities replace the concavity
    hypotheses; CRRA strict concavity (`η ≠ 1`) is proved by Bernoulli's inequality
    (`fh_bernoulli`, `fh_crra_tangent_strict`).
19. **Beyond the text, deferred.** The extended-path turnpike (as `T → ∞` the solutions with
    terminal value `K̄` converge to the infinite-horizon saddle path, p. 315 and p. 317), and
    the saddle-path claims for the small open economy ("one root equal to unity, one root between
    zero and one and two roots outside the unit circle", p. 330, stated "without proof").
