# Source map

Heer and Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer, 2024),
Chapter 6, printed pages 311–368. All names are in the namespace `HM.SimulationMethods`.
Departures and printed errors are in [corrections](corrections.md).

## §6.1 Introduction (pp. 311–312)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 311–312 | overview of the chapter | narrative, not formalised |

## §6.2.1 Motivation (pp. 312–319) — `FiniteHorizon`, `ExtendedPath`

| Source | Claim | Lean |
| --- | --- | --- |
| (6.1a)–(6.1c), p. 312 | resource constraint, Euler equations, `K_{T+1} = 0` | `fhCons`, `fhObj`; (6.1b) as a marginal rate: `eq_6_1b_iff` |
| (6.2a)–(6.2b), p. 313 | CRRA utility and `f(K) = (1 − δ)K + K^α` | `crraU`, `crraU'`, `cdF`, `cdF'`, `fh_crra_hasDerivAt`, `fh_cd_hasDerivAt` |
| (6.2), p. 313 | the instance is strictly concave / concave | `fh_bernoulli`, `fh_crra_tangent_strict`, `fh_crra_u'_pos`, `fh_cd_tangent` |
| (6.3), p. 313 | `T` equations in `T` unknowns determining the optimal path | `eq_6_3_unique` (a solution with positive consumption is the unique optimum), from `fh_first_order_le`, `fh_euler_optimal`, `fh_euler_unique`; existence not claimed, not formalised |
| p. 313 | starting vector `K_t = φR₀` ensures positive consumption | corrected: `fh_initial_C0`, `fh_initial_CT`, `fh_initial_Ct_iff`; counterexample `fh_initial_counterexample` (corrections 4) |
| pp. 313–314 | negative consumption replaced by a small number; Fig 6.1, Ramsey2.g | numerical procedure / figure, not formalised |
| (6.4), p. 315 | stationary capital stock | `kBar`, `eq_6_4` (and uniqueness) |
| p. 315 | replace terminal value `0` by `K̄`; the extended path for the deterministic model | `eq_6_7_unique` with constant `Z_s` |
| p. 315 | small `K₀`: `K_t = φR₀` gives `C_T < 0`; `K_t = K̄` gives `C₀ < 0` | `fh_small_K0_CT_neg`, `fh_small_K0_C0_neg` |
| p. 315 | homotopy in `K₀` | numerical strategy, not formalised |
| p. 315, p. 317 | for `T → ∞` the solution approaches the saddle path (turnpike) | beyond the text, deferred |
| p. 316 | Fig 6.2, `T = 400` vs `420`, runtimes | numerical, not formalised |
| (6.5), p. 317 | stochastic Euler equation | the per-node equation is (6.7a); see `eq_6_7_unique` |
| (6.6), p. 317 | AR(1) for `z_t` | `ep_ar1_iterate` |
| p. 317 | `z_{t+s} = ρˢz_t + Σρⁱε`, `E_tz_{t+s} = ρˢz_t` | corrected: `ep_ar1_iterate`, `ep_ar1_condexp`; printed formula refuted `ep_printed_forecast_false` (corrections 1) |
| (6.7a)–(6.7b), p. 317 | the extended path system of `T` equations | corrected range: `eq_6_7_unique`, `eq_6_7_count` (corrections 1–2) |
| p. 318 | keep only `K_{t+1}`, roll forward; Ramsey4.g, Fig 6.3 | algorithmic/numerical, not formalised |
| p. 319 | the solution depends only on the first moment (certainty equivalence) | `ep_certainty_equivalence` |
| p. 319 | Gauss–Hermite accuracy check, residual sizes | numerical, not formalised |

## §6.2.2 The general algorithm (pp. 319–321) — `ExtendedPath`

| Source | Claim | Lean |
| --- | --- | --- |
| (6.8a)–(6.8c), p. 320 | canonical model, VAR(1) shocks | `ep_var_iterate` |
| p. 320 | `z_t → 0` if `σ = 0` or no innovations (eigenvalues inside the unit circle) | the path `Rˢz_t`: `ep_certainty_equivalence`; convergence of `Rˢ` is Ch 16 (`HMDifferenceEquations.var_mean_tendsto`), not restated |
| (6.9), p. 320 | deterministic steady state; local convergence from §3.2 | not formalised here (Ch 3) |
| Algorithm 6.2.1, p. 320–321 | Steps 1–2.3 | Step 2.1: `ep_var_iterate`, `ep_certainty_equivalence`; Step 2.2 count: `algorithm_6_2_1_count` (corrections 3) |
| p. 321 | `y_{t+T} = ȳ` would give more equations than unknowns | `algorithm_6_2_1_more_equations` |
| footnote 4, p. 320 | third moments unnecessary (certainty equivalence) | `ep_certainty_equivalence` |

## §6.2.3 Benchmark business cycle model (pp. 321–323) — `ExtendedPath`

| Source | Claim | Lean |
| --- | --- | --- |
| (6.10a)–(6.10d), p. 322 | reduced system | used in `eq_6_11a_iff`, `eq_6_11b_iff` |
| p. 322 | `T = 150`: 600 unknowns | `eq_6_11_count` |
| (6.11a) | static condition with `c` eliminated | `epCons`, `eq_6_11a_iff` |
| (6.11b) | Euler equation with `c`, `λ` eliminated | `eq_6_11b_iff` |
| (6.11a)–(6.11c) | `2T` equations in `2T` unknowns | `eq_6_11_count` |
| pp. 322–323, Table 6.1, Fig 6.4 | simulations, residuals, moments, runtimes | numerical, not formalised |

## §6.2.4 Small open economy (pp. 323–335) — `SmallOpenEconomy`

| Source | Claim | Lean |
| --- | --- | --- |
| (6.12), p. 325 | capital accumulation with adjustment costs | `eq_6_19f` (scaled) |
| (6.13), p. 325 | flow budget | `soe_discounted_budget`, `soe_discounted_budget_eq` |
| p. 325 | no-Ponzi condition | hypotheses of `eq_6_14`, `eq_6_14_iff` |
| (6.14), p. 326 | intertemporal solvency | `soeDisc`, `soeDisc_pos`, `eq_6_14`, `eq_6_14_iff`, `eq_6_14_iff_expectation` |
| Lagrangian, (6.15a)–(6.15e), pp. 326–327 | first-order conditions | `soe_ghh_partials` (derivatives); scaled: `eq_6_19a`, `eq_6_19b`, `eq_6_19c`, `soe_sdf_scaling`, `eq_6_19de_integrand` |
| (6.16)–(6.18), p. 327 | Cobb–Douglas, GHH, Jermann `Φ` | `ghhU`; `Φ` is Ch 5's `HM.WeightedResiduals.adjPhi` |
| p. 327 | GHH excludes the income effect on labour | `eq_6_19b`, `soe_hours_unique` |
| (6.19a)–(6.19g), p. 328 | scaled system | `eq_6_19a`, `eq_6_19b`, `eq_6_19c`, `eq_6_19de_integrand`, `eq_6_19f`, `eq_6_19g` |
| p. 329 | `φ₁ = (a+δ−1)^κ`, `φ₂ = (a+δ−1)κ/(κ−1)`, `i = (a+δ−1)k`, `q = 1` | `soe_phi_calibration` (from Ch 5's `eq_5_63`) |
| (6.20a)–(6.20c), p. 329 | balanced growth path | `eq_6_20a`, `eq_6_20b`, `eq_6_20c` |
| p. 329 | `b` and `c` indeterminate; `b = 0 ⇒ c = y − i` | `soe_bgp_indeterminate` |
| p. 330 | unit root: `λ_{t+1}/λ_t = 1` under perfect foresight | `soe_unit_root` |
| p. 330 | roots of the linearised system (stated "without proof") | beyond the text, deferred |
| pp. 330–331 | `b_T = b_{T−1}`; reduction to `3T` unknowns | `soe_count` (corrections 5) |
| pp. 331–332 | rate shock with `b_1 = 0`: no impact effect; `L_1 = L` | `soe_rate_shock_b_zero`, `soe_hours_unique` |
| Figs 6.5–6.6, Table 6.2, calibration | impulse responses, moments | numerical, not formalised |
| p. 334 | debt-elastic rate `r_t = r + ψ(e^{b−b_t} − 1)` | `soe_debt_elastic` |
| pp. 334–335 | sensitivity to `ψ`, residuals | numerical, not formalised (corrections 9) |

## §6.2.5 Conclusion (pp. 335–336)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 335–336 | summary | narrative, not formalised |

## §6.3.1 Motivation (pp. 336–341) — `GSS`

| Source | Claim | Lean |
| --- | --- | --- |
| (6.21a)–(6.21c), p. 336 | stochastic growth model | `gssSim` (simulation of (6.21a)) |
| (6.22a)–(6.22c), p. 337 | one policy function suffices | `gss_policy_capital_consumption`, `gss_marginal_utility_policy` |
| (6.23), p. 337 | complete quadratic consumption policy | `gssBasis` |
| (6.24), p. 338 | simulation step | `gssSim`, `eq_6_24` |
| (6.25), p. 338 | `m`-node residual | `gssResidual` (corrections 10) |
| p. 338 | one-node Monte Carlo residual | `gss_one_node_residual` |
| (6.26), p. 339 | Gauss–Hermite residual | `eq_6_26` (from Ch 5's `res_gauss_hermite`; corrections 11) |
| (6.27), p. 339 | nonlinear least squares | definition only; no claim (genetic-search fitness in `gss_genetic_elitism`) |
| (6.28), p. 339 | OLS update | `eq_6_28_optimal`, `eq_6_28_normal`; exact solutions are fixed points `gss_exact_is_fixed_point` |
| p. 340 | damping `ψb₁ + (1 − ψ)b₀` | `eq_6_31_fixed_iff`, `eq_6_31_step` |
| (6.29), p. 340 | fixed-point equation | `eq_6_28_normal` (fixed point ⇔ normal equations at `b`) |
| p. 340 | analytic solution for `η = δ = 1` | `gss_analytic_solution` |
| p. 340 | genetic search initialisation (GSearch1.m) | Ch 15 algorithm; `gss_genetic_elitism`; no convergence claim |
| p. 340 | 54 implementations; 13 = 7 + 1 + 5 | `gss_implementation_count` |
| Table 6.3, pp. 340–341 | which runs succeed | numerical, not formalised |

## §6.3.2 The general algorithm (pp. 341–345) — `GSS`

| Source | Claim | Lean |
| --- | --- | --- |
| Algorithm 6.3.1, p. 342 | GSS steps | Step 2: `gssSim`, `gssResidual`; Step 2.3 (OLS case): `eq_6_28_optimal`; no convergence claim |
| (6.30), p. 342 | flexible functional form | instances `gssBasis`, `gssNet` |
| p. 343 | Chebyshev not orthogonal on the ergodic set; multicollinearity of monomials | qualitative, not formalised |
| p. 343 | complete polynomials vs tensor products | `gss_basis_counts` |
| p. 344 | LLN: simulated moments converge in probability | `gss_moments_in_probability` (ergodic system), `gss_harris_in_probability` (positive Harris chain) |
| p. 344 | literature values of `T`; choice of `T` | not formalised |
| p. 344 | nonlinearity of the regression; no guarantee of stability | no claim to prove |
| (6.31), p. 345 | damped update | `eq_6_31_fixed_iff`, `eq_6_31_step` |
| p. 345 | normalisation: mean zero, unit variance | `gss_normalise` |
| p. 345 | truncated PCA, LAD (Num_Stab_Approx.m) | Ch 12 / code, not formalised |

## §6.3.3 Benchmark business cycle model (pp. 345–349) — `GSS`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 345–346 | complete monomial basis with 6, 10, 15 elements | `gss_basis_counts` |
| p. 346 | sigmoid network with 8 and 16 parameters | `gssNet`, `gss_net_param_count` |
| p. 346 | Gauss–Hermite Euler residual | `eq_6_26` |
| p. 346–347 | least-squares problem, update (6.31), stopping rule, `ε = ψ·10^{−4−d}` | `eq_6_28_optimal`, `eq_6_31_fixed_iff`; stopping rule not formalised |
| p. 348 | ratio of residuals "from approximately 2 to 0.25" | corrected: `gss_table_6_4_ratios` (corrections 7) |
| Tables 6.4–6.5, timings | numerical, not formalised | — |

## §6.3.4 Limited participation model (pp. 349–360) — `LimitedParticipation`

| Source | Claim | Lean |
| --- | --- | --- |
| (6.32), p. 351 | bank profit | `eq_6_32` |
| (6.33)–(6.35), p. 351 | technology, producer profit | `lp_output_partials` |
| (6.36a)–(6.36b), p. 351 | producer FOCs; zero profits | `eq_6_36` |
| (6.37), p. 351 | money growth process | used through `µ`; not separately formalised |
| (6.38)–(6.39), pp. 351–352 | CIA constraint, budget | `eq_6_44`, `eq_6_45` |
| (6.40), p. 352 | GHH utility | same form as `ghhU`; FOCs below |
| p. 352 | objective with `β^t` | slip (corrections 12) |
| (6.42a) | marginal utility vs shadow price | `eq_6_42a` |
| (6.42b) | labour supply | `eq_6_42b` |
| (6.42c)–(6.42e) | Euler equations | `eq_6_42cde` |
| (6.42f) | KKT complementarity | `eq_6_42f` |
| (6.43), p. 353 | wage bill | `eq_6_43` |
| (6.44a)–(6.44c), p. 354 | CIA constraint, `m' = µm/(aπ)` | `eq_6_44` |
| (6.45a)–(6.45c), p. 354 | resource constraint from the budget | `eq_6_45`, `eq_6_45_scaled` |
| (6.46a) | `π = µ/a` | `eq_6_46a` |
| (6.46b) | `y/k` | `eq_6_46b` |
| (6.46c) | Fisher equation | `eq_6_46c` |
| (6.46d) | `ξ = λ(q − 1)` | `eq_6_46d` |
| pp. 354–355 | CIA binds iff `q > 1` iff `µ > βa^{1−η}` | `lp_cia_binds_iff` |
| (6.46e), p. 355 | `L^ν = (1/q)((1−α)/θ)(y/L)` | `eq_6_46e` |
| p. 355 | `y/L` a function of `y/k`; money not superneutral | `lp_yL_of_yk`, `lp_not_superneutral` |
| Table 6.6 | calibration | numerical, not formalised |
| pp. 355–356 | 13 endogenous variables; 3 policy functions | `lp_count`; 21 parameters: `gss_basis_counts` |
| pp. 356–357 | solution procedure | `lp_hours_from_wagebill`, `eq_6_36` (`q`, `r`), `lp_cia_solution` (consumption case split), `eq_6_45_scaled` |
| p. 357 | residuals `u_{it}`, truncated PCA, 587 iterations | numerical, not formalised |
| Fig 6.7, Table 6.7, pp. 358–360 | liquidity vs anticipated-inflation effects, moments | numerical, not formalised |

## §6.3.5 Conclusion (pp. 360–361)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 360–361 | summary | narrative, not formalised |

## Problems (pp. 362–368) — `Problems`

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 6.1 | re-solve with the unreduced system (6.10) | computational, not formalised (the reduction is `eq_6_11a_iff`, `eq_6_11b_iff`) |
| Problem 6.2 | decentralised economy implies (6.19) | `problem_6_2_budget` (printed budget refuted: `problem_6_2_budget_printed`, corrections 6), `problem_6_2_payout`, `problem_6_2_hours`, `problem_6_2_firm_capital`; with `eq_6_19a`–`eq_6_19g` |
| Problem 6.3 | interest-rate shocks, simulation | computational, not formalised |
| Problem 6.4, part 1 | FOCs with preference shock, stationary system, extended path | `problem_6_4_partials`, `problem_6_4_labour`, `problem_6_4_euler`, `problem_6_4_supply_shift`; (6.11a) form: `eq_6_11a_iff` with `θ = θ_t` |
| Problem 6.4, parts 2–3 | simulations, HP filter | computational, not formalised |
| Problem 6.5, part 1 | household FOCs and equilibrium conditions | `problem_6_5_partials`, `problem_6_5_ces_homogeneous`, `problem_6_5_euler_thm` |
| Problem 6.5, part 2 | balanced growth equations | `problem_6_5_growth`, `problem_6_5_bgp_euler` |
| Problem 6.5, parts 3–5 | solve, tax experiments, transition | computational / qualitative, not formalised (corrections 15) |
| Problem 6.6, part 1 | FOCs of household and firm | `problem_6_6_mrs`, `problem_6_6_home_factor_ratio`; market firm: `eq_6_36` form |
| Problem 6.6, part 2 | dynamic system | through the part-1 conditions; not assembled as one system |
| Problem 6.6, part 3 | steady state, calibration of `a` and `θ` | `problem_6_6_steady_state`, `problem_6_6_calibrate_a`, `problem_6_6_calibrate_theta` |
| Problem 6.6, part 4 | static block solvable given `K_t`, `L_{Mt}` | partly: the home factor ratio `problem_6_6_home_factor_ratio`; existence of the full solution not formalised |
| Problem 6.6, parts 5–6 | GSS solution, simulations | computational, not formalised (corrections 16) |
