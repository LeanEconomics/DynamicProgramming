# Source map: Ljungqvist and Sargent, Chapter 9 (Overlapping Generations)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 9, printed pp. 331–378. All Lean names are in the namespace
`LS.OverlappingGenerations`; names from the dependency `AKMMWelfare` (namespace `AKMM.Welfare`)
are marked *(AKMM)*. Departures and printed errors are in [corrections](corrections.md).

The chapter text (§§9.1–9.10) is followed by the end-of-chapter exercises 9.1–9.13.

Conventions (corrections, items 10–11): book indexing; period-1 free disposal with a transfer `T`
to the initial old (`lsT0Equilibrium`); the value of money `ν = 1/p`, with `ν ≡ 0` the
nonmonetary equilibrium `p = +∞`.

## §9.1–§9.2.2 Endowments, preferences, time-0 trading

| Source | Claim | Lean |
|---|---|---|
| (9.1.1a)–(9.1.1b), p. 332 | Utility `u(cᵢⁱ) + u(c_{i+1}ⁱ)`; initial old `u(c₁⁰)` | `lsHouseholdOpt`, `lsT0Equilibrium` (initial old: `ls_initial_old`) |
| p. 332 | Endowments only when alive | `lsT0Equilibrium` (`yy`, `yo`) |
| §9.2, p. 332 | Clearinghouse; excess supply only at `t = 1` | `lsT0Equilibrium` (free disposal at `t = 1`) |
| (9.2.1), p. 333 | Time-0 budget constraint | `lsHouseholdOpt` |
| (9.2.2a)–(9.2.2c), p. 333 | First-order conditions | `eq_9_2_2` (necessary), `ls_opt_of_foc` (sufficient), `ls_concave_tangent`, `ls_budget_binds`, `ls_householdOpt_normalise`, `ls_strictMonoOn_of_deriv`; log instance `ls_log_hyps` |
| (9.2.3), p. 333 | Feasibility | `lsFeasible`, `eq_9_2_3_of_equilibrium` |
| p. 333 | Stationary allocation | `lsStationary` |
| (9.2.4), p. 333 | Endowment `(1 − ε, ε)` | `lsYoungEndow`, `lsOldEndow` |
| p. 333 | Equilibrium H | `ls_equilibriumH`, `ls_equilibriumH_log`, `lsHOld` |
| p. 334 | (9.2.3) strict at `t = 1` in H | `ls_equilibriumH_slack` |
| p. 334 | Equilibrium L, `α = u′(ε)/u′(1 − ε) > 1` | `ls_equilibriumL`, `ls_equilibriumL_log`, `ls_alphaL_gt_one` |
| §9.2.2, p. 334 | H Pareto dominates L | `ls_H_dominates_L` |
| p. 334 | Giveaway to the initial old costs nothing | `ls_H_giveaway` |
| p. 334 | L violates the finite-value hypothesis of the first welfare theorem | `ls_L_infinite_value` |
| footnotes 1–2, p. 334 | Literature | not formalised (narrative) |
| footnote 3, p. 334 | Finite-horizon counterpart | not formalised (remark, no finite-horizon model in the text) |

## §9.2.3–§9.2.4 Offer curves and computing equilibria

| Source | Claim | Lean |
|---|---|---|
| (9.2.5a)–(9.2.5b), p. 335 | The offer curve | `eq_9_2_5`; log: `ls_log_household`, `ls_log_saving`, `ls_log_argmax_iff`, `ls_log_prod_le`, `ls_log_saving_eq` |
| Figures 9.2.1–9.2.4 | Offer curve, Gale's machine, tree, government | not formalised (figures; their claims below) |
| footnote 4, p. 335 | Offer curve meets feasibility at H | `ls_example5_equilibrium` with `α₁ = 1` (log) |
| (9.2.6a)–(9.2.6b), p. 336 | Gale's difference equations | `eq_9_2_6` |
| p. 336 | Prices from `qᵢ⁰ = u′(cᵢⁱ)` | **corrected**: `ls_gale_price`; counterexample `ls_gale_price_counterexample` |
| footnote 5, p. 336 | (9.2.6b) with equality includes a giveaway | `lsT0Equilibrium` with `T` |
| Example 1, p. 337 | `c₁⁰ = y₁⁰`; any `c₁¹` between the intersections is an equilibrium; all but one converge to L | `ls_initial_old`; log case: `ls_example5_equilibrium`, `ls_example5_tendsto` (general offer curves: not formalised, graphical) |
| footnote 6, p. 337 | Durable asset avoids throwing goods away | §9.4 (`ls_prop_T0_to_money`) |
| Example 2, pp. 337–338 | Endowment at `+∞`: unique equilibrium `qₜ⁰ = 1` | `lsEx2Equilibrium`; **corrected**: `ls_example2_unique`, `ls_example2_exists`, counterexample `ls_example2_printed`; `ls_prices_ge_pow` |
| Example 3, p. 338 | Tree: budget of the initial old, feasibility `1 + d` | `lsTreeEquilibrium`, `lsT0EquilibriumD`, `ls_T0_eq_D_zero`, `ls_log_equilibrium_of_alpha` |
| p. 339 | Two stationary candidates `α < 1 < α` | `ls_tree_roots`, `ls_stationary_quad`; quadratics: `ls_quad_two_roots`, `ls_quad_one_root`, `ls_quad_no_root` |
| p. 339 | Unique equilibrium, stationary with `α < 1` | `ls_tree_unique`, `ls_tree_exists` |
| p. 339 | Tree price `p = d/(R − 1)` | **corrected** normalisation: `ls_tree_price` |
| (9.2.7), p. 340 | Log recursion with the tree | `eq_9_2_7`, `eq_9_2_8_iff`, `ls_recursion_mob` |
| Example 4, p. 340 | Two stationary `α > 1`; continuum converging to the higher `α` | `ls_govt_stationary_gt_one`, **corrected**: `ls_govt_two`, `ls_govt_threshold`, `ls_govt_peak_unique`, `ls_govt_none`; `ls_govt_continuum`, `ls_govt_converge` |
| p. 340 | No endowment has infinite value when `α > 1` | not formalised (remark; the equilibria are exhibited by `ls_govt_continuum`) |
| Example 5, p. 340 | Log offer curve `cᵢⁱ = ½(1 − ε + αᵢε)`, `c_{i+1}ⁱ = cᵢⁱ/αᵢ` | `ls_log_household`, `ls_log_equilibrium_iff` |
| (9.2.8)–(9.2.9), p. 340 | Feasibility and the difference equation | `eq_9_2_8_iff`, `ls_eq_9_2_9_mob`, `ls_alpha_mob`, `lsAlpha` |
| p. 341 | `αᵢ = 1` is an equilibrium | `ls_example5_equilibrium` (`α₁ = 1`), `ls_equilibriumH_log` |
| p. 341 | Any `α₁ ≥ 1` is an equilibrium | **corrected** (`α₁ ≤ (1 − ε)/ε` needed): `ls_log_alpha_ge_one`, `ls_example5_alpha1_le`, `ls_example5_above_theta`, `ls_example5_equilibrium`, `lsPricesOf`, `ls_pricesOf_alpha` |
| p. 341 | `α₁ < 1`: "tail unbounded negative" | **corrected**: `ls_example5_below_one`; counterexample `ls_example5_tail_counterexample` |
| p. 341 | Limit `(1 − ε)/ε = u′(ε)/u′(1 − ε)` | `ls_example5_tendsto`, `ls_example5_theta_eq` |
| p. 341 | `α = 1` unstable, autarky stable | `ls_example5_stability` |
| (all log examples) | Möbius dynamics `a ↦ r + s − rs/a` | `lsMob`, `ls_mob_sub_s`, `ls_mob_sub_r`, `ls_mob_sub_self`, `ls_mob_fixed_r`, `ls_mob_fixed_s`, `ls_mob_fixed_iff`, `ls_mob_const`, `ls_mob_lower`, `ls_mob_between`, `ls_mob_strictMono`, `ls_mob_tendsto`, `ls_mob_hits_nonpos`, `ls_mob_unstable_r`, `ls_mob_stable_s` |
| footnote 7, p. 338 | Lucas tree (Ch. 13) | not formalised (reference) |

## §9.3–§9.4 Sequential trading and money

| Source | Claim | Lean |
|---|---|---|
| §9.3, p. 342 | Sequential trading in a durable asset | §§9.4–9.6 below |
| (9.4.1)–(9.4.3), p. 342 | Budget constraints with money | `lsMoneyBudget`, `lsMoneyOpt` |
| (9.4.4), p. 343 | Consolidated budget; identical with (9.2.1) at `α = p_{i+1}/pᵢ` | `eq_9_4_4`, `ls_9_4_4_iff_9_2_1`, `ls_money_budget_iff` (with `mᵢⁱ ≥ 0`) |
| p. 343 | Nominal price sequence; equilibrium with valued fiat money | `lsMoneyEquilibrium`, `lsMonetary`, `ls_money_feasible` |
| p. 343 | Nonmonetary equilibrium `pₜ = +∞` | `ls_nonmonetary_equilibrium` |
| (9.4.5)–(9.4.6), p. 343 | Saving function; equilibrium conditions | `ls_log_money_opt`, `ls_moneyOpt_iff_householdOpt`, `ls_log_monetary_iff` |
| (9.4.7), p. 344 | Log difference equation | `eq_9_4_7`, `ls_log_monetary_iff` |
| (9.4.8), p. 344 | All positive solutions | `eq_9_4_8` (`c ≥ 0`, item 8) |
| p. 344 | `c = 0` unique stationary; `c > 0` higher prices, value of money `→ 0` | `ls_9_4_8_stationary`, `ls_9_4_8_higher` |
| footnote 8, p. 344 | Chapter 2 appendix | not formalised (reference) |
| Proposition, p. 344 | Time-0 equilibrium with `c₁¹ < y₁¹` ⇒ monetary equilibrium | `ls_prop_T0_to_money` |
| Proposition, p. 345 | Monetary equilibrium ⇒ time-0 equilibrium with transfer `y₁¹ − c₁¹` | `ls_prop_money_to_T0` |

## §9.5 Deficit finance

| Source | Claim | Lean |
|---|---|---|
| (9.5.1)–(9.5.2), p. 345 | Money growth finances `d = g − τ₁ − τ₂`; `p = +∞` means `g = τ₁ + τ₂` | `lsDeficitEquilibrium`, `eq_9_5_2` |
| (9.5.3), p. 345 | Saving function; log case | `eq_9_5_3_log` |
| p. 346 | Definition of equilibrium | `lsDeficitEquilibrium` |
| (9.5.4a)–(9.5.4b), p. 346 | Difference equation in `Rₜ` | `eq_9_5_4`, `ls_deficit_of_9_5_4` |
| (9.5.5a)–(9.5.5b), p. 347 | Stationary solutions | `eq_9_5_5`, `ls_laffer_quad` |
| p. 347 | Log `f(R)` and the Laffer curve | `ls_laffer_identity`, `ls_laffer_max` |
| p. 347 | "If one solution, then at least two" | **corrected**: `ls_laffer_two`, `ls_laffer_peak_unique`, `ls_laffer_none`; counterexample `ls_laffer_counterexample` |
| Figure 9.5.1 | The Laffer curve | not formalised (figure; peak `ls_laffer_max`) |
| p. 347 | Continuum of solutions, all but one `→ R̲`; bad Laffer equilibrium stable | `ls_deficit_log_recursion`, `ls_deficit_dynamics`, `ls_deficit_continuum` |
| p. 348 | Adaptive dynamics, experiments (Bruno–Fischer, Marcet–Sargent, Marimon–Sunder, …) | not formalised (narrative) |

## §9.6 Equivalent setups

| Source | Claim | Lean |
|---|---|---|
| (9.6.1a)–(9.6.1b), p. 348 | Money-financed deficits | `lsMoneyFinanced` |
| (9.6.2a)–(9.6.2b), p. 349 | Bond-financed deficits | `lsBondOpt`, `lsBondFinanced` |
| p. 349 | Isomorphism `Bₜ = M_{t−1}/pₜ`, `Rₜ = pₜ/p_{t+1}` | `ls_money_to_bonds` |
| p. 349 | Time-0 equilibrium, condition (a) | `lsSaveOpt`, `ls_bondOpt_iff_saveOpt` |
| (9.6.3)–(9.6.4), pp. 349–350 | Arrow–Debreu government budget; forward solution | `eq_9_6_4`, `eq_9_6_3` |
| p. 350 | `Σ qₜ⁰gₜ > 0 ⇒ B₁ᵍ < 0` | `ls_9_6_3_neg` |
| p. 350 | "Negative net worth … unbacked claims" | not formalised (interpretation) |
| (9.6.5), p. 350 | Money budget with population growth | `eq_9_6_5` |
| p. 350 | Steady state `R = n` | `ls_growth_steady_state` |
| pp. 350–351 | Bond budgets with growth and with taxes | `ls_bond_growth` |

## §9.7 Optimality and the existence of monetary equilibria

| Source | Claim | Lean |
|---|---|---|
| p. 351 | Environment; MRS `θ`; normal goods; limits of `θ` | hypotheses of `ls_wallace_existence` etc.; log instance `ls_log_theta_hyps` |
| (9.7.1)–(9.7.3), p. 351 | Budget constraints with transfers | `eq_9_7_17` (consolidated); log optimum `ls_wallace_log_foc` |
| p. 352 | Nonmonetary equilibrium is autarky, `θ_aut` | `ls_nonmonetary_equilibrium` (§9.4), `ls_wallace_autarky_optimal_iff` |
| (9.7.4), p. 352 | FOC and `θ > θ_aut` | `lsWallaceMonetary`, `eq_9_7_4_ineq`, `ls_theta_mono`, `ls_wallace_log_foc` |
| (9.7.5), p. 352 | Return on money `(n/z)m̂_{t+1}/m̂ₜ` | `eq_9_7_5` |
| (9.7.6), p. 352 | `m̂_{t+1}/m̂ₜ > zθ_aut/n` | `eq_9_7_6` |
| Proposition 1, p. 352 | Monetary equilibrium exists iff `θ_aut z < n` | `ls_wallace_existence`, `ls_wallace_necessity`, `ls_wallace_sufficiency`, `ls_wallace_mhat_unique`; log `ls_wallace_log_existence` |
| p. 353 | Other nonstationary equilibria (9.4.8) | `eq_9_4_8` |
| (9.7.7), p. 354 | Feasibility | `lsWFeasible` |
| p. 354 | Pareto optimality | `lsWParetoOptimal` |
| Proposition 2, p. 354 | Autarky optimal iff `θ_aut ≥ n` | `ls_wallace_autarky_optimal_iff`, `ls_wallace_stationary_optimal_iff`; log `ls_wallace_log_optimal_iff` |
| (9.7.8)–(9.7.12), pp. 354–355 | `ε` sequence and its growth | `eq_9_7_12`, inside `ls_wallace_stationary_optimal_iff` |
| (9.7.9), p. 355 | `h(c₁) = h(y₁) + (y₁ − c₁)[−h′(y₁) + f(y₁ − c₁)]`, `f` increasing, `f(0) = 0` | `eq_9_7_9`, `ls_indiff_tangent`; log `ls_log_indiff` |
| (9.7.13)–(9.7.14), p. 356 | The Pareto-superior allocation when `θ_aut < n` | necessity half of `ls_wallace_stationary_optimal_iff` |
| Proposition 3, p. 356 | Given `θ_aut z < n`, `m̂` optimal iff `z ≤ 1` | `ls_wallace_mhat_optimal_iff`; log `ls_wallace_log_z_le_one` |
| (9.7.15), p. 356 | Stationary feasibility | `eq_9_7_15` |
| (9.7.16)–(9.7.17), pp. 356–357 | Consolidated budget | `eq_9_7_17` |
| p. 357 | Optimal with inflation; nonoptimal with constant prices | `ls_wallace_example_inflation`, `ls_wallace_example_constant_prices` |
| p. 356–357 | `z = 1`: money exists iff autarky suboptimal; `z ≤ 1`: optimal `m̂` exists whenever autarky nonoptimal | `ls_wallace_log_z_one`, `ls_wallace_log_z_le_one` |
| Figure 9.7.1 | Feasibility and budget lines | not formalised (figure) |
| (9.7.18), p. 359 | Balasko–Shell criterion | `eq_9_7_18`, `eq_9_7_18_log`, `ls_inv_seqPrice`; `bs_balasko_shell` *(AKMM)*, `bs_log_equilibrium` *(AKMM)* |
| footnote 9, p. 358 | Cass (1971) | not formalised (reference) |
| p. 359 | Growth generalisation; only high-return monetary equilibria optimal | beyond the text, not formalised (stationary case: `ls_wallace_stationary_optimal_iff`) |

## §9.8 Within-generation heterogeneity

| Source | Claim | Lean |
|---|---|---|
| p. 359 | Log saving `f(R, j) = ½(w₁(j) − w₂(j)/R)` | `ls_het_saving_log` (uses `lsSaveOpt`) |
| p. 360 | Lenders and borrowers: `α/2`, `−β/(2R)` | `ls_het_example_savings` |
| §9.8.1, p. 360 | Nonmonetary equilibrium | `ls_het_nonmonetary_log` |
| §9.8.2, (9.8.1), p. 361 | Stationary monetary equilibrium exists iff net saving at `R = 1` positive | `eq_9_8_1`, `ls_het_9_8_1_log` |
| Figure 9.8.1 | Aggregate saving | not formalised (figure) |
| p. 362 | M1 interpretation | not formalised (narrative) |
| §9.8.3, p. 362 | Continuum of nonstationary equilibria, all but one with real money `→ 0` | `ls_het_9_4_7`, `ls_het_continuum` |
| (9.8.2)–(9.8.6), pp. 362–364 | Real bills: `Lₜ = (Hₜ − H₀)/pₜ`; irrelevance | `eq_9_8_5`, `eq_9_8_4`, `ls_real_bills_irrelevance` |
| footnote 10, p. 363; p. 364 | Private bank notes; legal restrictions | not formalised (narrative) |

## §9.9–§9.10 Gift giving; concluding remarks

| Source | Claim | Lean |
|---|---|---|
| (9.9.1), p. 364 | Gift game payoff | `lsGiftPayoff` |
| (9.9.2a)–(9.9.2b), pp. 364–365 | Expectations and state transition | `lsGift`, `lsGiftNext`, `ls_gift_transition` |
| p. 365 | Promised utilities `v̄ = 2u(½)`, `v̲ = u(1 − ε) + u(ε)` | `ls_gift_values` |
| p. 365 | Autarky and gift systems are (subgame-perfect) equilibria | `ls_gift_subgame_perfect`, `ls_gift_strict` |
| p. 365 | Kocherlakota "money is memory" | not formalised (narrative) |
| §9.10, p. 366 | Concluding remarks | not formalised (narrative) |

## Exercises

Quantities are per head of the young (corrections, item 24). Modules `Exercises1`–`Exercises7`.

### Exercise 9.1 (CRRA economy), pp. 366–367 — `Exercises1`

| Source | Claim | Lean |
|---|---|---|
| Ex 9.1, setup | CRRA utility, `ln` at `γ = 1`; concavity, `u′ = c^{−γ}` | `lsCRRA`, `ls_crra_one`, `ls_crra_hasDerivAt`, `ls_crra_hyps`, `ls_rpow_neg_inj` |
| Ex 9.1(a) | Saving function `s(R) = (R^{1/γ}w₁ − w₂)/(R + R^{1/γ})` | `exercise_9_1_a` (via `ls_ex_money_foc`) |
| Ex 9.1(b) | Equilibrium with valued currency; real-balance equation | `lsEx91Equilibrium`, `exercise_9_1_b` |
| Ex 9.1(c)–(d) | Stationary equilibrium `p = 2M/(w₁ − w₂)`, unique | `lsEx91Stationary`, `exercise_9_1_d` |
| Ex 9.1(e) | How many equilibria: a continuum | `exercise_9_1_e` (all `γ > 0`), `exercise_9_1_e_log` (closed form, `γ = 1`); helpers `ls_ex91_B_strictMono`, `ls_ex91_A_lt_B` |
| Ex 9.1(f) | Limiting return `(w₂/w₁)^γ` in the nonstationary equilibria | `exercise_9_1_f_limit` (any `γ`, given `xₜ → 0`), `exercise_9_1_f` (`γ ≤ 1`: `xₜ ↓ 0`) |

### Exercises 9.2–9.3, pp. 367–368 — `Exercises2`

| Source | Claim | Lean |
|---|---|---|
| Ex 9.2(a) | Saving functions `w₁/2`, `−w₂/(2R)` | `exercise_9_2_a` |
| Ex 9.2(b) | Equilibria without valued currency: `R = w₂/w₁`, all consume `(w₁/2, w₂/2)` | `exercise_9_2_b` |
| Ex 9.2(c) | Equilibrium with valued currency | `lsEx92Equilibrium` |
| Ex 9.2(d) | All of them: `pₜ = 4M/(w₁ − w₂) + c(w₁/w₂)ᵗ`, `c ≥ 0` | `exercise_9_2_d` |
| Ex 9.2(e) | Unique stationary one | `exercise_9_2_e` |
| Ex 9.2(f) | Pareto ranking: none (lenders and initial old prefer low `c`, borrowers high `c`) | `exercise_9_2_f`, `ls_ex_return_order` |
| Ex 9.3(a) | Equilibria with valued currency and a tree: none | `exercise_9_3_a` |
| Ex 9.3(b) | Equilibria without valued currency: unique, stationary, `R > 1` | `exercise_9_3_b` (log, `w₁ + w₂ = 1`; item 26) |
| Ex 9.3(c) | Numerical example (optional) | not formalised (optional numerical illustration) |

### Exercises 9.4–9.5 (population growth), p. 368 — `Exercises3`

| Source | Claim | Lean |
|---|---|---|
| Ex 9.4–9.5, setup | Equilibrium with `Nₜ = N₀nᵗ` | `lsEx94Equilibrium`, `ls_ex95_step` |
| Ex 9.4(a), 9.5(a) | Equilibrium without valued money; interest rate `w₂/w₁` | `exercise_9_4_a` |
| Ex 9.4(b) | Stationary monetary equilibrium, return `n` | `exercise_9_4_b` |
| Ex 9.5(b)–(c) | All equilibria with valued currency; none if `nw₁ ≤ w₂` | `exercise_9_5_c`, `exercise_9_5_c_none`, `ls_ex_947_none` |
| Ex 9.5(d) | Limiting returns `n` and `w₂/w₁`, compared with part (a) | `exercise_9_5_d` |
| Ex 9.5(e) | Pareto ranking: lower `c` better for all | `exercise_9_5_e`, `ls_ex_log_value_mono` |

### Exercise 9.6 (exchange rates), pp. 369–370 — `Exercises4`

| Source | Claim | Lean |
|---|---|---|
| Ex 9.6(a) | Equilibrium with two valued currencies | `lsEx96PoorOpt`, `lsEx96Currency`, `ls_ex96_poor_saving`, `ls_ex96_dominated`, `ls_ex96_poorOpt_comm` |
| Ex 9.6(b) | Constant exchange rate | `exercise_9_6_b` (uses `kw_e_constant` *(AKMM Money)*) |
| Ex 9.6(c) | Indeterminacy with `Bᵢ = 0` | `exercise_9_6_c` |
| Ex 9.6(d) | Determinacy with constant `Hᵢ`, `Bᵢ` | **corrected** (`B₁(1) ≠ 0` needed): `exercise_9_6_d`; counterexample `exercise_9_6_d_zero_debt` |
| Ex 9.6(e) | Determinacy with `s₁`, `B₂` exogenous | **false as printed**: `exercise_9_6_e_counterexample` |

### Exercises 9.7–9.8, pp. 370–373 — `Exercises5`

| Source | Claim | Lean |
|---|---|---|
| Ex 9.7(a)–(b) | Nonmonetary equilibrium: `R = 1`, `(y/2, y/2)` | `exercise_9_7_b` |
| Ex 9.7(c)–(d) | No equilibrium with valued currency | `ls_ex97_step`, `exercise_9_7_d` |
| Ex 9.7(e) | Borrowing limit: `R = 1/2`, allocations | `lsEx97BorrowOpt`, `ls_ex97_borrow`, `exercise_9_7_e` |
| Ex 9.7(f) | Quantity theory `p = qH`, `q = 8/y`; allocation; loan return `1` | `lsEx97Equilibrium`, `exercise_9_7_f` |
| Ex 9.7(g) | Lenders indifferent, borrowers worse, initial old better | `exercise_9_7_g` |
| Ex 9.8(a) | `1 + r = N₂Y/(N₁y)` | `exercise_9_8_a` |
| Ex 9.8(b) | No quantity-theory equilibrium if `1 + r > 1` | `exercise_9_8_b` |
| Ex 9.8(c) | Quantity-theory equilibrium if `1 + r < 1`; not Pareto superior | `exercise_9_8_c`, `exercise_9_8_c_pareto` |
| Ex 9.8(d)(i) | Inside money leaves `p̄` unchanged | `exercise_9_8_d` |
| Ex 9.8(d)(ii)–(iii) | Explanations | not formalised (discussion; see `ls_real_bills_irrelevance`) |

### Exercises 9.9–9.10, pp. 373–375 — `Exercises6`

| Source | Claim | Lean |
|---|---|---|
| Ex 9.9(a) | Economy I: unique equilibrium `p = 2m/y` | `ls_ex99_saving`, `exercise_9_9_a` |
| Ex 9.9(b) | Economy II: exists iff `τ < y/2` | `exercise_9_9_b` |
| Ex 9.9(c) | Not unique: continuum | `exercise_9_9_c` |
| Ex 9.9(d) | Stationary unique; `p` rising in `τ` | `exercise_9_9_d` |
| Ex 9.10(a) | `R = N₂β/(N₁α) < 1` | `exercise_9_10_a` |
| Ex 9.10(b) | Not Pareto optimal | `exercise_9_10_b` |
| Ex 9.10(c) | Continuum for `1/z > b/a` | `exercise_9_10_c` |
| Ex 9.10(d) | Quantity theory `p = qH(t)`, return `1/z` | `exercise_9_10_d` |
| Ex 9.10(e) | None for `1/z < b/a` (and `=`) | `exercise_9_10_e`; interpretation not formalised (narrative) |
| Ex 9.10(f) | Seigniorage-maximising `z* = √(a/b)` vs largest `a/b` | `exercise_9_10_f` |

### Exercises 9.11–9.13, pp. 375–378 — `Exercises7`

| Source | Claim | Lean |
|---|---|---|
| Ex 9.11, setup | Stationary equilibria `h(R) = D + B(R₂ − 1)`; hypotheses instance | `exercise_9_11_stationary`, `ls_ex911_instance` |
| Ex 9.11(a) | Two stationary equilibria for `B = 0` | `exercise_9_11_a`, `ls_ex911_two` |
| Ex 9.11(b) | Stationary equilibria with `B > 0` | `exercise_9_11_b` |
| Ex 9.11(c) | Lower `B`, lower inflation (good side of the Laffer curve) | `exercise_9_11_c` |
| Ex 9.11, closing remark | Sargent–Wallace (1981) | not formalised (narrative) |
| Ex 9.12(a) | Equilibrium definition | `lsEx912Equilibrium`, `ls_ex912_instance` |
| Ex 9.12(b) | Unique monetary equilibrium `1 + r = 1`, `p = p̄` | `exercise_9_12` |
| Ex 9.13(a)–(b) | Stationary equilibrium for small `g` | `exercise_9_13_b`, `ls_ex913_saving_pos` (definition: `lsDeficitEquilibrium`, `eq_9_5_5`) |
| Ex 9.13(c) | A second stationary equilibrium | **corrected** (below the peak): `exercise_9_13_c`; counterexample `exercise_9_13_c_counterexample` |
| Ex 9.13(d) | Pareto (informal) | stationary ranking `exercise_9_13_d`; general optimality not formalised (informal) |
| Ex 9.13(e) | Forced-saving equilibrium exists | `exercise_9_13_e` |
| Ex 9.13(f) | Optimal `F`, `r₂` | `exercise_9_13_f`, `exercise_9_13_f_participation` |
| Ex 9.13(g) | Optimality (informal) | among stationary allocations `exercise_9_13_g`; nonstationary not formalised (informal) |
