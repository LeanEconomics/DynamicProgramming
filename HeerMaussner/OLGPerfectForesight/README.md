# Heer and Maußner Chapter 10: Overlapping Generations Models with Perfect Foresight, in Lean

This is the `HeerMaussner/OLGPerfectForesight` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 10 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(543–625), including Appendix A.10 and the analytic parts of Problems 10.1–10.8. Run the commands
below from this directory. [Return to the library index](../../README.md).

Chapter 10 computes deterministic Auerbach–Kotlikoff OLG economies: a 60-period model with a
pay-as-you-go pension, a 70-period Laffer-curve model with survival risk, growth, debt and
accidental bequests, the transition of a 6-period model after a pension cut, and the US
demographic transition. The chapter has no numbered theorems; the formalisation proves the
economics and the mathematics behind the methods: the households' first-order conditions and
Swanson risk aversion for the three utility functions, Walras' law, the closed-form wage tax, the
steady state as the roots of the backward-shooting map (with forward determination, against the
book's claim), exact one-sweep backward induction, stationarisation of every equation of §10.3,
age shares and population growth (footnote 22 for every lifetime, exact growth one lifetime after
fertility settles), the distribution law of motion, the accidental-bequest identity of
Appendix A.10, unique solvability of the exogenous-labour linear system, and the transition
algorithms as maps whose fixed points are the equilibrium paths, with the Kronecker initial
Jacobian. Thirteen printed errors are corrected, including (10.41d), the consumption-turn
criterion of p. 575, the initial capital stock of p. 572 and the forward-iteration claim of p. 553,
as recorded in [corrections](docs/corrections.md). Existence of steady states and transition
paths, which the book does not claim, is listed as beyond the text and deferred in the
[source map](docs/source-map.md). The project depends on `HMNonlinearEquations` and
`HMFunctionApproximation`. The library contains **128 theorems**.

* **Utility functions** (pp. 546–547, 563–565, 592, 597): (10.2) and its derivatives
  (`akUtil_hasDerivAt_c`, `akUtil_hasDerivAt_l`), (10.7a)–(10.7b) (`eq_10_7a`, `eq_10_7a_ratio`,
  `eq_10_7b`), `R = η − γ(1 − η)` (`akUtil_rra`); Trabandt–Uhlig (10.23a)–(10.23b)
  (`tuUtil_hasDerivAt_c`, `tuUtil_hasDerivAt_l`); Cobb–Douglas (10.53a) (`eq_10_53a_ratio`) and the
  Frisch elasticity of footnote 41 (`frisch_linear_system`, `fn41_frisch`, `fn41_value`).
* **Elementary model** (§10.2.1–10.2.2): marginal products and Euler's theorem (`eq_10_9a`,
  `eq_10_9b`, `elem_euler_theorem`), footnote 52 (`fn52_rate_strictAnti`, `fn52_wage_strictMono`),
  `τ = T^R repl/(T^W + T^R repl)` (`eq_10_10_tax_closed_form`, `elem_tax_benchmark`), Walras' law
  (10.13) (`eq_10_13_walras`), `2⁴⁰` histories (`elem_history_count`).
* **Direct computation** (§10.2.3): (10.14)–(10.16) as power equations (`eq_10_14b_power`,
  `eq_10_15_power`, `eq_10_16_power`), the shooting map and its roots
  (`shooting_backward_unique`, `shooting_steady_state_iff`, `shooting_continuous`,
  `shooting_root_exists`), forward determination (`shooting_forward_endogenous`).
* **Policy functions** (§10.2.4): closed-form `(c, l)` (`policy_closed_form`), backward induction
  (`backward_induction_upper`, `backward_induction_attained`), `ξ^{−1}` (`policy_xi_inv`).
* **Demographics** (§10.3, §10.5): (10.17)–(10.18) (`eq_10_17`, `eq_10_18`, `ageShare_sum`),
  footnote 22 (`fn22_population_growth`), (10.54) (`eq_10_54_growth_after_lifetime`,
  `demog_two_generation_example`), item 9 (`item9_mass_one`, `item9_inverse_form`).
* **Laffer model** (§10.3): no arbitrage (`eq_10_23_no_arbitrage`,
  `eq_10_23_portfolio_indeterminate`), stationarisation (`eq_10_34a`–`eq_10_40`), (10.41)
  (`eq_10_41c`, `eq_10_41d`, `eq_10_41e`), the consumption turn
  (`laffer_retiree_consumption_falls_iff`).
* **Accidental bequests** (Appendix A.10): `appendix_10_aggregate_identity`,
  `appendix_10_next_assets`, `appendix_10_bequests`, `eq_10_29_stationary`.
* **Exogenous labour** (§10.5.3): (10.53b) linear (`eq_10_53b_linear`), lifetime budget
  (`exog_lifetime_budget`), unique solution (`exog_linear_system_unique`,
  `exog_linear_system_exists`).
* **Problems**: 10.1 (`problem_10_1_newton_fixed_iff`), 10.2 (`problem_10_2_objective_deriv`,
  `problem_10_2_foc`), 10.4 (`problem_10_4_inflation`, `problem_10_4_mrs`), 10.8
  (`problem_10_8_bgp`, `problem_10_8_rates`, `problem_10_8_frisch`).
* **Transition paths** (§10.4, §10.5.3): `transition_root_iff_fixed`,
  `transition_linear_update_fixed_iff`, `transition_newton_fixed_iff`,
  `transition_broyden_secant`, `transition_kronecker_block_diagonal`,
  `transition_kronecker_inverse`, `transition_unexpected_K1`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Utility](HMOLGPerfectForesight/Utility.lean) | 22 | (10.2), (10.20), (10.44): derivatives, (10.7), RRA, Frisch (HM pp. 546–547, 563–565, 592–597) |
| [Elementary](HMOLGPerfectForesight/Elementary.lean) | 13 | Prices, tax closed form, Walras' law (HM §10.2.1–10.2.2, pp. 545–551) |
| [Shooting](HMOLGPerfectForesight/Shooting.lean) | 13 | (10.14)–(10.16), backward shooting, forward determination (HM §10.2.3, pp. 552–555) |
| [PolicyFunctions](HMOLGPerfectForesight/PolicyFunctions.lean) | 6 | Closed-form policies, backward induction, `ξ^{−1}` (HM §10.2.4, pp. 556–561) |
| [Demographics](HMOLGPerfectForesight/Demographics.lean) | 14 | (10.17), (10.18), fn 22, (10.54), item 9 (HM pp. 561–563, 590–602) |
| [Laffer](HMOLGPerfectForesight/Laffer.lean) | 20 | (10.23), (10.34)–(10.41), Laffer algebra (HM §10.3, pp. 561–578) |
| [Bequests](HMOLGPerfectForesight/Bequests.lean) | 5 | Appendix A.10, (10.29) (HM pp. 567, 618–619) |
| [ExogenousLabour](HMOLGPerfectForesight/ExogenousLabour.lean) | 9 | The exogenous-labour linear system (HM §10.5.3, pp. 602–604) |
| [Problems](HMOLGPerfectForesight/Problems.lean) | 17 | Problems 10.1, 10.2, 10.4, 10.8 (HM pp. 620–625) |
| [Transition](HMOLGPerfectForesight/Transition.lean) | 9 | Algorithms 10.4.1 and 10.5.1 as maps (HM §10.4–10.5, pp. 579–609) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
