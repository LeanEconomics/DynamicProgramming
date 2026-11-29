# Ljungqvist and Sargent Chapter 31: Foundations of Aggregate Labor Supply, in Lean

This is the `LjungqvistSargent/AggregateLaborSupply` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 31 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 31 compares two aggregation theories for indivisible labour: employment lotteries with
complete markets, and time averaging, where workers choose career lengths and self-insure by saving.
The library proves the Ljungqvist-Sargent continuous-time equivalence by Jensen's inequality, with no
Pontryagin principle. It then treats Prescott taxation and the social-security Proposition (a unique
equilibrium career length in three cases), earnings-experience profiles, the intensive margin,
Ben-Porath human capital, and the sign rule for an unanticipated wage shock. For the Chang-Kim
Bewley economy it proves the complete-markets steady state. The headline is the Krusell et al. value
function, written as a lottery value: it is concave and `C¹`, it solves the Bellman equation on every
segment (including the corner regions and the strict preferences left to the reader), the
assumption `β > 1/2` cannot be dropped, and it is the value of the sequence problem although log
returns are unbounded. The chapter ends with the Rogerson-Wallenius intensive-margin bounds and their
fragility.

Two printed errors are corrected: the production function of p. 1347 does not match its factor
prices (31.8.5), and the invariant-distribution formula of p. 1348 is identically zero as written.
Two "the reader can verify" claims are false in general: the Prescott-tax career lengths (31.4.9)
and (31.6.13) are equilibria only under a condition we identify, because lifetime income is convex
in career length; counterexamples are proved. See [corrections](docs/corrections.md) and the
[source map](docs/source-map.md). The project imports AKMM's `LaborSupply` (`il_lottery`). The
library contains **250 theorems**.

* **Tools** (`Basic`, `PowerLog`): log tangent lines and log-affine maximisation with corners and
  first-order conditions (`basic_logAffine_max`, `basic_logAffine_foc`); for convex income,
  `log(ATᵏ + x) − BT` is maximised at a critical point iff it beats `T = 0` (`pl_iff`, `pl_value`).
* **Continuous time** (§31.2): (31.2.9) from the budget ODE (`eq_31_2_9`); Jensen by
  supergradients, strictly unless consumption is constant (`ct_agent_bound`,
  `ct_constant_consumption`); the three cases (31.2.6)-(31.2.8) (`eq_31_2_6`, `ct_case_1`,
  `eq_31_2_7`, `ct_case_3`, `eq_31_2_8`); indifference over timing (`ct_attain`,
  `ct_exists_career`); the lottery planner and the equivalence (`eq_31_2_12`, `eq_31_2_14`,
  `ct_fn3_designs`, `ct_equivalence`).
* **Taxation and social security** (§31.3): `T* = (1 − τ)/B` (`eq_31_3_5`) and the lottery
  version (`tax_lottery_equiv`); (31.3.10)-(31.3.14), footnote 5 and the monotonicity of `T⁻`
  (`eq_31_3_10`, `eq_31_3_12`, `eq_31_3_14`, `ss_fn5`, `ss_Tminus_strictAnti`); the
  Proposition (`ss_proposition`, `ss_proposition_cases`), Figure 31.3.1's kinks
  (`ss_fig_kinks`) and the sensitivity remark (`ss_sensitivity`, `ss_sensitivity_slope`).
* **Earnings-experience profiles** (§31.4): (31.4.2)-(31.4.8) (`eq_31_4_2`, `eq_31_4_5`,
  `exp_whole_life`, `eq_31_4_8`); (31.4.9) corrected with a counterexample (`eq_31_4_9`,
  `eq_31_4_9_counterexample`) and (31.4.10) (`eq_31_4_10`); back-loading is strictly better when
  `ρ = r > 0` (`exp_backload`).
* **Intensive margin** (§31.5): the reduction of the planner's problem and the same problem for
  time averaging (`eq_31_5_3`, `eq_31_5_9`), (31.5.5)-(31.5.6), and Prescott taxation with only the
  extensive margin responding (`eq_31_5_14`, `eq_31_5_15`, `im_prescott`).
* **Ben-Porath human capital** (§31.6): (31.6.4)-(31.6.5) by weighted AM-GM (`eq_31_6_4a`,
  `eq_31_6_5`), the elasticity `γ/(1 − γ)` (`hc_h_eps0`, `hc_elasticity`), lotteries
  (`eq_31_6_8`), (31.6.13) corrected (`eq_31_6_13`, `eq_31_6_13_counterexample`), and the lottery
  case (31.6.15)-(31.6.16) (`eq_31_6_15`, `hc_psi_lt`, `eq_31_6_16`).
* **Earnings shocks** (§31.7): (31.7.2)-(31.7.6) and the sign rule (`eq_31_7_6`, `es_sign`,
  `es_sign_assets`).
* **Bewley model** (§31.8): the production-function correction (`bew_F_mpl`, `eq_31_8_5a`,
  `bew_counterexample`), the invariant distribution (`bew_printed_zero`, `bew_invariant_cdf`),
  the family's reservation rule and steady state (`bew_reservation`, `eq_31_8_9`, `eq_31_8_10`,
  `eq_31_8_12`, `bew_kappa`, `bew_zstar_exists`, `bew_zstar_unique`) and the wage comparison
  (`bew_r_lt_rho`).
* **Krusell et al.** (§31.9): (31.9.1) (`eq_31_9_1`); `V` concave, `C¹`, smooth pasting
  (`ks_V_concave`, `ks_V_hasDerivAt`, `ks_smooth_pasting`); the Bellman inequality by Jensen
  (`ks_bellman`); (31.9.4) (`eq_31_9_4`), strict preferences (`ks_strict_work`,
  `ks_strict_leisure`), footnote 14 and the necessity of `β > 1/2` (`ks_fn14`,
  `ks_beta_needed`); the sequence problem with unbounded returns (`ks_sequence_value`); (31.9.9)
  (`eq_31_9_9`).
* **Pillars** (§31.11): the IES of `v^RW` and `v^P` (`eq_31_11_1`, `eq_31_11_2`), (31.11.3) as a
  time-averaging choice (`eq_31_11_3`, `eq_31_11_3_P`, `pil_rw_bound`), and fragility
  (`pil_fragility`, `pil_fn16_instance`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](LSAggregateLaborSupply/Basic.lean) | 11 | Log tangent lines; log-affine maximisation, corners, FOCs |
| [PowerLog](LSAggregateLaborSupply/PowerLog.lean) | 18 | `log(ATᵏ + x) − BT` with convex income |
| [ContinuousTime](LSAggregateLaborSupply/ContinuousTime.lean) | 24 | (31.2.1)-(31.2.15), equivalence (LS §31.2, pp. 1317-1321) |
| [Taxation](LSAggregateLaborSupply/Taxation.lean) | 35 | Prescott taxation; social security and the Proposition (LS §31.3, pp. 1322-1328) |
| [Experience](LSAggregateLaborSupply/Experience.lean) | 20 | (31.4.1)-(31.4.10), back-loading (LS §31.4, pp. 1328-1332) |
| [IntensiveMargin](LSAggregateLaborSupply/IntensiveMargin.lean) | 10 | (31.5.1)-(31.5.15) (LS §31.5, pp. 1332-1336) |
| [HumanCapital](LSAggregateLaborSupply/HumanCapital.lean) | 35 | (31.6.1)-(31.6.16) (LS §31.6, pp. 1337-1343) |
| [EarningsShocks](LSAggregateLaborSupply/EarningsShocks.lean) | 11 | (31.7.1)-(31.7.6), sign rule (LS §31.7, pp. 1343-1346) |
| [Bewley](LSAggregateLaborSupply/Bewley.lean) | 19 | Factor prices, invariant distribution, complete markets (LS §31.8, pp. 1347-1356); (31.9.9) |
| [KrusellBellman](LSAggregateLaborSupply/KrusellBellman.lean) | 32 | (31.9.1)-(31.9.8), `V` concave and `C¹`, Bellman inequality (LS §31.9, pp. 1357-1362) |
| [KrusellPolicy](LSAggregateLaborSupply/KrusellPolicy.lean) | 14 | (31.9.4), strict preferences, `β > 1/2` needed (LS §31.9.2, pp. 1359-1362) |
| [KrusellSequence](LSAggregateLaborSupply/KrusellSequence.lean) | 9 | The sequence problem with unbounded log returns (LS §31.9) |
| [Pillars](LSAggregateLaborSupply/Pillars.lean) | 12 | (31.11.1)-(31.11.4), fragility (LS §31.10-31.11, pp. 1364-1368) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
