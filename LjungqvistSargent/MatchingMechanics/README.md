# Ljungqvist and Sargent Chapter 30: Matching Models Mechanics, in Lean

This is the `LjungqvistSargent/MatchingMechanics` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 30 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 30 explains why reconfigured matching models generate volatile unemployment. The
elasticity of market tightness factors as `Υ·y/(y − x)`. The first factor `Υ` lies between 1 and
`1/α`, and `y − x` is the fundamental surplus. The chapter then studies overlapping generations in
one matching function and directed search with age-specific matching functions. The library proves
the template once with the inverse function theorem and instantiates it for Nash bargaining, fixed
matching costs, sticky wages and Hall–Milgrom alternating offers. It also proves the
outside-value decomposition and the exact serial correlation of the simulations' productivity
chain. For the overlapping-generations model it proves the backward inductions for reservation
productivities, values and wages, the existence of the equilibrium tightness by the intermediate
value theorem, the planner's conditions, and the optimal age-specific subsidies under Hosios. For
directed search it proves the block-recursive equilibrium and the planner, with equilibrium
optimal iff `φ = α`.

Three printed errors are corrected: the middle term after (30.5.11), the sign of a term in the
planner's `uᵢ` condition, and the off-centre productivity grid of §30.3. The unqualified claim that
surplus, tightness and job finding fall with age under directed search is false in discrete time.
A counterexample is proved, and the claim holds under the stated sufficient condition. See
[corrections](docs/corrections.md) and the [source map](docs/source-map.md). The library contains
**124 theorems**.

* **The fundamental surplus** (§30.2.1-30.2.5): the template (30.2.1) with a differentiable local
  tightness function (`eq_30_2_1`, `fs_implicit_unique`), `η_{u,θ} = −(1 − α)(1 − u)`
  (`fs_du_dtheta`), `Υ_Nash` (30.2.4) and its Cobb–Douglas instance (`eq_30_2_4`,
  `eq_30_2_4_cd`), and the bounds `1 ≤ Υ_Nash ≤ 1/α` (`fs_upsilon_bounds`). It also has the
  decomposition of `U` (30.2.5)-(30.2.7) with footnote 4's Bellman system (`fs_fn4_unique`) and
  the match surplus fraction (`fs_match_surplus_fraction`).
* **Reconfigured models** (§30.2.6-30.2.8): fixed matching costs (30.2.8)-(30.2.14)
  (`eq_30_2_14`). Sticky wages, where an equilibrium exists iff `ŵ ≤ y − (r + s)c`
  (`rc_sticky_exists_iff`) and `Υ = 1/α` (`eq_30_2_16`). Alternating offers, with the unique
  offers (30.2.24), footnote 8, existence iff `z + β̃γ < y`, and (30.2.26) (`eq_30_2_24`,
  `rc_hm_existsUnique`, `eq_30_2_26`).
* **The productivity chain** (§30.3): stochastic, symmetric, uniform stationary law, serial
  correlation exactly `ρ` (`sim_autocorr`), and the grid slip (`sim_grid_slip`).
* **OLG, the market** (§30.4.1-30.4.3): integration by parts (30.4.13) (`eq_30_4_13`). The
  reservation productivity is increasing in age with `R_T = z` (`eq_30_4_14`), and `κ`, `U` and
  the wage fall with age (`olg_kappa_anti`, `olg_U_strictMono`, `eq_30_4_18`,
  `olg_wage_decreasing`). An equilibrium tightness exists (`olg_market_exists`), and the uniform
  distribution is an instance (`olg_uniform`).
* **OLG, welfare and policy** (§30.4.4-30.4.5): Lagrangian derivatives and (30.4.19)-(30.4.26)
  (`olgp_foc_theta`, `eq_30_4_22`, `eq_30_4_23a`, `eq_30_4_24_26`). Subsidies (30.4.27)-(30.4.33),
  and the implementation of the optimum by `δᵢ = cθ(1 − κ̂_{i+1})` (`olgp_implements`) with its
  signs (`olgp_subsidy_signs`, `olgp_kappa_young`).
* **Directed search** (§30.5.1-30.5.3): (30.5.5)-(30.5.16), the recursion solving (30.5.14)
  uniquely (`ds_eqm_30_5_14`, `ds_eqm_unique`) and the block-recursive equilibrium
  (`ds_equilibrium`). Monotonicity in age under `φθ^∞q < α(1 − s)` (`ds_monotone`), convergence to
  the infinitely-lived tightness (`ds_tendsto`), and the counterexample (`ds_counterexample`).
* **Directed search, the planner** (§30.5.4): the Lagrangian derivatives and the sign correction
  (`dsp_foc_u`, `dsp_printed_sign`), (30.5.17)-(30.5.20), the planner as the equilibrium at
  `φ = α` (`dsp_planner_eq_eqm`), and Hosios (`dsp_hosios`).

All names are in the namespace `LS.MatchingMechanics`. The project imports Ljungqvist and
Sargent's Chapter 29, `SearchMatchingLotteries`, for the Cobb–Douglas matching function, its
elasticity and the existence and uniqueness of the Nash tightness. It reaches AKMM's
`FrictionalLaborMarkets` through that import.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [FundamentalSurplus](LSMatchingMechanics/FundamentalSurplus.lean) | 17 | (30.2.1)-(30.2.7), `Υ_Nash`, match surplus (LS §30.2.1-30.2.5, pp. 1271-1277) |
| [Reconfigured](LSMatchingMechanics/Reconfigured.lean) | 22 | (30.2.8)-(30.2.26): fixed costs, sticky wages, alternating offers (LS §30.2.6-30.2.8, pp. 1277-1282) |
| [Simulations](LSMatchingMechanics/Simulations.lean) | 6 | The five-state productivity chain (LS §30.3, p. 1283) |
| [OLGMarket](LSMatchingMechanics/OLGMarket.lean) | 23 | (30.4.1)-(30.4.18), existence of `θ` (LS §30.4.1-30.4.3, pp. 1291-1297) |
| [OLGPlanner](LSMatchingMechanics/OLGPlanner.lean) | 20 | (30.4.19)-(30.4.33), optimal subsidies (LS §30.4.4-30.4.5, pp. 1298-1302) |
| [DirectedSearch](LSMatchingMechanics/DirectedSearch.lean) | 26 | (30.5.1)-(30.5.16), block recursivity, monotonicity (LS §30.5.1-30.5.3, pp. 1303-1309) |
| [DirectedPlanner](LSMatchingMechanics/DirectedPlanner.lean) | 10 | (30.5.17)-(30.5.20), Hosios (LS §30.5.4, pp. 1310-1311) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
