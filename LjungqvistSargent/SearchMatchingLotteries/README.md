# Ljungqvist and Sargent Chapter 29: Equilibrium Search, Matching, and Lotteries, in Lean

This is the `LjungqvistSargent/SearchMatchingLotteries` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 29 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 29 compares equilibrium models of the labour market. It covers Lucas and Prescott's island
economy, the Diamond–Mortensen–Pissarides matching model with Hosios's efficiency condition, Davis's
heterogeneous jobs, separate markets and Moen's wage posting, and Hansen–Rogerson employment
lotteries for households and for firms. It then studies layoff taxes in the lottery, island and
matching models, and ends with the Kiyotaki–Wright search model of money.

The library formalises every derivation in the text and the analytic parts of all eleven
exercises. The island model's functional equation is solved as a contraction and its solution is
monotone; the island's labour-force process has a unique stationary distribution, by a Doeblin
argument proved here for finite chains. The matching equilibrium exists and is unique, and Hosios
holds in all its forms. The layoff-tax closed forms and `dN/dτ|₀ = −β(1 − ξ)/A < 0` are proved,
as are the monotonicity of the island reservation productivity in the tax and the
present-value equivalence of the two-tier wages. Kiyotaki–Wright has exactly three symmetric
equilibria, and money improves welfare iff `x < 1/2`.

Three printed slips are recorded: the "inequality" in (29.7.9) is an equality, a typo in
footnote 6, and the "convex" aggregate production function of (29.6.2), which is concave. The
present-value equivalence on p. 1248 holds once the worker's share of the layoff tax at
separation is counted. See [corrections](docs/corrections.md) and the
[source map](docs/source-map.md). The library contains **222 theorems**.

* **Finite Markov chains** (`MarkovChain`): the `ℓ¹` contraction of a Doeblin column and
  existence and uniqueness of the stationary distribution, also for two-step Doeblin chains
  (`mc_l1_contract`, `mc_doeblin_existsUnique`, `mc_twoStep_existsUnique`).
* **The island model** (§29.2): (29.2.3) has a unique solution, nondecreasing in `θ` under
  persistence and nonincreasing in `x` (`eq_29_2_3`, `island_mono_theta`, `island_antitone_x`).
  Also cases i-ii, `x⁻(θ) < x⁺(θ)` (`island_thresholds`), the labour-force cases 1-3, the ergodic
  set and `Γ`, and the unique stationary distribution or, without reallocation, its
  non-uniqueness (`island_stationary_unique`, `island_no_realloc_nonunique`).
* **Matching** (§29.3): (29.3.1)-(29.3.14), the Nash bargain and its unique maximiser
  (`eq_29_3_10`), existence and uniqueness of `θ` (`mp_cd_existsUnique`), the planner's
  first-order conditions and (29.3.19), and Hosios (`mp_hosios`, `mp_hosios_cd`). Also the slopes,
  the tangency (29.3.20) and `φ = α` (`mp_tangency_hosios`), and the intermediary (29.3.21) with
  `ỹ − w̃ = φε` (`mp_wtilde`).
* **Heterogeneous jobs** (§29.4): (29.4.5)-(29.4.16) with the planner's derivatives. The mix is
  efficient iff `φ = 0` and the total iff `φ = α` (`het_mix_iff`, `het_total_iff`,
  `het_tension`, footnotes 1-2). Separate markets give (29.4.18)-(29.4.21) and are efficient iff
  `φ = α` (`het_separate_hosios`). Moen's wage posting gives (29.4.22)-(29.4.23), with
  `θ̃ = θᵢ` (`moen_unique`).
* **Employment lotteries** (§29.5): the reduction to (29.5.2) (via AKMM's `il_lottery`) and the
  three cases, with a welfare gain in case 2 (`eq_29_5_2`, `lot_case_1`, `lot_case_2`,
  `lot_case_3`).
* **Lotteries for firms** (§29.6): `g′(1) < γ`. The aggregate `F = min{Nγ, Zg(N/Z)}` is concave
  and gives the maximal output. (29.6.3) rejects `N = 0` and `N = 1`, and an interior equilibrium
  exists (`lot_F_concave`, `lot_F_max`, `lot_reject_N0`, `lot_reject_N1`, `lot_interior_eq`).
* **Layoff taxes, lotteries** (§29.7.1): (29.7.1)-(29.7.15) (with `G` a probability measure for
  (29.7.4)), a verification of the uniform example (`lay_uniform_verify`), `N(τ)`, its
  derivative and its sign at `τ = 0` (`lay_N_deriv`, `lay_N_deriv_zero`).
* **Layoff taxes, islands** (§29.7.2): (29.7.16)-(29.7.19). The reservation productivity falls
  with the tax (`lay_island_pbar_anti`). With a mobility cost, (29.7.20) has a unique solution
  that is nonincreasing in the cost (`eq_29_7_20`, `island_antitone_tau`).
* **Layoff taxes, matching** (§29.7.3): (29.7.22)-(29.7.33), the two-tier wages and the
  present-value equivalence (`mp_two_tier`, `mp_pv_worker`, `mp_pv_firm`).
* **Kiyotaki–Wright** (§29.8): (29.8.1), the best-response correspondence and the three
  equilibria (`kw_sign`, `kw_br`, `kw_three_equilibria`), and (29.8.4)-(29.8.8). The mixed
  equilibrium is worse than barter, money improves welfare iff `x < 1/2`, and the optimum is
  `M̄* = (1 − 2x)/(2 − 2x)` (`kw_welfare_iff`, `kw_optimal_money`).
* **Exercises 29.1-29.11** (`exercise_29_1_a` … `exercise_29_11_duration`).

All names are in the namespace `LS.SearchMatchingLotteries`. The project imports AKMM's
`FrictionalLaborMarkets` (the Cobb–Douglas partial derivatives) and `LaborSupply` (the lottery
objective), and Ljungqvist and Sargent's Chapter 6, `SearchUnemployment` (McCall's model, in
Exercise 29.2).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [MarkovChain](LSSearchMatchingLotteries/MarkovChain.lean) | 11 | Doeblin's theorem for finite chains (LS §29.2.2, p. 1212) |
| [Island](LSSearchMatchingLotteries/Island.lean) | 15 | (29.2.3): existence, uniqueness, monotonicity; thresholds; (29.7.20) (LS §29.2.1, pp. 1208-1211; p. 1244) |
| [IslandErgodic](LSSearchMatchingLotteries/IslandErgodic.lean) | 13 | Labour-force dynamics, `X`, `Γ`, the stationary distribution (LS §29.2.1-29.2.2, pp. 1210-1212) |
| [Matching](LSSearchMatchingLotteries/Matching.lean) | 28 | (29.3.1)-(29.3.21), Nash, Hosios, slopes, the intermediary (LS §29.3, pp. 1213-1220) |
| [Heterogeneous](LSSearchMatchingLotteries/Heterogeneous.lean) | 19 | Davis: (29.4.1)-(29.4.16), footnotes 1-2 (LS §29.4.1-29.4.2, pp. 1220-1224) |
| [SeparateMarkets](LSSearchMatchingLotteries/SeparateMarkets.lean) | 14 | (29.4.17)-(29.4.23), Moen (LS §29.4.3-29.4.4, pp. 1224-1227) |
| [Lotteries](LSSearchMatchingLotteries/Lotteries.lean) | 14 | Employment lotteries, (29.5.2) and three cases; (29.6.2) (LS §29.5-29.6, pp. 1227-1232) |
| [FirmLotteries](LSSearchMatchingLotteries/FirmLotteries.lean) | 9 | Concavity and maximality of `F`, (29.6.3), interior equilibrium (LS §29.6, pp. 1230-1234) |
| [LayoffLottery](LSSearchMatchingLotteries/LayoffLottery.lean) | 19 | (29.7.1)-(29.7.15), `dN/dτ` (LS §29.7.1, pp. 1234-1239) |
| [LayoffIsland](LSSearchMatchingLotteries/LayoffIsland.lean) | 9 | (29.7.16)-(29.7.19), `p̄` decreasing in `τ` (LS §29.7.2, pp. 1242-1244) |
| [LayoffMatching](LSSearchMatchingLotteries/LayoffMatching.lean) | 10 | (29.7.22)-(29.7.33), two-tier wages (LS §29.7.3, pp. 1245-1248) |
| [KiyotakiWright](LSSearchMatchingLotteries/KiyotakiWright.lean) | 18 | (29.8.1)-(29.8.8), equilibria, welfare, `M̄*` (LS §29.8, pp. 1248-1255) |
| [Exercises](LSSearchMatchingLotteries/Exercises.lean) | 16 | Exercises 29.1-29.4 (LS pp. 1257-1261) |
| [Exercises2](LSSearchMatchingLotteries/Exercises2.lean) | 27 | Exercises 29.5-29.11 (LS pp. 1261-1268) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
