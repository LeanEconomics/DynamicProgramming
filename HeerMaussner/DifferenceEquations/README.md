# Heer and Maußner Chapter 16: Difference Equations and Stochastic Processes, in Lean

This is the `HeerMaussner/DifferenceEquations` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 16 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(847–869). Run the commands below from this directory. [Return to the library index](../../README.md).

Chapter 16 is the book's reference chapter on difference equations, stochastic processes, Markov
chains and filters, which the model chapters use throughout. Theorem 16.2.1 (stability of linear
systems) is proved in general, with the saddle case and the stable eigenspace; local asymptotic
stability of a fixed point whose Jacobian has all eigenvalues inside the unit circle is proved
directly for any map differentiable at the fixed point, without Hartman–Grobman. Hartman–Grobman
(Theorem 16.2.2) and the stable manifold theorem (Theorem 16.2.3) are beyond the text and
deferred. On the stochastic side: iid processes are stationary, the sample moments (16.6)–(16.10)
are consistent for ergodic processes, `Γ(k) = Γ(−k)′`, the VAR(1) (16.11) is covariance stationary
from its stationary moments, the Gaussian AR(1) has the stationary law `N(0, σ²/(1 − ρ²))`, and a
chain with `Pᵏ > 0` has a unique, globally attracting stationary distribution, computed by the
bordered linear system. Tauchen and Rouwenhorst are proved to give Markov matrices, and
Rouwenhorst to match the AR(1)'s conditional and unconditional mean and variance for every
`ρ ∈ (−1, 1)`. The HP filter's first-order conditions, `A = I + λK′K`, its limits and the
linear-trend invariance of the cycle are proved. Nine printed errors are corrected, with Lean
counterexamples where the claim is false: the Rouwenhorst grid, the boundary value problem for
`cos`, the rank argument, the eigenvector of `−P′`, "at least `k` steps", "tridiagonal", the
description of the HP penalty, the "32 quarters" claim and the order of the employment states
([corrections](docs/corrections.md)). The project depends on Miao's `DifferenceEquations`,
`RationalExpectations`, `MarkovProcesses` and `ErgodicTheory`, Sargent–Stachurski's
`MarkovDynamics`, and AKMM's `ComputationalTools` and `RealBusinessCycles`. The library contains
**143 theorems**.

* **Differences and the scalar equation** (§16.2.1): `Δⁿx_t` in closed form
  (`bdiff_iter_eq_sum`, `bdiff_two`, `bdiff_three`), (16.1) (`eq_16_1`) and its stability over
  `ℝ` and `ℂ` (`eq_16_1_stable_iff`).
* **Linear systems** (§16.2.1): Theorem 16.2.1 (`theorem_16_2_1`), (16.3) (`eq_16_3`), the
  diagonal case (`diag_similar_stable_iff`), the saddle case (`saddle_block_tendsto_iff`,
  `saddle_tendsto_iff_mem_stable`, `saddle_finrank_stable`).
* **Nonlinear systems** (§16.2.2): (16.5) (`eq_16_5`), local asymptotic stability
  (`local_stable_of_jacobian`, `isLocAsympStable_of_jacobian`), local stable and unstable
  manifolds (`wsLoc`, `wuLoc`, `ball_subset_wsLoc`).
* **Shooting** (§16.2.3): `x'' + x = 0` (`oscSol_eq`, `ivp_sin`), the corrected boundary value
  problem (`bvp_printed_not_unique`, `bvp_printed_system_no_solution`, `bvp_cos_unique`), forward
  and backward shooting (`shoot_residual_eq_zero_iff`, `backward_path_solves`), the saddle slope
  `dC = −(t₂₁/t₂₂)dK` (`saddle_slope`).
* **Stationarity** (§16.3): `iid_isStrictlyStationary`, `covStationary_of_strictlyStationary`,
  `gamma_neg_eq_transpose`.
* **Sample moments** (16.6)–(16.10): consistency for ergodic processes (`sampleMean_consistent`,
  `sampleCov_consistent`, `sampleAutocov_consistent`, `sampleAutocorr_consistent`,
  `sampleCorr_consistent`) and for iid means (`sampleMean_iid_consistent`).
* **VAR and AR processes** (16.11)–(16.13), (16.16): `eq_16_11_covStationary`,
  `var_mean_tendsto`, `eq_16_12_cond_law`, `eq_16_16_stationary_law`, `ar2_stable_iff`.
* **Markov chains** (§16.4.2): (16.14)–(16.15) (`eq_16_14`, `eq_16_15`), the ergodic theorem
  (`markov_ergodic`), the linear system (`statSystem_iff`, `statSystem_solution`,
  `rank_one_sub_transpose`), the corrections (`rank_printed_counterexample`,
  `eigvec_neg_transpose`, `reach_counterexample`), the two-state chain and Table 16.1
  (`twoState_iterate`, `employment_stationary`, `table_16_1_u`, `table_16_1_e`).
* **Tauchen and Rouwenhorst** (Algorithms 16.4.1–16.4.2): `hmTauchen`, `algorithm_16_4_1_grid`,
  `algorithm_16_4_1_last`, `algorithm_16_4_1_markov`; `hmRouwenhorst_eq`,
  `algorithm_16_4_2_matches`, `algorithm_16_4_2_cond_var`, `algorithm_16_4_2_printed_grid_wrong`.
* **Filters** (§16.5): (16.17) (`linFilter_summable`, `linFilter_bound`, `linFilter_oneSided`),
  (16.18)–(16.19) (`eq_16_18`, `eq_16_19`, `hmK_gram`, `hmA_posDef`, `hp_trend_unique`), the
  limits (`hp_lambda_zero`, `hp_lambda_infty`), linear-trend invariance
  (`hp_cycle_linear_invariant`, `fn_13`), the corrections (`hmA_pentadiagonal`,
  `hmA_not_tridiagonal`, `hp_penalty_not_series_growth`, `hp_gain_strict`).

The [source map](docs/source-map.md) locates every item of the chapter.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Differences](HMDifferenceEquations/Differences.lean) | 9 | `Δⁿ`, (16.1) and its stability (HM §16.2.1, pp. 848–849) |
| [LinearStability](HMDifferenceEquations/LinearStability.lean) | 13 | (16.2)–(16.3), Theorem 16.2.1, the diagonal and saddle cases (HM §16.2.1, pp. 849–851) |
| [LocalStability](HMDifferenceEquations/LocalStability.lean) | 10 | (16.4)–(16.5), local asymptotic stability, `Wˢ_loc`, `Wᵘ_loc` (HM §16.2.2, pp. 851–854) |
| [Shooting](HMDifferenceEquations/Shooting.lean) | 15 | `x'' + x = 0`, boundary value problems, shooting, the saddle slope (HM §16.2.3, pp. 854–856) |
| [Stationarity](HMDifferenceEquations/Stationarity.lean) | 5 | Strict and covariance stationarity, iid, `Γ(k) = Γ(−k)′` (HM §16.3, pp. 856–859) |
| [SampleMoments](HMDifferenceEquations/SampleMoments.lean) | 10 | (16.6)–(16.10) and their consistency (HM §16.3.1, pp. 857–858) |
| [VAR](HMDifferenceEquations/VAR.lean) | 13 | (16.11)–(16.13), (16.16): VAR(1), AR(1), AR(2) (HM pp. 859–860, 864) |
| [MarkovChains](HMDifferenceEquations/MarkovChains.lean) | 26 | (16.14)–(16.15), the ergodic distribution, Table 16.1 (HM §16.4.2, pp. 860–863) |
| [Discretization](HMDifferenceEquations/Discretization.lean) | 16 | Algorithms 16.4.1 (Tauchen) and 16.4.2 (Rouwenhorst) (HM pp. 864–866) |
| [Filters](HMDifferenceEquations/Filters.lean) | 26 | (16.17)–(16.19), the HP filter (HM §16.5, pp. 866–869) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
