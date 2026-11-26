# Ljungqvist and Sargent Chapter 2: Time Series, in Lean

This is the `LjungqvistSargent/TimeSeries` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 2 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages (pp. 29–104). Run the commands below from this
directory. [Return to the library index](../../README.md).

Chapter 2 builds the two workhorses of the book: finite Markov chains and the linear stochastic
difference equation `x_{t+1} = Ax_t + Cw_{t+1}`. The project proves Theorems 2.2.1–2.2.5 and 2.3.1
(stationary distributions, asymptotic stationarity, invariant functions, ergodicity as
extremality, the Markov-chain strong law), the moments, prediction formulas and quadratic sums of
the linear state space with Howard's improvement step, population regression, Gaussian
likelihoods, the Kalman filter derived by regression and its innovations representation as an
infinite-order VAR, Muth's and Jovanovic's filtering examples, the spectral density with its
inversion formula, the LQ permanent income model (Hall's random walk, cointegration, debt
dynamics, the two classic examples), the difference equations of Appendix 2.A, and the analytic
parts of all 30 exercises. Thirteen printed errors are recorded with proofs and counterexamples in
[corrections](docs/corrections.md) (among them Theorem 2.2.3's limit, Figures 2.11.3–2.11.4,
footnote 30's sign of `u‴`, the unit eigenvalue in Exercises 2.4–2.5, the discount factors of
Exercise 2.27 and the order of `R` and `A′ʲ` in Exercise 2.29); simulations, figures and Matlab
parts are listed in the [source map](docs/source-map.md). The project depends on
Sargent–Stachurski's `MarkovDynamics`, Miao's `ErgodicTheory`, `MarkovProcesses` and
`PartialInformation`, and AKMM's `RealBusinessCycles`. The library contains **338 theorems**.

* **Markov chains** (§2.2–§2.2.6, §2.2.9): Assumption M, `ψ_{t+1}′ = ψ_t′P` (`eq_2_2_2`),
  stationary distributions (`eq_2_2_4`, `chain_exists_stationary`), Examples 1–2, Theorems
  2.2.1–2.2.2 (`theorem_2_2_1`, `theorem_2_2_2`), forecasting (`eq_2_2_5`–`eq_2_2_10`,
  `chain_resolvent`) and the likelihood (`eq_2_2_15`, `chain_lik_multinomial`).
* **Invariance and ergodicity** (§2.2.7): invariant functions (`eq_2_2_13`), Theorem 2.2.4
  (`theorem_2_2_4`), ergodic iff extreme (`erg_ergodic_iff_extreme`), Examples 1–3.
* **Laws of large numbers** (§2.2.7, §2.3): Theorem 2.2.3 corrected (`theorem_2_2_3`), Theorem
  2.2.5 (`theorem_2_2_5`), Theorem 2.3.1 (`theorem_2_3_1`).
* **Linear state space** (§2.4–§2.4.4): Examples 1–3, Conditions A1–A3, moments and the Lyapunov
  equation (`eq_2_4_7`–`eq_2_4_16`), impulse responses and prediction (`eq_2_4_17`, `eq_2_4_18`).
* **Quadratic sums and Howard's algorithm** (§2.4.5): (2.4.19)–(2.4.20) (`eq_2_4_19_20`),
  `qs_nu_unique`, (2.4.23)–(2.4.28), Howard and Riccati steps (`qs_howard_fixed_riccati`).
* **Regression and likelihood** (§2.5, §2.6, §2.8): normal equations (`eq_2_5_2`–`eq_2_5_4`),
  Gaussian densities and the prediction-error decomposition (`eq_2_6_2`, `eq_2_6_3`, `eq_2_8_3`).
* **Kalman filter** (§2.7–§2.8): the gain by regression (`kal_regression`), the Joseph and Riccati
  forms (`eq_2_7_12`, `eq_2_7_15`), orthogonal innovations (`kal_innov_orth`).
* **Innovations and VARs** (§2.9): (2.9.2)–(2.9.4) (`eq_2_9_2`, `eq_2_9_3`, `eq_2_9_4`).
* **Muth and Jovanovic** (§2.10): the scalar Riccati map, its fixed point and global convergence
  (`muth_converge`), the gain (`muth_K_strictMono`), (2.10.5)–(2.10.7); precision additivity
  (`eq_2_10_8`, `eq_2_10_9`) and footnote 24 (`jov_fn24`).
* **Spectrum** (§2.11): (2.11.1), the inversion formula (`spec_inversion`), (2.11.2)
  (`eq_2_11_2`) and two figure corrections.
* **Permanent income** (§2.12): (2.12.7)–(2.12.11), the decision rule (2.12.18) with the budget
  constraint (`pih_budget`), Euler equation (`eq_2_12_6`), random walk (`eq_2_12_15`),
  cointegration (`eq_2_12_19`), debt dynamics (`eq_2_12_20`), Examples 1–2
  (`eq_2_12_21`–`eq_2_12_25`), uniqueness of the stabilising consumption (`pih_unique_jump`) and
  footnote 30 corrected (`pih_fn30`).
* **Difference equations** (Appendix 2.A): (2.A.2), (2.A.5), uniqueness of bounded solutions
  (`de_bounded_unique`) and (2.A.7) (`eq_2_A_7`, `de2_solves`, `de2_bounded`).
* **Exercises 2.1–2.30**: `exercise_2_k_*` (index in the source map).

All names are in the namespace `LS.TimeSeries`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [MarkovChains](LSTimeSeries/MarkovChains.lean) | 31 | Markov chains, stationarity, Theorems 2.2.1–2.2.2, forecasting, likelihood (LS §2.2–§2.2.6, §2.2.9, pp. 29–35, 40) |
| [Ergodicity](LSTimeSeries/Ergodicity.lean) | 26 | Invariant functions, Theorem 2.2.4, ergodicity (LS §2.2.7, pp. 36–39) |
| [MarkovLLN](LSTimeSeries/MarkovLLN.lean) | 14 | Theorems 2.2.3, 2.2.5, 2.3.1 (LS §2.2.7, §2.3, pp. 36–38, 41–42) |
| [LinearStateSpace](LSTimeSeries/LinearStateSpace.lean) | 24 | Stochastic linear difference equations, moments, prediction (LS §2.4–§2.4.4, pp. 42–49) |
| [QuadraticSums](LSTimeSeries/QuadraticSums.lean) | 16 | Geometric sums of quadratic forms, Howard's algorithm (LS §2.4.5, pp. 50–53) |
| [Regression](LSTimeSeries/Regression.lean) | 7 | Population regression (LS §2.5, pp. 53–55) |
| [Likelihood](LSTimeSeries/Likelihood.lean) | 9 | Gaussian likelihoods (LS §2.6, §2.8, pp. 42, 55–56, 61–62) |
| [KalmanFilter](LSTimeSeries/KalmanFilter.lean) | 19 | The Kalman filter (LS §2.7–§2.8, pp. 57–62) |
| [InnovationsVAR](LSTimeSeries/InnovationsVAR.lean) | 7 | Innovations representation, infinite-order VAR (LS §2.9, pp. 62–64) |
| [Muth](LSTimeSeries/Muth.lean) | 22 | Muth's reverse engineering (LS §2.10.1, pp. 64–67) |
| [Jovanovic](LSTimeSeries/Jovanovic.lean) | 9 | Jovanovic's signal extraction (LS §2.10.2, pp. 67–68) |
| [Spectrum](LSTimeSeries/Spectrum.lean) | 17 | The spectral density and inversion (LS §2.11, pp. 68–72) |
| [PermanentIncome](LSTimeSeries/PermanentIncome.lean) | 28 | The LQ permanent income model (LS §2.12, pp. 72–82) |
| [DifferenceEquations](LSTimeSeries/DifferenceEquations.lean) | 12 | Linear difference equations (LS Appendix 2.A, pp. 82–84) |
| [Exercises1](LSTimeSeries/Exercises1.lean) | 39 | Exercises 2.1–2.15 (LS pp. 85–93) |
| [Exercises2](LSTimeSeries/Exercises2.lean) | 58 | Exercises 2.16–2.30 (LS pp. 93–104) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
