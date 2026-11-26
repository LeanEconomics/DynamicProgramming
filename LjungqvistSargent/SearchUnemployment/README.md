# Ljungqvist and Sargent Chapter 6: Search and Unemployment, in Lean

This is the `LjungqvistSargent/SearchUnemployment` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 6 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 6 studies search as dynamic programming with an accept/reject choice. The library
formalises the chapter text and the analytic part of all 27 exercises. The text covers McCall's
model, mean-preserving spreads, quits, waiting times, firing, the lake model, Neal's career
choice, learning about the offer distribution, the Burdett–Judd price distribution, Jovanovic's
matching model and its longer-horizon version, and the appendix on Markov wages. Offer
distributions are probability measures; the McCall continuation value comes from
Sargent–Stachurski's `AdditionalApplications`. Twenty-four printed errors and imprecisions are
corrected, with Lean counterexamples to eleven of them. Among them: Blackwell's theorem cannot
give Jovanovic's unbounded value function, which comes instead from a weighted-norm contraction;
positive serial correlation of Markov wages does not give a reservation wage; and for the book's
own data in Exercise 6.25 the exact optimal policy accepts `w = 2` but rejects `w = 3`. See
[corrections](docs/corrections.md). The library contains **351 theorems**.

* **Nonnegative random variables** (§6.2.1): (6.2.2) by the layer-cake formula (`eq_6_2_2`), the
  maximum of `n` draws (`nrv_maxDraw_cdf`, `eq_6_2_3`, `eq_6_2_4`, `nrv_Mn_mono`).
* **Mean-preserving spreads** (§6.2.2): (i)–(iii) (`IdenticalMeans`, `SingleCrossing`,
  `IntegralCondition`, `IsMPSCdf`, `mps_iii_of_i_ii`), transitivity and footnote 2's failure of
  it (`mps_trans`, `footnote_2`), (iv)–(v) (`mps_of_iv_v`, `mps_mixture_iv_v`).
* **McCall** (§6.3–6.3.2): (6.3.1)–(6.3.3) (`eq_6_3_1`, `mc_bellman_unique`, `eq_6_3_2`,
  `eq_6_3_3`, `mc_eq_6_3_3_iff`), `h` and `g` (`mcH`, `mc_h_deriv`, `mc_h_convex`, `eq_6_3_5`,
  `eq_6_3_6`), bounds and comparative statics (`mc_wstar_bounds`, `mc_wstar_strictMono`,
  `mc_mps_wstar`, `mc_val_mono_c`).
* **Quits and waiting times** (§6.3.3–6.3.4): A1–A3 (`eq_6_3_7`, `quit_A2_eq`, `quit_order`),
  the geometric waiting time on the path space and its mean (`wait_prob_first_accept`,
  `wait_mean`, `wait_recursive`, `footnote_4`, `footnote_4_deriv`, `wait_mean_mono_c`).
* **Firing** (§6.3.5): the Bellman equation and (6.3.8) (`fire_bellman`, `fire_bellman_unique`,
  `eq_6_3_8`, `footnote_5`, `footnote_6`), lower values and reservation wages (`fire_le`,
  `fire_lt`, `fire_not_strict`).
* **Lake model** (§6.4): (6.4.1) and convergence (`eq_6_4_1`, `eq_6_4_1_duration`,
  `lake_tendsto_U`), via AKMM's lake model.
* **Career choice** (§6.5): existence and uniqueness for general distributions (`eq_6_5_1`,
  `neal_bellman_unique`, `neal_v_mono`), (6.5.2)–(6.5.5) (`eq_6_5_2`, `neal_epsbar`,
  `neal_C_strictMono`, `eq_6_5_4`, `neal_thetabar_exists`, `eq_6_5_5`, `neal_J_unique`,
  `neal_epsbar_indep`, `neal_newlife`).
* **Learning** (§6.6): Bayes' law and the martingale property (`eq_6_6_1`, `eq_6_6_2`,
  `learn_martingale`, `learn_closed_form`, `learn_predictive`), almost-sure convergence
  (`learn_ae_tendsto`), the reservation wage `w̄(π)` (`eq_6_6_3`).
* **Burdett–Judd** (§6.7): (6.7.1)–(6.7.8) (`bj_min_cdf`, `eq_6_7_1`, `eq_6_7_2`, `eq_6_7_3`,
  `eq_6_7_4`, `eq_6_7_7`, `eq_6_7_8`, `bj_profit_max`), the equilibrium (`BJEquilibrium`,
  `bj_equilibrium`), the special cases and footnote 16 (`bj_case_q1`, `bj_case_q0`,
  `bj_case_interior`, `footnote_16`).
* **Jovanovic** (§6.8): the Gaussian posterior (`eq_6_8_2`, `jov_law_y`, `eq_6_8_3`),
  (6.8.4)–(6.8.17) (`eq_6_8_4`, `eq_6_8_5`, `eq_6_8_7`, `eq_6_8_8`, `eq_6_8_11`, `eq_6_8_12`,
  `jovPhi_contracting`, `eq_6_8_14_17`), the functional equation with Blackwell's conditions and
  the weighted-norm contraction (`jov_T_mono`, `jov_T_disc`, `jov_Vstar_unbounded`,
  `jov_T_weighted`, `jov_T_iterate`, `jov_T_unique`), endogenous statistics (`eq_6_8_18_19`,
  `jovStat_quit_antitone`).
* **Longer horizon** (§6.9): the Kalman filter (`lh_sigma_inv`, `lh_sigma_closed`,
  `lh_sigma_tendsto`, `lh_mean_closed`, `lh_var_decomp`), backward induction and reservation
  wages (`lhW_props`, `eq_6_9_6`), the `Q` map and the relaxation algorithm
  (`lh_Qmap_contracting`, `lh_algorithm`).
* **Appendix 6.A**: Markov-wage search (`appx_contracting`, `appx_iid_reservation`,
  `appx_counterexample`), the Jovanovic example (`eq_6_A_1`, `eq_6_A_2b`, `appx_delta`,
  `appx_gamma`, `appx_separation`).
* **Exercises** (6.1–6.27): McCall's model for other offer laws (the no-offer mixture, the best
  of two or of a random number of offers, seasons, `F_α` with atoms) and a comparison principle
  for reservation wages (`ex_wstar_le_of_posPart_le`, `exercise_6_1_mono`, `exercise_6_2_b`,
  `exercise_6_3_cdf`, `exercise_6_15`, `exercise_6_20_cdf`, `exercise_6_20_b`). Markov offers,
  choosing the number of offers, the Mortensen externality and variable labour supply
  (`exercise_6_4_b`, `exercise_6_5`, `exercise_6_6_c`, `exercise_6_7_hours`). Linear acceptance
  values for wage growth and career ladders (`ex_lin_antitone`, `exercise_6_8_mono`,
  `exercise_6_23_a_unique`). Finite horizons under spreads (`exercise_6_10_b`,
  `exercise_6_10_c`). Pissarides' effort and taxes, temporary insurance with three reservation
  wages, seasonal firing, reclassification (`exercise_6_11_b`, `exercise_6_14_e`,
  `exercise_6_16_b`, `exercise_6_22_bc`). Value iteration and policy improvement as Newton's method
  with an explicit quadratic bound (`exercise_6_19_b`, `exercise_6_19_c_newton`,
  `exercise_6_19_c`). Lowest-price search (`exercise_6_21_exists`, `exercise_6_21_b`). Bandits,
  assets and human capital (`exercise_6_17_a`, `exercise_6_13_disc`, `exercise_6_24`). Markov
  wages with the book's data (`exercise_6_25_b`, `exercise_6_25_c`, `exercise_6_25_d`). Neal's
  Markov chain and Neal with unemployment (`exercise_6_26_a`, `exercise_6_26_b`,
  `exercise_6_27_a`, `exercise_6_27_b`).

All names are in the namespace `LS.SearchUnemployment`. See the [source map](docs/source-map.md)
and the [corrections](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [NonnegativeRV](LSSearchUnemployment/NonnegativeRV.lean) | 11 | (6.2.1)–(6.2.4): means by the layer-cake formula, maxima of draws (LS §6.2.1, pp. 158–159) |
| [MeanPreservingSpread](LSSearchUnemployment/MeanPreservingSpread.lean) | 9 | (i)–(v), footnote 2 (LS §6.2.2, pp. 159–161) |
| [McCall](LSSearchUnemployment/McCall.lean) | 26 | (6.3.1)–(6.3.6), comparative statics in `c` and under spreads (LS §6.3–6.3.2, pp. 161–166) |
| [Quits](LSSearchUnemployment/Quits.lean) | 4 | (6.3.7), A1–A3 (LS §6.3.3, p. 167) |
| [WaitingTimes](LSSearchUnemployment/WaitingTimes.lean) | 10 | The geometric waiting time, footnote 4 (LS §6.3.4, pp. 168–169) |
| [Firing](LSSearchUnemployment/Firing.lean) | 15 | (6.3.8), footnotes 5–6, lower values with firing (LS §6.3.5, pp. 169–171) |
| [LakeModel](LSSearchUnemployment/LakeModel.lean) | 4 | (6.4.1) and convergence (LS §6.4, pp. 171–172) |
| [CareerChoice](LSSearchUnemployment/CareerChoice.lean) | 29 | Neal's model, (6.5.1)–(6.5.5) (LS §6.5, pp. 173–177) |
| [Learning](LSSearchUnemployment/Learning.lean) | 9 | (6.6.1)–(6.6.3), the posterior martingale (LS §6.6, pp. 177–182) |
| [BurdettJudd](LSSearchUnemployment/BurdettJudd.lean) | 20 | (6.7.1)–(6.7.8), the equilibrium, footnote 16 (LS §6.7, pp. 182–187) |
| [GaussianSmoothing](LSSearchUnemployment/GaussianSmoothing.lean) | 16 | (6.8.2)–(6.8.3), Gaussian smoothing (LS §6.8, pp. 189–190) |
| [Jovanovic](LSSearchUnemployment/Jovanovic.lean) | 26 | (6.8.4)–(6.8.17), the weighted-norm contraction (LS §6.8.1, pp. 191–195) |
| [JovanovicStatistics](LSSearchUnemployment/JovanovicStatistics.lean) | 9 | (6.8.18)–(6.8.19), quit probabilities (LS §6.8.2, pp. 195–197) |
| [LongerHorizon](LSSearchUnemployment/LongerHorizon.lean) | 14 | (6.9.1)–(6.9.6), the algorithm (LS §6.9, pp. 197–199) |
| [Appendix](LSSearchUnemployment/Appendix.lean) | 8 | Markov-wage search, (6.A.1)–(6.A.2) (LS Appendix 6.A, pp. 201–204) |
| [Exercises1](LSSearchUnemployment/Exercises1.lean) | 20 | Exercises 6.1–6.3, 6.15: other offer laws, comparison of reservation wages (LS pp. 204–207, 214) |
| [Exercises2](LSSearchUnemployment/Exercises2.lean) | 11 | Exercises 6.4–6.7: Markov offers, choosing `n`, Mortensen, labour supply (LS pp. 207–209) |
| [Exercises3](LSSearchUnemployment/Exercises3.lean) | 26 | Exercises 6.8–6.10, 6.12, 6.23: linear acceptance values, finite horizons, financial income (LS pp. 209–212, 219) |
| [Exercises4](LSSearchUnemployment/Exercises4.lean) | 24 | Exercises 6.11, 6.14, 6.16, 6.22: effort and taxes, temporary insurance, seasonal firing, reclassification (LS pp. 211–219) |
| [Exercises5](LSSearchUnemployment/Exercises5.lean) | 8 | Exercise 6.19: value iteration, policy improvement as Newton's method (LS p. 217) |
| [Exercises6](LSSearchUnemployment/Exercises6.lean) | 13 | Exercises 6.13, 6.17, 6.18, 6.24: assets, bandits, on-the-job search, human capital (LS pp. 212–220) |
| [Exercises7](LSSearchUnemployment/Exercises7.lean) | 20 | Exercises 6.20–6.21: `F_α` with atoms, lowest-price search (LS pp. 217–218) |
| [Exercises8](LSSearchUnemployment/Exercises8.lean) | 19 | Exercises 6.25–6.27: Markov wages with the book's data, Neal's chain, Neal with unemployment (LS pp. 220–222) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
