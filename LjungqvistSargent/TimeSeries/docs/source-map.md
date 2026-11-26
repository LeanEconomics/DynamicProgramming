# Source map: Ljungqvist and Sargent, Chapter 2 (Time Series)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 2, printed pp. 29–104. All Lean names are in the namespace `LS.TimeSeries`.
"Source" is the book reference at the start of each docstring ("supporting" marks definitions and
lemmas the book does not state separately). Departures and printed errors are in
[corrections](corrections.md).

## Exercise index

| Exercise | Lean | Not formalised |
|---|---|---|
| 2.1 | `exercise_2_1_a`, `exercise_2_1_b`, `exercise_2_1_c` | — |
| 2.2 | `exercise_2_2_exists`, `exercise_2_2_unique` | — |
| 2.3 | `exercise_2_3_a`, `exercise_2_3_b`, `exercise_2_3_b_indifferent`, `exercise_2_3_c`, `exercise_2_3_d`, `exercise_2_3_e` | — (V is equal for both processes for every γ) |
| 2.4 | `exercise_2_4_a`, `exercise_2_4_unit_root`, `exercise_2_4_mean`, `exercise_2_4_b_i`, `exercise_2_4_b_iii`, `exercise_2_4_b_v` | (b) iv (fourth-order variance), (c)–(e): numerical |
| 2.5 | `exercise_2_5_a`, `exercise_2_5_unit_root` (with `eq_2_4_19_20`) | (b): numerical |
| 2.6 | — | numerical only (moments, a population regression) |
| 2.7 | — | Matlab only (bigshow3) |
| 2.8 | `exercise_2_8_a`, `exercise_2_8_b`, `exercise_2_8_b_continuum`, `exercise_2_8_c`, `exercise_2_8_d`, `exercise_2_8_d_bubble`, `exercise_2_8_e` | the convergence of the forward sum under (4) is stated, not proved (the forward identity and the non-vanishing bubble term are proved) |
| 2.9 | `exercise_2_9_a` (via `ex9_quad`, `qs_quad_expect`) | (b): an econometric procedure |
| 2.10 | `exercise_2_10` | — |
| 2.11 | `exercise_2_11` | — |
| 2.12 | `exercise_2_12` | — |
| 2.13 | `exercise_2_13_a`, `exercise_2_13_a_eig` | (b)–(c): Matlab (Howard iteration, impulse responses) |
| 2.14 | `exercise_2_14_a`, `exercise_2_14_b`, `exercise_2_14_c` | — |
| 2.15 | `exercise_2_15`, `exercise_2_15_zeros` | the plots |
| 2.16 | `exercise_2_16_a`, `exercise_2_16_b` | — |
| 2.17 | `exercise_2_17_a`, `exercise_2_17_a_ergodic`, `exercise_2_17_b`, `exercise_2_17_c`, `exercise_2_17_e`, `exercise_2_17_f`, `exercise_2_17_g` | (d) the a.s. frequency limits of pairs (needs the LLN for the pair chain; the limits are the `g_ij` of (c)); the reservation-wage estimator in (e); (h) asymptotic covariance |
| 2.18 | `exercise_2_18_a`, `exercise_2_18_b`, `exercise_2_18_b_invariant`, `exercise_2_18_c`, `exercise_2_18_e` | (e) in its almost-sure form (proved for the distributions of `y_t`) |
| 2.19 | `exercise_2_19_a`, `exercise_2_19_a_IQ`, `exercise_2_19_c` | (b): Matlab simulation |
| 2.20 | `exercise_2_20_a`, `exercise_2_20_b`, `exercise_2_20_c` | the printed 14-digit decimal of `(1 + √3)/2` |
| 2.21 | `exercise_2_21` | — |
| 2.22 | `exercise_2_22_a`, `exercise_2_22_b_error`, `exercise_2_22_b`, `exercise_2_22_b_riccati` | the moment statement `Ea a' = GΣG' + DD'` (Ω enters as the algebraic object) |
| 2.23 | `exercise_2_23_a`, `exercise_2_23_d` (with `jov_Sigma`) | (b) Markov property; (e) experimentation (open-ended); a.s. convergence of `m_t` (mean-square convergence via `Σ_t → 0` is proved) |
| 2.24 | `exercise_2_24_d`, `exercise_2_24_f` | (a), (b), (c), (e): definitions and verbal Markov arguments |
| 2.25 | (a) = `eq_2_12_21`, `eq_2_12_23`, `eq_2_12_24`; `exercise_2_25_b`, `exercise_2_25_c` | — |
| 2.26 | `exercise_2_26_a`, `exercise_2_26_a_precision`, `exercise_2_26_c` | (b) Matlab; (c) proved as divergence of the precision in every direction, not as the matrix limit `Σ_t → 0` |
| 2.27 | `exercise_2_27_a`, `exercise_2_27_b`, `exercise_2_27_d`, `exercise_2_27_e`, `exercise_2_27_e_printed_false`, `exercise_2_27_f` | (c) is the statement `b' = b − y + .75` (in `exercise_2_27_a`) |
| 2.28 | `exercise_2_28_b`, `exercise_2_28_c`, `exercise_2_28_d`, `exercise_2_28_f` | (a), (e): fundamentalness / Markov questions, beyond the text, deferred (Wold) |
| 2.29 | `exercise_2_29_a`, `exercise_2_29_b`, `exercise_2_29_forward`, `exercise_2_29_printed_false`, `exercise_2_29_d` | (c) (it is (2.4.10) with `A` replaced by `A'`), (e) open-ended |
| 2.30 | `exercise_2_30_b`, `exercise_2_30_c`, `ex30_IsMPE`, `exercise_2_30_mpe_instance`, `exercise_2_30_g`, `exercise_2_30_j` | (a) interpretation; (h)–(i) the dictator's Bellman equations and time inconsistency |

## Not formalised (text)

| Source | Item | Reason |
|---|---|---|
| §2.2.8 | simulating a Markov chain (`markov.m`) | Matlab code |
| §2.6, §2.8 | hill-climbing maximum likelihood, Bayesian computation | numerical methods; the likelihood formulas are proved |
| §2.9 | conditioning on the semi-infinite past; Wold decomposition, fundamentalness (fn 33) | beyond the text, deferred |
| §2.9.3 | interpretation of VARs | narrative |
| Figures 2.10.1, 2.11.1–2.11.4 | plots and their qualitative descriptions | figures (two printed slips proved: `spec_fig_2_11_3`, `spec_fig_2_11_4`) |
| footnote 25, §2.11 | (2.11.2) with a unit eigenvalue for the constant | `eq_2_11_2` assumes `A` stable |
| footnote 30, p. 74 | "consumption stochastically diverges to +∞" | Chapter 17's argument (a.s. divergence at `βR = 1`), not this chapter's; the Jensen step is `pih_fn30` |
| §2.12.4 | cross-section evidence | narrative; the linear variance growth is `pih_var_linear`, `pih_var_tendsto` |
| (2.12.26)–(2.12.28) | the eigenvector decomposition of `Ã` | Chapter 5's machinery; the content (a unique stabilising `c_t`) is `pih_unique_jump` |
| §2.13 | concluding remarks | narrative |

## Theorems by module

### MarkovChains (`LSTimeSeries/MarkovChains.lean`)

| Source | Claim | Lean |
|---|---|---|
| Assumption M, p. 30 | `P` is a stochastic matrix (nonnegative, rows summing to one, (2.2.1)) and the initial distribution `ψ₀` is a probability vector | `chain_AssumptionM` |
| p. 30 | a stochastic matrix in the sense of (2.2.1) is a row-stochastic matrix | `chain_isMarkov_iff_rowStochastic` |
| p. 30 | `Prob(x_{t+2} = e_j \| x_t = e_i) = Σ_h P_ih P_hj = P⁽²⁾_ij` | `chain_two_step` |
| p. 30 | iterating, `P⁽ᵏ⁺¹⁾_ij = Σ_h P⁽ᵏ⁾_ih P_hj`, so `Prob(x_{t+k} = e_j \| x_t = e_i)` is the `(i, j)` entry of `Pᵏ` | `chain_pow_succ` |
| p. 31 | the unconditional distribution `ψₜ' = ψ₀'Pᵗ` of `x_t` | `chain_dist` |
| (2.2.2), p. 31 | `ψ_{t+1}' = ψₜ'P` | `eq_2_2_2` |
| p. 31 | under Assumption M every `ψₜ = ψ₀Pᵗ` is a probability vector | `chain_dist_isDistribution` |
| (2.2.3), p. 31 | `ψ` is a **stationary** (invariant) distribution: a distribution with `ψ' = ψ'P` | `chain_IsStationary` |
| (2.2.3)–(2.2.4), p. 31 | `ψ' = ψ'P` iff `(I − P')ψ = 0`, i.e. `ψ` is an eigenvector of `P'` with unit eigenvalue | `eq_2_2_4` |
| (supporting) | The stationary distributions of LS are those of Miao (Definition 3.1.5) | `chain_isStationary_iff_mc` |
| p. 31 | every (finite, nonempty) stochastic matrix has at least one stationary distribution (Miao's existence theorem, p. 97) | `chain_exists_stationary` |
| p. 31 | a stochastic matrix has the unit eigenvalue, with right eigenvector `1`, and every stationary distribution is a unit eigenvector of `P'` | `chain_unit_eigenvalue` |
| (supporting) | The transition matrix of Example 1 (LS, p. 32) | `chain_P1` |
| Example 1, p. 32 | states 1 and 3 are absorbing, and a distribution is stationary iff it puts zero probability on state 2 | `chain_example1_stationary` |
| Example 1, p. 32 | `[1 0 0]` and `[0 0 1]` are two distinct stationary distributions (the unit eigenvalue of `P'` is repeated) | `chain_example1_two` |
| (supporting) | The transition matrix of Example 2 (LS, p. 32) | `chain_P2` |
| Example 2, p. 32 | the unique stationary distribution is `[0 9/14 5/14]` | `chain_example2_stationary` |
| Example 2, p. 32 | states 2 and 3 form an absorbing subset (no transition leaves them), and the printed `[0 .6429 .3571]` is `[0 9/14 5/14]` rounded to four decimals | `chain_example2_printed` |
| Definition 2.2.1, pp. 32–33 | `ψ∞` is the unique stationary distribution and `ψ₀'Pᵗ = (P')ᵗψ₀ → ψ∞` for every initial distribution `ψ₀`: the chain is asymptotically stationary ... | `chain_IsAsympStationary` |
| Theorem 2.2.2, p. 33 | if `Pⁿ ≫ 0` for some `n ≥ 1`, then `P` has a unique stationary distribution and the chain is asymptotically stationary | `theorem_2_2_2` |
| Theorem 2.2.1, p. 33 | if `P_ij > 0` for all `i, j`, then `P` has a unique stationary distribution and the chain is asymptotically stationary | `theorem_2_2_1` |
| (supporting) | Correction to Theorems 2.2.1–2.2.2 (LS, p. 33): on an empty state space there is no distribution, although `Pⁿ ≫ 0` holds vacuously; the theorems ... | `chain_no_distribution_of_isEmpty` |
| (2.2.5), p. 33 | `E[x_{t+1} \| x_t = eᵢ] = Σⱼ P_ij eⱼ = P'eᵢ`, the transpose of row `i` | `eq_2_2_5` |
| (2.2.6), p. 33 | the disturbance `v_{t+1} = x_{t+1} − P'x_t` has conditional mean zero: `Σⱼ P_ij (eⱼ − P'eᵢ) = 0` when the rows of `P` sum to one | `eq_2_2_6` |
| (2.2.7), p. 33 | with `y_t = ȳ'x_t`, `y_t = ȳᵢ` when `x_t = eᵢ`, and `ȳ'P'x = x'Pȳ`; so `E[y_{t+1} \| x_t] = x_t'Pȳ` | `eq_2_2_7` |
| (2.2.8), p. 34 | `E(y_{t+1} \| x_t = eᵢ) = Σⱼ P_ij ȳⱼ = (Pȳ)ᵢ` | `eq_2_2_8` |
| (2.2.9), p. 34 | `E(y_{t+2} \| x_t = eᵢ) = Σₖ P⁽²⁾_ik ȳₖ = (P²ȳ)ᵢ` | `eq_2_2_9` |
| p. 34 (the law of iterated expectations) | `E[E(y_{t+2} \| x_{t+1}) \| x_t = eᵢ] = Σⱼ P_ij Σₖ P_jk ȳₖ = (P²ȳ)ᵢ = E(y_{t+2} \| x_t = eᵢ)` | `chain_iterated_expectations` |
| p. 34 | `Ey_t = (ψ₀'Pᵗ)ȳ`, and `Ey₁ = ψ₁'ȳ = ψ₀'(Pȳ) = E[E(y₁ \| x₀)]` | `chain_uncond_mean` |
| (2.2.10), p. 35 | `E[y_{t+k} \| x_t = eᵢ] = Σⱼ P⁽ᵏ⁾_ij ȳⱼ = (Pᵏȳ)ᵢ`; stacked over `i`, `E[y_{t+k} \| x_t] = Pᵏȳ` | `eq_2_2_10` |
| p. 35 (the resolvent) | for `β ∈ [0, 1)`, `I − βP` is invertible and `Σₖ βᵏ E[y_{t+k} \| x_t = eᵢ] = [(I − βP)⁻¹ȳ]ᵢ` | `chain_resolvent` |
| p. 35 | if the `n` vectors `h₁, …, hₙ` are linearly independent (`h` invertible) and the one-step forecasts are `Ph = J`, then `P = Jh⁻¹` | `chain_P_of_forecasts` |
| p. 35 | two transition matrices with the same one-step forecasts of `n` linearly independent functions are equal | `chain_forecasts_determine` |
| (2.2.15), p. 40 | the likelihood `L = P_{i_{T−1}i_T} ⋯ P_{i₀i₁} ψ_{0,i₀}` of the path `(x₀, …, x_T) = (e_{i₀}, …, e_{i_T})` | `chain_lik` |
| (2.2.15), p. 40, recursively | the likelihood of `(x₀, …, x_{T+1})` is that of `(x₀, …, x_T)` times the transition probability `P_{i_T i_{T+1}}` | `eq_2_2_15` |
| (supporting) | The number `n_ij` of one-period transitions from state `i` to state `j` in a sample path | `chain_count` |
| p. 40 | the likelihood in multinomial form, `L = ψ_{0,i₀} Πᵢ Πⱼ P_ij^{n_ij}` | `chain_lik_multinomial` |
| p. 40 (first use of (2.2.15)) | the total probability of the paths of length `T` that end in state `j` is the unconditional probability `(ψ₀'Pᵀ)ⱼ` of `x_T = e_j` | `chain_lik_marginal` |
| p. 40 | the likelihood is a probability distribution on the paths of length `T`: under Assumption M the likelihoods of all paths sum to one | `chain_lik_sum` |

### Ergodicity (`LSTimeSeries/Ergodicity.lean`)

| Source | Claim | Lean |
|---|---|---|
| Definition 2.2.2, p. 36 | `y_t = ȳ'x_t` is **invariant** under `(P, ψ)`: `y_{t+1} = y_t` for every transition `x_t = eᵢ → x_{t+1} = eⱼ` of positive probability (`ψᵢ > 0`, ... | `erg_IsInvariantFn` |
| p. 36 | an invariant function stays at `y₀` along every positive-probability path: `ψᵢ > 0`, `P⁽ᵗ⁾_ij > 0` imply `ȳⱼ = ȳᵢ` | `erg_invariantFn_pow` |
| p. 36 | conversely, invariance along one-step transitions is the case `t = 1` | `erg_invariantFn_of_pow` |
| (2.2.13), p. 38 | (2.2.12) in matrix form, `Pȳ = ȳ` iff `(P − I)ȳ = 0`: `ȳ` is a right eigenvector of `P` with unit eigenvalue | `eq_2_2_13` |
| proof of Theorem 2.2.4, p. 37 | expanding `E(y_{t+1} − y_t)²` under `(P, ψ)`, `Σᵢ ψᵢ Σⱼ P_ij (ȳⱼ − ȳᵢ)² = Σⱼ (ψ'P)ⱼ ȳⱼ² − 2 Σᵢ ψᵢ ȳᵢ (Pȳ)ᵢ + Σᵢ ψᵢ ȳᵢ²` | `erg_sq_dev_eq` |
| proof of Theorem 2.2.4, p. 37 | if `ψ` is stationary and `(Pȳ)ᵢ = ȳᵢ` wherever `ψᵢ > 0`, then `E(y_{t+1} − y_t)² = 0` | `erg_sq_dev_zero` |
| Theorem 2.2.4 in the form its proof gives (p. 37) | if `(P, ψ)` is stationary and `(Pȳ)ᵢ = ȳᵢ` for every state of positive probability, then `y` is invariant | `theorem_2_2_4_support` |
| Theorem 2.2.4, p. 37 | if `(P, ψ)` is a stationary Markov chain and `E[y_{t+1} \| x_t] = y_t` (2.2.12), i.e. `Pȳ = ȳ`, then `y_t = ȳ'x_t` is invariant: a martingale that ... | `theorem_2_2_4` |
| p. 38 | under a stationary `ψ`, invariant functions are exactly the right unit eigenvectors of `P` on the support of `ψ` | `erg_invariantFn_iff` |
| Definition 2.2.3, p. 38 | the stationary chain `(P, ψ)` is **ergodic** if the only invariant functions are constant with probability one under `ψ`: `ȳᵢ = ȳⱼ` whenever `ψᵢ, ... | `erg_IsErgodic` |
| (supporting) | A set `A` that no transition leaves receives no probability flow from outside under a stationary distribution: `ψᵢP_ij = 0` for `i ∉ A`, `j ∈ A` | `erg_closed_mass` |
| (supporting) | The support `{ν > 0}` of a nonnegative invariant measure `ν = ν'P` is closed: no transition leaves it | `erg_support_closed` |
| (supporting) | The indicator of a closed set is invariant under every stationary distribution | `erg_indicator_invariant` |
| (supporting) | An ergodic stationary distribution dominates no other stationary distribution: if `cφ ≤ ψ` for some `c > 0` and both are stationary, then `φ = ψ` | `erg_eq_of_le` |
| (supporting) | If `ψ` is stationary and `y` invariant, the restriction of `ψ` to a level set of `y` is again an invariant measure | `erg_restrict_invariant` |
| Remark, p. 38 | a stationary distribution `ψ` makes `(P, ψ)` ergodic iff `ψ` is an extreme point of the convex set of stationary distributions | `erg_ergodic_iff_extreme` |
| Remark, p. 38, and Exercise 2.10 | the set of stationary distributions is convex | `erg_stationary_convex` |
| Remark, p. 38 | every stationary distribution is a convex combination `Σ b_C ψ̃⁽ᶜ⁾` of the "basis" stationary distributions `ψ̃⁽ᶜ⁾` (one for each recurrent class ... | `erg_stationary_decomposition` |
| (supporting) | The swap chain `[[0, 1], [1, 0]]` of Example 1 (LS, p. 39) | `erg_swap` |
| Example 1, p. 39 | the swap chain has the unique stationary distribution `[.5 .5]` | `erg_swap_stationary` |
| Example 1, p. 39 | the invariant functions `Pȳ = ȳ` of the swap chain are the constants `[α α]'` | `erg_swap_invariant` |
| Example 1, p. 39 | the swap chain with `[.5 .5]` is ergodic | `erg_swap_ergodic` |
| Example 2, p. 39 | for the identity chain every distribution `γe₁ + (1 − γ)e₂`, `γ ∈ [0, 1]`, is stationary | `erg_identity_stationary` |
| Example 2, p. 39 | for the identity chain every vector `ȳ` satisfies `Pȳ = ȳ` | `erg_identity_all_invariant` |
| Example 2, p. 39 | the identity chain with `γe₁ + (1 − γ)e₂` is ergodic iff `γ ∈ {0, 1}` | `erg_identity_ergodic_iff` |
| (supporting) | The chain of Example 3 (LS, p. 39) | `erg_P3` |
| Example 3, p. 39 | the stationary distributions are `γ[1/3 2/3 0]' + (1 − γ)[0 0 1]'`, `γ ∈ [0, 1]` | `erg_ex3_stationary` |
| Example 3, p. 39 | the invariant functions `Pȳ = ȳ` are `α₁[1 1 0]' + α₂[0 0 1]'`, i.e. `ȳ₁ = ȳ₂` | `erg_ex3_invariant` |
| Example 3, p. 39 | the chain with `γ[1/3 2/3 0]' + (1 − γ)[0 0 1]'` is ergodic iff `γ ∈ {0, 1}` | `erg_ex3_ergodic_iff` |

### MarkovLLN (`LSTimeSeries/MarkovLLN.lean`)

| Source | Claim | Lean |
|---|---|---|
| (supporting) | The measure `Σⱼ ψⱼ δⱼ` of a vector `ψ` (a distribution when `ψ` is one) | `lln_measure` |
| (supporting) | The Markov kernel `i ↦ Σⱼ P_ij δⱼ` of the transition matrix `P` | `lln_kernel` |
| (supporting) | A distribution gives a probability measure | `lln_isProbabilityMeasure` |
| (supporting) | A stochastic matrix gives a Markov kernel | `lln_isMarkovKernel` |
| (supporting) | Integrals against `lln_measure ψ` are the finite sums `Σᵢ ψᵢ f(i)` | `lln_integral` |
| (supporting) | A property that holds almost surely under `lln_measure ψ` holds at every state of positive probability | `lln_ae_pos` |
| (supporting) | A stationary distribution of `P` is an invariant measure of the kernel: `P ∘ₘ ψ = ψ` | `lln_isInvariant` |
| (supporting) | An ergodic finite chain (Definition 2.2.3) has an ergodic invariant measure: every `P`-invariant set has probability `0` or `1` | `lln_isErgodicMeasure` |
| (supporting) | An ergodic finite chain gives an extreme point of the invariant distributions of the kernel (Miao, Theorem 4.3.1) | `lln_extreme` |
| Theorem 2.2.3, p. 36 | , corrected: for a stationary chain `(P, ψ)`, with probability one, `(1/T) Σ_{t<T} y_t` converges to `E[y₀ \| 𝓘]`, the conditional expectation of ... | `theorem_2_2_3` |
| Theorem 2.2.5, p. 38 | for a stationary and ergodic chain `(P, ψ)` and every initial state `x₀ = eᵢ` of positive probability, `(1/T) Σ_{t=1}^T y_t → E[y₀] = Σⱼ ψⱼȳⱼ` ... | `theorem_2_2_5` |
| (supporting) | The example of p. 36: for `P = I` with `ȳ = [10 0]'`, starting from state 1 the sample average converges to `10`, and starting from state 2 to ... | `lln_identity_paths` |
| (supporting) | Correction to Theorem 2.2.3 (LS, p. 36): for the swap chain and `ȳ = [1 0]'`, the conditional expectation `E[y_s \| x₀ = e₁] = (Pˢȳ)₁` alternates ... | `lln_swap_not_tendsto` |
| Theorem 2.3.1, p. 42 | let `(P, μ)` be a stationary and ergodic Markov process on a measurable state space and `y` a measurable function with `E\|y\| < ∞`. Then `(1/T) ... | `theorem_2_3_1` |

### LinearStateSpace (`LSTimeSeries/LinearStateSpace.lean`)

| Source | Claim | Lean |
|---|---|---|
| Example 1, p. 44 | `z_{t+1} = α + ρ₁z_t + ρ₂z_{t−1} + w_{t+1}` in the form (2.4.3) with state `[z_t z_{t−1} 1]'` (here `z_t` is `z (t + 1)`) | `lss_example1` |
| Example 2, p. 44 | `z_{t+1} = ρz_t + w_{t+1} + γw_t` in the form (2.4.3) with state `[z_t w_t]'` and observation `z_t = [1 0]x_t` | `lss_example2` |
| (supporting) | The companion matrix of (2.4.5) for the fourth-order vector autoregression (2.4.4): block row `0` is `[A₁ A₂ A₃ A₄]`, block row `a + 1` is the ... | `lss_companion` |
| Example 3, p. 44 | the VAR (2.4.4) `z_{t+1} = Σ_{j=1}^4 Aⱼz_{t+1−j} + C_yw_{t+1}` is the first-order system (2.4.5) with state `[z_t z_{t−1} z_{t−2} z_{t−3}]'` (here ... | `lss_example3` |
| p. 43 | Assumption A1 implies Assumption A2. If each `w_{t+1}` is independent of the information `ℱ_t`, has mean zero and `Ew_{t+1}w'_{t+1} = I` (as an ... | `lss_A1_implies_A2` |
| p. 43 | Assumption A2 implies Assumption A3: the shocks are a white noise with `Ew_{t+1} = 0`, `Ew_{t+1}w'_{s+1} = 0` (`s ≠ t`) and `Ew_{t+1}w'_{t+1} = I` | `lss_A2_implies_A3` |
| Definition 2.4.2, p. 45 | a real square matrix is **stable** if all its eigenvalues are strictly less than one in modulus | `lss_IsStable` |
| (supporting) | The transition matrix `[[1, 0], [0, Ã]]` of (2.4.6) (LS, p. 45), the first block being the constant | `lss_blockA` |
| (2.4.6), p. 45 | `Aᵗ = [[1, 0], [0, Ãᵗ]]` | `lss_block_pow` |
| p. 45 | for stable `Ã`, `(A − I)µ = 0` iff `µ₂ = 0`: the unit eigenvectors of `A` are `(µ₁, 0)` with `µ₁` arbitrary | `lss_block_unit_eigvec` |
| p. 45 | the first equation of (2.4.6) gives `x_{1,t+1} = x_{1,t}`, hence `x_{1,t} = x_{1,0}` for all `t` | `lss_block_first_const` |
| p. 46 (and footnote 6), under Condition A2 | the means `µ_t = Aᵗµ₀` converge to the unit eigenvector `(µ_{1,0}, 0)` | `lss_block_mean_tendsto` |
| (2.4.7), p. 46 | taking expectations of (2.4.1), `µ_{t+1} = Aµ_t` | `eq_2_4_7` |
| (2.4.8), p. 46 | a stationary mean, `µ_{t+1} = µ_t = µ` with `µ_{t+1} = Aµ_t`, satisfies `(I − A)µ = 0` | `eq_2_4_8` |
| (supporting) | The centred state `x_t − µ_t` | `lss_centred` |
| (2.4.9), p. 46 | `x_{t+1} − µ_{t+1} = A(x_t − µ_t) + Cw_{t+1}`; the centred state is again a solution of (2.4.1) with the same shocks | `eq_2_4_9` |
| (supporting) | The covariance matrix `Σ_t = E(x_t − µ_t)(x_t − µ_t)'` | `lss_cov` |
| p. 46 | the covariance matrices obey `Σ_{t+1} = AΣ_tA' + CC'` | `lss_cov_rec` |
| (2.4.10), p. 47, under Condition A1 (`A` stable) | the discrete Lyapunov equation `Σ∞ = AΣ∞A' + CC'` has exactly one solution, `Σⱼ AʲCC'A'ʲ`, and `Σ_t → Σ∞` from any initial covariance | `eq_2_4_10` |
| (2.4.11), p. 47 | the autocovariances `Σ_{t+j,t} = E(x_{t+j} − µ_{t+j})(x_t − µ_t)' = AʲΣ_t` | `eq_2_4_11` |
| (2.4.12), p. 47 | for `y_t = Gx_t`, `E(y_{t+j} − µ_{y,t+j})(y_t − µ_{y,t})' = GΣ_{t+j,t}G' = GAʲΣ_tG'` | `eq_2_4_12` |
| the table of §2.4.2, p. 48 | when `x₀` is known (`Σ₀ = 0`), `E(x_t − E₀x_t)(x_t − E₀x_t)' = Σ_{h<t} AʰCC'A'ʰ` | `lss_table_cond_cov` |
| (2.4.14), p. 48 | iterating (2.4.1), `x_t = Aᵗx₀ + Σ_{j<t} AʲCw_{t−j}` | `eq_2_4_14` |
| (2.4.15), p. 48 | `y_t = GAᵗx₀ + G Σ_{j<t} AʲCw_{t−j}` | `eq_2_4_15` |
| (2.4.16), p. 49 | when `x₀` is known, the `t`-step conditional covariance of `y_t = Gx_t` is `G[Σ_{h<t} AʰCC'A'ʰ]G'` | `eq_2_4_16` |
| p. 48–49 | the impulse response function. A shock `v` to `w_{s+1}` changes `x_{s+1+j}` by `hⱼv = AʲCv` and leaves `x` unchanged before `s + 1` | `lss_impulse_response` |
| (2.4.17), p. 49 | `E_tx_{t+j} = Aʲx_t`, where `E_t` conditions on `ℱ_t ⊇ σ(x_t, …, x₀)` | `eq_2_4_17` |
| (supporting) | The Neumann series of a stable matrix: `I − M` is invertible and `Σⱼ Mʲv = (I − M)⁻¹v` | `lss_neumann` |
| (2.4.18), p. 49 | if `βA` is stable, `Σⱼ βʲ GAʲx = G(I − βA)⁻¹x`; with (2.4.17), `E_t Σⱼ βʲy_{t+j} = G(I − βA)⁻¹x_t` | `eq_2_4_18` |

### QuadraticSums (`LSTimeSeries/QuadraticSums.lean`)

| Source | Claim | Lean |
|---|---|---|
| (supporting) | `u'(M'v) = (Mu)'v` | `qs_dot_transpose` |
| (supporting) | The second moments of `a + Cw` for a white-noise vector `w` (`Ew = 0`, `Eww' = I`): `E(a + Cw)(a + Cw)' = aa' + CC'` | `qs_mom_affine` |
| (2.4.19)–(2.4.20) and footnote 8, p. 50 | `E(a + Cw)'ν(a + Cw) = a'νa + tr(νCC')` for a white-noise vector `w` | `qs_quad_expect` |
| footnote 8, p. 50 | the quadratic form is a trace, `x'νx = tr(νxx')`; with `x = Cw` and `trace AB = trace BA`, `E(w'C'νCw) = tr(νC(Eww')C')` | `qs_fn8` |
| (2.4.19)–(2.4.20), p. 50 (guess and verify) | if `ν = Y + βA'νA` and `σ = βσ + β tr(νCC')`, then `α(x) = x'νx + σ` satisfies `α(x) = x'Yx + βEα(Ax + Cw)`, the recursion that defines `α_t = E_t ... | `eq_2_4_19_20` |
| (2.4.20), p. 50 | the second equation gives `σ = β(1 − β)⁻¹ tr(νCC')` | `qs_sigma` |
| (2.4.20), p. 50 | if `√β A'` is stable, the discrete Lyapunov equation `ν = Y + βA'νA` has exactly one solution | `qs_nu_unique` |
| (2.4.21), p. 51 | with payout `y_t = Gx_t` and discount factor `z_t = Hx_t`, `z_ty_t = x_t'(H'G)x_t`, so the price is (2.4.19) with `Y = H'G` | `qs_asset_pricing` |
| p. 51 | the term `σ` (a risk premium) is zero when `C = 0` | `qs_risk_premium_zero` |
| (2.4.22)–(2.4.23), p. 51 | under `u_t = −F₀x_t`, `x_{t+1} = A°x_t + Cw_{t+1}` with `A° = A − BF₀`, and the period payoff is `x'(R + F₀'QF₀)x` | `eq_2_4_23` |
| (2.4.24)–(2.4.26), p. 52 | if `P₀ = R + F₀'QF₀ + β(A − BF₀)'P₀(A − BF₀)` (2.4.25) and `σ = βσ + β tr(P₀CC')`, then `v(x) = −x'P₀x − σ` satisfies `v(x) = −(x'Rx + u'Qu) + ... | `eq_2_4_25` |
| (supporting) | Completing the square: for symmetric invertible `M`, `f(u) = u'Mu + 2u'b` satisfies `f(u) − f(−M⁻¹b) = (u + M⁻¹b)'M(u + M⁻¹b)` | `qs_complete_square` |
| (2.4.27)–(2.4.29), p. 52 | if `P₀` and `Q` are symmetric and `M = Q + βB'P₀B` is positive definite, then `u₀ = −F₁x₀` with `F₁ = β(Q + βB'P₀B)⁻¹B'P₀A` minimises `u'Qu + ... | `eq_2_4_28` |
| (supporting) | One step of Howard's iteration (2.4.30) (LS, p. 52): the new rule `F' = β(Q + βB'PB)⁻¹B'PA` | `qs_howard_step` |
| (supporting) | The Riccati iteration (2.4.31) (LS, p. 53): `P_{j+1} = R + F_j'QF_j + β(A − BF_j)'P_j(A − BF_j)` with `F_j = β(Q + βB'P_jB)⁻¹B'P_jA` | `qs_riccati_step` |
| p. 53 | at a fixed point of Howard's iteration (2.4.30), `F = β(Q + βB'PB)⁻¹B'PA`: there is no value-increasing one-period deviation from `u_t = −Fx_t` ... | `qs_howard_no_deviation` |
| (2.4.30)–(2.4.31), p. 53 | if `(Q + βB'PB)F = βB'PA`, then `R + F'QF + β(A − BF)'P(A − BF) = R + βA'PA − βA'PBF` | `qs_lyap_at_gain` |
| p. 53 | at a fixed point `(P, F)` of Howard's iteration (2.4.30), with `Q + βB'PB` invertible, `P` solves the algebraic Riccati equation `P = R + βA'PA − ... | `qs_howard_fixed_riccati` |

### Regression (`LSTimeSeries/Regression.lean`)

| Source | Claim | Lean |
|---|---|---|
| (2.5.1), p. 53 | the mean-squared-error matrix of the estimator `βX`, `E(Y − βX)(Y − βX)' = EYY' − β EXY' − EYX' β' + β EXX' β'` | `reg_mse` |
| (supporting) | Completing the square (proof of (2.5.3)): with `Σ_xx` symmetric and invertible, `Σ_xy = Σ_yx'` and `β* = Σ_yxΣ_xx⁻¹`, `Σ_yy − βΣ_xy − Σ_yxβ' + ... | `reg_complete_square` |
| footnote 12, p. 54 | the moment matrix `EXX'` is positive semidefinite, so the second-order conditions for (2.5.1) hold | `reg_fn12` |
| (2.5.2), (2.5.4), (2.5.6), pp. 54–55 | with `β* = E(YX')[E(XX')]⁻¹`, the residual `ε = Y − β*X` satisfies the least-squares normal equations `E(Y − β*X)X' = 0` | `eq_2_5_2` |
| (2.5.4), p. 54 | the population regression equation `Y = β*X + ε` with `EεX' = 0` | `eq_2_5_4` |
| (2.5.1)–(2.5.3) and (2.5.5)–(2.5.6), pp. 53–55 | `β* = E(YX')[E(XX')]⁻¹` minimises the mean squared error `E(Y_i − (βX)_i)²` of every component of `Y`, over all `β` | `eq_2_5_3` |
| p. 54 | the minimiser of (2.5.1) is unique when `EXX'` is invertible: a `β` with the same mean squared error as `β*` in every component equals `β*` | `reg_unique` |

### Likelihood (`LSTimeSeries/Likelihood.lean`)

| Source | Claim | Lean |
|---|---|---|
| footnote 4, p. 42 | the density of `N(µ, Σ)` on `ℝⁿ`, `f(z) = (2π)^{−.5n} \|Σ\|^{−.5} exp(−.5(z − µ)'Σ⁻¹(z − µ))` | `lik_gaussDensity` |
| (supporting) | The normal density is positive when `det Σ > 0` | `lik_gaussDensity_pos` |
| footnote 4 and (2.6.3), p. 56 | the log of the normal density, `log f(z) = −.5n log(2π) − .5 log det Σ − .5(z − µ)'Σ⁻¹(z − µ)` | `lik_log_gaussDensity` |
| (2.6.3), p. 56 | with Gaussian shocks the conditional distribution of `x_{t+1}` given `x_t` is `N(Ax_t, CC')`, so (when `det CC' > 0`) `log f(x_{t+1} \| x_t) = −.5n ... | `eq_2_6_3` |
| (2.8.3), p. 61 | `y_t \| y^{t−1} ∼ N(Gx̂_t, Ω_t)`, so with the innovation `a_t = y_t − Gx̂_t`, `log f(y_t \| y^{t−1}) = −.5m log(2π) − .5 log det Ω_t − .5a_t'Ω_t⁻¹a_t` | `eq_2_8_3` |
| (2.6.1)–(2.6.2) and (2.8.2) | the likelihood of `(x₀, …, x_T)` built from the initial density `f(x₀)` and the conditional densities `f(x_{t+1} \| x_t, …)` (here `c t`) | `lik_joint` |
| (2.6.2), p. 56 | the recursive form `f(x_{T+1}, …, x₀) = f(x_{T+1} \| x_T, …) f(x_T, …, x₀)` | `eq_2_6_2` |
| (2.6.2) and (2.8.2)–(2.8.3), pp. 56 and 61 | with positive densities, the log likelihood is the sum of the conditional log densities, `log f = log f(x₀) + Σ_t log f(x_{t+1} \| ·)` | `lik_log_joint` |
| p. 62 (Bayes' law) | if `0 < ∫ f(y\|θ)p̃(θ)dθ`, the posterior `p̃(θ\|y) = f(y\|θ)p̃(θ)/∫f(y\|θ)p̃(θ)dθ` integrates to one | `lik_posterior_integral` |
| p. 62 | the posterior is nonnegative when the likelihood and the prior are | `lik_posterior_nonneg` |
| p. 62, and Exercise 2.3(d) | Bayes' law over finitely many models, `Prob(Mᵢ \| data) = Prob(data \| Mᵢ)Prob(Mᵢ) / Σⱼ Prob(data \| Mⱼ)Prob(Mⱼ)`, is a probability distribution when ... | `lik_posterior_discrete` |

### KalmanFilter (`LSTimeSeries/KalmanFilter.lean`)

| Source | Claim | Lean |
|---|---|---|
| (2.7.14b), p. 59 | the Kalman gain `K = AΣG'(GΣG' + R)⁻¹` | `kal_gain` |
| (2.7.14d), p. 59 | `CC' + KRK' + (A − KG)Σ(A − KG)'` for a gain `K` | `kal_joseph` |
| (2.7.14), p. 59 | the covariances `Σ_t` of the Kalman filter from `Σ₀` | `kal_Sigma` |
| (2.7.7), p. 58 | the orthogonality conditions `Σ₀G' = L₀(GΣ₀G' + R)` hold iff `L₀ = Σ₀G'(GΣ₀G' + R)⁻¹` | `eq_2_7_7` |
| (2.7.10), p. 58 | `K₀ = AL₀ = AΣ₀G'(GΣ₀G' + R)⁻¹` | `eq_2_7_10` |
| (2.7.11), p. 59 | with `x₁ = Ax₀ + Cw₁`, `y₀ = Gx₀ + v₀` and `x̂₁ = Ax̂₀ + K₀(y₀ − Gx̂₀)`, `x₁ − x̂₁ = A(x₀ − x̂₀) + Cw₁ − K₀(y₀ − Gx̂₀) = (A − K₀G)(x₀ − x̂₀) + Cw₁ ... | `eq_2_7_11` |
| (supporting) | LS, p. 58 and (2.7.12)–(2.7.13), the moments of one step. Let `e = x₀ − x̂₀`, `w = w₁` and `v = v₀` be square integrable and mutually uncorrelated ... | `kal_innov_moments` |
| (2.7.6)–(2.7.7), p. 58 | regressing `x₀ − x̂₀` on the innovation `a₀ = y₀ − Gx̂₀`: the residual `η = (x₀ − x̂₀) − L₀a₀` is orthogonal to `a₀` iff `L₀ = Σ₀G'(GΣ₀G' + R)⁻¹` | `kal_regression` |
| (2.7.12), p. 59 | if `e = x₀ − x̂₀`, `w₁` and `v₀` are square integrable and mutually uncorrelated with `Eee' = Σ₀`, `Ew₁w₁' = I`, `Ev₀v₀' = R`, then the error ... | `eq_2_7_12` |
| (supporting) | Completing the square in (2.7.14d): with `Ω = GΣG' + R` and `K* = AΣG'Ω⁻¹` (`Σ`, `R` symmetric, `Ω` invertible), for every gain `K`, `CC' + KRK' + ... | `kal_joseph_complete` |
| (2.7.15), p. 59 | at the Kalman gain (2.7.14b), (2.7.14d) becomes the matrix Riccati difference equation `Σ_{t+1} = AΣ_tA' + CC' − AΣ_tG'(GΣ_tG' + R)⁻¹GΣ_tA'` | `eq_2_7_15` |
| p. 59 | the Kalman gain minimises the covariance (2.7.14d) in the positive semidefinite order: `(CC' + K'RK' + (A − K'G)Σ(A − K'G)') − (CC' + KRK' + (A − ... | `kal_gain_optimal` |
| (supporting) | The covariance (2.7.14d) is symmetric positive semidefinite when `Σ` and `R` are | `kal_joseph_posSemidef` |
| p. 59 | the covariances `Σ_t` of the filter are positive semidefinite when `Σ₀` and `R` are | `kal_Sigma_posSemidef` |
| p. 60 | `Ω_t = GΣ_tG' + R = Ea_ta_t'` is positive definite (hence invertible) when `R` is positive definite and `Σ₀` positive semidefinite | `kal_Om_posDef` |
| (supporting) | The LS system (2.7.1)–(2.7.3) as Miao's `KFSystem`, with stacked shocks `ε_t = (w_t, ṽ_t)`, `C̃ = [C 0]`, `D̃ = [0 D]` (so `v_t = Dṽ_t`), no controls | `kal_sys` |
| (supporting) | The cross products of the stacked loadings vanish: `C̃D̃' = 0` and `D̃C̃' = 0` | `kal_cross_zero` |
| (2.7.14)–(2.7.15) and Miao, p. 333 | the covariances `Σ_t` of (2.7.14) are Miao's predicted covariances `Σ_{t\|t−1}` for the stacked system | `kal_Sigma_eq_Spred` |
| (supporting) | Miao's gain at the stacked system: `A K_t^{Miao} = AΣ_tG'(GΣ_tG' + R)⁻¹`, the LS gain | `kal_gain_eq` |
| (2.7.14a), (2.7.14c) and (2.8.1), pp. 59 and 61 | the innovations representation `x̂_{t+1} = Ax̂_t + K_ta_t`, `y_t = Gx̂_t + a_t`, with `a_t = y_t − Gx̂_t` and the LS gain `K_t = AΣ_tG'(GΣ_tG' + R)⁻¹` | `eq_2_8_1` |
| (supporting) | The LS model `x_{t+1} = Ax_t + Cw_{t+1}`, `y_t = Gx_t + Dṽ_t` with `ε_t = (w_t, ṽ_t)` is Miao's system (10.1)–(10.2) for `kal_sys` | `kal_model` |
| §2.7.0.1, p. 60 (the Gram–Schmidt property) | if `x₀` has mean `x̂₀` and covariance `Σ₀`, the stacked shocks `ε_t = (w_t, ṽ_t)` are a white noise with identity covariance uncorrelated with ... | `kal_innov_orth` |
| (2.7.4), p. 57 | `y₀` has mean `Gx̂₀` and covariance `GΣ₀G' + R` | `eq_2_7_4` |

### InnovationsVAR (`LSTimeSeries/InnovationsVAR.lean`)

| Source | Claim | Lean |
|---|---|---|
| p. 62 | (2.9.1) gives `x̂_{t+1} = (A − KG)x̂_t + Ky_t` | `ivar_closed_loop` |
| p. 62 | iterating `x̂_{t+1} = Mx̂_t + Ky_t` from date `0`, `x̂_{t+1} = Σ_{j≤t} MʲKy_{t−j} + M^{t+1}x̂₀` | `ivar_finite_lag` |
| (supporting) | The finite-lag form for two-sided sequences: `x̂_{t+1} = Σ_{j<N} MʲKy_{t−j} + Mᴺx̂_{t+1−N}` | `ivar_lag_int` |
| (2.9.2), p. 63 | if `M = A − KG` is stable and `x̂`, `y` are bounded two-sided sequences with `x̂_{t+1} = Mx̂_t + Ky_t`, then `x̂_{t+1} = Σⱼ MʲKy_{t−j}` | `eq_2_9_2` |
| (2.9.3), p. 63 | the vector autoregression `y_t = GΣⱼ(A − KG)ʲKy_{t−j−1} + a_t`, for bounded two-sided paths of the time-invariant innovations representation ... | `eq_2_9_3` |
| p. 60 and (2.9.4) | the innovation `a_t` is orthogonal to the earlier forecasts: `Ea_tx̂_s' = 0` for `s ≤ t` | `ivar_innov_xpred` |
| (2.9.4), p. 63 | `Ea_ty_s' = 0` for every `s < t`: the innovation `a_t` is orthogonal to the observations `y_s` that precede it, which identifies the ... | `eq_2_9_4` |

### Muth (`LSTimeSeries/Muth.lean`)

| Source | Claim | Lean |
|---|---|---|
| (2.10.4), p. 65 | the Riccati map `f(Σ) = (Σ(R + Q) + QR)/(Σ + R)` of Muth's model | `muth_f` |
| (2.10.3), p. 65 | with `A = 1`, `CC' = Q`, `G = 1`, the Kalman gain is `Σ/(Σ + R)` and the Riccati equation (2.7.15) is `Σ_{t+1} = Σ_t + Q − Σ_t²/(Σ_t + R)` | `eq_2_10_3` |
| (2.10.4), p. 65 | `Σ + Q − Σ²/(Σ + R) = (Σ(R + Q) + QR)/(Σ + R)` | `eq_2_10_4` |
| p. 66 | `f(0) = Q` | `muth_f_zero` |
| (supporting) | `f(a) − f(b) = R²(a − b)/((a + R)(b + R))` | `muth_f_sub` |
| Figure 2.10.1 | `f` is strictly increasing on `Σ ≥ 0` | `muth_f_strictMonoOn` |
| (supporting) | The fixed point `Σ* = (Q + √(Q² + 4QR))/2` | `muth_Sstar` |
| (supporting) | `Σ* > 0` when `Q > 0` | `muth_Sstar_pos` |
| (supporting) | `Σ*² = QΣ* + QR` | `muth_Sstar_sq` |
| p. 65 (Figure 2.10.1) | for `Σ ≥ 0`, `f(Σ) = Σ` iff `Σ = Σ* = (Q + √(Q² + 4QR))/2` | `muth_fixed_iff` |
| (supporting) | The fixed point is a fixed point | `muth_fixed_pos` |
| (supporting) | The derivative of `f`: `f'(Σ) = R²/(Σ + R)²` | `muth_hasDerivAt` |
| p. 66 | the slope of `f` at the fixed point is `R²/(Σ* + R)² < 1`, so the iterations converge | `muth_slope_lt_one` |
| (supporting) | The contraction towards `Σ*`: for `Σ ≥ 0`, `\|f(Σ) − Σ*\| ≤ (R/(Σ* + R))\|Σ − Σ*\|` | `muth_contract` |
| p. 66 | iterating `Σ_{t+1} = f(Σ_t)` from any `Σ₀ ≥ 0` converges to `Σ*` | `muth_converge` |
| Figure 2.10.1 (`Q = R = 1`) | the fixed point is `(1 + √5)/2` | `muth_fig_2_10_1` |
| (supporting) | The steady-state gain `K = Σ*/(Σ* + R)` | `muth_K` |
| p. 66 | `K = Σ*/(Σ* + R) ∈ (0, 1)` | `muth_K_mem` |
| (supporting) | The gain as a function of the signal-to-noise ratio `r = Q/R` | `muth_kappa` |
| p. 66 | `K` depends on `Q` and `R` only through `Q/R`: `K = κ(Q/R)` | `muth_K_eq` |
| p. 66 | "`K ∈ [0, 1]` is an increasing function of `Q/R`" | `muth_K_strictMono` |
| (2.10.5), p. 66 | `x̂_{t+1} = x̂_t + Ka_t`, `a_t = y_t − x̂_t`, is `x̂_{t+1} = (1 − K)x̂_t + Ky_t` | `eq_2_10_5` |
| p. 66 (the distributed lag of Cagan and Friedman) | iterating (2.10.5), `x̂_{t+1} = KΣ_{j≤t}(1 − K)ʲy_{t−j} + (1 − K)^{t+1}x̂₀` | `muth_distributed_lag` |
| (2.10.1), p. 64 | for a bounded two-sided path `y` and `K ∈ (0, 1)`, the geometric distributed lag `y*_{t+1} = KΣⱼ(1 − K)ʲy_{t−j}` (2.10.1a) satisfies the recursion ... | `eq_2_10_1` |
| (2.10.6), p. 66 | in Muth's model `A = G = 1`, so `E[y_{t+j} \| y^{t−1}] = GAʲx̂_t = x̂_t` for every horizon `j`: the adaptive forecast is optimal at all horizons | `eq_2_10_6` |
| (2.10.7), p. 67 | from the innovations representation `x̂_{t+1} = x̂_t + Ka_t`, `y_t = x̂_t + a_t`, the first difference is the MA(1) `y_{t+1} − y_t = a_{t+1} + (K ... | `eq_2_10_7` |

### Jovanovic (`LSTimeSeries/Jovanovic.lean`)

| Source | Claim | Lean |
|---|---|---|
| (2.10.8), p. 67 | with `A = 1`, `CC' = 0`, `G = 1`, the gain is `Σ_t/(Σ_t + R)`, the Riccati equation is `Σ_{t+1} = Σ_tR/(Σ_t + R)` (Muth's map with `Q = 0`), and ... | `eq_2_10_8` |
| (2.10.9), p. 67 | `1/Σ_{t+1} = 1/Σ_t + 1/R` for `Σ_t > 0` | `eq_2_10_9` |
| (supporting) | The variances `Σ_t` of Jovanovic's filter: `Σ_{t+1} = Σ_tR/(Σ_t + R)` | `jov_Sigma` |
| (2.10.9), p. 67, solved | `Σ_t = Σ₀R/(R + tΣ₀)` | `jov_closed` |
| p. 67 | the precision `1/Σ_t = 1/Σ₀ + t/R` increases without bound and `Σ_t → 0` | `jov_tendsto_zero` |
| p. 67 (Figure 2.10.1 with `Q = 0`) | for `Σ ≥ 0`, `f(Σ) = Σ` iff `Σ = 0` | `jov_fixed_zero` |
| footnote 24, p. 67–68 | with zero initial precision, `1/Σ_t = t/R`, i.e. `Σ_t = R/t` for `t ≥ 1`, and then `K_t = Σ_t/(Σ_t + R) = 1/(t + 1)` | `jov_fn24` |
| footnote 24, p. 68 | with `K_t = 1/(t + 1)` and `m₀ = y₀`, the recursion (2.10.8a) `m_t = [1 − (t + 1)⁻¹]m_{t−1} + (t + 1)⁻¹y_t` gives the sample mean `m_t = (t + ... | `jov_sample_mean` |
| p. 68 | `E(m_{t+1} − m_t)² = K²_{t+1}σ²_{a,t+1}` with `σ²_{a,t+1} = Σ_{t+1} + R` equals `Σ²_{t+1}/(Σ_{t+1} + R)` | `jov_increment_var` |
| p. 68 | with `g = (Σ²/(Σ + R))^{1/2}` and the standardised innovation `u = a/(Σ + R)^{1/2}`, `gu = Ka` (`Σ ≥ 0`, `R > 0`) | `jov_g` |

### Spectrum (`LSTimeSeries/Spectrum.lean`)

| Source | Claim | Lean |
|---|---|---|
| (2.11.1), p. 69 | the spectral density matrix `S(ω) = Σ_τ C(τ)e^{−iωτ}` | `spec_density` |
| (supporting) | Entrywise, `S(ω)` is `2π` times AKMM's spectrum `s(ω) = (1/2π)Σₖγₖe^{−ikω}` | `spec_density_apply` |
| p. 69 (the Fourier inversion formula) | if `Σ_τ \|C_{ij}(τ)\| < ∞`, then `C_{ij}(τ) = (1/2π)∫_{−π}^{π} S_{ij}(ω)e^{iωτ}dω` | `spec_inversion` |
| p. 69 | setting `τ = 0`, `C(0) = (1/2π)∫_{−π}^{π} S(ω)dω`: the spectral density decomposes the covariance across frequencies | `spec_variance` |
| p. 69 | at `ω = 0`, `S(0) = Σ_τ C(τ)` | `spec_zero` |
| (supporting) | Entries of the powers of a stable matrix decay geometrically: `\|(Mᵏ)ᵢⱼ\| ≤ caᵏ` | `spec_entry_bound` |
| (supporting) | The Neumann series of the resolvent: if `\|(Mᵏ)ᵢⱼ\| ≤ caᵏ` with `a < 1` and `‖z‖ ≤ 1`, then `T = Σₖ zᵏMᵏ` (entrywise) satisfies `(I − zM)T = I` | `spec_neumann` |
| (supporting) | The stationary covariogram of `x_{t+1} = Ax_t + Cw_{t+1}` (LS, (2.4.11), p. 47): `C(τ) = A^τΣ∞` for `τ ≥ 0` and `C(τ) = Σ∞(A')^{−τ}` for `τ < 0` | `spec_cov` |
| (supporting) | The algebra behind (2.11.2), part 1 | `spec_alg0` |
| (supporting) | The algebra behind (2.11.2), part 2: with `zw = 1` and `Σ = AΣB + P`, `(I − zA)⁻¹Σ + Σ((I − wB)⁻¹ − I) = (I − zA)⁻¹P(I − wB)⁻¹` | `spec_alg` |
| (supporting) | The nonnegative lags of the spectral sum | `spec_pos_hasSum` |
| (supporting) | The negative lags of the spectral sum | `spec_neg_hasSum` |
| (supporting) | The entries of `TΣ + Σ(T' − I)` with the two Neumann series `T`, `T'` | `spec_match` |
| (2.11.2), p. 69 | for stable `A` and `Σ∞ = AΣ∞A' + CC'`, the spectral density of the stationary distribution of (2.4.1) is `S(ω) = (I − Ae^{−iω})⁻¹CC'(I − A'e^{iω})⁻¹` | `eq_2_11_2` |
| (supporting) | The impulse response of `(1 − .98L)y_t = (1 − .7L)w_t`: `h₀ = 1`, `h₁ = .98 − .7`, `h_{j+1} = .98hⱼ` for `j ≥ 1` | `spec_h` |
| (supporting) | Correction to p. 72 (Figure 2.11.4): `spec_h` is the impulse response of `(1 − .98L)y_t = (1 − .7L)w_t` (it solves `hⱼ − .98h_{j−1} = δ_{j0} − ... | `spec_fig_2_11_4` |
| (supporting) | `\|1 − ae^{−4iω}\|² = 1 + a² − 2a cos 4ω` | `spec_normSq_ar4` |
| (supporting) | Correction to p. 72 (Figure 2.11.3): the spectrum `S(ω) = 1/\|1 − .8e^{−4iω}\|²` of `(1 − .8L⁴)y_t = w_t` attains its maximum `25` at `ω = 0` as ... | `spec_fig_2_11_3` |
| (supporting) | `\|1 + e^{−iω}\|² = 2 + 2cos ω` (the squared gain of a two-period moving sum) | `spec_normSq_one_add_exp` |
| (supporting) | `\|1 − e^{−iω}\|² = 2 − 2cos ω` (the squared gain of the first difference) | `spec_normSq_one_sub_exp` |

### PermanentIncome (`LSTimeSeries/PermanentIncome.lean`)

| Source | Claim | Lean |
|---|---|---|
| (2.12.7), p. 74 (finite horizon) | the budget constraint `c_t + b_t = βb_{t+1} + y_t` solved forward `T` periods | `pih_forward_finite` |
| (2.12.7), p. 74 | if `β^T b_{t+T} → 0`, then `b_t = Σⱼ βʲ(y_{t+j} − c_{t+j})` (as the limit of the partial sums) | `eq_2_12_7` |
| (2.12.8)–(2.12.9), p. 74 | with `W = E_tΣβʲy_{t+j}`, `b = W − c/(1 − β)` if and only if `c = (1 − β)(W − b)` | `eq_2_12_8_iff_9` |
| (2.12.10), p. 74 | with `β = 1/(1 + r)`, `1 − β = r/(1 + r)`, so (2.12.9) reads `c = (r/(1 + r))(W − b)` | `eq_2_12_10` |
| (2.12.4) and (2.12.28), pp. 73 and 81 (perfect-foresight form) | along a path satisfying the budget constraint with constant consumption `c` (the Euler equation (2.12.6) without uncertainty) and endowment ... | `pih_unique_jump` |
| p. 77 | `E_tΣⱼβʲz_{t+j} = Σⱼ βʲAʲz_t = (I − βA)⁻¹z_t` when `βA` is stable | `pih_pv` |
| p. 77, dotted with the selection vector | `Σⱼ βʲ U·Aʲv = U·(I − βA)⁻¹v` | `pih_pv_dot` |
| (2.12.18d) / (2.12.3a), p. 77 | `z_{t+1} = Az_t + Cw_{t+1}` | `pih_z` |
| (2.12.18a), p. 77 | `c_{t+1} = c_t + (1 − β)U(I − βA)⁻¹Cw_{t+1}` (with `M = (I − βA)⁻¹`) | `pih_c` |
| (2.12.18b), p. 77 | `b_t = U(I − βA)⁻¹z_t − c_t/(1 − β)` | `pih_b` |
| (2.12.18a), p. 77 | consumption is a random walk with innovation `(1 − β)U(I − βA)⁻¹Cw_{t+1}` | `eq_2_12_18a` |
| (2.12.9), p. 74, along the rule (2.12.18) | `c_t = (1 − β)(U(I − βA)⁻¹z_t − b_t)` | `eq_2_12_9` |
| (2.12.19), p. 78 (cointegration) | `(1 − β)b_t + c_t = (1 − β)U(I − βA)⁻¹z_t`, a stationary process when `z` is | `eq_2_12_19` |
| (2.12.2), p. 73 | the rule (2.12.18) satisfies the budget constraint `c_t + b_t = βb_{t+1} + y_t`, `y_t = U·z_t`, whenever `M(I − βA) = I` | `pih_budget` |
| (2.12.20), p. 78 (debt dynamics) | `b_{t+1} − b_t = U(I − βA)⁻¹(A − I)z_t` | `eq_2_12_20` |
| (2.12.11), p. 75 | `b_{t+1} = b_t + (β⁻¹ − 1)W_t − β⁻¹y_t` with `W_t = E_tΣβʲy_{t+j} = U(I − βA)⁻¹z_t` | `eq_2_12_11` |
| (2.12.14), p. 76 | `E_{t+1}z_{t+j+1} − E_tz_{t+j+1} = Aʲz_{t+1} − A^{j+1}z_t = AʲCw_{t+1}`, hence `E_{t+1}y_{t+j+1} − E_ty_{t+j+1} = d_jw_{t+1}` with `d_j = U·AʲC` | `eq_2_12_14` |
| (2.12.12) and (2.12.15), p. 76 | with `d(β) = Σⱼ βʲd_j`, `d_j = U·AʲC`, `c_{t+1} − c_t = (1 − β)Σⱼ βʲ(E_{t+1}y_{t+j+1} − E_ty_{t+j+1}) = (1 − β)d(β)w_{t+1}` | `eq_2_12_15` |
| p. 78, point (3) | the impulse response of `c` is a box: for every `j ≥ 1`, `c_{t+j} − c_t` responds to `w_{t+1}` by `(1 − β)d(β)` (with later shocks zero) | `pih_box` |
| (2.12.6), p. 73 | the rule satisfies the Euler equation `E_tc_{t+1} = c_t`: integrating `c_{t+1}` over a mean-zero shock `w_{t+1} ∼ μ` gives `c_t` | `eq_2_12_6` |
| §2.12.4, p. 80 | the `(c, c)` entry of the covariance recursion (2.4.11) for the state `(c_t, z_t)` is `v_{t+1} = v_t + g·g` with `g = (1 − β)U(I − βA)⁻¹C` (the ... | `pih_var_linear` |
| §2.12.4, p. 80 | if `g ≠ 0`, the variance of `c_t` grows without bound | `pih_var_tendsto` |
| (supporting) | The inverse of `I − βA₁` for Example 1, `A₁ = diag(1, 0)` | `pih_M1` |
| (2.12.21), p. 79 (Example 1, `y = z₁ + z₂`, `z₁` permanent, `z₂` transitory) | `c_{t+1} − c_t = σ₁w_{1,t+1} + (1 − β)σ₂w_{2,t+1}` | `eq_2_12_21` |
| (2.12.22), p. 79 (Example 1) | `b_{t+1} − b_t = −z_{2t}`, and `z_{2t} = σ₂w_{2t}` | `eq_2_12_22` |
| (supporting) | The inverse of `I − βA₂` for Example 2, `A₂ = [[1, −(1 − K)], [0, 0]]` | `pih_M2` |
| (2.12.23), p. 80 (Example 2, the innovations representation of §2.10.1) | `c_{t+1} − c_t = [1 − β(1 − K)]a_{t+1}` | `eq_2_12_23` |
| (2.12.24), p. 80 (Example 2) | `y_{t+1} − y_t = a_{t+1} − (1 − K)a_t`, with the state `(y_t, a_t)`, `a_t` the second coordinate (`t ≥ 1`) | `eq_2_12_24` |
| (2.12.25), p. 80 (Example 2) | `b_{t+1} − b_t = (K − 1)a_t` (`t ≥ 1`) | `eq_2_12_25` |
| footnote 30, p. 74, corrected | if `u′` is convex (`u‴ > 0`) and strictly decreasing (`u″ < 0`), then the Euler equation `Σᵢ pᵢu′(cᵢ') = u′(c)` (finitely many states) implies `E ... | `pih_fn30` |
| footnote 30, p. 74 | the printed direction is false: with `u′(c) = 10 − c²/2` (so `u‴ = −1 < 0`) and `c' ∈ {0, 2}` equally likely, `E u′(c') = 9 < 9.5 = u′(E c')` | `pih_fn30_counterexample` |

### DifferenceEquations (`LSTimeSeries/DifferenceEquations.lean`)

| Source | Claim | Lean |
|---|---|---|
| (supporting) | Geometric domination: `\|r\| < 1` and `\|v_j\| ≤ B` give a summable `Σ rʲv_j` | `de_summable` |
| (2.A.2), p. 82 | the distributed lag `(1 − λL)⁻¹u_t = Σⱼ λʲu_{t−j}` | `de_lag` |
| (2.A.2), p. 82 | for `\|λ\| < 1`, `λ ≠ 0` and bounded `u`, `y_t = Σⱼ λʲu_{t−j} + kλᵗ` solves `(1 − λL)y_t = u_t` for every `k` | `eq_2_A_2` |
| (supporting) | The distributed lag is bounded by `B/(1 − \|λ\|)` | `de_lag_bound` |
| (2.A.5), p. 83 | the distributed lead `−λ⁻¹(1 − λ⁻¹L⁻¹)⁻¹u_{t+1} = −Σⱼ λ^{−(j+1)}u_{t+j+1}` | `de_lead` |
| (2.A.3)–(2.A.5), p. 83 | for `\|λ\| > 1` and bounded `u`, `y_t = −Σⱼ λ^{−(j+1)}u_{t+j+1} + kλᵗ` solves `(1 − λL)y_t = u_t` for every `k` | `eq_2_A_5` |
| p. 83 | the solutions of (2.A.1) differ by `kλᵗ`: if `d_t = λd_{t−1}` for all `t`, then `d_t = d_0λᵗ` | `de_homog` |
| p. 83 | for `\|λ\| ≠ 1` the bounded solution of (2.A.1) is unique: a bounded solution of the homogeneous equation `d_t = λd_{t−1}` is zero (so `k = 0` in ... | `de_bounded_unique` |
| p. 83 | "when `\|λ\| > 1`, the distributed lag in `u` in (2.A.2) may diverge": `λ = 2`, `u ≡ 1` | `de_lag_diverges` |
| p. 83 | "the distributed lead in `u` in (2.A.5) need not converge when `\|λ\| < 1`": `λ = 1/2`, `u ≡ 1` | `de_lead_diverges` |
| (2.A.7), p. 83 | the feed-forward part `−λ₂⁻¹Σⱼ λ₂^{−j}u_{t+j+1}` | `de2_ff` |
| (supporting) | The feed-forward part satisfies `f_{t+1} − λ₂f_t = u_{t+1}` | `de2_ff_rec` |
| (2.A.6)–(2.A.7), p. 83 | if `\|λ₂\| > 1`, `u` is bounded and `y` is a bounded solution of `(1 − λ₁L)(1 − λ₂L)y_{t+1} = u_t` (`t ≥ 1`), then `y_{t+1} = λ₁y_t − λ₂⁻¹Σⱼ ... | `eq_2_A_7` |
| (2.A.7), p. 83 | the recursion `y_{t+1} = λ₁y_t + f_t` from the initial condition `y₀` | `de2_y` |
| (2.A.6)–(2.A.7), p. 83 | the recursion (2.A.7) solves (2.A.6) | `de2_solves` |
| (2.A.6)–(2.A.7), p. 83 | with `\|λ₁\| < 1` the solution (2.A.7) is bounded | `de2_bounded` |

### Exercises1 (`LSTimeSeries/Exercises1.lean`)

| Source | Claim | Lean |
|---|---|---|
| (supporting) | The chain of Exercise 2.1 | `ex1_P` |
| Exercise 2.1(a), p. 85 | the history `1, 5, 1, 5, 1` has likelihood `.00045` | `exercise_2_1_a` |
| Exercise 2.1(b), p. 85 | the history `1, 1, 1, 1, 1` has likelihood `.5 · .9⁴` | `exercise_2_1_b` |
| Exercise 2.1(c), p. 85 | the history `5, 5, 5, 5, 5` has likelihood `.5 · .7⁴` | `exercise_2_1_c` |
| Exercise 2.2, p. 85 | `P = [[.8, .2], [.4, .6]]` is a transition matrix with `E(y'\|x) = Py = (1.8, 3.4)` and `E(y'²\|x) = Py² = (5.8, 15.4)` for `y = (1, 5)` | `exercise_2_2_exists` |
| Exercise 2.2, p. 85 | the transition matrix is unique: the two conditional moments determine every entry (no other matrix, stochastic or not, matches them) | `exercise_2_2_unique` |
| Exercise 2.3(a), p. 85 | `vᵢ = E[Σβᵗu(c_t)\|x₀ = eᵢ] = Σₜβᵗ(Pᵗu)ᵢ = ((I − βP)⁻¹u)ᵢ` and `V = Σₜβᵗ π₀'Pᵗu = Σᵢπ_{0,i}vᵢ` | `exercise_2_3_a` |
| Exercise 2.3(b), p. 85 | if `π₀` is stationary, `V = π₀·u/(1 − β)` | `exercise_2_3_b` |
| (supporting) | The second process of Exercise 2.3: i.i.d. draws, `P = [[.5, .5], [.5, .5]]` | `ex3_P2` |
| Exercise 2.3(b), p. 85 | under both processes (`P = I` and `P = [[.5, .5], [.5, .5]]`, `π₀ = (.5, .5)`), `V = (u(1) + u(5))/(2(1 − β))` for every utility vector `u`: the ... | `exercise_2_3_b_indifferent` |
| Exercise 2.3(c)–(d), p. 86 | the sample of ten 1's has likelihood `.5` under process 1 and `.5¹⁰` under process 2; with equal priors the posterior on process 1 is `512/513` | `exercise_2_3_c` |
| Exercise 2.3(d), p. 86 | the posterior `Prob(M₁\|data) = 512/513` | `exercise_2_3_d` |
| Exercise 2.3(e), p. 86 | the sample `1, 5, 5, 1, 5, 5, 1, 5, 1, 5` has likelihood `0` under process 1 (it switches state) and `.5¹⁰` under process 2, so the posterior puts ... | `exercise_2_3_e` |
| Exercises 2.4–2.5, pp. 86–88 (correction) | a `5 × 5` matrix whose last row is the unit row `(0, 0, 0, 0, 1)` has `det(A − I) = 0`, i.e. a unit eigenvalue, so the printed claim that "all of ... | `ex4_last_row_unit` |
| (supporting) | The state transition matrix of Exercise 2.4, state `(y_t, y_{t−1}, y_{t−2}, y_{t−3}, 1)` | `ex4_A` |
| Exercise 2.4(a), p. 86 | `x_{t+1} = Ax_t + Cw_{t+1}` with `x_t = (y_t, y_{t−1}, y_{t−2}, y_{t−3}, 1)` and `C = (c, 0, 0, 0, 0)` | `exercise_2_4_a` |
| Exercise 2.4, p. 86 (correction) | the printed `A` has a unit eigenvalue | `exercise_2_4_unit_root` |
| Exercise 2.4, Hint 2, p. 87 | with `α = µ(1 − Σⱼρⱼ)`, the mean vector `(µ, µ, µ, µ, 1)` is the eigenvector of the unit eigenvalue | `exercise_2_4_mean` |
| Exercise 2.4(b) i–ii, p. 87 | for `ρ = (1.2, −.3, 0, 0)` the Yule–Walker equations (the stationary Lyapunov equation) have the unique solution `γ₀ = 52c²/7`, `γ₁ = 48c²/7`, `γ₂ ... | `exercise_2_4_b_i` |
| Exercise 2.4(b) iii, p. 87 | for `ρ = (.9, 0, 0, 0)`, `c = 1`, the stationary variance is `1/(1 − .81) = 100/19` (mean `µ = 5`) | `exercise_2_4_b_iii` |
| Exercise 2.4(b) v, p. 87 | for `ρ = (.8, .3, 0, 0)` (so `ρ₁ + ρ₂ = 1.1`) the characteristic equation `λ² = .8λ + .3` has the root `λ = (4 + √46)/10 > 1`, an eigenvalue of ... | `exercise_2_4_b_v` |
| Exercise 2.5(a), p. 88 | with state `x = (c_t, c_{t−1}, z_t, z_{t−1}, 1)` and `G = (1, 0, 0, 0, −60)`, `G·x = c_t − 60` and `u(c_t) = −.5(c_t − 60)² = −.5x'(G'G)x`; hence ... | `exercise_2_5_a` |
| (supporting) | The transition matrix of Exercise 2.5 | `ex5_A` |
| Exercise 2.5, p. 88 (correction) | the printed `A` has a unit eigenvalue | `exercise_2_5_unit_root` |
| Exercise 2.8(a), p. 90 | `p_t = w₀m_t + w₁m_{t−1} + c((1 + α)/α)ᵗ` with `λ = α/(1 + α)`, `w₀ = 1/(1 − ρλ)`, `w₁ = −ρλ/(1 − ρλ)`; here `m (t + 1)` is `m_t` and `m t` is ... | `ex8_p` |
| Exercise 2.8(a), p. 90 | for money `(1 − L)(1 − ρL)m_t = 0` and `ρα/(1 + α) ≠ 1`, every `p_t = w₀m_t + w₁m_{t−1} + c((1 + α)/α)ᵗ` satisfies Cagan's equation `m_t − p_t = ... | `exercise_2_8_a` |
| Exercise 2.8(b), p. 90 | every equilibrium has the form of (a), with `c = p₀ − p*₀` | `exercise_2_8_b` |
| Exercise 2.8(b), p. 90 | there is a continuum of equilibria, one for each real `c` | `exercise_2_8_b_continuum` |
| Exercise 2.8(c), p. 90 | there is an equilibrium with `f_t = 0` for all `t` | `exercise_2_8_c` |
| Exercise 2.8(d), p. 90 | every equilibrium satisfies the forward identity `p_t = (1 + α)⁻¹Σ_{j<N} λʲm_{t+j} + λᴺp_{t+N}`, `λ = α/(1 + α)`: the forward (fundamental) ... | `exercise_2_8_d` |
| Exercise 2.8(d), p. 90 | the bubble term never vanishes in the forward identity: `λᴺ · c((1 + α)/α)^{t+N} = c((1 + α)/α)ᵗ`, so `f ≡ 0` is the unique equilibrium satisfying ... | `exercise_2_8_d_bubble` |
| Exercise 2.8(e), p. 90 | for `α = ρ = 1`, the equilibria are `p_t = 2m_t − m_{t−1} + c2ᵗ`, `c ∈ ℝ` | `exercise_2_8_e` |
| (supporting) | `x'(MP')x = (M·x)(P·x)` | `ex9_quad` |
| Exercise 2.9(a), p. 90 | with `x' = Ax + C_tw'`, `E w' = 0`, `E w'w'' = I`, the price of the payoff `P·x'` under the discount factor `m' = M·x'/M·x` is `f_t(x) = E[m'p'\|x] ... | `exercise_2_9_a` |
| Exercise 2.10, p. 91 | a convex combination of two stationary distributions is stationary | `exercise_2_10` |
| Exercise 2.11, p. 91 | for `P = [[1, 0, 0], [.2, .5, .3], [0, 0, 1]]` (Example 1), `π₁ₜ = π₁₀ + .2(1 − .5ᵗ)/(1 − .5)π₂₀`, `π₂ₜ = .5ᵗπ₂₀`, `π₃ₜ = π₃₀ + .3(1 − .5ᵗ)/(1 − ... | `exercise_2_11` |
| Exercise 2.12, p. 91 | column `j` of `(P')ᵗ` is the distribution at `t` from the initial distribution concentrated on state `j` | `exercise_2_12` |
| (supporting) | The transition matrix of Exercise 2.13(a), state `(1, b_t, y_t, y_{t−1})` | `ex13_A` |
| Exercise 2.13(a), p. 92 | with `u_t = c_t − 30`, the budget constraint `c_t + b_t = βb_{t+1} + y_t` and the income process give the law (2.4.22) `x_{t+1} = Ax_t + Bu_t + ... | `exercise_2_13_a` |
| Exercise 2.13(a), p. 92 | `e₂` is an eigenvector of `A` for `1/β`; `.8` and `.5` are the eigenvalues of the income block `[[1.3, −.4], [1, 0]]`; and the zeros `1.25`, `2` ... | `exercise_2_13_a_eig` |
| (supporting) | The chain of Exercise 2.14 | `ex14_P` |
| (supporting) | The stationary distribution `γ[1/6, 5/6, 0, 0] + (1 − γ)[0, 0, 0, 1]` | `ex14_ψ` |
| Exercise 2.14(a), p. 93 | the stationary distributions are exactly `γ[1/6, 5/6, 0, 0] + (1 − γ)[0, 0, 0, 1]`, `γ ∈ [0, 1]` | `exercise_2_14_a` |
| Exercise 2.14(b), p. 93 | the chain is ergodic under `ex14_ψ γ` (`γ ∈ [0, 1]`) iff `γ = 0` or `γ = 1` | `exercise_2_14_b` |
| Exercise 2.14(c), p. 93 | the possible limits of the sample mean of `y = (1, 2, 3, 4)·x` are its means under the two ergodic stationary distributions, `11/6` and `4` ... | `exercise_2_14_c` |
| Exercise 2.15, p. 93 | for Slutsky's filter `h(L) = (1 + L)ⁿ(1 − L)ᵐ`, `S_y(ω) = \|h(e^{−iω})\|² = (2 + 2cos ω)ⁿ(2 − 2cos ω)ᵐ` | `exercise_2_15` |
| Exercise 2.15(e), p. 93 | the spectrum vanishes at `ω = 0` when `m ≥ 1` and at `ω = π` when `n ≥ 1` | `exercise_2_15_zeros` |

### Exercises2 (`LSTimeSeries/Exercises2.lean`)

| Source | Claim | Lean |
|---|---|---|
| (supporting) | For `\|λ\| < 1`, the bounded solution of `x_t = λx_{t−1} + u_t` is the distributed lag | `ex_lag_unique` |
| (supporting) | For `\|λ\| > 1`, the bounded solution of `x_t = λx_{t−1} + u_t` is the distributed lead | `ex_lead_unique` |
| Exercise 2.16(a), p. 93 | started from the stationary `π`, `EI_{it} = πᵢ` for all `t` | `exercise_2_16_a` |
| Exercise 2.16(b), p. 94 | for an ergodic stationary `π`, `T⁻¹Σ_t I_{it} → πᵢ` almost surely (`theorem_2_2_5` with `y = eᵢ`) | `exercise_2_16_b` |
| (supporting) | The lake-model chain: state 0 unemployed, state 1 employed | `ex17_P` |
| Exercise 2.17(a), p. 94 | for `λ, δ ∈ (0, 1)` the unique stationary distribution is `(δ/(λ + δ), λ/(λ + δ))` | `exercise_2_17_a` |
| Exercise 2.17(a), p. 94 | the chain is ergodic under its stationary distribution | `exercise_2_17_a_ergodic` |
| Exercise 2.17(b), p. 94 | for `λ = .05`, `δ = .25` the stationary distribution is `(5/6, 1/6)`: an infinitely lived worker spends a fraction `5/6` of his life unemployed | `exercise_2_17_b` |
| Exercise 2.17(c), p. 94 | `g_{ij} = Prob(x_t = eᵢ, x_{t−1} = eⱼ) = πⱼP_{ji}` | `ex17_g` |
| Exercise 2.17(c), p. 94 | the joint distribution `g` sums to one and has the stationary distribution as both marginals | `exercise_2_17_c` |
| Exercise 2.17(e), p. 94 | method of moments: `λ = g₁₀/(g₀₀ + g₁₀)` and `δ = g₀₁/(g₀₁ + g₁₁)` | `exercise_2_17_e` |
| Exercise 2.17(f), p. 95 | with `a` stays in unemployment and `b` exits, the likelihood `(1 − λ)ᵃλᵇ` (by `chain_lik_multinomial`) is maximised at `λ̂ = b/(a + b)`; likewise `δ̂` | `exercise_2_17_f` |
| Exercise 2.17(g), p. 95 | the ML estimator `b/(a + b)` is the method-of-moments estimator `ĝ₁₀/(ĝ₀₀ + ĝ₁₀)` evaluated at the sample frequencies `ĝ = counts/T` | `exercise_2_17_g` |
| (supporting) | The chain of Exercise 2.18 | `ex18_P` |
| Exercise 2.18(a), p. 95 | the stationary distributions are `[α, 0, 0, 1 − α]` | `exercise_2_18_a` |
| Exercise 2.18(b), p. 95 | the chain is ergodic under `[α, 0, 0, 1 − α]` iff `α ∈ {0, 1}` | `exercise_2_18_b` |
| Exercise 2.18(b), p. 95 | the invariant functions `Py = y` are the vectors with `y₂ = (2y₁ + y₄)/3`, `y₃ = (y₁ + 2y₄)/3`: the span of `(1, 1, 1, 1)` and `(1, 2, 3, 4)` | `exercise_2_18_b_invariant` |
| Exercise 2.18(c)–(d), p. 95 | `E[y_{t+1}\|x_t] = Py = y`: `y = (1, 2, 3, 4)` satisfies (2.2.12), so it is a (nonconstant) invariant function; Theorem 2.2.4 is not contradicted, ... | `exercise_2_18_c` |
| Exercise 2.18(e), p. 95 | from any initial distribution, the mass on the interior states halves every period while `Ey_t = Ey₀`; hence `y_t` is absorbed at `4` with ... | `exercise_2_18_e` |
| Exercise 2.19(a), p. 95 | with prior variance `100` and noise variance `100`, `E(IQ_t − θ)² = Σ_t = 100/(t + 1)` and the Kalman gain is `Σ_t/(Σ_t + 100) = 1/(t + 2)` | `exercise_2_19_a` |
| Exercise 2.19(a), p. 95 | the recursion `IQ_{t+1} = IQ_t + (y_t − IQ_t)/(t + 2)` | `ex19_IQ` |
| Exercise 2.19(a), p. 95 | `IQ_t = (100 + Σ_{s<t} y_s)/(t + 1)`, the average of the prior mean and the scores | `exercise_2_19_a_IQ` |
| Exercise 2.19(c), p. 96 | `E(IQ_t − θ)² → 0` | `exercise_2_19_c` |
| Exercise 2.20(a), p. 96 | for `x_{t+1} = x_t + w_{t+1}`, `y_t = (1, 1)'x_t + v_t`, `R = I`, the Riccati map is `Σ ↦ Σ + 1 − 2Σ²/(2Σ + 1) = (3Σ + 1)/(2Σ + 1)`; its positive ... | `exercise_2_20_a` |
| Exercise 2.20(b), p. 96 | `A − KG = 1 − 2k = 2 − √3 ∈ (0, 1)`: the closed loop is stable (proved, not checked numerically) | `exercise_2_20_b` |
| Exercise 2.20(c), p. 96 | the bounded `x̂` with `x̂_{t+1} = (2 − √3)x̂_t + k(y_{1t} + y_{2t})` is `x̂_{t+1} = Σⱼ(2 − √3)ʲk(y_{1,t−j} + y_{2,t−j})`, so `y_t = (1, 1)'x̂_t + ... | `exercise_2_20_c` |
| Exercise 2.21, p. 96 | impulse responses of (2.9.1) `x̂_{t+1} = Ax̂_t + Ka_t`, `y_t = Gx̂_t + a_t`: to a one-time innovation `a₀ = e` (from `x̂₀ = 0`), `y₀ = e` and ... | `exercise_2_21` |
| Exercise 2.22(a), p. 97 | with `w = (w₁, w₂)`, `C = (1, 0)` and `D = (0, 1)`, `CD' = 0` (uncorrelated); with `C = D = 1`, `CD' = 1` (correlated) | `exercise_2_22_a` |
| Exercise 2.22(b), p. 97 | with `x̂_{t+1} = Ax̂_t + Ka_{t+1}` and `a_{t+1} = y_{t+1} − Gx̂_t = G(x_t − x̂_t) + Dw_{t+1}`, the error is `x_{t+1} − x̂_{t+1} = (A − KG)(x_t − ... | `exercise_2_22_b_error` |
| Exercise 2.22(b), p. 97 | `(A − KG)Σ(A − KG)' + (C − KD)(C − KD)'` | `ex22_joseph` |
| Exercise 2.22(b), p. 97 | with `Ω = DD' + GΣG'` (the innovation covariance `Ea a'`) and `V = CD' + AΣG'`, for every gain `K`, `(A − KG)Σ(A − KG)' + (C − KD)(C − KD)' = AΣA' ... | `exercise_2_22_b` |
| Exercise 2.22(b), p. 97 | at `K_t`, `Σ_{t+1} = AΣ_tA' + CC' − (CD' + AΣ_tG')(DD' + GΣ_tG')⁻¹(CD' + AΣ_tG')'` | `exercise_2_22_b_riccati` |
| Exercise 2.23(a), p. 98 | with `E_{t−1}a = m` and `b > 0`, `E_{t−1}p_tQ_t = (m − bQ)Q` is maximised at `Q_t = m/(2b)` | `exercise_2_23_a` |
| Exercise 2.23(c)–(d), p. 98 | at the optimum `E_{t−1}p_t = m_t − bQ_t = m_t/2`; the signal `p_t + bQ_t = a + σ_pε_t` makes the belief state `(m_t, Σ_t)` the Kalman (Jovanovic) ... | `exercise_2_23_d` |
| Exercise 2.24(d), p. 99 | `z_{t+1} = .9z_t + w_{t+1}` is covariance stationary iff `ẑ₀ = .9ẑ₀` and `Σ₀ = .81Σ₀ + 1`, i.e. `(ẑ₀, Σ₀) = (0, 100/19)` | `exercise_2_24_d` |
| Exercise 2.24(f), p. 99 | the steady-state filter for `y_t = z_t + v_t`: `Σ = .81Σ/(Σ + 1) + 1` has the positive root `Σ* = (81 + √46561)/200`; then `E[y_t\|y^{t−1}] = ẑ_t` ... | `exercise_2_24_f` |
| Exercise 2.25(b), p. 99 | for `σ₁ = σ₂ = 1` the Kalman gain of §2.10.1 is `K = (√5 − 1)/2`, so (2.12.23) reads `Δc = [1 − .95(1 − K)]a` | `exercise_2_25_b` |
| Exercise 2.25(c), p. 99 | for `σ₁ = 2`, `σ₂ = 1` the gain is `K = 2√2 − 2` | `exercise_2_25_c` |
| Exercise 2.26(a), p. 99 | the precision (information) form of the Kalman update of the constant state `θ` after a test `y = Gθ + v`, `var v = R`: `(Σ − ΣG'(GΣG' + ... | `exercise_2_26_a` |
| (supporting) | The precision after `2k` tests: `Λ₀ + k(G_e'G_e + G_o'G_o)/50`, where `G_e = (.9, .1)`, `G_o = (.01, .99)` | `ex26_Lam` |
| Exercise 2.26(a), p. 99 | iterating `Λ_{t+1} = Λ_t + G_t'G_t/50` over two tests adds `(G_e'G_e + G_o'G_o)/50` | `exercise_2_26_a_precision` |
| Exercise 2.26(c), p. 100 | since `G_e` and `G_o` are linearly independent, for every direction `v ≠ 0` the posterior precision `v'Λ_{2k}v = v'Λ₀v + k((G_e·v)² + ... | `exercise_2_26_c` |
| Exercise 2.27(a), p. 101 | with i.i.d. income of mean `.75`, `E_tΣβʲy_{t+j} = y_t + .75β/(1 − β)`, so (2.12.9) gives `c_t = (1 − β)(y_t − b_t) + .75β` | `ex27_c` |
| Exercise 2.27(a), p. 101 | the budget constraint `c + b = βb' + y` holds with `b' = b − y + .75`; for consumer 1 (`y = 1 − .5s`) `b' = b ∓ .25` as `s = 0, 1`, and for ... | `exercise_2_27_a` |
| Exercise 2.27(b), p. 101 | `c_t` and `b_t` are cointegrated: `(1 − β)b_t + c_t = (1 − β)y_t + .75β` is stationary | `exercise_2_27_b` |
| Exercise 2.27(c)–(d), p. 101 | `b_{t+1} = b_t − y_t + .75` is known at `t` (risk free); with `b¹₀ = b²₀ = 0` and `y¹ + y² = 1.5`, `b¹_t + b²_t = 0` and `c¹_t + c²_t = 1.5` for ... | `exercise_2_27_d` |
| Exercise 2.27(e), p. 101 (corrected) | `m¹_{t+1} = βu'(c¹_{t+1})/u'(c¹_t) = β(γ − c¹_{t+1})/(γ − c¹_t)` equals `β − .25β(1 − β)/(γ − c¹_t)` if `s_{t+1} = 0` (income `1`) and `β + .25β(1 ... | `exercise_2_27_e` |
| Exercise 2.27(e), p. 101 | the printed `m¹_{t+1}(s_{t+1} = 0) = β + .25β(1 − β)/(γ − c¹_t)` is false whenever `β ∈ (0, 1)` (the signs are swapped); and the two consumers' ... | `exercise_2_27_e_printed_false` |
| Exercise 2.27(f), p. 102 | `E_tm¹_{t+1} = E_tm²_{t+1} = β` | `exercise_2_27_f` |
| Exercise 2.28(b), p. 102 | with `x_t = (ε_t, ε_{t−1})`, `A = [[0, 0], [1, 0]]`, `C = (1, 0)'`, `G = (1, −2)`: `x_{t+1} = Ax_t + Cε_{t+1}` and `y_t = Gx_t = ε_t − 2ε_{t−1}` | `exercise_2_28_b` |
| Exercise 2.28(c), p. 102 | `y = ε − 2ε_{−1}` (`var ε = 1`) and `y = a − .5a_{−1}` with `var a = 4` have the same autocovariances `γ₀ = 5`, `γ₁ = −2` (and `γ_k = 0`, `k ≥ ... | `exercise_2_28_c` |
| Exercise 2.28(d), p. 102 | a bounded innovation sequence with `y_t = a_t − .5a_{t−1}` is `a_t = Σⱼ .5ʲy_{t−j}`, so `y_t = −Σ_{j≥1} .5ʲy_{t−j} + a_t` (an AR(∞) with `A_j = −.5ʲ`) | `exercise_2_28_d` |
| Exercise 2.28(f), p. 102 | a bounded `ε` with `y_t = ε_t − 2ε_{t−1}` is `ε_t = −Σⱼ (1/2)^{j+1}y_{t+j+1}`: `ε_t` is a square-summable combination of future `y` | `exercise_2_28_f` |
| Exercise 2.29(a)–(b), p. 103 | if `P = R + A'PA`, then `µ_t = Px_t` (with `x_{t+1} = Ax_t`) solves `µ_t = Rx_t + A'µ_{t+1}` | `exercise_2_29_a` |
| Exercise 2.29(b), p. 103 | if `A'` is stable (equivalently `A`), `P = R + A'PA` has exactly one solution | `exercise_2_29_b` |
| Exercise 2.29(a), p. 103 (corrected (2)) | every solution of (1) satisfies `µ_t = Σ_{j<N} A'ʲRx_{t+j} + A'ᴺµ_{t+N}`; the forward solution is `µ_t = Σⱼ A'ʲRx_{t+j}` | `exercise_2_29_forward` |
| Exercise 2.29(a), p. 103 | the printed `µ_t = RΣⱼA'ʲx_{t+j}` does not solve (1): with `A = [[0, 1], [0, 0]]` (stable), `R = diag(1, 2)` and `x_t = (0, 1)` (so `x_{t+1} = (1, ... | `exercise_2_29_printed_false` |
| Exercise 2.29(d), p. 103 | (2.4.25) `P = R + F'QF + β(A − BF)'P(A − BF)` is (3) with `R ↦ R + F'QF` and `A ↦ √β(A − BF)` | `exercise_2_29_d` |
| Exercise 2.30(a)–(b), p. 103 | with the guess `V(x) = −x'Px`, the Bellman equation (1) `V(x) = r(x, −Fx) + βV((A − BF)x)` holds for all `x` when `P = R + F'QF + β(A − BF)'P(A − ... | `exercise_2_30_b` |
| Exercise 2.30(c), p. 104 | `U(x) = max_u{r(x, u) + δβV(Ax + Bu)}` with `V = −x'Px` is attained at `u = −Gx`, `G = δβ(Q + δβB'PB)⁻¹B'PA` (eq. (2.4.28) at discount `δβ`) | `exercise_2_30_c` |
| Exercise 2.30(d)–(e), p. 104 | a (stationary linear) Markov perfect equilibrium is a rule `F` with value matrix `P` such that `P` solves the Lyapunov equation (1) for `F` and ... | `ex30_IsMPE` |
| Exercise 2.30(e), p. 104 | an instance: with `A = 0`, `F = 0`, `P = R` is a Markov perfect equilibrium for every `δ` | `exercise_2_30_mpe_instance` |
| Exercise 2.30(g), p. 104 | the MPE is stationary, so its continuation from any date is the same pair `(F, P)`: a continuation of an MPE is an MPE (trivially, by time invariance) | `exercise_2_30_g` |
| Exercise 2.30(f), (j), p. 104 | with `δ = 1` the MPE conditions are those of a fixed point of Howard's algorithm, so `P` solves the algebraic Riccati equation of the time-0 ... | `exercise_2_30_j` |

