# Source map: Heer and Maußner Chapter 16

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods
and Applications*, 3rd edition (Springer, 2024), Chapter 16, Difference Equations and Stochastic
Processes, printed pp. 847–869. Page references are the printed pages. Lean names are relative to
`HM.DifferenceEquations`. Departures from the book are in [corrections](corrections.md). The
chapter has three numbered theorems, two algorithms and no end-of-chapter Problems.

Reused from dependencies. Miao `DifferenceEquations` (`Miao.DifferenceEquations`):
`isStableMatrix_iff_roots`, `isStableMatrix_iff_tendsto`, `hasGeomDecay_of_isStableMatrix`,
`stableR`, `mem_stableR_iff`, `finrank_stableR`. Miao `RationalExpectations`
(`Miao.RationalExpectations`): `isStableMatrix_iff_roots`, `isStableMatrix_iff_tendsto`,
`var_Model`, `var_ShockMDS`, `var_IsCovStationary`, `var_lyapSol`, `var_stationary_of_initial`.
Miao `ErgodicTheory`: `IsErgodic`, `theorem_4_1_1_ergodic` (Birkhoff). Miao `MarkovProcesses`:
`theorem_3_1_3`, `theorem_3_1_3_counterexample`, `mc_IsStationary`, `mc_pow_mem`.
Sargent–Stachurski `MarkovDynamics`: `Tauchen` (`Pnat_zero`, `Pnat_mid`, `sum_Pnat`,
`isMarkov_P`, `monotoneIncreasing_P`). AKMM `ComputationalTools`: `rouwenhorst` and its moment
theorems, `rwGrid`, `rwRow`, `rw_sum_coeff_mul_index`. AKMM `RealBusinessCycles`: `hpD`, `hpA`,
`hpObj`, `hpPen`, `eq_14_1`, `hp_posDef`, `hp_limit_ols`, `hpOLS`, `hp_A_row0`, `hpGain`,
`appx_hp_gain_bounds`, `appx_cos_lt_one`. Mathlib: `fwdDiff_iter_eq_sum_shift`,
`HasFDerivAt.iterate`, `iIndepFun_iff_map_fun_eq_pi_map`, `strong_law_ae`, `gaussianReal`
(`gaussianReal_conv_gaussianReal`, `gaussianReal_map_const_mul`), `cdf`.

## §16.1 Introduction (pp. 847–848)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 847–848 | overview and literature (Hamilton, Lütkepohl, Neusser, Ljungqvist–Sargent) | narrative, not formalised |

## §16.2.1 Linear difference equations (pp. 848–851) — `Differences`, `LinearStability`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 848 | `Δx_t := x_t − x_{t−1}` | `bdiff` |
| p. 848 | `Δ²x_t = x_t − 2x_{t−1} + x_{t−2}` | `bdiff_two` |
| p. 848 | `Δ³x_t = x_t − 3x_{t−1} + 3x_{t−2} − x_{t−3}` | `bdiff_three` |
| p. 848 | `Δⁿx_t := Δⁿ⁻¹x_t − Δⁿ⁻¹x_{t−1}` (closed form `Σ(−1)ᵏC(n,k)x_{t−k}`) | `bdiff_iter_eq_sum`, `bdiff_iter_eq_fwdDiff` |
| (16.1), p. 849 | `x_t = λᵗx₀`, `λ = 1 + a` | `eq_16_1` |
| p. 849 | `x_t → 0` for every `x₀` iff `|λ| < 1` | `eq_16_1_stable_iff`, `eq_16_1_stable_iff_real`, `eq_16_1_solutions_stable_iff` |
| p. 849 | also for complex `a, x₀` | `eq_16_1_stable_iff_complex` |
| (16.2), p. 849 | `x_t = Ax_{t−1}`, solutions `Aᵗx₀` | `eq_16_2_sol` |
| (16.3), p. 849 | `y_t = M⁻¹x_t`, `y_t = (M⁻¹AM)y_{t−1}` | `eq_16_3` |
| p. 850 | `y_t → 0` implies `x_t = My_t → 0` (and conversely) | `similar_tendsto_iff`, `mulVec_tendsto_zero` |
| p. 850 | distinct eigenvalues: `y_{it} = λᵢy_{i,t−1}`, stable iff all `|λᵢ| < 1` | `diag_pow_tendsto_iff`, `diag_similar_tendsto_iff`, `diag_similar_stable_iff` |
| p. 850 | Jordan blocks, geometric/algebraic multiplicity (footnote 1) | general case covered by Theorem 16.2.1's proof (Miao's spectral decomposition); the Jordan form itself is beyond the text, deferred |
| **Theorem 16.2.1**, p. 850 | (16.2) asymptotically stable iff all eigenvalues inside the unit circle | `theorem_16_2_1` |
| p. 850–851 | saddle: `J = diag(P, Q)`, `y_{2,0} = 0` gives convergence (and only then) | `saddle_block_tendsto_iff`, `fromBlocks_diag_pow`, `tendsto_zero_of_unstable` |
| p. 851, fn. 3 | restriction to the stable eigenspace | `saddle_tendsto_iff_mem_stable` |
| p. 850 | `n₁` stable eigenvalues = dimension of the stable eigenspace | `saddle_finrank_stable` |

## §16.2.2 Nonlinear difference equations (pp. 851–854) — `LocalStability`

| Source | Claim | Lean |
| --- | --- | --- |
| (16.4), p. 851 | `x_t = f(x_{t−1})`, fixed point `x* = f(x*)` | `IsFixedPoint` |
| (16.5), p. 852 | linearisation `x̄_t = J(x*)x̄_{t−1}` | `eq_16_5`, `clm_pow_apply` |
| **Theorem 16.2.2** (Hartman–Grobman), p. 852 | topological conjugacy near a hyperbolic fixed point | beyond the text, deferred (decision 5) |
| p. 852 | homeomorphism, `C¹` diffeomorphism | Mathlib notions, no claim |
| p. 852 | hyperbolic fixed point | `IsHyperbolic`, `isHyperbolic_of_stable` |
| p. 852 | all eigenvalues of `J(x*)` inside the unit circle ⇒ locally asymptotically stable | `local_stable_of_jacobian`, `isLocAsympStable_of_jacobian`, `IsLocAsympStable`, `tendsto_of_residues` |
| p. 853 | local stable manifold `Wˢ_loc` | `wsLoc`, `fixed_mem_wsLoc`, `wsLoc_subset_basin`, `ball_subset_wsLoc` |
| p. 853 | local unstable manifold `Wᵘ_loc` | `wuLoc`, `wuLoc_eq_wsLoc_inv` |
| **Theorem 16.2.3** (stable manifold), p. 854 | `Wˢ_loc`, `Wᵘ_loc` tangent to `Eˢ`, `Eᵘ`, of the same dimensions | beyond the text, deferred (decision 5) |
| Figs. 16.1–16.2 | illustrations | not formalised |

## §16.2.3 Boundary value problems and shooting (pp. 854–856) — `Shooting`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 855 | first-order form `z′ = [0 1; −1 0]z` of `x'' + x = 0` | `IsOscSol` |
| p. 855 | `sin` and `cos` satisfy the equation | `isOscSol_sin`, `isOscSol_cos` |
| p. 855 | general solution, determined by `z(0)` | `oscSol_eq`, `oscSol_unique`, `oscSol_zero` |
| p. 855 | `sin` is the only solution with `x(0) = 0`, `x′(0) = 1` | `ivp_sin` |
| p. 855 | `cos` is "the solution" of `x(0) = 1`, `x(π) = −1` | **false**: `bvp_printed_not_unique`; corrected `bvp_cos_unique` |
| p. 855 | system condition `z₁(0) = 0`, `z₁(π) = −1` | **no solution**: `bvp_printed_system_no_solution` |
| p. 855 | basin of `x*` | `basinOf` |
| p. 855 | forward shooting, residual `fᵀ(x₀) − x_T` | `shootResidual`, `shoot_residual_eq_zero_iff` |
| p. 855 | backward iteration `x_t = f⁻¹(x_{t+1})` | `backward_path_solves`, `backward_path_terminal` |
| p. 856 | backward iterations cannot start at `x*` | `backward_from_fixed` |
| p. 856 | reverse shooting: `dC = −(t₂₁/t₂₂)dK` on the stable hyperplane | `saddle_2x2_tendsto_iff`, `saddle_slope` |
| p. 856 | Ramsey applications (§§1.3.4, 2.3.2, 8.2.1) | references to other chapters |

## §16.3 Stochastic processes (pp. 856–859) — `Stationarity`, `SampleMoments`, `VAR`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 856 | time series, stochastic process, state space | narrative definitions |
| p. 857 | strict stationarity | `IsStrictlyStationary` |
| p. 857 | iid | `IsIID` |
| p. 857 | iid processes are stationary | `iid_isStrictlyStationary` |
| p. 857 | covariance stationarity, `µ`, `γ_k` | `IsCovStationary`, `covStationary_gamma_neg` |
| p. 857 | covariance stationarity is less demanding | `covStationary_of_strictlyStationary`, `integral_stationary` |
| p. 857 | ergodicity (no definition given) | ergodic `Y_t = f(θᵗω)`, see corrections item 12 |
| (16.6), p. 857 | `ȳ` consistent for `µ` | `sampleMean`, `sampleMean_consistent`, `sampleMean_iid_consistent` |
| (16.7), p. 857 | `c_k` consistent for `γ_k` | `sampleAutocov`, `sampleAutocov_consistent` |
| p. 857 | `c₀` is the sample variance | `sampleAutocov_zero_nonneg` |
| (16.8), p. 857 | `r_k = c_k/c₀` | `sampleAutocorr`, `sampleAutocorr_consistent` |
| (16.9), p. 858 | cross covariance `c^{xy}_k` | `sampleCov`, `sampleCov_consistent`, `cesaro_drop_last`, `cesaro_drop_first` |
| (16.10), p. 858 | correlation `r^{xy}_k` | `sampleCorr`, `sampleCorr_consistent` |
| p. 858 | ergodic processes are stationary (used implicitly) | `ergodic_process_stationary` |
| §16.3.2, p. 858 | deterministic vs stochastic trends | narrative, not formalised |
| p. 858 | HP cycle unchanged by adding a linear trend | `hp_cycle_linear_invariant` (§16.5.2) |
| p. 859 | `Γ_k = E(Y_t − µ)(Y_{t−k} − µ)ᵀ` | `autocovMat`, `IsCovStationaryVec` |
| p. 859 | `Γ(k) = Γ(−k)ᵀ` | `gamma_neg_eq_transpose` |
| (16.11), p. 859 | VAR(1) covariance stationary if all eigenvalues inside the unit circle | `eq_16_11_covStationary`, `var_one_sub_isUnit`, `var_mean_fixed`, `var_mean_unique`, `var_mean_tendsto` |

## §16.4 Markov processes (pp. 859–866) — `VAR`, `MarkovChains`, `Discretization`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 859 | Markov property | narrative definition |
| (16.12), p. 860 | AR(1): `Y_{t+1} | Y_t ~ N((1 − ρ)Ȳ + ρY_t, σ²)` | `eq_16_12_cond_law`, `eq_16_12_cond_mean`, `eq_16_12_cond_var` |
| (16.13), p. 860 | AR(2) as VAR(1), `A = [ρ₁ ρ₂; 1 0]` | `eq_16_13_companion`, `ar2_charpoly`, `ar2_stable_iff` |
| p. 860 | Markov chain `(y, π₀, P)`, `pᵢⱼ ≥ 0`, `Σⱼpᵢⱼ = 1` | Mathlib `rowStochastic` |
| p. 861 | conditional mean and variance | `condMean`, `condVar`, `condVar_eq` |
| (16.14), p. 861 | `π′_{t+1} = π′_tP` | `eq_16_14`, `eq_16_14_dist` |
| (16.15), p. 861 | `π′ = π′P ⇔ (I − P′)π = 0` | `eq_16_15` |
| p. 861 | `Pᵏ > 0` ⇒ the limit exists, is unique, independent of `π₀` | `markov_ergodic`, `stationary_signed_unique`, `vecMul_pow_of_stationary` |
| p. 861 | "reach each state in at least `k` steps" | **corrected**: `reach_counterexample` |
| p. 861 | `P = [0 1; 0.9 0.1]`, `P² = [0.9 0.1; 0.09 0.91]` | `exampleP`, `example_P_sq`, `example_P_sq_pos` |
| p. 862 | employment chain, stationary `(0.08, 0.92)` | `twoState`, `twoState_stationary`, `employment_stationary` |
| Table 16.1, p. 862 | iterates of (16.14) | `twoState_iterate`, `employmentU`, `employmentU_eq`, `table_16_1_u`, `table_16_1_e` |
| Table 16.2, p. 863 | Monte Carlo frequencies, "converge slowly" | simulation output, not formalised |
| p. 863 | `π` eigenvector of `−P′` for eigenvalue one | **corrected**: `stationary_iff_eigvec`, `eigvec_neg_transpose` |
| p. 863 | `rank(I − P′) = n − 1` "given that `P′` has rank `n`" | **corrected**: `rank_one_sub_transpose`, `rank_printed_counterexample` |
| p. 863 | the bordered linear system for `π` | `statSystem`, `vecMul_statSystem`, `sum_vecMul_stoch`, `stationary_of_statSystem`, `statSystem_iff`, `statSystem_isUnit`, `statSystem_solution` |
| (16.16), p. 864 | `σ_Y² = σ²/(1 − ρ²)` | `eq_16_16`, `eq_16_16_stationary_law`, `sigmaY`, `sigmaY_pos` |
| p. 864 | Tauchen grid `y₁ = −y_n = −λσ_Y`, equidistant | `algorithm_16_4_1_grid` |
| **Algorithm 16.4.1**, p. 865 | Tauchen, Steps 1–2 | `stdNormalCdf`, `tauchenStep`, `hmTauchen`, `algorithm_16_4_1_first`, `algorithm_16_4_1_mid`, `algorithm_16_4_1_last`, `algorithm_16_4_1_markov`, `algorithm_16_4_1_monotone` |
| p. 865 | "`n = 9`, `λ = 3` adequate" (Tauchen's Monte Carlo) | simulation evidence, not formalised |
| p. 865 | Rouwenhorst matches conditional and unconditional mean and variance (Kopecky–Suen) | `algorithm_16_4_2_matches`, `algorithm_16_4_2_cond_var`, `rw_pow_moments`, `rw_sum_coeff_mul_sq` |
| p. 865 | Galindev–Lkhagvasuren: Rouwenhorst better for `ρ` near one | simulation evidence, not formalised |
| p. 865 | grid `√(n − 1)[−σ_Y, σ_Y]` | `rwGridHM`, `rwGridHM_eq` |
| **Algorithm 16.4.2**, p. 866 | Rouwenhorst, Step 2 recursion | `hmRouwenhorst`, `algorithm_16_4_2_P2`, `hmRouwenhorst_eq` |
| Alg. 16.4.2, Step 1 | `y₁ = −σ_Y` | **corrected**: `rwGridPrinted`, `algorithm_16_4_2_printed_grid_var`, `algorithm_16_4_2_printed_grid_wrong` |

## §16.5 Linear filters (pp. 866–869) — `Filters`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 866 | filters as removing waves of given periodicity | narrative |
| (16.17), p. 867 | `X_t = Σψ_sY_{t−s}`, `Σ|ψ_s| < ∞` | `linFilter`, `linFilter_summable`, `linFilter_bound`, `linFilter_add`, `linFilter_smul` |
| p. 867 | one-sided and two-sided filters | `linFilter_oneSided` |
| p. 867 | band-pass filters (Baxter–King, Christiano–Fitzgerald), critique literature | narrative, not formalised |
| (16.18), p. 867 | the HP objective | `hmHPObj`, `eq_16_18`, `hm_pen_eq` |
| p. 867 | `λ = 0` gives `g = y` | `hp_lambda_zero` |
| p. 867 | the penalty "equals the growth rate of the original series" | **corrected**: `hp_penalty_not_series_growth` |
| p. 868 | `λ → ∞`: a linear trend (constant growth) | `hp_lambda_infty`, `hp_ols_constant_growth` |
| (16.19), p. 868 | first-order conditions `Ag = y` | `eq_16_19`, `hp_trend_unique` |
| p. 868 | "`A` is the tridiagonal matrix" | **corrected**: `hmA_pentadiagonal`, `hmA_entry_02`, `hmA_not_tridiagonal`, `hpD_eq_zero` |
| p. 868, fn. 11 | `A = I + λK′K`, `K` the second-difference matrix | `hmK`, `hmK_apply`, `hmK_mulVec`, `hmK_gram`, `hmA`, `hmA_eq` |
| p. 868, fn. 12 | `A` positive definite: `x′Ax = Σxᵢ² + λΣzᵢ²` | `hmA_posDef`, `hm_pen_eq` |
| pp. 868–869 | banded solvers `dpbsv`, `bandsolpd` | software, not formalised |
| p. 869 | `c = (I − A⁻¹)y` unchanged by adding a linear trend | `hp_cycle_linear_invariant`, `hmK_linear` |
| p. 869, fn. 13 | `(I − A⁻¹)a = λA⁻¹K′(Ka)`, `Ka = 0` | `fn_13`, `hmK_linear` |
| p. 869 | `λ = 1600` "removes all cycles longer than 32 quarters" | **corrected**: `hp_gain_strict` |
| p. 869 | `λ = 6.5` (Ravn–Uhlig), `λ = 10` (Baxter–King) | conventions, not formalised |

## Problems

The chapter has no end-of-chapter Problems.
