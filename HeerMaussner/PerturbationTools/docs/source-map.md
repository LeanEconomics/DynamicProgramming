# Source map: Heer and Maußner Chapter 2

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods
and Applications*, 3rd edition (Springer, 2024), Chapter 2, Perturbation Methods: Framework and
Tools, printed pp. 79–117 (including Appendices A.3–A.4 and Problems 2.1–2.4). Page references are
the printed pages. Lean names are relative to `HM.PerturbationTools`. Departures from the book are
in [corrections](corrections.md).

Reused from dependencies. `HMFunctionApproximation` (`HM.FunctionApproximation`):
`theorem_13_3_1` (Taylor with Lagrange remainder), `theorem_13_4_1` (implicit function theorem).
`HMBasicModels` (`HM.BasicModels`): `eq_1_65` (stationary solution of (1.64)). Miao
`LinearQuadratic` (`Miao.LinearQuadratic`): `LSProblem`, its `T`, `G`, `N`, `F`,
`loss_add_cont` (completing the square), `quad_joint`, `dot_S_comm`, `proposition_9_3_1`
(Riccati convergence), `SS.LQProblem.quad_add`, `posDef_iff_real`, `posSemidef_iff_real`. Miao
`RationalExpectations` (`Miao.RationalExpectations`): `isStableMatrix_iff_tendsto`,
`lyap_fixed`, `lyap_unique`, `var_lyapSol`. Mathlib: `taylor_isLittleO`, Kronecker products,
`IsSymmSndFDerivAt` (Schwarz), the spectral theorem, `iIndepFun.indepFun_mul_left/right`.

## §2.1 Introduction (p. 79)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 79 | History, Dynare, outline | narrative, not formalised |

## §2.2 Order of approximation (pp. 80–81) — `Approximation`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 80 | differentiability: `f(x̄ + h) = f(x̄) + ch + o(h)` iff the tangent is a first-order approximation | `approx_tangent_iff` |
| p. 80 | `o(h) = ½f''(ξ)h²` for `C²` `f` | `approx_error_lagrange` |
| p. 80 | the degree-`k` Taylor polynomial has `(f − g)/hᵏ → 0` | `approx_taylor_order` |
| (2.1), p. 81 | definition of a `k`-th order approximation | `IsApproxOrder` |

## §2.3.1 A brief list (pp. 81–82) — `Approximation`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 81 | existence of the implicit function | `HM.FunctionApproximation.theorem_13_4_1` (dependency) |
| p. 81 | `f_x + f_y h'(x̄) = 0`, `h'(x̄) = −f_x/f_y` | `slope_implicit` |
| (2.2), p. 82 | `x̄_{t+1} = h'(x̄)x̄_t` converges when `|h'(x̄)| < 1` | `linear_deviation_tendsto`, `linear_level_tendsto` |
| p. 82 | Section 16.2 justifies the linearisation | Hartman–Grobman: beyond the text, deferred |

## §2.3.2 The deterministic Ramsey model (pp. 82–88) — `Ramsey`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.3a)–(2.3b), (2.4) | equilibrium conditions, stationary solution | `eq_2_6_partials` (partials at `(K, C, K, C)` with `βf' = 1`) |
| (2.5)–(2.6), p. 83 | `J = −(D_{t+1}g)⁻¹D_tg` and its explicit form | `ramseyJac`, `ramseyDnext`, `ramseyDnow`, `eq_2_6` |
| p. 84 | `det J = 1/β`, `tr J = Δ` | `ramsey_det`, `ramsey_trace`, `ramseyDelta` |
| p. 84 | eigenvalues solve `λ² − Δλ + 1/β = 0` | `ramsey_charpoly` |
| p. 84 | `Δ > 1 + 1/β = φ(1)` | `ramsey_delta_gt` |
| p. 84, Fig. 2.1 | `φ(λ) = λ + (1/β)/λ = Δ` iff eigenvalue; `φ'(λ_min) = 0`, `λ_min = 1/√β > 1` | `ramseyPhi`, `ramsey_phi_iff`, `ramsey_phi_min`, `ramsey_lammin_gt_one` |
| p. 84 | one real eigenvalue `λ₁ < 1`, another `λ₂ > 1` (and `λ₁ > 0`) | `ramseyLam1`, `ramseyLam2`, `ramsey_eigenvalues`, `ramsey_root_cases` |
| p. 85 (fn. 7) | Schur factorisation `J = TST⁻¹` | `ramsey_eigenvector`, `ramsey_schur` (explicit) |
| (2.7), p. 85 | `y_{t+1} = Sy_t` | `eq_2_7` |
| p. 85 | `y_{2t}` diverges unless `y_{20} = 0` | `schur_unstable_diverges` |
| (2.8a) | `t²¹x̄₁ + t²²x̄₂ = 0` | `eq_2_8a` |
| (2.8b), (2.9b) | savings rule `K_{t+1} − K = λ₁(K_t − K)` | `eq_2_9b` |
| (2.9a) | consumption rule `C_t − C = −(t²¹/t²²)(K_t − K)` | `eq_2_9a`; Ramsey case `ramsey_policy_linear` |
| p. 86, Fig. 2.2 | linear vs analytic path | figure, not formalised |
| (2.10), p. 86 | linear savings policy via the IFT | `ramsey_first_order_system` |
| (2.11), p. 87 | quadratic in `h'(K)` | `eq_2_11` |
| p. 87 | roots = eigenvalues (Vieta), `h'(K) = λ₁` | `ramsey_root_cases`, `eq_2_11_stable_root` (correction 3) |
| p. 87 | "coincides with (2.9a)" | correction 2 |
| p. 87, Fig. 2.3 | second-order policies | Problem 2.2 (`problem_2_2`); figure not formalised |
| p. 87 | programs Ramsey1.g, DGM.m | code, not formalised |

## §2.4 The stochastic LQ model (pp. 88–91) and Appendix A.3 (pp. 111–112) — `LQ`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.12)–(2.13) | the model | `LQModel` |
| (2.14) | return as a quadratic form | `lqReturn`, `eq_2_14` |
| p. 89 | concavity requires `Q, R ≤ 0` | `lq_concave_needs`, `lq_concave_not_sufficient` (imprecision 15) |
| p. 89 | iid shocks, `E ε = 0`, `E εεᵀ = Σ` | `LQShock`, `lqShock_zero` |
| (2.15)–(2.16) | Bellman equation with `v(x) = xᵀPx + d` | `lqValue`, `eq_2_15` |
| (2.17), (A.3.1)–(A.3.2) | expectation `E εᵀPε = tr(PΣ)`, linear terms vanish | `eq_A_3_trace`, `lq_quad_expand`, `eq_2_17`, `eq_A_3_2` |
| A.3, p. 111 | gradient of the right side | `lq_rhs_quadratic`, `lq_rhs_line`, `lq_rhs_deriv` |
| (2.18) | the policy `u = −Fx` | `lqF`, `lqG`, `lqD`, `eq_2_18` |
| (2.19), (A.3.3)–(A.3.4) | DARE; value at the optimum | `lqRiccati`, `lq_complete_square`, `eq_A_3_4`, `eq_2_18_2_19` |
| A.3, p. 112 | `P = Q + βAᵀPA + DᵀCᵀD` (printed) | `eq_A_3_printed_false` (correction 1) |
| p. 91 | `d = β tr(PΣ)/(1 − β)` | `lqConst`, `eq_2_19_d` |
| p. 91 | Riccati iteration; fixed points are DARE solutions; convergence | `lq_riccati_iter_fixed`, `lq_riccati_iteration_converges` (imprecision 14), helpers `lq_riccati_eq_T`, `lq_F_eq`, `toLS`, `toLSneg`, `lq_riccati_eq_neg`, `lq_riccati_symm`, `lq_inv_neg` |
| p. 91 | closed loop `(A − BF)x + ε` | `lq_closed_loop` |
| §2.4.3, p. 91 | certainty equivalence | `lq_certainty_equivalence`; Problem 2.3 |
| p. 91 | "difficult to believe that agents … use the same feedback rules" | narrative, not formalised |
| p. 90 (fn. 9) | `P` symmetric WLOG; NSD for concave value | hypotheses of `eq_2_18_2_19` |

## §2.5 A canonical DSGE model (pp. 92–96) — `Canonical`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.20a)–(2.20i) | the benchmark system | `bmResid`, `bmCanonical`; (2.20i) sign: correction 11 |
| (2.20), (1.65) | its stationary solution | `eq_2_20_stationary` |
| (2.21a)–(2.21c) | the canonical model | `CanonicalModel`, `CanonState`, `CanonArg`, `canonNext` |
| (2.21d) | `E ε = 0`, `var ε = I` | `IsCanonShock`, `isCanonShock_pm` |
| p. 94 | `Σ_η = ΩΩᵀ` | `eq_2_21_cov` |
| p. 94 | `Ω = CΛ^{1/2}Cᵀ` | `omega_spectral`, `omega_sqrt` (imprecision 16) |
| (2.21e), (2.22a) | `S = E η(ηᵀ ⊗ ηᵀ)` layout | `eq_2_21e` |
| (2.22b) | `sᵢⱼₖ = ∑ ΩΩΩ E(εεε)` | `eq_2_22b`, helpers `canon_prod2`, `canon_prod3` |
| p. 95 | `S = 0` if third moments vanish | `eq_2_22_S_zero` |
| p. 95 | independence and symmetry suffice | `eq_2_22_third_moments_zero`, `canon_third_moment_symm`; printed product formula `eq_2_22_product_false` (correction 7) |
| p. 95, fn. 12 | `z_{t+1} = Rz_t` stable iff eigenvalues in the unit circle | `canon_var_orbit`, `canon_var_stable_iff` (correction 12) |
| p. 95 | covariance stationarity | `canon_var_lyapunov` (unique second-moment solution) |
| (2.23a)–(2.23b) | policy functions | `canonComposite` arguments `hx`, `hy` |
| p. 96 | IFT gives a solution at `σ = 1` "nearby" | not a precise statement (departure 20) |

## §2.6.1 Computer algebra versus paper and pencil (pp. 96–97) — `Canonical`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.24) | deterministic stationary solution `g(x, y, 0, x, y, 0) = 0` | `eq_2_24` |
| (2.25) | the composite system | `canonComposite`, `canonResidual`, `IsCanonSolution`, `canon_solution_example` |
| p. 97 | CAS, Mathematica, literature | narrative, not formalised |

## §2.6.2 Tensor notation and certainty equivalence (pp. 98–102) — `ChainRules`, `CertaintyEquivalence`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.26) | composite `p = g ∘ f` | `crPd`, statements of `eq_2_27`–`eq_2_29a` |
| (2.27) | first-order chain rule | `eq_2_27`, `eq_2_27_fun`, helpers `cr_clm_apply`, `cr_fderiv_component` |
| (2.28) | second-order chain rule | `eq_2_28`, helpers `cr_pd_sum_mul`, `cr_contDiff_pd` |
| (2.29a) | third-order chain rule | `eq_2_29a`, helpers `cr_pd_sum2_mul3`, `cr_pd_add` |
| p. 100 | Young's theorem `p_{jkl} = p_{jlk} = p_{lkj}` | `young_two`, `young_three`, `cr_pd2_eq` |
| (2.30a)–(2.30b) | linear approximation of the policies | `ceLinear`, `ce_linear_at_zero` |
| p. 100 | `σ`-derivative of (2.25), first line (with shocks) | `ceSigmaDir`, `ce_hasDerivAt_curve`, `ce_sigma_system_E` |
| p. 100 | second line (expectations taken) | `ce_sigma_system` |
| fn. 14 | coefficient matrix `[a | b]` | `ce_footnote14_split`; corrections: `ce_footnote14_singular`, `ce_sigma_not_forced` (correction 8) |
| (2.32a) | `h^x_σ = 0`, `h^y_σ = 0` | `eq_2_32a` |
| (2.31a)–(2.31b) | first-order systems in `h_x`, `h_z` | the derivative of (2.25) along `(x, z)`: `ceDirDeriv`, `ce_hasDerivAt_line`, `ce_dir_zero` (its solution is Chapter 3) |
| p. 101 | coefficients independent of `σ` | by construction (`Dg` at the steady state) |
| p. 102 | `σ`-derivative of (2.31a)–(2.31b): shock terms vanish, linear homogeneous system | `ce_sigma_w_system`, `ce_avg_second`, `ce_sigma_dir_avg` |
| (2.32b) | `h_{wσ} = 0` | `eq_2_32b` |
| (2.32c) | `h_{wwσ} = 0` | `eq_2_32c_of_system` (departure 18) |
| fn. 15 | second edition reference | not formalised |

## §2.6.3 Matrix chain rules (pp. 103–106) — `ChainRules`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.33a) | Jacobian `f_w` | `crJac` |
| (2.33b) | Hessian `f_ww` | `crHess` |
| (2.33c) | third-order matrix `f_www` | `crThird` |
| (2.34) | Magnus–Neudecker Hessian chain rule | `eq_2_34`, helpers `cr_entry_IAH`, `cr_entry_BI` |
| (2.35) | Binning's third-order chain rule | `eq_2_35`, helpers `cr_entry_IAB`, `cr_entry_ITH`, `cr_entry_IAI`, `cr_entry_ITI`, `cr_entry_BII` (departure 19) |
| (2.36) | `f̃_w` | `crJacTilde`, `crTildeOf`, `eq_2_36` |
| (2.37) | `f̃_ww` | `crHessTilde`, `eq_2_37` |
| fn. 16 | Binning's ordering is immaterial by symmetry | `young_two`, `young_three` |
| (2.38) and its derivation | `p_σσw` | `eq_2_38_entry`, `eq_2_38`, `crJacW`, `crSig`, `crSigSig`, `crSigW`, `crSigSigW`, `cr_sum3_rev` |
| fn. 17 | third and fourth sums coincide | `eq_2_38_entry` (correction 9) |

## §2.6.4 Computation of partial derivatives (pp. 106–110) — `AutoDiff`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.40) | `f(λ, c, L)` | `f2_40` |
| p. 107 | central differences, two evaluations each | `centralDiff`; error `central_diff_error`, `central_diff_bound` (§14.2) |
| p. 107 | symbolic derivatives `f_λ, f_c, f_L` | `eq_2_40_partials` (correction 6) |
| Table 2.1, p. 108 | code list and gradients | `table_2_1`, `table_2_1_exact` |
| p. 109 | dual numbers `[x, x']`, overloaded `+ − ∗ ^` | `ADVal`, `adAdd`, `adSub`, `adMul`, `adPow`, `adOf`, `ad_var`, `ad_const`, `ad_add`, `ad_sub`, `ad_mul`, `ad_pow` |
| p. 109 | printed power rule | `ad_pow_printed_false` (correction 5) |
| p. 108 | "derivatives as precise as the function value" | `table_2_1_exact` (exact arithmetic) |
| Table 2.2, pp. 109–110 | errors and runtimes of CD, CD&RE, AD, SD | numerical, not formalised |
| pp. 108–110 | source transformation, CasADi, Python/Julia | narrative, not formalised |

## Appendix A.4 Third-order effects (pp. 113–114) — `CertaintyEquivalence`

| Source | Claim | Lean |
| --- | --- | --- |
| (A.4.1) | derivative of (2.31a) in `x_k` | derivation not formalised (departure 18) |
| p. 113 | rules 1)–3): `σ`-derivatives involve `h_σ = 0`, `h_{xσ} = 0`; shock terms vanish | `eq_2_32a`, `problem_2_4_expectation` |
| p. 113 | system in `h_{xxσ}` has zero solution | `eq_2_32c_of_system` |
| (A.4.2) | derivative of (2.31a) in `z_k` | derivation not formalised; conclusion `eq_2_32c_of_system` |
| (A.4.3) | system in `h_{zzσ}` | Problem 2.4; conclusion `eq_2_32c_of_system` |

## Problems (pp. 115–117) — `Problems`

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 2.1, item 1 | stationary solution of (P.2.1.1) | `problem_2_1_steady_state` |
| Problem 2.1, item 1 | Jacobian (2.6) for CRRA/Cobb–Douglas | `problem_2_1_jacobian` |
| Problem 2.1, item 2 | Schur factorisation | `ramsey_schur` (explicit; numerical `schur` not formalised) |
| Problem 2.1, item 3 | `g'(K)` from (2.9a) | `ramsey_policy_linear` (`g'(K) = 1/β − λ₁`) |
| Problem 2.1, item 4 | why the iteration cannot start at `(K, C)` | `problem_2_1_fixed`, `problem_2_1_stuck` |
| Problem 2.1, items 4–5 | `K̄ = δ^{1/(α−1)}`; numerical wings of the saddle path | `problem_2_1_Kbar`; the iterations are computational, not formalised |
| Problem 2.2 | second-order system `[[1, 1], [a₂₁, a₂₂]][h''; g''] = [f''; b₂]` | `problem_2_2` (correction 10) |
| Problem 2.3 | deterministic LQ: same `F` and `P` | `problem_2_3_sufficient`, `problem_2_3_necessary`, `lq_quad_ext`, `lq_certainty_equivalence` |
| Problem 2.4 | derive (A.4.3) | step 3: `problem_2_4_expectation`; full derivation not formalised (departure 18) |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| Hartman–Grobman / stable manifold (linearisation of (2.2) and of the Ramsey saddle path) | beyond the text, deferred |
| Jordan normal form (not needed: the Ramsey Schur form is explicit) | beyond the text, deferred |
