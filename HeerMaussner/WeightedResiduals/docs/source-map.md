# Source map

Heer and Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer, 2024),
Chapter 5, printed pages 231–310. All names are in the namespace `HM.WeightedResiduals`.
Departures and printed errors are in [corrections](corrections.md).

## §5.1 Introduction (pp. 231–232) — `Framework`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 231 | least squares: `Xᵀe = 0`, residual orthogonal to the column space | `fw_ols_projection` (from Miao's `ni_normal_equations`) |
| pp. 231–232 | outline of the chapter | narrative, not formalised |

## §5.2.1 Motivation (pp. 232–236) — `RBCReduction`, `Residuals`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.1a)–(5.1g), p. 233 | given hours, all variables follow uniquely (`n(u) = 1`) | `eq_5_1_reduction` |
| (5.2a)–(5.2b), p. 234 | the residual vanishes iff the Euler equation (5.1h) holds | `eq_5_2b` |
| p. 235 | the conditional expectation minimises the mean squared error | `res_condexp_minimises` (finite support) |
| (5.2c), p. 235 | the PEA residual | definition; as `eq_5_2b` |
| p. 235 | no analytic solution for hours when `λ` is parameterised | see §5.3.3 |
| p. 235 | `R : F × W → ℝ` | definition, not a claim |

## §5.2.2 Residual, test and weight function (pp. 236–239) — `Framework`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.3), p. 237 | `⟨f, g⟩_w = ∫ fgw` is the inner product of `L²_w` | `eq_5_3` (Mathlib's `L²` is a Hilbert space) |
| p. 237, fn. 5 | `‖f‖_w = 0` iff `f = 0` a.e. | `fw_norm_eq_zero_iff` |
| (5.4), p. 237 | `R = 0` a.e. iff `∫R²w = 0` | `eq_5_4`, `eq_5_4_density` |
| pp. 237–238 | Weierstrass: `∫R²w ≤ max(m², M²)∫w < ∞` | `fw_residual_bound` |
| (5.5a–b), p. 238 | expansion `R = ∑cₙψₙ`, `cₙ = ⟨R, ψₙ⟩` | `eq_5_5` |
| (5.6), p. 238 | `R = 0` a.e. iff all `cₙ = 0` | `eq_5_6`, `eq_5_6_L2` |
| (5.7)–(5.8), p. 238 | truncated system | definitions; see `eq_5_10` |
| p. 239 | the `K` conditions are the orthogonal projection conditions | `fw_projection_iff` |
| p. 239 | `ĥ → h` as `K → ∞` if `h` is the unique solution | not formalised (no convergence theorem is stated; completeness of the basis is beyond the text) |
| (5.9), p. 239 | least-squares criterion | quadrature form in `fw_least_squares_foc` |

## §5.2.3 Common test functions (pp. 239–240) — `Framework`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 240 | least-squares FOC `2∫R ∂R/∂γₖ w = 0` | `fw_least_squares_foc` |
| (5.10), p. 240 | Galerkin: orthogonality to the basis | `eq_5_10` (Miao's `np_galerkin_iff_orthogonal`) |
| (5.11)–(5.12), p. 240 | collocation via Dirac measures | `eq_5_11` |

## §5.2.4 Spectral and finite element functions (p. 241)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 241 | definitions of spectral and finite element functions | narrative, not formalised |

## §5.2.5 Illustration (pp. 241–243) — `Illustration`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 241 | `x = e^{−t}` solves `x' + x = 0`, `x(0) = 1` | `ill_exact` |
| (5.13), p. 241 | residual of the quadratic, `γ₀ = 1` | `illResidual`, `eq_5_13` |
| p. 242 | the system `−1 = 2γ₁ + 3γ₂`, `−1 = 3γ₁ + 8γ₂` | `ill_collocation_system` |
| p. 242 | its solution (Figure 5.1) | `ill_collocation_unique` (`γ₁ = −5/7`, `γ₂ = 1/7`) |
| (5.14), p. 242 | linear finite element residual | `eq_5_14` |
| p. 242 | `bᵢ = −aᵢ/(1 + (tᵢ₊₁ − tᵢ)/2)` | `ill_fe_midpoint` |
| p. 243 | `aᵢ₊₁ = aᵢ + bᵢ(tᵢ₊₁ − tᵢ)` | `ill_fe_step`, `illFE`, `ill_fe_closed` |
| p. 243, fn. 7 | exercise: the cubic spectral solution | `illCubicResidual`, `ill_cubic_unique` (points `2/3, 4/3, 2`) |
| Figure 5.1 | plots | numeric, not formalised |

## §5.2.6 General procedure (pp. 243–244)

| Source | Claim | Lean |
| --- | --- | --- |
| Algorithm 5.2.1 | steps 1–5 | algorithm with no convergence claim; its steps are the objects above |

## §5.3.1 State space (pp. 244–246)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 245 | the Ramsey policy maps an interval around `K*` into itself | proved in Chapter 1 (`HMBasicModels`, saddle path); not restated |
| p. 245, Figure 5.2 | ergodic set from simulation | numeric, not formalised |

## §5.3.2 Basis functions (pp. 246–248) — `Bases`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 247 | tensor product has `(1 + d)ⁿ` members, 9 for `n = d = 2` | `bs_tensor_card` |
| p. 248 | complete set; `1 + n + n(n + 1)/2` for `d = 2` | `bs_complete_card` (from `multi_complete_card`) |
| p. 248 | the 6 two-dimensional indices for `d = 2` | `bs_complete_card_two` |
| p. 248 | monomials, trigonometric functions, Boyd's advice | narrative, not formalised |

## §5.3.3 Residual function (pp. 248–251) — `Residuals`, `RBCReduction`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 249 | hours equation when `λ` is parameterised (corrected exponent) | `res_hours_consumption`, `res_hours_printed_counterexample` |
| p. 249 | it must be solved numerically | beyond the text: at most one root for `η ≥ 1` (`rbc_hours_exponent_pos`, `rbc_hours_strictAnti`, `rbc_hours_at_most_one`) |
| (5.15), p. 249 | normalised residual (corrected) | `resEuler`, `eq_5_15_exact_zero`, `resEulerPrinted`, `eq_5_15_printed_counterexample` |
| p. 249 | normalised and unnormalised residuals | `eq_5_15_same_zeros` |
| p. 250 | Gauss–Hermite with nodes `√2σxᵢ` | `res_gauss_hermite` (from (14.31)) |
| p. 250 | Markov-chain approximation of `rhs` | definition; used in `problem_5_1_residual_iff` |
| p. 251 | `n` univariate policy functions, `(1 + K)n` coefficients | narrative, not formalised |

## §5.3.4 Projection and solution (pp. 251–255) — `Bases`, `GalerkinMatrix`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 251, fn. 11 | `K = ∏(1 + Kᵢ)` parameters | `bs_tensor_card_degrees` |
| (5.16), p. 252 | collocation nodes in the box | `eq_5_16` |
| p. 252 | 16 tensor nodes for 10 complete-basis coefficients | `bs_complete_card_two`, `bs_complete_23_card` |
| pp. 252–253 | finite elements: `2K` parameters, `K + 1` values | narrative, not formalised (linear splines are Chapter 13) |
| p. 254 | `ξ`, `ξ⁻¹` bijections | `eq_13_28` of Chapter 13 |
| p. 254 | Jacobian `2⁻ⁿ∏(x̄ᵢ − xᵢ)` | `bs_xi_deriv`, `bs_jacobian` |
| (5.17)–(5.18), pp. 254–255 | Gauss–Chebyshev product formula | `eq_5_18` (exact for products of polynomials of degree `< 2L`) |
| p. 255 | `3¹⁶ = 43 046 721`; `2¹⁶ + 33` nodes | `bs_node_counts` |
| p. 255 | initial values from perturbation | narrative, not formalised |

## §5.3.5 Accuracy (pp. 255–256)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 255–256 | evaluate residuals off the solution nodes | narrative, not formalised |

## §5.4 The deterministic growth model (pp. 256–260) — `Residuals`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.19)–(5.20), p. 256 | problem, resource constraint, Euler equation | as in Chapter 1 |
| p. 257 | steady state `K`, `C` | `dg_steady_state` |
| (5.21), p. 257 | residual zero iff (5.20b) | `eq_5_21` |
| p. 258 | Galerkin and least-squares systems | instances of `eq_5_18`, `fw_least_squares_foc` |
| p. 258, fn. 13 | second-order perturbation form | Chapter 3; not restated |
| p. 259 | EER | `dg_eer_residual`, `dg_eer_zero_iff` |
| Table 5.1, Figure 5.3, ratios 73 and 248 | numeric results | numeric, not formalised |

## §5.5 The benchmark business cycle model (pp. 260–264) — `GalerkinMatrix`, `Bases`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.22)–(5.23), p. 261 | tensor and complete bases | `eq_5_25`, `bsComplete2`, `bs_complete_2d` |
| (5.24), p. 262 | Galerkin conditions | `eq_5_24` |
| (5.25), p. 262 | `H = TᵀΓT` | `gmT`, `eq_5_25` |
| p. 262 | conditions `⇔ TRTᵀ = 0` | `eq_5_24` (size corrected) |
| p. 263 | 9 to 16 and 6 to 10 coefficients | `bs_complete_23_card` |
| Tables 5.2–5.3 | numeric results | numeric, not formalised |

## §5.6 The benchmark search and matching model (pp. 264–275) — `SearchMatching`, `GalerkinMatrix`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.26)–(5.27), pp. 265–266 | budget, employment law | used in `sm_resource_constraint`, `eq_5_30` |
| (5.28)–(5.29), p. 266 | Bellman equation, Euler equation, SDF | definitions; the pricing form as `problem_5_4_2` |
| (5.30), p. 266 | `ψ` recursion (corrected: no extra `β`) | `eq_5_30`, `eq_5_30_printed_counterexample` |
| p. 267 | firm, `ζ = Z − w + (1 − ω)ζ̃`, `c = κ_fζ̃ + µ` | used in `eq_5_31g`, `eq_5_32` |
| pp. 267–268 | Nash bargaining | `sm_nash_sharing` (Miao's `dm_nash_solution`), `sm_sharing_expectation` |
| p. 268 | wage `w = (1 − ϕ)b + ϕ(Z + cV/U)` | `eq_5_31g` |
| p. 268 | matching function, `κ_w`, `κ_f` | `smCES`, `smMatch`, `sm_match_le_min` (with `sm_rpow_inv`) |
| p. 268 | resource constraint `C = Y − cV` | `sm_resource_constraint` |
| (5.31a–k), p. 269 | the system | (5.31d) `eq_5_31d_printed_counterexample`; (5.31g) `eq_5_31g`; (5.31i) `eq_5_31i` |
| (5.32a–h), p. 269 | stationary system | `eq_5_32` ((5.32e), (5.32f)); (5.32g) `eq_5_32g_printed` |
| p. 270 | `ω = 0.05`, `τ = 1.2897` from the calibration | `sm_calibration`, `sm_ces_strictAnti`, `sm_tau_existsUnique` (existence and uniqueness; the value is numeric) |
| (5.33), p. 271 | tensor approximation of `ζ̃` | as (5.22), `eq_5_25` (index corrected) |
| p. 271 | `rhs` by Gauss–Hermite | `res_gauss_hermite` |
| p. 271 | `Γ = D₁T RHS TᵀD₂` | `gmD`, `gm_orthogonality`, `gm_galerkin_fixed_point` |
| pp. 272–275 | homotopy, Figures 5.4–5.6, 17.27% and 77.34% | numeric, not formalised |

## §5.7.1 Motivation (pp. 275–276) — `Disaster`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 275, Table 5.5 | equity premia and Sharpe ratios | `dis_table_5_5` (5.85, not 5.75) |
| Table 5.5 | data | data, not formalised |

## §5.7.2 Disaster risk (pp. 276–285) — `Disaster`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.34)–(5.36), pp. 276–277 | technology, growth factor, iid disasters | definitions |
| p. 277 | `λ_t := Λ_tA_{t−1}^η` | `dis_lambda_scaling` |
| (5.37a–i), p. 278 | scaled system | as (5.1) with `a_t`, `d_t`; steady state below |
| pp. 278–279 | Bernoulli mean and variance | `dis_bernoulli_moments` |
| (5.38), p. 279 | `d̃` has the same two moments | `eq_5_38` |
| (5.39a–f), pp. 279–280 | stationary solution | `eq_5_39b`, `eq_5_39c`, `eq_5_39de`, `eq_5_39f` ((5.39a) is the definition of `a`) |
| (5.40)–(5.43), pp. 280–281 | Smolyak collocation and residual steps | algorithm; the steps are (5.37); Smolyak bases are Chapter 13 |
| p. 282 | residual of (5.37i) (corrected) | `dis_residual_printed` |
| (5.44)–(5.45), p. 282 | returns, riskless rate | `eq_5_45` |
| (5.46), p. 283 | Gauss–Hermite `E_tm_{t+1}` | as `ez_weights_printed`, `res_gauss_hermite` |
| p. 284 | deterministic riskless rate `a^η/β`, 3.91% | `dis_riskless_deterministic`, `dis_riskless_391`, `dis_riskless_numbers` |
| Tables 5.6–5.7 | calibration and simulated returns | numeric, not formalised |

## §5.7.3 Generalized expected utility (pp. 285–291) — `EpsteinZin`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.47), p. 285 | aggregator | `eq_5_50` |
| p. 285 | RRA `γ − θ(1 − γ)` (Swanson) | cited without derivation, not formalised |
| p. 285 | additive iff `η = γ` | `ez_chi_zero_iff`, `ez_factor_additive` |
| (5.48a), p. 286 | labour FOC as in the benchmark | `eq_5_48a` |
| (5.48b–c), (5.49), p. 286 | capital FOC | `eq_5_54_factor` (the bracket) |
| (5.50)–(5.51), p. 287 | `U = Ũ^{1−η}`, `χ` | `ezChi`, `eq_5_51`, `ez_power_identity`, `eq_5_50` |
| (5.52)–(5.53), p. 287 | scaled recursion | `eq_5_53` |
| (5.54), p. 287 | scaled Euler equation | `eq_5_54_factor`, `ez_factor_scale` |
| (5.55), p. 287 | `u = c^{1−η}(1 − L)^{θ(1−η)}` | `eq_5_55` |
| (5.56)–(5.58), p. 288 | Smolyak policies, `v` by Gauss–Hermite | algorithm; weights `ez_weights_printed` |
| p. 289, (5.59)–(5.60) | residuals, SDF (corrected exponents and weights) | `eq_5_54_factor`, `ez_weights_printed` |
| fn. 21, p. 304 | `χ = −3`, `χ = 21` | `ez_chi_values` |
| p. 291 | "4.8 percentage points" | table reading (correction 14), not formalised |
| Table 5.8 | simulated returns | numeric, not formalised |

## §5.7.4 Adjustment costs of capital (pp. 291–294) — `AdjustmentCosts`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.61)–(5.62), p. 291 | capital law, `Φ` | `adjPhi`, `adj_deriv` |
| (5.63), p. 291 | `φ₁`, `φ₂` from `Φ(x̄) = x̄`, `Φ'(x̄) = 1` | `eq_5_63` |
| pp. 291–292 | `Φ` strictly increasing, differentiable inverse | `adj_strictMono`, `adjPhiInv`, `adj_inv_left`, `adj_inv_right`, `adj_inv_deriv` |
| (5.64), p. 292 | `q = 1/Φ'(I/K)` | `eq_5_64` |
| (5.65), p. 292 | Euler equation | its stationary form in `adj_steady_state` |
| (5.66), p. 292 | scaled capital law | `eq_5_66` |
| p. 293 | stationary solution unchanged | `adj_steady_state` |
| (5.67), p. 293 | return on equity | `eq_5_67` |
| Table 5.9 | simulated returns | numeric, not formalised |

## §5.7.5 Variable size, conditional probability (pp. 294–299) — `DisasterExtensions`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.68), fn. 23, p. 295 | AR(1) variance; lognormal mean | `dx_ar1_variance`, `dx_lognormal_mean` |
| (5.69), p. 295 | `E ω = ω̄e^{0.5σ²/(1−ρ²)}` | `eq_5_69` |
| (5.70)–(5.74), pp. 295–296 | model and Gauss–Hermite double sums | definitions; weights as `dx_triple_weights` |
| (5.75), p. 296 | two-state chain | `eq_5_75_stationary`, `eq_5_75_iid_iff` |
| p. 297 | `p₁ = 0` "constant probability" | `eq_5_75_p1_zero` |
| p. 297 | expected size `0.084`, `ω ≈ 0.16` | consistent with `eq_5_69`; numeric, not formalised |
| Tables 5.10–5.11 | calibration, simulated returns | numeric, not formalised |

## §5.7.6 The full model (pp. 299–304) — `DisasterExtensions`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.76)–(5.77), pp. 299–300 | disaster-probability process; probabilities in `[0, 1]` | `eq_5_77` |
| p. 300 | `E p_t = p̄e^{0.5σ_p²/(1−ρ_p²)}` | `eq_5_69` |
| (5.78a–c), p. 300 | stationary solution | as (5.39) (`eq_5_39b`, `eq_5_39de`) and `adj_steady_state` |
| p. 301 | `E_tm_{t+1}` triple sum (corrected weights) | `dx_weights_printed`, `dx_triple_weights` |
| p. 301 | `n_b = 137` for `n_s = 4`, `µ = 3` | Smolyak count, not formalised |
| p. 302 | monomial rule node count | `dx_monomial_count` |
| p. 302 | Table 5.12 vs 5.11 sizes | `dx_expected_size` |
| pp. 303–304 | riskless rates 2.5%, 5.04%; `χ = 21` | consistent; `ez_chi_values` |
| Tables 5.12–5.13 | calibration, simulated returns | numeric, not formalised |

## Problems (pp. 305–310) — `Problems`

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 5.1 | per-node recursion | `problem_5_1_recursion` |
| Problem 5.1 | residual `RE_ij` | `problem_5_1_residual_iff` |
| Problem 5.1 | spline solution | computational, not formalised |
| Problem 5.2.1 | envelope recursion for `ψ` | `problem_5_2_1` |
| Problem 5.2.2 | bargained wage | `problem_5_2_2`, `problem_5_2_2_printed` |
| Problem 5.2.3 | calibration `b̃`, `C` unchanged | `problem_5_2_3` |
| Problems 5.2.4–5.2.8 | Galerkin solution, comparisons | computational, not formalised |
| Problem 5.3.1 | first-order conditions (utilisation) | `problem_5_3_foc` |
| Problem 5.3.2 | scaled system | routine, not formalised beyond `problem_5_3_foc` |
| Problem 5.3.3 | steady state at Finn's values | computational, not formalised |
| Problem 5.3.4 | solve for `u` given hours | `problem_5_3_unique`, `problem_5_3_finn`; the claim of the Problem `problem_5_3_price` |
| Problems 5.3.5–5.3.6 | Smolyak solution, impulse responses | computational, not formalised |
| Problem 5.4.1 | first-order conditions | not formalised (derivation exercise) |
| Problem 5.4.2 | `M' = βΛ'/Λ` | `problem_5_4_2` |
| Problem 5.4.3 | scaled system | `problem_5_4_3_lambda`, `problem_5_4_3_wage`, `problem_5_4_3_wage_printed`, `problem_5_4_3_bracket` |
| Problem 5.4.4 | stationary solution | `problem_5_4_4`, `problem_5_4_phi_printed`; `Z`, `B`, `θ` for `λ = 1` and Frisch 0.2: computational |
| Problem 5.4.5 | Smolyak solution | computational, not formalised |
| Problem 5.4.6 | `R^f` and the return on equity | `eq_5_45`, `eq_5_67` with `d = 0`, `problem_5_4_3_bracket` |
| Problem 5.4.7 | simulation | computational, not formalised |

## Beyond the text

Proved here although the book makes no such claim: uniqueness of the calibrated `τ`
(`sm_tau_existsUnique`); at most one root of the hours equation for `η ≥ 1`
(`rbc_hours_at_most_one`); uniqueness of the utilisation rate and its fall with the oil price
(`problem_5_3_unique`, `problem_5_3_price`); `EER = (1 − R)^{−1/η} − 1` (`dg_eer_residual`).
Listed as beyond the text and deferred: completeness of the Chebyshev polynomials in `L²_w` and
convergence of `ĥ` as `K → ∞` (p. 239); the Smolyak node counts (13, 29, 137) and general
Smolyak exactness (deferred in Chapter 13).
