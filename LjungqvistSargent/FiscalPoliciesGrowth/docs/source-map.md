# Source map: Ljungqvist and Sargent, Chapter 11 (Fiscal Policies in a Growth Model)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 11, printed pp. 391–470. All Lean names are in the namespace
`LS.FiscalPoliciesGrowth`, except `concave_tangent` (`DPExtensions.EulerTransversality`) and
AKMM's `lrRatio`, `eq_15_11`, `lr_ratio_strictAntiOn` (`AKMM.FiscalPolicy`), which are imported.
Departures and printed errors are in [corrections](corrections.md). This map covers the chapter
text and the exercises.

Conventions. Prices `q : ℕ → ℝ` are time-0 prices. `eqCons f δ k_t g_t k_{t+1}` is consumption
from feasibility (11.6.1), `eqGrossCap f' δ τ_k k = (1 − τ_k)(f'(k) − δ) + 1`, `eqRbar` is `R̄`
(11.6.8e) and `eqH` is `H` of (11.6.4). `LaSolves φ₀ φ₁ φ₂ b k` is (11.10.2), `LaWL2 β k` is
`∑βᵗk_t² < ∞`, and `l1, l2` stand for `λ₁, λ₂`.

## §11.1–§11.2 Introduction and economy

| Source | Claim | Lean |
|---|---|---|
| §11.1, pp. 391–392 | Introduction | not formalised (narrative) |
| (11.2.1), p. 392 | Preferences | used in `HHOptimal` (with `U = u(c)`) |
| (11.2.2a)–(11.2.2b), (11.2.3), pp. 392–393 | Technology; eliminating `x_t` | `eq_11_2_3` |
| (11.2.4), p. 393 | Household budget | `eq_11_5_1` (finite-horizon form) |
| (11.2.5), p. 393 | Government budget | `eq_11_4_1_deficit` (as (11.4.1)) |
| p. 392, footnotes 1–4 | References | not formalised (citations) |

## §11.3 The term structure of interest rates

| Source | Claim | Lean |
|---|---|---|
| p. 394 | `q_t = q₀m_{0,1}⋯m_{t−1,t}` | `tsDiscount`, `ts_prod_discount` |
| (11.3.1), p. 394 | `m = R⁻¹ = 1/(1 + r) ≈ exp(−r)` | `tsGross`, `ts_discount_eq_inv_gross`, `eq_11_3_1_approx`, `eq_11_3_1_approx_strict` |
| p. 394 | `q_{t+1} = q_t exp(−r_{t,t+1})` | `tsRate`, `ts_step`, `ts_sum_rates` |
| (11.3.2), p. 394 | `q_t = q₀ exp(−t r_{0,t})` | `tsLongRate`, `eq_11_3_2` |
| (11.3.3), p. 394 | `s`-period rate | `eq_11_3_3` |
| p. 395 | One-period holding returns equal across maturities | `ts_holding_return`, `ts_holding_return_zero` |
| p. 395 | Yield curve | `tsLongRate` |

## §11.4 Sequential government budget constraint

| Source | Claim | Lean |
|---|---|---|
| (11.4.1), p. 396 | Deficit at 0 = PV of future surpluses; `B₀` | `govDebt`, `gdValue`, `eq_11_4_1_deficit` |
| p. 396 | `B₀R_{0,1} = T₁ − g₁ + B₁` | `gd_value_step`, `eq_11_4_2` |
| (11.4.2)–(11.4.3), p. 396 | Period budget, `B_t = ∑ (q_s/q_t)(T_s − g_s)` | `eq_11_4_2`, `govDebt` |
| p. 396, footnote 5 | (11.4.2) at `t = 0` with `B_{−1} = 0` | `footnote_5` |
| (11.4.4), p. 397 | `B_t − B_{t−1} = g_t − T_t + r_{t−1,t}B_{t−1}` | `eq_11_4_4` |
| p. 397 | Finite-horizon representation | `gd_finite_horizon`, `gd_qB_tail` |
| p. 397 | No-Ponzi `lim q_T B_{T+1} = 0` | `gd_no_ponzi`, `gd_no_ponzi_shift` (correction 8) |
| (11.4.5)–(11.4.6), p. 398 | Maturity structure; value of payment streams | `gdValue` |
| p. 398, item 1 | One-period debt | `gdOnePeriod`, `gd_one_period_value` |
| p. 398, item 2 | Consols | `gdConsol`, `gd_consol_value` |
| p. 399 | Net returns `r_{t,t+1}B_t` independent of maturity | `gd_holding_return`, `gd_net_return_independent` |
| p. 398, footnote 6 | Literature | not formalised (citations) |

## §11.5 Competitive equilibria with distorting taxes

| Source | Claim | Lean |
|---|---|---|
| Definition, p. 399 | Competitive equilibrium with distorting taxes | components proved separately (correction 9) |
| (11.5.1), p. 399 | Budget with capital terms collected | `hhGross`, `eq_11_5_1_capital`, `eq_11_5_1`, `hhCapitalWealth` |
| (11.5.2), p. 400 | No-arbitrage from bounded wealth | `eq_11_5_2` |
| p. 402 | Indifference to capital holdings under (11.5.2) | `hh_capital_indifferent` |
| (11.5.3), p. 401 | Terminal condition | `eq_11_5_3` |
| (11.5.4), p. 401 | User cost of capital | `eq_11_5_4`, `eq_11_5_4_rate` |
| (11.5.5a), p. 402 | `βᵗU_{1t} = µq_t(1 + τ_{ct})` | `HHOptimal`, `eq_11_5_5a`, `hh_foc_sufficient`, `hh_log_instance` |
| (11.5.5b), p. 402 | Labour condition | `eq_11_5_5b_interior`, `eq_11_5_5b_corner`, `eq_11_5_5b` |
| (11.5.6a)–(11.5.6b), p. 402 | `µq_t = βᵗu'(c_t)/(1 + τ_{ct})` | `eq_11_5_6b` |
| p. 403 | Euler's theorem; firm value | `FirmHomogeneous`, `firm_euler`, `firm_value` |
| (11.5.7), p. 403 | `η = F_k`, `w = F_n`; zero profit | `eq_11_5_7`, `firm_zero_profit` |
| footnotes 7–8 | Cross-references | not formalised |

## §11.6 Computing equilibria

| Source | Claim | Lean |
|---|---|---|
| (11.6.1), p. 404 | Feasibility | `eqCons` |
| p. 404 | `F_k(k, 1) = f'(k)`, `F_n(k, 1) = f(k) − f'(k)k` | `firm_intensive` |
| (11.6.2), p. 404 | Euler difference equation | `eqH`, `eq_11_6_2` |
| (11.6.3), p. 404 | Euler in `R̄` form | `eq_11_6_3`, `eq_11_6_3_converse` |
| (11.6.4)–(11.6.5), p. 405 | `H(…) = 0`, eventually constant policy | `eqH` |
| (11.6.6)–(11.6.7), p. 405 | Steady state; `δ + ρ/(1 − τ_k) = f'(k)` | `eq_11_6_6_iff`, `eq_11_6_7`, `eq_ss_unique` |
| p. 405 | Constant `τ_c` (and `g`) do not affect `k̄` | `eq_ss_indep_g_tauc` |
| p. 405 | Augmented golden rule; planner | `eq_golden_rule`; convergence not formalised (correction 11) |
| p. 405 (with §11.9) | Cobb–Douglas steady state | `eq_cd_steady_state`, `eq_cd_steady_unique`, `eq_cd_steady_antitone` |
| §11.6.3, p. 406 | Shooting algorithm | not formalised (numerical algorithm) |
| (11.6.8a)–(11.6.8d), p. 407 | Recovering quantities and prices | `eqCons`, `eq_11_5_6b`, `eq_11_5_7`, `firm_intensive` |
| (11.6.8e), p. 407 | `R̄_{t+1}` | `eqRbar`, `eq_11_6_8e` |
| (11.6.8f), p. 407 | `R_{t,t+1}⁻¹` | `eq_11_6_8f` |
| (11.6.8g), p. 407 | `r_{t,t+1} = (1 − τ_k)(f' − δ)` | `eq_11_6_8g` |
| (11.6.8h), p. 407 | `u'(c_t) = βu'(c_{t+1})R̄_{t+1}` | `eq_11_6_8h`, `eq_11_6_8h_inv` |
| (11.6.9), p. 407 | CRRA log consumption growth | `eq_11_6_9` (correction 10) |
| (11.6.10), p. 408 | Steady state `R̄ = 1 + ρ` | `eq_11_6_10` |
| §11.6.6–§11.6.7, pp. 408–409 | Lump-sum residual; iterating on taxes | not formalised (algorithm) |

## §11.7 Back-solving

| Source | Claim | Lean |
|---|---|---|
| §11.7, p. 409 | Sims's back-solving steps | not formalised (algorithm) |

## §11.8 Effects of taxes

| Source | Claim | Lean |
|---|---|---|
| p. 410, item 1 | Lump-sum taxes: planner allocation | `doctrine_1_euler`, `doctrine_1_planner_bound`, `doctrine_1_planner_optimal` |
| p. 410, item 1 | Timing of lump-sum taxes irrelevant | `doctrine_1_timing` |
| p. 410, item 2 | Constant `τ_c`, `τ_n` not distorting (inelastic labour) | `doctrine_2_const_tauc`, `doctrine_2_tau_n` |
| p. 410, item 3 | Variations in `τ_c` distort | `doctrine_3_rise_lowers`, `doctrine_3_as_capital_tax` |
| p. 410, item 4 | Capital taxation distorts | `doctrine_4_rate`, `doctrine_4_steady_lower`, `eq_cd_steady_antitone` |

## §11.9 Transition experiments

| Source | Claim | Lean |
|---|---|---|
| Figures 11.9.1–11.9.6, pp. 411–418 | Numerical experiments and their narratives | not formalised (numerical) |
| p. 413 | Steady-state `k` unaffected by `g` | `eq_ss_indep_g_tauc` |
| p. 416 | `q_t = βᵗc_t^{−γ}`, `r_{t,t+1} = −log(β(c_{t+1}/c_t)^{−γ})` | `ts_crra_rate` |
| p. 416 | Flat term structure at the steady state | `ts_flat_yield_curve` |
| p. 416 | Foreseen rise in `τ_c` acts like `τ_k` | `doctrine_3_rise_lowers`, `doctrine_3_as_capital_tax` |

## §11.10 Linear approximation

| Source | Claim | Lean |
|---|---|---|
| (11.10.1)–(11.10.3), p. 419 | Taylor coefficients `φ₀, φ₁, φ₂` | `lin_phi0`, `lin_phi1`, `lin_phi2`; `LaSolves` |
| (11.10.4), p. 419 | Factorisation; `φ₂ = λ₁λ₂φ₀` | `eq_11_10_4`, `eq_11_10_4_coeffs` |
| (11.10.5), p. 419 | `φ(L) = φ₂(L − 1/λ₁)(L − 1/λ₂)`; zeros `1/λᵢ` | `eq_11_10_5`, `la_roots` |
| p. 420, footnote 19 | `(1 − λ₁L) = −λ₁L(1 − λ₁⁻¹L⁻¹)` | `footnote_19` |
| (11.10.6)–(11.10.7), p. 420 | Forward inversion | `laFwd`, `la_fwd_step`, `la_fwd_summable`, `la_fwd_bound` |
| (11.10.8), p. 420 | Feedback/feedforward solution | `laPath`, `laSolution`, `la_coeff`, `eq_11_10_8` |
| (11.10.8), uniqueness (beyond the text) | Unique `ℓ²(β)` solution by forward inversion | `la_unique`, `la_split_exists_unique` |
| — | `ℓ²(β)` toolkit | `la_l2_bounded`, `la_step_estimate`, `la_choose_m`, `la_backward_l2`, `la_forward_l2`, `la_wl2_iff_scaled`, `la_backward_wl2`, `la_geom_wl2_zero`, `la_wl2_sub`, `la_wl2_add`, `la_wl2_smul`, `la_wl2_shift`, `la_wl2_const`, `la_wl2_sum`, `laPath_zero`, `laPath_succ` |
| §11.10.1, p. 421 | `λ₁λ₂ = 1/β` for planning problems | `lin_phi_ratio`, `lin_lambda_prod`, `lin_lambda_prod_planner` |
| §11.10.1, p. 421 | One root on each side of `β^{−1/2}`; `λ₁⁻¹ = βλ₂` | `la_planner_split`, `la_planner_inv` |
| p. 421 and footnote 24 | `∑βᵗk_t² < ∞` for all `z` with `∑βᵗz_t·z_t < ∞` | `la_forcing_wl2`, `la_solution_wl2`, `la_p421_claim` |
| §11.10.2, p. 422 | Without a planner, `λ₁λ₂ ≠ 1/β` | `lin_lambda_prod_distorted` |
| §11.10.2, p. 422 | Both roots above `β^{−1/2}`: no equilibrium | `la_both_large_unique`, `la_both_large_none`, `la_both_large_printed_false` (correction 4) |
| §11.10.2, p. 422 | Both roots below: continuum | `la_both_small` |
| §11.10.2, p. 422 | Split roots: unique | `la_split_exists_unique` |
| (11.10.9), p. 422 | Once-and-for-all jump | `hallStep`, `hall_summable` |
| (11.10.10)–(11.10.11), p. 422 | `v_t`, `h_t` | `eq_11_10_10`, `eq_11_10_11` |
| p. 423 | Hall's formulas for `k_{t+1}` | `hallForcing`, `hall_fwd_forcing`, `hall_k_before`, `hall_k_after` |
| (11.10.12)–(11.10.13c), p. 423 | State-space feedforward | `hall_dot_summable`, `hall_dot_tsum`, `hall_mulVec_summable`, `hall_mulVec_tsum`, `eq_11_10_13_fixed`, `eq_11_10_13a`, `eq_11_10_13b`, `eq_11_10_13c` |
| (11.10.14), p. 424 | Jump matrix | `hallJumpMat`, `hall_jump_path`, `eq_11_10_14`, `eq_11_10_14_printed_off_by_one`, `eq_11_10_14_corrected` (correction 3) |
| (11.10.15), p. 424 | Pulse matrix | `hallPulseMat`, `hall_pulse_path`, `eq_11_10_15` |
| (11.10.16), p. 424 | `λ₂(γ)` | `lam2`, `lamSum`, `lam1`, `lin_crra_sum`, `lam2_den_pos`, `lam2_pos`, `lam2_root`, `lam_sum_prod`, `eq_11_10_16`, `lam2Printed`, `eq_11_10_16_printed_false` (correction 1) |
| pp. 424–425 | `λ₂ = 0` at `γ = 0`; increasing; `λ₂ < 1`; split | `lam2_tendsto_zero`, `lam2_inv_eq`, `lam2_strictMonoOn`, `lam2_tendsto_one`, `lam2_lt_one`, `lam2_split`; concavity not formalised (correction 14) |
| Figure 11.10.1, p. 425 | Plot of `λ₂(γ)` | not formalised (figure) |
| §11.10.7, p. 426 | Euler-equation errors | not formalised (numerical diagnostic) |
| footnotes 14–18, 20–23, 25 | References, Matlab | not formalised |

## §11.11 Growth

| Source | Claim | Lean |
|---|---|---|
| (11.11.1)–(11.11.3), p. 426 | Labour-augmenting technology, intensive form | `eq_11_11_3`, `firm_intensive_form` |
| (11.11.4), p. 426 | Detrended feasibility | `eq_11_11_4` |
| (11.11.5)–(11.11.6), p. 427 | CRRA Euler with growth | `eq_11_11_6` |
| (11.11.7), p. 427 | Steady-state Euler | `eq_11_11_7` |
| (11.11.8), p. 427 | Steady-state `f'(k)` | `eq_11_11_8` |
| (11.11.9), p. 427 | `R̄ = (1 + ρ)µ^γ`; rises with `µ` | `eq_11_11_9`, `growth_Rbar_strictMono` |
| p. 428 | Higher `µ` lowers steady-state `k` | `growth_k_strictAnti` |
| Figures 11.11.1–11.11.2, pp. 428–429 | Experiments | not formalised (numerical) |

## §11.12 Elastic labour supply

| Source | Claim | Lean |
|---|---|---|
| (11.12.1), p. 430 | Intertemporal Euler | `eq_11_12_1` |
| (11.12.2), p. 430 | Labour–leisure condition | `eq_11_12_2` |
| (11.12.3)–(11.12.4), p. 430 | Linearisation reduces to (11.10.2) form | `elastic_reduce` |
| (11.12.5)–(11.12.7), p. 431 | Steady state | `eq_11_12_5` |
| p. 431 | `F(k, n) = nf(k̃)`, `F_k = f'(k̃)` | `firm_intensive_form`, `firm_partial_k`, `firm_partial_n` |
| (11.12.8), p. 431 | `(c + g)/n = f(k̃) − δk̃` | `eq_11_12_8` |
| (11.12.9), p. 431 | `δ + ρ/(1 − τ_k) = f'(k̃)`; independent of `τ_c, τ_n` | `eq_11_12_9`, `elastic_ratio_unique` |
| p. 431 | Wedges `τ̌_c`, `τ̌_k` | `elastic_wedges` |
| (11.12.10)–(11.12.11), p. 432 | Hansen–Rogerson preferences | `eq_11_12_11` |
| (11.12.12)–(11.12.14), p. 432 | Recursive steady state | `hrCons`, `hrHours`, `hr_solution`, `hr_solution_unique` |
| pp. 432–433 | `g` grows the economy | `hr_g_grows` |
| p. 433 | `τ_n` shrinks the economy | `hr_tau_n_shrinks` |
| (11.12.15a)–(11.12.15d), p. 435 | Dynamic system | `eq_11_12_15a`, `eq_11_12_15c`; (11.12.15b) is `eqRbar` with `F_k = f'(k/n)` (`firm_partial_k`); (11.12.15d) is feasibility |
| Figures 11.12.1–11.12.3, pp. 433–435; Prescott, Mertens–Ravn | Experiments and interpretation | not formalised (numerical, narrative) |

## §11.13 A two-country model

| Source | Claim | Lean |
|---|---|---|
| (11.13.1), p. 437 | World feasibility from (11.13.6)–(11.13.7) | `eq_11_13_1` |
| (11.13.2), p. 437 | Budget constraint | used through its no-arbitrage conditions |
| p. 437 | Date-0 no-arbitrage | `tc_date0_iff` |
| (11.13.3)–(11.13.4), pp. 437–438 | After-tax rental equalisation | `eq_11_13_4` |
| (11.13.5), p. 438 | Bond returns | `eq_11_13_5` |
| p. 438 | Portfolio indeterminacy | `tc_portfolio_indet` |
| (11.13.6)–(11.13.7), p. 438 | Debt dynamics | `eq_11_13_1`, `eq_11_13_15`, `tc_foreign_cons` |
| (11.13.8), p. 438 | Firms | `eq_11_5_7`, `firm_intensive` |
| (11.13.9)–(11.13.11), pp. 438–439 | National Euler equations; redundancy | `eq_11_13_10`, `eq_11_13_11`, `tc_euler_redundant`, `eq_11_13_10_printed_false` (correction 2) |
| (11.13.12)–(11.13.13), p. 439 | Steady-state capital | `eq_11_13_12` |
| (11.13.14)–(11.13.15), p. 439 | Steady-state consumption | `eq_11_13_14`, `eq_11_13_15`, `tc_foreign_cons` |
| p. 443 | `c − c* = −2ρB^f` for identical countries | `tc_cons_gap` |
| (11.13.16)–(11.13.17), p. 440 | Initial reallocation | `tc_initial_equal` |
| (11.13.18), p. 440 | Price of capital | `eq_11_13_18` |
| (11.13.19), p. 440 | `B^f₀ = p_{k0}(k₀ − ǩ₀)` | `eq_11_13_19` |
| §11.13.4, p. 440 | Shooting algorithm | not formalised (numerical algorithm) |
| §11.13.5, Figures 11.13.1–11.13.3, footnote 28 | Experiments, welfare | not formalised (numerical); figure reference (correction 5) |

## §11.14 Concluding remarks and Appendix 11.A

| Source | Claim | Lean |
|---|---|---|
| §11.14, pp. 447–448 | Literature | not formalised (narrative) |
| 11.A step 1, p. 448 | Same steady state | `loglin_steady` |
| (11.A.1), p. 448 | Log-linear Taylor coefficients `H_{k̃} = H_k k̄` | `eq_11_A_1` |
| (11.A.2)–(11.A.3), pp. 448–449 | Same roots; solve as before | `eq_11_A_3`, `loglin_solves_iff` |
| 11.A step 4, p. 449 | Exponentiate; Euler errors | not formalised (computation) |

## Beyond the text (proposal decision 5)

| Item | Status |
|---|---|
| Forward-inversion uniqueness of the linearised solution in weighted `ℓ²` | `la_unique`, `la_split_exists_unique`, `la_both_large_unique` |
| Existence of equilibrium with distorting taxes | beyond the text, deferred |

## Exercises (pp. 449–470)

Shared tools: `exCdSteady`, `ex_cd_steady`, `ex_cd_steady_unique` (Cobb–Douglas steady state),
`ex_cons_steady`, `ex_net_strictMonoOn`, `ex_cd_marginal_strictAntiOn`, `ex_cd_hasDerivAt`,
`ex_lin_weight`, `ex_lin_pv`.

| Source | Claim | Lean |
|---|---|---|
| Exercise 11.1a, p. 450 | Define a competitive equilibrium | components as in §11.5–§11.6 (`eq_11_6_2`, `eq_11_6_3_converse`); not one structure (correction 9) |
| Exercise 11.1b, p. 450 | Steady state with lump-sum taxes | `exercise_11_1_b` |
| Exercise 11.1c, p. 450 | Timing of lump-sum taxes irrelevant | `exercise_11_1_c` |
| Exercise 11.1d, p. 450 | Constant `τ_c`: tax rate, new steady state, transition | `exercise_11_1_d_tax`, `exercise_11_1_d_steady` (no transition) |
| Exercise 11.1e, p. 451 | Delayed `τ_c`: steady state, transition | `exercise_11_1_e_steady`, `exercise_11_1_e_transition`, `exercise_11_1_e_return`; path shape not formalised (numerical) |
| Exercise 11.1f, p. 451 | Policy d is better | `exercise_11_1_f` (weakly; strictness not formalised) |
| Exercise 11.2a, p. 452 | Define a competitive equilibrium | as in Exercise 11.1a |
| Exercise 11.2b, p. 452 | Steady state with `τ_k` | `exercise_11_2_b` |
| Exercise 11.2c, p. 452 | Repeal `τ_k`: `k`, `c` up, `R̄` unchanged | `exercise_11_2_c_capital`, `exercise_11_2_c_cons`, `exercise_11_2_c_return` |
| Exercise 11.2d, p. 452 | Steady-state utility comparison misleading | `exercise_11_2_d_value`, `exercise_11_2_d_infeasible` |
| Exercise 11.3a, p. 453 | Planner's Lagrangian, steady state, effect of `ψ` | `exPsiCons`, `exercise_11_3_a_foc`, `exercise_11_3_a_steady`, `exercise_11_3_a_capital`, `exercise_11_3_a_cons`, `exercise_11_3_a_invest_cd` (`x` for Cobb–Douglas) |
| Exercise 11.3b, p. 453 | Recursive formulation: the state | `exPsi`, `exercise_11_3_b` (the Bellman equation itself not formalised) |
| Exercise 11.3c–d, pp. 453–454 | Decentralisation; prices vs planner | `exercise_11_3_d` |
| Exercise 11.3e, p. 454 | Evolution from the old steady state | `exercise_11_3_e`; anticipation before `t = 4` not formalised (qualitative) |
| Exercise 11.4a, p. 455 | Define a competitive equilibrium | as in Exercise 11.1a |
| Exercise 11.4b, p. 455 | Initial steady state | `exercise_11_4_b` |
| Exercise 11.4c, p. 455 | Levy at `T = 0`: steady state, levy rate, paths | `exercise_11_4_c_path`, `exercise_11_4_c_levy` |
| Exercise 11.4d, p. 455 | Foreseen levy at `T = 10` | `exercise_11_4_d_distorts`; steady state `exercise_11_4_b`; path shapes not formalised (numerical) |
| Exercise 11.4e, p. 455 | Arrow securities, debt path | not formalised (description of an algorithm; budget identities are `eq_11_4_2`, `gd_finite_horizon`) |
| Exercise 11.5a, p. 456 | Steady state | `exercise_11_4_b` (with `A = z`) |
| Exercise 11.5b, p. 456 | `k̄ < k̃`, `c̄ < c̃` | `exercise_11_5_b_capital`, `exercise_11_5_b_cons` |
| Exercise 11.5c, p. 456 | Jump `g = c̄/2` | `exercise_11_5_c`; optimality `exercise_11_1_f` |
| Exercise 11.6a, p. 457 | Closed-economy steady state | `exercise_11_4_b` |
| Exercise 11.6b, p. 457 | Paths from `k₀ < k̄` | `exercise_11_6_b_cons`, `exercise_11_6_d`; monotone convergence not formalised (correction 11) |
| Exercise 11.6c, p. 457 | Steady-state `R̄` | `exercise_11_6_c` |
| Exercise 11.6d, p. 457 | `R̄ > 1 + ρ` below `k̄` | `exercise_11_6_d`, `ex_cd_marginal_strictAntiOn` |
| Exercise 11.6, Part II, pp. 457–458 | Small open economy, welfare | `exercise_11_6_open_capital`, `exercise_11_6_open_cons`, `exercise_11_6_open_plan`, `exercise_11_6_welfare` |
| Exercise 11.7a, p. 459 | Steady state, `c`, `R̄` | `exercise_11_7_a` |
| Exercise 11.7b, p. 459 | Unforeseen rise in `τ_k` | `exercise_11_7_b_steady`, `exercise_11_7_b_return`, `exercise_11_7_b_cons` |
| Exercise 11.7c, p. 459 | Dependence on `γ` | `exercise_11_7_c` (linear approximation, via `lam2_strictMonoOn`) |
| Exercise 11.7d, p. 459 | Foreseen rise at `t = 10` | `exercise_11_7_b_steady`, `exercise_11_7_d_anticipation`; path shapes not formalised (numerical) |
| Exercise 11.8a–d, p. 460 | Closed economy with `k₀ > k̄` | `exercise_11_4_b`, `exercise_11_6_c`, `exercise_11_8_d`, `exercise_11_7_b_cons` (correction 15) |
| Exercise 11.8e, pp. 460–461 | Sell everything, live on interest | `exercise_11_8_e_budget`, `exercise_11_8_e_plan`, `exercise_11_8_e_optimal` |
| Exercise 11.8f, p. 461 | Compare with no trade | `exercise_11_8_g_beats_shutdown` (keeping `k̄` beats shutting down); comparison with autarky not formalised |
| Exercise 11.8g, p. 461 | Optimal partial sell-off; hint | `exercise_11_8_g_plan`, `exercise_11_8_g_kbar`, `exercise_11_8_g_beats_shutdown`, `exercise_11_8_g_hint` (correction 16) |
| Exercise 11.9a, p. 461 | `βR < 1` | `exercise_11_9_a_bound`, `exercise_11_9_a_attain`, `exercise_11_9_a_unique` |
| Exercise 11.9b, p. 461 | `βR > 1` | `exercise_11_9_b_bound`, `exercise_11_9_b_attain`, `exercise_11_9_b_unique` |
| Exercise 11.9c, p. 461 | `βR = 1` | `exercise_11_9_c` |
| Exercise 11.10a, p. 462 | Steady-state `q_t` and yields | `exercise_11_10_a` (correction 17) |
| Exercise 11.10b–c, pp. 462–463 | Plots | not formalised (plots; flat curve by `exercise_11_10_a`) |
| Exercise 11.10d, p. 463 | Rates after a rise in `τ_k` | `exercise_11_10_d_rate`, `exercise_11_10_d_long` with `exercise_11_7_b_cons`; plots not formalised |
| Exercise 11.11, p. 463 | Read Figure 11.1 | not formalised (figure reading, narrative) |
| Exercise 11.12, pp. 463–464 | Read Figure 11.2 | not formalised (figure reading, narrative) |
| Exercise 11.13a, p. 464 | Solve the linear-utility planning problem | `exMrap`, `exercise_11_13_a`, `exercise_11_13_value`, `exercise_11_13_mrap_feasible`, `exercise_11_13_h_le`, `exercise_11_13_optimal` |
| Exercise 11.13b, p. 464 | `k₀ > k̄` | `exercise_11_13_b` |
| Exercise 11.13c, p. 464 | `k₀ < k̄` | `exercise_11_13_c` |
| Exercise 11.13d, pp. 464–465 | Saving rate as a function of `k` | `exercise_11_13_d_one`, `exercise_11_13_d_decreasing` |
| Exercise 11.14a, p. 465 | Define a competitive equilibrium | as in Exercise 11.1a |
| Exercise 11.14b, p. 465 | `k̄` and the saving rate | `exercise_11_4_b`, `exercise_11_14_b` |
| Exercise 11.14c, p. 465 | Paths from `k₀ = k̄/2` | `exercise_11_6_d`, `exercise_11_6_b_cons`; graphs not formalised |
| Exercise 11.14d, pp. 465–466 | Lump-sum `ḡ`: what differs | `exercise_11_14_d_steady`, `exercise_11_14_d_paths_differ` |
| Exercise 11.14e, p. 466 | Equilibrium with `τ̄_k` only | not formalised (algorithm); steady state `eq_11_6_7` |
| Exercise 11.15, p. 466 | Read Figure 11.3 | not formalised (figure reading, narrative) |
| Exercise 11.16, p. 467 | High versus low `γ` (Figures 11.4–11.5) | `exercise_11_7_c`, `lam2_strictMonoOn`; reading the figures not formalised |
| Exercise 11.17, p. 468 | Anticipated versus unanticipated `g` | `exercise_11_17_unanticipated`, `exercise_11_17_anticipated`; reading Figure 11.6 not formalised |
| Exercise 11.18a, p. 469 | First-order conditions | `exercise_11_18_a` |
| Exercise 11.18b–c, p. 469 | Optimal steady state | `exercise_11_18_c` |
| Exercise 11.18d, p. 469 | Algorithm | not formalised (algorithm) |
| Exercise 11.18, p. 469 | `lim_{c↓0} u'(c) = 0` | `exercise_11_18_inada`, `exercise_11_18_printed_false` (correction 18) |
| Exercise 11.19, pp. 469–470 | Invisible hand I | not formalised (narrative) |
| Exercise 11.20, p. 470 | Invisible hand II | not formalised (narrative) |
| Figures 11.1–11.6, pp. 463–469 | Exercise figures | not formalised (figures) |
