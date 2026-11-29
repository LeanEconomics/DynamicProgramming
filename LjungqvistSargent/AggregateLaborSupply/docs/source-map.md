# Source map: Ljungqvist and Sargent, Chapter 31

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 31, "Foundations of Aggregate Labor Supply", printed pp. 1315-1368. All Lean
names are in the namespace `LS.AggregateLaborSupply`. Departures and corrections are in
[corrections](corrections.md). The chapter has no end-of-chapter exercises; its four "the reader
can verify" items are marked **(reader)**.

## Tools (no book numbering)

| Source | Claim | Lean |
| --- | --- | --- |
| §31.2-31.7 | Log tangent line, maximising `K log(a + bR) − BR`, corners, first-order conditions | `basic_log_le_tangent`, `basic_log_lt_tangent`, `logAffine`, `basic_logAffine_tangent`, `basic_logAffine_max`, `basic_logAffine_strict`, `basic_logAffine_left_corner`, `basic_logAffine_right_corner`, `basic_logAffine_hasDerivAt`, `basic_logAffine_foc`, `basic_deriv_nonpos_of_right_max`, `basic_deriv_nonneg_of_left_max` |
| §31.4.3, §31.6.3 | Maximising `log(ATᵏ + x) − BT`, `k > 1` (convex income): critical point optimal iff it beats `T = 0` | `plG`, `plD`, `plTm`, `pl_mul_D`, `pl_D_pos`, `pl_deriv`, `pl_D_deriv`, `pl_Tm_pow`, `pl_Tm_pos`, `pl_D_deriv_eq`, `pl_D_mono`, `pl_D_strictAnti`, `pl_G_continuousOn`, `pl_G_mono_of`, `pl_G_anti_of`, `pl_G_strictAnti_of`, `pl_foc_iff`, `pl_global_max`, `pl_branch`, `pl_iff`, `pl_value` |

## §31.1 Introduction (pp. 1315-1317)

| Source | Claim | Lean |
| --- | --- | --- |
| §31.1, fn 1-2 | Overview, history | not formalised (narrative) |

## §31.2 Equivalent allocations (pp. 1317-1321)

| Source | Claim | Lean |
| --- | --- | --- |
| (31.2.1)-(31.2.2) | Preferences, budget `ȧ = ra + wn − c`, `a₀ = 0`, `a₁ ≥ 0` | hypotheses of `eq_31_2_9`, `eq_31_2_6` |
| (31.2.3)-(31.2.5) | Hamiltonian, costate, FOCs | not formalised as stated: replaced by the Jensen/supergradient route (`ct_agent_bound`, `ct_constant_consumption`); see corrections 8 |
| p. 1318 | `r = ρ` ⇒ consumption constant | `ct_agent_bound`, `ct_constant_consumption`, `ct_supergrad` |
| (31.2.6) | Three cases | `eq_31_2_6`, `ct_case_1`, `eq_31_2_7`, `ct_case_3`, `ct_kkt_algebra`, `ct_N_bounds`, `ct_objective_split`, `ctD`, `ct_D_pos`, `ct_D_zero`, `ct_exp_intervalIntegrable` |
| (31.2.7) | `u′(c̄) = B/w` | `eq_31_2_7` |
| (31.2.8) | `c̄ = w/B` for log | `eq_31_2_8` |
| (31.2.9) | Present-value budget from the ODE | `eq_31_2_9`, `ct_terminal_iff` |
| p. 1319 | Indifference over timing; many careers | `ct_attain`, `ct_exists_career` |
| (31.2.10)-(31.2.11) | `T = c̄/w = 1/B`, interior iff `B ≥ 1` | `eq_31_2_10`, `eq_31_2_11` |
| (31.2.12)-(31.2.13) | Lottery planner over a continuum | `eq_31_2_12` |
| (31.2.14)-(31.2.15) | Lottery objective `u(c̄) − Bψ_t` | `eq_31_2_14` (AKMM `il_lottery`), `ct_attain` |
| fn 3 | Two lottery designs | `ct_fn3_designs` |
| p. 1321 | Equivalence of allocations and expected utilities | `ct_equivalence`, `eq_31_2_12`, `eq_31_2_6` |

## §31.3 Taxation and social security (pp. 1322-1328)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1323 | No rebate: no effect | `tax_no_rebate` |
| (31.3.1)-(31.3.3) | Government budget, agent's problem | `logAffine` (objective), hypotheses of `eq_31_3_5` |
| (31.3.4) | First-order condition | `eq_31_3_4` |
| (31.3.5) | `T* = (1 − τ)/B` | `eq_31_3_5` |
| p. 1324 | Elasticity one | `tax_elasticity_one` |
| p. 1324 **(reader)** | Lottery outcome identical | `tax_lottery_equiv` |
| (31.3.6)-(31.3.7) | Social security budget, replacement rate | `ssRho`, `eq_31_3_7`, `ss_rho_pos` |
| (31.3.8) | The agent's objective | `ssArg`, `ssObj`, `ss_arg_pos`, `ssEq` |
| (31.3.9)-(31.3.10) | `T̃ ≤ R` ⇒ `T̃ = T⁺(τ)` | `eq_31_3_10`, `Tplus`, `ss_Tplus_mem` |
| (31.3.11)-(31.3.12) | `T̃ ≥ R` ⇒ `T̃ = (1 − τ − ρ)/B`; corner `T = 1` excluded | `eq_31_3_12` (equilibria are defined on `(0, 1)`) |
| (31.3.13) | The quadratic | `eq_31_3_13`, `ss_factor`, `ssDisc`, `ss_disc_eq`, `ss_disc_nonneg`, `Thigh`, `ss_one_lt_Thigh`, `ss_q_nonpos_iff` |
| (31.3.14) | Smaller root `T⁻(τ)` | `eq_31_3_14`, `Tminus`, `ss_Tminus_pos`, `ss_Tminus_lt_one` |
| fn 5 | Roots at `τ = 0`; `T⁻(0) = 1/B` | `ss_fn5` |
| p. 1326 | `T⁻` decreases to `0` as `τ → 1` | `ss_Tminus_strictAnti`, `ss_Tminus_one`, `ss_Tminus_tendsto` |
| p. 1326 | `T⁺(τ) > T⁻(τ)` | `ss_Tplus_gt_Tminus` |
| Proposition (p. 1326) | Uniqueness and the three cases | `ss_proposition`, `ss_proposition_cases`, `ssTilde`, `ss_max_of_supergrad`, `ss_eq_Tminus`, `ss_eq_Tplus`, `ss_eq_R`, `ss_eq_R_bounds` |
| Fig. 31.3.1 | Kinks at `τ = 0.16`, `0.40` (`B = 1`, `R = 0.6`) | `ss_fig_kinks`; the drawing itself not formalised |
| pp. 1327-1328 | `T̃ = T⁺` equals Prescott's (31.3.5); stronger response on `T⁻` | `Tplus` (same formula as `eq_31_3_5`), `ss_sensitivity`, `ss_sensitivity_slope` (corrections 6) |

## §31.4 Earnings-experience profiles (pp. 1328-1332)

| Source | Claim | Lean |
| --- | --- | --- |
| (31.4.1) | `w_t = Wh_t^φ` | hypotheses |
| (31.4.2) | `∫₀ᵀ Wt^φ dt = WT^{φ+1}/(φ + 1)` | `eq_31_4_2` |
| (31.4.3)-(31.4.5) | `T = (φ + 1)/B` | `eq_31_4_5`, `exp_log_income` |
| p. 1330 | Lotteries assign whole lives | `exp_whole_life` |
| (31.4.6)-(31.4.8) | `ψ = 1/B` | `eq_31_4_8` |
| p. 1330 | Lottery agents work less; `φ = 0` equivalence | `exp_lotteries_work_less`, `exp_phi_zero` |
| (31.4.9) **(reader)** | `T* = (1 − τ)(φ + 1)/B` | `eq_31_4_9_foc`, `exp_foc_Tstar`, `exp_value_gap`, `eq_31_4_9` (corrected: equilibrium iff `(1 − τ)(1 + φ) ≤ log(1/τ)`), `eq_31_4_9_counterexample`, `eq_31_4_9_instance` (corrections 3) |
| (31.4.10) **(reader)** | `ψ* = (1 − τ)/B` | `eq_31_4_10` |
| p. 1331 | Elasticity one in both | `tax_elasticity_one` |
| §31.4.4 | `ρ = r > 0`, `φ > 0`: back-loading strictly better | `exp_backload`, `exp_backload_flat`, `exp_ratio_mono`, `exp_shift`, `exp_shift_G`, `expF`, `expG`, `exp_cont_F` |

## §31.5 Intensive margin (pp. 1332-1336)

| Source | Claim | Lean |
| --- | --- | --- |
| (31.5.1)-(31.5.4) | Planner's problem reduces to `(c̄, n̄, ψ)` | `eq_31_5_3`, `im_attain`, `im_cost`, `imEff` (corrections 5) |
| (31.5.5a)-(31.5.5b) | First-order conditions | `eq_31_5_5` |
| (31.5.6) | `v′(n̄) = v(n̄)/(n̄ − n̲)` | `eq_31_5_6` |
| (31.5.7)-(31.5.10) | Time averaging is the same problem | `eq_31_5_9` |
| p. 1333 | An interior instance | `im_instance` |
| (31.5.11)-(31.5.14) | Prescott taxation, FOCs | `eq_31_5_14` |
| (31.5.15), `T* = (1 − τ)/v(n̄)` | Intensive margin unaffected; global optimum | `eq_31_5_15`, `im_prescott` |
| p. 1336 | Rogerson-Wallenius (2009) remarks | not formalised (narrative) |

## §31.6 Ben-Porath human capital (pp. 1337-1343)

| Source | Claim | Lean |
| --- | --- | --- |
| (31.6.1)-(31.6.3) | Technology and budget | `hcInc`, `hcA`, `hcMs`, `hcAp`, `hc_A_pos`, `hc_one_sub_te_pos`, `hc_Ms_pow`, `hc_Ms_pos` |
| (31.6.4a) | Investment condition | `eq_31_6_4a`, `hc_inc_max`, `hc_Ms_foc`, `hc_Ystar`, `hc_log_Ystar` |
| (31.6.4b) | Career condition | `eq_31_6_4b` |
| (31.6.5) | `T = 1/((1 − γ)B)` | `eq_31_6_5` |
| p. 1339 | `ε = 1`: investment invariant; `ε = 0`: `h` and elasticity `γ/(1 − γ)` | `hc_eps1_invariant`, `hc_h_eps0`, `hc_h_eps0_factor`, `hc_elasticity` |
| (31.6.6)-(31.6.8) | Lotteries | `eq_31_6_8` |
| pp. 1340-1341 | Lottery agents work less, invest more; same elasticity | `hc_lottery_less`, `hc_lottery_invest_more`, `hc_h_eps0` (with `T = 1`) |
| (31.6.9)-(31.6.11) | Prescott taxation; `m` condition unchanged | `hcX`, `hc_X_pos`, `eq_31_6_11`, `hc_reduce` |
| (31.6.12) | `T* = (1 − τ)/B + m^{1−γ}/w` | `eq_31_6_12`, `hcTs`, `hc_Ts_pos`, `hc_denom_pos`, `hc_denom_pos'`, `hc_foc_Tstar` |
| (31.6.13) | `T*` | `eq_31_6_13` (corrected), `eq_31_6_13_counterexample`, `eq_31_6_13_instance` (corrections 4) |
| p. 1342 | Shorter career with rebates | `hc_shorter` |
| (31.6.14) | `ε = 1` | `eq_31_6_14` |
| (31.6.15) **(reader)** | Lottery `ψ*` and `ψ* < 1/B` | `eq_31_6_15`, `hc_psi_lt`, `hcPsi`, `hcXL`, `hc_lottery_pos` |
| (31.6.16) **(reader)** | `ε = 1`: `ψ* = (1 − τ)/B` | `eq_31_6_16` |
| fn 7 | Manuelli et al., Guvenen et al. | not formalised (narrative) |

## §31.7 Earnings shocks (pp. 1343-1346)

| Source | Claim | Lean |
| --- | --- | --- |
| (31.7.1) | `R̄ = t₀ + 1/B` | definition in `eq_31_7_3`, `esRhat` |
| (31.7.2) | Assets | `eq_31_7_2`, `esA` |
| (31.7.3) | `t̄ = Bt₀/(B − 1)` | `eq_31_7_3`, `esTbar`, `es_A_pos_iff` |
| (31.7.4) | Wealth after the shock | `eq_31_7_4`, `esObj`, `es_obj_eq` |
| (31.7.5) | First-order condition, three cases | `eq_31_7_5_interior`, `eq_31_7_5_left`, `eq_31_7_5_right` |
| (31.7.6) | `R̂ = R̄ + ((ŵ − w)/ŵ)((B − 1)/B)(t̂ − t̄)` | `eq_31_7_6` |
| p. 1345 | Sign rule | `es_sign`, `es_sign_assets` |
| §31.7.1 | Interpretation | not formalised (narrative) |

## §31.8 Time averaging in a Bewley model (pp. 1347-1356)

| Source | Claim | Lean |
| --- | --- | --- |
| (31.8.1)-(31.8.4) | Incomplete-markets Bellman and Euler equation | not formalised (stochastic Bewley economy; existence of its stationary equilibrium is beyond the text, deferred) |
| p. 1347 | `F = L^αK^{1−α}` | `bewF`, `bew_F_mpl`, `bew_F_mpk` (corrections 1) |
| (31.8.5a)-(31.8.5b) | Factor prices | `bewG`, `eq_31_8_5a`, `eq_31_8_5b`, `bew_counterexample` (corrections 1) |
| p. 1348 | Invariant distribution | `bew_printed_zero`, `bew_invariant_cdf` (corrections 2) |
| p. 1349 | Market clearing | `bew_euler`, `bew_goods_market` |
| (31.8.6)-(31.8.7) | The family's problem; reservation productivity | `bew_reservation` |
| (31.8.8a)-(31.8.9) | `1 + r = 1/β = 1 − δ + α(K/L)^{α−1}` | `eq_31_8_9`, `bew_kappa`, `bewKappa` |
| (31.8.10) | `c = wz*/B` | `eq_31_8_10` |
| (31.8.11)-(31.8.12) | Steady state | `eq_31_8_12`, `bew_zstar_eq` |
| p. 1350 | Three steps; `z*` exists and is unique | `bew_kappa`, `eq_31_8_5a`, `bew_zstar_exists`, `bew_zstar_unique` |
| p. 1354 | `r < 1/β − 1` ⇒ higher `K/L` and wage (given existence) | `bew_r_lt_rho` |
| §31.8.3, Figs 31.8.1-31.8.5, (31.8.13), fn 8-9 | Simulations, calibration, perturbation | not formalised (numerical) |
| p. 1353 | Existence of the incomplete-markets stationary equilibrium | beyond the text, deferred |

## §31.9 L and S equivalence meets C and K's agents (pp. 1357-1363)

| Source | Claim | Lean |
| --- | --- | --- |
| (31.9.1) | The guessed value function | `ksV`, `ksPhi`, `ksPsi`, `ksC`, `ksRaw`, `eq_31_9_1`, `ks_V_phi`, `ks_psi_mem`, `ks_raw_eq`, `ks_raw_ge_one_iff`, `ks_raw_le_zero_iff`, `ks_poor`, `ks_mid`, `ks_rich`, `ks_C_pos`, `ks_kkt`, `ks_phi_le` |
| (31.9.2)-(31.9.3) | `a̲`, `ā` | `ksAlo`, `ksAhi`, `eq_31_9_2`, `eq_31_9_3`, `ks_fixed`, `ksAlim`, `ks_order_lim` |
| fn 10 | Constant consumption | `ks_bellman` (Jensen), `ks_path_consumption` |
| fn 11 | `a̲ < 0` iff `B > 1` | `ks_alo_neg` |
| p. 1358-1359 | Corner lifetime utilities | `ks_stay_work`, `ks_stay_leisure`, `ks_seq_attain` |
| p. 1359 | Smooth pasting `V′ = B/(βw)` | `ks_smooth_pasting` |
| p. 1360 | `V` concave and differentiable | `ks_V_concave`, `ks_supergrad`, `ks_V_hasDerivAt`, `ks_C_continuous`, `ks_V_strictMono` |
| (31.9.4) | Bellman equation | `eq_31_9_4`, `ks_bellman`, `ks_bellman_le`, `ks_bellman_eq` |
| (31.9.5)-(31.9.6), fn 12 | Working policy, `a^⋆` | `eq_31_9_5`, `ksAsHi`, `ks_fn12`, `ks_mid_work` |
| (31.9.7)-(31.9.8), fn 13 | Leisure policy, `a⋆` | `eq_31_9_7`, `ksAsLo`, `ks_fn13`, `ks_mid_leisure` |
| pp. 1361-1362 | `W(a, 1) = V(a)`, `W(a, 0) = V(a)` | `ks_work_eq`, `ks_leisure_eq`, `ks_C_eq_mid`, `ks_C_comb`, `ks_mid_psi`, `ks_star_bounds` |
| p. 1362 **(reader)** | Complete the verification: strict preferences, corners | `ks_strict_work`, `ks_strict_leisure`, `eq_31_9_4` |
| fn 14 | `a⋆ < a^⋆` iff `β > 1/2`; ordering | `ks_fn14`, `ks_order`; necessity of `β > 1/2`: `ks_beta_needed` |
| beyond the text | `V` is the value of the sequence problem (unbounded log returns) | `ks_sequence_value`, `ks_seq_upper`, `ks_seq_bound`, `ks_seq_attain`, `ks_policy_step`, `ks_path_bounds`, `ks_path_lim`, `ks_path_partial`, `ksPolN`, `ksPolA`, `ksPath`, `ksPathN`, `ksPathC` |
| (31.9.9) | Aggregate labour | `eq_31_9_9` |
| §31.9.3 | A stationary distribution of time averagers with the complete-markets `K`, `L` | beyond the text, deferred (the book argues it informally) |

## §31.10-31.11 Pillars (pp. 1364-1368)

| Source | Claim | Lean |
| --- | --- | --- |
| §31.10 | Two pillars | not formalised (narrative) |
| (31.11.1) | `v^RW`, IES `γ(1 − n)/n` | `vRW`, `eq_31_11_1` |
| (31.11.2) | `v^P`, IES `φ` | `vP`, `eq_31_11_2` |
| (31.11.3) | Full time vs part time | `pil_option_value`, `eq_31_11_3` |
| p. 1366 | `v^P`: `φ ≥ log ε_n/log ε_w`, "greater than 2.4" | `eq_31_11_3_P`, `pil_rw_bound` |
| p. 1366, fn 15 | `v^RW`: bound `0.77` at `n_f = 0.385` | `pil_rw_half` (instance `γ = 1/2`); the root `γ* ≈ 0.476` is numerical, not formalised (corrections 7) |
| (31.11.4), fn 16-17 | Fragility of the blend | `vLS`, `pil_normalise`, `pil_vP_shift_deriv`, `pil_blend_derivs`, `pilIES`, `pil_fragility`, `pil_fn16_instance` |
| Fig. 31.11.1, fn 16 values | Drawn parameterisations | not formalised (numerical) |
