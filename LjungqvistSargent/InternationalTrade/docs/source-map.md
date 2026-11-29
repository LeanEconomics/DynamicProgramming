# Source map: Ljungqvist and Sargent, Chapter 26 (Two Topics in International Trade)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 26, printed pp. 1083–1120. Lean names are relative to `LS.InternationalTrade`;
names prefixed `Miao.` are from the dependency `DynamicGames` (Miao, Chapter 21). Departures are in
[corrections](corrections.md).

## §26.1 Two dynamic contracting problems (pp. 1083–1084)

| Source | Claim | Lean |
| --- | --- | --- |
| §26.1, pp. 1083–1084 | Overview of the two models | not formalised: narrative |

## §26.2 Moral hazard and difficult enforcement (pp. 1084–1094) — `AtkesonModel`, `AtkesonContract`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 1084–1085 | Environment: finite outputs, `g > 0`, `g₀/g₁` increasing, `λ ∈ [0,1]`, `λ' > 0`, `λ'' ≤ 0`, `u` increasing concave | `AtkEnv`, instance `am_toyEnv` |
| (26.2.1), p. 1084 | Preferences `(1 − δ)E Σ δᵗu(c_t)` | the objectives `am_aobj`, `ac_bobj` (one-period form) |
| (26.2.2), p. 1085 | `g(Y, I) = λ(I)g₀ + (1 − λ(I))g₁` | `am_g`, `am_g_pos`, `am_g_sum`, `am_sum_g` |
| (26.2.3), p. 1085 | `g_I = λ'(I)(g₀ − g₁)` | `eq_26_2_3`, `am_sum_g_hasDerivAt` |
| (26.2.4), p. 1085 | Investment shifts returns up: `Σ Y(g₀ − g₁) > 0` (from the monotone likelihood ratio) | `eq_26_2_4`, `am_single_crossing` |
| §26.2.1, (26.2.5), p. 1086 | Autarky Bellman equation | `am_U`, `eq_26_2_5`; existence via the contraction `am_Phi`, `am_Phi_contracting`, `am_kstar`, `am_U_Y`, `am_aobj_cont`, `am_sSup_attained` |
| (26.2.6), p. 1086 | Autarky investment first-order condition | `eq_26_2_6`, `am_kkt_of_max`, `am_deriv_nonpos_of_right`, `am_deriv_nonneg_of_left` |
| (26.2.7), pp. 1086–1087 | Arrow prices `q = δg`; risk-free rate `δ⁻¹` | `eq_26_2_7` |
| (26.2.8), p. 1087 | Investment maximises the project's present value | `am_PV`, `am_PV_eq`, `am_PV_concave`, `am_PV_bdd`, `am_piStar`, `am_PV_le_piStar`, `am_piStar_nonneg` |
| (26.2.9), p. 1087 | First-order condition `λ'(I)Σ Y'(g₀ − g₁) ≤ δ⁻¹, = if I > 0`; sufficient | `eq_26_2_9`, `am_PV_foc_sufficient`, `am_concave_tangent` |
| p. 1087 | "This condition uniquely determines the investment level" | `am_PV_unique` (needs strict concavity), counterexample `am_PV_not_unique`, `am_lamC` (corrections 8) |
| (26.2.10)–(26.2.11), p. 1087 | Full-insurance budget and Bellman equation | `am_W`, `am_W_bellman`, `am_W_mono` |
| (26.2.12a–b), p. 1088 | First-order conditions; Benveniste–Scheinkman `W' = (1 − δ)u'`; `c' = c` | `am_W_deriv`, `eq_26_2_13` |
| (26.2.13a–b), p. 1088 | Constant `I*`, `c`, `Q' = Q`, `d(Y') = Y' − Q₀`, constant borrowing | `eq_26_2_13` |
| p. 1088 | `U(Q) ≤ V(Q) ≤ W(Q)` | `am_U_le_W`, `am_kstar_le_W`, `ac_contract` |
| §26.2.3, (26.2.14a–c), p. 1089 | The recursive contract `d(Y', Q)`, `Q' = Y' − d`, `b(Q)` | the action variables of `ac_Feas` |
| (26.2.15a–e), pp. 1089–1090 | Contract Bellman equation with feasibility, lender rationality, participation, incentive constraint | `ac_X`, `ac_bobj`, `ac_Feas`, `ac_S`, `ac_T`, `ac_U`, `ac_W`, `ac_U_mem_S`, `ac_S_le_W`, `ac_T_ge_U`, `ac_T_le_W`, `ac_T_mono` |
| p. 1090 | The optimal contract is the largest solution; iterate from a large enough initial guess | `ac_contract`, `ac_gfp`, `ac_iterate` |
| p. 1090 | "Iterating from `V⁰ = 0` will not work"; APS factorisation (Atkeson 1988, 1991) | not formalised: asserted with a citation; `ac_iterate` gives the iteration from above |
| (26.2.16), p. 1091 | Repayments increase in investment | `eq_26_2_16` |
| p. 1091, footnote 3 | The first-order approach for (26.2.15e) | `ac_first_order_approach`, `ac_bobj_hasDerivAt`, `ac_X_neg` (proved, no extra validity condition) |
| (26.2.17), p. 1092 | The Lagrangian | `ac_J` |
| (26.2.18), p. 1092 | `1 + μ₄ g_I/g = μ₅ − μ₃` | `eq_26_2_18` |
| p. 1092 | `g_I/g` negative for low `Yᵢ`, positive for high | `am_score`, `am_score_neg_iff`, `am_score_mono`, `am_score_signs` |
| p. 1093 | Negative left side ⇒ `μ₃ > 0` ⇒ `U_d(Yᵢ) = U(Yᵢ)` | `ac_mu3_pos` |
| (26.2.19)–(26.2.20), p. 1093 | `V(Q) ≥ U(Q + b)` | `eq_26_2_20` (corrected), `ac_eq_26_2_20_printed_false`, `ac_toy_u_pos` (corrections 4) |
| p. 1093 | Capital outflows under distress: `b' ≤ d(Yᵢ)` where `μ₃ > 0`; `U` increasing | `ac_capital_outflow`, `am_U_strictMono` |
| pp. 1093–1094 | Interpretation | not formalised: narrative |

## §26.3 Gradualism in trade policy (pp. 1094–1114) — `TradeModel`, `TariffGame`, `Gradualism`, `Regions`

| Source | Claim | Lean |
| --- | --- | --- |
| (26.3.1)–(26.3.3), p. 1095 | Preferences, time, technology | `tm_u`, `tm_closed_optimal` |
| (26.3.4), p. 1095 | `χ̃(γ) = γ/(1 + γ)` | `tm_chiT`, `eq_26_3_4` |
| p. 1095 | Leisure condition `2χ̃ = d(ℓ − 0.5ℓ²)/dℓ` | `tm_leisure_deriv`, `eq_26_3_5` |
| (26.3.5), p. 1096 | `L(γ) = (1 − γ)/(1 + γ)` | `tm_L`, `eq_26_3_5` |
| (26.3.6), p. 1096 | `χ(γ) = χ̃(1 − L) = 2γ²/(1 + γ)²` | `tm_chi`, `eq_26_3_6`, `tm_closed_time` |
| p. 1096 | Autarky allocations of `L` and `S` | `tm_autarky_L`, `tm_closed_time`, `tm_uS_autarky` |
| §26.3.2, p. 1097 | Free trade: `n₁ᴸ = (N − 1)/(2N)`, allocations; `L` gains nothing, `S` gains | `tm_freeTrade_n1L`, `tm_freeTrade_clearing`, `tm_freeTrade_L_same`, `tm_uS_zero`, `tm_freeTrade_S_gains` |
| (26.3.7), p. 1098 | `S`'s allocation under a tariff | `eq_26_3_7` |
| (26.3.8), p. 1098 | `L`'s allocation under a tariff; market clearing | `tm_n1L`, `tm_n2L`, `tm_cL`, `eq_26_3_8_good1`, `eq_26_3_8_good2`, `eq_26_3_8_cons` |
| (26.3.9), p. 1099 | Indirect utilities `u_S`, `u_L` | `tm_uS`, `tm_uL`, `tm_uW`, `eq_26_3_9`, `tm_uS_eq`, `tm_uL_eq` |
| (26.3.10a), p. 1099 | `u_S' = −4(1 − t)/(2 − t)³ < 0` | `eq_26_3_10a`, `tm_uS_hasDerivAt`, `tm_uS_strictAntiOn` |
| (26.3.10b), p. 1099 | `u_L' = 2(2 − 3t)/(2 − t)³` with its signs | `eq_26_3_10b`, `tm_uL_hasDerivAt`, `tm_uL_strictMonoOn` |
| (26.3.10c), p. 1099 | `u_L'' = −12t/(2 − t)⁴ ≤ 0` | `eq_26_3_10c`, `tm_hasDerivAt_dL`, `tm_deriv_uL_eventually` |
| (26.3.11), p. 1099 | Nash tariff `t^N = min{2/3, 1 − γ_S}` | `tm_tN`, `eq_26_3_11`, `tm_uL_max`, `tm_tN_pos` |
| Remark, p. 1099 | `S` gains at the Nash tariff iff `2/3 < 1 − γ_S` | `tm_remark_gain`, `tm_remark_no_gain` |
| (26.3.12a), p. 1100 | `u_W' = −2t/(2 − t)³ ≤ 0` | `eq_26_3_12a`, `tm_uW_hasDerivAt` |
| (26.3.12b), p. 1100 | `u_W'' = −4(1 + t)/(2 − t)⁴ < 0` | `eq_26_3_12b`, `tm_hasDerivAt_dW` |
| Proposition 1, p. 1100 | `u_W` strictly concave, decreasing, max at 0; `u_L` strictly concave, max at `t^N > 0`, `u_L(t^N) > u_L(0)` | `proposition_26_1`, `tm_uW_strictConcaveOn`, `tm_uW_strictAntiOn`, `tm_uL_strictConcaveOn`, `tm_uL_continuousOn`, `tm_uS_continuousOn`, `tm_uW_continuousOn`, `tm_deriv_uS_eventually` |
| §26.3.5, (26.3.13), p. 1100 | Payoffs `r_L = u_L + e`, `r_S = u_S − e`; the primitives used from here on | `TGEnv`, `tg_bpEnv`, `tg_rL`, `tg_rS` |
| pp. 1100–1101 | One-period Nash equilibrium `(t^N, 0)`; `u_L(t^N) > u_L(0)`, `u_S(0) > u_S(t^N)` | `tg_stageNash`, `tg_stageNash_char`, `tg_DL`, `tg_DS`, `tg_DL_pos`, `tg_DL_lt_DS` |
| §26.3.6, (26.3.14), p. 1101 | Repeated game, strategies, continuation values, SPE | `Miao.DynamicGames.rg_IsSPE` with `tg_bd`, `tg_A`, `tg_pay`, `tg_prof`, `tg_pay_bound` |
| p. 1101 | Repeating the static Nash equilibrium is an SPE | `tg_nash_isSPE`, `tg_nashProf`, `tg_aut_const`, `tg_upd0`, `tg_upd1` |
| (26.3.15)–(26.3.18), p. 1102 | `L`'s constraint ⟺ `e ≥ e_min = (u_L(t^N) − u_L(0))/β` | `eq_26_3_17`, `tg_vNL`, `tg_emin` |
| (26.3.16), (26.3.19)–(26.3.20), p. 1103 | `S`'s constraint ⟺ `e ≤ e_max = β(u_S(0) − u_S(t^N))` | `eq_26_3_19`, `tg_vNS`, `tg_emax` |
| (26.3.21), p. 1103 | `v*_L = β⁻¹(v^N_L − u_L(0))` | `tg_vstar`, `eq_26_3_21` |
| (26.3.22), p. 1103 | `v**_L` | `tg_vss`, `eq_26_3_22` |
| (26.3.23), p. 1103 | `β_c`; `[v*, v**]` nonempty iff `β > β_c`; `β_c ∈ (0, 1)` | `tg_betac`, `eq_26_3_23`, `tg_betac_mem` (corrections 5) |
| (26.3.24), p. 1103 | Unconstrained frontier | `tg_W`, `eq_26_3_24`, `gr_sum_le_W` |
| Proposition 2, p. 1104 | Grim trigger supports `(0, e_S)` for `v_L ∈ [v*, v**]` | `proposition_26_2`, `proposition_26_2_trigger`, `tg_grim`, `tg_trans`, `tg_out`, `tg_coopProf`, `tg_grim_values` |
| (26.3.25), p. 1104 | `v*_L = v^N_L + β⁻¹(u_L(t^N) − u_L(0)) > v^N_L` | `eq_26_3_25` |
| §26.3.8, (26.3.26)–(26.3.27), pp. 1104–1105 | The functional equation for `P(v_L)` | `gr_P`, `gr_Sust`, `gr_Adm`, `gr_vL`, `gr_vS`, `eq_26_3_26` |
| p. 1105 | `P` concave | `gr_P_concave`, `gr_g_concave`, `gr_g`, `gr_P_strictAnti`; the stated reason refuted: `gr_uS_not_concave` (corrections 10) |
| (26.3.28a–c), p. 1105 | First-order conditions | the hypotheses of `rgn_regionI_kkt`, `eq_26_3_32`, `eq_26_3_33`, `rgn_regionII_slope`, `exercise_26_2` |
| §26.3.9, region I, pp. 1105–1106 | `μ = 0`, `P'(y) = P'(v)`, `y = v`, `θ = 1`, `t = 0` | `rgn_regionI_kkt`, `rgn_regionI_y`, `gr_frontier_policy`, `gr_frontier_exists` |
| (26.3.29), p. 1105 | `v_L = (u_L(t) + e)/(1 − β) ≥ v* > v^N`, `e > 0` | `eq_26_3_29`, `gr_vL_ge_vN` (corrections 6) |
| (26.3.30), p. 1106 | `e_S` and `P(v_L) = (u_S(0) − e_S)/(1 − β)` | `eq_26_3_30`, `gr_P_frontier` |
| (26.3.31), p. 1106 | `P(v**) > v^N_S` | `eq_26_3_31` |
| region II, (26.3.32)–(26.3.33), pp. 1106–1107 | `θ = 1 + μ_S > 1`, `t_L > 0`, `P'(y) = −1` | `eq_26_3_32`, `eq_26_3_33`, `rgn_regionII_slope` (corrections 7), `rgn_bp_uW_deriv` |
| (26.3.34)–(26.3.35), p. 1107 | The region-II system; `e_S > 0`; transfers nonincreasing; `y = v + (u_L(0) − u_L(t)) + (e' − e)` | `eq_26_3_35`, `rgn_regionII_transfers`, `rgn_bp_35a`, `gr_regionII_policy`, `gr_P_regionII` (corrections 9) |
| pp. 1106–1108 | The constrained frontier on all regions | `gr_P_isGreatest`, `gr_P_eq`, `gr_upper`, `gr_vL_le_vmax`, `gr_vmax`, `gr_c`, `gr_key`, `gr_g_of_le`, `gr_g_of_tstar`, `gr_tstar_exists`, `gr_g_attained`, `gr_g_anti`, `gr_le_g`, `gr_g_bdd` |
| region III, (26.3.36), pp. 1108–1109 | Rank four; `y = v*`; transfers rise | `eq_26_3_36_rank`, `eq_26_3_36` |
| pp. 1108–1109, footnote 10 | `μ_L > 0` leads to a contradiction | `exercise_26_2` |
| Figure 26.3.1, p. 1110 | Sketch of the frontier | not formalised: figure (its content is `gr_P_frontier`, `gr_P_regionII`) |
| pp. 1109–1110 | Interpretations | not formalised: narrative |
| §26.3.10, p. 1111 | Annuity decomposition; `Δ_S = β(v'_S − v_S) = −β(v'_L − v_L)` | `rgn_annuity`, `rgn_delta` |
| (26.3.37)–(26.3.38), p. 1112 | Region I conditions; `e_S + βy ≤ β(W − v^N_S)` | `eq_26_3_38`, `eq_26_3_39` |
| p. 1112 | No transition from region I to region III | `eq_26_3_39` (`y ≥ v*`) |
| (26.3.39), p. 1113 | Admissible continuation values in region I | `eq_26_3_39`, `rgn_regionI_multiplicity` |
| (26.3.40), p. 1113 | Region II conditions and admissible `y` | `eq_26_3_40` |
| pp. 1113–1114 | Region II's lower bound lies in region III | `rgn_regionII_lower_in_III` |
| p. 1114 | Region III revisited; degenerate at `v^N_L` (`e = 0`), multiple otherwise | `rgn_regionIII_degenerate`, `rgn_regionIII_multiple` |
| Recursion and shift lemmas | | `gr_summable`, `gr_tsum_succ`, `gr_tsum_const`, `gr_bound`, `gr_vL_rec`, `gr_vS_rec`, `gr_W_rec`, `gr_vNL_rec`, `gr_vNS_rec`, `gr_vstar_mul`, `gr_cons`, `gr_vL_cons`, `gr_vS_cons`, `gr_cons_sust`, `gr_stat_sust`, `gr_chain`, `gr_emin_le_emax` |

## §26.4–§26.5 Another model; concluding remarks (pp. 1115–1116)

| Source | Claim | Lean |
| --- | --- | --- |
| §26.4, pp. 1115–1116 | Fuchs and Lippi (2006) currency unions | not formalised: narrative, no equations |
| §26.5, p. 1116 | Concluding remarks | not formalised: narrative |

## Appendix A Computations for Atkeson's model (pp. 1117–1118) — `AtkesonContract`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1117 | Numerical example `u = 2c^{1/2}`, `λ = (I/(Yₙ + 2M))^{1/2}`, exponential `gᵢ`, `α₁ = α₂ = −0.5` | `ac_gexp`, `ac_A_alpha_equal`, `ac_A_alpha_mlrp` (corrections 3) |
| p. 1117, steps 1–2 | Solve for `U` and `W`; `W(Q) = u[c(Q)]`; start iterations from `W ≥ V` | `am_U`, `am_W`, `eq_26_2_13`, `ac_contract` |
| (26.A.1), p. 1117 | `X(d) = Σ Vʲ(Yᵢ − dᵢ)(g₀ − g₁)` | the `X` of `ac_first_order_approach` |
| p. 1117 | Borrower's first-order condition | `ac_first_order_approach`; printed sign: `ac_A_foc_printed_false` (corrections 2) |
| p. 1118 | "when `X(d) < 0`, `I = 0`" | `ac_X_neg` |
| (26.A.2), p. 1118 | Investment rule | `eq_26_A_2`, `ac_div_sqrt_iff`, `ac_eq_26_A_2_printed_false`, `ac_A_2_printed_lambda` (corrections 1) |
| (26.A.3)–(26.A.4), p. 1118 | `b = m(d)`; penalised Bellman step; Matlab | not formalised: numerical algorithm and code |
| Footnote 11, p. 1117 | Schumaker splines | not formalised: numerical method |

## Exercises (p. 1119) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 26.1, setup | `γ_S = 0.4`, `u_L = −0.5(t − 0.5)²`, `u_W = −0.5t²`; `t^N = 0.5` | `ex_uL`, `ex_uS`, `ex_uS_eq`, `ex_env`, `exercise_26_1_tN` |
| Exercise 26.1(a) | `β_c = 1/√2`; `v*_L`, `v**_L` | `exercise_26_1_a` |
| Exercise 26.1(b) | The constrained Pareto frontier (closed form) | `exercise_26_1_b`, `exercise_26_1_b_theta`; plotting it on a grid: not formalised (computation) |
| Exercise 26.1(c) | `e_S`, `e'_S`, `y` for `v_L ∈ (v^N_L, v*_L)` | `exercise_26_1_c` |
| Exercise 26.2 | `μ_L > 0`, `μ_S = 0` in region III is contradictory | `exercise_26_2` |
