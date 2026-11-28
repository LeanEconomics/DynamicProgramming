# Source map: Ljungqvist and Sargent, Chapter 29

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 29, "Equilibrium Search, Matching, and Lotteries", printed pp. 1207-1268. All Lean
names are in the namespace `LS.SearchMatchingLotteries`. Departures and corrections are in
[corrections](corrections.md).

## §29.1 Introduction (p. 1207)

| Source | Claim | Lean |
| --- | --- | --- |
| §29.1 | Overview | not formalised (narrative) |

## §29.2 An island model (pp. 1208-1213)

| Source | Claim | Lean |
| --- | --- | --- |
| (29.2.1) | `f′ > 0`, `f″ < 0`, Inada | hypotheses (`island_antitone_x`, `exercise_29_1_d_exists`) |
| p. 1208 | Persistence: `Prob(θ′ ≤ θ_k | θ)` decreasing in `θ` | `IslandPersistent`, `island_fosd`, `island_abel`, `island_persistent_mono` |
| (29.2.2) | Bellman equation with `max{βv_u, w + βE v}` | covered by (29.2.3) (cases i-ii) |
| p. 1210 | Case i: `v = θf′(x) + βv_u` | `island_case_i` |
| p. 1210 | Case ii: `v = θf′(x) + βE[v(θ′, x)|θ] ≤ θf′(x) + βv_u` | `island_case_ii` |
| (29.2.3) | Unique solution (contraction) | `islandT`, `island_monotone`, `island_contracting`, `eq_29_2_3` |
| p. 1210 | Solution nondecreasing in `θ` | `island_mono_theta` (with `island_fixedPoint_mem`) |
| p. 1210 | Solution nonincreasing in `x` | `island_antitone_x` (with `island_le_of_le`) |
| (29.2.4)-(29.2.5) | Thresholds `x⁺(θ)`, `x⁻(θ)`; `x⁻(θ) < x⁺(θ)` | `island_thresholds` |
| p. 1210-1211 | Cases 1-3 of the labour-force law of motion | `islandNext`, `island_case_1`, `island_case_2`, `island_case_3` |
| p. 1211 | The ergodic set `X` and its invariance; `x⁺(θ₁)`/`x⁻(θ_m)` absorbing | `islandX`, `island_X_invariant`, `island_next_mem`, `island_next_low`, `island_next_high`, `island_xp0_mem` |
| p. 1211 | No reallocation: every `x ∈ [x⁻(θ_m), x⁺(θ₁)]` stays | `island_no_realloc_fixed` |
| p. 1212 | The kernel `Γ` and the operator `P` | `islandGamma`, `island_gamma_stochastic`, `mcPush` |
| p. 1212 | Unique stationary distribution `Ψ(θ, x; v_u)` (with reallocation) | `island_gamma_doeblin`, `island_stationary_unique`; tools `McStochastic`, `McStationary`, `mcSq`, `mc_push_sub`, `mc_push_sum`, `mc_push_prob`, `mc_push_sq`, `mc_sq_stochastic`, `mc_l1_contract`, `mc_doeblin_unique`, `mc_doeblin_exists`, `mc_doeblin_existsUnique`, `mc_stationary_sq`, `mc_twoStep_existsUnique` |
| p. 1212 | Exception: no reallocation gives non-uniqueness | `island_no_realloc_nonunique` |
| p. 1212 | `x̄(v_u)` decreasing; `v_u` from `x̄(v_u) = x̂` (Fig. 29.2.1) | not formalised (heuristic in the book; corrections 10) |

## §29.3 A matching model (pp. 1213-1220)

| Source | Claim | Lean |
| --- | --- | --- |
| (29.3.1) | Cobb–Douglas `M`, `q(θ) = M/v`, elasticities `α` | `cdM`, `cdq`, `eq_29_3_1` (uses AKMM's `hosios_cd_partials`) |
| (29.3.2) | Steady-state unemployment | `eq_29_3_2` |
| (29.3.3)-(29.3.4) | Values of a filled job and a vacancy | hypotheses of `eq_29_3_5`, `eq_29_3_6`, `eq_29_3_11` |
| (29.3.5) | `J = c/(βq)` | `eq_29_3_5` |
| (29.3.6) | `w = y − (r + s)c/q` | `eq_29_3_6` |
| (29.3.7)-(29.3.8) | Values of employed and unemployed workers | hypotheses of `eq_29_3_11`, `eq_29_3_12` |
| (29.3.9)-(29.3.10) | Nash product and its unique maximiser | `nash_le`, `nash_eq_iff`, `eq_29_3_10` |
| (29.3.11) | `w = rU/(1 + r) + φ(y − rU/(1 + r))` | `eq_29_3_11` |
| (29.3.12) | `rU/(1 + r) = z + φθc/(1 − φ)` | `eq_29_3_12` |
| (29.3.13) | `w = z + φ(y − z + θc)` | `eq_29_3_13` |
| (29.3.14) | Equilibrium tightness; existence and uniqueness (Cobb–Douglas) | `eq_29_3_14`, `mp_cd_rhs`, `mp_cd_strictMono`, `mp_cd_existsUnique` |
| (29.3.15)-(29.3.16) | Planner's problem | via the Lagrangian derivatives below |
| (29.3.17) | FOC in `v_t` | `eq_29_3_17` |
| (29.3.18) | FOC in `n_{t+1}` | `eq_29_3_18` |
| (29.3.19) | Stationary planner condition | `eq_29_3_19` |
| p. 1217 | Efficient iff `φ = α`; too few vacancies if `φ > α`, too many if `φ < α` | `mp_rhs_strictMono_phi`, `mp_theta_anti_phi`, `mp_hosios`, `mp_hosios_cd` |
| p. 1217 | Slope of the indifference curves of `U` | `mp_slope_indiff` |
| p. 1217 | Slope of the equilibrium locus (implicit function rule) | `mp_slope_eq` |
| (29.3.20) | Tangency condition | `eq_29_3_20` |
| p. 1218 | Tangency + (29.3.14) give `φ = α` | `mp_tangency_hosios` |
| (29.3.21) | Intermediary's break-even payment `ε = (r + s)c/q` | `eq_29_3_21` |
| p. 1219 | `w̃` and `ỹ − w̃ = φε > 0` | `mp_wtilde` |
| p. 1220 | Free entry of intermediated firms ("we ask the reader") | not formalised (open question to the reader, no claim) |

## §29.4 Matching model with heterogeneous jobs (pp. 1220-1227)

| Source | Claim | Lean |
| --- | --- | --- |
| (29.4.1)-(29.4.4) | Values `Jⁱ`, `Vⁱ`, `Eⁱ`, `U` | hypotheses of `eq_29_4_5`, `het_annuity` |
| (29.4.5) | `wⁱ = yⁱ − (r + s)Cⁱ′/q` | `eq_29_4_5` |
| (29.4.6) | `wⁱ = z + φ[yⁱ − z + θ∑ηʲCʲ′]` | `het_annuity`, `eq_29_4_6` |
| (29.4.7) | Equilibrium conditions | `eq_29_4_7` |
| (29.4.8) | Differences | `eq_29_4_8` |
| (29.4.9) | Aggregate | `eq_29_4_9` |
| (29.4.10) | Planner's problem | via the Lagrangian derivatives below |
| (29.4.11) | FOC in `vⁱ` | `eq_29_4_11` (with `het_update_deriv`) |
| (29.4.12) | FOC in `nⁱ_{t+1}` | `eq_29_4_12` |
| (29.4.13)-(29.4.14) | Efficient relative condition | `eq_29_4_13`, `eq_29_4_14` |
| p. 1222 | Mix efficient iff `φ = 0`; `φ > 0` compresses marginal costs | `het_mix_iff`, `het_mix_compressed` |
| fn 1 | Constrained planner gives (29.4.14) again | `footnote_29_1` |
| (29.4.15)-(29.4.16) | Efficient aggregate condition | `eq_29_4_15`, `eq_29_4_16` |
| p. 1223 | Total efficient iff `φ = α` | `het_total_iff` |
| fn 2 | γ-constrained planner gives (29.4.16) | `footnote_29_2` |
| p. 1224 | Davis's tension | `het_tension` |
| (29.4.17)-(29.4.18) | Separate markets: `wⁱ = φyⁱ + (1 − φ)rU/(1 + r)` | `eq_29_4_18` |
| (29.4.19) | `rU/(1 + r) = z + φθⁱCⁱ′/(1 − φ)` | `eq_29_4_19` |
| (29.4.20) | Equilibrium in market `i` | `eq_29_4_20` |
| (29.4.21) | Planner with `uⁱ` | `sep_u_deriv`, `eq_29_4_21` |
| p. 1225 | Efficient iff `φ = α`; wage differences across markets | `het_separate_hosios`, `sep_wage_diff` |
| (29.4.22) | Moen: `w̃` against `θ̃` | `eq_29_4_22` |
| p. 1226 | Value of posting a vacancy; FOC in `θ̃` | `moen_pv`, `moen_foc` |
| (29.4.23) | Condition for `θ̃` | `eq_29_4_23` |
| p. 1226 | Right side strictly decreasing, `θ̃ = θⁱ` | `moen_theta_q`, `moen_rhs_strictAnti`, `moen_unique` |

## §29.5 Employment lotteries (pp. 1227-1229)

| Source | Claim | Lean |
| --- | --- | --- |
| (29.5.1) | `f(n) = γn` | definition (in `eq_29_5_2`) |
| p. 1228 | Lottery problem; FOCs give `c₁ = c₂` | `lot_objective_equal` (AKMM's `il_lottery`), `lot_foc_equal` |
| (29.5.2) | Reduced problem `max u(c) − ψA`, `c ≤ ψγ` | `eq_29_5_2` (with `lot_supergrad`, `lot_supergrad_le`, `lot_strictMono`) |
| p. 1228 | Case 1: `ψ = 0` | `lot_case_1` (with `lot_h_supergrad`) |
| p. 1229 | Case 2: `A/u′(γψ*) = γ`, welfare gain | `lot_case_2`, `lot_case_2_example` |
| p. 1229 | Case 3: `ψ = 1` | `lot_case_3` |
| Fig. 29.5.1 | Sketch | not formalised (figure); case 2 covers its content |

## §29.6 Lotteries for households versus lotteries for firms (pp. 1230-1234)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1231 | `g′(1) < γ` | `lot_g_slope`, `lot_g_concave` |
| (29.6.1) | Firm technology | `lot_F_max` (active firms each employ at least one worker) |
| (29.6.2) | Aggregate production function; maximal output | `lotF`, `lot_F_eq_min`, `lot_g_ratio`, `lot_F_max` |
| p. 1232 | "`F` is convex" | corrected: `lot_F_concave` (corrections 3) |
| (29.6.3) | Interior employment when `A = Ā` | `lotH`, `lot_H_supergrad`, `lot_H_supergrad_lt`, `lot_reject_N0`, `lot_reject_N1`, `LotWage`, `lot_interior_eq` |
| p. 1233 | `A = 0`: full employment | `lot_A0_full` |
| fn 3-6, pp. 1233-1234 | Comparison of the two aggregation theories | not formalised (interpretation) |

## §29.7 Employment effects of layoff taxes (pp. 1234-1248)

| Source | Claim | Lean |
| --- | --- | --- |
| (29.7.1) | Firm's Bellman equation; reservation productivity | `eq_29_7_1`, `lay_reservation` |
| (29.7.2) | Break-even wage | `eq_29_7_2` |
| (29.7.3) | `V(p) = (p − p₀)/(1 − βξ)` | `eq_29_7_3` |
| (29.7.4) | `Ṽ` for a probability measure `G` | `eq_29_7_4` |
| (29.7.5) | `p̄ = p₀ − (1 − βξ)τ` | `eq_29_7_5` |
| (29.7.6)-(29.7.8) | Stationary masses | `eq_29_7_6`, `eq_29_7_7`, `eq_29_7_8` |
| (29.7.9) | Profits gross of taxes ("inequality" is an equality) | `eq_29_7_9` |
| (29.7.10)-(29.7.12) | Household problem with log utility; `ψ*` | `eq_29_7_12` |
| (29.7.11) | Consumption | `eq_29_7_11` |
| (29.7.13) | `Ṽ`, uniform `G`, `p₀ = 1` | `layPbar`, `eq_29_7_13` |
| (29.7.14) | `Π + T` | `eq_29_7_14` |
| (29.7.15) | `w(τ)` | `layW`, `eq_29_7_15`, `lay_uniform_verify` |
| p. 1239 | `N(τ)`, its derivative and `dN/dτ|₀ = −β(1 − ξ)/A < 0` | `layN`, `lay_N_eq`, `lay_N_deriv`, `lay_N_deriv_zero` |
| Figs. 29.7.1-29.7.5 | Numerical comparisons (L, S, Ma, Mb) | not formalised (numerical) |
| (29.7.16) | Island Bellman equation with layoff taxes | `layIslandT`, `layIsland_monotone`, `layIsland_contracting`, `eq_29_7_16` |
| (29.7.17) | `β(1 − ξ)Ṽ = (1 − βξ)V(p₀) + z − p₀` | `eq_29_7_17` |
| (29.7.18) | `p̄` | `eq_29_7_18`, `lay_island_T0` |
| (29.7.19) | Lower bound for `V(p; τ′)` | `eq_29_7_19`, `eq_29_7_19_strict` |
| p. 1244 | `p̄(τ′) < p̄(τ)` | `lay_island_pbar_anti` |
| (29.7.20) | Island equation with mobility cost | `eq_29_7_20`, `island_antitone_tau` |
| (29.7.21) | Modified threshold equation | definition; not formalised separately (corrections 16) |
| p. 1244 | `τ` shifts `x̄(v_u)` down, lowers `v_u` (Lucas–Prescott) | not formalised (cited result) |
| (29.7.22) | Match surplus | `eq_29_7_22` |
| (29.7.23)-(29.7.25) | Nash product a and its split | `eq_29_7_25` |
| (29.7.24), (29.7.26) | Nash product b (Saint-Paul) and its split | `eq_29_7_26` |
| (29.7.27)-(29.7.28) | Outside values | `eq_29_7_27` |
| (29.7.29)-(29.7.30) | Free entry | `eq_29_7_29` |
| (29.7.31)-(29.7.32) | `wₐ(p)` | `eq_29_7_32` |
| (29.7.33), p. 1248 | Two-tier wages `w₁ = wₐ − βφτ`, `w₊ = wₐ + rβφτ` | `mp_two_tier` |
| p. 1248 | Present-value equivalence | `mp_pv_worker`, `mp_pv_firm`, `mp_separation_shares` (corrections 4) |

## §29.8 Kiyotaki–Wright search model of money (pp. 1248-1255)

| Source | Claim | Lean |
| --- | --- | --- |
| (29.8.1) | Barter value | `eq_29_8_1` |
| (29.8.2)-(29.8.3) | Bellman equations | hypotheses of `kw_sign` |
| p. 1251 | Optimal `π`; sign of `V_m − V_c` | `kw_max_linear`, `kw_argmax`, `kw_sign` |
| p. 1252, Fig. 29.8.1 | Best-response correspondence | `kw_br` |
| p. 1252 | Exactly three symmetric equilibria | `kw_three_equilibria` |
| (29.8.4)-(29.8.5) | Reduced forms; `V_m = V_c + ψ(Π − x)` | `eq_29_8_4_5` |
| p. 1253-1254 | Mixed equilibrium `(1 − M)V_cⁿ` below barter | `kw_mixed` |
| p. 1254 | Pure equilibrium `V_m > V_c` | `kw_pure` |
| (29.8.6) | Welfare `W(M̄)` | `kwW`, `eq_29_8_6`, `kw_W_zero`, `kw_W_sub` |
| (29.8.7)-(29.8.8) | Derivatives | `eq_29_8_7`, `eq_29_8_8` |
| p. 1255 | Money improves welfare iff `x < 1/2` | `kw_welfare_iff` |
| p. 1255 | `M̄* = (1 − 2x)/(2 − 2x)`, decreasing in `x`, `→ 1/2` | `kw_optimal_money`, `kw_Mstar_anti`, `kw_Mstar_tendsto` |
| fn 13 | Comparison with KW (1993) | not formalised (literature comparison) |

## §29.9 Concluding remarks (pp. 1255-1257)

| Source | Claim | Lean |
| --- | --- | --- |
| §29.9 | Literature review | not formalised (narrative) |

## Exercises (pp. 1257-1268)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex. 29.1(a) | Two labour-force values | `exercise_29_1_a` |
| Ex. 29.1(b) | Matrix `Γ`, employment, stationary distribution | `ex291pi`, `ex291Gamma`, `exercise_29_1_b` |
| Ex. 29.1(c) | Equal values at `(θ_L, x₁)`, `(θ_L, x₂)` | `exercise_29_1_c` |
| Ex. 29.1(d) | Condition (1) and equation (2) | `exercise_29_1_d_eq2`, `exercise_29_1_d_cond`, `exercise_29_1_d_exists` |
| Ex. 29.1(e) | Planner's first-order condition | `exercise_29_1_e` |
| Ex. 29.2(a) | Decision rule (McCall with death) | `exercise_29_2_a` (uses LS Ch. 6 `mcVal`, `eq_6_3_1`, `eq_6_3_2`) |
| Ex. 29.2(b) | Effect of `μ` | `exercise_29_2_b` (uses LS Ch. 6 `eq_6_3_3`) |
| Ex. 29.2(c) | Unemployment rate | `exercise_29_2_c` |
| Ex. 29.2(d) | Booms and recessions: quits | `ex292e`, `exercise_29_2_d` |
| Ex. 29.2(e) | Difference equations for `G_t`, `U_t` | `exercise_29_2_e` |
| Ex. 29.2(f) | Interpret Figure 29.1 | not formalised (simulation) |
| Ex. 29.3(a) | Bellman equations | in `exercise_29_3_b` (continuation value) |
| Ex. 29.3(b) | Quitting policy, `w_R < w_B` | `exercise_29_3_b_Q`, `exercise_29_3_b` |
| Ex. 29.4(a) | Unemployment falls with `hᵢ` | `exercise_29_4_a` |
| Ex. 29.4(b) | Numerical mean-preserving spreads | not formalised (numerical) |
| Ex. 29.4(c) | Benefits proportional to productivity | `exercise_29_4_c` (analytic part); discussion not formalised |
| Ex. 29.5(a) | Equilibrium with match-specific productivity | `exercise_29_5_a_surplus`, `exercise_29_5_a_reservation`, `exercise_29_5_a_U`, `exercise_29_5_a_unique`, `exercise_29_5_a_u` |
| Ex. 29.5(b) | Numerical study | not formalised (numerical) |
| Ex. 29.6(a) | Equilibrium with human-capital shocks | `exercise_29_6_a_exists`, `exercise_29_6_a_mono` (corrections 22) |
| Ex. 29.6(b) | Numerical study | not formalised (numerical) |
| Ex. 29.6(c)-(d) | Comparison of models | not formalised (discussion) |
| Ex. 29.7(a) | Decision rule | `ex297e`, `exercise_29_7_a` |
| Ex. 29.7(b) | Reservation wage independent of duration | `exercise_29_7_b` |
| Ex. 29.7(c) | Two reservation wages with layoff costs | `exercise_29_7_c` |
| Ex. 29.7(d) | Short-job reservation wage exceeds long-job | `exercise_29_7_d` |
| Ex. 29.7(e) | Difference equations | `exercise_29_7_e` |
| Ex. 29.8(a)-(b) | Wage equations | `exercise_29_8_ab` |
| Ex. 29.8(c) | Determination of `θ` | `exercise_29_8_c` (and `mp_cd_existsUnique`) |
| Ex. 29.8(d) | `θ′ > θ`, no transition dynamics | `exercise_29_8_d` |
| Ex. 29.8(e) | Unemployment, job creation and destruction | `exercise_29_8_e` |
| Ex. 29.9(a) | Unconstrained equilibrium (`x = 1`) | `exercise_29_9_a` |
| Ex. 29.9(b)-(c) | Planner vs equilibrium; restricted workweek | `exercise_29_9_bc` |
| Ex. 29.9(d) | Effects of the restriction | `exercise_29_9_d` |
| Ex. 29.10(a) | Equilibrium and comparative statics | `exercise_29_10_v_mono`, `exercise_29_10_a` |
| Ex. 29.10(b) | Planner; efficiency iff `φ = α` | `exercise_29_10_b` |
| Ex. 29.11(a) | `w*(0) = a`; type-1 rule | `exercise_29_11_a` |
| Ex. 29.11(b) | `w*(2) > w*(1) > w*(0)` | `exercise_29_11_b` |
| Ex. 29.11(c) | Constant unemployment rate | `ex2911u`, `exercise_29_11_c` |
| Ex. 29.11(d) | Effect of redistribution | `exercise_29_11_d` |
| Ex. 29.11 extra | Duration distribution for type 2 | `exercise_29_11_duration` |

## Beyond the text

The proposal puts the island model's existence and monotonicity results in scope. They are
formalised above: `eq_29_2_3`, `island_mono_theta`, `island_antitone_x` and
`island_stationary_unique`. None of the items the proposal defers belongs to this chapter.
