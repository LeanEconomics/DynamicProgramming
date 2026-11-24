# Source map: Heer and Maußner Chapter 4

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods
and Applications*, 3rd edition (Springer, 2024), Chapter 4, printed pp. 155–230. Lean names are
relative to `HM.PerturbationApplications`. Departures and printed errors are numbered in
[corrections](corrections.md).

## §4.2.1–4.2.2 Second moments in the time domain; unconditional means (pp. 156–159)

| Source | Claim | Lean |
|---|---|---|
| (4.1), p. 156 | driving forces `ν = [0; Ωε]` | `nuLoad`, `eq_4_1` |
| (4.2), p. 156 | `Σν = [0 0; 0 ΩΩᵀ]` | `eq_4_2` |
| (4.3), p. 156 | stacked VAR(1) `w̄_{t+1} = H w̄_t + ν_{t+1}` | `hwMat`, `eq_4_3` |
| (4.4)–(4.5), p. 157 | stationary covariance solves the Lyapunov equation, uniquely | `eq_4_5` (Miao's `var_stationary_moments`, `lyap_fixed`, `lyap_unique`) |
| (4.6), p. 157 | vec form `(I − H ⊗ H)vec Γ₀ = vec Σν`; footnote 2 (Sylvester form) | `eq_4_6`; invertibility `eq_4_6_isUnit` |
| (4.7), p. 157 | `Γ^s_0 = MΓ^w_0Mᵀ` | `mom_mulVec`, `eq_4_7` |
| (4.8), p. 157 | `Γ^s_k = MH^kΓ^w_0Mᵀ`; `Γ_{−k} = Γ_kᵀ` | `eq_4_8`, `eq_4_8_neg` |
| p. 158 | relative deviations `ŝ = DMw̄`, `M̃ = DM` | `eq_4_8_rescaled` |
| (4.9), p. 158 | second-order solution, quadratic term `(I ⊗ w̄ᵀ)H_ww w̄` | `quadTerm` |
| p. 159 | `E w̄ᵀH^iw̄ = tr(H^iΓ)` (trace property 12.17b) | `eq_4_10_trace` |
| (4.10), p. 159 | unconditional mean of the second-order solution | `eq_4_10`, pruned and exact: `eq_4_10_pruned` (departure 14) |
| (4.11), p. 159 | unconditional mean of the jump variables | `eq_4_11` |
| fn 13, p. 177 | `σ_z = σ_ε/√(1 − ρ²)` | `fn_13_sigma_z` |

## §4.2.3 Second moments in the frequency domain (pp. 159–165)

| Source | Claim | Lean |
|---|---|---|
| (4.12)–(4.13), p. 160 | spectrum of an absolutely summable autocovariance sequence | AKMM `specC` |
| p. 161 | real form `(1/2π)(γ₀ + 2Σγ_k cos ωk)` | `eq_4_13_real` |
| p. 161, fn 3 | inversion `γ_k = ∫s(ω)e^{iωk}` | `eq_4_13_inversion` |
| (4.14), p. 161, fn 4 | filtered spectrum `s_X = h(e^{−iω})s_Yh(e^{iω})` | `eq_4_14_filter` |
| p. 162 | `s_Y = |h|²s_X` (printed, reversed) | **corrected**: `eq_4_14_filter`, `eq_4_14_printed_false` (correction 1) |
| (4.15)–(4.16), p. 162 | spectral matrix | `specMat`, `eq_4_16` |
| (4.17), p. 162 | inversion | `eq_4_17` |
| p. 162 | white noise `S_ε = Σ/2π` | `whiteMat`, `spec_white_noise`, `spec_white` |
| (4.18), p. 163 | `S_X = H(e^{−iω})S_YH(e^{iω})ᵀ` | `transferMat`, `filtAutocovMat`, `eq_4_18` (finite filters, departure 17) |
| p. 163 | `H(e^{−iω})` exists (stable `H`) | `resolvent_isUnit` |
| p. 163–164 | partitioned inverses `A₁₁, A₁₂, A₂₂`, `Ā₁₁, Ā₂₁, Ā₂₂` | `eq_4_19_inv`, `eq_4_19_inv_transpose` |
| (4.19), p. 164 | spectrum of the first-order solution | `eq_4_19` |
| (4.20), p. 164 | HP gain `4λ(1 − cos ω)²/(1 + 4λ(1 − cos ω)²)` | `eq_4_20` (AKMM `appx_hp_gain_eq`), `eq_4_20_bounds` |
| (4.21), p. 164 | HP-filtered spectral matrix | `eq_4_21` (definition) |
| (4.22), pp. 164–165 | periodicity, Riemann sum = inverse DFT, exactness | `spec_periodic`, `eq_4_22_period`, `dft_orth`, `trigSpec`, `eq_4_22_exact` |
| (4.23), p. 165 | `Ω^{HP}_k = MΓ^{HP}_kMᵀ` | `mom_mulVec` (the same sandwich) |
| p. 165 | inverse FFT operation counts | not formalised (numerical) |

## §4.2.4 Monte Carlo approach: pruning, consistency, trends (pp. 165–173)

| Source | Claim | Lean |
|---|---|---|
| p. 165 | sample moments of the first-order solution are consistent | not formalised here (the consistency of long-simulation moments of a stationary ergodic VAR is cited from the dependencies; the short-sample claims are below) |
| p. 166 | Ramsey example `K' = αβK^α`, `K = (αβ)^{1/(1−α)}` | `ramseyK`, `ramseyK_pos`, `ramseyK_rpow`, `ramsey_fixed` |
| p. 166 | coefficients `a₁, a₂, a₃` are the derivatives at `K` | `ramsey_deriv1`, `ramsey_deriv2`, `ramsey_deriv3`, `ramsey_a1`, `ramsey_a2`, `ramsey_a3` |
| p. 166 | third-order policy `ĥ` | `hhat`, `hhat_hasDerivAt`, `hhat_strictMono`, `hhat_continuous` |
| p. 166, Fig 4.1 | second fixed point `K₂ > K` | `hhatR`, `hhatU2`, `hhatU2_pos`, `hhatR_U2`, `hhatR_pos`, `hhatR_neg`, `hhat_sub_self`, `hhatK2`, `hhat_K2`, `hhat_fixed_iff` |
| p. 166 | paths from `(0, K₂)` converge to `K`; paths beyond `K₂` diverge | `iter_tendsto_of_up`, `iter_tendsto_of_down`, `hhat_converges`, `hhat_diverges` |
| Fig 4.1 | the plotted values | not formalised (numerical) |
| (4.24a)–(4.24b), p. 167 | first-order component, stable | `pruned_iterate`, `aesm_mulVec`, `pruned_linear_bounded` (inputs: the shocks) |
| (4.24c), p. 168 | second-order component cannot diverge | `quadForm_abs_le`, `quadTerm_norm_le`, `quad_input_bounded`, `eq_4_24c_bounded` (departure 15) |
| (4.24d), p. 168 | pruned jump variables | the same quadratic term (`quadTerm`); bounded by `quadTerm_norm_le` |
| (4.24e), p. 168 | third-order component stable | `cubicInput`, `cubicInput_norm_le`, `cubic_input_bounded`, `eq_4_24e_bounded` |
| fn 8, p. 168 | symmetric-Hessian identity | `fn_8_symm` |
| (4.24f), fn 9, p. 169 | terms of order < 4 of `(w_f + wₛ)ᵀH(w_f + wₛ)` | `fn_9_cross` |
| (4.25a)–(4.25c), p. 169 | sample means and covariance | `xbarK`, `ybarK`, `sampCov` |
| p. 170 | `c_k` rewritten | `eq_4_26`, `double_sum_diff` |
| p. 170, Khinchine | plim of averages over simulations | `eq_4_27_plim` |
| (4.27), p. 171 | bias of averaged short-sample covariances | **corrected**: `eq_4_27_rhs`, `eq_4_27`, `eq_4_27_printed`, `ar1Half`, `eq_4_27_printed_false`, `eq_4_27_biased` (correction 2) |
| p. 171 | grand means give a consistent estimate | **corrected** (divisor `T − k`): `grandCov`, `grand_cov_identity`, `grand_cov_limit`, `grand_cov_consistent` (correction 3) |
| (4.28), p. 172 | deterministic trend: `ln V_t` decomposition | `eq_4_28_log` |
| p. 173 | HP cycle of `ln V_t` = HP cycle of `ln(v_t/v)` | `eq_4_28_hp` (via `hp_cycle_linear_invariant`) |
| (4.29), p. 173 | stochastic/endogenous growth: `ln V_t` decomposition | `eq_4_29_log` |
| (4.30), p. 173 | moments from `ln(v_t/v)` ignore the sum (4.30) | `hp_cycle_eq_zero_iff`, `eq_4_30` |
| p. 173 | toolbox flags | not formalised (code) |

## §4.3 Impulse responses (pp. 174–176)

| Source | Claim | Lean |
|---|---|---|
| (4.31), p. 174 | IRF by iterating the policy functions after a one-time shock | `eq_4_31_linear` (linear solution returns to the steady state) |
| p. 175 | IRFs of 2nd/3rd-order solutions may not converge; simulation-based method | narrative/algorithm; not formalised (see Figure 4.1 results above for non-convergence) |
| p. 176 | deterministic trend: `V/V^{trend} = v/v` | `irf_det` |
| p. 176 | endogenous growth: `100 ln(V/V^{trend}) = 100[ξΣln(aᵢ/a) + ln(v/v)]` | `irf_endog` |
| fn 12, p. 176 | `ln(v_t/v) ≈ (v_t − v)/v` | `fn_12_deriv`, `fn_12_bounds` |

## §4.4 The benchmark business cycle model (pp. 176–181)

| Source | Claim | Lean |
|---|---|---|
| p. 177 | Euler residual: `c^h` solves `rhs = c^{−η}(1 − L)^{θ(1−η)}` | `eulerCh`, `euler_ch`, `euler_ch_unique`, `euler_residual_zero_iff` |
| p. 177 | Gauss–Hermite integration of `rhs` | not formalised (numerical; quadrature in Ch 14) |
| Table 4.1, p. 178 | ratios 24 and 18, 0.13/0.42/0.0042 percent | `table_4_1_ratios`, `table_4_1_percent` |
| Table 4.1, p. 178 | grid labels | **corrected**: `table_4_1_grid_label` (correction 4) |
| p. 178 | ±2σ, ±2.5σ cover ≈ 95/99 percent | not formalised (numerical) |
| Tables 4.2–4.3, pp. 179–180 | data and model moments, distance scores 5.29/2.25/4.19, Hamilton filter | not formalised (numerical) |

## §4.5 Time-to-build (pp. 181–186)

| Source | Claim | Lean |
|---|---|---|
| (4.32), p. 181 | `Σωᵢ = 1`; weights of Kydland–Prescott, Christiano–Todd | `eq_4_32_weights` |
| (4.33)–(4.34), p. 182 | pipeline and capital | `eq_4_36` (scaled), `ttb_pipeline_ss` |
| p. 182 | scaled Lagrangian, `β̃ = βa^{1−η}` | `ttb_discount`, `ttb_scaling` |
| (4.35a)–(4.35b), p. 183 | FOCs for `c`, `L` | `ttbU`, `eq_4_35a`, `eq_4_35b` |
| (4.35c)–(4.35e), p. 183 | (c) and (d) imply the Euler equation (e) | `eq_4_35e` (realised paths, departure 16) |
| p. 183 | quadratic approximation of `g` | definition only; the LQ solution is Ch 2 |
| (4.36), p. 184 | linear law of motion | `ttbA`, `ttbB`, `eq_4_36` |
| (4.37), p. 184 | stationary `y/k` | `eq_4_37` |
| p. 184 | `s₁ = (a + δ − 1)k`, `i/k`, `c/k`, `k = L(y/k)^{1/(α−1)}`, `L` | `ttb_s1`, `ttb_pipeline_ss`, `ttb_ik`, `eq_4_62ef` (same algebra), `ttb_kL`, `ttb_L` |
| Fig 4.2, Table 4.4, pp. 185–186 | IRFs and moments | not formalised (numerical) |

## §4.6.1 The monopolistically competitive economy (pp. 186–199) and Appendix A.7

| Source | Claim | Lean |
|---|---|---|
| (4.38), p. 188 | CES aggregate | `nk_eps`, `eq_4_38` |
| (4.39)–(4.41), p. 189; A.7 | demand, price index, zero profit, cost minimisation | `eq_4_40`, `eq_4_39_41` (AKMM `env_ces`) |
| A.7, p. 217 | bracket of the variational FOC vanishes ⟺ demand (4.39) | `appx_7_foc` |
| A.7, p. 218 | zero profit | `eq_4_39_41` (departure 20) |
| (4.42)–(4.44), pp. 189–190 | labour agency: demand and wage index | `eq_4_39_41` with `θ_L` |
| (4.45), p. 190 | wage markup | `markup_optimal`, `eq_4_45` |
| (4.46), p. 190 | union profit | `nk_resource` (hypothesis `hDL`) |
| (4.47)–(4.48), p. 190 | technology, TFP process | definitions in the statements below |
| (4.49), p. 191 | common capital–labour ratio | `eq_4_49_kappa` |
| (4.50), p. 191 | aggregation | `eq_4_50`, `eq_4_50_integral` |
| p. 191 | average cost = marginal cost | `nk_ac_eq_mc` |
| (4.51)–(4.52), pp. 191–192 | optimal price markup | `eq_4_52` |
| (4.53), p. 192 | sector profits | `eq_4_53` |
| (4.54)–(4.58), pp. 192–193 | government, Taylor rule, household budget | hypotheses of `nk_resource`, `nk_neutrality` |
| (4.59)–(4.60), pp. 193–194 | utility; FOCs for `C`, `L` | `nkU`, `eq_4_60a`, `eq_4_60b` |
| p. 194 | labour supply `W/P = L^νC` | `nk_labour_supply` |
| p. 194 | equal returns on capital and bonds | `eq_4_61i` (scaled Euler) |
| p. 195 | resource constraint `Y = C + I + G` | `nk_resource` |
| (4.61a)–(4.61j), p. 195 | scaled system | `eq_4_61a`, `eq_4_61b`, `eq_4_61d`, `eq_4_61i`; (4.61c), (4.61e)–(4.61g) as hypotheses of the steady state |
| (4.62a)–(4.62b), p. 196 | fixed cost and `y = mc k^αL^{1−α}` | `eq_4_62ab` |
| (4.62c)–(4.62h), p. 197 | steady state | `eq_4_62c`, `eq_4_62d`, `eq_4_62ef`, `eq_4_62g`, `eq_4_62h` |
| Table 4.5, p. 196 | calibration | not formalised (numerical) |
| p. 197 | Fig 4.4: (1) TFP shock larger with markups | not formalised (numerical) |
| p. 198 | `k/L` increasing in `θ_Y`, MPL and MPK increasing | **corrected**: `eq_4_62h_antitone`, `nk_mpk_strictMono`, `nk_mpl_strictAnti` (correction 5) |
| p. 199 | interest-rate shocks have no real effects | `nk_neutrality` (departure 18) |
| p. 199 | 17:1 ratio, government spending effects | not formalised (numerical) |

## §4.6.2 Price staggering (pp. 199–201) and Appendix A.8

| Source | Claim | Lean |
|---|---|---|
| (4.63), p. 199 | `X_{t,s}`; relative price `X_{t,s}p_t` | `xIdx`, `xIdx_pos`, `eq_4_63` |
| p. 200 | profit of a producer with price `p_t`; FOC term | `eq_4_65_term` |
| (4.64), p. 200 | objective (discount `Λ_{t+s}/Λ_t`) | **corrected** in `psi1`, `psi2` (correction 9) |
| (4.65)–(4.66a), p. 200 | `p_t = (1 + θ_Y)Ψ₁/Ψ₂` | `eq_4_66a` |
| (A.8.1), (A.8.3), p. 219–220 | the sums `Ψ₁`, `Ψ₂` | `psi1`, `psi2` |
| (A.8.2), p. 219 | `X_{t+1,s} = (π_{t+1}/π_t^ιπ^{1−ι})X_{t,s+1}` | `appx_8_2` |
| (4.66b)–(4.66c), pp. 200, 220–221 | recursions; scaled discount `βa^{1−η}ϕ_Y` | `eq_4_66b`, `eq_4_66c`, `psi_scaling` |
| (4.66d), pp. 201, 221 | price index | `eq_4_66d` |
| (4.66e), pp. 201, 221 | `ỹ = s_Yy` | `eq_4_66e` |
| (4.66f), pp. 201, 221 | dispersion recursion | **corrected weights**: `eq_4_66f`, `appx_8_printed_false` (correction 10) |
| (4.67a)–(4.67c), p. 201 | modified production and cost conditions | as hypotheses (same form as `eq_4_62c`, `nk_ac_eq_mc`) |
| p. 201 | `p = 1`, `s_Y = 1`, `ỹ = y` | `nk_price_ss_p`, `nk_price_ss_s` |
| (4.68a)–(4.68c), p. 201 | `ψ₁, ψ₂`, `mc = 1/(1 + θ_Y)` | `eq_4_68ab`, `eq_4_68c` |
| (A.8.4a)–(A.8.4d), p. 222 | log-linearisation | `loglin_two`, `exp_monomial`, `appx_8_4b`, `appx_8_4c`, `appx_8_4d` (departure 19) |
| p. 222 | `p̂ = (1 − b)m̂c − ιbπ̂ + bπ̂' + bp̂'` | `appx_8_pc` |
| p. 222 | hybrid NKPC | `appx_8_nkpc` |

## §4.6.3–4.6.4 Wage staggering and nominal frictions (pp. 202–206) and Appendix A.9

| Source | Claim | Lean |
|---|---|---|
| (4.69)–(4.70), p. 202 | indexation; `W_{t+s}(h)/(A_{t+s}P_{t+s}) = X^L_{t,s}w^o_t` | `eq_4_70` |
| p. 202 | union objective in real wages per efficiency unit | **corrected** (moderate confidence): `union_real_profit`, `wage_discount_corrected` (correction 11) |
| (4.71), p. 202 | FOC | `eq_4_71_term` |
| (4.72a), p. 203 | `w^o = (1 + θ_L)Ξ₁/Ξ₂` | `eq_4_72a` |
| (A.9.1)–(A.9.2), (4.72b)–(4.72c), pp. 203, 223–224 | recursions | `appx_9_xi1`, `appx_9_xi2` with `eq_4_66b`, `eq_4_66c` |
| (4.72d), p. 203 | wage index | `eq_4_72d` |
| (4.72e), p. 203 | `L = s_LL̃` | `eq_4_72e` |
| (4.72f), p. 203 | wage dispersion | `eq_4_72f` |
| (4.73a)–(4.73c), pp. 203–204 | modified production/cost conditions | as hypotheses (same form as §4.6.1) |
| (4.74a)–(4.74c), p. 204 | `w^o = w̃`, `s_L = 1`, `L = L̃`, `ξ₁, ξ₂`, `w^o = w̃ = (1 + θ_L)w` | `nk_wage_ss_w`, `eq_4_74`, `eq_4_74c` |
| §4.6.4, p. 204 | `w = w̃/(1 + θ_L)` | `eq_4_74c` |
| Fig 4.5, pp. 204–206 | IRFs to an interest-rate shock | not formalised (numerical) |

## §4.6.5 Habits and adjustment costs (pp. 206–216)

| Source | Claim | Lean |
|---|---|---|
| p. 206 | utility with habit | `habitU` |
| (4.75)–(4.76), pp. 206–207 | accumulation with adjustment costs; utilisation costs | `eq_4_78p`, `eq_4_77c` |
| (4.77a), p. 207 | FOC for `C` | `eq_4_77a` |
| (4.77b), p. 207 | FOC for `L` | **corrected**: `eq_4_77b`, `eq_4_77b_printed_false` (correction 6) |
| (4.77c), p. 207 | `r = ω₁ + ω₂(u − 1)` | `eq_4_77c` |
| (4.77d), p. 207 | FOC for `I` | `eq_4_77d` |
| (4.77e)–(4.77f), p. 208 | FOCs for `K`, `B` | as (4.60c)–(4.60d); scaled as `eq_4_61i` |
| (4.78a)–(4.78b), p. 208 | scaled habit and labour supply | `eq_4_78a`, `eq_4_78b` |
| (4.78c)–(4.78o), pp. 208–209 | production, price and wage blocks, resource constraint | the §4.6.1–§4.6.3 theorems |
| (4.78p), p. 209 | scaled accumulation | `eq_4_78p` |
| (4.78q), p. 209 | Taylor rule | **corrected**: `eq_4_78q_printed_false` (correction 7) |
| (4.78r)–(4.78w), p. 209 | Euler equations, price and wage recursions | as `eq_4_61i`, `eq_4_66b`–`eq_4_66c`, `appx_9_xi1`–`appx_9_xi2` |
| (4.78x), p. 209 | scaled investment FOC | **corrected**: `eq_4_78x`, `eq_4_78x_printed_false` (correction 8) |
| p. 210 | `q = 1`, `ω(1) = 0`, `ω₁ = r` | `nk_full_ss_q`, `nk_full_ss_u` |
| p. 210 | hours with habit | `nk_full_ss_L` |
| p. 210 | `û = (r/ω₂)r̂ ≡ ((1 − Ψ)/Ψ)r̂` | `nk_full_omega2` |
| Figs 4.6–4.8, Table 4.6, pp. 211–216 | IRFs and moments | not formalised (numerical) |

## Problems (pp. 225–230)

| Source | Claim | Lean |
|---|---|---|
| Problem 4.1 | modified (4.77d) with `x_t`; accumulation; risk-premium bond condition; stationary `q` | `problem_4_1_investment_foc`, `problem_4_1_capital`, `problem_4_1_risk_premium`, `problem_4_1_ss_q` |
| Problem 4.1 | solve, simulate, compare moments | not formalised (computational) |
| Problem 4.2, parts 1–4 | CES index, FOCs, scaling, steady state | `cesC`, `problem_4_2_ces_homogeneous`, `problem_4_2_ces_deriv`, `problem_4_2_yk` |
| Problem 4.2, parts 5–6 | IRFs and simulations | not formalised (computational) |
| Problem 4.2 | budget printed `0 ≥ …` | **corrected** (correction 12) |
| Problem 4.3, parts 1–5 | firm FOCs, zero profits, growth of `A`, steady state | `problem_4_3_mpk`, `problem_4_3_mpl`, `problem_4_3_zero_profit`, `problem_4_3_growth` |
| Problem 4.3, parts 6–8 | simulations and fit | not formalised (computational) |
| Problem 4.4, part 1 | modified system, `F` for zero profits, stationary `k_I` | `problem_4_4_zero_profit`, `problem_4_4_kI` |
| Problem 4.4, parts 2–5 | multipliers | not formalised (computational) |

## Beyond the text

| Item | Status |
|---|---|
| Stationarity (mean-square stability) of the pruned second- and third-order systems | formalised: `pruned_linear_bounded`, `eq_4_24c_bounded`, `eq_4_24e_bounded` |
| Jordan normal form, matrix SVD, Hartman–Grobman, stable manifold theorem, extended-path turnpike, Broyden/BFGS, Erdős–Turán, KKT with Slater, OLG existence | beyond the text, deferred (not used in this chapter) |
