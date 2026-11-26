# Source map: Ljungqvist and Sargent, Chapter 6

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 6, Search and Unemployment, printed pp. 157–222. Lean names are relative to
`LS.SearchUnemployment`. Departures from the book are in [corrections](corrections.md). The
exercises (second pass) are in the `Exercises1`–`Exercises8` modules.

Reused from dependencies:
- **Sargent–Stachurski `AdditionalApplications`** (`SargentStachurski.AdditionalApplications`):
  `gfun`, `hstar`, `hstar_eq`, `hstar_unique`, `wstar`, `ffun`, `ffun_contracting`, `ffun_mono`,
  `wstar_eq_fixedPoint`, `gfun_contracting`, `gfun_mono`, `fixedPoint_ge_of_le`,
  `example_8_1_1` (the McCall continuation value and reservation wage, their comparative
  statics); `exercise_8_1_11` (pathwise first-passage times) and `exercise_8_1_13` (MPS in the
  conditional-expectation sense) are cited.
- **AKMM `FrictionalLaborMarkets`**: `lakeNext`, `eq_20_2`, `lake_tendsto` (the lake model).
- **Mathlib:** layer-cake formulas (`Integrable.integral_eq_integral_Ioc_meas_le`,
  `meas_le_ae_eq_meas_lt`), `Measure.pi`, `Measure.infinitePi_pi`, `gaussianReal` and its maps,
  `gaussianReal_add_gaussianReal_of_indepFun`, `Submartingale.ae_tendsto_limitProcess`,
  `ContractingWith`.

## §6.2 Preliminaries

| Source | Claim | Lean |
| --- | --- | --- |
| (6.2.1)–(6.2.2), p. 158 | `Ep = ∫₀ᴮ[1 − F] = B − ∫₀ᴮ F` | `eq_6_2_2` (layer cake `nrv_integral_eq`; `lsCdf`, `lsCdf_mono`, `lsCdf_nonneg`, `lsCdf_le_one`) |
| p. 158–159 | `Prob{max(p₁, p₂) < p} = F(p)²`; for `n` draws `Fⁿ` | `nrv_maxDraw_cdf` (with `≤`; `maxDraw`, `measurable_maxDraw`); the strict form fails: `nrv_strict_event_counterexample` (correction 1) |
| (6.2.3), p. 159 | `E max(p₁, p₂) = B − ∫ F²` | `eq_6_2_3` |
| (6.2.4), p. 159 | `Mₙ = B − ∫ Fⁿ` | `eq_6_2_4`; `Mₙ` increasing: `nrv_Mn_mono` |
| (6.2.5), (i), p. 159 | identical means | `IdenticalMeans`; (i) ⇔ equal means by `eq_6_2_2` (used in `mc_mps_wstar`) |
| (ii), p. 159 | single-crossing property | `SingleCrossing` (as printed), `WeakSingleCrossing` |
| (iii), p. 160 | (i), (ii) ⇒ (iii) | `IntegralCondition`, `mps_iii_of_i_ii` |
| p. 160 | MPS = (i) and (iii) | `IsMPSCdf` |
| fn 2, p. 160 | (i)+(iii) transitive, (i)+(ii) not | `mps_trans`; `footnote_2` (with `fn2F₁`, `fn2F₂`, `fn2F₃`, `fn2_isCdf`, `mpsStep`, `mpsStep_mono`, `mpsStep_integrable`, `mpsStep_integral`) |
| (iv)–(v), p. 161 | differential mean-preserving increase in risk | `DiamondStiglitzIV`, `DiamondStiglitzV`, `mps_of_iv_v`; instance `mps_mixture_iv_v` |

## §6.3 McCall's model

| Source | Claim | Lean |
| --- | --- | --- |
| (6.3.1), p. 161 | Bellman equation | `mcVal`, `eq_6_3_1`, `mc_hstar_eq`; uniqueness `mc_bellman_unique` |
| (6.3.2), p. 162 | reservation form | `eq_6_3_2` |
| (6.3.3), p. 163 | `w̄ − c = β/(1 − β)∫_{w̄}(w′ − w̄)dF` | `eq_6_3_3` (`mc_max_split`, `mc_integrable_posPart`); unique root `mc_eq_6_3_3_iff` |
| (6.3.4), p. 163 | `h`, `h(0) = βEw/(1 − β)`, `h(B) = 0` | `mcH`, `mc_h_zero`, `mc_h_B` |
| p. 163, fn 3 | `h′ = −β/(1 − β)[1 − F] < 0` (Leibniz) | `mc_h_deriv` (at continuity points of `F`), `mc_h_antitone` (correction 2) |
| p. 164 | `h″ = βF′/(1 − β) > 0`, `h` convex | `mc_h_deriv2`, `mc_h_convex` (correction 2) |
| Fig. 6.3.2, p. 164 | `w̄` increases with `c` | `mc_wstar_strictMono` |
| (6.3.5), p. 165 | `w̄ − c = β(Ew − c) + β∫₀^w̄ F` | `eq_6_3_5`, `mc_eq_6_3_5_iff` (integration by parts: `mc_integral_posPart_left`, `mc_integral_posPart_right`, `mc_lsCdf_intervalIntegrable`, `mc_lsCdf_measurable`) |
| (6.3.6), p. 165 | `g(0) = 0`, `g ≥ 0`, `g′ = F > 0`, `g″ = F′ > 0` | `mcG`, `eq_6_3_6`; strict signs fail: `mc_g_counterexample` (correction 2) |
| implicit, p. 164 | `0 < w̄ < B` when `0 < c < B` | `mc_wstar_bounds` |
| §6.3.2, p. 165 | MPS raises `w̄` | `mc_mps_wstar` (book's (i)+(iii)); conditional-expectation MPS: Sargent–Stachurski `exercise_8_1_13` |
| p. 165–166 | workers better off with higher `c` and with an MPS | `mc_val_mono_c`, `mc_mps_wstar` |
| p. 166 | option-value intuition | narrative, not formalised |
| (6.3.7), p. 167 | `v(w̄) = w̄/(1 − β) = c + β∫v` | `eq_6_3_7` |
| A1–A3, p. 167 | values of accepting, quitting after `t`, rejecting | `quitA2`, `quit_A2_eq`, `quit_A2_sum` |
| p. 167 | `A1 ≺ A2 ≺ A3` (`w < w̄`), reverse (`w > w̄`), equal at `w̄` | `quit_order` (for `t ≥ 1`, correction 3) |
| §6.3.4, p. 168 | `Prob{N = j} = (1 − λ)λ^{j−1}` | `wait_prob_first_accept` (product measure on paths), `wait_prob_sum` |
| p. 168 | `N̄ = (1 − λ)⁻¹` | `wait_mean` |
| fn 4, p. 168 | `z`-transform and `h′(1)` | `footnote_4`, `footnote_4_deriv` |
| p. 169 | recursive `N̄ = (1 − λ) + λ(1 + N̄)` | `wait_recursive` |
| p. 169 | `N̄` increases with `c` | `waitMean`, `wait_mean_mono_c`; not strictly: `wait_mean_not_strictMono` (`waitEx`, `waitEx_isProb`, `waitEx_integrable`; correction 4) |
| §6.3.5, p. 169–170 | firing Bellman equation | `fireG`, `fireK`, `fireVal`, `fire_bellman`, `fire_bellman_unique` (`fire_scalar`, `fire_integrable`, `fire_D_pos`, `fireG_contracting`, `fireG_mono`, `fireK_eq`) |
| p. 170 | solution form | `fire_scalar`, `eq_6_3_8` |
| (6.3.8), p. 170 | `w̄/(1 − β) = c + β∫v̂` | `eq_6_3_8` |
| fn 5, p. 170 | variant `ṽ` | `footnote_5` |
| fn 6, p. 170 | `v̂` nondecreasing | `footnote_6` |
| p. 170–171 | `v̂ < v` and lower reservation wage with firing | `fire_le` (weak), `fire_lt` (strict under acceptable offers), `fire_comb_le`; `fire_not_strict` (correction 5) |

## §6.4 A lake model

| Source | Claim | Lean |
| --- | --- | --- |
| p. 171 | `U_{t+1} = α(1 − U_t) + F(w̄)U_t` | `lakeU`, `lake_next_eq` |
| (6.4.1), p. 171 | stationary `U`, duration form | `eq_6_4_1`, `eq_6_4_1_duration` |
| p. 171 | convergence | `lake_tendsto_U` |
| p. 172, Fig. 6.4.1 | Bewley interpretation, diagram | narrative, not formalised |

## §6.5 A model of career choice

| Source | Claim | Lean |
| --- | --- | --- |
| (6.5.1), p. 173 | Bellman equation, existence | `nealV`, `eq_6_5_1` (`nealA`, `neal_integrable`, `neal_A_diff`, `neal_A_mono`, `neal_contracting`, `nealM`, `nealM_eq`, `nealM_unique`, `nealM_lip_Q`, `nealM_lip_θ`, `nealM_mono_θ`, `nealCQ`, `nealCQ_lip`, `neal_integrable_of_lipschitz`, `nealPhi`, `nealPhi_contracting`, `nealQ`, `nealC`, `nealC_eq`, `nealM_eq_max`, `nealQ_eq`) |
| p. 173 | uniqueness (implicit) | `neal_bellman_unique` |
| p. 173 | `v` increasing in `θ` and `ε` | `neal_v_mono` (nondecreasing; correction 6), `neal_v_form` |
| Figs. 6.5.1–6.5.2, p. 174–175 | numerical solution | numerical, not formalised |
| (6.5.2), p. 174 | stay put iff `(θ + ε)/(1 − β) ≥ max{C(θ), Q}` | `eq_6_5_2` |
| p. 175 | `ε̄(θ) = max{(1 − β)C(θ) − θ, (1 − β)Q − θ}` | `neal_epsbar` |
| (6.5.3), p. 175 | retain career iff `C(θ) ≥ Q`; `C` increasing | `neal_C_strictMono`, `neal_C_continuous` |
| (6.5.4), p. 176 | `C(θ̄) = Q`; never abandon `θ ≥ θ̄` | `eq_6_5_4`, `neal_thetabar_exists` (correction 7) |
| p. 176 | `C(θ) = θ/(1 − β) + ∫J dG` for `θ ≥ θ̄` | `eq_6_5_5` |
| (6.5.5), p. 176 | `J` Bellman equation, reservation-job form | `nealJ`, `eq_6_5_5`, `neal_J_unique` |
| p. 176 | `ε̄` independent of `θ ≥ θ̄` | `neal_epsbar_indep` |
| p. 176 | boundaries; `v = Q` in the new-life region | `eq_6_5_2`, `eq_6_5_5`, `neal_newlife` |
| p. 176–177 | possible `θ ≥ θ̄`, `ε < ε̄(θ)` | illustrated numerically in the text; not formalised |
| fn 9, p. 177 | waiting times in Neal's model | narrative, not formalised |

## §6.6 Offer distribution unknown

| Source | Claim | Lean |
| --- | --- | --- |
| p. 178 | Bayes' law for `π₀` | `learnPost` |
| (6.6.1), p. 178 | ratio form | `eq_6_6_1`, `learn_post_mem` |
| (6.6.2), p. 178 | predictive density | `learnH`, `eq_6_6_2`, `learn_predictive` |
| p. 178 | `E(π_t | π_{t−1}) = π_{t−1}` | `learn_martingale`, `learn_post_mul_h`; along histories `learnSeq`, `learn_closed_form` |
| p. 178 | bounded martingale converges a.s. to a limit in `[0, 1]` | `learn_ae_tendsto` (correction 8) |
| (6.6.3), p. 179 | reservation wage `w̄(π)` | `eq_6_6_3` |
| Figs. 6.6.1–6.6.3, pp. 180–181 | densities, `w̄(π)` decreasing, simulated CDFs | numerical, not formalised |

## §6.7 An equilibrium price distribution

| Source | Claim | Lean |
| --- | --- | --- |
| p. 184 | `Prob{min(p₁, p₂) ≤ p} = 1 − (1 − G)²` | `bj_min_cdf` |
| (6.7.1), p. 184 | `H` | `bjH`, `eq_6_7_1` |
| (6.7.2), p. 184, fn 15 | Bellman equation, reservation price | `eq_6_7_2` (correction 9) |
| (6.7.3), p. 184 | `c = ∫H` | `eq_6_7_3` |
| p. 184 | `Ep = ∫(1 − H)`; `p̃ = c + Ep` | `bj_mean_formula`, `bj_mean_counterexample` (correction 10); `bj_ptilde_mean` |
| (6.7.4), p. 185 | `q̂ = q/(2 − q)`, `1 − q̂` | `bjQhat`, `eq_6_7_4`, `bj_qhat_mem` |
| fn 16, p. 185 | no atoms in an equilibrium `G` | `footnote_16` |
| (6.7.5), p. 186 | `Q(p)` | `bjQ`, `bjProfit` |
| Definition, p. 186 | equilibrium | `BJEquilibrium` |
| (6.7.6)–(6.7.7), p. 186 | the guess `p̲ = q̂p̃`, `G` | `bjF`, `bjG`, `bjF_strictMonoOn`, `bjF_pl`, `bjF_pt`, `eq_6_7_7` |
| p. 186 | `Q(p) = p̃q̂/p` | `eq_6_7_8` |
| (6.7.8), p. 187 | `pQ(p) = q̂p̃`, indifference | `eq_6_7_8`, `bj_profit_max` |
| fn 17, p. 186 | choose `c` by (6.7.3) | `bj_equilibrium` (with `c > 0`) |
| §6.7.5, p. 187 | special cases `q = 1`, `q = 0`, `q ∈ (0, 1)` | `bj_case_q1`, `bj_case_q0`, `bj_case_interior` (correction 11) |

## §6.8 Jovanovic's matching model

| Source | Claim | Lean |
| --- | --- | --- |
| (6.8.1)–(6.8.2), p. 190 | Gaussian posterior `N(m₀, σ₁²)`, `σ₁² = K₀σ_u²` | `eq_6_8_2` |
| (6.8.3), p. 190 | `y ∼ N(µ, σ₀² + σ_u²)`, `m₀ ∼ N(µ, K₀σ₀²)` | `jov_law_y`, `eq_6_8_3` |
| p. 190 | `K₀σ₀² < σ₀²` | `jov_var_lt` |
| (6.8.4), p. 191 | `J` | `jovJ`, `eq_6_8_4` |
| (6.8.5), p. 191 | `θ̄/(1 − β) = βQ` | `eq_6_8_5` |
| (6.8.6), p. 192 | `V` Bellman equation | `jovA`, `jovV` |
| p. 192 | both terms increasing in `m₀` | `jov_A_strictMono` (`gs_mono`, `jov_J_mono`) |
| (6.8.7), p. 192 | reservation form | `eq_6_8_7` |
| (6.8.8), p. 192 | `m̄₀` equation | `eq_6_8_8` (existence and uniqueness) |
| (6.8.9), p. 193 | intermediate step | proved directly within `eq_6_8_11` |
| (6.8.10), p. 193 | identity | `eq_6_8_10` |
| (6.8.11), p. 193 | `θ̄ − m̄₀ = β/(1 − β)∫_{θ̄}(θ′ − θ̄)dF` | `eq_6_8_11` |
| (6.8.12), p. 193 | `θ̄ > m̄₀` | `eq_6_8_12` (`gs_posPart_pos`) |
| (6.8.13), p. 194 | `Q = ∫V dG` | `jovPhi`, `jovPhi_contracting`, `jovQ` |
| (6.8.14)–(6.8.17), p. 194 | the system | `eq_6_8_14_17` |
| p. 194 | single functional equation `V = TV` | `jovT`, `jovT_apply` |
| p. 195 | Blackwell's conditions (1), (2) | `jov_T_mono`, `jov_T_disc` |
| p. 195 | "unique continuous solution" | `jovVstar`, `jov_T_fixed`, `jov_T_unique`; unbounded `jov_Vstar_unbounded`; weighted-norm contraction `jov_T_weighted`, `jov_rho_lt_one`, `jov_T_iterate` (decision 5; correction 12) |
| Lipschitz and `Q`-dependence | auxiliary | `jov_J_lip`, `jov_J_Q`, `jov_A_lip`, `jov_A_Q`, `jov_V_Q`, `jov_V_lip` |
| Gaussian smoothing | auxiliary | `gs_integrable_id`, `gs_integrable_lip`, `gs_lip_shift`, `gs_shift`, `gs_lip`, `gs_mono`, `gs_diff_le`, `gs_pos_of_volume`, `gs_pos_Ioi`, `gs_pos_Iio`, `gs_pos_Icc` |
| §6.8.2, p. 195 | acceptance, quit and stay probabilities | `jovP`, `jovStat_cond_law`, `jovStat_accept_split`, `jovStat_rect_pos`, `jovStat_quit_pos`, `jovStat_stay_pos` |
| (6.8.18)–(6.8.19), p. 195–196 | `w̄₂ > w̄₁` | `eq_6_8_18_19` (`jovStat_mean_theta`, `jovStat_condMean_lt`) |
| p. 196 | quits only after the first period | `eq_6_8_5` (`J(θ) = θ/(1 − β)` for `θ ≥ θ̄`) |
| p. 196–197 | quit probability decreasing in `m₀` | `jovStat_quit_antitone` |
| p. 197 | combining with firing | narrative, not formalised |

## §6.9 A longer horizon version

| Source | Claim | Lean |
| --- | --- | --- |
| (6.9.1a)–(6.9.1c), p. 197–198 | Kalman filter | `lhSigma`, `lhGain`, `lhMean`, `lh_sigma_pos`, `lh_mean_closed` |
| p. 198 | `m_{t+1} | yᵗ ∼ N(m_t, K_{t+1}Σ_{t+1})`, `θ | yᵗ ∼ N(m_t, Σ_{t+1})` | `lh_var_decomp`, `lh_var_coe`, `lhVar` |
| (6.9.2)–(6.9.4), p. 198 | Bellman equations | `lhW`, `lhW_succ`, `lhW_props` |
| (6.9.5), p. 198 | `Q = ∫v₀ dF` | `lhQmap`, `lh_Qmap_contracting` |
| (6.9.6), p. 198 | reservation wages `m̄_t` | `eq_6_9_6` (`lh_root`); `m̄_{T+1} = θ̄`: `eq_6_8_5` (correction 13) |
| p. 199 | algorithm a–e | `lh_algorithm` (correction 13) |
| p. 199 | `(Σ_{t+1})⁻¹ = (σ_u²)⁻¹ + (Σ_t)⁻¹`, `Σ_{t+1} < Σ_t`, `Σ_t → 0` | `lh_sigma_inv`, `lh_sigma_closed`, `lh_sigma_strictAnti`, `lh_sigma_tendsto` (correction 13) |
| p. 199 | `T = ∞`: time-invariant policy `m(σ²)`; truncation strategy | not formalised (the infinite-horizon policy is asserted without argument; the truncation is numerical) |

## §6.10 Concluding remarks

Narrative, not formalised.

## Appendix 6.A

| Source | Claim | Lean |
| --- | --- | --- |
| 6.A.1, p. 201 | `v = max{w̃/(1 − β), βPv}` | `appxT`, `appx_contracting` |
| 6.A.1, p. 201 | reservation form under positive serial correlation | iid case `appx_iid_reservation`; false in general: `appx_counterexample` (`appxW`, `appxP`, `appxVex`; correction 14) |
| (6.A.1), p. 202 | tridiagonal `P_t` | `eq_6_A_1` |
| (6.A.2a)–(6.A.2b), p. 202 | Bellman equations | `eq_6_A_2b` (the `v_{T+1}` equation; (6.A.2a) is a backward recursion of the same form, solved numerically in the text) |
| p. 203 | `δ_k`, `γ_k`, mean wages | `appxDelta`, `appx_delta`, `appx_gamma` |
| p. 204 | separation probabilities | `appx_separation` |
| Figs. 6.A.1–6.A.3, pp. 205–206 | numerical examples | numerical, not formalised |

## Exercises

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 6.1, pp. 204–206 | Bellman equation with no-offer probability | `ex61Law`, `ex61_integral`, `ex61_integrable`, `exercise_6_1`; reservation equation `exercise_6_1_reservation`; `w̄` falls with the no-offer probability `exercise_6_1_mono` |
| Exercise 6.2(a), p. 206 | Bellman equation, two offers | `ex62Law`, `ex62_integral`, `ex62_integrable`, `ex62_integral_mono`, `exercise_6_2_a` |
| Exercise 6.2(b), p. 207 | higher reservation wage | `exercise_6_2_b` (weak; `ex_wstar_le_of_posPart_le`); not strict `exercise_6_2_b_not_strict` (correction 16) |
| Exercise 6.3, p. 207 | random number of offers | `ex63Law`, `ex63_apply`, `exercise_6_3_cdf` (c.d.f. `∑ πₙFⁿ`), `ex63_integral`, `exercise_6_3` |
| Exercise 6.4(a), p. 207 | Bellman equation `v(w, n)` | `ex64T`, `ex64_contracting`, `ex64Q`, `exercise_6_4_a` |
| Exercise 6.4(b), p. 207 | reservation wage `w̄(n)` | `exercise_6_4_b` |
| Exercise 6.5, p. 208 | choosing the number of offers | `ex65T`, `ex65_contracting`, `exercise_6_5` (finite menu) |
| Exercise 6.6(a)–(c), pp. 208–209 | Nash and planner search, underinvestment | `exercise_6_6_a`, `exercise_6_6_b`, `exercise_6_6_c` (correction 21) |
| Exercise 6.7, p. 209 | constant hours, reservation property | `ex67U`, `ex67_bdd`, `exercise_6_7_hours`, `exercise_6_7_reservation` |
| Exercise 6.8, pp. 209–210 | Bellman equation, growth lowers `w̄` | `exercise_6_8_accept`, `exercise_6_8`, `exercise_6_8_mono` (needs `c > 0`; correction 17); linear acceptance values `exScale`, `exScale_measurable`, `exScale_integral`, `exScale_integrable`, `exLinVal`, `exLinRes`, `ex_lin_val_eq`, `ex_lin_bellman`, `ex_lin_reservation_iff`, `ex_lin_root`, `ex_lin_antitone`, `ex_lin_const` |
| Exercise 6.9, p. 210 | two-period reservation wages, decreasing | `exercise_6_9` (correction 18) |
| Exercise 6.10(a), p. 210 | equal at `T`, `T − 1` | `ex610a`, `ex610a_pos`, `ex610R`, `exercise_6_10_a` |
| Exercise 6.10(b), p. 210 | higher for `t ≤ T − 2` | `exercise_6_10_b` (`ex_mps_max_le`, `ex610_scale`) |
| Exercise 6.10(c), pp. 210–211 | differs at `T − 1` with `c > 0` | `exercise_6_10_c` (explicit spread; correction 18) |
| Exercise 6.11(a), p. 211 | reservation wage independent of `e`, effort condition | `ex611E`, `exercise_6_11_a_employed`, `exercise_6_11_a_accept`, `exercise_6_11_a_foc` |
| Exercise 6.11(b), p. 211 | `a` lowers `w̄`, raises effort | `exercise_6_11_b`, `exercise_6_11_b_effort` (`U` fixed; correction 22) |
| Exercise 6.11(c), p. 211 | `t` has the opposite effect iff `w̄ > a` | `exercise_6_11_c` |
| Exercise 6.12, pp. 211–212 | `w̄(ε)` increasing | `ex612A`, `ex612T`, `ex612_integrable`, `ex612_contracting`, `exercise_6_12` |
| Exercise 6.13, pp. 212–213 | Bellman equation with assets | `ex613C`, `exercise_6_13_mono`, `exercise_6_13_disc` (operator form) |
| Exercise 6.14(a)–(c), p. 213 | time-varying reservation wages, hazard | `exercise_6_14_a`, `exercise_6_14_b`, `exercise_6_14_c` |
| Exercise 6.14(d)–(e), pp. 213–214 | quits: Bellman equations, three reservation wages | `ex614g`, `ex614S`, `ex614g_integrable`, `ex614g_lip`, `ex614_contracting`, `exercise_6_14_d`, `exercise_6_14_e` (`w^{u+} ≤ w^{u1} ≤ wᵉ = (1 − β)A`; where `w^{u1}` lies otherwise depends on parameters, as the book says) |
| Exercise 6.15, p. 214 | seasons I | `ex615S`, `ex615_contracting`, `exercise_6_15` |
| Exercise 6.16, pp. 214–215 | seasons II | `ex616D`, `ex616D_pos`, `ex616Je`, `ex616Jo`, `exercise_6_16_a`, `ex616S`, `ex616_contracting`, `ex_affine_iff`, `exercise_6_16_b` |
| Exercise 6.17(a), p. 215 | two-armed bandit Bellman equation | `ex617_row`, `ex617T`, `ex617_contracting`, `exercise_6_17_a` |
| Exercise 6.17(b), p. 216 | new worker | `ex617Ta`, `ex617a_contracting`, `exercise_6_17_b` (`v_b` symmetric) |
| Exercise 6.18(a)–(b), p. 216 | Bellman equation, acceptance rule | `exercise_6_18_a`, `exercise_6_18_a_foc`, `exercise_6_18_b` |
| Exercise 6.18(c), p. 216 | Matlab program | numerical, not formalised |
| Exercise 6.19(a), p. 217 | Bellman, reservation form, equation for `w*` | `exercise_6_19_a` (from `eq_6_3_1`, `eq_6_3_2`, `eq_6_3_3`) |
| Exercise 6.19(b), p. 217 | value iteration, rate `β` | `ex619_fixed`, `exercise_6_19_b` |
| Exercise 6.19(c), p. 217 | policy improvement, locally quadratic | `ex619V`, `exercise_6_19_c_eval`, `ex619k`, `ex619_max_split`, `exercise_6_19_c_newton`, `ex619_k_deriv`, `exercise_6_19_c` (correction 20) |
| Exercise 6.20, p. 217 | `F_α` | `ex620U`, `ex620U_prob`, `ex620U_integral`, `ex620T`, `ex620T_measurable`, `ex620T_mono`, `ex620T_bound`, `ex620Law`, `ex620Law_integral`, `ex620Law_integrable`, `ex620_vol`, `exercise_6_20_cdf`, `ex620_uniform_cdf` |
| Exercise 6.20(a), p. 218 | reservation wage | `exercise_6_20_a` |
| Exercise 6.20(b), p. 218 | `α = .3` has the higher `w̄` | `ex620_key`, `ex620_posPart_le`, `exercise_6_20_b` (weak) |
| Exercise 6.20(c), p. 218 | who finds a job more quickly | not formalised (asks for an expectation; the acceptance probabilities are not ordered without parameter values) |
| Exercise 6.21(a), p. 218 | reservation price, `c = ∫_{B̲}^{p̃} F` | `exercise_6_21_a`, `ex621_lip`, `exercise_6_21_exists`, `exercise_6_21_unique`, `exercise_6_21_cdf` |
| Exercise 6.21(b), p. 218 | expected price net of costs `= p̃` | `exercise_6_21_b` |
| Exercise 6.22, pp. 218–219 | reclassification and quits | `ex_abs_integral_sub_le`, `ex622G`, `ex622_contracting`, `exercise_6_22_a`, `exercise_6_22_bc`, `exercise_6_22_d` |
| Exercise 6.23, p. 219 | career ladder | `exercise_6_23_a`, `exercise_6_23_a_unique`, `exercise_6_23_b`, `exercise_6_23_c` (part d: no decision) |
| Exercise 6.24(a), (c), pp. 219–220 | Bellman equations, algorithm | `ex624U`, `ex624T`, `ex624U_lip`, `ex624_contracting`, `exercise_6_24` (finite wage grid) |
| Exercise 6.24(b), p. 220 | might employed workers quit? | the quit rule `S(k, i) < U(i)` is in `exercise_6_24`; whether quits occur is qualitative and not formalised |
| Exercise 6.25(a), p. 220 | Bellman equation | `ex625T`, `ex625_contracting`, `exercise_6_25_a` |
| Exercise 6.25(b), p. 220 | reservation property? | no: `exercise_6_25_b`, `ex625_not_monotone` (correction 19) |
| Exercise 6.25(c)–(d), p. 221 | numerical solutions | exact solutions `ex625P`, `ex625w`, `ex625v95`, `ex625v99`, `ex625P_stoch`, `exercise_6_25_c`, `exercise_6_25_d` |
| Exercise 6.25(e), p. 221 | discussion | not formalised (narrative; the two policies are in `exercise_6_25_b`, `exercise_6_25_d`) |
| Exercise 6.26(a), p. 221 | structure of `P` | `ex626State`, `exercise_6_26_a` |
| Exercise 6.26(b)–(c), p. 222 | invariant distribution, ergodicity | `ex626P`, `exercise_6_26_b`, `exercise_6_26_c` (correction 23) |
| Exercise 6.26(d), p. 222 | estimation from panel data | not formalised (estimation) |
| Exercise 6.27(a), p. 222 | Bellman equation | `ex627A`, `ex627A_diff`, `ex627_absorb`, `ex627_contracting`, `ex627M`, `ex627M_eq`, `ex627M_lip`, `ex627M_lipschitz`, `ex627Phi`, `ex627Phi_contracting`, `ex627R`, `ex627V`, `exercise_6_27_a` |
| Exercise 6.27(b), p. 222 | optimal policy | `exercise_6_27_b` |
| Shared tools | comparison of reservation wages, Lipschitz integrals | `ex_wstar_le_of_posPart_le`, `ex_integral_max_lip`, `ex62_measurable` |
