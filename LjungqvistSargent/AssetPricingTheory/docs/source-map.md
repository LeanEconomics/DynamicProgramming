# Source map: Ljungqvist and Sargent, Chapter 13 (Asset Pricing Theory)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 13, printed pp. 503–548. All Lean names are in the namespace
`LS.AssetPricingTheory`. Results used from dependencies are marked with their project:
Sargent–Stachurski `StochasticDiscounting` (namespace `SargentStachurski.StochasticDiscounting`,
reached through AKMM's `AssetPrices`), AKMM `AssetPrices` (`AKMM.AssetPrices`), SLP
`MathematicalPreliminaries` (`StokeyLucasPrescott.MathematicalPreliminaries`) and
`LSCompleteMarkets` (`LS.CompleteMarkets`). Departures and printed errors are in
[corrections](corrections.md).

## Tools

| Source | Claim | Lean |
|---|---|---|
| p. 506 | `E xz = Ex Ez + cov(x, z)` | `apb_E`, `apb_cov`, `apb_E_mul_eq_add_cov`, `apb_cov_const_left`, `apb_cov_const_right`, `apb_cov_degenerate` |
| — | `x ≥ βPx` ⇒ `x ≥ 0` (stochastic `P`) | `apb_nonneg_of_le_mulVec` |
| — | `|(βP)ᵏv| ≤ βᵏ max|v|`, `(βP)ᵏv → 0` | `apb_abs_pow_mulVec_le`, `apb_tendsto_pow_mulVec` |
| — | sup-distance contractions on `ℝ^X`: unique fixed point, iteration converges | `apb_exists_unique_fixed` |
| p. 523 | Jensen: `E(y)E(y⁻¹) > 1` for nondegenerate `y > 0` | `apb_jensen_inv_identity`, `apb_jensen_inv`, `apb_jensen_inv_le` |

## §13.1–§13.3 Euler equations and martingale theories

| Source | Claim | Lean |
|---|---|---|
| §13.1 | Introduction | narrative, not formalised |
| (13.2.1)–(13.2.3) | The household's problem | `eu_obj` |
| (13.2.4) | Bond Euler equation | `eq_13_2_4` |
| (13.2.5) | Equity Euler equation | `eq_13_2_5` |
| (13.2.6)–(13.2.7) | Transversality conditions are necessary | not formalised (the text cites Benveniste–Scheinkman and Brock); used as hypotheses (`eu_bubble_violates_tvc`, and (13.10.10)-type hypotheses of `eq_13_10_9`, `eq_13_10_13`, `eq_13_10_14`) |
| p. 505 | Heuristic for the TVC | narrative, not formalised |
| (13.3.1) | Hall: `Eₜu'(cₜ₊₁) = (βR)⁻¹u'(cₜ)` | `eq_13_3_1` |
| p. 506 | CRRA form `(βR)⁻¹ = Eₜ(cₜ₊₁/cₜ)^{−γ}` | `eq_13_3_1_crra` |
| fn. 5 | Granger causality | narrative, not formalised |
| (13.3.2) | Risk-adjusted stock Euler equation | `eq_13_3_2` |
| (13.3.3) | Risk neutrality: `Eₜβ(yₜ₊₁ + pₜ₊₁) = pₜ` | `eq_13_3_3` |
| (13.3.4) | The solutions are fundamental plus `ξₜβ^{−t}`, `ξ` a martingale | `eu_Solves`, `eq_13_3_4` |
| p. 507 | Bubbles exist; excluded in equilibrium | `eu_bubble_solves`, `eu_bubble_violates_tvc` |

## §13.4 Equivalent martingale measure

| Source | Claim | Lean |
|---|---|---|
| (13.4.4) | `R⁻¹(s) = βΣu'(c')/u'(c)π` | `emm_Rinv`, `emm_Rinv_pos` |
| (13.4.5a) | `π̃` is a transition density | `emm_twist`, `eq_13_4_5a` |
| p. 509 | `π̃` is equivalent to `π` | `emm_twist_pos_iff` |
| (13.4.5b) | Two-step twisted density | `eq_13_4_5b` |
| (13.4.1)–(13.4.3) | Risk-neutral form of the pricing recursion | `eq_13_4_2`, `eq_13_4_3` |
| fn. 7 | Cum- vs ex-dividend | definitional |
| fn. 8 | EMM ⇒ positive SDF, no arbitrage | narrative, not formalised (cf. AKMM `riskNeutral_pos`) |
| fn. 9 | Likelihood ratio is a martingale (index corrected) | `fn9_one_step`, `fn9_martingale` |
| (13.4.6a)–(13.4.6c) | `a_t = Ẽ_t[R_t⁻¹⋯R_{T−1}⁻¹a_T]` | `emm_disc`, `eq_13_4_6` |
| (13.4.7)–(13.4.8) | Deflated price is a `π̃`-martingale | `eq_13_4_8` |
| (13.4.9) | `Ẽ[a(s')|s] = R(s)[a(s) − d(s)]` | `eq_13_4_9` |
| (13.4.10) | European call price (discount corrected) | `eq_13_4_10`, `eq_13_4_10_printed_counterexample` |
| p. 510 | Black–Scholes | continuous time, not formalised |

## §13.5–§13.7 Lucas's tree

| Source | Claim | Lean |
|---|---|---|
| §13.5, steps 1–3 | Representative-agent construction | narrative; implemented by `c = y` |
| (13.5.1) | `u'(yₜ)Rₜ⁻¹ = Eₜβu'(yₜ₊₁)` | `eq_13_5_1` |
| (13.5.2) | Share-price Euler equation | `lt_IsPrice` |
| (13.6.1) | Iterated Euler equation with bubble term | `eq_13_6_1` |
| (13.6.2) | No bubbles: price = discounted dividends | `eq_13_6_2`, `eq_13_6_2_kernel` |
| p. 513 | TVC + market clearing kill the bubble | `eq_13_6_2` (the bubble term vanishes in finite states), `eu_bubble_violates_tvc` |
| (13.6.3) | `pₜ = p(sₜ)` | built into the Markov formulation (`lt_IsPrice`) |
| fn. 12 | Bubbles in OLG | narrative (see Chapter 9), not formalised |
| (13.7.1) | Log utility: `p = βy/(1 − β)` | `eq_13_7_1`, `eq_13_7_1_series` |
| (13.7.2) | `v = α + βPv` | `lt_alpha`, `eq_13_7_2` |
| (13.7.3) | `v = (I − βP)⁻¹α`, unique | `eq_13_7_3`, `lt_price_exists` |
| p. 515 | `v = (I + βP + β²P² + ⋯)α` | `lt_price_series` |
| fn. 13 | `ρ(βP) = β`, Neumann series | `fn13_specRad`, `fn13_neumann` (via S–S `specRad_eq_of_rowsum_eq`, `neumann_series`) |
| (13.7.4) | Growth price-dividend ratio | `eq_13_7_4_step` (AKMM `mp_pd_step`), `lt_growthA`, `eq_13_7_4`, `lt_growth_unique` (S–S `isPDRatio_iff`), `lt_growth_iff` (S–S Exercise 6.3.1), `lt_growth_rowsum` |

## §13.8 Term structure

| Source | Claim | Lean |
|---|---|---|
| (13.8.1)–(13.8.4) | Budget and first-order conditions with two bonds | the FOCs are (13.2.4)'s (`eq_13_2_4`); not separately formalised |
| (13.8.5) | `R₁⁻¹` | `ts_Rinv`, `eq_13_8_5` |
| (13.8.6) | `R₂⁻¹` by iterated expectations | `eq_13_8_6` |
| (13.8.7) | `R_j⁻¹ = βʲEₜu'(s_{t+j})/u'(sₜ)` | `ts_Rinv`, `eq_13_8_7_rec` |
| (13.8.8) | Yields to maturity | `eq_13_8_8` |
| p. 518 | i.i.d. yield relation | `ts_iid_pow`, `ts_iid_yield_rel` |
| p. 518 | Upward sloping when `u'(sₜ) < Eu'(s)` | `ts_iid_upward` |
| (13.8.9) | Expectations hypothesis + covariance premium | `eq_13_8_9` |
| p. 518 | Special cases: linear utility, no uncertainty | `ts_expectations_linear`, `ts_expectations_certain` |

## §13.9 State-contingent prices

| Source | Claim | Lean |
|---|---|---|
| (13.9.1) | `Qⱼ(s'|s) = βʲu'(s')/u'(s)fʲ` | `sc_Q`, `sc_Q_sum` |
| (13.9.2) | Chapman–Kolmogorov | `eq_13_9_2`, `sc_Q_succ` |
| (13.9.3) | Crop insurance price | `sc_qα`, `sc_prob` |
| (13.9.4) | Factorisation | `eq_13_9_4` |
| p. 520 | Risk-neutral case | `eq_13_9_4_neutral` |
| p. 520 | Premium over actuarially fair price | `sc_insurance_premium`, `sc_insurance_premium_le` |
| (13.9.5) | `1 = β/u'(sₜ)E[u'(sₜ₊₁)Rₜ(α)]` | `eq_13_9_5` |
| (13.9.6)–(13.9.7) | Lottery price, no risk premium | `eq_13_9_7` |
| (13.9.8)–(13.9.10) | Modigliani–Miller | `sc_summable`, `eq_13_9_10`, `sc_modigliani_miller` |
| (13.9.11) | Unified Euler equation `Em R = 1` | the Euler equations of `eq_13_9_12`–`eq_13_9_13` (closed forms); not separately formalised |
| (13.9.12) | Bond price under log/i.i.d. | `sc_iid`, `sc_logiid_Q`, `eq_13_9_12` |
| (13.9.13) | Share price under log/i.i.d. | `eq_13_9_13`, `sc_one_sub_pos` |
| p. 523 | Share price falls with `B`, `r`, `N` | `sc_share_price_decreasing` |
| (13.9.14) | Equal expected capital gains | `eq_13_9_14` |
| (13.9.15) | Bond return below tree return | `eq_13_9_15` |
| (13.9.16) | Equity return above tree return | `eq_13_9_16` |
| p. 524 | Equity return rises with leverage | `sc_equity_return_mono` |

## §13.10 Government debt

| Source | Claim | Lean |
|---|---|---|
| (13.10.1)–(13.10.3) | Equilibrium prices with `c = y − g` | `lt_IsPrice`, `ts_Rinv`, `sc_Q` with `u'(y − g)`; independent of taxes by construction |
| (13.10.4) | `q^t_{t+j}` as a product of `Q₁`'s | `ric_PV`, `ric_PV_succ` |
| (13.10.5)–(13.10.7) | Government budget | hypothesis `hb`/`hgov` of `eq_13_10_8`, `eq_13_10_9` |
| (13.10.6) | Safe debt: `Σ Q b = b/R₁` | `eq_13_10_6` |
| (13.10.8) | One substitution | `ric_iterate`, `eq_13_10_8` |
| (13.10.9)–(13.10.10) | PV budget under the TVC | `eq_13_10_9`, `eq_13_10_9_split` |
| fn. 17 | Second equality by exchanging integrals | `ric_PV_markov` |
| p. 528 | Positive debt needs a future surplus | `ric_PV_nonpos`, `ric_surplus_somewhere` |
| fn. 18 | Dynamic inefficiency, Chapter 9 | narrative, not formalised |
| (13.10.11)–(13.10.12) | Household budget, arbitrage | `eq_13_10_12` |
| (13.10.13) | Consolidated household budget | `ric_iterate_le`, `eq_13_10_13` |
| (13.10.14) | Budget set independent of financing | `eq_13_10_14` |
| fn. 19 | History-independent consumption | `fn19_history_independent` |
| p. 530 | Ricardian Proposition | `eq_13_10_14`, `ric_equilibrium_budget` |
| (13.10.15) | Discounting surpluses: risk-free rate + covariance | `eq_13_10_15` |
| (13.10.16) | `βʲEₜu'(c)c → 0` | hypothesis of `eq_13_10_17`; holds for CRRA/log (`fn20_crra`, `fn20_log`) |
| fn. 20 | Bounded utility ⇒ (13.10.16) (gap) | `fn20_concave`, `fn20_counterexample`, `fn20_crra_identity`, `fn20_crra`, `fn20_log` |
| (13.10.17)–(13.10.18) | Bohn's TVC | `bohn_E_one`, `bohn_PV_smul`, `bohn_PV_sdf`, `eq_13_10_17_identity`, `eq_13_10_17` |
| p. 532 | `R_j = R₁^j` under i.i.d. growth | `bohn_PV_iid`, `bohn_Rinv_pow` |
| (13.10.19) | Trichotomy of discounted expected debt | `bohn_E_growth`, `eq_13_10_19_identity`, `eq_13_10_19` |
| Fig. 13.10.1 | `R₁(γ, σ)`; the two opposing effects | `fig_R1`, `fig_13_10_1_neutral`, `fig_13_10_1_certain`, `fig_13_10_1_below`; the surface itself is numerical, not formalised |
| fn. 21 | Dynamic inefficiency in stochastic economies | narrative, not formalised |
| (13.10.20) | Expected surpluses and their sign | `eq_13_10_20_budget`, `eq_13_10_20`, `eq_13_10_20_sign` |
| p. 534 | Sum of covariance terms positive | `bohn_initial`, `bohn_cov_sum_pos` |
| p. 535 | Empirical literature | narrative, not formalised |

## Appendix 13.A Harrison–Kreps

| Source | Claim | Lean |
|---|---|---|
| p. 535 | Beliefs `Pₐ`, `P_b`, dividend | `hk_Pa`, `hk_Pb`, `hk_d`, `hk_val` |
| p. 536 | Invariant distributions | `hk_invariant` |
| §13.A.1 | Temporary/long-run optimism | `hk_optimism` |
| fn. 23 | No equilibrium without short-sale constraints | narrative, not formalised |
| (13.A.1) | Homogeneous-belief price | `eq_13_A_1` |
| (13.A.2)–(13.A.3) | HK equation; iteration converges | `hk_Tmax`, `hk_Tmax_mono`, `hk_Tmax_discount`, `hk_Tmax_contraction` (SLP `theorem_3_3`), `hk_shrink`, `hk_Tmax_fixed` |
| p. 538 | `p` exceeds every fundamental value | `hk_le_max_price`, `hk_table_bubble` |
| p. 538 | `p̂ₐ`, `p̂_b`; who sells when | `hk_table_phat` |
| (13.A.4) | Pessimistic price | `hk_Tmin`, `hk_Tmin_mono`, `hk_Tmin_discount`, `hk_Tmin_fixed` |
| p. 540 | `p̌` below `pₐ`, `p_b` | `hk_min_price_le`, `hk_table_bubble` |
| Table 13.A.1 | All six rows | `hk_table_pa`, `hk_table_pb`, `hk_table_p`, `hk_table_phat`, `hk_table_pcheck`, `hk_table_rounding` |
| pp. 540–541 | Scheinkman's interpretation; comparison with Blume–Easley | narrative, not formalised |

## Appendix 13.B Gaussian asset pricing

| Source | Claim | Lean |
|---|---|---|
| (13.B.1)–(13.B.3) | Linear Gaussian state | the moments `Ew = 0`, `Eww' = I` (hypotheses of `eq_13_B_11`) |
| (13.B.4)–(13.B.5) | `p₀ = EΣβᵗu'(cₜ)/u'(c₀)dₜ` | `eq_13_B_5` |
| (13.B.6)–(13.B.9) | Quadratic utility: `u'(c)d = s'S_f'S_ds` | `eq_13_B_9` |
| (13.B.10)–(13.B.11) | Lyapunov equations | `gau_quad_coord`, `gau_expand`, `gau_E_lin`, `gau_E_quad`, `gau_int_lin`, `gau_int_quad`, `eq_13_B_11`, `eq_13_B_11_sigma`; the series identity and uniqueness are not formalised (corrections 13) |
| fn. 26 | `dlyap.m`, `doublej.m` | Matlab, not formalised |

## Exercises

| Source | Claim | Lean |
|---|---|---|
| Ex 13.1(a) | One-step Arrow prices | `exercise_13_1_a`, `ex_Q` |
| Ex 13.1(b) | Two-step Arrow prices | `exercise_13_1_b` |
| Ex 13.1(c) | Tree price by the resolvent | `exercise_13_1_c` |
| Ex 13.1(d) | Call-option Bellman equation | `ex_callOp` |
| Ex 13.1(e) | Contraction | `exercise_13_1_e`, `exercise_13_1_e_unique` (weighted norm; corrections 14) |
| Ex 13.2(a) | Table for the first beliefs | `exercise_13_2_a` |
| Ex 13.2(b) | Table for the second beliefs | `exercise_13_2_b` |
| Ex 13.2(c) | Blackwell's conditions for `T` | `exercise_13_2_c` |
| Ex 13.3(a) | Consol Euler equation | `exercise_13_3_a` |
| Ex 13.3(b) | Consol price function and existence | `exercise_13_3_b`, `exercise_13_3_b_iff` |
| Ex 13.3(c) | Call option on the consol | `ex_option_shrink`, `ex_option_fixed`, `exercise_13_3_c` |
| Ex 13.3(d) | Put option on the consol | `exercise_13_3_d` |
| Ex 13.4(a) | Consumption growth | `ex_rpow_neg_iff`, `exercise_13_4_a` |
| Ex 13.4(b) | Geometric `X` | `exercise_13_4_b` |
| Ex 13.4(c) | Plan, budget, bond holdings | `exercise_13_4_c` |
| Ex 13.4(d) | Representative consumer | `exercise_13_4_d`, `exercise_13_4_d_cannot` |
| Ex 13.5(a) | Plan and Arrow holdings | `exercise_13_5_a_growth`, `exercise_13_5_a_euler`, `exercise_13_5_a_value` (LSCompleteMarkets `ls_eq_8_9_13_unique`), `exercise_13_5_a_budget` |
| Ex 13.5(b) | Representative consumer | `exercise_13_5_b` |
| Ex 13.2(a)–(b) | "compute a counterpart to Table 13.A.1" | the computation is replaced by exact verification of the solutions (uniqueness from `hk_Tmax_fixed`); no Matlab part |

## Beyond the text, deferred

None of the proposal's deferred items arises in Chapter 13.
