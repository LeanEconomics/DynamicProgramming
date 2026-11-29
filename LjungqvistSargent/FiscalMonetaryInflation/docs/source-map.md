# Source map: Ljungqvist and Sargent, Chapter 27 (Fiscal-Monetary Theories of Inflation)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 27, printed pp. 1123–1170. Lean names are relative to `LS.FiscalMonetaryInflation`;
names prefixed `LS.CredibleGovernmentI.` are from the dependency `LSCredibleGovernmentI`
(LS Chapter 24), and `Miao.DynamicGames.` from Miao's `DynamicGames`. Departures are in
[corrections](corrections.md).

## §27.1 The issues (pp. 1123–1124)

| Source | Claim | Lean |
| --- | --- | --- |
| §27.1, pp. 1123–1124 | Overview | not formalised: narrative |
| footnote 1, p. 1123 | With money's return equal to `R_t`, the transversality term is `m_{T+1}/p_0`; money held for ever is valueless | `st_footnote_1` |
| footnotes 2–3 | Citations | not formalised: narrative |

## §27.2 A shopping time monetary economy (pp. 1124–1132) — `ShoppingTime`

| Source | Claim | Lean |
| --- | --- | --- |
| (27.2.1)–(27.2.5), pp. 1124–1125 | Environment, shopping technology, Baumol–Tobin example | the primitives of the theorems below |
| (27.2.6)–(27.2.7), p. 1125 | Consolidated budget constraint | `eq_27_2_7` |
| (27.2.8), p. 1125 | `1 − R_m/R = i/(1 + i) ≥ 0`; bounded budget set iff `R_m ≤ R` | `eq_27_2_8`, `st_budget_bounded_iff` |
| footnote 4 | Households cannot issue money (`m ≥ 0`) | the constraint `0 ≤ m` of `st_budget_bounded_iff` |
| (27.2.9)–(27.2.12), p. 1126 | First-order conditions as derivatives of the Lagrangian | `st_lagrangian_deriv_c`, `st_lagrangian_deriv_l`, `st_lagrangian_deriv_b`, `st_lagrangian_deriv_m` |
| (27.2.13), p. 1126 | `λ_t = u_c − u_ℓH_c` | `eq_27_2_13` |
| (27.2.14), p. 1126 | Real interest rate | `eq_27_2_14` |
| (27.2.15), p. 1126 | Cost = benefit of real balances | `eq_27_2_15` |
| (27.2.16), p. 1127 | Money demand condition | `eq_27_2_16` |
| (27.2.17), p. 1127 | `F(c, R_m/R)` increasing in both arguments (implicit function rule) | `stGm`, `stGc`, `stGρ`, `st_Gm_pos`, `st_Gρ_neg`, `st_Gc_nonpos`, `eq_27_2_17_signs`; without derivatives `st_zero_mono`, `eq_27_2_17_mono`, instance `st_moneyDemand_instance` (corrections 6) |
| (27.2.18), p. 1127 | Government budget constraint | `stGovBC` |
| §27.2.3, p. 1128 | Definitions of a price system and an equilibrium | the hypotheses of `st_equilibrium_iff` (government side); household side `eq_27_2_13`–`eq_27_2_16` |
| (27.2.19)–(27.2.21), pp. 1128–1129 | Stationary policy and equilibrium; `R = β⁻¹` | `eq_27_2_21` |
| (27.2.22), p. 1129 | Stationary seigniorage equation | `eq_27_2_22` |
| footnote 5, p. 1129 | Seigniorage `f(R_m)(1 − R_m)` | `st_footnote_5` |
| (27.2.23), p. 1130 | Initial price level | `eq_27_2_23` |
| §27.2.7, p. 1130 | (27.2.22)–(27.2.23) determine `(R_m, p_0)` recursively | `st_equilibrium_iff` |
| Figs 27.2.1–27.2.2, parametric example, footnote 6 | Numerical curves for `(β, δ, α, c) = (0.96, 0.7, 0.5, 0.4)`; zero money for `R_m < 0.15` | not formalised: numerical figures |

## §27.3 Ten monetary doctrines (pp. 1132–1143) — `Doctrines`

| Source | Claim | Lean |
| --- | --- | --- |
| §27.3.1, p. 1132 | Quantity theory: scaling `M_0` scales prices and money, `R_m` unchanged | `doc_paths_scale`, `doc_quantity_theory` |
| §27.3.2, p. 1132 | Multiple roots of (27.2.22); select the highest | `docRoots`, `doc_high_root_exists`, `doc_quad_root_iff`, `doc_quad_high`, `doc_quad_low` |
| §27.3.2, pp. 1132–1133 | Highest root: larger deficit lowers `R_m`; lower root perverse | `doc_above_high_root`, `doc_high_root_anti`, `doc_lower_root_perverse` (corrections 7) |
| footnote 7, p. 1132 | Adaptive-dynamics defence of the selection | not formalised: cites Chapter 9 and other work |
| §27.3.3, p. 1133 | Zero inflation iff `B = R(τ − g)/(R − 1) = ∑ R⁻ᵗ(τ − g)` | `doc_zero_inflation` |
| §27.3.4, pp. 1133–1134 | Unpleasant monetarist arithmetic: `R_m` falls; `p_0` either way | `doc_uma_Rm`, `doc_uma_p0_ambiguous` (corrections 8) |
| (27.3.1), p. 1134 | Neutral open market operation | `eq_27_3_1`, `doc_neutral_omo` |
| footnote 8 | Central banks do not set taxes | not formalised: narrative |
| §27.3.6, p. 1135 | Any `R_m ∈ (1, β⁻¹)` by a surplus; satiation needs `R_m = R` | `doc_friedman_surplus`, `doc_friedman_satiation` |
| §27.3.7, pp. 1135–1136 | Legal restrictions raise the highest root | `doc_legal_restrictions`; welfare discussion not formalised (narrative) |
| footnote 9 | U.S. Civil War bank notes | not formalised: narrative |
| (27.3.2), p. 1137 | One big open market operation | `eq_27_3_2`, `doc_obomo_first_term_pos`, `doc_obomo_needs_lending` |
| p. 1137 | Example `g − τ = 0 = g + B_0 − τ_0`: `M_0/p_0 > 0`, `→ 0` as `R_m → R`, `B/R ≈ −M_1/p_0` | `doc_obomo_example`, `doc_obomo_limit` (corrections 9) |
| footnote 10 | Paal's Hungarian episode | not formalised: narrative |
| (27.3.3), p. 1139 | `B/R` as the present value of surpluses including seigniorage | `eq_27_3_3` |
| (27.3.4), p. 1139 | The fiscal theory's price level equation | `eq_27_3_4`, `doc_ftpl_unique` |
| (27.3.5), p. 1139 | `M_1/p_0 = f(R_m)` | `eq_27_3_5` |
| p. 1139 | Pegging `i` pegs `R_m` | `doc_peg` |
| footnote 11, p. 1139 | Homogeneity and indeterminacy | not formalised: narrative ("will will" typo, corrections 2) |
| p. 1140, footnote 12 | Critiques of the Sims–Woodford assumptions | not formalised: narrative |
| §27.3.10, p. 1141 | Equal returns imply a constant exchange rate | `doc_kw_e_constant` |
| (27.3.6)–(27.3.7), p. 1141 | World money market; government budgets | `eq_27_3_7` |
| (27.3.8), p. 1141 | Kareken–Wallace: every `e > 0` is an equilibrium | `eq_27_3_8` |
| footnote 13 | German monetary unification | not formalised: narrative |
| (27.3.9)–(27.3.11), p. 1142 | Seigniorage targets; `x₁ + x₂ = f(R_m)(1 − R_m)` | `eq_27_3_9`, `eq_27_3_10` |
| (27.3.12), p. 1142 | `e = M_{10}x₂/(M_{20}x₁)` determinate | `eq_27_3_12` |
| pp. 1142–1143 | Zero targets: indeterminate | `doc_kw_zero_seigniorage` |

## §27.4 An example of exchange rate (in)determinacy (pp. 1143–1147) — `Sunspot`

| Source | Claim | Lean |
| --- | --- | --- |
| (27.4.1)–(27.4.2), p. 1143 | Symmetric countries; `−τ_i = x_i` | `eq_27_4_2` |
| p. 1144 | Sunspot with `e ∈ {0, 1, ∞}`, probabilities `1/3` | `sunEndow` (states `0, 1, 2`) |
| §27.4.1, pp. 1144–1145 | Trading after the sunspot favours the valued currency | `sunEndow`, `sun_endow_clear` |
| §27.4.1, pp. 1144–1145, footnote 15 | Complete markets before the sunspot: perfect pooling `y/2` | `sun_pooling_budget`, `sun_pooling_optimal`, `sun_pooling_dominates` (corrections 10) |
| §27.4.2, p. 1145 | Targets `x₁ = x₂ = (1/2)f(1/(1+ε))(1 − 1/(1+ε))` force `e = 1` | `sun_ftpl_targets`, `sun_ftpl_e_one`, `sun_ftpl_worthless` |
| pp. 1145–1146 | Kocherlakota–Phelan critique | not formalised: narrative |
| §27.4.3, footnote 16 | Bassetto's game-theoretic view, Atkeson et al. | not formalised: narrative (cites external models) |

## §27.5 Optimal inflation tax: the Friedman rule (pp. 1148–1152) — `FriedmanRule`

| Source | Claim | Lean |
| --- | --- | --- |
| (27.5.1)–(27.5.2), p. 1148 | Technology and time constraint | the hypotheses `htime`, `n ≥ 0` of `theorem_27_5_friedman` |
| (27.5.3), p. 1148 | `H(c, m̂) = cᵛH(1, m̂/c)` and its partial derivatives | `fr_H_deriv_c`, `fr_H_deriv_m` |
| (27.5.4), p. 1148 | Euler's identity | `eq_27_5_4` |
| (27.5.5), p. 1149 | Satiation at `ψc` | `eq_27_5_5` |
| (27.5.6)–(27.5.7), p. 1149 | Present-value budget from flow constraints and transversality | `fr_flow_consolidate`, `eq_27_5_6` |
| (27.5.8a–c), p. 1149 | Household first-order conditions | `fr_hh_deriv_c`, `fr_hh_deriv_l`, `fr_hh_deriv_m` |
| (27.5.9)–(27.5.11), p. 1150 | Consequences of the first-order conditions | `eq_27_5_9`, `eq_27_5_10`, `eq_27_5_11` |
| (27.5.12), p. 1150 | Implementability condition | `fr_impl_term`, `eq_27_5_12` |
| (27.5.13), p. 1151 | Feasibility | the term `θ[1 − ℓ − H − c − g]` of `frJ` |
| (27.5.14a–c), p. 1151 | Ramsey first-order conditions (corrected sign in (b)) | `frJ`, `fr_J_deriv_c`, `fr_J_deriv_l`, `fr_J_deriv_m`, `eq_27_5_14b`, `fr_eq_27_5_14b_printed_false`, `fr_printed_14b_theta_neg` (corrections 1) |
| p. 1151 | `θ_t > 0`, `Φ ≥ 0` | `fr_theta_pos`, `fr_bracket_nonneg`; `Φ ≥ 0` a hypothesis |
| (27.5.15), p. 1151 | `H_m̂ = 0` or `θ = Φ(1 − ν)u_ℓ` | `eq_27_5_15` |
| p. 1151 | Cases `ν > 1`, `ν = 1`, `ν < 1`; the displayed substitution | `fr_case_nu_gt_one`, `fr_case_nu_eq_one`, `fr_subst_15`, `fr_case_nu_lt_one` |
| p. 1151 | The Friedman rule `H_m̂ = 0`, zero nominal interest | `theorem_27_5_friedman`, instance `fr_friedman_instance` (corrections 11) |
| (27.5.16)–(27.5.17), p. 1152 | Implementation: interest earnings retire currency | `eq_27_5_17` |
| p. 1152 | The Ramsey allocation equals Chapter 16's Example 1 | not formalised: conjectured in the text, relies on Chapter 16's example |

## §27.6.1–§27.6.3 Ireland's model and the Ramsey plan (pp. 1153–1160) — `Ireland`

| Source | Claim | Lean |
| --- | --- | --- |
| (27.6.1)–(27.6.2), p. 1154 | Preferences and the CES technology | `irU`, `ir_symmetric` |
| (27.6.3), p. 1154 | Marginal product `ŵ(y, n) = (y/n)^{2α/(1+α)}` | `eq_27_6_3` (corrections 12), `ir_symmetric` |
| (27.6.4)–(27.6.6), pp. 1155–1156 | Money growth, cash-in-advance and budget constraints | the hypotheses of `eq_27_6_9`, `eq_27_6_10` |
| footnotes 17–21 | Citations; zero profits | not formalised: narrative |
| (27.6.7a–d), p. 1156 | First-order conditions | hypotheses of `eq_27_6_8`, `eq_27_6_9`, `eq_27_6_14` |
| (27.6.8), p. 1156 | Markup and elasticity `ε = −(1 + α)/(2α)` | `ir_wage_deriv`, `ir_elasticity`, `eq_27_6_8` |
| (27.6.9a–b), p. 1157 | Returns on money and bonds; `μ > 0` iff positive nominal rate | `eq_27_6_9`, `ir_mu_pos_iff` |
| (27.6.10a–c), p. 1157 | Symmetric equilibrium; Euler equation `c_t = Kc_{t+1}^γ/x_{t+1}` | `eq_27_6_10`, `ir_log_form` |
| (27.6.11), p. 1158 | Forward solution | `irK`, `irCons`, `ir_forward_unique`, `ir_cons_rec`, `eq_27_6_11`, `ir_eq_27_6_11_bounded_not_unique` (corrections 4) |
| footnote 22 | Chapter 2's appendix | `ir_forward_unique` (proved directly) |
| (27.6.12), p. 1158 | Bounds `c ≤ c_t ≤ c̄ < 1` | `irClo`, `irCbar`, `eq_27_6_12`, `ir_cons_const`, `ir_cons_xbar`, `ir_cons_beta`, `ir_log_abs_le`, `ir_summable`, `ir_tsum_const`, `ir_A_pos`, `ir_A_lt_one` |
| (27.6.13), p. 1159 | Return strictly concave with maximum at `1` | `ir_u_le_one`, `ir_u_strictMonoOn`, `ir_u_strictConcave` |
| p. 1159 | Ramsey plan `x_{t+1} = β`, `c_t = c̄`, any `x_0` | `ir_ramsey` |
| (27.6.14), p. 1159 | Markup wedge `c^{γ−1} = μ + (1+α)/(1−α) > 1` | `eq_27_6_14` |
| p. 1159, footnote 23 | Convergence to the first best as `α → 0`; fiscal instruments | `ir_cbar_tendsto`; footnote not formalised (narrative) |
| p. 1160 | Preset wage: `x_0 = w_0/M_0` gives `c_0 = 1` | `ir_preset_wage` |

## §27.6.4 Credibility of the Friedman rule (pp. 1160–1163) — `Credibility`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1160 | Actions `w̃_t = w_t/M_t ∈ W̃`, `x_t ∈ [β, x̄]` | `crWset`, `crR`, `cr_W_le`, `cr_bound` (corrections 13) |
| p. 1161 | Definition of an SPE | `crIsSPE` (with `LS.CredibleGovernmentI.ls_IsSPE`) |
| (27.6.15), p. 1161 | Consumption after a deviation `c_t = η/w̃_t` | `crR` |
| pp. 1161–1162 | `σ̂` is an SPE, and the worst | `crHat`, `crWhat`, `cr_path_const`, `cr_cons_values`, `cr_hat_nash`, `cr_hat_isSPE`, `cr_hat_value`, `cr_hat_worst` |
| p. 1162 | Friedman rule with reversion to `σ̂` | `crFR`, `crWFR`, `cr_trigger_cont`, `cr_trigger_path`, `cr_credible_iff` |
| (27.6.16), p. 1162 | Credible iff (27.6.16) | `cr_16_form`, `eq_27_6_16` (needs `x̄c̄ ≥ β`), `cr_16_sufficient`, `cr_eq_27_6_16_not_necessary` (corrections 5) |
| p. 1162 | Higher `x̄` makes the rule more credible (`c` decreasing in `x̄`) | `cr_clo_strictAnti`, `cr_more_credible_xbar` |
| p. 1162 | Limit `x̄ → ∞` and the displayed condition | `cr_clo_tendsto`, `cr_rhs_tendsto`, `cr_limit_display` |
| pp. 1162–1163 | Credible for large `β` and small `α` | `cr_u_pos`, `cr_limit_large_beta`, `cr_limit_small_alpha` (corrections 14) |

## §27.7 Concluding remarks (p. 1163)

| Source | Claim | Lean |
| --- | --- | --- |
| §27.7 | Importance of the initial date; other chapters | not formalised: narrative |

## Exercises (pp. 1164–1170) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 27.1, (1) | Budget constraint form | `exercise_27_1_budget` |
| Exercise 27.1 | Interest-component identity | `exercise_27_1_identity` |
| Exercise 27.1(a) | `α = 1` | `exercise_27_1_a` |
| Exercise 27.1(b) | `α = 0.02/0.52 = 1/26` | `exercise_27_1_b` |
| Exercise 27.1, Italy/Brazil discussion | | not formalised: narrative |
| Exercise 27.2(a) | Competitive equilibrium; `c = y − g` | `exBrockEq`, `exercise_27_2_a` (corrections 15) |
| Exercise 27.2(b) | Stationary equilibrium exists iff `γ(y − g) > g − τ`; formulas; uniqueness | `exBrockH`, `exBrockRm`, `exercise_27_2_b_exists`, `exercise_27_2_b_unique` |
| Exercise 27.2(c) | Difference equation in `h_t`, and its sufficiency | `exercise_27_2_c`, `exBrockP`, `exBrockM`, `exercise_27_2_c_converse` |
| Exercise 27.2(d) | Positive fixed point equal to (b); continuum of nonstationary equilibria | `exercise_27_2_d`, `exercise_27_2_d_continuum` |
| Exercise 27.3 | Euler equation with labour tax; first best at `α = 0`; tax-mix invariance under purchases paid with new money | `exercise_27_3_euler`, `exercise_27_3_first_best`, `exercise_27_3_invariance`; the full Ramsey solution with `g > 0` not formalised: the exercise does not specify how seigniorage and the labour tax enter the government budget in Ireland's timing, and the answer depends on it (corrections 16) |
| Exercise 27.4(a) | Reduced-form utility; money demand decreasing in `i` | `exercise_27_4_a_utility`, `exercise_27_4_a_mrs`, `exercise_27_4_a` |
| Exercise 27.4(b) | `R = 1/β` | `exercise_27_4_b` |
| Exercise 27.4(c) | Seigniorage; highest deficit (supremum); deficits raise inflation | `exercise_27_4_c_seigniorage`, `exercise_27_4_c_sup`, `exercise_27_4_c_root`, `exercise_27_4_c_inflation` (corrections 17); "discuss" not formalised |
| Exercise 27.4(d) | Prices rise by `μ` | `exercise_27_4_d` |
| Exercise 27.4(e) | Announced operation: `p_0` rises, inflation `T − 1 → T` below `1 + μ` | `exercise_27_4_e` |
| Exercise 27.5 | Elasticity condition for a bond sale to raise `p_0` | `exercise_27_5` (corrections 3) |
| Exercise 27.6(a) | Compensation equal to the present value of lost seigniorage | `exercise_27_6_a` |
| Exercise 27.6(b) | Economist 1 vs Economist 2 | `exercise_27_6_b`; the negotiation discussion not formalised |
| Exercise 27.7, budget | Currency-board budget | `exercise_27_7_budget` |
| Exercise 27.7(a) | Higher income lowers taxes | `exercise_27_7_a` |
| Exercise 27.7(b) | Domestic inflation equals foreign; taxes | `exercise_27_7_b_inflation`, `exercise_27_7_b_tax`, `exercise_27_7_b_inelastic`; "go as far as you can" beyond these not formalised (ambiguous sign in general) |
| Exercise 27.7(c) | Surprise devaluation: one-time tax cut | `exercise_27_7_c` |
| Exercise 27.8(a) | Money demand grows at `γ` | `exG`, `exercise_27_8_mrs`, `exercise_27_8_a` |
| Exercise 27.8(b) | Real rate depends on growth | `exLam`, `exercise_27_8_b_lambda`, `exercise_27_8_b` |
| Exercise 27.8(c) | Positive seigniorage at constant prices | `exercise_27_8_c` |
| Exercise 27.8(d) | Monetisation after reforms | not formalised: discussion |

## Beyond the text

| Source | Claim | Lean |
| --- | --- | --- |
| Brief, decision 5 | No beyond-the-text items are listed for Chapter 27 | — |
| Brief, deferred list | Existence of equilibrium with distorting taxes | beyond the text, deferred (the Correia–Teles theorem is proved at a critical point of the Ramsey Lagrangian) |
