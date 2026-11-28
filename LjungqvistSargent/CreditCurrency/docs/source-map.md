# Source map: Ljungqvist and Sargent, Chapter 28

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 28, Credit and Currency, printed pp. 1171–1206, with eleven exercises. Lean names
are relative to `LS.CreditCurrency`. Departures from the book are in
[corrections](corrections.md).

Reused from dependencies:
- **`Extensions/EulerTransversality`**: `DPExtensions.EulerTransversality.concave_tangent` (the
  tangent inequality behind every sufficiency proof, used in `Utility.tangent`). Its reduced-form
  `euler_tvc_sufficient` does not apply directly because the chapter's endowments vary with time;
  `hh_optimal_of_euler` is the time-varying version of the same supergradient argument.
- **Mathlib:** `StrictAntiOn.strictConcaveOn_of_deriv`, `intermediate_value_Icc(')`,
  `HasSum.even_add_odd`, `HasSum.update`, `Function.Injective.hasSum_iff`,
  `HasDerivAt.tendsto_slope_zero_right/left`, `Nat.find`, `Real.rpow` lemmas.
- **Considered, not needed (dropped):** Miao `CompleteMarkets` and `IncompleteMarkets` (event-tree and
  stochastic settings; the chapter's deterministic period-two economies are proved directly) and
  `AKMMMoney` (its Kareken–Wallace result is for the OLG model).

## Common tools (`Basics`, `Household`)

| Source | Claim | Lean |
| --- | --- | --- |
| §28.2, p. 1172 | Preferences: increasing, strictly concave, Inada (28.2.1) | `Utility`, `Utility.strictConcave`, `Utility.tangent`, `Utility.tangent_strict`, `Utility.u_lt`, `Utility.du_lt`, `Utility.du_le`, `Utility.du_lt_iff`, `Utility.du_inj`, `Utility.exists_du_gt` |
| §28.2 | Instances: log and power utility | `logUtility`, `powerUtility` |
| §28.2 | Endowments `1,0,1,0,...` and `0,1,0,1,...` | `yo`, `ye`, `yo_add_ye`, `per2`, `per2_zero`, `per2_succ`, `per2_two_mul`, `per2_two_mul_add_one` |
| — | Discounted sums of periodic sequences | `hasSum_per2`, `hasSum_const`, `disc`, `disc_per2`, `hasSum_disc_per2` |
| (28.4.4) | Existence/uniqueness/location of roots of `u'(c) = κu'(w − c)` | `Utility.exists_root`, `Utility.root_unique`, `Utility.root_gt_half`, `Utility.root_eq_half`, `Utility.root_lt_half`, `Utility.root_anti` |
| — | Jensen for two-point profiles | `Utility.jensen_two` |
| (28.4.1) | Household saving problem in real terms | `Feasible`, `Optimal` |
| (28.4.2) | FOCs + transversality are sufficient | `hh_partial_bound`, `hh_optimal_of_euler`, `tvc_of_bounded` |
| (28.4.2) | FOCs are necessary (inequality; equality when slack) | `pertC`, `pertA`, `feasible_pert`, `hasSum_disc_pert`, `hh_perturb`, `hasDerivAt_pert`, `hh_euler_le_of_optimal`, `hh_euler_eq_of_optimal` |
| (28.4.1) | Nominal budgets ↔ real budgets | `NominalFeasible`, `NominalOptimal`, `nominal_iff_real`, `nominalOptimal_iff` |
| §§28.9–28.10, Ex. 28.7, 28.9 | Two assets with equal returns aggregate; dominated asset unused | `Feasible2`, `Optimal2`, `feasible_of_feasible2`, `feasible2_of_feasible`, `optimal2_of_optimal`, `optimal_of_optimal2`, `feasible_of_feasible2_le`, `optimal2_of_optimal_le` |

## 28.1–28.3 Complete markets (pp. 1171–1176)

| Source | Claim | Lean |
| --- | --- | --- |
| §28.1 | Introduction | not formalised (narrative) |
| (28.3.1)–(28.3.2) | Pareto problem, feasibility | `ParetoFeasible`, `pareto_pointwise`, `pareto_weighted_max`, `pareto_weighted_strict` |
| (28.3.3) | FOC; constant optimal allocations `c^o(θ)` | `eq_28_3_3_exists`, `eq_28_3_3`, `pareto_optimal_const`, `hasSum_disc_const` |
| §28.3.2 | Household FOCs `β^tu'(c_t) = μq_t` sufficient (and strictly) | `ADOptimal`, `ad_optimal_of_foc`, `ad_strict` |
| Definition 1, p. 1174 | Competitive equilibrium | `Definition1` |
| (28.3.4) | `q_t = q_0β^t` | `eq_28_3_4` |
| p. 1174 | Budget values `1/(1−β²)`, `β/(1−β²)`, `c/(1−β)` | `ad_value_odd`, `ad_value_even`, `hasSum_const` |
| (28.3.5) | `c^o = 1/(1+β)`, `c^e = β/(1+β)` | `eq_28_3_5`, `definition_1_equilibrium`, `ad_unique` |
| p. 1175 | Equilibrium allocation is Pareto optimal | `ad_pareto_optimal` |
| Definition 2, p. 1175 | Equilibrium with taxes | `Definition2` |
| p. 1175 | `c^i = c^i_0 − τ^i(1 − β)` | `ricardian_allocation` |
| Ricardian Proposition, p. 1176 | Invariance to the timing of taxes | `ricardian_proposition` |
| §28.3.4, p. 1176 | Government one-period budgets ↔ PV budget; `B_t` = PV of surpluses; `R_t = β⁻¹` | `gov_debt_identity`, `gov_pv_iff`, `gov_debt_eq_pv`, `gov_return_eq` |
| §28.3.4, p. 1176 | AD allocation implemented by one-period loans | `LoanFeasible`, `NoPonzi`, `loan_partial`, `loan_to_ad`, `ad_to_loan`, `LoanOptimal`, `loan_optimal_of_ad`, `ad_implementable` |

## 28.4–28.5 A monetary economy; the turnpike (pp. 1177–1181)

| Source | Claim | Lean |
| --- | --- | --- |
| (28.4.1)–(28.4.2) | Household problem, FOCs | see Common tools |
| Definition 3, p. 1178 | Competitive equilibrium | `Definition3` |
| (28.4.3) | Stationary periodic guess; verification | `per2_optimal`, `real_income_zero`, `real_return_const`, `definition_3_equilibrium` |
| (28.4.4) | Root, unique, `c₀ ∈ (.5, 1)` | `eq_28_4_4` |
| (28.4.5) | `p = M/(N(1 − c₀))` | `eq_28_4_5` |
| pp. 1177–1178 | Derivation: odd FOCs at equality, even holds no money | `definition_3_necessary` |
| p. 1178 | Allocation not Pareto optimal | `periodic_dominated`, `monetary_not_pareto` |
| Figure 28.4.1 | Slopes `−1`, `−1/β²` | `fig_28_4_1_slopes` |
| §28.5, Figure 28.5.1 | Turnpike endowments; no repeated meetings | `eastEndowment`, `westEndowment`, `turnpike_endowment_east`, `turnpike_endowment_west`, `turnpike_never_meet_again` |
| fn 2–4 | M1; local loans; Kocherlakota gift-giving | not formalised (remarks/pointers) |

## 28.6 The Friedman rule (pp. 1182–1185)

| Source | Claim | Lean |
| --- | --- | --- |
| (28.6.1) | `p_t = (1 + τ)p_{t−1}` | `eq_28_6_1` |
| (28.6.2) | Root of `1/(1+τ) − u'(c₀)/(βu'(1−c₀)) = 0` | `eq_28_6_2_exists` |
| p. 1182 | `(1 − c₀)p₀ = (M_{−1}/N)(1 + τ/2)` | `friedman_p0` |
| (28.6.3), p. 1183 | `(u'(c₀)/u'(1−c₀))² ≤ 1 ⇒ c₀ ≥ .5`; `1 + τ ≥ β` | `eq_28_6_3_iff` |
| §28.6 | Equilibrium for every `1 + τ ≥ β`; necessity | `friedmanTransfer`, `FriedmanEqm`, `friedman_equilibrium`, `friedman_necessary` |
| §28.6.1 | `U^o`, `U^e` closed forms | `welfare_hasSum_odd`, `welfare_hasSum_even` |
| §28.6.1 | Derivatives, strict concavity | `welfare_deriv_odd`, `welfare_deriv_even`, `welfare_strictConcave_odd`, `welfare_strictConcave_even` |
| (28.6.4) | Odd optimum = zero inflation | `welfare_odd_max` |
| p. 1184 | Even optimum `< .5`; prefer `c₀ = .5` | `welfare_even_max_lt_half`, `welfare_even_decreasing` |
| p. 1184 | All prefer no inflation to positive inflation | `prefer_zero_inflation` |
| p. 1184 | `Ū = (u(c₀) + u(1 − c₀))/(2(1 − β))`, max at `.5` | `welfare_veil`, `welfare_veil_max` |
| p. 1184 | Friedman rule chain of equalities | `friedman_rule` |
| Figure 28.6.1 | Stationary allocations inside the UPF except Friedman's | `fig_28_6_1_inside`, `fig_28_6_1_friedman_optimal` |

## 28.7 Inflationary finance (pp. 1185–1189)

| Source | Claim | Lean |
| --- | --- | --- |
| (28.7.1)–(28.7.2) | Government budget; `m̃_t = R_{t−1}m̃_{t−1} + g` | `eq_28_7_2` |
| Definition 4, p. 1186 | Competitive equilibrium | `Definition4` |
| (28.7.3)–(28.7.5) | Periodic guess, (28.7.4), (28.7.5); verification | `eq_28_7_5`, `definition_4_equilibrium` |
| (28.7.6) | `βR = u'(1 − m₀)/u'(Rm₀)` | `eq_28_7_6` |
| (28.7.7) | Power-utility money demand | `mtilde`, `mtilde_x_eq`, `mtilde_x_eq'`, `eq_28_7_7`, `mtilde_pos`, `mtilde_lt_one`, `mtilde_continuousOn`, `frac_lt` |
| (28.7.8) | Revenue = deficit; equilibrium from a root | `revenue`, `revenue_continuousOn`, `eq_28_7_8_of_root`, `power_definition_4` |
| p. 1188 | Unique equilibrium for `δ ≥ 1` | `revenue_unique`, `revenue_exists_gt_one`, `revenue_tendsto_gt_one`, `revenue_root_log` |
| p. 1188, Fig. 28.7.2 | Laffer curve, multiple equilibria for `δ < 1` | `revenue_tendsto_lt_one`, `laffer_two_roots` |
| p. 1188 | Slope of money demand (printed reversed) | `money_demand_strictMono`, `money_demand_const`, `money_demand_strictAnti`, `money_demand_slope_misprint` (corrections 1) |
| p. 1188 | `p₀ = M_{−1}/(N(1 − c₀ − g))` | `inflation_p0` |
| Figures 28.7.1–28.7.2 | Plots | not formalised (figures; content above) |
| Figure 28.7.3 | Demand curve labelled `δ = 2` | `fig_28_7_3_check` (corrections 2) |

## 28.8 Legal restrictions (pp. 1189–1192)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1190 | Odd MRS `= R` | `legal_mrs_odd` |
| p. 1191 | Even MRS `= 1/(β²R) > 1` | `legal_mrs_even` |
| pp. 1191–1192, Figs. 28.8.1–2 | Forced-saving scheme raises both types' utility with revenue `g` | `legalUo`, `legalUe`, `legal_pareto_improvement`, `legal_scheme_return` |
| p. 1192 | Line `c₁ = (1 − R)c₀` (misprint) | `legal_budget_line_misprint` (corrections 3) |
| Figure 28.8.2 caption | Duplicated text | not formalised (typesetting; corrections 4) |
| pp. 1190–1192 | The individual choice under the minimum denomination (tangency outside the segment) | not formalised (graphical; the welfare content is `legal_pareto_improvement`) |

## 28.9 A two-money model (pp. 1193–1195)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1193 | Two-currency household problem | `TwoFeasible`, `TwoOptimal`, `twoFeasible_iff`, `twoOptimal_iff`, `feasible2_of_agg` |
| (28.9.2), fn 5 | Constant exchange rate | `eq_28_9_2` |
| Definition 5, p. 1194 | Equilibrium with two valued fiat currencies | `Definition5` |
| (28.9.1), (28.9.3) | Money supplies; the time-0 price level | `moneySupply`, `moneySupply_budget`, `eq_28_9_3`, `world_money` |
| pp. 1194–1195 | Construction for any `e` | `definition_5_equilibrium` |
| Exchange Rate Indeterminacy Proposition, p. 1195 | Every `ê > 0` supports an equilibrium with the same allocation; `p̂₁₀` formula | `exchange_rate_indeterminacy` |
| fn 6 | Nonstochastic equilibria only | not formalised (remark) |

## 28.10 Commodity money (pp. 1196–1199)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 6, p. 1197 | Equilibrium | `Definition6`, `definition_6_exists` |
| (28.10.1) | `c^o_t + c^e_t = 1 + v(S_{t−1} − S_t)` | `eq_28_10_1` |
| p. 1197 | Odd allocation `(c₀, 1 − c₀, ...)` | `commodity_odd_optimal` |
| p. 1198, case `u'(vS) ≥ βu'(c₀)` | Even sells all silver at `t = 0` | `commodity_case1` |
| p. 1198 | Net exports `S − (1 − c₀)/v` | `commodity_case1_exports` |
| (28.10.2) | `c_t < c_{t−1}` on the run-down | `eq_28_10_2` |
| (28.10.3) | Intertemporal budget over `[0, T]` | `eq_28_10_3`, `sum_ye`, `sum_ye_even` |
| fn 8 | Run-down horizon even | `fn_8_zero_holdings_even` |
| pp. 1198–1199, Fig. 28.10.1, case `u'(vS) < βu'(c₀)` | Existence of the run-down equilibrium, glued to the tail | `Utility.exists_du_eq`, `Utility.duInv`, `Utility.duInv_spec`, `Utility.duInv_du`, `Utility.duInv_continuousAt`, `Utility.chi`, `Utility.chi_spec`, `Utility.chi_zero`, `Utility.chi_euler`, `Utility.chi_succ_lt`, `Utility.chi_anti`, `Utility.chi_lt`, `Utility.chi_continuousOn`, `runSum`, `runSum_root`, `runSum_succ`, `pair_gt`, `gluedC`, `gluedA`, `glued_holdings_nonneg`, `glued_optimal`, `gluedA_horizon`, `commodity_case2`, `even_optimal_exists` |
| §28.10.2, p. 1199 | Fiat money Pareto-dominates; `p = M/(N(1 − c₀))` | `fiat_virtue` (price level: `eq_28_4_5`) |
| fn 7, fn 9 | Literature; sixteenth-century Spain | not formalised (remarks) |

## 28.11 Concluding remarks (p. 1200)

| Source | Claim | Lean |
| --- | --- | --- |
| §28.11 | Narrative | not formalised |

## Exercises (pp. 1200–1206)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex. 28.1 | AD equilibrium with period-three endowments | `yo3`, `ye3`, `hasSum_ye3`, `hasSum_yo3`, `exercise_28_1` |
| Ex. 28.2(a) | Define loan equilibrium | `LoanEquilibrium` |
| Ex. 28.2(b) | Compute it (`R = β⁻¹`) | `exercise_28_2_b` |
| Ex. 28.2(c) | Pareto optimal; equals AD | `exercise_28_2_c` |
| Ex. 28.3(a) | Define stock-market equilibrium | `StockFeasible`, `StockOptimal`, `stock_to_ad` |
| Ex. 28.3(b)–(c) | Compute it; equals AD | `exercise_28_3_b` |
| Ex. 28.4(a)–(b) | Proportional transfers: `p_t = zp_{t−1}`, allocation independent of `z` | `exercise_28_4` |
| Ex. 28.5 | No equilibrium for `1 + τ < β` | `exercise_28_5` (from `friedman_necessary`) |
| Ex. 28.6(a)–(b) | Equilibrium for every split `α` | `exercise_28_6`, `exercise_28_6_alpha_one` (corrections 9) |
| Ex. 28.7(a) | Autarky with storage | `exercise_28_7_a` |
| Ex. 28.7(b) | Fiat money equilibrium; Pareto dominance | `exercise_28_7_b`, `exercise_28_7_b_dominates`, `log_root`, `log_pair_lt`, `unused_optimal2` |
| Ex. 28.7(c) | `δ = 1`: continuum of eventually stationary equilibria | `exercise_28_7_c`, `split_optimal2` |
| Ex. 28.8 | Altered endowments: allocation, price level, existence iff `F < 1 − c₀` | `exercise_28_8`, `exercise_28_8_iff`, `exercise_28_8_price_mono` |
| Ex. 28.9(a) | Define equilibrium with inside money | `Optimal2` with returns `(p_t/p_{t+1}, R_t)` and bounds `(0, −F/R_t)` |
| Ex. 28.9(b) | Equal returns | `exercise_28_9_b` |
| Ex. 28.9(c) | Stationary equilibrium, same allocation, price rises with `F` | `exercise_28_9_c`, `exercise_28_9_c_price`, `inside_odd_single`, `inside_even_single`; printed initial debts: `exercise_28_9_c_printed` (corrections 10) |
| Ex. 28.9(d) | `F = (1 − c₀)/2`: currency valueless | `exercise_28_9_c` at `2F = 1 − c₀` (real balances `1 − c₀ − 2F = 0`) |
| Ex. 28.9(e) | `F = β/(1 + β)`: allocation and rate | `exercise_28_9_e`, `exercise_28_9_e_printed`, `exercise_28_9_ef_eqm` (corrections 11) |
| Ex. 28.9(f) | `R ∈ (1, β⁻¹)` | `exercise_28_9_f`, `exercise_28_9_ef_eqm` (corrections 11) |
| Ex. 28.10(a)–(b) | Tail from 28.9; period 0 | `exercise_28_10`, `upd_optimal` |
| Ex. 28.11(a)–(b) | Real bills: equilibrium; price independent of `Δ` | `exercise_28_11` |
| Ex. 28.11(c) | Quantity theory fails | `exercise_28_11_quantity_theory_fails` |
| — | Optimal plans exhaust budgets; splitting holdings | `hh_budget_binds`, `feasible2_of_agg'` |

## Beyond the text, deferred

None of the proposal's deferred items concerns Chapter 28.
