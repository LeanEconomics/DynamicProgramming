# Source map: Ljungqvist and Sargent, Chapter 12

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 12, Recursive Competitive Equilibrium: II, printed pp. 471–501, with
Appendix 12.A. Lean names are relative to `LS.RecursiveEquilibriumII`. Departures from the book
are in [corrections](corrections.md). The chapter has no end-of-chapter exercises.

Reused from dependencies:
- **`LSCompleteMarkets`** (LS Chapter 8, `LS.CompleteMarkets`): the event-tree conventions
  (histories as lists, newest event first), the date-sum recursion `ls_dates_succ`, the subtree
  sum `ls_tail` with `ls_summable_tail` and `ls_tail_dates`; the Markov history probabilities
  `ls_markovPr` / `eq_8_9_1` are the `π_t(sᵗ)` of §12.6.1.
- **Mathlib**: Fermat's theorem (`IsLocalMax.hasDerivAt_eq_zero`, `IsLocalMin.hasDerivAt_eq_zero`),
  concave slope inequalities, `Real.hasDerivAt_rpow_const`, geometric limits, nonsingular
  matrix inverses.
- `NeoclassicalGrowth`, `AKMMCompetitiveEquilibrium` and `LSRecursiveEquilibriumI` are declared
  dependencies; their results are for Cobb–Douglas or deterministic economies with measure-theoretic
  or sequence settings and were not needed for the event-tree statements here.

## §12.1 Endogenous aggregate state variable (pp. 471–472)

| Source | Claim | Lean |
| --- | --- | --- |
| §12.1 | Motivation; relation to Chapter 8 | not formalised (narrative) |

## §12.2 The stochastic growth model (pp. 472–473)

| Source | Claim | Lean |
| --- | --- | --- |
| (12.2.1)–(12.2.3) | Preferences, time endowment, technology on the event tree | `TreeEconomy`, `kin`, `kin_nil`, `kin_cons`, `TreeEconomy.Feasible` |
| p. 473 | "Harrod-neutral" shocks (corrected: Hicks-neutral) | `tech_hicks_not_harrod`, `tech_hicks_mrts`, `tech_cobb_douglas_harrod` |
| (12.2.4) | `F(k, n) = n f(k/n)` | `tech_F`, `eq_12_2_4` |
| (12.2.5a) | `F_k = f′(k̂)` | `eq_12_2_5a` |
| (12.2.5b) | `F_n = f(k̂) − f′(k̂)k̂` | `eq_12_2_5b` |
| p. 473 | Inada and curvature assumptions on `u`, `F` | not formalised as standing assumptions (the results state the hypotheses they use) |

## §12.3 Lagrangian formulation of the planning problem (p. 474)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 474 | The Lagrangian `L` | its node terms in `TreeEconomy.eq_12_3_1a`–`TreeEconomy.eq_12_3_1c` |
| (12.3.1a) | `u_c = μ_t` | `TreeEconomy.eq_12_3_1a` |
| (12.3.1b) | `u_ℓ = u_c A_t F_n` | `TreeEconomy.eq_12_3_1b`, `TreeEconomy.PlannerLabour` |
| (12.3.1c) | Stochastic Euler equation on the tree | `TreeEconomy.eq_12_3_1c`, `TreeEconomy.PlannerEuler`, `TreeEconomy.PlannerFOC`, `TreeEconomy.Uc`, `TreeEconomy.Ul` |
| p. 474 | Existence and sufficiency for the planning problem | not formalised (not claimed by the text; see corrections 2) |

## §12.4 Time 0 trading: Arrow–Debreu securities (pp. 474–481)

| Source | Claim | Lean |
| --- | --- | --- |
| (12.4.1)–(12.4.2) | Household problem | `TreeEconomy.ADConditions` (first two conditions), `TreeEconomy.wealth_budget_root` |
| (12.4.3a, b) | Household first-order conditions | `TreeEconomy.eq_12_4_3`, `TreeEconomy.ADConditions` |
| (12.4.4)–(12.4.6) | Type I firm's objective in intensive form | `eq_12_4_6` |
| (12.4.7) | First-order condition for `k̂` | `eq_12_4_7` |
| (12.4.8) | Employment: zero, indeterminate or infinite | `eq_12_4_8`, `tech_linear_profit_iff`, `tech_linear_profit_pos`, `tech_linear_profit_neg` |
| (12.4.9a, b) | Factor prices = marginal products | `eq_12_4_9`, `tech_typeI_zero_profit`, `tech_typeI_profit_le`, `tech_concave_tangent` |
| footnote 3 | Euler's theorem `F = F_k k + F_n n` | `footnote_12_3`, `tech_euler_intensive` |
| (12.4.10)–(12.4.12) | Type II firm's objective and its rearrangement | `TreeEconomy.eq_12_4_12`, `wealth_depthSum`, `wealth_depthSum_zero`, `wealth_depthSum_succ`, `wealth_depthSum_sub`, `wealth_depthSum_congr` |
| (12.4.13a, b) | No-arbitrage prices | `TreeEconomy.eq_12_4_13a`, `TreeEconomy.eq_12_4_13b` |
| p. 478 | Type II firm earns zero profit | `TreeEconomy.wealth_typeII_zero_profit` |
| (12.4.14a, b) | Combined conditions | `TreeEconomy.eq_12_4_14a`, `TreeEconomy.eq_12_4_14b` |
| p. 479 | Arrow–Debreu allocation = planner allocation | `TreeEconomy.ad_implies_planner` |
| p. 479 | Computing prices from the planner; `η = 1` or `q₀⁰ = 1`; `p_{k0}` | `TreeEconomy.ad_of_planner`, `TreeEconomy.ad_normalise` |
| (12.4.15a) | `q_τ^t = β^{τ−t}[u_c(sτ)/u_c(sᵗ)]π_τ(sτ|sᵗ)` | `TreeEconomy.eq_12_4_15a` |
| (12.4.15b, c) | `w_τ^t`, `r_τ^t` | the quotients `w/q h`, `r/q h` in `TreeEconomy.wealth`, `TreeEconomy.eq_12_4_16`; `TreeEconomy.seqPrice` |
| (12.4.16) | `Υ_t = [r_t^t + 1 − δ]k_t` (with transversality) | `TreeEconomy.eq_12_4_16`, `TreeEconomy.wealth`, `wealth_telescope`, `wealth_telescope_tendsto`, `wealth_depthSum_div`, `TreeEconomy.wealth_eq_tail`, `wealth_linearEconomy`, `wealth_instance` |

## §12.5 Sequential trading: Arrow securities (pp. 481–486)

| Source | Claim | Lean |
| --- | --- | --- |
| (12.5.1) | Household budget, satisfied with equality by the market portfolio | `TreeEconomy.eq_12_5_1` |
| (12.5.2) | Lagrangian first-order conditions | hypotheses of `TreeEconomy.eq_12_5_3a`, `TreeEconomy.eq_12_5_3b` |
| (12.5.3a, b) | `w̃ = u_ℓ/u_c`, `Q̃ = β(u_c′/u_c)π` | `TreeEconomy.eq_12_5_3a`, `TreeEconomy.eq_12_5_3b` |
| (12.5.4)–(12.5.6) | Type I firm, zero profit | `eq_12_4_9` (with `q = 1`), `eq_12_4_8` |
| (12.5.7)–(12.5.8) | Type II firm, zero profit | `TreeEconomy.eq_12_5_8` |
| (12.5.9a–c) | Price guesses | `TreeEconomy.seqQ`, `TreeEconomy.seqPrice`, `TreeEconomy.eq_12_5_9_household`, `TreeEconomy.eq_12_5_9_firmI`, `TreeEconomy.eq_12_5_9_firmII` |
| p. 485 | Portfolio `ã_{t+1} = Υ_{t+1}`; `ã₀ = p_{k0}k₀` | `TreeEconomy.seq_portfolio_eq_wealth`, `TreeEconomy.seq_initial_wealth` |
| §12.5.4 | Equivalence of allocations (left to the reader) | the rows above (see corrections 4) |
| §12.5.5 | Financing a type II firm | `TreeEconomy.seq_typeII_financing` |
| p. 486 | The zero debt limit is not binding | `TreeEconomy.seq_debt_limit_slack` |

## §12.6 Recursive formulation (pp. 486–488)

| Source | Claim | Lean |
| --- | --- | --- |
| §12.6.1 | Markov `π_t(sᵗ)` | `LS.CompleteMarkets.ls_markovPr`, `LS.CompleteMarkets.eq_8_9_1` (reused) |
| §12.6.1 | `A_t = s_t A_{t−1} = s₀⋯s_t A₋₁` | `rec_techLevel`, `eq_12_6_A` |
| §12.6.2 | State `X = [K, A, s]` | `RecEconomy`, `RecEconomy.next`, `RecEconomy.tfp` |

## §12.7 Recursive formulation of the planning problem (pp. 488–489)

| Source | Claim | Lean |
| --- | --- | --- |
| (12.7.1) | Planner's Bellman equation | not formalised (displayed, no claim made; existence with unbounded `A` beyond the text) |
| (12.7.2)–(12.7.4) | Constraints, policies, `U_c(X)`, `U_ℓ(X)`, `F_k(X)`, `F_n(X)` | `RecEconomy.PlannerRec`, `RecEconomy.PUc`, `RecEconomy.PUl` |
| (12.7.5a) | `U_ℓ = U_c AsF_n` | `RecEconomy.eq_12_7_5a`, `RecEconomy.PlannerRec` |
| (12.7.5b) | Recursive Euler equation | `RecEconomy.eq_12_7_5b`, `RecEconomy.PlannerRec` |
| footnote 4 | Envelope condition `v_K = U_c[AsF_k + 1 − δ]` | `RecEconomy.footnote_12_4` |

## §12.8 Recursive formulation of sequential trading (pp. 489–492)

| Source | Claim | Lean |
| --- | --- | --- |
| §12.8.1–§12.8.2 | Big K, little k; price functions; perceived law (12.8.1) | arguments `r w Q G` of `RecEconomy.IsRCE` |
| (12.8.2)–(12.8.5) | Household Bellman equation and policies | `σc σn σa` in `RecEconomy.IsRCE`; the Bellman equation is not formalised (corrections 7) |
| (12.8.6a, b) | Household first-order conditions | `RecEconomy.IsRCE` (item a) |
| (12.8.7)–(12.8.9) | Type I firm, zero profit | `eq_12_4_9` (with `q = 1`, technology `As`) |
| (12.8.10)–(12.8.11) | Type II firm, zero profit | `RecEconomy.eq_12_8_11` |

## §12.9 Recursive competitive equilibrium (pp. 493–496)

| Source | Claim | Lean |
| --- | --- | --- |
| (12.9.1a, b) | Asset market clearing, equilibrium wealth | `RecEconomy.abar`, `RecEconomy.IsRCE` |
| (12.9.2)–(12.9.4) | Market clearing gives the actual law of motion | `RecEconomy.eq_12_9_3` |
| (12.9.5) | Perceived law = actual law | `RecEconomy.IsRCE` (item d), `RecEconomy.eq_12_9_3` |
| Definition, p. 495 | Recursive competitive equilibrium with Arrow securities (item b corrected) | `RecEconomy.IsRCE` |
| (12.9.6a, b) | Candidate prices (corrected: `AsF_k`, `AsF_n`) | `RecEconomy.theorem_12_9_2`, `RecEconomy.rce_printed_12_9_6ab_false` |
| (12.9.6c) | Candidate Arrow prices (corrected) | `RecEconomy.theorem_12_9_2`, `RecEconomy.rce_printed_12_9_6c_false` |
| (12.9.7) | Household rules match the planner's | `RecEconomy.theorem_12_9_2` |
| §12.9.2 | Verification ("left to an exercise") | `RecEconomy.theorem_12_9_2` |
| §12.9.2 | Instance: Brock–Mirman with labour | `bmEconomy`, `bmN`, `bmC`, `bmK`, `bm_Fk_deriv`, `bm_Fn_deriv`, `bm_Fk_eq`, `bm_Fn_eq`, `bm_euler`, `bmN_pos`, `bm_planner`, `bm_isRCE` |
| §12.10 | Concluding remarks | not formalised (narrative) |

## Appendix 12.A The permanent income model revisited (pp. 497–501)

| Source | Claim | Lean |
| --- | --- | --- |
| (12.A.1), (12.A.3) | Planner's objective, endowment process | not formalised separately (the endowment law enters `pi_consumption_increment`) |
| (12.A.2) | Budget in terms of `k̄ = −R⁻¹b` | `eq_12_A_2` |
| (12.A.4) | Consumption rule (corrected) | `eq_12_A_4`, `piH`, `pi_printed_12_A_45_false` |
| (12.A.5) | Law of motion (corrected) | `eq_12_A_5`, `pi_key`, `pi_law_of_motion`, `pi_printed_12_A_45_false` |
| (12.A.6) | Linear state law | `eq_12_A_6` |
| (12.A.7) | `c̄ = S_c[k̄, z]` | `eq_12_A_7` |
| (12.A.8) | `p⁰ = γ − c̄` (affine) | `eq_12_A_8` |
| (12.A.9) | Scaled Arrow–Debreu prices | `eq_12_A_9` |
| (12.A.10)–(12.A.13) | Consumer's problem | `eq_12_A_17`, `pi_capital_foc` |
| (12.A.14)–(12.A.16) | Firm; `r⁰ = α` (corrected: `r⁰ = αp⁰`) | `eq_12_A_16`, `eq_12_A_16_printed_false` |
| (12.A.17) | `α + 1 − δ = R` reproduces (12.A.2) | `eq_12_A_17`, `eq_12_A_2` |
| p. 500 | `b_t ≡ Rk_t` (corrected: `−Rk_t`) | `pi_printed_b_sign_false` |
| p. 500 | Planning allocation is a competitive equilibrium allocation | `pi_capital_foc`, `eq_12_A_17`, `eq_12_A_16` |
| §12.A.4 | Equilibrium consumption is a random walk | `pi_consumption_increment`, `pi_consumption_martingale`, `pi_price_martingale` |
| §12.A.4 | Interpretation | not formalised (narrative) |

## Exercises

The chapter has no end-of-chapter exercises.
