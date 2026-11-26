# Source map: Ljungqvist and Sargent, Chapter 8 (Equilibrium with Complete Markets)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 8, printed pp. 249–330. All Lean names are in the namespace `LS.CompleteMarkets`;
names from Miao's `CompleteMarkets` project (namespace `Miao.CompleteMarkets`) are marked
*(Miao)*. Departures and printed errors are in [corrections](corrections.md).

Pass 1 covered §§8.1–8.13 and Appendix A; pass 2 covers Appendices B and C; pass 3 covers the
analytic parts of Exercises 8.1–8.28 (modules `Exercises1`–`Exercises12`).

The event tree is Miao's: a history `sᵗ = [s₀, …, s_t]` (with `s₀` given) is the list
`[s_t, …, s₁]` of later events, newest first; the economy is `POEconomy` *(Miao)*, discounted
expected utility `po_U` *(Miao)*, prices are a function `q : List S → ℝ`, the value of a plan is
`po_cost` *(Miao)* and an Arrow–Debreu equilibrium is `po_ADEquilibrium` *(Miao)*.

## §8.1–§8.3 Setting

| Source | Claim | Lean |
|---|---|---|
| §8.1, p. 249 | Two market structures with identical allocations | `ls_equivalence` (§8.8.6) |
| §8.2, p. 249 | Histories, `π_t(sᵗ)`, `π_t(sᵗ | s^τ)`, `π₀(s₀) = 1` | `POProb` *(Miao)*, `po_condPr` *(Miao)*, `ls_tail`, `ls_tail_rec`, `ls_tail_root`, `ls_summable_tail`, `ls_tsum_list_split`, `ls_tsum_dates`, `ls_tail_dates` |
| (8.2.1), p. 250 | `Uᵢ(cⁱ) = Σ_t Σ_{sᵗ} βᵗ uᵢ(cⁱ_t) π_t = E₀ Σ βᵗ uᵢ(cⁱ_t)` | `eq_8_2_1` |
| p. 250 | `uᵢ` increasing, `C²`, strictly concave, Inada | `ls_Assumption`, `ls_assumption_of_miao`, `ls_assumption_sqrt`, `ls_differentiableAt`, `ls_strictAntiOn_deriv`, `ls_deriv_pos` |
| (8.2.2), p. 250 | Feasibility (with inequality) | `ls_FeasibleLe`, `ls_feasible_le_dominated`, `po_Feasible` *(Miao)* |
| footnote 1, p. 249 | Trading before `s₀` | not formalised (remark) |
| footnote 2, p. 250 | Inada ⇒ interior choices; natural debt limits do not bind | interiority is a hypothesis; non-binding: `ls_debt_limit_slack`, `ls_binding_limit_zero` |
| footnote 3, p. 250 | Personal probabilities `πⁱ` | Appendix B (`eq_8_B_2`, `ls_blume_easley`); exercises 8.15–8.19 (`exercise_8_15_b`, `exercise_8_16_a`, `exercise_8_17_h`, `exercise_8_18_c`, `exercise_8_19_c`) |
| §8.3, Figs 8.3.1–8.3.2 | Event-tree pictures | not formalised (figures) |
| §8.3.1, p. 252 | History dependence (narrative) | content is Propositions 1–2 |

## §8.4 Pareto problem

| Source | Claim | Lean |
|---|---|---|
| (8.4.1), p. 253 | The Pareto problem; efficient = solves it for some `λ ≥ 0` | `po_SolvesPlanner` *(Miao)*, `ls_efficient_iff` |
| (8.4.2), p. 253 | `βᵗ uᵢ'(cⁱ_t) π_t = λᵢ⁻¹ θ_t` | `eq_8_4_2`, `ls_planner_foc`, `ls_w_pos` |
| (8.4.3) | `uᵢ'(cⁱ_t)/u₁'(c¹_t) = λ₁/λᵢ` | `eq_8_4_3` |
| (8.4.4) | `cⁱ_t = uᵢ'⁻¹(λᵢ⁻¹ λ₁ u₁'(c¹_t))` | `eq_8_4_4` |
| (8.4.5) | `Σᵢ uᵢ'⁻¹(λᵢ⁻¹ λ₁ u₁'(c¹_t)) = Σᵢ yⁱ_t` | `eq_8_4_5` |
| p. 253 | (8.4.5) is one equation in one unknown | `ls_foc_aggregate_unique` |
| Proposition 1, p. 254 | Efficient allocation depends only on the aggregate endowment | `proposition_1`, `proposition_1_fn`; counterexample at probability-zero histories `proposition_2_zero_probability_counterexample` |
| p. 254 | Only ratios of weights matter; normalise | `ls_planner_smul` |
| §8.4.1, p. 254 | Time-invariant weights; share rises with own weight | `ls_crra_planner_shares`, `ls_share_strictMono_weight` (CRRA); time invariance is Proposition 1 |

## §8.5 Time 0 trading

| Source | Claim | Lean |
|---|---|---|
| (8.5.1), p. 255 | Budget constraint | `po_cost` *(Miao)*, `eq_8_5_1` |
| (8.5.2)–(8.5.3) | Derivative of `Uᵢ` in one coordinate | `eq_8_5_3` |
| (8.5.4) | `βᵗ uᵢ'(cⁱ_t) π_t = μᵢ q⁰_t` | `eq_8_5_4` |
| Definitions, p. 256 | Price system, allocation, competitive equilibrium | `po_ADEquilibrium` *(Miao)* |
| (8.5.5)–(8.5.7) | Marginal-utility ratios, (8.5.6), (8.5.7) | `eq_8_5_5`, `eq_8_5_6`, `eq_8_5_7` |
| Proposition 2, p. 256 | Equilibrium allocation depends only on the aggregate endowment | `proposition_2`; counterexample at probability-zero histories `proposition_2_zero_probability_counterexample` |
| §8.5.1, p. 257 | `q⁰₀(s₀) = 1` ⇒ `μᵢ = uᵢ'(cⁱ₀(s₀))` | `ls_mu_normalisation`, `eq_8_5_4` |
| §8.5.2, p. 257 | Equilibrium solves the Pareto problem with `λᵢ = μᵢ⁻¹`; `θ = q⁰` | `ls_equilibrium_solves_planner`, `ls_shadow_price_eq` |
| §8.5.2 | Weights unique up to a positive scalar | `ls_pareto_weights_unique` |
| §8.5.2 | First and second welfare theorems | `ls_first_welfare`, `ls_second_welfare` |
| §8.5.3 | Interpretation (narrative) | not formalised |
| §8.5.4, p. 258 | Negishi algorithm: fixed point, step 3, scaling | `ls_negishi_fixed_point`, `ls_negishi_step3`, `ls_negishi_scale`; step 4 (convergence) not formalised (no claim) |

## §8.6 Simpler computational algorithm

| Source | Claim | Lean |
|---|---|---|
| (8.6.1), p. 259 | CRRA: `cⁱ = cʲ (μᵢ/μⱼ)^{−1/γ}` | `eq_8_6_1` |
| p. 259 | Constant shares of the aggregate endowment | `ls_crra_shares` |
| footnote 6 | Mace, Cochrane, Townsend tests | not formalised (narrative) |
| (8.6.2), p. 260 | Price system | `eq_8_6_2` |
| p. 260, step 2 | `αᵢ` = wealth share | `ls_alpha_wealth_share`, `ls_budget_binds` |
| §8.6.3 | No aggregate uncertainty: constant consumption, (8.6.3) | `eq_8_6_3`, `ls_tsum_w`, `ls_w_L1` |
| (8.6.4), p. 261 | `c̄ᵢ = (1 − β) Σ βᵗ π_t yⁱ_t`; `c̄¹ + c̄² = 1` | `eq_8_6_4`, `ls_example2_sum` |
| footnote 7 | Permanent income form | `ls_fn7_permanent_income` |
| §8.6.4 | Periodic endowments: the tree, its prices | `ls_ex3P`, `ls_ex3Prob`, `ls_ex3Path`, `ls_ex3Path_head`, `ls_ex3_pr`, `ls_ex3_prices`, `ls_ex3_mean` |
| (8.6.5a,b) | `1/(1 + β)`, `β/(1 + β)` | `eq_8_6_5a`, `eq_8_6_5b`, `ls_ex3_consumption` |
| p. 262 | Consumer 1 consumes more | `ls_ex3_first_richer` |
| §8.6.5 Example 4 | Tree, endowments, surviving histories | `ls_ex4P`, `ls_ex4P_nonneg`, `ls_ex4P_sum`, `ls_ex4Prob`, `ls_ex4y`, `ls_ex4y_mem`, `ls_ex4Node`, `ls_ex4_pr_path`, `ls_ex4_subtree`, `ls_ex4_mean` |
| Example 4, p. 262 | Prices, endowment value `.5/(1 − β)`, equilibrium `cⁱ = .5` | `ls_ex4_prices`, `ls_ex4_endowment_value`, `ls_ex4_equilibrium`, `ls_ex4Economy`, `ls_ex4Economy_equilibrium` |
| — (supporting) | Concrete economy on the Example 3 tree | `ls_ex3Economy`, `ls_zeroProbAlloc` |

## §8.7 Primer on asset pricing

| Source | Claim | Lean |
|---|---|---|
| (8.7.1), p. 263 | Price of a redundant asset; arbitrage otherwise | `eq_8_7_1`, `eq_8_7_1_arbitrage` |
| (8.7.2), §8.7.3 | Consol = sum of strips | `eq_8_7_2` |
| (8.7.3)–(8.7.4) | Tail-asset price | `ls_tailPrice`, `eq_8_7_4` |
| (8.7.5) | `q^τ_t = β^{t−τ} u'(c_t)/u'(c_τ) π(sᵗ | s^τ)` | `eq_8_7_5` |
| (8.7.6) | Tail asset in date-`τ` units | `eq_8_7_6` |
| (8.7.7) | One-period pricing | `eq_8_7_7` |
| (8.7.8) | `1 = E_τ[m R]` | `eq_8_7_8` |
| (8.7.9) | `1 = E[m R]` by iterated expectations | `eq_8_7_9` |

## §8.8 Sequential trading

| Source | Claim | Lean |
|---|---|---|
| §8.8.1 | Arrow securities (narrative) | — |
| (8.8.1), p. 268 | Financial wealth `Υ` | `ls_Upsilon` |
| p. 268 | `Υⁱ₀ = 0`, `Σᵢ Υⁱ_t = 0` | `ls_Upsilon_root`, `ls_Upsilon_sum` |
| Proposition 3, p. 268 | Reopening markets: no trade | `proposition_3`, `proposition_3_affordable`, `ls_subProb`, `ls_subEconomy`, `ls_sub_U` |
| (8.8.2), p. 269 | Natural debt limit | `ls_debtLimit`, `ls_debtLimit_nonneg` |
| (8.8.3)–(8.8.4), p. 270 | Sequential budget, borrowing constraint | hypotheses of `ls_sequential_to_AD_budget`, `ls_SequentialEquilibrium` |
| (8.8.5)–(8.8.6), pp. 270–271 | Lagrangian FOCs, kernel | `eq_8_8_6` |
| p. 271 | Natural debt limits do not bind | `ls_debt_limit_slack`, `ls_binding_limit_zero` |
| Definitions, p. 271 | Distribution of wealth; sequential equilibrium | `ls_SequentialEquilibrium`, `ls_portfolio_clearing` |
| (8.8.7)–(8.8.8), p. 272 | `Q̃ = q⁰_{t+1}/q⁰_t` = (8.8.6) at the AD allocation | `ls_Qtilde`, `eq_8_8_8` |
| (8.8.9), footnote 10 | Portfolio value; `q^{t+1}_τ q^t_{t+1} = q^t_τ` | `eq_8_8_9`, `ls_fn10` |
| p. 273 | Period-0 budget with `ã₀ = 0` | `ls_sequential_budget_root` |
| (8.8.10), p. 273 | `Σ ã Q̃ = Υ − (c − y)`; `c̃ = c` | `eq_8_8_10`, `ls_sequential_budget`, `ls_ctilde_eq` |
| p. 274 | Tighter constraint `ã ≥ Υ` | `ls_tighter_limit` |
| §8.8.6, pp. 272–274 | No room to increase consumption; equivalence of allocations | `ls_dates_succ`, `ls_dates_tail`, `ls_sequential_to_AD_budget`, `ls_sequential_optimal`, `ls_equivalence`, `ls_ex4_sequential` |
| — (supporting) | Equilibrium prices nonnegative, positive iff probability positive | `ls_q_nonneg`, `ls_q_pos`, `ls_q_zero`, `ls_pr_append_zero`, `ls_summable_qsub` |

## §8.9 Recursive competitive equilibrium

| Source | Claim | Lean |
|---|---|---|
| (8.9.1), p. 275 | Markov probabilities on histories | `ls_markovPr`, `ls_markovProb`, `eq_8_9_1`, `ls_markov_pr_cons` |
| (8.9.2) | Conditional probabilities depend only on `s_τ` | `ls_chain`, `ls_markovPr_append`, `ls_headD_append`, `eq_8_9_2`, `ls_chain_homog`, `ls_markov_property`, `ls_markov_condPr_one` |
| — (supporting) | Date sums of Markov trees | `ls_chain_sum`, `ls_markov_marginal`, `ls_markovPr_sum` |
| (8.9.3), p. 276 | `cⁱ_t(sᵗ) = c̄ⁱ(s_t)` | `eq_8_9_3`, `eq_8_9_3_fn` |
| (8.9.4) | Kernel depends only on the state | `eq_8_9_4`, `ls_Qtilde_markov` |
| Proposition 4, p. 276 | AD relative prices not history dependent | `proposition_4`, `ls_ratio_ne_zero` |
| (8.9.5)–(8.9.6) | Debt limits and wealth history independent | `eq_8_9_5`, `eq_8_9_6` |
| (8.9.7), (8.9.11) | Policy functions `hⁱ, gⁱ` | not formalised (notation; see (8.9.8)) |
| (8.9.8), p. 277 | Bellman equation | along the equilibrium: `eq_8_9_8_value` (optimality: `proposition_3`); value functions off the equilibrium wealth not formalised |
| (8.9.9)–(8.9.10) | Recursive budget and constraints | `ls_recursive_budget` |
| (8.9.12), p. 278 | Euler/kernel equation | `eq_8_9_4`, `eq_8_8_8` |
| Definition (a), (8.9.13) | `Āⁱ(s) = yⁱ(s) + Σ Q(s'|s) Āⁱ(s')` | `ls_debtLimit_rec`, `eq_8_9_13`, `ls_fixed_beta_stochastic`, `ls_eq_8_9_13_unique`, `ls_eq_8_9_13_inverse` |
| Definition (b) | Value functions solve the consumer's problem | at the equilibrium wealth: `proposition_3`, `eq_8_9_8_value` |
| Definition (c) | Clearing | `ls_recursive_budget`, `ls_Upsilon_sum` |
| §8.9.4, p. 279 | Algorithm steps 1–5 on Example 4: Arrow prices, wealth, portfolios | `ls_ex4_ratio`, `ls_ex4_arrow_prices`, `ls_ex4_wealth`, `ls_ex4_wealth_early`, `ls_ex4_portfolios`, `ls_ex4_sequential` |

## §8.10 `j`-step pricing kernel

| Source | Claim | Lean |
|---|---|---|
| (8.10.1) | Budget with `j`-step claims | hypothesis form in `eq_8_10_5` |
| (8.10.2), p. 280 | `Q_j` from the FOCs | `eq_8_10_2` |
| (8.10.3), p. 281 | `Q_j = Σ Q₁ Q_{j−1}` (matrix powers) | `eq_8_10_3` |
| (8.10.4)–(8.10.5), p. 282 | Augmented budget and its rearrangement | `eq_8_10_5` (finitely many horizons) |
| (8.10.6a,b) | Arbitrage-free pricing formulas | `eq_8_10_6` (with `eq_8_10_3` for b) |

## §8.11 Term structure

| Source | Claim | Lean |
|---|---|---|
| p. 283 | Risk-free price `p_τ(s) = Σ Q_τ(s'|s)` | `ls_riskfreePrice`, `ls_riskfreePrice_succ` |
| (8.11.1) | Yield `ρ_τ = −log p_τ/τ` | `eq_8_11_1` |
| footnote 15 | One-period return on the risk-free claim | `ls_fn15_gross`, `ls_fn15_printed` (corrected) |
| §8.11.1, p. 284 | `P = D⁻¹ V` | `ls_unbundle_square` |
| (8.11.2) | Least squares | `eq_8_11_2` |
| (8.11.3) | Too few securities; minimum norm | `eq_8_11_3`, `eq_8_11_3_min_norm` |

## §8.12 Recursive Pareto problem

| Source | Claim | Lean |
|---|---|---|
| p. 285 | Point on the frontier: `v = u₁(c)/(1 − β)`, `P(v) = u₂(1 − c)/(1 − β)` | `ls_U_const`, `ls_rp_P`, `ls_rp_P_eq`, `ls_rp_inv` |
| pp. 285–286 | Recursive expressions for `v` and `P(v)` | `ls_rp_recursion` |
| (8.12.1)–(8.12.2) | The recursive Pareto problem | frontier proved directly: `ls_rp_jensen`, `ls_rp_mean_zero`, `ls_rp_frontier` |
| (8.12.3), envelope, p. 286 | `P'(w_s) = P'(v)` ⇒ `w_s = v` | `ls_rp_ws_eq_v` |
| p. 286 | "`P(v)` happens to be strictly concave" | `ls_rp_P_strictConcave` |
| (8.12.4), p. 287 | `c_s` independent of `s`, constant over time | `eq_8_12_4`, `ls_rp_ratio_injective` |
| footnote 16 | "Dynamic program squared" (remark) | not formalised |

## §8.13 Concluding remarks

| Source | Claim | Lean |
|---|---|---|
| pp. 287–288 | Narrative | not formalised |

## Appendix A: heterogeneous discounting

| Source | Claim | Lean |
|---|---|---|
| p. 289 (preamble) | Efficient immiserization (narrative) | `ls_impatient_consumption_tendsto_zero` |
| (8.A.1), p. 289 | `(βᵢ/β₁)ᵗ uᵢ'/u₁' = λ₁/λᵢ` | `eq_8_A_1` |
| p. 289 | Continuation weights `λᵢᵗ = (βᵢ/β₁)ᵗ λᵢ` | `ls_continuation_weights` |
| p. 290 | `λᵢᵗ → 0` for `βᵢ < β₁` | `ls_weight_tendsto_zero` |
| p. 290 | The most patient consumer eventually consumes everything | `ls_most_patient_consumes_all` |

## Appendix B: heterogeneous beliefs

The events are i.i.d. with law `μ` on a finite `S` (`π(s) = μ{s} > 0`); the path space `S^ℕ`
carries `Measure.infinitePi (fun _ ↦ μ)` and "→" for random variables means almost surely.

| Source | Claim | Lean |
|---|---|---|
| p. 290 (preamble) | Debreu preferences; common beliefs = rational expectations (narrative) | not formalised (narrative) |
| (8.B.1), p. 291 | `Uᵢ = Σ_t Σ_{sᵗ} βᵗ uᵢ(cⁱ_t) πⁱ_t` | the planner's conditions use it through `eq_8_B_2`; i.i.d. histories `ls_histProb`, `ls_histProb_pos` |
| (8.B.2), p. 291 | `(πⁱ_t/π¹_t) uᵢ'/u₁' = λ₁/λᵢ` | `eq_8_B_2` |
| p. 291 | More consumption to those who assign higher probability (narrative reading of (8.B.2)) | content is `eq_8_B_2` |
| p. 291–292 | Continuation weights `λᵢᵗ = (πⁱ_t/π¹_t) λᵢ`; continuation allocations are continuations of the original | `ls_belief_continuation_weights`, `ls_belief_continuation_foc` |
| p. 292 | Relative entropy `ent(π, πⁱ)` | `ls_ent` |
| footnote 17, p. 292 | `ent ≥ 0`, `= 0` at `πⁱ = π`, `> 0` otherwise | `ls_ent_nonneg`, `ls_ent_self`, `ls_ent_pos`, `ls_ent_eq_zero_iff` |
| footnote 18, p. 292 | Entropy and likelihood-ratio tests (narrative) | not formalised (narrative) |
| (8.B.3), p. 293 | `uᵢ'/u₁' = (λ₁/λᵢ) Π π¹/πⁱ = (λ₁/λᵢ) Π(π/πⁱ)/Π(π/π¹)` | `eq_8_B_3`, `ls_log_histProb_ratio` |
| p. 293 | The logarithm of (8.B.3) divided by `t` | `eq_8_B_3_log` |
| p. 293 | LLN: `(1/t) Σ_{τ≤t} log(π/πⁱ)(s_τ) → ent(π, πⁱ)` | `ls_lln_loglik` (from `ls_path_lln`, `ls_avg_succ`); mean of the log-likelihood ratio `ls_ent_sub` |
| (8.B.4), p. 293 | `(1/t) log(uᵢ'/u₁') → ent(π, πⁱ) − ent(π, π¹) > 0` | `eq_8_B_4` |
| p. 293 | The ratio diverges; `u₁'` bounded below by the finite endowment; `cⁱ_t → 0` | `ls_blume_easley` (with `ls_path_sum_atTop`, `ls_sum_tendsto_atTop_of_avg`) |
| p. 293 (and Blume–Easley, p. 293) | The consumer closest to the truth eventually consumes the whole endowment | `ls_best_beliefs_consumes_all` |
| (instance) | Log utility: the allocation `Y λᵢπⁱ_t/Σλⱼπʲ_t` satisfies (8.B.2) and feasibility; wrong beliefs vanish against true beliefs | `ls_logAlloc`, `ls_logAlloc_pos`, `ls_logAlloc_feasible`, `ls_logAlloc_foc`, `ls_logAlloc_wrong_beliefs_vanish` |
| §8.B.2, p. 294 | Prices reflect beliefs "asymptotically" (narrative) | not formalised (narrative; its content is `ls_best_beliefs_consumes_all`) |
| §8.B.3, p. 294 | Mispricing (narrative) | not formalised (narrative) |
| §8.B.4, p. 294 | Learning: Blume–Easley's Bayesian results | not formalised (cited results, not derived in the text) |
| §8.B.5, p. 295 | Pareto optima = competitive equilibria with heterogeneous beliefs | at the level of first-order conditions: `ls_belief_AD_iff_planner` (see corrections) |
| §8.B.5, footnote 19, p. 295 | Incomplete markets can let the less accurate consumer grow | Appendix C below |

## Appendix C: incomplete markets

| Source | Claim | Lean |
|---|---|---|
| p. 295–296 | Beker–Chattopadhyay's general theorems; Markov endowments and debt bounds; natural debt limits keep Euler equations exact (narrative) | not formalised (cited results; Euler equations are imposed with equality, as in the text) |
| footnote 20, p. 296 | Bewley models (narrative) | not formalised |
| (8.C.1)–(8.C.3), p. 296–297 | Preferences, budget, wealth | `ls_bellmanRHS` (budget and wealth substituted), `eq_8_C_5a`, `eq_8_C_8` |
| (8.C.4), p. 297 | Euler equation | hypothesis form in `ls_log_rule_euler`, `eq_8_C_13_step` |
| (8.C.5a)–(8.C.5b), p. 297–298 | Log consumer: `c = (1−β₂)a`, `b = β₂a/p` | `eq_8_C_5a`, `ls_footnote21_argmax`, `ls_footnote21_unique` |
| footnote 21, p. 297–298 | Guess-and-verify: the Bellman right side is maximised at (8.C.5b) with value `log a/(1−β₂) + v̂_t` | `ls_bellmanRHS_eq`, `ls_log_saving_ineq`, `ls_footnote21_argmax`, `ls_footnote21_unique`, `ls_vhat`, `ls_footnote21_value`; the finite-horizon limit argument is not formalised (remark) |
| (8.C.6), p. 298 | The expectation collapses; `μ'[c²']⁻¹` is `sᵗ`-measurable | `eq_8_C_6_sum`, `eq_8_C_6`, `ls_log_rule_euler` |
| (8.C.7)–(8.C.8), p. 298 | Market clearing, `c¹ = Y − (1−β₂)μb²` | `eq_8_C_8` |
| (8.C.9), p. 299 | `ξ` has conditional mean one; `ξ² ≡ 1` | `ls_xi`, `eq_8_C_9`, `ls_xi_const` |
| (8.C.10)–(8.C.11), p. 299 | `ξ¹ = Y^{1−γ}/Σπ¹Y^{1−γ}` with `μ = Y` i.i.d. | `eq_8_C_11`, `ls_xiY`, `ls_xiY_pos` |
| (8.C.12)–(8.C.13), p. 299–300 | `[c¹']^γ/c²' = (β₁/(β₂ξ¹)) [c¹]^γ/c²`, iterated | `eq_8_C_13_step`, `eq_8_C_13` |
| (8.C.14), p. 300 | `(1/T) Σ log ξ¹(s̃_j) → Σπ log Y^{1−γ} − log Σπ¹Y^{1−γ}` | `ls_xiLimit`, `ls_mean_log_xiY`, `eq_8_C_14`, `ls_sum_measureReal_singleton` |
| p. 300 | Jensen: the limit is `< −ε` at `π¹ = π` | `ls_jensen_log`, `ls_jensen_log_strict`, `ls_xiLimit_true_neg` |
| p. 300 | By continuity, also for `π¹` near `π` | `ls_xiLimit_near_neg` |
| p. 301 | `β₁ = β₂`, true beliefs ⇒ `c²_T → 0` a.s.; ratio diverges | `ls_beker_chattopadhyay`, `ls_bc_true_beliefs`, `ls_bc_ratio_diverges` |
| p. 301 | Consumer 2's beliefs are irrelevant; wrong beliefs of consumer 1, `β₁ < β₂` marginally | `ls_bc_near` (consumer 2's beliefs do not appear in `ls_beker_chattopadhyay`) |
| p. 301 | Complete markets: allocation time-invariant | `proposition_1` (pass 1) |
| (instance) | The hypotheses of the limit theorem are satisfiable | `ls_bc_instance` |
| §8.C.3, p. 301 | `γ = 1` ⇒ `ξ¹ ≡ 1`, constant ratio | `ls_xi_log`, `eq_8_C_13` |
| footnote 22, p. 302 | Paternalism (narrative) | not formalised |
| (8.C.15), p. 302 | `q⁰_t = βᵗπ_t Y₀/Y_t` | `eq_8_C_15` |
| (8.C.16), p. 302 | `λ₂ = 1 − β`, `λ₁ = β` | `ls_date_value`, `eq_8_C_16` |
| (8.C.17), p. 303 | `p_t = βY_t` | `eq_8_C_17` |
| p. 303 | `b² = 1`, `a²_{t+1} = Y_{t+1}`; the allocation `(β, 1−β)` is an incomplete-markets equilibrium for any beliefs | `ls_beneficial_asset`, `ls_beneficial_node`, `ls_beneficial_date0` |
| footnote 23, p. 303 | Consumer 1's Euler equation also loses its expectation | second conjunct of `ls_beneficial_node` |
| p. 303–304 | Why it works: endowment-proportional Arrow bundle (narrative) | not formalised (narrative) |

## Exercises

| Exercise | Lean | Not formalised |
|---|---|---|
| 8.1(a)–(b), p. 304 | `ls_familyW`, `ls_familyLagrangian`, `exercise_8_1_a`, `ls_family_interior`, `ls_family_corner`, `exercise_8_1_b`, `ls_ex1_log_le` | — |
| 8.1(c) | `ls_familyValue`, `exercise_8_1_c` (multiplier = shadow price of the endowed good) | the verbal interpretation |
| 8.1(d)–(e) | `ls_family_worker_opt`, `ls_family_decentralise`, `exercise_8_1_e` | — |
| 8.1(f) | `exercise_8_1_f` | — |
| 8.2(a)–(f), p. 305 | `exercise_8_2_b`, `exercise_8_2_c`, `exercise_8_2_e`, `exercise_8_2_f` (with the general `ls_family_*` results, `a = s`, `b = 1`) | verbal interpretation of (c) |
| 8.3, p. 305 | `ls_concave_tangent`, `ls_repValue`, `exercise_8_3_max`, `exercise_8_3_concave`, `exercise_8_3_deriv` | narrative on the representative consumer |
| 8.4(a)–(b), p. 306 | `ls_growthQ`, `exercise_8_4_b`; definitions: `po_ADEquilibrium` *(Miao)*, `ls_SequentialEquilibrium` | — |
| 8.4(c)–(f) | formulas: `exercise_8_4_g`, `exercise_8_4_g_two`, `eq_8_10_3` | numerical values (Matlab/numerical) |
| 8.4(g) | `exercise_8_4_g`, `exercise_8_4_g_two` (risk-free price = sum of contingent prices) | — |
| 8.5(a)–(c), p. 307 | `ls_concave_const_optimal`, `ls_hasSum_mod`, `ls_ex85y1`, `ls_ex85_value1`, `exercise_8_5_b`, `exercise_8_5_c` | definition (a): `po_ADEquilibrium` *(Miao)* |
| 8.6(a)–(c), p. 308 | `exercise_8_6_b` (history price = product of Arrow prices) | numerical values of (b)–(c) |
| 8.6(d) | `exercise_8_6_d`, `exercise_8_6_d_numbers` (`ρ(B) < 1` for the book's numbers) | — |
| 8.6(e) | `exercise_8_4_g` (`(Q⁵)_{s₀k}`) | numerical value |
| 8.6(f)–(h) | `exercise_8_6_g`, `ls_ex86_v_fixed`, `exercise_8_4_b`; definition: `ls_SequentialEquilibrium` | numerical values |
| 8.6(i) | `exercise_8_4_g` (`Σ_j Q(j|i)`) | numerical value |
| 8.7(a), p. 310 | `ls_markovProb`, `eq_8_9_1` (pass 1) | — |
| 8.7(b)–(f) | `ls_log_pareto_node`, `exercise_8_7_b`, `exercise_8_7_d`, `exercise_8_7_theta`; welfare theorems `ls_first_welfare`, `ls_second_welfare` | — |
| 8.7(g) | natural debt limits: `eq_8_9_13`, `ls_eq_8_9_13_inverse` (pass 1) | — |
| 8.7(h)–(k) | `ls_ex87Q`, `exercise_8_7_h`, `exercise_8_7_i`, `exercise_8_7_j`, `exercise_8_7_k` | numerical entries of `Q⁵` |
| 8.8(a)–(b), p. 311 | `ls_convex_tangent`, `exercise_8_8_b`, `exercise_8_8_b_quadratic`, `exercise_8_8_b_numbers` | — |
| 8.8(c)–(e) | `exercise_8_8_c`, `exercise_8_8_d` | — |
| 8.9(a)–(e), p. 312 | `ls_log_optimal`, `ls_linear_optimal`, `ls_ex89y2`, `ls_hasSum_odd`, `ls_hasSum_even`, `exercise_8_9_b`, `exercise_8_9_optimal`, `exercise_8_9_c`, `exercise_8_9_e` | definitions (a), (d) |
| 8.10(a)–(c), p. 313 | as Exercise 8.9; `exercise_8_10_b` | — |
| 8.10(d)–(e) | `ls_ex810q`, `exercise_8_10_d`, `exercise_8_10_e` | — |
| 8.11, p. 314 | `exercise_8_11_bond`, `exercise_8_11_prob`, `exercise_8_11_rep` | — |
| 8.12, p. 315 | `exercise_8_12` | — |
| 8.13(a)–(c), p. 315 | `ls_ex813P`, `ls_ex813y1`, `exercise_8_13_aggregate`, `exercise_8_13_euler`, `exercise_8_13_debt_limits`, `exercise_8_13_b`, `exercise_8_13_c` | definition (a): `ls_SequentialEquilibrium` |
| 8.14(a)–(b), p. 316 | `exercise_8_14_a`, `exercise_8_14_b`, `ls_alpha_wealth_share` (pass 1) | the "defence" of the representative agent (narrative) |
| 8.14(c) | `exercise_8_14_c`, `exercise_8_14_c_no_aggregate`; (i)–(ii): Propositions 1–2 and `ls_equivalence` (pass 1) | verbal description of (i) |
| 8.14(d) | `exercise_8_14_d_wealth`, `exercise_8_14_d_share`, `exercise_8_14_d_le_one`, `exercise_8_14_d_counterexample` | economic intuition |
| 8.14(e) | `exercise_8_14_e_never`, `exercise_8_14_e_values`, `exercise_8_14_e_default` | — |
| 8.15(a)–(c), p. 317 | `exercise_8_15_b`, `exercise_8_15_c`, `ls_log_optimal` | definition (a) |
| 8.16(a)–(f), p. 318 | `exercise_8_16_a`, `ls_share`, `ls_share_eq_ratio`, `exercise_8_16_b`, `exercise_8_16_c`, `exercise_8_16_d`, `exercise_8_16_e`, `exercise_8_16_f` | — |
| 8.17 Part I, p. 319 | as Exercise 8.13 (log utility is a special case): `exercise_8_13_b`, `exercise_8_13_c` | — |
| 8.17 Part II | `exercise_8_17_e`, `ls_log_pareto_node`, `ls_ex817w`, `exercise_8_17_h`, `exercise_8_17_i` | definition (g) |
| 8.18(a)–(c), p. 320 | `exercise_8_18_a`, `exercise_8_18_c`, `ls_log_optimal` | definition (b) |
| 8.19(a)–(c), p. 321 | `exercise_8_18_a`, `exercise_8_19_c` | definition (b) |
| 8.20(a)–(e), p. 322 | (a) `ls_markovProb`, `eq_8_9_1`; (c)–(e) `exercise_8_4_b`, `exercise_8_20_e` | definitions (b), (d) |
| 8.20(f)–(g) | `exercise_8_20_f` | (g) interpretive (prices use only the subjective `P`, as the formulas show) |
| 8.21, p. 323 | `exercise_8_21`, `exercise_8_21_hint1`, `exercise_8_21_hint2`, `exercise_8_21_hint3`; finite version `ls_ent_nonneg`, `ls_ent_self` | — |
| 8.22(a)–(d), p. 323 | `exercise_8_22_a`, `exercise_8_22_b`, `exercise_8_22_c` | (d) narrative |
| 8.23(a)–(f), p. 324 | `exercise_8_23_d`, `ls_ex823_ratio_strictMono`, `exercise_8_23_e`, `exercise_8_23_e_envelope` | (f) narrative; `P` concave and differentiable is a hypothesis, as in the text |
| 8.24(a)–(d), p. 325 | `exercise_8_25_a`, `exercise_8_25_b`, `ls_recoveryQ`, `exercise_8_24_c`, `exercise_8_24_d_perron`, `exercise_8_24_d` | — |
| 8.25(a)–(d), p. 326 | `exercise_8_25_a`, `exercise_8_25_b`, `ls_growthQ`, `exercise_8_25_d`, `exercise_8_25_d_instance`, `exercise_8_25_P_identified` | — |
| 8.26(a)–(c), p. 327 | `exercise_8_26_a`, `exercise_8_4_g`, `exercise_8_26_c`, `exercise_8_26_c_counterexample` | — |
| 8.27(a)–(c), p. 328 | `exercise_8_27_a_interior`, `exercise_8_27_a_corner`, `exercise_8_27_c_aux1`, `exercise_8_27_c_budget`, `exercise_8_27_c_aux2_prices`, `exercise_8_27_c_aux2` | definition (b) |
| 8.28(a)–(d), p. 329 | `ls_ex828P`, `ls_recoveryQ`, `exercise_8_28_c`, `exercise_8_28_d` | definitions (a), (c) |

"Definitions" of competitive equilibria asked for in the exercises are the ones formalised in
pass 1 (`po_ADEquilibrium` *(Miao)*, `ls_SequentialEquilibrium`, the recursive budget
`ls_recursive_budget`); they are not restated per exercise. Numerical parts left out: Exercise
8.4(c)–(f), 8.6(b), (c), (e), (h), (i) and the entries of `Q⁵` in 8.7(k) (exact values of the
closed forms proved above).

## Beyond the text, deferred

None of the deferred items of the proposal (decision 5) belongs to this pass.
