# Source map: Ljungqvist and Sargent, Chapter 16 (Optimal Taxation with Commitment)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 16, printed pp. 661–755. All Lean names are in the namespace
`LS.OptimalTaxation`; Chapter 11's `LS.FiscalPoliciesGrowth.firm_euler` and `eq_11_5_7` and
Miao's event tree `Miao.CompleteMarkets.POProb` are imported. Departures and printed errors are
in [corrections](corrections.md). This map covers §16.1–§16.20 and the analytic parts of
Exercises 16.1–16.13.

Conventions. `RamseyEconomy` holds `β`, `δ`, `F`, `F_k`, `F_n`, `u_c`, `u_ℓ`; leisure is
`1 − n_t`. `hhQ R t = ∏_{i<t} R_i⁻¹` is `q_t⁰`. On the event tree a history is a `List S`, newest
shock first; `stNodeSum G [] t` is the sum over the date-`t` nodes, `stQ p` the Arrow–Debreu
prices, `kk h` is `k_{t+1}(sᵗ)` and `stKin k₀ kk` the capital available at a node.

## §16.1–§16.3 Introduction, economy, Ramsey problem

| Source | Claim | Lean |
|---|---|---|
| §16.1, pp. 661–664, fn 1 | Introduction, literature | not formalised (narrative) |
| (16.2.1)–(16.2.3), p. 664 | Preferences, time, technology | `RamseyEconomy`, `rmFeasible` |
| (16.2.4), p. 664 | Euler's theorem `F = F_k k + F_n n` | `eq_16_2_4` |
| (16.2.5), p. 665 | Government budget | in `rmIsCE` |
| (16.2.6), p. 665 | Household budget | in `rmIsCE` |
| (16.2.7)–(16.2.11), p. 665 | Household first-order conditions | `eq_16_2_11` |
| (16.2.12), p. 666 | No-arbitrage from (16.2.9)–(16.2.10) | `eq_16_2_12` |
| (16.2.13), p. 666 | Consolidated budget | `eq_16_2_13` |
| p. 666 | Unbounded budget set unless (16.2.12) | `hh_unbounded_of_arbitrage`, `eq_16_2_12_of_bounded` |
| (16.2.14)–(16.2.16), pp. 666–667 | Present-value budget under transversality | `hhQ`, `hhQ_succ`, `hhWealth`, `hh_pv_finite`, `hh_pv_partial`, `eq_16_2_14_partial`, `eq_16_2_14` |
| p. 667 | Why the household respects the transversality conditions | not formalised (narrative) |
| (16.2.17)–(16.2.18), p. 667 | Firm: marginal products, zero profits | `eq_16_2_18`, `hh_firm_zero_profit`, `hh_profit_bounded_ray` |
| §16.3, p. 668 | Feasible allocation, price system, policy, competitive equilibrium | `rmFeasible`, `rmIsCE`, `pr_ce_instance` (correction 4) |
| §16.3, p. 668 | Ramsey problem | `rmIsRamsey` |
| §16.3, p. 668, fn 2 | Restricting `τ₀^k` | built into `rmIsRamsey` (same `τ₀^k`); fn 2 narrative |

## §16.4 Zero capital tax (Chamley)

| Source | Claim | Lean |
|---|---|---|
| p. 669 | Revenue identity `τ^k rk + τⁿwn = F − r̃k − w̃n` | `rm_chamley_revenue` |
| p. 669 | Household budget redundant | `rm_household_budget` |
| (16.4.1)–(16.4.2), p. 669 | Lagrangian and FOC for `k_{t+1}` | `rmChamleyK`, `eq_16_4_2` |
| pp. 669–670 | Interpretation of (16.4.2) | not formalised (narrative) |
| (16.4.3), p. 670 | Steady-state (16.4.2) | `eq_16_4_3` |
| (16.4.4), p. 670 | Steady-state Euler | `eq_16_4_4` |
| (16.4.5), p. 670 | `(θ + Ψ)(r − r̃) = 0` | `eq_16_4_5` |
| Proposition 1, p. 670 | Limiting capital tax zero | `proposition_1`, `proposition_1_seq` |

## §16.5 Primal approach

| Source | Claim | Lean |
|---|---|---|
| (16.5.1)–(16.5.2), p. 671 | PV budget in Arrow–Debreu prices | `eq_16_2_14_partial`, `hhQ` |
| Steps 1–4, p. 672 | The primal recipe | `pr_implementable_ce`, `pr_primal_approach` |
| (16.5.3), p. 672 | `q_t⁰ = βᵗu_c(t)/u_c(0)`, `(1 − τⁿ)w = u_ℓ/u_c` | `eq_16_5_3`, `eq_16_5_3a` |
| (16.5.4), p. 672 | Arbitrage in Arrow–Debreu prices | `eq_16_5_4` |
| (16.5.5)–(16.5.6), p. 673 | Implementability condition | `prImpl`, `prA`, `eq_16_5_5` |
| Step 2–3, p. 673 | CE iff feasible + implementable (+ capital TVC) | `pr_primal_approach` (correction 5) |
| Step 3, p. 673 | Ramsey problem = primal problem | `prIsPrimalOpt`, `pr_ramsey_iff_primal` |
| Step 3, p. 673 | Convexity "expenditures small enough" | not formalised (assumed; correction 7) |
| (16.5.7), p. 673 | `V(c, n, Φ)` | `prV` |
| (16.5.8), p. 673 | Lagrangian FOCs for `c_t`, `n_t`, `k_{t+1}`, `c_0`, `n_0` | `pr_J_deriv_c`, `pr_J_deriv_n`, `pr_J_deriv_k`, `pr_J_deriv_c0`, `pr_J_deriv_n0` |
| fn 3, p. 673 | Multipliers differ across formulations | not formalised (remark) |
| (16.5.9a–d), p. 674 | Ramsey conditions | `eq_16_5_9` |
| (16.5.10), p. 674 | The system to solve | feasibility `rmFeasible`, (16.5.10b) `eq_16_5_5` |
| Step 4, p. 674 | Recovering prices, taxes | `prR`, `prTauN`, `prTauK`, `prWealth`, `prDebt`, `pr_initial` |
| fn 4, p. 674 | Iterative algorithm; `Φ ≥ 0` | not formalised (algorithm; sign of multiplier, correction 7) |
| (16.5.11), p. 675 | `1 = β(F_k + 1 − δ)` | `eq_16_5_11` |
| (16.5.12), p. 675 | `1 = β[(1 − τ^k)F_k + 1 − δ]` | `eq_16_5_12` |
| p. 675 | Limiting `τ^k = 0` | `pr_zero_capital_tax` |

## §16.6 Taxation of initial capital

| Source | Claim | Lean |
|---|---|---|
| (16.6.1), p. 675 | `∂J/∂τ₀^k = Φu_c(0)F_k(0)k₀ > 0` | `eq_16_6_1` |
| p. 675 | `Φ = 0` gives the first best (`V = u`) | `pr_V_phi_zero`, `lv_first_best_taxes` |
| p. 676 | Capital levy: `τⁿ = 0`, `τ_t^k = 0` (`t ≥ 1`) | `lv_capital_levy` |
| p. 676 | Raising `τ₀^k` lowers `Φ` | not formalised (comparative statics of the multiplier, requires solving the Ramsey problem) |

## §16.7 Nonzero capital tax due to incomplete taxation (Correia)

| Source | Claim | Lean |
|---|---|---|
| p. 676 | `p^z = F_z`, extra income `∑ q⁰p^zZ` | in `eq_16_7_1` |
| (16.7.1), p. 676 | Implementability with `Z` | `eq_16_7_1` |
| (16.7.2), p. 676 | `V(c, n, k, Φ)`; `V_k = −Φu_cZF_{zk}` | `crV`, `eq_16_7_2` |
| (16.7.3), p. 677 | FOC for `k_{t+1}` | `eq_16_7_3` |
| (16.7.4), p. 677 | Steady state | `eq_16_7_4` |
| p. 677 | `τ^k = −V_k/(θF_k) = Φu_cZF_{zk}/(θF_k)` | `cr_capital_tax` |
| p. 677 | Sign of `τ^k` is the sign of `F_{zk}` | `cr_capital_tax_sign` |
| p. 677 | Stiglitz; Jones–Manuelli–Rossi examples | not formalised (narrative) |

## §16.8 A stochastic economy

| Source | Claim | Lean |
|---|---|---|
| (16.8.1)–(16.8.2), p. 678 | Event tree, preferences, feasibility | `Miao.CompleteMarkets.POProb`, `stNodeSum`, `st_nodeSum_succ`, `st_nodeSum_add`, `st_nodeSum_const_mul`, `st_nodeSum_sub`, `st_nodeSum_eq_zero`, `st_nodeSum_congr` |
| (16.8.3)–(16.8.4), pp. 678–679 | Government and household budgets | `stKin`, `stWealth`; in `zh_alternative_policy`, `eq_16_8_7` |
| (16.8.5a–c), p. 679 | Household FOCs | `eq_16_8_5` |
| p. 679 | Conditional expectation | `pc (s :: h)` weights (module convention) |
| (16.8.6), p. 679 | No-arbitrage | `eq_16_8_6` |
| p. 680 | Consolidation; bounded budget sets | `st_consolidate`, `eq_16_8_6_of_bounded` |
| (16.8.7), p. 680 | Present-value budget | `stQ`, `st_pv_finite`, `eq_16_8_7` |
| (16.8.8), p. 680 | Arrow–Debreu prices | `eq_16_8_8` |
| (16.8.9), p. 680 | No-arbitrage in AD prices | `eq_16_8_9` |
| (16.8.10), p. 680 | Transversality conditions (pathwise as printed) | `stPath`, `st_mem_path`, `stFirstTrue`, `st_firstTrue_eq_zero`, `st_pathwise_tvc_insufficient` (correction 1) |
| (16.8.11), p. 681 | Firm pays marginal products | `eq_16_2_18` (the static problem is unchanged) |

## §16.9 Indeterminacy of debt and capital taxes

| Source | Claim | Lean |
|---|---|---|
| p. 681 | Labour tax uniquely determined | `eq_16_8_5` (first component, with (16.8.11b)) |
| (16.9.1)–(16.9.2), pp. 681–682 | Zhu's alternative policy | `zhTau`, `zhDebt` |
| p. 682, invariance 1 | Euler unchanged | `zh_euler` |
| p. 682, invariance 2 | Market value of debt unchanged | `zh_debt_value` |
| p. 682, invariance 3 | Net revenue unchanged | `zh_net_revenue`, `zh_revenue`, `zh_wealth` |
| p. 682 | Alternative policy feasible, same allocation | `zh_alternative_policy` |
| p. 682 | Infinitely many such `ε` | `zh_infinitely_many`, `zh_one_state_unique` (correction 3) |
| (16.9.3), p. 682 | Risk-free debt `b̄ = E[u_c b]/E[u_c]` | `eq_16_9_3` |
| (16.9.4), p. 682 | The offsetting `ε` satisfies (16.9.1) | `eq_16_9_4` |
| (16.9.5), p. 683 | Capital tax set one period ahead | `eq_16_9_5` |

## §16.10 A Ramsey plan under uncertainty

| Source | Claim | Lean |
|---|---|---|
| (16.10.1), p. 683 | Implementability on the tree | `eq_16_10_1` |
| (16.10.2), p. 684 | `V` | `prV` |
| (16.10.3), p. 684 | Lagrangian; FOC for `k_{t+1}(sᵗ)` | `ea_J_deriv_k`; `c_t`, `n_t` as `pr_J_deriv_c`, `pr_J_deriv_n` (weights `βᵗπ_t`) |
| (16.10.4a,b), p. 684 | Ramsey conditions | `eq_16_10_4` |
| p. 684, fn 5 | Time-invariant rules `c(s, k)`, … when `s` is Markov | not formalised (suggestion, "suggest"); used as the setting of Proposition 2 |

## §16.11 Ex ante capital tax varies around zero

| Source | Claim | Lean |
|---|---|---|
| p. 685 | Stationary ergodic Markov equilibrium on `S × [0, k̄]` | finite-support version (correction 9) |
| fn 6, p. 685 | The bound `k̄` | `ea_capital_bound_concave`, `ea_capital_bound` |
| (16.11.1), p. 685 | Ex ante tax = (16.9.5) | `eq_16_11_1` |
| Proposition 2, p. 686 | (a), (b) | `zpGamma`, `proposition_2`, `proposition_2_econ`, `zp_prob_one`, `zp_prob_pos` |
| p. 686 | CRRA-separable: `V_c/u_c = 1 + Φ(1 − σ)`, zero ex ante tax | `ea_crra_H`, `proposition_2_const` |
| p. 686 | Chari–Christiano–Kehoe simulations | not formalised (numerical) |
| p. 686 | Nonstochastic steady state: ratio constant | `proposition_2_const` (constant `H`) |
| (16.11.2), p. 687 | Sign of `τ̄` | `eq_16_11_2` |
| (16.11.3)–(16.11.4), p. 687 | `H = V_c/u_c`, recursion | `eq_16_11_4` |
| (16.11.5), p. 687 | Sign via `H` vs `E[ωH]/E[ω]` | `eq_16_11_5`, `ea_eq_16_11_5_needs_H_pos` (correction 2) |
| (16.11.6), p. 687 | Stationary correspondence; `ΓH* = H*` | `eq_16_11_6`, `zp_gamma_const`, `zp_gamma_neg` |
| (16.11.7), p. 688 | `H⁻`, `H⁺` attained | finite support (correction 9) |
| (16.11.8), p. 688 | Minimum/maximum propagates; `H` constant | `zp_min_step`, `zp_constant_of_le`, `zp_constant_of_ge` |

## §16.12 A stochastic economy without capital (Lucas–Stokey)

`luW β P h = βᵗπ_t(sᵗ)`; `luB0 b₀` is `b₀` at the root and `0` elsewhere, so (16.12.3c,d) are
(16.12.3a,b) at the root with `c₀ − b₀`.

| Source | Claim | Lean |
|---|---|---|
| (16.12.1), p. 689 | Technology `c + g = n`, wage one | hypothesis `hfeas` throughout |
| (16.12.2), p. 689 | Implementability | hypothesis `hImpl` of `eq_16_12_8` (from `eq_16_10_1`) |
| fn 7, p. 689 | Time consistency with debt of all maturities (Lucas–Stokey; Alvarez–Kehoe–Neumeyer) | not formalised (literature remark); stale chapter reference, correction 15 |
| (16.12.3a–d), p. 690 | Ramsey first-order conditions | hypotheses `ha`, `hb` (with `luB0`), `luW`, `luB0` |
| (16.12.4), p. 690 | Eliminating `θ_t` | `eq_16_12_4` |
| p. 690 | Allocation depends on current `g` only | `lu_history_independent` (uniqueness of the root assumed, correction 12); instance `lu_log_unique` |
| (16.12.5), p. 691 | Eliminating `θ₀` | `eq_16_12_5` |
| p. 691 | `b₀` matters at `t = 0` only; sign of time inconsistency | `eq_16_12_5`; see §16.12.3 row |
| (16.12.6), p. 691 | Implementability in taxes | `eq_16_12_6` |
| (16.12.7a,b), p. 691 | Multiplying the FOCs by `c`, `n` | `eq_16_12_7a`, `eq_16_12_7b` |
| fn 8, p. 692 | Quadratic form negative under strict concavity | `lu_fn8_square`, `lu_fn8`, `lu_fn8_le` |
| (16.12.8), p. 692 | `ΦQ + ∑ βᵗπθg + θ₀b₀ = 0` | `eq_16_12_8`, `lu_nodeSum_mono`, `lu_nodeSum_zero`, `lu_le_nodeSum` |
| (16.12.9), p. 692 | `Φ = 0` ⇒ `u_c = u_ℓ = θ` | `eq_16_12_9` |
| p. 693 | `Φ = 0` ⇒ PV of `g` is `−b₀`, `τⁿ = 0` | `lu_phi_zero_pv`, `lu_phi_zero_tax` |
| p. 693 | Excess claims returned lump sum | not formalised (narrative) |
| p. 693 | `b₀ = 0`, some `g > 0` ⇒ `Φ > 0` | `lu_phi_pos` |
| §16.12.1, pp. 693–694 | Computational strategy, steps 1–4 | not formalised (algorithm); its equations are `eq_16_12_4`, `eq_16_12_8`; step 4 refers to (16.12.8) correctly |
| (16.12.10a), p. 694 | `1 − τⁿ = u_ℓ/u_c` | `eq_16_12_10a` |
| (16.12.10b), p. 694 | Arrow prices | `eq_16_8_5` (pass 1) |
| (16.12.11), p. 694 | Budget in `x = u_c b` | `eq_16_12_11` |
| (16.12.12), p. 695 | Markov version | `eq_16_12_14` (the vector form) |
| (16.12.13)–(16.12.14), p. 695, fns 9–10 | `x = (I − βΠ)⁻¹[u_c(n − g) − u_ℓn]` | `lu_fixed_zero`, `lu_isUnit`, `eq_16_12_14` |
| (16.12.15), p. 695 | `b = x/u_c` | definition (no claim) |
| (16.12.16), p. 696 | Root budget | `eq_16_12_11` at the root |
| p. 696, algorithm step 3 | "raising Φ if the left side of (16.12.8) exceeds …" | not formalised (algorithm); wrong equation number, correction 14 |
| p. 696 | `3S + 3` equations | not formalised (counting remark) |
| §16.12.3, p. 696 | Definitions of continuation and time-`t` Ramsey plans; "key outcome": not time consistent | `sm_time_inconsistent` (at the level of first-order conditions, correction 13) |

## §16.13 Examples of labour tax smoothing

| Source | Claim | Lean |
|---|---|---|
| §16.13.1, p. 697 | `g` constant ⇒ constant allocation and tax | `sm_ex1_constant`, `sm_ex1_tax` |
| §16.13.1, p. 697 | Budget balanced each period | `sm_ex1_balanced` |
| §16.13.2, p. 697 | Same allocation for `t ≠ T` | `lu_history_independent` |
| §16.13.2, p. 697 | Positive revenue `τ̂ⁿn̂ > 0` for `t ≠ T` | `sm_ex2_revenue` |
| §16.13.2, p. 697 | Sign of the tax at `T` indeterminate | not formalised (a non-claim) |
| §16.13.2, p. 698 | `b_t < b_{t−1} < 0` before `T` | `sm_ex2_debt` (for `t ≤ T − 1`; correction 16) |
| §16.13.2, p. 698 | Debt rolled over after `T`, interest = `τ̂ⁿn̂` | `sm_ex2_rollover` |
| §16.13.3, p. 698 | `(c_T, n_T) = (ĉ, n̂)` if `g_T = 0`; revenue positive | `lu_history_independent`, `sm_ex2_revenue` |
| §16.13.3, pp. 698–699 | Debt management with Arrow securities (insurance) | not formalised (narrative description of the debt path) |
| (16.13.1a,b), p. 699 | Log–linear specialisation | `eq_16_13_1a`, `eq_16_13_1b` |
| p. 699, fn 11 | `c₀ > c` iff `b₀ > 0`; `τ₀ⁿ < τⁿ`; interiority via large `κ` | `sm_c0_vs_c`, `sm_tax_order`; fn 11 not formalised (assumption) |
| p. 700 | `p₀ = βc₀/c > β = p` | `sm_price_order` |
| p. 700, fn 12 | `Φb₀` increasing in `b₀` | not formalised (comparative statics of the multiplier) |
| pp. 700–701 | Interpretation, commitment, continuation planners | not formalised (narrative; chapter 20) |

## §16.14 Lessons for optimal debt policy

| Source | Claim | Lean |
|---|---|---|
| p. 701, fn 13 | Three lessons; AMSS numerical proximity | not formalised (narrative, numerical) |
| (16.14.1), p. 702 | Debt = PV of surpluses | `sm_forward`, `sm_forward_tendsto`, `sm_weighted_budget`, `eq_16_14_1` |
| p. 702 | Markov `g` ⇒ debt a function of the current state | `sm_markov_nodeSum`, `eq_16_14_1_markov` |
| p. 702, fn 14 | Example 3 nonstationary | not formalised (remark) |
| (16.14.2), p. 703 | Budget in time `t − 1` values | `eq_16_14_2` |
| (16.14.3), p. 703 | End-of-period debt = PV | `eq_16_14_3` |
| pp. 703–704 | End-of-period debt a function of `(s, k)` | not formalised (rests on the time-invariant rules of fn 5, which the book does not establish) |
| p. 704, fn 15 | Barro, Sargent–Velde, Werning | not formalised (narrative) |

## §16.15 Taxation without state-contingent debt (AMSS)

| Source | Claim | Lean |
|---|---|---|
| (16.15.1), p. 705 | Budget with risk-free debt and transfers | hypothesis of `eq_16_15_5` |
| (16.15.2), p. 705 | `u_ℓ/u_c = 1 − τⁿ` | `eq_16_12_10a` |
| (16.15.3), p. 706 | Risk-free Euler | `eq_16_15_3` |
| (16.15.4), p. 706 | Surplus `z(c, g, T)` | `eq_16_15_4` |
| (16.15.5), p. 706 | Budget with prices substituted | `eq_16_15_5` |
| (16.15.6)–(16.15.7), pp. 706–707 | Forward solution under the natural debt limit | `eq_16_15_6` |
| (16.15.8), p. 707 | Measurability of the right side w.r.t. `s^{t−1}` | `eq_16_15_8` |
| (16.15.9), p. 707 | Ramsey problem | constraints as in `eq_16_15_6`; transfers set aside as in the book |
| p. 708 | Signs of `γ_t`; a negative `γ` at one successor implies a positive one at another | `eq_16_15_11b` (with `u_c > 0` the weighted sum of the `γ`'s is zero) |
| (16.15.10a,b), pp. 708–709, fn 16 | Lagrangian via Abel summation | `amTree`, `amPsi`, `amGam`, `am_tree_eq`, `am_abel`, `eq_16_15_10a` (finite horizon) |
| (16.15.11a), p. 709 | FOC for `c_t` | `eq_16_15_11a` |
| (16.15.11b), p. 709 | FOC for `b_{t+1}` | `eq_16_15_11b` |
| p. 709 | Two differences from (16.12.4) | `am_tail_is_ls` (with `γ = 0` they coincide) |
| §16.15.1, p. 710 | `g` eventually deterministic ⇒ `γ = 0`, `Ψ` constant, tail = Lucas–Stokey with `Φ = Ψ_∞` | `am_deterministic`, `am_tail_is_ls` |
| (16.15.12), p. 711 | Covariance decomposition | `eq_16_15_12` |
| p. 711 | Quasi-linear ⇒ `Ψ` martingale | `am_martingale_tree` |
| p. 711, fn 17 | Nonnegative martingale converges a.s. (Doob) | `am_doob` |
| p. 711 | `Ψ_t → 0` a.s. for stationary `g` with positive variance (AMSS) | beyond the text, deferred (fn 18 disputes the published lemma) |
| p. 712 | `Ψ_∞ = γ_∞ = 0` ⇒ `τⁿ_∞ = 0` | `am_tail_first_best` |
| pp. 712–713, fn 18 | Contradiction argument; critique of AMSS lemma 3 | not formalised (part of the deferred `Ψ → 0`) |
| p. 713 | General preferences: zero or nondegenerate limit | not formalised (open characterisation) |
| (16.15.13), p. 713 | Quasi-linear FOC | `eq_16_15_13` |
| (16.15.14)–(16.15.15), p. 714 | `c̃ < c₀`; tax raised after `g_T = g` | `am_ctilde_lt_c0` |
| p. 714 | `Ψ_T` falls to zero if `g_T = 0`; transfers | not formalised (requires solving the Ramsey problem) |
| pp. 715–716 | Comparison economies, welfare, commitment | not formalised (narrative) |

## §16.16 Nominal debt as state-contingent real debt

| Source | Claim | Lean |
|---|---|---|
| (16.16.1)–(16.16.4), pp. 718–719 | Cash–credit economy, budget, CIA | hypotheses of the theorems below |
| (16.16.5)–(16.16.6), p. 719 | Household FOCs | `eq_16_16_6` |
| p. 719 | MRS, `u₁/u₂ = R` | `ck_mrs` |
| (16.16.7), p. 720 | Nominal rate | `eq_16_16_7` |
| p. 720 | `R ≥ 1` | `ck_R_ge_one` (from the multipliers) |
| (16.16.8)–(16.16.9), p. 720, fn 21 | Open-market budget; `M₀ = B₀ = 0` | hypotheses of `eq_16_16_10`; fn 21 not formalised (remark) |
| (16.16.10), p. 721 | Closed form for `B_{t+1}` | `eq_16_16_10` (corrected), `ck_eq_16_16_10_printed_false` (correction 17) |
| Assumption 1, p. 721 | `u = V(f(c₁, c₂), ℓ)`, `f` homothetic | hypotheses of `ck_homothetic`, `ck_assumption1` |
| p. 721 | Friedman rule optimal (CCK) | `ck_R_one` (the verification the book gives) |
| pp. 721–722, Assumption 2 | Sign problem; positive debt needed | `ck_sign_problem` |
| (16.16.11)–(16.16.13), pp. 722–723 | Nonmonetary budget, PV budget, household FOCs | `eq_16_16_13` |
| (16.16.14), p. 723 | Implementability | `eq_16_16_14` |
| (16.16.15)–(16.16.16), p. 723 | Ramsey FOCs | `eq_16_16_16` |
| fn 22, p. 723 | Homotheticity identity | `ck_homothetic` |
| p. 724, fn 23 | `u₁ = u₂`, `τ^{c1} = 0` | `ck_assumption1`, `ck_tau_c1_zero` |
| (16.16.17), p. 724 | Debt as PV | `eq_16_16_17` with `eq_16_14_1` |
| (16.16.18)–(16.16.19), pp. 724–725 | Price-level rule, money supply | hypotheses of `eq_16_16_20`, `ck_R_one` |
| (16.16.20), p. 725 | `(M + B)/P = b` | `eq_16_16_20` |
| p. 725 | Verification `R_t = 1` | `ck_R_one` (correction 18: `n_t` dropped) |
| pp. 725–726 | Nonmonetary budget implies the monetary one | not formalised (the book calls it redundant; (16.16.20) is `eq_16_16_20`) |
| §16.16.4, p. 727 | Sticky prices (Schmitt-Grohé–Uribe, Siu) | not formalised (literature); stale footnote reference, correction 15 |

## §16.17 Relation to fiscal theories of the price level

| Source | Claim | Lean |
|---|---|---|
| p. 727 | Chapter 27 forward reference | not formalised |
| (16.17.1), p. 728 | Valuation equation | `eq_16_17_1` |
| p. 728 | Cochrane vs Niepelt | not formalised (interpretive debate) |
| §16.17.2, p. 729, fns 24–25 | Quantity theory; proportional price increase | `fp_scale_R`, `fp_scale_budget`; fn 25 not formalised (remark) |
| §16.17.3, p. 730 | Peg: proportional indeterminacy | `fp_scale_R` |
| (16.17.2)–(16.17.3), p. 730 | Budgets with lump-sum taxes | hypotheses of `eq_16_17_4`, `eq_16_17_5` |
| pp. 730–731 | Sunspot indeterminacy under a peg | `fp_sunspot` |
| §16.17.4, p. 731 | Money rule: CIA binds when `R > 1` | `fp_cia_binds` |
| (16.17.4), p. 731 | Fiscal rule is the budget; determinate for `t ≥ 1` | `eq_16_17_4`, `fp_fiscal_determinate` |
| (16.17.5), p. 732, fn 26 | `P₀` indeterminate | `eq_16_17_5`; fn 26 not formalised (remark) |
| p. 732 | Bassetto; chapter 27 | not formalised (narrative) |

## §16.18 Zero tax on human capital (Jones–Manuelli–Rossi)

| Source | Claim | Lean |
|---|---|---|
| (16.18.1)–(16.18.4), pp. 733–734 | Technologies, resources, PV budget | hypotheses below |
| p. 734 | Homogeneity: `H = H_x x + H_h h` | `jm_euler_homog` |
| (16.18.5a–f), p. 734 | Household FOCs | hypotheses of `eq_16_18_6`, `eq_16_18_8` |
| (16.18.6), p. 734 | Human-capital Euler | `eq_16_18_6` |
| (16.18.7), p. 734 | PV simplification | `eq_16_18_7` (finite horizon), `jm_pv_human_capital` |
| (16.18.8a–d), p. 735 | Prices and taxes from the allocation | `eq_16_18_8` |
| (16.18.9), p. 736 | Extra constraint | `eq_16_18_9` |
| (16.18.10), p. 736 | Implementability | `eq_16_18_10` |
| (16.18.11)–(16.18.12), p. 736 | `V`, Lagrangian | `jm_V_derivs`, `jm_V_n_equal` |
| p. 737 | Steady states of (16.18.12) and of the Ramsey problem coincide | `jm_steady_constraint` (the constraint holds at the steady state; convergence assumed in the book) |
| (16.18.13a–g), p. 737 | Steady-state FOCs | hypotheses of the next rows |
| (16.18.14), p. 737 | `θ/ν = H_n/(F_eM_n)` | `eq_16_18_14`, `jm_V_n_equal` |
| (16.18.15), p. 737 | Substituted into the `h` condition | `eq_16_18_15` (correction 19) |
| (16.18.16)–(16.18.17), p. 737 | | `eq_16_18_16`, `eq_16_18_17` |
| p. 738 | `τⁿ = τ^m = 0` | `jm_tau_zero` |

## §16.19 Should all taxes be zero?

| Source | Claim | Lean |
|---|---|---|
| (16.19.1), p. 738 | `1 + τ^c = (u_c/u_ℓ)F_eM_n` | `eq_16_19_1` |
| (16.19.2), p. 738 | `F_eM_n = −V_{nm}/V_c` | `jm_V_derivs`, `eq_16_19_2` |
| (16.19.3), p. 738 | `τ^c` formula | `eq_16_19_3` |
| p. 738 | `Φ = 0` ⇒ `τ^c = 0` | `jm_tau_c_first_best` |
| (16.19.4), p. 738 | `τ^c = 0` iff | `eq_16_19_4` |
| p. 738 | CRRA-multiplicative and log classes | `jm_crra_partials`, `jm_crra_class`, `jm_log_class` |
| p. 739 | Steady-state debt `b = βg/(β − 1)` | `jm_steady_debt`, `jm_steady_debt_printed_false` (correction 20) |

## §16.20 Concluding remarks

| Source | Claim | Lean |
|---|---|---|
| §16.20, pp. 739–741, fn 27 | Is physical capital special; Domeij–Heathcote; Aiyagari (1995); GKT; reputation | not formalised (narrative); "chapter 27" for reputation is chapters 24–25, correction 15 |

## Exercises, pp. 741–755

| Source | Claim | Lean |
|---|---|---|
| Exercise 16.1(a), p. 741 | Optimal source-based capital tax `τ̂^k = 0` at every date | `exercise_16_1_a` |
| Exercise 16.1, p. 741 | Production efficiency `F_k = r^*` maximises `F − r^*k` | `exercise_16_1_efficiency` |
| Exercise 16.1(b), p. 741 | Comparison with the closed economy | not formalised (interpretation; closed economy: `pr_zero_capital_tax`, `eq_16_6_1`); correction 29 |
| Exercise 16.2(a), p. 742 | Prices and wedges with consumption and labour taxes | `exercise_16_2_a_prices` |
| Exercise 16.2(a), p. 742 | Implementability `∑βᵗ(u_c c − u_ℓ n) = u_c(0)W_0/(1 + τ_0^c)` | `exercise_16_2_a_impl` |
| Exercise 16.2(b), p. 742 | Constant limiting consumption tax | `exercise_16_2_b` |
| Exercise 16.2(c), p. 742 | `τ^c = −τⁿ = τ`: no distortion, levy `τW_0/(1 + τ) → W_0` | `exercise_16_2_c_wedges`, `exercise_16_2_c_budget`, `exercise_16_2_c_levy` |
| Exercise 16.3, p. 742 | `V_c/u_c` constant for CRRA-separable and log utility | `ea_crra_H`, `exercise_16_3_log` |
| Exercise 16.3(a), p. 742 | `τ_t^k = 0` for `t ≥ 2` | `exercise_16_3_a` |
| Exercise 16.3(b), p. 742 | Ex ante capital tax zero for `t ≥ 2` | `exercise_16_3_b` |
| Exercise 16.4(a), p. 743 | `τ_1ⁿ = τ_2ⁿ` for `t ≥ 1` | `exercise_16_4_a` |
| Exercise 16.4(a), p. 743 | `t = 0`: complements taxed more | `exercise_16_4_a_zero` |
| Exercise 16.4(b), p. 743 | Equal taxes iff `u_{ℓ1}F_{n2} = u_{ℓ2}F_{n1}` | `exercise_16_4_b` |
| Exercise 16.4(c), p. 743 | Lagrangian condition for `k`; `τ^k = 0` iff `F_{n1}F_{n2k} = F_{n2}F_{n1k}` | `exercise_16_4_c_foc`, `exercise_16_4_c` |
| Exercise 16.5(a), p. 744 | `q_t = β`, `x_t = τ_t` | `exercise_16_5_a` |
| Exercise 16.5(b), p. 744 | Single intertemporal constraint | `exercise_16_5_b` |
| Exercise 16.5(c), p. 744 | Ramsey condition `τ_t = λ/(1 + 2λ)`; constant tax optimal | `exercise_16_5_c_foc`, `exercise_16_5_c_optimal`, `exercise_16_5_closed` |
| Exercise 16.5(c), p. 745 | `β = .95`: `τ = (1 − √(119/195))/2 ≈ .109405` | `exercise_16_5_alternating_pv`, `exercise_16_5_c`; correction 27 |
| Exercise 16.5(d), p. 745 | `τ = (1 − √(23/39))/2 ≈ .116026`, larger than (c) | `exercise_16_5_d` |
| Exercise 16.5(e), p. 745 | Tax-smoothing interpretation | not formalised (interpretation) |
| Exercise 16.5(f), p. 745 | `τ = 0` iff `g ≡ 0` | `exercise_16_5_f` |
| Exercise 16.6(a), p. 746 | Competitive equilibrium: `q_t = βᵗ`, `1 − τ = u₁ + u₂n` | `exercise_16_6_a` |
| Exercise 16.6(b), p. 746 | Ramsey plan: constant labour and tax | `exercise_16_6_b_pointwise`, `exercise_16_6_b`, `exercise_16_6_b_beyond_peak` |
| Exercise 16.6(c), p. 746 | Sequences A and B: same PV, same tax, same interest rate | `exercise_16_6_c`, `exercise_16_6_c_unique` |
| Exercise 16.7(b), p. 747 | Zero limiting wealth tax | `exercise_16_7_b` |
| Exercise 16.7(a, c, d), p. 747 | Same implementability condition, same allocation | `exercise_16_7_d` |
| Exercise 16.7(e), p. 747 | `τ̃^c = τⁿ/(1 − τⁿ)`, `1 − τ̃^a_{t+1} = (1 − τ^a_{t+1})(1 − τ_tⁿ)/(1 − τ_{t+1}ⁿ)` | `exercise_16_7_e` |
| Exercise 16.7(f), p. 747 | Budgets agree under the mapping | `exercise_16_7_f`; correction 30 |
| Exercise 16.8(a), p. 748 | Non-uniqueness: replication by any capital-tax path | `exercise_16_8_a`; correction 24 |
| Exercise 16.8(b), p. 748 | Replicating `τ̂^k` by time-varying `τ^c, τⁿ` with `τ^k = 0` | `exercise_16_8_b` (with `exercise_16_8_a`) |
| Exercise 16.8(c), p. 748 | Rising consumption tax, falling labour tax | `exercise_16_8_c` |
| Exercise 16.8(d), p. 748 | Lessons 1 and 2 | not formalised (interpretation) |
| Exercise 16.9(a, b), p. 748 | As 16.8(a, b) | `exercise_16_8_a`, `exercise_16_8_b` |
| Exercise 16.9(c), p. 749 | Frozen `τ̂^k`: Ramsey implementable; `1 + τ'^c → 0` | `exercise_16_8_a`, `exercise_16_9_c` |
| Exercise 16.9(d), p. 749 | Lessons 1 and 2 | not formalised (interpretation) |
| Exercise 16.10(a), p. 750 | Primal node condition independent of `g` | `exercise_16_10_a` |
| Exercise 16.10(b), p. 750 | `ℓ`, `τ` constant; `c` absorbs `g` | `exercise_16_10_b`; correction 28 |
| Exercise 16.10(c), p. 750 | Debt path, insurance at `T`, assets before `T` | `exercise_16_10_c`, `exercise_16_10_c_assets` |
| Exercise 16.11(a), p. 751 | Five-state chain | `exercise_16_11_P`, `exercise_16_11_pi0`, `exercise_16_11_a` |
| Exercise 16.11(b), p. 751 | History probabilities `Π_t` | `exercise_16_11_prob`, `exercise_16_11_b1`, `exercise_16_11_b` |
| Exercise 16.11, p. 751 | Conditions on `H` | `exercise_16_11_H_printed`, `exercise_16_11_H_interior`; correction 25 |
| Exercise 16.11(c–e), p. 751 | `H'(l) = 1/(1 + τ)`, Arrow prices | `exercise_16_11_e` |
| Exercise 16.11(f), p. 752 | Rolling over `b₀`: return and tax | `exercise_16_11_f` |
| Exercise 16.11(g), p. 752 | Constant tax: budget equation | `exercise_16_11_g` |
| Exercise 16.11(h), p. 752 | Payouts along the two histories | `exercise_16_11_h` |
| Exercise 16.11(i), p. 752 | Implementability and Ramsey conditions | `exercise_16_11_i_impl`, `exercise_16_10_a`, `exercise_16_11_i_zero` |
| Exercise 16.11(j), p. 752 | Comparison with (f), (g) | not formalised (interpretation); correction 32 |
| Exercise 16.11(k), p. 752 | Continuation not a Ramsey plan | `exercise_16_11_k` |
| Exercise 16.12(a), p. 754 | Hint fails; seven-state chain | `exercise_16_12_a_hint`, `exercise_16_12_P`, `exercise_16_12_pi0`, `exercise_16_12_a`; correction 26 |
| Exercise 16.12(b), p. 754 | History probabilities | `exercise_16_12_b` |
| Exercise 16.12(c–e), p. 754 | `(1 − τ)u'(c) = 1`, Arrow prices | `exercise_16_12_e` |
| Exercise 16.12(f), p. 754 | Rolling over `b₀` | `exercise_16_11_f` (same node budget) |
| Exercise 16.12(g), p. 754 | Constant tax: budget equation | `exercise_16_12_g` |
| Exercise 16.12(h), p. 754 | Payouts for all histories | `exercise_16_12_h` |
| Exercise 16.12(i), p. 755 | Ramsey conditions; `c`, `τ` constant for `t ≥ 1` | `exercise_16_12_i`, `exercise_16_12_i_const` |
| Exercise 16.12(j), p. 755 | Comparison with (f), (g) | not formalised (interpretation); correction 32 |
| Exercise 16.12(k), p. 755 | Continuation not a Ramsey plan | `exercise_16_12_k` |
| Exercise 16.13, p. 755 | `Φ ≠ 0` with `b₀ > 0` | `exercise_16_13_phi` |
| Exercise 16.13, p. 755 | Date-0 allocation differs from continuation | `exercise_16_13_period0` |
| Exercise 16.13, p. 755 | Log–linear: `c₀ > c`, `τ₀ < τ`, `p₀ > β` | `exercise_16_13_log` |
| Exercise 16.13, p. 755 | Example 2 debt with `b₀ > 0` | `exercise_16_13_ex2`; correction 31 |
| Exercise 16.13, p. 755 | Examples 1–3 at `t ≥ 1` | `lu_history_independent`, `sm_ex1_constant`, `sm_ex2_revenue` (unchanged by `b₀`) |
