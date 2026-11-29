# Corrections and departures: Ljungqvist and Sargent, Chapter 28

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 28, Credit and Currency, pp. 1171–1206. Lean names are relative to
`LS.CreditCurrency`. Every book item is located in the [source map](source-map.md).

## Errors

1. **p. 1188: the slope of money demand is reversed.** The book says "For `δ ≥ 1`, the demand
   function for currency slopes upward as a function of `R`" and "the demand for real balances is
   downward sloping as a function of `R` when `δ < 1`". By (28.7.7), `m̃(R) = x/(1 + x)` with
   `x = β^{1/δ}R^{(1−δ)/δ}`, so demand is strictly increasing for `δ < 1`
   (`money_demand_strictMono`), constant at `β/(1 + β)` for `δ = 1` (`money_demand_const`) and
   strictly decreasing for `δ > 1` (`money_demand_strictAnti`). Counterexample to both printed
   statements (`money_demand_slope_misprint`): at `δ = 2`, `m̃(1) < m̃(1/2)`; at `δ = 1/2`,
   `m̃(1/2) < m̃(1)`. The conclusions drawn are right: revenue is strictly decreasing for `δ ≥ 1`,
   so the equilibrium is unique (`revenue_unique`, `revenue_exists_gt_one`, `revenue_root_log`),
   and there is a Laffer curve with two equilibria for `δ < 1` (`laffer_two_roots`).
2. **Figure 28.7.3 (p. 1189) is drawn for `δ = 1/2`, not `δ = 2`.** The plotted demand rises from
   about `.1` near `R = 0` to about `.48` at `R = 1`. With `β = .95`, at `R = .1` demand exceeds
   `.75` for `δ = 2` but is below `.1` for `δ = 1/2` (`fig_28_7_3_check`); for `δ = 2` demand is
   decreasing (item 1).
3. **p. 1192: "send the line `c₁ = (1 − R)c₀` into the lens-shaped area".** The budget line is
   `c₁ = R(1 − c₀)`, as defined on p. 1189; the printed line misses the endowment point `(1, 0)`
   whenever `R ≠ 1` (`legal_budget_line_misprint`).
4. **Figure 28.8.2 caption (p. 1191):** the caption text is printed twice (typesetting; nothing to
   prove).
5. **Exercise 28.6 (p. 1203), `α = 1`.** "Show that for each value of `α ∈ [0, 1]`, there exists
   such an equilibrium." At `α = 1` the even agents hold neither goods nor currency at `t = 0`, so
   their time-0 consumption is zero and with log utility their utility is `−∞`; no plan with
   positive consumption is feasible (`exercise_28_6_alpha_one`). The equilibrium is proved for
   every `α ∈ [0, 1)` (`exercise_28_6`).
6. **Exercise 28.9 (p. 1204): the initial debts are reversed.** The text has each even agent owe
   `F` and each odd agent be owed `F` at `t = 0`. In a stationary equilibrium with `R = 1` and
   valued currency, the agent without goods borrows to the limit, so at the start of every even
   date the *odd* agent owes `F`. With the printed initial claims no stationary equilibrium of the
   form (28.4.3) with valued currency exists for `F > 0`, whatever the bond positions
   (`exercise_28_9_c_printed`: the budgets at `t = 0` and `t = 2` force the odd agent to lend `F`
   at odd dates, and then both first-order conditions hold with equality, impossible for
   `β < 1`). With the reversed initial claims parts (c)–(d) hold as stated (`exercise_28_9_c`,
   `exercise_28_9_c_price`); Exercises 28.10 and 28.11 are proved with the corrected tail.
7. **Exercise 28.9(e)–(f): the endpoint `F = β/(1 + β)` does not match the printed borrowing limit
   `b_t ≥ −F/R_t`.** In the stationary equilibrium without valued currency the agent without goods
   borrows `F/R` and repays `F`; the lender's condition `u'(1 − F − F/R) = βRu'(F + F/R)` gives
   `R = 1` at `F = (1 − c₀)/2` and `R = β⁻¹` at `F = 1/(2(1 + β))` (`exercise_28_9_f`, with
   `R ∈ (1, β⁻¹)` strictly inside, and `exercise_28_9_ef_eqm` for the equilibrium). For every
   `F ≥ 1/(2(1 + β))` the limit is slack and the equilibrium has `R = β⁻¹` and the Pareto-optimal
   allocation `(1/2, 1/2)` (`exercise_28_9_e`); the printed `F = β/(1 + β)` is in this range iff
   `β ≥ 1/2`. The value `β/(1 + β)` is the even agents' borrowing in the Arrow–Debreu loan
   equilibrium of Exercise 28.2, which would need the limit in the form `b_t ≥ −F`: under the
   printed form that loan requires repaying `1/(1 + β) > F` (`exercise_28_9_e_printed`). In (e)–(f)
   the initial claims are set to the stationary values (the odd agent owes `F`, respectively
   `1/(2(1 + β))`).

## Departures

8. **Definition 2 (p. 1175): normalisation.** The resource constraint is printed as
   `N(c^o_t + c^e_t) + G_t = N` while the government budget sums taxes over the two types without
   `N`; the two agree only with `G` measured per pair of households, which is used
   (`Definition2`, `ricardian_allocation`).
9. **Preferences.** `Utility` assumes a continuous derivative (the book: twice continuously
   differentiable); strict concavity is derived from the strictly decreasing derivative
   (`Utility.strictConcave`). Competing plans have strictly positive consumption; with the Inada
   condition and log utility (`u(0) = −∞`) this loses nothing.
10. **Optimality notion.** A plan is optimal if no feasible plan with summable discounted utility
    has a larger sum (`Optimal`); first-order conditions are proved sufficient (with
    transversality, `hh_optimal_of_euler`) and necessary (`hh_euler_le_of_optimal`,
    `hh_euler_eq_of_optimal`), so the book's "solve the first-order conditions" derivations are
    theorems in both directions.
11. **Loan markets (§28.3.4, Exercise 28.2).** The no-Ponzi condition `liminf q_tb_t ≥ 0`, implicit
    in the book, is imposed; without it sequential budgets are larger than the Arrow–Debreu budget
    (`loan_to_ad`, `ad_to_loan`). Exercise 28.3 excludes short sales of trees (`StockFeasible`).
12. **Exchange Rate Indeterminacy Proposition (p. 1195)** is proved in a stronger form: for every
    `ê > 0` there is an equilibrium with the same allocation, without assuming one at another rate
    (`exchange_rate_indeterminacy`). Each country's real balances need not be stationary; only
    world real balances are (`world_money`), as in the book's proof.
13. **Commodity money, case `u'(vS) < βu'(c₀)` (pp. 1198–1199).** The book finds "the largest
    horizon `T`" satisfying (28.10.2)–(28.10.3) with nonnegative carry-over. The proof here takes
    the smallest even `T` at which the Euler inequality `u'(c_T) ≥ βu'(c₀)` holds, shows that the
    run-down then has nonnegative holdings (the last pair `c_{T−1} + c_T ≥ 1`), and verifies the
    glued plan is optimal (`commodity_case2`, `glued_optimal`); footnote 8's parity claim is
    `fn_8_zero_holdings_even`. Definition 6 is stated with silver valued in goods (`a_t = vm_t`).
14. **Virtue of fiat money (§28.10.2).** Stated as: the even agents' optimal value with time-0
    wealth `vS + (1 − c₀)` (fiat money and silver both return one at a constant price level)
    strictly exceeds that with `vS`, the odd agents' allocation being unchanged (`fiat_virtue`).
15. **Legal restrictions (§28.8).** The welfare claim is formalised: a lower `c₀` with the same
    revenue `g` makes both types strictly better off (`legal_pareto_improvement`), implemented by
    the minimum saving `F = 1 − c₀'` at a higher return (`legal_scheme_return`). The individual's
    choice under the minimum denomination is graphical and not formalised.
16. **Exercise 28.7(c)** is answered with equilibria stationary from `t = 1`, indexed by the real
    value `m ∈ (0, x]` of the money stock (price level `M/(Nm)`) (`exercise_28_7_c`).
17. **Exercise 28.10.** The time-0 borrowing limit is read as in Exercise 28.9 (`b_0 ≥ −F/R_0`),
    and the tail is the corrected 28.9(c) equilibrium (item 6) (`exercise_28_10`).

## Checked and correct

(28.3.5); the Ricardian allocation; (28.4.4)–(28.4.5) and `c₀ ∈ (.5, 1)`; the slopes of
Figure 28.4.1; (28.6.1)–(28.6.3) and the price level `p₀`; `Ū`; (28.7.2), (28.7.5)–(28.7.8) and
`p₀`; the marginal rates of substitution of §28.8; (28.9.2)–(28.9.3); (28.10.1)–(28.10.3); the
answers to Exercises 28.1–28.5, 28.7, 28.8, 28.10 and 28.11.
