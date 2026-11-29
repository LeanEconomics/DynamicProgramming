# Corrections and departures: Ljungqvist and Sargent, Chapter 16

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 16 (Optimal Taxation with Commitment), printed pp. 661–755. Lean names are relative
to `LS.OptimalTaxation`. Every book item is located in the [source map](source-map.md). This file
covers §16.1–§16.20 (passes 1 and 2); the exercises are pending (a later pass). Items 1–11 are
from §16.1–§16.11, items 12–23 from §16.12–§16.20.

## Imprecise or false as printed

1. **(16.8.10), p. 680: the transversality conditions are stated path by path, which does not
   deliver (16.8.7).** The book imposes, "for any infinite history `s^∞`",
   `lim_t q_t⁰(sᵗ)k_{t+1}(sᵗ) = 0` and `lim_t ∑_{s_{t+1}} q_{t+1}⁰ b_{t+1}(s_{t+1}|sᵗ) = 0`
   along the histories `sᵗ` contained in `s^∞`. Repeated substitution of the budgets (16.8.4)
   gives `∑_{t<T} ∑_{sᵗ} q⁰[c − y] = a(s⁰) − ∑_{s^T} q_T⁰a_T` (`st_pv_finite`), so (16.8.7)
   needs the sum of the remainder over the date-`T` nodes to vanish. Pathwise limits do not
   control that sum: on the binary tree the nonnegative family `stFirstTrue` (one at the
   histories `[true, false, …, false]`, zero elsewhere) tends to zero along every infinite
   history, yet its sum over the date-`t` nodes is one at every `t ≥ 1`
   (`st_pathwise_tvc_insufficient`). The present-value budget is proved under the
   transversality conditions summed over the date-`T` nodes (`eq_16_8_7`, `eq_16_10_1`).

2. **(16.11.5), p. 687, needs `H(sᵗ) > 0`.** From (16.11.2) and (16.11.4) the book concludes
   `τ̄ ≥ 0` iff `H ≥ E_t[ωH]/E_tω`. The step multiplies by `H`; it holds when `H = V_c/u_c > 0`,
   i.e. when the multiplier `θ_t = V_c` on the resource constraint is positive, which the book
   does not state (`eq_16_11_5`, `eq_16_11_6` assume `H > 0`). With `H < 0` it fails: one
   successor state, `β = 1`, `u_c = 1`, `ω = 2`, `H(sᵗ⁺¹) = −1`, `H(sᵗ) = −2` satisfy (16.11.4)
   and `u_c < βE_tω`, but `H < E_t[ωH]/E_tω` (`ea_eq_16_11_5_needs_H_pos`).
   `proposition_2_econ` assumes `H > 0` at every state.

3. **§16.9, p. 682: "infinitely many ways" of constructing `ε` needs two states.** With a
   single successor state of nonzero weight `π u_c r`, (16.9.1) forces `ε = 0`
   (`zh_one_state_unique`); with two distinct successor states of nonzero weight there is an
   injective real family of solutions (`zh_infinitely_many`).

## Departures in formalisation

4. **Competitive equilibrium (Definition, p. 668).** The household's problem enters through its
   first-order conditions (16.2.10), (16.2.11a), the no-arbitrage condition (16.2.12), the budget
   constraints (16.2.6) and the transversality conditions (16.2.15)–(16.2.16) (`rmIsCE`): the
   characterisation the chapter itself uses in §16.2.2 and §16.5. Marginal utilities and marginal
   products are given functions (`RamseyEconomy`); leisure is `1 − n_t`; the price system is not
   required to be bounded. The Ramsey problem (`rmIsRamsey`) compares the welfare of competitive
   equilibria with the same `g`, `k₀`, `b₀` and `τ₀^k` whose welfare series converges. A concrete
   competitive equilibrium (`pr_ce_instance`) shows the definitions are not vacuous.

5. **The primal approach (§16.5, pp. 671–674) needs a capital transversality condition.** The
   book's Step 3 maximizes subject to (16.2.3) and the implementability condition (16.5.5) only.
   The proved equivalence (`pr_primal_approach`) is: an allocation is a competitive-equilibrium
   allocation with the given `τ₀^k` and `b₀` iff it is feasible, satisfies (16.5.5) and
   `βᵗu_c(t)k_{t+1} → 0`. This condition holds in every competitive equilibrium (it is (16.2.15)
   in Arrow–Debreu prices) and is used in the converse to recover the household's
   transversality conditions. The Ramsey problem is then the primal problem with this constraint
   added (`pr_ramsey_iff_primal`). The equivalence assumes positive marginal utility of
   consumption, nonzero marginal products (to recover `τⁿ` and `τ^k` by Step 4) and constant
   returns.

6. **Infinite sums.** The book's series are ordinary series: the present-value budgets and
   implementability conditions are stated as limits of partial sums (`eq_16_2_14_partial`,
   `eq_16_5_5`, `eq_16_8_7`, `eq_16_10_1`); (16.2.14) in split form assumes both present values
   converge (`eq_16_2_14`).

7. **Lagrangian first-order conditions.** Each first-order condition of (16.4.1), (16.5.8),
   (16.7.3) and (16.10.3) is derived as the vanishing derivative of the Lagrangian's terms that
   involve the variable (the others are constant in it) (`eq_16_4_2`, `pr_J_deriv_c`,
   `pr_J_deriv_n`, `pr_J_deriv_k`, `pr_J_deriv_c0`, `pr_J_deriv_n0`, `eq_16_7_3`,
   `ea_J_deriv_k`). The convexity the book assumes in Step 3 ("government expenditures are
   small enough") and the nonnegativity of `Φ` argued in footnote 4 are not formalised; the
   theorems use the first-order conditions as hypotheses.

8. **Proposition 1 (p. 670), §16.5.2 and §16.7** are conditional on the existence of a steady
   state, as in the book: `proposition_1_seq`, `pr_zero_capital_tax` and `cr_capital_tax` assume
   the allocation and multipliers are constant from some date on, with the sign conditions
   `θ > 0`, `Ψ ≥ 0` the book states.

9. **Proposition 2 (p. 686)** is proved on a finite state space: the support of the stationary
   distribution `P^∞` is a finite type with full-support weights, ergodicity is irreducibility of
   the chain `Q(x, y) = π(s'|s)` for `y = (s', k'(s, k))`, and the minimum and maximum of `H`
   (16.11.7) are then attained, the book's "regularity conditions" (`proposition_2`,
   `proposition_2_econ`). The invariance of `P^∞` is not used. The book's setting, a stationary
   ergodic process on `S × [0, k̄]` with possibly a continuum of recurrent states, is not covered;
   the existence of a stationary Ramsey equilibrium is assumed, as in the book.

10. **Footnote 6 (p. 685).** That `k̄` bounds capital needs `F` nondecreasing in `k` and `n`,
    `δ ≤ 1`, and `F(k, 1, s) ≤ δk` for `k ≥ k̄`, which follows from concavity of `F(·, 1, s)`
    with `F(0, 1, s) ≥ 0` and `F(k̄(s), 1, s) = δk̄(s)`, `k̄(s) > 0` (`ea_capital_bound`,
    `ea_capital_bound_concave`).

11. **Firms (p. 667).** "Nonnegative and finite profits force (16.2.18)" is formalised along rays:
    a degree-one homogeneous profit bounded above on a ray through a point of nonnegative profit
    is zero there (`hh_profit_bounded_ray`); the marginal-product conditions at a profit maximum
    and zero profits are Chapter 11's (`eq_16_2_18`, `hh_firm_zero_profit`).

## §16.12–§16.20: printed errors

12. **History independence (p. 690) assumes that (16.12.4) has one root.** "It follows from
    (16.12.4) that the optimal choices … must be identical" needs the residual of (16.12.4) to
    have a single zero in `c` for given `g`. The book does not state it. Under that hypothesis,
    two nodes with the same `g` have the same `c` and `ℓ` (`lu_history_independent`; the
    log-linear case satisfies it, `lu_log_unique`). Example 1 uses the same hypothesis
    (`sm_ex1_constant`).

13. **Time inconsistency, the "key outcome" of §16.12.3 (p. 696), is proved at the level of
    first-order conditions.** In the example of §16.13.4 (`u = log c + κℓ`), a time-`t` planner
    who inherits debt `b ≠ 0` has a multiplier `Φ' > 0` with (16.13.1a) at later dates and
    (16.13.1b) at `t`. The constant continuation allocation satisfies both only if `b = 0`
    (`sm_time_inconsistent`). The full statement needs the Ramsey problem to be solved, and that
    is not formalised.

14. **Wrong equation numbers.** p. 702: "everything on the right side of (16.12.1)" should be
    (16.14.1). p. 696, algorithm step 3: the equation just displayed is (16.12.16), while the
    text refers to "the left side of (16.12.8)". Neither changes a theorem.

15. **Stale cross-references.** Footnote 7 (p. 689) and p. 741 send the reader to "chapter 27"
    for time inconsistency and reputation. Credible policy is in chapters 24–25, as p. 716 says,
    and the recursive Ramsey formulation is in chapter 20. On p. 727, "footnote 11 of this
    chapter" (the AMSS proximity result) is footnote 13.

16. **Example 2 debt path (p. 698): `b_t < b_{t−1} < 0` for `t = 1, …, T`.** The inequality
    is proved for `t ≤ T − 1` (`sm_ex2_debt`), where the bond price is `β`. At `T` the price
    `p_{T−1} = βu_c(T)/u_c` differs, and only the market value satisfies
    `p_{T−1}b_T = b_{T−1} − τ̂ⁿn̂ < b_{T−1}`. The comparison of `b_T` itself with `b_{T−1}` depends
    on `u_c(T)/u_c`. After `T` the constant debt satisfies `(1 − β)b = τ̂ⁿn̂ > 0`
    (`sm_ex2_rollover`).

17. **(16.16.10), p. 721, is misprinted.** From (16.16.9) and (16.16.8), the nominal debt is
    `B_{t+1} = ∑_{j=0}^{t−1}(∏_{k=j+1}^{t} R_k)P_j(g_j − τ_jⁿn_j)
    + ∑_{j=1}^{t}(∏_{k=j}^{t} R_k)(1 − R_{j−1})M_j − R_tM_{t+1}` (`eq_16_16_10`). The book
    starts the first product at `k = j` and stops the second sum at `t − 1`. Counterexample: with
    `R₀ = 2`, `R_t = 1` for `t ≥ 1`, `M ≡ 0` and only `D₀ = 1` nonzero, `B₂ = 1`, but the printed
    formula gives `2` (`ck_eq_16_16_10_printed_false`). Under the Friedman rule (`R ≡ 1`) both
    reduce to the same expression, so nothing downstream changes.

18. **p. 725, the verification of `R_t = 1`, drops `n_t`.** The third and fourth lines write
    `g_t − τ_tⁿ` where `g_t − τ_tⁿn_t` is meant. The verification with the surplus
    `K = g_t − τ_tⁿn_t + b_t` is `ck_R_one`. It also needs `K ≠ 0` and `b_{t+1}(s) ≠ 0`, both
    implied by Assumption 2. The rule (16.16.18) fixes `P_{t+1}(s)b_{t+1}(s)` across successor
    states, so positive price levels cannot deliver real debt of both signs (`ck_sign_problem`).
    That is why the book adds Assumption 2.

19. **p. 737: (16.18.14) is substituted into (16.18.13f), not "(16.18.13g)".** (16.18.13g) is the
    condition for `k`. The condition for `h`, (16.18.13f), gives (16.18.15) (`eq_16_18_15`).

20. **p. 739: the steady-state debt is `b = g/(β − 1)`, not `βg/(β − 1)`.** With zero taxes and
    `R = β⁻¹`, the budget (16.2.5) `g = b/R − b` gives `b = g/(β − 1) < 0`. The printed
    `βg/(β − 1)` is the end-of-period market value `b/R` (`jm_steady_debt`). With `β = 1/2` and
    `g = 1`, `b = −2` while the printed value is `−1` (`jm_steady_debt_printed_false`).

## §16.12–§16.20: departures in formalisation

21. **AMSS (§16.15).** The almost-sure limit `Ψ_t → 0` for sufficiently random purchases (p. 711)
    is beyond the text and deferred. Footnote 18 itself disputes the published argument (AMSS
    lemma 3). What is proved is the martingale property on the event tree under quasi-linear
    utility (`am_martingale_tree`) and Doob's convergence of a nonnegative martingale on an
    abstract filtered probability space (`am_doob`); the nonnegativity of `Ψ` is a hypothesis,
    as in the book. The Abel-summation rewrite (16.15.10a) is proved for every finite horizon
    (`am_abel`, `eq_16_15_10a`). The first-order conditions are derivatives of the node terms,
    as in correction 7.

22. **Forward solutions as limits of partial sums.** (16.14.1), (16.14.3) and (16.15.6)–(16.15.8)
    are stated as limits of the partial sums `∑_{j<J}` of the date sums. The remainder at date
    `t + J`, summed over the nodes, is assumed to vanish (the natural debt limit or the
    transversality condition; see correction 1). The Markov claim of §16.14 is proved for the
    debt (`eq_16_14_1_markov`). The claim that end-of-period debt is a function of `(s, k)` (p. 703)
    rests on the time-invariant rules of footnote 5, which the book does not establish, and is
    not formalised.

23. **Monetary economy (§16.16–§16.17).** The zero lower bound `R ≥ 1` is derived from the
    household's multipliers (`μ ≥ 0` on the cash-in-advance constraint), not from the book's
    arbitrage argument (`ck_R_ge_one`). Footnote 22 is proved from the constancy of `u₁/u₂`
    along rays, with the ray derivatives `∑_j u_{ji}c_j` as hypotheses (`ck_homothetic`). That
    Chari–Christiano–Kehoe's Ramsey allocation of the monetary economy coincides with the
    nonmonetary one is not formalised beyond the book's own verification (`ck_R_one`). The
    steady-state claims of §16.18 assume, as the book does, that the steady states exist and
    that the problems converge to them.

## Exercises 16.1–16.13: printed errors

24. **Exercises 16.8 and 16.9, p. 748: the present-value budget prints `r_0(1 − τ_t^k)`.** The
    initial wealth term is `[r_0(1 − τ_0^k) + 1 − δ]k_0 + b_0`; the date-`t` capital taxes enter
    only through the prices. The replication theorem uses the corrected term, with the ratio `κ`
    of the initial wealths under the two date-0 capital taxes (`exercise_16_8_a`).

25. **Exercise 16.11, p. 751: "H(0) > 1, H(1) > 0" does not give an interior labour supply.** The
    level conditions say nothing about `H'`. `H(l) = 2 + 2l − l²/4` has `H' > 0`, `H'' < 0`,
    `H(0) > 1` and `H(1) > 0`, but `H' > 1 ≥ 1/(1 + τ)` on `[0, 1]` for every `τ ≥ 0`, so the
    household's condition `H'(l) = 1/(1 + τ^c)` has no solution (`exercise_16_11_H_printed`). The
    needed condition is `H'(1) < 1/(1 + τ) < H'(0)` (presumably `H'(0) > 1` was meant), which
    gives a unique interior root (`exercise_16_11_H_interior`).

26. **Exercise 16.12(a), p. 754: the hint repeats Exercise 16.11's five states.** In 16.12, `g` is
    random at `t = 2` and at `t = 3`, but in the five-state chain `g_3 = g_L` for sure: every
    history with `g_3 = g_H` has probability zero (`exercise_16_12_a_hint`). Seven states
    `(0, g_L), (1, g_L), (2, g_L), (2, g_H), (3, g_L), (3, g_H), (t ≥ 4, g_L)` are needed
    (`exercise_16_12_P`, `exercise_16_12_a`). The text does not say whether the draws at `t = 2`
    and `t = 3` are independent; the formalisation takes them independent, so each of the four
    date-3 histories has probability `1/4` (`exercise_16_12_b`).

## Exercises 16.1–16.13: departures in formalisation

27. **Ramsey problems of the exercises.** As in correction 7, first-order conditions are stated as
    derivatives of the node or period terms of the Lagrangians, and steady states are assumed to
    exist, as the exercises say. Global optimality is proved where the problem separates across
    dates: the constant tax of Exercises 16.5 and 16.6 beats every budget-feasible plan
    (`exercise_16_5_c_optimal`, `exercise_16_6_b`). The Ramsey tax of 16.5 is the root of
    `τ(1 − τ) = (1 − β)PV(g)` with `τ ≤ 1/2`, the side of the Laffer curve on which the
    first-order condition `τ = λ/(1 + 2λ)`, `1 + 2λ > 0`, lies. For `β = .95` the values are
    `(1 − √(119/195))/2 ∈ (.10940, .10941)` in (c) and `(1 − √(23/39))/2 ∈ (.11602, .11603)` in
    (d) (`exercise_16_5_c`, `exercise_16_5_d`).

28. **Constancy across nodes needs a unique root.** In Exercises 16.10–16.12 the node conditions
    do not involve `g`. Leisure (or consumption) and the tax are then the same at every node only
    if the condition has one root, which the formalisation assumes, as in correction 13
    (`exercise_16_10_b`, `exercise_16_12_i_const`).

29. **Exercise 16.1.** That the implementability condition of the small open economy does not
    involve domestic capital (prices are fixed by the world rental rate) is the setting, not a
    theorem. What is proved is the first-order condition for `k_t`, the zero source-based tax and
    production efficiency (`exercise_16_1_a`, `exercise_16_1_efficiency`).

30. **Exercise 16.7(f).** The government's present-value budget in each economy is the
    household's one given feasibility (Walras' law). The formalisation proves that the two
    households' budgets agree term by term under the tax mapping (`exercise_16_7_f`). It does not
    rewrite the government budgets directly.

31. **Exercise 16.13, example 2 with `b₀ > 0`.** Between `1` and `T` the debt follows
    `b_t = r + βb_{t+1}`, so it falls only while `(1 − β)b_t < r`. The conclusion
    `b_t < b_{t−1} < 0` of the case `b₀ = 0` (`sm_ex2_debt`) does not carry over
    (`exercise_16_13_ex2`).

32. **Not formalised.** These parts are definitions, interpretation or descriptions of algorithms:
    16.1(b), 16.2(a) beyond the prices and implementability, 16.4(a)'s explanation, 16.5(e),
    16.6(a)'s definition and the "tax smoothing" question, 16.8(c,d), 16.9(d), 16.10(c)'s verbal
    description beyond the debt path, 16.11(c,d,i,j) and 16.12(c,d,i,j) beyond the conditions
    proved, and 16.13's verbal descriptions. The balanced-budget equilibria of 16.11(e) and
    16.12(e) are given by their conditions and Arrow prices, not by solving the fixed point
    `τ(1 − l − g) = g`.
