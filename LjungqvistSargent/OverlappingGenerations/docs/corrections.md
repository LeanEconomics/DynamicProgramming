# Corrections and departures: Ljungqvist and Sargent, Chapter 9

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 9 (Overlapping Generations), pp. 331–378. Lean names are relative to
`LS.OverlappingGenerations`. Every book item is located in the [source map](source-map.md). Items
1–20 cover the chapter text (§§9.1–9.10); items 21–32 the exercises.

## Printed errors

1. **p. 336: "the equilibrium price system can be computed from `qᵢ⁰ = u′(cᵢⁱ)`".** The
   first-order conditions (9.2.2) give `μᵢqᵢ⁰ = u′(cᵢⁱ)` with a multiplier `μᵢ` for each
   generation, so only the ratios are determined: `q_{i+1}⁰ = qᵢ⁰ u′(c_{i+1}ⁱ)/u′(cᵢⁱ)`
   (`ls_gale_price`). Counterexample: for log utility and the autarkic equilibrium L,
   `u′(cᵢⁱ) = 1/(1 − ε)` is constant, and the constant prices do not support autarky
   (`ls_gale_price_counterexample`).

2. **p. 337, Example 2: with `δ = 1 − ε` "the only competitive equilibrium … has `qₜ⁰ = 1`".**
   With `δ = 1 − ε` there is no equilibrium at all: at `qₜ⁰ = 1` the initial old's wealth is
   `ε + δ = 1`, the whole date-1 endowment, while the young demand `½`. For log utility, every
   equilibrium has constant prices and `δ ≤ ½ − ε` (`ls_example2_unique`); for
   `0 ≤ δ ≤ ½ − ε` the constant-price equilibrium exists (`ls_example2_exists`); with
   `δ = 1 − ε` none exists (`ls_example2_printed`). The claim holds with `δ ≤ ½ − ε` (for
   `δ = ½ − ε` the endowment at infinity is exactly equilibrium H's unconsumed date-1 goods).

3. **p. 339, Example 3: "`p = Σ_{t=1}^∞ qₜ⁰d` … `p = d/(R − 1)`".** With the normalisation
   `q₁⁰ = 1` (used for equilibrium L) and `qₜ⁰ = α^{t−1}`, `Σ_{t≥1} qₜ⁰d = dR/(R − 1) = p + d`,
   the cum-dividend value. The ex-dividend price is `p = Σ_{t≥2} qₜ⁰d/q₁⁰ = d/(R − 1)`, and then
   `(p + d)/p = R` (`ls_tree_price`). The printed sum gives `d/(R − 1)` only with the
   normalisation `q₁⁰ = α`.

4. **p. 340, Example 4: "Now there are two stationary equilibria with `α > 1`".** For log utility
   every positive stationary `α` exceeds 1 (`ls_govt_stationary_gt_one`), but there are two only
   for `g < (√(1 − ε) − √ε)²/2` (`ls_govt_threshold`, `ls_govt_two`); at equality there is exactly
   one (`ls_govt_peak_unique`) and above it none (`ls_govt_none`). This is the Laffer-curve peak of
   item 7.

5. **p. 341, Example 5: "So is any `αᵢ` sequence satisfying (9.2.8) and `α₁ ≥ 1`".** Period 1
   requires also `α₁ ≤ (1 − ε)/ε`: the initial old consume `ε` and the young
   `c₁¹ = ½(1 − ε + α₁ε)`, which exceeds `1 − ε` if `α₁ > (1 − ε)/ε`
   (`ls_example5_alpha1_le`, `ls_example5_above_theta`). The equilibria are exactly the
   sequences with `α₁ ∈ [1, (1 − ε)/ε]` (`ls_example5_equilibrium`; the endpoints are equilibria H
   and L). This matches the book's own description of Gale's machine, "any `c₁¹` between the
   upper and lower intersections" (p. 337).

6. **p. 341, Example 5: "`α₁ < 1` will not work because equation (9.2.8) implies that the tail
   of `{αᵢ}` is an unbounded negative sequence".** False: once some `αᵢ < 0`, (9.2.9) gives
   `α_{i+1} = ε⁻¹ + (ε⁻¹ − 1)/|αᵢ| > 0`, and the sequence then converges to `(1 − ε)/ε`. With
   `ε = 1/5`, `α₁ = 19/20`: `α₂ = 15/19`, `α₃ = −1/15`, `α₄ = 65`, and `αᵢ → 4`
   (`ls_example5_tail_counterexample`). The correct reason is that some `αᵢ ≤ 0`, violating
   `αᵢ > 0` (`ls_example5_below_one`). The conclusion is unaffected.

7. **p. 347, §9.5.1: "if there is one solution for equation (9.5.5a), then there are at least
   two".** False at the peak of the Laffer curve. For log utility, with `a = w₁ − τ₁ > b =
   w₂ − τ₂ > 0`, `f(R)(1 − R) ≤ (√a − √b)²/2` with equality only at `R = √b/√a`
   (`ls_laffer_max`); at `d = (√a − √b)²/2` that is the unique solution
   (`ls_laffer_peak_unique`); e.g. `a = 4`, `b = 1`, `d = ½` has the single solution `R = ½`
   (`ls_laffer_counterexample`). The claim holds for `0 < d` below the peak (`ls_laffer_two`),
   and there is no solution above it (`ls_laffer_none`).

8. **p. 344, (9.4.8): positive solutions "for any scalar `c > 0`", then "`c = 0` is the unique
   stationary solution".** The positive solutions of (9.4.7) are exactly those with `c ≥ 0`
   (`eq_9_4_8`; `c < 0` makes `pₜ` eventually negative). Minor.

9. **p. 363: "all positive sequences `{Lₜ, Hₜ}_{t=0}^∞` that satisfy (9.8.2)".** The text sets
   `L₀ = 0`, so `L` is not positive; the irrelevance result needs only (9.8.2) and `L₀ = 0`
   (`eq_9_8_5`, `ls_real_bills_irrelevance`). Minor.

## Departures and conventions

10. **Indexing and conventions.** Book indexing throughout (`ℕ`-indexed sequences read at
    `t ≥ 1`). In the time-0 economy, `cy i = cᵢⁱ`, `co t = cₜ^{t−1}`, `yy`, `yo` likewise.
    **Period-1 free disposal** (p. 332): `lsT0Equilibrium … T` requires market clearing with
    equality at `t ≥ 2` and with `≤` at `t = 1`; the initial old consume `y₁⁰ + T` (`T = 0` is
    the book's definition, `ls_initial_old`; `T > 0` is the clearinghouse's giveaway of footnote 5
    and the converse proposition of §9.4.2). Examples 3–4 add an aggregate supply shifter
    (`lsT0EquilibriumD`).

11. **`pₜ = +∞`.** Money economies are written with the value of money `νₜ = 1/pₜ ≥ 0`
    (`lsMoneyEquilibrium`); valued fiat money is `ν > 0` (`lsMonetary`), and the book's
    nonmonetary equilibrium `pₜ = +∞` is `ν ≡ 0`, which is autarky
    (`ls_nonmonetary_equilibrium`). In §9.5, (9.5.2) is the real form of (9.5.1) at `ν = 0`
    (`eq_9_5_2`).

12. **General utility.** Results for general `u` assume `u` concave (strictly where the claim needs
    it) with positive derivative on `(0, ∞)`; log utility is a proved instance (`ls_log_hyps`).
    The book's "twice continuously differentiable" is not needed.

13. **Examples 1–5 are formalised for log utility** (Example 5's setting). Example 1's general
    claim (any `c₁¹` between the intersections is an equilibrium, all but one converge to L) is
    proved in the log case (`ls_example5_equilibrium`, `ls_example5_tendsto`); the general
    offer-curve version is a graphical argument (Figure 9.2.2), not formalised. The dynamics of
    all log examples are one Möbius map (`lsMob`, module `Mobius`).

14. **Example 2's "endowment at `+∞`"** is formalised with the convention that the initial old's
    wealth `q₁⁰ε + δ lim qₜ⁰` requires `qₜ⁰` to converge (`lsEx2Equilibrium`); when `qₜ⁰ → ∞` the
    book's argument (infinite wealth, unbounded demand) applies, and a price sequence without a
    limit gives no wealth at all.

15. **Example 3's equilibrium** (`lsTreeEquilibrium`) requires `Σₜ qₜ⁰ < ∞` (finite wealth of the
    initial old), which is the book's argument for discarding `α > 1`.

16. **(9.4.4) and (9.2.1), p. 343.** "This budget set is identical with (9.2.1)": (9.4.4) is
    generation `i`'s part of (9.2.1) (`ls_9_4_4_iff_9_2_1`), but with `mᵢⁱ ≥ 0` the money budget is
    (9.4.4) intersected with `cᵢⁱ ≤ yᵢⁱ` (`ls_money_budget_iff`). The equivalence propositions hold
    because in equilibrium every generation saves the same positive value (`ls_prop_T0_to_money`)
    and, with `u` concave, an interior money holding solves the unrestricted problem
    (`ls_moneyOpt_iff_householdOpt`, used in `ls_prop_money_to_T0`, whose proof the book leaves
    to the reader).

17. **§9.6.** The bond problem (9.6.2a) is unrestricted in sign; the isomorphism from money
    (`ls_money_to_bonds`) therefore uses concavity of `u` (as in item 16). The time-0 definition
    is formalised through its conditions (a) and (b): (a) equals the bond problem
    (`ls_bondOpt_iff_saveOpt`), (b) follows from (9.6.4) and the transversality condition
    (`eq_9_6_3`). The book's interpretation of `B₁ᵍ < 0` as "negative net worth" is narrative.

18. **Wallace (§9.7).** For general `u(c₁, c₂)` we state the propositions under explicit
    hypotheses, each with a proved log instance (`ls_log_theta_hyps`, `ls_log_indiff`):
    * `θ = u₁/u₂` strictly decreasing in `c₁` and increasing in `c₂`, continuous along the
      feasibility line, with `θ(c₁, y₂) → ∞` as `c₁ → 0`. The book derives the inequality in
      (9.7.4) from normality of both goods; we assume this monotonicity instead.
    * A monetary equilibrium (`lsWallaceMonetary`) is defined by its first-order characterisation
      (9.7.4)–(9.7.5) in real balances; for log utility the first-order condition is equivalent
      to optimality (`ls_wallace_log_foc`).
    * For optimality, the indifference curve `h` through the relevant stationary bundle is
      strictly convex with slope `−θ` there (the book's `h′ = −θ`, `h″ > 0`).
    * Proposition 1's necessity is proved without the book's case split `zθ_aut/n > 1` versus `= 1`:
      `m̂_{t+1}/m̂ₜ ≥ zθ(y₁ − m̂₁, y₂ + nm̂₁)/n > 1` uniformly (`ls_wallace_necessity`).
    * Propositions 2 and 3 are both instances of one criterion: a stationary allocation on the
      feasibility line is optimal iff the MRS there is `≥ n`
      (`ls_wallace_stationary_optimal_iff`). Proposition 3's necessity is proved by the
      perturbation along the indifference curve used for Proposition 2, instead of the book's
      revealed-preference argument against the best point of (9.7.15).
    * The book's "Without loss of generality, assume that `C̃` satisfies (9.7.7) with equality"
      is not needed: the inequalities (9.7.10)–(9.7.12) hold with feasibility as an inequality.
    * Wallace's remarks (p. 357) are proved for log examples (`ls_wallace_example_inflation`,
      `ls_wallace_example_constant_prices`, `ls_wallace_log_z_one`, `ls_wallace_log_z_le_one`).

19. **Balasko–Shell (9.7.18).** Reused from the dependency `AKMMWelfare`
    (`AKMM.Welfare.bs_balasko_shell`): its curvature conditions (`bsCurvBelow`, `bsCurvAbove`)
    replace the book's informal "technical conditions"; `1 + rₜ = 1/qₜ`; the sum is indexed from
    `t = 0` with `Πₛ<ₜ` (`eq_9_7_18`, `eq_9_7_18_log`). The growth generalisation and the remark
    that only high-return monetary equilibria are optimal are not formalised.

20. **Gift giving (§9.9).** Subgame perfection is formalised as optimality of conforming in each
    state, given that later generations conform (`ls_gift_subgame_perfect`); since each player
    moves once and the state summarises history, this is the one-shot-deviation characterisation.
    The general theory of subgame perfection (Chapter 24) is not used.

## Exercises: printed errors

21. **Exercise 9.13(c), pp. 377–378: "if there exists one stationary equilibrium with valued fiat
    currency … then there exists at least one other".** False at the peak of the Laffer curve,
    `g = (√w₁ − √w₂)²/2`: there `R₁ = √w₂/√w₁` is a stationary equilibrium and the only one
    (`exercise_9_13_c_counterexample`). The claim holds for `0 < g < (√w₁ − √w₂)²/2`
    (`exercise_9_13_c`). This is the same slip as item 7 (§9.5.1).

22. **Exercise 9.6(d), p. 370: "if there exists an equilibrium with two valued fiat currencies,
    the exchange rate is determinate".** Reading the policy levels `Hᵢ(1)`, `Bᵢ(1)` as exogenous,
    the budgets give `Gᵢ − Tᵢ = (1 − R)Bᵢ(1)` and `pᵢ(1) = (Hᵢ(0) − Hᵢ(1))/(RBᵢ(1))`, so prices
    and the exchange rate are pinned down when `B₁(1) ≠ 0` (`exercise_9_6_d`; symmetrically for
    `B₂(1) ≠ 0`). If `B₁(1) = B₂(1) = 0`, the policy is part (c) with zero deficits and every
    exchange rate `e > 0` is an equilibrium (`exercise_9_6_d_zero_debt`): the claim needs some
    `Bᵢ(1) ≠ 0`.

23. **Exercise 9.6(e), p. 370: "the exchange rate is determinate".** As printed only `s₁`, `G₁`,
    `B₂(t) = B₂(1)` and `G₂` are exogenous; the remaining elements (taxes, country 1's debt,
    country 2's money supply and both date-1 money stocks) adjust. Then the exchange rate is not
    determinate: for `0 < s₁ < A/2` (`A` the poor's real money demand) and every `e > 0` there is
    an equilibrium with exchange rate `e` — real balances `2s₁` and `A − 2s₁`, prices growing at
    rate `2`, `B₁ = B₂ = 0`, taxes read off the budgets (`exercise_9_6_e_counterexample`). The
    claim needs further restrictions (for instance on country 2's money supply or taxes) that the
    exercise does not state.

## Exercises: departures and formalisation choices

24. **Per-capita units.** Throughout the exercises quantities are per head of the young (the
    book's `M/N`, `H/N`, `G/N`); aggregate versions differ by the factor `N`. In Exercise 9.10 we
    write `a = N₁α`, `b = N₂β` and the aggregate saving `(a − b·p(t+1)/p(t))/2`.

25. **Exercise 9.1 (CRRA).** `lsCRRA γ` is `c^{1−γ}/(1 − γ)` for `γ ≠ 1` and `ln c` at `γ = 1`;
    strict concavity is proved from the strictly decreasing derivative `c^{−γ}` (`ls_crra_hyps`).
    The continuum of part (e) is proved for every `γ > 0` by the intermediate value theorem
    (`exercise_9_1_e`); the convergence `xₜ → 0` of the nonstationary equilibria in part (f) is
    proved for `0 < γ ≤ 1`, where `y ↦ y(w₂ + y)^{−γ}` is increasing (`exercise_9_1_f`); for
    `γ > 1` it is not monotone and we prove the limit of the return only along equilibria with
    `xₜ → 0` (`exercise_9_1_f_limit`). The closed form of the continuum is given for `γ = 1`
    (`exercise_9_1_e_log`).

26. **Exercise 9.3.** (a) is proved for any preferences from the equilibrium conditions it uses:
    both assets held with a common return (arbitrage), constant currency stock, total saving below
    the young's endowment (`exercise_9_3_a`); the portfolio optimisation behind the arbitrage
    condition is not re-derived. (b) is proved for log utility (Exercise 9.1 with `γ = 1`) with
    the normalisation `w₁ + w₂ = 1`, where the economy is Example 3 (`exercise_9_3_b`). The
    optional numerical example (c) is not formalised.

27. **Exercise 9.6.** The equilibrium is formalised through its currency markets
    (`lsEx96Currency`): the poor's optimal real balances `α/2` (`ls_ex96_poor_saving`) aggregate to
    `A = Nα`, both currencies are valued and held, and returns are equal (`exercise_9_6_b`). The
    rich are not modelled beyond the observation that the return on currency is below `R`, so they
    store or hold bonds; their taxes enter only through the government budgets. Dates are indexed
    from `0` in part (b) to reuse AKMM's `kw_e_constant`.

28. **Exercise 9.7.** The economy is Exercise 9.2's with `w₁ = w₂ = y` (`lsEx92Equilibrium`).
    The borrowing limit is formalised in the borrower's problem (`lsEx97BorrowOpt`); it binds at
    every `R > 0` (`ls_ex97_borrow`). The initial old own no goods, so they consume `0` without
    valued currency.

29. **Exercise 9.8(d).** Part (i) is the stationary asset-market identity
    `S = (H₀ + M_I)/p − L_g = H₀/p` (`exercise_9_8_d`); the explanations asked for in (ii)–(iii)
    are not formalised (the general irrelevance result is `ls_real_bills_irrelevance`).

30. **Exercise 9.10.** (e) is proved for `1/z ≤ b/a` (the book: `<`), including the boundary
    (`exercise_9_10_e`). (b) exhibits an explicit Pareto improvement (`exercise_9_10_b`) instead
    of an informal argument.

31. **Exercise 9.11.** The Laffer-curve hypotheses are taken as: `h` continuous on `[R̲, 1]` (the
    book gives `h′`), `h ≤ 0` for `0 < R ≤ R̲` and `R ≥ 1` (the book: `R < R̲`; at `R̲` this is the
    continuity limit), strictly increasing on `[R̲, R_m]` and strictly decreasing on `[R_m, 1]`.
    A concrete instance is `h(R) = (R − ½)(1 − R)` (`ls_ex911_instance`). The proposition of
    part (c) is proved under the assumption that the stationary equilibria lie on the decreasing
    side `R ≥ R_m` (`exercise_9_11_c`).

32. **Exercises 9.12 and 9.13.** In 9.12 only `f` strictly increasing on `(0, ∞)` and `f(1) > 0`
    are used (`f(0) = −∞` plays no role); the log saving function is an instance
    (`ls_ex912_instance`). In 9.13 the informal parts (d) and (g) are formalised for stationary
    allocations: the high-return stationary equilibrium is preferred by every generation
    (`exercise_9_13_d`) and the scheme of (f) maximises utility among stationary allocations
    leaving `g` to the government (`exercise_9_13_g`); optimality among nonstationary allocations
    is not formalised.
