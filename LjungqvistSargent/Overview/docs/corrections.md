# Corrections and departures: Ljungqvist and Sargent, Chapter 1

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 1, pp. 3–25. Lean names are relative to `LS.Overview`. Every book item is located
in the [source map](source-map.md).

## Errors

1. **Footnote 3, p. 6: "That in turn implies that `A` almost surely diverges to `+∞`."** The
   supermartingale property of `V'(A_t + y_t)` (or `u'(c_t)`) gives only almost-sure
   *convergence* of marginal utility (`overview_marginal_utility_converges`); it does not imply
   divergence of assets. Counterexample (`overview_fn3_counterexample`): with `βR = 1`, constant
   income `y` and any `A₀`, the plan `c_t = y + (1 − β)A₀`, `A_t = A₀` satisfies the budget
   constraint (1.3.2) and the Euler equation, its marginal utility is a constant (hence
   nonnegative super-) martingale, and `A_t` does not tend to `+∞`. The main text (p. 6) states
   the right condition, "so long as randomness in income continues"; the divergence is the
   Chamberlain–Wilson result of Chapter 17.

2. **(1.3.9), p. 11: "If there exists a steady state in which `k` and `c` are constant over time,
   then equation (1.3.8) implies that it must satisfy `ρ + δ = f'(k)`."** False when leisure
   varies, because `U_c(t) = U_c(c_t, ℓ_t)` then varies. Counterexample
   (`eq_1_3_9_counterexample`): `U(c, ℓ) = √(cℓ)`, whose marginal utility is `√(ℓ/c)/2`
   (`overview_sqrt_utility_deriv`), `c_t = 1`, `ℓ_t = (λ^t)²` with `0 < λ < 1`, and
   `f'(k) = 1/(βλ) − (1 − δ)`: (1.3.8) holds at every date but `ρ + δ ≠ f'(k)`. With `ℓ` constant
   too (as the book assumes for the limit argument on p. 13) the claim holds (`eq_1_3_9`, and
   `eq_1_3_11` for (1.3.11)).

3. **Figure 1.3.1, p. 10, caption.** The caption reads "Mean of time series average of household
   consumption", but the axis is `E[a(R)]` and the text (p. 9) plots "the time series average of
   asset holdings". The caption should say asset holdings. Not formalised (figure).

4. **p. 15, line 4: `E_t m_{t+1,1}`** should be `E_t m_{t+1,t}` (typo; checked against the page
   image). `overview_riskfree_price` states the correct object.

## Departures and added hypotheses

5. **(1.3.3), p. 4, the ratio form.** The ratio `u'(c_{t+1})/u'(c_t)` is undefined where
   `u'(c_t) = 0`, which occurs in the quadratic case of §1.3.1 at the bliss point `c = γ`. When
   `u'(c_t) > 0` is known at `t`, the ratio form is equivalent to the multiplied form
   `β E_t[R_{t+1} u'(c_{t+1})] ≤ u'(c_t)` (`eq_1_3_3_le_iff`, `eq_1_3_3_eq_iff`); (1.3.4) and the
   supermartingale results are derived from the multiplied form (`eq_1_3_4`,
   `overview_supermartingale`).

6. **(1.3.5), p. 5.** The book writes `E_t ∑_j (1+r)^{-j} y_{t+j}`. The derivation yields the
   convergence of `∑_j (1+r)^{-j} E_t y_{t+j}` as a consequence (`overview_human_wealth_tendsto`)
   and `eq_1_3_5` uses it; the book's form holds whenever the income series itself converges
   (`eq_1_3_5_book`). The result needs `r > 0`. Stationarity of `{y_t}` is not used. Conditional
   expectations are an abstract `CondExpSystem` (Mathlib's `L¹` conditional expectations are an
   instance) and the boundary condition is `∑_t β^t ‖A_t‖² < ∞`, which the book's
   `E_0 ∑ β^t A_t² < ∞` implies for the `L¹` and `L²` norms.

7. **(1.3.7), p. 7: "it can be shown".** Proved for finitely many households (the book has a
   continuum), with `β, π(s'|s) > 0`, marginal utility positive and strictly decreasing, and no
   aggregate risk meaning equal aggregate consumption today and in each successor state
   (`eq_1_3_7`, `eq_1_3_7_constant`). If `Q/(βπ)` were above (below) one, every household's
   consumption would fall (rise), contradicting constant aggregate consumption.

8. **Chamley–Judd, p. 13.** "Both of these conditions can prevail only if `τ_k = 0`" needs
   `f'(k) ≠ 0` (the book has `f' > 0` implicitly), and passing to the limit in (1.3.10) and
   (1.3.12) needs `U_c` and `W_c` continuous and nonzero at the limit `(c, ℓ)` and `f'` continuous
   at `k`; these are hypotheses of `overview_chamley_judd`.

9. **(1.3.19), p. 14.** The division by `E_t m_{t+1,t}` requires `E_t m_{t+1,t} > 0` (true for a
   positive SDF); it is a hypothesis of `eq_1_3_19`. The bound is attained by a payout perfectly
   negatively correlated with `m` (`eq_1_3_19_tight`).

10. **(1.4.6), p. 21.** The continuation value `v(c|s_0)` is the value (1.4.5) of the
    continuation rule computed with the initial density `π(·|s_0)`, not `π_0`: "a continuation
    history is itself a complete history", but one drawn from a different initial law. The value
    takes the initial density as an argument (`overview_value`), and (1.4.6) is proved in that
    form (`eq_1_4_6`), and also without boundedness, assuming only that the continuation values
    exist (`eq_1_4_6_hasSum`). Histories are listed `(s_0, …, s_t)` rather than the book's
    `[s_t, …, s_0]`.

11. **(1.4.8)–(1.4.10).** The maximisations are "subject to constraints that summarize the
    individual's opportunities" left unspecified; only the objects are defined
    (`overview_promiseKeeping`, `overview_participation`, `overview_truthTelling`,
    `overview_plannerObjective`), and the autarky contract is shown to satisfy them
    (`overview_autarky_contract`). The theory is in Chapters 21–22.
