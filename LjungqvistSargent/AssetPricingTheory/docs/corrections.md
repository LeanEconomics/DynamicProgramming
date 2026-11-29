# Corrections and departures: Ljungqvist and Sargent, Chapter 13

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 13 (Asset Pricing Theory), pp. 503–548. Lean names are relative to
`LS.AssetPricingTheory`. Every book item is located in the [source map](source-map.md).

## Printed errors

1. **(13.4.10), p. 510: the discount `R_t R_{t+1} ⋯ R_{t+T−1}`.** The option is exercised at `T`,
   so the payoff `(a_T − K)⁺` is discounted by the `T − t` one-period rates
   `R_t R_{t+1} ⋯ R_{T−1}`, as in (13.4.6c); the printed product has `T` factors. Proved:
   `eq_13_4_10` (the option price is `emm_disc (T − t)` of the payoff, from the pricing recursion
   (13.4.1)); counterexample `eq_13_4_10_printed_counterexample` (one state, `R⁻¹ = 1/2`,
   `t = 1`, `T = 2`: the price is `1/2`, the printed discount gives `1/4`).

2. **(13.4.6c), p. 509: `a_T(s^t)`.** The terminal value is `a_T(s^T)` (the claim is evaluated at
   the date-`T` state). Notational; `eq_13_4_6` states the corrected form.

3. **Footnote 9, p. 509: the summation index `s_{t+1} ∈ S`.** The conditional expectation is over
   `s_t` given `s^{t−1}`, so the sum runs over `s_t ∈ S`. Proved in the corrected form:
   `fn9_one_step`, `fn9_martingale`.

4. **Footnote 20, p. 531: the bound `Σβʲu(c_{t+j}) ≥ Σβʲu'(c_{t+j})c_{t+j}`.** Concavity gives
   `u(c) − u(0) ≥ u'(c)c` (`fn20_concave`), so the termwise bound needs `u(0) ≥ 0`. It fails for
   the CRRA utility `(c^{1−γ} − 1)/(1 − γ)` with `γ ≥ 1` used immediately afterwards (and for
   `ln`, `u(0) = −∞`): at `c = 1`, `u(1) = 0 < 1 = u'(1)·1` for `ln` and for `γ = 2`
   (`fn20_counterexample`). The conclusion (13.10.16) is still true for these utilities:
   `u'(c)c = (1 − γ)u(c) + 1` for `γ ≠ 1` (`fn20_crra_identity`), so (13.10.16) follows from
   `βʲEu(c_{t+j}) → 0` and `βʲ → 0` (`fn20_crra`), and `u'(c)c = 1` for `ln` (`fn20_log`). The gap
   is in the justification only.

5. **§13.A.1, p. 536: "πA, πB", "type B person".** The notation of the appendix is `πₐ, π_b` and
   type `b`. The invariant distributions are exactly `(4/7, 3/7)` and `(3/7, 4/7)`, printed
   `(.57, .43)` and `(.43, .57)` (`hk_invariant`, `hk_optimism`).

6. **Exercise 13.5, p. 548: "the initial state `s₀` is known at time `t`".** Read "time 0".

## Checked and correct

7. **Table 13.A.1, p. 539** is correct to two decimals: the exact values are
   `pₐ = (4/3, 11/9)`, `p_b = (16/11, 21/11)`, `p = (24/13, 27/13)`, `p̂ₐ = (24/13, 22/13)`,
   `p̂_b = (22/13, 27/13)`, `p̌ = (1, 1)` (`hk_table_pa`, `hk_table_pb`, `hk_table_p`,
   `hk_table_phat`, `hk_table_pcheck`, `hk_table_rounding`).

8. Fn. 13 (`ρ(βP) = β`), (13.8.8), the i.i.d. yield relation with exponent `(k − j)/(kj)`,
   (13.9.12)–(13.9.16), (13.10.17), (13.10.19), (13.10.20), (13.B.9) and (13.B.11) were checked
   and are proved as printed.

## Departures (formalisation choices)

9. **Finite states.** The continuous-state statements of §§13.5–13.9 (densities `f(s', s)`,
   integrals) are proved for a finite Markov chain, where the integrals are sums; §13.10.1 is
   proved on the finite-branching event tree of histories `List S` with one-period state prices
   `Q(h, s)`, the multiple integrals `∫q^t_{t+j}x d(s^{t+j}|s^t)` being the backward recursion
   `ric_PV`. In the finite-state Lucas economy the bubble term of (13.6.1) vanishes automatically
   (`apb_tendsto_pow_mulVec`, `eq_13_6_2`), so the market-clearing argument of p. 512 is not
   needed. The general bubble class (13.3.4) is proved on a filtered probability space
   (`eq_13_3_4`), relative to a given solution `f` (the text's expected discounted dividends);
   its deterministic instance (`eu_bubble_solves`, `eu_bubble_violates_tvc`) shows the bubbles
   exist and are excluded by the transversality condition (13.2.7).

10. **Euler equations (13.2.4)–(13.2.5).** Proved as the first-order conditions of the one-period
    problem with a continuation value `V_{s'}` whose derivative is `u'(c_{t+1}(s'))` (the
    Benveniste–Scheinkman envelope condition, taken as a hypothesis; it holds with `V = u` in a
    final period). The necessity of the transversality conditions (13.2.6)–(13.2.7) is not proved
    (the text cites Benveniste–Scheinkman and Brock); they are hypotheses where used.

11. **Insurance premium, p. 520.** In the finite-state version the strict inequality
    `q_α(s) > β prob{s' ≤ α|s}` is proved for `s > α` (`sc_insurance_premium`) and the weak one
    for `s ≥ α` (`sc_insurance_premium_le`). With a density, as in the text, `prob{s' = α} = 0`
    and the strict inequality holds at `s = α` as well; with an atom at `s' = s = α` it can fail
    (one state with `σ = α`: `q_α = β = β prob`).

12. **Ricardian proposition.** The present-value sums are stated as limits of partial sums
    (`Tendsto … atTop`), with the transversality conditions (13.10.10) and those of the household
    as hypotheses, as in the text. The invariance of the budget set is proved in the two forms
    the text uses: (13.10.14) involves no tax or debt variable (`eq_13_10_14`), and `c = y − g`
    satisfies every sequential budget with equality under any policy satisfying (13.10.5)
    (`ric_equilibrium_budget`). The claim "for `R₁ ≤ E(ỹ)` the sum of covariance terms must be
    positive" (p. 534) is proved when the covariance series converges (`bohn_cov_sum_pos`); for
    `R₁ < E(ỹ)` the expected-surplus series diverges to `−∞` (`eq_13_10_19`) and the split of
    (13.10.15) into two convergent series is not available.

13. **Appendix 13.B.** The one-step Bellman identity behind (13.B.10)–(13.B.11) is proved for any
    shock law with `Ew = 0` and `Eww' = I` (`eq_13_B_11`), Gaussian or not; the equality of the
    infinite discounted sum `α₀` with `s₀'μs₀ + σ` (which needs `βᵗEs_t'μs_t → 0`, guaranteed by
    the eigenvalue bound on `√βA`) is not formalised, nor the uniqueness of the Lyapunov solution.

14. **Exercise 13.1(d)–(e).** The strike `p̌` is fixed while the tree price is `wᵢC`, so the call
    value depends on `(i, C)`, not on the Markov state alone, and the Bellman equation is not a
    finite matrix equation. The operator is proved a contraction in the `C`-weighted sup distance
    with modulus `κ = maxᵢΣⱼβPᵢⱼλ̄ⱼ^{1−γ}` (`exercise_13_1_e`), with uniqueness of solutions with
    weighted-bounded differences when `κ < 1` (`exercise_13_1_e_unique`); existence (completeness
    of the weighted space) is not formalised.

15. **Exercise 13.3(b)–(d).** The consol's discount matrix is `A = βPΛ^{−γ}` (the coupon is
    constant, so the exponent is `−γ`, not `1 − γ`); `ρ(A) < 1` is necessary and sufficient for a
    unique positive price (`exercise_13_3_b_iff`). The option Bellman equations are proved to have
    unique solutions, computed by iteration, under the sufficient condition that every row sum of
    `A` (the one-period bond price `R₁(λ)⁻¹`) is below one (`exercise_13_3_c`,
    `exercise_13_3_d`); under `ρ(A) < 1` alone the operator is only an eventual contraction.

16. **Exercise 13.4.** `X_t > 0` is assumed (the text allows `X_t ≥ 0`, but `Q(t, t+1)` is then
    undefined). The optimal plan is characterised by its Euler equation, budget and bond holdings
    (`exercise_13_4_a`–`exercise_13_4_d`); its optimality (sufficiency of the first-order
    conditions) is not proved. The same holds for Exercise 13.5, whose plan is characterised by the
    first-order conditions and the sequential budgets (`exercise_13_5_a_growth`,
    `exercise_13_5_a_euler`, `exercise_13_5_a_value`, `exercise_13_5_a_budget`).
