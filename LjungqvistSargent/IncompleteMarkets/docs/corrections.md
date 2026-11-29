# Corrections and departures: Ljungqvist and Sargent, Chapter 18

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 18, Incomplete Markets Models, pp. 785–836. Lean names are relative to
`LS.IncompleteMarkets`. Every book item is located in the [source map](source-map.md).

## Errors

1. **§18.12, p. 814: exchange-rate indeterminacy.** The book sums the stationary budgets
   (18.12.1)–(18.12.2) and the time-0 budgets (18.12.3) and concludes from the single summed
   equation `(ā₁ + ā₂) − (G₁ + G₂) = (M_{1,0} + eM_{2,0})/p_{1,0}` that "if there is a solution
   for some `e`, there is a solution for any other `e`". Summing discards information. With each
   country's real balances stationary and `r ≠ 0`, (18.12.1) alone gives `ā₁ = G₁/(−r)`,
   (18.12.2) gives `ā₂ = G₂/(−r)`, and each (18.12.3) then fixes its own `p_{i,0}`, so
   `e = (M_{1,0}/M_{2,0})(ā₂ − G₂)/(ā₁ − G₁)` is determined (`xr_determinate`). Counterexample
   (`xr_book_claim_false`): `G₁ = G₂ = 1`, `r = −1/2`, `M_{1,0} = M_{2,0} = 1` has the solution
   `e = 1` and no solution with `e = 2`. The summed equation does have a solution for every `e`
   (`xr_summed_indeterminate`), but that is not the full system.
   **What is true** (Kareken–Wallace): households care only about world real balances, so the
   composition need not be stationary. `ā_{1,t} = G₁/(−r) + k(1 + r)^t`,
   `ā_{2,t} = G₂/(−r) − k(1 + r)^t` satisfies both governments' budgets at every date with
   constant world balances `(G₁ + G₂)/(−r)`, and as `k` varies the exchange rate takes every
   value in `(0, ∞)`, with positive real balances throughout (`xr_indeterminate`; `−1 < r < 0`,
   `G_i > 0`). With `G₁ = G₂ = 0` and `r = 0` the stationary construction works for every `e`
   (`xr_indeterminate_zero_deficit`).

2. **Exercise 18.4, p. 830: the Bellman equation drops the income `y`.** The budget is
   `c + k′ + τ ≤ y + max(x, g)k^α`, but the printed return is `u(max(x, g)k^α − k′ − τ)`, the
   return for `y = 0`. The corrected operator uses `u(y + max(x, g)k^α − k′ − τ)` (`ex184Bellman`,
   `exercise_18_4_bellman`); for `y > 0` and `u` strictly increasing the printed return is
   strictly smaller at every state and choice (`exercise_18_4_printed`).

3. **Proof of Proposition 1, p. 802: the decision rule is written `g(a_t, z_t)`.** Its second
   argument is the employment state `s_t` (`z_t` is cash on hand, §18.5.1): the rule is
   `a_{t+1} + φ = g(a_t + φ, s_t)`. Proved with the corrected arguments
   (`proposition_1_policy`).

4. **Exercise 18.6(f), p. 834: the `(1 + r₀)` factor.** The part states
   `a_B(i) = (1 + r₀)a_H(i) + T̃₋₁(i)`, while the hint uses `a_G(i) = a_F(i) + T̃₋₁(i)` and
   budget (3) has the factor `(1 + r_H)` (`r₀` is not defined). The hint's transfer
   `T̃ = G⁻¹ − F⁻¹` moves the distribution to `G` only when assets are measured in time-0 goods
   after interest, `a_G = a_F + T̃` (`exercise_18_6_f`). With the printed formula it fails:
   counterexample `F = G` = the CDF of a unit mass at `1`, `r₀ = 1`, where `a_B(i) = 2` for
   every `i`, so `Leb{a_B ≤ 1} = 0 ≠ G(1) = 1` (`exercise_18_6_f_printed_false`). For the printed
   formula the transfer must be `T̃ = G⁻¹ − (1 + r₀)F⁻¹` (`exercise_18_6_f_corrected`).

5. **§18.7, p. 804: "Figure 18.7.1 plots `Ea(r)` for the first case of serially correlated `s`
   … one is for `b = 3`, the other for `b = 6`".** That is Figure 18.6.3 (whose caption gives
   `b = 6` and `b = 3`, `w = 1`). Figure 18.7.1 is the i.i.d., `b = 0` variance experiment, as
   the text says two sentences later. A cross-reference slip; not formalised.

6. **Minor, §18.2.1, p. 788.** The indicator is written both `I(a′, s, a)` and `I(a′, a, s)`;
   we use `I(a′, a, s) = 1[a′ = g(a, s)]` (`sgChain`). The grid of §18.2.3 is listed with `m`
   points, that of §18.2 with `n`; we use `n`.

## Departures

7. **`Ea(r)` is a set.** Following Miao's Chapter 17 (`BWEconomy.EaSet`), `Ea(r; φ)` is the set
   of mean asset holdings over all solutions of the household problem and all stationary
   distributions; the book writes it as a function. Proposition 1 is the set identity
   `Ea(0; φ) = Ea(0; 0) − φ` (`proposition_1`).

8. **"The natural debt limit gives the highest rate" (Proposition 2, p. 808; Proposition 4,
   p. 818).** This rests on `Ea(r; φ)` decreasing in `φ` (the curves shift left as the limit
   rises, Figures 18.6.2–18.6.3), which the book does not prove and which is beyond the text
   (deferred, as in Miao's correction). Both statements are proved conditionally on that
   monotonicity, continuity of `Ea(·; φ_nat)` and `Ea(r) → ∞` as `r ↑ ρ`
   (`proposition_2_highest`, `proposition_4`); the hypotheses are satisfiable
   (`ea_highest_example`). At `r = 0` the shift is proved (Proposition 1).

9. **`Ea(r) → +∞` as `r ↑ ρ` (p. 800)** is asserted from the supermartingale analysis; as in
   Miao it enters as a hypothesis (`proposition_2_highest`). The book's supporting almost-sure
   results are proved: case 1 (`sm_case1`), case 2's example (`sm_case2_example`), case 3 for
   i.i.d. income (`sm_case3_divergence`, from LS Chapter 17's `iid_divergence`).

10. **Proposition 2, `r < ρ`.** Proved in Miao's cash-on-hand model with i.i.d. non-degenerate
    income (`proposition_2_lt`, `proposition_2_rho`), by Miao's stationary-martingale argument,
    not through the divergence of assets. For serially correlated income it is not formalised
    (Chamberlain–Wilson for general endowments is beyond the text).

11. **The supermartingale (18.5.9).** The Euler inequality (18.5.8) enters in
    conditional-expectation form, `β(1 + r)E_t u′(c_{t+1}) ≤ u′(c_t)`, as a hypothesis on an
    adapted, integrable marginal-utility process (`eq_18_5_9`); its derivation from the Bellman
    equation in the i.i.d. model is LS Chapter 17's `iid_supermartingale`, which underlies
    `sm_case3_divergence`.

12. **Aiyagari's `z_max` argument (p. 800)** is formalised for a finite i.i.d. income
    distribution with a lower income of positive probability: the Euler/Benveniste–Scheinkman
    inequality at `z_max` is contradictory for strictly decreasing `v′`
    (`sm_zmax_contradiction`). Strict concavity of `v` is a hypothesis there (Miao's §8.3.2
    proves it in his model).

13. **Grid problems.** The Bellman equations of §18.2 and Exercises 18.1, 18.2, 18.4, 18.5 are
    posed on finite asset grids with feasible sets `c ≥ 0` (assumed nonempty), as in §18.2;
    existence, uniqueness and value-iteration convergence are proved by the contraction
    `fb_exists_unique`, `fb_value_iteration`. The definitions of Huggett's and Aiyagari's
    equilibria (`SGHuggettEqm`, `SGAiyagariEqm`) and of the exercises' equilibria come with
    concrete (one-grid-point) instances.

14. **Precautionary saving (§18.14).** The two-period argument uses a finite distribution of
    `w₁` with positive weights and the strict Jensen inequality for strictly convex `u′`
    (`ps_two_period`), with `u‴ > 0 ⇒ u′` strictly convex (`ps_strictConvex_of_third`). The
    Carroll–Kimball concavity theorem is a cited result and is not formalised here.

15. **Exercise 18.3.** Because `f(1) = 0`, `U = 1` (no offers, `V_u = 0`) always satisfies the
    stationary condition: a degenerate equilibrium besides any interior one
    (`exercise_18_3_c`). The offer distribution is finite in the equilibrium definition.

16. **Exercise 18.5.** The exercise leaves timing open; we take employed workers to choose hours
    on a grid (income `w_j h(1 − τ)`), a worker who quits to earn nothing that period and search
    as an ineligible worker, and the upgrade of part (c) to occur with probability
    `(1 − δ_b)δ_up` (`Ex185.trans`).
