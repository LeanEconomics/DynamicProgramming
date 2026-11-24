# Corrections and departures: Heer and Maußner Chapter 10

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer,
2024), Chapter 10, Overlapping Generations Models with Perfect Foresight, pp. 543–625. Lean names
are relative to `HM.OLGPerfectForesight`. Every book item is located in the
[source map](source-map.md).

## Corrections

1. **(10.11b), p. 548, age range.** The retirees' Bellman equation is stated "for retired
   households of age `s = 1, …, T − 1`"; it applies to `s = T^W + 1, …, T − 1` (workers are
   covered by (10.11a)). The backward recursion `bwdValue` takes the age-dependent return
   `u_s`, so it covers both ranges (`backward_induction_upper`, `backward_induction_attained`).

2. **p. 553, forward iteration with endogenous labour.** The book says that with endogenous labour
   one "cannot start with a guess of `k²` given `k¹ = 0` and iterate forwards". In exact arithmetic
   one can: the budget and (10.14a) determine `c^s` from `(k^s, k^{s+1})`,
   `(1 + γ)c^s = (1 + r)k^s + W − k^{s+1}` (`policy_closed_form`), each Euler equation
   (10.14b)/(10.15)/(10.16) is a power equation that determines a positive `c^{s+1}` from `c^s`
   (`eq_10_14b_power`, `eq_10_15_power`, `eq_10_16_power`, `euler_forward_unique`), and the next
   budget gives `k^{s+2}`. Two steady-state profiles with positive consumption that agree on
   `(k¹, k²)` agree everywhere (`shooting_forward_determined`, `shooting_forward_endogenous`). The
   statement can only concern the numerical behaviour of forward iteration.

3. **p. 558, storage count.** `2·T·n_k + T^W·n_k` with `T = 60`, `T^W = 40`, `n_k = 50` is
   `6000 + 2000 = 8000`, not the printed `800` (`policy_storage_count`).

4. **p. 560, speed of the projection method.** Table 10.1 reports 5 s for projection and 31 s and
   1:10 for value function iteration (linear and cubic spline), i.e. 6.2 and 14 times faster, not
   "60 times faster" (`policy_speed_ratio`).

5. **(10.41d), p. 571, transfers.** The book prints `T̃r = T̃ + B̃eq − (R^b − 1)B̃ − G̃`. The steady
   state of the stationary government budget (10.38), in which next period's debt carries the
   factor `(1 + g_A)(1 + n)`, gives `T̃r = T̃ + B̃eq − (R^b − (1 + g_A)(1 + n))B̃ − G̃`
   (`eq_10_41d`). The two agree iff `B̃ = 0` or `(1 + g_A)(1 + n) = 1`
   (`eq_10_41d_printed_iff`); at the calibration `g_A = 2%`, `n = 0.95%` with `B/Y = 63%` the
   printed equation violates the budget (`eq_10_41d_printed_counterexample`).

6. **p. 572, the initial capital stock.** The book says `K̃ = 0.0499` "follows from"
   `αK̃^{α−1}L̃^{1−α} − δ = 0.04` with `L̃ = 0.3`. With `α = 0.35`, `δ = 0.083` the net return at
   `K̃ = 0.0499` exceeds `0.267` (`laffer_initial_K_counterexample`); the equation gives
   `K̃/L̃ = (0.123/0.35)^{−1/0.65} ≈ 5.0`, i.e. `K̃ ≈ 1.5` (hand computation, not formalised).

7. **p. 575, when consumption falls.** "At age 78, `βφ^s` drops below the gross interest rate on
   bonds `R^b`, such that the household decreases consumption." For a retiree (10.37a) and (10.37d)
   give falling consumption iff `βφ^sR^b < (1 + g_A)^η`
   (`laffer_retiree_consumption_falls_iff`). The printed comparison holds at every age:
   `βφ^s ≤ 1.0372 < 1.04 = R^b` for every `φ^s ≤ 1` (`laffer_printed_criterion_vacuous`), so it
   cannot mark the turn of the consumption profile.

8. **p. 576, the g-Laffer curve.** Government consumption is said to "balance the government
   budget (10.33)"; (10.33) is goods-market clearing, the government budget is (10.28), stationary
   (10.38). The s-Laffer curve studied in the text uses (10.38): `laffer_s_transfers`. Reference
   slip, no theorem needed.

9. **p. 584, the first guess.** "`(K⁰₂₀, K⁰₂₁, …, K⁰₂₅) = (0.663, 0.667, …, 0.667)`" should read
   `(0.0663, 0.0667, …)`: the steady states are `0.0590` and `0.0667` (p. 582), and linear
   interpolation gives `K⁰₂₀ ∈ (0.0663, 0.0664)` (`transition_initial_guess`).

10. **p. 596, equilibrium items 3 and 9.** Item 9 states the law of motion for
    "`s = 1, …, 74`" with `F_{t+1}(s, j, ã′)` on the left; with `T = 70` it holds for
    `s = 1, …, 69 = T − 1`, and the left side is the age-`(s + 1)` mass
    `F_{t+1}(s + 1, j, ã′)`. The corrected law, written as a push-forward that needs no inverse,
    keeps total mass one (`item9Next`, `item9_mass_one`) and reduces to the printed inverse form
    when the policy is invertible (`item9_inverse_form`). Item 3 writes "`l_t^s = 0` for
    `t > T^W`"; it should be `s > T^W`.

11. **Footnote 41, p. 597, Frisch value.** The formula `(1 − γ(1 − η))/η·(1 − l)/l` is right
    (`fn41_frisch`), but with `γ = 0.25`, `η = 2` and `l = 0.30` it equals `35/24 ≈ 1.458`, not
    the printed `1.48` (`fn41_value`).

12. **p. 603, equation count.** After the age-1 equation the book counts "another 73 linear
    equations involving `ã³, …, ã⁷⁰`" from ages `s = 2, …, 69`. Ages `1, …, 69` give `69`
    equations in the `69` unknowns `ã², …, ã⁷⁰` (`exog_equation_count`); the system has a unique
    solution (`exog_linear_system_unique`, `exog_linear_system_exists`). With item 10 these
    counts look like leftovers of a 75-period version of the model.

13. **p. 603, the flat-consumption guess.** "The Euler equation `1/β = φ^s(1 + (1 − τ^k)r)`"
    for a flat profile omits the growth factor of (10.53b): a flat stationary profile requires
    `1 = β(1 + g_A)^{γ(1−η)−1}φ^sR` (`exog_flat_consumption`), the printed condition only when
    `g_A = 0` (`exog_flat_consumption_no_growth`). Relatedly, the guess `7.01` (p. 603), and the
    variable of Fig. 10.21, are `K/(AL)`, not `K̃ = K/(AN)` as written (notation; with `β = 0.99`,
    `τ^k = 0.36`, `α = 0.35`, `δ = 0.083`, `K/(AL) ≈ 7.0`; hand computation, not formalised).

## Departures and completions

14. **Footnote 22, p. 562.** The book proves that a stationary population grows at `n` for
    `T = 2` and calls the general case straightforward; it is proved for every lifetime, cohort by
    cohort (`fn22_cohort_growth`, `fn22_population_growth`), and for time-varying fertility and
    survival the growth rate equals `n` exactly from one lifetime after both become constant
    (`eq_10_54_growth_after_lifetime`).

15. **Coefficient of relative risk aversion (p. 546).** Swanson's formula (1.51) is evaluated on
    the explicit partial derivatives of (10.2), written with `E = c^{1−η}(1 − l)^{γ(1−η)}`
    (`akUtil_partials_c`, `akUtil_hasDerivAt_c`, `akUtil_hasDerivAt_l`, `akUtil_hasDerivAt_cc`,
    `akUtil_hasDerivAt_cl`); the identity `R = η − γ(1 − η)` needs `γ ≠ 0, −1` and `η ≠ 1`
    (`akUtil_rra`).

16. **The Frisch elasticity** is defined by the differentiated first-order conditions at constant
    marginal utility (`frischElasticity`, `frisch_linear_system`) and evaluated for (10.44)
    (`fn41_frisch`) and for the Boppart–Krusell utility of Problem 10.8 (`problem_10_8_frisch`),
    where it depends only on `z = lc^{ψ/(1−ψ)}` and is therefore constant on the balanced growth
    path.

17. **Problem 10.8, growth rates.** The book's `1.6%` and `−0.4%` are the log-growth rates
    `g_c = (1 − ψ)g_w`, `g_l = −ψg_w` (`problem_10_8_rates`); in gross terms
    `G_c = G_w^{1−ψ}`, `G_l = G_w^{−ψ}` (`problem_10_8_bgp`).

18. **Existence.** The book never claims existence of a steady state or of a transition path;
    both are listed as beyond the text and deferred. The steady state is formalised as the roots
    of the shooting map (`shooting_steady_state_iff`), with a root under a sign change
    (`shooting_root_exists`); transitions as the fixed points of the response map
    (`transition_root_iff_fixed`) and of its linear and Newton updates.
