# Corrections and departures: Ljungqvist and Sargent, Chapter 23

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 23, pp. 987–1009. Lean names are in the namespace `LS.UnemploymentInsurance`.

## Printed errors

1. **p. 1004, proof of the replacement-rate proposition.** The book writes
   `1/u′(c_e(t)) = C_v(v_{u,t+1}, u) = 1/c_u(t+1)`. The last term should be `1/u′(c_u(t+1))`
   (the envelope condition (23.3.8) plus (23.3.9a) one period later), as the next paragraph has it.
   With the corrected term, `c_e(t) = c_u(t+1)`: `zh_replacement_full`.
2. **pp. 1002–1003, equation labels.** The label (23.3.13b) is printed twice. The second equation,
   for `C_v(w(y, e), e)`, is (23.3.13c), which is what (23.3.14c) cites. The Lean hypotheses are
   named `h13a`, `h13b`, `h13c` (`eq_23_3_14c`, `zh_proposition_employed`, `eq_23_3_15`).
3. **(23.3.7b), p. 1001.** The ratio is printed `π_s(s′; s, z, ã)/π_s(s′; z, s, a)`, with the
   arguments of the numerator swapped. Differentiating the Lagrangian gives
   `π_z(z; s, ã)π_s(s′; z, s, ã)/(π_z(z; s, a)π_s(s′; z, s, a))`: `eq_23_3_7b`.

## Claims that are false or imprecise as stated

4. **Exercise 23.5(b), p. 1008: "benefits that decline as the duration of unemployment grows".**
   With two effort levels the incentive constraint `β(π(a) − π(0))(V^e − V^u) ≥ a` is the bound
   `V^u ≤ V̄ = V^e − a/(β(π(a) − π(0)))`. It does not involve consumption (`exercise_23_5_a`).
   If the multiplier is positive in some period, then `V^u = V̄`. From the next period on the
   full-information choice `V^u = V` already satisfies the constraint. So the multiplier is zero
   from period 1 on, and the promised value and consumption are constant from period 1:
   `c_1 ≤ c_0` with `c_1 < c_0` iff `ν_0 > 0`, and `c_t = c_1` for `t ≥ 1`
   (`exercise_23_5_b_once`). Benefits fall at most once, not progressively. The one-period
   statement (if `ν > 0`, benefits fall from this period to the next) is `exercise_23_5_b`. A
   closed-form path in which benefits fall from 2 to 1 and then stay at 1 satisfies every
   hypothesis, so strict decline over the spell fails: `exercise_23_5_b_instance` (`c 2 = c 1`).
   With a tax after reemployment (part (e)) the multiplier is positive in every period
   (`exercise_23_5_e_nu_pos`), and the tax rises strictly with duration (`exercise_23_5_e`).
5. **p. 991, smoothing across states.** "the worker's consumption is not smoothed across states of
   employment and unemployment unless `V = V^e`". In exact form: with `V^u = V`, promise keeping
   at equality and `c = w`, `V = V^e − a/(1 − β + βp(a))`. So `V = V^e` iff also `a = 0`
   (`ui_fi_smoothing`). Full smoothing with positive prescribed search happens at `V < V^e`.
6. **Assumption 1, p. 998 (monotone likelihood ratio).** "increases" must be strict for the proof's
   `d > 0`. `zh_d_pos` assumes the likelihood ratio `p(y; a_H)/p(y; a_L)` strictly increasing.
7. **(23.3.14b)–(23.3.14c), p. 1003, "∝ ν d".** The differences equal `ν k d` and `ν k′ d`, where
   `k = π_eu(y, a_L)/π_eu(y, a_H)` and `k′ = (1 − π_eu(y, a_L))/(1 − π_eu(y, a_H))`. The
   proportionality factor is the same at every output, as the conclusion needs, exactly in the two
   cases of Assumption 2: separation depending on output alone (`k = k′ = 1`) or on effort alone.
   `eq_23_3_14b` and `eq_23_3_14c` take that constancy as a hypothesis.

## Assumptions the book makes (decision 6) and other departures

8. **Regularity of `C(V)` and the first-order approach.** The book assumes (pp. 990 and 992,
   following Hopenhayn and Nicolini) that the cost function is strictly convex and differentiable,
   and that the worker's best response is characterised by (23.2.4) (the first-order approach,
   footnote 2). Zhao's propositions likewise assume convexity and differentiability of `C(·, s)`
   and of `Ψ`. These are explicit hypotheses (`ConvexOn`/`StrictConvexOn` with `HasDerivAt`), as
   in Miao's hidden-action module. The envelope conditions are proved from attainment and a saddle
   point of the Lagrangian (`ui_fi_envelope`, `ui_he_envelope`, `eq_23_3_8a`, `eq_23_3_8b`, via
   `Miao.RecursiveContracts.ha_envelope`). The first-order conditions are proved as derivatives of
   the Lagrangians (`eq_23_2_7`, `eq_23_2_8`, `eq_23_3_7a`, `eq_23_3_7b`). Proved closed-form
   instances satisfy every hypothesis of the main dynamic results:
   * `ui_he_instance`, for `ui_he_duration`: `u = log`, `p(a) = 1 − e^{−a}`, `β = 1/2`,
     `C(V) = −1/V`, `V_t = −4(√2)ᵗ`;
   * `zh_unemployed_instance`, for `eq_23_3_11` and `eq_23_3_12`;
   * `exercise_23_3_c_instance`, `exercise_23_5_b_instance` and `exercise_23_5_e_instance`.

   These instances show that the hypotheses are jointly satisfiable. They are not solutions of the
   cost-minimisation problems: existence and convexity of the true `C` are not proved, and the
   book offers no argument either (it mentions lotteries as a fallback).
9. **Zhao's first proposition, p. 1002.** "When search effort is high, the effort-inducing
   constraint binds" is asserted, not derived. Here `ν > 0` is a hypothesis of `eq_23_3_10`,
   `eq_23_3_11` and `eq_23_3_12`. With a slack constraint benefits are constant
   (`zh_unemployed_slack`), so binding is what drives the result.
10. **(23.3.12), p. 1002.** "implies that continuation values fall" needs convexity of `C(·, u)`,
    which the text uses only implicitly: `eq_23_3_12`.
11. **(23.2.4), p. 989.** The first-order condition characterises optimal search when `p` is
    concave and `V^u ≤ V^e`. Both are implicit in the text. Sufficiency and necessity are proved
    under these conditions: `eq_23_2_4`.
12. **§23.2.6, p. 995.** The lower bound `V_aut ≤ V^u` is presented as a natural choice for the
    computational grid, with no argument. It is not formalised. The upper bound is
    `ui_Vu_upper_bound`.
13. **Exercise 23.3.** The reservation-wage equation has a root in `[w_L, w_H]` only under a sign
    condition (`exercise_23_3_a_exists`). Otherwise the worker accepts every offer (the root lies
    below `w_L`) or none in the support. For finitely many offers the characterisation is Sargent
    and Stachurski's (`exercise_23_3_a_discrete`). The exercise's informal parts are formalised
    through their first-order conditions: (b) constant consumption and reservation wage under full
    information; (c) a falling consumption profile and a falling reservation wage under
    asymmetric information.
14. **Exercise 23.6(b) (open-ended).** With effort-contingent continuation values for detected
    searchers (the hint), the local first-order condition can be met at any allocation by
    choosing the slope of the schedule (`exercise_23_6_b_local`). So the first-order approach
    cannot characterise the optimal contract once detection is possible. What is proved instead:
    detection weakly relaxes the global incentive constraint (`exercise_23_6_a_mono`), and so do
    harsher punishments of detected deviations (`exercise_23_6_b_punish`).
15. **Model domains.** The one-spell model has `u(0)` finite and `c ≥ 0`. Here the utility and its
    derivative are given on a set `U` with `StrictConcaveOn` and `HasDerivAt` hypotheses, and
    the autarky operator uses the period utility `u(0)` as a number `u0`.
