# Corrections and departures: Ljungqvist and Sargent, Chapter 26

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 26, pp. 1083–1120. Lean names are in the namespace `LS.InternationalTrade`.

## Printed errors

1. **(26.A.2), p. 1118, the investment rule.** With `u(c) = 2c^{1/2}` and
   `λ(I) = (I/(Yₙ + 2M))^{1/2}`, the first-order condition `−(1 − δ)u'(Q + b − I) + δλ'(I)X = 0`
   holds at `I ∈ (0, Q + b)` iff `I = δ²X²(Q + b)/(4(1 − δ)²(Yₙ + 2M) + δ²X²)` (`eq_26_A_2`,
   via `ac_div_sqrt_iff`). The book prints `δ²(Yₙ + 2M)X²/(4(1 − δ)² + δ²(Yₙ + 2M)X²)·(Q + b)`,
   which is the rule for `λ(I) = (I(Yₙ + 2M))^{1/2}` (`ac_A_2_printed_lambda`). Counterexample with
   the book's `δ = 0.9`, `Yₙ = 200`, `M = 100` and `X = 1`, `Q + b = 100`: the printed `I` lies in
   `(0, 100)` and violates the first-order condition (`ac_eq_26_A_2_printed_false`).
2. **Appendix A, p. 1117, the borrower's first-order condition.** The book prints
   `−(1 − δ)u'(Q + b − I) + δλ'(I)X ≥ 0, = 0 if I > 0`; the inequality must be `≤ 0`, as in
   (26.2.6). With `X < 0` the optimum is `I = 0` (`ac_X_neg`, as the book itself says on p. 1118),
   and there the left side is negative, so the printed condition fails
   (`ac_A_foc_printed_false`). The correct condition characterises incentive compatibility exactly
   (`ac_first_order_approach`).
3. **Appendix A, p. 1117, `α₁ = α₂ = −0.5`.** With equal parameters the two exponential densities
   coincide, so `g_I = λ'(g₀ − g₁) = 0` and `Σ Y(g₀ − g₁) = 0`: (26.2.4) fails and investment does
   not affect the output distribution, removing the moral hazard (`ac_A_alpha_equal`). The
   parameters must differ; with `α₀ < α₁` the likelihood ratio is strictly increasing, as the model
   requires (`ac_A_alpha_mlrp`). (The indices `α₁, α₂` also do not match the densities `g₀, g₁`.)
   Also, the example's `λ(I) = (I/(Yₙ + 2M))^{1/2}` exceeds 1 for `I > Yₙ + 2M`, outside the
   model's `0 ≤ λ ≤ 1` (p. 1085); this is harmless when investment stays below `Yₙ + 2M`.
4. **(26.2.19)–(26.2.20), p. 1093.** The right sides write `u(Q + b − I)` without the weight
   `1 − δ` used in (26.2.5) and (26.2.15a). With the weight, every admissible action with loan `b`
   gives the borrower at least `U(Q + b)`, so a contract value `V = TV` satisfies
   `V(Q) ≥ U(Q + b)` (`eq_26_2_20`). As printed, the maximum is strictly larger than `U(Q + b)`
   whenever `u > 0`, so the identity `≡ U(Q + b)` is false (`ac_eq_26_2_20_printed_false`; the
   instance `am_toyEnv` has `u > 0`, `ac_toy_u_pos`). (26.2.20) also writes `U(Yᵢ)g(Y', I)` with
   mismatched indices (notational).
5. **(26.3.23), p. 1103.** The denominator `u_S(0) − u_S(t_t^N)` should read `u_S(0) − u_S(t_L^N)`
   (`tg_betac`, `eq_26_3_23`). Notational.
6. **p. 1105, after (26.3.29).** "Because `u_L(t)` is maximized at `t_L`" should be "at `t_L^N`"
   (`eq_26_3_29`). Notational.
7. **p. 1107, after (26.3.33).** "where the second inequality invokes (26.3.32)" should be "second
   equality" (`rgn_regionII_slope`). Cosmetic. Similarly Proposition 2 (p. 1104) reverts "to
   `(t_L, 0)`", meaning `(t_L^N, 0)` (`tg_grim`).

## Imprecise claims, sharpened

8. **p. 1087, uniqueness of the optimal investment.** The book: "This condition uniquely determines
   the investment level `I`, since the left side is decreasing in `I`", under `λ'' ≤ 0`. With
   `λ'' ≤ 0` the left side is only nonincreasing, and flat stretches of `λ'` give a continuum of
   optima. Proved: uniqueness when `λ` is strictly concave (`am_PV_unique`); the first-order
   condition is sufficient when `λ` is concave (`am_PV_foc_sufficient`). Counterexample:
   `λ = am_lamC` (`I/4` on `[0, 1]`, `1/2 − 1/(4I)` after) is continuously differentiable with
   `λ' > 0` nonincreasing on `I > 0` and `0 ≤ λ ≤ 1/2`; when `δ Σ Y(g₀ − g₁) = 4` every `I ∈ [0, 1]`
   is optimal (`am_PV_not_unique`). (`am_lamC` has `λ'' ≤ 0` except at `I = 1`, where `λ''` jumps;
   a smoothing of the corner gives a twice-differentiable example with the same flat stretch.)
9. **Region II, pp. 1106–1108.** The book treats every `v_L > v**_L` as region II with
   `0 < t_L < t^N`. The frontier ends at `v_max = v**_L + u_L(t^N) − u_L(0)`: no sustainable policy
   gives `L` more (`gr_vL_le_vmax`). On `(v**_L, v_max]` the optimal period-0 tariff solves
   `u_L(t*) = u_L(0) + v_L − v**_L`, so `t* < t^N` for `v_L < v_max` and `t* = t^N` at `v_max`, and
   `P(v_L) = u_S(t*) + βv^N_S < W − v_L` (`gr_P_regionII`). In (26.3.35) the continuation value `y`
   is not determined (it cancels: `eq_26_3_35`), which is the multiplicity of §26.3.10.
10. **p. 1105, concavity of `P`.** The book: "The constraint set is convex and the objective is
    concave, so `P(v_L)` is concave." The objective `u_S(t_L) − e_S + βP(y)` is not concave in
    `t_L` for the Bond–Park `u_S`, which is convex for `t_L > 1/2` (`gr_uS_not_concave`). `P` is
    nevertheless concave on its domain (`gr_P_concave`): `P(v) = βW − v + g(c(v))` with `c` affine
    and `g(c) = max {u_W(t) : u_L(t) ≥ c}` concave because `u_L` and `u_W` are concave
    (`gr_g_concave`, `gr_P_eq`).
11. **(26.2.6), p. 1086.** The condition holds at an optimum with positive consumption
    (`I < Q`), which the book's `u'(0) = +∞` guarantees; `eq_26_2_6` assumes `I < Q` and the
    existence of the derivatives.
12. **The first-order approach (p. 1091, footnote 3).** The book assumes (26.2.16) and an interior
    optimum "to justify using the first-order condition". (26.2.16) concerns the lender's
    repayments (`eq_26_2_16`); the validity of the first-order approach for the borrower's choice
    (26.2.15e) does not need it: with `u` and `λ` concave it holds outright
    (`ac_first_order_approach`) — for `X = Σ w(g₀ − g₁) ≥ 0` the objective is concave, and for
    `X < 0` only `I = 0` satisfies the condition and it is the optimum (`ac_X_neg`).

## Departures

13. **The contract's state space and continuation values.** States are `Q ≥ 0` and repayments
    satisfy `d(Y') ≤ Y'`, so the next state `Y' − d(Y')` is nonnegative. Following Atkeson's
    formulation on p. 1092, the contract chooses continuation values `w(Y')` with
    `U(Y') ≤ w(Y') ≤ V(Y' − d(Y'))` and imposes (26.2.15e) with them (`ac_Feas`); this makes the
    operator monotone (`ac_T_mono`). The optimal value `V*` is constructed as the largest fixed
    point by Knaster–Tarski (`ac_gfp`, `ac_contract`), not by a contraction. The book's assertion
    that `V*` is the value of the best history-dependent contract (the APS factorisation it cites
    from Atkeson 1988, 1991) is not formalised.
14. **The autarky value function** is constructed: a `δ`-contraction on the vector of values at the
    output levels (`am_Phi_contracting`), followed by one maximisation (`am_U`, `eq_26_2_5`).
    `U ≤ W` is proved (`am_U_le_W`). The full-insurance value is the one with investment chosen too,
    `W(Q) = u((1 − δ)Q + max_I PV(I))`; by separation (26.2.8) it is the book's (26.2.11)
    (`am_W_bellman`, `eq_26_2_13`).
15. **The repeated tariff game** uses Miao's framework (`Miao.DynamicGames.rg_IsSPE`): payoffs are
    discounted averages `(1 − β)Σβᵗrᵢ` (the book's values (26.3.14) divided by `1 − β`), and
    transfers are bounded by an arbitrary `Ē` (Proposition 2 requires `Ē ≥ e_max`): the one-shot
    deviation principle needs bounded stage payoffs. Tariffs range over `[0, 1 − γ_S]`.
16. **The gradualism problem** (§26.3.8) is formulated as a sequence problem: `P(v)` is the largest
    value of `S` over policies with bounded transfers that satisfy both participation constraints
    at every date against Nash reversion (`gr_Sust`, `gr_P`). The functional equation
    (26.3.26)–(26.3.27) is then proved (`eq_26_3_26`). The first-order conditions (26.3.28) are
    taken as given numbers, as in the book, and their consequences proved (`Regions`). All results
    from §26.3.8 on assume `v*_L ≤ v**_L` (the book's `β > β_c`).
17. **Abstract primitives.** §26.3.5–§26.3.10 are proved for any `TGEnv` (the book uses only the
    properties listed there); the Bond–Park economy is an instance (`tg_bpEnv`) and so is the
    economy of Exercise 26.1 (`ex_env`). Likewise §26.2 is proved for any `AtkEnv`, with the
    instance `am_toyEnv`.
