# Corrections and departures: Ljungqvist and Sargent, Chapter 12

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 12, pp. 471–501. Lean names are relative to `LS.RecursiveEquilibriumII`. Every
book item is located in the [source map](source-map.md).

Items are in page order; each is marked as a printed error or as an imprecise claim or
departure.

1. **p. 473, "`A_t(sᵗ)` is a stochastic process of Harrod-neutral technology shocks".**
   *(Printed error, terminology.)* A shock multiplying the whole production function,
   `A F(k, n)`, is Hicks-neutral (it leaves `F_k/F_n` unchanged, `tech_hicks_mrts`).
   Harrod-neutral (labour-augmenting) technology is `F(k, An)`. The two coincide for
   Cobb–Douglas (`tech_cobb_douglas_harrod`), but not in general: for `F(k, n) = k + n` there is
   no `B` with `2F(k, n) = F(k, Bn)` (`tech_hicks_not_harrod`).

2. **p. 474, (12.3.1), and §12.4.4, "the allocation in the competitive equilibrium with time 0
   trading is the same as the allocation that solves the planning problem".**
   *(Imprecise claim or departure.)* The text argues by first-order conditions, and so do we:
   (12.3.1) are the stationarity conditions of the Lagrangian (`eq_12_3_1a`–`eq_12_3_1c`); the
   Arrow–Debreu conditions imply them when every history has positive probability and
   `β, η ≠ 0` (`ad_implies_planner`), and prices read off a planner allocation satisfy every
   Arrow–Debreu condition (`ad_of_planner`). Sufficiency of the planner's first-order
   conditions (concavity plus a transversality condition) and existence of a solution are not
   claimed by the text and are not formalised.

3. **pp. 480–481, (12.4.16), "the final, fifth equality acknowledges … that each term in curly
   brackets is zero".** *(Imprecise claim or departure.)* Truncating the double sum at a horizon
   `T` and telescoping leaves the value of the capital carried past the horizon,
   `Σ_{sᵀ|sᵗ} q_T⁰(sᵀ) k_{T+1}(sᵀ)` (`eq_12_4_12`, `wealth_telescope`). The fifth equality
   needs this to vanish as `T → ∞`, a transversality condition the book leaves implicit. We
   state it as a hypothesis and prove (12.4.16) for the ordered series over dates
   (`eq_12_4_16`), the household's budget with equality at the root (`wealth_budget_root`), the
   type II firm's zero profit (`wealth_typeII_zero_profit`), and the identity for Chapter 8's
   unconditional subtree sum when the net claims are summable (`wealth_eq_tail`). A concrete
   economy (deterministic, `F = ak + bn`, `a > δ`) satisfies every hypothesis
   (`wealth_instance`).

4. **p. 485, §12.5.4, "We leave it to the reader … to show the equivalence of allocations".**
   *(Imprecise claim or departure.)* Proved at the level at which §12.4 is argued: the price
   guesses (12.5.9) satisfy the household's conditions (12.5.3) and the firms' zero-profit
   conditions (12.5.6), (12.5.8) (`eq_12_5_9_household`, `eq_12_5_9_firmI`,
   `eq_12_5_9_firmII`), and the market portfolio `ã_{t+1} = [r̃_{t+1} + 1 − δ]k_{t+1} = Υ_{t+1}`
   satisfies every budget (12.5.1) with equality (`eq_12_5_1`, `seq_portfolio_eq_wealth`) from
   `ã₀ = p_{k0}k₀`, which uses the normalisation `q₀⁰ = 1` (`seq_initial_wealth`).

5. **p. 495, Definition item b, and (12.9.6a, b).** *(Printed error.)* The prices are printed
   as `r(X) = AF_k(…)`, `w(X) = AF_n(…)`, omitting the current event `s`. The type I firm's
   zero-profit conditions (12.8.9) and the planner's (12.7.5a), (12.8.9) use `AsF_k`, `AsF_n`.
   Corrected in `RecEconomy.IsRCE` and `theorem_12_9_2`; when `s ≠ 1` the printed prices violate
   (12.8.9) (`rce_printed_12_9_6ab_false`). Also a typo: `σⁿ(a, x)` for `σⁿ(a, X)`.

6. **p. 495, (12.9.6c).** *(Printed error.)* The Arrow price is printed as
   `Q(X'|X) = βΠ(X'|X)[U_c(X')/U_c(X)][A's'F_K(X') + (1 − δ)]`. The bracketed gross return
   should not be there: the household's condition (12.8.6b) and its sequential counterpart
   (12.5.3b) give `Q(X'|X) = βΠ(X'|X)U_c(X')/U_c(X)`, and only then does (12.7.5b) give the
   type II firm's zero-profit condition (12.8.11). With the printed factor, in a deterministic
   steady state with `βR = 1` and `β ≠ 1`, `Σ Q[r' + 1 − δ] = R ≠ 1`
   (`rce_printed_12_9_6c_false`). The corrected price is used in `theorem_12_9_2`. (Checked on
   the page image of p. 495.)

7. **p. 496, §12.9.2, "We leave the details to an exercise".** *(Imprecise claim or
   departure.)* No such exercise is printed. The verification is `theorem_12_9_2`. Item a (the
   household's Bellman equation (12.8.2)) is checked, as the text says, through the household's
   first-order conditions (12.8.6) and its budget (12.8.3) holding with equality at the
   equilibrium wealth `a = [r(X) + 1 − δ]K` of (12.9.1b), together with asset-market clearing
   (12.9.1a); the household's Bellman equation off the equilibrium wealth is not formalised.
   The definition is stated on a set of states `D` (e.g. `K, A > 0`). Its hypotheses are
   satisfiable: a closed-form Brock–Mirman economy with labour is an instance (`bm_planner`,
   `bm_isRCE`).

8. **p. 497, (12.A.4)–(12.A.5).** *(Printed error.)* With `k̄_t ≡ −R⁻¹b_t`, substituting
   `b_t = −Rk̄_t` into (2.12.9) and (2.12.20) gives `c̄_t = (1 − β)[U_y(I − βA₂₂)⁻¹z_t + Rk̄_t]`
   and `k̄_{t+1} = k̄_t − R⁻¹U_y(I − βA₂₂)⁻¹(A₂₂ − I)z_t` (`eq_12_A_4`, `eq_12_A_5`). The
   printed (12.A.4) has `−Rk̄_t`, and the printed (12.A.5) has the factor `+R`, which is wrong
   under either sign convention. The corrected consumption rule and the budget imply the
   corrected law of motion (`pi_law_of_motion`); the printed pair violates the budget (12.A.2)
   (`pi_printed_12_A_45_false`, with `A₂₂ = 0`, `U_y = 1`, `k̄ = 0`, `z = 1`).

9. **p. 500, §12.A.3, "remember that `b_t ≡ Rk_t`".** *(Printed error.)* The sign is missing:
   §12.A.1 defines `k̄_t = −R⁻¹b_t`, and only `b_t = −Rk_t` turns the decentralised budget
   `c_t + k_{t+1} = Rk_t + y_t` into (12.A.2) (`eq_12_A_2`, `eq_12_A_17`). With `b_t = Rk_t`
   the plan `c = 1, k_t = 0, y = 0, k_{t+1} = −1` satisfies the decentralised budget but not
   (12.A.2) (`pi_printed_b_sign_false`).

10. **p. 500, (12.A.16), `r_t⁰(zᵗ) = α`.** *(Imprecise claim or departure.)* With the rental
    rate "scaled analogously to (12.A.9)", the firm's profit is `(p⁰α − r⁰)k`, so zero profit
    is `r_t⁰ = αp_t⁰` (`eq_12_A_16`); `r⁰ = α` is the rental rate in units of time-`t` output,
    `r⁰/p⁰`. As a scaled price `r⁰ = α` is right only when `p⁰ = 1`
    (`eq_12_A_16_printed_false`). With `r⁰ = αp⁰` the consumer's budget and capital
    first-order condition hold at the planner's allocation (`eq_12_A_17`, `pi_capital_foc`).

11. **p. 498, (12.A.8), "`p⁰_t = S_p[k̄_t, z_t]`".** *(Imprecise claim or departure.)*
    `p⁰_t = γ − c̄_t` is affine, not linear, in `[k̄_t, z_t]`, unless `z_t` contains a constant
    component (`eq_12_A_8`).
