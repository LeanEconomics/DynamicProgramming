# Corrections and departures: Ljungqvist and Sargent, Chapter 27

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 27, pp. 1123–1170. Lean names are in the namespace `LS.FiscalMonetaryInflation`.

## Printed errors

1. **(27.5.14b), p. 1151, the sign of `θ_t`.** The book prints the `ℓ_t` condition as
   `u_ℓ + Φ{u_cℓ c_t + u_ℓ − u_ℓℓ[1 − ℓ_t − (1 − ν)H]} = −θ_t`. The `ℓ`-derivative of the
   Ramsey Lagrangian (with `+θ_t[1 − ℓ_t − H − c_t − g_t]`) is
   `u_ℓ + Φ{…} − θ_t` (`fr_J_deriv_l`), so the condition is `… = +θ_t` (`eq_27_5_14b`). At the
   critical point `u_ℓ = 1`, `Φ = 0`, `θ = 1` the printed equation fails
   (`fr_eq_27_5_14b_printed_false`). With the book's signs the printed equation forces `θ_t < 0`,
   contradicting the book's own claim that `θ_t > 0` (`fr_printed_14b_theta_neg`). The book's next
   display (after substituting (27.5.15)) already uses the correct sign. With the correct sign,
   `θ_t ≥ u_ℓ(t) > 0` is derived rather than asserted (`fr_theta_pos`).
2. **Footnote 11, p. 1139.** "will will determine neither" is a duplicated word.
3. **Exercise 27.5, p. 1167.** The body asks for conditions on the "income elasticity" of money
   demand, but consumption (income) is unaffected by the operation; the condition is on the
   interest elasticity named in the exercise's title. A bond sale raises `p_0` iff
   `f'(R_m)(R − R_m) > f(R_m)`, i.e. iff the elasticity of `f` with respect to `R_m` exceeds
   `R_m/(R − R_m) = 1/i` (`exercise_27_5`).

## Imprecise statements, with counterexamples

4. **(27.6.11), p. 1158, "the particular solution that yields a bounded sequence".** Boundedness
   of `c_t` does not single out (27.6.11). With constant money growth `x_t = β`, the sequence
   `c_t = c̄ exp(−γ^{−t})` solves `c_t = Kc_{t+1}^γ/x_{t+1}`, lies in `(0, c̄]` and differs from
   `c̄` (`ir_eq_27_6_11_bounded_not_unique`). The forward solution is the unique solution with
   `log c_t` bounded (`eq_27_6_11`, via `ir_forward_unique`); `irCons` satisfies the equation
   (`ir_cons_rec`).
5. **(27.6.16), p. 1162, "the Friedman rule is credible if and only if (27.6.16) holds".** The
   book assumes the best deviation raises output to `1`, which needs `η = β/c̄ ≤ x̄`, i.e.
   `x̄c̄ ≥ β`. The exact condition is `(1 − β)u(ηc̄/β) + βu(c) ≤ u(c̄)` for all `η ∈ [β, x̄]`
   (`cr_credible_iff`); it is (27.6.16) when `x̄c̄ ≥ β` (`eq_27_6_16`). In general (27.6.16) is
   sufficient (`cr_16_sufficient`) but not necessary: with `α = 1/3`, `γ = 1/2`, `β = 1/2`,
   `x̄ = 3/4` (so `c̄ = 1/4`, `c = 1/9`) the Friedman rule is credible while (27.6.16) fails,
   `7/9 > 3/4` (`cr_eq_27_6_16_not_necessary`).

## Departures and added hypotheses

6. **(27.2.17), p. 1127, money demand "increasing in both of its arguments".** The implicit
   function rule needs `G_m > 0` for the left side `G` of (27.2.16); this holds strictly when the
   household is not satiated (`H_{m/p} < 0`) and `R_m < R` (`st_Gm_pos`). Then `F_ρ > 0` strictly,
   but `F_c ≥ 0` only weakly (`eq_27_2_17_signs`). A derivative-free version is
   `eq_27_2_17_mono`, with an instance (`st_moneyDemand_instance`).
7. **§27.3.2, the highest root.** The comparative dynamics of the highest root are proved for
   seigniorage `s` continuous on `[a, 1]` with `s(1) = 0` and deficits `0 < D₁ < D₂`, using the
   intermediate value theorem (`doc_above_high_root`, `doc_high_root_anti`); the book reads them
   off Figure 27.2.1. The same hypotheses give the legal-restrictions doctrine
   (`doc_legal_restrictions`). The "perverse" lower root is shown on `s(R_m) = R_m(1 − R_m)`
   (`doc_lower_root_perverse`).
8. **§27.3.4, `p_0` "can go either way".** Proved by two explicit economies
   (`doc_uma_p0_ambiguous`): `s(R_m) = R_m(1 − R_m)`, `R = 5/4`, `g = τ`, `g + B_0 − τ_0 = 0`.
9. **§27.3.8, `M_0/p_0 → 0`.** Proved in the book's example (`g − τ = 0 = g + B_0 − τ_0`), where
   `M_0/p_0 = (R − R_m)f(R_m)/(R − 1)`, assuming `f` continuous at `R` (`doc_obomo_example`,
   `doc_obomo_limit`).
10. **§27.4.1, perfect pooling.** The after-sunspot outcome is modelled as state-contingent real
    endowments `(y/2 + δ, y/2, y/2 − δ)` and their mirror image (`sunEndow`). The pooled
    allocation with prices `1/3` is an Arrow–Debreu equilibrium for any concave increasing
    utility (`sun_pooling_optimal`, by Jensen's inequality); uniqueness (which needs strict
    concavity) is not formalised.
11. **§27.5, the Correia–Teles theorem.** It is proved at a critical point of the time-`t` Ramsey
    Lagrangian (as LS Chapter 16's Ramsey first-order conditions are, in `LSOptimalTaxation`):
    `theorem_27_5_friedman`. The necessity of the Lagrangian first-order conditions for the
    infinite-horizon Ramsey problem is assumed, as in the book; `Φ ≥ 0` is a hypothesis, as in the
    book. The book's case split `ν > 1`, `ν = 1`, `ν < 1` is formalised (`fr_case_nu_gt_one`,
    `fr_case_nu_eq_one`, `fr_case_nu_lt_one`), but the argument of the case `ν < 1` alone covers
    every `ν ≥ 0`. The positivity `1 − ℓ − (1 − ν)H = n + νH ≥ 0`, needed in that argument, comes
    from the time constraint (`fr_bracket_nonneg`). The homogeneous technology is taken in the
    book's form `cᵛh(m̂/c)` (27.5.3), for which Euler's identity (27.5.4) is proved directly
    (`eq_27_5_4`).
12. **(27.6.3), p. 1154.** A single household of the continuum has measure zero; the marginal
    product is proved as the derivative per unit mass for a labour type of positive mass `w`
    (`eq_27_6_3`).
13. **§27.6.4, the strategy spaces.** The book leaves `W̃` unspecified; the wage set is taken to
    be `[β/c̄, x̄/c]`, the scaled wages consistent with some perfect-foresight equilibrium
    (`crWset`), which makes the return bounded (`cr_bound`). The SPE definition (`crIsSPE`)
    combines the perfect-foresight requirement (1) with LS's Definition 6 from Chapter 24
    (`LS.CredibleGovernmentI.ls_IsSPE`).
14. **§27.6.4, comparative statics in `β` and `α`.** These are proved for the limiting condition
    `u(c̄) ≥ (1 − β)u(1)` as `x̄ → ∞`, as the book states them (`cr_limit_large_beta`,
    `cr_limit_small_alpha`).
15. **Exercise 27.2.** Household optimality in the equilibrium definition is stated through the
    first-order condition for money (`exBrockEq`); the stationary equilibrium is unique
    (`exercise_27_2_b_unique`), but the difference equation of (c) has a continuum of positive
    solutions above `g − τ`, each an equilibrium (`exercise_27_2_d_continuum`,
    `exercise_27_2_c_converse`).
16. **Exercise 27.3.** The exercise does not say how the labour tax and seigniorage enter the
    government budget in Ireland's timing. Formalised: the equilibrium Euler equation with a
    labour tax, `c_t = β(1 − τ_t)c_{t+1}^γ/x_{t+1}` (the two taxes act only through
    `(1 − τ_t)/x_{t+1}`; `exercise_27_3_euler`), the first best under the Friedman rule without
    taxes when `α = 0` (`exercise_27_3_first_best`), and, when purchases are paid with new money,
    the invariance of the allocation to the tax mix (`exercise_27_3_invariance`). A full
    Ramsey solution is not formalised (see the source map).
17. **Exercise 27.4(c).** The highest deficit that can be financed is the supremum
    `K' = (1 − α)(y − g)/(α − η(1 − α))`, approached as `R_m → 0` but not attained by any positive
    return on money (`exercise_27_4_c_sup`). Part (e) assumes the real value of money `1/p_t` is
    bounded, which selects the forward solution (`exercise_27_4_e`).
