# Corrections and departures: Heer and Maußner Chapter 1

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods
and Applications*, 3rd edition (Springer, 2024), Chapter 1, Basic Models, printed pp. 3–78. Lean
names are relative to `HM.BasicModels`. Every book item is located in the
[source map](source-map.md).

## Printed errors

1. **Antony–Maußner savings rate, p. 23.** Printed: `s = [∑_{j≥1}(1 − b)(1 − δ)δ^{j−1}βʲ]^{1/ε}`.
   With the stated transition `K′ = [(1 − δ)K^{1−ε} + δI^{1−ε}]^{1/(1−ε)}` the value function is
   affine in `K^{1−ε}`, and the first-order and envelope conditions give
   `s^ε = (1 − b)βδ/(1 − β(1 − δ)) = ∑_{j≥1}(1 − b)δ(1 − δ)^{j−1}βʲ`: `δ` and `1 − δ` are swapped
   (`am_bellman`, `am_series`). The two sums agree only for `δ = 1/2`; at `β = 1/2`, `δ = 1/4`,
   `b = 1/2` the printed sum is `3/14` and the correct one `1/10` (`am_printed_false`).

2. **Problem 1.4, p. 76.** Printed: `1 − s = [βa + β²(1 − a)δ^{1−η}]^{1/η}`. The solution is
   `s = [βa + β²(1 − a)δ^{1−η}]^{1/η}`, as in the main text on p. 23 (`problem_1_4`,
   `br_bellman`). At `η = 2`, `β = 1/6`, `a = δ = 1/2` the bracket is `1/9`; the printed formula
   gives `s = 2/3`, whose square is not `1/9` (`problem_1_4_printed_false`).

3. **(1.54), p. 45.** Printed: `w_t = F₁(K_t, A_tL_t)`, `r_t = F₂(K_t, A_tL_t)`. The wage is the
   marginal product of (effective) labour and the rental rate that of capital: `w_t = F₂`,
   `r_t = F₁` (consistent with (1.53) and (1.58); used in `eq_1_58`). For
   `F = K^{1/2}N^{1/2}` at `(1, 4)`, `F₁ = 1 ≠ 1/4 = F₂`, so the printed `r = F₂` contradicts
   (1.53) (`eq_1_54_printed_false`).

4. **(1.57b), p. 46.** Printed: `u₂(C_t, 1 − L_t) = Λ_tw_t`. The household sells `A_tL_t`
   efficiency units at `w_t` (budget (1.55)), so the derivative of the Lagrangian is
   `−u₂ + Λ_tw_tA_t` and the condition is `u₂ = Λ_tw_tA_t` (`eq_1_57b`); only this gives (1.58a)
   `u₂/u₁ = A_tF₂` (`eq_1_58`). The printed condition gives `u₂/u₁ = w_t`, which differs from
   (1.58a) whenever `A_t ≠ 1` (`eq_1_57b_printed_false`).

5. **Stationary resource constraint, p. 39.** Printed: `0 = F(k, L) − (1 − δ − a)k − c`. The
   steady state of (1.44), `ak = F(k, L) + (1 − δ)k − c`, is `0 = F(k, L) + (1 − δ − a)k − c`
   (`gr_steady_resource`). The printed equation holds at a steady state only if
   `(1 − δ − a)k = 0`; with Table 1.1's `a = 1.003`, `δ = 0.014` and `k > 0` it fails
   (`gr_steady_resource_printed_false`).

6. **The detrended problem, p. 39.** Printed objective: `∑β̃ˢc^{1−η}_{t+s}v(1 − L_{t+s})`. Along
   `C_s = A_sc_s` one has `βˢu(C_s, ·) = A₀^{1−η}β̃ˢc_s^{1−η}v/(1 − η)` (`gr_detrended`); the
   factor `1/(1 − η)` cannot be dropped, since for `η > 1` it is negative and dropping it turns
   the maximisation into a minimisation. With `η = 2`, `v = 1` the printed objective ranks
   `c = 1` above `c = 2`, utility the reverse (`gr_detrended_printed_false`).

7. **Appendix A.2, technology, p. 71.** The book infers from "`f(X₀c^{t+1})/f(X₀c^t)` is constant
   for arbitrary `X₀`" (one fixed `c = a/(bg_K)`) that the elasticity of `f` is constant, hence
   `f(X) = ZX^{1−α}`. The inference is invalid: for any `c > 0`, `c ≠ 1`,
   `f(X) = X^κ(2 + sin(2π ln X/ln c))` has `f(cX) = c^κf(X)` for every `X > 0`, yet its elasticity
   is `κ + π/ln c` at `X = 1` and `κ` at `X = c^{1/4}` (`a2_printed_false`). The condition only
   makes the elasticity log-periodic with period `ln c`. Corrected statement: if the ratio
   `f(cX)/f(X)` is independent of `X` for **every** `c > 0`, then differentiating at `c = 1` gives
   the constant elasticity `f′(1)/f(1)` (`a2_elasticity_of_cauchy`), and a constant elasticity
   gives a power function (`a2_power_of_elasticity`).

8. **(1.66) and the AR(1), p. 52.** With `ln Z_{t+1} − ln Z_t = a + ε_t`, the policy
   `K_{t+1} = αβZ_tK_t^α` gives `ln K_{t+1} − ln K_t = a + α(ln K_t − ln K_{t−1}) + ε_{t−1}`; the
   book prints `ε_t`. The two coincide only if `ε_t = ε_{t−1}` (`eq_1_66`). (The process is
   still an AR(1) in `x_t` with a white-noise error, so the econometric point stands.)

9. **(1.23b), p. 24.** "If the coefficients of the variable `K_t` also sum to zero. This
   condition provides the solution for `c₂`": the condition is `c₂(A − c₂ − 1/(βA)) = 0`, with
   the two roots `c₂ = 0` (consumption at the bliss level `u₁/u₂`) and `c₂ = A − 1/(βA)`; the
   book reports only the second (`eq_1_23`, `lq_steady`, `lq_converges`).

10. **Footnote 22, p. 42.** The differential of `wu₁ = −u₂` is printed as
    `u₁dw + u₁₁dC + u₁₂dL = −u₂₁dC − u₂₂dL`; the factor `w` on `u₁₁dC + u₁₂dL` is missing. The
    slip is harmless because that bracket is `du₁ = 0` (`eq_1_48` proves both versions equivalent
    and the formula (1.48)).

11. **Cross-references and notation.** "Problem 1.1.3" (p. 22) and "Problem 1.1.5" (p. 29) mean
    Problems 1.3 and 1.5; "in Section 1.3.5, where we constructed the distribution of the capital
    stock" (p. 53) means §1.4.3; "Using equation (1.64h), the first-order condition of the firm"
    (p. 61) means (1.64c)–(1.64d) (`bm_labour_demand`); "solve the third equation (1.65b) for
    `L`" (p. 51) means (1.65c) (`eq_1_65_unique`); (1.49c) writes hours as `N`.

12. **Finiteness of (1.8), p. 11.** "This will hold if the growth factor of the one-period utility
    `g_u = u(C_{t+s+1})/u(C_{t+s})` is smaller than `1/β`" requires nonnegative one-period
    utilities (for `u = ln` or CRRA with `η > 1`, `u` changes sign and the ratio says nothing);
    proved for `u ≥ 0` with a uniform bound `g`, `βg < 1` (`eq_1_8_summable`).

## Departures

* **Theorem 1.2.1** is proved in the "if" direction (KKT conditions with concavity are
  sufficient, no Slater condition needed; `theorem_1_2_1_if`, `theorem_1_2_1_if_components`). The
  "only if" direction (necessity under the Slater condition) is the KKT theorem with Slater,
  deferred by the programme (proposal decision 5). The finite-horizon Ramsey problem uses
  concavity sufficiency (`eq_1_6_sufficient`), and Problem 1.1's assumptions are verified
  (`problem_1_1_concave`, `problem_1_1_slater`).
* **(1.10)** is used with `f(K̄) ≤ K̄` in addition to `f(K) < K` for `K > K̄`; this follows from
  (1.10) by continuity (`ih_capital_bounded`).
* **Dynamic programming, properties 1)–3)** are taken from SLP Exercise 5.1 in
  `RecursiveMethods/DeterministicApplications` on the state space `[0, K̄]` with bounded
  continuous functions (`ih_bellman_properties`): existence, uniqueness, strict monotonicity and
  strict concavity of `v`, a continuous policy, and convergence of value function iteration from
  any start (in particular `v₀ = 0`). Differentiability of `v` at interior points is SLP's
  `ex_5_1d` (not restated); monotonicity of `h` is not restated.
* **Transversality.** Necessity of (1.14) and the equivalence "Euler path optimal iff (1.14)" come
  from `Extensions/EulerTransversality`, whose growth model has `u` concave on `[0, ∞)` (so it
  does not cover `u = ln`; for log utility and Cobb–Douglas technology the saddle-path
  classification `eq_1_20_saddle` comes from AKMM). The stochastic transversality condition (1.28)
  and Kamihigashi's (2005) necessity result are cited and not formalised.
* **The saddle path.** The arrows, Figure 1.3's lemma, `f′(K̄) < 1` and the divergence of the
  transversality expression along paths converging to `K̄` are proved in general
  (`sp_consumption_arrows`, `fig_1_3`, `sp_deriv_lt_one_at_Kbar`, `sp_tvc_violated`,
  `sp_not_optimal`). The "straightforward but somewhat tedious" claims that paths heading for
  `C = f(K)` or starting in `A₄` become infeasible in finite time are proved only for the log and
  Cobb–Douglas case (`eq_1_20_saddle`).
* **Expectations** are over finitely many states (a row of a Markov transition matrix);
  the density case on p. 29 is the same computation with an integral and is not restated.
* **The distribution of capital (p. 31)**: "the mean of the distribution `E(K_t)` is in general
  not equal to `K*`" is formalised for `ln K`: a stationary mean of `ln K` is
  `(ln αβ + E ln Z)/(1 − α)`, strictly below `ln K*` for a nondegenerate `Z` with mean one
  (`sto_mean_log_capital`, `sto_mean_log_capital_lt`). Existence of the stationary distribution
  and the histogram (Figure 1.5) are not formalised.
* **Antony–Maußner**: the book does not restate the utility function; we use the isoelastic
  `C^{1−ε}/(1 − ε)` (as in Benhabib–Rustichini with `η = ε`); the additive constant `−1/(1 − ε)`
  only shifts `D`.
* **Hercowitz–Sampson**: the solution is verified on the Bellman equation (`hs_bellman`) and on
  the Euler equation of Problem 1.3 (`problem_1_3_1`, `problem_1_3_4`).
* **Frisch elasticity of (1.49a)** requires `θ > 0`: at `θ = 0` the Hessian is singular and
  (1.48) is undefined, although (1.50a) evaluates to `(1 − L)/L`.
* **Concavity of (1.49a)**: we prove that `u₁₁ < 0` and `u₁₁u₂₂ − u₁₂² > 0` hold iff
  `η > θ/(1 + θ)` (`eq_1_49a_concave`); that these imply strict concavity is the cited Hessian
  criterion (Takayama).
* **Cited results not formalised**: Boppart and Krusell's necessity theorem behind (1.41) (we
  prove sufficiency, `eq_1_41_if`); Swanson's "IES = 1/R iff `λ = (L̄ − L)/C`" (we prove
  `λ = (1 − L)/C` for (1.49a) and (1.49b), `pw_frisch_swanson`).
* **Appendix A.2, preferences** follows AKMM's Appendix 12.A (`eq_A_2_7`, `eq_1_39_only_if`):
  the Euler-ratio condition is required for every growth factor (the book's "for arbitrary
  `a`"), and the leisure dependence is removed within the class
  `v₁(ℓ)C^{1−η(ℓ)}/(1 − η(ℓ)) + v₂(ℓ)`, using the homogeneity of the marginal rate of
  substitution rather than the book's Young's-theorem step.
