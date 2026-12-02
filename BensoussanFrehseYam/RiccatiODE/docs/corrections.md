# Corrections and departures: RiccatiODE (tool project)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013). This project is a tool project beyond
the text (proposal §2 and decision 4): it proves, at level (a), the continuous-time matrix
Riccati theory that the linear–quadratic Chapters 6, 8 and 9 use without proof. Lean names are
relative to `BFY.RiccatiODE`. Every book item touched is located in the
[source map](source-map.md).

## Departures

1. **Deterministic setting.** The book's LQ models carry a constant diffusion `σ`; the Riccati
   equation for `P` does not depend on it, and the companion equation for `s` ((6.14), (8.73))
   picks up the term `tr(aP)`. This project is deterministic (`σ = 0`): the verification theorem
   (`ric_verification`) is the completion-of-squares identity along `ẏ = A y + B v + c(t)`, and
   `ric_companion_s_exists` solves `-ds/dt = g(t)` for any continuous `g`, which covers a known
   `tr(aP(t))` term. The stochastic verification is a chapter item (level (b), or (a) for
   `n = 1` through the Monetarism SDE theory).
2. **Matrices through their entries.** Solutions are maps `P : ℝ → Matrix ι ι ℝ` with
   derivatives stated for the entry vector `ric_vec P : ι × ι → ℝ` (sup norm), within `[s, T]`
   at every point of `[s, T]` (`ric_IsSol`), as in the finite-state tool project. The general
   field `-(P A₁ + A₂ᵀ P - P N P + Q)` covers the symmetric equations (6.9), (6.29), (6.36),
   (8.71) (`A₁ = A₂`, `N = B R⁻¹ Bᵀ`) and the nonsymmetric (6.21) (`A₁ = A + Ā`, `A₂ = A`).
   Coefficients are constant, as in the book.
3. **The cost of means for a finite population.** The split of the mean-tracking cost into the
   cost of the deviations and the cost of the mean (§6.3) and the mean dynamics (6.7) are proved
   for a finite population with weights summing to one (`ric_mean_cost_split`,
   `ric_mean_dynamics`); the book's version integrates against a density.
4. **Positive means positive semidefinite** (p. 46, after (6.9): "this Riccati equation has a
   unique positive symmetric solution"). The book states no hypotheses. Proved: for
   `Q + Q̄ ⪰ 0`, `Q_T + Q̄_T ⪰ 0` and `R ≻ 0` there is a unique solution on `[0, T]`, symmetric
   and positive *semidefinite*, bounded by `ric_bound` (`ric_exists_unique`, `ric_eq_6_9`,
   `ric_eq_8_71`). It need not be definite: with `Q = Q_T = 0`, `P ≡ 0`
   (`ric_zero_solution`). Without the sign conditions the claim is false: with `A = 0`,
   `B = R = 1`, `Q = 0` and `Q_T = -1` there is no solution on `[0, T]` for `T ≥ 1`
   (`ric_indefinite_blowup`, `ric_scalar_no_solution`); the solution `1/(T - 1 - t)` exists near
   `T` and is unbounded as `t ↓ T - 1` (`ric_scalar_blowup_local`,
   `ric_scalar_blowup_unbounded`).
5. **(6.17) and (6.21) are not equivalent** (p. 48: "the existence of a solution of (6.17) is
   equivalent to finding a solution of (6.21)"). Only one direction holds: a solution of (6.21) on
   `[0, T]` gives a solution of the forward–backward system (6.17) for every initial mean, with
   `Ȳ = ΣX̄` (`ric_reduction`, `ric_reduction_exists`). The converse is false: for the convex
   scalar data `A = Ā = 0`, `B = R = 1`, `Q = Q̄ = 0`, `S = 0`, `Q_T = 0`, `Q̄_T = 1`, `S_T = 2`,
   (6.21) has a solution on `[0, T]` iff `T < 1` (`ric_eq_6_21_iff`), yet at `T = 2` the system
   (6.17) has the solution `X̄(t) = (1 - t)x̄₀`, `Ȳ ≡ x̄₀` for every `x̄₀`
   (`ric_eq_6_17_solvable`). (Solvability of (6.17) from every initial time is what corresponds
   to (6.21).)
6. **The sign in (6.32)** (p. 50, drift of `Y` and `Y(T)`): `-(Q̄S - SᵀQ̄(I - S))EX` should be
   `-(Q̄S + SᵀQ̄(I - S))EX` (and likewise with subscripts `T`). With the corrected sign,
   expectations give the coefficient `Q + (I - S)ᵀQ̄(I - S)` of (6.34)–(6.36)
   (`ric_eq_6_32_coeff`); with the printed one they do not (`ric_eq_6_32_printed`: `Q = 0`,
   `Q̄ = 1`, `S = 2` give `-3` instead of `1`). (Also recorded in the survey of Ch. 6.)
7. **"(6.34) always has a solution, provided (6.35)"** (p. 50) needs `R ≻ 0` as well (implicit
   in the book's use of `R⁻¹`). Proved under (6.35) and `R ≻ 0` (`ric_eq_6_36`,
   `ric_mftc_mean_system_exists`), together with the optimality of `-R⁻¹BᵀΣ z` for the LQ
   problem of the means (`ric_mean_problem`). "The mean field type control problem has
   solutions more generally than the mean field game problem" (p. 51) is witnessed by the data of
   item 5: (6.35) holds and (6.36) has the solution `1/(1 + T - t)` for every `T`
   (`ric_eq_6_36_instance`), while (6.21) fails for `T ≥ 1`.
8. **Global existence by an explicit a priori bound.** The proof of `ric_global_exists` is the
   standard one but made explicit: every entry of `P(t)` is bounded by
   `#ι²(T‖Q‖ + ‖Q_T‖)e^{2#ι‖A‖T}` (`ric_apriori`), from `P(t) ⪰ 0` (the optimal closed loop
   has nonnegative cost) and `xᵀP(t)x ≤ 2 ·` the cost of the zero control.

No numerical slips in the Riccati items were found beyond item 6. The text layer drops the prime
in (8.71) (`P′ + PA + …`); the page image has it.
