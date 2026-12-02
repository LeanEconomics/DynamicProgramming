# Corrections and departures: NashMeanField (Chapter 9)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 9 (Nash Differential Games with
Mean Field Effect, pp. 89–97). Page numbers are the printed pages; every formula was checked on
the page images. Lean names are relative to `BFY.NashMeanField` unless qualified. Every book item
is located in the [source map](source-map.md).

## Printed errors and gaps

1. **(9.12), p. 92: the initial condition of the linearised equation.** The text prints
   `p^i_{v(.)}(x, 0) = m^i_0(x)` under the equation for `m̃ⁱ`. The law's initial value does not
   depend on `vⁱ`, so the linearised density starts at zero: `m̃ⁱ(x, 0) = 0`. Proved with the
   corrected condition: `nmf_IsLinFP`, `nmf_linFP_exists`, `eq_9_14`. Counterexample to the
   printed form (`nmf_eq_9_12_printed`): one player, one state, no jumps, running cost `1`; in the
   direction `ṽ = 0` the cost does not move (derivative `0`), but the solution `m̃ = 1` of (9.12)
   with `m̃(0) = m₀ = 1` makes the expression (9.11) equal to `T ≠ 0`.
2. **p. 92: "Hence v̂(.) is a Nash equilibrium for problems (9.9) and (9.10)" — first-order
   conditions only.** The Nash point of the Lagrangians is defined on p. 90 by the stationarity
   system (9.2) alone, and the argument of p. 92 derives only that a Nash point of the `Jⁱ`
   satisfies (9.2). Stationarity does not give a Nash equilibrium. Counterexamples: statically,
   `F(v) = −v²` satisfies (9.2) at `0`, which is a maximum (`nmf_foc_not_nashPt`); dynamically,
   in `nmf_ceModel` (one player, one state, running cost `−v²`) the stationary control `v̂ = 0`
   satisfies (9.2), the HJB equation (9.5) and the FP equation (9.6), but it is neither a Nash
   equilibrium of the game (9.17)–(9.18) (`nmf_foc_not_nash`) nor of the dual game (9.9)–(9.10)
   (`nmf_foc_not_dualNash`): the deviation `w = 1` lowers the cost from `0` to `−T`. Sufficient
   conditions proved: (9.2) plus convexity of each payoff in the own control gives a Nash point
   (`nmf_isNashPt_of_convex`); genuine Nash points (minimisers) in the HJB system give a Nash
   equilibrium of (9.17)–(9.18) (`eq_9_19`); and, in addition, convex potentials `Φⁱ`, `Ψⁱ` with
   gradients `f₀ⁱ`, `hⁱ` give a Nash equilibrium of the dual game (`nmf_dual_nash`, instance
   `nmf_exModel_dualNash`). The same gap affects the step "≥ ∫u¹(x, 0)m¹₀(x)dx" of (9.28), which
   uses optimality of `v̂¹` for player 1 against `v̂⁻¹`; in `eq_9_28` this optimality is a
   hypothesis.
3. **(9.28), p. 97: δ missing.** The three `f₀¹` terms have the argument
   `(M − 1)⁻¹ Σ_{l=2}^M x̂^{1,l}(t)`, a point of `ℝⁿ`, where the empirical measure
   `(M − 1)⁻¹ Σ_{l=2}^M δ_{x̂^{1,l}(t)}` is meant (as in the `h¹` terms and in (9.26)). The printed
   expression is ill-typed (`f₀¹(x, ·)` is defined on measures), so there is no counterexample;
   the Lean statements use the empirical aggregate of community 1 (`nmf_commJ`, `na_agg`).
4. **p. 97: the `O(1/√M)` rate is asserted without derivation.** The argument of p. 96 gives
   almost sure weak* convergence of the empirical measures and, by Lebesgue's theorem, only
   convergence. Proved: for aggregate interactions `φ(∫K dμ)` (as in Chapter 5), in discrete time,
   the replicated equilibrium is an ε-Nash equilibrium with `εᵢ = 6Bᵢ Γᵢ(1)/√(M − 1)`, uniform over
   deviations (`eq_9_28`), and `|E J^{i,j}(v̂) − E Jⁱ(v̂, āⁱ)| ≤ 3Bᵢ Γᵢ(1)/√(M − 1)`
   (`nmf_comm_value_rate`); instance `nmf_eq_9_28_example`. For a general bounded weak*-continuous
   coefficient the rate fails (`BFY.NashApproximation.na_ce_not_rate`, Chapter 5's counterexample:
   the error is of order `M^{-1/4}`), while convergence still holds
   (`BFY.NashApproximation.eq_5_26`, `na_fN_tendsto`).
5. **p. 96, first display: `Jⁱ(v̂(.))` for `Jⁱ(v̂(.), mⁱ(.))`.** The difference is written with
   `f₀ⁱ(x̂ⁱ(t), mⁱ(t))` and `hⁱ(x̂ⁱ(T), mⁱ(T))`, which are the terms of the payoff (9.18) for the
   flows `mⁱ`, not of the dual functional (9.16) (which has `Φⁱ`, `Ψⁱ`); the `fⁱ` terms are dropped
   because `x̂^{i,j}` and `x̂ⁱ` have the same law. A notational slip; the second display is the
   correct one. No theorem needed.

## Formalisation trap (not a printed error)

6. **`Gⁱ ≠ ∂Hⁱ/∂qⁱ` for a Nash point.** For one population the envelope property
   `D_qH = G` (3.8) holds because `v̂` minimises `L` in all controls. For a Nash point `v̂(x, q)`
   only player `i`'s own control is optimal for `Lⁱ`, and the other players' Nash controls move
   with `qⁱ`: `d/dθ Hⁱ(qⁱ + θq̃) = q̃·Gⁱ + Σ_{j ≠ i} ∂Lⁱ/∂vʲ · ∂v̂ʲ/∂qⁱ q̃` (`nmf_envelope`); the
   book's identity holds when the others' controls do not move (`nmf_envelope_of_others_fixed`).
   Counterexample (`nmf_envelope_fails`): in the two-player linear–quadratic game
   `Lⁱ = (vⁱ)²/2 + v⁰v¹/2 + qⁱvⁱ` along `q = (1 + θ, 0)`, `H⁰ = −(8/9)(1 + θ)²` has derivative
   `−16/9` at `0`, while `G⁰ = −4/3`. The book never uses the identity in Chapter 9 — the FP
   equations (9.6) are written with `Gⁱ`, not `∂Hⁱ/∂qⁱ` — and the Lean system follows the book
   (the generator of the Nash-point controls, `nmf_gen`).

## Departures

7. **Setting.** The diffusions on `ℝⁿ` are replaced by finite-state continuous-time chains
   (proposal decision 3; tool project `FiniteStateMFG`): `A`, `A*`, `gⁱ·Du` and `div(Gⁱmⁱ)` become
   the controlled generator, its transpose and `Σ_y Qⁱ(y) uⁱ_y` (`nmf_Model`, `nmf_lag`,
   `nmf_gen`). Section 9.6 is formalised in discrete time with aggregate interactions, by
   reduction to Chapter 5's ε-Nash theorem (`nmf_commJ_eq`, `eq_9_28`). The equilibrium closed loop
   (9.20) is level (b) in dimension one with a linear drift and affine feedbacks
   (`eq_9_20_closedLoop`).
8. **Nash points and admissible deviations.** Nash points are genuine minimisers in the own
   control (`nmf_IsNashPt`), not solutions of (9.2) (see 2). Nash equilibria of the games are
   among deviations whose laws exist and whose running costs are integrable (`nmf_IsNash`,
   `nmf_IsDualNash`), as in `FiniteStateMFG`.
9. **The Gâteaux derivative.** As in `FiniteStateMFG` (its departure 5), the derivative of
   `θ ↦ Jⁱ(vⁱ + θṽⁱ, v̄ⁱ)` is represented by the expression (9.11) with the solution of the
   linearised equation (9.12); differentiability of the law in the control is not proved. The
   own control is scalar there (`V = ℝ`), the derivatives `∂Qⁱ/∂vⁱ`, `∂fⁱ/∂vⁱ` are data. The
   first-order condition is obtained where the law charges the state (`nmf_dual_foc`).
10. **The potentials (9.7)–(9.8)** enter through the supporting-hyperplane inequality
    (`nmf_IsSubgrad`), which follows from convexity and `f₀ⁱ = ∂Φⁱ/∂m` along segments
    (`nmf_isSubgrad_of_convex`); only the sufficient condition for Nash uses it.
11. **Generalization (9.23)–(9.24).** The book says its interpretation "is much more elaborate".
    The interpretation of Section 9.4 (a Nash equilibrium for fixed flows, plus consistency of the
    flows) holds verbatim: the Lean model has rates and costs depending on the full vector `m`, and
    `eq_9_19`, `eq_9_22`, `eq_9_5` are proved for it; the model of Section 9.2 is the special case
    `nmf_basic` (`nmf_basic_lag`).
12. **Existence (beyond the text).** The book assumes solutions. Proved: existence of a Nash point
    by Kakutani for continuous payoffs convex in the own control on a compact convex action set
    (`nmf_nashPt_exists`), and existence of a solution of (9.5)–(9.6) with uncontrolled jump rates
    (`nmf_system_exists_uncontrolled`), with an instance whose Nash point comes from Kakutani
    (`nmf_exModel_system_exists`). The controlled case is deferred.
