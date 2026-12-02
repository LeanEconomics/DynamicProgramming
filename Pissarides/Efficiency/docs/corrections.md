# Corrections and departures: Pissarides Chapter 8

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 8, Efficiency, printed pp. 183–204. Lean names are relative to `Pissarides.Efficiency`.
Every book item is located in the [source map](source-map.md). The formulas were checked
against the page images. (8.5), (8.21), (8.22), (8.31), (8.32), (8.34), (8.35) and (8.36)–(8.38)
are re-derived in Lean as printed.

## Misprints

1. **p. 192, (8.28): `q_a(c, a, θ)`.** It should be `q_a(s, a, θ)`, the derivative of
   `q(s, a, θ)` (8.25)–(8.26) with respect to `a`, as in (8.27) `q_s(s, a, θ)`. Proved with the
   corrected argument: `eq_8_27_8_28` (second conjunct, `q_a = m₂` at `(s/θ, a)`).

2. **p. 192, (8.33): `μ = c(a)/((1 − η)q)`.** Condition (8.4) with `c(a)` in place of `c`,
   `−e^{−rt}pc(a)u + μuq(1 − η) = 0`, gives `μ = e^{−rt}pc(a)/((1 − η)q)` (`eq_8_33`). The
   factor `e^{−rt}p` is needed for the next step: with it, (8.27) and (8.31) give (8.34)
   (`eq_8_34`), and (8.28) and (8.32) give (8.35) (`eq_8_35`). Counterexample to the printed
   formula (`intensity_printed_8_33`): at `t = 0`, `p = 2`, `c(a) = 1`, `η = 1/2`, `q = 1`,
   `u = θ = s = 1`, the printed `μ = 2` violates (8.4); with `q_s = ηq/s`, (8.27) then holds at
   `σ_s = 1`, where (8.34) fails (`−1 + 2 ≠ 0`).

3. **p. 199 (twice): "`(av/cu)`", "`av/cu`".** The ratio defined on p. 198 is `av/su`
   (efficiency units of vacancies to efficiency units of unemployed search). See
   `questions_ratio`.

4. **p. 195: "the job destruction model of section 8.3".** The job destruction model is §8.2;
   §8.3 is search intensity and advertising.

## Departures and formalisation choices

5. **Optimal control (decision 6).** The book takes the Euler conditions (8.3)–(8.4),
   (8.17)–(8.20) and (8.27)–(8.28) as characterising the optimum. Mathlib has no Pontryagin
   principle, so their necessity is not proved. Instead:
   * each set of Euler conditions is proved to be the derivatives of the present-value
     Hamiltonian (`eq_8_3_8_4`, `eq_8_17_8_20`, `eq_8_27_8_28`), and the steady-state
     eliminations are proved (`eq_8_5`, `eq_8_21_8_22`, `eq_8_33`–`eq_8_35`);
   * for §8.1, optimality is proved by Mangasarian sufficiency after the change of variables
     `n = 1 − u` (state) and `v = θu` (control), which makes the objective linear and the
     dynamics `ṅ = m(1 − n, v) − λn` jointly concave. AKMM's `mangasarian` (for
     `ẋ = G(t, x) − c` with a concave utility of `c`) is generalised to an objective `f(x, v)` and
     dynamics `g(x, v)` with tangent-plane inequalities (`optimality_mangasarian`, using
     `optimality_support`: a concave function on `ℝ²` lies below its Fréchet tangent plane). The
     steady state solving (8.5) is catching-up optimal against every feasible path from the same
     unemployment with `0 < u < 1` and continuous `v > 0` (`optimality_steady_state`);
   * for §8.2, the problem in the states `(u, y)` is not jointly concave (the term
     `λ(1 − u)∫_R^1 ps dG` in (8.16) is bilinear in `1 − u` and the `R`-integral), so optimality of
     the solution of (8.21)–(8.22) is **not** proved. Likewise for the §8.3 planner, whose
     optimality is not proved. The efficiency comparisons of §§8.2–8.5 (`destruction_max*`,
     `intensity_max`, `acceptance_max*`) do not use optimality: they compare the decentralised
     equilibrium with the solution of the planner's first-order conditions, i.e. the `β = η`
     equilibrium.

6. **p. 187, "rU attains a unique maximum at `β = η(θ)`".** The book's argument is a
   first-order one. Proved here:
   * globally, for every constant-returns matching function: the equilibrium `rU` at any
     `β < 1` is at most `rU` at the efficient tightness (`rts_max`; an envelope argument,
     `rts_envelope`, using the concavity of `θq(θ) = m(1, θ)`, `rts_tangent`). This is stronger
     than the book;
   * uniqueness (strictly lower `rU` at every `β ≠ η`) under Cobb–Douglas matching
     (`rts_max_cd`, from the strict concavity of `m₀θ^{1−η}`, `rts_tangent_cd`);
   * for a general `η(θ)`, the first-order statement: along a differentiable equilibrium path
     `θ(β)` with `θ′ ≠ 0`, `drU/dβ = 0` iff `β = η(θ(β))` (`rts_foc`). Uniqueness of the
     stationary point in general would need extra assumptions on `η(θ)`, which the book does not
     state.
   The same pattern gives the §8.2 result for `R` (`destruction_max`, any matching function;
   strict under Cobb–Douglas, `destruction_max_cd`, extending Chapter 2's
   `parameters_beta_max`), §8.4 for `α_r` (`acceptance_max`, `acceptance_max_cd`) and §8.5 for
   participation (`rts_participation`, `rts_participation_cd`).

7. **The efficient benchmark in §§8.3–8.4.** For stochastic matchings the book does not write
   down the planner's problem ("it is straightforward to show", p. 195); the benchmark is the
   `β = η` equilibrium, which the book identifies as the social optimum. For search intensity
   (§8.3) the benchmark is the equilibrium (5.28)–(5.29) at `β = η` with
   `η = s*m₁/m(s*, aθ*)`, which satisfies the social conditions (8.34)–(8.35) by `eq_8_34` and
   `intensity_hosios`. "`s` is never too high" (p. 193) is proved for a convex search cost with
   strictly increasing marginal cost (`intensity_max`); "`rU` is never too high" needs only
   convexity.

8. **Which `η` in "`β > η(θ)`" (p. 186).** `η(θ)` varies with `θ`. The statement is proved with
   `η = η(θ*)` at the efficient tightness (`planner_unemployment`), for any matching function
   with `q` decreasing and `θq(θ)` increasing.

9. **Sign conventions of the costates.** In §8.1 and §8.3 the book's `μ` is minus the usual
   costate on `u` (the shadow value of a job), and its Hamiltonian is
   `e^{−rt}[…] − μ[λ(1 − u) − θq(θ)u]` (`planner_hamiltonian`, `intensity_hamiltonian`); in §8.2
   `μ₁`, `μ₂` are the usual costates on `u` and `y` (`destruction_hamiltonian`). Both are as
   printed and consistent; "steady state" means constant current-value costates, `μ̇ = −rμ`.

10. **Distributions.** As in Chapter 2, `G` is a probability measure `μ`, `∫_R^1 (s − R)dG` is
    Miao's `jd_Phi μ R` (the integral over `(R, ∞)`), and `G(R) = μ(−∞, R]`
    (`destruction_option_identity`: `∫_R^1 ps dG = p[Φ(R) + R(1 − G(R))]`). The derivatives in
    (8.20) need a density: `destruction_leibniz` proves them for `G(R) = ∫_0^R g` and
    `∫_R^1 psg(s)ds` with `g` continuous. The Leibniz rule for the left-hand side of (8.23) is
    proved at non-atoms of a general `G` through Miao's `jd_Phi_hasDerivAt`
    (`destruction_lhs_hasDerivAt`).

11. **Euler's theorem.** The book uses `m(x, y) = xm₁ + ym₂` (constant returns) implicitly in
    (8.4), (8.31)–(8.32) and in identifying `η(θ)` with the elasticity of `m` with respect to
    `u`. It is proved from linear homogeneity and Fréchet differentiability (`optimality_euler`);
    Cobb–Douglas matching is Fréchet differentiable (`optimality_cd_hasFDerivAt`).
