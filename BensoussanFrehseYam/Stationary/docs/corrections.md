# Corrections and departures: Stationary (Chapter 7)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 7 (Stationary Problems,
pp. 59–66). Page numbers are the printed pages; every formula was checked on the page images.
Lean names are relative to `BFY.Stationary` unless qualified. Every book item is located in the
[source map](source-map.md).

## Printed errors

1. **(7.29), p. 63: `αu` for `αũ`, and `v̂(x, u_z(x))` for `v̂(x, Du_z(x))`.** The linearisation
   of (7.25) is printed `Aũ + αu = Dũ·g(x, v̂(x, u_z(x))) + z̃`. Differentiating (7.25) in the
   direction `z̃` gives `Aũ + αũ = Dũ·g(x, v̂(x, Du_z(x))) + z̃`: the zeroth-order term is `αũ`,
   and the minimiser `v̂(x, q)` of (7.22) takes the gradient `q = Du_z`, not `u_z`. With `αu` the
   equation is not linear in `ũ` and its solution is not the derivative (7.28). In the
   finite-state form, `ũ = (αI − L_{v̂})⁻¹ z̃` solves `αũ − L_{v̂} ũ = z̃` (`eq_7_29`) and is the
   derivative of `θ ↦ u_{z+θz̃}` (`eq_7_28`), where `L_{v̂}` is the generator of the feedback that
   attains the minimum in (7.25) at `u_z`.
2. **(7.30), p. 63: `v̂(x, u_z(x))` for `v̂(x, Du_z(x))`.** Same slip as in error 1. Corrected
   in `eq_7_30` (the occupation law of the minimising feedback of (7.25)).
3. **(7.19), p. 62: claimed at every `x`.** "A necessary condition of optimality is
   `∂L/∂v(x, v(x), Du_v(x)) = 0`." The Gâteaux derivative (7.17) weighs `∂L/∂v` by
   `p_{v,α}(x)`, so optimality only forces `∂L/∂v = 0` where `p_{v,α}(x) > 0`; at states the
   occupation law does not charge, the feedback is arbitrary. Proved: the corrected condition
   (`eq_7_19`), and, when `m₀ > 0` (so `p_{v,α} > 0` everywhere, `st_resolventLaw_pos`), the
   condition at every state and the conclusion of p. 62 (`st_potential_isStatMFG`).
   Counterexample (`st_eq_7_19_counterexample`): two states, no jumps, `f(x, v) = v²`, `Φ = 0`,
   `α = 1`, `m₀ = δ₀`; `v = (0, 1)` minimises `J` but `∂L/∂v(1, v(1)) = 2 ≠ 0`.
4. **(7.35), p. 64: `xⁱ(0)` for `x̂ⁱ(0)`.** The initial condition of the processes `x̂ⁱ` is
   printed for `xⁱ`. Notational; no theorem depends on it.

## Gaps in the argument

5. **The law of large numbers on p. 66.** The book applies the strong law to
   `α ∫₀^∞ e^{−αs}(φ(x̂ʲ(s)) − Eφ(x̂ʲ(s))) ds`, `j = 2, …, N`. These variables depend on `N`
   through `u_N` (7.35), so they form a triangular array, not one i.i.d. sequence, and the strong
   law does not apply as stated. Proved instead (`st_lln_rate`): for each `N`, any `n = N − 1`
   pairwise independent occupation measures with mean `m_N` satisfy
   `E|⟨μ_N, φ⟩ − ⟨m_N, φ⟩| ≤ ‖φ‖_∞ / √n`, uniformly in the family (from
   `BFY.NashApproximation.na_integral_abs_sum_sub_le`). This is what the limit needs: for an
   aggregate coupling `f₀(x, m) = Ψ(⟨K, m⟩)` with `Ψ` Lipschitz,
   `|E f₀(x, μ_N) − f₀(x, m_N)| ≤ Lip ‖K‖_∞/√n` (`st_coupling_rate`), and
   `E f₀(x, μ_N) → f₀(x, m)` when `m_N → m` and `f₀(x, ·)` is continuous (`st_coupling_tendsto`).
   (For bounded variables almost sure convergence also holds, by a Hoeffding bound and
   Borel–Cantelli; not formalised, as the convergence of `E f₀(x, μ_N)` only needs the mean bound.)
6. **(7.40), p. 66: "extract a subsequence".** The limit statement assumes Sobolev estimates and
   the convergence `m_N → m`. In the finite-state form the estimate is the stability of the HJB
   equation, `|u_N − u| ≤ max|F_N − F|/α` (`st_hjb_stability`), the subsequence is one along which
   the (finitely many) feedbacks `v̂_N` are constant, and the limit pair solves (7.40) and is a
   stationary MFG equilibrium (`eq_7_40`). `m_N → m` remains a hypothesis, as in the book ("if we
   show that ∫φ m_N → ∫φ m").

## Departures

7. **The setting.** The book's state is a diffusion on `ℝⁿ`; here the state space is finite and
   a feedback `v : X → V` acts through the jump rates `Q(x, v(x), y)` (`st_Model`), as in the tool
   project `BFYFiniteStateMFG` (its departure 1). `A* m + div(g m)` becomes `−m L_v`, `Au − g·Du`
   becomes `−L_v u`, and integrals against densities become finite sums. Items (7.1), (7.8),
   (7.9)–(7.13), existence and Lasry–Lions uniqueness are proved there and imported.
8. **The mean field term is additive.** From (7.2) on the book takes `g` independent of `m`;
   in §7.3 and §7.4 the cost is `f(x, v) + ∂Φ/∂m(m)(x)` (7.14) or `f(x, v) + f₀(x, m)` (§7.4). The
   finite-state model `st_toFsm M F` has cost `f(x, v) + F(x, m)`; the Hamiltonian splits
   accordingly (`eq_7_21`).
9. **Derivatives.** `∂Φ/∂m` is represented by a Fréchet derivative `Φ'(m)` on `ℝ^X`, with
   `∂Φ/∂m(m)(x) = Φ'(m)(δ_x)` (`st_DΦ`, `st_fderiv_eq_sum`). The controls in §7.3 (potential games)
   are real numbers `v(x)`, with `Q(x, ·, y)` and `f(x, ·)` differentiable at `v(x)`. The
   Gâteaux derivative (7.17) is proved through the resolvent identity
   `p_θ − p_0 = p_θ(L_θ − L_0)(αI − L_0)⁻¹` (`st_law_sub`), which gives continuity and
   differentiability of the occupation law without differentiating a matrix inverse.
10. **The dual problem (7.23)–(7.31).** Finite action set `V` (so that (7.25) has a solution,
    `st_hjb_exists`, from Sargent–Stachurski's Theorem 10.2.4 via
    `BFY.FiniteStateMFG.fsm_stat_hjb_exists`). The supremum (7.23) is over all `m ∈ ℝ^X`, as in
    the book (over `L¹`), and is assumed attained at `m_z` ("define `m_z` to be the point of
    supremum"); this holds for concave potentials such as `Φ(m) = −|m|²/2`
    (`st_quadΦ_max`, `st_quadΦ_conj`). The derivative (7.27) needs `θ ↦ m_{z+θz̃}` continuous
    (Danskin's theorem, `eq_7_27`). The derivative (7.28) of `u_z` needs the minimising feedback of
    (7.25) to be strict: `u_z` is the minimum over feedbacks of affine functions of `z` and is not
    differentiable where two feedbacks tie; the book's smooth `v̂(x, q)` plays this role
    (instance: a single action, `st_unit_strict`). The conclusion on p. 63 is drawn at a minimiser
    of `K`, as the book frames it ("a necessary condition of optimality in minimizing `K`"), and
    adds the value identity `K(z) = ⟨m, f(·, v̂)⟩ + Φ(m) = αJ(v̂)` (`st_dual_isStatMFG`).
11. **The `N`-player game (7.32)–(7.37).** Player `i`'s coupling is through the average `μ` of the
    other players' discounted occupation measures, a random probability vector that is
    independent of player `i`'s trajectory and does not change when player `i` deviates (local
    feedbacks, dynamics not depending on the others). The reduction "`E f₀(xⁱ(t), μ) = ∑_x
    P(xⁱ(t) = x) E f₀(x, μ)`" is proved for independent random variables (`st_indep_expect`),
    and player `i`'s cost is then the single-agent cost with coupling `E f₀(x, μ)` (`st_nCost`,
    `eq_7_34`). The time integral of (7.34) is taken outside the expectation (`∫₀^∞ e^{−αt} E[…]
    dt`, equal to `E ∫₀^∞` by Tonelli for a jointly measurable process). Construction of a
    continuous-time chain on path space is not attempted: the process enters through its
    one-dimensional laws `m₀ e^{tL_v}` (7.33) (instance: `st_eq_7_34_instance`), and its joint
    measurability where Fubini is needed (`st_occupation_mean`). The fixed point of (7.35)–(7.36)
    (the `x̂ʲ` depend on `u_N`) is a hypothesis, as in the book ("if this system can be solved").
12. **The ergodic interpretation (§7.1).** The book mentions the ergodic problem of Lasry and
    Lions without stating it. Formalised: the Abelian limit `p_α → π` as `α → 0⁺` when the
    invariant law `π` is unique (`st_resolventLaw_tendsto`), in particular for an irreducible
    `L + cI` (`st_resolventLaw_tendsto_of_irreducible`, via Sargent–Stachurski's Exercise
    2.3.2 (iv)), and the ergodic cost `αJ_α → ⟨π, c⟩` (`st_ergodic_cost`). The ergodic HJB–FP
    system itself (a constant `λ` and a relative value) is beyond the text, deferred.
13. **Diffusion statements.** The derivations in the book's diffusion setting ((7.5)–(7.11) on
    `ℝⁿ`, the trajectories (7.32), (7.35) as SDEs, the Sobolev compactness of (7.40)) are level
    (c): they need SDEs in `ℝⁿ` with feedback drifts, Fokker–Planck well-posedness and parabolic or
    elliptic estimates (see the source map).
