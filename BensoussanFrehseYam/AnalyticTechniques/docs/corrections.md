# Corrections and departures: Analytic Techniques (Chapter 10)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 10 (Analytic Techniques,
pp. 99–124). Page numbers are the printed pages; every formula used was read from the page images.
Lean names are relative to `BFY.AnalyticTechniques` unless qualified. Every book item is located
in the [source map](source-map.md).

## Printed errors

1. **Proposition 7, p. 102: the final bound of the proof.** The proof ends with
   `|u(x₀, t₀)| ≤ max(sup|u(x, T)|, KT)`. This is false. For `c, K, T > 0`, the function
   `u(x, t) = c + K(T − t)` has `∂ₜu = −K` and `Du = 0`, so it solves
   `−u_t + Au = K|Du||Du| + Kσ` with `σ = 1` and has `|u(·, T)| = c`, yet
   `u(x, 0) = c + KT > max(c, KT)`. Counterexamples: `prop_10_7_printed_false` (in the diffusion
   setting, any `x ∈ E`) and `prop_10_7_printed_false_discrete` (inside the finite-state instance
   of the maximum principle). The maximum principle gives
   `|u(x, t)| ≤ sup|u(·, T)| + K(T − t) ≤ sup|u(·, T)| + KT` (`prop_10_7`, `prop_10_7_K0`,
   `prop_10_7_discrete`). The conclusion (10.16), a bound `K₀` depending only on the data, is
   unaffected.
2. **Proposition 9, p. 103: the Green's function.** `Γ_{x₀,t₀}` is defined as the solution of the
   backward equation `−∂ₜΓ + AΓ = 0` for `t < t₀` with `Γ(·, t₀) = δ_{x₀}`, but (10.18)
   integrates `|Du|²Γ` over `t ∈ (t₀, T)`, where this `Γ` is not defined. For the backward
   equation of `u` the weight must be the forward adjoint kernel (`∂ₜΓ + A*Γ = 0` for `t > t₀`,
   `Γ(·, t₀) = δ_{x₀}`). Recorded only: Proposition 9 is level (c) (Green's functions of
   parabolic operators are not in Mathlib).
3. **p. 111, between (10.31) and (10.32): `‖m‖_{L^∞(L^p)} ≤ ‖m₀‖_{L^∞}`.** What follows from
   `∫m^p(t) ≤ ∫m₀^p` is `‖m‖_{L^∞(L^p)} ≤ ‖m₀‖_{L^p}`; the `L^∞` bound appears only after
   `p → ∞`. The printed inequality is false when `|O| > 1`. Corrected (finite-state form of
   (10.31), a doubly stochastic generator): `eq_10_32_lp`; the `L^∞` bound (10.32): `eq_10_32`.
   Counterexample (`eq_10_32_printed_false`): two states, `A = 0`, `m ≡ 1`; `‖m₀‖_{L^∞} = 1` but
   `‖m(1)‖_{L²} = √2`.
4. **Proposition 13, p. 112: "We make the assumptions of Proposition 14".** Proposition 14
   (p. 115) is stated after Proposition 13 and its proof uses the `L^∞` bound of Proposition 13,
   so the reference is circular. The hypotheses the proof uses are those of Proposition 12 with
   `m₀ ∈ L^∞` (`G` bounded, `a_{kl} ∈ W^{1,∞}`, ellipticity). Recorded; `prop_10_13` states its
   hypotheses explicitly.
5. **p. 114: `(1 + max(1 + T|O|))`.** The bound of `1 + (T|O|)^{2/p}` intended is
   `1 + max(1, T|O|)` (`at_p114_corrected`, from `at_rpow_two_div_le_max`). Read literally,
   `1 + (1 + T|O|)` is also an upper bound (`at_p114_printed`), only weaker.
6. **Slips (cosmetic).** pp. 113–114: the inequality before (10.37) writes `|p(x, t)|` for
   `|π(x, t)|` and `dθ` for `dt` (`prop_13_interpolation`, `prop_13_interpolation_time`);
   (10.36) "modifying β" hides a factor 2 (`eq_10_36`); (10.54), p. 122, second line lacks
   "`≤ C`" (level (c)); pp. 105, 113 call the Sobolev(–Poincaré) inequality "Poincaré's
   inequality"; p. 115, "Since 1 is smaller than the right-hand side" needs `β ≥ 1`
   (`at_one_le_moser_factor`).

## Departures

7. **Setting (proposal decision 7).** The chapter is a PDE existence and regularity theory on a
   bounded domain with Neumann conditions. Sobolev spaces on domains, traces, Sobolev embeddings,
   Rellich and Aubin–Lions compactness, Green's functions and parabolic `L^p`/Hölder theory are
   absent from Mathlib, so Propositions 8–11, 14, Theorem 15 and Theorem 17 are level (c). The
   formalisation proves the finite-dimensional and real-analytic parts (level (a)) and Propositions
   7, 12 and 13 under explicit hypotheses with proved instances (level (b)).
8. **Proposition 7 at level (b).** The weak maximum principle the proof invokes ("the
   probabilistic interpretation, or the maximum principle") is the structure `at_MaxPrinciple`.
   Its continuous instance (classical `C^{2,1}` solutions with the Neumann condition) needs
   Hopf's lemma at the boundary and is not available; the proved instance is the finite-state
   operator `−u̇ − Q(t)u` with an intensity matrix `Q(t)` continuous in `t`
   (`at_discMaxPrinciple`), the finite-state form of `−∂ₜ + A − G̃·D`.
9. **Proposition 12 at level (b).** The Lions–Magenes formula `d/dt‖m‖² = 2⟨ṁ, m⟩` for
   `m ∈ L²(W^{1,2})`, `ṁ ∈ L²((W^{1,2})*)` is not in Mathlib. `prop_10_12` assumes its output
   tested with `φ = m`, the differential inequality `e' + 2αd ≤ 2g√e√d` for
   `e = ‖m‖²_{L²}`, `d = ‖Dm‖²_{L²}`, and proves (10.29) by Young and Grönwall, with explicit
   constants. The instance `at_prop12_instance` is the Neumann heat mode `e^{−t}cos x` on
   `(0, π)`, with its energies computed in Lean.
10. **Proposition 13 at level (b).** The energy inequality (10.35) is the output of testing (10.34)
    with `|π|^{p−2}π` (chain rule in `W^{1,2}`) and the Sobolev–Poincaré inequality on `O`; the
    pointwise ingredients are proved (`prop_13_young`, `prop_13_chain_rule`), the passage
    (10.35) ⇒ (10.36) ⇒ (10.37) is proved for real functions of time (`eq_10_36`,
    `prop_13_interpolation_time`, `eq_10_37`, and the chain `eq_10_37_of_10_35`), and the slice
    interpolation by Hölder (`prop_13_interpolation`). `prop_10_13` takes (10.37) for every `p_j`
    as its hypothesis on a finite measure space standing for `O × (0, T)` and proves the `L^∞`
    bound with the explicit constant
    `max(1, ‖π‖_{L²}) (β(1 + max(1, T|O|)))^{∑ 1/p_h} exp(∑ 2 log p_h/p_h)`, including the step
    "letting `j → ∞`" (`at_ae_le_of_lp_bounded`), which the book leaves implicit. Instance:
    constant functions on a probability space (`at_prop13_instance`).
11. **(10.31)–(10.32) in the finite-state setting.** The condition (10.31) makes the forward
    operator preserve the uniform density; on a finite state space this is a doubly stochastic
    generator (zero row and column sums). The book obtains (10.32) by `p → ∞`; `eq_10_32` proves
    the `L^∞` bound directly (`max m₀ − m` solves the same equation and stays nonnegative), and
    `eq_10_32_lp` the `L^p` bound for every `p ≥ 1`.
12. **Galerkin fixed point, (10.50)–(10.51).** The book's map solves the two linear equations with
    frozen right-hand sides and uses a priori bounds. `eq_10_50_51` freezes the linear terms too
    (an integral map whose fixed points are the solutions) and replaces the a priori estimates by
    the exponential weights `|c(t)| ≤ ρe^{λ(T−t)}`, `|b(t)| ≤ ρe^{λt}`, `λ = 2(‖M‖ + ‖N‖) + 1`;
    Schauder's theorem on the compact convex set of such pairs with a common Lipschitz constant
    (Arzelà–Ascoli) gives the solution. The statement is the book's: for fixed `R`, bounded
    continuous `Φ`, `Ψ`, `h`, the system has a solution on `[0, T]`, for any finite-dimensional
    `V` and any stiffness matrices (`eq_10_50_51_matrix` in matrix form). The coefficient vectors
    `Φ(u^R, m^R)` are taken as continuous functions of `(t, c, b)`, as they are when `Φ_i`
    depends continuously on `(Du, m)` in the Galerkin space.
13. **Proposition 18 and Corollary 16 in the finite-state setting.** The positivity proof tests
    (10.46) with `(m_ε)⁻`; the finite-state form is the regularised forward equation
    `ṁ = mA(t) + β_ε⁺(m)D(t)` with intensity matrices `A`, `D`: it has a solution, which is
    nonnegative and conserves mass (`prop_10_18_discrete`), by the positivity principle for
    quasi-positive fields (`at_nonneg_of_quasiPositive`). The fact that makes the right-hand side
    vanish is `at_betaPlus_mul_negPart`. Corollary 16's mass identity is
    `cor_10_16_discrete`. The compactness half of Proposition 18 is level (c).
