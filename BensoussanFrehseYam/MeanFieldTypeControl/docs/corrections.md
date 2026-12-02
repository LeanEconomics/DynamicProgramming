# Corrections and departures: Bensoussan, Frehse and Yam, Chapter 4

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 4, printed pp. 15–29. Every
formula was read from the page images. Each item says what the book prints, what is true, and
where it is in Lean.

## Printed errors

1. **(4.19), p. 22: "`× tr (∂σ(X)/∂x)* Z`" should be "`+ tr (∂σ(X)/∂x)* Z`".** The trace term is
   the Itô correction added to the drift of `−dY`, as in (3.14) and (3.17); it is not a factor.
   The Lean statement adds it: `eq_4_19`, `eq_4_19_expect` (the term `σ_x(X) Z` for `n = 1`).
2. **(4.21), p. 23: the same "`× tr`" misprint**, corrected in `eq_4_21`.
3. **Example 4, p. 22: "`g(x, m, v) = f(x, ∫χ(ξ)m(ξ)dξ, v)`" should be `g(x, ∫χ(ξ)m(ξ)dξ, v)`.**
   The drift is a function `g(x, η, v)` of its own; `eq_4_21` uses the Chapter 3 model
   `mfg_ex2Model F G Hh sig φ χ ψ` with `g(x, m, v) = G(x, ∫χ dm, v)`.
4. **(4.32), p. 27, and the two displays after it (the expansion of `J_{x,t}(v̄)` on p. 27 and the
   inequality on p. 28): the remainder "`+O(ε)`" must be `o(ε)`.** The next step divides by `ε`
   and lets `ε → 0`, which proves nothing with an `O(ε)` remainder.
   - Counterexample to the printed step: `jg_bigO_insufficient` (`a = −1`, `r(ε) = ε`: `|r(ε)| ≤ ε`
     and `0 ≤ εa + r(ε)` for all `ε > 0`, yet `a < 0`).
   - Corrected statements: the limit step with `o(ε)` (`jg_nonneg_of_littleO`); the Jensen-gap
     estimate with an `o(ε)` remainder under moment hypotheses `EΔ = O(ε)`,
     `Var Δ = 2εc + o(ε)`, `E|Δ|³ = o(ε)` (`eq_4_32`); the collected expansion (`jg_collect`) and
     the derivation of (4.33) (`eq_4_33_of_spike`), all with `o(ε)`.
5. **p. 24: "`x_{v(.)}(t)` the solution of (3.3)"** should cite (4.23), the state equation; (3.3)
   is the adjoint operator `A*`. Cross-reference only.
6. **(4.24), p. 24: "`h(x(T), m(T))`"** — in this model `h` depends on `x` only; the dependence on
   the law is `Φ(Ex(T))` (and the next display writes `h(x, m) = h(x) + Φ(∫ξm)`). The instance in
   `MeanVariance` uses `h(x) = (γ/2)x² − x`, `Φ(η) = −(γ/2)η²`.
7. **(4.25) and (4.27), pp. 24–25: "`∂F/∂x_k`", "`∂Φ/∂x_k`"** denote the derivatives of `F`, `Φ`
   in their own argument `η` (evaluated at `∫ξm` or `Ψ(x₀, 0; t)`), i.e. `∂F/∂η_k`. In Lean the
   derivative is the Fréchet derivative `DF(∫ξm)` (`eq_4_25_kernel`, `eq_4_25_source`).
8. **(4.28), p. 25: "`dw(t)`"** should be `dw(s)` (the integration variable). Notation only.
9. **p. 20: "The left-hand side is positive"** should be "nonnegative" (`J(v̄) − J(v̂) ≥ 0` by
   optimality); `sl_spike_min` uses `≥ 0`.
10. **p. 22: the text layer prints `∂²f/∂m∂x(ξ, m, v)(x) = ∂²f/∂x∂m(ξ, m, v)(x)`, the page image
    has `≠`.** The page is right (the book's point is that the two differ); `var_cross_ne` proves
    it in an Example 4 instance (`f(x, m, v) = x∫ζ²m`: `2ξx` versus `x²`). Recorded because the
    text layer is the commonly extracted version.

Checked correct (by hand and in Lean where formalised): (4.4)–(4.7) and (4.10) (finite-state in
`FiniteStateMFG`), the claim "(4.5) = (4.17)" (`eq_4_17`), the spike identity of p. 20
(`fsm_cost_difference`, `sl_cost_difference`), the sign structure of (4.33) (`eq_4_33_of_spike`,
and `eq_4_33_mv` in an instance), and (4.31) as the backward equation of the mean map
(`eq_4_26_affine`, `eq_4_26_mv`, `eq_4_34_mv`).

## Departures

11. **Setting.** Level (a) results are in the finite-state setting of `FiniteStateMFG` (Sections
    4.1–4.2), in a scalar linear–quadratic instance (Section 4.4), or are pure analysis
    (first variations of moment functionals, the Jensen-gap lemma, the limit step). Level (b)
    results (Sections 4.3, 4.4) are the book's derivations for `n = d = 1` with the regularity
    the book assumes as explicit hypotheses, each with a proved instance.
12. **(4.16)–(4.17).** The derivative `ũ = d u_{v̂+θṽ}/dθ` is not shown to exist (as in
    `FiniteStateMFG` for `m̃`): (4.16) is the equation the book writes for `ũ` (its solution exists,
    `eq_4_16`), and `eq_4_17` proves that the two expressions (4.5) and `∫ũ(0)m₀` coincide.
13. **The spike limit, p. 20.** (a) A spike feedback jumps in time, so its law has only right
    derivatives at the jumps: competitors are laws in the sense `sl_IsRLaw` (right derivatives on
    `[0, T)`); `fsm_IsLaw` laws are such laws (`sl_IsLaw.isRLaw`), and the cost-difference identity
    is reproved for them (`sl_cost_difference`). (b) The spike is `[t, t + ε)` (the book's
    `(t, t + ε)` up to a null set). (c) The limit needs `m̄ − m = O(ε)` uniformly (proved by
    Grönwall, `sl_gronwall`, from bounded and Lipschitz rates) and second-order Taylor bounds in
    `m` for `L` and `h` along `m` (hypotheses, with the first variation as the kernel of the
    adjoint source `Φ`). (d) The conclusion holds at every `t ∈ [0, T)` where
    `s ↦ ∑ m(L(m, w, u) − L(m, v̂, u))` is right continuous (the book says "a.e. `t`"), and the
    pointwise minimality "a.e. `x`" becomes "wherever `m_x(t) > 0`" (`sl_pointwise`): in a finite
    state space a state the law does not charge does not see the control.
14. **(4.8), (4.13).** The selection `v̂ = v̂(x, m, Du)` "at least with convexity assumptions" is
    proved for a scalar control: convexity in `v` and `∂L/∂v = 0` give a minimiser (`eq_4_8`);
    without convexity the conclusion fails (`oa_convexity_needed`, `L(v) = −v²`).
15. **Section 4.3, the maximum principle.** For `n = d = 1` the HJB equation of (4.12) is the
    HJB equation (3.9) of a modified problem (running cost `f + Φ`, terminal cost `h + Ψ`, time as
    the mean field argument, `mftc_model`), and the derivation "as in Sect. 3.2" is the Chapter 3
    theorem `BFY.MeanFieldGames.mfg_smp` applied to it. The nonlocal terms `Φ`, `Ψ` are given with
    their `x`-derivatives; the expectation form `E[∂ₓk(X(t), x)]` is proved by differentiation
    under the integral sign (`var_integral_hasDerivAt`, `eq_4_19_expect`). The trace term is
    `σ_x Z`.
16. **(4.32).** Scalar state (`n = 1`): the double sums `∑ a_{ij} ∑ F_{kl} Ψ^k_i Ψ^l_j` are
    `aF''(Ψ)Ψₓ²`; the moments of `Δ_ε = Ψ(x(t+ε), t+ε; s) − Ψ(x, t; s)` are hypotheses (they are
    the Itô computation of p. 27).
17. **(4.33)–(4.34).** The derivation is formalised from the book's expansions, taken as
    hypotheses with `o(ε)` remainders (`jg_collect`, `eq_4_33_of_spike`, level (b)); the
    precommitment and equilibrium systems are solved in closed form in a scalar mean–variance
    instance (`MeanVariance`, level (a)), which shows that the precommitment feedback depends on
    `x₀` and the equilibrium feedback does not (`mv_remark5`). Optimality of the precommitment
    feedback and spike optimality of the equilibrium feedback in that instance are not proved
    (beyond the text, deferred).
