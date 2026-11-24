# Corrections and departures: Ljungqvist and Sargent, Appendix A

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Appendix A, pp. 1373–1384. Lean names are relative to `LS.FunctionalAnalysis`. Every
book item is located in the [source map](source-map.md).

## Errors

1. **p. 1375–1376, the sequence `tⁿ` in `(C[0, 1], d₂)`.** The book says the limit point
   `x₀ = 1_{t = 1}` "does not belong to `{C[0, T], d₂(x, y)}` because it is not a continuous
   function". On p. 1376 it concludes that "we have already shown by counterexample that the
   space `(C[0, 1], d₂)` is not complete". This is false. The pointwise limit is not the `d₂`
   limit. Since `d₂(tⁿ, 0)² = 1/(2n + 1) → 0` (`lsfa_d2_powSeq_zero`), the sequence converges in
   `(C[0, 1], d₂)` to the zero function, which is continuous (`powSeq_converges_zero_d2`). Every
   `d₂` limit is `0` (`powSeq_d2_limit_eq_zero`), so the example exhibits no Cauchy sequence
   without a limit. What the book does get right:
   - `{tⁿ}` is `d₂`-Cauchy (`powSeq_isCauchy_d2`), and the printed formula for `d₂(tᵐ, tⁿ)²` is
     right (`eq_d2_powSeq`).
   - `x₀` is not continuous (`not_exists_continuous_pointwise_limit`).
   - `(C[a, b], d_p)` is indeed not complete for `1 ≤ p < ∞` (`not_isComplete_distLp`). This is
     proved with SLP's ramps instead, which rise from `0` to `1` at the midpoint
     (`isCauchy_distLp_ramp`). A `d_p` limit is an `L¹` limit (`lsfa_converges_l1_of_distLp`)
     and would have to jump at the midpoint.

2. **p. 1375, the parenthetical chain.** The book writes
   `sup_{n>0} sup_t |tⁿ − tᵐ| = sup_t sup_{n>0} |tⁿ − tᵐ| = sup_t lim_n |tⁿ − tᵐ|`. The second
   equality replaces `sup_n` by `lim_n` for fixed `t`, which is false. With `m = 3` and
   `t = 1/2`, `lim_n |tⁿ − t³| = 1/8`, but the `n = 1` term is `3/8` (`powSeq_sup_ne_lim`). The
   final value `1` is right (`iSup_dist_powSeq`). The book also argues non-Cauchy-ness from a
   bound with `m` fixed; this is proved directly with `n, m ≥ N`: `d_∞(t^M, t^{2M}) ≥ 1/4` at
   `t = (1/2)^{1/M}` (`powSeq_not_cauchySeq`).

3. **p. 1377, Theorem A.1.1.** The book states that a contraction of a complete metric space has
   a unique fixed point. Existence needs the space to be nonempty. `theorem_A_1_1` assumes
   `[Nonempty X]`.

4. **p. 1378, (†).** The book prints `k^m ∑_{i=0}^∞ kⁱ d(x_t, x) = k^m/(1 − k) · d(x₁, x)`. The
   `x_t` is a misprint for `x₁`. The bound is `d(xₙ, xₘ) ≤ kᵐ/(1 − k) · d(x₁, x)` for `m ≤ n`
   (`eq_dagger`).

5. **p. 1381, `T_µ` on bounded continuous functions.** The book says "For a fixed `µ(x)`, `T_µ`
   is an operator that maps bounded continuous functions into bounded continuous functions."
   This needs `µ` continuous, and a policy attaining `T(v)` need not be.
   `lsfa_policyOp_discontinuous` is a counterexample with `X = ℝ`, `U(x) = {0, 1}`, `r = 0`,
   `g(x, u) = u` and `β = 1/2`. Here `µ(x) = 1_{x > 0}` attains `T(0) = 0` at every state, and
   for the bounded continuous `w(y) = min{1, max{0, y}}` the image `T_µ w = 1_{x > 0}/2` is
   discontinuous. Theorem A.2.1 and the algorithm are therefore proved on `X →ᵇ ℝ` for an
   abstract `PolicySystem`, where each `T_σ` is assumed to act on `X →ᵇ ℝ`. In the
   deterministic instance (`detSystem`) `X` is discrete, so all bounded functions count and
   every policy is admissible.

## Imprecisions and departures

6. **p. 1379, (A.2.1).** The maximum is written over `u ∈ ℝᵏ` only, with the constraint
   `x′ ≤ g(x, u)`, so `x′` is a choice variable too. The Lean operator `lsBellman` takes
   `x′ = g(x, u)`, the form the book itself uses from §A.2.1 on. For nondecreasing `v` the two
   agree: `sup_{x′ ≤ y} v(x′) = v(y)` (`lsfa_iSup_le_of_monotone`). For the existence result on
   `C_b(X)` the book's hypotheses ("`r` continuous, concave and bounded, the set
   `[x′, x, u : x′ ≤ g(x, u)]` convex and compact") are replaced by SLP's precise reduced-form
   Assumptions 4.3–4.4 in `section_A_2`: a nonempty, compact-valued, continuous feasibility
   correspondence and a bounded continuous return on its graph. Both inequality and equality
   constraints fit this form.

7. **p. 1380, concavity.** "Stokey and Lucas with Prescott show that `T` maps concave functions
   into concave functions." This is proved under (weak) concavity of the return on the graph and
   convexity of the graph, SLP Assumption 4.8 (`lsfa_bellman_maps_concave`). The fixed point is
   then concave (`section_A_2_concave`), via the closed invariant set of concave functions (SLP
   Corollary 1). SLP's own Theorem 4.8 needs strict concavity and gives strict concavity.

8. **p. 1381.** "Denote by `C` the space of bounded continuous functions mapping `X` into `X`":
   value functions map `X` into `ℝ`, as used everywhere in Lean.

9. **p. 1381, item 2.** The printed `T_µ(v + c) = r(x, µ) + β(v{g[x, µ(x)] + c})` misplaces a
   bracket. The constant is added to the value, not to the state: `T_µ(v + c) = T_µv + βc`
   (`PolicySystem.disc` for `detSystem`).

10. **Theorem A.2.1, "optimal".** The book does not define optimality. In Lean, `µ` is optimal
    when `v_µ ≥ v_σ` for every policy `σ` (`PolicySystem.IsOptimal`), and this holds iff
    `v_µ = v*`, the fixed point of `T` (`PolicySystem.isOptimal_iff`). The algorithm's
    convergence, which the book asserts without proof ("iterates to convergence"), is proved
    with the rate `d_∞(v_{µₖ}, v*) ≤ βᵏ d_∞(v_{µ₀}, v*)` (`PolicySystem.policyIteration_tendsto`).

11. **Example A.5.** The book does not restrict `p`. `p ≥ 1` (as in its list on p. 1376) is
    needed for the triangle inequality, and `T > 0` for strict positivity, since on `C[0, 0]`
    every `d_p` distance is `0`. `example_A_5` assumes `1 ≤ p` and `a < b`. The book's Riemann
    integral is the Lebesgue integral used in Lean, because the integrands are continuous.

12. **Blackwell's discounting condition** (Theorem A.1.2) is required for `c > 0` only, as
    printed. The case `c = 0` follows from monotonicity (`theorem_A_1_2`, `theorem_A_1_2_bcf`).

13. **§A.2.2.** The distribution `F` with `F(0) = 0`, `F(w̄) = 1` is a probability measure `μ` on
    `[0, w̄]`, and `∫ z dF` is `∫ z dμ`. The fixed point is identified with Sargent–Stachurski's
    continuation value `h*` (unemployment compensation `0`): `v(w) = max{w/(1 − β), h*}`
    (`mcCall_fixedPoint_eq`).
