# Corrections and departures: Heer and Maußner Chapter 2

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer,
2024), Chapter 2, Perturbation Methods: Framework and Tools, printed pp. 79–117. Lean names are
relative to `HM.PerturbationTools`. Every book item is located in the [source map](source-map.md).

## Printed errors

1. **Appendix A.3, p. 112: the sign of the Riccati term.** Printed: `P = Q + βAᵀPA + DᵀCᵀD`.
   The preceding line (A.3.4) has `−xᵀDᵀCᵀDx`, so the comparison of quadratic forms gives
   `P = Q + βAᵀPA − DᵀCᵀD`, which is (2.19) (`eq_A_3_4`, `eq_2_18_2_19`). Counterexample to the
   printed equation: the scalar model `A = B = 1`, `Q = −3/2`, `R = −1`, `S = 0`, `β = 1/2`, where
   `P = −2` solves (2.19) (and the Bellman equation, with `R + βBᵀPB = −2` negative definite) but
   `Q + βAᵀPA + DᵀCᵀD = −3 ≠ −2` (`eq_A_3_printed_false`). The same page writes
   `xᵀDᵀCᵀ(R + βBᵀPB)CDx = xᵀDᵀCᵀD`, dropping the trailing `x`.

2. **p. 87: (2.9a) for (2.9b).** "The approximate policy function coincides with equation (2.9a)"
   and "given the approximate savings function (2.9a)": `h'(K) = λ₁` is the savings rule (2.9b)
   (`eq_2_9b`, `ramsey_policy_linear`); (2.9a) is the consumption rule. (Problem 2.1, item 3,
   "compute `g'(K)` from (2.9a)", is correct.)

3. **p. 87: the root of (2.11).** "The solution is, thus, given by `h'(K) = λ₁`": (2.11) has the two
   roots `λ₁ < 1 < λ₂` (`ramsey_root_cases`); `h'(K) = λ₁` holds exactly when the stable root is
   selected, `h'(K) < 1` (`eq_2_11_stable_root`).

4. **(2.17), p. 90.** `2uSx` should be `2uᵀSx` (as in (A.3.2)); `eq_2_17` and `lqRHS` use `2uᵀSx`.

5. **p. 109: the overloaded power operator.** Printed: `x̃^a = [x^a, a x^{a−1}]`. By the chain rule
   the derivative component is `a x^{a−1}x'` (as Table 2.1 itself uses for `t₆ = t₅^ϑ`); the printed
   rule is right only when `x' = 1`. Corrected rule: `adPow`, proved exact by `ad_pow`;
   counterexample: `ũ = [1, 2]` (`u(t) = 1 + 2t` at `t = 0`), `a = 2`: printed derivative `2`,
   true `(u²)'(0) = 4` (`ad_pow_printed_false`).

6. **p. 107: the labels of the symbolic derivatives.** The display writes `∂f(C, L, Y)/∂λ`,
   `∂f(C, L, Y)/∂L` for `f_c` and `∂f(C, L, Y)/∂Y` for `f_L`; the function is `f(λ, c, L)` of
   (2.40). The formulas are right (`eq_2_40_partials`).

7. **p. 95: "independence implies `σ_{srl} = E(εₛ)E(εᵣ)E(εₗ)`".** False when indices coincide: a
   mean-zero, unit-variance shock taking `2` with probability `1/5` and `−1/2` with probability
   `4/5` has `E ε³ = 3/2 ≠ 0 = (E ε)³` (`eq_2_22_product_false`). The conclusion `σ_{srl} = 0`
   under independence and symmetry is true, by a case split: all indices distinct
   (`E εₛ · E(εᵣεₗ)`), exactly two equal (`E εₛ² · E εₗ`), all equal (symmetry)
   (`eq_2_22_third_moments_zero`).

8. **Footnote 14, p. 101: rank deficiency.** "Rank deficiency would, e.g., require `b_{ik} = 0` for
   some `k` so that the respective variable `y_k` would not occur in the system (2.21a)". Both steps
   fail. (i) A singular coefficient matrix need not have a zero column: `[[1, 1], [1, 1]]`, from
   `g = (x' + y', x' + y')`, is singular with `b` column `(1, 1)` (`ce_footnote14_singular`).
   (ii) `b_{·k} = g_{y'_k} + g_{y_k} = 0` does not mean that `y_k` is absent (it may occur at `t` and
   `t + 1` with opposite signs). Nonsingularity is therefore a genuine hypothesis of (2.32a): the
   model `g = (x' + y' − x − y, x' + y' − x − y)`, in which every variable occurs, is solved by
   `hˣ(x, z, σ) = x + σ`, `hʸ(x, z, σ) = −x` for every shock, with `h^x_σ = 1 ≠ 0`
   (`ce_sigma_not_forced`). `eq_2_32a` assumes the rank condition.

9. **Footnote 17, p. 105.** "The third and fourth sums on the right-hand side of (2.29a) are equal
   … since we can always interchange the order of the summation": interchanging the summation
   turns `gⁱ_{r₁r₂}` into `gⁱ_{r₂r₁}`; the equality also needs the symmetry of the Hessian of `g`
   (Young's theorem, `young_two`). `eq_2_38_entry` and `eq_2_38` use it (and the symmetry of the
   third derivatives, `young_three`); the fourth term of (2.35) also needs it (`eq_2_35`).

10. **Problem 2.2, p. 116: the intermediate first-derivative system.** The second equation prints
    the last factor of `βu''(g(h(K)))f'(h(K))h'(K)g'(K)` as `g'(K)`; by the chain rule it is
    `g'(h(K))`, which equals `g'(K)` only at the stationary point. Differentiating the identity as
    printed would give `a₂₂ = u''(1 − βf'h')`; the printed `a₂₂ = u''(1 − βf'(h')²)`, `a₂₁`, `b₂`
    are the correct ones and are proved from the correct identity (`problem_2_2`), with
    `ramsey_first_order_system` for the first-derivative system at `K`.

11. **(2.20i), p. 92.** `0 = ln Z_{t+1} − ρ_Z ln Z_t + ε_{t+1}` should be `… − ε_{t+1}` for
    `ln Z_{t+1} = ρ_Z ln Z_t + ε_{t+1}`; harmless because `ε` is symmetric (normal). The canonical
    form `bmCanonical` uses `z' = ρz + σΩε`.

12. **Footnote 12, p. 95.** The sentence ends mid-way ("… necessary and sufficient for the
    asymptotic."). The intended statement, `z_{t+1} = Rz_t → 0` from every start iff all
    eigenvalues of `R` lie inside the unit circle, is `canon_var_stable_iff`.

## Imprecisions made precise

13. **p. 80: the order of a Taylor approximation.** The text assumes `f` is `k + 1` times
    continuously differentiable for the `k`-th order Taylor polynomial to be a `k`-th order
    approximation; `k` times suffices (`approx_taylor_order`).

14. **p. 91: the Riccati iteration.** The text gives no conditions for the iteration
    `P_{s+1} = T(P_s)` from a negative definite `P₀` to converge. Proved: with `S = 0`, `Q` and `R`
    negative definite, `β ≥ 0` and `(√βA, √βB)` controllable or stabilisable, the DARE has a unique
    negative semidefinite solution and the iteration converges to it from every negative
    semidefinite `P₀` (`lq_riccati_iteration_converges`, via Miao's Proposition 9.3.1 for the
    minimisation problem `(−Q, −R)`).

15. **p. 89: concavity of `g`.** "This requires that both … `Q` and … `R` are negative
    semidefinite": necessary (`lq_concave_needs`) but not sufficient (`Q = R = 0`, `S = 1` gives the
    indefinite `2ux`, `lq_concave_not_sufficient`); the maximisation in `eq_2_18_2_19` assumes
    `R + βBᵀPB` negative definite.

16. **p. 94: the square root of `Σ_η`.** `Ω = CΛ^{1/2}Cᵀ` needs `CᵀC = I` (orthonormal eigenvectors
    of a symmetric matrix); proved: `omega_sqrt` (it is symmetric and `ΩΩᵀ = Σ_η`), with the
    factorisation from the spectral theorem (`omega_spectral`) for positive semidefinite `Σ_η`.

## Departures

17. **Finitely supported shocks in (2.25).** The expectation in (2.25) is a finite sum over a shock
    taking finitely many values (`IsCanonShock`, as Miao's `IsFiniteShock`), so that the
    derivative of `E_t g` is `E_t` of the derivative; the book's normal shocks would need
    differentiation under the integral sign, which the text does not discuss. The moment results
    (`eq_2_21_cov`, `eq_2_22b`, `eq_2_22_third_moments_zero`, `eq_A_3_trace`) are for general
    probability measures.

18. **(2.32b), (2.32c), Appendix A.4 and Problem 2.4.** (2.32b) is derived in full for the
    general model (`ce_sigma_w_system`, `eq_2_32b`), with `h_{wσ}` read as the `σ`-derivative of
    `h_w` (the other order follows by Young's theorem); "given that a unique solution exists" is
    the hypothesis `huniq` of `eq_2_32b`, and the rank condition of (2.32a) gives `h_σ = 0`. For
    (2.32c), A.4 and Problem 2.4 the text sketches the derivation of the third-order systems;
    their linear-algebra conclusion is `eq_2_32c_of_system` and the vanishing of the shock terms
    (step 3 of Problem 2.4) is `problem_2_4_expectation`; the derivation itself, differentiating
    (2.25) three times, is not formalised.

19. **Layouts.** Matrices of derivatives are indexed by pairs (Mathlib's Kronecker product), in the
    book's lexicographic order; where (2.35) and (2.38) combine index pairs as `(i, (j, k))` they
    are re-associated to `((i, j), k)` by `Equiv.prodAssoc` (`eq_2_35`), and the trailing
    singleton index of the last term of (2.38) is dropped (`eq_2_38`). In (2.38) the arguments are
    `w = (w', σ)` with index type `ι' ⊕ Unit`.

20. **The existence claim of p. 96** ("the implicit function theorem (13.4.1) implies the existence
    of a solution for a nearby stochastic model at `σ = 1`") is not a precise statement (it would
    need an implicit function theorem in function spaces for an expectational equation); not
    formalised.
