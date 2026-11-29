# Corrections and departures

Heer and Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer, 2024),
Chapter 13. Each item gives what the book prints, what is true, and the Lean names. Page numbers
are the printed ones.

## Errors in the text

1. **(13.4), p. 749.** The least-squares norm is printed `‖f‖₂ = √(∫ₐᵇ f(x)g(x) dx)`, which
   depends on a second function `g`. It is `√(∫ₐᵇ f(x)² dx)` (`fsL2Norm`, `eq_13_4_norm`,
   `fs_l2_triangle`). Counterexample: on `[0, 1]` with `f = 1`, the printed expression is `1` for
   `g = 1` and `0` for `g = 0` (`eq_13_4_printed_counterexample`).
2. **Theorem 13.3.1, p. 750.** The last term of the Taylor polynomial is printed
   `f⁽ⁿ⁾(x̄)hᵏ/k!`; it is `f⁽ᵏ⁾(x̄)hᵏ/k!` (`theorem_13_3_1`).
3. **Theorem 13.4.1, p. 752.** `D_y(g(x̄, ȳ)) ∈ ℝ^{m×n}` should be `ℝ^{m×m}`: an invertible matrix
   is square, and the text below the theorem says `m × m` (`theorem_13_4_1`, `eq_13_12_matrix`,
   where `D_y` is a map `ℝᵐ → ℝᵐ`).
4. **§13.5.2, p. 754.** The system for the line through two points prints `y₁ = c₀ + c₂x₁`; it is
   `c₀ + c₁x₁` (`eq_13_16_coeffs`).
5. **§13.6.1, p. 759, linear splines.** The two listed conditions (interpolation at `xᵢ`,
   `i = 0, …, n − 1`, and agreement at the `n − 1` interior nodes) are `2n − 1` equations in the
   `2n` coefficients and leave the last slope free, contradicting "these conditions uniquely
   determine the parameters". Counterexample: one piece on `[0, 1]`, zero data, `p₀ = 0` and
   `p₀(x) = x` both satisfy them (`spline_linear_printed_counterexample`). With the missing
   condition `p_{n−1}(xₙ) = yₙ` the coefficients are `aᵢ = yᵢ`, `bᵢ = sᵢ`
   (`spline_linear_coeffs`). The formulas are stated "for `i = 0, 1, …, n`"; they hold for
   `i = 0, …, n − 1`.
6. **§13.6.2, p. 760–761.** The pieces are indexed `p₀, …, p_{n−1}`, but the clamped, secant
   and natural end conditions use `p₁` and `pₙ` (pieces counted from one); `x_i ∈ [x_i, x_{i+t}]`
   is `x ∈ [xᵢ, xᵢ₊₁]`. The not-a-knot spline exists uniquely only for `n ≥ 3`
   (`spline_cubic_notAKnot`, `spline_cubic_notAKnot_two`).
7. **(13.32), p. 770.** Stated for `i, j < n − 1`; it holds for `i, j < n` (`eq_13_32`). Not an
   error, but the hypothesis is stronger than needed.
8. **(13.33), p. 771.** The weights are printed `cₖ = 1` "for `k = 2, …, n − 1`", which leaves
   `c₁` undefined; they are `cₖ = 1` for `k = 1, …, n − 1` (`chebLobC`, `eq_13_33`).
9. **Theorem 13.8.1, p. 773–774.** The truncation bound is claimed "for all `f(z)`". It holds
   when `f` equals its absolutely convergent Chebyshev series (`theorem_13_8_1`). Counterexample
   with the coefficients `γₖ = (cₖ/π) ∫ f Tₖ/√(1 − z²)`: the indicator of `{0}` has every
   `γₖ = 0` but `f(0) = 1` (`theorem_13_8_1_counterexample`).
10. **Algorithm 13.8.2, p. 774.** The loop `k = 2, …, K − 1` never fills `y_{K+1} = T_K(z)`, and
    Step 3 returns `∑_{k=0}^{K} γₖ yₖ`, using an undefined `y₀` and shifted by one. Corrected: loop
    to `k = K` and return `∑ γₖ y_{k+1}` (`chebEvalY`, `chebEvalY_eq`, `algorithm_13_8_2`).
    Counterexample: `K = 1`, `γ = (0, 1)`, `z = 0` gives `1` instead of `0`, whatever `y₀` is
    (`algorithm_13_8_2_printed_counterexample`).
11. **Algorithm 13.8.3 (Clenshaw), p. 775.** Step 2 uses `γ_{k+1}` and starts at `k = K − 2`;
    it must use `γₖ` and start at `k = K − 1`: `yₖ = γₖ + 2z y_{k+1} − y_{k+2}`
    (`clenshawY`, `clenshaw_invariant`, `algorithm_13_8_3`). As printed, at `K = 2` it returns
    `γ₀ − γ₂` for every `z` (`algorithm_13_8_3_printed`), wrong at `γ = (0, 1, 0)`, `z = 1/2`
    (`algorithm_13_8_3_printed_counterexample`).
12. **§13.9.3, p. 782, the Gram matrix.** With `i = 1 + r₂ + r₁(1 + K)` the diagonal is printed
    as `π²/2` for `i = 2, …, 3 + K` and `π²/4` for `i = 4 + K, …, (1 + K)²`. The `π²/2` entries
    are those with exactly one of `r₁, r₂` zero, and they are not contiguous (`cheb2_gram`). At
    `K = 1`, `i = 4` is `(r₁, r₂) = (1, 1)` with entry `π²/4` (`cheb2_gram_printed_counterexample`).
13. **§13.9.4, pp. 784–787, the worked example.** `i₂ = 2 ⇒ m_{i₂} = 2` should be `3`;
    `(i₁, i₂) = (2, 2) ⇒ m = 1, 3` should be `3, 3`; `(3, 1) ⇒ m = 1, 1` should be `5, 1`
    (`smolyak_m_values`). In `p^{2,1}` the term `γ₂,₀T₂(z₁)T₁(z₂)` should be `γ₂,₀T₂(z₁)T₀(z₂)`;
    in `p^{2,2}` the term `γ₁,₂T₁(z₁)T₁(z₂)` should be `γ₁,₂T₁(z₁)T₂(z₂)` (`smolyak_p_indices`).
    In (13.50) the lower limit `l_d = 1` should be `0` (`smolPIdx`). "For `d = 1`,
    `H^{1,λ} = G^{m_{1+λ}}`" should be `G^{1+λ}` (`smolyak_H1`).
14. **Minor slips.** §13.7.1, p. 763: `ẑ = γ₁x + γy` is `γ₁x + γ₂y`. §13.7.2, p. 764:
    `∑ γᵢϕₖ` is `∑ γₖϕₖ`.

## Departures in the formalisation

15. **Taylor (Theorems 13.3.1–13.3.2).** `f` is assumed `Cᵏ⁺¹` on an open set containing the
    closed segment (the book: on `(a, b)` with `x̄ + h ∈ [a, b]`); the intermediate point is
    `λ ∈ (0, 1)`, sharper than the book's `[0, 1]`. Partial derivatives `∂ʲf/∂x_{i₁}⋯∂x_{iⱼ}` are
    the Fréchet derivative applied to unit vectors (`taylorPartial`).
16. **Implicit function theorem.** `g` is `Cᵖ` at the point, `p ≥ 1` (Mathlib's form); the ball
    and the uniqueness neighbourhood are produced explicitly (`theorem_13_4_1`).
17. **Interpolation error (p. 756).** `f` is assumed `Cⁿ⁺¹` on `ℝ` and `a < b`; the formula holds
    for any interpolating polynomial of degree `≤ n` (`lagrange_error`).
18. **Continuous least squares (§13.7.2).** The weight `w(x) dx` is generalised to a measure,
    and "we assume that this and the following integrals are finite" becomes integrability
    hypotheses (`eq_13_20`).
19. **Linear-spline shape preservation.** Proved for the piecewise-linear interpolant: increasing
    data give an increasing spline, nondecreasing slopes (convex data) a convex spline, and the
    data of a convex function have nondecreasing slopes.
20. **Complete polynomials.** The general count `C(d + K, K)` (`multi_complete_card`) is not in
    the book, which states the `K = 2` case citing Judd.

## Not formalised (beyond the text, deferred)

- Theorem 13.7.1 (Erdős–Turán: interpolation at the zeros of orthogonal polynomials converges in
  `L²_w`), cited from Mason and Handscomb.
- The general Smolyak exactness theorem (Barthelmann, Novak and Ritter, Theorem 4); only the
  `d = λ = 2` instance is proved (`eq_13_53`, `smolyak_exact_two`).
