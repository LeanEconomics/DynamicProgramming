# Corrections and departures: Heer and Maußner Chapter 15

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer,
2024), Chapter 15, Nonlinear Equations and Optimization, pp. 811–846. Lean names are relative to
`HM.NonlinearEquations`. Every book item is located in the [source map](source-map.md).

## Corrections

1. **(15.3), p. 812, the constant for `q > 1`.** The book requires `c ∈ [0, 1)` for every rate
   `q`. For `q = 2` this excludes the quadratic convergence of Theorem 15.3.1, whose constant `βγ`
   may exceed one (Dennis and Schnabel allow any `c ≥ 0` for `q > 1`). The sequence
   `x_{s+1} = 2x_s²`, `x₀ = 1/4`, converges to `0` with `|x_{s+1}| = 2|x_s|²` but satisfies the
   printed (15.3) with `q = 2` for no `c < 1` (`rate_two_printed_counterexample`). The theorems of
   the library state their quadratic bounds with explicit constants.

2. **p. 814, the example after (15.8).** For `f(x) = (Sₓx)²` with `|f̃| ≤ (Sₓx)²`, the left side
   of (15.8) is `|f′(x)|/|f(x)| = 2Sₓ²|x|/(Sₓx)² = 2/|x|` (`eq_15_8_example`), not the printed
   `2/|Sₓxₖ|`. The printed value is the criterion computed in the scaled variable `u = Sₓx`
   (`eq_15_8_example_scaled`), and the two differ (`eq_15_8_printed_counterexample`: `2` against
   `1` at `Sₓ = 2`, `x = 1`). The point of the example — (15.8) depends on the units of `x` —
   stands; (15.9) is invariant to both scales (`eq_15_9_invariant`).

3. **p. 815, uniqueness for bisection.** "If `f` is continuous and monotone in `[a, b]`, and if
   `f(a)` and `f(b)` are of opposite sign, … there is a unique `x*`." Monotone is not enough:
   `bisectFlat(x) = min(x − 1, 0) + max(x − 2, 0)` is continuous and nondecreasing with
   `f(0) < 0 < f(3)` and vanishes at `1` and `2` (`bisection_monotone_counterexample`).
   Uniqueness holds for strictly monotone `f` (`bisection_unique_root`).

4. **p. 819, Gauss–Seidel.** (a) "the Gauss–Seidel iterations converge to `x0`" should read
   `x*` (`gauss_seidel_converges_exact`, `gauss_seidel_converges_fixed`). (b) Footnote 3 derives
   the condition from Carnahan et al. with `Fᵢ = xᵢ − fᵢ`, which is the fixed-point sweep
   `xᵢ ← Fᵢ(…)`, while the text describes exact univariate solves; the condition is proved
   sufficient for both (`gsFixed`, `gsExact`). For the exact solves the univariate equations are
   also shown to have solutions in the ball (`gs_univariate_exists`). (c) The book's strict
   `< K` is weakened to `≤ K` (`CarnahanCondition`).

5. **pp. 820–821, sufficient condition for a Lipschitz Jacobian.** "A sufficient condition for `J`
   to be Lipschitz on `N(xˢ, r)` … is that `J` is differentiable on the closure of `N(xˢ, r)`."
   Differentiability on a compact set does not bound the derivative (e.g. `x²sin(1/x²)`); `J`
   continuously differentiable on the closure suffices. Not formalised; Theorem 15.3.1 takes the
   Lipschitz condition as its hypothesis (`theorem_15_3_1`).

6. **p. 822, Algorithm 15.3.2, Step 2.** "If `x¹ ∉ [x̲, x̄]` choose `λ ∈ (0, 1)` such that
   `x⁰ + λw ∈ [x̲, x̄]`": such `λ` exists when `x⁰` lies strictly inside the box
   (`algorithm_15_3_2_backtrack`) but not in general on its boundary
   (`algorithm_15_3_2_backtrack_boundary`: `[0, 1]`, `x⁰ = 0`, `w = −1`).

7. **pp. 824–826, line search.** (a) "This strategy forces the algorithm to converge to the
   solution from any starting point" is overstated: Dennis and Schnabel's Theorem 6.3.3 gives
   convergence to a stationary point of `g`, as the text later concedes (p. 826). Proved here:
   each line search ends after finitely many trials (`algorithm_15_3_3_terminates`); DS 6.3.3 is
   beyond the text and deferred. (b) "Note that … `λ₂ = 1/[2(1 − α)]`" is an inequality: if
   `λ = 1` fails (15.19) then `0 < λ₂ < 1/(2(1 − α))` (`eq_15_20_bound`); the equality fails
   (`eq_15_20_printed_counterexample`: `h(0) = 0`, `h′(0) = −1`, `h(1) = 1`, `α = 10⁻⁴` give
   `λ₂ = 1/4`). (c) "`∆ = arg max{∆₁, …, ∆ₙ}`" should be the maximum, not the arg max
   (`lambda_min_spec`).

8. **p. 828, the dogleg quadratic.** Printed `0 = λˢ + λ(2/α)[w^{NR} − w^{SD}]ᵀw^{SD} + …`; the
   leading term is `λ²` (`dogleg_quadratic`).

9. **p. 833, the Lipschitz justification for damped Gauss–Newton.** "Since … the gradient of a
   polynomial is continuously differentiable and thus Lipschitz": `f` is not a polynomial, and a
   `C¹` gradient is only locally Lipschitz; even a polynomial gradient need not be Lipschitz
   (`gn_polynomial_gradient_not_lipschitz`: `4x³`, the derivative of `x⁴`). Dennis and Schnabel's
   Theorem 6.3.3 needs `∇S` Lipschitz on a level set.

10. **p. 835, second-order conditions.** "The second-order conditions for a local minimum require
    the Hessian matrix to be positive semidefinite in a neighborhood of `x*`." The necessary
    condition is positive semidefiniteness at `x*`. On a neighbourhood (with `∇f(x*) = 0`) it is
    sufficient (`second_order_sufficient`, one variable) but not necessary:
    `f(x, y) = (y − x²)²` has its global minimum at the origin, yet the second derivative in `x`
    at `(0, t)` is `−4t < 0` for every `t > 0` (`second_order_nbhd_not_necessary`).

11. **(15.31), p. 837.** Printed `(Aₖzₖ)(Azₖ)ᵀ` and `(zₖAₖzₖ)`; read `(Aₖzₖ)(Aₖzₖ)ᵀ` and
    `zₖᵀAₖzₖ`. With this reading (15.31) is the inverse of (15.30d) when `Aₖ = Hₖ⁻¹`
    (`eq_15_31`).

12. **p. 838, Algorithm 15.4.3, Step 5.** "Use either (15.30d) or (15.31) to obtain `A_{k+1}` or
    `H_{k+1}`, respectively" has the order reversed: (15.30d) gives `H_{k+1}` (`bfgsUpdate`) and
    (15.31) gives `A_{k+1}` (`bfgsInvUpdate`).

13. **p. 837, citation.** "Dennis and Schnabel (1983) Theorem 9.51" is Theorem 9.5.1.

14. **p. 843, linear crossover.** Printed `c₂ⁱ = (2/3)p₁ⁱ − (1/2)p₂ⁱ`; the operator of Wright (1991)
    and Herrera et al. (1998) is `c₂ⁱ = (3/2)p₁ⁱ − (1/2)p₂ⁱ`, symmetric to `c₃`. The printed
    coefficients sum to `1/6`, so two equal parents `p₁ = p₂ = 1` give `c₂ = 1/6`, off the line
    through the parents (`linear_crossover_printed_counterexample`); the corrected children are
    affine combinations (`linear_crossover`).

15. **p. 842, sigma scaling.** The weights `1 + (f(i) − f̄)/(2σ)` are called a "probability of
    reproduction", but they can be negative: fitnesses `(0, 1, 1, 1, 1, 1)` give `1 − √5/2 < 0`
    for the first chromosome (`sigma_scaling_negative`). They add to the population size
    (`sigma_scaling_sum`); implementations truncate them (Mitchell 1996).

## Departures in the formalisation

16. **Theorem 15.3.1.** Stated on a finite-dimensional real normed space with the Jacobian given as
    the derivative on `N(x*, r)` and Lipschitz there; `J(x*)⁻¹` is `ContinuousLinearMap.inverse`.
    The `ε` is explicit, `ε = min{r, 1/(2βγ + 1)}`, and the iteration (15.13) uses
    `J(xˢ)⁻¹` (`newtonMap`); every `J(xˢ)` is shown invertible.

17. **Secant convergence (footnote 2).** The book only says "under suitable conditions". The
    conditions used are: `f′` Lipschitz and `|f′| ≥ m > 0` near the zero (`eq_15_11_converges`).
    The superlinear order `(1 + √5)/2` is not formalised.

18. **Algorithm 15.4.1.** The update formulas `B = pC + (1 − p)A` and `C = pB + (1 − p)D` are read
    with the step's own sequential replacements (the `C` in the first is the new `C`, i.e. the old
    `B`); so read they reproduce the golden points (`algorithm_15_4_1_golden`). Single-peaked is
    taken as strictly increasing then strictly decreasing (`SinglePeaked`).

19. **Algorithm 15.4.4.** Chromosomes are counted from `0`; the shares `p(i)` are any nonnegative
    numbers adding to one (`algorithm_15_4_4_prob`).

20. **Not formalised, beyond the text and deferred** (proposal decision 5): superlinear convergence
    of Broyden's method (DS Thm 8.2.2), global convergence of line-search methods (DS Thm 6.3.3,
    hence of damped Gauss–Newton), Theorem 15.4.1 (local superlinear convergence of BFGS) and
    Powell's global convergence theorem for BFGS.
