# Corrections and departures: Heer and Maußner Chapter 7

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer,
2024), Chapter 7, Discrete State Space Value Function Iteration, pp. 369–409. Lean names are
relative to `HM.ValueFunctionIteration`. Every book item is located in the
[source map](source-map.md).

## Corrections

1. **p. 377, policy evaluation.** "Then, we set `v¹ = [Iₙ − βQ¹]u¹`": the inverse is missing; the
   line above has the right formula `v = [I − βQ]⁻¹u` (`eq_7_3`). With `n = 1`, `h = id`, `u = 1`,
   `β = 1/2` the printed vector is `1/2`, which does not solve (7.3), whose solution is `2`
   (`pi_printed_v1_counterexample`).

2. **p. 385, the Gauss–Hermite grid width.** From the bounds `±√2σ_εx̄/(1 − ρ_z)` (proved to be
   the exact condition, `stoch_gh_grid_condition`) the width is `2√2σ_εx̄/(1 − ρ_z)`, not the
   printed `2√2σ_εx̄` (`stoch_gh_width_printed`), and relative to `σ_z = σ_ε/√(1 − ρ_z²)` it is
   `µ = 2√2x̄√(1 − ρ_z²)/(1 − ρ_z)` (`stoch_gh_mu`), not `2√2x̄√(1 − ρ_z)/(1 − ρ_z)`. The text's
   value `µ ≈ 18` at `ρ_z = 0.82`, `x̄ = 2.02` matches the corrected formula (`18 < µ < 18.5`,
   `stoch_gh_mu_value`); the printed formula gives `µ < 14` (`stoch_gh_mu_printed_value`). The
   corrected `µ` is increasing in `ρ_z` on all of `(−1, 1)` (`stoch_gh_mu_strictMonoOn`).

3. **p. 387, the initial value function.** "`V⁰ = (I − βP′)⁻¹U`" does not conform (`I` is
   `m × m`, `U` is `n × m`). The equations `v⁰ᵢⱼ = uᵢⱼ + β∑ₗ p_{jl}v⁰ᵢₗ` are equivalent to
   `V⁰ = U(I − βP′)⁻¹` (`eq_V0`). Even for square `U` the printed order fails: with the swap chain
   and `U = [[1, 0], [0, 0]]`, `β = 1/2`, `(I − βP′)⁻¹U` does not solve the equations
   (`V0_printed_counterexample`).

4. **p. 392, continuity of the spline-reduced LP.** The printed conditions `a_{l,j} = a_{l+1,j}`
   and `b_{l,j}K_{l,l+1} = b_{l+1,j}K_{l,l+1}` force neighbouring pieces to be the same line
   whenever `K_{l,l+1} ≠ 0` (`lp_spline_printed_forces_equal`), collapsing the spline to one
   linear function. Continuity at the joint is `a_{l,j} + b_{l,j}K_{l,l+1} =
   a_{l+1,j} + b_{l+1,j}K_{l,l+1}` (`lp_spline_continuity_iff`); the pieces `K` and `2K − 1` join
   continuously at `1` but violate the printed conditions (`lp_spline_printed_counterexample`).

5. **p. 375, Algorithm 7.2.1 (binary search).** (a) As printed, the test of Step 4 comes after
   Step 3, so for `n = 2` the interval stays `(1, 2)` forever
   (`algorithm_7_2_1_printed_loops_two`), and for `n = 3` with `f(x₃) > f(x₂)` it stays `(2, 3)`
   forever (`algorithm_7_2_1_printed_loops_three`); this case occurs for strictly concave `f`
   (`algorithm_7_2_1_printed_loops_three_concave`). For `n ≥ 4` the printed algorithm stops and
   is correct (`algorithm_7_2_1_printed_correct`). The corrected algorithm tests before Step 2 and
   chooses the best of the at most three remaining points; it terminates for every `n ≥ 1` and
   returns a maximiser of every concave sequence (`bsSearch`, `algorithm_7_2_1_correct`).
   (b) "needs at most `log₂(n)` steps" fails for `n = 7`: the concave `−(i − 3)²` needs three
   passes and `log₂ 7 < 3` (`algorithm_7_2_1_kremer_counterexample`). The correct bound is `k`
   passes when `n − 2 ≤ 2ᵏ`, i.e. `⌈log₂(n − 2)⌉ ≤ ⌈log₂ n⌉` (`algorithm_7_2_1_log_bound`), and at
   least `k` when `2ᵏ ≤ n − 2` (`bsSteps_ge`). (c) "instead of 1000 function evaluations, a binary
   search requires no more than 13": for `n = 1000` there are 9 or 10 passes with two evaluations
   each (`algorithm_7_2_1_thousand`), so the 13 bounds passes, not function evaluations.

6. **p. 373, the stopping rule.** "If `‖v^{s+1} − v^s‖∞ < ε(1 − β)`, then the error in accepting
   `h^s` and `v^s` as solution is smaller than `ε`." True for `v^s` (`stopping_rule_value`; even
   `‖v^{s+1} − v*‖ < βε`, `stopping_rule_next`). For the greedy policy `h^s` only
   `‖v_{h^s} − v*‖ ≤ 2βε/(1 − β)` holds (`stopping_rule_policy`, from
   `(1 − β)‖v_σ − v*‖ ≤ 2β‖v − v*‖`, `stopping_rule_greedy_loss`), about `500ε` at `β = 0.996`.
   In a two-state MDP with `β = 3/4`, `v = (2, 2)` passes the test with `ε = 3` while a `v`-greedy
   policy loses `3 = ε` (`stopping_rule_policy_counterexample`).

7. **pp. 379 and 381, the MPI parameter.** The set-up says "Modified policy iteration uses
   `k = 20`", but p. 381 says that `k = 20` needs over 1,200 iterations and that `k = 30` "was
   used to compute the solutions presented in the table". (Inconsistency in the text; no
   theorem.)

8. **p. 395, MPI speed-up factors.** "a factor of more than 5 in GAUSS code and more than 6 in
   MATLAB": from Table 7.3 (`n = 1,000`, methods 3 and 4) the factors are
   `9346.36/1354.87 > 6.8` (GAUSS) and `4355.14/778.73 < 5.6` (MATLAB); the MATLAB claim is false,
   the labels are swapped (`table_7_3_mpi_factors`).

9. **p. 396, cubic interpolation.** "Cubic interpolation achieves a factor of over 322": from
   Table 7.4 the factor is `3.815·10⁻²/1.183·10⁻⁵ > 3200` (`table_7_4_cubic_factor`), ten times
   the printed figure.

10. **p. 400, the capping trick (7.16).** (a) "Without the constraint, the optimal strategy is to
    choose `K₁` … since `C = Z_jKᵢ^α − δK₁`": consumption is `Z_jKᵢ^α + (1 − δ)Kᵢ − K₁` (slip, no
    theorem). (b) "This indeed imposes the constraint" and "the algorithm does not pick capital
    stocks that violate the constraint" are not guaranteed. The capped return is
    `u(min(y, y + (1 − δ)K − K′))` (`irr_cappedC_eq_min`): it equals the constrained return on the
    feasible set (`irr_capped_eq_on_feasible`), and below `(1 − δ)K` it models free disposal of
    capital. If the continuation value is increasing and the grid contains `(1 − δ)Kᵢ`, the
    capped and the constrained problems have the same value, and with a strictly increasing
    continuation value only feasible maximisers (`irr_capped_correct`). Without that grid point
    both claims fail even for a strictly increasing continuation value
    (`irr_capped_counterexample`: grid `{0, 1}`, `(1 − δ)K = 1/2`, the capped search picks `0`).
    With the book's own start `V⁰ = 0` the capped maximisers are exactly the grid points
    `K_k ≤ (1 − δ)Kᵢ` (`irr_capped_zero_value`): the selected `k*` with
    `K_{k*} ≤ (1 − δ)Kᵢ < K_{k*+1}` violates the constraint unless `K_{k*} = (1 − δ)Kᵢ`.

11. **Table 7.5, p. 404.** The linear-interpolation column reports `r_x = 0.45` for output,
    against `0.64` in every other column (and in Tables 5.3, 6.1, 6.5); almost certainly `0.64`.
    (Simulation output; no theorem.)

12. **Problem 7.2, part 2, p. 406.** With `u_t := U_tA_{t−1}^{η−1}`, the printed recursion
    `u_t = (c_t^{1−η}(1 − L_t)^{θ(1−η)} − 1)/(1 − η) + βa_t^{1−η}E_tu_{t+1}` is false because the
    constant `−1` does not scale: for `η = 2`, `L = 0`, `A_{t−1} = 2`, `c_t = 1` and no future the
    left side is `1` and the right side `0` (`problem_7_2_printed_counterexample`). Without the
    constant (or with `U` defined without it) the scaled recursion holds
    (`problem_7_2_scaling`). The printed Bellman equation also writes `E_tu(k_{t+1}, ε_{a,t+1})`
    for `E_tv(k_{t+1}, ε_{a,t+1})`.

13. **Problem 7.3, hint 1, p. 408.** "Assume that `r = 1/β`": with the budget `(1 + r)k`, a
    constant marginal utility of wealth requires `1 + r = 1/β`; `r = 1/β` would give
    `β(1 + r) = 1 + β > 1` (`problem_7_3_steady_rate`).

14. **Minor slips.** p. 374: "`u(F(N, Kᵢ) − K_j)`" should be `u(f(Kᵢ) − K_j)`. §7.3.6, p. 388: the
    row index `r = (i − 1)m + j` enumerates `V` row by row (`stoch_vec_index`: `finProdFinEquiv`),
    i.e. it is `vec V′`, whereas the vec operator of (12.20)–(12.21) stacks columns (the matrix
    `A` of (7.14) does stack columns, `vecCM`). (7.13): a closing parenthesis is missing in
    `u(Z_j, Kᵢ, K(i, j)`. p. 392: "`K = ⋃ᵢ Kᵢ`" should read `⋃ₗ K_l`. p. 377: "he matrix" for
    "the matrix".

15. **p. 377, the rate of modified policy iteration.** With the indexing of (7.4), `w¹ = v⁰` and
    `v¹ = w^{k+1}`, so `v¹ = T_{h¹}ᵏv⁰` (`eq_7_4`): `k` applications of the policy operator. Once
    the policy is optimal the error contracts by `βᵏ` (`mpi_rate_settled`), and in a one-state
    example the ratio is exactly `βᵏ > β^{k+1}` (`mpi_rate_counterexample`). The printed rate
    `β^{k+1}` is Puterman and Shin's for `k + 1` applications per step. (Their asymptotic result
    for policies near the optimum is beyond the text and deferred.)

## Departures

16. **Concavity on the grid (p. 374, footnote 4).** The book infers the strict concavity of
    `φ(K′) = u(f(K) − K′) + βv(K′)` from that of the continuous value function. The grid iterates
    `v^s` need not be concave sequences, so the library proves the grid facts under explicit
    hypotheses: `φ` is concave on an equally spaced grid when `v` is (`gridsearch_phi_concave`),
    and binary search is correct for every concave sequence, indeed for every sequence with a
    peak (`algorithm_7_2_1_correct`, `bsSearch_spec`). The monotone search restriction needs no
    concavity of `v` at all (`gridsearch_monotone_argmax`), so it is valid at every iteration.

17. **Feasibility.** The discrete problem needs every `Dᵢ` (and `D_{ij} ∩ K`) to contain a grid
    point; the book leaves this implicit. `ramseyMDP` and `stochMDP` take it as a hypothesis
    (`stoch_growth_feasible_nonempty` gives it when `K₁` is affordable).

18. **The LP constraints (7.14).** The book imposes the constraint for every `l = 1, …, n`; this
    is the problem in which every grid point is feasible, and `eq_7_14_solution` is stated for
    that case. For a general feasibility correspondence the constraints run over feasible `l`
    only (`IsLPFeasible`, `lp_vstar_unique_min`). The characterisation is proved for any positive
    weights, not only `c = 1`.

19. **(7.13) with interpolation.** The contraction property is proved for convex interpolation
    weights, which covers linear interpolation (`gridsearch_linInterp_convex`). Cubic-spline
    weights can be negative; the book makes no convergence claim for that case and none is
    formalised.

20. **Problem 7.1.** The envelope conditions are proved assuming the value function is
    differentiable at the state (the book's procedure of §1.3.3 assumes it too); the binding case
    also assumes nonnegative output `Zf(K) ≥ 0`. Leibniz's rule (footnote 13 of Problem 7.3) is
    proved for variable limits and an integrand not depending on `x`.
