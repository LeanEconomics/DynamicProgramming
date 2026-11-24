# Corrections and departures: Heer and Maußner Chapter 16

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer,
2024), Chapter 16, Difference Equations and Stochastic Processes, printed pp. 847–869. Lean names
are relative to `HM.DifferenceEquations`. Every book item is located in the
[source map](source-map.md).

## Printed errors

1. **Algorithm 16.4.2 (Rouwenhorst), Step 1, p. 866.** Printed: `y₁ = −σ_ε/√(1 − ρ²) = −σ_Y`.
   The text before the algorithm (p. 865) correctly places the `n` points on
   `√(n − 1)[−σ_Y, σ_Y]`; Step 1 drops the factor `√(n − 1)`. On the printed grid the chain's
   stationary variance is `σ_Y²/(n − 1)` (`algorithm_16_4_2_printed_grid_var`), strictly below
   `σ_Y²` whenever there are three or more states (`algorithm_16_4_2_printed_grid_wrong`); for
   `n = 3, 5, 9` it is a half, a quarter and an eighth of `σ_Y²`. With the corrected grid
   (`rwGridHM`) the chain matches the AR(1) (`algorithm_16_4_2_matches`,
   `algorithm_16_4_2_cond_var`).

2. **§16.2.3, p. 855, the boundary value problem.** Printed: "`cos(t)` is the solution to the
   boundary value problem `cos(0) = 1` and `cos(π) = −1`". Every `cos t + c sin t` solves
   `x'' + x = 0` with `x(0) = 1`, `x(π) = −1`, so the problem does not determine `cos`
   (`bvp_printed_not_unique`). The system version printed next, "`z₁(0) = 0` and `z₁(π) = −1`",
   has no solution at all (`bvp_printed_system_no_solution`). A boundary value problem that
   does single out `cos` is `x(0) = 1`, `x(π/2) = 0` (`bvp_cos_unique`).

3. **§16.4.2, p. 863, the rank argument.** Printed: "the matrix `I − P′` has rank `n − 1` (given
   that `P′` has rank `n`)". The rank of `P` is irrelevant: `rank(I − P′) = n − 1` holds exactly
   when the solutions of `(I − P′)π = 0` form a line, which is the case under the chapter's
   condition `Pᵏ > 0` (`rank_one_sub_transpose`, `stationary_signed_unique`), and then the
   bordered system is invertible (`statSystem_isUnit`, `statSystem_solution`). Counterexample:
   `P = I₂` has rank `2`, but `I − P′ = 0` has rank `0`, the bordered matrix is singular and
   both unit vectors are stationary (`rank_printed_counterexample`).

4. **§16.4.2, p. 863, the eigenvector.** Printed: "`π` is an eigenvector to the eigenvalue of one
   of the matrix `−P′`". It is an eigenvector of `P′` for the eigenvalue one
   (`stationary_iff_eigvec`, `eq_16_15`); for `−P′` the eigenvalue is `−1`
   (`eigvec_neg_transpose`).

5. **§16.4.2, p. 861, "it is possible to reach each state `j` in at least `k` steps from state
   `i`".** The condition `(Pᵏ)ᵢⱼ > 0` for all `i, j` says every state is reached in *exactly*
   `k` steps from every state. If the number of steps may depend on `(i, j)` the distribution
   need not converge: for the swap `[0 1; 1 0]` every state is reached from every state, yet
   `p⁽ᵗ⁾₀₀` alternates between `1` and `0` (`reach_counterexample`, from Miao's
   `theorem_3_1_3_counterexample`). The theorem is `markov_ergodic`.

6. **§16.5.2, p. 868, "`A` is the tridiagonal matrix".** The displayed `A` has the nonzero second
   codiagonals `λ`, so it is pentadiagonal (the book itself later says `dpbsv` uses the main and
   two upper codiagonals): `A_{ij} = 0` for `|i − j| > 2` (`hmA_pentadiagonal`), but
   `A_{13} = λ` (`hmA_entry_02`), nonzero for `λ ≠ 0` (`hmA_not_tridiagonal`).

7. **§16.5.2, p. 867, "Since this term equals the growth rate of the original series".** The term
   `(g_{t+1} − g_t) − (g_t − g_{t−1})` is the change in the growth rate of the *trend* `g`; it
   does not involve `y`. Counterexample: `y = 0`, `g = (0, 0, 1)` gives the term `1` while `y`
   has zero growth (`hp_penalty_not_series_growth`).

8. **§16.5.2, p. 869, "removes all cycles longer than 32 quarters leaving shorter cycles
   unchanged"** (quoted from Brandner and Neusser). As an exact statement this is false: for
   `λ > 0` the gain of the cyclical HP filter, `4λ(1 − cos ω)²/(1 + 4λ(1 − cos ω)²)`, lies
   strictly between `0` and `1` at every frequency `ω ∈ (0, π]` (`hp_gain_strict`), so no cycle is
   removed completely and none is left unchanged.

9. **§16.4.2, p. 862, the employment chain.** Printed: "The states of the respective Markov chain
   are `y₁ = e` and `y₂ = u` … `π₀₁` … is the probability that a randomly selected agent … is
   employed". The transition matrix `[p_uu p_ue; p_eu p_ee]`, Table 16.1 (`π_u`, `π_e`) and the
   Monte Carlo description (`y₀₂ = e`) all order the states `(u, e)`: `y₁ = u`, `y₂ = e`. The
   formalisation uses the matrix's order (`employment_stationary`, `table_16_1_u`,
   `table_16_1_e`).

10. **Minor slips.** §16.2.1, p. 851: "`y₂₀ = 0_{n₁×1}`" should be `0_{n₂×1}`; "`y₀` and hence
    `x₀ = My₀` converges" should be `y_t` and `x_t`; p. 850: "multiple Jordan blocks for the
    `k`-th eigenvector" should be eigenvalue; p. 849: "`a, x₀ ∈ C0`" should be `ℂ`. Tauchen text,
    p. 864: "upper end point … `y_m = λσ_Y`" should be `y_n`
    (`algorithm_16_4_1_grid`), and "the probability for `y` to lie in `[yᵢ − dy, yᵢ + dy]`"
    should be `[y_j − dy, y_j + dy]` (Algorithm 16.4.1 itself is right:
    `algorithm_16_4_1_first`, `algorithm_16_4_1_mid`, `algorithm_16_4_1_last`); p. 860 and
    p. 865 write the row sum and the output vector with `m` for `n`. §16.2.3, p. 855: the basin
    is written as the set of orbits `{x_t | lim x_t = x*}`; it is the set of initial points
    (`basinOf`); the shooting map "`g : x₀ ↦ g(fᵀ(x₀) − x_T)`" is circular, the residual is
    `fᵀ(x₀) − x_T` (`shootResidual`). In the AR(2) rewrite (p. 860) the innovation of the first
    equation is `ε_{t+1}` (`eq_16_13_companion`).

## Departures in the formalisation

11. **Local asymptotic stability without Hartman–Grobman (§16.2.2, p. 852).** The book derives
    "all eigenvalues of `J(x*)` inside the unit circle ⇒ `x*` locally asymptotically stable"
    from Theorem 16.2.2 for `C¹` diffeomorphisms. It is proved directly
    (`local_stable_of_jacobian`, `isLocAsympStable_of_jacobian`, `ball_subset_wsLoc`) for any
    map differentiable at `x*`: some iterate `fᵐ` contracts near `x*`. No `C¹` hypothesis and no
    invertibility are needed. Theorem 16.2.2 (Hartman–Grobman) and Theorem 16.2.3 (the stable
    manifold theorem) are beyond the text and deferred.

12. **Ergodicity (§16.3.1, p. 857).** The book gives no definition. The consistency results
    (16.6)–(16.10) are proved for processes `Y_t = f(θᵗω)`, `X_t = h(θᵗω)` with `θ` ergodic and
    measure preserving and `f, h ∈ L²` (`sampleMean_consistent`, `sampleCov_consistent`,
    `sampleAutocov_consistent`, `sampleAutocorr_consistent`, `sampleCorr_consistent`), using
    Miao's Birkhoff theorem; these processes are strictly stationary
    (`ergodic_process_stationary`). For iid processes the strong law gives the mean
    (`sampleMean_iid_consistent`).

13. **VAR(1) covariance stationarity (16.11), p. 859.** "This process is covariance stationary
    if all eigenvalues of `A` are within the unit circle" holds when `Y₀` has the stationary
    first and second moments; from an arbitrary `Y₀` the moments only converge to them
    (`var_mean_tendsto`). Proved as `eq_16_11_covStationary` with innovations `ε_t = Sη_t`, `η`
    a martingale difference sequence with identity conditional covariance (Miao's model), so
    `Σ_ε = SSᵀ`.

14. **Rouwenhorst for negative `ρ`.** AKMM's `rouwenhorst_matches_ar1` assumes `ρ ≥ 0`; the book's
    `ρ ∈ (−1, 1)` is covered (`algorithm_16_4_2_matches`). The conditional variance `σ²`
    (Kopecky–Suen, cited on p. 865) is proved here (`algorithm_16_4_2_cond_var`).

15. **Indexing.** Time series and grids are indexed from `0` (the book from `1`); the HP matrix
    `K` is `(T − 2) × T` with row `k` in columns `k, k + 1, k + 2`.
