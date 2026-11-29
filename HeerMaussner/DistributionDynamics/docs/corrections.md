# Corrections and departures: Heer and Maußner Chapter 9

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer,
2024), Chapter 9, Dynamics of the Distribution Function, pp. 485–542. Lean names are relative to
`HM.DistributionDynamics`. Every book item is located in the [source map](source-map.md).
Printed formulas were checked against the page images (pp. 492, 508).

## Corrections

1. **(9.5), p. 487 (also Example 9.3.1, Example 9.4.1 and (9.38)): the inverse policy.** The law
   of motion is written with the inverse `a′⁻¹(ε, a′)` of the policy, which is assumed to exist.
   With a binding borrowing limit the policy is flat and has no inverse. The general statement is
   the push-forward `f′(ε′, a′) = Σ_ε π(ε′|ε) Σ_{a : a′(ε, a) = a′} f(ε, a)` (`dd_push`), which
   preserves nonnegativity, mass and gives `K′` as the mean of the chosen assets
   (`eq_9_5_nonneg`, `eq_9_5_mass`, `eq_9_5_mean`); the printed form holds for strictly increasing
   policies at points in their range (`eq_9_5`).

2. **Example 9.3.1, p. 490, against p. 492 and (9.4): the tax base.** The example sets
   `T = τ(wL + rK)`; p. 492 and (9.4) use `τK^αL^{1−α} = τY`. Since `wL + rK = Y − δK`
   (`ex_9_3_1_factor_income`, `ex_9_3_1_tax_base`), the two budgets give different tax rates
   whenever `δK > 0` (`ex_9_3_1_tax_rates_differ`). The same base `τ(wL + rK)` appears in (9.23d).

3. **p. 492: unemployment benefits.** Printed `b = ζ(1 − τ)w = ζ(1 − τ)(1 − α)(K/L)^{−α}`; the
   wage of Example 9.3.1 is `(1 − α)(K/L)^α`. The printed expression equals `ζ(1 − τ)w` only when
   `K = L` (`p492_b_printed`). The budget-balancing `τ` and `b` are `p492_tax_closed_form`.

4. **p. 493: cross-reference.** "the value of the endogenous replacement rate computed in
   Example 9.3.1 implying `ζ = 25.88%`" should refer to Example 8.4.1 (in Example 9.3.1 the
   replacement rate is an input). No theorem.

5. **Footnote 11, p. 494: the stability condition.** "`γ₁ = 0.969` which fulfills the stability
   condition `γ₁ < 1`": the law (9.12) converges to `K̄` from every `K₀ ≠ K̄` iff `|γ₁| < 1`
   (`eq_9_12_converges_iff`); `γ₁ = −2 < 1` diverges (`fn11_stability_printed`). The identity
   `γ₀ = (1 − γ₁) ln K̄` is correct (`fn11_intercept`).

6. **Footnote 21, p. 508: recovering `p_{ZZ′}` from `Γ`.** "`p_{Z^gZ^g}` is equal to the sum of
   the elements in the upper left `2 × 2` submatrix of `Γ`." The four elements sum to `2p_{ZZ′}`
   (`fn21_block_sum`), so the statement is false whenever `p_{ZZ′} ≠ 0` (`fn21_printed`); with
   (9.28) the block sums to `1.6`, not `0.8`. `p_{ZZ′}` is the sum of either row of the block
   (`fn21_row`).

7. **p. 510: the initial capital stock.** The text computes it from "`1/β − δ = α(L/K)^{1−α}`".
   The steady-state Euler equation `β(1 + r) = 1` with `r = α(L/K)^{1−α} − δ` gives
   `1/β − 1 + δ`; both can hold only if `δ = 1/2` (`p510_initial_K_printed`). With `α = 0.36`,
   `β = 0.96`, `δ = 0.1`, `L = 0.95` the printed rule gives `K < 0.95` (about `0.21`), the correct
   one `K > 2.4` (about `4.08`, close to the simulated `K̄ = 4.30`) (`p510_initial_K_values`).

8. **(9.27b), p. 513: Den Haan's `n`-period forecast.** Printed
   `K̃_{t′+n} = γ₀^x + γ₁^x ln K̃_{t′+n−1}` if `Z_{t′+n} = Z^x`. Two errors: (i) the left side must
   be `ln K̃_{t′+n}`: read literally the recursion gives `K̃ = ln K` under an exact law, and
   `ln K < K` for all `K > 0` (`eq_9_27b_printed_lhs`); (ii) for the first step to be the one-step
   forecast `K̂_{t′+1} = H(K_{t′}, Z_{t′})` defined on p. 512, the regime must be
   `Z_{t′+n−1}`; with the printed index the first step differs when the regime switches
   (`dh_printed`, `eq_9_27b_printed_index`). Corrected: `dh_tilde`, `eq_9_27a`, `eq_9_27b`,
   `eq_9_27_one_step`. The text's claim that errors accumulate but level off (p. 515) is
   `dh_error_bound`, `dh_error_le`, `dh_bound_saturates`.

9. **p. 513: the good-times employment matrix.** `Γ(ε′|Z^g, Z^g) = [0.9615 0.0385; 0.9581 0.0492]`:
   the second row sums to `1.0073` (`ks_good_row_printed`). The stated `u_g = 3.86%` is the
   ergodic rate with `p_ue = 0.9581`, i.e. `p_uu = 0.0419` (`ks_ug`); `p_uu = 0.0492` (so
   `p_ue = 0.9508`) would give `u_g > 3.89%` (`ks_ug_printed`). The bad-times matrix and
   `u_b = 10.73%` are correct (`ks_ub`). The corrected four-state chain is stochastic and
   satisfies (9.24) (`ks_chain_stochastic`, `ks_chain_restriction`).

10. **(9.35), p. 520: the employment matrix without business cycles.** Printed
    `[0.5000 0.5000; 0.9565 0.0435]` with the ordering `[p_uu p_ue; p_eu p_ee]` of (9.34) has
    stationary unemployment `0.9565/1.4565 > 65%` (`eq_9_35_printed`). The second row must be
    `0.0435 0.9565` (as on p. 493), giving the stated 8% (`eq_9_35_corrected`).

11. **(9.36), p. 520: rounding.** The matrix is row-stochastic (`eq_9_36_stochastic`), and its
    exact stationary distribution gives `u_g ∈ (4.28%, 4.285%)` and `u_b ∈ (11.775%, 11.78%)` as
    stated (`eq_9_36_stationary`). Two rounding remarks: the bad-to-bad block of row 3 sums to
    `0.8813 + 0.0563 = 0.9376`, the other rows' persistence blocks to `0.9375`; average
    unemployment is `8.03%`, not exactly the 8% target (`eq_9_36_stationary`).

12. **p. 533: `π₁(ε′|ε)`.** Printed first row `(0.9033, 0.09067)` sums to `0.99397`. The stated
    ergodic employment `0.8612` and unit row sums need `p_eu = 0.0967` (`0.6/0.6967 ∈ (0.8612,
    0.8613)`); `p_eu = 0.09067` would give more than `0.868` (`p533_pi1_printed`).

13. **(9.46), p. 531: data rounding.** Row 2 of the five-year matrix sums to `0.99`; the others to
    one (`eq_9_46_row_sums`).

14. **p. 534: the initial interest rate.** "the steady-state capital stock ... as implied by
    `1/β = 1 + r − δ`": in (9.43) `r` is already net of depreciation, so the representative-agent
    steady state is `1/β = 1 + r`; the two agree only if `δ = 0` (`p534_euler_printed`).

15. **pp. 529 and 534: notation for employment.** p. 529 defines `N_i(Z)` as the *number* of
    employed type-`i` households and `L(Z) = Σᵢ ζᵢh(Z)Nᵢ(Z)`; Table 9.1 and p. 534 use `N_i(Z)` as
    employment *rates* with `N(Z) = Σᵢ µᵢζᵢh(Z)Nᵢ(Z)`. The formulas agree with `number = µᵢ ×
    rate`. The history independence of `N_i(Z)` under the four calibration conditions is
    `castaneda_within`, `castaneda_gb`, `castaneda_bg`, `castaneda_employment_constant`.

16. **Problem 9.2, p. 541: `η_t ∼ N(0, 0.01)`.** Read as variance `0.01` (`σ = 0.1`); then
    `σ_Y² = 1/19` (`problem_9_2_2_variance`). Departure: the reading is ours.

17. **Problem 9.3, p. 542: the invariant distribution of `β`.** The printed
    `Π = [0.98 0.02 0; 0.01 0.98 0.01; 0 0.02 0.98]` has invariant distribution
    `(1/4, 1/2, 1/4)` (`problem_9_3_stationary`), not the stated `(0.1, 0.8, 0.1)`
    (`problem_9_3_printed_not_stationary`). In the family `[1 − a, a, 0; b, 1 − 2b, b; 0, a, 1 − a]`
    the invariant distribution is `(b, a, b)/(a + 2b)` (`problem_9_3_family`), so `b = a/8` is
    needed, e.g. middle row `(0.0025, 0.995, 0.0025)` (`problem_9_3_corrected`).

18. **Problem 9.4, p. 542: citation.** The problem cites İmrohoroğlu (1989b); §9.5.1 presents
    İmrohoroğlu (1989a). No theorem.

19. **Problem 9.5, p. 542: the modified matrices.** Read literally,
    `π((ε′, Z^g)|(ε, Z^b)) = π((ε′, Z^b)|(ε, Z^b))` makes each `(ε, Z^b)` row of the joint matrix
    sum to `2π(Z^b|Z^b) = 1.9444` (`problem_9_5_printed`). We read it as equal employment
    transitions conditional on `(Z, Z′)`; then unemployment after a switch is
    `u q_uu + (1 − u)q_eu` (`problem_9_5_recursion`), a function of current employment, and from
    `u_b` it stays at `u_b ≠ u_g` (`problem_9_5_not_function_of_Z`), as the problem states.

## Departures

20. **Distributions on a finite grid.** The state `F` is a measure; the chapter's algorithms work
    with grid distributions, and so do we (`dd_push`, `dd_aggK`, the lottery kernel of Ch 8). The
    household problem is formalised with grid choices (`pb_T`); golden-section search and
    interpolation in `a′` are not modelled, interpolation in `K` is (`pb_interpKernel`).

21. **The Krusell–Smith equilibrium.** As the book defines it, the equilibrium of Algorithms
    9.3.1 and 9.4.1 is a fixed point of the coefficient update for a FIXED simulated shock path
    (`Miao.IncompleteMarkets.bw_ksUpdate`, `bw_ksConsistent`). We prove that an exact law is a
    fixed point with `R² = 1` (`alg_9_3_1_consistent_of_exact`, `alg_9_4_1_consistent_of_exact`,
    instance `alg_9_3_1_fixed_point_instance`), and that a fixed point need not be an exact law
    (`ks_fixed_point_not_exact`), which is the reason for Step 8.

22. **Matrix roots, (9.47) and footnote 44.** Mathlib has no real functional calculus for
    non-symmetric matrices. The root `VD^{1/m}V⁻¹` is treated for diagonalisable matrices with
    nonnegative eigenvalues, the case of (9.46): `Rᵐ = P` (`eq_9_47_root_pow`) and unit row sums
    are inherited (`eq_9_47_root_rowsum`). Footnote 44 clips negative entries; we prove that the
    root of a stochastic matrix can have a negative entry (`fn44_root_negative`) and that the
    clipped, renormalised matrix is then not a root (`fn44_clipped_not_root`). The size of the
    error for (9.46) is numerical and not formalised.

23. **Convergence claims added.** The book states no convergence result for Step 4 of
    Algorithms 9.3.1/9.4.1 or for Algorithm 9.3.2. We prove that the Bellman operator with
    interpolation weights is a `β`-contraction (`alg_9_3_1_step4_contraction`), that the
    backward induction is uniquely determined (`alg_9_3_2_step4_unique`), and that the damped
    price-path update converges when the guess-to-simulation map is a contraction
    (`ps_damp_converges`).
