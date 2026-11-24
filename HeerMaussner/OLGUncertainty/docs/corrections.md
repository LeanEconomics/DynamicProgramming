# Corrections and departures: Heer and Maußner Chapter 11

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer,
2024), Chapter 11, OLG Models with Uncertainty, pp. 627–724. Lean names are relative to
`HM.OLGUncertainty`. Every book item is located in the [source map](source-map.md).

## Corrections

1. **(11.53b), p. 679: the growth factor is on the wrong side.** The Euler equation is printed as
   `((1 + g_A)c̃^s_t)^{γ(1−η)−1}(1 − l^s_t)^{(1−γ)(1−η)} = βφ^sE_t{[1 + (1 − τ^k)r_{t+1}]
   (c̃^{s+1}_{t+1})^{γ(1−η)−1}(1 − l^{s+1}_{t+1})^{(1−γ)(1−η)}}`. Dividing the Euler equation in
   levels by `A_t^{γ(1−η)−1}` with `c_t = A_tc̃_t` and `c_{t+1} = (1 + g_A)A_tc̃_{t+1}` puts the factor
   on next period's consumption: `c̃^{γ(1−η)−1}(1 − l)^{(1−γ)(1−η)} =
   βφ^sE{[1 + (1 − τ^k)r′]((1 + g_A)c̃′)^{γ(1−η)−1}(1 − l′)^{(1−γ)(1−η)}}` (`eq_11_53b`), consistent
   with (11.36) and A.12. The printed form is not equivalent when `g_A ≠ 0` and `γ(1 − η) ≠ 1`
   (`eq_11_53b_printed_counterexample`).

2. **p. 700: the corner test is reversed.** The text evaluates (11.60) at `k̃′ = 0` and states "If
   `rf(z̃) < 0`, we know that `k̃′ = 0`." The slope of the objective in `k̃′` is a positive multiple
   of `−rf`, so `rf(0) < 0` means that saving a little raises the objective: `k̃′ = 0` is then not
   optimal (`p700_negative_residual_not_corner`; a concrete retiree with the utility (11.3) at
   `γ = 1/2`, `η = 3`: `p700_corner_test_counterexample`). The correct test is `rf(0) ≥ 0`, which
   implies the corner for a concave objective (`p700_corner_test_corrected`).

3. **(11.54), p. 683: the cohorts must be sorted by wealth.** With `S_s` accumulated in age order,
   as written, (11.54) need not be a Gini coefficient: two equal cohorts with holdings `(1, 0)`
   (the older poorer, as after the wealth peak) give `−1/2` (`eq_11_54_by_age_counterexample`).
   In general (11.54) equals `Σ_{j<s}μ^sμ^j(k^s − k^j)/S_T` (`eq_11_54_signed`); after sorting by
   `k^s` it is the Gini coefficient `ΣΣμ^sμ^j|k^s − k^j|/(2S_T)` and nonnegative
   (`eq_11_54_sorted`, `eq_11_54_nonneg`).

4. **p. 641: the grid end points.** The grid `ln Θ` is said to range over `±mσ_{y¹}` with `m = 1`
   and `σ_{y¹} = 0.38`, but the printed end points `±0.7576` are the unconditional standard
   deviation `σ_ξ/√(1 − ρ²)` of (11.24) for `ρ = 0.96`, `σ²_ξ = 0.045` (`p641_grid_halfwidth`).

5. **p. 641: the initial distribution `ν(θ)`.** The printed `(0.1783, 0.2010, 0.2413, …)` is
   reproduced by binning a normal distribution with *variance* `0.38` (standard deviation `0.616`)
   on the grid; with standard deviation `σ_{y¹} = 0.38` as stated on p. 640 the bins are
   `(0.067, 0.242, 0.382, …)` (checked numerically in `notes/scratch/ch11_checks.py`; the normal
   distribution function values are not exact arithmetic, so no Lean theorem).

6. **(11.25), p. 641: an entry of the Tauchen matrix.** Every Tauchen matrix of Algorithm 16.4.1
   is centro-symmetric (`hmTauchen_centrosymmetric`, from the symmetry of the normal distribution
   function `stdNormalCdf_neg` and of the grid, `tauchen_centrosymmetric`), so the first and last
   entries of the middle row of a five-state matrix are equal. The printed row 3,
   `(0.0037, 0.1823, 0.6281, 0.1823, 0.0033)`, is not a Tauchen matrix for any parameters
   (`eq_11_25_printed_not_tauchen`); the computed last entry is `0.0037` (the printed row sums to
   `0.9997`).

7. **p. 667: the spacing of the accumulated-earnings grid.** An increase of labour by
   `Δl = 0.02` raises `x̃` at age 41 by `ε(s, e, θ)wΔl/40 = 0.3679 · 0.02/40 = 1.8395·10⁻⁴`, not
   `4.60·10⁻⁵`. The stated `n_x = 16,310` on `[0, 3]` matches the former (`3/1.8395·10⁻⁴ ≈
   16,309`); the printed spacing would need more than `65,000` points (`p667_spacing`).

8. **p. 706: the number of grid points.** `70 × 2 × 2 × 50 × 2 × 7 = 196,000`, not `28,000`
   (`p706_grid_count`).

9. **(11.21), p. 637: the lower limit of the bequest sum.** The sum starts at `s = 2`; Appendix
   A.10 (Chapter 10's `appendix_10_bequests`) and (11.45) sum from age one, since one-year-olds
   also die after saving: `B̃eq/(1 + g_A) = Σ_{s=1}^{T}Σ(1 − φ^s)ã′f` (`eq_11_21`). The printed sum
   omits `(1 − φ¹)Σã′(1, ·)f(1, ·)` (`eq_11_21_printed_misses_age_one`), positive at the book's own
   example (`φ¹ = 0.9992`, `ã′ = 0.008365`, measure `0.002129`; `p653_age_one_bequest_pos`).

10. **p. 690: the quarterly persistence.** The quarterly TFP persistence is given as `ρ_Z = 0.96`,
    but the annual value `0.815` is `0.95⁴ = 0.8145`, and Example 11.3.1 and A.13 use `0.95`;
    `0.96⁴ = 0.8493` (`p690_quarterly_rho`, `appendix_13_values`).

11. **A.13, p. 720: an intermediate line.** `var(ε^q(1 + ρ_q + ρ_q² + ρ_q³))` is not the variance
    of `ε_T = ρ_q³ε₁ + ρ_q²ε₂ + ρ_qε₃ + ε₄` (`appendix_13_intermediate_line_wrong`); the final
    formula `(1 + ρ_q² + ρ_q⁴ + ρ_q⁶)σ_q²` is right (`appendix_13_law`).

12. **A.11, p. 715: net versus gross earnings.** The sequence problem accumulates net earnings
    `(1 − τ^l − τ^p)ȳeθAwl`, whereas (11.4), (A.11.1) and (A.12.1d) accumulate gross earnings; the
    two differ whenever `τ^l + τ^p ≠ 0` (`appendix_11_net_earnings_differs`). The Lean results use
    gross earnings (`accEarn`, `eq_A_12_1d`).

13. **p. 705: the order of `ω_K`.** Read in the order of (11.63), the printed
    `ω_K = (0.0412, 0.0175, 0.9251, −0.0070)` sends every `K̃ ∈ [1.456, 2.184]` in good times to
    `K̃′ < 1.456` (`p705_omegaK_printed_inconsistent`), contradicting the statement that the
    simulated capital always stays in `[1.456, 2.184]`. With the second and third entries swapped
    both regime fixed points (`≈ 1.73`, `≈ 2.05`) lie in that interval
    (`p705_omegaK_swapped_consistent`). Moderate confidence about the intended order; the same
    question arises for `ω_L` and footnote 87.

14. **(11.60), p. 700: the growth factor in the Euler residual.** The residual
    `u_c(c̃, l) − βφ^sE[u_c(c′, l′)](1 + (1 − τ^k)r)` is the Euler equation (11.36) only if
    `c′ = (1 + g_A)c̃′`, i.e. next period's consumption in units of current productivity
    (`eq_11_60_iff`, by the homogeneity `uc_homogeneous`). With detrended `c̃′`, as the surrounding
    text (interpolating the stored `c̃′`) suggests, the factor `(1 + g_A)^{γ(1−η)−1}` of (11.36) is
    missing (`eq_11_60_detrended_reading_counterexample`).

15. **p. 702: the lottery and linearity.** The text says the mean of the discretised distribution
    coincides with the exact one "only if `k̃′` were a linear function of `k̃`". The lottery step
    itself preserves the mean exactly for every policy (`lottery_mean_exact`, with the two-point
    lottery `linLottery_mean`); the remark can only concern the approximation of a continuous
    distribution by grid masses.

16. **p. 642 versus p. 672: the replacement rate.** The average replacement rate with progressive
    pensions is `50.5%` on p. 642 and `53%` on p. 672 (model output; not formalised).

17. **Minor slips, recorded only.** p. 649: "`θ₄ = 0.378`" is `ln θ₄` (`θ₄ = 1.4605`); p. 670:
    "32 minutes:47 seconds" against Table 11.3's `31:47`; p. 678: 41 minutes against "32 minutes"
    on p. 691; p. 692: US `s_Y` "2.25%" against Table 11.5's `2.23`; p. 701 cites Section 13.5.1
    for the modified Newton method (Section 15.3.2); p. 706 calls the policy step "Step 4"
    (Step 3); (11.24) writes `ζ` for the innovation then `ξ`; (11.19) writes `τ^{kr}`; (11.52)
    writes `τ^L`; the last display of A.12 drops `e` from `ȳ^seθw`.

## Departures

18. **Differentiability of the value function (A.12, (11.36), (11.38)).** The book differentiates
    `ṽ` in `(ã, x̃)` without justification; under the borrowing limit and the earnings-indexed
    pension concavity is not automatic. The first-order conditions (`appendix_12_foc_c`,
    `appendix_12_foc_l`) assume Fréchet differentiability of the continuation at the chosen
    `(ã′, x̃′)` and an interior local maximum; the envelope step assumes differentiability of `ṽ`
    (`appendix_12_envelope`) or its concavity, from which differentiability follows by
    Benveniste–Scheinkman (`appendix_12_envelope_concave`, via Miao's `theorem_4_10`). Proved
    instances: the terminal value (`appendix_12_envelope_terminal`), an interior optimum of the
    retiree at `T − 1` with a differentiable continuation (`appendix_12_instance_retiree`), and
    the differentiable retirement continuation with the pension schedule (11.26) inside a bracket
    (`appendix_12_instance_pension`).

19. **Expectations.** Expected continuation values are finite weighted sums over `θ′`
    (`eq_11_36`, `eq_11_60_iff`); the recursive form (A.11.1) is proved along any realised path
    (`appendix_11_recursive`), which suffices because the expectation is linear.

20. **Krusell–Smith for the OLG model.** The equilibrium of Algorithm 11.3.1 is stated as a fixed
    point of the regression update for a fixed simulated shock path (`ksOLGUpdate`,
    `ksOLGEquilibrium`); the household problem and the simulation enter as the map `sim` from
    coefficients to aggregate paths. The regime-dummy laws (11.63)–(11.65) are handled as regime-wise
    OLS (`ksRegimeOLS`), which gives the same coefficients as the saturated dummy regression. The
    `R²` stopping test of Step 7 and the existence of a fixed point are not formalised (the book
    claims neither).

21. **Labour supply bounds.** (11.35) is clipped to `[0, l_max]` on p. 649 but only at `0` in
    (11.61a); both are proved as Kuhn–Tucker solutions of the static labour problem
    (`eq_11_35_constrained`, `eq_11_61a`), stated for the logarithm of the Cobb–Douglas index,
    which `u` transforms monotonically (`cdUtil_index_strictMono`).

22. **The log-normal earnings process (p. 640).** "The log efficiency of subsequent agents will
    continue to be normally distributed" is proved under the assumption that each innovation is
    independent of the current log productivity (`p640_lognormal_preserved`).
