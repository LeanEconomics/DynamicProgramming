# Corrections and departures: Heer and Maußner Chapter 4

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods
and Applications*, 3rd edition (Springer, 2024), Chapter 4, Perturbation Methods: Model
Evaluation and Applications, printed pp. 155–230. Lean names are relative to
`HM.PerturbationApplications`. Every book item is located in the [source map](source-map.md).

## Printed errors

1. **The filter rule, p. 162.** Printed: `s_Y(ω) = |h(e^{−iω})|²s_X(ω)` for `x_t = h(L)y_t`. The
   preceding display gives `s_X = h(e^{−iω})s_Yh(e^{iω}) = |h(e^{−iω})|²s_Y`: the roles of `X`
   and `Y` are reversed (`eq_4_14_filter`). For unit white noise `y` and `x_t = 2y_t` the printed
   rule would require `s_Y = 16s_Y` with `s_Y = 1/(2π) ≠ 0` (`eq_4_14_printed_false`).

2. **(4.27), p. 171.** Printed:
   `plim Σᵢc_kⁱ = γ_k − Σ_{s=1}^{T−1−k}(T − 1 − k)γ_{k−s}/((T − k)(T − 1 − k)) −
   Σ_{s=1}^{T−1−k}γ_{k+s}/((T − k)(T − 1 − k))`. The correct expectation of the short-sample
   covariance (4.25c) is `E c_k = γ_k − Σ_{s=1}^{n−1}(n − s)(γ_{k+s} + γ_{k−s})/(n(n − 1))`,
   `n = T − k` (`eq_4_27`, via `eq_4_26` and `double_sum_diff`): the weight of both `γ_{k−s}` and
   `γ_{k+s}` is `T − k − s` (as in the book's own previous display). For the AR(1) covariances
   `γ_m = (1/2)^{|m|}/(3/4)` with `T = 3`, `k = 0` the correct value is `7/9` and the printed
   formula gives `5/6` (`eq_4_27_printed_false`); both differ from `γ_0 = 4/3`
   (`eq_4_27_biased`). The left-hand side `Σᵢ plim c_kⁱ` should read `plim (1/N)Σᵢc_kⁱ`
   (`eq_4_27_plim`, strong law). (The book's intermediate display drops the diagonal products
   `x_ty_{t−k}` from `x̄ȳ` and also the corresponding part of the first term; the two omissions
   cancel.)

3. **Grand means, p. 171.** Claimed: replacing `x̄ⁱ, ȳⁱ` in (4.25c) by the means over all
   simulations gives `plim c_k = γ_k`. With the divisor `T − 1 − k` of (4.25c) the almost-sure
   limit is `(T − k)γ_k/(T − 1 − k)` (`grand_cov_limit` with `d = n − 1`), which differs from
   `γ_k` whenever `γ_k ≠ 0` (`grand_cov_consistent`); the divisor must be `T − k`.

4. **Table 4.1, p. 178.** The grid labels `[0.05k, 1.05k]` and `[0.10k, 1.10k]` should be
   `[0.95k, 1.05k]` and `[0.90k, 1.10k]` (the text: "between ±5 percent … ±10 percent")
   (`table_4_1_grid_label`). The text's ratios and percentages are confirmed from the printed
   entries (`table_4_1_ratios`, `table_4_1_percent`).

5. **The markup and the capital–labour ratio, p. 198.** Printed: "(4.62h) shows that the
   capital-labor ratio is an increasing function of the price markup. Accordingly, the marginal
   products of labor and capital … are increasing functions of the parameter `θ_Y`". By (4.62d)
   `y/k` does not depend on `θ_Y`, and (4.62h) with `mc = 1/(1 + θ_Y)` gives
   `k/L = ((y/k)(1 + θ_Y))^{1/(α−1)}`, strictly decreasing in `θ_Y` (`eq_4_62h_antitone`); the
   marginal product of capital `α(y/k)(1 + θ_Y)` increases (`nk_mpk_strictMono`) but that of
   labour, `(1 − α)(k/L)^α`, decreases (`nk_mpl_strictAnti`).

6. **(4.77b), p. 207.** Printed: `Λ_tW_t/P_t = (C_t − χC_{t−1})^{1−η}L_t^ν`. The derivative of
   the utility with habit has the factor `exp((η − 1)L^{1+ν}/(1 + ν))` (`eq_4_77b`); only with it
   do (4.77a) and (4.77b) give (4.78b) `w = (c − (χ/a)c_{−1})L^ν` (`eq_4_78b`). With the printed
   condition, at `C − χC_{−1} = 1`, `η = 2`, `ν = 0`, `L = 1`, the real wage would be `e^{−1}`
   instead of `1` (`eq_4_77b_printed_false`).

7. **(4.78q), p. 209.** The printed Taylor rule lacks the factor `R^{1−ϑ₁}` of (4.55) and
   (4.61h). At the stationary solution it reduces to `R = R^{ϑ₁}`, which forces `R = 1`
   (`eq_4_78q_printed_false`), contradicting the stationary bond equation `R = πa^η/β`.

8. **(4.78x), p. 209.** The last factor is printed `(i_{t+1}/i_t)²`; scaling (4.77d) with
   `I_{t+1}/I_t = ai_{t+1}/i_t` gives `(ai_{t+1}/i_t − a)(ai_{t+1}/i_t)²` (`eq_4_78x`). The two
   differ by the factor `a²` (`eq_4_78x_printed_false`: `8` versus `32` at `a = 2`,
   `i'/i = 2`).

9. **(4.64), p. 200.** The discount factor inside the sum is printed `Λ_{t+1}/Λ_t`; it must be
   `Λ_{t+s}/Λ_t`, as (4.65) and the definitions of `Ψ₁`, `Ψ₂` use (`psi1`, `psi2`, `eq_4_66a`).

10. **Appendix A.8, pp. 220–221.** The recursions for `P̃_t` (and the line for `s_{Y,t}`) give the
    non-optimisers' term the weight `1 − ϕ_Y`; it must be `ϕ_Y`, as in (4.66f) (`eq_4_66f`). The
    printed recursion fails at the zero-inflation stationary state with equal prices unless
    `ϕ_Y = 1/2` (`appx_8_printed_false`). The price `P_t(j)` there is the optimal price `P_t(A)`.

11. **The union's discount factor, §4.6.3 and A.9 (moderate confidence).** The union's objective
    is written in real wages per efficiency unit, `(X^L_{t,s}w^o_t − w_{t+s})L_{t+s}(h)`. Real
    profits in final-good units are `A_{t+s}` times this (`union_real_profit`). With
    `Λ_{t+s} = λ_{t+s}A_{t+s}^{−η}` the discounted weight `(βϕ_L)^sΛ_{t+s}A_{t+s}` scales to
    `(βa^{1−η}ϕ_L)^s` (as in the price block), whereas dropping `A_{t+s}` gives the printed
    `βa^{−η}ϕ_L` in (4.72b), (4.72c), (4.74a), (4.74b), (4.78v), (4.78w)
    (`wage_discount_corrected`). The stationary solution `w^o = w̃ = (1 + θ_L)w` holds for either
    discount factor (`eq_4_74`, `eq_4_74c`); the first-order dynamics change slightly.

12. **Problems 4.2–4.4, pp. 226–229.** The household budget constraints are printed
    `0 ≥ income − spending`; they must read `0 ≤ income − spending` (spending ≤ income).
    Problem 4.4 writes `k_{It}`, `ki_t` and `k_{Gt}` for the same stock of public capital.

13. **Minor typesetting slips.** (4.14) `H(L) = ΣH_jL` should be `ΣH_jL^j`; (4.67c) begins
    `r r` for `r_t`; (4.70) defines `X^L_{t,s} = 1` "for `s = 1`" (it is `s = 0`; `eq_4_70`);
    (4.74c) writes `θ` for `θ_L` (`eq_4_74c`); Appendix A.7 writes `θ_N` for `θ_Y`
    (`appx_7_foc`); Appendix A.8 defines `v̂_t := (v_t − v)/v_t` (it is `(v_t − v)/v`); the
    time-to-build Lagrangian (p. 182) has `C_{t+1}`, `Z_{t+1}` and `S_{1t+1}` for `C_{t+s}`,
    `Z_{t+s}` and `S_{1,t+s}`.

Checked and correct: (4.5)–(4.8), the blocks of (4.19), the HP gain (4.20), the coefficients
`a₁ = α`, `a₂`, `a₃` of the Ramsey example and the convergence/divergence claims of Figure 4.1
(`hhat_converges`, `hhat_diverges`), (4.35e), (4.37) and `i/k`, (4.62a)–(4.62h), (4.65)–(4.66a),
(4.66d), (4.71), the linearisation (A.8.4a)–(A.8.4d) and the hybrid Phillips curve
(`appx_8_nkpc`), the habit steady state and the `ω₂` calibration.

## Departures from the book's presentation

14. **Unconditional means (4.10)–(4.11).** The book takes expectations of the second-order solution
    and uses the first-order covariance `Γ₀`. The identity is exact with `Γ` the second-moment
    matrix `E w̄w̄ᵀ` of the variable in the quadratic term (`eq_4_10`, `eq_4_11`); for the pruned
    system, whose quadratic term is in the first-order component, it is exact with the Lyapunov
    `Γ₀` (`eq_4_10_pruned`). For the unpruned system the book's use of `Γ₀` is an approximation.

15. **Stability of the pruned systems (§4.2.4).** The book's "cannot diverge" / "stationary" is
    proved as boundedness of the `L^p` moments of every component (mean-square stability for
    `p = 2`): `pruned_linear_bounded`, `eq_4_24c_bounded`, `eq_4_24e_bounded`. Gaussian
    innovations are not needed; bounds on the moments of the lower-order components are
    hypotheses (they follow for the first-order system from `pruned_linear_bounded`). Strict
    stationarity, which depends on the initial distribution, is not claimed.

16. **Expectations.** The recursive sums (4.66b)–(4.66c), (4.72b)–(4.72c), the Euler equation
    (4.35e), the scaling of the Euler equations (4.61i), (4.78) and the neutrality result are
    proved for realised (perfect-foresight) paths; the stochastic versions follow by the law of
    iterated expectations, which is not formalised here. The infinite sums are assumed summable.

17. **Spectra.** (4.18) is proved for finite matrix filters; the HP filter of (4.21) is an
    infinite two-sided filter, so `eq_4_21` names the filtered spectrum `|B(ω)|²S_w(ω)` and the
    gain (4.20) is AKMM's `hpGain`. The approximation (4.22) is proved exact for trigonometric
    polynomial spectra of degree `M` with `N > 2M` (`eq_4_22_exact`), together with the
    periodicity step (`eq_4_22_period`) and the discrete orthogonality (`dft_orth`).

18. **Neutrality (Figure 4.4).** "Unexpected shocks to the nominal interest rate exert no real
    effects" is proved as: the real block of (4.61) does not contain `R`, `π`, `ε_R`, and for every
    real path and every path of shocks the Taylor rule and the bond equation have a solution
    (`nk_neutrality`). Determinacy is not addressed (the book does not discuss it).

19. **Log-linearisation (A.8.4).** The linear equations are obtained as the derivatives of the
    logarithms of the two-term right-hand sides of (4.66b)–(4.66d) along a direction of
    log-deviations (`loglin_two`, `appx_8_4b`–`appx_8_4d`); the NKPC is then derived exactly from
    the linear system (`appx_8_pc`, `appx_8_nkpc`).

20. **Markups.** The optimality of the wage markup (4.45) and price markup (4.52) is proved as a
    global maximum over positive prices by Bernoulli's inequality (`markup_optimal`), not only
    as a first-order condition. The variational argument of Appendix A.7 is replaced by Galí's
    expenditure-minimisation theorem on `[0, 1]` (AKMM's `env_ces`) plus the pointwise
    first-order condition (`eq_4_39_41`, `appx_7_foc`).
