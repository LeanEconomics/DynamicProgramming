# Corrections and departures

Heer and Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer, 2024),
Chapter 5. Each item gives what the book prints, what is true, and the Lean names. Page numbers
are the printed ones.

## Errors in the text

1. **Hours equation, p. 249.** From (5.1a)–(5.1b) the hours equation is printed
   `[(1 − L)^{θ(1−η)}/h^λ]^η = ((1 − α)/θ)(1 − L)ZL^{−α}k^α`. Since
   `λ = c^{−η}(1 − L)^{θ(1−η)}`, consumption is `[(1 − L)^{θ(1−η)}/λ]^{1/η}`: the exponent is
   `1/η`, not `η` (`res_hours_consumption`). Counterexample: `η = 2`, `c = 2`,
   `(1 − L)^{θ(1−η)} = 1` give `λ = 1/4`; the printed left side is `16 ≠ 2`
   (`res_hours_printed_counterexample`).
2. **(5.15), p. 249.** The numerator of the normalised residual is printed
   `u'(f(ĥ^K(K_{t+1})) − ĥ^K(ĥ^K(K_t)))`, which evaluates output at `K_{t+2}`. It is
   `u'(f(ĥ^K(K_t)) − ĥ^K(ĥ^K(K_t)))`, as in the unnormalised residual below it
   (`resEuler`). In the `AK` model with log utility the exact policy has zero corrected residual
   (`eq_5_15_exact_zero`) but printed residual `−1/2` at `A = 3`, `β = 1/2`, `K = 1`
   (`resEulerPrinted`, `eq_5_15_printed_counterexample`).
3. **(5.30) and the definition of `ζ̃`, pp. 266–267.** The stochastic discount factor is defined
   as `M_{t+1} = β(C_{t+1}/C_t)^{−η}`, which contains `β`, but (5.30) prints
   `ψ_t = w_t − b + β(1 − ω − κ_wt)E_tM_{t+1}ψ_{t+1}` and p. 267 defines
   `ζ̃_t := βE_tM_{t+1}ζ_{t+1}`: both discount twice. The envelope theorem gives
   `ψ = w − b + (1 − ω − κ_w)E[Mψ']` (`eq_5_30`); the single-`β` (5.31i) is consistent with
   `ζ̃ = E[Mζ']` (`eq_5_31i`). Counterexample to the printed recursion:
   `eq_5_30_printed_counterexample` (`1/4` against `1/8`). The wage (5.31g) is unaffected
   (`eq_5_31g`). The same extra `β` appears in Problem 5.2.1 (`problem_5_2_1`).
4. **(5.31d), p. 269.** The matching function is printed `M = UV/(U^τ + V^τ)^{1−τ}`; the text on
   p. 268 and the calibration use `(U^τ + V^τ)^{1/τ}` (`smMatch`). With the printed exponent,
   `τ = 2` and `U = V = 0.9` give `M = 1.3122 > U`, i.e. `κ_w > 1`
   (`eq_5_31d_printed_counterexample`), whereas the correct form always has `M ≤ min(U, V)`
   (`sm_match_le_min`).
5. **(5.31k), p. 269.** `ln Z_{t+1} = ρ_Z ln Z_t + ε_t` with "`ε_{t+1}` iid": the innovation index
   should be `t + 1`. Notational; not formalised.
6. **(5.32g), p. 269.** `c = κ_fζ` should be `c = κ_fζ̃` (5.31h). In the stationary equilibrium
   `ζ̃ = βζ`, so the two differ whenever `β ≠ 1` (`eq_5_32`, `eq_5_32g_printed`).
7. **(5.33), p. 271.** The second factor is printed `T_{k₁}(ξ₂⁻¹(ln Z))`; it is `T_{k₂}` (the
   tensor polynomial (5.22), `eq_5_25`).
8. **Galerkin matrix conditions, pp. 262 and 271.** The conditions are written `0_{K₁×K₂} =
   T_{K₁,L₁}RT_{K₂,L₂}ᵀ` and described as "the `K₁ × K₂` conditions"; with degrees `0, …, Kᵢ`
   the system is `(K₁ + 1) × (K₂ + 1)` (`eq_5_24`, `gm_galerkin_fixed_point`).
9. **Finite elements, p. 252.** "`1 + K` points `x₀ < x₁ < ⋯ < x_K`, with `x₀ = x` and
   `x_{K+1} = x̄`": the last point is `x_K = x̄`. Not formalised (narrative).
10. **(5.39e), p. 279.** `i = (ā − 1 + δ)k` is said to follow from (5.37f); it follows from the
    capital law (5.37h) with (5.37c) and (5.39a) (`eq_5_39de`).
11. **Residual of (5.37i), p. 282.** The `d' = 1` term is printed `+pβa^{−η}∑ⱼ(λ(s_{i,j,1})/λ)
    (1 − δ + r(s_{i,j,1}))νⱼ/√π`: it has the wrong sign and lacks `e^{−ω}`. From (5.37i) it is
    `−pβa^{−η}∑ⱼ(λ(s_{i,j,1})/λ)e^{−ω}(1 − δ + r(s_{i,j,1}))νⱼ/√π` (compare the GEU residual on
    p. 289). The printed residual exceeds the correct one by
    `pβa^{−η}(1 + e^{−ω})∑ⱼ … > 0`, so the two never vanish together (`dis_residual_printed`).
12. **Riskless rate, p. 284.** "In the deterministic version of the model, the gross riskless rate
    is equal to `a^η/β` … the annual rate amounts to 3.91%. Therefore, the effect of potential
    disasters … appears only in stochastic simulations." The 3.91% is `ā^η/β`, the rate without
    disasters (`dis_riskless_391`). With `a = āe^{−ωp}` (5.39a) the deterministic rate is strictly
    lower (`dis_riskless_deterministic`): below 3.69% at `ω = 0.067` and in `(2.0%, 2.2%)` at
    `ω = 0.5108`, already below the 2.55% of the simulations (`dis_riskless_numbers`). So the
    conclusion drawn is false.
13. **GEU residual and (5.60), p. 289.** In the `d' = 1` term of `res^k` and throughout (5.60)
    the exponents are printed `−ν` and `1/(1 − ν)` instead of `−χ` and `1/(1 − χ)`, and (5.60)
    uses weights `νⱼ/π` instead of `νⱼ/√π`. The one-dimensional Gauss–Hermite weights sum to
    `√π`, so `νⱼ/√π` sum to one and `νⱼ/π` to `1/√π ≠ 1` (`ez_weights_printed`); the correct
    factor is that of (5.54) (`eq_5_54_factor`).
14. **Equity premium, p. 291.** "An equity premium of 4.8 percentage points" for `β = 0.99`,
    `ω = 0.42`: Table 5.8 gives 4.23 (projection) and 4.17 (perturbation); 4.80 is the `s_R`
    column. Table reading; not formalised.
15. **Adjustment costs, p. 292.** `y := (K̃_{t+1} − 1 + δ)/K_t` should be
    `K̃_{t+1}/K_t − 1 + δ`, as in the next display (`eq_5_64`).
16. **p. 297.** (5.75) requires `p₁ > p₀`, but the text calls `p₁ = 0` (Tables 5.11–5.13, with
    `p₀ = 0.0043`) the case of a "constant probability". With `p₁ = 0 < p₀` the requirement fails
    and the chain is not the iid model (5.36), which needs `p₁ = p₀` (`eq_5_75_iid_iff`,
    `eq_5_75_p1_zero`).
17. **`E_tm_{t+1}` with time-varying disaster risk, p. 301.** The two branches are weighted
    `1 − p_t` and `max{p₁, p_t}`. These sum to more than one whenever `p₁ > p_t` (e.g. `1.3957` at
    `p₁ = 0.4`, `p_t = 0.0043`), so the formula is not an expectation. After a normal period the
    weights are `1 − p_t, p_t`; after a disaster `1 − max{p₁, p_t}, max{p₁, p_t}`, by (5.77)
    (`eq_5_77`, `dx_weights_printed`).
18. **Monomial rule, p. 302.** "The degree 5 rule in equation (14.38) involves only
    `(n_s − 1)² + 1 = 10` elements": for the `n = 3` shock dimensions (14.38) has `2n² + 1 = 19`
    nodes (`eq_14_38_card` of Chapter 14), and the rule (14.40) named on the same page for
    Table 5.13 has `2n + 2ⁿ = 14` (`dx_monomial_count`).
19. **p. 302, references to Table 5.11.** "0.76 percent (see row seven in Table 5.11)": 0.76 is
    in row six. The claim that the expected size and duration of a disaster equal those of rows
    five–six of Table 5.11 is false: Table 5.12 sets `σ_ω = 0.025` against `0.67` in Table 5.10,
    so the expected size is below `0.1251` instead of above `0.153` (`dx_expected_size`, from
    (5.69) `eq_5_69`).
20. **p. 303.** "A larger value of `p₁ = 0.4` increases the equity premium as the sixth row
    shows": in Table 5.13 the projection premium falls from 1.03 (row two) to 0.69 (row six); only
    the perturbation premium rises. Table reading; not formalised.
21. **Table 5.5, p. 276 (and p. 275).** The equity premium over bills is printed 5.75; the
    table's own means give `6.88 − 1.03 = 5.85` (the bonds premium `6.88 − 2.53 = 4.35` is
    consistent, and p. 456 of §8.5 writes 5.85 for the same data). With 5.85 the Sharpe ratio is
    `5.85/21.79 ∈ (0.265, 0.27)`, not 0.26 (`dis_table_5_5`).
22. **Problem 5.2, p. 306.** The bargaining objective is printed `ζ^{1−ϕ}ψ^{1−ϕ}`; it should be
    `ζ^{1−ϕ}ψ^ϕ`. The printed objective is `(ζψ)^{1−ϕ}`, maximised by the equal split for every
    `ϕ` (`problem_5_2_2_printed`); with `ψ^ϕ` the wage is
    `ϕ(Z + cV/U) + (1 − ϕ)(b + ν₀C^ηN^{ν₁})` (`problem_5_2_2`), where the book prints `v` for `b`.
23. **Problem 5.3, pp. 307–308.** The parameter list gives `Z = 1.0162`, but the model's growth
    factor is `a`; "the dynamic system derived in step b)" refers to step 2. Notational; not
    formalised.
24. **Problem 5.4, pp. 309–310.** (a) The calibration condition is printed
    `Φ(a − 1 − δ) = a − 1 + δ`; it is `Φ(a − 1 + δ) = a − 1 + δ` (with `q = 1`, as in (5.63)); the
    printed one is incompatible with (5.63) for `δ > 0` (`problem_5_4_phi_printed`). (b) The
    scaled wage is printed `w_t = (a/a_{t−1})^µ(w^f_t)^{1−µ}`; dividing
    `W_t = (aW_{t−1})^µ(W^f_t)^{1−µ}` by `A_{t−1}` gives `(aw_{t−1}/a_{t−1})^µ(w^f_t)^{1−µ}`
    (`problem_5_4_3_wage`); counterexample `problem_5_4_3_wage_printed` (`2` against `1`).
    (c) The leisure-habit law is printed for `L^h_t`; it is `F^h_t` (`problem_5_4_4`). (d) The
    utility uses the exponent `θ` on leisure, the scaled system `ν`, and part 4 calls the free
    parameter `θ` while the text before calls it `ν`.

Minor slips, not formalised: §5.3.2 "monomials `x^k`, `k = 0, 2, …`"; (5.11) omits the argument
`x_k` of `R`; (5.20b) ends "`− 1 = 0`" after "`0 =`"; Step 4 of Algorithm 5.2.1 omits the weight
in the least-squares criterion; the Gauss–Hermite display of p. 250 integrates "`dz`" for `dε`;
§5.3.4 names `ξ` the map to `[−1, 1]` while §5.5 names `ξᵢ` the map from `[−1, 1]`; Table 5.1
labels the coefficients `γ₁ … γ₅` for `k = 0, …, 4`.

## Departures

1. **(5.18)** is proved with the same number `L` of Gauss–Chebyshev nodes in every dimension
   (`eq_5_18`, through `eq_14_23`); the book allows `Lᵢ`.
2. **Expectations** in the Euler equations, envelope conditions and pricing equations are stated
   with finite-state (or quadrature) expectations `∑ₛ qₛXₛ`; the Gaussian expectations are covered
   by Gauss–Hermite (`res_gauss_hermite`) and the lognormal mean (`eq_5_69`).
3. **Least squares (5.9)** is treated in its quadrature form `∑ᵢ ωᵢR(γ, xᵢ)²`, which is what the
   book computes (§5.4); the first-order condition is `fw_least_squares_foc`.
4. **(5.6)** is proved for an abstract Hilbert basis of `L²(µ)` (`eq_5_6_L2`); the completeness of
   the Chebyshev polynomials in `L²_w` is not in Mathlib and is not claimed by the book beyond the
   remark on p. 239.
5. **Footnote 7** leaves the collocation points of the cubic open; `ill_cubic_unique` uses
   `t = 2/3, 4/3, 2`.
6. **Beyond the text:** the uniqueness of the calibrated `τ` (`sm_tau_existsUnique`), the
   uniqueness of the root of the hours equation for `η ≥ 1` (`rbc_hours_at_most_one`) and of the
   utilisation rate in Problem 5.3 (`problem_5_3_unique`), and the identity
   `EER = (1 − R)^{−1/η} − 1` (`dg_eer_residual`).
