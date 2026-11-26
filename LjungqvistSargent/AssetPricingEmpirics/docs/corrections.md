# Corrections and departures: Ljungqvist and Sargent, Chapter 14

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 14 (Asset Pricing Empirics), pp. 549–630. Lean names are relative to
`LS.AssetPricingEmpirics`. Every book item is located in the [source map](source-map.md). This
file covers the chapter text and its appendices; the exercises are pending.

## Printed errors

1. **Table 14.2.1, p. 552: four entries ten times too large.** With `C = 50,000` the solutions of
   (14.2.1) are `.002, .005, .01` in the `y = 10` column (for `γ = 2, 5, 10`) and `.5` at
   `(γ, y) = (5, 100)`; the table prints `.02, .05, .1` and `5`. The other eight entries are right
   (to the printed rounding). Proved: for `γ = 2` the premium is exactly `y²/C`
   (`pratt_premium_gamma_two`), so the row is `.002, .2, 20, 500` and the printed `.02` is wrong
   (`table_14_2_1_gamma_two`); the other three entries are bracketed by exact rational arithmetic
   on the book's inputs: `(.0049, .0051)`, `(.0099, .0101)`, `(.49, .51)`
   (`table_14_2_1_g5_y10`, `table_14_2_1_g10_y10`, `table_14_2_1_g5_y100`), each excluding the
   printed value.

2. **p. 560: `U(C) = (1 − γ)C^{1−γ}`.** The CRRA utility is `C^{1−γ}/(1 − γ)` (`pratt_crra`, as on
   p. 550). The printed function is `(1 − γ)²` times it, a positive multiple, so the preferences and
   the discount factor `βU'(C_{t+1})/U'(C_t) = β(C_{t+1}/C_t)^{−γ}` are unchanged
   (`pratt_p560_printed_utility`). Notational.

3. **p. 565: "increases in `γ` drive `E(m)` down through its precautionary-savings effect on the
   term `exp(−γµ)`".** By the text's own item 2, `exp(−γµ)` is the intertemporal-substitution
   term; the precautionary term `exp(σ_c²γ²/2)` rises with `γ` and pushes `E(m)` up. Proved:
   `E m = β exp(−γµ) exp(σ_c²γ²/2)` with the first factor strictly decreasing and the second
   strictly increasing in `γ` (`crra_Em_terms`); `E m` falls for `γ ≤ µ/σ_c²` and rises beyond
   (`crra_Em_strictAnti`, `crra_Em_strictMono`), and Table 14.6.1 gives `µ/σ_c² ∈ (194, 195)`
   (`crra_table_14_6_1`). The conclusion of the paragraph is right; the label is wrong.

4. **(14.7.2), p. 567: "`f` is a concave function … `f(z) = z^{1−γ}`".** For `γ > 1`,
   `z^{1−γ}` is convex; at `γ = 2`, `1/z` violates concavity between `1` and `3`
   (`tallarini_f_not_concave`). The concave choice is `z^{1−γ}/(1 − γ)` (at `γ = 2`, `−1/z`:
   `tallarini_f_scaled_concave_two`); for `0 < γ < 1` the printed `f` is concave
   (`tallarini_f_concave_small`). The certainty equivalent `f^{−1}(E f(V))` is the same for both
   (`tallarini_ce_rescale`), so nothing downstream changes.

5. **Appendix A, p. 600: `φ(y) = ⟨x, y⟩/⟨x₁, x₁⟩`.** With `y = φ(x₁)/⟨x₁, x₁⟩ · x₁` (14.A.2),
   `φ(y) = φ(x₁)²/⟨x₁, x₁⟩ = ⟨y, y⟩` (`eq_14_A_2`), which with `a = ⟨x, y⟩⟨x₁, x₁⟩/φ(x₁)²`
   gives `aφ(y) = ⟨x, y⟩`. The printed formula is false: `X = ℝ`, `φ = id`, `x₁ = 1`, `x = 2`
   give `φ(y) = 1` and `⟨x, y⟩/⟨x₁, x₁⟩ = 2` (`riesz_printed_counterexample`). Also, "the
   projection of `x₁` on `y`" should be "of `x` on `y`". The theorem itself is proved by the
   book's route (`riesz_book_proof`, with `riesz_orth_one_dim`, `eq_14_A_3`) and from Mathlib's
   `InnerProductSpace.toDual` (`theorem_14_A_1`).

6. **Appendix C, p. 603: the mapping `(µ, φ, C, λ₀′, λ_z, δ₁′) = (0, C_z, e_zC_z, 0, e_zA_z)`.**
   Five values for six slots, and misassigned (`λ_z` is `m × m` while `e_zA_z` is a row). Matching
   `log m_{t+1} = −δ − e_z(A_zz_t + C_zw_{t+1})` with (14.11.4) requires
   `(µ, φ, C, λ₀′, λ_z, δ₁′) = (0, A_z, C_z, e_zC_z, 0, e_zA_z)` and `δ₀ + λ₀′λ₀/2 = δ`
   (`bz_mapping`). The printed tuple is not a well-formed statement, so there is no counterexample
   theorem.

7. **Appendix C, p. 606: "all of the zeros of both `φ(L)` and `θ(L)` exceed unity in modulus, a
   condition that ensures that the eigenvalues of `A_o` are all less than unity".** False:
   `A_o = diag(1, A_z)` has the eigenvalue `1` with eigenvector `[1; 0]` (the constant state)
   whatever `A_z` is (`bz_Ao_eigenvalue_one`). Only `A_z`'s eigenvalues are controlled, by the
   zeros of `φ` alone: `det(λI − A_z) = (λ² − φ₁λ − φ₂)λ³` (`bz_charpoly`), so `θ(L)` does not
   enter. For Backus and Zin's `φ(L)` the real eigenvalues of `A_z` lie in `(−1, 1)`
   (`bz_eigenvalues_lt_one`); the zeros of `φ` are real and exceed one
   (`bz_phi_zeros`), and so do the real zeros of `θ` (`bz_theta_real_zeros`) — true but
   irrelevant to `A_z`.

8. **Appendix C, p. 606: the state `z_t = [log m_t, log m_{t−1}, w_t, w_{t−1}, w_{t−2}]`.** With
   `e_z = [1 0 0 0 0]`, (14.C.1a) `log m_t = −δ − e_zz_t` would force `log m_t = −δ/2`, a
   constant (`bz_state_label_printed`). The first two states must be `x_t = −log m_t − δ` and
   `x_{t−1}`; with that labelling the first row of `A_z` is exactly the ARMA
   `−φ(L)log m_{t+1} = φ(1)δ + θ(L)σw_{t+1}` (`bz_arma_state`, `bz_Az_rows`).

9. **Appendix C, p. 604: "`E_t y_{1t+j} = δ + e_zA_z^jz_t`".** The one-period yield at `t + j` is
   `δ − σ₁²/2 + e_zA_zz_{t+j}` (14.C.5), so `E_t y_{1,t+j} = δ − σ₁²/2 + e_zA_z^{j+1}z_t`
   (`bz_expected_short_yield`); the printed expression is `E_t(−log m_{t+j})`
   (`bz_expected_logm`), and (14.C.6) is the average of these over `j = 1, …, n` (`eq_14_C_6`).
   Counterexample to the printed form (one state, `A_z = 0`, `C_z = e_z = 1`, `z_t = 0`, `j = 0`:
   `δ − 1/2 ≠ δ`): `bz_short_yield_printed_counterexample`.

10. **Minor slips (not formalised).** p. 607: "as we shall discuss in chapter 14" inside Chapter 14
    (stale cross-reference, also on p. 607 "in depth in chapter 14"); p. 573: "Talleriini"; the
    text of Fig. 14.7.3 (p. 573) says the circles use (14.6.6)–(14.6.7), but they use
    (14.7.19)–(14.7.20).

## Departures (formalisation choices)

11. **Approximations as limits.** "`≈`" claims are proved as limits: Pratt's
    `∆_C ≈ ½y²(−u''/u')` as `∆_C(y)/y² → −u''(C)/(2u'(C))` for any utility with continuous `u''`
    and `u' > 0` near `C` (`pratt_premium_tendsto`) and (14.2.5) for CRRA (`eq_14_2_5`);
    `(exp(x²) − 1)^{1/2} ≈ |x|` as a ratio tending to `1` (`lognormal_sqrt_approx`). The Taylor
    expansions (14.2.2)–(14.2.4) are stated in exact mean-value form (`eq_14_2_2`, `eq_14_2_4`).

12. **Conditional distributions.** The time-`t` conditional distribution is a probability measure
    `P`; "`ε_{t+1} ∼ N(0, I)`" is a finite family of independent `N(0, 1)` variables
    (`iIndepFun`, `HasLaw … (gaussianReal 0 1)`), with the concrete instance
    `Miao.RecursiveUtility.pa_stdNormal_pi`. Multivariate normal laws (14.12.2), (14.13.2) are
    identified by their moment generating functions, `E exp(b·z') = exp(b·a + ½b·Vb)`
    (`rn_twist_mgf`), since Mathlib has only the one-dimensional `gaussianReal`; in one dimension
    the twist is proved as an equality of measures (`lognormal_twist`).

13. **Robustness problem (14.8.5).** The minimisation over likelihood ratios is proved for
    finite state spaces (`eq_14_8_6`, `eq_14_8_7`, from Miao's `aa_multiplier_isLeast`); the
    Gaussian instance used in the text is proved directly (`robust_gaussian_minimiser`,
    `robust_ent_gaussian`, `robust_gaussian_value`).

14. **Constantinides–Duffie.** The cross-section average over consumers is the expectation over
    `η ∼ N(0, 1)` taken inside the expectation over the aggregate state (an iterated integral:
    `eq_14_10_5`, `eq_14_10_9`); fn. 40's almost-sure immiseration is proved for constant
    volatility `y ≠ 0` (`cd_fn40`, by the strong law of large numbers).

15. **Figures 14.7.1–14.7.2.** The preferences over plans A–D are proved for every `0 < θ < ∞`
    and `0 < β < 1` (`fig_14_7_1`, `fig_14_7_2`), and the indifference at `θ = ∞` from the
    expected-utility recursion (`fig_14_7_1_eu`, `fig_14_7_2_eu`).

## Exercises: printed errors

16. **Exercise 14.3, pp. 612–613: one letter for two objects.** The dividend growth factor is
    written `γ` ("`d_{t+1} = γd_t`", "`d_T = γ^{T−1}`") and `ν` ("grows at a gross rate `ν`",
    "`βν^{(1−γ)} < 1`"), while `γ` is also the coefficient of risk aversion. We write `ν` for the
    growth factor throughout. With that reading, the price falls when growth stops iff `γ < 1`
    (`exercise_14_3_c`) and rises iff `γ > 1` (`exercise_14_3_c_rise`); it is a function of the
    dividend alone only when `γ = 1` (`exercise_14_3_b_not_markov`).

17. **Exercise 14.12, p. 620: `c_{t+1} = µ + z_t + c_t + σ_cε_{t+1}`.** No `z_t` is defined in
    this exercise (the equation is copied from 14.9 and 14.13); we take `c_{t+1} − c_t = µ +
    σ_cε_{t+1}`. In 14.12–14.13 the clause "and `γ ≥ 0`" is idle: preferences are logarithmic.

18. **Exercise 14.21, pp. 626–627: cross-references.** "specification (2)" refers to an equation
    that is not numbered (the subjective Euler equation is (3)); part (c)'s "the stochastic
    discount factor `m_{t+1}` discovered in part a" is the one found in part (b)
    (`exercise_14_21_b`, `exercise_14_21_c`).

19. **Exercise 14.23, p. 628: the kernel (1) is not integrable.** The exponent contains
    `+(x_{t+1} − x_t − µ)²/(2σ_x²)`; with this sign the kernel is bounded below by a positive
    constant and has infinite integral, so no Arrow security has a finite price
    (`exercise_14_23_printed_not_integrable`). The sign must be `−`. The kernel is also a density
    in `x_{t+1} = log X_{t+1}` (it carries `1/(σ_x√(2π))`), so prices integrate over
    `dx_{t+1}`, not `dX_{t+1}`. The corrected kernel is `ex1423_Q`.

20. **Exercise 14.24, pp. 629–630: indices.** `η_t(j) = η₀(j) + α_z(j)z_t` should read
    `η₀(j) + η_z(j)z_t` (the text then introduces `η_z(j)`), and the shock in (14.11) is
    `u_{t+1}`, not `u_{t+j}`. The labels (14.10)–(14.11) repeat chapter equation numbers, and the
    vectors are called `m × 1` although `ε` is `n × 1`. The results do not depend on the form of
    `η_t(j)` (`exercise_14_24_d`).

21. **Exercise 14.1, p. 610 (not formalised).** The bill mean is printed `1.02` while
    Table 14.3.1, from the same Mehra–Prescott data, gives `1.010`; the file is called "Kydland and
    Prescott's time series".

22. **Exercise 14.5(c), p. 614: `∂U_t/∂C_{t+1}`.** The printed formula
    `β(exp(−θ^{−1}U_{t+1})/E_t exp(−θ^{−1}U_{t+1}))k₁/C_{t+1}` is the derivative per unit of
    probability (as in Appendix B); with probabilities `P_j` on a finite state space the
    derivative carries the factor `P_j` (`exercise_14_5_c_next`, `exercise_14_5_c_density`).
    Part (d) writes the likelihood ratio with `(1 − β)(1 − γ)` for recursion (1), which has only
    `θ`; the two agree under (14.7.5) (`exercise_14_5_d`).

## Exercises: departures (formalisation choices)

23. **Exercise 14.2(e).** The exercise allows that no definite answer may exist; there is one:
    two-period rates are procyclical for every transition matrix (`exercise_14_2_e`). Persistence
    `π₀ + π₁ > 1` decides whether the long rate's swing exceeds half the short rate's
    (`exercise_14_2_e_permanence`); it never exceeds the short rate's swing
    (`exercise_14_2_e_amplitude`).

24. **Moment generating functions identify laws.** A real variable whose moment generating
    function is that of `N(m, v)` has law `N(m, v)` (`ex1419_hasLaw_of_mgf`, from Mathlib's
    uniqueness of complex moment generating functions); this gives the exact laws of `log ξ_t`
    (`exercise_14_20_a_law`) and of `c_{t+j}` (`ex1422_hasLaw`). Multivariate laws remain in
    moment-generating-function form (item 12; `exercise_14_19_a`, `exercise_14_19_d`).

25. **Learning (14.12–14.13).** Bayes' rule for the Gaussian prior is proved as the factorisation
    of densities prior × likelihood = predictive × posterior (`exercise_14_12_conjugate`), and
    the posterior variances are LSTimeSeries' Jovanovic recursion (`LS.TimeSeries.jov_Sigma`,
    `LS.TimeSeries.jov_closed`). For 14.13 the state `(µ, z)` and the observation share the shock
    `ε`, so LSTimeSeries' Kalman filter (independent noises) does not apply; the correlated-noise
    step is proved as moment algebra: the gain makes the updated errors orthogonal to the
    innovation and their covariance is `AΣA′ + CC′ − KΩK′` (`exercise_14_13_orth`,
    `exercise_14_13_riccati`). That for jointly Gaussian variables the conditional mean is this
    linear projection is not formalised; `E_tm'` is computed under the predictive law
    `N(µ̂_t + ẑ_t, Ω_t)` (`exercise_14_13_a`). Part (b) is a simulation.

26. **Exercise 14.9(e).** A sufficient condition for the value function to exist is proved
    (`σ_c, σ_z ≥ 0`, `0 ≤ ρ < 1`): `β exp((1 − γ)µ + (1 − γ)²(σ_c + σ_z/(1 − ρ))²/2) < 1`
    (`exercise_14_9_e`). For Exercise 14.7 the condition `βA < 1` is proved necessary and
    sufficient (`exercise_14_7_a_summable_iff`); `γ = 1` (log) is excluded from the closed form.

27. **Equilibrium verification.** In 14.3, 14.8 and 14.16–14.18 equilibrium objects are verified
    through the Euler equations (with market clearing at no trade); sufficiency of the Euler
    equations for the consumers' problems is not formalised. Uniqueness of the pricing functions
    of 14.8 is proved on any finite state space (`ex148_homog_zero`, `ex148_pricing_unique`); the
    bond value of 14.8(d) is explicit for two states (`exercise_14_8_d`).

28. **Exercise 14.20.** The martingale property (b) is proved one step at a time for any
    information independent of the next shock (`exercise_14_20_b`); the mode in (c) is that of the
    lognormal density (`ex1420_lognormal_mode`); "converges in distribution to 0" (d) is proved as
    convergence in probability by Markov's inequality on `√ξ_t` (`exercise_14_20_d`). The CDF
    program is numerical.

29. **Exercise 14.11(f).** One step of the Hamilton filter (Bayes on the observed growth, then the
    transition matrix) is proved to give a probability vector, and the bond price under a belief is
    the belief-weighted price (`exercise_14_11_f_filter`, `exercise_14_11_f_price`).
