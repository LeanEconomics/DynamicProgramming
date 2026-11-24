# Source map: Heer and Maußner Chapter 15

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods and
Applications*, 3rd edition (Springer, 2024), Chapter 15, Nonlinear Equations and Optimization,
pp. 811–846 (printed pages). Lean names are relative to `HM.NonlinearEquations`. Departures from
the book are in [corrections](corrections.md). The chapter has no end-of-chapter Problems.

Reused from dependencies. AKMM `ComputationalTools` (`AKMM.ComputationalTools`): `bisect`,
`bisectStep`, `bisect_bracket_root`, `bisect_length`, `bisect_converges`, `bisect_terminates`
(bisection), `newtonStep`, `eq_10_2`, `newton_converges` (scalar Newton). Mathlib:
`ContractingWith.dist_fixedPoint_le` (a-posteriori bound), `Real.goldenRatio`,
`Real.inv_goldenRatio`, `exists_hasDerivAt_eq_slope`, `image_norm_le_of_norm_deriv_right_le_deriv_boundary`,
`Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy–Schwarz), `ContinuousLinearMap.inverse`.

## §15.1 Introduction (pp. 811–812) — `Stopping`

| Source | Claim | Lean |
| --- | --- | --- |
| (15.1), p. 811 | The root-finding problem `f(x) = 0` | `sumsq_eq_zero_iff` |
| (15.2), p. 811 | The optimisation problem `max_{x∈D} f(x)` | narrative (definition of the problem) |
| p. 812 | A solution of (15.1) minimises `S(x) = ∑ fᵢ(x)²` | `root_minimises_sumsq`, `sumsq_eq_zero_iff` |
| p. 812 | Algorithms other than 15.4.6 are iterative; references | narrative |

## §15.2 Stopping criteria (pp. 812–815) — `Stopping`

| Source | Claim | Lean |
| --- | --- | --- |
| (15.3), p. 812 | Convergence at rate `q`; linear, quadratic | `ConvergesAtRate`, `rate_one_geometric`, `rate_one_tendsto`; `rate_two_printed_counterexample` (correction 1) |
| p. 813 | Superlinear convergence | `ConvergesSuperlinearly`, `superlinear_rate_one`, `superlinear_tendsto`, `quadratic_superlinear` |
| (15.4), p. 813 | Residual test; with `f_j ∈ [10⁻⁵, 10⁻⁴]` and `ε = 10⁻³` every `x` stops | `eq_15_4_example` |
| p. 813 | Scale `x` so that `f_j` have similar magnitude | not formalised: advice |
| (15.5)–(15.6), p. 813 | Relative-change tests | definitions used in `lambda_min_spec` (no further claim) |
| p. 813 | `‖x^{s+1} − x*‖ ≤ c‖xˢ − x*‖` gives `‖xˢ − x*‖ ≤ ‖xˢ − x^{s+1}‖/(1 − c)` | `eq_15_7_bound` |
| (15.7), p. 814 | Stopping rule `‖xˢ − x^{s+1}‖ ≤ ε(1 − c)` bounds the error by `ε` | `eq_15_7`, `eq_15_7_contracting` (contraction maps, e.g. VI) |
| p. 814 | Gradient test `‖∇f‖ ≤ ε` is sensitive to the scale of `f` | `crit158`, `eq_15_8_scale_f` |
| (15.8), p. 814 | (15.8) is independent of the scale of `f` | `eq_15_8_scale_f` |
| p. 814 | (15.8) depends on the scale of `x`: example `f(x) = (Sₓx)²` | `eq_15_8_example`, `eq_15_8_example_scaled`, `eq_15_8_printed_counterexample` (correction 2) |
| p. 815 | The partial elasticity is invariant to both scales | `eq_15_9_invariant` |
| (15.9), p. 815 | The Dennis–Schnabel criterion | `crit159`, `eq_15_9_invariant` |

## §15.3.1 Single equations (pp. 815–818) — `SingleEquations`, `Secant`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 815 | Continuous, monotone, opposite signs: unique zero (IVT) | `bisection_unique_root` (strictly monotone), `bisection_monotone_counterexample`, `bisectFlat` (correction 3) |
| p. 815 | The intervals `I_j` shrink and bracket the solution | `algorithm_15_3_1_length`, `algorithm_15_3_1_converges` |
| Algorithm 15.3.1, p. 816 | Bisection, Steps 1–6 | `algorithm_15_3_1_step` (AKMM `bisectStep` is Step 6), `algorithm_15_3_1_terminates` (Step 5), `algorithm_15_3_1_converges` |
| p. 815 | Derivative-free | `algorithm_15_3_1_converges` (continuity only) |
| p. 816 | Newton "converges quadratically", faster than bisection | `eq_15_10_converges` (the speed comparison is not formalised) |
| p. 816–817 | Root `x¹₀ = x⁰ − f(x⁰)/f′(x⁰)` of the tangent `g⁰` | `eq_15_10` |
| (15.10), p. 817 | Newton–Raphson iteration | `eq_15_10`, `eq_15_10_converges` |
| p. 817, Figure 15.2 | Modified Newton: backtrack into the domain | `algorithm_15_3_2_backtrack` (see §15.3.2) |
| p. 817 | Section 8.5 application | narrative |
| (15.11), p. 818 | Secant method | `secantStep`, `eq_15_11`, `eq_15_11_secant_line` |
| p. 818, fn. 2 | (15.10) and (15.11) converge under suitable conditions (DS Thms 2.4.3, 2.6.3) | `eq_15_10_converges`; `eq_15_11_converges`, `secant_step_bound`, `secant_mvt`, `secant_mvt'` |
| Figures 15.1–15.3 | Illustrations | not formalised: figures |

## §15.3.2 Multiple equations (pp. 818–828)

### Gauss–Seidel (pp. 819–820) — `GaussSeidel`

| Source | Claim | Lean |
| --- | --- | --- |
| (15.12), p. 818 | The system `0 = f(x)` | the setting of `GaussSeidel`, `NewtonSystems` |
| p. 819 | The Gauss–Seidel sweep of univariate solves | `gsPartial`, `gsSweep`, `gsExact`, `gs_univariate_exists`, `gs_exact_coord` |
| p. 819 | Univariate solves analytic or by §15.3.1 | narrative |
| Figure 15.4 | Divergent Gauss–Seidel iterations | not formalised: figure |
| p. 819 | Carnahan et al.'s condition | `partialD`, `CarnahanCondition`, `carnahan_instance`, `carnahan_lipschitz` |
| p. 819 | Under it the iterations converge (printed "to x0") | `gauss_seidel_converges_exact`, `gs_sweep_contract`, `gs_iterate_converges` (correction 4) |
| p. 819, fn. 3 | `Fᵢ(x) = xᵢ − fᵢ(x)` | `gsFixed`, `gauss_seidel_converges_fixed` (correction 4) |

### Newton–Raphson for systems (pp. 819–822) — `NewtonSystems`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 820 | Linear approximation `g(x) = f(xˢ) + J(xˢ)w` | `eq_15_13` |
| (15.13), p. 820 | `x^{s+1} = xˢ − J(xˢ)⁻¹f(xˢ)` | `newtonMap`, `newtonSeq`, `eq_15_13` |
| p. 820 | Balls `N(xˢ, r)`; Lipschitz Jacobian | hypotheses of `theorem_15_3_1` |
| p. 820–821 | `J` differentiable on the closure of `N` is sufficient for Lipschitz | not formalised: false as printed, needs a bounded derivative (correction 5) |
| Theorem 15.3.1, p. 821 | Well defined, converges, `‖x^{s+1} − x*‖ ≤ βγ‖xˢ − x*‖²` | `theorem_15_3_1`, with `newton_taylor_remainder`, `newton_lower_bound`, `newton_isInvertible`, `newton_step_bound` |
| p. 821 | Bounds `[x̲, x̄]`; GAUSS procedures `Fixp1`, `FixvMN1`, `FixvMN2`; LU | not formalised: code |
| p. 821 | Step from `J(xˢ)w^{s+1} = −f(xˢ)` | `eq_15_13` |
| Algorithm 15.3.2, pp. 821–822 | Modified Newton–Raphson; Step 2 backtracking | `algorithm_15_3_2_backtrack`, `algorithm_15_3_2_backtrack_boundary` (correction 6); stopping rules: `Stopping` |

### Broyden's secant update (pp. 822–823) — `Broyden`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 822 | Section 10.4.2 timings; `2n² + n` evaluations (fn. 5) | not formalised: implementation counts |
| (15.14), p. 822 | Secant condition `A^{s+1}w^{s+1} = y^{s+1}` | `eq_15_14` |
| p. 822 | An `n(n − 1)`-dimensional space of solutions | `secantMap`, `broyden_secant_dim` |
| (15.15), p. 822 | `A^{s+1}z = Aˢz` for `z ⊥ w` | `eq_15_15` |
| p. 822 | (15.15) minimises the change (DS pp. 170f.) | `broyden_frobenius_min` |
| (15.16), p. 823 | (15.14)–(15.15) determine the update uniquely | `broydenUpdate`, `broydenUpdate_mulVec`, `eq_15_16_unique` |
| p. 823 | `A⁰ = I` often used; fn. 6 | narrative |
| p. 823 | QR update flop counts (fn. 7) | not formalised: flop counts |
| (15.17), p. 823, fn. 8 | Inverse update from Sherman–Morrison | `sherman_morrison`, `eq_15_17` |
| p. 823 | Broyden converges superlinearly (DS Thm 8.2.2) | not formalised: beyond the text, deferred |
| p. 823 | MINPACK `hybrd1` | not formalised: software |

### Line search (pp. 824–827) — `LineSearch`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 824 | "forces the algorithm to converge to the solution from any starting point" | overstated; DS Thm 6.3.3 (convergence to a stationary point of `g`) beyond the text, deferred (correction 7); each line search terminates: `algorithm_15_3_3_terminates` |
| p. 824 | The solution minimises `g = ½fᵀf` | `root_minimises_sumsq` |
| (15.18), p. 824 | `∇g = Jᵀf` | `eq_15_18` |
| p. 824 | Newton step is a descent direction, `∇gᵀw = −fᵀf ≤ 0` | `newton_descent` |
| (15.19), p. 825 | Sufficient decrease; satisfiable for small `λ` | `eq_15_19_small_steps` |
| p. 825 | Parabola fit `ĥ` with `a, b, c` | `eq_15_20_fit` |
| (15.20), p. 825 | `λ₂ = −h′(0)/(2(h(1) − h(0) − h′(0)))` minimises `ĥ` | `eq_15_20_min` |
| p. 825 | `λ₂ < 1/2` if `g(xˢ + w) > g(xˢ)` | `eq_15_20_half` |
| p. 825 | "`λ₂ = 1/[2(1 − α)]`" | `eq_15_20_bound`, `eq_15_20_printed_counterexample` (correction 7) |
| p. 825 | `λ₂ ∈ [0.1, 0.5]` | used as the step rule in `algorithm_15_3_3_lambda_small` |
| (15.21), p. 825 | Cubic fit | `eq_15_21_exists`, `eq_15_21_unique` |
| (15.22), p. 826 | Minimiser of the cubic | `eq_15_22` |
| p. 826, fn. 10 | Real if `α < 1/4` (DS p. 129) | `eq_15_22_real` |
| p. 826 | `λ_min = ε/Δ`, `Δ = arg max Δᵢ` | `lambda_min_spec` (correction 7) |
| p. 826 | Diagnostics when `λ < λ_min` | not formalised: advice |
| Algorithm 15.3.3, pp. 826–827 | Line search; termination | `algorithm_15_3_3_lambda_small`, `algorithm_15_3_3_terminates` |

### Trust region (pp. 827–828) — `TrustRegion`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 827 | Model `ĝ = ½(f + Jw)ᵀ(f + Jw)`, `‖w‖₂ ≤ δ` | `trModel` |
| p. 828 | Cauchy point `µ` minimises `ĝ` along `−∇g` | `cauchy_step_min` |
| p. 828 | `x^{SD₂}` on the boundary | `sd2_on_boundary` |
| p. 828 | Dogleg point and its quadratic (printed `λˢ`) | `dogleg_quadratic` (correction 8), `dogleg_root_exists`, `dogleg_root_unique` |
| p. 828, Figure 15.5 | The dogleg path crosses the boundary once | `dogleg_norm_monotone`, `tr_cauchy_schwarz` |
| p. 828 | Initial radius, radius updates, `hybrd1`, `fsolve` | not formalised: implementation heuristics |

## §15.4 Numerical optimisation (pp. 829–846)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 829 | Applications in Algorithms 6.3.1, 7.3.1 | narrative |
| p. 829, fn. 12 | `max f = −min(−f)` | narrative |

### Golden-section search (pp. 829–831) — `GoldenSection`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 829 | Single-peaked `f`; which subinterval keeps the maximum | `SinglePeaked`, `singlePeaked_instance`, `algorithm_15_4_1_bracket_step` |
| (15.23), p. 829, fn. 13 | `AC = BD ⇒ AB = CD` | `eq_15_23` |
| (15.24)–(15.25), p. 830 | `p = AC/AD`, `(1 − p)/p = p` | `eq_15_26`, `eq_15_25_unique` |
| (15.26), p. 830 | `p = (√5 − 1)/2 ≈ 0.618` | `gssP`, `eq_15_26`, `gss_p_eq_inv_goldenRatio` |
| p. 831 | `B = A + (1 − p)AD`, `C = A + pAD`; subintervals keep the division | `eq_15_23`, `gss_self_similar` |
| Algorithm 15.4.1, p. 831 | Steps 1–3 | `GSSBracket`, `GSSBracket.IsGolden`, `gssStep`, `gssIter`, `algorithm_15_4_1_golden`, `algorithm_15_4_1_length`, `algorithm_15_4_1_bracket`, `algorithm_15_4_1_converges`, `algorithm_15_4_1_terminates` |
| Figure 15.6 | Illustration | not formalised: figure |

### Gauss–Newton (pp. 831–834) — `GaussNewton`

| Source | Claim | Lean |
| --- | --- | --- |
| (15.27), p. 832 | Sum of squares `S(γ)` | `gnS` |
| (15.28), p. 832 | First-order conditions | `eq_15_28`, `gn_gradient` |
| p. 832 | Linearised problem solved by `γ̄ = (X̄ᵀX̄)⁻¹X̄ᵀȳ` | `gn_normal_equations_min`, `gn_step_exists` |
| p. 833 | `∇S = −(2/m)X̄ᵀȳ`; `∇Sᵀγ̄ < 0` | `gn_gradient`, `gn_descent` |
| p. 833 | Damped GN satisfies DS Thm 6.3.3 since "the gradient of a polynomial is … Lipschitz" | `gn_polynomial_gradient_not_lipschitz` (correction 9); DS Thm 6.3.3 beyond the text, deferred |
| p. 833, fn. 17 | DS 6.3.3 gives convergence of the directional ratio, not of `γˢ` | not formalised: deferred with DS 6.3.3 |
| Algorithm 15.4.2, p. 834 | Damped Gauss–Newton; Step 3 line search | `algorithm_15_4_2_step` |
| p. 834 | `X̄` is the Jacobian of `γ ↦ (f(γ, xᵢ))ᵢ`; Fortran `GaussNewton`, `gradp` | hypothesis `hX` of `gn_gradient`; code not formalised |

### Quasi-Newton (pp. 835–838) — `QuasiNewton`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 835 | Quadratic model and its first-order conditions | `qnModel`, `eq_15_29_min` |
| (15.29), p. 835 | Newton step `x¹ = x⁰ − H⁻¹∇f` | `eq_15_29_min`, `eq_15_29_decrease` |
| p. 835, fn. 19 | Converges quadratically near `x*` (from Theorem 15.3.1) | `eq_15_29_converges` |
| p. 835, fn. 20 | Second-order conditions: "PSD in a neighborhood" | `second_order_sufficient`, `second_order_nbhd_not_necessary` (correction 10) |
| p. 835 | `f̂(x¹) − f(x⁰) = −½hᵀHh`; descent for PD `H` | `eq_15_29_decrease`, `eq_15_29_min` |
| (15.30a)–(15.30d), p. 836 | BFGS update | `bfgsUpdate`, `bfgsUpdate_mulVec`, `bfgs_secant`, `bfgs_symmetric`, `bfgs_posDef`, `qn_dot_sym` |
| Theorem 15.4.1, p. 836 | Local superlinear convergence of BFGS (DS 9.1.2, 9.3.1) | not formalised: beyond the text, deferred |
| p. 836 | `x^{k+1} = x^k − A_k∇f` | the inverse form: `eq_15_31` |
| (15.31), p. 837 | Inverse BFGS update | `bfgsInvUpdate`, `eq_15_31` (correction 11) |
| p. 837 | Cholesky updates (Goldfarb 1976), `QNewton` | not formalised: implementation |
| p. 837, fn. 22 | Powell's global convergence (DS "Theorem 9.51") | not formalised: beyond the text, deferred (correction 13) |
| Algorithm 15.4.3, pp. 837–838 | BFGS quasi-Newton; Step 5 | `bfgs_secant`, `bfgs_posDef`, `eq_15_31`, line search: `algorithm_15_3_3_terminates` (correction 12) |

### Genetic search (pp. 838–846) — `Genetic`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 838–839 | Terminology, basic structure | narrative |
| p. 839 | GAs as contractive mappings converge to a population of maximal fitness | not formalised: heuristic (Michalewicz), no theorem stated |
| pp. 839–840 | Real-coded GAs; initial population | narrative |
| p. 840 | Fitness-proportionate selection, `p(i) = f(i)/∑f(i)` | `gaCum`, `gaCum_mono`, `fpsSelect` |
| Algorithm 15.4.4, p. 840 | Selects `i` with probability `p(i)` | `algorithm_15_4_4_select_iff`, `algorithm_15_4_4_prob` |
| pp. 840–841, fn. 26 | SUS: selection count between floor and ceiling of `np(i)` | `algorithm_15_4_5_count` |
| Algorithm 15.4.5, pp. 841–842 | Stochastic universal sampling, `∑ r(i) = n` | `algorithm_15_4_5_count`, `algorithm_15_4_5_range` |
| Figure 15.7 | Roulette wheel | not formalised: figure |
| p. 842 | Premature convergence | narrative |
| p. 842 | Sigma scaling | `sigma_scaling_sum`, `sigma_scaling_negative` (correction 15) |
| p. 842 | Elitism | `elitism_best_monotone` |
| p. 842 | Simple crossover | `crossover_swap` |
| p. 843 | Shuffle crossover | `crossover_swap` |
| p. 843 | Linear crossover | `linear_crossover`, `linear_crossover_printed_counterexample` (correction 14) |
| p. 843 | Arithmetical crossover | `arithmetical_crossover` |
| p. 843 | BLX-α crossover | `blx_interval` |
| (15.32), p. 844 | Nonuniform mutation, decreasing to zero | `mutationStep`, `eq_15_32` |
| p. 844 | Parameter choices `b = 2`, `b = 5` | narrative |
| p. 844 | Final selection, trade-offs | narrative |
| (15.33), p. 845 | Duffy–McNelis mutation probability | `eq_15_33` |
| p. 845 | Duffy–McNelis GA; `GSearch1`, `GSearch2` | not formalised: implementation description |
| Algorithm 15.4.6, p. 846 | Genetic search algorithm | `elitism_best_monotone` (the only claim with content); no convergence claim exists |

## Problems

Chapter 15 has no end-of-chapter Problems.
