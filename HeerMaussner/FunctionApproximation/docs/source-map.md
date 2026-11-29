# Source map

Heer and Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer, 2024),
Chapter 13, printed pages 747–789. All names are in the namespace `HM.FunctionApproximation`.
Chapter 13 has no end-of-chapter Problems.

## §13.2 Function spaces (pp. 748–749) — `FunctionSpaces`

| Source | Claim | Lean |
| --- | --- | --- |
| (13.1), p. 748 | `‖f‖₁ = ∫|f|` is a norm on `C⁰([a, b])` | `fsL1Norm`, `eq_13_1_norm`, `fs_eq_zero_of_integral_eq_zero` |
| (13.2), p. 749 | sup norm is a maximum | `eq_13_2` |
| p. 749 | uniform convergence via `‖fₙ − f‖∞ < ε` | `eq_13_2_uniform` |
| (13.3), p. 749 | continuous functions are square integrable | `eq_13_3` |
| p. 749 | inner product `⟨f, g⟩` | `fsInner`, `fs_integral_add_smul_sq`, `fs_cauchy_schwarz` |
| (13.4), p. 749 | least-squares norm (corrected) | `fsL2Norm`, `eq_13_4_norm`, `fs_l2_triangle` |
| (13.4) as printed | not a norm of `f` | `fsPrintedL2`, `eq_13_4_printed_counterexample` |

## §13.3 Taylor's theorem (pp. 749–752) — `Taylor`

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 13.3.1, p. 750 | one-variable Lagrange form (corrected `f⁽ᵏ⁾`) | `theorem_13_3_1` |
| Theorem 13.3.2, p. 750 | `n`-variable form, coordinate-free | `taylor_iteratedDeriv_line`, `taylor_line` |
| Theorem 13.3.2, p. 750 | book form with multi-index sums | `taylor_multilinear_expand`, `taylorPartial`, `theorem_13_3_2` |
| (13.5), p. 751 | Hessian quadratic form | `eq_13_5` |
| (13.6), p. 751 | quadratic approximation, error `o(‖h‖²)` | `eq_13_6` |
| (13.7), p. 751 | linear approximation, error `o(‖h‖)` | `eq_13_7` |
| (13.8)–(13.10), pp. 751–752 | Jacobian and linear approximation of maps | `jacobian`, `eq_13_10_entry`, `eq_13_9` |
| p. 750 | "error proportional to `hᵏ⁺¹`" | the remainder term of `theorem_13_3_1` |

## §13.4 Implicit function theorem (pp. 752–753) — `ImplicitFunction`

| Source | Claim | Lean |
| --- | --- | --- |
| (13.11), Theorem 13.4.1, p. 752 | existence, continuity, uniqueness, `Cᵖ` | `theorem_13_4_1` |
| (13.12), p. 753 | `f′(x̄) = −D_y⁻¹D_x` | `eq_13_12`, `eq_13_12_matrix` |

## §13.5 Lagrange interpolation (pp. 753–758) — `Lagrange`

| Source | Claim | Lean |
| --- | --- | --- |
| (13.13), p. 753 | polynomials, change of basis by nonsingular `A` | definitions only (Mathlib `Polynomial`) |
| Theorem 13.5.1, p. 753 | Weierstrass | `theorem_13_5_1` |
| (13.14)–(13.15), p. 754 | Vandermonde system uniquely solvable | `eq_13_15`, `eq_13_14_interpolates` |
| p. 754 | the 2 × 2 system (printed `c₂` corrected) | `eq_13_16_coeffs` |
| (13.16), p. 755 | linear interpolation, Lagrange form | `eq_13_16` |
| p. 755 | linear interpolation is shape preserving | `eq_13_16_shape` |
| (13.17), p. 755 | `L_{n,k}` as a product; `L_{n,k}(xᵢ) = δᵢₖ` | `eq_13_17`, `eq_13_17_nodes` |
| (13.18), p. 756 | Lagrange form interpolates; equals the Vandermonde solution | `eq_13_18`, `eq_13_18_eq_vandermonde` |
| p. 756 | interpolation error formula | `lagrange_error` (with `lagrange_rolle_iter`, `lagrange_nodePoly_iterate`, `lagrange_iteratedDeriv_eval`, `lagrange_contDiff_eval`) |
| p. 756, Figures 13.2–13.3 | Runge: equispaced interpolation need not converge | `lagrange_equispaced_not_convergent`; the figures are numerical, not formalised |
| p. 758, Figure 13.4 | condition number above 208 | numerical, not formalised |

## §13.6 Spline interpolation (pp. 758–762) — `Splines`

| Source | Claim | Lean |
| --- | --- | --- |
| §13.6.1, p. 759 | linear-spline conditions as printed underdetermine | `splineLinPrinted`, `spline_linear_printed_counterexample` |
| §13.6.1, p. 759 | corrected conditions give `aᵢ = yᵢ`, `bᵢ = sᵢ` | `splineLinCorrected`, `spline_linear_coeffs` |
| p. 759–760 | the spline interpolates, is continuous, piecewise (13.16) | `spline_linear_interp` |
| p. 760 | preserves monotonicity | `spline_linear_monotone` |
| p. 760 | preserves convexity | `spline_linear_convex`, `spline_slopes_of_convex` (with `spline_clamp_eq`, `spline_abel`, `spline_convexOn_sum`, `spline_convexOn_affine`) |
| p. 760 | quadratic splines: `3n − 1` conditions on `3n` | `spline_quadratic_count` |
| p. 760 | one free parameter | `splineQuad`, `splineQuadSlope`, `spline_quadratic_iff` |
| p. 760 | derivative at `x₀` or `xₙ`, not both | `spline_quadratic_end_slope`, `spline_quadratic_both_ends` |
| §13.6.2, p. 761 | `4n − 2` cubic conditions on `4n` | `spline_cubic_count` |
| p. 761 | tridiagonal system in the `cᵢ` | `spline_cubic_tridiagonal` |
| p. 761 | clamped spline | `spline_cubic_clamped` |
| p. 761 | secant Hermite spline | `spline_cubic_secant_hermite` |
| p. 761 | natural spline | `spline_cubic_natural` |
| p. 761 | not-a-knot spline (`n ≥ 3`) | `spline_cubic_notAKnot`, `spline_cubic_notAKnot_two` |
| p. 761, Figure 13.6; GAUSS/MATLAB routines | code and figures | not formalised |

## §13.7 Orthogonal polynomials (pp. 762–766) — `Orthogonal`, `Hermite`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 762 | `cos θ ‖x‖‖y‖ = xᵀy`; orthogonality as right angle | `orth_cos_angle`, `orth_right_angle` |
| p. 763 | projection, normal equations, least squares | `orth_normal_equations` |
| (13.19), p. 764 | weighted least squares as a quadratic | `orthObj`, `orthGram`, `orthRhs`, `orth_ls_expand`, `orth_ls_step` |
| (13.20), p. 764 | first-order conditions characterise the minimiser | `eq_13_20` |
| p. 765 | `γₖ = (1/cₖ)∫ w f φₖ` for orthogonal families | `eq_13_20_orthogonal` |
| (13.21), p. 765 | orthogonal family | `OrthFamily` |
| Theorem 13.7.1, p. 765 | Erdős–Turán | beyond the text, deferred |
| (13.22), p. 766 | three-term recurrence | `eq_13_22` (with `orth_span`, `orth_low`); Chebyshev instance `orthChebForm`, `orth_chebyshev_recurrence` |
| (13.23), p. 766 | Hermite recurrence | `eq_13_23`, `hermite_succ`, `hermite_derivative` |
| (13.24), p. 766 | Hermite orthogonality and norms `√π 2ʲ j!` | `eq_13_24`, `hermite_iterate_derivative` |

## §13.8 Chebyshev polynomials (pp. 766–777) — `Chebyshev`, `ChebyshevRegression`, `ChebyshevEvaluation`

| Source | Claim | Lean |
| --- | --- | --- |
| (13.25), p. 766 | `Tₙ = cos(n arccos z)` | `eq_13_25` |
| (13.26a–c), p. 767 | `T₀`, `T₁`, recurrence | `eq_13_26` |
| (13.27), p. 768 | derivation from the addition formulas | `eq_13_27` |
| Table 13.1, p. 767 | sine and cosine values | the values used are proved inside `smolyak_G3`; the table itself is not formalised |
| p. 769, Figure 13.9 | oscillation in `[−1, 1]`; `T₂` vertex | `cheb_bounded`, `cheb_T2_vertex`; figure not formalised |
| (13.28), p. 769 | `ξ`, `ξ⁻¹` mutually inverse bijections | `chebXi`, `chebXiInv`, `eq_13_28` |
| (13.29), p. 769 | zeros | `eq_13_29` |
| (13.30), p. 769 | extrema, `Tₙ(z̄ₖ) = (−1)ᵏ` | `eq_13_30`, `eq_13_30_extrema` |
| (13.31), p. 770 | continuous orthogonality | `eq_13_31` |
| (13.32), p. 770 | discrete orthogonality on the zeros | `eq_13_32` |
| (13.33), p. 771 | discrete orthogonality on the extrema (corrected `cₖ`) | `chebLobC`, `eq_13_33` (with `cheb_lobatto_trapezoid`, `cheb_cos_telescope`, `cheb_lobatto_cos_sum`, `cheb_lobatto_cos_sum_zero`) |
| (13.34), p. 771 | minimiser of the weighted integral | `cheb_ls_coeffs` |
| p. 772 | Gauss–Chebyshev evaluation of `bₖ` | `cheb_gauss_rhs` |
| (13.35), p. 772 | coefficients: exact, interpolating for `m = K + 1` | `chebZ`, `chebCk`, `chebCoef`, `cheb_orth_fin`, `cheb_ck_norm`, `eq_13_35_exact`, `eq_13_35_interp` |
| (13.36), p. 772 | Gauss–Lobatto coefficients exact | `chebLobCoef`, `eq_13_36_exact` |
| Algorithm 13.8.1, p. 772 | Chebyshev regression on `[a, b]` | `chebRegression`, `algorithm_13_8_1_exact`, `algorithm_13_8_1_interp` |
| (13.37)–(13.39), p. 773 | `γ = D T y` | `chebTMatrix`, `chebD`, `eq_13_39` |
| p. 773 | "Theorem 13.7.1 implies convergence" | rests on Theorem 13.7.1, deferred |
| Theorem 13.8.1, pp. 773–774 | truncation bound (corrected hypothesis) | `theorem_13_8_1` |
| Theorem 13.8.1 as printed | false for general `f` | `chebIntCoef`, `theorem_13_8_1_counterexample` |
| p. 774 | Boyd's rule of thumb | heuristic, not formalised |
| Algorithm 13.8.2, p. 774 | evaluation by recurrence (corrected) | `chebEvalY`, `chebEvalY_eq`, `algorithm_13_8_2` |
| Algorithm 13.8.2 as printed | wrong | `chebEvalYPrinted`, `algorithm_13_8_2_printed_counterexample` |
| p. 774–775 | vectorised evaluation `T_{K,n}(z)′γ` | same identity as `algorithm_13_8_2` pointwise |
| Algorithm 13.8.3, p. 775 | Clenshaw (corrected) | `clenshawY`, `clenshawY_gt`, `clenshawY_top`, `clenshawY_step`, `clenshaw_invariant`, `algorithm_13_8_3` |
| Algorithm 13.8.3 as printed | wrong | `clenshawYPrinted`, `algorithm_13_8_3_printed`, `algorithm_13_8_3_printed_counterexample` |
| p. 775 | FLOP counts | implementation claims, not formalised |
| §13.8.6, (13.40), Figures 13.11–13.12 | examples, max error 0.0066 | numerical, not formalised |

## §13.9 Multivariate extensions (pp. 777–789) — `Multivariate`, `Smolyak`, `NeuralNetworks`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 778 | tensor product has `(1 + K)ᵈ` coefficients; (13.41) | `multi_tensor_card` |
| p. 778 | complete set `P_K^d` | `multiComplete`, `multi_complete_card` |
| p. 778 | `1 + d + d(d + 1)/2` for `K = 2` | `multi_complete_card_two` |
| p. 778 | `P₂²` has 6, `Φ` has 9 members | `multi_example_counts` |
| p. 779 | bilinear form `c₀ + c₁(…) + c₂(…) + c₃(…)(…)` | `eq_13_42_coeffs` |
| (13.42), p. 780 | two-step construction; corners | `bilinear`, `eq_13_42_two_step`, `eq_13_42_corners` |
| pp. 780–781 | bicubic splines in steps; GAUSS/Fortran code | the stepwise construction is iterated 1-D cubic splines (`spline_cubic_*`); code not formalised |
| p. 782 | 2-D normal equations, Gram matrix (corrected) | `chebGram1`, `chebGram2`, `cheb2_gram`, `cheb2_gram_printed_counterexample` |
| (13.43), p. 782 | 2-D coefficients exact | `chebC43`, `cheb2Coef`, `cheb2Coef_nested`, `eq_13_43_exact` |
| (13.44), p. 783 | `Γ = D T F T′ D` | `eq_13_44` |
| (13.45), p. 783 | `d`-dimensional coefficients exact | `chebDCoef`, `eq_13_45_basis`, `eq_13_45_exact` |
| (13.46)–(13.47), pp. 783–784 | `mᵢ`, the grids `Gⁱ`, `G¹ ⊂ G² ⊂ G³ ⊂ G⁴` | `smolM`, `smolyak_m_values`, `smolG`, `smolIdx`, `smolPt`, `smolyak_G_eq_level`, `smolyak_G_nested`, `smolyak_G_card`, `smolyak_G1`, `smolyak_G2`, `smolyak_G3` |
| (13.48), p. 784 | Smolyak grid; `H^{1,λ}` (corrected) | `smolH`, `smolyak_H1`, `smolyak_H22_indices` |
| p. 784 | exactness for degree `≤ λ` (Barthelmann et al., Thm 4) | instance `d = λ = 2`: `smolyak_exact_two` with `eq_13_53`; general case beyond the text, not formalised |
| (13.49), p. 785 | 13 points vs 25 | `smolH22Idx`, `smolyak_pt_injOn`, `eq_13_49` |
| (13.50), p. 786 | tensor polynomials `pⁱ` (corrected limits) | `smolPIdx`, `smolyak_p_indices` |
| (13.51), p. 786 | weights; the 13 terms | `smolW`, `eq_13_51_weights`, `smolS13`, `eq_13_51_terms`, `smolyak_counts` |
| (13.53), p. 787 | the 13 × 13 system is uniquely solvable | `smolyak_lobatto_unisolvent`, `smolZ`, `smolPoly`, `smolZ_eval`, `eq_13_53_unisolvent`, `smolMatrix`, `eq_13_53` |
| Figure 13.14; `ChebBase2.m` | figure and code | not formalised |
| §13.9.5, p. 788 | single-layer and hidden-layer networks | `nnSingle`, `nnHidden`, `nn_hidden_one` |
| p. 788 | the sigmoid | `nnSigmoid`, `nn_sigmoid_mem`, `nn_sigmoid_neg`, `nn_sigmoid_zero`, `nn_sigmoid_deriv`, `nn_sigmoid_strictMono` |
| p. 789 | "efficient functional forms"; literature | no claim made in the text (cited), not formalised |

## Problems

The chapter has no end-of-chapter Problems.
