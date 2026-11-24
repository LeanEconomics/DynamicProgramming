# Source map

Heer and Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer, 2024),
Chapter 14, printed pages 791–809. All names are in the namespace `HM.DifferentiationIntegration`.
Chapter 14 has no end-of-chapter Problems.

## §14.1 Introduction (p. 791)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 791 | motivation, references to Chapters 2–5, 15 | narrative, not formalised |

## §14.2.1 First-order derivatives (pp. 792–796) — `FiniteDifferences`, `Richardson`

| Source | Claim | Lean |
| --- | --- | --- |
| (14.1), p. 792 | Taylor with `f⁽²⁾(ξ)h²/2` | `eq_14_1` (via `fd_taylor`, Theorem 13.3.1) |
| (14.2), p. 792 | forward difference, error `f⁽²⁾(ξ)h/2` | `dFD`, `eq_14_2` |
| p. 792 | backward difference, first order | `dBD`, `fd_backward_error` |
| (14.3a–b), p. 792 | the two third-order expansions | `eq_14_3` |
| (14.4), p. 793 | central difference, error `O(h²)` | `dCD`, `eq_14_4`, `eq_14_4_bound` |
| (14.5), p. 793 | second difference, error `≤ Ch` | `dC2D`, `eq_14_5`, `eq_14_5_bound`; sharpened `eq_14_5_bound_C4` |
| p. 793 | round-off bound `E(δ, h) ≤ Ch + 2δ/h` (corrected sign) | `fd_roundoff_bound` |
| p. 793, as printed | numerator `f̃(x̄) − f̃(x̄ + h)` | `fd_roundoff_printed_counterexample` |
| p. 793 | "10 digits" illustration; machine epsilon | narrative, not formalised |
| (14.6), p. 794 | `h* = √(2δ/C)` minimises the bound | `eq_14_6` |
| (14.7), p. 794 | central-difference round-off and `h**` | `eq_14_7_bound`, `eq_14_7` (corrected), `eq_14_7_printed`, `fd_min_sq_inv`, `fd_cube_root_exists` |
| p. 794 | "same exercise" for (14.5) | `fd_second_roundoff_bound`, `fd_min_linear_inv_sq` |
| p. 794 | `h = ε^{1/3}` assuming `2/C ≈ 1` | engineering choice, not formalised |
| (14.8), p. 794 | Richardson step raises the order; leading coefficients | `richStep`, `richCoef`, `eq_14_8`, `eq_14_8_coeffs` |
| Algorithm 14.2.1, p. 795 | Steps 2–3 (the table) | `richCol`, `algorithm_14_2_1_table` |
| Algorithm 14.2.1, p. 795 | `a_{1,k+1}` has order `k + 1` (induction) | `algorithm_14_2_1` |
| p. 795 | relative-error stopping rule | heuristic without a claim, not formalised |
| p. 795 | central difference: `4ʲ − 1` variant | `algorithm_14_2_1` with `q = 2` |
| (14.9), p. 795 | central-difference Jacobian | `eq_14_9` (with `fd_deriv_line`, `eq_13_10_entry`) |
| (14.10), p. 796 | `hⱼ = h̄ max{|xⱼ|, 1}` | `eq_14_10` |
| p. 796 | CDJac, CDJacRE (GAUSS, MATLAB, Fortran) | code, not formalised |

## §14.2.2 Second-order derivatives (pp. 796–797) — `FiniteDifferences`, `MixedPartial`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 796, fn. 1 | Hessian as Jacobian of the gradient is more accurate | qualitative, not formalised |
| (14.11), p. 796 | diagonal entries by the second difference | `eq_14_11` |
| p. 797 | third-order terms drop out | `mp_even_part`, `mp_line_even` |
| (14.12), p. 797 | sum of the `±(eᵢhᵢ + eⱼhⱼ)` values | `mpD2`, `eq_14_12` |
| (14.13), p. 797 | sum of the `±(−eᵢhᵢ + eⱼhⱼ)` values | `eq_14_13` |
| (14.14), p. 797 | four-point formula (corrected), Young's theorem | `fourPoint`, `eq_14_14` |
| p. 797 | "this error is of order two" | `eq_14_14_order` |
| (14.14) as printed | duplicated term | `fourPointPrinted`, `eq_14_14_printed_counterexample` |
| p. 797 | CDHesse, CDHesseRE | code, not formalised |

## §14.3.1 Newton–Cotes formulas (pp. 798–799) — `NewtonCotes`

| Source | Claim | Lean |
| --- | --- | --- |
| (14.15), p. 798 | linear Lagrange polynomial interpolates | `ncP1`, `eq_14_15` |
| (14.16), p. 798 | trapezoid rule = `∫ P₁` | `eq_14_16` |
| (14.16) | error of the trapezoid rule (Mathlib) | `eq_14_16_error` |
| p. 799 | trapezoid has degree 1 only | `eq_14_16_not_exact` |
| (14.17), p. 798 | weights `wₖ = ∫₀ⁿ ∏(t − i)/(k − i)`; exact for degree `≤ n` | `ncWeight`, `ncRule`, `nc_basis_eval`, `eq_14_17` |
| (14.18), p. 799 | Simpson's weights `1/3, 4/3, 1/3` and rule | `simpson_weights`, `eq_14_18` |
| p. 799 | Simpson is exact for cubics | `eq_14_18_cubic` |
| fn. 4, p. 798 | ODE approach | not pursued in the text |

## §14.3.2 Gaussian formulas (pp. 799–801) — `GaussQuadrature`, `GaussRemainder`, `GaussChebyshev`, `ChangeOfVariables`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 799 | Gaussian rules: nodes and weights chosen jointly, "twice the order" | `gq_exists`, `gq_exact_of_roots`, `gq_roots`, `gq_weight_pos`, `gq_not_exact` (general weight; decision 5) |
| p. 799 | positivity of the moment functional | `gqPositive`, `gq_positive_of_Ioo`, `gq_integrable` |
| Theorem 14.3.1, p. 799 | Gauss–Chebyshev exact to degree `2K − 1`; nodes are the zeros of `T_K` | `theorem_14_3_1`, `gc_node_zero` |
| p. 799 | (13.32) equals (13.31) | `eq_13_32_gauss` |
| p. 800 | remainder `πf^{(2K)}(ξ)/(2^{2K−1}(2K)!)` | `theorem_14_3_1_remainder` (with `gc_T_eq_prod`, `gc_moments`, `gc_positive`) |
| p. 800 (behind the remainders) | Hermite interpolation and its error; mean value theorem; general Gauss remainder | `gr_hermite_unique`, `gr_hermite_exists`, `gr_monic_iterate`, `gr_hermite_error`, `gr_mean_value`, `gr_remainder` |
| (14.20), p. 800 | Gauss–Lobatto–Chebyshev rule on the extrema; exactness | `gcLobatto`, `eq_14_20`, `eq_14_20_exact`, `gc_exact_of_T` |
| (14.21), p. 800 | change of variables | `eq_14_21` (Mathlib's Jacobian theorem) |
| p. 801 | `ψ′ = (b − a)/2`, `∫ₐᵇ f = ((b − a)/2)∫₋₁¹ f(ψ)` | `gcv_interval` |
| (14.22), p. 801 | Gauss–Chebyshev on `[a, b]` (corrected `2K`) | `eq_14_22`, `gcv_node_mem` |
| (14.22) as printed | prefactor `π(b − a)/(2n)` | `eq_14_22_printed` |
| (14.23), p. 801 | product rule on a box | `eq_14_23` |
| fn. 6, p. 799 | "higher order is not always higher accuracy" | qualitative, not formalised |

## §14.3.3 Monomial integration formulas (pp. 801–803) — `MonomialRules`, `MonomialCube`

| Source | Claim | Lean |
| --- | --- | --- |
| (14.24), p. 802 | rule form; monomials; degree `d` | `msMono`, `msRule`, `msHasDegree` |
| p. 802 | symmetric-rule calculus | `ms_rule_odd`, `ms_rule_zero`, `ms_rule_single`, `ms_rule_pair22`, `ms_even_classify`, `ms_exact3`, `ms_exact5`, `ms_vertexSum_mono`, `ms_mono_flip`, `ms_prod_single`, `ms_prod_pair` |
| p. 802 | `I_{Cₙ}` and monomial moments | `cubeInt`, `cubeMoment`, `cube_moment_eq`, `cube_moment_odd`, `cube_moment_even`, `cube_mono_integral` |
| (14.25), p. 802 | degree 3, `2n + 1` nodes | `eq_14_25` |
| (14.26), p. 802 | degree 5, `2n + 2ⁿ + 1` nodes | `eq_14_26` |
| p. 803 | `V` has `2ⁿ` elements | `cube_vertex_card` |
| p. 803 | change of variable to `[aᵢ, bᵢ]` | as (14.21)–(14.22), `gcv_interval` |

## §14.4.1 Gaussian random variables (pp. 803–804) — `GaussianExpectation`, `GaussHermite`

| Source | Claim | Lean |
| --- | --- | --- |
| (14.27), p. 803 | density (corrected constant) | `geDensity`, `eq_14_27_mass` |
| (14.27) as printed | constant `π^{−n/2}` | `geDensityPrinted`, `eq_14_27_printed` |
| p. 803 | `var(x) := E(xxᵀ)` (corrected to centred) | `gh_second_moment`, `gh_var_printed_counterexample` |
| (14.28), p. 803 | `E g(x) = ∫ g f` | the left side of `eq_14_29` |
| p. 804 | `Σ = ΩΩᵀ` by Jordan or Cholesky | Chapter 12 ((12.32), (12.37)); `Ω` nonsingular is a hypothesis here |
| p. 804 | exponent `−zᵀz`, `|Σ|^{−1/2} = |Ω|⁻¹` | `ge_quad`, `eq_14_28_standardise` |
| (14.29), p. 804 | `E g = π^{−n/2} ∫ g(√2Ωz + µ)e^{−zᵀz}` | `eq_14_29` (with `ge_gauss_integral`) |

## §14.4.2 Gauss–Hermite integration (pp. 804–806) — `GaussHermite`, `GolubWelsch`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 804 | nodes from the zeros of `Hₘ` | `gh_exists`, `gh_hermite_coeff`, `gh_hermite_natDegree`, `gh_orth`, `gh_moments`, `gh_positive` |
| (14.30), p. 805 | exact to degree `2m − 1`, remainder `m!√π/(2ᵐ(2m)!) g^{(2m)}(ξ)` | `gh_exists`, `eq_14_30` (with `gh_hermite_eq_prod`) |
| (14.31), p. 805 | normal expectation by Gauss–Hermite, `ω̃ₖ = ωₖ/√π` | `eq_14_31` |
| p. 805 | Judd's tables | numerical, not formalised |
| p. 805 | Golub–Welsch: nodes are the eigenvalues of `J` | `gwJ`, `gwAlpha`, `gwBeta`, `gw_three_term`, `gw_mulVec`, `gw_eigen_of_root`, `gw_root_of_eigen` |
| p. 806 | weights = `µ₀ ×` squared first components | `gw_weight` (with `gwL`, `gw_norms`, `gw_natDegree_le`) |
| (14.32), p. 806 | Hermite: `aᵢ = 2`, `bᵢ = 0`, `cᵢ = 2(i − 1)`, `βᵢ = √(i/2)` | `gw_hermite_rec`, `eq_14_32`, `eq_14_32_nodes_weights` |
| (14.33), p. 806 | product Gauss–Hermite rule | `eq_14_33` |
| p. 806 | GH_NW.m, GH_quad.m | code, not formalised |

## §14.4.3 Monomial rules for expectations (pp. 806–809) — `MonomialGauss`, `MonomialGaussFive`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 807 | `I(z)` and the moments of `e^{−z²}` | `gaussInt`, `gaussMoment`, `gauss_moment_rec`, `gauss_moment_odd`, `gauss_moment_values`, `gauss_mono_integral`, `gauss_moment_pow`, `gauss_moment_pow22` |
| (14.34), p. 807 | degree 3, `2n` nodes | `eq_14_34` |
| (14.35), p. 807 | expectation form | `mgRule35`, `eq_14_35`, `mg_axis_map` |
| (14.36), p. 807 | degree 3, `2ⁿ` nodes | `eq_14_36` |
| (14.37), p. 807 | expectation form | `mgRule37`, `eq_14_37`, `mg_vertex_map` |
| (14.38), p. 808 | degree 5 (corrected `s`), `2n² + 1` nodes | `mgRule38`, `eq_14_38`, `eq_14_38_card` |
| (14.38) as printed | `s = √((n + 2)/2)` | `mgRule38Printed`, `eq_14_38_printed_counterexample` |
| (14.39), p. 808 | expectation form | `mgRule39`, `eq_14_39` |
| (14.40), p. 808 | degree 5, `2n + 2ⁿ` nodes (`n ≥ 3`) | `mgRule40`, `eq_14_40` |
| (14.41), p. 809 | expectation form (corrected weight) | `mgRule41`, `eq_14_41` |
| (14.41) as printed | weight `(n − 2)/(2ⁿ(n + 2)²)` | `mgRule41Printed`, `eq_14_41_printed_counterexample` |
| p. 809 | Mon_quad | code, not formalised |

## Beyond the text

General Gaussian quadrature (existence, positivity, exactness, sharpness), Hermite interpolation
with its error formula and the general Gaussian remainder are proved here following the proposal's
decision 5 (`GaussQuadrature`, `GaussRemainder`). None of the items the proposal lists as
"beyond the text, deferred" arises in this chapter.

## Problems

The chapter has no end-of-chapter Problems.
