# Source map: Analytic Techniques (Chapter 10)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 10 (Analytic Techniques,
pp. 99–124). Page numbers are the printed pages; every formula used was read from the page images.
Lean names are relative to `BFY.AnalyticTechniques` unless qualified. Levels follow the proposal
(decision 3, and decision 7 for this chapter): (a) fully, in a setting where the mathematics
exists (real analysis, finite-dimensional ODEs, finite state spaces); (b) the book's setting under
explicit hypotheses with a proved instance; (c) out of reach, with the missing mathematics named.
The chapter has no exercises. Departures and printed errors are in [corrections](corrections.md).

Reused from dependencies (imported, not re-proved). `BFYFiniteStateMFG` (`BFY.FiniteStateMFG`):
`fsm_IsSol`, `fsm_ode_exists`, `fsm_ode_unique`, `fsm_hasDerivWithinAt_Ici`,
`fsm_hasDerivWithinAt_reverse`, `fsm_nonneg_of_deriv`, `fsm_pos`, `fsm_pos_lipschitz`,
`fsm_fpField`, `fsm_fpField_lipschitz`, `fsm_fpField_continuousOn`, `fsm_fp_nonneg`,
`fsm_fp_isDistribution`, `fsm_sum_vecMul_eq_zero`, `fsm_hasDerivWithinAt_sum`,
`fsm_const_of_deriv_zero`; through it Sargent–Stachurski `IsIntensity`, `IsDistribution`.
`SetValuedFixedPoints` (`DPExtensions.SetValuedFixedPoints`): `schauder`. Mathlib: Hölder
`integral_mul_le_Lp_mul_Lq_of_nonneg`, Arzelà–Ascoli `BoundedContinuousFunction.arzela_ascoli`,
Grönwall `le_gronwallBound_of_liminf_deriv_right_le`, Markov `mul_meas_ge_le_integral_of_nonneg`.

Missing mathematics for level (c): weak derivatives and Sobolev spaces `W^{k,p}(O)` on bounded
domains, traces and the Neumann problem, Sobolev embeddings, Rellich and Aubin–Lions compactness,
the Lions–Magenes formula, the Neumann eigenbasis of `−Δ + I`, Green's functions of parabolic
operators, Campanato/Morrey spaces, linear parabolic `L^p` theory (Ladyzhenskaya et al., Thm 5.3).

## 10.1 General set-up (pp. 99–101) — definitions

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (10.1)–(10.2), p. 99 | The `N`-population HJB–FP system on `O` | (c) | not formalised: PDE system on a domain (finite-state form of the system: `BFYFiniteStateMFG`) |
| (10.3)–(10.4), p. 99 | `A = −Σ a_{kl}∂²`, `A*` | (c) | not formalised (finite-state form: the generator in `at_discL`, `fsm_fpField`) |
| (10.5), p. 100 | `a_{kl} ∈ W^{1,∞}`, uniform ellipticity `α` | (b) | enters `prop_10_12` as the constant `α` |
| (10.6)–(10.7), p. 100 | Neumann conditions | (c) | not formalised (traces); for Prop 7 packaged in `at_MaxPrinciple.adm` |
| p. 100 | Spaces `L^∞(L^p)`, `C(L²)`, `L²(W^{1,2})`, `L²((W^{1,2})*)` | (c) | not formalised (Sobolev spaces on domains) |
| (10.8)–(10.9), p. 100 | `H`, `G` measurable, continuous in `q`, `|H| + |G|² ≤ K|q|² + K` | (a) | hypotheses of `at_Heps_growth`, `at_Geps_sq_growth` |
| (10.10)–(10.11), pp. 100–101 | `|f₀|, |h| ≤ k₀(‖m‖_{L¹})`, `m₀ ∈ L²` | (a) | `at_sum_abs_beta_le` (the `L¹` norm under `β_ε`) |
| (10.12)–(10.14), p. 101 | Weak formulation | (c) | not formalised (test functions in `L²(W^{1,2})`) |

## 10.2 A priori estimates for `u` (pp. 102–110) — `Discrete`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (10.15), p. 102 | `|H(x, q)| ≤ K|q^i||q| + K` | (b) | enters `prop_10_7` as `|Lu| ≤ K` |
| Prop 7, p. 102 | `−u_t + Au = G̃·Du + Kσ`, `|σ| ≤ 1` | (b) | `at_MaxPrinciple` (the weak maximum principle invoked), `prop_10_7` |
| Prop 7, p. 102 | `|u(x₀, t₀)| ≤ max(sup|u(T)|, KT)` | (a) | false: `prop_10_7_printed_false`, `prop_10_7_printed_false_discrete`; corrected `|u| ≤ sup|u(T)| + K(T − t)`: `prop_10_7`, `prop_10_7_discrete` |
| (10.16), p. 102 | `‖u‖_{L^∞(L^∞)} ≤ K₀` | (b) | `prop_10_7_K0` (`K₀ = sup|u(T)| + KT`); finite-state: `prop_10_7_discrete` |
| Prop 7, p. 102 | The maximum principle, finite-state form (beyond the text) | (a) | `at_discMaxPrinciple`, `at_disc_maxp`, `at_bw_nonneg`, `at_nonneg_of_quasiPositive` |
| Prop 8, (10.17), p. 103 | `‖u‖_{L²(W^{1,2})} ≤ K₀` (proof in [3], exponential test functions) | (c) | not formalised: proof by reference; weak formulation in `W^{1,2}(O)` |
| Prop 9, (10.18), p. 103 | Green-weighted energy bound | (c) | not formalised: Green's functions, reflection across `∂O`; definition inconsistent (corrections 2) |
| Prop 10, (10.19)–(10.21), pp. 104–106 | `C^α` bound via Campanato, hole filling | (c) | not formalised: Campanato/Morrey spaces, parabolic fundamental solutions |
| (10.22)–(10.23), pp. 106–107 | `h ∈ L^∞(W^{2,p})`, compatibility | (c) | not formalised |
| Prop 11, (10.24)–(10.26), pp. 107–110 | `L^p(W^{2,p})` bound | (c) | not formalised: linear parabolic `L^p` theory, local charts |

## 10.3 A priori estimates for `m` (pp. 110–116) — `Energy`, `Moser`, `MoserEstimate`, `ForwardBounds`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (10.27)–(10.28), p. 110 | The generic forward problem and its weak form | (c) | not formalised (weak form in `W^{1,2}`); finite-state form `fsm_fpField` |
| Prop 12, (10.29), pp. 110–111 | `‖m‖_{L^∞(L²)} + ‖m‖_{L²(W^{1,2})} ≤ C` by `φ = m` and Grönwall | (b) | `prop_10_12` (Lions–Magenes output as hypothesis); instance `at_prop12_instance` |
| (10.30), p. 111 | `‖m‖_{L^∞(L^p)} ≤ C_p` (test with `m^{p−1}`, truncation) | (c) | not formalised: chain rule and truncation in `W^{1,2}` |
| (10.31), p. 111 | `Σ_k ∂_k a_{kl} − G_l = 0` | (a) | finite-state form: doubly stochastic generator (`hcol` in `eq_10_32_lp`, `eq_10_32`) |
| p. 111 | `∫m^p(t) ≤ ∫m₀^p` | (a) | `eq_10_32_lp` (with `at_vecMul_rpow_le`, `at_young_rpow`) |
| p. 111 | `‖m‖_{L^∞(L^p)} ≤ ‖m₀‖_{L^∞}` | (a) | false: `eq_10_32_printed_false`; corrected `‖m₀‖_{L^p}`: `eq_10_32_lp` |
| (10.32), p. 111 | `‖m‖_{L^∞(L^∞)} ≤ ‖m₀‖_{L^∞}` | (a) | `eq_10_32` (finite-state, direct) |
| p. 111 | `G̃_l = G_l − Σ_k ∂_k a_{kl}` | (c) | not formalised (definition in the PDE setting) |
| Prop 13, p. 112 | `m ∈ L^∞(L^∞)` with the stated dependence | (b) | `prop_10_13` (hypothesis (10.37) for every `p_j`); instance `at_prop13_instance`; hypotheses circular as printed (corrections 4) |
| (10.33)–(10.34), p. 112 | `m̃` (heat flow of `m₀`), `π = m − m̃` | (c) | not formalised (weak forms) |
| p. 112 | Testing with `|π|^{p−2}π`; "by standard estimation" (Young) | (a) | `at_young_pointwise`, `prop_13_young` |
| p. 112 | `∫|D|π||²|π|^{p−2} = (4/p²)∫|D|π|^{p/2}|²` | (a) | `prop_13_chain_rule` (smooth positive functions, pointwise) |
| p. 113 | Sobolev(–Poincaré) inequality ("Poincaré's inequality") | (c) | not formalised: Sobolev embedding on `O`; its output is inside (10.35) |
| (10.35), p. 113 | `d/dt∫|π|^p + (∫|π|^{pn/(n−2)})^{(n−2)/n} ≤ βp²∫|π|^{p−2}(1+|π|²)` | (b) | hypothesis `h35` of `eq_10_37_of_10_35` |
| (10.36), p. 113 | Time-integrated form ("modifying β") | (a) | `eq_10_36` (factor 2) |
| p. 113 | Interpolation `∫∫|π|^{p(1+2/n)} ≤ (sup∫|π|^p)^{2/n}∫(∫|π|^{pn/(n−2)})^{(n−2)/n}` | (a) | `prop_13_interpolation` (slice, Hölder), `prop_13_interpolation_time` |
| (10.37), p. 114 | `∫∫|π|^{p(1+2/n)} ≤ (βp²)^{1+2/n}[∫∫|π|^{p−2}(1+|π|²)]^{1+2/n}` | (a) | `eq_10_37`; from (10.35): `eq_10_37_of_10_35` |
| (10.38), p. 114 | `‖π‖_{L^{p(1+2/n)}} ≤ β^{1/p}p^{2/p}[…]^{1/p}` | (a) | `eq_10_38` |
| p. 114 | `∫∫|π|^{p−2} ≤ (∫∫|π|^p)^{(p−2)/p}(T|O|)^{2/p} ≤ max(1, ∫∫|π|^p)(T|O|)^{2/p}` | (a) | `prop_13_holder`, `at_rpow_sub_two_div_le_max` |
| p. 114 | `∫∫|π|^{p−2}(1+|π|²) ≤ max(1, ∫∫|π|^p)(1 + max(1 + T|O|))` | (a) | misprint for `max(1, T|O|)`: `at_p114_corrected`, `prop_13_holder_max`; literal reading `at_p114_printed` |
| p. 114 | `[…]^{1/p} ≤ max(1, ‖π‖_{L^p})c^{1/p}` | (a) | `at_max_one_rpow`, inside `at_moser_step` |
| (10.39), p. 114 | `max(1, ‖π‖_{L^{p(1+2/n)}}) ≤ β^{1/p}p^{2/p}max(1, ‖π‖_{L^p})` | (a) | `eq_10_39`, `at_one_le_moser_factor`, `at_moser_step` |
| p. 114 | `a = 1 + 2/n`, `p_j = 2aʲ`, `z_j = max(1, ‖π‖_{L^{p_j}})` | (a) | `at_moserP`, `at_moserP_pos`, `at_two_le_moserP`, `at_moserP_succ` |
| p. 115 | `z_{j+1} ≤ β^{1/p_j}p_j^{2/p_j}z_j` ⇒ `z_j ≤ z₀β^{Σ1/p_h}exp(Σ2 log p_h/p_h)` | (a) | `at_moser_partial`, `at_moser_bound`, `at_moser_bounded` |
| p. 115 | "Since `a > 1`, the series are converging" | (a) | `at_summable_inv_moserP`, `at_summable_log_moserP` |
| p. 115 | "Letting `j → ∞`, `‖π‖` is finite" | (a) | `at_ae_le_of_lp_bounded` |
| p. 115 | The drift term extends to `W^{1,p′}`; `m ∈ C^α`, `m ∈ L^p(W^{1,p}_loc)` | (c) | not formalised |
| Prop 14, p. 115 | `m ∈ C^α ∩ L^p(W^{1,p}_loc)`, `ṁ ∈ L^p((W^{1,p}_loc)*)` | (c) | not formalised: stated without proof ("we believe"), parabolic regularity with Neumann conditions |
| Thm 15, (10.40), pp. 115–116 | Global a priori estimates | (c) | not formalised: depends on Props 8–11, 14 |
| Cor 16, (10.41), p. 116 | Under `m₀ ≥ 0`, `∫m₀ = 1`: same bounds | (c) | not formalised as stated (depends on Thm 15) |
| Cor 16, p. 116 | Testing with `χ(t)`: `∫m(t) = 1`, hence `m ∈ L^∞(L¹)` | (a) | finite-state: `cor_10_16_discrete` |

## 10.4 Existence (pp. 116–124) — `Truncation`, `ForwardBounds`, `Galerkin`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| Thm 17, p. 116 | Existence of a solution with `m ≥ 0` and (10.41) | (c) | not formalised: Galerkin limit needs the Neumann eigenbasis, Aubin–Lions, Props 8–14 |
| p. 117 | `H_ε = H/(1 + ε|q|²)`, `G_ε = G/(1 + ε|q|)` | (a) | `at_Heps`, `at_Geps`, `at_Heps_growth`, `at_Heps_bounded`, `at_Heps_tendsto`, `at_Geps_sq_growth`, `at_Geps_sq_bounded`, `at_Geps_tendsto`, `at_norm_Geps` |
| p. 117 | `β_ε(m) = m/(1 + ε|m|)`, `β_ε⁺(m) = m⁺/(1 + ε|m|)`, `f_{0,ε}`, `h_ε` | (a) | `at_beta`, `at_betaPlus`, `at_abs_beta_le`, `at_abs_beta_le_inv`, `at_beta_lipschitz`, `at_beta_tendsto`, `at_betaPlus_nonneg`, `at_betaPlus_of_nonpos`, `at_betaPlus_of_nonneg`, `at_betaPlus_eq_beta_pos`, `at_betaPlus_lipschitz`, `at_one_add_pos` |
| (10.42)–(10.44), p. 117 | The regularised problem | (a) | finite-state forward part: `at_regField`; PDE form (c) |
| Prop 18, p. 117 | `m_ε ≥ 0` | (a) | finite-state: `prop_10_18_discrete` (with `at_betaPlusVec_lipschitz`) |
| p. 118 | Testing with `(m_ε)⁻`: the right-hand side vanishes | (a) | `at_betaPlus_mul_negPart` |
| p. 118 | Testing with `1`: `∫m_ε(t) = ∫m₀ = 1` | (a) | finite-state: `prop_10_18_discrete` (mass conservation) |
| p. 118 | `‖f_{0,ε}(·, m_ε)‖_{L^∞}, ‖h_ε‖_{L^∞} ≤ k₀(1)` | (a) | `at_sum_abs_beta_le` (`‖β_ε(m)‖_{L¹} ≤ ‖m‖_{L¹}`) |
| Prop 18, pp. 117–120 | Bounds in (10.41) uniform in `ε`, compactness, limit passage | (c) | not formalised: compact embeddings, a.e. convergence of gradients |
| (10.45)–(10.47), pp. 118–119 | Strong forms; `G̃_{ε,l}` | (c) | not formalised |
| (10.48)–(10.49), pp. 120–121 | The fixed-`ε` system with `Φ_i`, `Ψ_i` | (c) | not formalised (PDE form) |
| p. 121 | Galerkin approximation `u^{i,R} = Σc_r^iφ_r`, `m^{i,R} = Σb_r^iφ_r` | (c) | not formalised (orthonormal basis of `L²(O)` in `W^{1,2}(O)`) |
| (10.50)–(10.51), p. 121 | The forward–backward ODE system for `c`, `b` | (a) | `eq_10_50_51`, `eq_10_50_51_matrix` |
| p. 122 | "These a priori estimates are sufficient … a fixed-point argument … compact subset … Arzelà–Ascoli … the map is continuous" | (a) | `at_galMap`, `at_galSet`, `at_galSet_convex`, `at_galSet_isClosed`, `at_galSet_isCompact`, `at_isCompact_closure_lip`, `at_galMap_mapsTo`, `at_galMap_continuousOn`, `at_galLam`, `at_galRho`, `at_galLip`, `at_galIc`, `at_galIb`, `at_galCf`, `at_galBf`, `at_ext`, `at_ext_continuous`, `at_ext_of_mem`, `at_continuous_primitive`, `at_galIc_continuous`, `at_galIb_continuous`, `at_integral_exp_left`, `at_integral_exp_right` (weighted bounds replace (10.52)–(10.53), corrections 12) |
| (10.52)–(10.53), pp. 121–122 | `‖u^R‖_{L²(W^{1,2})} + ‖u^R‖_{L^∞(L²)} ≤ C`, same for `m^R`, uniformly in `R` | (c) | not formalised: `R`-uniform `W^{1,2}` bounds need the Galerkin basis in `W^{1,2}(O)` |
| (10.54)–(10.58), pp. 122–123 | Time-translate estimates, `A_R`, `(W^{1,2})*` bounds | (c) | not formalised: Neumann eigenbasis of `−Δ + I`, duality `W^{1,2}`–`(W^{1,2})*` |
| (10.59)–(10.62), pp. 123–124 | Compactness and strong convergence; limit passage | (c) | not formalised: Aubin–Lions compactness |

## Helpers (beyond the text)

| Claim | Lean |
| --- | --- |
| A nonpositive derivative within `[0, T]`; FTC for `∫₀ᵗ`; monotone integral | `at_le_of_deriv_nonpos`, `at_hasDerivWithinAt_integral`, `at_integral_le_of_nonneg` |
| `f ∈ L^P` from integrability of `f^P` | `at_memLp_of_integrable_rpow` |
| Finite-state operator and admissible functions for Proposition 7 | `at_bwField`, `at_discAdm`, `at_discL`, `at_hasDerivWithinAt_shift`, `at_discAdm_shift`, `at_discL_shift`, `at_oneStateMP` |
