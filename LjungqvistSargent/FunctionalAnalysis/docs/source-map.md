# Source map: Ljungqvist and Sargent, Appendix A

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Appendix A, Functional Analysis, printed pp. 1373–1384. The appendix has no exercises.
Lean names are relative to `LS.FunctionalAnalysis`. Departures from the book are in
[corrections](corrections.md).

Reused from dependencies:
- **Mathlib:** `MetricSpace`, `lp` and its completeness, `C(Icc 0 T, ℝ)`, `ContractingWith`,
  `BoundedContinuousFunction`, `eLpNorm'_add_le` (Minkowski).
- **SLP `MathematicalPreliminaries`** (`StokeyLucasPrescott.MathematicalPreliminaries`):
  `theorem_3_3` (Blackwell on bounded functions), `IsBdd`, `supDist`, `ciSup_add_const`,
  `IsMetric`, `IsCauchy`, `Converges`, `IsCompleteFor`, `IsCauchy.of_converges`, `limit_unique`,
  `ext`, `l1`, `integral_pos_of_pos`, and the ramps `stepRamp` with `isCauchy_stepRamp`,
  `limit_eq_zero_left` and `limit_eq_one_right`.
- **SLP `DeterministicDP`** (`StokeyLucasPrescott.DeterministicDP`): `blackwell`, `bellman`,
  `bellman_mono`, `bellman_add_const`, `bellman_contraction`, `theorem_4_6`,
  `exists_bellman_argmax`, `corollary_1`, `isClosed_concave`, `cmb`, `IsConcaveS`, and
  Assumptions 4.3, 4.4 and 4.8.
- **Sargent–Stachurski `AdditionalApplications`** (`SargentStachurski.AdditionalApplications`):
  `gfun`, `hstar`, `hstar_unique` (the continuation value of §8.1.2.1).

Not used: `RecursiveDecisionProcesses` (`RDP.howard`) and `AbstractDecisionProcesses`
(`ADP.bellman_eq_of_howard_eq`). Both are order-theoretic, on finite or abstract value spaces.
Theorem A.2.1 is proved in its own setting on `X →ᵇ ℝ` (`PolicySystem`), which later chapters
need, so neither is needed.

## A.1 Metric spaces and operators (pp. 1373–1379)

| Source | Claim | Lean |
| --- | --- | --- |
| Def A.1.1, p. 1373 | M1–M4 | `def_A_1_1` |
| Ex A.1, p. 1373 | `ℓᵖ[0, ∞)`: `∑|x_t|ᵖ` converges; `d_p` is a metric | `example_A_1_mem`, `example_A_1` |
| Ex A.2, p. 1373 | `ℓ^∞[0, ∞)`, `d_∞ = sup_t |x_t − y_t|` | `example_A_2` |
| Ex A.3, p. 1373 | two-sided `ℓᵖ(−∞, ∞)` | `example_A_3` |
| Ex A.4, p. 1374 | two-sided `ℓ^∞(−∞, ∞)` | `example_A_4` |
| Ex A.5, p. 1374 | `(C[0, T], d_p)`, `d_p = (∫|x − y|ᵖ)^{1/p}`, is a metric | `distLp`, `example_A_5`, `lsfa_integral_rpow_eq_eLpNorm'` |
| Ex A.6, p. 1374 | `(C[0, T], d_∞)` | `example_A_6` |
| Def A.1.2, p. 1374 | Cauchy sequence | `def_A_1_2` |
| Def A.1.3, p. 1374 | convergence | `def_A_1_3` |
| Lemma A.1.1, p. 1374 | convergent ⇒ Cauchy (book's proof) | `lemma_A_1_1` |
| p. 1375 | `tⁿ` converges pointwise to `x₀ = 1_{t = 1}` | `powSeq`, `powSeq_tendsto_pointwise` |
| p. 1375 | `d₂(tᵐ, tⁿ)² = 1/(2n+1) + 1/(2m+1) − 2/(m+n+1)` | `eq_d2_powSeq` |
| p. 1375 | `{tⁿ}` Cauchy in `(C[0, 1], d₂)` | `powSeq_isCauchy_d2` |
| p. 1375 | the limit `x₀` is not continuous | `not_exists_continuous_pointwise_limit` |
| p. 1375 | "the limit point … does not belong to" `(C[0, T], d₂)`: **false**, the `d₂` limit is `0` | `powSeq_converges_zero_d2`, `powSeq_d2_limit_eq_zero`, `lsfa_d2_powSeq_zero` (correction 1) |
| p. 1375 | `sup_n sup_t |tⁿ − tᵐ| = 1` for fixed `m` | `iSup_dist_powSeq`, `lsfa_dist_powSeq_le_one` |
| p. 1375 | parenthetical `sup_n = lim_n` for fixed `t`: **false** step | `powSeq_sup_ne_lim` (correction 2) |
| pp. 1375–1376 | `{tⁿ}` not Cauchy in `(C[0, 1], d_∞)` | `powSeq_not_cauchySeq` |
| p. 1376 | Cauchy-ness depends on the metric | `powSeq_isCauchy_d2` with `powSeq_not_cauchySeq` |
| Def A.1.4, p. 1376 | complete metric space | `def_A_1_4` |
| p. 1376 | `(ℓᵖ[0, ∞), d_p)`, `1 ≤ p < ∞`, complete | `example_A_1` |
| p. 1376 | `(ℓ^∞[0, ∞), d_∞)` complete | `example_A_2` |
| p. 1376 | `(C[0, T], d_∞)` complete | `example_A_6` |
| p. 1376 | `(C[0, T], d_p)`, `1 ≤ p < ∞`, not complete | `not_isComplete_distLp`, `isCauchy_distLp_ramp`, `lsfa_converges_l1_of_distLp`, `lsfa_le_eps_add_rpow`, `lsfa_integral_abs_le` |
| p. 1376 | "we have already shown by counterexample that `(C[0, 1], d₂)` is not complete": the argument fails | `powSeq_d2_limit_eq_zero`; the claim itself is `not_isComplete_distLp` (correction 1) |
| p. 1376, fn. 1 and text | proofs in Naylor–Sell, Luenberger | citations |
| Def A.1.5, p. 1376 | operator `f : X → X` | the type `X → X` |
| Def A.1.6, pp. 1376–1377 | continuity of an operator | `def_A_1_6` |
| Def A.1.7, p. 1377 | contraction | `IsContractionLS`, `isContractionLS_iff` |
| p. 1377 | a contraction is continuous | `IsContractionLS.continuous` |
| Thm A.1.1, p. 1377 | contraction mapping theorem | `theorem_A_1_1` (nonempty `X`, correction 3), `theorem_A_1_1_rate` |
| p. 1377, (∗) | `d(xₙ, xₘ) ≤ kᵐ d(x_{n−m}, x)` | `eq_star`, `IsContractionLS.dist_iterate` |
| p. 1377 | triangle-inequality step | `lsfa_dist_iterate_self_le` |
| p. 1378, (†) | `d(xₙ, xₘ) ≤ kᵐ/(1 − k) d(x₁, x)` | `eq_dagger` (correction 4) |
| p. 1378 | `{xₙ}` Cauchy | `lsfa_cauchySeq_iterate` |
| p. 1378 | the limit is a fixed point; uniqueness | `theorem_A_1_1`, `contraction_fixedPoint_unique` |
| Def A.1.8, p. 1378 | pointwise order of functions | `def_A_1_8` |
| Thm A.1.2, pp. 1378–1379 | Blackwell's sufficient conditions | `theorem_A_1_2` (bounded functions), `theorem_A_1_2_bcf` (`Y →ᵇ ℝ`) |
| Thm A.1.2 | "`T` is a contraction mapping with modulus `β`" | `blackwell_contractingWith`, `blackwell_fixedPoint` |
| p. 1378, fn. 2 | Blackwell (1965) Thm 5; SLP | citation |

## A.2 Discounted dynamic programming (pp. 1379–1380)

| Source | Claim | Lean |
| --- | --- | --- |
| (A.2.1), p. 1379 | the functional equation and `T` (control form) | `lsBellman` |
| (A.2.1) | the constraint `x′ ≤ g(x, u)`; equality form for nondecreasing `v` | `lsfa_iSup_le_of_monotone` (correction 6) |
| p. 1379 | `T` maps bounded functions to bounded functions | `lsBellman_isBdd`, `lsfa_bddAbove_lsBellman` |
| p. 1379 | `C_b(X)` with `d_∞` is complete | `section_A_2` |
| p. 1379 | `T` maps `C_b(X)` into `C_b(X)` (cited to SLP) | SLP `bellman` (Theorem of the Maximum), in `section_A_2` |
| p. 1379, fn. 3 | "the most difficult pieces" | narrative |
| p. 1380 | `T` monotone | `lsBellman_mono`, `section_A_2` |
| p. 1380 | `T(v + c) = Tv + βc` | `lsBellman_add_const`, `section_A_2` |
| p. 1380 | `T` contraction; unique fixed point in `C_b(X)` | `lsBellman_contraction`, `section_A_2` |
| p. 1380 | `vⁿ = Tⁿv⁰ → v` in `d_∞`, i.e. uniformly | `section_A_2` |
| p. 1380 | `T` maps concave into concave; `v` concave | `lsfa_bellman_maps_concave`, `section_A_2_concave` (correction 7) |

## A.2.1 Policy improvement algorithm (pp. 1380–1382)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1380 | `T_µ v = r(x, µ(x)) + βv(g(x, µ(x)))` | `detPolicyOp`; abstract `PolicySystem.Tσ` |
| p. 1381 | `T_µ` maps bounded continuous into bounded continuous: **false** for discontinuous `µ` | `lsfa_policyOp_discontinuous` (correction 5) |
| p. 1381 | "`C` … mapping `X` into `X`" | read as `X` into `ℝ` (correction 8) |
| p. 1381, items 1–2 | `T_µ` monotone and discounts | `PolicySystem.mono`, `PolicySystem.disc`, `detSystem` |
| p. 1381 | `T_µ` contraction; `v_µ` unique fixed point | `PolicySystem.Tσ_contraction`, `PolicySystem.value`, `PolicySystem.value_fixed`, `PolicySystem.value_unique` |
| p. 1381 | `v_µ = lim_k T_µᵏ v₀` | `PolicySystem.tendsto_value` |
| p. 1381 | `v_µ` is the value of following `µ` forever | `detValue_eq_tsum`, `detPath` |
| Thm A.2.1, p. 1381 | `v_µ̄ ≥ v_µ` | `PolicySystem.theorem_A_2_1` |
| Thm A.2.1 | `µ` not optimal ⇒ `v_µ̄(x) > v_µ(x)` somewhere | `PolicySystem.theorem_A_2_1_strict` |
| p. 1382, proof | `T_µ̄ v_µ ≥ v_µ`, iterate, monotone limit | `PolicySystem.le_value_of_le`, `PolicySystem.lsfa_isClosed_ge` |
| p. 1382, proof | `v_µ̄ = v_µ` ⇒ Bellman equation | `PolicySystem.theorem_A_2_1` |
| p. 1382 | optimality = Bellman equation | `PolicySystem.isOptimal_iff`, `PolicySystem.value_le_vstar`, `PolicySystem.exists_optimal`, `PolicySystem.vstar_unique` |
| p. 1382 | the two-step algorithm "iterates to convergence" | `PolicySystem.policyIteration`, `PolicySystem.policyIteration_mono`, `PolicySystem.policyIteration_ge_iterate`, `PolicySystem.policyIteration_tendsto`, `PolicySystem.T_value_le` |
| p. 1382 | `T` is monotone, discounts, contraction | `PolicySystem.T_mono`, `PolicySystem.T_disc`, `PolicySystem.T_contraction` |
| p. 1382 | "much faster than iterating on the Bellman equation" | computational claim, not formalised (the rate `Tᵏv_{µ₀} ≤ v_{µₖ}` is `policyIteration_ge_iterate`) |
| p. 1382, fn. 4 | unimprovable policies | `PolicySystem.theorem_A_2_1_strict` (an unimprovable policy is optimal) |
| — | the deterministic problem as a `PolicySystem` | `detBellman`, `detSystem` |

## A.2.2 A search problem (pp. 1383–1384)

| Source | Claim | Lean |
| --- | --- | --- |
| (A.2.2), p. 1383 | `v(w) = max{w/(1 − β), β∫v dF}` | `mcCall_fixedPoint_eq` |
| p. 1383 | `(C[0, w̄], d_∞)` complete | `Icc 0 w̄ →ᵇ ℝ` (Mathlib), used in `section_A_2_2` |
| (A.2.3), p. 1383 | the operator `T`; maps `C[0, w̄]` into itself | `mcCall`, `mcCall_apply` |
| p. 1383 | `T` monotone | `mcCall_mono` |
| p. 1384 | `T(f + c) = max{w/(1−β), β∫f dF + βc} ≤ Tf + βc` | `mcCall_add_const`, `mcCall_disc` |
| p. 1384 | `T` contraction; unique solution in `C[0, w̄]`; uniform convergence | `section_A_2_2` |
| — | the solution's continuation value is Sargent–Stachurski's `h*` | `mcCall_fixedPoint_eq`, `lsfa_integrable_wage` |

## Beyond the text, deferred

None for this appendix: the proposal lists no beyond-the-text items for Appendix A.
