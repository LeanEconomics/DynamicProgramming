# Source map: Ljungqvist and Sargent, Chapter 24 (Credible Government Policies: I)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 24, printed pp. 1011–1058. Lean names are relative to `LS.CredibleGovernmentI`;
names prefixed `cg_` (and `definition_21_4_*`, `lemma_21_4_*`, `theorem_21_4_1`,
`example_21_4_*`) are Miao's, from the dependency `DynamicGames` (namespace
`Miao.DynamicGames`, modules `CGOnePeriod`, `CGRepeated`, `CGRecursive`, `CGValueSet`,
`CGBestWorst`, `CGStokeyExample`). Departures are in [corrections](corrections.md).

Notation: a strategy profile is `CGProfile X Y = List (X × Y) → X × Y` (history oldest first);
`cg_cont σ h` is `σ|_h`, `cg_path σ` the outcome path (index `0` is the book's `t = 1`),
`cg_U δ r σ` the value `V_g(σ)`, `ls_IsSPE` LS's Definition 6, `ls_V` the SPE value set,
`ls_B` LS's operator `B`. Returns are bounded (`|r| ≤ M`) and `0 ≤ δ < 1`.

## §24.1 Introduction (pp. 1011–1013)

| Source | Claim | Lean |
| --- | --- | --- |
| §24.1, §24.1.1 | Motivation, sources of history dependence | not formalised: discursive |

## §24.2 One-period economy (pp. 1013–1016) — `OnePeriod`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1013 | `u(ξ, x, y)` strictly concave, `C¹` in `ξ`, `y` | not used: the results need only the competitive set and bounded `r` |
| Definition 1, p. 1014 | `x = f(x, y)` iff `u(x, x, y) = max_ξ u(ξ, x, y)` | `definition_24_1` |
| Definition 2, p. 1014 | `C = {u(x, x, y) = max_ξ u} = {x = h(y)}` | `definition_24_2`, `cg_CE` |
| Definitions 3–4, p. 1014 | Ramsey problem and outcome | `definition_24_3`, `cg_IsRamsey` |
| p. 1015 | Ramsey outcome no better than the dictatorial outcome | `op_dictatorial_ge_ramsey` |
| p. 1015 | Time consistency problem | instances `table_24_3_1` (`12 > 10`), `tax_time_inconsistency` |
| Definition 5, p. 1015; p. 1016 | Nash equilibrium; `(x, y) ∈ C`, `y = H(x)` | `definition_24_5`, `cg_IsNash` |
| p. 1016 | `v^N ≤ v^R` | `op_vN_le_vR` |

## §24.3 Nash and Ramsey outcomes (pp. 1016–1020) — `Taxation`, `OnePeriod`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1016 | Preferences, technology, `α ∈ (0, 1/2)` | `tax_u`, `tax_r` |
| p. 1017 | Dictatorial outcome `ℓ = 0`, `c = g = 1/2`, `W^d = 2 log(α + 1/2)` | `tax_dictatorial` |
| p. 1017 | Leisure rule `ℓ(τ) = α/(1 − τ)` on `[0, 1 − α]`, `1` above | `tax_ell`, `tax_ell_interior`, `tax_ell_corner`, `tax_household` |
| p. 1017 | `ℓ(τ)` is also the equilibrium leisure | `tax_CE_iff` |
| p. 1017 | Competitive welfare `W^c(τ)` | `tax_Wc`, `tax_Wc_interior`, `tax_Wc_corner`, `tax_Wc_continuousOn` |
| p. 1017 | Ramsey plan sets `τ < .5`, with `c, g, 1 − ℓ > 0` | `tax_ramsey_exists`, `tax_ramsey_lt_half` (also `τ > 0`), `tax_ramsey_allocation`; steps `tax_Wc_le_half`, `tax_Wc_half_lt`, `tax_Wc_zero_lt` |
| p. 1017 | Government's best response `τ = .5` if `ℓ < 1` | `tax_best_response` |
| p. 1017 | Nash: `τ = 1/2` and the continuum `τ ∈ [1 − α, 1]` with `c = g = 0` | `tax_IsNash`, `tax_nash_iff`, `tax_nash_production` |
| p. 1017 | Only Nash equilibrium with production `τ = 1/2`, welfare `W^c(1/2)` | `tax_nash_production` |
| pp. 1017–1018 | Incentive to reset `τ` after labour supply | `tax_time_inconsistency` |
| Figure 24.3.1, p. 1018 | Welfare outcomes | not formalised: figure |
| p. 1018 | Mapping to `(ξ, x, y, u, f, h, H)` | `tax_u`, `tax_CE_iff`, `tax_best_response` |
| Table 24.3.1, p. 1019 | Off-diagonal payoffs make the starred pairs `C` | `op_bbU`, `op_bbR`, `table_24_3_1_CE` |
| Table 24.3.1, p. 1019 | Ramsey `(x_H, y_H)`, Nash `(x_L, y_L)`, dictatorial not in `C` (`12 < 20`) | `table_24_3_1` |
| Figures 24.3.2–24.3.3, pp. 1020–1021 | Timing protocols; unique Nash `(x_L, y_L)` | `table_24_3_1`; figures not formalised |

## §24.4 Reputational mechanisms (pp. 1020–1025) — `FiniteRepetition`, `APS`, `Recursive`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1020 | Finite horizon, unique Nash: nothing better than Nash in any period | `fin_U`, `fin_IsSPE`, `fin_U_succ`, `fin_U_const`, `fin_unique_nash` |
| footnote 8, p. 1020 | Multiple Nash: better outcomes sustainable for a while | `exercise_24_1_e`, `exercise_24_1_f` |
| (24.4.1a,b), pp. 1022–1023 | Bellman equation with `(v₁, v₂)` | `ls_Admissible`, `ls_B` (Definitions 7–8) |
| Figure 24.4.1, p. 1024 | Taxation example at `(v₁, v₂) = (−.6, −.63)` | not formalised: figure |
| §24.4.2, p. 1025 | Recursive representation `(zʰ, zᵍ, V)` | `definition_24_11` |

## §24.5 The infinitely repeated economy (pp. 1026–1028) — `Repeated`

| Source | Claim | Lean |
| --- | --- | --- |
| (24.5.1), p. 1026 | `V_g = ((1 − δ)/δ) ∑ δᵗ r(x_t, y_t)` | `eq_24_5_1`, `cg_pathValue` |
| p. 1026 | Strategies `σʰ`, `σᵍ`, profile `σ` | `CGProfile` |
| §24.5.1, p. 1027 | A profile generates a path and a value | `rep_path_spec`, `cg_U` |
| (24.5.2), p. 1027 | Value recursion of a path | `eq_24_5_2` |
| pp. 1027–1028 | Continuation strategies `σ|_(xᵗ, yᵗ)` | `rep_cont_apply`, `cg_cont` |
| (24.5.3), p. 1028 | `V_g(σ) = (1 − δ) r(x₁, y₁) + δ V_g(σ|_(x₁, y₁))` | `eq_24_5_3` |

## §24.6 Subgame perfect equilibrium (pp. 1029–1031) — `Repeated`

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 6, p. 1029 | SPE (one-shot form) | `ls_IsSPE`, `definition_24_6` (equivalent to Miao's `cg_IsSPE`) |
| Proposition 1, p. 1029 | Continuations of an SPE are SPEs | `proposition_24_1` |
| (24.6.1), p. 1030 | Continuation outcome competitive | `eq_24_6_1` |
| (24.6.2), p. 1030 | Continuation incentive constraint | `eq_24_6_2` (indices corrected, corrections 3) |
| Lemma, p. 1030 | SPE iff (1)–(3) | `lemma_24_6` |

## §24.7 Examples of SPE (pp. 1031–1033) — `Repeated`

| Source | Claim | Lean |
| --- | --- | --- |
| §24.7.1, p. 1031 | Nash repetition is an SPE, value and continuation values `v^N` | `rep_nash_repetition` |
| (24.7.1), p. 1032 | Trigger strategy | `rep_trigger`, `rep_follow_const`, `eq_24_7_1` |
| (24.7.2), p. 1032 | Incentive constraint; strategy is an SPE with value `ṽ` | `eq_24_7_2` (corrections 8) |
| (24.7.3), p. 1032 | Equivalent form | `eq_24_7_3` |
| p. 1032 | Ramsey repetition supportable if (24.7.3) holds at Ramsey | `eq_24_7_2` with `(x̃, ỹ) = (x^R, y^R)`; instance `exercise_24_3_k` |
| p. 1033 | Objects 1–4 of the construction | `eq_24_7_2` (proof via Miao's `cg_follow_spe`) |
| §24.7.3, p. 1033 | Nash reversion works only for `δ` large | `rep_trigger_cutoff` (cutoff `G/(G + ṽ − v^N)`) |

## §24.8–24.9 Values of all SPEs; APS machinery (pp. 1034–1038) — `APS`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1034 | `V = {V_g(σ) | σ SPE}` | `ls_V`, `aps_V_eq` |
| (24.8.1), pp. 1034–1035 | First-period outcome of an SPE iff `(v₁, v₂) ∈ V × V` satisfy the IC; the pasted SPE | `eq_24_8_1` |
| Definition 7, (24.8.2), p. 1034 | Admissible 4-tuple | `ls_Admissible`; relation to Miao `aps_B_eq_image`, `aps_B_subset_cg`, `aps_B_eq_cg` |
| §24.8.1, (24.8.3), pp. 1035–1036 | Analogy with the McCall operator `T` | not formalised: analogy |
| Definition 8, p. 1036 | `B(W)` | `ls_B` |
| p. 1036 | `B` monotone | `aps_B_mono` |
| p. 1036 | `B` maps compact sets to compact sets | `aps_B_isCompact` |
| Definition 9, p. 1036 | Self-generating | `ls_SelfGenerating` |
| Theorem 1, p. 1037 | Bounded self-generating `W`: `B(W) ⊆ V` | `theorem_24_1` |
| footnote 12, p. 1037 | `ℝ` is self-generating but not meaningful | `cg_theorem_21_4_1_unbounded` (Miao: `B(ℝ) = ℝ ⊄ V`) |
| p. 1038, fact 1 | `V ⊆ B(V)` | `aps_V_subset_B` |
| p. 1038 | `V = B(V)`, largest bounded fixed point | `aps_V_eq_B` |
| p. 1038 | `V` compact | `aps_V_isCompact` |
| p. 1038, steps 1–3 | Algorithm: `W₀`, the problems for `w̄₁`, `w̲₁`, decreasing compact iterates converging to `V` | `aps_algorithm` |

## §24.10 Self-enforcing SPE (pp. 1039–1040) — `APS`

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 10, (24.10.1), p. 1039 | Self-enforcing | `ls_SelfEnforcing` |
| (24.10.2)–(24.10.3), p. 1039 | Worst value program with `v̲` as punishment | `eq_24_10_2` |
| (24.10.4), p. 1039 | The profile restarting after deviations | `aps_selfEnf`, `aps_selfEnf_cont_single`, `aps_selfEnf_cont` |
| Proposition 2, p. 1040 | Worst SPE is self-enforcing | `proposition_24_2` (corrected), `proposition_24_2_counterexample` (corrections 6) |
| §24.10.1, p. 1040 | Nash repetition is self-enforcing | `aps_nash_selfEnforcing` |
| §24.10.1, p. 1040 | Nash repetition is in general not the worst SPE | instance `exercise_24_3_i` (`v̲ = −56.25 < v^N = −25`) |

## §24.11 Recursive strategies (pp. 1040–1043) — `Recursive`

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 11, (24.11.1), p. 1040 | Recursive strategies | `definition_24_11`, `cg_recStrat`, `cg_recSeq` |
| (24.11.2), p. 1041 | Value recursion | `eq_24_11_2` |
| (24.11.3), p. 1041 | State is a promised value | `eq_24_11_3` |
| footnote 14, p. 1041 | Recursive strategies induce history-dependent strategies | `cg_recStrat`, `cg_recStrat_cont` |
| Definition 12, (24.11.4), p. 1042 | Recursive SPE iff `v ∈ V` and (1)–(3) | `definition_24_12_if` (corrected), `definition_24_12_only_if`, `definition_24_12_counterexample` (corrections 1) |
| (24.11.5), p. 1042 | `x_t = h(z^g(v_t))` | condition (1) of `definition_24_12_if` |
| p. 1043 | Recursive equilibria attain all SPE values | `cg_selfGenerating_subset_V` (Miao, the recursive strategy with states in `W`), `theorem_24_1` |

## §24.12 Examples with recursive strategies (pp. 1043–1046) — `Recursive`

| Source | Claim | Lean |
| --- | --- | --- |
| §24.12.1, p. 1044 | Nash repetition | `rs_nash_recursive` |
| (24.12.1), p. 1044 | Better-than-Nash trigger strategy is an SPE | `eq_24_12_1` |
| (24.12.2), p. 1045 | Best value supportable by Nash reversion (equality) | `eq_24_12_2` |
| (24.12.3)–(24.12.4), p. 1046 | Stick-and-carrot SPE | `eq_24_12_4` (corrected), `eq_24_12_4_counterexample` (corrections 2) |
| p. 1046 | It is self-enforcing | `rs_stickCarrot_selfEnforcing` |
| footnote 15, p. 1046 | Worst SPE may need more than one period of stick | instance `exercise_24_2_h` (20 periods) |

## §24.13 Best and worst SPE values (pp. 1047–1049) — `Recursive`, `APS`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1047, claim 1 | `V` a compact subset `[v̲, v̄]` of `[min_C r, r(x^R, y^R)]` | `rs_V_subset_Icc`, `aps_V_isCompact`; "is an interval" false: `ex_V_not_interval` (corrections 7) |
| p. 1047, claims 2–4 | Programs for worst/best; construction of SPEs for each value | `eq_24_10_2`, `eq_24_13_3`, `rs_vmax`, `eq_24_8_1` |
| (24.13.1)–(24.13.2), p. 1047 | Worst value program | `eq_24_10_2` |
| (24.13.3), footnote 16, p. 1047 | `v̲ = min_y r(h(y), H(h(y))) = min_y max_η r(h(y), η)` when `v₁ ∈ V` | `eq_24_13_3`, `rs_V_lower` |
| p. 1048 | Best SPE self-rewarding; `v̄ = max r` subject to `r ≥ (1 − δ) r(h, H) + δ v̲` | `rs_vmax` |
| (24.13.4), p. 1048 | `v₁` formula | `eq_24_13_4` |
| p. 1048 | As `δ ↘ 0` the temptation must vanish | `rs_temptation_small_delta` |
| (24.13.5)–(24.13.8), p. 1049 | Four equations; their solutions are SPE values | `eq_24_13_5` |

## §24.14 Attaining the worst (pp. 1049–1052) — `Recursive`, `TaxationRepeated`

| Source | Claim | Lean |
| --- | --- | --- |
| §24.14.1 steps 1–3, pp. 1049–1050 | Continuation values `v_{j+1} = (v_j − (1 − δ) r#)/δ`, increasing, step 3 terminates | `rs_m1`, `rs_m1_closed`, `rs_m1_mono`, `rs_m1_unbounded` (step 2 index, corrections 4) |
| §24.14.1 steps 4–5 | Method 1 is an SPE attaining `v̲` | `rs_method1` (with `rs_punish`, `rs_punish_spe`; corrections 9) |
| §24.14.2, p. 1050 | Method 2 | `rs_method2` |
| §24.14.3, p. 1050 | Method 3 | `rs_method3`; instance `exercise_24_3_j` |
| §24.14.4, p. 1051 | Repeated taxation economy on `Y = [0, τ̄]` | `taxr_X`, `taxr_Y`, `taxr_r`, `taxr_C`, `taxr_abs_le` |
| p. 1051 | Unique Nash equilibrium `τ = 0.5` | `taxr_nash_iff` |
| p. 1051 | "For a sufficiently small ε the worst one-period competitive equilibrium is `[ℓ(τ̄), τ̄]`" | not formalised: qualitative claim not used (the worst value uses `r(ℓ(τ̄), 1/2)`) |
| p. 1051 | `v̲ = r(ℓ(τ̄), 1/2) ≈ −0.9613` is the worst value, `v^N ≈ −0.7863` | `taxr_V_lower`, `taxr_worst_value`, `taxr_book_worst` (closed forms `3/4 + 2 log(17/40)`, `3/5 − 2 log 2`) |
| p. 1051 | `τ^R = 0.3013`, `v^R = −0.6801` | not formalised as decimals (transcendental maximiser); `τ^R ∈ (0, 1/2)` is `tax_ramsey_lt_half` |
| p. 1051 | `v_abreu = −0.7370 > v^N`: stick-and-carrot not worse than Nash | `taxr_book_abreu` |
| Figures 24.14.1–24.14.2, pp. 1051–1052 | Continuation values and tax rates of methods 1–2 | not formalised: figures |
| p. 1052 | Nash-reversion cutoff `0.2194` | `taxr_nash_reversion_cutoff` (formula); decimal recomputed `≈ 0.2647` (corrections 5) |

## §24.15–24.16 Interpretations, extensions (pp. 1053–1054)

| Source | Claim | Lean |
| --- | --- | --- |
| §24.15, §24.16, footnotes 17–18 | Expectations traps, learning, Chang, Phelan–Stacchetti | not formalised: discursive |

## Exercises (pp. 1054–1058) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 24.1 (a) | Nash `(x_M, y_M)`, Ramsey `(x_H, y_H)` | `ex241_r2`, `ex241_C`, `exercise_24_1_a` |
| Ex 24.1 (b) | Twice repeated: Ramsey not supportable | `exercise_24_1_b` (via `fin_unique_nash`) |
| Ex 24.1 (c) | Three times: not in the first or second period | `exercise_24_1_c` |
| Ex 24.1 (d) | Nash equilibria of the 3×3 table | `ex241_r3`, `exercise_24_1_d` |
| Ex 24.1 (e) | Twice repeated SPE supporting Ramsey; values of `δ` | `ex241_σe`, `exercise_24_1_e` (`δ ≥ 5/7`; corrections 10) |
| Ex 24.1 (f) | Three times, `δ = .8`; uniqueness | `ex241_σf`, `ex241_σf'`, `exercise_24_1_f` (not unique) |
| Ex 24.2 (a) | Ramsey outcome | `ex242_r`, `exercise_24_2_a` |
| Ex 24.2 (b) | Define Nash | `cg_IsNash`, `definition_24_5` |
| Ex 24.2 (c) | No pure-strategy Nash | `exercise_24_2_c` |
| Ex 24.2 (d) | Define SPE | `exercise_24_2_d` (`ls_IsSPE`) |
| Ex 24.2 (e) | Worst SPE value `1` | `ex242_spe`, `ex242_V`, `exercise_24_2_e` (for `20/29 ≤ δ < 1`) |
| Ex 24.2 (f) | `δ = (1/10)^{1/20}`; Ramsey repetition sustainable; the SPE | `ex242_delta`, `exercise_24_2_f` |
| Ex 24.2 (g) | Best SPE value `10` | `exercise_24_2_g` |
| Ex 24.2 (h) | Worst SPE outcome path | `ex242_s`, `ex242_s_step`, `exercise_24_2_h` (20 periods of `(x_L, y_L)`, then `(x_H, y_H)`) |
| Ex 24.2 (i) | `v₁ = 1/δ` and `σ¹` | `exercise_24_2_i` |
| Ex 24.2 (j) | `v₂ = 1/δ²` and `σ²` | `exercise_24_2_j` |
| Ex 24.2 (k) | `v_j = δ^{−j}`, paths | `exercise_24_2_k` |
| Ex 24.2 (l) | Lowest `δ` for Ramsey repetition | `exercise_24_2_l` (bounds `10/19` necessary, `20/29` sufficient); exact value beyond the text, deferred |
| Ex 24.3 (a) | `x = y`, `U = U*` | `ex243_r`, `exercise_24_3_a` |
| Ex 24.3 (b) | Best response `H(x)` | `ex243_H`, `exercise_24_3_b`, `ex243_br` |
| Ex 24.3 (c) | Nash `y = θU*` | `exercise_24_3_c` |
| Ex 24.3 (d) | Ramsey `y = 0` | `exercise_24_3_d` |
| Ex 24.3 (e) | Ramsey better than Nash | `exercise_24_3_e` |
| Ex 24.3 (f) | Define SPE | `ls_IsSPE`, `definition_24_6` (on `ex243_K × ex243_K`, `ex243_rK`, `ex243_C`) |
| Ex 24.3 (g) | Define recursive SPE | `definition_24_12_if`, `definition_24_12_only_if` |
| Ex 24.3 (h) | Recursive SPE repeating Nash | `exercise_24_3_h` |
| Ex 24.3 (i) | `δ = .95`: worst, Ramsey, Nash, Abreu values | `ex243_V_bounds`, `exercise_24_3_i` (`−56.25`, `−12.5`, `−25`, `−15`) |
| Ex 24.3 (j) | Recursive SPE attaining the worst | `ex243_yt`, `ex243_zj`, `exercise_24_3_j` (method 3) |
| Ex 24.3 (k) | Cutoff `δ_c` | `exercise_24_3_k` (`1/(2 + θ²) = 1/3`) |
| Ex 24.3 (l) | Cutoff `δ̃_c`, worst value there | `exercise_24_3_l` (`1/8`, `−56.25`) |
| Ex 24.3 (m) | `δ = .08`: best and worst values | `exercise_24_3_m` (strictly inside `(−56.25, −12.5)`); the decimals (solutions of the four equations) are computational, not formalised |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| Exact lowest `δ` in Exercise 24.2 (l) | beyond the text, deferred (bounds `exercise_24_2_l`) |
