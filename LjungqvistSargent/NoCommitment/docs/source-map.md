# Source map: Ljungqvist and Sargent, Chapter 22 (Equilibrium without Commitment)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 22, printed pp. 933–985. Lean names are relative to `LS.NoCommitment`; names
prefixed `LS.IncentivesInsurance.` are from the dependency `LSIncentivesInsurance` (Chapter 21)
and `Miao.RecursiveContracts.` from `RecursiveContracts`. Departures are in
[corrections](corrections.md).

Notation: states are `Fin S` (or `Fin (n + 1)`, ordered by the endowment), probabilities `p` (the
book's `Π`), consumption intervals `[lo s, hi s]` (the book's `[c̲_s, c̄_s]`), the interval rule
`clampC`, and the value of an efficient contract with implicit consumption `c△` is
`pathVal β p lo hi u c△` (type 1, the book's `v(c△)`) or `pathVal β p lo hi (u(1 − ·)) c△`
(type 2, the book's `P(v(c△))`).

## §22.1–§22.2 Two-sided lack of commitment; a closed system (pp. 933–936) — `Environment`

| Source | Claim | Lean |
| --- | --- | --- |
| §22.1, pp. 933–934 | Motivation; Thomas–Worrall, Kocherlakota | not formalised: discursive |
| p. 935 | Endowments `y_s`, `1 − y_s`, i.i.d.; autarky value (21.3.2) | `vaut`, `env_vaut_tsum`, `env_vaut_recursion` |
| (22.2.1a,b), p. 935 | Sustainability on histories | recursive form: the participation constraints (22.3.1c,d) in `twFeas`; Kehoe–Levine finite-history form in `dc_KL_budget_convex` |
| (22.2.2a–c), p. 935 | Ex ante frontier `Q(△)` | through `twT` (conditional frontiers) and `pathVal` (values along efficient contracts) |

## §22.3 Recursive formulation (pp. 936–938) — `Bellman`, `FOC`

| Source | Claim | Lean |
| --- | --- | --- |
| (22.3.1a–e), p. 936 | Bellman equation for `Q_s` | `twFeas`, `twObj`, `twSet`, `twT`; fixed point instance `bm_linear_fixed_point` |
| (22.3.1f), (22.3.2), p. 937 | `χ_j ∈ [0, x̄_j]`, `Q_j(x̄_j) = 0` | `eq_22_3_1f` |
| p. 937 | `Q_j` decreasing, strictly concave, `C¹` (Thomas–Worrall) | not re-proved (Blackwell's discounting condition fails; see corrections 4); operator properties `bm_antitone`, `bm_mono_Q`; used as explicit hypotheses |
| (22.3.3a,b), (22.3.4), p. 937 | First-order and envelope conditions | hypotheses of `eq_22_3_5a`, `eq_22_3_5b`; sufficiency `foc_sufficiency` |
| (22.3.5a,b), p. 938 | `Q_s'(x) = −u'(1 − c)/u'(c)`, `Q_s'(x) = (1 + θ_j)Q_j'(χ_j) + λ_j` | `eq_22_3_5a`, `eq_22_3_5b` |
| footnote 5, p. 937 | Nonnegativity of consumption not binding | consequence of (22.4.9): `eq_22_4_9_le`, `eq_22_4_9_ge` |

## §22.4 Equilibrium consumption (pp. 938–944) — `FOC`, `PathValue`, `Bellman`, `Intervals`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 938 | `c` increasing in `x`; `g⁻¹(c) = −u'(1 − c)/u'(c)` strictly decreasing and negative | `ginv`, `foc_ginv_strictAnti`, `foc_ginv_neg` |
| (22.4.1)–(22.4.2), p. 938 | `g⁻¹(c) = (1 + θ_j) g⁻¹(c_j) + λ_j` | `eq_22_4_2` |
| p. 939 | Regions 1–3 | `foc_region_1`, `foc_region_2`, `foc_region_3` |
| (22.4.3), p. 940 | Interval rule `c_j = max(c̲_j, min(c, c̄_j))` | from the first-order conditions `eq_22_4_3_foc`; the three regions of the rule `eq_22_4_3` |
| pp. 939–940 | Amnesia | `eq_22_4_3_foc` (the binding branches do not depend on `c`) |
| (22.4.5), p. 940; footnote 6, p. 941 | Shift identity | operator form `bm_shift_set`, `bm_shift_operator`; every fixed point `eq_22_4_5` |
| (22.4.6), p. 941 | Its derivative | `eq_22_4_6` |
| (22.4.7), p. 941 | `Q_k(x̄_q + u(y_q) − u(y_k)) > 0` | `eq_22_4_7` |
| p. 941 | `x̄_k > x̄_q + u(y_q) − u(y_k)` | `iv_xbar_gt` |
| (22.4.8), p. 942 | `Q_k'(x̄_k) < Q_q'(x̄_q)` | `eq_22_4_8`, `iv_deriv_lt` |
| (22.4.4), p. 940 | `y_k > y_q ⇒ c̄_k > c̄_q` and `c̲_k > c̲_q` | `eq_22_4_4_upper`; the lower endpoints (left to the reader) `eq_22_4_4_lower` |
| (22.4.9)–(22.4.10), pp. 942–943 | `y_s ≤ c̄_s`, `y_S = c̄_S`, `χ_j = x̄_j` | `eq_22_4_9_le`, `eq_22_4_9_top` |
| p. 943 | `y_s ≥ c̲_s`, `y_1 = c̲_1` (left to the reader) | `eq_22_4_9_ge`, `eq_22_4_9_bottom` |
| §22.4.4, pp. 943–944 | One degenerate interval ⇒ autarky | `iv_degenerate` |
| footnote 7, p. 943 | Contradiction if `Q_k(χ_k) > 0` | not formalised separately: covered by `iv_degenerate` |

## §22.5 Pareto frontier and ex ante division of the gains (pp. 944–945) — `PathValue`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 944 | `c△ = c̲_1` gives `△ = 0` | `eq_22_5_low` |
| p. 945 | `c△ = c̄_S` gives `△_max = Σ_j Π_j x̄_j` | `eq_22_5_high` |
| p. 945 | `Q(0) = △_max` by symmetry, `Q(△_max) = 0` | `eq_22_9_1d` with `eq_22_5_high` (symmetry), `eq_22_5_low` (by symmetry for type 2) |

## §22.6 Consumption distribution (pp. 945–948) — `Distribution`

| Source | Claim | Lean |
| --- | --- | --- |
| (22.6.1a,b), p. 945 | `c_min = c̄_1`, `c_max = c̲_S` | `eq_22_6_1` |
| p. 945 | First best iff `c_min ≥ c_max` | `cd_first_best_iff` |
| (22.6.2a,b), p. 946 | Ranges of next-period consumption | `eq_22_6_2a`, `eq_22_6_2b` |
| (22.6.3a,b), p. 947 | Monotone convergence with first-best allocations | `eq_22_6_3a`, `eq_22_6_3b`, `cpath`, `cd_path_monotone` |
| p. 947 | `c_max` absorbing, reached when `y_S` is drawn | `cd_absorb`, `cd_not_absorbed`, `cd_absorb_prob`, `cd_absorb_tendsto` |
| (22.6.4), p. 948 | Ergodic set, invariance | `eq_22_6_4`, `cd_enter`, `cd_last_const` |
| p. 948 | Unique asymptotic distribution | uniqueness `pushK`, `cd_invariant_unique`; existence not formalised (finite chain) |
| p. 948 | Autarky: ergodic set `{y_j}` | `cd_autarky` |

## §22.7 Alternative recursive formulation (pp. 948–949) — `Bellman`

| Source | Claim | Lean |
| --- | --- | --- |
| (22.7.1a–f), pp. 948–949 | Kocherlakota's Bellman equation | its constraints in Thomas–Worrall form: `eq_22_7_w` |
| p. 949 | `w_s = v_aut + Σ_j Π_j χ_j` | `eq_22_7_w` |
| p. 949 | `v_max = v_aut + △_max` | `eq_22_7_vmax` |

## §22.8 Pareto frontier revisited (pp. 950–954) — `PathValue`

| Source | Claim | Lean |
| --- | --- | --- |
| (22.8.1a,b), p. 950 | `c_s = c△ + max{0, c̲_s − c△} − max{0, c△ − c̄_s}`, `w_s = v(c_s)` | `eq_22_8_1a`, `clampC`, `pathVal` |
| (22.8.2a–c), p. 950 | Partition `S_o`, `S_−`, `S_+` | `eq_22_8_2`, `soSet` |
| (22.8.3), p. 950 | Recursion for `v(c△)` | `eq_22_8_3` (with `pv_summable`, `pv_iterate_bound`, `pv_avg_bound`) |
| (22.8.4)–(22.8.5), p. 951 | Solved forms for `v` and `P(v)` | `eq_22_8_4` (with `f = u(1 − ·)` for (22.8.5)) |
| §22.8.1, (22.8.6)–(22.8.7), pp. 951–953 | Continuity in `c△` | `pv_continuous` (every `c△`), `pv_avg_continuous`, `pv_clampC_continuous` |
| p. 950 | `v` increasing in `c△` | `pv_monotone`, `pv_avg_monotone`, `pv_clampC_mono`, `pv_clampC_mem` |
| (22.8.8), p. 953 | `P'(v(c△)) = −u'(1 − c△)/u'(c△)` where `S_o` is nonempty | `pv_hasDerivAt`, `eq_22_8_8` (at `c△` not an interval endpoint) |
| p. 953 | Derivative unchanged where `S_o` changes; knife edge `c̄_k = c̲_{k+1}` | not formalised: one-sided derivatives at endpoints ("it can be verified") |
| (22.8.9), p. 954 | `v` constant on a gap | `eq_22_8_9`, `pv_gap_clamp` |
| p. 954 | Kink: left slope > right slope | `pv_kink` (with `foc_ginv_strictAnti`) |
| footnote 8, p. 954 | Koeppl's sufficient condition | `pv_hasDerivAt` (differentiability when `S_o ≠ ∅`) |

## §22.9 Continuation values à la Kocherlakota (pp. 955–959) — `Symmetry`, `Environment`

| Source | Claim | Lean |
| --- | --- | --- |
| (22.9.1a,b), p. 955 | Symmetric environment | hypotheses `p (rev j) = p j`, `y (rev j) = 1 − y j`; `env_mean_half`, `env_vaut_symm` |
| (22.9.1c), p. 955 | Symmetric intervals | `eq_22_9_1c` (taken as hypothesis, see corrections 5) |
| (22.9.1d), p. 955 | `v(c△) = P(v(1 − c△))` | `eq_22_9_1d`, `pv_clampC_symm` |
| (22.9.2), p. 955 | No first best ⇒ `c̲_S > .5` | `eq_22_9_2` |
| (22.9.3), p. 956 | `ĉ_i = min{c̄_i, c̲_S}` | `eq_22_9_3` |
| (22.9.4), p. 956 | `v(c̲_S) − P(v(c̲_S))` as a sum | `eq_22_9_4` |
| (22.9.5), cases a–d, pp. 956–957 | `ĉ_i ≥ 1 − ĉ_{S+1−i}`, strict for `1 < i < S` | `eq_22_9_5`, `sy_reflect`, `sy_eq_first`, `sy_eq_last` |
| p. 957 | `S > 2`: nondegenerate | `sy_nondegenerate` |
| pp. 957–958 | `S = 2`: degenerate (Kocherlakota Prop. 4.2 corrected) | `sy_degenerate_two` |
| §22.9.2, pp. 958–959 | Continuation values not responding to binding constraints | `sy_flat` |

## §22.10 A two-state example (pp. 959–965) — `TwoState`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 960 | `v_aut = .5[u(y) + u(1 − y)]/(1 − β)` | `exercise_22_5_c` |
| (22.10.1), p. 960 | `v⁺ = v⁻ = v = .5[u(c) + u(1 − c)]/(1 − β)` | `eq_22_10_1` |
| (22.10.2a,b), p. 961 | The problem for `c`; welfare decreasing in `c` | `eq_22_10_2`, `ts_welfare_strictAnti`, `ts_sum_antitone` |
| p. 961 | `c = .536` at `(β, γ, y) = (.85, 1.1, .6)` | not formalised: numerical (Figures 22.10.1–2); checked in `scratch/ch22_two_state.py` |
| (22.10.3a,b)–(22.10.6), pp. 962–963 | `P(v_max) = v_aut`, `c⁺ = y` | `eq_22_10_6` |
| (22.10.7), p. 963 | `v_max = [u(y) + u(1 − c) + βv]/(2 − β)` | `eq_22_10_7` |
| p. 963 | `dP(v̂)/dv̂ = −u'(1 − c⁺)/u'(c⁺)` | `ts_dP_dv` |
| pp. 963–964 | Kink at `v̄`: slopes `< −1` and `> −1` | `ts_kink` |
| footnote 10, p. 963 | Upper endpoint `y_S` of `c△` | `eq_22_10_6` (`c⁺ = y`) |
| footnote 11, p. 965 | State vector `[x₁, x₂]` | `ts_footnote_11` |
| Figure 22.10.3; §22.10.2 | Interpretation | not formalised: figure and narrative |

## §22.11 A three-state example (pp. 965–973) — `ThreeState`

| Source | Claim | Lean |
| --- | --- | --- |
| (22.11.1)–(22.11.3), pp. 966–967 | Ergodic set, binding constraints | `eq_22_6_4` (general) |
| (22.11.4a,b), p. 967 | `w̄⁺ = ŵ⁺`, `w̄⁻ = ŵ⁻` | `eq_22_11_4` |
| (22.11.5a,b), p. 967 | Closed forms | `eq_22_11_5a`, `eq_22_11_5b` |
| (22.11.6), p. 968; Figures 22.11.1–22.11.3 | The optimisation; `Π ≈ .4`, `.94` | not formalised: numerical |
| footnote 12, p. 970 | `ĉ = c̲_2 > .5` once risk sharing is viable | `iv_degenerate` (nondegenerate intervals) with `eq_22_4_9_le`; not formalised as a separate statement |
| §22.11.2, pp. 972–973 | Frontier formulas; flat stretch `c△ ∈ [ĉ, c]`, `P(w⁺) = w⁻` | `th_frontier_low`, `th_frontier_high` |
| Figure 22.11.4 | Kinks | not formalised: figure (kinks: `pv_kink`) |

## §22.12–§22.13 Empirical motivation; generalisation (pp. 974–975)

| Source | Claim | Lean |
| --- | --- | --- |
| §22.12, p. 974 | Mace, Cochrane, Townsend | not formalised: empirical narrative |
| §22.13, pp. 974–975; footnote 13 | Ligon–Thomas–Worrall, Markov endowments | not formalised: discursive (the interval rule `eq_22_4_3_foc` is the i.i.d. case) |

## §22.14 Decentralization: Kehoe–Levine (pp. 975–976) — `Decentralization`

| Source | Claim | Lean |
| --- | --- | --- |
| (22.14.1a,b), p. 975 | Budget constraints | in `dc_KL_budget_convex` |
| p. 975 | Restricted budget sets convex | `dc_KL_budget_convex` (finitely many histories) |
| p. 975 | Second welfare theorem implements the optimum | beyond the text, deferred (infinite-dimensional general equilibrium) |

## §22.15 Endogenous borrowing constraints: Alvarez–Jermann (pp. 976–979) — `Decentralization`

| Source | Claim | Lean |
| --- | --- | --- |
| (22.15.1)–(22.15.2), p. 977 | Budget and borrowing constraints, household Bellman equation | not formalised: definitions of the decentralised economy (deferred with the existence result) |
| (22.15.3), p. 977 | Kernel = max of the MRSs | `eq_22_15_3` |
| p. 978 | Constrained agent's MRS is lower; rate at most `β⁻¹`, strictly below if a constraint binds | `dc_max_ratio`, `dc_rate_le`, `dc_rate_lt` |
| footnote 14, p. 978 | Risk-free rate `1.0146` at `c = .536` | corrected: `dc_two_state_kernel`, `dc_footnote_14` (corrections 1) |
| p. 977 | Existence of the Alvarez–Jermann equilibrium | beyond the text, deferred |
| §22.16, p. 979 | Kletzer–Wright, Genicot–Ray | not formalised: narrative |

## Exercises (pp. 980–985) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 22.1(a), p. 980 | Autarky values; need not be equal | `exercise_22_1_a`, `exercise_22_1_a_unequal` |
| Ex 22.1(b), p. 980 | Lagrangian formulation | `exercise_22_1_b` (reuses `LS.IncentivesInsurance.eq_21_4_3_finite`) |
| Ex 22.1(c), p. 980 | Characterisation of the optimal contract | `exercise_22_1_c`, `exercise_22_1_ratio_strictAnti` |
| Ex 22.2, p. 980 | Dixit–Grossman–Gul recursive contract and Bellman equation | `dggSet`, `dggT`, `exercise_22_2_mono`, `exercise_22_2_autarky_unique` |
| Ex 22.3(a), p. 981 | Memoryless contract | `u223`, `exercise_22_3_pc`, `exercise_22_3_a` |
| Ex 22.3(b), p. 981 | History dependence | `exercise_22_3_b` (no improvement for the equal-weight planner; with `sy_degenerate_two`) |
| Ex 22.3(c), p. 981 | `β → 1`, `β → 0` | `exercise_22_3_c_full`, `exercise_22_3_c_autarky` |
| Ex 22.4(a), p. 982 | Autarky values | `u224`, `exercise_22_4_periodic`, `exercise_22_4_a` |
| Ex 22.4(b), p. 982 | Competitive equilibrium | `exercise_22_4_b` |
| Ex 22.4(c), p. 982 | CE values | `exercise_22_4_c` |
| Ex 22.4(d), p. 982 | CE not self-enforcing | `exercise_22_4_d`; correction `exercise_22_4_d_even_false` (corrections 2) |
| Ex 22.4(e), p. 982 | Planner's problem with enforcement | the constraints of `exercise_22_4_f_iff` (formulation; general form `twT`) |
| Ex 22.4(f), p. 982 | Periodic efficient allocation `č`, `v_h`, `v_ℓ` | `exercise_22_4_f`, `exercise_22_4_f_iff`; plots not formalised (computational) |
| Ex 22.4(g), p. 982 | Interest rates | `exercise_22_4_g`; plots not formalised |
| Ex 22.4(h), p. 982 | Threshold `β` | `exercise_22_4_h` |
| Ex 22.5(a), p. 983 | Equal-weight Pareto `c = .5` | `exercise_22_5_a` |
| Ex 22.5(b), p. 983 | Decentralisation; risk-free price `β` | `exercise_22_5_b` |
| Ex 22.5(c), p. 983 | Autarky values | `exercise_22_5_c` |
| Ex 22.5(d), p. 983 | Recursive enforcement-constrained problem | `twT`, `eq_22_7_w` (formulation) |
| Ex 22.5(e), p. 984 | First best sustainable iff `u(.5)/(1 − β) ≥ u(y) + βv_aut` | `exercise_22_5_e` |
| Ex 22.5(f), p. 984 | Formula for `v` | `eq_22_10_1` |
| Ex 22.5(g), p. 984 | Determining `c` (graphical) | `eq_22_10_2`, `ts_welfare_strictAnti`; the graph is not formalised |
| Ex 22.5(h), p. 984 | Why the continuation value is not adjusted | `sy_degenerate_two`, `sy_flat` |
| Ex 22.5(i), pp. 984–985 | `R(y)` lower than `β⁻¹` | `exercise_22_5_i`, `dc_two_state_kernel` |
