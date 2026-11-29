# Source map: Ljungqvist and Sargent, Chapter 23 (Optimal Unemployment Insurance)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 23, printed pp. 987–1009. Lean names are relative to `LS.UnemploymentInsurance`.
Names prefixed `Miao.` come from the dependency `RecursiveContracts`, and names prefixed
`SargentStachurski.` from `JobSearch`. Departures from the book are listed in
[corrections](corrections.md).

## §23.1 History-dependent unemployment insurance (p. 987)

| Source | Claim | Lean |
| --- | --- | --- |
| §23.1, p. 987 | Overview of the chapter | not formalised: discursive |

## §23.2 A one-spell model (pp. 988–989), `Basics`

| Source | Claim | Lean |
| --- | --- | --- |
| (23.2.1), p. 988 | Preferences `E Σ βᵗ[u(c_t) − a_t]`; assumptions on `u` and `p` | hypotheses of each theorem; `ui_searchObj` |
| (23.2.2), p. 989 | `V^e = u(w)/(1 − β)` | `ui_Ve`, `eq_23_2_2` |
| p. 994 | `p(a) = 1 − e^{−ra}` meets the assumptions on `p` | `ui_hnP`, `ui_hnP_zero`, `ui_hnP_mem`, `ui_hnP_strictMono`, `ui_hnP_strictConcave`, `ui_hnP_hasDerivAt` |
| tools | Tangent line of a concave function; derivative monotonicity for convex `C` and strictly concave `u` | `ui_concave_tangent`, `ui_lt_of_deriv_lt`, `ui_eq_of_deriv_eq`, `ui_lt_of_inv_deriv_lt`, `ui_eq_of_inv_deriv_eq`, `ui_le_of_inv_deriv_le`, `ui_lt_of_deriv_gt`, `ui_eq_of_deriv_eq_concave` |

## §23.2.1 The autarky problem (p. 989), `Autarky`

| Source | Claim | Lean |
| --- | --- | --- |
| (23.2.3), p. 989 | The Bellman equation; its right side is a `β`-contraction; a unique solution `V_aut`; iterates converge | `ui_autT`, `ui_searchObj_le`, `ui_searchObj_bdd`, `ui_autT_le`, `ui_autT_contraction`, `eq_23_2_3` (via `SargentStachurski.JobSearch.IsContractionOn.banach`) |
| p. 989 | `V_aut` between `u(0)/(1 − β)` and `V^e` | `ui_Vaut_bounds` |
| (23.2.4), p. 989 | FOC `βp′(a)(V^e − V^u) ≤ 1`, with equality if `a > 0`, characterises the optimal `a` | `ui_searchObj_eq`, `ui_searchObj_hasDerivAt`, `eq_23_2_4` |
| p. 989 | Time-invariant `a`; optimal `a` attains the supremum | `eq_23_2_4` (depends on `V^u` only), `ui_autT_eq_of_max` |
| p. 989 | The iterative algorithm converges to `V_aut` | `ui_autarky_algorithm` |

## §23.2.2 Full information (pp. 990–991), `FullInformation`

| Source | Claim | Lean |
| --- | --- | --- |
| (23.2.5)–(23.2.6), p. 990 | Bellman equation for `C(V)` with promise keeping | `ui_fiLagr` (Lagrangian), `ui_fi_envelope` (attainment hypothesis) |
| p. 990 | "`C` is strictly convex" | hypothesis (corrections 8) |
| (23.2.7a), p. 990 | `θ = 1/u′(c)` | `eq_23_2_7a` |
| (23.2.7b), p. 990 | `C(V^u) = θ[1/(βp′(a)) − (V^e − V^u)]` | `eq_23_2_7b` |
| (23.2.7c), p. 990 | `C′(V^u) = θ` | `eq_23_2_7c` |
| (23.2.7a)–(23.2.7c), p. 990 | All three hold at an interior minimiser of the Lagrangian | `eq_23_2_7` |
| p. 990 | Envelope condition `C′(V) = θ` | `ui_envelope_min`, `ui_fi_envelope` (from `Miao.RecursiveContracts.ha_envelope`) |
| pp. 990–991 | `V^u = V`; `c` and `a` constant over the spell | `ui_fi_Vu_eq_V`, `ui_fi_constant_spell` |
| p. 991 | Consumption not smoothed across states unless `V = V^e` | `ui_fi_smoothing` (exact form; corrections 5) |

## §23.2.3 The incentive problem (p. 991), `FullInformation`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 991 | `C(V^u) > 0` implies `[βp′(a)]⁻¹ > V^e − V^u` | `ui_incentive_problem` (first part) |
| p. 991 | A worker free to choose `a` would lower it | `ui_incentive_problem` (second and third parts) |

## §23.2.4 Asymmetric information (pp. 992–993), `HiddenEffort`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 992 | First-order approach; minimise subject to (23.2.6) at equality and (23.2.4) | `ui_heLagr`; hypotheses (corrections 8) |
| (23.2.8a), p. 992 | `θ = 1/u′(c)` | `eq_23_2_8a` |
| (23.2.8b), pp. 992–993 | Both equalities | `eq_23_2_8b`, `eq_23_2_8b_ic` |
| (23.2.8c), p. 993 | `C′(V^u) = θ − ηp′(a)/(1 − p(a))` | `eq_23_2_8c` |
| (23.2.8), pp. 992–993 | All three hold at an interior minimiser | `eq_23_2_8` |
| p. 993 | Envelope condition `C′(V) = θ` | `ui_he_envelope` |
| p. 993 | `C(V^u) > 0` implies `η > 0` | `ui_he_eta_pos` |
| p. 993 | `C′(V^u) < C′(V)`, hence `V^u < V` | `ui_he_Vu_lt_V` |
| p. 993 | Consumption falls and effort rises with duration | `ui_he_duration`; instance `ui_he_instance` (with `ui_he_inst_convex`) |
| p. 993 | If `p′(a) = 0` then `V^u = V` | `ui_he_flat_benchmark` |

## §23.2.5–§23.2.6 Computed example and computational details (pp. 993–995), `Computation`

| Source | Claim | Lean |
| --- | --- | --- |
| §23.2.5, pp. 993–994, Figure 23.2.1 | HN calibration (`β = .999`, `σ = .5`, `w = 100`, `p(a*) = .1`, `V₀ = 16,942`) and figure | not formalised: numerical output |
| p. 995 | `V^u ≥ V^e − [βp′(a)]⁻¹`, with equality if `a > 0`; positive effort iff `V^u < V^e − [βp′(0)]⁻¹` | `ui_Vu_upper_bound` |
| p. 995 | Lower bound `V_aut ≤ V^u` | not formalised: grid choice without an argument (corrections 12) |
| (23.2.9), p. 995 | `c = u⁻¹(V + a − β[p(a)V^e + (1 − p(a))V^u])` | `eq_23_2_9` |
| (23.2.10), p. 995 | `a = max{0, log[rβ(V^e − V^u)]/r}` is the unique optimal effort | `ui_aHN`, `eq_23_2_10` |
| (23.2.11), p. 995 | Reduction to a minimisation over `V^u` | `eq_23_2_11`, `eq_23_2_11_value` |
| footnotes 4–5, pp. 993–994 | Matlab programs; §4.7.3 strategy | not formalised: code |

## §23.2.7–§23.2.9 Interpretations and extensions (pp. 996–997)

| Source | Claim | Lean |
| --- | --- | --- |
| §23.2.7, p. 996 | Carrot and stick | not formalised: interpretation (the dynamics are `ui_he_duration`) |
| §23.2.8, p. 996 | On-the-job tax (HN) | Exercise 23.2: `exercise_23_2_a`, `exercise_23_2_b` |
| §23.2.9, p. 997 | Wang–Williamson | not formalised: narrative |

## §23.3.1–§23.3.2 Zhao's model and the recursive contract (pp. 997–1001), `ZhaoSetup`

| Source | Claim | Lean |
| --- | --- | --- |
| Assumptions 1–3, p. 998 | MLRP, monotone separation, monotone finding rate | hypotheses (`zh_d_pos`, `zh_ratio_ineq`, `zh_replacement_partial`) |
| (23.3.1), p. 998 | Preferences | `zh_U` |
| (23.3.2), p. 999 | Factored transition is a probability distribution | `zh_trans`, `eq_23_3_2` |
| (23.3.3), p. 999 | Zhao's employment transitions | `zh_psU`, `zh_psE`, `eq_23_3_3` |
| (23.3.4)–(23.3.5), p. 999 | Promise keeping and incentive compatibility | `zh_U`, `zh_Feasible` |
| Definition, p. 1000 | Feasible recursive contract | `zh_Feasible` |
| (23.3.6a), p. 1000 | `Ψ(v, s, a)` | `zh_cost`, `zh_Psi`, `eq_23_3_6a` |
| (23.3.6b), p. 1000 | `C(v, s) = min_a Ψ(v, s, a)` | `zh_C`, `eq_23_3_6b` |
| p. 1001 | The Lagrangian | `zh_Lagr`, `zh_Lagr_eq_book` |
| (23.3.7a), p. 1001 | FOC for `c(z)` | `eq_23_3_7a` (with `zh_hasDerivAt_sum_update`, `zh_U_hasDerivAt_c`, `zh_cost_hasDerivAt_c`) |
| (23.3.7b), p. 1001 | FOC for `w(z, s′)` (corrected) | `eq_23_3_7b` (with `zh_U_hasDerivAt_w`, `zh_cost_hasDerivAt_w`; corrections 3) |
| (23.3.8a), p. 1001 | `Ψ_v = λ` | `eq_23_3_8a` |
| (23.3.8b), p. 1001 | `C_v = Ψ_v(·, a*)` | `eq_23_3_8b` |
| footnote 6, p. 1000 | Participation constraints ignored | as in the book |

## §23.3.3 Compensation dynamics when unemployed (p. 1002), `ZhaoPropositions`, `ZhaoSetup`

| Source | Claim | Lean |
| --- | --- | --- |
| (23.3.9a)–(23.3.9c), p. 1002 | FOCs in the unemployed state | `eq_23_3_9` |
| p. 1002 | IC rearranged: `β(π_ue(a) − π_ue(ã))(w(0, e) − w(0, u)) ≥ φ(a) − φ(ã)` | `zh_IC_unemployed` |
| p. 1002 | `(1 − π_ue(a_L))/(1 − π_ue(a_H)) > 1 > π_ue(a_L)/π_ue(a_H)` | `zh_ratio_ineq` |
| (23.3.10), p. 1002 | `C_v(w(0, e), e) > Ψ_v > C_v(w(0, u), u)` | `eq_23_3_10` |
| Proposition, (23.3.11), p. 1002 | Benefits fall over an unemployment spell | `eq_23_3_11`; instance `zh_unemployed_instance`; slack case `zh_unemployed_slack` |
| (23.3.12), p. 1002 | Continuation values fall | `eq_23_3_12` |

## §23.3.4 Compensation dynamics while employed (pp. 1003–1004), `ZhaoPropositions`

| Source | Claim | Lean |
| --- | --- | --- |
| (23.3.13a)–(23.3.13c), p. 1003 | FOCs in the employed state (second "(23.3.13b)" is (23.3.13c)) | hypotheses `h13a`, `h13b`, `h13c` (instances of `eq_23_3_7a`, `eq_23_3_7b`; corrections 2) |
| p. 1003 | `d > 0` under Assumption 1 | `zh_d_pos` |
| (23.3.14a), p. 1003 | `1/u′(c(y)) − 1/u′(c(ỹ)) = νd` | `eq_23_3_14a` |
| (23.3.14b), p. 1003 | `C_v(w(y, u), u) − C_v(w(ỹ, u), u) ∝ νd` | `eq_23_3_14b` (corrections 7) |
| (23.3.14c), p. 1003 | `C_v(w(y, e), e) − C_v(w(ỹ, e), e) ∝ νd` | `eq_23_3_14c` |
| Proposition, p. 1003 | Wages and continuation values increase with output | `zh_proposition_employed` |
| (23.3.15), p. 1003 | Output-dependent separation: `1/u′(c(y)) = C_v(w(y, u), u) = C_v(w(y, e), e)` | `eq_23_3_15` |
| Proposition, p. 1004 | Replacement rate 100% (output-dependent separation) | `zh_replacement_full` (corrections 1) |
| (23.3.16), p. 1004 | Effort-dependent separation | `eq_23_3_16` |
| Proposition, p. 1004 | Replacement rate below 100% (effort-dependent separation) | `zh_replacement_partial` |

## §23.3.5–§23.4 Summary and concluding remarks (pp. 1004–1005)

| Source | Claim | Lean |
| --- | --- | --- |
| §23.3.5, p. 1004; footnote 7 | Summary; Zhao's enforcement problem | not formalised: narrative |
| §23.4, p. 1005 | Werning, Kocherlakota (2004), Pavoni–Violante | not formalised: narrative |

## Exercises (pp. 1005–1009), `Exercises`, `WageOffers`

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 23.1(a), p. 1005 | Program for autarky and the calibration of `r` | not formalised: computational (analytic ingredients `eq_23_2_3`, `eq_23_2_4`, `ui_autarky_algorithm`) |
| Ex 23.1(b), p. 1005 | Program for `C(V)`; HN Table 1 | not formalised: computational (ingredients `eq_23_2_10`, `eq_23_2_11`) |
| Ex 23.2, p. 1005 | Functional equation with a tax after employment | `ex_taxObj`, `ex_taxPK`, `exercise_23_2_a` |
| Ex 23.2 | A constant tax delivers `V^e` at least cost | `exercise_23_2_b` |
| Ex 23.3(a), p. 1006 | Reservation wage with constant benefit, uniform offers | `wo_G`, `wo_integral_sub`, `wo_integral_max_split`, `exercise_23_3_a`; uniqueness `wo_G_strictMonoOn`, `exercise_23_3_a_unique`; existence `wo_G_continuousOn`, `exercise_23_3_a_exists` |
| Ex 23.3(a), discrete offers | Reservation-wage rule; monotone in the benefit | `exercise_23_3_a_discrete`, `exercise_23_3_a_discrete_mono` (via `SargentStachurski.JobSearch.Model.isGreedy_vstar_iff`, `reservationWage_le_of_c_le`) |
| Ex 23.3(b), p. 1006 | Full information: FOCs; constant consumption and reservation wage; reservation wage below the worker's | `wo_F`, `wo_E`, `wo_F_hasDerivAt`, `wo_E_hasDerivAt`, `ex_wbLagr`, `exercise_23_3_b_foc`, `exercise_23_3_b`, `exercise_23_3_b_constant` |
| Ex 23.3(c), p. 1006 | Hidden offers: FOCs, `η > 0`, falling consumption and reservation wage | `ex_wcLagr`, `exercise_23_3_c_foc`, `exercise_23_3_c_eta_pos`, `exercise_23_3_c_duration`; instance `exercise_23_3_c_instance` |
| Ex 23.4(a), pp. 1006–1007 | Bellman equation for `C(V)` with `c, a, τ`; FOCs | `ex_fullTaxLagr`, `exercise_23_4_a` |
| Ex 23.4 | Full insurance: `c = w − τ`, `V^u = V` | `exercise_23_4_smoothing` |
| Ex 23.5(a), p. 1008 | Bellman equation; IC `β(π(a) − π(0))(V^e − V^u) ≥ a`, i.e. `V^u ≤ V̄` | `exercise_23_5_a` |
| Ex 23.5(b), p. 1008 | FOCs; benefits fall when the IC binds | `ex_twoLagr`, `exercise_23_5_b_foc`, `exercise_23_5_b`; at most once: `exercise_23_5_b_once`, `exercise_23_5_b_instance` (corrections 4) |
| Ex 23.5(c), p. 1008 | `π(a) = π(0)`: no high effort, constant benefits | `exercise_23_5_c` |
| Ex 23.5(d), p. 1008 | Bellman equation with a tax; FOC for `τ` | `ex_twoTaxLagr`, `exercise_23_5_d` |
| Ex 23.5(e), p. 1008 | The tax rises with duration | `exercise_23_5_e_nu_pos`, `exercise_23_5_e`; instance `exercise_23_5_e_instance` |
| Ex 23.6(a), pp. 1008–1009 | Bellman equation with partial observation of effort | `ex_detPayoff`, `ex_detCost`, `exercise_23_6_a`, `exercise_23_6_a_mono` |
| Ex 23.6(b), p. 1009 | How the contract depends on duration and on detected effort (open-ended) | `exercise_23_6_b_local` (the first-order approach breaks down), `exercise_23_6_b_punish`; the full optimal contract is not formalised (corrections 14) |
