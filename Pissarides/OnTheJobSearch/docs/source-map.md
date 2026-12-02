# Source map: Pissarides Chapter 4

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 4, Labor Turnover and On-the-Job Search, printed pp. 95–122. Lean names are relative to
`Pissarides.OnTheJobSearch`. Departures from the book are in [corrections](corrections.md).

Reused from dependencies. Pissarides Chapter 2 `JobDestruction` (`Pissarides.JobDestruction`):
`equilibrium_JC`, `equilibrium_JD`, `equilibrium_JD_iff`, `equilibrium_existsUnique`,
`eq_2_8`, `eq_2_15`, `values_int_W`, `values_int_J`, `distribution_G_add`,
`distribution_D_strictMono`, `distribution_D_gap`, `distribution_Phi_eq_zero`,
`distribution_dirac_Phi`. Pissarides Chapter 1 `LaborMarket` (`Pissarides.LaborMarket`):
`eq_1_3_solution`, `eq_1_3_unique`, `eq_1_3_converges`, `eq_1_5` (the unemployment ODE).
Miao `SearchAndMatching` (`Miao.SearchAndMatching`): `jd_G`, `jd_Phi` (the book's `G(R)` and
`∫_R^1 (s − R)dG(s)`), `jd_one_sub_G`, `jd_G_mono`, `jd_Phi_integrable`, `jd_Phi_nonneg`,
`jd_Phi_eq_setIntegral`, `jd_Phi_antitone`, `jd_Phi_gap`, `jd_Phi_continuous`,
`jd_Phi_hasDerivAt`. AKMM `FrictionalLaborMarkets` was considered but not needed (dropped).

## Chapter introduction (p. 95)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 95 | Labour turnover exceeds job turnover; plan of the chapter | narrative |

## §4.1 Exogenous labour turnover (pp. 95–103) — `Turnover`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 95–97 | Entry `b`, exit `d`, quits `λ₀`; in this model quits lead to job destruction; empirical interpretation | modelling assumptions; narrative |
| (4.1), p. 97 | `d(uL)/dt = [λG(R) + λ₀](1 − u)L + bL − duL − θq(θ)uL` | hypothesis `hU` of `eq_4_2`, `eq_4_3` |
| (4.2), p. 97 | `u̇ = [λG(R) + λ₀](1 − u) + b − du − θq(θ)u − uL̇/L` | `eq_4_2` |
| (4.3), p. 97 | With `L̇/L = b − d`: `u̇ = [λG(R) + λ₀ + b](1 − u) − θq(θ)u` | `eq_4_3`, `eq_4_3_solution`, `eq_4_3_unique`, `eq_4_3_converges` |
| (4.4), p. 97 | Steady state (Beveridge curve) | `eq_4_4` |
| p. 98 | Quits and entry shift the Beveridge curve right; retirement has no influence | `turnover_beveridge_shift`, `turnover_u_mono`, `eq_4_3` (`d` drops out) |
| p. 98 | Faster retirement from unemployment shifts the curve left | `turnover_retirement_ode`, `turnover_retirement_differential` |
| (4.5)–(4.6), p. 98 | Vacancy value; free entry `J(1) = pc/q(θ)` | `eq_4_6` |
| (4.7)–(4.9), pp. 98–99 | Value equations of jobs, workers and the unemployed | hypotheses of `eq_4_11`; `turnover_rU` |
| (4.10), p. 99 | Sharing rule `W(x) − U = βJ(x)/(1 − β)` | hypothesis of `eq_4_11` (corrections 8) |
| (4.11), p. 99 | `w(x) = (1 − β)z + βp(x + cθ)` | `eq_4_11` |
| (4.12), p. 99 | `(r + λ + λ₀ + d)J(x) = (1 − β)(px − z) − βpcθ + λ∫J dG` | `eq_4_12` |
| p. 99 | `J` increasing; reservation property | `eq_4_13` |
| (4.13), p. 100 | `J(x) = (1 − β)p(x − R)/(r + λ + λ₀ + d)` | `eq_4_13` |
| (4.14), p. 100 | Job creation condition; generalises (2.14) | `eq_4_14`, `turnover_JC_iff` |
| (4.15), p. 100 | Job destruction condition; generalises (2.15) | `eq_4_15`, `turnover_JD_iff` |
| p. 100 | (4.14)–(4.15) determine `θ` and `R` | `turnover_existsUnique` |
| p. 100 | Entry changes neither `θ`, `R` nor wages; `u` and `v` rise in proportion | `turnover_entry` |
| p. 101 | `d` acts as a higher discount rate: `θ` falls, `R` ambiguous | `turnover_theta_discount`, `turnover_R_ambiguous` |
| p. 101 | "If the effect through tightness dominates, the influence of higher exit rate on unemployment is negative" | not formalised as worded (corrections 7); `turnover_u_mono` gives the sign when `R` does not fall |
| p. 101, Fig. 4.1 | `λ₀`: JC left, JD up, `θ` falls, `R` ambiguous, Beveridge curve out | `turnover_theta_discount`, `turnover_R_ambiguous`, `turnover_beveridge_shift`, `turnover_quits_u` |
| pp. 101–103 | Labour-force growth through births versus deaths | not formalised: a qualitative combination of `turnover_entry` and `turnover_theta_discount`, with `R` assumed unchanged |
| Figure 4.1 | Diagram | content in the rows above |

## §4.2 Search on the job (pp. 103–109) — `Search`, `Equilibrium`

| Source | Claim | Lean |
| --- | --- | --- |
| (4.16)–(4.17), pp. 103–104 | `m = m(v, u + e)`, `θ = v/(u + e)`, common arrival rate `θq(θ)` | modelling assumptions (`f = θq(θ)` throughout) |
| p. 104 | Search cost `σ ≥ 0`; values `Wˢ`, `Wⁿˢ` | modelling assumptions |
| (4.18), p. 104 | `Wˢ(1) ≤ Wⁿˢ(1)` | `eq_4_18` (strict) |
| (4.19), p. 105 | `Wˢ(S) = Wⁿˢ(S)` | hypothesis of `eq_4_42`; `eqm_solution_exists` (search iff `x ≤ S`) |
| p. 105 | Reservation rule requires `Wˢ − Wⁿˢ` decreasing and `S > R`; `σ` small | `search_reservation`; `eqm_S_sub_R` (`S ≥ R` iff `K ≥ 0`) |
| (4.20)–(4.21), p. 105 | Worker values with `max(Wⁿˢ, Wˢ)` inside the integral | hypotheses of `eq_4_22`, `eq_4_27`, `eq_4_28`; solved in `eqm_solution_exists` |
| (4.22), p. 105 | Search criterion `θq(θ)[Wⁿˢ(1) − Wˢ(x)] ≥ wⁿˢ(x) − wˢ(x) + σ` | `eq_4_22` |
| (4.23), p. 106 | Sharing rules; worker search implies `Jˢ(x) ≥ Jⁿˢ(x)` | `search_firm_agrees`, `search_int_W` |
| (4.24)–(4.25), p. 106 | Firm values with `max(Jˢ, Jⁿˢ)` | hypotheses of `eq_4_27`, `eq_4_28`; solved in `eqm_solution_exists` |
| (4.26), p. 106 | `rU = z + βpcθ/(1 − β)` | `eq_4_26` |
| (4.27), p. 106 | `wⁿˢ(x) = (1 − β)z + βp(x + cθ)` | `eq_4_27` |
| (4.28), p. 107 | `wˢ(x) = (1 − β)(z + σ) + βpx` | `eq_4_28` |
| (4.29), p. 107 | Wage gap; "unambiguously positive" | `eq_4_29`, `search_wage_gap_pos` (corrections 4) |
| (4.30)–(4.33), pp. 107–108 | Equivalent search criteria | `eq_4_30`, `eq_4_31`, `eq_4_32`, `eq_4_33` |
| p. 108 | `βpcθ/(1 − β) ≥ σ`; searchers get a lower share | `search_wage_gap_pos` |
| p. 108 | Reservation property of search | `search_reservation`, `eqm_values_increasing` |
| p. 108 | `S < 1` at all `σ ≥ 0` | `eqm_S_lt_one` |
| (4.34)–(4.35), p. 109 | Joint (social) criterion | `eq_4_34_35` |
| p. 109 | Too little search; at `σ = 0` all `x < 1` should search but `S < 1` | `search_too_little`, `eqm_zero_cost_joint` |

## §4.3 Equilibrium (pp. 109–114) — `Equilibrium`, `OptionValue`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 109 | Definition of equilibrium | `eqm_JC`, `eqm_JD`, `eqm_S`, `eqm_K` |
| (4.36), p. 109 | `ė = λ(1 − u)[G(S) − G(R)] − λe − θq(θ)e` | `eq_4_36_converges` |
| (4.37), p. 110 | Steady state of `e` | `eq_4_37` |
| (4.38), p. 110 | `u̇ = λG(R)(1 − u) − θq(θ)u`; depends on `θ`, `R` only | `eq_4_38` |
| (4.39), p. 110 | `v = θ(u + e)` | `eq_4_39` |
| (4.40)–(4.41), p. 110 | Job values after substituting wages | `eq_4_40`, `eq_4_41` |
| p. 110 | `Jⁿˢ`, `Jˢ` increasing | `eqm_values_increasing` |
| (4.42), p. 111 | `J(S) = βpc/q(θ) − (1 − β)σ/(θq(θ))` | `eq_4_42` |
| (4.43), p. 111 | `Jˢ(x) = (1 − β)p(x − R)/(r + λ + θq(θ))` | `eq_4_43` |
| (4.44), p. 111 | Search reservation productivity | `eq_4_44`, `eqm_S`, `eqm_S_sub_R`, `eqm_h44` |
| (4.45), p. 111 | `(r + λ)[Jⁿˢ(1) − J(S)] = (1 − β)p(1 − S)` | `eq_4_45` |
| (4.46), p. 111 | `(1 − S)/(r + λ) = c/q(θ) + (σ/p)/(θq(θ))` | `eq_4_46` |
| (4.47), p. 111 | Job creation condition | `eq_4_47`, `eqm_JC`, `eqm_JC_tilde` |
| p. 111 | The last term of (4.47) is the firm's gain from search, "always positive" | `eqm_JC_left` (with `K ≥ 0`) |
| (4.48), p. 112 | `Λ = λ∫_R^1 max(Jⁿˢ, Jˢ)dG = λ∫_R^S Jˢ dG + λ∫_S^1 Jⁿˢ dG` | `eq_4_48` |
| (4.49), p. 112 | `Jⁿˢ(x)` | `eq_4_49` |
| (4.50), p. 112 | Option value in terms of `R`, `S`, `θ`, `σ` | `option_F`, `eq_4_50` |
| p. 112 | Envelope theorem: `Λ` locally independent of `S` | `option_envelope_max`, `option_envelope_deriv` |
| (4.51), p. 112 | `Λ = λ(1 − β)pΛ(R, θ, σ)` | `option_Lam`, `option_H`, `option_h`, `option_h_eq`, `eq_4_51`, `eqm_Lam_eq` |
| (4.52), p. 112 | `∂Λ/∂θ < 0` | `eq_4_52` |
| (4.53), p. 112 | `∂Λ/∂R = −(1 − G(S))/(r + λ) − (G(S) − G(R))/(r + λ + θq(θ)) < 0` | `eq_4_53`, `option_dLam_dR_neg` |
| (4.54), p. 112 | `∂Λ/∂σ = (1 − G(S))/((r + λ)p) > 0` | `eq_4_54` |
| (4.55), p. 113 | Job destruction condition `R + λΛ(R, θ, σ) = (z + σ)/p` | `eq_4_55`, `eqm_JD` |
| p. 113 | Option value lower with on-the-job search | `eqm_Lam_le` |
| p. 113 | JC slopes down; lies left of the curve without search | `eqm_JC_mono`, `eqm_JC_left` |
| p. 113 | JC steeper with search | not formalised (the book itself ignores the slope difference, p. 114) |
| (4.56), p. 113 | `1 + λ∂Λ/∂R > 0`: JD slopes up | `eq_4_56`, `option_H_le_shift` |
| pp. 113–114 | Reasons for the JD slope | narrative |
| p. 114 | `(R, θ)` uniquely determined; then `S`, wages, `u`, `e` | `eqm_compare`, `eqm_unique`, `eqm_exists_sigma_zero`, `eqm_existsUnique_sigma_zero`, `eqm_solution_exists` |
| p. 114 | Guess-and-verify solution of the value system with `max` inside the integrals | `eqm_solution_exists` |

## §4.4 Implications of on-the-job search (pp. 114–119) — `SearchCost`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 114 | The model without search is the case of high `σ`; `θ` is vacancies per job seeker | narrative |
| (4.57), p. 115 | `u = λG(R)/(λG(R) + θq(θ))` | `eq_4_57` |
| (4.58), p. 115 | `e/(1 − u) = λ[G(S) − G(R)]/(λ + θq(θ))` | `eq_4_58` |
| (4.59), p. 115 | Quit rate | `eq_4_59` |
| (4.60), p. 115 | Fraction in terms of `u` | `eq_4_60` |
| p. 115 | Higher `σ` shifts JC right (at given `R`, `θ` higher) | `cost_JC_shift` |
| p. 115 | Higher `σ` shifts JD up | `cost_JD_shift` |
| p. 116, Fig. 4.2 | `R` unambiguously higher; `θ` lower | `cost_theta_R`, `cost_theta_strict` (corrections 5) |
| (4.61), p. 116 | `∂(S − R)/∂σ = (∂S/∂θ)(∂θ/∂σ) − (r + λ + θq(θ))/(θq(θ)p)` | `eq_4_61` (corrections 6) |
| (4.62), p. 116 | `∂S/∂θ > 0` | `eq_4_62`, `eq_4_62_pos` |
| p. 117 | The gap between `S` and `R` narrows | `cost_gap_narrows`, `cost_S_falls` |
| p. 117 | "We do not know if `S` rises or falls" | `cost_S_falls`, `cost_S_formula` (corrections 1) |
| p. 117 | Unemployment higher at higher `σ` | `cost_u_rises` |
| p. 117 | `e` lower at higher cost | false in general: `cost_e_counterexample`; sufficient condition `cost_e_falls` (corrections 2) |
| p. 117 | `e/(1 − u)` ambiguous | consistent with `eq_4_58`; not a precise claim |
| p. 117 | At given `u`, the searching fraction is lower | `eq_4_60`, `cost_fraction_fixed_u` |
| p. 117 | `G(S) − G(R)` lower; quit rate lower | `cost_G_gap`, `cost_quit_falls` (corrections 1) |
| p. 117 | Wages: `wⁿˢ` rise and `wˢ` fall when `σ` is lower; inequality higher | `cost_wages` |
| pp. 117–118 | Beveridge curve with `θ = v/(u + e)` shifts out with `e` | `cost_beveridge_e`, `eq_4_39` |
| pp. 118–119, Fig. 4.3 | Lower `σ`: JC up, `u` lower despite higher `e` | `cost_theta_R`, `cost_u_rises`; diagram not formalised |
| Figures 4.2–4.3 | Diagrams | content in the rows above |

## §4.5 Higher labour productivity (pp. 119–120) — `Productivity`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 119 | `p` enters through `z/p` and `σ/p`; at `σ = 0` same as lower `z` | `productivity_sigma_zero` |
| p. 119 | `σ = 0`: `R` lower, `θ` higher | `productivity_p`, `eqm_compare_strict` |
| p. 119 | Unemployment falls | `productivity_u_falls` |
| p. 119 | Wages in `x ≥ S` rise (not if due to lower `z`) | `productivity_wages` (the `p` case); the `z` case is the formula (4.27) |
| p. 119 | Search range `S − R` widens | `productivity_gap_widens` |
| p. 119 | Number of searchers and quit rate increase | quit rate: `productivity_quit_rises` (when `G(S) − G(R)` does not fall, e.g. uniform: `productivity_uniform_gap`); `e`: false in general, `productivity_e_counterexample` (corrections 3) |
| p. 119 | Beveridge diagram shifts as for lower `σ` | narrative |
| p. 120 | `e` affects vacancies, not unemployment ("vacancy chains") | `productivity_vacancy_chain`, `eq_4_38`, `eq_4_57` |
| p. 120 | Dynamic adjustment and congestion | not formalised (the book does not analyse it) |
| p. 120 | Higher wages everywhere, more in high-productivity jobs | `productivity_wages` |
| p. 120 | `σ > 0`: results reinforced | `productivity_sigma_pos` |

## §4.6 Notes on the literature (pp. 120–122)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 120–122 | Literature | not formalised (narrative) |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| Existence of the `(R, θ)` equilibrium for `σ > 0` | beyond the text, deferred (the book does not discuss the boundary `S = R`); proved at `σ = 0` |
| The value system as a fixed point (contraction on bounded functions of `x`) | beyond the text, deferred: the book solves it by guess-and-verify, formalised as `eqm_solution_exists` |
| `e` falling with `σ` for the uniform distribution | open: neither proved nor refuted here |
