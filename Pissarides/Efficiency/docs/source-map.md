# Source map: Pissarides Chapter 8

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 8, Efficiency, printed pp. 183–204. Lean names are relative to `Pissarides.Efficiency`.
Departures from the book are in [corrections](corrections.md). The formulas were read from the
page images.

Reused from dependencies. Pissarides Chapter 1 `LaborMarket` (`Pissarides.LaborMarket`):
`equilibrium_gap` (the left-hand side of (1.24) = (8.6); at the share `η` it is (8.5)),
`eq_1_24`, `matching_ssUnemp`, `statics_beta`. Chapter 2 `JobDestruction`: `equilibrium_JC` (8.12),
`equilibrium_JD` (8.13), `equilibrium_JD_iff`, `equilibrium_R_lt_one`,
`distribution_D_strictMono`. Chapter 5 `SearchIntensity`: `matching_q` (8.26), `matching_qw`,
`eq_5_6`, `matching_M_div`, `equilibrium_sc` (8.29), `equilibrium_jc` (5.28), `choice_tangent`,
`choice_tangent_strict`, `choice_adv_unique`. Chapter 6 `StochasticMatchings`: `equilibrium_RP`
(8.36), `equilibrium_H` (6.34). Chapter 7 `ParticipationHours`: `participation_rU` and `eq_7_5`
(the participation rate `L/P = H(rU)`). Miao
`SearchAndMatching` (`Miao.SearchAndMatching`): `DMMatchingFn`, `dm_q`, `dm_xi`, `eq_18_1`,
`dm_q_pos`, `dm_q_hasDerivAt`, `dm_jobFinding`, `dm_jobFinding_hasDerivAt`, `dm_cdMatching`,
`dm_cd_xi`, `dm_cd_hasDerivAt`, `jd_Phi`, `jd_G`, `jd_Phi_eq_setIntegral`, `jd_one_sub_G`,
`jd_Phi_antitone`, `jd_Phi_hasDerivAt` (the Leibniz rule), `jd_beveridge_shift`. AKMM
`ContinuousTime`: `mangasarian_exp_neg_tendsto` (and `mangasarian`, which
`optimality_mangasarian` generalises to an objective `f(x, v)` and dynamics `g(x, v)`).
Ljungqvist–Sargent `SearchMatchingLotteries`: `mp_hosios` (in `eq_8_7`).

## Introduction (p. 183)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 183 | Trading externalities; does the Nash wage internalise them? | narrative |

## §8.1 Job creation (pp. 183–188) — `Planner`, `Optimality`, `ReturnToSearch`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 183 | Capital choice is efficient (see §1.6, (1.28)); hold-up not studied | narrative |
| (8.1), p. 184 | Social welfare `∫e^{−rt}[p(1 − u) + zu − pcθu]dt` | `planner_hamiltonian`, objective of `optimality_steady_state` |
| (8.2), p. 184 | `u̇ = λ(1 − u) − θq(θ)u` | `planner_hamiltonian`; the ODE itself is Chapter 1's (1.3) (`LaborMarket.eq_1_3_solution`) |
| p. 184 | Wages only distribute output; same steady-state constraint | narrative |
| (8.3)–(8.4), p. 184 | Euler conditions | `eq_8_3_8_4` (Hamiltonian derivatives; necessity not proved, see corrections 5) |
| p. 184 | `η(θ)` = minus the elasticity of `q`, in `(0, 1)` | `planner_eta_elasticity`; `(0, 1)` is Miao's `dm_xi_mem` |
| p. 184 | "The optimal path ... satisfies" (8.3)–(8.4) | sufficiency: `optimality_mangasarian`, `optimality_book_coordinates`, `optimality_steady_state`, with `optimality_support`, `optimality_clm_apply`, `optimality_euler`, `optimality_partials_pos`, `optimality_cd_hasFDerivAt` (corrections 5) |
| (8.5), p. 184 | Steady state of (8.3)–(8.4) | `eq_8_5`; converse `planner_costate` |
| (8.6)–(8.7), p. 185 | (8.5) and (8.6) identical iff `β = η(θ)` | `eq_8_7` |
| p. 185 | Wage equation (1.23) with `β = η` internalises the externalities | `eq_8_7` |
| p. 185 | `η(θ)` is the elasticity of `m(u, v)` with respect to `u` (constant returns) | `planner_eta_elasticity`, `optimality_book_coordinates` |
| (8.8), p. 185 | Cobb–Douglas: constant `η` | `eq_8_8` |
| p. 185 | Nash `β` constant, normally `1/2`; no reason for `β = η` | narrative |
| pp. 185–186 | Unemployment higher when `β` higher; above efficient iff `β > η` | `planner_unemployment` |
| p. 186 | Elasticities `1 − η`, `η`, `−1 + η`, `−η` of the durations | `planner_duration_elasticities` |
| pp. 186–187 | Large firm (8.9)–(8.10): efficiency maximises firm value given the `θ` link | `eq_8_9_8_10`, `planner_firm_integrand` |
| (8.11), p. 187 | `rU = z + β/(1 − β)pcθ` | Chapter 1's `LaborMarket.eq_1_19`; `rts_identity` |
| p. 187 | `rU` attains a unique maximum at `β = η(θ)` | global: `rts_max` (any matching function), `rts_core`, `rts_tangent`, `rts_concave_v`, `rts_planner_foc`, `rts_envelope`; unique: `rts_max_cd`, `rts_tangent_cd` (Cobb–Douglas); first-order statement for general `η(θ)`: `rts_foc` (corrections 6) |
| pp. 187–188 | Insider–outsider interpretation | narrative |

## §8.2 Job destruction (pp. 188–190) — `Destruction`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.12)–(8.13), p. 188 | Equilibrium conditions (2.14)–(2.15) | Chapter 2's `JobDestruction.equilibrium_JC`, `JobDestruction.equilibrium_JD` |
| p. 188 | Efficiency again needs (8.7); `R` always too low | `destruction_hosios`, `destruction_max`, `destruction_max_mf`, `destruction_max_cd` |
| (8.14)–(8.16), pp. 188–189 | Planner's welfare, `u̇`, `ẏ` | `destruction_hamiltonian` |
| (8.17)–(8.20), p. 189 | Euler conditions | `eq_8_17_8_20`, with `destruction_leibniz` (derivatives of `G` and of `∫_R^1 ps dG`) |
| (8.21)–(8.22), p. 189 | Steady-state elimination of the costates | `eq_8_21_8_22`, with `destruction_option_identity` |
| p. 189 | "uniquely solved for the socially efficient `θ` and `R`" | uniqueness is Chapter 2's `JobDestruction.equilibrium_unique` at the share `η` (the system is (2.14)–(2.15) with `β = η`) |
| p. 189 | Efficiency iff the labour share is `η(θ)` | `destruction_hosios` |
| p. 190 | Shocks do not internalise; one sharing rule | `destruction_hosios` |
| p. 190 | `θ` decreasing in `β`; job creation above efficient iff `β < η` | Chapter 2's `JobDestruction.parameters_beta_signs` (local) |
| p. 190 | `R` reaches a unique maximum at `β = η` | `destruction_max` (global, any matching function), `destruction_max_cd` (unique, Cobb–Douglas); Chapter 2's `JobDestruction.parameters_beta_max` |
| (8.23), p. 190 | `pR + λp/(r + λ)∫_R^1 (s − R)dG = rU` | `eq_8_23` |
| p. 190 | Left side of (8.23) increasing in `R` | `destruction_lhs_hasDerivAt` (Leibniz rule, slope `p(r + λG(R))/(r + λ)`), `destruction_lhs_strictMono` |
| p. 190 | `rU` maximal at `β = η` ⇒ `R` maximal at `β = η` | `destruction_max` |

## §8.3 Search intensity and job advertising (pp. 190–195) — `Intensity`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 190–191 | Externalities of intensity; jobs produce `p`, destruction `λ` | narrative |
| (8.24)–(8.26), p. 191 | Welfare, `u̇`, `q = m(su, av)/v` | `intensity_hamiltonian`, Chapter 5's `SearchIntensity.matching_q` |
| p. 191 | Euler conditions are (8.3)–(8.4) with `c(a)`, `z − σ` | `eq_8_27_8_28` (third conjunct) |
| (8.27)–(8.28), p. 192 | Conditions for `s` and `a` | `eq_8_27_8_28` ((8.28) misprint, corrections 1) |
| (8.29)–(8.30), p. 192 | Private conditions (5.29)–(5.30) | Chapter 5's `SearchIntensity.equilibrium_sc`, `SearchIntensity.eq_5_22` |
| (8.31)–(8.32), p. 192 | Elasticities `η`, `1 − η` | `eq_8_31_8_32` |
| (8.33), p. 192 | Costate from (8.4) | `eq_8_33` (corrected), `intensity_printed_8_33` (corrections 2) |
| (8.34), p. 192 | Social intensity condition | `eq_8_34` |
| p. 192 | Given `a`, social = private iff `β = η` | `intensity_hosios` |
| (8.35), p. 192 | Social advertising condition | `eq_8_35` |
| p. 193 | Advertising always efficient | `intensity_advertising` |
| p. 193 | `s` maximal at `β = η`; never too high | `intensity_max` (with `intensity_identity`) |
| p. 193 | `θ` falls with `β` for `β ≥ η`, ambiguous for `β < η` | not formalised (a comparative static of the two-dimensional block in `β`; not derived in the text) |
| p. 193 | Intensity increasing in `rU` ((8.29) with (8.11)) | inside `intensity_max` (`rU = z − σ(s) + sσ_s(s)`, increasing for convex `σ`) |
| p. 193 | Unemployment too high if `β > η`; ambiguous if `β < η` | not formalised (depends on the unformalised `θ` statics; "may be either too high or too low" is not a precise claim) |
| pp. 193–194 | Single rule needs constant returns and multiplicative intensities | `questions_ratio` (sufficiency); necessity is narrative |
| pp. 194–195 | Mortensen (1982b) property rights; Mortensen (1982a), Pissarides (1984b) | narrative (no model in the text) |

## §8.4 Stochastic job matchings (pp. 195–196) — `Acceptance`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 195 | Jobs and intensity efficient at `β = η` | as §8.1 and §8.3 |
| p. 195 | "the job destruction model of section 8.3" | cross-reference slip (corrections 4) |
| (8.36)–(8.37), p. 195 | `pα_r = z + β/(1 − β)pcθ = rU` | `eq_8_36_8_37`, `acceptance_identity` |
| pp. 195–196 | Social reservation productivity exceeds the private one; too much acceptance | `acceptance_max`, `acceptance_core`, `acceptance_max_cd` (corrections 7) |
| p. 196 | Same rule because acceptance moves both sides; needs constant returns | narrative (`questions_ratio`) |
| p. 196 | Underemployment; unemployment not necessarily lower | narrative / not a precise claim |

## §8.5 Labor-force participation (pp. 196–197) — `ReturnToSearch`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 196–197 | Participation depends only on `rU`; too low unless `β = η` | `rts_participation` (Chapter 7's model via `ParticipationHours.eq_7_5`), `rts_participation_cd` (strict, Cobb–Douglas) |
| p. 197 | Same rule internalises all externalities; worker search activity too low | `rts_max`, `destruction_max`, `intensity_max`, `acceptance_max`, `rts_participation` |

## §8.6 Three questions about efficiency (pp. 197–201) — `Acceptance`, `Destruction`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 197 | Summary of the margins | narrative |
| p. 198 | Externalities act through `av/su` | `questions_ratio` |
| p. 198 | Symmetric Nash gives `β = 1/2`; with different discount rates `β = r_f/(r_w + r_f)` | not formalised (quoted from bargaining theory; no model in the text) |
| p. 198 | `η` constant only under Cobb–Douglas | `eq_8_8` (constancy under Cobb–Douglas); the converse is narrative |
| p. 199 | `av/su` decreasing in `β` | in the Chapter 1 model `av/su = θ`: `planner_unemployment` (`LaborMarket.statics_beta`); printed `av/cu` (corrections 3) |
| p. 199 | Unemployed workers would choose the planner's wage | `rts_max` |
| pp. 199–200 | Firms: unlimited entry; tightness either too high or too low | `planner_unemployment` |
| p. 200 | Whether unemployment is too high is ambiguous | not a precise claim |
| (8.38), p. 200 | `u = λG(R)/(λG(R) + θq(θ))` | `eq_8_38` |
| p. 201, Fig. 8.1 | Beveridge curve too close to the origin when `β ≠ η` | `destruction_beveridge` (with `destruction_max_cd`) |
| p. 201, Fig. 8.1 | Orderings of `u` and `v` "for the case drawn" | not formalised (a figure; the text says the signs are ambiguous in general) |

## §8.7 Notes on the literature (pp. 201–203)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 201–203 | Literature | not formalised (literature) |

## Beyond the text, deferred

| Item | Reason |
| --- | --- |
| Necessity of the Euler conditions (8.3)–(8.4), (8.17)–(8.20), (8.27)–(8.28) | Mathlib has no Pontryagin maximum principle (decision 6) |
| Optimality of the §8.2 planner's solution | the problem in `(u, y)` is not jointly concave (corrections 5) |
| The planner's problem with stochastic matchings | not written down in the book (p. 195); the `β = η` equilibrium is the benchmark |
