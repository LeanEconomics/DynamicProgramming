# Source map: Pissarides Chapter 9

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 9, The Role of Policy, printed pp. 205–234. Lean names are relative to
`Pissarides.Policy`. Departures from the book are in [corrections](corrections.md). The formulas
were read from the page images.

Reused from dependencies:
- Pissarides Chapter 1 `LaborMarket` (`Pissarides.LaborMarket`): `eq_1_5` (Beveridge curves),
  `equilibrium_gap`, `equilibrium_gap_eq`.
- Chapter 2 `JobDestruction` (`Pissarides.JobDestruction`): `equilibrium_JC`,
  `equilibrium_JD`, `equilibrium_JD_iff` ((2.14)–(2.15)), `distribution_G_add`,
  `distribution_D_strictMono`, `distribution_dirac_Phi`, `distribution_dirac_G`.
- Chapter 5 `SearchIntensity`: `matching_qwi`, `matching_q`, `matching_qw`, `eq_5_8`,
  `equilibrium_sc`, `eq_5_32`, `matching_beveridge_shift`.
- Chapter 6 `StochasticMatchings`: `equilibrium_RP`, `equilibrium_JC`, `equilibrium_H`,
  `equilibrium_integral_form`, `equilibrium_Phi_pos`, `distribution_condMean`, `statics_x`,
  `eq_6_5`.
- Chapter 8 `Efficiency`: `eq_8_21_8_22`.
- Miao `SearchAndMatching` (`Miao.SearchAndMatching`): `jd_nash_iff`, `jd_Phi`, `jd_G`,
  `jd_Phi_eq_setIntegral`, `jd_Phi_integrable`, `jd_one_sub_G`, `jd_G_mono`, `jd_G_mem`,
  `jd_Phi_pos_iff_real`, `DMMatchingFn`, `dm_q`.

Ljungqvist–Sargent `SearchMatchingLotteries` (`mp_two_tier`, the discrete-time layoff-tax
two-tier wage) is a pattern for §9.2 only. Its setting (discrete time, a lump-sum layoff tax) is
not Pissarides', so it is not imported.

## §9.1 Policy instruments (pp. 205–207) — `Instruments`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.1), p. 205 | `T(w) = tw − (1 − t)τ`; net wage `(1 − t)(w + τ)` | `instruments_T`, `eq_9_1` |
| p. 205 | Tax incidence is independent of who pays the tax | not formalised (no firm-side tax in the model) |
| p. 206 | `τ > 0` progressive, `τ < 0` regressive, `τ = 0` proportional | `instruments_avgRate`, `instruments_progressive`, `instruments_regressive`, `instruments_proportional` |
| p. 206 | Employment subsidy `a`, hiring subsidy `pH`, firing tax "`pT`" | definitions; `pT` is `pF` (corrections 1) |
| (9.2), p. 206 | `b = ρ[w − T(w)]` | `eq_9_2` |
| (9.3), p. 207 | `b = ρ[p − T(p)]` | `eq_9_3` |

## §9.2 Wage determination (pp. 207–212) — `Wages`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.4)–(9.5), p. 207 | Chapter 1's (1.22)–(1.23) | Chapter 1 (`LaborMarket.eq_1_24`); `eq_9_16_free`, `jobcreation_free` |
| (9.6), p. 208 | `rU = z + b + θq(θ)(W − U)` | hypothesis of `wages_rU`, `eq_9_14`, `eq_9_15` (corrections 12) |
| (9.7), (9.9), p. 208 | Worker and job values with policy | `wages_W_value`, `wages_J_value` |
| (9.8), p. 208 | Vacancy value with hiring subsidy | hypothesis of `wages_rU`, `eq_9_16` |
| (9.10)–(9.11), p. 208 | Outside and inside Nash products | `wages_nash`, `eq_9_12_13` |
| (9.12)–(9.13), p. 209 | First-order conditions; `∂W/∂w = (1 − T′)/(r + λ)`, `∂J/∂w = −1/(r + λ)` | `eq_9_12_13`, `wages_foc_iff`, `wages_partials`, `wages_T_hasDerivAt` |
| p. 209 | Alternative (non-renegotiation) mechanisms | narrative |
| p. 210 | Labour's share `β(1 − T′)/(1 − βT′)`; falls if `T′ > 0` | `wages_share`, `wages_share_lt` |
| p. 210 | Marginal rates divide the surplus; average rates change the surplus | `wages_share` (the share depends only on `T′`); narrative otherwise |
| (9.14), p. 210 | Outside wage | `wages_w0`, `eq_9_14` (corrections 9) |
| (9.15), p. 211 | Inside wage | `wages_w`, `eq_9_15`, `wages_denom_pos` |
| p. 211 | `w₀` up in `H`, down in `F`; `w` independent of `H`, up in `F` | `wages_HF` |
| p. 211 | `w₀ < w` iff `F > H` | `wages_two_tier`, `wages_common_benefit` (corrections 9) |
| pp. 211–212 | `ρ` raises wages; `a` raises wages, lowers net labour cost; `τ` lowers wages, raises net wages; `t` raises wages | `wages_rho` (corrections 10), `wages_a`, `wages_tau`, `wages_t` |
| pp. 211–212 | With leisure proportional to productivity the marginal tax is absorbed by workers (proof omitted) | `wages_proportional_leisure`, `jobcreation_proportional_leisure` (a reading; corrections 16) |
| p. 212 | Proportional taxes as labour-augmenting productivity change | narrative |

## §9.3 Equilibrium with policy (pp. 212–213) — `JobCreation`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.16), p. 212 | Job creation with policy | `eq_9_16` |
| p. 212 | Generalises (9.4) at `a = H = F = 0` | `eq_9_16_free` |
| pp. 212–213 | The outside wage is the relevant one | `eq_9_17` (uses `wages_w0`) |
| (9.17), p. 213 | Job creation condition | `jobcreation_lhs`, `jobcreation_rhs`, `eq_9_17`, `jobcreation_free` |
| (9.18), p. 213 | Beveridge curve | `eq_9_18`, `jobcreation_u` |
| p. 213 | (9.17) a line through the origin; policy rotates it | `jobcreation_rhs_strictMono`, `jobcreation_theta_lt` |
| p. 213 | `a`, `H`, `τ` raise `θ`; `F`, `ρ`, `t` lower it | `jobcreation_lhs_mono` with `jobcreation_theta_lt`; `jobcreation_rho`, `jobcreation_net_wage`, `jobcreation_t` (corrections 10) |

## §9.4 Job destruction (pp. 213–219) — `Destruction`, `Statics`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.19)–(9.20), p. 214 | Chapter 2's asset value and wage | Chapter 2 (`JobDestruction.eq_2_1`, `eq_2_10`); `eq_9_58` compares with (9.20) |
| (9.21), p. 214 | `b = ρ(1 − t)[E(w | x ≥ R) + τ]` | `eq_9_21` |
| (9.22), p. 214 | `b = ρ(1 − t)(p + τ)` | `eq_9_22` |
| (9.23), p. 215 | Outside wage with shocks | `eq_9_23` (corrections 13) |
| (9.24), p. 215 | Inside wage | `eq_9_24`, `destruction_int_W` |
| (9.25)–(9.26), p. 215 | Job and vacancy values | hypotheses of `eq_9_23`, `eq_9_24`, `eq_9_27_28`, `eq_9_31`, `eq_9_32` |
| (9.27)–(9.28), p. 215 | `J(R) + pF = 0`; (9.28) | `eq_9_27_28` |
| p. 215 | `w(x) − w(R) = βp(x − R)` | `destruction_wage_diff` |
| (9.29), p. 216 | `J(x) = (1 − β)p(x − R)/(r + λ) − pF` | `eq_9_29` |
| (9.30), p. 216 | Job destruction rule | `destruction_JD`, `destruction_k`, `eq_9_30`, `statics_JD_form` |
| p. 216 | Generalises (2.15) | `destruction_JD_iff`, `destruction_free` |
| p. 216 | At given `θ`: `a`, `τ`, `F` lower `R`; `t`, `ρ` raise it | `statics_k_mono` with `statics_JD_form` |
| (9.31)–(9.33), p. 216 | `w₀ − w(R)`; `J⁰ = pc/q − pH`; job creation rule | `eq_9_31`, `eq_9_32`, `eq_9_33`, `destruction_JC` |
| pp. 216–217 | Generalises (2.14); JC slopes down; `H − F` raises `θ` | `destruction_JC_iff`, `destruction_free`, `statics_JC_shift` |
| p. 217 (Fig. 9.1) | Equilibrium at the intersection | `statics_unique` |
| pp. 217–218 | `a`, `τ` shift JD down: `R` falls, `θ` rises; `t` the opposite | `statics_k_mono`, `statics_JD_shift` (corrections 10) |
| p. 218 | `H` shifts JC right: `θ` and `R` rise | `statics_JC_shift` |
| p. 218 | `F`: `R` falls, and job creation falls as well | `statics_F`, `statics_F_dirac`, `statics_Phi_sub_le`, `statics_D_gap` (corrections 7) |
| p. 218 | `ρ` shifts JD up: `θ` falls, `R` rises | `statics_k_mono`, `statics_JD_shift` (corrections 10) |
| (9.34), p. 218 | Beveridge curve `u = λG(R)/(λG(R) + θq(θ))` | `eq_9_34` |
| pp. 218–219 (Fig. 9.2) | `a`, `τ` lower `u`; `t`, `ρ` raise `u` | `statics_u_falls` (with the roles of the two equilibria swapped for a rise) |
| p. 218 | Progressive tax (`t`, `τ > 0`) effect on `u` either sign | narrative (follows from the opposite signs above) |
| pp. 218–219 | `H` or `F` alone: ambiguous effect on `u` | `statics_u_ambiguous` (corrections 11) |
| p. 219 | `F = H`: JD shifts down, `u` falls | `statics_k_mono` (common rise of `F`), `statics_JD_shift`, `statics_u_falls` |
| p. 219 | `ρ`: `u` unambiguously rises | `statics_JD_shift`, `statics_u_falls` |
| Figs 9.1–9.2 | Diagrams | content in the rows above |

## §9.5 Search intensity (pp. 219–222) — `Intensity`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.35), p. 220 | `qᵢʷ = (sᵢ/(su))m(su, v)` | `eq_9_35` |
| (9.36), p. 220 | Cost `σ(sᵢ, z)`, "concavity" properties | hypotheses of `intensity_*` (corrections 5) |
| (9.37), p. 220 | `sσ_s = β(1 − t)pcθ/(1 − β)` | `eq_9_37` |
| (9.38)–(9.39), p. 220 | `σ = zh(s)`; `szh′(s) = β(1 − t)pcθ/(1 − β)` | `eq_9_38_39` |
| p. 221 | At given `θ`, `s` depends on `t` only, not on `τ` or `ρ` | `intensity_sh_strictMono`, `intensity_unique` |
| p. 221 | `t` lowers intensity | `intensity_t` |
| p. 221 | Risk aversion: `ρ` could lower intensity | not formalised (no model in the text) |
| (9.40), p. 221 | Beveridge curve with intensity | `eq_9_40` |
| p. 221 | `t` shifts the Beveridge curve out; `τ`, `ρ` do not | `intensity_beveridge_t`, `intensity_unique` |
| pp. 221–222 | Tightness as in (9.17); no new implications | narrative |

## §9.6 Stochastic job matchings (pp. 222–225) — `Acceptance`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.41), p. 222 | `pα_r + a − w(α_r) = 0` | hypothesis of `eq_9_41_44`, `eq_9_46` |
| (9.42), p. 222 | `rU = z + b + β(1 − t)pcθ/(1 − β)` | `eq_9_42` |
| (9.43)–(9.44), p. 223 | Reservation wage and productivity | `eq_9_41_44` |
| p. 223 | `α_r` falls with `τ`, `a`; rises with `t`, `ρ` | `acceptance_x_mono` (corrections 10) |
| (9.45), p. 223 | `α_r = z/(p(1 − t)) − (a + (1 − ρ)τ)/p + ρ + βcθ/(1 − β)` | `acceptance_x`, `eq_9_45` |
| (9.46), p. 224 | Job creation condition | `acceptance_JC_printed`, `eq_9_46` (corrections 15) |
| (9.47), p. 224 | Beveridge curve | `eq_9_47` |
| p. 224 | Beveridge curve shifts out with `ρ`, `t`; in with `τ`, `a` | `acceptance_beveridge_shift` |
| pp. 224–225 (Fig. 9.3) | `ρ` raises `u`; `τ`, `a` lower `u`; `t` the opposite of `τ` | `acceptance_statics`, `acceptance_u` |
| p. 224 | Vacancies may rise or fall with wage subsidies | narrative |

## §9.7 Compensating policy changes (pp. 225–228) — `Compensation`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 225 | Motivation (equity, revenue) | narrative |
| (9.48)–(9.49), p. 226 | Compensating package | `eq_9_48_49` |
| p. 226 | Then `R`, `θ`, `u` are as without policy | `compensation_invariant` |
| (9.50), p. 226 | Rewritten (9.49) | `eq_9_50` |
| p. 226 | `z = a = 0`: `t` raises revenue without distortions | `compensation_t_neutral` |
| (9.51)–(9.52), p. 227 | `τ = b/(1 − t)`; `τ = ρp/(1 − ρ)` | `eq_9_51`, `eq_9_52` |
| (9.53)–(9.54), p. 227 | `τ = tz/(1 − t) + ρ(p + τ)`; `τ = (tz + b)/(1 − t)` | `eq_9_53`, `eq_9_54` |
| p. 227 | More progressivity with `z > 0`; more the higher the tax | `compensation_progressive` |
| p. 227 | Subsidy to firms instead of workers | `compensation_a_instead` |
| (9.55)–(9.56), p. 228 | Revenue `T = t(wᵉ − z)(1 − u) − b` | `eq_9_55_56` |
| p. 228 | Positive revenue for any `b` | `compensation_revenue`, `compensation_revenue_counterexample` (corrections 8) |
| p. 228 | Inside and outside wages agree when `F = H` | `compensation_inside_outside` |
| (9.57), p. 228 | Gross wage | `eq_9_57`, `eq_9_57_printed` (corrections 2) |
| (9.58), p. 228 | Gross wage = policy-free wage; workers pay all taxes | `eq_9_58`, `eq_9_58_printed` (corrections 3) |
| p. 228 | Why workers bear all taxes | narrative |

## §9.8 Search externalities and policy (pp. 229–230) — `Externalities`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 229 | Efficiency requires `β = η`; `β = 1/2` benchmark; `η` estimable | narrative; Chapter 8 (`Efficiency.destruction_hosios`) |
| (9.59)–(9.60), p. 229 | Efficiency requirements on (9.30), (9.33) | `externality_59`, `externality_60`, `eq_9_59_60`, `externality_iff` |
| (9.61), p. 230 | Optimal hiring subsidy | `eq_9_61` |
| p. 230 | Bigger when `β > η` | `externality_H_sign` |
| (9.62), p. 230 | Other instruments | `eq_9_62` |
| p. 230 | Compared with (9.50), higher `a`, `τ` if `β > η` | `externality_vs_9_50` |
| pp. 229–230 | The package makes the private equilibrium efficient | `externality_planner` (with Chapter 8's `eq_8_21_8_22`) |

## §9.9 An alternative approach to the design of policy (pp. 230–232) — `Design`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 230 | Externalities make `R`, `s`, `α_r` too low | Chapter 8 (`Efficiency.destruction_max`, ...) |
| p. 231 | Intensity is unresponsive to policy; structural measures | narrative |
| (9.63), p. 231 | `m = μm(su, v)`; Beveridge curve shifts in | `design_scaled`, `eq_9_63`, `design_beveridge_mu` |
| p. 231 | Unemployment compensation raises reservation productivities | `statics_k_mono`, `acceptance_x_mono` |
| p. 232 | `R` with policy higher iff `a + (1 − ρ)τ − pρ + rpF − z/(1 − t) < −z` | `design_R_higher` |
| (9.64), p. 232 | `a + τ < (tz + b)/(1 − t) − rpF` | `eq_9_64` |
| (9.65), p. 232 | Job creation neutralised by hiring subsidies | `eq_9_65`, `design_9_65_general`, `design_9_65_printed` (corrections 4) |
| p. 232 | Compensate by hiring subsidies, not employment subsidies | `design_neutral` |
| p. 232 | More benefits, more taxes, fewer subsidies raise job destruction | `design_9_64_directions` |
| p. 232 | "any one of these policies improves welfare ... even if we do not know the direction of these externalities" | not formalised: the book gives no welfare criterion or computation; at most a local claim at fixed `θ` (beyond the text, deferred) |

## §9.10 Notes on the literature (pp. 233–234)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 233–234 | Literature; empirical elasticities 0.4–0.7 | not formalised (literature and data) |
