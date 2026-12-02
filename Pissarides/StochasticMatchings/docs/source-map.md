# Source map: Pissarides Chapter 6

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 6, Stochastic Job Matchings, printed pp. 145–166. Lean names are relative to
`Pissarides.StochasticMatchings`. Departures from the book are in [corrections](corrections.md).
Every formula was checked against the page images.

Reused from dependencies. Miao `SearchAndMatching` (`Miao.SearchAndMatching`): `jd_G` (the
distribution function), `jd_Phi` (the option value `∫ max(α − a, 0) dG`) with `jd_Phi_antitone`,
`jd_Phi_continuous`, `jd_Phi_strictAnti_of_pos`, `jd_Phi_pos_iff_real`, `jd_Phi_hasDerivAt`, and
`DMMatchingFn` (the matching function). Pissarides Chapter 1 `LaborMarket`
(`Pissarides.LaborMarket`): `eq_1_2` (the rates `q(θ)`, `θq(θ)`), `eq_1_5` and
`eq_1_3_converges` (the unemployment equation), `eq_1_16_17` (the Nash solution). Pissarides
Chapter 2 `JobDestruction` (`Pissarides.JobDestruction`): `distribution_twoPoint` and its facts,
`distribution_dirac_G`, `distribution_dirac_Phi`, `distribution_Phi_eq_zero`,
`shifts_Phi_hasDerivAt`, `shifts_cost_hasDerivAt`. AKMM `FrictionalLaborMarkets`
(`AKMM.FrictionalLaborMarkets`): `eq_20_56_of_mps`, `mps_mean`, `eq_20_57` (mean-preserving
spreads, with Sargent–Stachurski's `IsMPS`). Ljungqvist–Sargent `SearchUnemployment` was considered
but dropped: its McCall model is in discrete time and its mean-preserving spreads are stated on
c.d.f.s, while this chapter needs the continuous-time equation with `jd_Phi` and spreads of
measures.

## Introduction (pp. 145–146)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 145–146 | Match-specific productivity, ex post heterogeneity; the option value of unemployment needs no on-the-job search | narrative |

## §6.1 Job matching (pp. 146–148) — `Distribution`, `Matching`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 146 | Productivity `α ~ G` on `[0, 1]`, known after the meeting | setting: a probability measure `μ` with `jd_G`, `jd_Phi`; `distribution_condAvg`, `distribution_condMean` |
| pp. 146–147 | Capital does not affect the reservation rule (perfect second-hand market, Chapter 2) | narrative (reason given in Chapter 2) |
| p. 147 | A common reservation productivity `α_r` exists (shown later) | `wages_agree`, `equilibrium_exists_unique` |
| (6.1) | `m = m(u, v)` | `DMMatchingFn` (Miao, reused) |
| (6.2) | `∫_{α_r}^1 dG = 1 − G(α_r)` | `eq_6_2` |
| (6.3) | `q = [1 − G(α_r)]m(u, v)/v = [1 − G(α_r)]q(θ)` | `eq_6_3` |
| (6.4) | `q^w = [1 − G(α_r)]m(u, v)/u = [1 − G(α_r)]θq(θ)` | `eq_6_4` |
| p. 148 | Individual transitions equal market averages | definitional (the individual rate (6.8) has the same form); narrative |
| p. 148 | `q^w = θq` | `matching_qw_eq` |
| (6.5) | `u = λ/(λ + θq(θ)[1 − G(α_r)])` | `eq_6_5`, `matching_unemployment_ode` |
| p. 148 | A rise in `α_r` raises unemployment at given `θ`; shifts the Beveridge curve out | `matching_u_mono`, `matching_beveridge_shift` |

## §6.2 The choice of reservation wage (pp. 148–151) — `ReservationWage`

| Source | Claim | Lean |
| --- | --- | --- |
| (6.6) | `w_j = w(α_j)`; `w′(α) ≥ 0` shown later | the offer distribution `F` is the law of `w(α)`; `eq_6_28` gives `w′(α) = βp ≥ 0` |
| (6.7) | `w_r = w(α_r)` | `wages_reservation_consistent` |
| (6.8) | `q^w_i = θq(θ)[1 − G(α_ri)]` | definitional (same form as `eq_6_4`) |
| (6.9)–(6.10) | Accept iff `W_j ≥ U_i`; reservation wage `W_ri = U_i` exists and is unique | `eq_6_9_10_14` |
| (6.11) | `W^e_i = E(W_j | W_j ≥ W_ri)` | `distribution_condAvg`, `reswage_condExp_6_13` |
| (6.12) | `rU_i = z + q^w_i(W^e_i − U_i)`; `U_i` independent of `w_j` | hypothesis of `eq_6_15` (it does not involve `w_j`) |
| (6.13) | `rW_j = w_j + λ(U_i − W_j)`, `∂W_j/∂w_j > 0` | `eq_6_13`, `reswage_W_strictMono` |
| (6.14) | `w_ri = rU_i` | `eq_6_9_10_14` |
| (6.15) | `w_ri = ((r + λ)z + q^w_i w^e_i)/(r + λ + q^w_i)` | `eq_6_15`, `reswage_condExp_6_13` |
| (6.16) | Common `w_r`; equivalent McCall form; existence and uniqueness | `eq_6_16`, `reswage_exists_unique` |
| pp. 150–151 | `w_r` rises with mean productivity and with dispersion | `reswage_statics_mean`, `reswage_statics_mps` |
| p. 151 | `w_r` rises with `z`, falls with `r` and `λ`, rises with `θ` | `reswage_statics_z`, `reswage_statics_rl`, `reswage_statics_theta` (all via `reswage_compare`) |
| p. 151 | Trading externality; job-offer vs acceptance effects | narrative (the equilibrium version is `eq_6_37`) |

## §6.3 The choice of hiring standards (pp. 152–154) — `HiringStandard`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 152 | Fixed number of jobs: the hiring standard behaves like the reservation wage | not formalised: the book says it "need not be derived" and gives no model |
| p. 152 | With free entry, all workers with marginal product at least the wage are hired | `eq_6_23`, `eq_6_24` |
| (6.17) | `α^e_f = E(α | α ≥ α_f)` | `distribution_condMean` |
| (6.18) | `rJ^e_f = pα^e_f − w^e_f − λJ^e_f` | `eq_6_17_18` |
| (6.19) | `rJ_j = pα_j − w(α_j) − λJ_j` | `eq_6_19` |
| (6.20)–(6.22) | `rV = −pc + q_f(J^e_f − V)`, `V = 0` give `J^e_f = pc/q_f` | `eq_6_20_22` |
| (6.21) | `q_f = q(θ)[1 − G(α_f)]` | `eq_6_21` |
| (6.23) | `J` increasing gives the cutoff `J(α_f) = 0` | `eq_6_23` |
| (6.24) | `pα_f − w(α_f) = 0` | `eq_6_24` |
| (6.25) | `pα^e_f − w^e_f − (r + λ)pc/q_f = 0` | `eq_6_25` |

## §6.4 Wage determination (pp. 154–156) — `Wages`

| Source | Claim | Lean |
| --- | --- | --- |
| (6.26)–(6.27) | Nash bargaining gives `W_j − U = β/(1 − β)(J_j − V)` | `eq_6_26_27` |
| p. 154 | Firm and worker agree on which matches to form | `wages_agree` |
| (6.28) | `w_j = (1 − β)z + βp(α_j + cθ)` | `wages_rU`, `eq_6_28` |
| p. 155 | `∂J_j/∂α_j > 0` | `wages_J_strictMono` |
| (6.29) | `α_r = z/p + β/(1 − β)cθ` | `eq_6_29` |
| (6.30) | `rU = pα_r = z + β/(1 − β)pcθ` | `eq_6_30`, `wages_reservation_consistent` |
| p. 155 | Without option value `pα_r = z`; option value `βpcθ/(1 − β)` | `wages_option_value` |
| p. 155 | Comparison with (5.29) | narrative |
| p. 156 | `β = 1/2`: `α_r` covers the income loss and the average hiring cost | `wages_beta_half` |
| p. 156 | At given `θ`, `α_r` rises with `z`, `c`, `β`, `θ`, falls with `p` | `wages_partial_statics` |
| (6.31) | `w^e = (1 − β)z + βp(α^e + cθ)` | `eq_6_31` |
| — | `w_j = (1 − β)pα_r + βpα_j` | `wages_decomp` |

## §6.5 Equilibrium (pp. 156–160) — `Equilibrium`, `Statics`

| Source | Claim | Lean |
| --- | --- | --- |
| (6.32) | `u = λ/(λ + θq(θ)[1 − G(α_r)])`; the system is recursive | `eq_6_32` |
| (6.33) | `α_r = z/p + β/(1 − β)cθ` (the `RP` line) | `equilibrium_RP` |
| (6.34) | `(1 − β)(α^e − z/p) − βcθ − (r + λ)c/(q(θ)[1 − G(α_r)]) = 0` | `eq_6_34`, `equilibrium_JC` |
| (6.33)–(6.34) | Integral form `(1 − β)∫(α − α_r)⁺dG = (r + λ)c/q(θ)` | `equilibrium_JC_mul`, `equilibrium_integral_form`, `equilibrium_iff_H`, `equilibrium_Phi_pos`, `equilibrium_H` |
| p. 156 | Envelope: the effects of `α_r` through `α^e` and `G(α_r)` cancel | `equilibrium_K_hasDerivAt`, `equilibrium_JC_hasDerivAt`, `equilibrium_envelope` |
| pp. 156–157 | (6.34) solved uniquely for `θ`; equilibrium exists and is unique | `equilibrium_H_strictAnti`, `equilibrium_exists_unique` |
| p. 157, Fig. 6.1 | (6.34) is a vertical line, independent of `α_r` | correction: `equilibrium_locus_slope`, `equilibrium_not_vertical` (corrections 2) |
| p. 157 | Contrast with Figure 5.1 | narrative |
| p. 158, Fig. 6.2 | Higher `z/p` lowers `θ`; `α_r` rises | `statics_x` |
| (6.35) | `∂α_r/∂(z/p) = (r + λ)η/((r + λ)η + βθq[1 − G(α_r)]) ∈ (0, 1)` | `eq_6_35` (and the global form `statics_x`) |
| p. 158 | `z` proportional to `p` removes the effects | `statics_z_proportional` |
| pp. 158–159 | Intuition for the `z/p` effects | narrative |
| p. 159 | Additive shifts of `G` raise `θ` and `α_r` | `statics_shift`, `distribution_shift_Phi`, `distribution_shift_Phi_ge`, `statics_Phi_le` |
| p. 159 | Mean-preserving spreads raise `α^e`, hence `θ` and `α_r` | correction: `statics_mps_condMean_counterexample`; the conclusion: `statics_mps`, `distribution_mps_Phi` (corrections 1) |
| p. 159 | Higher `β` lowers `θ` | `statics_beta` |
| (6.36) | `∂α_r/∂β = (r + λ)cθ/(1 − β)² · (η − β)/(βθq[1 − G(α_r)] + (r + λ)η)`; maximum at `β = η` | `eq_6_36` |
| p. 160 | Constant `η` with `β = η` as a benchmark | narrative (Chapter 8) |
| p. 160 | Higher `c` lowers `θ`; effect on `α_r` ambiguous | `statics_c` (correction 3: `α_r` falls) |
| p. 160 | Higher `r` or `λ` lowers `θ` and `α_r` | `statics_rl` |

## §6.6 Unemployment and vacancies (pp. 160–163) — `Unemployment`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 160 | The Beveridge curve is (6.32) | `eq_6_32`, `eq_6_5` |
| (6.37) | `∂q^w/∂θ = q(θ)(1 − η)[1 − G(α_r)] − θq(θ)g(α_r)βc/(1 − β)` | `eq_6_37` |
| p. 160 | The sign of (6.37) is ambiguous | `unemp_6_37_ambiguous` |
| pp. 160–161 | Job-offer and reservation-wage effects; empirical resolution, slope assumed negative | narrative and empirical assumption, not formalised |
| p. 161 | Contributions of stochastic matchings; efficiency of the allocation (Chapter 8) | narrative |
| p. 162 | Beveridge curve still slopes down (by assumption) and is steeper | not formalised: an assumption, and "steeper" is not stated precisely |
| p. 162, Fig. 6.3 | Higher `z`: `θ` falls, Beveridge curve shifts out, unemployment rises | `statics_x`, `unemp_z` |
| p. 162 | Effect of `z` on vacancies ambiguous | `unemp_v_ambiguous` |
| pp. 162–163 | Effect of `z` on wages ambiguous; "likely that the direct effect dominates" | correction: `unemp_wage_z` (corrections 4) |
| p. 163 | Higher `p`: `θ` rises, unemployment falls, vacancies ambiguous | `statics_p`, `unemp_p`, `unemp_v_ambiguous` (only `z/p` enters) |
| p. 163 | Wages unambiguously higher with `p` | `unemp_wage_p`; mean wage: `unemp_meanwage_p_counterexample` (corrections 5) |
| p. 163 | Higher `β`: job creation line rotates clockwise; Beveridge shift ambiguous at given `θ` | `statics_beta`, `eq_6_36` (sign of `η − β`) |
| (6.38) | `∂q^w/∂β = (∂q^w/∂θ)(∂θ/∂β) − θq(θ)g(α_r)cθ/(1 − β)²` | `eq_6_38` |
| p. 163 | With `∂q^w/∂θ > 0`, unemployment always rises with `β` | `unemp_beta_u` |
| p. 163 | Concluding discussion | narrative |

## §6.7 Notes on the literature (pp. 164–165)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 164–165 | Literature and empirical evidence | not formalised (literature) |

## Supporting results

| Lean | Content |
| --- | --- |
| `distribution_setIntegral_id`, `distribution_condMean_spec`, `distribution_condMean_ge` | `∫_a^1 s dG = Φ(a) + a(1 − G(a))`, `(1 − G)(α^e − a) = Φ` |
| `distribution_condMean_mono` | `α^e` is nondecreasing in the truncation point |
| `distribution_condAvg_affine`, `distribution_condAvg_linear` | linearity of conditional means |
| `distribution_twoPoint_below`, `distribution_twoPoint_above` | `G`, `Φ`, `α^e` for the two-point distribution |
| `distribution_uniform`, `distribution_uniform_facts`, `distribution_uniform_G`, `distribution_uniform_hasDerivAt` | the uniform distribution on `[0, 1]` |
| `reswage_compare` | the comparison principle for the McCall equation |
| `statics_root_le` | the comparison principle for zeros of decreasing functions |
| `statics_threePoint`, `statics_threePoint_integral`, `statics_threePoint_setIntegral`, `statics_threePoint_map` | three-point distributions |
