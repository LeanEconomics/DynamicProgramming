# Source map: Pissarides Chapter 5

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 5, Search Intensity and Job Advertising, printed pp. 123–144. Lean names are relative to
`Pissarides.SearchIntensity`. Departures from the book are in [corrections](corrections.md).

Reused from dependencies. Miao `SearchAndMatching` (`Miao.SearchAndMatching`, imported through
`PISLaborMarket.Matching`): `DMMatchingFn` (the constant-returns matching function `m`),
`dm_concave_u`, `dm_cdMatching` (Cobb–Douglas). Pissarides Chapter 1 `LaborMarket`
(`Pissarides.LaborMarket`): `eq_1_5` (the steady state of the unemployment equation),
`eq_1_12_13` (the worker's asset values). AKMM `FrictionalLaborMarkets` (Diamond's coconut model)
was considered for the analogy on pp. 134–135 but dropped: the analogy is narrative.

## Introduction (pp. 123–124)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 123–124 | Labour-supply channels; the Ch. 1 model with zero growth and no capital; plan of the chapter | narrative |

## §5.1 The matching technology with variable intensity (pp. 124–126) — `Matching`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 124–125 | Intensities as input-augmenting technical change; time-share interpretation | narrative |
| (5.1), p. 125 | `m = m(su, av)`, constant returns, increasing, concave | `DMMatchingFn` (Miao), `matching_M_div` |
| (5.2), p. 125 | `qᵢʷ = (sᵢ/su)m(su, av)`, linear in `sᵢ` | `matching_qwi`, `eq_5_2` |
| (5.3), p. 125 | `qⱼ = (aⱼ/av)m(su, av)` | `matching_qj`, `eq_5_3` |
| p. 127 | A worker's `sᵢ` rises in `av`, falls in `su` (the rate per unit of search) | `matching_rate_worker`, with `choice_statics_k` |
| p. 130 | The firm's analogue (rate per unit of advertising) | `matching_rate_firm` |
| (5.4), p. 126 | `qʷ = m(su, av)/u = m(s, aθ)` | `matching_qw`, `eq_5_4` |
| (5.5), p. 126 | `q = m(su, av)/v = m(s/θ, a)` | `matching_q`, `eq_5_5` |
| (5.6), p. 126 | `qʷ = θq` | `eq_5_6` |
| p. 126 | `qʷ` increasing in `s`, `a`, `θ`; `q` increasing in `s`, `a`, decreasing in `θ` | `matching_qw_mono`, `matching_q_mono` |
| (5.7), p. 126 | `η = sum₁/m` depends on `s` and `aθ` only; `0 < η < 1` | `eq_5_7` (with `matching_Mu_homog`, `matching_Mu_bounds`) |
| (5.7), p. 126 | `η` is the elasticity of `1/q` with respect to `θ` | `matching_eta_elasticity` |
| p. 126 | Constant under Cobb–Douglas | `matching_eta_cd` |
| (5.8), p. 126 | Beveridge curve `u = λ/(λ + θq(s, a, θ))` | `eq_5_8` |
| p. 126 | `s` and `a` are shift variables of the Beveridge curve | `matching_beveridge_shift` |

## §5.2 The choice of search intensity (pp. 126–129) — `Choice`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.9), p. 127 | `σ_s > 0`, `σ_ss ≥ 0`, `σ_z ≥ 0` | hypotheses (convexity, derivative); `choice_tangent`, `choice_tangent_strict`, `choice_deriv_mono` |
| (5.10), p. 127 | `rUᵢ = z − σ(sᵢ, z) + qᵢʷ(W − Uᵢ)` | `choice_value`, `choice_value_eq`, `eq_5_10` |
| (5.11), p. 127 | First-order condition | `choice_value_hasDerivAt`, `choice_optimum`, `choice_optimum_iff`, `eq_5_11` |
| p. 128 | The optimum is unique because the cost is increasing at the margin | `choice_optimum_unique` (needs `σ_ss > 0`); `choice_linear`, `choice_linear_foc`, `choice_linear_example` (corrections 4) |
| (5.12), p. 128 | `∂qᵢʷ/∂sᵢ = qʷ/s` at `sᵢ = s` | `eq_5_12` |
| (5.13), p. 128 | `W − U = (w − z + σ)/(r + λ + qʷ)` | `eq_5_13` (via Ch. 1 `eq_1_12_13`) |
| (5.14), p. 128 | The equation for the optimal intensity | `eq_5_14`, `choice_psi`, `choice_psi_iff`, `choice_psi_strictAnti` |
| p. 128 | Intensity rises with the wage | `choice_statics_y` |
| p. 128 | Falls with unemployment income (`σ_sz ≥ 0`) | `choice_statics_z` (also needs `σ_z ≤ 1`), `choice_statics_z_counter` (corrections 5) |
| p. 128 | Falls with `r` and `λ` | `choice_statics_R` |
| pp. 128–129 | Rises with tightness and with advertising | `choice_statics_k`, `choice_statics_theta`, `choice_statics_a` |
| p. 129 | Trading externality; discouraged-worker interpretation | narrative |

## §5.3 The choice of job advertising (pp. 129–131) — `Choice`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 129 | Single-job model equivalent to the Ch. 3 large firm | narrative |
| (5.15), p. 129 | `c′ > 0`, `c″ ≥ 0` | hypotheses; `choice_strictConvex_mul` |
| (5.16), p. 129 | `rVⱼ = −pc(aⱼ) + q(aⱼ)(J − Vⱼ)` | `eq_5_16` |
| (5.17), p. 130 | First-order condition | `eq_5_17` |
| (5.18), p. 130 | `∂qⱼ/∂aⱼ = q/a` | `eq_5_18` |
| (5.19), p. 130 | (5.17) with (5.18) | `eq_5_19` |
| (5.20), p. 130 | Partial-equilibrium advertising equation | `eq_5_20` (corrections 12) |
| p. 130 | Advertising rises with `p`; falls with `w`, `r`, `λ`; rises with `s`; falls with `θ` | `choice_firm_statics_p`; `choice_statics_y` (`y = p − w`), `choice_statics_R`, `choice_statics_k` with `matching_rate_firm` |
| (5.21), p. 131 | Free entry `J = pc(aⱼ)/q(aⱼ)` | `eq_5_21` |
| (5.22), p. 131 | `c′(a)a/c(a) = 1` | `eq_5_22`, `choice_adv_unique` |
| p. 131 | Advertising minimises the cost of each vacancy, independent of market variables | `choice_adv_min` |
| p. 131 | Analogy with efficiency-wage models | narrative |

## §5.4 Equilibrium (pp. 131–135) — `Equilibrium`

| Source | Claim | Lean |
| --- | --- | --- |
| (5.23), p. 132 | `w = (1 − β)[z − σ(s, z)] + βp(1 + cθ)` | `eq_5_23` (corrections 7) |
| (5.24), p. 132 | `W − U = βJ/(1 − β)` | `eq_5_24` |
| (5.25), p. 132 | `W − U = σ_s s/(θq)` | `eq_5_25` |
| (5.26), p. 132 | `sσ_s = βpcθ/(1 − β)` | `eq_5_26`, `equilibrium_sc` |
| p. 132 | Alternative derivation of (5.26) from (5.14) | `equilibrium_5_26_from_5_14` |
| (5.27), p. 132 | Beveridge curve | `eq_5_8` |
| (5.28), p. 132 | Job creation | `eq_5_28`, `equilibrium_jc` |
| (5.29), p. 133 | = (5.26) | `equilibrium_sc`, `eq_5_26` |
| (5.30), p. 133 | = (5.22) | `eq_5_22` |
| p. 133 | Recursive structure: `a`, then `(s, θ)`, then `u` and `w` | the forms of `eq_5_22`, `equilibrium_sc`, `equilibrium_jc`, `eq_5_8`, `eq_5_23` (`a` enters the block only through `c(a)` and `q`) |
| p. 133 | `s` rises with `θ` on (5.29); `θ` rises with `s` on (5.28) | `equilibrium_sc_rising`, `equilibrium_jc_rising` |
| p. 133 | Constant returns and augmenting intensity ensure uniqueness | `equilibrium_unique` (needs `σ_ss > 0`) |
| p. 133, Figure 5.1 | (5.29) steeper than (5.28) | `equilibrium_slopes` (at crossings; corrections 6) |
| p. 133 | Degenerate linear cost | `equilibrium_linear_iff` (corrections 4) |
| pp. 133–134 | Plausibility of constant returns; growth-model argument | narrative |
| pp. 134–135 | Increasing returns allow multiple equilibria | `equilibrium_irs` (corrections 9) |
| p. 135 | Increasing returns necessary but not sufficient | necessity: `equilibrium_unique`; "not sufficient": not formalised (would need an increasing-returns instance with a proved unique steady state) |
| pp. 134–135 | Diamond's coconut model and demand management | narrative (AKMM's Diamond model not imported) |

## §5.5 Unemployment and search intensity (pp. 135–141) — `Unemployment`, `LaborShare`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 135–137 | Partial effects disappear in equilibrium; only marginal-cost, hiring-cost and `β` shifters remain | the forms of `equilibrium_sc` and `equilibrium_jc` (narrative summary) |
| p. 137 | Separable cost: `z` is not a shift variable of the Beveridge curve; shifts it only with wages fixed | `unemp_separable`, `unemp_separable_partial` |
| (5.31), p. 137 | `σ(s, z) = zh(s)`, `h′ > 0`, `h″ ≥ 0`, hours `≤ 1` | hypotheses; `eq_5_31` (the partial effect of `z`) |
| (5.32), p. 138 | `zsh′(s) = βpcθ/(1 − β)` | `eq_5_32`, `unemp_normal` |
| p. 138 | Equilibrium intensity rises in `p`, falls in `z` | `unemp_statics`, `unemp_statics_p`, `unemp_statics_z`, `unemp_homog` |
| p. 138 | ... and rises in `β` | false in equilibrium: `unemp_beta_given_theta` (given `θ`), `share_reduced`, `share_beta`, `share_beta_max`, `share_exists`, `share_beta_counter` (corrections 3) |
| p. 138 | Actual unemployment income does not enter (5.32) | `unemp_separable` (the cost involves imputed income only) |
| p. 138 | Disincentive effects need stochastic matching, risk aversion or `z ∝ w`; balanced growth with `z ∝ w` | narrative; with `z = ρw`, (5.34) does not involve `p` (`eq_5_34`) |
| (5.33), p. 139 | `w = β(1 + cθ)p/(1 − (1 − β)[b + ρ(1 − h(s))])` | `eq_5_33` |
| (5.34), p. 139 | The intensity condition with `z = ρw` and benefits `bw` | `eq_5_34` |
| p. 139 | Numerator and denominator of (5.34) both increase in `s`; results ambiguous | `unemp_5_34_rise` |
| p. 139, Figure 5.2 | For given `θ`, higher `p` raises `s`; for given `s`, higher `p` raises `θ` | `unemp_shift_sc`, `unemp_shift_jc` |
| p. 139 | `s` and `θ` both increase (multiplier) | `unemp_statics_p` |
| p. 140 | Offsetting wage effects; overall sign indeterminate, likely positive | `unemp_wage_rises` (positive; corrections 2) |
| p. 140, Figure 5.3 | Unemployment falls unambiguously | `unemp_statics_p` |
| p. 140 | The effect on vacancies is generally ambiguous | false under `h < 1`: `unemp_v_rises` (instance `share_v_rises_instance`); negative only with `h > 1`: `share_v_counter` (corrections 1) |
| p. 140 | Variable intensity enhances the unemployment effect and mitigates the vacancy effect relative to Ch. 1 | not formalised (a comparison across models, not a precise claim) |
| p. 141 | Lessons; British Beveridge-curve shifts; European data | narrative |

## §5.6 Notes on the literature (pp. 141–143)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 141–143 | Literature notes | not formalised (literature) |
