# Source map: Ljungqvist and Sargent, Chapter 30

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 30, "Matching Models Mechanics", printed pp. 1269-1314. All Lean names are in the
namespace `LS.MatchingMechanics`. Departures and corrections are in
[corrections](corrections.md). The chapter has no exercises.

## §30.1 Introduction (pp. 1269-1271)

| Source | Claim | Lean |
| --- | --- | --- |
| §30.1, fns 1-2 | Overview | not formalised (narrative) |

## §30.2 Fundamental surplus (pp. 1271-1282)

| Source | Claim | Lean |
| --- | --- | --- |
| (30.2.1), fn 3 | `η_{θ,y} = Υ·y/(y − x)`: the template | `eq_30_2_1`, `fs_implicit_unique` |
| §30.2.1, p. 1272 | `du/dθ = −(1 − α)uq/(s + θq)`, `η_{u,θ} = −(1 − α)(1 − u)` | `fs_du_dtheta` |
| (30.2.2) | Nash equilibrium equation (from (29.3.14)) | `eq_30_2_4_cd` (with Ch. 29's `mp_cd_existsUnique`) |
| (30.2.3) | `dθ/dy = Υ_Nash θ/(y − z)` | `fs_nash_H`, `eq_30_2_4` |
| (30.2.4) | `η_{θ,y} = Υ_Nash y/(y − z)` | `eq_30_2_4`, `eq_30_2_4_cd`, `fs_cdq_strict`, `fs_cdq_existsUnique` |
| §30.2.3, p. 1273 | `1 ≤ Υ_Nash ≤ 1/α`; Shimer: `Υ_Nash ≈ 1` when `θq ≫ r + s` | `fs_upsilon_bounds`, `fs_upsilon_shimer` |
| (30.2.5) | `U = z/(1 − β) + βθqφS/(1 − β)` | `eq_30_2_5` |
| (30.2.6), fn 4 | Bellman system for `Ψ^{m.surplus}`, annuity `ψ = (r + s)βφS` | `fs_fn4_annuity`, `fs_fn4_unique` |
| (30.2.7) | `Ψ_extra = θqΨu/(r + s)`; three nonnegative parts | `eq_30_2_7` |
| fn 5 | `φ = 0`: `Ψu + Ψ_extra = 0` | `fs_fn5` |
| §30.2.5, pp. 1276-1277 | Small fundamental surplus ⇒ small match surplus, not conversely | `fs_match_surplus_fraction`, `fs_match_surplus_not_conversely` |
| p. 1277 | "Only reliable indicator" | not formalised (interpretive) |
| fn 6 | Flows versus capital values | not formalised (remark) |
| (30.2.8) | `S` with a fixed matching cost | `eq_30_2_8` |
| (30.2.9)-(30.2.10) | Nash split; `U` | `eq_30_2_10` |
| (30.2.11) | `S_f = (1 − φ)(y − z − β(r + s)H)/(β(r + s) + βθqφ)` | `eq_30_2_11` |
| (30.2.12) | Zero profits `S_f = c/(βq)` | `eq_30_2_12` |
| (30.2.13) | Equilibrium `θ` with a fixed cost | `eq_30_2_13` |
| p. 1278 | Annuity `a = β(r + s)H` | `rc_annuity` |
| (30.2.14) | `η = Υ_Nash y/(y − z − β(r + s)H)` | `eq_30_2_14` |
| fn 7 | Cost before bargaining, layoff costs | not formalised (beyond the text: Ljungqvist and Sargent 2017) |
| (30.2.15) | `ŵ = y − (r + s)c/q(θ)` | `eq_30_2_15` |
| p. 1279 | An equilibrium exists for `ŵ ∈ [z, y − (r + s)c]` | `rc_sticky_exists_iff`, `rc_sticky_unique` |
| (30.2.16) | `η = (1/α)·y/(y − ŵ)`, `Υ_sticky = 1/α` | `rc_inv_q`, `eq_30_2_16` |
| p. 1279 | `ŵ = z` is Nash bargaining with `φ = 0`; the bound `1/α` is attained | `rc_sticky_nash`, `fs_upsilon_bounds` |
| p. 1280 | Barely acceptable offers are optimal (alternating-offer game) | not formalised (the stationary conditions are used, as in the book; the game is optional and deferred) |
| (30.2.17)-(30.2.18) | `E`, `J` after agreement | `eq_30_2_17_18` |
| (30.2.19)-(30.2.21) | Indifference conditions; the `U` coefficient | `eq_30_2_21` |
| p. 1281 | `U` drops out iff `δ = s` | `rc_hm_U_dropout` |
| (30.2.22)-(30.2.23) | The conditions with `δ = s` | `eq_30_2_22_23` |
| (30.2.24) | `w_f = [z + β̃(y + γ)]/(1 + β̃)` (unique) | `eq_30_2_24` |
| fn 8 | `w_f < y` iff `z + β̃γ < y` | `rc_hm_fn8` |
| (30.2.25) | Equilibrium `θ` under alternating offers | `eq_30_2_25`, `rc_hm_existsUnique` |
| (30.2.26) | `η = (1/α)·y/(y − z − β̃γ)` | `eq_30_2_26` |

## §30.3 Business cycle simulations (pp. 1283-1291)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1283 | Five-state chain `Π`: symmetric, stochastic for `5/6 ≤ ρ ≤ 1` | `simOff`, `simPi`, `sim_symm`, `sim_stochastic_iff` |
| p. 1283 | Uniform stationary distribution | `sim_uniform_stationary` |
| p. 1283 | Serial correlation of `y` is `ρ` | `simX`, `sim_eigen`, `sim_autocorr` |
| p. 1283 | Grid `[0.9935, 1.00565]` "around a mean of one" | `sim_grid_slip` (printed slip, corrections 3) |
| §30.3.1-30.3.4, Figs 30.3.1-30.3.6, fns 9-14 | Simulations, calibrations, DSGE comparisons | not formalised (numerical, narrative) |

## §30.4 Overlapping generations in one matching function (pp. 1291-1302)

| Source | Claim | Lean |
| --- | --- | --- |
| (30.4.1) | Unemployment rates by age, in `[0, 1]` | `olgUnemp`, `eq_30_4_1` |
| (30.4.2)-(30.4.4) | Bellman equations | hypotheses of `eq_30_4_9`, `eq_30_4_18` |
| (30.4.5) | Two forms of `Uᵢ` | `eq_30_4_5` |
| (30.4.6) | Free entry `q = c/(β∑(u_{i−1}/u)∫J)` | `eq_30_4_6` |
| (30.4.7)-(30.4.8) | Surplus and Nash split | hypotheses of `eq_30_4_9`, `eq_30_4_18` |
| (30.4.9) | `Sᵢ = ε − z + β[1 − θqφ]∫S′` | `eq_30_4_9` |
| (30.4.10)-(30.4.12) | `Sᵢ = max{ε − Rᵢ, 0}` | `eq_30_4_12`, `olg_surplus_integral` |
| (30.4.13) | Integration by parts | `olgPhi`, `eq_30_4_13` |
| (30.4.14a) | `Rᵢ = z − β[1 − θqφ]Φ(R_{i+1})` | `eq_30_4_14a`, `olgRes` |
| (30.4.14b), p. 1295 | `R_T = z`; `Rᵢ < z` for `i < T`; `R` strictly increasing in age | `olg_phi_props`, `olg_res_strictAnti`, `eq_30_4_14` |
| p. 1295 | Match surplus decreasing in age | `olg_surplus_anti` |
| fn 15 | `φ = 1`: `Rᵢ < z` iff `θq < 1`; `φ = 0`: `w = z` | `olg_fn15`, `olg_wage_decreasing` |
| (30.4.15)-(30.4.16) | `Uᵢ = z + βU_{i+1} + φθcκ_{i+1}/(1 − φ)` | `eq_30_4_15` |
| p. 1296 | `κ` and `U` decreasing in age | `olg_kappa_anti`, `olgUval`, `olg_U_strictMono` |
| (30.4.17)-(30.4.18) | `wᵢ(ε) = z + φ[ε − z + θcκ_{i+1}]` | `eq_30_4_18` |
| p. 1297 | `w_T = z + φ(ε − z)`; wages decreasing in age | `olg_wage_decreasing` |
| pp. 1293, 1296 | Existence of the equilibrium `θ` (joint with `Rᵢ`, `uᵢ`) | `olgF`, `olgW`, `olg_res_continuousOn`, `olg_unemp_continuousOn`, `olg_market_exists` (beyond the text; corrections 11) |
| p. 1292 | A distribution satisfying the hypotheses | `olg_uniform` |
| p. 1298 | Planner's first-order conditions in `θ`, `Rᵢ`, `uᵢ`, `u_T` | `olgp_foc_theta`, `olgp_foc_R`, `olgp_foc_u`, `olgp_foc_uT` |
| (30.4.19)-(30.4.21) | Rearranged conditions | `eq_30_4_19`, `eq_30_4_20`, `eq_30_4_21` |
| fn 16 | `∫_R^1 ε dG = R[1 − G(R)] + Φ(R)` | `olg_fn16` |
| (30.4.22)-(30.4.23) | The optimum | `eq_30_4_22`, `eq_30_4_23a`, `olgp_foc_uT` |
| p. 1299 | Planner's `R` increasing in age; `R_T^plan = z − cθ < z` | `olgp_res` |
| (30.4.24)-(30.4.26) | Substituting (30.4.22); `κ̂` | `eq_30_4_24_26` |
| (30.4.27) | Surplus with subsidies | `eq_30_4_27` |
| (30.4.28)-(30.4.29) | Wage with subsidies | `eq_30_4_29` |
| (30.4.30) | `J(R) = 0` | `eq_30_4_30` |
| (30.4.31)-(30.4.32) | Free entry; `κ = κ̂` | `olgp_subsidy_consistent`, `olgp_implements` |
| (30.4.33) | Equilibrium reservation productivities with subsidies | `eq_30_4_33`, `olgp_subsidy_consistent` |
| pp. 1301-1302 | `δᵢ = cθ(1 − κ̂_{i+1})` implements the optimum (Hosios, `β = 1`); same `θ` | `olgp_implements` |
| p. 1301 | `δ_T = cθ > 0`; tax iff `κ̂ > 1`; subsidies increase with age | `olgp_subsidy_signs` |
| p. 1302 | Weights sum to less than one; a young cutoff age | `olgp_kappa_weights`, `olgp_kappa_young` (corrections 6) |
| fn 17, p. 1302 | Lump-sum financing; interpretation of `δ_T` | not formalised (narrative) |

## §30.5 Directed search: age-specific matching functions (pp. 1303-1311)

| Source | Claim | Lean |
| --- | --- | --- |
| (30.5.1)-(30.5.4) | Bellman equations | hypotheses of `eq_30_5_8`, `eq_30_5_9`, `ds_EU_step`; verified for the equilibrium by `ds_equilibrium` |
| (30.5.5) | `q(θᵢ) = c/(βJ_{i+1})` | `eq_30_5_5` |
| (30.5.6)-(30.5.7) | Surplus and Nash split | definitions in `ds_equilibrium` |
| (30.5.8) | `Uᵢ = z + βU_{i+1} + φcθᵢ/(1 − φ)` | `eq_30_5_8` |
| (30.5.9) | Surplus recursion and its forward sum | `eq_30_5_9`, `ds_forward`, `eq_30_5_9_sum` |
| (30.5.10) | `J_{i+1}` solved forward | `eq_30_5_10` |
| (30.5.11) | First wage expression | `eq_30_5_11` |
| p. 1305 | `β⁻¹[1 − β(1 − s)] = r + s` (printed middle term) | `ds_slip_30_5_11` (corrections 1) |
| (30.5.12) | `E − U` solved forward | `ds_EU_step`, `eq_30_5_12` |
| (30.5.13) | Second wage expression | `eq_30_5_13` |
| (30.5.14) | Tightness equation | `eq_30_5_14`, `ds_eqm_30_5_14`, `ds_eqm_unique` |
| fn 18 | `T = ∞` gives (29.3.14) | `ds_fn18` |
| p. 1306 | `θ_T = 0`; backward recursion | `dsTheta`, `dsS`, `dsTight`, `ds_theta_q`, `ds_theta_strictMono` |
| (30.5.15) | `Sᵢ − S_{i+1} = y − z − (r + s + φθq)c/((1 − φ)q)` | `eq_30_5_15` |
| pp. 1306-1307 | Young workers resemble infinitely-lived ones | `ds_inf`, `ds_tendsto` |
| p. 1307 | `θᵢ < θ^∞`; `Sᵢ > S_{i+1}`; `θᵢ > θ_{i+1}`; job finding decreasing in age | `ds_monotone` (corrected, under `φθ^∞q < α(1 − s)`), `ds_rpow_convex`, `ds_instance`, `ds_counterexample` (corrections 4) |
| Fig 30.5.1, fn 19 | Job-finding index | not formalised (numerical) |
| §30.5.3, p. 1308 | Block recursivity: values and tightness independent of distributions | `dsU`, `dsWage`, `ds_equilibrium` |
| (30.5.16) | Steady-state `uᵢ` | `dsUnemp`, `eq_30_5_16` |
| p. 1309, fn 20 | Financing, general equilibrium interpretation | not formalised (narrative) |
| p. 1310 | Planner's derivatives in `θᵢ`, `uᵢ` | `dsp_foc_theta`, `dsp_foc_u` |
| p. 1311 | Printed sign of the `λ_{i+1}` term | `dsp_printed_sign` (corrections 2) |
| (30.5.17)-(30.5.19) | Rearranged conditions | `eq_30_5_17`, `eq_30_5_18`, `eq_30_5_19` |
| p. 1311 | Backward solution of the planner | `dsp_recursion`, `dsp_planner_eq_eqm` |
| (30.5.20) | Optimal tightness recursion | `eq_30_5_20` |
| p. 1311 | Equilibrium is Pareto optimal iff `φ = α` | `dsp_hosios` |

## §30.6 Concluding remarks (pp. 1312-1313)

| Source | Claim | Lean |
| --- | --- | --- |
| §30.6, fn 21 | Literature, congestion externalities, "sneaking" | not formalised (narrative) |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| Subgame-perfect equilibrium of the Hall–Milgrom alternating-offer game | beyond the text, deferred |
| Uniqueness of the OLG market equilibrium `θ` | beyond the text, deferred (not claimed by the book) |
