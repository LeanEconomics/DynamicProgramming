# Source map: Pissarides Chapter 1

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 1, The Labor Market, printed pp. 3–36. Lean names are relative to
`Pissarides.LaborMarket`. Departures from the book are in [corrections](corrections.md).

Reused from dependencies. Miao `SearchAndMatching` (`Miao.SearchAndMatching`): the matching
function `DMMatchingFn`, `dm_q` (the book's `q(θ)`), `dm_xi` (the book's `η(θ)`), `eq_18_1`,
`dm_q_pos`, `dm_q_strictAntiOn`, `dm_jobFinding`, `dm_jobFinding_strictMonoOn`,
`dm_q_continuousOn`, `dm_q_hasDerivAt`, `dm_q_elasticity`, `dm_xi_mem`,
`dm_jobFinding_hasDerivAt`, `dm_beveridge_anti`, `dm_beveridge_convex`, `dm_cdMatching`, `dm_cd_q`,
`dm_cd_xi`, `dm_cd_hasDerivAt`, and the Nash lemma `jd_nash_iff`. AKMM `ContinuousTime`
(`AKMM.ContinuousTime`): `unemployment_solution`, `unemployment_unique`, `unemployment_converges`
(the unemployment ODE), `poisson_expected_duration`; through it Sargent–Stachurski's
`SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt`. Considered, not needed (dropped): AKMM `FrictionalLaborMarkets`
and Ljungqvist–Sargent `SearchMatchingLotteries` (their matching and Nash results duplicate the
Miao ones used here).

## Chapter introduction (p. 3)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 3 | Purpose of the chapter; links to Chapters 2 and 3 | narrative |

## §1.1 Trade in the labor market (pp. 3–10) — `Matching`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 3–6 | The matching function as a modelling device; heterogeneity, frictions; empirical support; full specialisation in trade or production | narrative |
| p. 6 | Rational expectations; a unique unemployment rate equating the flows | `eq_1_5` (see also `eq_1_21_23`) |
| (1.1), p. 6 | `mL = m(uL, vL)`, increasing, concave, homogeneous of degree 1 | `Miao.SearchAndMatching.DMMatchingFn` (imported) |
| (1.2), pp. 6–7 | `m(uL, vL)/vL = q(θ) = m(u/v, 1)`, `θ = v/u` | `eq_1_2` |
| p. 7 | Mean vacancy duration `1/q(θ)` | `matching_durations` |
| p. 7 | `q′(θ) ≤ 0`; elasticity of `q` in `[−1, 0]`, absolute value `η(θ)` | `matching_rates_monotone`, `matching_elasticity` |
| p. 7 | Job-finding rate `m/uL = θq(θ)` with elasticity `1 − η(θ) ≥ 0` | `eq_1_2`, `matching_elasticity` |
| p. 7 | Mean unemployment duration `1/θq(θ)` | `matching_durations` |
| p. 7 | Workers find jobs more easily and firms workers less easily when `θ` is higher | `matching_rates_monotone` |
| pp. 7–8 | Stochastic rationing; congestion externalities | narrative |
| pp. 8–9 | Idiosyncratic shocks at rate `λ`; job destruction = separation | modelling assumptions (the parameter `λ`) |
| (1.3), p. 9 | `u̇ = λ(1 − u) − θq(θ)u` (constant `θ`): solution, uniqueness, convergence | `eq_1_3_solution`, `eq_1_3_unique`, `eq_1_3_converges` |
| (1.4), p. 9 | Steady state `λ(1 − u) = θq(θ)u` | `eq_1_5`, `matching_flow_eq_m` |
| (1.5), p. 9 | `u = λ/(λ + θq(θ))`, unique for given `λ`, `θ` | `eq_1_5` |
| p. 9 | Beveridge curve downward sloping and convex in `(θ, u)` space | `matching_beveridge_theta` |
| p. 9 | ... and in `(u, v)` space | `matching_beveridge_vu` |
| pp. 9–10 | Job creation rate `m/(1 − u)` = job destruction rate `λ` is (1.4) | `matching_jobFlows` |
| p. 6 (and p. 35) | Cobb–Douglas matching: `q = μθ^{−α}`, constant `η`, `q(0⁺) = ∞` | `matching_cd` |

## §1.2 Job creation (pp. 10–12) — `Values`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 10–11 | Small firms, hiring cost `pc` proportional to productivity; free entry | modelling assumptions |
| (1.6), p. 11 | `rV = −pc + q(θ)(J − V)` (stationary) | `eq_1_6` |
| (1.7), p. 11 | `V = 0` gives `J = pc/q(θ)` | `eq_1_7` |
| (1.8), p. 12 | `rJ = p − w − λJ`; `J` is the present value of `p − w` | `eq_1_8`, `values_J_presentValue` |
| (1.9), p. 12 | `p − w − (r + λ)pc/q(θ) = 0` | `eq_1_9` |
| p. 12 | (1.9) is a downward-sloping curve in `(θ, w)` space | `values_jobCreation_anti` |
| p. 12 | With `c = 0`, (1.9) is the marginal productivity condition | immediate from `eq_1_9` (`w = p`); not stated separately |
| p. 12 | The Beveridge curve and job creation condition, "(1.6) and (1.9)" | cross-reference slip, see corrections 1 |
| p. 12 | Four unknowns, two quantities in terms of two prices | narrative |

## §1.3 Workers (pp. 13–15) — `Values`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 13 | `z`: benefits, secondary-sector income, home production | narrative |
| (1.10), p. 13 | `rU = z + θq(θ)(W − U)` | hypothesis of `eq_1_12_13` |
| p. 14 | "capital gain ... `q(θ)(W − U)`" | typo for `θq(θ)(W − U)`, see corrections 2 |
| p. 14 | `rU` as reservation wage and permanent income | narrative |
| (1.11), p. 14 | `rW = w + λ(U − W)` | hypothesis of `eq_1_12_13` |
| p. 14 | `W ≥ U` iff `w ≥ z` | `values_W_ge_U_iff` |
| p. 14 | `p ≥ z` is sufficient for `w ≥ z` | `wages_w_ge_z` |
| (1.12)–(1.13), p. 14 | `rU`, `rW` in closed form | `eq_1_12_13` |
| p. 14 | With discounting, employed have higher permanent income | `values_rW_gt_rU` |
| pp. 14–15 | Without discounting, permanent incomes coincide | `values_no_discounting` |

## §1.4 Wage determination (pp. 15–18) — `Wages`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 15 | Rents from a match; Nash sharing; continual renegotiation | modelling assumptions |
| (1.14)–(1.15), pp. 15–16 | `Jᵢ = (p − wᵢ)/(r + λ)`, `Wᵢ − U = (wᵢ − rU)/(r + λ)` | `eq_1_14_15` |
| (1.16)–(1.17), p. 16 | Nash maximiser iff sharing rule `Wᵢ − U = β(Jᵢ + Wᵢ − V − U)` | `eq_1_16_17` |
| p. 16 | `β = 1/2` in symmetric situations | narrative |
| (1.18), p. 16 | `wᵢ = rU + β(p − rU)` | `eq_1_18` |
| (1.19), p. 17 | `rU = z + β/(1 − β) pcθ` | `eq_1_19` |
| (1.20), p. 17 | `w = (1 − β)z + βp(1 + cθ)` | `eq_1_20`, `wages_steadyState_system` |
| p. 17 | `pcθ` is the average hiring cost per unemployed worker (`pcθ = pcv/u`) | definitional identity; not stated |
| p. 17 | Wage curve upward sloping in `(θ, w)`; downward in `u` for given `v` | `wages_wageCurve_mono`, `wages_wageCurve_u` |
| pp. 17–18 | Positive `J` in equilibrium requires `p > z` and `β < 1` | `wages_surplus_requires` |
| p. 18 | Worker's surplus positive if `β > 0`; `β = 0` feasible; total surplus | `wages_worker_surplus` |

## §1.5 Steady-state equilibrium (pp. 18–23) — `Equilibrium`, `Statics`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 18 | Equilibrium is a triple `(u, θ, w)` satisfying (1.21)–(1.23) | `eq_1_21_23` |
| (1.21)–(1.23), p. 18 | the three equations | `eq_1_21_23`, `equilibrium_cd` |
| p. 18 | Recursive solution: (1.22)–(1.23) give `(θ, w)`, then (1.21) gives `u` | `eq_1_24`, `eq_1_21_23` |
| p. 18 | "We will assume that `p` is sufficiently high to ensure the existence" | `equilibrium_theta_exists` (corrections 7) |
| p. 19 | (1.22) slopes down, (1.23) slopes up, unique intersection (Figure 1.1) | `values_jobCreation_anti`, `wages_wageCurve_mono`, `equilibrium_gap_strictAnti`, `equilibrium_theta_unique` |
| (1.24), p. 19 | Substituting (1.23) into (1.22) | `eq_1_24`, `equilibrium_gap_eq` |
| p. 19 | Equilibrium `θ` independent of `u` | (1.24) does not involve `u` (`equilibrium_gap`) |
| pp. 19–20 | Job creation line meets the Beveridge curve once (Figure 1.2) | `equilibrium_fig_1_2` |
| p. 20 | Higher `p` raises `θ`, `w`, `v`, lowers `u` | `statics_p` (needs `z > 0`, corrections 4) |
| pp. 20–21 | The effect works through fixed `z` | `statics_p_z0` |
| (1.25), p. 21 | `z = ρw` gives `w = β(1 + cθ)p/(1 − (1 − β)ρ)` | `eq_1_25` |
| (1.26), p. 21 | the job creation condition under (1.25) | `eq_1_26` |
| p. 21 | `θ` and `u` independent of productivity under (1.25) | `statics_rho_neutral` |
| p. 21 | Higher `z` (or `ρ`) raises `w`, lowers `θ`, `v`, raises `u` | `statics_z`, `statics_rho` |
| p. 21 | Higher `β`: similar effects | `statics_beta` |
| p. 22 | Higher `r`: lower `θ` and `w`, higher `u`, lower `v` | `statics_r` |
| p. 22 | Higher `λ`: lower `θ` and `w`, Beveridge curve out, higher `u` | `statics_lam` |
| p. 22 | Higher `λ`: uncertain effect on vacancies | `statics_lam_v_up`, `statics_lam_v_down` (with `statics_cd_half`) |
| pp. 22–23 | Fall in matching efficiency: Beveridge curve out, lower `θ` and `w`, more `u` | `statics_mismatch` |
| p. 23 | "no apparent change in vacancies" | both signs possible: `statics_mismatch_v_up`, `statics_mismatch_v_down` (corrections 5) |
| pp. 22–23 | Mismatch, sectoral shifts, structural unemployment; empirical stability of matching | narrative / empirical |
| pp. 20–22 | Comparison principle for a decreasing equilibrium function; `v = θu` increasing in `θ`; `u` decreasing in `θ` | `statics_lt_of_neg`, `statics_lt_of_pos`, `statics_v_mono`, `statics_u_anti` |

## §1.6 Capital (pp. 23–26) — `Capital`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 23–24 | Perfect second-hand market; `f(k) = F(K/pN, 1)`, `f′ > 0`, `f″ < 0` | modelling assumptions (concave `f`, decreasing `f′`) |
| (1.27), p. 24 | `r(J + pk) = pf(k) − δpk − w − λJ` | `eq_1_27` |
| (1.28), p. 25 | Maximising `J` in `k` iff `f′(k) = r + δ` | `eq_1_28` |
| p. 25 | (1.27) is (1.8) with `p ↦ p[f(k) − (r + δ)k]`; equals `f − kf′` under (1.28) | `eq_1_27`, `capital_mpl` |
| p. 25 | Wage bargain unaffected by capital | `eq_1_31` |
| (1.29), p. 25 | `f′(k) = r + δ` determines `k` | `eq_1_29` |
| (1.30)–(1.31), p. 25 | job creation and wage equations with capital | `eq_1_31` |
| (1.32), p. 25 | Beveridge curve | `eq_1_29_32` |
| p. 25 | The system (1.29)–(1.32) is recursive | `eq_1_29_32` |
| p. 25 | Parametric effects not altered by capital | `capital_statics_p` (productivity; the other parameters by the same substitution, not restated) |
| pp. 25–26 | Aggregate capital `L(1 − u)pk`, output `L(1 − u)pf(k)` | `capital_aggregates` |
| p. 26 | Infinitely elastic capital supply at the given `r` | narrative (Chapter 3) |

## §1.7 Out-of-steady-state dynamics (pp. 26–33) — `Dynamics`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 26–27 | `θ` and `w` jump variables; `u` predetermined; saddle path expected | modelling assumptions; formalised by `eq_1_35_36_unique`, `dynamics_saddle_path` |
| (1.33), p. 27 | `rV = −pc + V̇ + q(θ)(J − V)` | hypothesis of `eq_1_35` |
| (1.34), p. 28 | `rJ = p − w + J̇ − λJ` | `eq_1_36` |
| (1.35), p. 28 | `V = V̇ = 0` gives `J = pc/q(θ)` | `eq_1_35` |
| (1.36), p. 28 | `J̇ = (r + λ)J − (p − w)` | `eq_1_36` |
| (1.37)–(1.38), p. 28 | worker arbitrage equations | hypotheses of `eq_1_20_dynamic` |
| p. 28 | All asset-value equations are unstable | `dynamics_J_unstable` |
| p. 28 | (1.17) in rates of change gives (1.20) out of the steady state | `eq_1_20_dynamic` |
| pp. 28–29 | `J` increasing in `θ`; only rational-expectations solution `J̇ = θ̇ = 0` | `dynamics_instability`, `eq_1_35_36_unique`, `eq_1_35_36_steady` |
| p. 29 | Substitution gives an unstable equation in `θ` alone | `dynamics_thetaDot`, `dynamics_thetaDot_sign` |
| (1.39), p. 29 | Sign pattern `(−, −; 0, +)` of the linearisation | `eq_1_39`, `dynamics_hasDerivAt_mul_of_zero`, `dynamics_cd_derivative` |
| p. 29 | Negative determinant: saddle point | `dynamics_saddle_det` |
| pp. 29–30 | Vacancies as an asset; the instability intuition | narrative |
| p. 30 | Number of stable roots = number of predetermined variables; unique convergent path | `dynamics_saddle_det`, `dynamics_saddle_path` |
| p. 30 | Saddle path is the `θ`-stationary; `u` falls to equilibrium with `θ` constant (Figure 1.3) | `dynamics_saddle_path`, `dynamics_saddle_path_exists` |
| p. 31 | `u` and `v` move in the same direction along the saddle path (Figure 1.4); overshooting | `dynamics_vacancies`, `dynamics_loop` |
| p. 31 | `v/u` constant under pairwise matching only if `θ = 1` | `dynamics_ratio` |
| p. 32 | Rise in `p`: `θ`, `w` jump; `A → B → C`; fall: `C → D → A`; anticlockwise loops (Figure 1.5) | `dynamics_loop`, `dynamics_vacancies` |
| pp. 32–33 | Loops "broadly consistent with the stylized observation" | empirical, not formalised |

## §1.8 Notes on the literature (pp. 33–36)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 33–36 | History of search theory, matching functions, Beveridge curves, estimates | literature notes, not formalised |

## Figures

| Source | Claim | Lean |
| --- | --- | --- |
| Figure 1.1, p. 19 | Wage curve and job creation curve | `values_jobCreation_anti`, `wages_wageCurve_mono`, `equilibrium_theta_unique` |
| Figure 1.2, p. 20 | Beveridge curve and job creation line | `matching_beveridge_vu`, `equilibrium_fig_1_2` |
| Figure 1.3, p. 30 | Saddle path in `(u, θ)` space | `dynamics_saddle_path` |
| Figure 1.4, p. 31 | Saddle path in `(u, v)` space | `dynamics_vacancies` |
| Figure 1.5, p. 32 | Adjustment to productivity changes | `dynamics_loop` |

## Beyond the text, deferred

| Source | Claim | Lean |
| --- | --- | --- |
| §1.7 | Anticipated future changes in parameters (the initial point off the saddle path) | the book does not analyse it; deferred |
| §1.7 | A stochastic model of fluctuations | the book does not pursue it; deferred |
