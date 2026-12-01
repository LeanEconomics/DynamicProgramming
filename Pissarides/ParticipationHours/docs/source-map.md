# Source map: Pissarides Chapter 7

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 7, Labor Force Participation and Hours of Work, printed pp. 167–180. Lean names are
relative to `Pissarides.ParticipationHours`. Departures from the book are in
[corrections](corrections.md).

Reused from dependencies. Pissarides Chapter 1 `LaborMarket` (`Pissarides.LaborMarket`):
`eq_1_12_13` (worker values), `values_W_ge_U_iff` (`W ≥ U` iff `w ≥ z`), `eq_1_7` (free entry),
`eq_1_24` and `equilibrium_gap` (the equilibrium condition for `θ`), `statics_p_z0` (with `z = 0`
tightness does not depend on `p`), `matching_ssUnemp` (the steady-state unemployment rate (1.21)).
Miao `SearchAndMatching` (`Miao.SearchAndMatching`): `dm_nash_solution` (the Nash solution of a
one-dimensional bargain). Not needed: Miao `eq_18_11`, `eq_18_14`, `dm_worker_surplus` (discrete-time
analogues; the continuous-time worker surplus is Chapter 1's `eq_1_12_13`).

Standing notation: `f = θq(θ)` is the job-finding rate, `u = λ/(λ + f)`, `η` the elasticity of
`q` (`θq′(θ) = −ηq(θ)`), `H` the cdf of the value of nonparticipation, `φ` the utility of leisure
with derivative `dφ`.

## Chapter introduction (p. 167)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 167 | Participation irrelevant for steady-state unemployment under constant returns; outline | narrative (see §7.1 rows) |
| p. 167 | Workers choose too few hours; corrected by bargaining over hours | `nash_hours_exceed` |

## §7.1 Labor force participation (pp. 167–170) — `Participation`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 167–168 | Leisure from nonparticipation exceeds leisure in search; indivisibilities | narrative |
| p. 168 | `l₀` drawn from a cdf `H` | `participation_cdf` |
| (7.1), p. 168 | `U = θqw/(r(r + λ + θq))` (z = 0) | `eq_7_1_3` |
| (7.2), p. 168 | `U₀ = l₀/r` | hypothesis `r U₀ = l₀` of `eq_7_1_3` |
| (7.3), p. 168 | Participate iff `rU = θqw/(r + λ + θq) ≥ l₀` | `eq_7_1_3`, `participation_rU` |
| pp. 168–169 | `rU` as the reservation wage; rents from participating | narrative |
| p. 169 | Fraction participating `H(rU)`; more participate when `w`, `θ` higher, `r`, `λ` lower | `participation_rU_statics`, `participation_partial` (weakly; strictly for strictly increasing `H`) |
| p. 169 | Dependence on `θ` is the discouraged-worker effect | `participation_partial` |
| p. 169 | Size of the labor force does not influence equilibrium | structural (Chapter 1's (1.21)–(1.24) do not involve `L`) |
| (7.4), p. 169 | Equilibrium participation condition `β/(1 − β)·pcθ ≥ l₀` | `eq_7_4` |
| p. 169 | Equilibrium properties same as partial "because of (1.24)" | imprecise, not formalised as such; the sign facts are `participation_rate_mono`, `participation_p` |
| (7.5), p. 170 | `L = P·H(β/(1 − β)·pcθ)` | `eq_7_5` |
| p. 170 | Participation rate depends on `β`, `θ`, `c` | `participation_rate_mono` |
| p. 170 | Productivity raises participation even when `θ` is independent of it | `participation_p` |

## §7.2 Discouraged and added workers (pp. 170–175) — `Workers`, `Secondary`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 170 | Leisure proportional to wealth; growth argument | narrative |
| (7.6)–(7.8), pp. 170–171 | `l₀ = l·r·A`, `l·r·(A + W)`, `l·r·(A + U)` | hypotheses of `eq_7_9_10` |
| p. 171 | `U`, `W` with `z = 0` | `workers_values`, `workers_U`, `workers_W` |
| p. 171 | Reservation level `U/A`; participate iff `l ≤ l_r` | `eq_7_9_10` |
| (7.9), p. 171 | `l_r = U/(A + W)` | `eq_7_9_10` |
| (7.10), p. 171 | `l_r = U/(A + U)` | `eq_7_9_10` |
| p. 171 | Growth of `U` vs `A` changes participation | narrative |
| pp. 171–172 | Added-worker effect: `W ≥ U` ⇒ `U/(A + W) ≤ U/(A + U)` | `workers_addedWorker` |
| p. 172 | Discouraged-worker effect: `U/A`, `U/(A + W)`, `U/(A + U)` lower when `θ` lower, at fixed and equilibrium wages | `workers_lr_strictMono`, `workers_discouraged`, `workers_discouraged_eqmWage` (`A > 0`; corrections 3, `workers_A0`) |
| p. 172 | Recursive solution: `θ` from (1.24), then `u`, then participation | narrative (Chapter 1 `eq_1_21_23`) |
| p. 172 | Temporary vs permanent changes | narrative |
| p. 173 | `A = 0`: `l_r = 1` for unemployed primary member | `workers_A0` |
| (7.11), p. 173 | `U/W = θq/(r + θq) < 1` | `eq_7_11` |
| p. 173 | Fraction participating `H(U/W)`; "`H(1)` and `H(U/E)`" | `eq_7_12`; slip, corrections 1 |
| p. 173 | "`U/W` rises as `θ` falls" | false, corrections 2: `workers_UW_strictMono`, `workers_UW_counter` |
| (7.12), p. 173 | `P₀ = uH(1) + (1 − u)H(U/W)` | `secondary_P0`, `eq_7_12` |
| (7.13), p. 173 | `∂P₀/∂θ` | `eq_7_13`, `secondary_UW_hasDerivAt`, `secondary_f_hasDerivAt` |
| p. 173 | Added-worker term negative, discouraged-worker term positive | `secondary_signs` |
| (7.14), p. 173 | `H(1) − H(U/W) = H′(U/W)(1 − U/W)` (an approximation) | `secondary_eq_7_14_firstOrder`, `secondary_eq_7_14_mvt`, `secondary_eq_7_14_affine`; corrections 4 |
| (7.15), p. 174 | `∂u/∂θ = −λq(1 − η)/(λ + θq)² = −(1 − u)λ(1 − η)/(θ(λ + θq))` | `eq_7_15` |
| (7.16), p. 174 | `∂P₀/∂θ = (1 − u)H′·r(1 − η)/(θ(r + θq))·[−λ/(λ + θq) + θq/(r + θq)]` | `eq_7_16` (under exact (7.14)), `eq_7_16_exact` (mean-value form) |
| p. 174 | Bracket either sign; first term is `u`; second is `1 − u` for `r = λ` | `secondary_bracket` |
| p. 174 | Implausibly high `r` needed for the second term to fall to `u`; `r` much higher than `λ` for the added-worker effect to dominate | `secondary_bracket`, `secondary_addedWorker_dominates`, `secondary_sign_exact`; corrections 5 |
| p. 174 | `λ` about 0.20–0.25 on annual data; empirical dominance of discouragement | empirical remark, not formalised |
| p. 174 | Procyclical participation | interpretation, not formalised |
| p. 174 | Higher `p` raises `U`, `W` proportionally and raises `l_r` for all households | `workers_productivity` |
| pp. 174–175 | Wealth eventually catches up; participation returns asymptotically | `workers_lr_homogeneous` (degree-zero homogeneity); the dynamics of savings are not modelled in the text |

## §7.3 Hours of work (pp. 175–179) — `WorkerHours`, `NashHours`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 175 | No intertemporal substitution; current vs permanent income | narrative |
| (7.17), p. 175 | Utility `whφ(1 − h)`, `φ′ > 0`, `φ″ ≤ 0`, `0 ≤ h ≤ 1` | hypotheses on `φ`, `dφ`; `hours_phi_strictMono`, `hours_g_hasDerivAt`; instance `hours_example_linear` |
| (7.18), p. 176 | `rU = θq(W − U)` | hypothesis of `eq_7_28` |
| (7.19), p. 176 | `rW = whφ(1 − h) + λ(U − W)` | `hours_value`, `eq_7_19_22` |
| p. 176 | Bargained hours efficient; worker-chosen hours too few | `nash_hours_exceed` |
| (7.20), p. 176 | Worker's hours: `φ′(1 − h)h/φ(1 − h) = 1` | `eq_7_20` (necessity), `hours_worker_optimum` (sufficiency, uniqueness) |
| p. 176 | Wages and tightness do not affect worker-chosen hours | `hours_worker_independent` |
| (7.21), p. 176 | `rV = −pc + q(J − V)` | hypothesis of `eq_7_26`, `eq_7_27` |
| (7.22), p. 176 | `rJ = hp − hw − λJ` | `eq_7_19_22`, hypothesis of `eq_7_27` |
| (7.23), p. 176 | Nash product `(W − U)^β (J − V)^{1−β}` | objective of `eq_7_24_25`, `eq_7_24_global` |
| (7.24), p. 177 | Wage first-order condition | `eq_7_24_25`, `eq_7_24_global`, `hours_nash_foc` |
| (7.25), p. 177 | Hours first-order condition | `eq_7_24_25` |
| p. 177 | Equilibrium: wages and hours equal across jobs, `V = 0` | modelling assumptions (single `w`, `h` in `eq_7_26`–`eq_7_32`) |
| (7.26), p. 177 | `J = pc/q(θ)` | `eq_7_26` |
| (7.27), p. 177 | `h(p − w) − (r + λ)pc/q = 0` | `eq_7_27` |
| (7.28), p. 177 | `W − U = whφ(1 − h)/(r + λ + θq)` | `eq_7_28` |
| (7.29), p. 177 | `w = βp(1 + cθ/h)` | `eq_7_29` |
| p. 177 | Same form as (1.23) with hiring cost `c/h` and `z = 0` | `nash_jobCreation` |
| (7.30), p. 177 | `φ′(1 − h)h/φ(1 − h) = p/w` | `eq_7_30` |
| p. 178 | Marginal product exceeds the wage, by (7.27) | `eq_7_31` |
| (7.31), p. 178 | `φ′(1 − h)h/φ(1 − h) > 1` | `eq_7_31` |
| p. 178 | Elasticity increases in `h` by concavity | `hours_ratio_strictMono`, `hours_elast_strictMono` |
| p. 178 | Bargained hours exceed worker-chosen hours | `nash_hours_exceed` |
| p. 178 | Same result only when `w = p` | `nash_hours_eq_iff` |
| p. 178 | Costly exchange, not search externalities, explains the gap | interpretation, not formalised |
| (7.32), p. 178 | `φ′(1 − h)h/φ(1 − h) = 1/(β(1 + cθ/h))` | `eq_7_32`, `nash_eq_7_32_unique`, `nash_example_linear` |
| p. 178 | Higher `θ` or `β` reduce hours | `nash_eq_7_32_statics` |
| p. 178 | Inverse tightness–hours relation need not hold over the cycle | remark, not formalised |
| p. 179 | (1.21), (1.24) and the wage equation unchanged in hourly units | `nash_jobCreation` |
| p. 179 | Worker-chosen hours depend only on utility | `hours_worker_independent` |
| p. 179 | Any parameter raising tightness reduces bargained hours | `nash_eq_7_32_statics` |

## §7.4 Notes on the literature (pp. 179–180)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 179–180 | McKenna, Bowden, Blanchard–Diamond, Cain, Lundberg, Lucas–Rapping, McDonald–Solow, ... | literature notes, not formalised |

## Beyond the text, deferred

| Source | Claim | Lean |
| --- | --- | --- |
| §7.3 | Existence of a solution of (7.20) and of (7.32) for general `φ` | the book does not claim it; uniqueness is proved, existence for `φ(x) = x` (`hours_example_linear`, `nash_example_linear`); deferred |
| §7.3 | Joint second-order (global) optimality of the Nash bargain in `(w, h)` | the book uses first-order conditions only; deferred (corrections 6) |
| pp. 174–175 | Dynamics of savings and the asymptotic return of participation | the book does not model savings; deferred |
