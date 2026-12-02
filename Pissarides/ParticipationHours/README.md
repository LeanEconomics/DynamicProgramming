# Pissarides Chapter 7: Labor Force Participation and Hours of Work, in Lean

This is the `Pissarides/ParticipationHours` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 7 of Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press,
2000), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 7 adds endogenous labor force participation and hours of work to the Chapter 1 model
(`z = 0`, exogenous job destruction, fixed search intensity). People with a heterogeneous value of
nonparticipation `l₀` participate iff `rU ≥ l₀`; in equilibrium `rU = β/(1 − β)·pcθ`. With leisure
proportional to household wealth, the added-worker and discouraged-worker effects follow from
`W ≥ U` and from the reservation levels rising with tightness; the participation rate of secondary
workers has derivative (7.13), whose sign the book approximates by (7.16). Hours chosen by the
worker satisfy the elasticity condition (7.20); hours set jointly with the wage by Nash bargaining
satisfy (7.30)–(7.32) and exceed them. Every derivation is re-proved; the Nash first-order
conditions in `(w, h)` are proved at a local maximum in `ℝ²`, and for fixed hours the wage condition
is shown to characterise the global maximum. Narrative and the literature notes are listed as not
formalised in the [source map](docs/source-map.md). Two printed slips (one a false claim, refuted in
Lean), the approximate status of (7.14) and (7.16), the sharp form of the added-worker condition
`r > (θq)²/λ` and the formalisation choices are recorded in [corrections](docs/corrections.md). The
project depends on Pissarides Chapter 1 `LaborMarket` (asset values, the steady state, (1.24) and
its statics) and on Miao's `SearchAndMatching` (the Nash solution `dm_nash_solution`). The library
contains **60 theorems**.

* **Labor force participation** (§7.1): (7.1)–(7.3) (`eq_7_1_3`), partial statics of `rU` and of
  the participation rate (`participation_rU_statics`, `participation_partial`), the cdf
  (`participation_cdf`), (7.4) (`eq_7_4`), (7.5) (`eq_7_5`, `participation_rate_mono`) and the
  effect of productivity with `z = 0` (`participation_p`).
* **Discouraged and added workers** (§7.2): the values with `z = 0` (`workers_values`), reservation
  levels (7.9)–(7.10) (`eq_7_9_10`), the added-worker effect (`workers_addedWorker`), the
  discouraged-worker effect at fixed and equilibrium wages (`workers_lr_strictMono`,
  `workers_discouraged`, `workers_discouraged_eqmWage`, `workers_A0`), (7.11) (`eq_7_11`,
  `workers_UW_strictMono`, `workers_UW_counter`), productivity and wealth (`workers_productivity`,
  `workers_lr_homogeneous`).
* **Secondary-worker participation** (§7.2): (7.12) (`eq_7_12`), (7.13) and (7.15) (`eq_7_13`,
  `eq_7_15`, `secondary_f_hasDerivAt`, `secondary_UW_hasDerivAt`, `secondary_signs`), (7.14) as a
  first-order and as an exact mean-value statement (`secondary_eq_7_14_firstOrder`,
  `secondary_eq_7_14_mvt`, `secondary_eq_7_14_affine`), (7.16) (`eq_7_16_exact`, `eq_7_16`) and its
  sign (`secondary_bracket`, `secondary_addedWorker_dominates`, `secondary_sign_exact`).
* **Hours chosen by the worker** (§7.3): the elasticity and its monotonicity
  (`hours_phi_strictMono`, `hours_ratio_strictMono`, `hours_elast_strictMono`,
  `hours_g_hasDerivAt`), (7.18)–(7.20) (`hours_value`, `eq_7_20`, `hours_worker_optimum`,
  `hours_worker_independent`) and an instance (`hours_example_linear`).
* **Hours set by Nash bargaining** (§7.3): (7.19), (7.22) (`eq_7_19_22`), the first-order
  conditions (7.24)–(7.25) (`hours_nash_foc`, `eq_7_24_25`, `eq_7_24_global`), (7.26)–(7.29)
  (`eq_7_26`, `eq_7_27`, `eq_7_28`, `eq_7_29`, `nash_jobCreation`), (7.30)–(7.31) (`eq_7_30`,
  `eq_7_31`), the hours comparison (`nash_hours_exceed`, `nash_hours_eq_iff`) and (7.32) with its
  statics (`eq_7_32`, `nash_eq_7_32_unique`, `nash_eq_7_32_statics`, `nash_example_linear`).

All names are in the namespace `Pissarides.ParticipationHours`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Participation](PISParticipationHours/Participation.lean) | 8 | (7.1)–(7.5): participation and its statics (Pissarides §7.1, pp. 167–170) |
| [Workers](PISParticipationHours/Workers.lean) | 12 | (7.6)–(7.11): reservation levels, added- and discouraged-worker effects (Pissarides §7.2, pp. 170–175) |
| [Secondary](PISParticipationHours/Secondary.lean) | 14 | (7.12)–(7.16): participation of secondary workers and its derivative (Pissarides §7.2, pp. 172–174) |
| [WorkerHours](PISParticipationHours/WorkerHours.lean) | 9 | (7.17)–(7.20): hours chosen by the worker (Pissarides §7.3, pp. 175–176, 178) |
| [NashHours](PISParticipationHours/NashHours.lean) | 17 | (7.21)–(7.32): Nash-bargained wages and hours (Pissarides §7.3, pp. 176–179) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
