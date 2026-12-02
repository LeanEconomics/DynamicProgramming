# Pissarides Chapter 1: The Labor Market, in Lean

This is the `Pissarides/LaborMarket` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 1 of Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press,
2000), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 1 sets out the canonical continuous-time matching model: a constant-returns matching
function, the unemployment equation and the Beveridge curve, the asset values of vacancies, jobs and
workers, Nash wages, the steady state `(u, θ, w)` and its comparative statics, capital with a
perfect second-hand market, and the saddle-path dynamics of tightness and unemployment. Steady-state
asset equations are solved as algebra; the unemployment and job-value equations are genuine ODEs
(`HasDerivAt` on `t ≥ 0`). The text's claims are proved, including existence and uniqueness of the
equilibrium, every comparative-statics sign, both signs of the ambiguous vacancy effects (with
Cobb–Douglas examples), and the claim that the only bounded path of tightness is the steady state.
Narrative, empirical remarks and the literature notes are listed as not formalised in the
[source map](docs/source-map.md). Two printed slips, an argument-order slip, three imprecise claims
and the formalisation choices are recorded in [corrections](docs/corrections.md). The project
depends on Miao's `SearchAndMatching` (the matching function and Nash lemmas) and AKMM's
`ContinuousTime` (the unemployment ODE and Poisson durations). The library contains
**88 theorems**.

* **Trade in the labor market** (§1.1): the rates (1.2) (`eq_1_2`), monotonicity and elasticities
  (`matching_rates_monotone`, `matching_elasticity`), mean durations (`matching_durations`), the
  unemployment ODE (1.3) (`eq_1_3_solution`, `eq_1_3_unique`, `eq_1_3_converges`), the steady state
  (1.4)–(1.5) (`eq_1_5`), the Beveridge curve in `(θ, u)` and `(u, v)` space
  (`matching_beveridge_theta`, `matching_beveridge_vu`), job flows (`matching_jobFlows`) and
  Cobb–Douglas matching (`matching_cd`).
* **Job creation and workers** (§§1.2–1.3): (1.6)–(1.9) (`eq_1_6`, `eq_1_7`, `eq_1_8`,
  `values_J_presentValue`, `eq_1_9`, `values_jobCreation_anti`), (1.12)–(1.13) (`eq_1_12_13`),
  `W ≥ U` iff `w ≥ z` (`values_W_ge_U_iff`), permanent incomes with and without discounting
  (`values_rW_gt_rU`, `values_no_discounting`).
* **Wage determination** (§1.4): (1.14)–(1.15) (`eq_1_14_15`), the Nash solution (1.16)–(1.17)
  (`eq_1_16_17`), (1.18)–(1.20) (`eq_1_18`, `eq_1_19`, `eq_1_20`, `wages_steadyState_system`), the
  wage curve (`wages_wageCurve_mono`, `wages_wageCurve_u`) and the surplus conditions
  (`wages_w_ge_z`, `wages_surplus_requires`, `wages_worker_surplus`).
* **Steady-state equilibrium** (§1.5): (1.24) (`eq_1_24`), uniqueness and existence of `θ`
  (`equilibrium_theta_unique`, `equilibrium_theta_exists`), the triple (1.21)–(1.23)
  (`eq_1_21_23`, `equilibrium_cd`), Figure 1.2 (`equilibrium_fig_1_2`); comparative statics in
  `p`, `z`, `β`, `r`, `λ` and matching efficiency (`statics_p`, `statics_p_z0`, `statics_z`,
  `statics_beta`, `statics_r`, `statics_lam`, `statics_mismatch`), the ambiguous vacancy effects
  (`statics_lam_v_up`, `statics_lam_v_down`, `statics_mismatch_v_up`, `statics_mismatch_v_down`)
  and replacement-rate benefits (1.25)–(1.26) (`eq_1_25`, `eq_1_26`, `statics_rho_neutral`,
  `statics_rho`).
* **Capital** (§1.6): (1.27)–(1.29) (`eq_1_27`, `eq_1_28`, `capital_mpl`, `eq_1_29`),
  (1.30)–(1.31) (`eq_1_31`), the recursive system (`eq_1_29_32`), unchanged statics
  (`capital_statics_p`) and aggregates (`capital_aggregates`).
* **Out-of-steady-state dynamics** (§1.7): (1.33)–(1.38) (`eq_1_35`, `eq_1_36`,
  `eq_1_20_dynamic`, `dynamics_J_unstable`), the `θ`-equation (`dynamics_thetaDot`,
  `dynamics_thetaDot_sign`), instability and the jump to the steady state
  (`dynamics_instability`, `eq_1_35_36_unique`, `eq_1_35_36_steady`), the sign pattern (1.39)
  (`eq_1_39`, `dynamics_cd_derivative`, `dynamics_saddle_det`), the saddle path
  (`dynamics_saddle_path`, `dynamics_saddle_path_exists`), vacancies (`dynamics_vacancies`,
  `dynamics_ratio`) and the anticlockwise loop (`dynamics_loop`).

All names are in the namespace `Pissarides.LaborMarket`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Matching](PISLaborMarket/Matching.lean) | 13 | (1.1)–(1.5): matching, durations, the unemployment ODE, the Beveridge curve (Pissarides §1.1, pp. 3–10) |
| [Values](PISLaborMarket/Values.lean) | 10 | (1.6)–(1.13): vacancy, job and worker values (Pissarides §§1.2–1.3, pp. 10–15) |
| [Wages](PISLaborMarket/Wages.lean) | 11 | (1.14)–(1.20): Nash bargaining and the wage curve (Pissarides §1.4, pp. 15–18) |
| [Equilibrium](PISLaborMarket/Equilibrium.lean) | 8 | (1.21)–(1.24): existence and uniqueness of the steady state (Pissarides §1.5, pp. 18–20) |
| [Statics](PISLaborMarket/Statics.lean) | 20 | Comparative statics, mismatch, (1.25)–(1.26) (Pissarides §1.5, pp. 20–23) |
| [Capital](PISLaborMarket/Capital.lean) | 8 | (1.27)–(1.32): capital and the recursive system (Pissarides §1.6, pp. 23–26) |
| [Dynamics](PISLaborMarket/Dynamics.lean) | 18 | (1.33)–(1.39): instability, the saddle path, the loops (Pissarides §1.7, pp. 26–33) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
