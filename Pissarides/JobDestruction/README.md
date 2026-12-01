# Pissarides Chapter 2: Endogenous Job Destruction, in Lean

This is the `Pissarides/JobDestruction` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 2 of Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press,
2000), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 2 is the continuous-time Mortensen–Pissarides model: idiosyncratic shocks redraw job
productivity from a distribution `G` on `[0, 1]`, jobs below a reservation productivity `R` are
destroyed, and the job creation and job destruction conditions (2.14)–(2.15) determine `(R, θ)`.
`G` is a probability measure with Mathlib integrals, and the option value
`∫_R^1 (s − R)dG(s)` is Miao's `jd_Phi` with its derivative at non-atoms. The project proves the
value, wage and reservation-productivity derivations, private efficiency and labour hoarding, the
existence (under explicit boundary conditions) and uniqueness of `(R, θ)`, the comparative statics
of §2.3 (globally for `p`, `z`, additive shifts and mismatch; by implicit differentiation along a
solution path, with satisfiable hypotheses, for the multiplicative shift, `r`, `λ` and `β`), the
global result that `R` is uniquely maximised at `β = η` with constant elasticity, the capital
model, the steady-state cross-section of employed jobs, and the reduced-form impact dynamics of
§2.5 given the book's jump-variable assertion. Narrative, diagrams and the literature notes are
listed as not formalised in the [source map](docs/source-map.md). Four printed errors (including
aggregate capital and output (2.49)–(2.50), which omit the jobs still at `x = 1`, and the
condition `x̄ ≥ rU` for `x̄ ≥ rU/p`), the false claim that (2.19) keeps the job destruction curve
upward sloping, three imprecise claims and the formalisation choices are recorded in
[corrections](docs/corrections.md), with Lean counterexamples. The project depends on
Pissarides Chapter 1 (`LaborMarket`), Miao's `SearchAndMatching` and AKMM's `ContinuousTime`.
The library contains **149 theorems**.

* **The productivity distribution** (§§2.1, 2.3): support facts, (2.29) (`eq_2_29`),
  `∫_R^1 (1 − s)dG` (`distribution_int_one_sub`), `Φ(R) ≤ (1 − R)(1 − G(R))`
  (`distribution_Phi_le`), positivity of (2.28) (`distribution_eq_2_28_pos`), monotonicity of
  the job destruction left-hand side (`distribution_D_strictMono`), and the point-mass and
  two-point examples (`distribution_dirac_facts`, `distribution_twoPoint_facts`).
* **Values, wages and the reservation rule** (§2.2): `J` affine (`values_J_affine`), (2.1)
  (`eq_2_1`), (2.6)–(2.15) (`eq_2_6`, `eq_2_8`, `eq_2_9`, `eq_2_10`, `eq_2_11`, `eq_2_12`,
  `eq_2_13`, `eq_2_14`, `eq_2_15`), private efficiency (`values_private_efficiency`,
  `values_W_lt_U`, `values_W_R_eq_U`) and a solution of the value system
  (`values_solution_exists`).
* **Job flows** (§§2.1, 2.3): the unemployment ODE (2.2) and Beveridge curve (2.3)
  (`eq_2_2_solution`, `eq_2_2_unique`, `eq_2_2_converges`, `eq_2_3`), the job creation and
  destruction rates (`flows_rates`), expected job life (`flows_job_duration`) and the Beveridge
  curve with endogenous `R` (`flows_beveridge_downward`).
* **Equilibrium** (§2.2): the slopes of Figure 2.1 (`equilibrium_JC_slope`,
  `equilibrium_JD_slope`), uniqueness and existence (`equilibrium_unique`, `equilibrium_exists`,
  `equilibrium_existsUnique`, `equilibrium_cd`), labour hoarding
  (`equilibrium_labourHoarding`), statics at given `θ` or `R` (`equilibrium_R_z`,
  `equilibrium_JC_beta`, ...), and (2.16)–(2.19) (`eq_2_17`, `eq_2_18`, `eq_2_19`,
  `equilibrium_eq_2_19_p_free`, `equilibrium_eq_2_19_slope_false`).
* **Productivity, income and mismatch** (§2.3): `statics_p`, `statics_z`, `statics_rho`, (2.20)
  (`eq_2_20`, `statics_additive`), `statics_mismatch`.
* **The multiplicative shift** (§2.3): (2.22)–(2.31) (`eq_2_21_23`, `eq_2_24_25`, `eq_2_27`,
  `eq_2_28`, `eq_2_30`, `eq_2_31`, `shifts_theta_pos`, `shifts_R_pos`, `shifts_linear`), the
  `x̄ ≥ rU/p` correction (`shifts_JD_shift`, `shifts_JD_shift_counterexample`).
* **Interest rate, shock arrival and labour's share** (§2.3): (2.32)–(2.41) (`eq_2_32_33`,
  `eq_2_34`, `eq_2_35_36`, `eq_2_37`, `eq_2_38`, `eq_2_39_40`, `eq_2_41`), the signs
  (`parameters_r_theta_neg`, `parameters_lam_theta_neg`, `parameters_lam_R_neg`,
  `parameters_beta_signs`) and the maximum at `β = η` (`parameters_beta_max`,
  `parameters_beta_max_cd`).
* **Capital** (§2.4): (2.42)–(2.48) (`eq_2_42`, ..., `eq_2_48`, `capital_existsUnique`), the
  cross-section of employed jobs (`capital_stationary_iff`) and corrected aggregates
  (`eq_2_49_corrected`, `eq_2_50_corrected`, `eq_2_49_50_printed_false`).
* **Dynamics** (§2.5): the jump of unemployment and its asymmetry (`dynamics_jump`,
  `dynamics_no_jump`, `dynamics_asymmetry`), the path of `u` under the jump assertion
  (`dynamics_u_path`, `dynamics_jump_instance`) and the impact responses of Figure 2.3
  (`dynamics_impact_p_up`, `dynamics_impact_p_down`, `dynamics_impact_mps`,
  `dynamics_impact_mps_neg`).

All names are in the namespace `Pissarides.JobDestruction`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Distribution](PISJobDestruction/Distribution.lean) | 20 | `G`, the option value, (2.29), example distributions (Pissarides §§2.1, 2.3, pp. 38, 50–52) |
| [Values](PISJobDestruction/Values.lean) | 20 | (2.1), (2.4)–(2.15): values, wages, private efficiency (Pissarides §§2.1–2.2, pp. 39–44) |
| [Flows](PISJobDestruction/Flows.lean) | 9 | (2.2)–(2.3): job flows, the unemployment ODE, the Beveridge curve (Pissarides §§2.1, 2.3, pp. 39–40, 46–47) |
| [Equilibrium](PISJobDestruction/Equilibrium.lean) | 29 | (2.14)–(2.19): existence and uniqueness of `(R, θ)`, statics at given `θ` or `R` (Pissarides §2.2, pp. 43–46) |
| [Statics](PISJobDestruction/Statics.lean) | 9 | (2.20): productivity, income, replacement rate, mismatch (Pissarides §2.3, pp. 47–50, 55–56) |
| [Shifts](PISJobDestruction/Shifts.lean) | 16 | (2.21)–(2.31): the multiplicative shift (Pissarides §2.3, pp. 50–53) |
| [Parameters](PISJobDestruction/Parameters.lean) | 19 | (2.32)–(2.41): `r`, `λ`, `β` and the maximum at `β = η` (Pissarides §2.3, pp. 53–56) |
| [Capital](PISJobDestruction/Capital.lean) | 16 | (2.42)–(2.50): capital, the cross-section, corrected aggregates (Pissarides §2.4, pp. 57–58) |
| [Dynamics](PISJobDestruction/Dynamics.lean) | 11 | Jumps, asymmetry and impact responses (Pissarides §2.5, pp. 59–63) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
