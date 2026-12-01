# Pissarides Chapter 9: The Role of Policy, in Lean

This is the `Pissarides/Policy` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 9 of Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press,
2000), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 9 adds five instruments to the steady-state matching models of Chapters 1, 2, 5 and 6:
- a linear wage tax `T(w) = tw − (1 − t)τ`;
- an employment subsidy `a`;
- a hiring subsidy `pH` and a firing tax `pF`;
- unemployment benefits `b = ρ[w − T(w)]`.

Everything is steady state, and asset-value equations are solved as algebra. The project
proves the following:
* the two-tier (outside/inside) Nash wages, obtained by maximising the Nash products;
* labour's share `β(1 − t)/(1 − βt)`;
* the policy versions of the job creation and job destruction conditions, with the option value
  `∫_R^1 (s − R)dG(s)` as Miao's `jd_Phi`;
* global comparative statics for every instrument, comparing two equilibria directly;
* search intensity and job acceptance with policy;
* compensating packages that leave `(R, θ, u)` unchanged;
* Hosios-correcting packages that decentralise Chapter 8's planner;
* the §9.9 design that raises job destruction without changing tightness.

Narrative, figures and the literature notes are listed as not formalised in the
[source map](docs/source-map.md), as is the §9.9 welfare claim. The
[corrections](docs/corrections.md) record the following, with Lean proofs of the corrected
statements and counterexamples:
* the misprints `pT` (for `pF`), (9.57)–(9.58) without the factor `p`, and the levels in (9.65);
* the claim that firing taxes always lower job creation, true only when `λG(R) > 0`;
* the claim of positive revenue "for any `b`", which needs `b < (wᵉ − z)(1 − u)`;
* the two different benefits behind (9.14)–(9.15);
* the hypotheses needed for the signs of `ρ` and `t`.

The project depends on Pissarides Chapters 1, 2, 5, 6 and 8 (`LaborMarket`, `JobDestruction`,
`SearchIntensity`, `StochasticMatchings`, `Efficiency`) and Miao's `SearchAndMatching`. The
library contains **121 theorems**.

* **Instruments** (§9.1): the tax (9.1) and net wage (`instruments_T`, `eq_9_1`), progressivity
  (`instruments_progressive`, `instruments_regressive`, `instruments_proportional`), benefits
  (`eq_9_2`, `eq_9_3`, `eq_9_21`, `eq_9_22`).
* **Wages** (§9.2): values and derivatives (`wages_W_value`, `wages_J_value`, `wages_partials`),
  the Nash problems (9.10)–(9.13) (`wages_nash`, `eq_9_12_13`, `wages_foc_iff`), labour's share
  (`wages_share`, `wages_share_lt`), (9.14)–(9.15) (`wages_rU`, `eq_9_14`, `eq_9_15`), the two
  tiers (`wages_two_tier`, `wages_common_benefit`), and partial effects (`wages_HF`, `wages_a`,
  `wages_tau`, `wages_t`, `wages_rho`, `wages_proportional_leisure`).
* **Job creation** (§9.3): (9.16)–(9.18) (`eq_9_16`, `eq_9_17`, `eq_9_18`, `jobcreation_free`)
  and the effects of every instrument on `θ` (`jobcreation_rhs_strictMono`,
  `jobcreation_theta_lt`, `jobcreation_lhs_mono`, `jobcreation_t`, `jobcreation_rho`,
  `jobcreation_u`).
* **Job destruction** (§9.4): (9.23)–(9.33) (`eq_9_23`, `eq_9_24`, `eq_9_27_28`, `eq_9_29`,
  `eq_9_30`, `eq_9_31`, `eq_9_32`, `eq_9_33`) and the reduction to Chapter 2
  (`destruction_JD_iff`, `destruction_JC_iff`, `destruction_free`).
* **Comparative statics** (§9.4, Figures 9.1–9.2): `statics_JD_shift`, `statics_JC_shift`,
  `statics_F`, `statics_F_dirac`, `statics_unique`, the Beveridge curve (9.34) and unemployment
  (`eq_9_34`, `statics_u_falls`, `statics_u_ambiguous`).
* **Search intensity** (§9.5): (9.35)–(9.40) (`eq_9_35`, `eq_9_37`, `eq_9_38_39`, `eq_9_40`),
  uniqueness and the tax effect (`intensity_unique`, `intensity_t`, `intensity_beveridge_t`).
* **Stochastic matchings** (§9.6): (9.41)–(9.47) (`eq_9_41_44`, `eq_9_42`, `eq_9_45`, `eq_9_46`,
  `eq_9_47`), and the policy effects (`acceptance_x_mono`, `acceptance_statics`,
  `acceptance_u`, `acceptance_beveridge_shift`).
* **Compensation** (§9.7): (9.48)–(9.58) (`eq_9_48_49`, `compensation_invariant`, `eq_9_50`, ...,
  `eq_9_55_56`, `compensation_revenue`, `eq_9_57`, `eq_9_58` and the printed forms).
* **Externalities** (§9.8): (9.59)–(9.62) (`eq_9_59_60`, `externality_iff`, `eq_9_61`,
  `externality_H_sign`, `eq_9_62`, `externality_vs_9_50`, `externality_planner`).
* **Design** (§9.9): (9.63)–(9.65) (`design_scaled`, `eq_9_63`, `design_beveridge_mu`, `eq_9_64`,
  `design_R_higher`, `eq_9_65`, `design_9_65_general`, `design_neutral`).

All names are in the namespace `Pissarides.Policy`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Instruments](PISPolicy/Instruments.lean) | 9 | (9.1)–(9.3), (9.21)–(9.22): taxes, progressivity, benefits (Pissarides §9.1, pp. 205–207, 214) |
| [Wages](PISPolicy/Wages.lean) | 21 | (9.6)–(9.15): Nash wages with policy, labour's share, two tiers (Pissarides §9.2, pp. 207–212) |
| [JobCreation](PISPolicy/JobCreation.lean) | 13 | (9.16)–(9.18): job creation without shocks and its statics (Pissarides §9.3, pp. 212–213) |
| [Destruction](PISPolicy/Destruction.lean) | 13 | (9.23)–(9.33): wages, job destruction and creation with shocks (Pissarides §9.4, pp. 213–217) |
| [Statics](PISPolicy/Statics.lean) | 13 | (9.34), Figures 9.1–9.2: global comparative statics (Pissarides §9.4, pp. 216–219) |
| [Intensity](PISPolicy/Intensity.lean) | 8 | (9.35)–(9.40): search intensity (Pissarides §9.5, pp. 219–222) |
| [Acceptance](PISPolicy/Acceptance.lean) | 10 | (9.41)–(9.47), Figure 9.3: stochastic matchings (Pissarides §9.6, pp. 222–225) |
| [Compensation](PISPolicy/Compensation.lean) | 18 | (9.48)–(9.58): compensating packages, revenue, gross wages (Pissarides §9.7, pp. 225–228) |
| [Externalities](PISPolicy/Externalities.lean) | 7 | (9.59)–(9.62): Hosios-correcting packages (Pissarides §9.8, pp. 229–230) |
| [Design](PISPolicy/Design.lean) | 9 | (9.63)–(9.65): structural policy, raising job destruction at given tightness (Pissarides §9.9, pp. 230–232) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
