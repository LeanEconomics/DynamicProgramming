# Pissarides Chapter 6: Stochastic Job Matchings, in Lean

This is the `Pissarides/StochasticMatchings` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 6 of Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press,
2000), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 6 extends the Chapter 1 model with match-specific productivity. Each meeting draws a
productivity `α` from a distribution `G` on `[0, 1]`, and matches below a common reservation
productivity `α_r` are rejected. `G` is a probability measure with Mathlib integrals. The option
value `∫(α − α_r)⁺dG` is Miao's `jd_Phi`, and it replaces the book's conditional mean
`α^e = E(α | α ≥ α_r)` throughout. The project proves the following:

* the acceptance and transition rates and the Beveridge curve;
* the worker's reservation wage, its existence and uniqueness, and its partial comparative
  statics;
* the firm's hiring standard under free entry;
* the Nash wage and the common reservation productivity;
* the equilibrium block (6.33)–(6.34), with existence, uniqueness and the envelope property;
* the comparative statics of `θ` and `α_r`, globally and by implicit differentiation for
  (6.35)–(6.36);
* the effects on unemployment, vacancies and wages, including (6.37)–(6.38).

Narrative, figures and the literature notes are listed as not formalised in the
[source map](docs/source-map.md). The [corrections](docs/corrections.md) record five claims that
are false or imprecise, with Lean counterexamples or corrected theorems:

* a mean-preserving spread need not raise `α^e`, although the conclusion that `θ` and `α_r` rise
  still holds;
* (6.34) is "vertical" only where it crosses the reservation-productivity line;
* `α_r` falls with the hiring cost `c` (the book calls the effect ambiguous);
* every wage, and the mean wage, rises with `z` (the book calls the effect ambiguous);
* the mean wage can fall when `p` rises.

The project depends on Miao's `SearchAndMatching`, on Pissarides Chapters 1 (`LaborMarket`) and 2
(`JobDestruction`), and on AKMM's `FrictionalLaborMarkets` (mean-preserving spreads). The
library contains **94 theorems**.

* **Distribution** (§§6.1–6.3): conditional means and their link to the option value
  (`distribution_condMean_spec`, `distribution_setIntegral_id`, `distribution_condMean_ge`,
  `distribution_condMean_mono`, `distribution_condAvg_affine`, `distribution_condAvg_linear`),
  additive shifts (`distribution_shift_Phi`, `distribution_shift_Phi_ge`), mean-preserving
  spreads (`distribution_mps_Phi`), and the two-point and uniform examples.
* **Job matching** (§6.1): (6.2)–(6.5) (`eq_6_2`, `eq_6_3`, `eq_6_4`, `matching_qw_eq`, `eq_6_5`,
  `matching_unemployment_ode`) and the effect of `α_r` on unemployment and on the Beveridge curve
  (`matching_u_mono`, `matching_beveridge_shift`).
* **Reservation wage** (§6.2): (6.9)–(6.16) (`eq_6_13`, `reswage_W_strictMono`, `eq_6_9_10_14`,
  `reswage_condExp_6_13`, `eq_6_15`, `eq_6_16`), existence and uniqueness
  (`reswage_exists_unique`), and the partial statics (`reswage_compare`, `reswage_statics_z`,
  `reswage_statics_theta`, `reswage_statics_rl`, `reswage_statics_mean`, `reswage_statics_mps`).
* **Hiring standards** (§6.3): (6.17)–(6.25) (`eq_6_17_18`, `eq_6_19`, `eq_6_20_22`, `eq_6_21`,
  `eq_6_23`, `eq_6_24`, `eq_6_25`).
* **Wages** (§6.4): (6.26)–(6.31) (`eq_6_26_27`, `wages_agree`, `wages_rU`, `eq_6_28`,
  `wages_J_strictMono`, `eq_6_29`, `eq_6_30`, `wages_reservation_consistent`,
  `wages_option_value`, `wages_beta_half`, `wages_partial_statics`, `eq_6_31`, `wages_decomp`).
* **Equilibrium** (§6.5): (6.32)–(6.34) (`eq_6_32`, `eq_6_34`, `equilibrium_JC_mul`,
  `equilibrium_integral_form`, `equilibrium_iff_H`, `equilibrium_Phi_pos`), uniqueness and
  existence (`equilibrium_H_strictAnti`, `equilibrium_exists_unique`), the envelope property
  (`equilibrium_K_hasDerivAt`, `equilibrium_JC_hasDerivAt`, `equilibrium_envelope`), and the
  vertical-line correction (`equilibrium_locus_slope`, `equilibrium_not_vertical`).
* **Comparative statics** (§6.5): `z/p` and `p` (`statics_root_le`, `statics_x`, `statics_p`,
  `statics_z_proportional`, `eq_6_35`), distribution shifts (`statics_Phi_le`, `statics_shift`,
  `statics_mps`, `statics_mps_condMean_counterexample`), `β` (`statics_beta`, `eq_6_36`), `c`
  (`statics_c`), and `r`, `λ` (`statics_rl`).
* **Unemployment and vacancies** (§6.6): (6.37) and its ambiguity (`eq_6_37`,
  `unemp_6_37_ambiguous`), unemployment and vacancies (`unemp_z`, `unemp_p`,
  `unemp_v_ambiguous`), wages (`unemp_wage_z`, `unemp_wage_p`,
  `unemp_meanwage_p_counterexample`), and (6.38) (`eq_6_38`, `unemp_beta_u`).

All names are in the namespace `Pissarides.StochasticMatchings`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Distribution](PISStochasticMatchings/Distribution.lean) | 14 | Conditional means, the option value, shifts, mean-preserving spreads, examples (Pissarides §§6.1–6.3, pp. 146–152) |
| [Matching](PISStochasticMatchings/Matching.lean) | 8 | (6.1)–(6.5): acceptance, transition rates, the Beveridge curve (Pissarides §6.1, pp. 146–148) |
| [ReservationWage](PISStochasticMatchings/ReservationWage.lean) | 13 | (6.6)–(6.16): the reservation wage, the McCall equation, partial statics (Pissarides §6.2, pp. 148–151) |
| [HiringStandard](PISStochasticMatchings/HiringStandard.lean) | 7 | (6.17)–(6.25): the hiring standard with free entry (Pissarides §6.3, pp. 152–154) |
| [Wages](PISStochasticMatchings/Wages.lean) | 13 | (6.26)–(6.31): Nash wages and the common reservation productivity (Pissarides §§6.4–6.5, pp. 154–156) |
| [Equilibrium](PISStochasticMatchings/Equilibrium.lean) | 13 | (6.32)–(6.34): the integral form, existence and uniqueness, the envelope property (Pissarides §6.5, pp. 156–157) |
| [Statics](PISStochasticMatchings/Statics.lean) | 16 | (6.35)–(6.36): `z/p`, `p`, distribution shifts, mean-preserving spreads, `β`, `c`, `r`, `λ` (Pissarides §6.5, pp. 157–160) |
| [Unemployment](PISStochasticMatchings/Unemployment.lean) | 10 | (6.37)–(6.38): unemployment, vacancies and wages (Pissarides §6.6, pp. 160–163) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
