# Pissarides Chapter 5: Search Intensity and Job Advertising, in Lean

This is the `Pissarides/SearchIntensity` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 5 of Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press,
2000), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 5 adds two choices to the Chapter 1 model. The unemployed choose a search intensity `s`
and firms choose job advertising `a`, and both augment the inputs of a constant-returns matching
function `m(su, av)`. The project proves the following:

* the symmetric transition rates, the elasticity `η` and the Beveridge curve;
* the worker's and the firm's intensity problems, where the first-order conditions are
  necessary and sufficient under convex costs and the optimum is unique under strictly convex
  costs;
* the partial comparative statics, and the unit-elasticity advertising rule under free entry;
* the equilibrium intensity–tightness block, with uniqueness under constant returns, the slopes
  at a crossing, the linear-cost degeneracy and an exact increasing-returns example with two
  equilibria;
* the comparative statics of the time-cost specification `σ = zh(s)`.

Narrative, figures and the literature notes are listed as not formalised in the
[source map](docs/source-map.md). The [corrections](docs/corrections.md) record five claims that
are false or need stronger hypotheses, with Lean counterexamples:

* vacancies rise with productivity whenever hours `h < 1` (the book calls the effect ambiguous);
* wages rise with productivity (the book calls the sign indeterminate);
* equilibrium intensity is hump-shaped in `β`, with its maximum at `β = η`, rather than
  increasing in `β`;
* uniqueness of the optimum needs `σ_ss > 0`;
* the unemployment-income effect also needs `σ_z ≤ 1`.

They also record three printed slips and the formalisation choices. The project depends on Miao's
`SearchAndMatching` (the matching function) and on Pissarides Chapter 1 `LaborMarket` (the
Beveridge curve and the asset values). The library contains **91 theorems**.

* **Matching technology** (§5.1): the individual rates (5.2)–(5.3) (`eq_5_2`, `eq_5_3`,
  `matching_rate_worker`, `matching_rate_firm`), the symmetric rates (5.4)–(5.6) (`eq_5_4`,
  `eq_5_5`, `eq_5_6`, `matching_qw_mono`, `matching_q_mono`), the elasticity (5.7) (`eq_5_7`,
  `matching_Mu_homog`, `matching_Mu_bounds`, `matching_eta_elasticity`, `matching_eta_cd`) and the
  Beveridge curve (5.8) (`eq_5_8`, `matching_beveridge_shift`).
* **Search intensity** (§5.2): the value and first-order condition (5.10)–(5.11) (`choice_value`,
  `eq_5_10`, `eq_5_11`, `choice_optimum_iff`), uniqueness (`choice_optimum_unique`) and the
  linear-cost degeneracy (`choice_linear`, `choice_linear_foc`, `choice_linear_example`),
  (5.12)–(5.14) (`eq_5_12`, `eq_5_13`, `eq_5_14`, `choice_psi_iff`, `choice_psi_strictAnti`), and
  the partial statics (`choice_statics_y`, `choice_statics_R`, `choice_statics_k`,
  `choice_statics_theta`, `choice_statics_a`, `choice_statics_z`, `choice_statics_z_counter`).
* **Job advertising** (§5.3): (5.16)–(5.20) (`eq_5_16`, `eq_5_17`, `eq_5_18`, `eq_5_19`,
  `eq_5_20`, `choice_firm_statics_p`), and free entry with the unit-elasticity rule (5.21)–(5.22)
  (`eq_5_21`, `eq_5_22`, `choice_adv_unique`, `choice_adv_min`).
* **Equilibrium** (§5.4): (5.23)–(5.29) (`eq_5_23`, `eq_5_24`, `eq_5_25`, `eq_5_26`,
  `equilibrium_5_26_from_5_14`, `eq_5_28`), the monotone curves (`equilibrium_jc_rising`,
  `equilibrium_sc_rising`), uniqueness (`equilibrium_unique`), the slopes at a crossing
  (`equilibrium_slopes`), linear cost (`equilibrium_linear_iff`) and increasing returns
  (`equilibrium_irs`).
* **Unemployment and search intensity** (§5.5): (5.31)–(5.32) (`eq_5_31`, `eq_5_32`,
  `unemp_normal`), homogeneity in `(p, z)` (`unemp_homog`), the curve shifts of Figure 5.2
  (`unemp_shift_sc`, `unemp_shift_jc`), the statics of `s`, `θ` and `u` (`unemp_statics`,
  `unemp_statics_p`, `unemp_statics_z`), vacancies and wages (`unemp_v_rises`,
  `unemp_wage_rises`), separable costs (`unemp_separable`, `unemp_separable_partial`), the share
  `β` (`unemp_beta_given_theta`, `share_reduced`, `share_beta`, `share_beta_max`, `share_exists`,
  `share_beta_counter`), an instance where `s`, `θ` and `v` rise with `p`
  (`share_v_rises_instance`), the vacancy counterexample with `h > 1` (`share_v_counter`), and
  (5.33)–(5.34) (`eq_5_33`, `eq_5_34`, `unemp_5_34_rise`).

All names are in the namespace `Pissarides.SearchIntensity`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Matching](PISSearchIntensity/Matching.lean) | 17 | (5.1)–(5.8): augmented matching, rates, `η`, the Beveridge curve (Pissarides §5.1, pp. 124–126) |
| [Choice](PISSearchIntensity/Choice.lean) | 37 | (5.9)–(5.22): intensity and advertising choices, uniqueness, partial statics, the advertising rule (Pissarides §§5.2–5.3, pp. 126–131) |
| [Equilibrium](PISSearchIntensity/Equilibrium.lean) | 12 | (5.23)–(5.30): wages, the intensity–tightness block, uniqueness, slopes, linear cost, increasing returns (Pissarides §5.4, pp. 131–135) |
| [Unemployment](PISSearchIntensity/Unemployment.lean) | 17 | (5.31)–(5.34): the time cost, statics in `p` and `z`, vacancies, wages, separable costs (Pissarides §5.5, pp. 135–141) |
| [LaborShare](PISSearchIntensity/LaborShare.lean) | 8 | The share `β` with Cobb–Douglas matching: hump shape, existence, counterexamples (Pissarides §5.5, pp. 138–140) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
