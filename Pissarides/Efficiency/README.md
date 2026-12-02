# Pissarides Chapter 8: Efficiency, in Lean

This is the `Pissarides/Efficiency` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 8 of Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press,
2000), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 8 compares the decentralised equilibria of Chapters 1, 2 and 5–7 with the choices of a
planner who faces the same matching frictions, one decision margin at a time. On every margin the
Nash wage internalises the search externalities exactly when labour's share `β` equals the
elasticity `η` of the matching function with respect to unemployment (the Hosios rule). Mathlib
has no Pontryagin principle, so the planner's Euler conditions are identified as the derivatives
of the Hamiltonian. Optimality of the job-creation steady state is proved by Mangasarian
sufficiency after the change of control `v = θu`. The project proves the following:

* the Euler conditions and their steady states on each margin, and the Hosios rule;
* optimality of the planner's steady state (§8.1);
* the return to search `rU` is maximised at `β = η`, globally for every constant-returns
  matching function and uniquely under Cobb–Douglas matching;
* hence the reservation productivity, search intensity, acceptance standard and participation
  are never too high;
* advertising is always efficient.

Narrative, the figure and the literature notes are listed as not formalised in the
[source map](docs/source-map.md). The [corrections](docs/corrections.md) record four misprints,
with Lean proofs of the corrected statements:

* (8.28) prints `q_a(c, a, θ)` for `q_a(s, a, θ)`;
* (8.33) drops the factor `e^{−rt}p` from the costate, and without it (8.34) does not follow
  (a Lean counterexample);
* p. 199 prints `av/cu` for `av/su`;
* p. 195 cites section 8.3 for the job destruction model of section 8.2.

The project depends on Pissarides Chapters 1, 2, 5, 6 and 7 (`LaborMarket`, `JobDestruction`,
`SearchIntensity`, `StochasticMatchings`, `ParticipationHours`), Miao's `SearchAndMatching`, AKMM's
`ContinuousTime` and Ljungqvist–Sargent's `SearchMatchingLotteries`. The library contains
**59 theorems**.

* **Planner** (§8.1): the Hamiltonian and (8.3)–(8.4) (`planner_hamiltonian`, `eq_8_3_8_4`), the
  steady state (8.5) and its costate (`eq_8_5`, `planner_costate`), the Hosios condition (8.7)
  (`eq_8_7`), Cobb–Douglas (8.8) (`eq_8_8`), `η` as the elasticity of `m` in `u`
  (`planner_eta_elasticity`), unemployment above or below its efficient rate
  (`planner_unemployment`), the duration elasticities (`planner_duration_elasticities`), and the
  large firm (8.9)–(8.10) (`eq_8_9_8_10`, `planner_firm_integrand`).
* **Optimality** (§8.1, decision 6): the tangent-plane inequality for concave functions on `ℝ²`
  (`optimality_support`, `optimality_clm_apply`), Euler's theorem and positive marginal products
  (`optimality_euler`, `optimality_partials_pos`), Cobb–Douglas differentiability
  (`optimality_cd_hasFDerivAt`), generalised Mangasarian sufficiency (`optimality_mangasarian`),
  (8.5) in the variables `(u, v)` (`optimality_book_coordinates`), and optimality of the steady
  state (`optimality_steady_state`).
* **Return to search** (§8.1, §8.5): (8.11) and the envelope argument (`rts_envelope`,
  `rts_identity`, `rts_planner_foc`, `rts_concave_v`, `rts_tangent`, `rts_tangent_cd`,
  `rts_core`), `rU` maximal at `β = η` (`rts_max`, `rts_max_cd`, `rts_foc`), and participation
  (`rts_participation`, `rts_participation_cd`).
* **Destruction** (§8.2, (8.38)): the Hamiltonian and (8.17)–(8.20)
  (`destruction_hamiltonian`, `eq_8_17_8_20`, `destruction_leibniz`), (8.21)–(8.22)
  (`destruction_option_identity`, `eq_8_21_8_22`), the Hosios rule (`destruction_hosios`), (8.23)
  and its Leibniz rule (`eq_8_23`, `destruction_lhs_hasDerivAt`, `destruction_lhs_strictMono`),
  too little job destruction (`destruction_max`, `destruction_max_mf`, `destruction_max_cd`), and
  the Beveridge curve (`eq_8_38`, `destruction_beveridge`).
* **Intensity** (§8.3): the Hamiltonian and (8.27)–(8.28) (`intensity_hamiltonian`,
  `eq_8_27_8_28`), (8.31)–(8.35) (`eq_8_31_8_32`, `eq_8_33`, `intensity_printed_8_33`,
  `eq_8_34`, `eq_8_35`), the Hosios rule for intensity (`intensity_hosios`), efficient
  advertising (`intensity_advertising`), and intensity never too high (`intensity_identity`,
  `intensity_max`).
* **Acceptance** (§8.4, §8.6): (8.36)–(8.37) (`eq_8_36_8_37`, `acceptance_identity`), too much
  job acceptance (`acceptance_core`, `acceptance_max`, `acceptance_max_cd`), and the `av/su`
  ratio (`questions_ratio`).

All names are in the namespace `Pissarides.Efficiency`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Planner](PISEfficiency/Planner.lean) | 10 | (8.1)–(8.10): Euler conditions, steady state, Hosios rule, Cobb–Douglas, unemployment, the large firm (Pissarides §8.1, pp. 183–187) |
| [Optimality](PISEfficiency/Optimality.lean) | 8 | Mangasarian sufficiency and optimality of the job-creation steady state (Pissarides §8.1, pp. 184–185) |
| [ReturnToSearch](PISEfficiency/ReturnToSearch.lean) | 12 | (8.11): `rU` maximised at `β = η`; participation (Pissarides §8.1, p. 187, §8.5, pp. 196–197) |
| [Destruction](PISEfficiency/Destruction.lean) | 13 | (8.12)–(8.23), (8.38): job destruction, too little destruction, the Beveridge curve (Pissarides §8.2, pp. 188–190, §8.6, pp. 200–201) |
| [Intensity](PISEfficiency/Intensity.lean) | 10 | (8.24)–(8.35): search intensity and advertising (Pissarides §8.3, pp. 190–195) |
| [Acceptance](PISEfficiency/Acceptance.lean) | 6 | (8.36)–(8.37): job acceptance; the `av/su` ratio (Pissarides §8.4, pp. 195–196, §8.6, p. 198) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
