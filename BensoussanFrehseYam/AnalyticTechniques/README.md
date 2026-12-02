# Bensoussan, Frehse and Yam, Chapter 10: Analytic Techniques, in Lean

This is the `BensoussanFrehseYam/AnalyticTechniques` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 10 of Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type
Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited by printed pages. Run the
commands below from this directory. [Return to the library index](../../README.md).

Chapter 10 proves existence and regularity for the HJB–Fokker–Planck system on a bounded domain
with Neumann conditions: a priori estimates for `u` (maximum principle, Hölder and `L^p(W^{2,p})`
bounds) and for `m` (energy estimate, Moser iteration), and existence by regularisation and a
Galerkin fixed point. Sobolev spaces on domains and parabolic regularity theory are not in
Mathlib, so (proposal decision 7) the project proves the parts that live in real analysis, finite
dimensions or on a finite state space at level (a): Moser's iteration with the book's explicit
bound, the inequalities of Proposition 13 (Young, the chain rule, Hölder and interpolation, the
bounds of p. 114), the maximum principle, positivity, mass conservation and the `L^p` and `L^∞`
bounds (10.32) for finite-state equations, the truncations (10.42), and existence for the Galerkin
system (10.50)–(10.51) by Schauder's theorem and Arzelà–Ascoli. At level (b) it proves the
corrected Proposition 7 from the weak maximum principle (instance: the finite-state generator),
Proposition 12 from the Lions–Magenes energy inequality (instance: the Neumann heat mode
`e^{−t}cos x`), and Proposition 13 from (10.37) (instance: constant functions), with the passage
(10.35) ⇒ (10.37) proved. Propositions 8–11, 14, Theorem 15 and Theorem 17 are level (c). Three
printed errors are corrected with Lean counterexamples (the bound `max(sup|u(T)|, KT)` of
Proposition 7, `‖m‖_{L^∞(L^p)} ≤ ‖m₀‖_{L^∞}` on p. 111, and `max(1 + T|O|)` on p. 114), and the
inconsistent Green's function of Proposition 9 and the circular hypothesis of Proposition 13 are
recorded, as listed in [corrections](docs/corrections.md); the [source map](docs/source-map.md)
locates every item. The project depends on `FiniteStateMFG` and `SetValuedFixedPoints`. The
library contains **89 theorems**.

* **Truncations** (§10.4, (10.42), pp. 117–118): `β_ε`, `β_ε⁺`, `H_ε`, `G_ε`: bounds, growth
  uniform in `ε`, Lipschitz, convergence, `β_ε⁺(m)m⁻ = 0` (`at_beta`, `at_betaPlus`,
  `at_Heps_growth`, `at_Geps_sq_growth`, `at_betaPlus_mul_negPart`, `at_sum_abs_beta_le`).
* **Moser's iteration** (§10.3.2, (10.37)–(10.39), pp. 113–115): (10.37) from (10.36), (10.38),
  the bounds of p. 114 (corrected and printed), (10.39), and the iteration bound
  `z_j ≤ z₀β^{Σ1/p_h}exp(Σ2 log p_h/p_h)` (`eq_10_37`, `eq_10_38`, `eq_10_39`,
  `at_p114_corrected`, `at_p114_printed`, `at_moser_step`, `at_moser_bound`).
* **Energy estimates** (§10.3.1–10.3.2, (10.29), (10.36), pp. 110–113): (10.35) ⇒ (10.36),
  Proposition 12 with its heat-mode instance (`eq_10_36`, `prop_10_12`, `at_prop12_instance`).
* **Proposition 13** (§10.3.2, pp. 112–115): Young, the chain rule, Hölder, interpolation, the
  chain (10.35) ⇒ (10.37), "letting `j → ∞`", and the `L^∞` bound (`prop_13_young`,
  `prop_13_chain_rule`, `prop_13_holder`, `prop_13_interpolation`, `eq_10_37_of_10_35`,
  `at_ae_le_of_lp_bounded`, `prop_10_13`, `at_prop13_instance`).
* **Maximum principle** (§10.2.1, Proposition 7, (10.16), p. 102): positivity for quasi-positive
  fields, the weak maximum principle and its finite-state instance, the corrected bound and the
  counterexamples (`at_nonneg_of_quasiPositive`, `at_MaxPrinciple`, `at_discMaxPrinciple`,
  `prop_10_7`, `prop_10_7_K0`, `prop_10_7_discrete`, `prop_10_7_printed_false`).
* **Forward-equation bounds** (§10.3.2, §10.3.4, §10.4, pp. 111, 116, 118): (10.32) in `L^p` and
  `L^∞`, the printed counterexample, Corollary 16's mass identity, Proposition 18's positivity
  and mass conservation (`eq_10_32_lp`, `eq_10_32`, `eq_10_32_printed_false`,
  `cor_10_16_discrete`, `prop_10_18_discrete`).
* **The Galerkin step** (§10.4, (10.50)–(10.51), pp. 121–122): the fixed-point map, the compact
  convex weighted set, self-map and continuity, and existence (`at_galMap`, `at_galSet_isCompact`,
  `at_galMap_mapsTo`, `at_galMap_continuousOn`, `eq_10_50_51`, `eq_10_50_51_matrix`).

All names are in the namespace `BFY.AnalyticTechniques`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Truncation](BFYAnalyticTechniques/Truncation.lean) | 19 | The truncations (10.42) (BFY §10.4, pp. 117–118) |
| [Moser](BFYAnalyticTechniques/Moser.lean) | 18 | (10.37)–(10.39), the bounds of p. 114, Moser's iteration (BFY §10.3.2, pp. 113–115) |
| [Energy](BFYAnalyticTechniques/Energy.lean) | 6 | (10.36), Proposition 12 (10.29) and its instance (BFY §10.3.1–10.3.2, pp. 110–113) |
| [MoserEstimate](BFYAnalyticTechniques/MoserEstimate.lean) | 12 | Proposition 13: inequalities, (10.35) ⇒ (10.37), the `L^∞` bound (BFY §10.3.2, pp. 112–115) |
| [Discrete](BFYAnalyticTechniques/Discrete.lean) | 11 | Positivity, the maximum principle, Proposition 7 and (10.16) (BFY §10.2.1, p. 102) |
| [ForwardBounds](BFYAnalyticTechniques/ForwardBounds.lean) | 8 | (10.32), Corollary 16, Proposition 18 on a finite state space (BFY pp. 111, 116, 118) |
| [Galerkin](BFYAnalyticTechniques/Galerkin.lean) | 15 | (10.50)–(10.51): Schauder and Arzelà–Ascoli for the Galerkin system (BFY §10.4, pp. 120–122) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
