# Ljungqvist and Sargent Appendix A: Functional Analysis, in Lean

This is the `LjungqvistSargent/FunctionalAnalysis` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Appendix A of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Appendix A is a primer on metric spaces and the contraction mapping theorem, with three
applications to dynamic programming: the Bellman operator of a discounted problem, the policy
improvement algorithm and the McCall search operator. Every definition, example and theorem is
formalised (the appendix has no exercises). The contraction, Blackwell and policy-iteration results
are stated on `X →ᵇ ℝ` for any topological `X` and for abstract policy families, the generality
later chapters import. Five printed errors are corrected, with Lean counterexamples to two of
them. The sequence `tⁿ` converges in `(C[0, 1], d₂)` to the continuous function `0`, so it does
not show the space incomplete; incompleteness is proved with another sequence. And `T_µ` need not
preserve continuity for a discontinuous greedy policy. See [corrections](docs/corrections.md).
The project depends on SLP's `MathematicalPreliminaries` and `DeterministicDP` and on
Sargent–Stachurski's `AdditionalApplications`. The library contains **90 theorems**.

* **Metric spaces** (§A.1): the axioms (`def_A_1_1`), `ℓᵖ` and `ℓ^∞`, one- and two-sided, with
  their distances and completeness (`example_A_1`–`example_A_4`), `(C[0, T], d_∞)` complete
  (`example_A_6`), Cauchy sequences, convergence, completeness and continuity
  (`def_A_1_2`–`def_A_1_6`), and Lemma A.1.1 (`lemma_A_1_1`).
* **`C[a, b]` with `d_p`** (Example A.5): a metric for `p ≥ 1` (`example_A_5`, Minkowski) and not
  complete (`not_isComplete_distLp`).
* **The sequence `tⁿ`** (pp. 1375–1376): `d₂(tⁿ, tᵐ)²` (`eq_d2_powSeq`), Cauchy in `d₂`
  (`powSeq_isCauchy_d2`), its `d₂` limit is `0` (`powSeq_converges_zero_d2`,
  `powSeq_d2_limit_eq_zero`), not Cauchy in `d_∞` (`powSeq_not_cauchySeq`,
  `iSup_dist_powSeq`), and the sup/lim slip (`powSeq_sup_ne_lim`).
* **Contraction mapping** (Theorem A.1.1): `IsContractionLS` and Mathlib's `ContractingWith`
  (`isContractionLS_iff`), (∗) and (†) (`eq_star`, `eq_dagger`), the theorem (`theorem_A_1_1`,
  `theorem_A_1_1_rate`).
* **Blackwell's conditions** (Theorem A.1.2): on bounded functions (`theorem_A_1_2`) and on
  `Y →ᵇ ℝ` (`theorem_A_1_2_bcf`, `blackwell_contractingWith`, `blackwell_fixedPoint`).
* **Discounted dynamic programming** (§A.2): the control-form operator (`lsBellman`, monotone,
  discounting, contraction), the fixed point on `C_b(X)` with uniform convergence (`section_A_2`),
  and concavity (`section_A_2_concave`).
* **Policy improvement** (§A.2.1): `PolicySystem`, `T_µ` contractions and `v_µ`, Theorem A.2.1
  (`PolicySystem.theorem_A_2_1`, `PolicySystem.theorem_A_2_1_strict`), optimality
  (`PolicySystem.isOptimal_iff`), convergence of the algorithm
  (`PolicySystem.policyIteration_tendsto`). Also the deterministic instance (`detSystem`) with
  `v_µ = ∑ βᵗ r(xₜ, µ(xₜ))` (`detValue_eq_tsum`), and the continuity counterexample
  (`lsfa_policyOp_discontinuous`).
* **A search problem** (§A.2.2): the McCall operator (`mcCall`), monotone and discounting, and a
  contraction on `C[0, w̄]` (`section_A_2_2`). Its fixed point is `max{w/(1 − β), h*}`, with `h*`
  Sargent–Stachurski's continuation value (`mcCall_fixedPoint_eq`).

All names are in the namespace `LS.FunctionalAnalysis`. See the [source map](docs/source-map.md)
and the [corrections](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [MetricSpaces](LSFunctionalAnalysis/MetricSpaces.lean) | 12 | Definitions A.1.1–A.1.6, Examples A.1–A.4, A.6, Lemma A.1.1 (LS §A.1, pp. 1373–1377) |
| [Contraction](LSFunctionalAnalysis/Contraction.lean) | 10 | Definition A.1.7, Theorem A.1.1, (∗), (†) (LS pp. 1377–1378) |
| [Blackwell](LSFunctionalAnalysis/Blackwell.lean) | 5 | Definition A.1.8, Theorem A.1.2 on bounded and bounded continuous functions (LS pp. 1378–1379) |
| [LpIntervalMetric](LSFunctionalAnalysis/LpIntervalMetric.lean) | 7 | Example A.5: `d_p` on `C[a, b]` is a metric and is not complete (LS pp. 1374, 1376) |
| [PowerSequence](LSFunctionalAnalysis/PowerSequence.lean) | 15 | The sequence `tⁿ` in `(C[0, 1], d₂)` and `(C[0, 1], d_∞)` (LS pp. 1375–1376) |
| [DiscountedDP](LSFunctionalAnalysis/DiscountedDP.lean) | 9 | (A.2.1), the Bellman operator, fixed point and concavity (LS §A.2, pp. 1379–1380) |
| [PolicyImprovement](LSFunctionalAnalysis/PolicyImprovement.lean) | 25 | `T_µ`, Theorem A.2.1, the policy improvement algorithm (LS §A.2.1, pp. 1380–1382) |
| [SearchProblem](LSFunctionalAnalysis/SearchProblem.lean) | 7 | (A.2.2)–(A.2.3), the McCall operator (LS §A.2.2, pp. 1383–1384) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
