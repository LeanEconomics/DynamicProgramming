# Ljungqvist and Sargent Chapter 10: Ricardian Equivalence, in Lean

This is the `LjungqvistSargent/RicardianEquivalence` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 10 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 10 asks whether the timing of lump-sum taxes matters for a household facing an exogenous
gross interest rate `R` with `βR = 1`. The answer depends on the borrowing limit. The project
formalises the natural debt limit and the forward and backward solutions of budget constraints.
Under the natural limit, the budget set collapses to a single present-value constraint, and
Proposition 1 (Ricardian equivalence) holds for every objective. The project proves the
first-order conditions (10.2.6) sufficient, and necessary where consumption is positive (the Inada
condition supplies positivity), and works Examples 1–5 in closed form. It also proves the failure
of equivalence under no borrowing, and the linked-generations recursion (10.4.1) with its
equivalence to the no-borrowing problem. Proposition 2, whose proof the book leaves to the reader,
is false as printed: it omits the present-value condition (10.3.6). It is proved in corrected
form, with a counterexample to the printed version, as recorded in
[corrections](docs/corrections.md). Narrative and literature are listed in the
[source map](docs/source-map.md). The chapter has no exercises. The project uses
`concave_tangent` from `Extensions/EulerTransversality`. The library contains **92 theorems**.

* **Budget constraints** (§10.2–§10.3): forward present values and the forward solution under
  (10.2.4) (`forward_solution`, `forward_le`), the natural debt limit (10.2.3)/(10.3.5)
  (`eq_10_2_3`, `natDebtLimit_budget`, `footnote_2`, `natDebtLimit_nonpos`), (10.3.4)
  (`eq_10_3_4`), the government budget (10.3.1) ⇔ (10.3.2) (`eq_10_3_2`, `eq_10_3_2_converse`,
  `govBudget_ponzi`) and footnote 6 (`footnote_6_backward`, `footnote_6_difference`,
  `footnote_6_tvc`).
* **Natural debt limit and Proposition 1** (§10.3): the single present-value budget
  (`natFeasible_iff`), the budget set depends only on the present value of taxes (`natConsSet_eq`),
  and Ricardian equivalence (`proposition_1`, `proposition_1_tvc`).
* **Preferences** (§10.2): the `Utility` structure with instance `sqrtUtility`, tangent
  inequalities, decreasing marginal utility, summability of lifetime utility, and the optimality
  of constant consumption (`Utility.constant_optimal`).
* **No borrowing** (§10.2.1): sufficiency of (10.2.6) (`kkt_sufficient`), its consequences
  (`eq_10_2_6_consequences`), necessity (`eq_10_2_6a_necessary`, `euler_interior`,
  `eq_10_2_6b_necessary`) and the Inada condition (`inada_forward`, `inada_backward`).
* **Examples 1–5** (§10.2.1–§10.2.2): `example_1`, `example_1_unconstrained`, `example_2`,
  `example_2_constrained`, `example_3`, (10.2.7) (`eq_10_2_7`), `example_4`, `example_4_debt`,
  `example_5`; and the failure of Proposition 1 under no borrowing (`prop_1_fails_no_borrowing`).
* **Proposition 2** (§10.3.1): corrected and proved (`proposition_2`, via `nb_budget_binds` and
  `nb_interior_constant`); the printed version refuted (`proposition_2_printed_false`).
* **Linked generations** (§10.4): the recursion (10.4.1)–(10.4.2) (`eq_10_4_1`), equivalence in
  consumption outcomes (`linked_generations_optimal`, `linked_generations_converse`) and the
  restricted Ricardian proposition with an operative bequest motive
  (`linked_generations_ricardian`).

All names are in the namespace `LS.RicardianEquivalence`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](LSRicardianEquivalence/Basic.lean) | 23 | Forward present values, (10.2.3)–(10.2.5), footnote 2, (10.3.1)–(10.3.4), footnote 6 (LS §10.2–§10.3, pp. 380–385) |
| [NaturalLimit](LSRicardianEquivalence/NaturalLimit.lean) | 7 | The natural-limit budget set, the equilibrium definition, Proposition 1 (LS §10.3, pp. 383–385) |
| [Utility](LSRicardianEquivalence/Utility.lean) | 12 | Preferences (10.2.1), lifetime utility, constant-consumption optimality (LS §10.2, p. 380) |
| [NoBorrowing](LSRicardianEquivalence/NoBorrowing.lean) | 13 | The no-borrowing problem, (10.2.6) sufficiency and necessity, the Inada condition (LS §10.2.1, pp. 380–381) |
| [Examples](LSRicardianEquivalence/Examples.lean) | 18 | Examples 1–5, (10.2.7), Proposition 1 fails under no borrowing (LS pp. 381–382, 386) |
| [Proposition2](LSRicardianEquivalence/Proposition2.lean) | 4 | Proposition 2 corrected and proved; the printed version refuted (LS p. 386) |
| [LinkedGenerations](LSRicardianEquivalence/LinkedGenerations.lean) | 15 | (10.4.1)–(10.4.2), equivalence with the no-borrowing model, restricted Ricardian equivalence (LS §10.4, p. 387) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
