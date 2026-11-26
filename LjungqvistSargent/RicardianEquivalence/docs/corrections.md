# Corrections and departures: Ljungqvist and Sargent, Chapter 10

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 10 (Ricardian Equivalence), pp. 379–389. Lean names are relative to
`LS.RicardianEquivalence`. Every book item is located in the [source map](source-map.md).

## Printed errors

1. **Proposition 2, p. 386: the statement omits the present-value condition (10.3.6).** As
   printed, any tax sequence `τ̂` with `b̂_t = ∑ⱼ R^{-j}(c̄_{t+j} + τ̂_{t+j} − y_{t+j}) ≥ 0` for all `t`
   is claimed to support `c̄`. This is false. With `y_t = 1`, `b₀ = 1` and no taxes, `c̄_t = 2 − β`,
   `b̄_t = 1` is the optimum under no borrowing (with `b̄_{t+1} > 0` and the transversality
   condition). A transfer of `1/2` at `t = 0` keeps every `b̂_t ≥ 0`, but the household is richer
   and consuming the transfer at date 0 is strictly better, so `c̄` is not an equilibrium
   allocation: `proposition_2_printed_false` (for every utility satisfying the chapter's
   assumptions). The text before the proposition speaks of "equivalence classes of taxes", and
   (10.3.6) is what makes `b̂₀ = b₀`. The corrected statement adds (10.3.6) and is proved as
   `proposition_2` (see item 3 for its second added hypothesis). The book leaves the proof to the
   reader; the proof is in `LSRicardianEquivalence/Proposition2.lean`.

2. **p. 379: "Chapters 11 amd 13"** is a typo for "Chapters 11 and 13". Not formalised.

## Departures and added precision

3. **Proposition 2: the transversality condition of the initial plan.** `proposition_2` assumes,
   as footnote 6 does for the equilibrium borrowing plan of Proposition 1, that the initial
   borrowing plan satisfies (10.2.4), `R^{-T} b̄_T → 0`. With it and the binding budget
   (`nb_budget_binds`), `b₀` is the present value (10.3.4) of `c̄ + τ̄ − y`. Optimality under no
   borrowing implies this condition, but that is not proved here. The counterexample in item 1
   satisfies it, so item 1 does not depend on it.

4. **Equilibrium definition, p. 384.** Condition (a) requires only the government budget (10.3.1).
   `NatEquilibrium` (through `GovFeasible`) also requires the no-Ponzi condition
   `R^{-T} B_T → 0`, under which the text solves (10.3.1) forward to (10.3.2) on p. 383. Without
   it (10.3.1) does not imply (10.3.2): the Ponzi path `B_t = Rᵗ` with `g = τ = 0` satisfies
   (10.3.1) from `B₀ = 1`, but the forward sum is `0` (`govBudget_ponzi`). Then (10.3.8) would not
   start at the given `B₀`, and Proposition 1's government plan would not be well defined.

5. **Proposition 1: household optimality for any objective.** `proposition_1` holds for an
   arbitrary objective `U` on consumption sequences, not only `∑ βᵗ u(c_t)`. The adjusted plan uses
   (10.3.7) for `t ≥ 1`, with `b̂₀ = b₀` given (the book's plan is `{c̄_t, b̂_{t+1}}`). For a general
   `U` the PV budget need not bind, so (10.3.7) at `t = 0` gives a value at most `b₀`.

6. **The natural debt limit as a constraint.** `NatFeasible` imposes the flow budget and
   `b_t ≥ b̃_t` (10.2.5) at every date, and no separate transversality condition. Under these
   constraints the feasible consumption plans are exactly the nonnegative plans satisfying the
   single present-value budget (`natFeasible_iff`). The book's "single intertemporal budget
   constraint" (10.3.4) appears there as an inequality, which binds at an optimum when `u` is
   strictly increasing.

7. **Preferences.** The `Utility` structure records the book's assumptions on `[0, ∞)`: strictly
   increasing, strictly concave, differentiable on `(0, ∞)`, and the Inada condition. The book also
   assumes twice differentiability, which no proof uses. `u(0)` is finite, so `√c` is an instance
   (`sqrtUtility`) but `log c` is not. Every theorem that uses preferences holds for every such
   `u`.

8. **First-order conditions (10.2.6).** The book states them as "the first-order conditions"
   without proof. We prove sufficiency (`kkt_sufficient`), with the budget at equality and the
   transversality condition `β^{T+1} u'(c_T) b_{T+1} → 0` as explicit hypotheses. We prove
   necessity where consumption is positive (`eq_10_2_6a_necessary`, `euler_interior`,
   `eq_10_2_6b_necessary`). The Inada condition is what makes consumption positive
   (`inada_forward`, `inada_backward`).

9. **Linked generations, p. 387.** The dynasty's value `V_t(b)` is the supremum of lifetime utility
   over no-borrowing continuation plans, and (10.4.1) is proved for it (`eq_10_4_1`). This needs a
   nonnegative net endowment `y − τ ≥ 0`, so that every bequest `b ≥ 0` admits a feasible plan.
   The book's equivalence "in consumption outcomes" is proved in two directions.
   `linked_generations_optimal`: every generation's choice along an optimal plan attains (10.4.1).
   `linked_generations_converse`: generation-wise optimal choices give an optimal plan when
   bequests satisfy `βᵀ b_T → 0`.

10. **Footnote 5, p. 381** states a general result that the book proves in Chapter 17: the
    constraint's impact persists until the period with the highest annuity value of the remaining
    endowment. As stated here it is imprecise, and it is not formalised (see the source map).
