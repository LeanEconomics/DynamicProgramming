# Blackwell optimality for stationary policies

This is the `Extensions/BlackwellOptimality/` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming).
Run the commands below from this directory: `cd Extensions/BlackwellOptimality` from the
repository root. [Return to the library index](../../README.md).

Blackwell (1962), Theorem 5, says that in a finite Markov decision process some policy is optimal
for every discount sufficiently close to 1, and that optimality on that interval is decided by a
single threshold. **This formalisation is Partial.** The printed theorem compares a policy with
every policy, including nonstationary ones. Here the comparator ranges only over stationary
deterministic feasible policies. The library contains **104 theorems** (32 new; the finite MDP,
its Bellman operator and the optimality of a greedy policy are vendored).

* **Discount:** `withDiscount` is the same decision process at a new discount in `(0, 1)`.
  Feasibility and the set of policies do not depend on the discount.
* **Rational values:** for a stationary policy `σ`, `vσ(β) = Nσ(β) / Dσ(β)`. `Dσ` is the
  determinant of `I − X Pσ` and `Nσ` is the Cramer (adjugate) image of the reward, both polynomial
  in the discount. The determinant is positive on `[0, 1)`.
* **One threshold:** the sign of `vσ(β, x) − vτ(β, x)` on `(0, 1)` is the sign of a polynomial.
  `β̄ < 1` is the supremum of that polynomial's last root in `(0, 1)` over feasible policy pairs
  and states. On `(β̄, 1)` the sign no longer changes (`sign_const`).
* **Theorem 5, stationary case:** a feasible policy that is optimal at one discount in `(β̄, 1)`
  is optimal for every discount in `(β̄, 1)` (`blackwell_uniform_threshold`). Some stationary
  policy is Blackwell optimal (`exists_isBlackwellOptimal`).
* **A two-state check:** patience pays 2 and stays, impatience pays 3 and leaves. The values
  cross at discount `1 / 2`, and the patient policy is Blackwell optimal. This is not a
  transcription of Blackwell's printed Example 1; see
  [departures from the sources](docs/corrections.md).

All names are in the namespace `SargentStachurski.MarkovDecisionProcesses.MDP`. See the
[source map](docs/source-map.md) and [departures from the sources](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basics](BlackwellOptimality/Basics.lean) | 18 | Vendored: Markov matrices, contractions, fixed points |
| [MDP](BlackwellOptimality/MDP.lean) | 22 | Vendored: policies, `Tσ`, `vσ` |
| [Bellman](BlackwellOptimality/Bellman.lean) | 32 | Vendored: the Bellman operator and optimal policies |
| [Discount](BlackwellOptimality/Discount.lean) | 3 | `withDiscount`; feasibility is unchanged |
| [Rational](BlackwellOptimality/Rational.lean) | 8 | `vσ(β) = Nσ(β) / Dσ(β)` |
| [Threshold](BlackwellOptimality/Threshold.lean) | 13 | Sign constancy and `β̄ < 1` |
| [Blackwell](BlackwellOptimality/Blackwell.lean) | 2 | Partial Theorem 5, stationary comparators |
| [Example](BlackwellOptimality/Example.lean) | 6 | A two-state threshold at `1 / 2` |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
