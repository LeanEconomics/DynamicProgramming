# Departures from the sources

Places where a Lean statement differs from the published one: a hypothesis made explicit, a
special case proved, or a definition chosen among equivalent ones.

| Where | Published | How it is stated |
| --- | --- | --- |
| Blackwell (1962), Theorem 5 | `σ` is compared with every policy, including nonstationary ones. | **Partial.** `IsBlackwellOptimal`, `blackwell_uniform_threshold` and `exists_isBlackwellOptimal` quantify only over stationary deterministic feasible policies. |
| Discount | A policy optimal for all discounts in `(β₀, 1)`. | An MDP requires `0 < β < 1`, so the quantifier is `β₀ < β < 1` together with `0 < β`. Since the threshold `β̄` constructed here satisfies `β̄ ≥ 0`, this is the interval `(β̄, 1)`. |
| `β̄` | The supremum of the last roots. | `Finset.sup` needs a bottom element, and `ℝ` has none. `βbar` is `Finset.sup'` over the nonempty set of feasible policy pairs and states, and `0` when that set is empty. |
| Decidable equality | Not part of the economic statement. | `exists_isBlackwellOptimal` uses the vendored `exists_isOptimal`, which needs `DecidableEq` on states and actions. The instances are built with `Classical.typeDecidableEq` inside the proof. |
| Example 1 | Blackwell's printed numerical example. | The printed data could not be recovered. `Example.lean` is a two-state deterministic MDP: in the good state, patience pays 2 and stays, impatience pays 3 and leaves. The values cross at discount `1 / 2`, and the patient policy is Blackwell optimal with that threshold. |
| Vendored files | `MDP.lean` and `Bellman.lean` alone. | `MDP.lean` imports `Basics.lean`, so that file is vendored too. Only the two import paths were edited. |
