# The order-theoretic Bellman theorem

This is the `Extensions/OrderTheoreticBellman/` proof project in
[meleantonio/DynamicProgramming](https://github.com/meleantonio/DynamicProgramming).
Run the commands below from this directory: `cd Extensions/OrderTheoreticBellman` from the
repository root. [Return to the library index](../../README.md).

Kamihigashi (DP2013-35), Theorem 2.1, says that between two functions `vlo ≤ vhi` that
are respectively a subsolution and a supersolution of the Bellman operator `B`, there is a
unique fixed point, that fixed point is the value `v⋆` built from liminf path sums, and the
iterates of `B` on `vlo` converge pointwise to `v⋆`. **This formalisation is Proved.** The
discount satisfies `β ≥ 0`, including `β = 0`, under Mathlib's `EReal` rules `0 * ⊥ = 0` and
`⊥ + ⊤ = ⊥`. No hypothesis is added beyond the statement of Theorem 2.1. The library contains
**56 theorems** (47 new; the `EReal` algebra in `ExtendedReals.lean` is vendored).

* **Data:** a correspondence `Γ` with nonempty values, a reward `u` with `u x y ≠ ⊤`, and
  `β ≥ 0`.
* **Value:** `Sinf` is the liminf of the discounted path sum. `Paths0` keeps the paths whose
  liminf is not `⊥`. `v⋆ x₀` is the supremum of `Sinf` over feasible paths that start at `x₀`.
* **Operator:** `B v x = ⨆ y ∈ Γ x, u x y + β * v y`.
* **Theorem 2.1:** a unique fixed point of `B` in `Set.Icc vlo vhi`; it equals `v⋆`, which
  itself lies in that interval and is a fixed point; and `(B^[n] vlo) x` tends to `v⋆ x`.

All new names are in the namespace `Kamihigashi.OrderTheoreticBellman`. See the
[source map](docs/source-map.md) and [departures from the source](docs/corrections.md).

## Source

Kamihigashi, T. (2014), "Elementary results on solutions to the Bellman equation of dynamic programming: existence, uniqueness, and convergence", *Economic Theory* 56(2): 251–273, DOI `10.1007/s00199-013-0789-4`.

Numbering from RIEB DP2013-35, revised 2 Dec 2013, Thm 2.1 on p. 5, not checked against the Springer print.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ExtendedReals](OrderTheoreticBellman/ExtendedReals.lean) | 9 | Vendored: `EReal` addition and multiplication of suprema |
| [Bellman](OrderTheoreticBellman/Bellman.lean) | 47 | Paths, `B`, `v⋆`, and Theorem 2.1 |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
