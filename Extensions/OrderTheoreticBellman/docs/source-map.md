# Source map

Kamihigashi, T. (2014), "Elementary results on solutions to the Bellman equation of dynamic programming: existence, uniqueness, and convergence", *Economic Theory* 56(2): 251–273, DOI `10.1007/s00199-013-0789-4`.

Numbering from RIEB DP2013-35, revised 2 Dec 2013, Thm 2.1 on p. 5, not checked against the Springer print.

This formalisation covers Theorem 2.1 for the liminf value. Lean names are relative to
`Kamihigashi.OrderTheoreticBellman`. Where the Lean statement departs from the paper, see
[departures from the source](corrections.md).

## Vendored algebra

`ExtendedReals.lean` is copied verbatim from this repository. It is used as algebra
(`addIso`, `mulIso`, and the lemmas that move a real coefficient through a supremum). It is
not a second source for Theorem 2.1. Names in that file are relative to
`StokeyLucasPrescott.DeterministicDP`.

* Lean file: `OrderTheoreticBellman/ExtendedReals.lean`
* Source path: `RecursiveMethods/DeterministicDP/DeterministicDP/ExtendedReals.lean`
* Source SHA: `c2793a8be4878cb4f9da66a639bd805e6917cc18`
* Licence: Apache License 2.0, copyright Robert Kirkby
* Why: Mathlib has no lemma that `c + β ⨆ g = ⨆ (c + βg)` on `EReal` for `β ≥ 0`. The file is copied verbatim, including its copyright header.

## Primitives (DP2013-35, §2)

| Source | Claim | Lean |
| --- | --- | --- |
| §2 | Feasible paths `x (t + 1) ∈ Γ (x t)` | `Paths` |
| §2 | Paths that start at a given state | `PathsFrom` |
| §2 | Partial sum `Σ_{t < T} βᵗ u(xₜ, xₜ₊₁)` | `psum` |
| §2 | Liminf of the partial sums | `Sinf` |
| §2 | Paths whose liminf is not `⊥` | `Paths0` |
| §2 | Value `v⋆(x₀) = ⨆ {Sinf x : x feasible, x₀ = x 0}` | `vstar` |
| §2 | Bellman operator `Bv(x) = ⨆_{y ∈ Γ x} u(x, y) + β v(y)` | `B` |

## Theorem 2.1 and Appendix A

| Source | Claim | Lean |
| --- | --- | --- |
| — | `B` is monotone for `β ≥ 0` | `B_mono` |
| Appendix A | Knaster–Tarski on the interval `[vlo, vhi]` | `exists_fixed_in_Icc` |
| Lemma A.1 | A fixed point `v ≤ vhi` satisfies `v ≤ v⋆`, using (2.17) | `fixedPoint_le_vstar` |
| Lemma A.2 | `B^[T] v` at `x₀` is the supremum of the finite-horizon sums along paths from `x₀` | `horizon_iterate` |
| Lemma A.3 | The supremum of the iterates of `vlo` is at least `v⋆`, using (2.16) | `vstar_le_iSup_iterate` |
| Theorem 2.1 | Unique fixed point of `B` in `[vlo, vhi]`; it is `v⋆`; the iterates of `vlo` converge pointwise to `v⋆` | `theorem_2_1` |

The hypotheses of `theorem_2_1` are exactly those of the frozen statement: `Γ` nonempty,
`u x y ≠ ⊤`, `β ≥ 0`, `vhi x ≠ ⊤`, `vlo ≤ vhi`, `vlo ≤ B vlo`, `B vhi ≤ vhi`, (2.16) on
`Paths0`, and (2.17) on every feasible path.

## Not formalised

| Source | Content | Reason |
| --- | --- | --- |
| §2 | The limsup path sum `Ssup` | Stretch, after Theorem 2.1. Not a weakening of the liminf statement. |
| Proposition 2.1 | Comparison of `Sinf` and `Ssup` | Not formalised. |
| Theorem 2.2 | The limsup twin of Theorem 2.1 | Not formalised. |
| §4.3 | An example in which the iterates do not converge | Not formalised. |
