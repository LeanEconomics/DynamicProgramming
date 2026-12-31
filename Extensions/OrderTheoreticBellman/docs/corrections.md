# Departures from the source

The Lean theorem `theorem_2_1` uses the same hypotheses as Theorem 2.1 in Kamihigashi
(DP2013-35). Both assume `β ≥ 0`. At `β = 0`, the Lean statement relies on Mathlib's
`EReal` convention `0 * ⊥ = 0`, which the paper does not state.

| Where | Published | How it is stated |
| --- | --- | --- |
| Theorem 2.1 | Unique fixed point in `[vlo, vhi]`, equal to the liminf value `v⋆`, with pointwise convergence of the iterates of `vlo`. | **Proved**, as `theorem_2_1`. The application order is `B Γ u β`, `vstar Γ u β`, `Paths0 Γ u β`. |
| Discount | `β ≥ 0`. | `β ≥ 0`, with `0 * ⊥ = 0` at `β = 0`. |
| Reward | `u` is never `+∞`. | `u x y ≠ ⊤`. The value `⊥` is allowed. |
| (2.16) | The liminf growth restriction on paths whose liminf sum is not `−∞`. | `Paths0` is `{x ∈ Paths Γ \| ⊥ < Sinf x}`, and (2.16) is the hypothesis `h16`. |
| (2.17) | The limsup growth restriction on every feasible path. | Hypothesis `h17`, used in `fixedPoint_le_vstar`. |
| `Ssup`, Proposition 2.1, Theorem 2.2, §4.3 | The limsup twin and the non-convergence example. | Not formalised. These are omissions of later results, not extra hypotheses on Theorem 2.1. |
