# Bensoussan, Frehse and Yam, Chapter 5: Approximation of Nash Games with a Large Number of Players, in Lean

This is the `BensoussanFrehseYam/NashApproximation` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 5 of Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type
Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited by printed pages. Run the
commands below from this directory. [Return to the library index](../../README.md).

Chapter 5 asks when the mean field game describes a game with `N` players who see each other
through the empirical measure of the others. The project proves, at level (a): for finite-state
Markov chains in discrete time, the representation of the cost by a backward linear system
(5.3)–(5.4), the factorisation of the joint law into independent individual laws when the dynamics
do not depend on the others, the single-agent equation (5.7)–(5.10), and that a solution of the
`N`-MFG system (5.17)–(5.18) gives a symmetric Nash equilibrium among local feedbacks (5.19); the
law of large numbers step (5.26), `f_{0N}(x, m) → f₀(x, m)`, by the strong law and dominated
convergence; the `O(1/√N)` rate for the aggregate interactions `φ(∫K dμ)` proposed on p. 39, by the
variance of independent sums; a counterexample showing that the rate fails for a general bounded
weak*-continuous coefficient (the error is of order `N^{-1/4}`); and a discrete-time ε-Nash theorem
for the replicated mean field policy, with `ε = C/√(N − 1)` uniform over the deviation, covering
open-loop local controls (§5.4) and Lipschitz local feedbacks (§5.5). The diffusion statements are
level (c) (`N`-player SDEs in `ℝⁿ`). Seven printed errors are corrected and the two gaps in the
argument (rates asserted after almost sure convergence; uniformity over deviations) are settled in
[corrections](docs/corrections.md); the [source map](docs/source-map.md) locates every item. The
project depends on `LinearQuadratic` (the LQ drift as an aggregate interaction). The library
contains **75 theorems**.

* **The game** (§5.1, (5.1)–(5.2)): the empirical measure of the others and its integrals
  (`na_empOthers`, `na_empOthers_isProb`, `na_integral_empOthers`, `na_emp`), aggregate
  interactions (`na_aggregate`, `na_lq_aggregate`), Nash and ε-Nash (`na_IsNash`,
  `na_IsEpsNash`).
* **Independent trajectories** (§5.2–5.3, (5.3)–(5.10)): the joint chain and the cost
  (`na_jointLaw`, `na_cost`), `eq_5_4`, the product of independent chains (`eq_5_6`), `Ψⁱ`
  (`na_Psi`, `eq_5_8`, `eq_5_9`, `eq_5_10`).
* **Symmetric Nash** (§5.3, (5.11)–(5.24)): the averaged data (`na_fN`, `na_hN`, `na_hamN`,
  `eq_5_21`), the `N`-MFG system (`na_IsNMFG`, `eq_5_17`, `na_nmfg_exists_uncontrolled`), the Nash
  theorem (`eq_5_19`, `na_isNash_of_isNMFG`), Bellman stability (`na_hjb_stability`).
* **Law of large numbers** (§5.3, (5.26)): `eq_5_23_eq_5_26`, `na_empVec_tendsto_ae`, `eq_5_26`,
  `na_fN_tendsto`, `na_hN_tendsto`.
* **Rates** (pp. 39–42): `na_integral_abs_sum_sub_le`, `na_rate_aggregate`,
  `na_rate_aggregate_mean`, `na_rate_fN`, `na_value_rate`; the counterexample `na_ce_lower`,
  `na_ce_tendsto`, `na_ce_not_rate`.
* **ε-Nash** (§5.4–5.5, (5.27)–(5.41)): the model and hypotheses (`na_DTModel`, `na_DTHyp`),
  the error estimates (`na_error_step`, `na_agg_replicas_le`, `na_error_le`), (5.36) (`eq_5_36`),
  the theorem (`na_epsNash`, `na_epsNash_rate`), policies (`na_openLoop_step_lip`,
  `na_feedback_step_lip`) and the example (`na_dtHyp_example`, `na_epsNash_example`).

All names are in the namespace `BFY.NashApproximation`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Game](BFYNashApproximation/Game.lean) | 9 | (5.1)–(5.2): empirical measures of the others, aggregate interactions, Nash and ε-Nash (BFY §5.1, pp. 31–32) |
| [Independent](BFYNashApproximation/Independent.lean) | 11 | (5.3)–(5.10): the joint chain, the backward system, independent trajectories, `Ψⁱ` (BFY §5.2–5.3, pp. 32–33) |
| [NMFG](BFYNashApproximation/NMFG.lean) | 11 | (5.11)–(5.24): averaged data, the `N`-MFG system, the symmetric Nash equilibrium, Bellman stability (BFY §5.3, pp. 33–35) |
| [LLN](BFYNashApproximation/LLN.lean) | 8 | (5.23), (5.26): the averaged cost as an expectation, the strong law, `f_{0N} → f₀` (BFY §5.3, pp. 35–36) |
| [Rate](BFYNashApproximation/Rate.lean) | 6 | the `O(1/√N)` rate for aggregate interactions; values of (5.24) and (5.25) (BFY pp. 35–42) |
| [RateCounterexample](BFYNashApproximation/RateCounterexample.lean) | 8 | no `O(1/√N)` rate for a general weak*-continuous coefficient (BFY pp. 36–42) |
| [EpsNash](BFYNashApproximation/EpsNash.lean) | 22 | (5.27)–(5.41): the discrete-time ε-Nash theorem with rate `C/√(N − 1)` (BFY §5.4–5.5, pp. 36–43) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
