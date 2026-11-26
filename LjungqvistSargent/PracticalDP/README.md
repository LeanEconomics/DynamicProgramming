# Ljungqvist and Sargent Chapter 4: Practical Dynamic Programming, in Lean

This is the `LjungqvistSargent/PracticalDP` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 4 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), printed pp. 115–128. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 4 describes two numerical methods: discretising the state space and approximating the
value function by polynomials. The library formalises the discrete savings problem and its grid
Bellman equation (4.2.3), the matrix bookkeeping (4.3.1)–(4.3.2) with the Kronecker product,
Howard's policy improvement algorithm (4.4.1)–(4.4.6) as Newton's method for `Bv = 0`, its
implementation with selection matrices (4.5.1)–(4.5.2), modified policy iteration (with a
convergence rate the book does not state), the three sample Bellman equations of §4.6 (expected
utility with Markov growth, risk-sensitive preferences, Lucas's cost of business cycles, with
`Ω ≥ 0` by Jensen), and the Hopenhayn–Nicolini effort choice and Chebyshev least squares of §4.7.
The chapter has no exercises. Algorithms as code, Matlab remarks and the numerical findings of
Lucas and Tallarini are listed as not formalised in the [source map](docs/source-map.md). Sixteen
departures are recorded in [corrections](docs/corrections.md), with Lean counterexamples to the
printed `p(a) = 1 − exp(ra)` (`pn_printed_p_neg`), to (4.7.4) on all of `ℝ`
(`pn_eq_4_7_4_counterexample`) and to "`x_k` is the zero of the `k`th Chebyshev polynomial"
(`pn_node_not_kth_zero`). The project depends on Sargent–Stachurski
`StochasticDiscounting` and Heer–Maußner `ValueFunctionIteration` and `FunctionApproximation`
(and through them `MarkovDecisionProcesses` and `Extensions/PolicyIterationNewton`). The
library contains **82 theorems**.

* **Discrete-state dynamic programming** (§4.2): the savings grid as a Markov decision process
  (`SavingsGrid`, `SavingsGrid.toMDP`), (4.2.3) and uniqueness (`SavingsGrid.eq_4_2_3`,
  `SavingsGrid.eq_4_2_3_unique`), convergence of iteration (`SavingsGrid.savings_vfi`), an
  optimal policy (`SavingsGrid.savings_policy_exists`), nonempty feasible sets
  (`savings_affordable_of`, `savingsExample`).
* **Bookkeeping** (§4.3): (4.3.1) and (4.3.2) for general `m` (`eq_4_3_1`, `eq_4_3_2`), the
  bookkeeping operator as the Bellman operator (`bookT_eq_T`) and its convergence
  (`bookT_iterate_tendsto`).
* **Howard's algorithm** (§4.4): (4.4.1)–(4.4.6) (`eq_4_4_1`, `eq_4_4_2`, `eq_4_4_3`,
  `eq_4_4_4`, `eq_4_4_5`, `eq_4_4_6`), the subgradient and Newton step (`howard_subgradient`,
  `howard_newton`), improvement, stopping and finite termination (`howard_improve`,
  `howard_stop`, `howard_terminates`).
* **Numerical implementation** (§4.5): the block matrix `[Pⱼₗ Jⱼ]` is stochastic
  (`howard_blockP_isMarkov`), the policy system and (4.5.2) (`howard_policy_system`,
  `eq_4_5_2`).
* **Modified policy iteration** (§4.5.1): improvement, the rate `β^{k+1}` per round,
  convergence and the stopping criterion (`howard_mpi_step_ge`, `howard_mpi_rate`,
  `howard_mpi_converges`, `howard_mpi_stop`).
* **Expected utility** (§4.6.1): path sums as matrix powers (`sb_pathSum_eq`), (4.6.1), (4.6.3)
  and its solution (`eq_4_6_1`, `eq_4_6_3`, `eq_4_6_3_solution`, `sb_specRad_lt_one`,
  `sb_w_ge_one`).
* **Risk-sensitive preferences** (§4.6.2): the operator (4.6.5) is monotone, shifts constants,
  lies below `E` and tends to `E` as `σ ↑ 0` (`sb_R_monotone`, `sb_R_add_const`,
  `sb_R_le_expect`, `sb_R_tendsto`); the recursion (4.6.4) is a contraction (`eq_4_6_4`).
* **Costs of business cycles** (§4.6.3): (4.6.6)–(4.6.8) (`eq_4_6_6_lhs`, `eq_4_6_7`,
  `eq_4_6_8`), the i.i.d. closed forms (`sb_iid_w`, `sb_iid_rhs`, `eq_4_6_6_iid`,
  `sb_omega_exists`) and `Ω ≥ 0` (`sb_omega_nonneg`, `sb_jensen_rpow_neg`, `sb_jensen_rpow_le`).
* **Polynomial approximations** (§4.7): (4.7.2) (`eq_4_7_2`), optimal effort (4.7.3) with the
  corrected `p(a)` (`eq_4_7_3`, `pn_effort_foc`, `pn_effort_pos_iff`), Chebyshev polynomials and
  nodes (`eq_4_7_4`, `eq_4_7_6`, `pn_step4`) and the least-squares coefficients (4.7.7)
  (`eq_4_7_7`, `pn_ls_orth`).

All names are in the namespace `LS.PracticalDP`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Discrete](LSPracticalDP/Discrete.lean) | 12 | The discrete savings problem (4.2.1)–(4.2.3) and the bookkeeping (4.3.1)–(4.3.2) (LS §4.2–4.3, pp. 115–118) |
| [Howard](LSPracticalDP/Howard.lean) | 24 | Howard's algorithm (4.4.1)–(4.4.6), (4.5.1)–(4.5.2), modified policy iteration (LS §4.4–4.5.1, pp. 118–121) |
| [SampleBellman](LSPracticalDP/SampleBellman.lean) | 32 | Expected utility, risk-sensitive preferences, costs of business cycles (4.6.1)–(4.6.8) (LS §4.6, pp. 121–124) |
| [Polynomial](LSPracticalDP/Polynomial.lean) | 14 | Hopenhayn–Nicolini (4.7.2)–(4.7.3), Chebyshev polynomials (4.7.4)–(4.7.7) (LS §4.7, pp. 124–128) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
