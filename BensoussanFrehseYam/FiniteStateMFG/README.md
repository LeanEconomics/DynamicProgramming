# Finite-state mean field games, in Lean (BFY tool project)

This is the `BensoussanFrehseYam/FiniteStateMFG` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It is a
tool project, beyond the text, for Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field
Games and Mean Field Type Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited
by the book's printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

The book works with diffusions on `ℝⁿ`, a backward HJB equation and a forward Fokker–Planck
equation; much of that rests on PDE theory Mathlib does not have. This project builds the
finite-state continuous-time setting in which the book's general setup (Chapters 2–4 and 7) holds
fully: a controlled generator `Q(x, m, v)` depending on the population law, the Fokker–Planck
equation as a forward ODE `ṁ = mA(t)`, the HJB equation as a backward ODE, the verification
theorem (3.10), mean field game equilibria and mean field type control optima (2.7)–(2.12), the
HJB–FP system (3.11), the adjoint form of the Gâteaux derivative and the first-order condition
(4.5)–(4.7), the cost-difference identity of p. 20, Lasry–Lions uniqueness (proposal decision 6),
existence results, and the stationary problems of Chapter 7 ((7.1), (7.8), (7.12), (7.13)). Every
hypothesis is shown satisfiable in a two-state model. Ten departures from the book (the setting,
the admissible feedbacks, the Gâteaux derivative taken as a definition, the first-order condition
holding where the law charges the state, the regrouped spike identity, the scope of the existence
results) are recorded in [corrections](docs/corrections.md); the [source map](docs/source-map.md)
locates every item. The project depends on Sargent–Stachurski's `ContinuousTime` (intensity
matrices, the Kolmogorov equations, Proposition 10.2.3, continuous-time MDPs) and on
`SetValuedFixedPoints` (Brouwer, Kakutani). The library contains **105 theorems**.

* **ODE tools**: global existence on `[0, T]` for fields continuous in time and Lipschitz in the
  state, from Mathlib's local Picard–Lindelöf theorem with a clamp and Grönwall's inequality
  (`fsm_ode_exists`), uniqueness and the backward versions (`fsm_ode_unique`,
  `fsm_ode_exists_backward`, `fsm_ode_unique_backward`), and a sign lemma (`fsm_nonneg_of_deriv`).
* **The forward equation** (3.4): existence, uniqueness, conservation of mass, positivity and
  preservation of probability vectors (`fsm_fp_exists`, `fsm_fp_unique`, `fsm_fp_sum`,
  `fsm_fp_nonneg`, `fsm_fp_isDistribution`), and `m₀e^{tQ}` for a constant generator
  (`fsm_fp_const`).
* **The backward equation and duality** (4.14)–(4.15): existence, uniqueness, the identity
  `d/dt⟨m, u⟩ = ⟨r, u⟩ − ⟨m, c⟩` and the cost representation (`fsm_bw_exists`, `fsm_duality`,
  `fsm_cost_eq_initial`).
* **The model** (2.1)–(2.5), (3.5)–(3.7): controlled generators, Lagrangian, Hamiltonian, laws and
  costs (`fsm_Model`, `fsm_lag`, `fsm_ham`, `fsm_ham_eq_lag`, `fsm_IsLaw`, `fsm_cost`,
  `fsm_law_exists`).
* **The HJB equation and verification** (3.9)–(3.10): existence and uniqueness for a finite
  action set (`fsm_hjb_exists`, `fsm_hjb_unique`, `fsm_hjb_exists_feedback`) and the verification
  theorem against every feedback with a law (`fsm_verification`, `eq_3_10`).
* **Equilibrium** (2.7)–(2.12), (3.11): MFG and MFTC (`fsm_IsMFG`, `fsm_IsMFTC`), MFTC cost ≤ MFG
  cost (`fsm_mftc_le_mfg`), the HJB–FP system gives an equilibrium (`eq_3_11`), the fixed-point
  form (`fsm_isMFG_iff_mem_mfgMap`), and Lasry–Lions uniqueness of flows and values
  (`fsm_lasryLions`, `fsm_lasryLions_value`).
* **Mean field type control** (4.4)–(4.15), p. 20: the linearised equation and the adjoint
  (`fsm_IsLinFP`, `fsm_adjCost`), the Gâteaux expression through the adjoint (`eq_4_5`), the
  first-order condition (`eq_4_7`), envelope properties (`eq_4_10`, `fsm_envelope_q`), the cost
  representation (`eq_4_15`) and the cost-difference identity (`fsm_cost_difference`).
* **Stationary problems** (7.1)–(7.13): the resolvent law and its probability property
  (`fsm_resolventLaw_spec`, `fsm_resolventLaw_isDistribution`), (7.8) as a discounted occupation
  law (`eq_7_8`), value identities (`eq_7_13`, `eq_7_12`), discounted verification and existence
  of the stationary HJB solution (`fsm_stat_verification`, `fsm_stat_hjb_exists`), the system
  (`eq_7_1`), existence by Kakutani (`fsm_statMFG_exists`), stationary Lasry–Lions
  (`fsm_statLasryLions`) and invariant laws by Brouwer (`fsm_exists_invariant`).
* **Instances**: existence of an MFG equilibrium with uncontrolled dynamics
  (`fsm_mfg_exists_uncontrolled`), and a two-state model with an equilibrium that is unique, an
  optimal mean field type control and a stationary equilibrium (`fsm_twoState`,
  `fsm_twoState_mfg_exists`, `fsm_twoState_mfg_unique`, `fsm_twoState_mftc`,
  `fsm_twoState_statMFG_exists`).

All names are in the namespace `BFY.FiniteStateMFG`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ODE](BFYFiniteStateMFG/ODE.lean) | 13 | Global existence and uniqueness on `[0, T]`, time reversal, sign lemma |
| [Forward](BFYFiniteStateMFG/Forward.lean) | 21 | The simplex; the forward (Fokker–Planck) equation (3.4) |
| [Backward](BFYFiniteStateMFG/Backward.lean) | 8 | The backward equation, the duality identity, (4.15) |
| [Model](BFYFiniteStateMFG/Model.lean) | 8 | (2.1)–(2.5), (3.5)–(3.7): generators, Lagrangian, Hamiltonian, laws, costs |
| [HJB](BFYFiniteStateMFG/HJB.lean) | 12 | (3.9) existence and uniqueness, verification (3.10) |
| [Equilibrium](BFYFiniteStateMFG/Equilibrium.lean) | 8 | (2.7)–(2.12), (3.11), fixed-point form, Lasry–Lions |
| [MeanFieldTypeControl](BFYFiniteStateMFG/MeanFieldTypeControl.lean) | 10 | (4.4)–(4.15), envelope properties, the spike identity |
| [Stationary](BFYFiniteStateMFG/Stationary.lean) | 15 | (7.1)–(7.13), existence by Kakutani, Lasry–Lions, invariant laws |
| [Examples](BFYFiniteStateMFG/Examples.lean) | 10 | Existence with uncontrolled dynamics; the two-state model |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
