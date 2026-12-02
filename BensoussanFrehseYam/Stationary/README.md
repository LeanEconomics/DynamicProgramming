# Bensoussan, Frehse and Yam, Chapter 7: Stationary Problems, in Lean

This is the `BensoussanFrehseYam/Stationary` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 7 of Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type
Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited by printed pages. Run the
commands below from this directory. [Return to the library index](../../README.md).

Chapter 7 motivates stationary mean field games by infinite-horizon discounted control: the
equilibrium law is the discounted occupation measure of the optimally controlled state. The
project works at level (a) in the finite-state setting of the tool project `FiniteStateMFG`, which
already proves the stationary system (7.1), the occupation law (7.8), the value identities
(7.9)–(7.13), existence (Kakutani) and Lasry–Lions uniqueness; these are imported. New here: the
cost as a discounted integral of the law (7.6); the ergodic interpretation as an Abelian limit
`α → 0⁺` of the occupation law to the invariant law of an irreducible generator; the potential
game of §7.3, where the stationary system is the first-order condition of minimising
`⟨p_v, f_v⟩ + Φ(p_v)` (the Gâteaux derivative (7.17), proved through a resolvent identity); the
dual problem of controlling the HJB equation (Danskin's formula (7.27), the derivative of the HJB
solution (7.28), and (7.31)); and §7.4: the reduction of a player's cost by independence, the
Nash property (7.37), the mean of the occupation measures, a law of large numbers with rate
`1/√(N − 1)` for the others' occupation measure, and the limit (7.40). Two printed errors in
(7.29)–(7.30) (`αu` for `αũ`, `u_z` for `Du_z`) and a false claim in (7.19) (the first-order
condition holds only where the occupation law is positive; Lean counterexample) are corrected, and
the book's use of the strong law for a triangular array is replaced by a uniform rate, as recorded
in [corrections](docs/corrections.md); the [source map](docs/source-map.md) locates every item. The
diffusion statements are level (c). The project depends on `FiniteStateMFG`,
`NashApproximation` and Sargent–Stachurski's `ContinuousTime` (and, through `FiniteStateMFG`,
on `SetValuedFixedPoints`). The library contains **55 theorems**.

* **Set-up** (§7.1–7.2, (7.2)–(7.13)): the model with `g = g(x, v)` and an additive mean field
  term (`st_Model`, `st_toFsm`, `st_gen`, `st_lag`, `st_ham`, `eq_7_21`), the cost as a discounted
  integral of the law (`eq_7_6`), the occupation law solves (7.1) (`st_occupation_solves`), its
  positivity (`st_resolventLaw_pos`), uniqueness and stability of the stationary HJB solution
  (`st_hjb_unique`, `st_hjb_stability`).
* **Ergodic interpretation** (§7.1): the Abelian limit (`st_resolventLaw_tendsto`,
  `st_resolventLaw_tendsto_of_irreducible`), the ergodic cost (`st_ergodic_cost`), unique
  invariant laws of irreducible generators (`st_unique_invariant_of_irreducible`), the two-state
  instance (`st_twoState_tendsto`).
* **Potential games** (§7.3, (7.14)–(7.22)): the occupation law and the potential (`st_law`,
  `eq_7_15`, `st_potJ`), the adjoint (`st_adj`, `eq_7_18`), the Gâteaux derivative (`eq_7_17`,
  `st_law_sub`), the corrected first-order condition and its counterexample (`eq_7_19`,
  `st_eq_7_19_counterexample`), the optimiser as a stationary MFG equilibrium
  (`st_potential_isStatMFG`).
* **The dual problem** (§7.3, (7.23)–(7.31)): the conjugate (`st_conj`, `st_conj_eq`, `eq_7_24`),
  the controlled HJB equation and `K` (`st_IsHJB`, `st_hjb_exists`, `st_uz`, `st_K`), Danskin
  (`eq_7_27`), the derivative of `u_z` and the corrected linearisation (`eq_7_28`, `eq_7_29`),
  (7.30)–(7.31) (`eq_7_30`, `eq_7_31`), the critical point (`st_dual_isStatMFG`), the quadratic
  instance (`st_quadΦ_max`, `st_quadΦ_conj`).
* **`N` players** (§7.4, (7.32)–(7.40)): independence (`st_indep_expect`), the cost (`st_nCost`,
  `eq_7_34`), Nash (`eq_7_37`), (7.39) (`eq_7_39`), the mean occupation measure
  (`st_occupation_mean`), the law of large numbers with rate (`st_lln_rate`, `st_coupling_rate`,
  `st_coupling_tendsto`), the limit (`eq_7_40`).

All names are in the namespace `BFY.Stationary`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Setup](BFYStationary/Setup.lean) | 14 | (7.2)–(7.13): the model, (7.6), (7.21), the occupation law solves (7.1), HJB uniqueness and stability (BFY §7.1–7.2, pp. 59–61) |
| [Ergodic](BFYStationary/Ergodic.lean) | 7 | the ergodic interpretation: Abelian limit `α → 0⁺`, ergodic cost, irreducible generators (BFY §7.1, p. 59) |
| [Potential](BFYStationary/Potential.lean) | 9 | (7.14)–(7.22): potential games, the Gâteaux derivative, the corrected (7.19) (BFY §7.3, pp. 61–62) |
| [Duality](BFYStationary/Duality.lean) | 15 | (7.23)–(7.31): the conjugate, Danskin, the controlled HJB equation, the corrected (7.29) (BFY §7.3, pp. 62–63) |
| [NPlayer](BFYStationary/NPlayer.lean) | 10 | (7.32)–(7.40): independence, Nash, the law of large numbers with rate, the limit (BFY §7.4, pp. 64–66) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
