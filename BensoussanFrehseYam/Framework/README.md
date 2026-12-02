# Bensoussan, Frehse and Yam, Chapters 1–2: General Presentation of Mean Field Control Problems, in Lean

This is the `BensoussanFrehseYam/Framework` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapters 1 and 2 of Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field
Type Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited by printed pages. Run
the commands below from this directory. [Return to the library index](../../README.md).

Chapter 1 is a programme statement; Chapter 2 sets up the diffusion model (2.1)–(2.6) and defines
the mean field game (2.7)–(2.8) and the mean field type control problem (2.9)–(2.12). The project
states the two problems abstractly, with the stochastic differential equation replaced by a law
relation, proves that the optimal MFTC cost is at most the cost at any MFG equilibrium and that an
MFG equilibrium is a fixed point of best response composed with the law, and shows that the
finite-state model of the tool project `FiniteStateMFG` is an instance (its definitions and
theorems are imported, not re-proved). For a scalar state the diffusion model is formalised at
level (b) with the scalar SDE theory of `Monetarism`: the state equation is well posed for a
Lipschitz feedback and the cost is well defined under the growth condition, with an
Ornstein–Uhlenbeck instance on a constructed Brownian motion. The `n`-dimensional and
McKean–Vlasov theory is listed as out of reach in the [source map](docs/source-map.md). One
imprecision is corrected (the "differentiable" of (2.4) must be Lipschitz: `x sin x` is a
counterexample), and the departures are recorded in [corrections](docs/corrections.md). The project
depends on `FiniteStateMFG` and on `Monetarism` (LeanEconomics/MonetaryEconomics). The library
contains **38 theorems**.

* **Abstract definitions** (§2.2): the problem (`fw_Problem`), MFG (`fw_IsMFG`), MFTC
  (`fw_IsMFTC`), the book's functional form and (2.8), (2.11), (2.12) (`fw_ofLaw`, `eq_2_8`,
  `eq_2_11`, `eq_2_12`), MFTC cost ≤ MFG cost (`fw_mftc_le_mfg`), the fixed-point characterisation
  (`fw_isMFG_iff_mem_mfgMap`, `fw_isMFG_iff_bestResponse`), agreement without interaction
  (`fw_isMFG_iff_isMFTC_of_indep`) and a congestion example with a strict gap (`fw_toy_gap`).
* **Finite-state instance** (§2.2, level (a)): `fw_fsmProblem`, `fw_fsm_isMFG_iff`,
  `fw_fsm_isMFTC_iff`, `fw_fsm_mfgMap_eq`, `fw_fsm_mftc_le_mfg`, `fw_fsm_isMFG_iff_mem_mfgMap`,
  `fw_fsm_twoState_exists`.
* **The scalar diffusion model** (§2.1, level (b)): coefficient conditions (`fw_CoeffAssumptions`,
  `fw_FeedbackAssumptions`), well-posedness of (2.3) (`eq_2_3`), the law flow
  (`fw_lawFlow_existsUnique`, `fw_lawFlow_zero`), the cost (2.5) well defined under (2.6)
  (`eq_2_5`, `fw_runCost_intervalIntegrable`), the diffusion problem (`fw_diffProblem`,
  `fw_diff_mftc_le_mfg`) and the correction (`fw_xsin_not_lipschitz`, `fw_xsin_not_sdeCoeff`).
* **Ornstein–Uhlenbeck instance** (level (b)): `fw_ou_coeff`, `fw_ou_feedback`, `fw_ou_cost`,
  `fw_ou_adm`, `fw_ou_adm_bmPath`, `fw_ou_mfg_mftc`, `fw_ou_mfg_mftc_bmPath`.

All names are in the namespace `BFY.Framework`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Abstract](BFYFramework/Abstract.lean) | 12 | (2.7)–(2.12) abstractly, MFTC ≤ MFG, fixed point, the congestion example (BFY Ch 1, §2.2, pp. 1–9) |
| [FiniteState](BFYFramework/FiniteState.lean) | 6 | The finite-state model of `FiniteStateMFG` as an instance (BFY §2.2, pp. 8–9) |
| [Diffusion](BFYFramework/Diffusion.lean) | 11 | (2.1)–(2.6) for `n = 1`: well-posedness, law flow, cost, the (2.4) correction (BFY §2.1–2.2, pp. 7–9) |
| [DiffusionExamples](BFYFramework/DiffusionExamples.lean) | 9 | The Ornstein–Uhlenbeck / scalar LQ instance (BFY §2.1–2.2, pp. 7–9) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
