# Heer and Maußner Chapter 2: Perturbation Methods, Framework and Tools, in Lean

This is the `HeerMaussner/PerturbationTools` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 2 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), printed pp. 79–117, with
Appendices A.3–A.4 and Problems 2.1–2.4, cited by printed pages. Run the commands below from this
directory. [Return to the library index](../../README.md).

Chapter 2 sets up the perturbation approach: the order of an approximation, the implicit function
theorem and the linearised Ramsey model with its saddle path, the stochastic linear-quadratic
model, the canonical DSGE model, chain rules for composite functions in tensor and matrix form,
certainty equivalence of the first-order solution, and numerical, symbolic and automatic
differentiation. Formalised: the Ramsey Jacobian, its eigenvalues `0 < λ₁ < 1 < λ₂`, an explicit
Schur factorisation and the policies (2.9); the DARE, the Bellman equation of the LQ model and the
convergence of the Riccati iteration (via Miao); the canonical model (2.21), its moments
`Σ_η = ΩΩᵀ` and the third-moment tensor `S`; the chain rules (2.27)–(2.29a) and the matrix chain
rules (2.34), (2.35) (Binning's Theorem 1) and (2.38) in a reusable Kronecker layout for
Chapter 3; the certainty-equivalence results (2.32a) and (2.32b) for the general model; and the
exactness of
forward-mode automatic differentiation for Table 2.1. Twelve printed errors are corrected, with
Lean counterexamples to the sign of the Riccati term in Appendix A.3, the printed power rule of
automatic differentiation, the product formula for third moments and footnote 14's account of
rank deficiency, as recorded in [corrections](docs/corrections.md). The project depends on
`HMBasicModels`, `HMFunctionApproximation` and on Miao's `LinearQuadratic` and
`RationalExpectations`. The library contains **140 theorems**.

* **Order of approximation** (§2.2–§2.3.1): definition (2.1) (`IsApproxOrder`), tangents
  (`approx_tangent_iff`), the Lagrange error (`approx_error_lagrange`), Taylor polynomials
  (`approx_taylor_order`), the implicit slope (`slope_implicit`) and stable linear difference
  equations (`linear_deviation_tendsto`, `linear_level_tendsto`).
* **The Ramsey model** (§2.3.2): (2.6) (`eq_2_6_partials`, `eq_2_6`), determinant, trace and
  characteristic polynomial (`ramsey_det`, `ramsey_trace`, `ramsey_charpoly`), Figure 2.1
  (`ramsey_phi_iff`, `ramsey_phi_min`), the saddle-point property (`ramsey_eigenvalues`,
  `ramsey_root_cases`), Schur and (2.7)–(2.9) (`ramsey_schur`, `eq_2_7`, `eq_2_8a`, `eq_2_9a`,
  `eq_2_9b`, `ramsey_policy_linear`) and the IFT route (2.11) (`ramsey_first_order_system`,
  `eq_2_11`, `eq_2_11_stable_root`).
* **The stochastic LQ model** (§2.4, App. A.3): (2.14) (`eq_2_14`), `E εᵀPε = tr(PΣ)`
  (`eq_A_3_trace`), (2.17) (`eq_2_17`), the first-order condition (2.18) (`eq_2_18`), (A.3.4)
  (`eq_A_3_4`), the Bellman equation with DARE (2.19) (`eq_2_18_2_19`, `eq_2_15`), the constant
  `d` (`eq_2_19_d`), Riccati convergence (`lq_riccati_iteration_converges`), certainty
  equivalence (`lq_certainty_equivalence`) and the printed sign error (`eq_A_3_printed_false`).
* **The canonical model** (§2.5–§2.6.1): (2.20) and (1.65) (`eq_2_20_stationary`), (2.21) and
  (2.25) (`CanonicalModel`, `canonComposite`, `IsCanonSolution`), (2.24) (`eq_2_24`),
  `Σ_η = ΩΩᵀ` (`eq_2_21_cov`), square roots (`omega_spectral`, `omega_sqrt`), (2.21e)–(2.22b)
  (`eq_2_21e`, `eq_2_22b`, `eq_2_22_S_zero`, `eq_2_22_third_moments_zero`) and the stable VAR
  (`canon_var_stable_iff`, `canon_var_lyapunov`).
* **Chain rules** (§2.6.2–§2.6.3): (2.27)–(2.29a) (`eq_2_27`, `eq_2_28`, `eq_2_29a`), Young's
  theorem (`young_two`, `young_three`), the layouts (2.33), (2.36), (2.37) (`crJac`, `crHess`,
  `crThird`, `crJacTilde`, `crHessTilde`) and the matrix rules (`eq_2_34`, `eq_2_35`, `eq_2_38`).
* **Certainty equivalence** (§2.6.2, App. A.4): the `σ`-system (`ce_sigma_system_E`,
  `ce_sigma_system`), (2.32a) (`eq_2_32a`), footnote 14 (`ce_footnote14_split`,
  `ce_footnote14_singular`, `ce_sigma_not_forced`), the `h_{wσ}` system and (2.32b)
  (`ce_dir_zero`, `ce_sigma_w_system`, `eq_2_32b`) and the conclusion of (2.32c)
  (`eq_2_32c_of_system`).
* **Computing derivatives** (§2.6.4): central differences (`central_diff_error`,
  `central_diff_bound`), the symbolic derivatives of (2.40) (`eq_2_40_partials`), dual numbers
  (`ad_add`, `ad_sub`, `ad_mul`, `ad_pow`, `ad_pow_printed_false`) and Table 2.1 (`table_2_1`,
  `table_2_1_exact`).
* **Problems 2.1–2.4** (`problem_2_1_steady_state`, `problem_2_1_jacobian`, `problem_2_1_Kbar`,
  `problem_2_1_fixed`, `problem_2_1_stuck`, `problem_2_2`, `problem_2_3_sufficient`,
  `problem_2_3_necessary`, `problem_2_4_expectation`).

All names are in the namespace `HM.PerturbationTools`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Approximation](HMPerturbationTools/Approximation.lean) | 6 | (2.1), Taylor approximations, the implicit slope, (2.2) (HM §2.2–§2.3.1, pp. 80–82) |
| [Ramsey](HMPerturbationTools/Ramsey.lean) | 25 | (2.3)–(2.11): Jacobian, eigenvalues, Schur, policies (HM §2.3.2, pp. 82–88) |
| [LQ](HMPerturbationTools/LQ.lean) | 27 | (2.12)–(2.19), App. A.3, Riccati iteration (HM §2.4, pp. 88–91, 111–112) |
| [Canonical](HMPerturbationTools/Canonical.lean) | 18 | (2.20)–(2.25), moments of the innovations, the VAR (HM §2.5–§2.6.1, pp. 92–97) |
| [ChainRules](HMPerturbationTools/ChainRules.lean) | 27 | (2.27)–(2.29a), (2.33)–(2.38), Young's theorem (HM §2.6.2–§2.6.3, pp. 98–106) |
| [CertaintyEquivalence](HMPerturbationTools/CertaintyEquivalence.lean) | 15 | (2.30)–(2.32), footnote 14, App. A.4 (HM pp. 100–102, 113–114) |
| [AutoDiff](HMPerturbationTools/AutoDiff.lean) | 12 | Central differences, (2.40), dual numbers, Table 2.1 (HM §2.6.4, pp. 106–110) |
| [Problems](HMPerturbationTools/Problems.lean) | 10 | Problems 2.1–2.4 (HM pp. 115–117) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
