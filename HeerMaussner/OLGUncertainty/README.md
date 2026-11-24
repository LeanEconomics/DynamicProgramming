# Heer and Maußner Chapter 11: OLG Models with Uncertainty, in Lean

This is the `HeerMaussner/OLGUncertainty` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 11 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(627–724), including Appendices A.11–A.13 and the analytic parts of Problems 11.1–11.5. Run the
commands below from this directory. [Return to the library index](../../README.md).

Chapter 11 adds idiosyncratic and aggregate risk to the Auerbach–Kotlikoff OLG model: a
70-period economy with Tauchen productivity shocks, survival risk, a borrowing limit, endogenous
labour and lump-sum or Huggett–Ventura pensions, solved by value-function iteration and a grid
distribution; a 280-quarter economy solved by perturbation; and an OLG Krusell–Smith model. The
chapter has no numbered theorems; the derivations are formalised: the detrending of preferences
and budgets, accumulated earnings and the concave pension schedule, the labour closed form and its
clipping as the Kuhn–Tucker solution, the first-order and envelope conditions of Appendix A.12
(under an explicit differentiability hypothesis with proved instances, or by
Benveniste–Scheinkman under concavity), the Euler equation (11.36) and the labour condition
(11.38), the grid distribution with exact mean-preserving lotteries, accidental bequests, Tauchen
symmetry, Gaussian earnings and time aggregation of an AR(1), the cohort Gini (11.54), and
Algorithm 11.3.1 as a fixed point for a fixed simulated shock path. Simulation output, tables and
figures are listed as not formalised in the [source map](docs/source-map.md). Seventeen printed
errors are corrected, with Lean counterexamples to the stationary Euler equation (11.53b), the
corner test of p. 700, the age-ordered Gini (11.54), the Tauchen matrix (11.25), the bequest sum
(11.21), the order of `ω_K` and the Euler residual (11.60), as recorded in
[corrections](docs/corrections.md). The project depends on Chapter 10 (`HMOLGPerfectForesight`),
Chapter 16 (`HMDifferenceEquations`) and Miao's `IncompleteMarkets`. The
library contains **138 theorems**.

* **Preferences** (§11.2.1, A.11): homogeneity `u(Ac, 1 − l) = A^{γ(1−η)}u` (`cdUtil_homogeneous`),
  survival products (`survProb`), the detrended objective with `β̃ = β(1 + g_A)^{γ(1−η)}`
  (`appendix_11_detrended_objective`, `eq_11_2_detrended`), its recursion
  (`appendix_11_recursive`) and the IES of footnote 6 (`fn6_ies`).
* **Earnings and pensions** (§11.2.1, §11.2.3, A.12): (11.4) as an average (`eq_11_4_mean`),
  constancy in retirement (`fn8_retirement_constant`), (A.12.1d) (`eq_A_12_1d`), the pension
  schedule (11.26) as a minimum of affine pieces, concave and monotone (`eq_11_26_min`,
  `eq_11_26_concave`), and the grid spacing of p. 667 (`p667_spacing`).
* **The household** (§11.2.2, §11.3.2, §11.3.4): the stationary budget (`eq_11_14`), the last
  period (`eq_11_32`, `eq_11_33`), (11.35) (`eq_11_35`), clipped labour as the Kuhn–Tucker solution
  (`eq_11_35_constrained`, `eq_11_61a`) and Example 11.3.1's (11.52)–(11.53)
  (`eq_11_53b`, `eq_11_53b_printed_counterexample`).
* **Appendix A.12** (`Envelope`): (A.12.2)–(A.12.3) (`appendix_12_foc_c`, `appendix_12_foc_l`),
  the envelope condition (`appendix_12_envelope`, `appendix_12_envelope_concave`), (11.36) and
  (11.38) (`eq_11_36`, `eq_11_38`), the static condition (`appendix_12_static_labour`) and
  instances of the hypotheses (`appendix_12_instance_retiree`, `appendix_12_instance_pension`).
* **The cohort Gini** (11.54): the trapezoid identity (`gini_trapezoid_identity`), the Gini after
  sorting (`eq_11_54_sorted`) and the age-ordered counterexample.
* **Shocks** (§11.2.1, §11.3.3–11.3.4, A.13): Tauchen centro-symmetry
  (`hmTauchen_centrosymmetric`, `eq_11_25_printed_not_tauchen`), the grid of p. 641, log-normal
  earnings (`p640_lognormal_preserved`), time aggregation (`appendix_13_law`), footnote 71, and the
  two-state chains (`eq_11_58_cycle`, `eq_11_59_halves`).
* **Distribution** (§11.2.1–11.2.2): age shares (`eq_11_27`, `eq_11_28`), the lottery step
  (`cohortNext_mass`, `lottery_mean_exact`), bequests (`eq_11_21`) and aggregation.
* **Krusell–Smith for OLG** (§11.3.4): `(Z, K̃)` as aggregate state (`ks_olg_state_sufficient`),
  the dummy laws (`lawDummy_of_regimes`), the update and its fixed points (`ksOLGEquilibrium`,
  `ksOLG_damped_fixed_iff`, `ksOLG_fixed_point_of_exact`), `ω_K` (`p705_omegaK_*`), (11.60)
  (`eq_11_60_iff`) and the corner test (`p700_*`).
* **Problems**: annuities and bequests (Problem 11.1), the KORV technology and capital–skill
  complementarity (`problem_11_3_complementarity`), quarterly rates and Problem 11.5.

All names are in the namespace `HM.OLGUncertainty`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Preferences](HMOLGUncertainty/Preferences.lean) | 10 | (11.2)–(11.3), fn 6, the detrended objective (HM pp. 630–631, 715–717) |
| [Earnings](HMOLGUncertainty/Earnings.lean) | 15 | (11.4), fn 8, (A.12.1d), (11.26), p. 667 (HM pp. 632, 642, 667, 715–718) |
| [Household](HMOLGUncertainty/Household.lean) | 15 | (11.14), (11.19), (11.32)–(11.35), (11.52)–(11.53), (11.61a) (HM pp. 632–649, 675–679, 700) |
| [Envelope](HMOLGUncertainty/Envelope.lean) | 15 | Appendix A.12, (11.36), (11.38) (HM pp. 650, 665, 718–719) |
| [Gini](HMOLGUncertainty/Gini.lean) | 6 | (11.54) (HM p. 683) |
| [Shocks](HMOLGUncertainty/Shocks.lean) | 19 | (11.24)–(11.25), (11.57)–(11.59), fn 71, A.13 (HM pp. 640–641, 690, 695–698, 720) |
| [Distribution](HMOLGUncertainty/Distribution.lean) | 19 | (11.15)–(11.23), (11.27)–(11.30), (11.37), lotteries (HM pp. 636–655, 701–707) |
| [KrusellSmithOLG](HMOLGUncertainty/KrusellSmithOLG.lean) | 22 | Algorithm 11.3.1, (11.60)–(11.65), counts (HM pp. 673–708) |
| [Problems](HMOLGUncertainty/Problems.lean) | 17 | Problems 11.1, 11.3–11.5 (HM pp. 721–724) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
