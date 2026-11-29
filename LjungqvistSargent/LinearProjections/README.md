# Ljungqvist and Sargent Appendix B: Linear Projections and Hidden Markov Models, in Lean

This is the `LjungqvistSargent/LinearProjections` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Appendix B of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Appendix B states the theory of linear least-squares projections and presents hidden Markov models
with their nonlinear (Bayes) filter. The projection theorems are proved for square-integrable
random vectors of any finite dimensions on a probability space, with `Σ_xx` invertible stated
explicitly, so that later chapters (time series, LQ control, the Kalman filter) can import them:
the linear projection exists, is unique and is given by (B.1.1) (Theorem B.1.1, by completing the
square), the normal equations and the orthogonality principle (Theorems B.1.2–B.1.3), and
additivity over orthogonal regressors (Theorem B.1.4). A concrete two-coin model shows that the
hypotheses are satisfiable. The hidden Markov material reuses Miao's `PartialInformation`
(hidden Markov chains and the filter), restated in the appendix's notation, with the recursion
`ρ̃(t+1) = diag(Q_j)P′ρ(t)`, `ρ(t+1) = ρ̃/⟨ρ̃, 1⟩`. Eight departures are recorded in
[corrections](docs/corrections.md): the unstated invertibility of `Σ_xx`, a stale cross-reference
("Theorem 21.3"), the index `n` for `h` in (B.1.2), and an ill-formed product in footnote 1, among
others. Jointly Gaussian projections are listed as beyond the text in the
[source map](docs/source-map.md). The library contains **54 theorems**.

* **Linear projections** (§B.1): Definition B.1.1 (`lp_mse`, `lp_IsLinearProjection`); completing
  the square (`lp_mse_decomp`, `lp_gap_eq_zero`); Theorem B.1.1 (`theorem_B_1_1`,
  `lp_isLinearProjection_proj`, `eq_B_1_1`); Theorem B.1.2 (`theorem_B_1_2`,
  `theorem_B_1_2_proj`); Theorem B.1.3 (`theorem_B_1_3`, `lp_proj_centered`); Theorem B.1.4
  (`theorem_B_1_4`, `lp_cov_diagonal`, `lp_scalar_isUnit`, `theorem_B_1_4_summands`); affine
  dependent variables (`lp_isLinearProjection_of_affine`, `lp_proj_of_affine`).
* **A concrete instance** (§B.1): two fair coins with `Σ_xx = I` (`lpex_cov`, `lpex_cov_isUnit`,
  `lpex_orthogonal`), the projection of `X₁ + 2X₂ + 3` (`lpex_projection`) and Theorem B.1.4
  (`lpex_theorem_B_1_4`).
* **Hidden Markov models** (§B.2): `E[x_{t+1} | x_t] = P′x_t` and the martingale-difference
  residuals (`hmm_state_condMean`, `hmm_state_mds`, `hmm_obs_condMean`, `hmm_obs_mds`,
  `hmm_markov`); footnote 1, corrected (`hmm_fn1_unit_outer`, `hmm_fn1_outer_mean`,
  `hmm_fn1_expansion`, `hmm_fn1_state_cov`, `hmm_fn1_obs_cov`).
* **Nonlinear filtering** (§B.3): footnote 2 (`hmm_fn2_joint`), the predictive likelihood
  (`hmm_predictive_lik`), Bayes' rule (`hmm_bayes_rule`), the recursion (`hmm_rhoTilde`,
  `hmm_filter_recursion`) and the filter as a probability vector (`hmm_filter_sum`,
  `hmm_filter_nonneg`).

All names are in the namespace `LS.LinearProjections`. The project depends on Miao's
`EconomicDynamics/PartialInformation`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [LinearProjection](LSLinearProjections/LinearProjection.lean) | 29 | Definition B.1.1, Theorems B.1.1–B.1.4 (LS §B.1, pp. 1385–1386) |
| [Example](LSLinearProjections/Example.lean) | 8 | A two-coin model satisfying the hypotheses of §B.1 (LS §B.1, pp. 1385–1386) |
| [HiddenMarkov](LSLinearProjections/HiddenMarkov.lean) | 17 | Hidden Markov models, footnotes 1–2, the nonlinear filter (LS §B.2–B.3, pp. 1387–1389) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
