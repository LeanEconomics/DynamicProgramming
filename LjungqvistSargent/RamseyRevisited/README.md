# Ljungqvist and Sargent Chapter 20: Two Ramsey Problems Revisited, in Lean

This is the `LjungqvistSargent/RamseyRevisited` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 20 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 20 writes two Ramsey problems from Chapter 16 recursively: the Lucas–Stokey economy with
complete markets and the Aiyagari–Marcet–Sargent–Seppälä (AMSS) economy with a risk-free bond
only. The state is promised marginal-utility-scaled debt `x = u_c b`. The library derives the
state recursion (20.2.8) and the AMSS recursions (20.3.2)–(20.3.8). It sets up the
continuation and time-0 Bellman problems and proves their first-order and envelope conditions by
perturbation, with no Lagrange multiplier theorem. In the Lucas–Stokey economy, `V_x` is constant
along a Ramsey plan (20.2.20), so `xₜ` is a function of `sₜ` when `V_x(·, s)` is injective. The
time-0 condition carries an extra term, which vanishes exactly in the three special cases (a)–(c).
In the AMSS economy, `V_x` is a martingale under the twisted kernel `Π̌` (20.3.13).
On the path space (Ionescu-Tulcea), `V_x` converges almost surely when `V_x ≤ 0`; with
quasi-linear utility, the labour tax tends to zero once the multiplier does. The book assumes
that the value function exists, is concave and is differentiable. Here these are explicit
hypotheses, and a closed-form instance (`u = c − (1 − ℓ)²/2`) satisfies all of them. The
instance also shows that the printed envelope sign is wrong: with the book's own multiplier
convention, `V_x = −Φ`, not `+Φ`. This and the other departures (a typo in the quasi-linear
remark, strict versus weak concavity for degeneracy, the regularity assumptions) are recorded
in [corrections](docs/corrections.md); every book item is located in the
[source map](docs/source-map.md). The project builds on Chapter 16 (`LSOptimalTaxation`: the
Lucas–Stokey budget and resolvent, the AMSS Doob theorem). The library contains
**63 theorems**.

* **The Lucas–Stokey state** (§20.2.1, §20.2.6–§20.2.8): (20.2.8) and (20.2.13) (`eq_20_2_8`,
  `eq_20_2_13`), the special cases (a)–(c) (`lr_special_cases`), the time-0 allocation differs
  (`lr_time0_differs`), time invariance for `t ≥ 1` (`lr_time_invariant`), Arrow prices
  (`lr_arrow_prices`, `lr_arrow_price0_iff`), agreement with (16.12.4)–(16.12.5)
  (`lr_agrees_16_12_4`, `lr_agrees_16_12_5`) and the resolvent (`lr_x_resolvent`).
* **Continuation Ramsey planners** (§20.2.3–§20.2.7): the Bellman problems (`crUB`, `crAttains`,
  `crBellmanUB`), the perturbation lemmas (`cr_core_dir`, `cr_core_n`), (20.2.15)–(20.2.19)
  corrected (`eq_20_2_15`, `eq_20_2_17`, `cr_foc_n`, `eq_20_2_16`, `cr_foc_pair`,
  `eq_20_2_18`, `eq_20_2_19`), the chain rule (`cr_deriv_ret`, `cr_deriv_imp`), (20.2.20) and
  degeneracy (`eq_20_2_20`, `cr_degenerate`, `cr_strictConcave_injOn`,
  `cr_concave_not_injective`), the remark on p. 862 (`cr_value_along_plan`, `cr_remark_value`).
* **A closed-form instance** (§20.2.4–§20.2.7): `G = (I − βΠ)⁻¹g` (`qi_G_exists`), the Bellman
  equation (`qi_bellmanUB`, `qi_attains`), the derivative and injectivity (`qi_hasDerivAt`,
  `qi_deriv_injOn`), (20.2.16) and `V_x = −Φ` (`qi_eq_20_2_16`, `qi_envelope`), case (b)
  (`qi_time0`), degeneracy (`qi_degenerate`), the remark (`qi_remark`) and the counterexample
  to the printed sign (`qi_printed_sign_false`).
* **AMSS recursively** (§20.3.1–§20.3.4): (20.3.2)–(20.3.8) (`eq_20_3_2`, `eq_20_3_3`,
  `eq_20_3_4`, `eq_20_3_5`, `eq_20_3_6`, `eq_20_3_8`, `ar_measurability`), the Bellman problem
  (`arUB`, `arAttains`, `arTime0UB`), the twisted kernel (`arTwist`, `ar_twist_nonneg`,
  `ar_twist_sum`), (20.3.12)–(20.3.13) (`eq_20_3_12`, `eq_20_3_13`), the quasi-linear condition
  and the tax limit (`ar_foc_n_ql`, `ar_eq_ql`, `ar_tax_limit`).
* **The path-space martingale** (§20.3.4): the one-step identity is a martingale under
  `trajMeasure` (`tm_martingale`), finite kernels (`tm_integral_eq_sum`, `tm_isMarkov`,
  `tm_kernel_exists`) and almost-sure convergence of `V_x` (`tm_converges`).

All names are in the namespace `LS.RamseyRevisited`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [LucasStokeyState](LSRamseyRevisited/LucasStokeyState.lean) | 10 | (20.2.8), (20.2.13), time inconsistency (LS §20.2, pp. 857–864) |
| [ContinuationRamsey](LSRamseyRevisited/ContinuationRamsey.lean) | 17 | Bellman problems, (20.2.15)–(20.2.20), degeneracy, remark (LS §20.2.3–§20.2.7, pp. 860–863) |
| [QuadraticInstance](LSRamseyRevisited/QuadraticInstance.lean) | 14 | Closed-form continuation value, printed-sign counterexample (LS §20.2.4–§20.2.7, pp. 860–863) |
| [AMSSRecursive](LSRamseyRevisited/AMSSRecursive.lean) | 14 | (20.3.1)–(20.3.13), the quasi-linear remark (LS §20.3, pp. 864–868) |
| [TwistedMartingale](LSRamseyRevisited/TwistedMartingale.lean) | 8 | Path-space martingale and almost-sure convergence (LS §20.3.4, pp. 867–868) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
