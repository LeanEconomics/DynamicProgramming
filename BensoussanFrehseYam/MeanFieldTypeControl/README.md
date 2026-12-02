# Bensoussan, Frehse and Yam, Chapter 4: The Mean Field Type Control Problems, in Lean

This is the `BensoussanFrehseYam/MeanFieldTypeControl` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 4 of Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type
Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited by printed pages. Run the
commands below from this directory. [Return to the library index](../../README.md).

Chapter 4 derives the HJB–FP system (4.12) of mean field type control as a necessary condition,
gives the policy-evaluation form of the cost and of its Gâteaux derivative (4.14)–(4.17), proves
the minimum property of the optimal feedback by spike variations (p. 20), derives a stochastic
maximum principle (4.19) and treats time inconsistency: the precommitment system (4.25)–(4.27)
and the equilibrium HJB equation (4.33)–(4.34). The finite-state forms of (4.4)–(4.7), (4.10),
(4.15) and the spike identity are imported from the tool project `FiniteStateMFG`. This project
proves, in that finite-state setting (level (a)), "(4.5) = (4.17)" and the spike limit `ε → 0`
(Grönwall for `m̄ − m = O(ε)`, second-order bounds, the pointwise minimality where the law is
positive); first variations of moment functionals and the Jensen-gap estimate (4.32) as pure
analysis; the maximum principle for `n = 1` (level (b)) as the Chapter 3 theorem applied to a
modified problem; the derivation of (4.33) from the book's expansions (level (b)); and, in a
scalar mean–variance instance, the closed-form precommitment and equilibrium systems with
`BFY.RiccatiODE` uniqueness, showing that the precommitment feedback depends on `x₀` and the
equilibrium feedback does not. Every hypothesis is shown satisfiable in a solved instance.
Printed errors are corrected, with a Lean counterexample to the `O(ε)` remainder of (4.32) and
the two displays after it (it must be `o(ε)`); the "`× tr`" of (4.19) and (4.21) is "`+ tr`";
"`g = f(x, ∫χm, v)`" in Example 4 is `g(x, ∫χm, v)`; and the departures are recorded in
[corrections](docs/corrections.md); the [source map](docs/source-map.md) locates every item. The
project depends on `FiniteStateMFG`, `MeanFieldGames`, `RiccatiODE` and (through
`MeanFieldGames`) `Framework` and `Monetarism` (LeanEconomics/MonetaryEconomics). The library
contains **57 theorems**.

* **First variations** (§4.1, §4.3–4.4, level (a)): the kernel of a moment functional
  (`var_moment_kernel`), the mean term of (4.24)–(4.25) (`eq_4_25_kernel`, `eq_4_25_source`,
  `eq_4_25_ham`), Example 4's mixed derivatives (`eq_4_21_dxdm`), `∂²f/∂m∂x ≠ ∂²f/∂x∂m`
  (`var_cross_ne`), differentiation of `E[k(X, x)]` in `x` (`var_integral_hasDerivAt`,
  `var_expect_hasDerivAt`).
* **Other approaches** (§4.1–4.2, level (a)): (4.16) and its solution (`oa_tildeCost`,
  `oa_tildeTerminal`, `eq_4_16`), "(4.5) = (4.17)" (`eq_4_17`), the minimum from the first-order
  condition under convexity (`eq_4_8`) and its failure without (`oa_convexity_needed`).
* **Dividing by `ε`** (§4.2, §4.4, level (a)/(b)): the limit step (`jg_nonneg_of_littleO`,
  `jg_avg_littleO`, `jg_spike_limit`), the `O(ε)` counterexample (`jg_bigO_insufficient`), a cubic
  Taylor bound (`jg_taylor3`), the Jensen-gap estimate (`eq_4_32`), collecting the expansions
  (`jg_collect`) and the equilibrium HJB equation (`eq_4_33_of_spike`).
* **The spike limit** (§4.2, p. 20, level (a)): laws of piecewise feedbacks (`sl_IsRLaw`,
  `sl_IsLaw.isRLaw`), the spike (`sl_spike`, `sl_spike_on`, `sl_spike_off`), the cost-difference
  identity (`sl_cost_difference`), Grönwall (`sl_deriv_bound`, `sl_gronwallBound_le`,
  `sl_gronwall`), second-order bounds (`sl_coord_le`, `sl_sum_abs_le`, `sl_off_bound`,
  `sl_on_bound`, `sl_ae_ne`), the minimum property (`sl_spike_min`, `sl_pointwise`), an instance
  (`sl_trivModel`, `sl_triv_isLaw`, `sl_triv_spike_min`) and the null-state counterexample
  (`sl_nullModel`, `sl_null_state`).
* **Maximum principle** (§4.3, level (b), `n = 1`): the MFTC HJB equation as an HJB equation
  (`mftc_model`, `mftc_lag`, `eq_4_12`), (4.19)–(4.20) (`eq_4_19`, `eq_4_20`, `eq_4_19_expect`),
  Example 4 (`eq_4_21`, `eq_4_22`) and a solved instance on a constructed Brownian motion
  (`mp_instModel`, `mp_inst_hjbSol`, `mp_inst_smpReg`, `mp_inst_smp_bmPath`).
* **Mean–variance** (§4.4, level (a), instance): `mv_ham`, the affine mean map
  (`eq_4_26_affine`), precommitment (`mv_w`, `mv_k`, `mv_u`, `mv_vpc`, `mv_psi`, `mv_w_pos`,
  `mv_w_deriv`, `eq_4_26_mv`, `eq_4_27_mv`, `mv_riccati_unique`), equilibrium (`mv_V`,
  `eq_4_33_mv`, `eq_4_34_mv`) and Remark 5 (`mv_remark5`).

All names are in the namespace `BFY.MeanFieldTypeControl`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Variations](BFYMeanFieldTypeControl/Variations.lean) | 8 | (4.1), (4.24)–(4.25), Example 4: first variations of moment functionals, `E[∂²H/∂x∂m]` (BFY §4.1, §4.3–4.4, pp. 15, 22–24) |
| [OtherApproaches](BFYMeanFieldTypeControl/OtherApproaches.lean) | 4 | (4.16), (4.5) = (4.17), (4.8) under convexity (BFY §4.1–4.2, pp. 17–19) |
| [JensenGap](BFYMeanFieldTypeControl/JensenGap.lean) | 8 | The limit step, `O(ε)` versus `o(ε)`, (4.32), the derivation of (4.33) (BFY §4.2, §4.4, pp. 20, 26–28) |
| [SpikeLimit](BFYMeanFieldTypeControl/SpikeLimit.lean) | 17 | The spike variation and its limit, finite-state (BFY §4.2, pp. 19–20) |
| [MaximumPrinciple](BFYMeanFieldTypeControl/MaximumPrinciple.lean) | 10 | (4.12), (4.18)–(4.22) for `n = 1` (BFY §4.1, §4.3, pp. 18, 21–23) |
| [MeanVariance](BFYMeanFieldTypeControl/MeanVariance.lean) | 10 | (4.23)–(4.34) and Remark 5 in a mean–variance instance (BFY §4.4, pp. 23–29) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
