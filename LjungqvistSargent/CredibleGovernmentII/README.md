# Ljungqvist and Sargent Chapter 25: Credible Government Policies II, in Lean

This is the `LjungqvistSargent/CredibleGovernmentII` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 25 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 25 studies Chang's (1998) model of money and a benevolent government. Competitive
equilibria are represented recursively through the promised marginal utility of money `θ`, and
credible policies through the pair `(w, θ)` of a continuation value and `θ`, with operators in
the style of Abreu, Pearce and Stacchetti. The library formalises the setting and the algebra of
(25.2.4)–(25.3.2), competitive equilibria and their compactness, the set `Ω` and the operator `B`
(self-generation, factorization, largest fixed point, compactness, the iterative algorithm), the
Bellman equations (25.3.3) and (25.6.1) with attainment of the maximum over infinite sequences,
recursive competitive equilibria and Ramsey plans, the value sets `S` and `S̃` with the operators
`D` and `D̃`, sustainable plans (with the Remark that continuations are sustainable), the
recursive representation (25.5.2) of credible policies, and footnote 8 (one-shot deterrence is
enough). Nine printed errors are corrected, including the inconsistent assumptions on `f`
(`f > 0` and `f″ < 0` on all of `ℝ`, with a Lean impossibility proof), the bracket in the Remark
on `CE_π⁰`, and `Ψ` in place of `χ` in the credibility condition. The example economy of §25.3.4
is shown to satisfy the continuity hypothesis. Figures and other numerical claims are listed as
not formalised in the [source map](docs/source-map.md); departures are in
[corrections](docs/corrections.md). The chapter has no exercises. The library contains
**127 theorems**.

* **Setting** (§§25.2–25.3): the economy and the sets `Π`, `X`, `E` (`Economy`), (25.2.4)
  (`eq_25_2_4`, `set_25_2_X`), (25.2.6) (`eq_25_2_6`), (25.3.1)–(25.3.2) (`eq_25_3_1`,
  `eq_25_3_2`, `eq_25_3_2_euler`), the parameter restrictions (`setting_params_iff`), and the
  impossibility of LS's assumptions on `f` (`setting_f_not_pos_strictConcave`).
* **Example** (§25.3.4): `ex`, its parameters and `X = [−6, 9]` (`ex_params`, `ex_XSet`),
  derivatives (`ex_up_deriv`, `ex_vp_deriv`, `ex_vp_mf`), `f(40) < 0` (`ex_f_neg`), and
  `Regular` (`ex_regular`).
* **Competitive equilibria** (§§25.4–25.6.1): `CE` (`ce_iff`), nonempty (`ce_nonempty`,
  `ce_constant_interior`), compact (`ce_isCompact`), continuations (`ce_shift`); `Ω` and
  `Γ(θ)` (`ce_omega_isCompact`, `ce_omega_nonneg`, `ce_gamma_isCompact`); `B`
  (`ce_B_selfGeneration`, `ce_B_factorization`, `ce_omega_largest`, `ce_B_isCompact`,
  `ce_B_iterate`); `CE_π`, `CE_π⁰` and the Remark (`remark_25_6_1`).
* **Ramsey problem** (§§25.3, 25.5, 25.6): values (`ram_V_rec`, `ram_V_continuousOn`), attainment
  (`ram_W_attained`, `ram_ramsey_attained`), Bellman equations (`eq_25_6_1`, `eq_25_3_3`),
  policies (`eq_25_3_5`), recursive CE (`eq_25_5_1`), (25.3.6) and (25.3.8) (`eq_25_3_6`,
  `eq_25_3_8`), the recursive Ramsey plan (`ram_plan_iterate`), telescoping
  (`ram_telescope_le`, `ram_telescope_eq`).
* **Value sets and `D`** (§25.6.2): `S = D(S)` (`vs_D_factorization`), self-generation
  (`vs_D_selfGeneration`), compactness (`vs_D_isCompact`, `vs_S_isCompact`), the Ramsey point
  (`vs_ramsey_point`), and the algorithm (`vs_D_start`, `vs_D_iterate`).
* **Sustainable plans and `D̃`** (§§25.5, 25.7): sustainable plans (`Economy.SP`,
  `sp_continuation`), (25.5.2) (`eq_25_5_2`), footnote 8 (`footnote_25_8`), `D̃`
  (`sp_Dt_iff`, `sp_Dt_selfGeneration`, `sp_Dt_factorization`, `sp_Dt_isCompact`), `S̃`
  (`sp_St_isCompact`, `sp_St_nonempty`, `sp_best_worst`), the algorithm (`sp_Dt_iterate`,
  `sp_Dt_iterate_from_S`) and recursive representations (`sp_recursive_representation`).

All names are in the namespace `LS.CredibleGovernmentII`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Setting](LSCredibleGovernmentII/Setting.lean) | 8 | The economy, (25.2.4)–(25.3.2), the assumptions on `f` (LS §§25.2–25.3, pp. 1060–1063) |
| [Example](LSCredibleGovernmentII/Example.lean) | 10 | The example economy of §25.3.4 (LS pp. 1066, 1077) |
| [Competitive](LSCredibleGovernmentII/Competitive.lean) | 37 | CE, `Ω`, `Γ(θ)`, the operator `B`, `CE_π`, `CE_π⁰`, the Remark (LS §§25.3.3, 25.4–25.6.1, pp. 1066, 1069–1075) |
| [Ramsey](LSCredibleGovernmentII/Ramsey.lean) | 21 | Values, (25.3.3)–(25.3.9), (25.5.1), (25.6.1), recursive Ramsey plans (LS §§25.3, 25.5, 25.6, pp. 1064–1073) |
| [ValueSets](LSCredibleGovernmentII/ValueSets.lean) | 20 | `S` and the operator `D`, (25.6.6)–(25.6.9) (LS §25.6.2, pp. 1075–1077) |
| [Sustainable](LSCredibleGovernmentII/Sustainable.lean) | 31 | Sustainable plans, (25.5.2), footnote 8, `S̃` and `D̃`, (25.7.1)–(25.7.5) (LS §§25.5, 25.7, pp. 1070–1081) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
