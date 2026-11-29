# Source map: Ljungqvist and Sargent, Chapter 20 (Two Ramsey Problems Revisited)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 20, printed pages 857–869. All Lean names are in the namespace
`LS.RamseyRevisited`; names from Chapter 16 are in `LS.OptimalTaxation`. Chapter 20 has no
end-of-chapter exercises.

## §20.1 Introduction (p. 857)

| Source | Claim | Lean |
| --- | --- | --- |
| §20.1, p. 857 | Narrative: recursive formulations, state dimension | not formalised (narrative) |

## §20.2 The Lucas–Stokey economy (pp. 857–864)

| Source | Claim | Lean |
| --- | --- | --- |
| (20.2.1), p. 857 | Preferences | definitional; the period return is the argument `ret` of `crObj` |
| (20.2.2), p. 857 | Feasibility `n + ℓ = 1`, `c + g = n` | hypothesis `h202` of `eq_20_2_8`; built into `ret n s = u(n − g(s), 1 − n)` |
| (20.2.3), p. 858 | Government budget | not used separately (it is redundant given (20.2.4) and feasibility) |
| (20.2.4), p. 858 | Household budget | hypothesis `h204` of `eq_20_2_8`, `eq_20_2_13` |
| (20.2.5)–(20.2.6), p. 858 | Household first-order conditions | hypotheses `h205`, `h206` of `eq_20_2_8` |
| (20.2.7), p. 858 | Implementability (16.12.2) | reused: `LS.OptimalTaxation.eq_16_10_1` (hypothesis `hImpl` of `LS.OptimalTaxation.eq_16_12_8`) |
| (20.2.8), p. 859 | `x = u_c(n − g) − u_ℓn + β∑Πx′` | `eq_20_2_8` (via `LS.OptimalTaxation.eq_16_12_11`) |
| §20.2.2, p. 859 | Intertemporal delegation | not formalised (narrative); formalised through the two Bellman problems below |
| (20.2.9)–(20.2.10), p. 860 | Continuation Bellman equation and constraint | `crObj`, `crUB`, `crAttains`, `crBellmanUB`; closed-form instance `qi_bellmanUB`, `qi_attains` |
| fn 1, p. 860 | `x` in terms of current allocation and continuation `x′` | `eq_20_2_8` |
| (20.2.11), p. 861 | Policy functions `f`, `h` | arguments `f`, `h` of `crPlanU`; instance `qiN`, `qiX` |
| (20.2.12)–(20.2.13), p. 861 | Time-0 Bellman equation and constraint | `crUB` with `cons n = imp n s₀ − U_c(n)b₀`; `eq_20_2_13`; instance `qi_time0` |
| (20.2.14), p. 861 | Time-0 policy functions | definitional (the attaining choice in `crAttains`) |
| fn 2, p. 861 | Prescott (1977), Kydland–Prescott (1980) | not formalised (history of thought) |
| Remark, p. 862 | `V(x, s) = E∑βᵗu` along the plan | `crPlanU`, `crPlanTail`, `cr_value_along_plan`, `cr_remark_value`; instance `qi_remark` |
| (20.2.15), p. 862 | FOC for `x′(s′)` | `eq_20_2_15` (corrected sign, correction 1); core `cr_core_dir` |
| (20.2.16), p. 862 | FOC for `n` | `cr_foc_n`, `eq_20_2_16` (chain rule `cr_deriv_ret`, `cr_deriv_imp`; core `cr_core_n`); instance `qi_eq_20_2_16` |
| (20.2.17), p. 862 | `V_x(x′(s′), s′) = V_x(x, s) = Φ₁` | `eq_20_2_17` (equality of the two derivatives, proved; `= −Φ₁`, correction 1); instance `qi_envelope`; counterexample `qi_printed_sign_false` |
| (20.2.18), p. 862 | Time-0 FOC for `x′(s₁)` | `cr_foc_pair`, `eq_20_2_18` (corrected sign, correction 1) |
| (20.2.19), p. 862 | Time-0 FOC for `n₀` | `eq_20_2_19` |
| p. 862, cases (a)–(c) | Extra term vanishes iff `b₀ = 0`, `u_cc = u_cℓ`, `Φ₀ = 0` | `lr_special_cases`; case (b) in the instance `qi_time0` |
| pp. 862–863 | Otherwise the allocation at `t = 0` differs from `t ≥ 1` | `lr_time0_differs` |
| p. 863 | FOCs agree with (16.12.3) | `lr_agrees_16_12_4`, `lr_agrees_16_12_5` |
| §20.2.7, p. 863 | `Φ₀ = Φ₁` | `eq_20_2_20` (with `Φ₀ = −V_x(x₁, s₁)`) |
| (20.2.20), p. 863 | `V_x(xₜ, sₜ) = Φ₀` for `t ≥ 1` | `eq_20_2_20` (corrected sign, correction 1) |
| p. 863 | `V` concave ⇒ `xₜ` a function of `sₜ` | `cr_degenerate` with `cr_strictConcave_injOn` (needs strict concavity, correction 3; `cr_concave_not_injective`); instance `qi_deriv_injOn`, `qi_degenerate` |
| p. 863 | `x⃗` solves (16.12.14) given `Φ₀` | `lr_x_resolvent` |
| §20.2.8, pp. 863–864 | `u_c(sₜ)` time-invariant for `t ≥ 1` | `lr_time_invariant` (under the uniqueness of the root of (20.2.16), as in `LS.OptimalTaxation.lu_history_independent`) |
| p. 864 | Arrow prices time-invariant for `t ≥ 1`, different at `t = 0` unless `b₀ = 0` | `lr_arrow_prices`, `lr_arrow_price0_iff` |
| p. 864 | Incentive to manipulate prices; §16.13.4 illustration | not formalised (interpretation); see `LS.OptimalTaxation.sm_time_inconsistent` |

## §20.3 Recursive formulation of the AMSS model (pp. 864–868)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 865 | Government budget with transfers | not used separately (transfers set to zero as in the book) |
| (20.3.1), p. 865 | Household budget | hypothesis `h201` of `eq_20_3_2` |
| p. 865 | Household FOCs | hypotheses `heul`, `hl` of `eq_20_3_2` |
| (20.3.2), p. 865 | Budget with `R`, `τ` eliminated | `eq_20_3_2` |
| (20.3.3), p. 865 | Multiplied by `u_c` | `eq_20_3_3` |
| (20.3.4), p. 865 | `x = βbₜ₊₁Eu_c′ = u_c bₜ₊₁/R` | `eq_20_3_4` |
| (20.3.5), p. 865 | `u_c x₋/(βE₋u_c) = u_c c − u_ℓn + x` | `eq_20_3_5` |
| (20.3.6), p. 866 | Rearranged budget; measurability | `eq_20_3_6`, `ar_measurability` |
| fn 3, p. 866 | Marketable subspace (Duffie–Shafer) | not formalised (cross-reference) |
| (20.3.7), p. 866 | AMSS continuation Bellman equation | `arObj`, `arFeasible`, `arUB`, `arAttains` |
| (20.3.8), p. 866 | Implementability constraints | `arFeasible`; derivation `eq_20_3_8` |
| (20.3.9)–(20.3.10), p. 867 | Time-0 Bellman equation | `arTime0UB` (definition; the book makes no claim about it) |
| (20.3.11), p. 867 | `βV_x(x(s), s) = −μ(s)` | taken as the definition of `μ(s)` in `eq_20_3_12`, `ar_foc_n_ql` |
| (20.3.12), p. 867 | Envelope condition | `eq_20_3_12` |
| (20.3.13), p. 867 | `V_x` is a `Π̌`-martingale | `eq_20_3_13` (one-step identity, by perturbation); on the path space `tm_martingale` |
| fn 4, p. 867 | `Π̌` is a Markov matrix | `arTwist`, `ar_twist_nonneg`, `ar_twist_sum`; kernels `tm_isMarkov`, `tm_kernel_exists` |
| Remark, p. 868 | Quasi-linear: `V_x ≤ 0` martingale converges a.s. | `tm_converges` (via `LS.OptimalTaxation.am_doob`); `V_x ≤ 0` is a hypothesis |
| fn 5, p. 868 | Martingale convergence theorem | Mathlib `Submartingale.exists_ae_tendsto_of_bdd` through `LS.OptimalTaxation.am_doob` |
| p. 868 | `V_x → 0` a.s. when `gₜ` is perpetually random | beyond the text, deferred (AMSS `Ψ → 0`; see the brief) |
| p. 868 | Quasi-linear FOC `(1 + μ)(1 − u_ℓ) + μnu_ℓℓ = 0` | `ar_foc_n_ql`, `ar_eq_ql` |
| p. 868 | `μ(s) = −βV_x(x(s), x)` | typo, correction 2 (`ar_eq_ql` uses `(x(s), s)`) |
| p. 868 | `μ → 0` ⇒ `u_ℓ → 1 = u_c`, tax → 0 | `ar_tax_limit` |
| p. 868 | Assets finance expenditures; transfers | not formalised (interpretation) |
| Remark, p. 868 | `xₜ` depends on the history and on `b₀` | not formalised (descriptive); the history dependence is built into `tm_martingale` |
| Remark, p. 868 | No state-variable degeneracy in AMSS | not formalised (interpretive; needs a solved AMSS model) |

## §20.4 Concluding remarks (p. 869)

| Source | Claim | Lean |
| --- | --- | --- |
| §20.4, p. 869 | Narrative | not formalised (narrative) |

## Supporting results

| Lean | Content |
| --- | --- |
| `cr_core_dir`, `cr_core_n` | Perturbation lemmas behind the first-order and envelope conditions |
| `qiPhi`, `qiV`, `qiRet`, `qiImp`, `qiD`, `qiN`, `qiX`, `qi_primitives`, `qi_G_exists`, `qi_phi_ge`, `qi_phi_tangent`, `qi_hasDerivAt` | The closed-form instance `u = c − (1 − ℓ)²/2` |
| `tmExt`, `tm_frestrictLe_succ`, `tm_integral_eq_sum`, `tmMeasure`, `tmKernel`, `tm_measure_singleton`, `tm_tmKernel_real` | Path-space construction |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| AMSS `Ψ → 0` (p. 868: `V_x → 0` when `g` is perpetually random) | beyond the text, deferred |
| Existence, concavity and differentiability of `V(x, s)` in general | assumed by the book; stated as explicit hypotheses with a proved closed-form instance (`QuadraticInstance`), correction 4 |
| Equivalence of the sequence Ramsey problem with the two Bellman equations in general | not formalised in general (needs existence of `V` on the promised-value domain); the closed-form instance satisfies the Bellman equations and the remark |
