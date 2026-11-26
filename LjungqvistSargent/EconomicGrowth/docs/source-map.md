# Source map: Ljungqvist and Sargent, Chapter 15

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 15, Economic Growth, printed pp. 631–659. Lean names are relative to
`LS.EconomicGrowth`. Departures from the book are in [corrections](corrections.md).

Reused from dependencies:
- **`Extensions/EulerTransversality`** (`DPExtensions.EulerTransversality`):
  `euler_tvc_sufficient` and `CatchingUp` give the optimality of every stationary balanced path
  (AK, one-sector, two-sector, Romer 1987 and 1990 planners, Rebelo), and `concave_tangent` gives
  the tangent-line inequalities.
- **HM `BasicModels`** (`HM.BasicModels`): `eq_A_2_7` shows that balanced growth forces
  constant-elasticity utility (`basics_bgp_needs_crra`).
- **AKMM `Growth`** is a declared dependency. Its continuous-time AK, Romer and planner results
  are analogues of §§15.4 and 15.6, but no discrete-time statement here is a special case of
  them. The discrete-time results are proved directly.

## §15.1–15.2 The economy (pp. 631–635)

| Source | Claim | Lean |
| --- | --- | --- |
| (15.2.1), p. 633 | CRRA utility, log at `σ = 1`; marginal utility `c^{−σ}` | `lsU`, `basics_lsU_hasDerivAt` |
| (15.2.1) | concavity (tangent-line inequality) | `basics_lsU_le`, `basics_rpow_tangent` |
| fn 1, p. 633 | `(c^{1−σ} − 1)/(1 − σ) → ln c` as `σ → 1` | not restated: AKMM `DynamicOptimization` `crra_tendsto_log` (a transitive dependency) |
| (15.2.2) | `F(K, X) = Xf(K/X)` | `crsF` |
| (15.2.3) | Euler's theorem `F = F₁K + F₂X` | `eq_15_2_3` |
| p. 633 | positive diminishing marginal products, Inada conditions | `Tech` (instance `cdTech`, `cdTech_f`) |
| (15.2.4), p. 634 | Inada on `F₁` ⇔ `f′ → ∞` at 0, `f′ → 0` at ∞ | `eq_15_2_4` |
| (15.2.5a,b) | `F₁ = f′(K̂)`, `F₂ = f(K̂) − f′(K̂)K̂` | `eq_15_2_5a`, `eq_15_2_5b` |
| (15.2.6)–(15.2.8) | rental rate, budget, Euler equation | used in `eq_15_2_9` |
| (15.2.9) | `(c_{t+1}/c_t)^σ = β[f′(K̂_{t+1}) + 1 − δ]` | `eq_15_2_9` |
| p. 635 | constant-elasticity preferences allow balanced growth (and only they) | `basics_bgp_needs_crra` |
| fn 2, p. 635 | finite utility iff `β(1 + µ)^{1−σ} < 1` (log: always) | `fn_2`, `fn_2_log`, `basics_gamma_lt` |
| p. 635 | fixed labour: right side of (15.2.9) → `β(1 − δ) < 1` | `exog_no_growth` |
| (15.2.10) | no-growth steady state, exists and unique | `eq_15_2_10` |
| p. 635 | closed form of ch. 5 (log, Cobb–Douglas, δ = 1) | not formalised here (Chapter 3/5 projects) |

## §15.3 Exogenous growth (pp. 635–636)

| Source | Claim | Lean |
| --- | --- | --- |
| (15.3.1), p. 636 | steady-state `K̂*` exists and is unique | `eq_15_3_1`, `basics_exists_unique_root` |
| p. 636 | `K̂*` rises with `β`, falls with `σ` and `δ` | `exog_cs_beta`, `exog_cs_sigma`, `exog_cs_delta` |
| p. 636 | competitive outcome Pareto optimal | `exog_bgp_optimal` (via `basics_tv_bound`, `basics_tv_sufficient`) |
| (15.3.2) | `w_t = F₂A_t` | `eq_15_3_2` |
| p. 636 | `r_tK_t + w_tL = F(K_t, A_tL)` | `exog_factor_exhaustion` |
| p. 636 | if `A` were paid, factor payments exceed output | `exog_A_factor_overpay`, `exog_wage_pos` |

## §15.4 Externality from spillovers (pp. 637–638)

| Source | Claim | Lean |
| --- | --- | --- |
| (15.4.1), p. 637 | `K̂ = 1`, constant growth from `t = 0`, no transition dynamics | `eq_15_4_1` |
| p. 637 | positive growth requires `β[f′(1) + 1 − δ] ≥ 1` (corrected: `>`) | `spill_growth_pos_iff`, `spill_printed_growth_false` |
| p. 638 | the agent's problem with the spillover given; equilibrium return `f′(1) + 1 − δ` | `spill_equilibrium` |
| (15.4.2) | social return `F₁ + F₂ = f(1)` | `eq_15_4_2` |
| p. 638 | planner's resource constraint `[f(1) + 1 − δ]K` | `spill_planner_resource` |
| (15.4.3) | planner growth; optimality of the AK path | `eq_15_4_3`, `basics_ak_optimal` |
| p. 637–638 | equilibrium not Pareto optimal; planner grows faster | `spill_planner_gt_equilibrium` |
| fn 3–4 | Arrow, Romer, Frankel | narrative, not formalised |

## §15.5 All factors reproducible (pp. 639–643)

| Source | Claim | Lean |
| --- | --- | --- |
| (15.5.1)–(15.5.2) | wage, human-capital Euler equation | used in `repro_returns_equal` |
| (15.5.3), p. 639 | equal net returns | `repro_returns_equal` |
| fn 5 | left side strictly increasing | `repro_lhs_strictMono`, `basics_wage_strictMono` |
| fn 5 | ranges over `(−∞, ∞)`, unique root | `eq_15_5_3` |
| fn 5 | all factors essential, `f(0) = 0` (Barro–Sala-i-Martin) | `fn_5` |
| fn 5 | the `g`-form `(1 + X̂)g′(X̂) − g(X̂)` | `fn_5_g` |
| (15.5.4), p. 640 | growth rate | `eq_15_5_4` |
| p. 640 | no transition dynamics; equilibrium Pareto optimal | `repro_bgp_optimal` |
| fn 6 | `F(K, X) = F̃(2K, 2X)` reproduces (15.4.3) | `fn_6` |
| p. 640 | Jones, Manuelli and Rossi (1993) | narrative, not formalised |
| (15.5.5a,b), p. 641 | two-sector technology | `ulH`, `ulG`, `ulF` |
| (15.5.6) | Euler equation with the Cobb–Douglas marginal product | `eq_15_5_6` |
| (15.5.7) | `C/K + K′/K = [(1 + µ)^σβ⁻¹ − (1 − α)(1 − δ)]/α` | `eq_15_5_7` |
| p. 641 | `C` grows with `K` | `ul_consumption_capital_same_rate` |
| p. 641–642 | `X` grows at `1 + µ` | `ul_human_capital_growth`, `ul_mpk_ratio` |
| (15.5.8), p. 642 | `1 + µ = 1 + A(1 − φ)` | `eq_15_5_8` |
| p. 642 | `p_t` constant | `ul_price_constant` |
| (15.5.9) | `1 + µ = [β(1 + A)]^{1/σ}` | `eq_15_5_9` |
| p. 642 | positive growth iff `β(1 + A) > 1` (book: `≥`) | `ul_growth_pos_iff` |
| p. 642 | feasibility `< 1 + A` ⇔ finite utility | `ul_feasible_iff_finite` |
| p. 642 | competitive equilibrium Pareto optimal | `ul_bgp_optimal`, `ul_cd_scale`, `basics_cd_supergradient` |
| p. 642–643 | Lucas's externality and time-endowment interpretation | narrative, not formalised |

## §15.6 Research and monopolistic competition (pp. 643–648)

| Source | Claim | Lean |
| --- | --- | --- |
| (15.6.1)–(15.6.2), p. 643 | symmetric allocations | `eq_15_6_2` |
| p. 643 | with `A_t = 1` a no-growth economy, IRS in three inputs | the steady state is `eq_15_2_10`; narrative |
| (15.6.3)–(15.6.4), p. 644 | wage and input price | `eq_15_6_3_4` |
| (15.6.5)–(15.6.6) | markup rule, elasticity `−(1 − α)⁻¹` | `eq_15_6_6` |
| (15.6.7a,b), p. 645 | monopoly price `(1 + R)/α`, quantity `Z_m` (global maximum) | `eq_15_6_7`, `rmZm`, `rm_max`, `rm_root_pow`, `rm_root_scale` |
| (15.6.8) | profit `Ω_m(R)` | `eq_15_6_8`, `rmOmegaM` |
| (15.6.9) | discounted profits `Ω_m/R` | `eq_15_6_9` |
| (15.6.10) | free entry `R_mκ = Ω_m(R_m)` | `eq_15_6_10` |
| p. 645 | `Ω_m` positive, strictly decreasing, convex | `rm_omega_props`, `rm_rpow_neg_convex`, `rm_ratio_rpow` |
| p. 645 | unique intersection `R_m` | `rm_unique_rate`, `rm_unique_root` |
| (15.6.11) | growth; condition `1 + R_m ≥ β⁻¹` (gives nonnegative growth) | `eq_15_6_11` |
| p. 645 | inputs grow at the rate of consumption | `rm_variety_consumption_same_rate` |
| fn 7 | no inventions if `1 + R_m < β⁻¹` | `fn_7` (constant-consumption interest `β⁻¹`: `eq_15_2_10`) |
| Fig. 15.6.1, p. 646 | `Ω_m`, `Ω_s`, `κR` at `α = .9`, `κ = .3`, `L = 1` | numerical figure, not formalised |
| p. 646 | positive scale effects | `rm_scale_effect` |
| (15.6.12), p. 647 | planner's `Z_s`, the per-input optimum; value `Ω_s` | `eq_15_6_12`, `rmZs`, `rmOmegaS`, `rm_output_scale` |
| (15.6.13)–(15.6.14) | planner's FOC ⇔ `R_sκ = Ω_s(R_s)` | `eq_15_6_13_14` |
| p. 647 | planner's balanced path optimal (symmetric allocations) | `rm_planner_optimal` |
| p. 647 | existence of `R_s` as for `R_m` | `rm_unique_root` (with `rm_omega_props`) |
| (15.6.15) | `Ω_m = α^{1/(1−α)}Ω_s` | `eq_15_6_15` |
| p. 647 | `R_s > R_m` | `rm_rs_gt_rm` |
| (15.6.16), p. 648 | `Z_m < Z_s ⇔ α(1 + R_s)/(1 + R_m) < 1`, and it holds | `eq_15_6_16` |

## §15.7 Growth in spite of nonreproducible factors (pp. 648–652)

| Source | Claim | Lean |
| --- | --- | --- |
| (15.7.1), p. 648 | Rebelo technology | `rebeloG`, `rebeloF` |
| (15.7.2), p. 649 | rental rate and relative price | `eq_15_7_2` |
| (15.7.3) | `1 + ρ(φ)` | `eq_15_7_3` |
| (15.7.4a,b) | price, consumption and value growth | `eq_15_7_4` |
| (15.7.5)–(15.7.7) | Euler equation ⇒ `(1 + ρ)^{1−α(1−σ)} = β(1 − δ + A)` | `eq_15_7_7` |
| (15.7.8a), p. 650 | positive growth (book: `≥ 1`) | `eq_15_7_8a` |
| (15.7.8b) | finite utility ⇔ `β(1 − δ + A)^{α(1−σ)} < 1` | `eq_15_7_8b` |
| p. 650 | unique equilibrium `φ ∈ (0, 1)` | `rebelo_unique_phi` |
| p. 650 | socially efficient | `rebelo_bgp_optimal` |
| p. 650 | without the externality growth must vanish | `rm90_no_growth_without_externality` |
| (15.7.9), p. 651 | `A_{t+1}/A_t = 1 + η(1 − φ)L` | `eq_15_7_9` |
| (15.7.10a,b) | `Z_m`, `Ω_m` with `φL` | `eq_15_7_10` |
| (15.7.11) | indifference ⇔ `φ = R_m/(αηL)` | `eq_15_7_11` |
| (15.7.12) | `1 + ηL − R_m/α` | `eq_15_7_12` |
| (15.7.13), p. 652 | unique solution iff `β(1 + αηL) > 1` | `eq_15_7_13` |
| p. 652 | scale effect | `rm90_scale_effect` |
| p. 652 | laissez-faire grows more slowly than the optimum | `rm90_planner_optimal`, `rm90_growth_below_optimum` |
| p. 652 | laissez-faire has a smaller quantity of each input: **false** | `rm90_inputs_printed_false`, `rm90_inputs_printed_false_optimal` |

## §15.8 Concluding remarks (pp. 652–654)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 652–654 | nonrival ideas, Benassy (1998), Schumpeterian models, scale-effect critiques | narrative, not formalised |

## Tools (beyond the text)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 638, p. 645 | the AK problem `c = ak − bk′` | `akG`, `akF`, `basics_ak_optimal` |
| p. 640 | supergradient of `Xf(K/X)` (joint concavity) | `basics_crs_supergradient` |
| p. 642 | supergradient of Cobb–Douglas | `basics_cd_supergradient` |
| p. 647 | the symmetric Romer (1987) planner in `(A, M)` | `rmG`, `rmF` |
| — | continuity of `f`, powers, the transversality limit along a balanced path | `basics_f_cont`, `basics_pow_rpow`, `basics_tvc_geometric` |

## Exercises (pp. 654–659)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 15.1(a), p. 654 | planner's interior first-order conditions | `exercise_15_1_a_static`, `exercise_15_1_a_euler`, `ex15_euler_of_localMax` |
| Ex 15.1(b) | steady state | `exercise_15_1_b` |
| Ex 15.1(c), p. 655 | steady-state `k`, `g` rise with `β` (Cobb–Douglas) | `exercise_15_1_c` |
| Ex 15.1(d) | `I/Y`, `G/Y` independent of `z` | `exercise_15_1_d` |
| Ex 15.2(a), p. 655 | steady state, `k/n` unique | `exercise_15_2_a` |
| Ex 15.2(b) | effect of `z` on employment and output (Cobb–Douglas) | `exercise_15_2_b_mrs`, `exercise_15_2_b`, `exercise_15_2_b_z`, `exercise_15_2_b_kappa` |
| Ex 15.2(c), p. 656 | effect of `g` on `k/n` and output per capita | `exercise_15_2_c` |
| Ex 15.3(a), p. 656 | formulation, state `(k_t, k_{t−1})` | `ex153G`, `ex153F` |
| Ex 15.3(b) | steady state exists, unique | `exercise_15_3_b` |
| Ex 15.3(c) | cycles: impossible with strictly concave `u`; an optimal cycle with linear `u` | `exercise_15_3_c_no_cycle`, `exercise_15_3_c_cycle`, `exercise_15_3_c_example`, `ex153Path` |
| Ex 15.4(a), p. 657 | planner's problem, utilisation rule | `exercise_15_4_a` |
| Ex 15.4(b) | steady state exists, unique | `exercise_15_4_bc`, `exercise_15_4_idle` |
| Ex 15.4(c) | full utilisation at the steady state | `exercise_15_4_bc` |
| Ex 15.4(d) | utilisation does not explain output differences | `exercise_15_4_d` |
| Ex 15.5(a), p. 657 | definition of competitive equilibrium | definitional: its conditions are the Euler equations and budgets used in (b)–(c) |
| Ex 15.5(b)(i), p. 658 | steady-state interest rate independent of `uᵢ` | `exercise_15_5_b_i` |
| Ex 15.5(b)(ii) | consumption mirrors initial capital | `exercise_15_5_b_ii` |
| Ex 15.5(c)(i)–(iii) | redistribution, transfers, public good | `exercise_15_5_c` (with `exercise_15_5_b_ii`) |
| Ex 15.6(a), p. 659 | second planner's Euler equation, steady state exists | `exercise_15_6_a` |
| Ex 15.6(a) | global convergence from every `k₀` | beyond the text, deferred (dynamics of an equilibrium with distorting taxes) |
| Ex 15.6(b) | new steady state after `τ′ < τ` | `exercise_15_6_b` |
| Ex 15.6(b) | the transition path | beyond the text, deferred (same reason) |
| Ex 15.6(c) | competitive income tax: effect on the interest rate | `exercise_15_6_c` |

The chapter has no Matlab or purely computational exercises.
