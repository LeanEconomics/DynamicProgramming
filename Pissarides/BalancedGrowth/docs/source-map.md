# Source map: Pissarides Chapter 3

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 3, Long-Run Equilibrium and Balanced Growth, printed pp. 67–91. Lean names are relative
to `Pissarides.BalancedGrowth`. Departures from the book are in [corrections](corrections.md).

Reused from dependencies. Pissarides Ch. 1 `LaborMarket` (`Pissarides.LaborMarket`):
`eq_1_19`, `eq_1_29`, `eq_1_31`, `capital_mpl`, `equilibrium_gap`, `equilibrium_gap_eq`,
`equilibrium_theta_exists`, `matching_ssUnemp`, `statics_u_anti`, `statics_v_mono`. Miao
`SearchAndMatching`: `jd_partial_homog_one`. AKMM `ContinuousTime` (`AKMM.ContinuousTime`):
`eq_9_31`, `mangasarian_exp_neg_tendsto`, `poisson_survival_memoryless`; through it
Sargent–Stachurski's `SargentStachurski.ContinuousTime.hasDerivAt_exp_mul` and
`eq_exp_of_hasDerivAt`, and EconomicGrowth's Solow1956 (`Solow1956.Neoclassical`):
`Technology`, `existsUnique_marginal_root`, `existsUnique_steadyState`, `golden_rule_maximizes`,
`rate_hasDerivAt`, `rate_neg_above`. AKMM's `mangasarian` (one state, concave utility of
consumption) does not cover the firm's two-state, linear-control problem, so the sufficiency
argument is reproved (`largefirm_mangasarian`). Considered, not needed (dropped): Pissarides Ch. 2
`JobDestruction` (the §3.5 model has no productivity distribution).

## Chapter introduction (pp. 67–68)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 67–68 | Overview of the chapter | narrative |

## §3.1 Large firms (pp. 68–70) — `LargeFirm`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.1)–(3.2), p. 68 | Employment dynamics, the firm's present value | `largefirm_profit`, `largefirm_mangasarian` |
| p. 68 | The firm takes `w` and `θ` as given; "consistent with profit maximization" | `largefirm_mangasarian` (sufficiency); necessity not formalised (no Pontryagin principle) |
| (3.3), (3.6), p. 69 | Euler condition for capital, `F₁ = r + δ` | `eq_3_3_6` |
| (3.4)–(3.5), (3.7), p. 69 | Costate and the condition for employment | `largefirm_costate`, `eq_3_7` |
| (3.8), p. 69 | Steady-state vacancies `V = λN/q(θ)` | `eq_3_8` |
| (3.9)–(3.11), p. 69 | Constant returns: `F = pNf(k)`, `F₁ = f′`, `F₂ = f − kf′` | `eq_3_9_11`, `largefirm_F1_ratio` |
| p. 69 | All firms choose the same `K/pN` | `largefirm_same_ratio` |
| (3.12)–(3.13), p. 70 | `f′(k) = r + δ` is (1.28); (3.13) is (1.30) | `eq_3_12_13` |
| (3.14), p. 70 | Aggregation gives the Beveridge curve (1.32) | `eq_3_14` |
| p. 70 | Adjustment cost `[pc/q(θ)](Ṅ + λN)`, linear, increasing in tightness | `eq_3_1_cost`, `largefirm_cost_mono` |
| p. 70 | Congestion externality (firms ignore the effect of their vacancies on `θ`) | narrative |
| Decision 6 | Optimality of the steady state / balanced path | `largefirm_mangasarian`, `largefirm_optimal_growth`, `largefirm_cd_support`, `largefirm_optimal_cd` |

## §3.2 Unemployment income (pp. 70–74) — `UnemploymentIncome`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 70–72 | Transfers indexed to wages; leisure valued by wealth | narrative |
| (3.15)–(3.17), p. 72 | `z = ζr(A + U)`, `rU`, `z` with `A = 0` | `eq_3_16_17` |
| (3.18), p. 72 | Wage proportional to `p` (corrected coefficient) | `eq_3_18`, `eq_3_18_assets`, `eq_3_18_printed_false` |
| p. 72 | The factor depends on `β`, `ζ`, `c`, `θ` (positively on `θ` and `ζ`, p. 73) | `income_wage_factor_mono` |
| (3.19)–(3.20), p. 72 | With nonhuman wealth (corrected (3.20)) | `eq_3_19_20`, `eq_3_20_printed_false` |
| p. 73 | Phelps: slow adjustment of wealth, persistent effects of productivity | `income_nonhuman_wealth` (with `A > 0`, `θ` rises with `p`); the dynamics of wealth are narrative |
| p. 73 | Higher `ζ`: higher wages, lower tightness, higher unemployment | `income_statics_zeta` |
| (3.21), p. 74 | Job creation with (3.18) (corrected) | `income_jc`, `eq_3_21`, `eq_3_21_printed_false` |
| p. 74 | Tightness independent of `p` | `income_theta_indep_p`, `income_system` |
| p. 74 | `z = ζp` gives a similar result | `income_zeta_p` |
| p. 74 | Temporary versus permanent shocks; recruitment cost `wc` instead of `pc` | narrative (not taken up in the text) |
| p. 74 | The system (1.29), (1.30), (3.18), (1.32); productivity shocks absorbed by wages | `income_system`, `income_jc_eq_gap`, `income_jc_strictAnti`, `income_jc_unique`, `income_jc_exists` |

## §3.3 Technological progress: the capitalization effect (pp. 75–77) — `Capitalization`, `LargeFirm`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.22), p. 75 | `p(t) = e^{gt}p₀` | `eq_3_22` |
| p. 75 | "The only form of technological progress consistent with balanced growth" | narrative (growth theory) |
| (3.23)–(3.24), p. 75 | Euler conditions with growth (corrected (3.24)) | `eq_3_24`, `eq_3_24_printed_iff`, `eq_3_3_6` |
| (3.25)–(3.26), p. 75 | Constant-`k` steady state | `eq_3_25_26` |
| p. 76 | Wages, capital and `K/N` grow at `g` | `capitalization_balanced_path` |
| p. 76 | (3.18) "as before" under growth | `capitalization_z_growth` |
| (3.27), p. 76 | Tightness condition (corrected) | `eq_3_27`, `eq_3_27_printed_false`, `capitalization_existsUnique` |
| p. 76 | Higher `g`: higher `θ`, wages, vacancies, lower unemployment | `capitalization_theta_g` |
| p. 76 | Optimality of the balanced path | `largefirm_optimal_growth`, `largefirm_optimal_cd` |
| p. 76 | Intuition (hiring costs now, profits later; Aghion–Howitt's name) | narrative |
| p. 76 | "It would also work if `r − g` decreased in `g` but not if `r − g` increased" | `capitalization_r_minus_g`, `capitalization_r_minus_g_counterexample` |

## §3.4 Endogenous capital and interest (pp. 77–82) — `SolowClosure`, `SolowSign`, `SolowCounterexample`, `RamseyClosure`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 77 | Small open economy; representative family | narrative |
| (3.28), p. 77 | Law of motion of `k` | `eq_3_28` |
| (3.29), p. 78 | Capital-market equilibrium | `eq_3_29` |
| (3.30), p. 78 | Job creation with `r = f′(k) − δ` | `eq_3_30` |
| pp. 78–79, Fig. 3.1 | `k < k₁`, maximal `θ` at `k₀` | `solow_KE_range` |
| (3.31)–(3.32), p. 79 | `k₀`, `k₁` | `eq_3_31_32` |
| p. 79 | "Capital stock must take a value between `k₀` and `k₁`" | `solow_KE_two_roots`, `solow_KE_stability` |
| p. 79, Fig. 3.2 | KE slopes down, JC slopes up | `solow_KE_strictAnti`, `solow_KE_slope`, `solow_mpl_strictMono`, `solow_JC_slope` |
| p. 79 | Single intersection | `solow_unique` (existence not formalised; see corrections) |
| p. 80 | Growth shifts KE left and JC up; at constant `r`, `θ` rises | `capitalization_theta_g` (constant `r`); `eq_3_36` (general) |
| (3.33), p. 80 | Classical case `∂k/∂g` | `eq_3_33`, `solow_classical_instance` |
| (3.34), p. 80 | Cobb–Douglas `∂k/∂g` | `eq_3_34` |
| (3.35), p. 80 | `∂r/∂g = α/s` | `eq_3_35` |
| p. 80 | Plausible values give `α/s > 1`, `r − g` rises, `θ` falls | `solow_classical_exceeds_unity`, `solow_classical_theta` |
| (3.36), p. 80 | Sign of `∂θ/∂g` (corrected) | `eq_3_36_linear`, `solow_cramer`, `solow_corrected_form`, `eq_3_36`, `eq_3_36_printed`, `eq_3_36_printed_counterexample` (with `solowcex_A`, `solowcex_B`, `solowcex_C`, `solowcex_Y`, `solowcex_G`, `solowcex_root`, `solowcex_derivs`) |
| p. 80 | First term negative; second denominator negative | `eq_3_36` (hypotheses), `solow_growth_lowers_theta` |
| (3.37), p. 80 | The sum in terms of `r` | `eq_3_37` |
| p. 81 | The plausible values satisfy (3.31)–(3.32) and give 0.0145 | `solow_plausible_values`, `solow_plausible_range` |
| p. 81 | Hence a negative effect of growth | `solow_plausible_negative`, `solow_growth_lowers_theta` |
| p. 81 | "A positive effect ... is within the range of feasible parameter values" | `solow_positive_effect`, `eq_3_36_printed_counterexample` |
| (3.38)–(3.39), p. 81 | Ramsey consumers: `r = γg + ρ` | `eq_3_38_39` |
| (3.40), p. 81 | `f′(k) = γg + ρ + δ` | `eq_3_40` |
| p. 81 | (3.30) gives `θ` | `ramsey_existsUnique` |
| p. 81 | `∂r/∂g = γ` | `ramsey_dr_dg` |
| p. 81 | `γ ≥ 1` sufficient for a negative effect | `ramsey_gamma_ge_one` |
| (3.41), p. 81 | `∂θ/∂g` (corrected) | `eq_3_41`, `ramsey_instance`, `eq_3_41_printed_false` |
| p. 82 | `γ < 1` can still give a negative effect; small `γ` a positive one | `ramsey_gamma_threshold` |
| p. 82 | Summary; endogenous growth; empirical question | narrative |

## §3.5 Creative job destruction (pp. 82–89) — `CreativeValues`, `CreativeEquilibrium`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 82–83 | Disembodied progress with idiosyncratic shocks: discount rate `r − g` | narrative (the Ch. 2 model with `r − g`, not repeated in the text) |
| pp. 83–84 | Embodied technology, vintages | narrative |
| (3.42)–(3.45), p. 84 | Asset equations | hypotheses of `eq_3_48`, `eq_3_49` |
| (3.46)–(3.47), p. 84 | Nash sharing; sharing holds for capital gains | `eq_3_47_gains` |
| (3.48), p. 84 | Wage equation (corrected) | `eq_3_48`, `eq_3_48_printed_false` |
| p. 85 | Wages grow in a job, slower than in new jobs; profits turn negative; wage jump on moving | `creative_wages` |
| (3.49), p. 85 | Job value equation | `eq_3_49` |
| (3.50), p. 85 | Integrated value | `creative_value`, `eq_3_50_solves`, `eq_3_50_integrate` |
| p. 85 | Optimal life; dynamic consistency | `eq_3_51` |
| (3.51), p. 85 | First-order condition | `eq_3_51` |
| p. 85 | `J(τ, τ + T) = 0`; `w(τ, τ + T) = p(τ)`; beyond `τ + T` wages exceed the product | `eq_3_51`, `creative_wages` |
| (3.52), p. 86 | Optimal life in terms of `θ` | `eq_3_52` |
| p. 86 | Life falls with `θ`, `g`, `ζ`, `β` | `creative_life_mono` |
| (3.53), p. 86 | Free entry | `eq_3_53` |
| (3.54), p. 86 | Value of a new job (corrected limits) | `creative_J0`, `eq_3_54`, `eq_3_54_printed_false` |
| p. 86 | `J⁰` locally independent of `T` (envelope) | `creative_J0_max`, `creative_envelope` |
| p. 86 | `J⁰` decreases in `θ` and `g` | `creative_J0_anti` |
| (3.55), p. 86 | Job creation condition | `eq_3_55` |
| p. 87 | (3.52) and (3.55) uniquely solved | `creative_exists`, `creative_unique` |
| p. 87, Figs. 3.3–3.4 | JD slopes down, JC vertical; shifts | `creative_life_mono`, `creative_J0_anti`, `creative_statics_g` |
| (3.56)–(3.57), p. 87 | Substitution of (3.52) into (3.54)–(3.55) | `creative_L`, `eq_3_56_57` |
| p. 88 | LHS of (3.57) increasing in `T` and `g`; `T` falls with `g` | `creative_L_mono`, `creative_L_lt`, `creative_statics_g` |
| p. 88 | Tightness falls with `g` | `creative_statics_g` |
| p. 88 | Contrast with disembodied progress | narrative |
| (3.58), p. 88 | Job creation flow | `eq_3_58_59` (hypothesis `C = θq(θ)u` in `eq_3_60`) |
| (3.59), p. 89 | Job destruction flow; survival `e^{−λT}` | `creative_survival`, `eq_3_58_59` |
| (3.60), p. 89 | Generalised Beveridge curve | `eq_3_60`, `creative_steady_flows` |
| p. 89 | Lower `T` raises `u`; faster growth raises unemployment | `creative_unemployment`, `creative_statics_g` |
| p. 89 | Diagram as Fig. 2.2, points A and B | narrative |

## §3.6 Notes on the literature (pp. 89–91)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 89–91 | Literature | narrative |

No item of this chapter is listed in the proposal as beyond the text and deferred.
