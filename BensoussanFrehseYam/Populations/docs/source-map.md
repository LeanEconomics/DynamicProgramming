# Source map: Populations (Chapter 8)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 8 (Different Populations,
pp. 67–87). Page numbers are the printed pages; every formula used was read from the page images.
Lean names are relative to `BFY.Populations` unless qualified. Levels follow the proposal
(decision 3): (a) fully, in a setting where the mathematics exists (finite-state continuous-time
chains, discrete-time `N`-player games, the linear quadratic coefficient algebra); (b) the book's
diffusion setting under explicit hypotheses; (c) out of reach, with the missing mathematics named.
The chapter has no exercises. Departures and printed errors are in [corrections](corrections.md).

Reused from dependencies (imported, not re-proved). `BFYFiniteStateMFG` (`BFY.FiniteStateMFG`):
`fsm_Model`, `fsm_lag`, `fsm_ham`, `fsm_ham_eq_lag`, `fsm_IsLaw`, `fsm_runCost`, `fsm_cost`,
`fsm_IsMFG`, `fsm_mfgMap`, `eq_3_10`, `fsm_law_exists`, `fsm_hjb_exists`, `fsm_hjbField`,
`fsm_IsLaw.isDistribution`, `fsm_IsLaw.of_rates_indep`, `fsm_IsLaw.of_uncontrolled`,
`fsm_runCost_sep`, `fsm_simplex`, `fsm_twoState_strictMono`, `fsm_fpField`, `fsm_bwField`,
`fsm_cost_eq_initial`, `fsm_bw_exists`, `fsm_const_of_deriv_zero`, `fsm_hasDerivWithinAt_sum`,
`fsm_sum_vecMul_eq_zero`. `BFYRiccatiODE` (`BFY.RiccatiODE`): `ric_eq_8_71`, `ric_IsSol`,
`ric_field`, `ric_companion_r_exists`, `ric_companion_s_exists`, `ric_hasDerivWithinAt_mulVec`,
`ric_dot_mulVec_symm`, `ric_dot_mulVec_rect`, `ric_dot_transpose`, `ric_transpose_of_isHermitian`,
`ric_isUnit_det`. `BFYLinearQuadratic` (`BFY.LinearQuadratic`): `lq_square`, `lq_quad_deriv`,
`lq_hasDerivAt_line`, `lq_dot_symm`, `lq_poly_zero`, `lq_u`, `eq_6_6_grad`, `lq_integral_mulVec`,
`lq_cl_drift`, `eq_6_63`, `lq_cl_bmPath`. `BFYNashApproximation` (`BFY.NashApproximation`):
`na_integral_abs_sum_sub_le`, `na_empVec`, `na_empVec_tendsto_ae`, `na_DTModel`, `na_DTHyp`,
`na_traj`, `na_traj_measurable`, `na_Jsingle`, `na_JN`, `na_IsEpsNash`, `na_epsNash_rate`,
`na_Gamma`, `na_exModel`, `na_dtHyp_example`. `Monetarism` (LeanEconomics/MonetaryEconomics):
`IsPreBrownianReal`, `BMFiltration`, `MSIntegrand`, `dtInt`, `itoInt`, `bmPath`,
`bmFiltrationReal_isBM` (through `eq_6_63` and directly in `MajorClosedLoop`).

## 8.1 General considerations (p. 67) — narrative

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| §8.1, p. 67 | Several populations; multiclass agents | — | narrative, not formalised |

## 8.2 Multiclass agents (pp. 67–72) — `Multiclass`, `MulticlassLLN`, `MulticlassNash`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (8.1), p. 67 | Class counts and frequencies converge to `π` | (a) | `pop_count`, `pop_freq`, `pop_Freq81`, `pop_count_sum` |
| (8.1), p. 67 | Classes drawn independently from `π` satisfy (8.1) a.s. (beyond the text) | (a) | `pop_freq81_ae` |
| p. 68 | `a_k`, `A_k`, `L_k`, `H_k`, `v̂_k`, `G_k` per class | (a) | finite-state: class models `M k : fsm_Model` with `BFY.FiniteStateMFG.fsm_lag`, `fsm_ham`, `fsm_ham_eq_lag` |
| (8.2)–(8.4), p. 68 | Class HJB and FP equations against the mixture | (a) | `eq_8_5` (hypotheses `hu`, `hmin`, `huT`, `hm`) |
| (8.5), p. 68 | The mixture `m = Σ π_k m_k` | (a) | `pop_mixture`, `pop_mixture_mem_simplex`, `pop_mixture_continuousOn` |
| (8.2)–(8.5), p. 68 | Multiclass MFG equilibrium; fixed-point form; one class = Chapter 2 | (a) | `pop_IsMulticlassMFG`, `pop_isMulticlassMFG_iff_mem_mfgMap`, `pop_isMulticlassMFG_unit_iff` |
| (8.2)–(8.5), p. 68 | The HJB–FP system gives an equilibrium, class costs `⟨m_{k0}, u_k(0)⟩` | (a) | `eq_8_5` |
| beyond the text | Lasry–Lions: equilibria have the same mixture (common monotone coupling) | (a) | `pop_lasryLions` |
| beyond the text | Existence, uncontrolled jump rates; two-class instance (existence, uniqueness of the mixture) | (a) | `pop_exists_uncontrolled`, `pop_twoClass`, `pop_twoClass_exists`, `pop_twoClass_unique` |
| beyond the text | Existence with controlled rates (fixed point over flows: Schauder) | — | beyond the text, deferred (as in `BFYFiniteStateMFG`) |
| (8.6)–(8.7), pp. 68–69 | The `N`-player multiclass game | (a) | discrete time: `pop_mcModel` with `BFY.NashApproximation.na_JN` |
| (8.8), p. 69 | Local class feedbacks | (a) | class-indexed policies `K → Pol` in `pop_mcModel` |
| (8.9)–(8.10), p. 69 | Single-agent trajectory and cost of the agent's class | (a) | `pop_mc_traj`, `pop_mc_Jsingle` |
| (8.11), p. 69 | `J_{αⁱ}(v̂ⁱ) = ∫ u_{αⁱ}(x, 0) m_{αⁱ0}(x) dx` (corrected) | (a) | `eq_8_11`; printed form false: `pop_eq_8_11_printed` (with `pop_ceModel`, `pop_ceValue`) |
| (8.12)–(8.13), p. 70 | `N`-player trajectories and costs under `v̂` | (a) | `BFY.NashApproximation.na_Ytraj`, `na_JN` for `pop_mcModel` |
| (8.14), p. 70 | `J^{N,i}(v̂) = J_{αⁱ}(v̂ⁱ) + O(1/√N)` | (a) | classes drawn from `π`: `pop_epsNash_randomClass`, `pop_epsNash_classwise` (via `na_epsNash_rate`); deterministic classes: driving term `pop_driving_le`, `pop_driving_rate` (needs a rate in (8.1)) |
| p. 70 | Difference `ŷⁱ − x̂ⁱ`, Lipschitz estimates | (a) | inside `na_epsNash_rate` (Chapter 5, `na_error_le`), applied through `pop_mcHyp` |
| p. 71 | `Σ_{j≠i} Eφ(x̂ʲ) = Σ_k ∫ φ m_k #{j : αʲ = k}` | (a) | `pop_sum_class`, `pop_others`, `pop_others_eq` |
| p. 71 | Under (8.1) the deterministic term tends to `∫ φ m` | (a) | `pop_others_tendsto` |
| p. 71 | The summands are "independent and identically distributed" | (a) | false: `pop_not_identDistrib`; corrected (independence suffices, in mean with rate): `pop_fluct_le` |
| p. 71 | The fluctuation tends to `0` a.s. for deterministic classes | (c) | not formalised: the strong law for independent non-identically distributed bounded variables (Kolmogorov) is not in Mathlib; the mean form with rate `pop_fluct_le` is proved, and a.s. (8.1) for random classes `pop_freq81_ae` |
| (8.14), (8.18) | `O(1/√N)` under (8.1) alone | (a) | false: `pop_ceAlpha_not_rate` (with `pop_ceCount`, `pop_ceCount_step`, `pop_ceAlpha`, `pop_ceAlpha_count`, `pop_ceWt`, `pop_ceAlpha_freq81`); with a rate: `pop_others_rate`, `pop_driving_rate` |
| p. 71 | Continuity of `g_k` in `m` (weak*) | (a) | aggregate interactions `φ(∫K dμ)` (Chapter 5's setting, `na_DTHyp.K_lip`) |
| (8.15)–(8.18), pp. 71–72 | Deviation of player 1; `J^{N,1}(ṽ) ≥ J_{α¹}(v̂¹) − O(1/√N)` | (a) | `pop_epsNash_randomClass`, `pop_epsNash_classwise` (uniform over deviations) |
| §8.2 | Standing hypotheses pass to the multiclass model; instance | (a) | `pop_mcHyp`, `pop_exClass`, `pop_exHyp`, `pop_exHyp_mc` |
| §8.2 | Decomposition of expectations by an independent class | (a) | `pop_integral_class` |

## 8.3.1 Major player, general theory (pp. 72–82) — `MajorGeneral`, `MajorAdjoint`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (8.19)–(8.21), p. 73 | Major player's SDE in `ℝ^{n₀}` with random mean field, cost | (c) | not formalised: SDEs in `ℝⁿ` with measure-valued adapted coefficients; LQ deterministic: `pop_IsFullSys` (the `x₀` equation) |
| (8.22)–(8.25), pp. 73–74 | Representative agent's state, filtrations, cost | (a) | finite-state skeleton `pop_RepModel`; scalar LQ closed loop (b): `eq_8_22_closedLoop`, `pop_cl_bmPath` |
| (8.26), p. 74 | Random FP equation for the conditional law | (a) | `σ₀ = 0` skeleton: `pop_repGen`, `pop_repGen_isIntensity`; with common noise (c) (random FP) |
| (8.27)–(8.29), p. 74 | Cost as `∫ ϖ E χ(x, 0)` with `χ` the backward equation | (a) | `pop_repCost`, `eq_8_29`, `pop_chi_exists` (`σ₀ = 0`) |
| (8.30)–(8.32), p. 75 | `u = E^{F⁰ₜ}χ`, martingale representation, backward SPDE | (c) | not formalised: backward SPDEs (Peng); with `σ₀ = 0`, `u = χ`, `K = 0` and (8.32) = `eq_8_29` |
| (8.33)–(8.37), pp. 75–76 | Gâteaux differential, first-order condition | (c) | not formalised (backward SPDE for `ũ`); LQ: `eq_8_68`, `eq_8_80` |
| (8.38)–(8.42), pp. 76–77 | `H`, `v̂`, stochastic HJB, `G`, FP | (c) | not formalised (stochastic HJB); LQ: `eq_8_68`, `eq_8_70_iff`, `eq_8_74` |
| (8.43)–(8.46), pp. 77–78 | Linearised `x̃₀`, `ũ`, `m̃`; `dJ₀/dθ` | (c) | not formalised (SPDEs); (8.45) last term corrected: `eq_8_85_Gq`, `pop_eq_8_45_printed` |
| (8.47)–(8.50), pp. 78–79 | Adjoints `p`, `η`, `ζ`; `dJ₀/dθ = E∫(f₀,v₀ + pᵀg₀,v₀)ṽ₀` | (c) | not formalised (BSDE/backward SPDE); LQ deterministic part: `eq_8_77`, `eq_8_78`, `eq_8_79_81`, `pop_zeta_mass` |
| (8.51)–(8.55), pp. 80–81 | The six-equation system, `v̂₀` | (c) | not formalised; LQ deterministic: `pop_IsFullSys`, `eq_8_65` |
| (8.56), p. 81 | Nourian–Caines: `η = ζ = 0` | (a) | LQ: `eq_8_83`, `pop_IsNCSys`, `pop_full_to_nc` |
| (8.57)–(8.58), pp. 81–82 | Peng's stochastic HJB for the major player | (c) | not formalised (backward SPDE) |
| (8.59), p. 82 | `p = Du₀(x₀(t), t)` | (a) | LQ Nourian–Caines, deterministic: `eq_8_59` (with `BFY.LinearQuadratic.eq_6_6_grad`) |

## 8.3.2 Linear quadratic case (pp. 82–87) — `MajorLQ`, `MajorAdjoint`, `MajorClosedLoop`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (8.60)–(8.63), pp. 82–83 | The LQ data | (a) | `pop_LQData`, `pop_g0`, `pop_f0`, `pop_g`, `pop_f`, `pop_e0`, `pop_e`, `pop_N0`, `pop_N` |
| (8.64)–(8.66), p. 83 | `v̂₀ = −R₀⁻¹B₀ᵀp`, `H₀`, `G₀` | (a) | `eq_8_65`, `pop_H0`, `pop_G0`, `pop_square`, `pop_square_nonneg` |
| (8.67)–(8.69), p. 83 | `v̂ = −R⁻¹Bᵀq`, `H`, `G` | (a) | `eq_8_68`, `pop_H`, `pop_G` |
| p. 83 | `z(t) = ∫ ξ m(ξ, t) dξ` | (a) | data depend on `m` through `z` (departure 9) |
| (8.70), p. 83 | Ansatz `u = ½xᵀPx + xᵀr + s`, `K_l = xᵀK_l + k_l` | (a) | `pop_hjbRes`, `eq_8_70_residual`, `eq_8_70_iff` (drift part; `dw₀` parts matched by definition) |
| (8.71), p. 84 | Riccati equation, `P(T) = 0` | (a) | `eq_8_71` (from `BFY.RiccatiODE.ric_eq_8_71`), coefficient in `eq_8_70_iff` |
| (8.72), p. 84 | Equation for `r` | (a) | coefficient in `eq_8_70_iff`; existence for `σ₀ = 0`: `eq_8_72_exists`; drift `pop_dr`; BSDE (c) |
| (8.73), p. 84 | Equation for `s` | (a) | coefficient in `eq_8_70_iff`; existence for `σ₀ = 0`: `eq_8_73_exists`; BSDE (c) |
| (8.74), p. 84 | Mean equation for `z` | (a) | mean of the closed-loop drift `eq_8_74`; drift `pop_dz` |
| p. 84 | `H₀,ₓ₀`, `∂H₀/∂m` | (a) | `eq_8_84_H0x0`, `eq_8_84_H0m`, `pop_dm_points`, `pop_quad_line`, `pop_affine_line` |
| p. 85 | `G_{x₀}`, `∂G/∂m`, `G_q`, `H_{x₀}`, `∂H/∂m` | (a) | `eq_8_85_Gx0`, `eq_8_85_Gm`, `eq_8_85_Gq`, `eq_8_85_Hx0`, `eq_8_85_Hm` |
| p. 85 | `χ(t) = ∫ xζ(x, t) dx` | (a) | finite-support `ζ`: `χ = Σₛ ζₛξₛ` in `eq_8_77`–`eq_8_79_81`; `∫ ζ = 0`: `pop_zeta_mass`, `pop_sum_affine` |
| (8.75), p. 85 | Ansatz `η = xᵀλ + θ` | (a) | `eq_8_79_81`, `eq_8_79_iff`, `pop_affine_zero` |
| (8.76), p. 85 | Equation for `x₀` | (a) | `pop_IsFullSys` (drift `pop_G0`); `σ₀ ≠ 0`: (c) |
| (8.77), p. 85 | Equation for `p` | (a) | `eq_8_77`, `pop_dp` |
| (8.78), p. 85 | Equation for `χ` | (a) | `eq_8_78`, `pop_dchi` |
| (8.79), p. 86 | Equation for `λ` | (a) | `eq_8_79_81`, `eq_8_79_iff`, `pop_dlam` |
| p. 86 | "Solve (6.41)–(6.44) and (6.37) and (6.39)" | — | cross-reference slip (correction 5); the system is `pop_IsFullSys` |
| (8.80), p. 86 | Optimal controls | (a) | `eq_8_80` |
| (8.81), p. 86 | Equation for `θ` | (a) | `eq_8_79_81`, `eq_8_79_iff`, `pop_dtheta` |
| (8.82)–(8.85), p. 86 | Nourian–Caines system | (a) | `pop_IsNCSys`, `eq_8_83`, `pop_full_to_nc` |
| (8.86)–(8.90), p. 87 | Huang's system | (a) | `pop_IsHuangSys`, `eq_8_87_88`, `pop_full_to_huang` |
| (8.76)–(8.90) | The systems have solutions (centred data) | (a) | `pop_sys_zero` |
| (8.76)–(8.90) | Solvability of the two-point boundary value problem in general | — | beyond the text, deferred (a nonsymmetric Riccati equation for the coupled system) |
| (8.22), (8.80) | The representative agent's optimal closed loop (scalar, `σ₀ = 0`) | (b) | `pop_cl_drift_eq`, `eq_8_22_closedLoop`, `pop_cl_bmPath` |
| p. 87 | "In the LQ case one can obtain the necessary conditions directly" | — | narrative, not formalised |
