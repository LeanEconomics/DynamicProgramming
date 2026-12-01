# Source map: Pissarides Chapter 2

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 2, Endogenous Job Destruction, printed pp. 37–66. Lean names are relative to
`Pissarides.JobDestruction`. Departures from the book are in [corrections](corrections.md).

Reused from dependencies. Miao `SearchAndMatching` (`Miao.SearchAndMatching`): the distribution
function `jd_G` and the option-value integral `jd_Phi` (the book's `G(R)` and
`∫_R^1 (s − R)dG(s)`) with `jd_one_sub_G`, `jd_G_mono`, `jd_G_mem`, `jd_Phi_nonneg`,
`jd_Phi_eq_setIntegral`, `jd_Phi_antitone`, `jd_Phi_sub_le`, `jd_Phi_continuous`,
`jd_Phi_pos_iff_real`, `jd_Phi_hasDerivAt`; the matching function `dm_cdMatching`, `dm_q`,
`dm_q_pos`, `dm_q_strictAntiOn`, `dm_q_continuousOn`, `dm_cd_q`. Pissarides Chapter 1
`LaborMarket` (`Pissarides.LaborMarket`): `eq_1_3_solution`, `eq_1_3_unique`,
`eq_1_3_converges`, `eq_1_5` (the unemployment ODE and its steady state), `matching_cd`
(Cobb–Douglas `q(0⁺) = ∞`), `eq_1_28` (the capital first-order condition). AKMM `ContinuousTime`
(`AKMM.ContinuousTime`): `poisson_expected_duration`. AKMM `FrictionalLaborMarkets` was considered
but not needed (dropped).

## Chapter introduction (p. 37)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 37 | Job creation and destruction both respond to shocks; Davis–Haltiwanger–Schuh evidence | narrative |

## §2.1 Productivity shocks and reservation rules (pp. 37–40) — `Distribution`, `Values`, `Flows`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 37–39 | Output `px`; shocks at rate `λ` redraw `x` from `G` on `[0, 1]`; irreversibility; new jobs at `x = 1` | modelling assumptions (`μ` with `μ(−∞, 0) = μ(1, ∞) = 0`) |
| p. 38 | Support facts for `G` | `distribution_ae_le_one`, `distribution_G_add`, `distribution_Phi_eq_zero`, `distribution_Phi_of_nonpos`, `distribution_G_of_neg`, `distribution_G_of_one_le` |
| p. 38 | "free of holes" | not needed by any result |
| (2.1), p. 39 | `J` continuous; reservation property `J(x) ≥ 0 ↔ x ≥ R`, `J(R) = 0` | `eq_2_1` |
| p. 39 | Productivity of a filled job is a Poisson process from `p` to `pR` | `capital_stationary_iff` (its stationary cross-section) |
| p. 39 | Flow into unemployment `λG(R)(1 − u)`; out `θq(θ)u` | `flows_rates`, `eq_2_2_solution` |
| (2.2), p. 40 | `u̇ = λG(R)(1 − u) − θq(θ)u`: solution, uniqueness, convergence | `eq_2_2_solution`, `eq_2_2_unique`, `eq_2_2_converges` |
| (2.3), p. 40 | Beveridge curve `u = λG(R)/(λG(R) + θq(θ))` | `eq_2_3` |
| p. 40 | The Beveridge curve is less useful diagrammatically | narrative |

## §2.2 Steady-state equilibrium (pp. 40–46) — `Values`, `Equilibrium`

| Source | Claim | Lean |
| --- | --- | --- |
| (2.4)–(2.5), p. 40 | Value equations of jobs and workers | hypotheses of `values_J_affine`, `eq_2_1`, `eq_2_10`; solved in `values_solution_exists` |
| (2.6), p. 41 | Sharing rule with `V = 0` | `eq_2_6` |
| p. 41 | `J′(x) ≥ 0` from (2.4)–(2.6), sufficient for the reservation rule | `values_J_affine`, `eq_2_1` |
| (2.7)–(2.8), p. 41 | `rV = −pc + q(θ)[J(1) − V]`; `V = 0` gives `J(1) = pc/q(θ)` | `eq_2_8` |
| p. 41 | Four equations uniquely solve for `u`, `R`, `w`, `θ` | `values_solution_exists`, `equilibrium_existsUnique`, `eq_2_3` |
| (2.9), p. 42 | `rU = z + βpcθ/(1 − β)` | `eq_2_9` |
| (2.10), p. 42 | `w(x) = (1 − β)z + βp(x + cθ)` | `eq_2_10`, `values_wage_gen`, `values_int_W` |
| p. 42 | Wages higher at all productivities when `θ` is higher | immediate from `eq_2_10` (slope `βpc` in `θ`); not stated separately |
| p. 42 | Firm and worker agree on destruction; `W(R) = U`; `W(x) < U` for `x < R`; separations privately efficient | `values_private_efficiency`, `values_W_lt_U`, `values_W_R_eq_U` (corrections 1) |
| p. 43 | Not socially efficient (Chapter 8) | narrative |
| (2.11), p. 43 | `(r + λ)J(x) = (1 − β)(px − z) − βpcθ + λ∫J dG` | `eq_2_11`, `values_eq_2_11_gen` |
| (2.12), p. 43 | `(r + λ)J(x) = (1 − β)p(x − R)` | `eq_2_12`, `values_eq_2_12_gen` |
| (2.13), p. 43 | Option-value form | `eq_2_13`, `values_int_J` |
| (2.14), p. 43 | Job creation condition | `eq_2_14`, `equilibrium_JC` |
| p. 43 | JC slopes down: shorter expected life of jobs at higher `R` | `equilibrium_JC_slope`, `flows_job_duration` |
| pp. 43–44 | `p` does not enter (2.14); higher `β`, `r`, `λ`, mismatch shift JC left | `equilibrium_JC_p`, `equilibrium_JC_beta`, `equilibrium_JC_discount`, `equilibrium_JC_mismatch`, `equilibrium_theta_of_cost` |
| (2.15), p. 44 | Job destruction condition | `eq_2_15`, `equilibrium_JD`, `equilibrium_JD_iff` |
| p. 44 | JD slopes up | `equilibrium_JD_slope`, `distribution_D_gap`, `distribution_D_strictMono`, `equilibrium_D_compare` |
| pp. 44–45 | `pR < rU`: labour hoarding, positive option value | `equilibrium_labourHoarding` |
| p. 45 | Option value higher with higher `λ`, lower `r` | `equilibrium_optionValue` |
| p. 45 | At given `θ`, `R` rises with `z`, `β`, `r`, falls with `λ`, `p` | `equilibrium_R_z`, `equilibrium_R_beta`, `equilibrium_R_r`, `equilibrium_R_lam`, `equilibrium_R_p` |
| p. 45 | Plausible in the short run, not in growth equilibrium | narrative |
| (2.16)–(2.17), p. 45 | `z = ρE[w | x ≥ R]`; `E[w | x ≥ R] = (1 − β)z + βp[E(x | x ≥ R) + cθ]` | `eq_2_17`, `equilibrium_condMean` |
| (2.18), p. 46 | `z = ρβp[E(x | x ≥ R) + cθ]/(1 − ρ(1 − β))`; rises with `ρ`; proportional to `p` | `eq_2_18`, `equilibrium_eq_2_18_rho` |
| (2.19), p. 46 | New job destruction condition; `R` independent of `p` | `eq_2_19`, `equilibrium_eq_2_19_p_free` |
| p. 46 | `R` depends positively on `ρ` | `statics_rho` (with a monotonicity hypothesis), `statics_rho_instance` (corrections 5) |
| p. 46 | "The positive slope of the job destruction curve ... is not affected" | false in general: `equilibrium_eq_2_19_slope_false`; corrected `equilibrium_eq_2_19_slope` (corrections 5) |
| p. 46 | Equilibrium `θ` and `R` unique (Figure 2.1), hence wages and unemployment | `equilibrium_unique`, `equilibrium_exists`, `equilibrium_existsUnique`, `equilibrium_R_lt_one`, `equilibrium_R_pos`, `equilibrium_cd` (corrections 9) |
| Figure 2.1, p. 44 | The two curves | `equilibrium_JC_slope`, `equilibrium_JD_slope` |

## §2.3 Unemployment, job creation and job destruction (pp. 46–56) — `Flows`, `Statics`, `Shifts`, `Parameters`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 46–47 | Beveridge curve with endogenous `R`: matching and destruction effects conflict; assume the direct effect dominates | `flows_beveridge_effects`, `flows_beveridge_downward` (corrections 12) |
| p. 47 | Empirical justification of the dominance assumption | empirical; not formalised |
| p. 47 | JD rate `λG(R)`, JC rate `θq(θ)u/(1 − u)`, equal in steady state; `R` a sufficient statistic for the JD rate | `flows_rates`, `flows_rate_G_mono` |
| pp. 47–48 | `R`, `θ` jump; `u` then moves by (2.2) | `dynamics_u_path` (with the jump assertion as hypothesis) |
| p. 48 | Higher `p`: `θ` up, `R` down, JD rate down, JC rate up at given `u`, `u` down | `statics_p`, `statics_JD_shift`, `statics_JD_shift_gen` |
| p. 48, Figure 2.2 | Beveridge-diagram effects; vacancies rise if the `θ` effect dominates | diagram and conditional narrative; not formalised |
| pp. 48–49 | Intuition: `z` fixed while `p` rises | narrative |
| p. 49 | Higher `z`: opposite effects | `statics_z` |
| p. 49 | Same effects with `z = ρE[w]` and exogenous `ρ`, from (2.19) and (2.14) | `statics_rho`, `statics_rho_instance` |
| (2.20), p. 50 | Additive shift `x + h`: JC unchanged, JD shifts down; same effects as `p` | `eq_2_20`, `statics_additive` |
| (2.21), p. 50 | Multiplicative shift `x + h(x − x̄)` | modelling (output `p((1 + h)x − hx̄)` in `eq_2_21_23`) |
| p. 50 | `z ≤ pE(x | x ≥ R)` always holds | `shifts_condMean_ge` |
| (2.22)–(2.23), p. 51 | Reworked JC and JD | `eq_2_21_23` |
| p. 51 | Higher `h` shifts JC right | `shifts_JC_h` |
| p. 51 | JD shift ambiguous under `x̄ ≥ z/p`; "up if ... `x̄ ≥ rU`" | `shifts_JD_shift`, `shifts_JD_shift_counterexample` (corrections 2) |
| (2.24)–(2.25), p. 51 | Derivative identities at `h = 0` | `eq_2_24_25`, `shifts_Phi_hasDerivAt`, `shifts_cost_hasDerivAt`, `shifts_instance` (corrections 11) |
| (2.26), p. 51 | `η(θ) = −θq′(θ)/q(θ)`, between 0 and 1 | the hypothesis `hη` of the derivative theorems; `η ∈ (0, 1)` is Chapter 1's `matching_elasticity` |
| (2.27), p. 52 | Sign of `∂θ/∂h` is that of (2.27) | `eq_2_27`, `shifts_linear` |
| (2.28)–(2.29), p. 52 | (2.27) equals (2.28), positive by (2.29) | `eq_2_28`, `eq_2_29`, `distribution_int_one_sub`, `distribution_eq_2_28_pos`, `shifts_theta_pos` (corrections 6) |
| (2.30)–(2.31), p. 52 | Sign of `∂R/∂h` is that of (2.30) = (2.31), positive under `x̄ ≥ z/p` | `eq_2_30`, `eq_2_31`, `shifts_R_pos` |
| pp. 52–53 | Both rates higher at given `u`; reallocation rate higher; `u` ambiguous; Beveridge shifts | follow from `shifts_theta_pos`, `shifts_R_pos`, `flows_rate_G_mono`; the ambiguity and the diagram are not formalised |
| p. 53 | Aggregate versus reallocation shocks; intuition for the truncation at `R`; three effects in (2.24) | narrative |
| pp. 53–54 | Higher `r`: JC left, JD up | `equilibrium_JC_discount`, `equilibrium_R_r` |
| (2.32)–(2.33), p. 54 | Derivative identities in `r` | `eq_2_32_33`, `parameters_instance_r` |
| p. 54 | `∂θ/∂r < 0` | `parameters_r_theta_neg` |
| (2.34), p. 54 | Sign of `∂R/∂r` is that of (2.34) | `eq_2_34` |
| p. 54 | (2.34) ambiguous: positive when `θ` near 0, negative for small `η`, `≈ z/p − R` for `η ≈ 1` | `parameters_eq_2_34_cases` |
| p. 54 | Higher `λ`: JC left, `R` lower at given `θ` | `equilibrium_JC_discount`, `equilibrium_R_lam` |
| (2.35)–(2.36), p. 55 | Derivative identities in `λ` | `eq_2_35_36`, `parameters_instance_lam` |
| (2.37), p. 55 | Substituted form | `eq_2_37` |
| (2.38), p. 55 | Right-hand side negative (weighted average) | `eq_2_38`, `parameters_lam_theta_neg` (corrections 7) |
| p. 55 | `θ` falls with `λ`; `R` falls with `λ` | `parameters_lam_theta_neg`, `parameters_lam_R_neg` |
| p. 55 | JD rate `λG(R)` ambiguous; if the direct effect dominates `u` rises | conditional narrative; not formalised |
| pp. 55–56 | Mismatch: `θ` and `R` fall, JD falls | `statics_mismatch` |
| p. 56 | Beveridge curve under mismatch | narrative (empirical assumption) |
| (2.39)–(2.40), p. 56 | Derivative identities in `β` | `eq_2_39_40`, `parameters_instance_beta` |
| p. 56 | `θ` falls with `β`; sign of `∂R/∂β` is that of `η(θ) − β` | `parameters_beta_signs` |
| p. 56 | `R` reaches a unique maximum at `β = η` | `parameters_beta_max`, `parameters_beta_max_cd`, `parameters_beta_identity`, `parameters_phi_lt` (corrections 8) |
| (2.41), p. 56 | At `η = β`: `R` independent of `β`, `∂θ/∂β = −θ/((1 − β)η)` | `eq_2_41` |
| p. 56 | Beveridge diagram for `β` | narrative |

## §2.4 Capital (pp. 57–58) — `Capital`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 57 | Perfect second-hand market; capital `pxk` per job | modelling assumptions |
| (2.42), p. 57 | Value of a job with capital | `eq_2_42` |
| (2.43), p. 57 | `f′(k) = r + δ` | `eq_2_43` |
| p. 57 | Other value equations unchanged | hypotheses of `eq_2_44` |
| (2.44), p. 57 | Wage with capital | `eq_2_44` |
| (2.45)–(2.46), pp. 57–58 | Affine and option-value forms | `eq_2_45`, `eq_2_46` |
| (2.47)–(2.48), p. 58 | JC and JD with capital | `eq_2_47`, `eq_2_48` |
| p. 58 | Only generalisation: productivity multiplied by `f(k) − (r + δ)k`; recursive structure; Figure 2.1 properties unchanged | `capital_JCJD_iff`, `capital_existsUnique` |
| (2.49), p. 58 | Aggregate capital | corrected: `eq_2_49_corrected`; printed form false: `eq_2_49_50_printed_false`, `eq_2_49_counterexample`; supporting `capital_crossSection`, `capital_stationary_iff`, `capital_crossSection_integral`, `capital_crossSection_mass` (corrections 3) |
| (2.50), p. 58 | Aggregate output | corrected: `eq_2_50_corrected`; printed form false: `eq_2_49_50_printed_false` (corrections 3) |
| p. 58 | "aggregate output `F(L(1 − u), K)`" | not formalised (no aggregate `F` is defined; see corrections 3) |
| p. 58 | Justification for studying the model without capital | narrative |

## §2.5 Out-of-steady-state dynamics (pp. 59–63) — `Dynamics`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 59 | Chapter 1: `w` and `θ` always on the steady state | Chapter 1 (`Pissarides.LaborMarket.dynamics_instability`) |
| pp. 59–60 | `R`, `θ`, `w(x)` on their steady state at all times (jump variables); derivation from transversality "not pursued here" | beyond the text, deferred; the assertion is the hypothesis `hjump` of `dynamics_u_path`, with instance `dynamics_jump_instance` |
| p. 60 | `(u, R, θ)` is a saddle with one stable and two unstable roots | beyond the text, deferred (needs the cross-sectional distribution as state) |
| p. 60 | `u` sticky, driven by (2.2) | `dynamics_u_path` |
| p. 60 | `R` rises to `R′`: jobs on `[R, R′)` close, mass `[G(R′) − G(R)](1 − u)`; JD flow and `u` jump by it; then `λG(R′)` | `dynamics_destroyed`, `dynamics_jump`, `dynamics_u_path` |
| p. 60 | No jump when `R` falls (asymmetry); "`(R′, R)`" | `dynamics_no_jump`, `dynamics_asymmetry` (corrections 4) |
| p. 61, Figure 2.3a | Rise in `p`: JC rate jumps up (A to B), JD rate down (A to C); `u` falls to a lower steady state | `dynamics_impact_p_up`, `dynamics_ratio_mono` |
| pp. 61–62, Figure 2.3b | Fall in `p`: JD jumps (A to D) then `λG(R′)` (C); `u` jumps; JC rate does not fall fully | `dynamics_impact_p_down` |
| pp. 61–63 | Mean-preserving spread: jump destruction, JC rate rises, `u` rises on impact | `dynamics_impact_mps` |
| p. 63 | Negative spread: both rates fall, no jump | `dynamics_impact_mps_neg` |
| p. 63 | Later adjustment up or down depending on relative magnitudes; JC rate converges to the JD rate | `dynamics_u_path` (convergence); the direction is ambiguous and not claimed |
| p. 63 | Correlation of initial JC and JD changes: negative for uniform, positive for spread changes | follows from `dynamics_impact_p_up`, `dynamics_impact_p_down`, `dynamics_impact_mps`, `dynamics_impact_mps_neg` |
| Figure 2.3, p. 62 | Diagram | not formalised |

## §2.6 Notes on the literature (pp. 63–65)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 63–65 | Literature, empirical studies, calibrations | narrative |

## Example distributions (used for counterexamples and instances)

| Source | Claim | Lean |
| --- | --- | --- |
| — | Point mass at `1` (the Chapter 1 job) | `distribution_dirac_Phi`, `distribution_dirac_G`, `distribution_dirac_facts` |
| — | Two-point distribution `(1 − w)δ_a + wδ_1` | `distribution_twoPoint`, `distribution_twoPoint_isProb`, `distribution_twoPoint_integral`, `distribution_twoPoint_setIntegral`, `distribution_twoPoint_facts` |
