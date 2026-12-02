# Source map: LinearQuadratic (Chapter 6)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 6, "Linear Quadratic Models",
printed pp. 45–57. The chapter has no exercises. Lean names are relative to
`BFY.LinearQuadratic` unless qualified; names `BFY.RiccatiODE.*` are imported from the tool
project `RiccatiODE` and are not re-proved. Levels: (a) fully, (b) conditionally on explicit
hypotheses with a proved instance, (c) out of reach (the missing mathematics is named).
Departures and printed errors are in [corrections](corrections.md).

## 6.1 Setting of the model (p. 45) — `Setting`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (6.1), p. 45 | Running cost `f(x, m, v)` (through `z = ∫ξm`) | (a) | `lq_f` |
| (6.2), p. 45 | Drift `g(x, m, v) = Ax + Āz + Bv` | (a) | `lq_g` |
| (6.3), p. 45 | Terminal cost `h(x, m)` | (a) | `lq_h` |
| p. 45 | `σ` constant, `a = ½σσᵀ`, Gaussian `m₀` with mean `x̄₀` | (a) | `a` is the matrix argument of `lq_hjbRes`; `m₀` enters through `z(0) = x̄₀` |
| (6.4), p. 45 | The Hamiltonian (right side of the HJB equation) and its minimiser `−R⁻¹Bᵀq` | (a) | `lq_H`, `lq_ham`, `lq_square` |

## 6.2 Solution of the mean field game problem (pp. 45–48) — `MFG`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (6.4), pp. 45–46 | HJB equation: residual of a quadratic function | (a) | `lq_hjbRes`, `eq_6_9_residual` |
| (6.4), p. 46 | Terminal condition holds iff `P(T)`, `r(T)` (6.13), `s(T)` | (a) | `eq_6_13_iff` |
| (6.5), p. 46 | Fokker–Planck equation: its first moment | (b) | `eq_6_7` (hypothesis: first-moment form of (6.5)); instance `lq_eq_6_7_dirac`; well-posedness of (6.5): (c) (Fokker–Planck in `ℝⁿ`) |
| (6.6), p. 46 | Ansatz `u = ½xᵀPx + xᵀr + s`, `Du = Px + r`, `D²u = P`, `u_t` | (a) | `lq_u`, `eq_6_6_grad`, `eq_6_6_hess`, `eq_6_6_time` |
| (6.7)–(6.8), p. 46 | Mean dynamics `ż = (A + Ā − NP)z − Nr`, `z(0) = x̄₀` | (b) / (a) | `eq_6_7`, `lq_eq_6_7_dirac`; finite population `BFY.RiccatiODE.ric_mean_dynamics`, `eq_6_59_mean` |
| (6.9), p. 46 | Riccati equation for `P` from the HJB equation | (a) | `eq_6_9_residual`, `eq_6_9_iff` (the `E₁` coefficient) |
| p. 46 | "unique positive symmetric solution" of (6.9) | (a) | `BFY.RiccatiODE.ric_eq_6_9`, `ric_exists_unique` ("positive" is semidefinite: `ric_zero_solution`) |
| (6.10)–(6.11), p. 46 | Forward equation of the coupled system | (a) | `eq_6_18_19` (first component) |
| (6.12)–(6.13), p. 47 | Backward equation for `r` and its terminal value | (a) | `eq_6_9_iff` (`E₂`), `eq_6_13_iff`; existence for a given `z`: `BFY.RiccatiODE.ric_companion_r_exists` |
| (6.14), p. 47 | Formula for `s` | (a) | `eq_6_9_iff` (`E₃`), `eq_6_14`, `eq_6_13_iff` |
| p. 47 | For a given mean path, the ansatz solves (6.4) | (a) | `lq_mfg_hjb_exists` |
| p. 47 | "(6.10) and (6.12) do not necessarily have a solution" | (a) | `lq_eq_6_17_no_solution` with `eq_6_18_19`; `BFY.RiccatiODE.ric_eq_6_21_iff` |
| p. 47 | "`m(x, t)` … is a gaussian" | (c) | not formalised: needs the law of the closed loop in `ℝⁿ` (multivariate SDE / Fokker–Planck); for `n = 1` the closed loop exists (`eq_6_63`), its Gaussian law needs `E∫ = ∫E` for mean-square integrals, beyond the text, deferred |
| (6.15), p. 47 | Maximum principle: adjoint drift and terminal value are gradients of `H`, `h` | (a) | `eq_6_15_grad` |
| (6.15), p. 47 | The forward–backward SDE itself | (b) | `n = 1`: `BFY.MeanFieldGames.eq_3_14`, `eq_3_15` (Chapter 3); `n > 1`: (c) (FBSDE in `ℝⁿ`) |
| (6.16), p. 47 | `V = −R⁻¹BᵀY` | (a) | `lq_ham` |
| (6.17), p. 47 | Taking expectations gives the mean system | (a) | `eq_6_17_mean` |
| (6.18)–(6.19), p. 48 | (6.17) ⇔ (6.10) + (6.12) with `z = X̄`, `r = Ȳ − PX̄` | (a) | `eq_6_18_19` |
| p. 48 | "simpler conditions … (see [10])" | — | not formalised: external reference |
| (6.20)–(6.22), p. 48 | `Ȳ = ΣX̄` with Σ solving (6.21), `r = (Σ − P)X̄` | (a) | `eq_6_22`, `BFY.RiccatiODE.ric_reduction`, `ric_reduction_exists` |
| p. 48 | "`Σ − P` is not solution of a single equation" | — | not formalised: narrative |
| p. 48 | "existence of a solution of (6.17) is equivalent to … (6.21)" | (a) | false as printed: `BFY.RiccatiODE.ric_eq_6_17_solvable`; the direction (6.21) ⇒ (6.17) is `eq_6_22` |

## 6.3 Solution of the mean field type problem (pp. 48–51) — `Setting`, `MFTC`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (6.23), p. 48 | `∂H/∂m(ξ, m, q)(x) = qᵀĀx − (ξ − S∫ηm)ᵀQ̄Sx` | (a) | `lq_dHdm`, `eq_6_23` |
| (6.24), p. 48 | Its average under `m` | (a) | `eq_6_24` (finite population) |
| (6.25), p. 49 | MFTC HJB equation | (a) | `lq_hjbResMFTC`, `eq_6_29_residual` |
| (6.26), p. 49 | MFTC terminal condition | (a) | `eq_6_26_iff` |
| (6.27), p. 49 | Fokker–Planck equation (unchanged) | (b) | `eq_6_7` |
| (6.28), p. 49 | Ansatz `½xᵀPx + ρᵀx + τ` (corrected) | (a) | `lq_u`, `eq_6_29_iff` |
| p. 49 | Mean equation after (6.28) | (b) | `eq_6_7` |
| (6.29), p. 49 | Riccati equation (same as (6.9)) | (a) | `eq_6_29_iff`; `BFY.RiccatiODE.ric_eq_6_9` |
| (6.30)–(6.31), p. 50 | The `(z, ρ)` system and `ρ(T)` | (a) | `eq_6_29_iff`, `eq_6_26_iff`, `eq_6_34_iff` |
| p. 49 (not printed) | The equation for `τ` | (a) | `eq_6_29_iff` (`E₃`), `eq_6_26_iff` |
| p. 50 | "`P(t)` is identical to the case of a mean field game" | (a) | `eq_6_29_residual` (same `E₁` as `eq_6_9_residual`) |
| (6.32), p. 50 | Maximum principle: adjoint drift (corrected sign) | (a) | `eq_6_32_grad`; printed sign refuted: `BFY.RiccatiODE.ric_eq_6_32_printed` |
| (6.32), p. 50 | The forward–backward SDE itself | (b) | `n = 1`: `BFY.MeanFieldTypeControl.eq_4_20`, `eq_4_21` (Chapter 4); `n > 1`: (c) |
| (6.33), p. 50 | `V = −R⁻¹BᵀY` | (a) | `lq_ham` |
| (6.34), p. 50 | Mean system by taking expectations | (a) | `eq_6_34_mean`, `BFY.RiccatiODE.ric_eq_6_32_coeff` |
| p. 50 | (6.30)–(6.31) and (6.34) under `Ȳ = ρ + PX̄` | (a) | `eq_6_34_iff` |
| p. 50 | "it always has a solution" (the `(z, ρ)` system) | (a) | `lq_mftc_solvable` (with the hypotheses of (6.9)); `lq_mftc_needs_6_9` |
| (6.35), p. 50 | (6.34) has a solution under (6.35) | (a) | `BFY.RiccatiODE.ric_mftc_mean_system_exists` |
| (6.36), p. 51 | Symmetric Riccati equation for `Σ`, `Ȳ = ΣX̄` | (a) | `BFY.RiccatiODE.ric_eq_6_36`, `ric_reduction` |
| p. 51 | "MFTC has solutions more generally than MFG" | (a) | `BFY.RiccatiODE.ric_eq_6_21_iff`, `ric_eq_6_36_instance`, `ric_mean_problem` |

## 6.4 The mean variance problem (pp. 51–56) — `MeanVariance`, `TimeConsistent`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (6.37), p. 51 | Wealth equation `dx = rxdt + xv·(αdt + σdw)` | (b) | constant control, `d = 1`: `lq_tc_spike_state` (geometric Brownian motion is the solution); feedback controls, `d > 1`: (c) (SDE with several Brownian motions); the affine precommitment closed loop with `d = 1`: beyond the text, deferred |
| (6.38)–(6.39), p. 51 | `J = Ex − (γ/2)var x = E(x − (γ/2)x²) + (γ/2)(Ex)²` | (a) | `eq_6_39` |
| (6.40), p. 51 | Fokker–Planck equation with control in the volatility, `δ` initial law | (c) | not formalised: degenerate Fokker–Planck with Dirac data |
| (6.41), p. 52 | `J` in terms of the law | (a) | `eq_6_41` |
| (6.42)–(6.43), p. 52 | Fréchet derivative `m̃`, Gâteaux derivative of `J` | (c) | not formalised: differentiability of the law in the feedback |
| (6.44), p. 52 | Backward equation for `u`; adjoint identity | (c) / (a) | adjoint identity (c); the equation at `v̂` is `eq_6_46` |
| p. 52 | Maximum condition `vᵀ(xu_xα + x²u_xxσσᵀv̂) ≤ 0` | (a) | `eq_6_45`, `lq_mv_max` (pointwise maximisation) |
| (6.45), p. 53 | `v̂ = −u_x/(xu_xx)(σσᵀ)⁻¹α` | (a) | `lq_mv_vhat`, `eq_6_45` |
| (6.46), p. 53 | Reduced HJB equation and terminal condition | (a) | `eq_6_46`, `eq_6_48` |
| (6.47), p. 53 | Fokker–Planck equation of the optimal state | (c) / (a) | equation: (c); coefficients: `eq_6_51` |
| (6.48), p. 53 | Ansatz `u = −½Px² + sx + ρ` | (a) | `lq_mv_u`, `eq_6_48_residual`, `eq_6_48` |
| (6.49), p. 53 | `q(t) = ∫ξm(ξ, t)dξ` | (a) | `lq_mv_q` (closed form) |
| pp. 53–54 | The equations for `P`, `s`, `ρ` | (a) | `eq_6_48_residual`, `eq_6_50` |
| (6.50), p. 54 | Closed forms of `P`, `s`, `ρ` | (a) | `lq_mv_P`, `lq_mv_s`, `lq_mv_rho`, `eq_6_50` |
| (6.51), p. 54 | Closed-loop Fokker–Planck coefficients | (a) | `eq_6_51`, `lq_mv_sP` |
| p. 54 | Equation for `q`, `q(0) = x₀` | (a) | `lq_mv_q_ode` (verified for the closed form, not derived from (6.51)) |
| p. 54 | Relation for `q(T)` (with the stray `L`) | (a) | `lq_mv_q_ode`, `lq_mv_stray_L` |
| (6.52), p. 54 | `q(T) = x₀e^{∫r} + (e^{∫β} − 1)/γ` | (a) | `eq_6_52` |
| (6.53), p. 55 | Optimal precommitment feedback (corrected) | (a) | `eq_6_53`; printed form refuted: `lq_mv_eq_6_53_printed` |
| p. 55 | "this optimal feedback depends on the initial condition" | (a) | `lq_mv_depends_x0` (Chapter 4 instance: `BFY.MeanFieldTypeControl.mv_remark5`) |
| p. 55 | Optimality of `v̂` among all feedbacks | (c) | not formalised: rests on (6.42)–(6.44) |
| (6.54)–(6.55), p. 55 | Family of problems from `(x, t)`, payoff `J_{x,t}` | (b) | state under a frozen control: `lq_tc_spike_state`; payoff form: `eq_6_39` |
| p. 55 | `Ψ(x, t; T) = Ex̂_{xt}(T)` solves its backward equation | (a) | `eq_6_57_psi` (for the stated `Ψ`, `v̂`) |
| p. 55 | `V = E(x̂ − (γ/2)x̂²) + (γ/2)Ψ²`; the spike `v̄` | (b) | definitions; the comparison step below |
| p. 56 | `(EΨ)² − E(Ψ²) = −εx²Ψ_xx|σᵀv|² + o(ε)` (corrected: `Ψ_x²`) | (b) | `eq_6_56_spike`, `lq_tc_spike_deriv`, `lq_tc_spike_corrected`; printed: `lq_tc_spike_printed` |
| p. 56 | `V(x, t) ≥ J_{x,t}(v̄)` (equilibrium property) | (c) | not formalised: equilibrium (spike) optimality of `v̂` |
| (6.56), p. 56 | Time-consistent HJB equation (corrected) | (a) | `lq_tc_bracket`, `lq_tc_derivs`, `eq_6_56`; printed: `lq_tc_hjb_printed`; at `x = 0`: `lq_tc_hjb_zero` |
| (6.57), p. 56 | `V`, `Ψ` (corrected) | (a) | `lq_tc_V`, `lq_tc_Psi`, `eq_6_56`, `eq_6_57_psi`; printed: `lq_tc_residual_rate`, `lq_tc_eq_6_57_printed` |
| (6.58), p. 56 | `v̂ = e^{−r(T−t)}/(xγ)·(σσᵀ)⁻¹α` (corrected) | (a) | `lq_tc_vhat`, `eq_6_56`; printed: `lq_tc_eq_6_57_printed` |
| p. 56 | "does not depend on the initial condition" | (a) | `lq_tc_vhat` involves no `x₀`; contrast `lq_mv_depends_x0` |

## 6.5 Approximate N player differential game (p. 57) — `NPlayer`, `ClosedLoop`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (6.59)–(6.60), p. 57 | `N`-player dynamics | (a) | `lq_np_others`, `lq_np_drift`, `eq_6_61` (drift is `g(xⁱ, m⁻ⁱ, vⁱ)`) |
| (6.61), p. 57 | `N`-player costs are `f`, `h` at the empirical measure of the others | (a) | `eq_6_61` |
| p. 57 | Average of the drifts | (a) | `lq_np_others_avg`, `eq_6_59_mean` |
| (6.62), p. 57 | Optimal feedback `v̂(x) = −R⁻¹Bᵀ(Px + r)` | (a) | `lq_ham`, `eq_6_63_drift` |
| (6.63), p. 57 | Closed loop (corrected drift) | (a) / (b) | drift: `eq_6_63_drift`; SDE for `n = d = 1`: `lq_cl_drift`, `lq_cl_sdeCoeff`, `lq_cl_vol_sdeCoeff`, `eq_6_63`, `lq_cl_bmPath`; `n > 1`: (c) |
| (6.64), p. 57 | `v̂(t) = −R⁻¹Bᵀ(Px̂(t) + r(t))` | (a) | definition (the feedback of `lq_ham` along `x̂`) |
| p. 57 | Duplicated controls are an approximate Nash equilibrium (open loop and Lipschitz feedbacks) | (c) | not formalised: coupled `N`-player SDEs in `ℝⁿ` and propagation of chaos (Sections 5.4–5.5) |

## Beyond the text, deferred

| Item | Reason |
| --- | --- |
| Covariance (Lyapunov) equation of the Gaussian law `m(x, t)` | the book states only "it is a gaussian"; needs the law of the closed loop |
| `E x̂(t) = z(t)` for the scalar closed loop `eq_6_63` | needs `E∫₀ᵗ b(X) du = ∫₀ᵗ E b(X) du` for the mean-square time integral of `Monetarism` |
| Optimality (verification) of the precommitment feedback (6.53) | an LQ mean field type verification with control in the volatility |
| The precommitment closed loop as a scalar SDE (`d = 1`) | affine coefficients, reachable with `sde_existsUnique`; not needed by any printed claim |
