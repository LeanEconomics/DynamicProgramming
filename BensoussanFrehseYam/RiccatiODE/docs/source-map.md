# Source map: RiccatiODE (tool project)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013). This tool project is beyond the text
(proposal §2 and decision 4): it supplies the continuous-time matrix Riccati theory that the
linear–quadratic Chapters 6 and 8 (and 9) use but do not prove. Rows give, for each book item
whose Riccati or LQ content is formalised here, the Lean statement; page numbers are printed
pages. Lean names are relative to `BFY.RiccatiODE`. Departures are in
[corrections](corrections.md). Every item here is level (a): deterministic ODEs and matrix algebra
on `Matrix ι ι ℝ` (`ι` a finite type).

Reused from dependencies. `FiniteStateMFG` (`BFY.FiniteStateMFG`, module `ODE`):
`fsm_ode_exists` (forward linear ODEs, `ric_linear_exists`), `fsm_ode_exists_backward` (the
clamped Riccati equation in `ric_local_exists` and `ric_global_exists`, backward linear ODEs in
`ric_linear_exists_backward`), `fsm_clamp`, `fsm_clamp_lipschitz`, `fsm_norm_clamp_le`,
`fsm_clamp_eq`, `fsm_IsSol.continuousOn`. Mathlib: `ODE_solution_unique_of_mem_Icc_left`
(uniqueness), `norm_le_gronwallBound_of_norm_deriv_right_le` (Grönwall),
`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` (FTC),
`intervalIntegral.norm_integral_le_of_norm_le_const`, `Matrix.PosSemidef`, `Matrix.PosDef`.
The considered dependency `LinearQuadratic` (Miao, discrete Riccati) was dropped: the
continuous-time theory does not use the discrete Riccati recursion (it was declared "for
comparison only").

## The Riccati equation and its local theory — `Basic`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| tool; (6.9), (6.21), (6.29), (6.36), (8.71) | The Riccati field `dP/dt = -(P A₁ + A₂ᵀ P - P N P + Q)`, solutions on `[s, T]` (entrywise) | (a) | `ric_field`, `ric_vec`, `ric_vfield`, `ric_IsSol`, `ric_vfield_vec`, `ric_IsSol.continuousOn`, `ric_IsSol.mono` |
| tool | Entry vectors: injective, additive; entry and product bounds | (a) | `ric_vec_injective`, `ric_vec_add`, `ric_vec_sub`, `ric_vec_neg`, `ric_abs_entry_le`, `ric_norm_mul_le`, `ric_norm_mulVec_le`, `ric_abs_dot_le` |
| tool | The field is Lipschitz on balls (only locally Lipschitz); the clamped field is globally Lipschitz | (a) | `ric_lip`, `ric_lip_nonneg`, `ric_field_sub`, `ric_field_lipschitz`, `ric_vfield_lipschitzOnWith`, `ric_vfield_clamp_lipschitz` |
| tool | Calculus: entries, product rules, continuity | (a) | `ric_hasDerivWithinAt_entry`, `ric_hasDerivWithinAt_mulVec`, `ric_hasDerivWithinAt_const_mulVec`, `ric_hasDerivWithinAt_dot`, `ric_continuousOn_mulVec`, `ric_continuousOn_dot` |
| tool; "unique", p. 46 | Uniqueness of the terminal value problem | (a) | `ric_unique` |
| tool; "symmetric", p. 46 | Symmetric data give a symmetric solution | (a) | `ric_field_transpose`, `ric_symm` |
| tool | Local existence near `T` for arbitrary data (Picard–Lindelöf through `fsm_ode_exists_backward` and the clamp) | (a) | `ric_local_exists` |
| tool | Linear ODEs `ẏ = M(t) y + f(t)` on `[t₀, T]` | (a) | `ric_linear_exists` |

## The LQ verification theorem — `Verification`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| tool | Moving matrices across the dot product | (a) | `ric_dot_mulVec_symm`, `ric_dot_mulVec_rect`, `ric_dot_transpose`, `ric_N_symm`, `ric_transpose_of_isHermitian`, `ric_isUnit_det` |
| (6.6)–(6.14), pp. 46–47; (8.70)–(8.73), pp. 83–84 | Completing the square: running cost + derivative of `½ yᵀPy + yᵀr + s` = `½ wᵀRw` | (a) | `ric_square` |
| (6.6), (6.14), (8.70), (8.73), deterministic form | The cost functional and the verification identity `cost = ½ y₀ᵀP y₀ + y₀ᵀr + s + ∫ ½ wᵀRw` | (a) | `ric_cost`, `ric_verification`, `ric_continuousOn_const_mulVec`, `ric_continuousOn_const_mul` |
| (6.16), (6.33), (8.67) | Every control costs at least the value; the feedback `v = -R⁻¹Bᵀ(P y + r)` attains it; the closed loop exists | (a) | `ric_value_le_cost`, `ric_cost_feedback`, `ric_closedLoop_exists`, `ric_value_attained` |
| tool | Homogeneous companions `r = 0`, `s = 0` | (a) | `ric_companion_zero` |
| "positive", p. 46 | `Q, Q_T ⪰ 0`, `R ≻ 0` ⇒ `P(t) ⪰ 0` | (a) | `ric_posSemidef` |

## Global existence — `Global`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| tool | Entry bound from the quadratic form | (a) | `ric_quad_single`, `ric_norm_single_add_le`, `ric_entry_bound`, `ric_abs_quad_le` |
| tool | A priori bound `0 ⪯ P(t)`, entries `≤ #ι²(T‖Q‖ + ‖Q_T‖)e^{2#ι‖A‖T}` (zero control + Grönwall) | (a) | `ric_bound`, `ric_bound_nonneg`, `ric_norm_QT_le`, `ric_zero_control_norm`, `ric_apriori` |
| tool (main theorem) | Global existence on `[0, T]` for `Q, Q_T ⪰ 0`, `R ≻ 0` | (a) | `ric_global_exists` |
| p. 46 after (6.9) | "unique positive symmetric solution": existence, uniqueness, symmetry, positive semidefiniteness, bound | (a) | `ric_exists_unique` |
| (6.9), p. 46; (6.29), p. 49 | The MFG/MFTC Riccati equation with `Q + Q̄`, `Q_T + Q̄_T` | (a) | `ric_eq_6_9` |
| (6.35)–(6.36), pp. 50–51 | The symmetric Riccati equation of the means under (6.35) | (a) | `ric_eq_6_36` |
| (8.71), p. 84 | The major-player LQ Riccati equation with `P(T) = 0` | (a) | `ric_eq_8_71` |
| "positive", p. 46 | Only semidefinite: `Q = Q_T = 0` gives `P ≡ 0` | (a) | `ric_zero_solution` |

## Companion equations, reduction, cost of means — `Companion`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| tool | Backward linear ODEs; continuity of transposes | (a) | `ric_linear_exists_backward`, `ric_continuousOn_transpose` |
| (6.12)–(6.13), p. 47; (8.72), p. 84 (deterministic part) | `-dr/dt = (A - NP)ᵀr + Pc + q`, `r(T) = q_T` has a solution | (a) | `ric_companion_r_exists` |
| (6.14), p. 47; (8.73), p. 84 (deterministic part) | `-ds/dt = rᵀc - ½ rᵀNr + k`, `s(T) = k_T` has a solution | (a) | `ric_companion_s_exists` |
| tool | All hypotheses of the verification theorem are satisfiable | (a) | `ric_lq_solution` |
| (6.17)–(6.22), p. 48; (6.34)–(6.36), pp. 50–51 | Riccati reduction: `Ȳ = ΣX̄` solves the linear forward–backward system | (a) | `ric_reduction`, `ric_reduction_exists` |
| (6.34)–(6.35), p. 50 | The MFTC mean system always has a solution under (6.35) | (a) | `ric_mftc_mean_system_exists` |
| (6.32), p. 50 | The coefficient of `EX` with the corrected sign gives `(I - S)ᵀQ̄(I - S)` | (a) | `ric_eq_6_32_coeff` |
| §6.3, cost of means | Mean-tracking cost = deviations + mean (finite population) | (a) | `ric_mean_cost_split` |
| (6.7), p. 46 (finite population) | The mean follows `ż = (A + Ā)z + B v̄ + c` | (a) | `ric_mean_dynamics` |
| (6.34)–(6.36) | The LQ problem of the means has value `½ x̄₀ᵀΣ(0)x̄₀`, attained by `-R⁻¹BᵀΣz` | (a) | `ric_mean_problem` |

## Scalar instances — `Scalar`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| tool | `1 × 1` matrices and the scalar form of the equation | (a) | `ric_sc`, `ric_sc_add`, `ric_sc_sub`, `ric_sc_mul`, `ric_sc_transpose`, `ric_sc_one`, `ric_sc_one_inv`, `ric_sc_posSemidef`, `ric_sc_posDef`, `ric_field_sc`, `ric_field_sc_apply`, `ric_sc_isSol_iff`, `ric_sc_entry_deriv`, `ric_sc_mulVec`, `ric_sc_N_one` |
| tool | `tanh` closed form, and it is the global solution | (a) | `ric_scalar_tanh_deriv`, `ric_scalar_tanh`, `ric_scalar_tanh_unique` |
| tool | `coth` and rational closed forms | (a) | `ric_scalar_coth`, `ric_scalar_rational` |
| tool | Blow-up: local solution `1/(T - 1 - t)`, unbounded; no solution on `[0, T]` for `T ≥ 1`; the sign conditions cannot be dropped | (a) | `ric_scalar_blowup_local`, `ric_scalar_blowup_unbounded`, `ric_scalar_no_solution`, `ric_indefinite_blowup` |
| (6.21), p. 48 | The nonsymmetric MFG Riccati equation: for convex scalar data it has a solution on `[0, T]` iff `T < 1` | (a) | `ric_sc_data_6_21`, `ric_eq_6_21_iff` |
| (6.35)–(6.36), p. 51; "more generally", p. 51 | Same data: (6.35) holds and (6.36) has `1/(1 + T - t)` for every `T` | (a) | `ric_eq_6_36_instance` |
| p. 48, "(6.17) equivalent to (6.21)" | False: (6.17) solvable for every `x̄₀` at `T = 2`, (6.21) not | (a) | `ric_eq_6_17_solvable` |
| (6.32), p. 50 | The printed sign gives the wrong coefficient (counterexample) | (a) | `ric_eq_6_32_printed` |

## Not formalised here

| Source | Claim | Reason |
| --- | --- | --- |
| (6.4)–(6.5), (6.25)–(6.27), (8.39) | HJB–FP PDE systems, the ansatz reduction for diffusions | chapter projects `LinearQuadratic`, `Populations` (levels (a)/(b)); this tool proves the deterministic ODE theory they use |
| (6.14), (8.73) | The diffusion term `tr(aP)` in `ds/dt` | deterministic tool (`σ = 0`); a known continuous term is a special case of `k` in `ric_companion_s_exists` |
| (6.15)–(6.16), (6.32)–(6.33), (8.76)–(8.81) | Stochastic maximum principle, FBSDEs | level (b)/(c), chapter projects |
| (6.37)–(6.58) | Mean–variance problem (and printed errors (6.28), p. 54, (6.53), (6.56)–(6.58)) | chapter project `LinearQuadratic`; scalar closed forms there |
| Ch. 9 LQ | Nash games with mean field effect | chapter project `NashMeanField` (uses `ric_exists_unique`) |
| tool, beyond the text, deferred | Time-dependent coefficients `A(t), Q(t)`; the Riccati flow as a semigroup; the infinite-horizon algebraic Riccati equation | not needed by the chapters (constant coefficients throughout); beyond the text, deferred |
