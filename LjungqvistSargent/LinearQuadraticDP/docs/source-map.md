# Source map: Ljungqvist and Sargent, Chapter 5

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 5, Linear Quadratic Dynamic Programming, printed pp. 129–155. Lean names are
relative to `LS.LinearQuadraticDP`. Departures from the book are in
[corrections](corrections.md).

Reused from dependencies:
- **Miao `LinearQuadratic`** (`Miao.LinearQuadratic`): `LSProblem` with `T`, `F`, `G`, `N`,
  `loss`, `bellObj`, `loss_add_cont`, `ls_foc`, `G_posDef`, `T_transpose`, `toSS`,
  `toSS_riccati`, `toSS_gain`, `toSS_closedLoop`, `toSS_costMat`, `ls_discount_rescale`,
  `ls_discounted_main`, `proposition_9_3_2`, `ls_infinite_value`, `ls_F_tendsto`,
  `ls_policy_lyapunov`, `ls_sqrt_sandwich`, `eq_9_16_9_17`, `ls_integral_quad`, `LSShockLaw`;
  the Sargent–Stachurski layer `SS.LQProblem` (`riccati`, `gain`, `TF`, `PF`, `IsStable`,
  `TF_PF`, `eq_PF`, `PF_posSemidef`, `tendsto_TF_iterate`, `gain_iff_TF_le`, `riccati_eq_TF`,
  `neumann_series`, `summable_pow`, `specRad`); `ls_riccati_main`, `ls_stable_of_fixed`,
  `ls_detects_of_posDef`, `ls_tendsto_gain`, `ls_exists_tendsto_of_quad`, `ls_Stable`,
  `ls_stable_iff_tendsto`, `ls_stable_of_specRad`, `ls_specRad_lt_of_stable`,
  `ls_Stabilizable`, `ls_Detectable`, `ls_tendsto_zero_of_stable_input`,
  `hasGeomDecay_of_isStableMatrix`, `isStableMatrix_inv`, `isStableMatrix_iff_roots`.
- **LS `TimeSeries`** (`LS.TimeSeries`): `kal_gain`, `kal_joseph`, `kal_Sigma`, `kal_sys`,
  `eq_2_7_15`, `eq_2_8_1`, `kal_innov_orth`, `kal_Sigma_posSemidef`, `kal_Om_posDef`.
- **HM `LinearAlgebra`** (`HM.LinearAlgebra`): `gradCLM`, `eq_12_23`, `eq_12_25a`, `eq_12_25b`,
  `eq_12_27`.
- **HM `PerturbationSolutions`** (`HM.PerturbationSolutions`): `sylOp`,
  `sylvester_bijective_iff`.
- **Mathlib**: `Matrix.J`, `Matrix.symplecticGroup`, `SymplecticGroup.inv_eq_symplectic_inv`,
  `SymplecticGroup.det_eq_one`, `SymplecticGroup.map_mem`, the spectral theorem.
- `PartialInformation` and `HMPerturbationSolutions` are used only through the modules above.

## §5.1 Introduction (p. 129)

| Source | Claim | Lean |
| --- | --- | --- |
| §5.1 | Overview | not formalised (narrative) |

## §5.2 The optimal linear regulator (pp. 130–132)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.2.1) | The regulator; Miao's `LSProblem` with `Q`, `R` exchanged | `lqp`, `reg_loss_eq` |
| (5.2.2)–(5.2.4) | Bellman equation with `V = −x'Px`; maximiser `u = −Fx` | `eq_5_2_2` |
| (5.2.3), (5.2.5) | First-order condition and `F = (Q + B'PB)⁻¹B'PA` | `eq_5_2_3`, `gainF`, `reg_F_eq` |
| (5.2.6) | Algebraic Riccati equation; `−x'Px` solves (5.2.2) iff `P = ric(P)` | `ric`, `reg_T_eq`, `eq_5_2_6`, `reg_ric_transpose`, `reg_ric_posSemidef` |
| fn 1 | Matrix differentiation rules | `appA_grad_quad`, `appA_grad_bilinear_y`, `appA_grad_bilinear_z` |
| p. 131, (5.2.7) | Riccati iteration from `P₀ = 0` converges to the unique PSD solution; policies converge | `eq_5_2_7`, `eq_5_2_7_detectable`, `eq_5_2_9` |
| fn 2 | Stable `A` suffices | `footnote_5_2` |
| p. 131 | Exercise 5.1 cross term | `exercise_5_1_a` |
| (5.2.8)–(5.2.9) | Discounted regulator and its Riccati equation; reduction to `(√βA, √βB)` | `eq_5_2_9_scaling`, `reg_discount_rescale`, `reg_toSS_riccati`, `eq_5_2_9` |
| p. 132 | `V(x₀) = −x₀'Px₀`, `F = β(Q + βB'PB)⁻¹B'PA` optimal | `reg_optimal` |
| p. 132 | olrp.m and other Matlab programs | not formalised (code) |
| (5.2.10) | Policy evaluation: Lyapunov equation, unique solution | `eq_5_2_10`, `pval`, `pval_eq_PF` |
| p. 132 | Series `Pⱼ = ∑ βᵏ(A − BFⱼ)'ᵏ(R + Fⱼ'QFⱼ)(A − BFⱼ)ᵏ` when eigenvalues `< 1/√β` | `pval_hasSum` |
| p. 132 | `x₀'Pⱼx₀` is the value of using `Fⱼ` forever | `eq_5_2_10_value` |
| (5.2.11) | Improvement: optimal rule of the two-period problem | `eq_5_2_11` |
| §5.2.3 | Policy iteration (convergence beyond the text, decision 5) | `piF`, `piF_eq_piSeq`, `policy_iteration`; core `piSeq`, `pi_TF_gain_le`, `pi_stable_of_le`, `pi_PF_le`, `pi_step`, `pi_tendsto_TF`, `pi_converges`, `pi_le_of_tendsto`, `pi_ge_of_tendsto`, `pi_toSS_closedLoop`, `pi_toSS_costMat`, `pi_toSS_gain` |
| p. 132, fn 3 | policyi.m faster; dlyap.m, doublej.m | not formalised (code, speed claim) |

## §5.3 The stochastic regulator (pp. 133–135)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.3.1)–(5.3.3) | Stochastic regulator, `Eε = 0`, `Eεε' = I` (second moments only) | `reg_bellObj_eq` (with Miao's `LSShockLaw`) |
| (5.3.4)–(5.3.6) | `v(x) = −x'Px − d`, `d = β(1 − β)⁻¹tr(PCC')`, maximiser `u = −Fx` | `eq_5_3_4`, `eq_5_3_6` |
| p. 134 | Expanding the expectation; `Eε'C'PCε = tr(PCC')` | `eq_5_3_expectation`, `eq_5_3_trace` |
| p. 133 | Certainty equivalence principle | `certainty_equivalence_5_3` |
| §5.3.1, fn 4 | Discussion; no precautionary savings | not formalised (narrative) |

## §5.4 Shadow prices and stability (pp. 135–137)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 135 | The Lagrangian of the Bellman equation | `shadowLag`, `eq_5_4_1_variation` |
| (5.4.1) | FOCs; `u = −(Q + B'PB)⁻¹B'PAx`, `μ_{t+1} = Px_{t+1}` | `eq_5_4_1` |
| p. 136 | Closed loop `x_t = (A − BF)ᵗx₀` | `stab_closed_loop` |
| p. 136 | `x_t = DΛᵗD⁻¹x₀`; stable iff all eigenvalues `< 1` in modulus | `stab_eigen_solution`, `stab_eigen_stable_iff` (general: Miao's `ls_stable_iff_tendsto`) |
| fn 6, 7, 8, 9 | Unit eigenvalue for constants; literature; stationary distribution | not formalised (remarks) |
| Assumption A.1, Prop. 1 | `R ≻ 0`: finite cost implies `x_t → 0` | `proposition_5_1`, `proposition_5_1_closed_loop` |
| Assumption A.2 | `R = T'R*T` | `assumption_A2` |
| Prop. 2 | `x*₁ₜ → 0` | `proposition_5_2` |
| Definition | Stabilizability | `definition_5_4_stabilizable` |
| Theorem | Stabilizable and `R ≻ 0` ⇒ `A − BF` stable | `theorem_5_4` |

## §5.5 A Lagrangian formulation (pp. 138–142)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.5.1)–(5.5.2) | FOCs along the optimal path; envelope condition `μ₀ = Rx₀ + A'μ₁` | `eq_5_5_2`, `lag_ric_eq` |
| p. 138 | `L(x_{t+1}, μ_{t+1}) = N(x_t, μ_t)` | `lagL`, `lagN`, `eq_5_5_3_system` |
| p. 139 | `L` has full rank iff `A` does | `lag_det_L` |
| (5.5.3)–(5.5.4) | `M = L⁻¹N` | `lagM`, `eq_5_5_4` |
| (5.5.5) | `M` is symplectic | `eq_5_5_5`, `lag_S_symm` |
| p. 139 | `J⁻¹ = J' = −J` | `symp_J_inv` |
| (5.5.6) | `M' = J⁻¹M⁻¹J` | `eq_5_5_6` |
| pp. 139–140 | Eigenvalues in reciprocal pairs | `symp_det_inv`, `symp_reciprocal`, `eq_5_5_reciprocal` |
| (5.5.7)–(5.5.8) | `y_t = VWᵗV⁻¹y₀` | `eq_5_5_8` |
| (5.5.9) | Powers of the block triangular `W`; recursion for `W_{12,t}` (corrected) | `w12`, `eq_5_5_9`, `eq_5_5_9_printed_false` |
| (5.5.10)–(5.5.11) | Stability forces `y*₂₀ = 0` | `lag_unstable_zero`, `lag_stable_coord` |
| p. 141 | `−(V²²)⁻¹V²¹ = V₂₁V₁₁⁻¹`; (5.5.12) | `eq_5_5_12_identity` |
| (5.5.13) | `P = V₂₁V₁₁⁻¹`; stable subspace = graph of `P` (decision 5) | `lag_stable_graph`, `lag_M_graph`, `eq_5_5_13` |
| p. 141 | A worked instance of all hypotheses (golden ratio) | `lag_example`, `lag_eigen_scalar` |
| pp. 141–142, fn 12, 13 | Method for systems without reciprocal pairs; Schur programs | `lag_stable_graph` (general `M`); programs not formalised |

## §5.6 The Kalman filter again (pp. 142–143)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.6.1) | State-space system (second-moment form, `R = DD'`) | `kal_sys` (LS `TimeSeries`) |
| (5.6.2) | `x̂_{t+1} = (A − K_tG)x̂_t + K_ty_t` | `eq_5_6_2` |
| (5.6.3a) | Kalman gain | `eq_5_6_3a` |
| (5.6.3b) | Riccati recursion (corrected `GΣ_tA'`) | `eq_5_6_3b`, `eq_5_6_3b_printed_false` |
| (5.6.4) | Innovation representation | `eq_5_6_4` |
| p. 143 | `a_t = G(x_t − x̂_t) + v_t` | `eq_5_6_innov` |
| (5.6.5) | `Ea_ta_t' = GΣ_tG' + R` | `eq_5_6_5` |
| p. 143, fn 15 | Duality of (5.6.3) and (5.2.7) | `kalman_dual`, `kalman_dual_iterate` |
| fn 14, 16 | Derivation in Ch. 2; kfilter.m | LS `TimeSeries`; code not formalised |

## §5.7 Concluding remarks (p. 144)

| Source | Claim | Lean |
| --- | --- | --- |
| §5.7 | Remarks | not formalised (narrative) |

## Appendix A. Matrix formulas (p. 144)

| Source | Claim | Lean |
| --- | --- | --- |
| App. A | `∂a'x/∂x = a` | `appA_grad_linear` |
| App. A | `∂x'Ax/∂x = (A + A')x` | `appA_grad_quad` |
| App. A | `∂²x'Ax/∂x∂x' = A + A'` | `appA_hessian` |
| App. A | `∂x'Ax/∂A = xx'` | `appA_deriv_A` |
| App. A | `∂y'Bz/∂y = Bz`, `∂y'Bz/∂z = B'y` | `appA_grad_bilinear_y`, `appA_grad_bilinear_z` |
| App. A | `∂y'Bz/∂B = yz'` | `appA_deriv_B` |
| App. A | Discrete Sylvester equation: unique solution iff `λᵢδⱼ ≠ 1` | `appA_sylvester`, `appA_inv_eigen` |
| App. A | Discrete Lyapunov equation | `appA_lyapunov` |

## Exercises (pp. 145–155)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 5.1(a) | Cross-term regulator: policy and Riccati equation (1) | `lqpH`, `ricH`, `gainH`, `exq_T_eq`, `exq_F_eq`, `exq_loss_eq`, `exercise_5_1_a`, `exercise_5_1_a_riccati` |
| Ex 5.1(b) | Matlab program | not formalised (code) |
| Ex 5.2 | (5.2.10)–(5.2.11) implement policy improvement | `exercise_5_2` |
| Ex 5.3(a) | Household problem as a regulator | `ex53A`, `ex53B`, `ex53h`, `exercise_5_3_a` |
| Ex 5.3(b) | Matlab computation | not formalised (numerical) |
| Ex 5.4(a) | Durables/habits as a regulator | `ex54A`, `ex54B`, `ex54g`, `exercise_5_4_a` |
| Ex 5.4(b)–(c) | Matlab computations | not formalised (numerical) |
| Ex 5.4(d) | Interpretation | not formalised (narrative) |
| Ex 5.5 | `E∑βʲy_{t+j} = [(I − βA)⁻¹x_t]₁` for the ARMA(2,1) state | `ex55A`, `ex55C`, `exercise_5_5_state`, `exercise_5_5_decomp`, `exercise_5_5` |
| Ex 5.5(a)–(b) | Matlab program and evaluation | not formalised (code, numerical) |
| Ex 5.6(a) | Recursive algorithm for `v₀` | `ex56A`, `ex56C`, `ex56H`, `exercise_5_6_state`, `exq_bellman`, `exercise_5_6_a` |
| Ex 5.6(b) | Conditions for `v₀ < ∞` | `exercise_5_6_b` |
| Ex 5.7(a) | Program for equilibria | not formalised (code); the equilibrium paths in closed form: `caganEq`, `caganP`, `caganC2`, `exercise_5_7_solution` |
| Ex 5.7(b) | Continuum of equilibria, minimal `p₀` | `exercise_5_7_b` |
| Ex 5.7(c) | Convergence of inflation and money growth to the high rate | `exercise_5_7_c`, `exercise_5_7_stationary`, `cagan_roots`, `caganDisc`, `caganLo`, `caganHi` |
| Ex 5.7(d) | Unique low-inflation equilibrium | `exercise_5_7_d` |
| Ex 5.7(e)–(f) | Larger deficit; Laffer curve | `exercise_5_7_e`, `exercise_5_7_numbers` (the computation at `g = .05` and `.075`) |
| Ex 5.8(a) | Tax smoothing as an LQ problem | `ex58A`, `ex58B`, `ex58C`, `exercise_5_8_a`, `exq_certainty` |
| Ex 5.8(b) | Law of motion under the optimal rule | `exercise_5_8_b` |
| Ex 5.8(c)–(e) | VAR representation and identification | not formalised (econometric) |
| Ex 5.9 I(a) | Planning problem as an LQ problem | `ex59A`, `ex59B`, `ex59C`, `exercise_5_9_a` |
| Ex 5.9 I(b) | Decision rules independent of `σ_b`, `σ_d` | `exercise_5_9_b`, `exq_certainty` |
| Ex 5.9, p. 151 | Hall–Friedman condition (corrected) | `exercise_5_9_return` |
| Ex 5.9 I(c) | Algorithm | `eq_5_2_9`, `policy_iteration` (the Riccati and Howard algorithms) |
| Ex 5.9 II(a)–(b) | Maximum likelihood and Bayesian estimation | not formalised (estimation) |
| Ex 5.10(a) | Value of a fixed rule | `ex510A`, `ex510C`, `exercise_5_10_a`, `exq_bellman` |
| Ex 5.10(b) | Howard improvement | `ex510Au`, `exercise_5_10_b`, `exercise_5_1_a` |
| Ex 5.11(a) | Firm's Bellman equation | `ex511A`, `ex511R`, `exercise_5_11_a` |
| Ex 5.11(b) | Matlab computation | not formalised (numerical) |
| Ex 5.12(a) | Firm with demand shocks | `ex512A`, `ex512R`, `exercise_5_12_a` |
| Ex 5.12(b) | Matlab computation | not formalised (numerical) |
| Ex 5.13(a) | Permanent income Bellman equation | `ex513A`, `exercise_5_13_a` |
| Ex 5.13(b)–(d) | Computations, eigenvalues, `ε = 0` | not formalised (numerical) |
| Ex 5.14(a) | Permanent income with `y_{t−3}` | `ex514A`, `exercise_5_14_a` |
| Ex 5.14(b)–(d) | Computations | not formalised (numerical) |

Beyond the text, deferred (proposal decision 5): none of the deferred items belong to this
chapter.
