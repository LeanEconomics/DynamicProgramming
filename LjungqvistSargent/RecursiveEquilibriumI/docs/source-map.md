# Source map: Ljungqvist and Sargent, Chapter 7

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 7, Recursive Competitive Equilibrium: I, printed pp. 225–248. Lean names are
relative to `LS.RecursiveEquilibriumI`. Departures from the book are in
[corrections](corrections.md).

Reused from dependencies:
- **Miao `LinearQuadratic`** (`Miao.LinearQuadratic`): the finite-horizon regulator
  `LSFinProblem` with `stage`, `P`, `Fg`, `P_succ`, `P_hor`, `ls_finite_seq_optimal`
  (Proposition 9.2.1 along deterministic paths), `LSProblem.T`, `F`, `G`, `N`, `loss`,
  `JointPSD`, `ls_jointPSD_of_loss`; the spectral-radius layer `SS.specRad`, `SS.summable_pow`,
  `SS.neumann_series`; `SS.LQProblem.posSemidef_iff_real`,
  `SS.LQProblem.posSemidef_transpose_mul_mul`.
- **Mathlib**: intermediate value theorem, Fermat's theorem (`IsLocalMax.hasDerivAt_eq_zero`),
  geometric and polynomial-geometric series, interval integrals, Dirac measures.
- `LSLinearQuadraticDP` and `EulerTransversality` are declared dependencies; the time-varying,
  unbounded-return Euler/transversality argument of §7.2 is proved here (`QuadraticAdjustment`)
  because `EulerTransversality.euler_tvc_sufficient` needs time-invariant returns and
  nonnegative shadow values.

## §7.1 An equilibrium concept (p. 225)

| Source | Claim | Lean |
| --- | --- | --- |
| §7.1 | Overview of the two equilibrium concepts | not formalised (narrative) |

## §7.2 Example: adjustment costs (pp. 226–228)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.2.1)–(7.2.3) | Firm's objective, return, inverse demand | `firmF`, `firmReturn`, `qaR`, `qaPartial` |
| (7.2.4) | Perceived law `Y' = H₀ + H₁Y` | `lawH` |
| (7.2.5) | Firm's Bellman equation, solved by the value of the policy | `eq_7_2_5`, `firmV`, `qa_bellman`, `qaValue`, `qaPath`, `qaPath_succ`, `qaR_shift` |
| (7.2.6) | Euler equation `−d(y' − y) + βv_y(y', Y') = 0` | `eq_7_2_6`, `qaEuler`, `qa_euler_necessary` |
| p. 227 | Benveniste–Scheinkman `v_y = A₀ − A₁Y + d(y' − y)` | `firm_envelope`, `firmV_affine`, `firm_tsum_Y`, `qaShadow` |
| (7.2.7) | Euler equation in sequence form along the policy path | `eq_7_2_7`, `firm_qaEuler`, `firm_euler_alg` |
| (7.2.8) | Transversality condition | `eq_7_2_8`, `qa_tvc` |
| p. 227 | "Solving (7.2.5) … incorporates (7.2.7) and (7.2.8)": Euler + TVC sufficient, Euler necessary, for unbounded quadratic returns | `qa_step`, `qa_bound`, `qa_sufficient`, `qa_euler_necessary`, `firm_optimal`, `firm_growth`, `qaAdmissible`, `qaOptimal` |
| (7.2.9) | Policy `h(y, Y) = y + κ₀ − κ₂Y` | `firmH`, `firmK0`, `firmK2`, `firmPol`, `firmPath`, `firmPath_succ`, `firmPath_add` |
| p. 227 | Growth bounds used for the unbounded returns | `PolyBounded`, `qa_pb_C_nonneg`, `qa_one_le_pow`, `qa_pow_le_pow`, `qa_pb_const`, `qa_pb_add`, `qa_pb_neg`, `qa_pb_sub`, `qa_pb_mul`, `qa_pb_rec`, `qa_succ_pow_le`, `qa_weight_summable`, `qa_pb_summable`, `qa_pb_sq_tendsto`, `qa_pb_shift`, `qa_pb_qaR`, `firm_Y_pb`, `firm_path_pb`, `firm_price_pb`, `firm_R_pb`, `firm_qaF`, `firm_one_sub_ne`, `firmPrice` |
| (7.2.10) | Actual law `Y' = nh(Y/n, Y)` | `eq_7_2_10`, `mapM` |
| p. 228 | Definition of recursive competitive equilibrium | `IsRCE`, `rce_of_fixed`, `rce_exists` |
| p. 228 | `H` of an REE is a fixed point of `M` | `rce_fixed_point`, `ree_iff`, `ree_H1_iff`, `reeQuad` |
| p. 228 | Existence and uniqueness of the equilibrium (made precise) | `ree_exists_unique`, `ree_quad_unique`, `ree_quad_continuous`, `ree_root_bracket` |
| p. 228 | Steady state | `ree_steady_state` |
| p. 228 | `M` is not a contraction; iterations can diverge | `ree_not_contraction`, `ree_iteration_diverges`, `ree_example_M`, `ree_example_iterate`, `mapM_snd` |
| fn 5 | Relaxation `γM + (1 − γ)I` | `footnote_7_5`; learning literature not formalised (narrative) |
| fns 2–4 | Citations | not formalised (narrative) |

## §7.2.1 A planning problem (pp. 229–230)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.2.11) | Surplus `∫₀^Y (A₀ − A₁x)dx − .5d(Y' − Y)²` | `eq_7_2_11`, `plannerF` |
| (7.2.12)–(7.2.13) | Planner's objective and Bellman equation | `eq_7_2_13`, `plannerV`, `plannerPol`, `planner_path`, `planner_qaF`, `planner_pb`, `planner_R_pb` |
| (7.2.14) | Planner's Euler equation | `eq_7_2_14` |
| (7.2.15) | Benveniste–Scheinkman for the planner | `eq_7_2_15`, `planner_value`, `planner_iterate` |
| (7.2.16) | Second-order difference equation | `eq_7_2_16`, `planner_euler_alg` |
| p. 230 | With `y_t = Y_t`, (7.2.16) and (7.2.7) are identical | `planner_firm_euler` |
| p. 230 | Planner's optimal law is the equilibrium law | `planner_iff_ree`, `planner_optimal`, `planner_sufficient` |
| fn 6 | Welfare theorems | not formalised (narrative) |

## §7.3 Recursive competitive equilibrium (pp. 231–232)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.3.1)–(7.3.5) | Agent's Bellman equation with `x' = g`, `X' = G`, `Z' = ζ` | `RCEModel`, `RCEModel.SolvesBellman` |
| (7.3.6) | Actual law `G_A(X, Z) = g(X, X, Z, h(X, X, Z))` | `RCEModel.actualLaw` |
| p. 231 | Definition of recursive competitive equilibrium | `RCEModel.IsRCE`, `firmModel`, `firmModel_isRCE`, `firmModel_rce_exists` |
| p. 232 | `G` is an outcome; no free parameters in expectations | `rce_G_outcome` |

## §7.4 Equilibrium human capital accumulation (pp. 232–234)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.4.1) | `θ_{t+1} = ρθ_t + σε_{t+1}`, `N_{t+1} = δN_t + n_{t−3}`; state `[θ_t, N_{t+3}]` suffices | `stock`, `inflow`, `ttbStock`, `eq_7_4_1`, `eq_7_4_1_theta`, `stock_shift` |
| (7.4.2) | Profligate state and shadow wage `w̃ = S_wX̃` | `eq_7_4_2_shadow_affine` (needs a constant) |
| p. 233 | Planner as stochastic regulator, `n_t = −FX_t` | not formalised (computational; the regulator theory is LS Chapter 5) |
| (7.4.3) | Firm's first-order condition | `eq_7_4_3` |
| (7.4.4) | Household's objective | `hhObj`, `HHOptimal`, `hh_optimal_zero_wage` |
| (7.4.5) | Stock formula (corrected) | `eq_7_4_5`, `eq_7_4_5_printed_false`, `eq_7_4_5_coeff` |
| p. 233 | `∂∑βʲw_{t+j}N_{t+j}/∂n_t = β⁴∑(βδ)ʲw_{t+j+4}` | `eq_7_4_5_deriv`, `ttb_pv_perturb`, `ttb_perturb`, `stock_perturb`, `inflow_update` |
| (7.4.6) | Household's first-order condition (supply of entrants) | `eq_7_4_6` |
| p. 234 | Definition of the rational expectations equilibrium; demand = supply | `eq_7_4_3`, `eq_7_4_6` (the two first-order conditions it equates) |

## §7.5 Equilibrium occupational choice (pp. 234–238)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.5.1) | Production function | `eq_7_5_8` (with the factor `.5` of (7.5.5)) |
| (7.5.2)–(7.5.4) | Laws of motion for `U` (lag 0), `S` (lag 2), `n_U + n_S = n` | `ttbStock`, `famObj` |
| (7.5.5)–(7.5.6) | Planner as stochastic regulator | not formalised (computational; LS Chapter 5) |
| (7.5.7) | Shadow wages `f₁ − f₂[U; S]` | `eq_7_5_8` |
| p. 236 | PV of entering as unskilled: `βS_U(I − βδ_U(A − BF))⁻¹(A − BF)X` | `eq_7_5_pv_unskilled`, `occ_neumann_hasSum` |
| p. 236 | PV of entering as skilled: `β³S_S(I − βδ_S(A − BF))⁻¹(A − BF)³X` | `eq_7_5_pv_skilled` |
| (7.5.8) | Firm's static problem: wages = marginal products | `eq_7_5_8` |
| (7.5.9)–(7.5.10) | Family's problem | `famObj`, `FamOptimal`, `fam_optimal_zero_wage` |
| p. 237 | Family's first-order condition | `eq_7_5_foc` |
| (7.5.11) | Present-value equalisation with `e = 0` (corrected) | `eq_7_5_11`, `eq_7_5_11_printed_false` |
| p. 237 | `Ã = A − BF` in equilibrium | not formalised (requires the stochastic planner) |

## §7.6 Markov perfect equilibrium (pp. 238–239)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.6.1)–(7.6.3) | Duopoly returns | `duoR`, `eq_7_6_3` |
| (7.6.4)–(7.6.5) | Bellman equation given the rival's rule | `MPEBellman` |
| p. 239 | Definition of Markov perfect equilibrium | `IsMPE`, `mpe_instance` |
| p. 239 | Euler equation of an MPE | `mpe_euler` |
| (7.6.6)–(7.6.7) | Iteration; its fixed points are the MPE | `MPEStep`, `mpe_iff_fixed` |
| fn 10 | Levhari–Mirman | not formalised (citation) |

## §7.7 Linear Markov perfect equilibria (pp. 240–243)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.7.1)–(7.7.3) | The two-player LQ game | `LQGame`, `LQGame.IsPath`, `LQGame.loss1`, `LQGame.loss2` |
| p. 241 | Definition of MPE with linear rules | `LQGame.Best1`, `LQGame.Best2`, `LQGame.IsMPE` |
| p. 241 | Each player's problem is a regulator | `LQGame.prob1`, `LQGame.prob2`, `LQGame.lq_loss1`, `LQGame.lq_loss2`, `LQGame.lq_path1`, `LQGame.lq_path2`, `LQGame.lq_quad_neg` |
| p. 241 | Riccati rule is a best response | `LQGame.lq_best1`, `LQGame.lq_best2` |
| (7.7.4)–(7.7.5) | Player 1's gain and Riccati recursion, `P₁_T = 0` | `LQGame.eq_7_7_4`, `LQGame.eq_7_7_5` |
| (7.7.6)–(7.7.7) | Player 2's gain and Riccati recursion, `P₂_T = 0` | `LQGame.eq_7_7_6`, `LQGame.eq_7_7_7` |
| p. 242 | Coupled recursions give the equilibrium | `LQGame.lq_mpe`, `LQGame.lq_mpe_exists_B2_zero` |
| p. 242 | (7.7.4), (7.7.6) are linear in `(F₁, F₂)` | `eq_7_7_linear`, `lq_inv_mul_iff` |
| p. 242 | Infinite horizon by `t₀ → −∞` | not formalised (computational practice, no claim) |
| §7.7.1 | Judd's inventory duopoly, nnash.m, judd.m | not formalised (code and computation) |
| fn 11 | Stackelberg games | not formalised (pointer to Chapter 19) |

## §7.8 Concluding remarks (p. 244)

| Source | Claim | Lean |
| --- | --- | --- |
| §7.8 | Summary | not formalised (narrative) |

## Exercises (pp. 244–248)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 7.1(a) | Firm's Bellman equation | `exercise_7_1_a` |
| Ex 7.1(b) | Regulator form, state `[y, Y, 1]` | `exercise_7_1_b`, `ex71R`, `ex71A`, `ex71x` |
| Ex 7.1(c) | Solve with olrp.m | `exercise_7_1_c` (exact `h₀ = 3781/39`, `h₁ = 1`, `h₂ = −361/7800`); olrp.m not formalised (code) |
| Ex 7.1(d) | Actual law with `n` firms | `exercise_7_1_d`, `eq_7_2_10` |
| Ex 7.1(e) | Euler equation | `exercise_7_1_e` |
| Ex 7.2 | Definition of REE (`y_t = Y_t`) | `exercise_7_2_def` |
| Ex 7.2(a) | Which of (i)–(iii) is an REE | `exercise_7_2_a` |
| Ex 7.2(b) | Iterative algorithm | `exercise_7_2_b`, `ree_iteration_diverges` |
| Ex 7.3(a) | Planner's Bellman equation | `exercise_7_3_a` |
| Ex 7.3(b) | Regulator form; solution `Y' = s₀ + s₁Y` | `exercise_7_3_b`, `ex73R`, `ex73x`, `exercise_7_3_c`; olrp.m numbers not formalised (code) |
| Ex 7.3(c) | Compare with 7.2(a) | `exercise_7_3_c` |
| Ex 7.4(a) | Monopolist's Bellman equation | `exercise_7_4_a`, `exercise_7_4_return`, `monopoly_law_exists` |
| Ex 7.4(b) | Solve with olrp.m | not formalised (code) |
| Ex 7.4(c) | Compare with 7.3(b) | `exercise_7_4_c` |
| Ex 7.5(a) | Define MPE of the duopoly | `exercise_7_5_a`, `IsMPE`, `mpe_instance` |
| Ex 7.5(b) | Bellman equation of each firm | `exercise_7_5_b` |
| Ex 7.5(c) | Compute with nash.m | not formalised (code) |
| Ex 7.6(a) | Define MPE of the personalities | `SCIsMPE`, `scW`, `scV`, `exercise_7_6_log` |
| Ex 7.6(b) | The recursion for `V_j`, `W_j`; meaning of `W_j` (corrected) | `exercise_7_6_b`, `exercise_7_6_b_sum`, `exercise_7_6_b_printed_false`, `scPath`, `scCons`, `scPath_succ` |
| Ex 7.6 | `δ = 1`: time consistency | `exercise_7_6_delta_one` |
| Ex 7.6 | Closed-form MPE (log utility, cake eating) | `exercise_7_6_log`, `sc_log_max`, `sc_log_W`, `scB`, `scB_pos`, `scB_succ`, `scLogRule` |
| Ex 7.6(c) | Commitment problem and its Bellman equations | `exercise_7_6_c`, `exercise_7_6_c_attain`, `planVal`, `PlanFeasible`, `greedyPlan` |
| Ex 7.7(a) | Unemployed worker's Bellman equation | `SearchBellman`, `exercise_7_7_a`, `cU` |
| Ex 7.7(b) | Form of the decision rule (reservation wage) | `exercise_7_7_b` |
| Ex 7.7(c) | `φ(U)` from the decision rule | `exercise_7_7_c` |
| Ex 7.7(d) | Recursive competitive equilibrium | `SearchRCE`, `exercise_7_7_d`, `cU_le`, `searchLaw`, `exercise_7_7_law` |

## Beyond the text

None of the decision-5 items belongs to Chapter 7. The listed deferrals (Wold decomposition,
distorting-tax existence, Zhu's Prop 2, Chamberlain–Wilson, `Ea(r; φ)` monotonicity, the
Kehoe–Levine and Alvarez–Jermann decentralisations, Ex 24.2(l)) concern other chapters.
