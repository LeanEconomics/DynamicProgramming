# Source map: Ljungqvist and Sargent, Chapter 19

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 19, "Dynamic Stackelberg Problems", printed pp. 839–855. Lean names are relative to
`LS.DynamicStackelberg`; `LS.LinearQuadraticDP` (LS Chapter 5) and `Miao.LinearQuadratic` (Miao
Chapter 9) are imported. Departures are in [corrections](corrections.md).

## §19.1 History dependence (pp. 839–840)

| Source | Claim | Lean |
| --- | --- | --- |
| §19.1 | Narrative on Kydland–Prescott, Calvo, Prescott (1977) | Not formalised (narrative) |

## §19.2 The Stackelberg problem (pp. 840–843)

| Source | Claim | Lean |
| --- | --- | --- |
| (19.2.1)–(19.2.2) | Loss `y'Ry + u'Qu`, criterion `−∑βᵗr` | `stackLoss` |
| (19.2.3) | The model; blockwise meaning | `eq_19_2_3` |
| p. 841 | Left matrix invertible iff `G₂₂` is | `model_lhs_det`, `model_lhs_isUnit` |
| (19.2.4)–(19.2.5) | `y' = Ay + Bu` with `A = L⁻¹Â`, `B = L⁻¹B̂` | `eq_19_2_4` |
| (19.2.6) | Followers' block `x_t = φ₁z_t + φ₂z_{t+1} + φ₃u_t + φ₀x_{t+1}` | `eq_19_2_6` |
| Condition A | Eigenvalues of `φ₀` below one in modulus: geometric decay | `fwd_matrix_decay` |
| (19.2.7) | Forward solution (abstract operator form) | `fwd_partial`, `fwd_summable`, `fwd_hasSum`, `fwd_unique`, `fwdSol`, `fwd_sol_eq`, `fwd_sol_norm_le` |
| (19.2.7) | Forward solution for matrices, uniqueness, existence | `fwd_matrix_hasSum`, `fwd_forcing_bound`, `eq_19_2_7`, `eq_19_2_7_unique`, `eq_19_2_7_exists` |
| (19.2.7) | Supporting lemmas | `fwdCLM`, `fwdCLM_apply`, `fwdCLM_pow_apply`, `fwd_matrix_decay_scaled`, `fwd_closed_loop_growth`, `fwd_norm_inl_le`, `fwd_norm_inr_le` |
| Footnote 6 | Eigenvalues bounded by `β^{-1/2}` suffice: **false** | `footnote_19_6_exists`, `footnote_19_6_false`; corrected `footnote_19_6_corrected` |
| Footnote 7 | References | Not formalised (citation) |
| p. 842 Remarks | `x_t` indexes followers' responses; certainty equivalence | Not formalised (narrative; certainty equivalence is LS Chapter 5's `certainty_equivalence_5_3`); deterministic model used throughout |
| Footnote 3 | Removing cross products | Not formalised here (LS Chapter 5, `exercise_5_1_a`) |

## §19.3 Timing protocol (p. 843)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition | The Stackelberg problem and a Stackelberg plan | `stackelberg_plan` (statement of optimality over all feasible `(x₀, y, u)` from `z₀`) |
| Timing i–iii | Nature, leader, follower | Not formalised (narrative) |

## §19.4 Recursive formulation (pp. 843–846)

| Source | Claim | Lean |
| --- | --- | --- |
| (19.4.1)–(19.4.2) | Subproblems 1 and 2 | `stack_value` (subproblem 1's value `y₀'Py₀`), `eq_19_4_9`, `eq_19_4_2_value` (subproblem 2) |
| (19.4.3)–(19.4.4) | Bellman equation; completing the square | `eq_19_4_3` |
| (19.4.5) | Quadratic guess solves the Bellman equation iff Riccati | `eq_19_4_5` |
| (19.4.6)–(19.4.7) | `u = −Fy`, `F = β(Q + βB'PB)⁻¹B'PA` | `eq_19_4_7` |
| (19.4.8) | `v(y₀) = −z₀'P₁₁z₀ − 2x₀'P₂₁z₀ − x₀'P₂₂x₀` | `eq_19_4_8`, `stack_P12`, `stack_P22_symm` |
| (19.4.9) | Gradient, FOC, `x₀ = −P₂₂⁻¹P₂₁z₀` | `eq_19_4_9_variation`, `stack_foc`, `stack_complete_square`, `eq_19_4_9`, `stackX0` |
| (19.4.2) | `w(z₀) = −z₀'(P₁₁ − P₁₂P₂₂⁻¹P₂₁)z₀` | `eq_19_4_2_value`, `stackSchur` |
| (19.4.10) | `μ_x = P₂₁z + P₂₂x` | `eq_19_4_10` |
| (19.4.11) | (19.4.9) iff `μ_{x0} = 0` | `eq_19_4_11` |
| p. 845 | `P ≻ 0`, `P₂₂ ≻ 0` (needed for (19.4.9)) | `stack_P_posDef`, `stack_P22_posDef` |
| p. 845 | Value of subproblem 1 and stable closed loop (LS Ch. 5) | `stack_value`, `stack_closed_loop_stable`, `stack_closed_loop_feasible` |
| §19.4.4 | Recursive representation solves the Stackelberg problem | `stackelberg_plan` |
| p. 845 Remark, footnote 9 | Shadow prices `μ_t = Ry_t + βA'μ_{t+1}`, `Qu_t + βB'μ_{t+1} = 0` | `stack_costate`, `stack_costate_path` |
| Footnote 9 | `μ_{xt} ≠ 0` for `t ≥ 1`: not unconditional | `footnote_19_9_zero`; instance `exercise_19_1_f` |
| §19.4.5, footnote 10 | Time inconsistency: continuation is Stackelberg iff `μ_{xt} = 0` | `time_inconsistency` |
| §19.2–19.4 | Closed loop and the forward solution (19.2.7) | `stack_forward` |
| Footnote 8 | See Exercise 19.2 | Exercise 19.2 below |

## §19.5 Large firm facing a competitive fringe (pp. 847–851)

| Source | Claim | Lean |
| --- | --- | --- |
| (19.5.1)–(19.5.2) | Demand curve, shock | Used in `eq_19_5_5`, `eq_19_5_6` (deterministic `v' = ρv`) |
| (19.5.3) | Fringe objective (terms involving `q_{t+1}`) | `fringeJ`, `fringeD`, `fringe_deriv`, `fringe_quadratic` |
| (19.5.4) | Fringe first-order condition, and it gives the maximum | `eq_19_5_4`, `eq_19_5_4_max` |
| (19.5.5) | Substituting the demand curve | `eq_19_5_5` |
| p. 848 | Second-order difference equation in `q̄` | `fringe_second_order`, `fringeChar` |
| p. 848 | `λ ∈ (0, 1)` exists and is unique; other root `1/(βλ)` | `fringe_lambda_exists`, `fringe_lambda_unique`, `fringe_root_reciprocal` |
| p. 848 | `q̄_{t+1} = λq̄_t + k₀ + k₁∑(βλ)ʲQ_{t+j+1} + k₂∑(βλ)ʲv_{t+j+1}` | `fringe_forward`, `fringe_pow_apply` |
| (19.5.6) | Transition law; last row is (19.5.5) | `fringeL`, `fringeAhat`, `fringeBhat`, `eq_19_5_6`, `eq_19_5_6_row` |
| (19.5.7) | `y' = Ay + Bu` written out | `fringeA`, `fringeB`, `eq_19_5_7` |
| (19.5.8)–(19.5.9) | Return `= −(y'Ry + u'Qu)`, printed `R`, `Q = c/2` | `fringeR`, `eq_19_5_9` |
| p. 849 | "solution encoded in the Riccati equation" | Bellman/Riccati steps `eq_19_4_3`, `eq_19_4_5`, `eq_19_4_7` apply (no sign on `R`); `R` indefinite: `fringe_R_not_posSemidef` |
| §19.5.3 | Numerical `F` and `x₀` | Not formalised (computational: oligopoly5.m) |
| Footnotes 11–14 | Terminology, references, program names | Not formalised |

## §19.6 Concluding remarks (p. 851)

| Source | Claim | Lean |
| --- | --- | --- |
| §19.6, footnotes 15–16 | Narrative and references | Not formalised (narrative) |

## Exercises (pp. 852–855)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 19.1(a) | `p_t = (1 − λ)m_t + λp_{t+1}`, `λ = α/(1 + α) ∈ (0, 1)` | `exercise_19_1_a` |
| Ex 19.1(a) | Forward solution `p_t = (1 − λ)∑λʲm_{t+j}` | `exercise_19_1_a_forward` |
| Ex 19.1(a) | Interpretation of (2) | Not formalised (verbal) |
| Ex 19.1(b) | Interpretation; the `.00001m²` term makes `R ≻ 0` | `exercise_19_1_b` |
| Ex 19.1(c) | Dynamic programming squared formulation: transition, loss, stabilizability | `cagY`, `cagA`, `cagB`, `cagR`, `cag_step`, `exercise_19_1_c`, `exercise_19_1_c_loss`, `exercise_19_1_stabilizable` |
| Ex 19.1(d) | Define a plan and its continuation | Definitions as in `stackelberg_plan`, `time_inconsistency` |
| Ex 19.1(e) | Recursive representation of the optimal plan | `exercise_19_1_e` |
| Ex 19.1(f) | "A continuation of an optimal plan is optimal": disagree | `exercise_19_1_f` |
| Ex 19.1(g) | Formulas for the optimal plan | `eq_19_4_5`, `eq_19_4_7`, `eq_19_4_9` instantiated in `exercise_19_1_e`; price path `exercise_19_1_forward`; programming not formalised (computational) |
| Ex 19.2(a) | `h = (1 − λ)/(1 − λ(1 + g))` solves the difference equation | `exercise_19_2_a` |
| Ex 19.2(b) | The value function `w(m) = −Wm²` | `exercise_19_2_b` |
| Ex 19.2(c) | The price belief; the maximisation in (3) | `exercise_19_2_c_price`, `mpeObj`, `mpeGamma`, `exercise_19_2_c` |
| Ex 19.2(d) | Markov perfect equilibrium as a fixed point; existence | `mpeMap`, `exercise_19_2_d` |
| Ex 19.2(e) | Algorithm | Not formalised (computational; iterate `g ↦ mpeMap g`) |
| Ex 19.2(f) | A continuation of an MPE is an MPE: yes | `exercise_19_2_f` |
| Ex 19.3(a) | Follower's Euler equation (coefficient `2A₁ + g`) | `duoJ`, `duo_eq_fringe`, `exercise_19_3_a`, `exercise_19_3_a_max` |
| Ex 19.3(b) | Leader's problem as §19.4: transition law, return | `exercise_19_3_b`, `eq_19_5_9` |
| Ex 19.3(c) | Merged monopolist's regulator return; price = monopoly value − follower value | `duoRm`, `exercise_19_3_c`; the numbers are computational |

## Beyond the text, deferred

None of the items listed as deferred in the proposal (decision 5) belongs to Chapter 19.
