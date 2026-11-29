# Source map: Ljungqvist and Sargent, Chapter 3

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 3, Dynamic Programming, printed pp. 105–114. Lean names are relative to
`LS.DynamicProgramming`. Departures from the book are in [corrections](corrections.md).

Reused from dependencies:
- **SLP `DeterministicDP`** (`StokeyLucasPrescott.DeterministicDP`): `theorem_4_6`,
  `theorem_4_8`, `theorem_4_10`, `theorem_4_11`, `fixedPoint_eq_vstar`, `policy_plan_optimal`
  and Assumptions 4.3, 4.4, 4.7, 4.8 (findings 1–4, footnote 4).
- **SLP `StochasticDP`** (`StokeyLucasPrescott.StochasticDP`): `theorem_9_6` ((3.2.3)–(3.2.4)).
- **LS `FunctionalAnalysis`** (`LS.FunctionalAnalysis`): `detSystem`, `detValue_eq_tsum`,
  `PolicySystem.policyIteration_mono`, `PolicySystem.policyIteration_tendsto`,
  `PolicySystem.vstar_fixed` (Howard's algorithm).
- **`Extensions/PolicyIterationNewton`** (`DPExtensions.PolicyIterationNewton`):
  `PolicyModel.newton_identity`, `PolicyModel.linear_rate`, `PolicyModel.quadratic_rate`
  (footnote 6).
- **HM `BasicModels`** (`HM.BasicModels`): `lx_linear_rec_tendsto` (the constants of value
  iteration), `fig_1_4_converges` (convergence of capital).

Declared but not needed: Miao's `InfiniteHorizonDP` (the unbounded log returns are handled by a
direct verification theorem, `bm_optimal`, `exercise_3_1_e`).

## §3.1 Sequential problems (pp. 105–107)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.1.1), p. 105 | The sequence problem, `r` concave, constraint set convex and compact | `findings_1_2_3` (SLP Assumptions 4.3, 4.4, 4.7, 4.8) |
| p. 105 | `{(x_{t+1}, x_t)}` compact with `x_t ∈ ℝⁿ` | impossible: `graph_not_compact` (correction 1) |
| (3.1.2), p. 105 | The recursive solution `u_t = h(x_t)`, `x_{t+1} = g(x_t, u_t)` solves the problem | `eq_3_1_2_optimal` |
| (3.1.3), p. 105 | `V(x₀)` is the value of the sequence problem | `findings_1_2_3` (bounded case), `bm_optimal` (Brock–Mirman) |
| (3.1.4)–(3.1.6), p. 106 | The Bellman equation and the policy attaining it | `findings_1_2_3`, `eq_3_1_2_optimal` |
| p. 106, fn. 2 | Conditions making (3.1.4) well behaved | SLP Assumptions 4.3, 4.4, 4.7, 4.8 in `findings_1_2_3` |
| Finding 1, p. 107 | Unique strictly concave solution | `findings_1_2_3` (strictly concave `r`); fails for concave `r`: `finding_1_counterexample` (correction 2) |
| Finding 2, p. 107 | `V_j → V` from any bounded continuous `V₀` | `findings_1_2_3` (rate `βⁿ`) |
| Finding 3, p. 107 | Unique time-invariant optimal policy | `findings_1_2_3` (unique, continuous), `eq_3_1_2_optimal` |
| Finding 4, p. 107 | Off corners `V` is differentiable | `finding_4` |
| (3.1.7), p. 107 | First-order condition `r₂ + βV′(g)g₂ = 0` | `eq_3_1_7` |
| (3.1.8), p. 107 | Envelope condition with differentiable `h` | `eq_3_1_8` |
| (3.1.9), p. 107 | `V′(x) = r₁(x, h(x))` when `x̃ = g(u)` | `eq_3_1_9` |
| fn. 3, p. 107 | Subscripts 1, 2 are the `x` and `u` derivatives | `Dr.comp (inl ℝ E U)`, `Dr.comp (inr ℝ E U)` in `eq_3_1_7`–`eq_3_1_9` |
| fn. 4, p. 107 | Differentiability without a differentiable `h` (Benveniste–Scheinkman) | `eq_3_1_9_fermat`, `eq_3_1_9_concave` |
| fn. 1, p. 105 | References | citation |

## §3.1.1 Three computational methods (pp. 108–109)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.1.10), p. 108 | Value function iteration from `V₀ = 0` | `findings_1_2_3`; in the example `bm_vfi_zero`, `bm_vfi_step` |
| fn. 5, p. 108 | Uniform convergence of (3.1.10) (Appendix A) | `findings_1_2_3` (sup-norm rate) |
| p. 108 | Guess and verify relies on uniqueness | `findings_1_2_3` (bounded case); for the log example uniqueness is replaced by `bm_optimal` (correction 4) |
| p. 108, steps 1–3 | Howard's improvement algorithm: `V_{h_j} = ∑ βᵗ r`, improvement, convergence | `howard_algorithm` |
| p. 109 | Conditions for convergence in Appendix A | `howard_algorithm` (via `PolicySystem`) |
| p. 109 | Policy improvement "often converges faster" | computational claim; not formalised (Exercise 3.1 shows one-step convergence: `exercise_3_1_c`, `exercise_3_1_d`) |
| fn. 6, p. 109 | Policy iteration implements Newton's method | `fn_6_newton` |
| fn. 6, p. 109 | It converges quadratically, VFI linearly | corrected: `fn_6_rates` (linear always, quadratic under a Lipschitz condition) (correction 3); VFI linear: `findings_1_2_3` |
| p. 109 | Narrative on computation and the two analytic classes | narrative |

## §3.1.2 Cobb–Douglas transition, logarithmic preferences (pp. 109–110)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.1.11), p. 109 | The Brock–Mirman problem | `bm_optimal` (feasible plans), `bmv` |
| p. 110 | The one-period maximisation | `bm_log_max`, `bm_log_max_eq`, `bmg` |
| p. 110 | `v₁`: `c = Ak^α`, `k̃ = 0`, `v₁ = ln A + α ln k` | `bm_vfi_zero`, `bm_v1` |
| p. 110 | `v₂` and its policy | `bm_v2` (the printed formula), `bm_vfi_step` |
| p. 110 | "Continuing": the iterates `v_n` | `bmb`, `bma`, `bmv`, `bm_vfi_step`, `bm_b_closed`, `bmb_nonneg`, `bmb_succ_pos`, `bm_log_Ak` |
| p. 110 | Limiting policies `c = (1 − βα)Ak^α`, `k̃ = βαAk^α` | `bm_policy_limit`, `bmb_tendsto` |
| p. 110 | Limiting value `v(k) = E + F ln k` | `bm_value_limit`, `bma_tendsto`, `bm_forcing_tendsto`, `bmg_continuousAt`, `bmg_limit`, `bmE`, `bmF` |
| (3.1.12), p. 110 | The guess `E + F ln k`; solving gives `F`, `E` | `eq_3_1_12`, `eq_3_1_12_bellman` |
| (3.1.13), p. 110 | First-order condition: `k̃ = βF/(1 + βF) Ak^α` | `eq_3_1_13`, `eq_3_1_13_max` |
| (3.1.14), p. 110 | `k̃ = βαAk^α` | `eq_3_1_14` |
| p. 110 | `F = α[1 + αβ + (αβ)² + …]` | `bmF_hasSum` |
| p. 110 | `ln k_{t+1} = ln Aβα + α ln k_t`, `k_t → k_∞`, `k_∞^{α−1} = (Aβα)⁻¹` | `bm_capital` |
| — (beyond the text) | `E + F ln k` is the value of the sequence problem, attained by (3.1.14) | `bm_pathwise_bound`, `bm_hasSum_linrec`, `bm_optimal` |
| fn. 7–8, p. 109–110 | References; "method of undetermined coefficients" | citation |

## §3.1.3–3.1.4 Euler equations (pp. 111–112)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 111 | `r₂(x_t, u_t) + βr₁(x_{t+1}, u_{t+1})g′(u_t) = 0` | `euler_3_1_3` |
| p. 111 | Elimination of `u_t` gives a second-order difference equation | narrative (an instance is (3.1.17)) |
| (3.1.15), p. 111 | The Ramsey Bellman equation | hypotheses of `eq_3_1_16`, `eq_3_1_17` |
| (3.1.16), p. 111 | `v′(k) = u′(f(k) − k̃) f′(k)` | `eq_3_1_16` |
| p. 111 | First-order condition `−u′(f(k) − k̃) + βv′(k̃) = 0` | `eq_3_1_15_foc` |
| (3.1.17), p. 111 | `u′(f(k) − k̃) = βu′(f(k̃) − k̂) f′(k̃)` | `eq_3_1_17`; instance `eq_3_1_17_brock_mirman` |
| p. 112 | `1 = βu′(c_{t+1})/u′(c_t) f′(k_{t+1})` | `eq_3_1_17_ratio` |

## §3.2 Stochastic control problems (pp. 112–113)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.2.1)–(3.2.2), p. 112 | The stochastic problem with i.i.d. shocks | a probability measure `μ` on the shocks in `sto_foc`–`sto_euler`; SLP `Model.first` in `eq_3_2_4` |
| p. 112 | Recursive structure | narrative |
| (3.2.3), p. 113 | The stochastic Bellman equation | `eq_3_2_4`; log instance `exercise_3_1_d` |
| (3.2.4), p. 113 | Iterating from any bounded continuous `V₀` | `eq_3_2_4` |
| p. 113, fn. 9 | Versions of the four properties | `eq_3_2_4` (SLP Theorem 9.6) |
| p. 113 | First-order condition, differentiating under `E` | `sto_foc` |
| p. 113 | Envelope condition with differentiable `h` | `sto_envelope` |
| p. 113 | `V′(x) = r₁(x, h(x))` when `x` is not in the transition | `sto_bs` |
| p. 113 | The stochastic Euler equation | `sto_euler`; instance `sto_euler_log` |

## §3.3 Concluding remarks (p. 114)

| Source | Claim | Lean |
| --- | --- | --- |
| §3.3 | Summary | narrative |

## Exercise

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 3.1, p. 114 | `J₀(k₀, θ₀)` for the policy `h₀` | `exLogY`, `exLogY_succ`, `exLogY_integral`, `exJ`, `exercise_3_1_a`, `exercise_3_1_a_kθ` |
| Ex 3.1 | `E J₀(k′, θ′)` | `exercise_3_1_b` |
| Ex 3.1 | The improvement step gives `h₁ = αβ` | `exercise_3_1_c` |
| Ex 3.1 | Successive `h_j` have converged (`h₂ = h₁`) | `exercise_3_1_d` |
| Ex 3.1 | `h₁` is the optimal policy | `exercise_3_1_e` (all plans), `exercise_3_1_f` (policy class) |

## Beyond the text, deferred

None for this chapter: the proposal's beyond-the-text items concern later chapters. The
verification theorem for unbounded log returns that the chapter needs is proved here
(`bm_optimal`, `exercise_3_1_e`).

## Not formalised

| Source | Content | Reason |
| --- | --- | --- |
| §3.1.1, p. 109 | Relative speed of policy iteration and VFI in practice | computational claim |
| §3.3 | Concluding remarks | narrative |
