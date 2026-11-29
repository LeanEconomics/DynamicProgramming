# Source map: Ljungqvist and Sargent, Chapter 4

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 4, Practical Dynamic Programming, printed pp. 115–128. Lean names are relative to
`LS.PracticalDP`. Departures from the book are in [corrections](corrections.md). The chapter has
no exercises.

Reused from dependencies:
- **HM `ValueFunctionIteration`** (`HM.ValueFunctionIteration`): `stochMDP`, `stoch_B_apply`
  (the grid problem (4.2.3)), `pi_isUnit`, `eq_7_3` ((4.5.2)), `pi_terminates` (finite
  termination of policy iteration), `toFiniteMDP`.
- **Sargent–Stachurski `MarkovDecisionProcesses`** (`SargentStachurski.MarkovDecisionProcesses`):
  `MDP`, `MDP.vstar`, `MDP.vσ_eq`, `MDP.vσ_eq_inv`, `MDP.isGreatest_T`,
  `MDP.isGreedy_iff_Tσ_eq_T`, `MDP.subgradient_of_isGreedy`, `MDP.vσ_le_vσ_of_isGreedy`,
  `MDP.isOptimal_of_hpi_fixed`, `MDP.tendsto_iterate_T`, `MDP.norm_iterate_T_sub_vstar_le`,
  `le_fixedPt_of_le_apply`.
- **Sargent–Stachurski `StochasticDiscounting`** (`SargentStachurski.StochasticDiscounting`):
  `specRad`, `specRad_le_norm`, `norm_le_of_rowsum_abs_le`, `specRad_eq_of_rowsum_eq`,
  `summable_pow_mulVec`, `inv_mulVec_eq_tsum`, `eq_add_mulVec_iff`, `pow_nonneg_entries`,
  `isContractionOn_of_blackwell`, `IsContractionOn.globallyStable_univ`.
- **`Extensions/PolicyIterationNewton`**, through `HM.ValueFunctionIteration.pi_terminates`.
- **HM `FunctionApproximation`** (`HM.FunctionApproximation`): `eq_13_25` ((4.7.4)), `eq_13_29`
  ((4.7.6)), `cheb_orth_fin` (discrete orthogonality), `chebZ`, `chebXi`, `eq_13_28` (step 4).

## §4.1 The curse of dimensionality (p. 115)

| Source | Claim | Lean |
| --- | --- | --- |
| §4.1 | Narrative on grids, polynomials and the curse of dimensionality | not formalised (narrative) |

## §4.2 Discrete-state dynamic programming (pp. 115–116)

| Source | Claim | Lean |
| --- | --- | --- |
| (4.2.1)–(4.2.2) | The savings problem on an asset grid with a Markov endowment | `SavingsGrid`, `SavingsGrid.cons`, `SavingsGrid.Γ`, `SavingsGrid.ret`, `SavingsGrid.toMDP`, `SavingsGrid.B_apply` |
| p. 116 | Feasible sets are nonempty (lowest grid point affordable) | `SavingsGrid.Γ_nonempty`, `savings_affordable_of`, `savingsExample`, `savings_half_markov` |
| (4.2.3) | The value function solves the grid Bellman equation, uniquely | `SavingsGrid.eq_4_2_3`, `SavingsGrid.eq_4_2_3_unique` |
| p. 116 | An optimal policy `a′ = g(a, s)` exists | `SavingsGrid.savings_policy_exists` |
| p. 116 | "satisfies equation (18.2.3)" | dangling reference, corrections 1 |
| p. 116 | `β(1 + r) < 1`, `u` strictly increasing and concave | not needed for these results, corrections 2 |

## §4.3 Bookkeeping (pp. 117–118)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 117 | `Rⱼ(i, h)`, the row-max operator, `T([v₁, v₂])` | `bookR`, `rowMax`, `bookT` |
| (4.3.1) | `tvⱼ = max{Rⱼ + β∑ₗ Pⱼₗ1vₗ′}` (for general `m`) | `eq_4_3_1` |
| (4.3.2) | Stacked form with the Kronecker product `P ⊗ 1` | `eq_4_3_2` |
| p. 117 | `T` is the Bellman operator of (4.2.3) | `bookT_eq_T` (when every grid point is feasible; corrections 3) |
| p. 118 | Iterating `[v₁, v₂]_{k+1} = T([v₁, v₂]_k)` converges | `bookT_iterate_tendsto`, `SavingsGrid.savings_vfi` |
| fn. 1–3 | Matlab programs, `max` in Matlab, the Kronecker product | not formalised (code); the Kronecker product is Mathlib's `⊗ₖ` |

## §4.4 Howard improvement algorithm (pp. 118–119)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 118 | The set `M` of stochastic matrices, returns `c_P` | `MDP` with `M = {P_σ}`, `c_{P_σ} = r_σ` |
| (4.4.1) | `v = max_{P ∈ M}{c_P + βPv}` | `eq_4_4_1` |
| p. 118 | `B = T − I` | `howardB` |
| (4.4.2) | Bellman equation `Bv = 0` | `eq_4_4_2` |
| (4.4.3) | `(I − βPₙ)v_{Pₙ} = c_{Pₙ}` | `eq_4_4_3` |
| (4.4.4) | Step 2: `c_{P_{n+1}} + (βP_{n+1} − I)v_{Pₙ} = Bv_{Pₙ}` iff greedy | `eq_4_4_4` |
| (4.4.5) | `v_{Pₙ} = (I − βPₙ)⁻¹c_{Pₙ}` | `eq_4_4_5` |
| (4.4.6) | `v_{P_{n+1}} = v_{Pₙ} + (I − βP_{n+1})⁻¹Bv_{Pₙ}` | `eq_4_4_6`, `howard_eq_inv_mulVec` |
| p. 119 | `βP_{n+1} − I` is "the gradient" of `B` | `howard_subgradient` (a subgradient; corrections 6) |
| p. 119, fn. 4 | Policy iteration is Newton's method for `Bv = 0` | `howard_newton` (corrections 5) |
| p. 119 | Monotone improvement; stopping at an optimum | `howard_improve`, `howard_stop` |

## §4.5 Numerical implementation (p. 120)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 120 | Selection matrices `Jⱼ` | `howardJ` |
| (4.5.1) | Returns `rⱼ(a)` of a policy | `howardR` |
| p. 120 | The block matrix `[Pⱼₗ Jⱼ]` | `howardBlockP`, `howard_blockP_isMarkov`, `howard_blockP_mulVec`, `howard_savings_Pσ_mulVec` |
| p. 120 | `[v₁; v₂] = [r₁; r₂] + β[Pⱼₗ Jⱼ][v₁; v₂]` | `howard_policy_system` |
| (4.5.2) | `[v₁; v₂] = (I − β[Pⱼₗ Jⱼ])⁻¹[r₁; r₂]` | `eq_4_5_2` |
| p. 120 | Steps 1–3: iterate to convergence | `howard_terminates` |
| p. 120 | `a′ = g(k, s)` | typo, corrections 7 |

## §4.5.1 Modified policy iteration (p. 121)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 121 | One round: iterate on the Bellman equation, evaluate the policy with (4.5.2) | `howardMPIStep`, `howardMPI` |
| p. 121 | Each round improves at least as much as the Bellman iterations | `howard_mpi_step_ge`, `howard_iterate_T_le_succ` |
| p. 121 | The scheme converges (rate `β^{k+1}` per round) | `howard_mpi_rate`, `howard_mpi_isValue`, `howard_mpi_converges`, `howard_norm_sub_le_of_le` |
| p. 121 | "until the decision rule converges" | `howard_mpi_stop` |

## §4.6 Sample Bellman equations (pp. 121–124)

| Source | Claim | Lean |
| --- | --- | --- |
| (4.6.1) | Discounted expected utility equals `u(c₀)w(λ₀)` | `eq_4_6_1` |
| (4.6.2)–(4.6.3) | Guess `V = u(c)w(λ)`; (4.6.2) iff (4.6.3) | `sbU`, `sb_U_mul`, `eq_4_6_3` |
| p. 122 | `w = [I − βP diag(λ^{1−γ})]⁻¹1` | `eq_4_6_3_solution`, `sb_L_mulVec`, `sb_specRad_lt_one`, `sb_w_ge_one` (corrections 9) |
| (4.6.4) | The risk-sensitive recursion; computing it (left to the reader) | `sbRiskT`, `eq_4_6_4` (finite state; corrections 10) |
| (4.6.5) | The operator `R_t` | `sbR`, `sb_R_sum_pos`, `sb_jensen_exp`, `sb_R_monotone`, `sb_R_add_const`, `sb_R_le_expect`, `sb_R_tendsto` |
| (4.6.6) | Lucas's cost of business cycles `Ω`; left side `u[(1 + Ω)c₀]w(λ)` | `eq_4_6_6_lhs` |
| (4.6.7) | `E₀cₜ` as a sum over paths | `sbPathSum`, `sb_pathSum_succ`, `sb_pathSum_eq`, `eq_4_6_7` |
| (4.6.8) | i.i.d. case `E₀cₜ = c₀(Eλ)ᵗ` | `sb_iid_pow_mulVec`, `eq_4_6_8` |
| p. 123 | The right side of (4.6.6) and the equation for `Ω` (i.i.d. case) | `sb_iid_specRad`, `sb_iid_w`, `sb_iid_rhs`, `eq_4_6_6_iid`, `sb_omega_exists` |
| p. 123 | The cost is a cost: `Ω ≥ 0` (Jensen) | `sb_omega_nonneg`, `sb_jensen_rpow_neg`, `sb_jensen_rpow_le`, `sb_tangent_neg`, `sb_tangent_le`, `sb_mean_pos`, `sb_tangent_mean` (corrections 11) |
| pp. 123–124 | Lucas's (1987) and Tallarini's numbers; "costs are small" | not formalised (empirical results of other papers) |

## §4.7 Polynomial approximations (pp. 124–128)

| Source | Claim | Lean |
| --- | --- | --- |
| (4.7.1) | The Hopenhayn–Nicolini Bellman equation for `C(V)` | not formalised here (the model is Chapter 21) |
| (4.7.2) | Consumption delivers the promised value | `eq_4_7_2` |
| (4.7.3) | Optimal search effort | `pnP`, `pn_p_mem`, `pn_p_hasDerivAt`, `pnEffort`, `eq_4_7_3`, `pn_effort_foc` |
| p. 125 | `p(a) = 1 − exp(ra)` | `pn_printed_p_neg` (sign error, corrections 12) |
| (4.7.4) | `Tₙ(x) = cos(n cos⁻¹x)` | `eq_4_7_4`; on `ℝ`: `pn_eq_4_7_4_counterexample` (corrections 13) |
| (4.7.5) | The approximator `Cₙ(x) = ∑ⱼ cⱼTⱼ(x)` | the sums in `eq_4_7_7` |
| (4.7.6) | Nodes `x_k = cos((2k − 1)π/(2m))`, zeros of `T_m` | `eq_4_7_6`; "zero of the `k`th": `pn_node_not_kth_zero` (corrections 14) |
| (4.7.7) | Least-squares coefficients | `eq_4_7_7`, `pn_ls_orth` |
| §4.7.3 step 1 | `V̄ᵘ = Vᵉ − 1/(βp′(0))` assures positive effort | `pn_effort_pos_iff` |
| §4.7.3 steps 3–4 | Nodes in `[−1, 1]`, change of scale into `[V̲ᵘ, V̄ᵘ]` | `pn_step4` |
| §4.7.3 steps 2, 5–8 | The iteration as a numerical procedure | not formalised (algorithm; the book claims no convergence); typos, corrections 16 |
| §4.7.4 | Schumaker shape-preserving splines; Judd–Solnick comparison | not formalised (narrative, numerical comparison) |

## §4.8 Concluding remarks (p. 128)

| Source | Claim | Lean |
| --- | --- | --- |
| §4.8 | Narrative | not formalised (narrative) |
