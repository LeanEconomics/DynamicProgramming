# Source map: FiniteStateMFG (tool project)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013). This tool project is beyond the text
(proposal §2 and decision 4): it builds the finite-state continuous-time setting in which the
book's Chapters 2–5 and 7–9 are formalised at level (a). Rows below give, for each numbered item
of the book's general setup that has a finite-state counterpart here, the Lean statement; page
numbers are the printed pages. Lean names are relative to `BFY.FiniteStateMFG`. Departures are in
[corrections](corrections.md); every item here is level (a).

Reused from dependencies. Sargent–Stachurski `ContinuousTime`
(`SargentStachurski.ContinuousTime`): `IsIntensity` (intensity matrices), `IsDistribution`
(probability vectors), `kolmogorov_forward` (for `fsm_fp_const_isSol`), `constant_discounting`
(Proposition 10.2.3: `(δI − Q)⁻¹ ≥ 0` and the lifetime value), `lifetimeValue`,
`integrableOn_exp_mulVec`, `exp_smul_sub_smul_one`, `projCLM` (for `eq_7_8`), `CTMDP`,
`CTMDP.optimality` (Theorem 10.2.4) and `CTMDP.exists_greedy` (for `fsm_stat_hjb_exists`).
`SetValuedFixedPoints` (`DPExtensions.SetValuedFixedPoints`): `brouwer` (for
`fsm_exists_invariant`), `kakutani` and `graphOn` (for `fsm_statMFG_exists`). Mathlib:
Picard–Lindelöf (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`), Grönwall
(`norm_le_gronwallBound_of_norm_deriv_right_le`), ODE uniqueness
(`ODE_solution_unique_of_mem_Icc_right/left`), FTC (`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`,
`intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le`).

## ODE tools (beyond the text) — `ODE`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| tool | Solutions on `[0, T]` with derivatives within `[0, T]` | (a) | `fsm_IsSol`, `fsm_IsSol.continuousOn`, `fsm_hasDerivWithinAt_Ici`, `fsm_hasDerivWithinAt_Iic` |
| tool | Componentwise clamp: 1-Lipschitz, bounded, identity on the ball | (a) | `fsm_clamp`, `fsm_clamp_lipschitz`, `fsm_norm_clamp_le`, `fsm_norm_clamp_le_norm`, `fsm_clamp_eq` |
| tool | Global existence on `[0, T]`, field continuous in `t`, Lipschitz in `w` (Picard–Lindelöf + clamp + Grönwall) | (a) | `fsm_ode_exists` |
| tool | Uniqueness, forward and backward | (a) | `fsm_ode_unique`, `fsm_ode_unique_backward` |
| tool | Time reversal; backward existence | (a) | `fsm_hasDerivWithinAt_reverse`, `fsm_ode_exists_backward` |
| tool | Sign lemma: nonnegative start, nondecreasing while negative ⇒ nonnegative | (a) | `fsm_nonneg_of_deriv` |

## Chapter 2, General presentation (pp. 7–9) — `Model`, `Equilibrium`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (2.1), p. 7 | Data `g, σ, f, h`; finite-state: controlled jump rates `Q(x, m, v)`, `f`, `h` | (a) | `fsm_Model` |
| (2.2), p. 7 | `σ, σ⁻¹` bounded | — | no counterpart (no diffusion; departure 1) |
| (2.3), p. 7 | State equation for a feedback against a flow `m(t)`; finite-state: its law | (a) | `fsm_gen`, `fsm_gen_isIntensity`, `fsm_genPath`, `fsm_IsLaw`, `fsm_law_exists`, `fsm_law_unique` |
| (2.4), p. 8 | Differentiability ⇒ unique solution | (a) | replaced by `fsm_fpField_lipschitz`, `fsm_fp_exists`, `fsm_fp_unique` (departures 2, 3) |
| (2.5), p. 8 | The cost `J(v, m)` | (a) | `fsm_runCost`, `fsm_cost` |
| (2.6), p. 8 | Growth conditions | — | no counterpart (finite state) |
| (2.7)–(2.8), p. 8 | MFG: `m` the law of `x̂`, `J(v̂, m) ≤ J(v, m)` | (a) | `fsm_IsMFG` |
| (2.9)–(2.11), p. 8–9 | MFTC: McKean–Vlasov law `m_v`, `v̂` minimises `J(v, m_v)` | (a) | `fsm_IsMFTC` (law of `v` against itself: `fsm_IsLaw M T m₀ p v p`) |
| (2.12), p. 9 | Comparison of (2.8) and (2.12); MFTC cost ≤ MFG cost | (a) | `fsm_mftc_le_mfg`; instance `fsm_twoState_mftc_le_mfg` |
| §2.2 | MFG as a fixed point of best response composed with the law | (a) | `fsm_mfgMap`, `fsm_isMFG_iff_mem_mfgMap` |
| Remark 1, p. 9 | Densities and `L¹` | — | narrative |

## Chapter 3, Mean field games (pp. 11–14) — `Forward`, `Backward`, `Model`, `HJB`, `Equilibrium`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (3.1)–(3.3), p. 11 | `a`, `A`, `A*` | (a) | finite-state: `A*m ↦ m Q` (`fsm_fpField`), `A u ↦ −Q u` (`fsm_bwField`); duality `⟨mQ, u⟩ = ⟨m, Qu⟩` inside `fsm_duality_deriv` |
| (3.4), p. 11 | Fokker–Planck equation: existence, uniqueness | (a) | `fsm_fp_exists`, `fsm_fp_unique` |
| (3.4), p. 11 | The law is a probability: mass, positivity | (a) | `fsm_sum_vecMul_eq_zero`, `fsm_fp_sum`, `fsm_fp_nonneg`, `fsm_fp_isDistribution` |
| (3.4), p. 11 | Constant generator: `m(t) = m₀e^{tQ}` (Kolmogorov forward) | (a) | `fsm_fp_const_isSol`, `fsm_fp_const` |
| (3.5), p. 11 | Lagrangian | (a) | `fsm_lag`, `fsm_lag_sub` |
| (3.6), p. 11 | Hamiltonian `H = inf_v L` | (a) | `fsm_ham`, `fsm_ham_eq_inf'` |
| (3.7), p. 12 | `H = L(·, v̂)` at a minimiser | (a) | `fsm_ham_eq_lag`, `fsm_argmin`, `fsm_argmin_spec`, `fsm_ham_eq_lag_argmin` |
| (3.8), p. 12 | `G = g(·, v̂)`; envelope `D_qH = G` | (a) | `fsm_envelope_q` |
| (3.9), p. 12 | HJB equation for a given flow: existence, uniqueness, feedback form | (a) | `fsm_hjbField`, `fsm_ham_lipschitz`, `fsm_hjbField_lipschitz`, `fsm_hjbField_continuousOn`, `fsm_hjb_exists`, `fsm_hjb_unique`, `fsm_hjb_exists_feedback` |
| (3.10), p. 12 | Verification: `J(v̂, m) = ∫u(0)m₀ ≤ J(v, m)` | (a) | `eq_3_10`, `fsm_verification`, `fsm_verification_eq`, `fsm_hasDerivWithinAt_pairing` |
| (3.11), p. 12 | HJB–FP system gives an MFG equilibrium | (a) | `eq_3_11` |
| (3.12)–(3.18), pp. 12–14 | Stochastic maximum principle, Example 2 | — | not here: diffusion items (Chapter 3 project, level (b)) |
| tool | Linear backward equation `−u̇ = Au + c` | (a) | `fsm_bwField`, `fsm_bwField_lipschitz`, `fsm_bwField_continuousOn`, `fsm_bw_exists`, `fsm_bw_unique` |
| tool | Duality identity `d/dt⟨m, u⟩ = ⟨r, u⟩ − ⟨m, c⟩`, integrated | (a) | `fsm_hasDerivWithinAt_dot`, `fsm_duality_deriv`, `fsm_duality` |

## Chapter 4, Mean field type control (pp. 15–20) — `MeanFieldTypeControl`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (4.1), p. 15 | Derivatives in `m` | (a) | given as data `DmQ, Dmf, Dmh` (departure 5); moment examples: Chapter 3/4 projects |
| (4.2), p. 15 | FP for the McKean–Vlasov law | (a) | `fsm_IsLaw M T m₀ p v p` |
| (4.3), p. 15 | `J(v, m_v)` as a functional of the law | (a) | `fsm_cost M T p v p` |
| (4.4), p. 16 | Linearised FP | (a) | `fsm_IsLinFP`, `fsm_mKernel`, `fsm_vForcing`, `fsm_linFP_apply` |
| (4.5), p. 16 | The Gâteaux expression | (a) | `fsm_gateaux`, `fsm_gateauxRun` (definition; differentiability deferred, departure 5) |
| (4.6), p. 16 | Adjoint equation | (a) | `fsm_adjCost`, `fsm_adjTerminal`, `fsm_adjoint_apply` (with `fsm_bwField`) |
| (4.5)+(4.6), p. 17 | `dJ/dθ = ∫∫(∂f/∂v + Du·∂g/∂v) v m` | (a) | `eq_4_5`, `fsm_focRun`, `fsm_sum_swap` |
| (4.7), p. 17 | First-order condition | (a) | `eq_4_7` (where `m > 0`, departure 6) |
| (4.8), (4.13), pp. 17–18 | `v̂ = v̂(x, m, Du)` under convexity | — | not formalised (selection under convexity; the chapter project) |
| (4.9), p. 17 | `f + g·Du = H` at `v̂` | (a) | `fsm_ham_eq_lag` |
| (4.10), p. 17 | Envelope in `m`: `∫∂H/∂m m = ∫(∂f/∂m + Du·∂g/∂m) m` | (a) | `eq_4_10`, `fsm_envelope` |
| (4.11), p. 17 | `g(x, m, v̂) = G(x, m, Du)` | (a) | `fsm_envelope_q` |
| (4.12), p. 18 | MFTC HJB–FP system | (a) | the adjoint equation of `eq_4_5` with `fsm_IsLaw`; as a necessary condition `eq_4_5` + `eq_4_7` |
| (4.14)–(4.15), p. 19 | Policy evaluation, `J = ∫u_v(0)m₀` | (a) | `eq_4_15`, `fsm_cost_eq_initial` |
| (4.16)–(4.17), p. 19 | `ũ` and "(4.5) = (4.17)" | (a) | Chapter 4 project: `BFY.MeanFieldTypeControl.eq_4_16`, `eq_4_17` |
| p. 20 | Spike identity | (a) | `fsm_cost_difference` (regrouped, any `v̄`; departure 7) |
| p. 20 | `ε → 0`: pointwise minimum property | (a) | Chapter 4 project: `BFY.MeanFieldTypeControl.sl_spike_min`, `sl_pointwise` |
| §4.3–§4.4, pp. 21–29 | SMP, time inconsistency | — | not here (Chapter 4 project) |

## Chapter 7, Stationary problems (pp. 59–61) — `Stationary`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (7.1), p. 59 | Stationary HJB–FP system gives a stationary MFG equilibrium | (a) | `eq_7_1` |
| (7.1), p. 59 | FP equation `p(αI − L) = αm₀`, unique solution | (a) | `fsm_resolventLaw`, `fsm_isUnit_det`, `fsm_resolventLaw_spec`, `fsm_resolventLaw_unique` |
| remark after (7.1), p. 59 | `m₀` a probability ⇒ `m` a probability | (a) | `fsm_resolventLaw_isDistribution` |
| (7.2)–(7.4), pp. 59–60 | `H`, `v̂`, `G` | (a) | `fsm_ham`, `fsm_ham_eq_lag` |
| (7.5)–(7.6), p. 60 | Discounted cost of a stationary feedback | (a) | `fsm_statValue`, `fsm_statValue_spec`, `fsm_statCost` |
| (7.7)–(7.8), p. 60 | Stationary MFG | (a) | `fsm_IsStatMFG` |
| (7.8), p. 60 | `m = α∫₀^∞ e^{−αt} p(t) dt` | (a) | `eq_7_8` |
| (7.9)–(7.10), p. 60 | `J(v̂, m) = ∫m₀u`; verification | (a) | `fsm_stat_verification`, `fsm_le_statValue`, `eq_7_1`; HJB existence `fsm_stat_hjb_exists` |
| (7.11), p. 60 | FP of `v̂` | (a) | `eq_7_8` (with `fsm_fp_const`) |
| (7.12), p. 61 | `αJ(v̂, m) = ∫ m f(·, m, v̂)` | (a) | `eq_7_12` |
| (7.13), p. 61 | `αJ(v, m) = ∫ p_{v,α} f(·, m, v)` | (a) | `eq_7_13` |
| §7.2, p. 61 | Fixed-point property `m = p_{v̂,α}`; existence | (a) | `fsm_statMFG_exists` (Kakutani; departure 9) |
| §7.1, p. 59 | Ergodic setting of Lasry–Lions: invariant laws | (a) | `fsm_exists_invariant` (Brouwer) |
| (7.14)–(7.40), pp. 61–66 | Potential games, duality, N players | — | not here (Chapter 7 project) |

## Uniqueness and existence (proposal decision 6; beyond the text) — `Equilibrium`, `Stationary`, `Examples`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| decision 6 | Lasry–Lions uniqueness, finite horizon (flows; values) | (a) | `fsm_lasryLions`, `fsm_lasryLions_value`, `fsm_runCost_sep`, `fsm_IsLaw.of_rates_indep`, `fsm_IsLaw.isDistribution` |
| decision 6 | Lasry–Lions uniqueness, stationary | (a) | `fsm_statLasryLions` |
| proposal §2 | Existence, finite horizon, uncontrolled dynamics | (a) | `fsm_mfg_exists_uncontrolled`, `fsm_IsLaw.of_uncontrolled` |
| proposal §2 | Existence, finite horizon, controlled dynamics (Schauder + Arzelà–Ascoli) | — | beyond the text, deferred (departure 9) |
| proposal §2 | Existence, stationary (Kakutani) | (a) | `fsm_statMFG_exists` |

## Simplex and generator facts — `Forward`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| tool | The simplex is convex, closed, compact, nonempty | (a) | `fsm_simplex`, `fsm_convex_simplex`, `fsm_isClosed_simplex`, `fsm_isCompact_simplex`, `fsm_simplex_nonempty`, `fsm_le_one_of_mem_simplex` |
| tool | Bounds `‖mA‖, ‖Au‖ ≤ card X · B · ‖·‖`; entry bounds | (a) | `fsm_norm_vecMul_le`, `fsm_norm_mulVec_le`, `fsm_exists_entry_bound`, `fsm_exists_rate_bound`, `fsm_abs_sum_mul_le` |
| tool | FP field Lipschitz, continuous | (a) | `fsm_fpField`, `fsm_fpField_lipschitz`, `fsm_fpField_continuousOn` |
| tool | Mass, positive part, constant on `[0, T]` | (a) | `fsm_hasDerivWithinAt_sum`, `fsm_const_of_deriv_zero`, `fsm_pos`, `fsm_pos_lipschitz` |

## Instances — `Examples`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| tool | A two-state model (switching at rate one, effort and congestion costs) | (a) | `fsm_twoState`, `fsm_twoState_rates`, `fsm_twoState_sep` |
| tool | Strictly monotone congestion cost | (a) | `fsm_twoState_strictMono` |
| tool | An MFG equilibrium exists and is unique in its flow | (a) | `fsm_twoState_mfg_exists`, `fsm_twoState_mfg_unique` |
| tool | An optimal MFTC; MFTC cost ≤ MFG cost | (a) | `fsm_twoState_mftc`, `fsm_twoState_mftc_le_mfg` |
| tool | A stationary MFG equilibrium exists | (a) | `fsm_twoState_statMFG_exists` |
