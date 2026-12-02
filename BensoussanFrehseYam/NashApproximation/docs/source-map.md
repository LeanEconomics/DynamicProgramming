# Source map: NashApproximation (Chapter 5)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 5 (Approximation of Nash Games
with a Large Number of Players, pp. 31–44). Page numbers are the printed pages. Lean names are
relative to `BFY.NashApproximation` unless qualified. Levels follow the proposal (decision 3): (a)
fully, in a setting where the mathematics exists (here finite-state discrete-time chains for
§5.2–5.3 and discrete-time Lipschitz models with aggregate interactions for §5.4–5.5); (b) the
book's diffusion setting under explicit hypotheses; (c) out of reach, with the missing mathematics
named. The chapter has no exercises. Departures and printed errors are in
[corrections](corrections.md).

Reused from dependencies (imported, not re-proved). `BFYLinearQuadratic`
(`BFY.LinearQuadratic`): `eq_6_61`, `lq_np_drift`, `lq_g` (the LQ drift as an aggregate
interaction, `na_lq_aggregate`). Mathlib: `ProbabilityTheory.strong_law_ae`,
`ProbabilityTheory.IndepFun.variance_sum`, `variance_eq_sub`, `variance_eq_integral`,
`iIndepFun.meas_iInter`, `iIndepFun.comp`, `iIndepFun.precomp`, `iIndepFun_infinitePi`,
`iIndepFun_pi`, `Measure.infinitePi`, `Measure.infinitePi_map_eval`, `PMF.ofFintype`,
`tendsto_integral_filter_of_dominated_convergence`, `Finset.prod_univ_sum` (Fubini on finite
products), `Fin.insertNthEquiv`, `Fin.consEquiv`, `Finset.sum_mul_sq_le_sq_mul_sq`.

## §5.1 Preliminaries (pp. 31–32) — `Game`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| p. 31 | `f, g, h` extended to sums of Diracs; empirical measure of the others `(N − 1)⁻¹ Σ_{j≠i} δ_{xʲ}` | (a) | `na_empOthers` |
| (5.1), p. 31 | "which is a probability on `ℝⁿ`" | (a) | `na_empOthers_isProb` |
| (5.1)–(5.2) | integration against the empirical measure | (a) | `na_integral_empOthers` |
| (5.1), finite state | frequencies of the others; a probability vector | (a) | `na_emp`, `na_empOthers_singleton`, `na_emp_nonneg`, `na_emp_sum` |
| p. 39 with (5.1) | aggregate interaction `φ(x, ∫K dμ)` at the empirical measure | (a) | `na_aggregate` |
| (5.1) with (6.59) | the LQ drift is an aggregate interaction (`K(y) = y`) | (a) | `na_lq_aggregate` |
| §5.1–5.4 | Nash and ε-Nash equilibria among a class of strategies | (a) | `na_IsNash`, `na_IsEpsNash`, `na_isEpsNash_zero_iff`, `na_IsEpsNash.mono` |
| (5.1)–(5.2) | the `N`-player diffusion game on `ℝⁿ` | (c) | needs `N`-dimensional SDEs in `ℝⁿ`; finite-state form below (`na_jointLaw`, `na_cost`), discrete-time form in `EpsNash` (`na_Ytraj`, `na_JN`) |

## §5.2 System of PDEs (p. 32) — `Independent`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (5.1)–(5.2), finite state | joint chain on `S^N` under local feedbacks, its law, player `i`'s cost | (a) | `na_jointKernel`, `na_jointLaw`, `na_cost` |
| (5.3), p. 32 | the backward linear system for `Φⁱ`: existence | (a) | `na_PhiAux`, `na_Phi`, `na_Phi_spec` |
| (5.4), p. 32 | `Jⁱ = ∫ Φⁱ(x, 0) ∏ m₀(xʲ) dx` | (a) | `eq_5_4` (duality `na_duality`) |
| (5.3)–(5.4) on `ℝ^{nN}` | by Itô's formula | (c) | needs Itô's formula and Feynman–Kac on `ℝ^{nN}` |
| Remark 6, p. 32 | Nash among local feedbacks does not exist in general | — | not formalised: no example is given |

## §5.3 Independent trajectories (pp. 32–36) — `Independent`, `NMFG`, `LLN`, `Rate`, `RateCounterexample`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (5.5)–(5.6), p. 33 | `g = g(x, v)`: the trajectories are independent; the laws solve the individual FP equations (corrected `A*`) | (a) | `na_marg`, `eq_5_6` (with `na_wt`, `na_sum_wt_mul_prod`) |
| (5.7), p. 33 | `Ψⁱ` = `Φⁱ` integrated against the others' laws | (a) | `na_Psi`, `na_wt_update`, `na_sum_wt_delta` |
| (5.8), p. 33 | `Ψⁱ` solves a single-agent backward equation | (a) | `eq_5_8`, `eq_5_8_terminal` |
| (5.9), p. 33 | `∫ Ψⁱ mⁱ = ∫ Φⁱ ∏ mʲ` | (a) | `eq_5_9` |
| (5.10), p. 33 | `Jⁱ = ∫ Ψⁱ(·, 0) m₀` | (a) | `eq_5_10` |
| (5.11)–(5.13), pp. 33–34 | the best response to the others' product law is a single-agent dynamic programme (corrected argument `xⁱ`) | (a) | `na_Psi_deviation`, `na_emp_insertNth`, `na_sum_wt_const_update`, `na_prod_erase_succAbove`, `na_sum_erase_succAbove` |
| (5.14), p. 34 | `H_N`, averaged running cost | (a) | `na_empVec`, `na_fN`, `na_hamN` |
| (5.15), p. 34 | the minimiser `v̂_N`, `G_N` | (a) | the minimiser in `na_IsNMFG`, `eq_5_17` (the finite-state `G_N` is the transition at `v̂_N`) |
| (5.16), p. 34 | `h_N` | (a) | `na_hN` |
| (5.17), p. 34 | the `N`-MFG system (corrected `m_N(T)`) | (a) | `na_IsNMFG`, `eq_5_17`; instance `na_nmfg_exists_uncontrolled` (with `na_fwd`, `na_argminV`, `na_uAux`) |
| (5.18), p. 34 | the common feedback (corrected `m_N(·, t)`, `Du_N`) | (a) | `na_IsNMFG.hjb`, `na_IsNMFG.min` |
| (5.19), p. 35 | `J^{N,i}(v̂_N) = ∫ u_N(·, 0) m₀` and Nash among local feedbacks | (a) | `eq_5_19`, `na_isNash_of_isNMFG` |
| (5.12)–(5.19) for diffusions | the same on `ℝⁿ` | (c) | needs the FP equation on `ℝⁿ` and the verification theorem for (5.12); finite-state version above |
| (5.20)–(5.22), p. 35 | separable cost; `H_N = f_{0N} + H` | (a) | `eq_5_21` |
| (5.23), p. 35 | `f_{0N}` | (a) | `na_fN` (with `f = f₀`) |
| (5.24), p. 35 | the system with `f_{0N}`, `h_N` (corrected `m_N`) | (a) | `na_IsNMFG` with the data of `eq_5_21` |
| p. 35 | "`u_N, m_N` converge pointwise and in Sobolev spaces" to (5.25) | (c) | needs stability of the HJB–FP system (Chapter 10 estimates; uniqueness of (5.25)); finite-state step for a fixed flow: `na_hjb_stability`, `na_value_rate` |
| (5.25), p. 36 | the mean field game system | — | finite-state continuous-time form in `BFYFiniteStateMFG` (`BFY.FiniteStateMFG.eq_3_11`, not imported here); discrete-time Bellman recursion with `f₀, h` in `na_value_rate` |
| (5.26), p. 36 | `f_{0N}(x, m) = E f₀(x, empirical of i.i.d. samples)` | (a) | `eq_5_23_eq_5_26` |
| p. 36 | the empirical measure converges a.s. (weak*) by the law of large numbers | (a) finite state | `na_empVec_tendsto_ae`, `na_empVec_nonneg`, `na_empVec_sum`; on `ℝⁿ` not formalised (needs a countable convergence-determining class) |
| p. 36 | `f_{0N}(x, m) → f₀(x, m)` by Lebesgue's theorem | (a) | `eq_5_26`, `na_iid_exists`, `na_fN_tendsto`, `na_hN_tendsto` |
| (5.36), p. 40 (rate) | `O(1/√N)` for aggregate interactions | (a) | `na_integral_abs_sum_sub_le`, `na_rate_aggregate`, `na_rate_aggregate_mean`, `na_sum_mul_empVec`, `na_rate_fN` |
| (5.36), p. 42 (rate), general `f₀` | `O(1/√N)` for every bounded weak*-continuous coefficient | (a) counterexample | false: `na_ceSigma`, `na_ceF`, `na_ceHalf`, `na_ce_step`, `na_ce_m2`, `na_ce_m4`, `na_ce_empVec`, `na_ce_card_large`, `na_ce_lower`, `na_ce_tendsto`, `na_ce_not_rate` |

## §5.4 General case (pp. 36–42) — `EpsNash`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (5.27)–(5.28), p. 37 | the game among open-loop local controls; discrete time | (a) | `na_DTModel`, `na_agg`, `na_Ytraj`, `na_JN` |
| (5.29)–(5.31), pp. 37–38 | the optimal trajectory against `m(t)`; the single-agent cost | (a) | `na_traj`, `na_Jsingle` |
| (5.32), p. 38 | `inf J = J(v̂) = ∫ u(·, 0) m₀` ("standard control theory") | (a) hypothesis | hypothesis `hopt` of `na_epsNash` (finite-state verification: `BFY.FiniteStateMFG.eq_3_10`, not imported here) |
| (5.33)–(5.34), p. 38 | independent replicas, `J(v̂ⁱ) = J(v̂)` | (a) | replicas `na_traj M ĉ ā (Wʲ ω)`, independence via `iIndepFun`; measurability `na_traj_measurable`, `na_Ytraj_measurable` |
| (5.35), p. 38 | the `N`-player trajectories under `v̂` | (a) | `na_Ytraj` at the constant profile |
| pp. 38–39 | the difference `ŷⁱ − x̂ⁱ`; Lipschitz hypotheses | (a) | `na_DTHyp`, `na_error_step`, `na_agg_sub_le`, `na_agg_abs_le` |
| p. 39 | `g(x, μ) − g(x, ν)` estimated by `(N − 1)⁻¹ Σ|ξʲ − ηʲ|`; standard case `φ(∫K dμ)` | (a) | `na_agg_sub_le`; `na_aggregate` |
| p. 39 | the driving term → 0 (a.s.); with a rate | (a) | `na_agg_replicas_le` (`E ≤ r_N = B/√(N − 1) + 2B/(N − 1)`, `na_rN`, `na_aggdev_integrable`) |
| p. 39 | `ŷⁱ − x̂ⁱ → 0` | (a) | `na_error_le` (discrete Gronwall, `na_beta`), `na_error_integrable` |
| (5.36), p. 40 | `J^{N,i}(v̂) = J(v̂ⁱ) + O(1/√N)` | (a) | `eq_5_36` (with `na_Gamma`, `na_JN_integrable`, `na_Jsingle_integrable`) |
| (5.37)–(5.39), p. 40 | one deviator | (a) | `eq_5_36` with an arbitrary deviator `i₀` |
| p. 41 | `yⁱ − x̂ⁱ`, `y¹ − x¹` estimates, the `(N − 1)(N − 2)` bookkeeping | (a) | `na_error_le` (all players, any deviator) |
| p. 42 | `J^{N,1}(ṽ) = J(v¹) + O(1/√N)` (corrected missing `f`) | (a) | `eq_5_36` |
| p. 42 | `v̂` is an approximate Nash equilibrium among local open-loop controls | (a) | `na_epsNash`, `na_epsNash_rate` (with `na_beta_linear`, `na_Gamma_linear`, `na_Gamma_one_nonneg`, `na_rN_le`); open-loop controls: `na_openLoop_step_lip`; instance `na_exK`, `na_exModel`, `na_dtHyp_example`, `na_epsNash_example` |
| (5.27)–(5.39) for diffusions | the same on `ℝⁿ` | (c) | needs `N`-player SDEs in `ℝⁿ`, `L²` stability (Gronwall) of coupled SDEs, propagation of chaos |

## §5.5 Nash equilibrium among local feedbacks (pp. 42–43) — `EpsNash`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (5.40)–(5.41), p. 43 | Lipschitz local feedbacks; `|v̂ⁱ(ŷⁱ) − v̂ⁱ(x̂ⁱ)| ≤ L|ŷⁱ − x̂ⁱ|` | (a) | `na_feedback_step_lip` |
| p. 43 | `v̂` is an approximate Nash equilibrium among Lipschitz local feedbacks | (a) | `na_epsNash`, `na_epsNash_rate` with Lipschitz feedbacks as the admissible class (via `na_feedback_step_lip`) |
| §5.5 for diffusions | as above | (c) | as §5.4 (no estimate is written in the text) |

## Beyond the text, deferred

| Item | Reason |
| --- | --- |
| Existence of a solution of the `N`-MFG system (5.17) with controlled transitions (Kakutani on mixed local feedbacks) | the book assumes a solution; instance given for uncontrolled transitions |
| A.s. weak* convergence of empirical measures on `ℝⁿ` / Polish spaces | needs an empirical-measure API and a countable convergence-determining class |
| Convergence of the full coupled system (5.24) → (5.25), finite state | needs uniqueness/stability of the limit (e.g. Lasry–Lions monotonicity) |
