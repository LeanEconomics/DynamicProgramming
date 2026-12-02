# Source map: Stationary (Chapter 7)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 7 (Stationary Problems,
pp. 59–66). Page numbers are the printed pages. Lean names are relative to `BFY.Stationary`
unless qualified. Levels follow the proposal (decision 3): (a) fully, in a setting where the
mathematics exists (here finite-state continuous-time chains with action-dependent generators);
(b) the book's diffusion setting under explicit hypotheses; (c) out of reach, with the missing
mathematics named. The chapter has no exercises. Departures and printed errors are in
[corrections](corrections.md).

Reused from dependencies (imported, not re-proved). `BFYFiniteStateMFG`
(`BFY.FiniteStateMFG`, module `Stationary`): `fsm_resolventLaw`, `fsm_resolventLaw_spec`,
`fsm_resolventLaw_unique`, `fsm_resolventLaw_isDistribution`, `eq_7_8`, `fsm_statValue`,
`fsm_statValue_spec`, `fsm_statCost`, `eq_7_13`, `fsm_le_statValue`, `fsm_stat_verification`,
`fsm_stat_hjb_exists`, `fsm_IsStatMFG`, `eq_7_1`, `eq_7_12`, `fsm_statMFG_exists` (Kakutani),
`fsm_statLasryLions`, `fsm_exists_invariant` (Brouwer), `fsm_isUnit_det`; module `Model`:
`fsm_Model`, `fsm_gen`, `fsm_lag`, `fsm_ham`, `fsm_ham_eq_lag`; module `Forward`: `fsm_simplex`,
`fsm_isCompact_simplex`, `fsm_le_one_of_mem_simplex`. Through it, Sargent–Stachurski
`ContinuousTime` (`SargentStachurski.ContinuousTime`): `IsIntensity`, `IsDistribution`,
`IsMarkov`, `Irreducible`, `irreducible_of_pos`, `IsMarkov.exists_unique_stationary_of_irreducible`,
`constant_discounting`, `exp_smul_nonneg`, `exp_smul_mulVec_one`, `continuous_exp_smul`.
`BFYNashApproximation` (`BFY.NashApproximation`): `na_integral_abs_sum_sub_le` (for `st_lln_rate`).
`SetValuedFixedPoints`: used through `fsm_statMFG_exists` (Kakutani) and `fsm_exists_invariant`
(Brouwer); not imported directly. Mathlib: `IsCompact.tendsto_nhds_of_unique_mapClusterPt`,
`IndepFun.integral_mul_eq_mul_integral`, `integral_integral_swap`, `hasDerivAt_iff_tendsto_slope`,
`IsLocalMin.hasDerivAt_eq_zero`, `IsLocalMax.hasDerivAt_eq_zero`,
`ConvexOn.le_slope_of_hasDerivAt`, `ConvexOn.slope_le_of_hasDerivAt`,
`Finite.exists_infinite_fiber`, `extraction_of_frequently_atTop`.

## §7.1 Preliminaries (pp. 59–60) — `Setup`, `Ergodic`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| p. 59 | "Lasry and Lions consider ergodic situations"; invariant laws exist | (a) | `BFY.FiniteStateMFG.fsm_exists_invariant` (imported) |
| p. 59 | Ergodic interpretation: discounted occupation law → invariant law as `α → 0⁺` (unique invariant law) | (a) | `st_resolventLaw_vecMul`, `st_resolventLaw_tendsto` |
| p. 59 | ergodic cost: `αJ_α → ⟨π, c⟩` | (a) | `st_ergodic_cost` |
| p. 59 | irreducible generator: unique positive invariant law; Abelian limit | (a) | `st_unique_invariant_of_irreducible`, `st_resolventLaw_tendsto_of_irreducible` |
| p. 59 | instance: symmetric two-state chain, `p_α → (1/2, 1/2)` | (a) | `st_twoStateGen`, `st_twoStateGen_isIntensity`, `st_twoState_tendsto` |
| p. 59 | the ergodic HJB–FP system of Lasry–Lions (constant `λ`, relative value) | — | beyond the text, deferred (not stated in the book) |
| p. 59 | "the N player game … is less natural"; "other interpretations are possible" | — | narrative |
| (7.1), p. 59 | The stationary HJB–FP system gives a stationary MFG equilibrium | (a) | `BFY.FiniteStateMFG.eq_7_1` (imported); used in `st_potential_isStatMFG`, `st_dual_isStatMFG`, `eq_7_40` |
| (7.1), p. 59 | second equation: unique solution `m = α m₀(αI − L)⁻¹` | (a) | `BFY.FiniteStateMFG.fsm_resolventLaw_spec`, `fsm_resolventLaw_unique` (imported) |
| p. 59 | "when `m₀` is a probability, `m` is a probability" | (a) | `BFY.FiniteStateMFG.fsm_resolventLaw_isDistribution` (imported); positivity where `m₀ > 0`: `st_resolventLaw_pos` |
| (7.1) on `ℝⁿ` | elliptic HJB–FP system | (c) | needs elliptic regularity and FP well-posedness on `ℝⁿ` |
| (7.2), p. 59 | `g = g(x, v)`; Lagrangian `f + q·g`; finite-state model | (a) | `st_Model`, `st_gen`, `st_gen_isIntensity`, `st_toFsm`, `st_gen_toFsm`, `st_lag`, `st_lag_toFsm` |
| (7.2)–(7.3), p. 59 | `H = inf_v L = L(·, v̂)` | (a) | `st_ham`, `eq_7_21`; `BFY.FiniteStateMFG.fsm_ham_eq_lag` (imported) |
| (7.4), p. 60 | `G(x, m, q) = g(x, v̂(x, m, q))`; finite-state: the row `Q(x, v̂, ·)` | (a) | `eq_7_21` (the minimiser does not depend on `m`), `st_gen` |

## §7.2 Mean field game set-up (pp. 60–61) — `Setup`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (7.5), p. 60 | state equation for a feedback; finite-state: chain with generator `L_v`, law `m₀ e^{tL_v}` | (a) | `st_gen`; law: `BFY.FiniteStateMFG.fsm_fp_const` (imported via the dependency) |
| (7.5) on `ℝⁿ` | SDE with feedback drift | (c) | needs SDEs in `ℝⁿ` with measurable feedback drifts |
| (7.6), p. 60 | discounted cost `E ∫₀^∞ e^{−αt} f dt = ∫₀^∞ e^{−αt} ⟨m₀ e^{tL}, c⟩ dt = ⟨m₀, u⟩` | (a) | `eq_7_6` (with `st_exp_entry_le_one`, `st_abs_law_le`, `st_integrableOn_law`) |
| (7.7)–(7.8), p. 60 | stationary MFG; `m = α ∫ e^{−αt} p_{v̂}(t) dt` | (a) | `BFY.FiniteStateMFG.fsm_IsStatMFG`, `eq_7_8` (imported) |
| (7.9)–(7.10), p. 60 | `J(v̂, m) = ∫ m₀ u`; verification | (a) | `BFY.FiniteStateMFG.fsm_stat_verification`, `fsm_le_statValue` (imported); `eq_7_6` |
| (7.9) tools | uniqueness and stability of the stationary HJB solution; `(αI − L)⁻¹ 1 = α⁻¹ 1` | (a) | `st_hjb_unique`, `st_hjb_stability`, `st_statValue_const`, `st_abs_statValue_le` |
| (7.11), p. 60 | Fokker–Planck equation of `v̂` | (a) | `BFY.FiniteStateMFG.fsm_fp_const` (imported via the dependency) |
| p. 61 | "`α ∫ e^{−αt} p_{v̂}(t) dt` satisfies the second equation (7.1)" | (a) | `st_occupation_solves` |
| (7.12), p. 61 | `αJ(v̂, m) = ∫ m f(·, m, v̂)` | (a) | `BFY.FiniteStateMFG.eq_7_12` (imported) |
| (7.13), p. 61 | `αJ(v, m) = ∫ p_{v,α} f(·, m, v)` | (a) | `BFY.FiniteStateMFG.eq_7_13` (imported) |
| p. 61 | fixed point `m = p_{v̂,α}`; existence | (a) | `BFY.FiniteStateMFG.fsm_statMFG_exists` (Kakutani, imported) |
| decision 6 | Lasry–Lions uniqueness, stationary | (a) | `BFY.FiniteStateMFG.fsm_statLasryLions` (imported) |
| (7.5)–(7.13) on `ℝⁿ` | Itô/Dynkin derivation of (7.9) and (7.12) | (c) | needs Itô's formula for `e^{−αt}u(x(t))` along SDE solutions in `ℝⁿ` on an infinite horizon |

## §7.3 Additional interpretations: potential games (pp. 61–62) — `Potential`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (7.14), p. 61 | `f(x, m, v) = f(x, v) + ∂Φ/∂m(m)(x)` | (a) | `st_DΦ`, `st_fderiv_eq_sum`, `st_toFsm M (fun x m => st_DΦ Φ' m x)` |
| (7.15), p. 61 | the occupation law solves `A*p + div(gp) + αp = αm₀`; a probability | (a) | `st_law`, `eq_7_15` |
| (7.16), p. 61 | `αJ(v) = ∫ f(x, v) p_{v,α} + Φ(p_{v,α})` | (a) | `st_potJ` |
| (7.17), p. 61 | the Gâteaux derivative `∫ ∂L/∂v(x, v, Du_v) p_{v,α} ṽ` | (a) | `eq_7_17` (with `st_law_sub`) |
| (7.18), p. 62 | the adjoint equation for `u_v` | (a) | `st_adj`, `eq_7_18` |
| (7.18) `L`, p. 62 | `L(x, v, q) = f(x, v) + q·g(x, v)` | (a) | `st_lag` |
| (7.19), p. 62 | necessary condition `∂L/∂v = 0` (corrected: where `p_{v,α} > 0`) | (a) | `eq_7_19`; counterexample to the printed form: `st_ceModel`, `st_eq_7_19_counterexample` |
| p. 62 | convexity ⇒ the optimal feedback minimises the Lagrangian | (a) | `st_le_of_convex_deriv_zero`, `st_potential_isStatMFG` |
| (7.20)–(7.21), p. 62 | `H(x, q)`, `H(x, m, q) = H(x, q) + ∂Φ/∂m(m)(x)` | (a) | `st_ham`, `eq_7_21` |
| (7.22), p. 62 | `G(x, m, q) = G(x, q) = g(x, v̂(x, q))` | (a) | `eq_7_21` (minimiser independent of `m`) |
| p. 62 | "(7.1) is a necessary condition of optimality for minimising `J`" | (a) | `st_potential_isStatMFG` |
| (7.14)–(7.22) on `ℝⁿ` | Gâteaux derivatives on `L¹(ℝⁿ)`, feedbacks on `ℝⁿ` | (c) | needs differentiability of FP solutions in the drift (elliptic PDE on `ℝⁿ`) |

## §7.3 Additional interpretations: the dual problem (pp. 62–63) — `Duality`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (7.23), p. 62 | the conjugate `Φ*(z) = sup_m [Φ(m) − ∫ zm]` | (a) | `st_conj`, `st_conj_eq` |
| (7.24), p. 62 | `∂Φ/∂m(m_z) = z` at the point of supremum | (a) | `eq_7_24` |
| (7.25), p. 62 | `Au_z + αu_z = H(x, Du_z) + z`: solution, uniqueness | (a) | `st_IsHJB`, `st_IsHJB.toFsm`, `st_hjb_exists`, `st_IsHJB.unique`, `st_uz`, `st_uz_spec` |
| (7.26), p. 63 | `K(z) = Φ*(z) + α ∫ m₀ u_z` | (a) | `st_K` |
| (7.27), p. 63 | `d/dθ Φ*(z + θz̃) = −∫ m_z z̃` (Danskin) | (a) | `eq_7_27` |
| (7.28), p. 63 | `d/dθ u_{z+θz̃} = ũ` (strict minimising feedback) | (a) | `eq_7_28`; instance `st_unit_strict` |
| (7.29), p. 63 | linearised equation for `ũ` (corrected: `αũ`, `v̂(x, Du_z)`) | (a) | `eq_7_29` |
| (7.30), p. 63 | `m̄_z`; `α ∫ m₀ ũ = ∫ m̄_z z̃` (corrected feedback) | (a) | `eq_7_30` |
| (7.31), p. 63 | `d/dθ K(z + θz̃) = ∫ (m̄_z − m_z) z̃` | (a) | `eq_7_31` |
| p. 63 | critical point ⇒ `m̄_z = m_z`, `z = ∂Φ/∂m(m)`, `(u_z, m)` solves (7.1) | (a) | `st_dual_isStatMFG` (also `K(z) = αJ(v̂)`) |
| (7.23)–(7.27) instance | `Φ(m) = −|m|²/2`: `m_z = −z`, `Φ*(z) = |z|²/2` | (a) | `st_quadΦ`, `st_quadΦ_max`, `st_quadΦ_conj` |
| (7.23)–(7.31) on `ℝⁿ` | conjugates on `L∞`/`L¹`, differentiability of the HJB solution in `z` | (c) | needs the elliptic HJB on `ℝⁿ` and its linearisation |

## §7.4 Approximate `N` player Nash equilibrium (pp. 64–66) — `NPlayer`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (7.32), p. 64 | independent trajectories under local feedbacks; finite-state: independent chains | (a) | independence hypotheses of `eq_7_34`, `st_lln_rate` |
| (7.32) on `ℝⁿ` | `N` SDEs with independent Wiener processes | (c) | needs SDEs in `ℝⁿ` with feedback drifts (scalar Lipschitz case: Monetarism `sde_existsUnique`, not used) |
| (7.33), p. 64 | the law of `xⁱ(t)` solves the FP equation; finite-state: `m₀ e^{tL_v}` | (a) | law hypothesis of `eq_7_34`; `BFY.FiniteStateMFG.fsm_fp_const` (imported via the dependency) |
| (7.34), p. 64 | the cost `J^{N,i}`; independence reduction to the single-agent cost | (a) | `st_indep_expect`, `st_nCost`, `eq_7_34`; instance `st_eq_7_34_instance` |
| p. 64 | `H(x, q)`, `H(x, m, q) = H(x, q) + f₀(x, m)`, `G(x, q)` | (a) | `st_ham`, `eq_7_21` |
| (7.35)–(7.36), pp. 64–65 | the system for `u_N` and `x̂ⁱ`; finite-state: (7.36) with coupling `E f₀(x, μ_N)` | (a) | `st_IsHJB M α (fun x => ∫ ω, f₀ x (μ ω) ∂P)` in `eq_7_37` |
| (7.35)–(7.36) | solvability of the fixed point in `u_N` | — | hypothesis, as in the book ("if this system can be solved") |
| (7.37), p. 65 | `J^{N,i}(v̂_N) = ∫ u_N m₀` | (a) | `eq_7_37` |
| p. 65 | Nash property by verification | (a) | `eq_7_37` |
| (7.38)–(7.39), p. 65 | `m_N = α ∫ e^{−αt} p̂_N dt` solves (7.39) | (a) | `eq_7_39` |
| p. 66 | `E α ∫ e^{−αs} δ_{x̂ʲ(s)} ds = m_N` (the mean `∫ φ m_N`) | (a) | `st_occupation_mean` |
| p. 66 | law of large numbers for the others' occupation measure (corrected: triangular array; rate `1/√(N − 1)`) | (a) | `st_lln_rate` |
| p. 66 | `E f₀(x, μ_N) → f₀(x, m)` (aggregate `f₀`: rate) | (a) | `st_coupling_rate`, `st_coupling_tendsto` |
| (7.40), p. 66 | `u_N, m_N → u, m` solving (7.40) | (a) | `eq_7_40` (`m_N → m` a hypothesis, as in the book) |
| (7.40) on `ℝⁿ` | Sobolev estimates, compactness, weak* continuity of `f₀` | (c) | needs Sobolev compactness on `ℝⁿ`, weak* topology on measures, SLLN for time-integrated functionals of SDE solutions |
