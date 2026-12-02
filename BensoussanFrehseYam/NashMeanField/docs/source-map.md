# Source map: NashMeanField (Chapter 9)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 9 (Nash Differential Games with
Mean Field Effect, pp. 89–97). Page numbers are the printed pages; every formula used was read
from the page images. Lean names are relative to `BFY.NashMeanField` unless qualified. Levels
follow the proposal (decision 3): (a) fully, in a setting where the mathematics exists
(finite-state continuous-time chains, discrete-time games with aggregate interactions, finite
dimensional Nash points); (b) the book's diffusion setting under explicit hypotheses, with a
proved instance; (c) out of reach, with the missing mathematics named. The chapter has no
exercises. Departures and printed errors are in [corrections](corrections.md).

Reused from dependencies (imported, not re-proved). `SetValuedFixedPoints`
(`DPExtensions.SetValuedFixedPoints`): `kakutani`, `graphOn`. `BFYFiniteStateMFG`
(`BFY.FiniteStateMFG`): `fsm_Model`, `fsm_gen`, `fsm_genPath`, `fsm_lag`, `fsm_runCost`,
`fsm_cost`, `fsm_IsSol`, `fsm_fpField`, `fsm_bwField`, `fsm_verification`,
`fsm_verification_eq`, `fsm_law_exists`, `fsm_fp_exists`, `fsm_fp_isDistribution`,
`fsm_bw_exists`, `fsm_duality`, `fsm_ode_exists`, `fsm_fpField_lipschitz`,
`fsm_fpField_continuousOn`, `eq_4_7`. `BFYNashApproximation` (`BFY.NashApproximation`):
`na_DTModel`, `na_DTHyp`, `na_agg`, `na_traj`, `na_Ytraj`, `na_Jsingle`, `na_JN`,
`na_epsNash_rate`, `eq_5_36`, `na_Gamma`, `na_Gamma_linear`, `na_Gamma_one_nonneg`, `na_rN`,
`na_rN_le`, `na_exModel`, `na_exK`, `na_dtHyp_example`; cited for the general coefficient:
`eq_5_26`, `na_fN_tendsto`, `na_ce_not_rate`. `BFYPopulations` (`BFY.Populations`):
`eq_8_22_closedLoop`. `Monetarism` (through `BFYPopulations`): `IsPreBrownianReal`,
`BMFiltration`, `MSIntegrand`, `dtInt`, `itoInt`, `bmPath`, `bmFiltrationReal_isBM`.

## 9.1 Description of the problem (p. 89) — narrative

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| §9.1, p. 89 | Large coalitions competing; interpretation as coalitions "remains to be done" | — | not formalised (narrative; the book states no result) |

## 9.2 Mathematical problem (pp. 89–90) — `NashPoint`, `FiniteState`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (9.1), p. 90 | Lagrangians `Lⁱ = fⁱ + qⁱ·gⁱ` | (a) | `nmf_lagr`; finite state: `nmf_lag`; LQ instance `nmf_lqLag`, `nmf_lqLag_eq` |
| (9.2), p. 90 | Nash point of the Lagrangians; the system `∂Lⁱ/∂vⁱ = 0` | (a) | `nmf_IsNashPt`, `eq_9_2` (Nash point ⇒ (9.2)); converse under convexity `nmf_isNashPt_of_convex`, `nmf_convex_line`; failure without convexity `nmf_foc_not_nashPt` (correction 3) |
| (9.2), p. 90 | "Assuming that we can solve this system" — existence of a Nash point | (a) | `nmf_nashPt_exists` (Kakutani), instance `nmf_lq_nashPt_exists_box`; explicit LQ Nash point `nmf_lqHat`, `nmf_lq_isNashPt_iff`, `nmf_lqLag_update` |
| (9.3), p. 90 | Hamiltonians `Hⁱ(x, q) = Lⁱ(x, v̂, qⁱ)` | (a) | `nmf_ham`; finite state: `nmf_lag` at the Nash point in `nmf_IsHJB` |
| (9.4), p. 90 | `Gⁱ(x, q) = gⁱ(x, v̂)` | (a) | `nmf_drift`; finite state: the generator `nmf_gen` |
| (3.8) with (9.3)–(9.4) | `D_{qⁱ}Hⁱ = Gⁱ` (one-population envelope property; formalisation trap) | (a) | false in general: `nmf_envelope_fails`; correct identity `nmf_envelope`; holds when the others' Nash controls do not move `nmf_envelope_of_others_fixed` (correction 4) |
| p. 90 | Densities `mⁱ ∈ L¹(ℝⁿ)`, `f₀ⁱ(x, m)`, `hⁱ(x, m)` | (a) | finite state: probability vectors; `nmf_Model`, `nmf_basic` |
| (9.5), p. 90 | HJB equations `−∂uⁱ/∂t + Auⁱ = Hⁱ(x, Du) + f₀ⁱ(x, mⁱ)`, `uⁱ(T) = hⁱ(x, mⁱ(T))` | (a) | `nmf_IsHJB`, `nmf_basic_lag`; diffusion form (c): parabolic PDE systems on `ℝⁿ` |
| (9.6), p. 90 | FP equations `∂mⁱ/∂t + A*mⁱ + div(Gⁱmⁱ) = 0`, `mⁱ(0) = m₀ⁱ` | (a) | `nmf_IsLaw`, `nmf_IsSystem`, well-posedness `nmf_law_exists`; diffusion form (c): Fokker–Planck well-posedness on `ℝⁿ` |
| (9.5)–(9.6) | Existence of a solution of the system | (a) beyond the text | uncontrolled dynamics `nmf_system_exists_uncontrolled`; instance `nmf_exModel`, `nmf_exQ`, `nmf_exF`, `nmf_exModel_system_exists`, `nmf_isNashPt_subtype`; general controlled case: beyond the text, deferred (needs a continuous selection of Nash points and a fixed point on path space); diffusion case (c): Chapter 10's PDE theory |

## 9.3 Interpretation: the dual game (pp. 91–93) — `DualGame`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (9.7)–(9.8), p. 91 | `f₀ⁱ = ∂Φⁱ/∂m`, `hⁱ = ∂Ψⁱ/∂m` | (a) | as the gradient inequality of a convex potential: `nmf_IsSubgrad`, `nmf_isSubgrad_of_convex`; instance `nmf_quadPot`, `nmf_quadPot_subgrad` |
| p. 91 | Feedback profile `v = (vⁱ, v̄ⁱ)` | (a) | profiles `Fin N → ℝ → X → V`, `nmf_ctrl`, `nmf_ctrl_update` |
| (9.9), p. 91 | Law `pⁱ_{v}` of player `i` | (a) | `nmf_dualGen`, `nmf_IsDualLaw` |
| (9.10), p. 91 | The functional `Jⁱ(v)` | (a) | `nmf_dualRun`, `nmf_dualCost` |
| (9.11), p. 92 | Gâteaux differential of `Jⁱ` in `vⁱ` | (a) | `nmf_gateauxRun`, `nmf_gateaux` (taken as the expression; departure 2) |
| (9.12), p. 92 | Linearised equation for `m̃ⁱ` | (a) | corrected (`m̃(0) = 0`): `nmf_forcing`, `nmf_IsLinFP`, existence `nmf_linFP_exists`; printed form refuted: `nmf_eq_9_12_printed`, `nmf_zQ`, `nmf_zv`, `nmf_oneF` (correction 1) |
| (9.13), p. 92 | Adjoint equation for `uⁱ_v` | (a) | `nmf_adjCost` with `FiniteStateMFG.fsm_bwField` (hypotheses of `eq_9_14`) |
| (9.14), p. 92 | `dJⁱ/dθ = ∫∫ ∂Lⁱ/∂vⁱ(x, v, Duⁱ) ṽⁱ pⁱ` | (a) | `eq_9_14`, `nmf_focRun` |
| p. 92 | A Nash point of the `Jⁱ` satisfies `∂Lⁱ/∂vⁱ = 0` | (a) | `nmf_dual_foc` (where `pⁱ > 0`; via `FiniteStateMFG.eq_4_7`) |
| p. 92 | Setting `uⁱ = uⁱ_{v̂}`, `mⁱ = pⁱ_{v̂}` gives a solution of (9.5)–(9.6) | (a) | with genuine Nash points: the system `nmf_IsSystem` |
| p. 92 | "Hence `v̂` is a Nash equilibrium for (9.9)–(9.10)" | (a) | false from (9.2) alone: `nmf_foc_not_dualNash`, `nmf_ceF`, `nmf_ceModel`; sufficient condition `nmf_dual_nash` with `nmf_IsDualNash`; instance `nmf_exModel_dualNash` (correction 3) |
| (9.15)–(9.16), p. 93 | Probabilistic interpretation: independent SDEs, `P_{xⁱ(t)} = pⁱ(t)` | (c) | not formalised: SDEs in `ℝⁿ` and Fokker–Planck for their laws; the scalar affine closed loop is `eq_9_20_closedLoop` |

## 9.4 Another interpretation (pp. 93–94) — `FiniteState`, `ClosedLoop`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (9.17), p. 93 | State equations for given deterministic flows `mⁱ` | (a) | finite state: `nmf_gen`, `nmf_IsLaw`; diffusion (c) |
| (9.18), p. 93 | Payoffs `Jⁱ(v, mⁱ)` | (a) | `nmf_runCost`, `nmf_cost` |
| p. 93 | Nash equilibrium of (9.17)–(9.18) | (a) | `nmf_IsNash` |
| (9.19), p. 93 | "By classical methodology" the HJB system with `v̂(x, Du)` | (a) | verification `eq_9_19` (through `nmf_devModel`, `nmf_clock`, `nmf_devModel_gen`, `nmf_devModel_runCost`, `nmf_devModel_cost`, `nmf_devModel_lag`); fails with (9.2) only: `nmf_foc_not_nash` |
| (9.20), p. 94 | Equilibrium trajectories `x̂ⁱ` | (b) | dimension one, linear drift, affine feedbacks: `eq_9_20_closedLoop`, `nmf_cl_drift_eq`; instance `eq_9_20_bmPath`; `ℝⁿ` with Lipschitz feedbacks (c): SDEs in `ℝⁿ` |
| (9.21), p. 94 | `mⁱ` the law of `x̂ⁱ`: FP equations | (a) | `nmf_IsMFNash`, `eq_9_5`, `nmf_law_exists`; instance `nmf_exModel_mfNash_exists` |
| (9.22), p. 94 | `Jⁱ(v̂, mⁱ) = ∫ uⁱ(x, 0) m₀ⁱ(x) dx` | (a) | `eq_9_22` |

## 9.5 Generalization (p. 94) — `FiniteState`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (9.23), p. 94 | HJB with `Hⁱ(x, m, Du)`, `uⁱ(T) = hⁱ(x, m(T))` | (a) | `nmf_Model` (rates and costs depend on the full vector `m`), `nmf_IsHJB` |
| (9.24), p. 94 | FP with `Gⁱ(x, m, Du)` | (a) | `nmf_IsLaw`, `nmf_IsSystem` |
| p. 94 | "The interpretation is much more elaborate" | (a) beyond the text | the interpretation of Section 9.4 holds verbatim: `eq_9_19`, `eq_9_22`, `eq_9_5` are proved for the general model (correction 6) |

## 9.6 Approximate Nash equilibrium for large communities (pp. 95–97) — `Communities`

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (9.25), p. 95 | Trajectories of agents `(i, j)` | (a) | discrete time: `nmf_commTraj`; decoupling `nmf_commTraj_eq`; diffusion (b): `eq_9_20_closedLoop` per replica |
| (9.26), p. 95 | Objective `J^{i,j}` with the empirical measure of community `i` | (a) | `nmf_commJ`, `nmf_commJ_eq` (aggregate interactions) |
| p. 95 | Look for a Nash equilibrium; ε-Nash | (a) | `nmf_IsCommEpsNash`, `nmf_admC`, `nmf_dev_profile` |
| p. 96 | `J^{i,j}(v̂) − Jⁱ(v̂, mⁱ) → 0` | (a) | with rate: `nmf_comm_value_rate`; general weak*-continuous coefficient, convergence without rate: `BFY.NashApproximation.eq_5_26`, `na_fN_tendsto` (cited) |
| (9.27), p. 97 | Trajectory of the deviating player `(1, 1)` | (a) | `BFY.NashApproximation.na_Ytraj` with `nmf_dev_profile` inside `eq_9_28` |
| (9.28), p. 97 | Lower bound for the deviating player's cost | (a) | corrected (empirical measure, aggregate form): `eq_9_28` (correction 5) |
| p. 97 | `J^{1,1}(ṽ) ≥ J¹(v̂, m¹) − O(1/√M)` | (a) | `eq_9_28` with `εᵢ = 6Bᵢ Γᵢ(1)/√(M − 1)` for aggregate interactions; fails for general coefficients: `BFY.NashApproximation.na_ce_not_rate` (cited) (correction 5); instance `nmf_eq_9_28_example`, `nmf_commPull`, `nmf_dtHyp_pull`, `nmf_traj_pull` |
| (9.25)–(9.28) | Diffusion version in `ℝⁿ` | (c) | SDEs in `ℝⁿ`, propagation of chaos, quantitative LLN for empirical measures in a metric on measures |

## Beyond the text, deferred

| Item | Reason |
| --- | --- |
| Existence for (9.5)–(9.6) with controlled dynamics in finite state | needs a continuous selection of Nash points of the Lagrangians (unique, e.g. strictly convex) and a Schauder fixed point on path space; only the uncontrolled case is proved |
| Linear–quadratic–Gaussian `N`-population system: reduction to coupled Riccati equations | the static LQ Nash point is proved (`nmf_lq_isNashPt_iff`); existence for coupled Riccati systems is open in general |
| Diffusion verification of 9.4 in dimension one (Itô formula + comparison) | not built; finite-state verification `eq_9_19` is level (a) |
