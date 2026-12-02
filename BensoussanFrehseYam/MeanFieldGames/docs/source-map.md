# Source map: MeanFieldGames (Chapter 3)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 3 (The Mean Field Games,
pp. 11–14). Page numbers are the printed pages. Lean names are relative to `BFY.MeanFieldGames`
unless qualified. Levels follow the proposal (decision 3): (a) fully, in a setting where the
mathematics exists; (b) in the book's diffusion setting under explicit hypotheses with a proved
instance (here `n = d = 1`); (c) out of reach, with the missing mathematics named. Departures and
the printed errors are in [corrections](corrections.md).

Reused from dependencies (imported, not re-proved). `BFYFramework` (`BFY.Framework`): the scalar
model `fw_ScalarModel` (data (2.1)). `BFYFiniteStateMFG` (`BFY.FiniteStateMFG`): `fsm_Model`,
`fsm_gen`, the envelope lemma `fsm_envelope`; the finite-state forms `fsm_lag` (3.5), `fsm_ham`
(3.6), `fsm_ham_eq_lag` (3.7), `fsm_envelope_q` (3.8), `fsm_hjb_exists`, `fsm_verification`,
`eq_3_10`, `eq_3_11`, `fsm_duality`. `Monetarism` (`Cochrane.Monetarism`):
`TidyR9ItoFormulaVariants.ito_formula_time_pathwise` and `itoProcess_comp_time` (Itô's formula
for `u(t, X)`), `itoProcess_congr_Icc`, `TidyR9ItoFormula.itoIntegrand_comp`,
`memLp_comp_lipschitz`, `itoProcess_of_coeff_eq`, `TidyR9ItoTaylor.abs_sub_le_of_deriv_bound`,
`TidyR7ItoIntegral.integral_itoInt` (`E ∫ H dW = 0`), `memLp_itoInt`,
`TidyR7ItoProductRule.itoIntegrand_mul`, `TidyR7MonetarismItoCex.itoProcess_affine`, the
constructed Brownian motion `TidyR7BrownianExist.bmPath` (`isPreBrownianReal_bmPath`,
`continuous_bmPath`, `bmPath_zero`) and `TidyR7BrownianQV.bmFiltrationReal_isBM`. Mathlib:
`integral_mul_deriv_eq_deriv_mul_of_integrable` (integration by parts on `ℝ`),
`HasCompactSupport.deriv`, `ContDiffBump`, `IsLocalMin.hasDerivAt_eq_zero`,
`HasFDerivAt.comp_hasDerivAt`, `integral_map`.

## §3.1 HJB–FP approach (pp. 11–12)

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (3.1), p. 11 | `a(x) = ½σ(x)σ*(x)` | (b) | `mfg_a` (`n = 1`: `σ²/2`) |
| (3.2), p. 11 | `Aφ = −tr a D²φ` | (b) | `mfg_A` |
| (3.3), p. 11 | the dual operator `A*φ = −Σ ∂²(a_kl φ)/∂x_k∂x_l` | (b) | `mfg_Astar` |
| (3.3), p. 11 | `A*` is the dual of `A`: `∫(Aφ)m = ∫φ(A*m)` | (b) | `eq_3_3` (`φ ∈ C²` compactly supported, `am ∈ C²`); integration by parts `mfg_ibp`, `mfg_contDiff_deriv` |
| (3.3), p. 11 | the same in `ℝⁿ` | (c) | not formalised: needs the divergence theorem on `ℝⁿ` for compactly supported fields |
| (3.3)–(3.4), p. 11 | finite-state form: the dual of the generator is the transpose | (a) | `mfg_fsm_duality`, `mfg_fsm_gen_duality`; forward equation `BFY.FiniteStateMFG.fsm_fp_exists`, duality identity `BFY.FiniteStateMFG.fsm_duality` |
| (3.4), p. 11 | the Fokker–Planck operator `−A*m − div(gm)` is the adjoint of the generator `−A + g·D` | (b) | `mfg_gen`, `mfg_genStar`, `mfg_drift_duality`, `eq_3_4`; non-vacuity `mfg_duality_bump_gauss` (smooth bump against the Gaussian, OU drift) |
| (3.4), p. 11 | the law of `x̂(t)` has a density `m(x, t)` solving (3.4) | (c) | not formalised: needs Fokker–Planck theory for the law of an SDE (densities, parabolic regularity); finite-state form (a): `BFY.FiniteStateMFG.fsm_IsLaw` |
| (3.5), p. 11 | the Lagrangian `L = f + q·g` | (b) | `mfg_lag`; finite state `BFY.FiniteStateMFG.fsm_lag` (a) |
| (3.6), p. 11 | the Hamiltonian `H = inf_v L` | (b) | `mfg_ham`, `mfg_ham_le`, `mfg_bddBelow_of_min`; finite state `BFY.FiniteStateMFG.fsm_ham` (a); example `mfg_cos_ham` |
| (3.7), p. 12 | the infimum is attained: `H = L(x, m, v̂, q)` | (b) | `eq_3_7`; finite state `BFY.FiniteStateMFG.fsm_ham_eq_lag` (a) |
| (3.8), p. 12 | `G(x, m, q) = g(x, m, v̂(x, m, q))` | (b) | `mfg_G` |
| (3.8), pp. 12–13 | envelope (Danskin) property `D_qH = G` | (b) | `eq_3_8` (smooth selection: `H` differentiable with derivative `G`), `mfg_envelope_q`; example `mfg_cos_ham_deriv`; finite state `BFY.FiniteStateMFG.fsm_envelope_q` (a) |
| p. 13 | envelope in `x`: `D_xH = ∂f/∂x + q ∂g/∂x` at `v̂` | (b) | `mfg_envelope_x` |
| (3.9), p. 12 | the HJB equation with `m` as a parameter | (b) | `mfg_HJBSol`; instance `mfg_cos_hjbSol`; finite state `BFY.FiniteStateMFG.fsm_hjb_exists` (a) |
| (3.9), p. 12 | existence of a smooth solution of (3.9) | (c) | not formalised: parabolic PDE theory (Chapter 10 a priori estimates); finite-state existence `BFY.FiniteStateMFG.fsm_hjb_exists` (a) |
| (2.3), (2.5), pp. 7–8 | state and cost in the form used for (3.10) | (b) | `mfg_IsState`, `mfg_pathCost`, `mfg_cost` |
| (3.10), p. 12 | verification: `J(v̂, m) = ∫u(x, 0)m₀(x)dx ≤ J(v, m)` "from standard arguments" | (b) | `mfg_hjb_drift`, `mfg_integrable_u0`, `mfg_verification_eq`, `mfg_verification_le`, `mfg_integral_u0_eq`, `eq_3_10`; instance `mfg_cos_verification_bmPath`; finite state `BFY.FiniteStateMFG.eq_3_10` (a) |
| (3.10), p. 12 | the same in `ℝⁿ` | (c) | not formalised: needs SDEs and Itô's formula in `ℝⁿ` |
| (3.11), p. 12 | the coupled HJB–FP system; `(v̂, m)` is the solution | (b) | `mfg_IsEquilibrium`, `eq_3_11` (FP replaced by `m(t) = P_{x̂(t)}`); instance `mfg_cos_equilibrium_bmPath`; finite state `BFY.FiniteStateMFG.eq_3_11` (a) |
| (3.11), p. 12 | existence of a solution of (3.11) | (c) | not formalised: Schauder fixed point with parabolic estimates (Chapter 10); finite state: `BFY.FiniteStateMFG` existence results (a) |
| p. 12 | "proceed backwards … rely on a verification argument" | (b) | the order of `eq_3_10` → `eq_3_11` |
| p. 12 | "it is essential that `A` be linear and not degenerate" | — | not formalised: methodological remark |

## §3.2 Stochastic maximum principle (pp. 12–14)

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| p. 13 | `X = x̂`, `m(t) = P_{X(t)}`, `Y = Du(X, t)`, `V = v̂(X, P_X, Y)`, `Z = D²uσ(X, t)` | (b) | the processes in `mfg_smp`, `eq_3_14` |
| (3.12), p. 13 | `dX = g(X, P_X, V)dt + σ(X)dw` (cited "from (3.1)": should be (2.7)) | (b) | `eq_3_12`; correction 1 |
| p. 13 | Itô's formula for `dYᵢ` | (b) | `Cochrane.Monetarism.TidyR9ItoFormulaVariants.itoProcess_comp_time`, used in `mfg_smp` |
| p. 13 | the HJB equation differentiated in `xᵢ` | (b) | `mfg_hjb_dx` (regularity `mfg_SMPReg`, instance `mfg_cos_smpReg`) |
| p. 13 | `−dY = (f_x + g_x* Y + tr(σ_x* Z))dt − Z dw`, `Y(T) = h_x(X(T), P_{X(T)})` | (b) | `mfg_smp` (frozen `m`), `eq_3_14` (with `m = P_X`); instance `mfg_cos_smp_bmPath` |
| (3.13), p. 13 | the SMP Hamiltonian `H(x, m, v, q) = f + q·g` | (b) | `eq_3_13`; `∂H/∂x`: `mfg_Hx` |
| (3.14), p. 14 | the forward–backward system | (b) | `eq_3_12`, `eq_3_14` |
| (3.15), p. 14 | `V(t)` minimises `H(X, P_X, v, Y)` | (b) | `eq_3_15` |
| (3.14)–(3.15), p. 14 | the same in `ℝⁿ` | (c) | not formalised: needs multi-dimensional Itô calculus |
| p. 14 | "forward–backward SDE of McKean–Vlasov type"; the usual approach studies (3.14), (3.16) [read (3.15)] directly by probabilistic techniques [15, 31] | (c) | not formalised: existence and uniqueness of McKean–Vlasov FBSDEs (Wasserstein fixed points, decoupling fields); correction 2 |
| Example 2, (3.16), p. 14 | data through moments `∫φm`, `∫χm`, `∫ψm` | (b) | `mfg_ex2Model` |
| Example 2, p. 14 | `f(x, m, v)` on `ℝⁿ × L¹ × ℝᵈ`: first variation in `m` | (a) | `eq_3_16` (any measure space, vector-valued `φ`) |
| (3.17), p. 14 | the SMP for Example 2 with `Eφ(X(t))` (cited as "(3.15)": should be (3.14)–(3.15)) | (b) | `eq_3_17`, `mfg_moment_eq`; instance `mfg_cos_ex2_bmPath`; corrections 3–4 |
| (3.18), p. 14 | `V(t)` minimises `f(X, Eφ(X), v) + Y·g(X, Eχ(X), v)` | (b) | `eq_3_18` |

## Non-vacuity instances

| Hypothesis | Instance |
| --- | --- |
| duality hypotheses (`eq_3_3`, `eq_3_4`) | `mfg_duality_bump_gauss` |
| `mfg_HJBSol` | `mfg_cos_hjbSol` (`u = sin x`, `v̂ = −cos x`, `mfg_cos_min`) |
| `mfg_SMPReg` | `mfg_cos_smpReg` |
| `mfg_IsState` | `mfg_cos_state` (on any Brownian motion with continuous paths), `mfg_bmPath_props` |
| `eq_3_10`, `eq_3_11`, `mfg_smp`, `eq_3_17` | `mfg_cos_verification_bmPath`, `mfg_cos_equilibrium_bmPath`, `mfg_cos_smp_bmPath`, `mfg_cos_ex2_bmPath` (example data `mfg_cosModel`, `mfg_cosV`, `mfg_cosX`) |

## Beyond the text, deferred

| Item | Reason |
| --- | --- |
| LQ instance of (3.11): quadratic `u`, Gaussian `m`, Riccati ODEs | deferred to Chapter 6 (tool project `RiccatiODE`); its value function has unbounded derivatives and its drift is unbounded, outside the bounded Itô processes used here |
| Weak Fokker–Planck equation for the law of the state (Dynkin's formula `E φ(X(t)) − E φ(X(0)) = E ∫ 𝓛φ(X)`) | not in the text; would connect `eq_3_4` with `m(t) = P_{X(t)}` |
| Verification for unbounded drifts (OU, LQ) via localisation | needs stopping times / local martingales for the Itô integral of `Monetarism` |
