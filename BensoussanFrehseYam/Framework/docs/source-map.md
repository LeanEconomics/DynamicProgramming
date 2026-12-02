# Source map: Framework (Chapters 1–2)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 1 (Introduction, pp. 1–6) and
Chapter 2 (General Presentation of Mean Field Control Problems, pp. 7–10). Page numbers are the
printed pages. Lean names are relative to `BFY.Framework` unless qualified. Levels follow the
proposal (decision 3): (a) fully, in a setting where the mathematics exists; (b) in the book's
diffusion setting under explicit hypotheses with a proved instance (here `n = d = 1`); (c) out of
reach, with the missing mathematics named. Departures are in [corrections](corrections.md).

Reused from dependencies (imported, not re-proved). `BFYFiniteStateMFG` (`BFY.FiniteStateMFG`):
`fsm_Model`, `fsm_IsLaw`, `fsm_runCost`, `fsm_cost`, `fsm_IsMFG`, `fsm_IsMFTC`,
`fsm_mftc_le_mfg`, `fsm_mfgMap`, `fsm_isMFG_iff_mem_mfgMap`, `fsm_twoState`,
`fsm_twoState_mfg_exists`, `fsm_twoState_mftc`. `Monetarism` (`Cochrane.Monetarism`):
`TidyR12SDEExist.sde_existsUnique` (scalar SDE existence and uniqueness),
`TidyR12SDEPicard.SDECoeff`, `TidyR12SDEGBM.SDECoeff.mono_lip`,
`TidyR7ItoUnbounded.MSIntegrand`, `TidyR7ItoProducts.dtInt`, `TidyR7ItoIntegral.itoInt`,
`TidyR7BrownianQV.BMFiltration`, `TidyR7BrownianQV.bmFiltrationReal_isBM`,
`TidyR12SDETools.exists_bound_integral_sq_ms` (second-moment bound),
`TidyR10DoobFubini.continuousOn_integral_sq_ms`, the constructed Brownian motion
`TidyR7BrownianExist.bmPath` on `TidyR7BrownianSchauder.gaussSeq`
(`TidyR7BrownianExist.isPreBrownianReal_bmPath`). Mathlib: `IsPreBrownianReal`,
`norm_deriv_le_of_lipschitz`, `integral_map`, `integrable_map_measure`, `Measure.map_congr`.

## Chapter 1 — Introduction (pp. 1–6)

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| pp. 1–2 | MFG = a standard control problem plus an equilibrium (fixed point); MFTC = a nonstandard control problem | (a) | made precise by the definitions of Chapter 2: `fw_IsMFG`, `fw_IsMFTC`, `fw_isMFG_iff_mem_mfgMap` |
| p. 1 | "the interest of MFTC is that it is a control problem and not an equilibrium" | (a) | formal content: the MFTC optimum costs at most any MFG equilibrium, `fw_mftc_le_mfg`; the two differ, `fw_toy_gap` |
| p. 2 | MFTC is time inconsistent; HJB only coupled with FP; the MFTC HJB–FP system has extra terms | — | not formalised here: Chapter 4 (`MeanFieldTypeControl`) and `FiniteStateMFG` (`eq_4_5`) |
| p. 2 | "solutions may be found more often for MFTC" | — | not formalised: a heuristic, compared only on LQ problems (Chapter 6) |
| p. 3 | Conjecture: the MFTC optimum approximates an N-agent problem | — | not formalised: stated as open ("no such result exists") |
| pp. 2–5 | Nash approximation, time-consistent equilibria, LQ, stationary problems, dual control, mean–variance, major players, a priori estimates | — | not formalised here: announcements of Chapters 3–10 |
| pp. 1–5 | Literature, systemic risk, sensitivity, acknowledgements | — | not formalised: narrative |

## Chapter 2 — §2.1 Model and assumptions (pp. 7–8)

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (2.1), p. 7 | The data `g, σ, f, h` | (b) | `fw_ScalarModel` (`n = d = 1`, mean field argument in any type `Mf`); finite-state form `BFY.FiniteStateMFG.fsm_Model` (a) |
| (2.1), p. 7 | Data in `ℝⁿ`, `ℝᵈ`, `m ∈ L¹(ℝⁿ)` or `Lᵖ`, measures with the weak* topology | (c) | not formalised for `n > 1`: needs SDEs in `ℝⁿ` (a vector Itô integral and an `n`-dimensional Wiener process) |
| (2.2), p. 7 | `σ`, `σ⁻¹` bounded | (b) | `fw_CoeffAssumptions.sig_bdd`, `fw_CoeffAssumptions.sig_inv_bdd` |
| (2.3), p. 7 | The state equation with frozen `m(·)` and feedback `v(x, t)` | (b) | `fw_drift`, `fw_vol`, `fw_IsSolution`; finite-state form `BFY.FiniteStateMFG.fsm_IsLaw` (a) |
| (2.4), p. 8 | `g, σ, f, h` differentiable (corrected: Lipschitz) | (b) | `fw_CoeffAssumptions.g_lip`, `fw_CoeffAssumptions.sig_lip`; correction: `fw_xsin_not_lipschitz`, `fw_xsin_not_sdeCoeff` |
| p. 8 | With (2.4) and a Lipschitz feedback, (2.3) has a unique continuous adapted solution | (b) | `fw_FeedbackAssumptions`, `fw_drift_sdeCoeff`, `fw_vol_sdeCoeff`, `eq_2_3`; law flow `fw_IsLawFlow`, `fw_lawFlow_existsUnique` |
| p. 8 | Same claim for `n > 1` | (c) | not formalised: needs SDEs in `ℝⁿ` |
| p. 8 | `x₀` independent of `w`, with density `m₀`; `m(0) = m₀` | (b) | `ξ` is `𝓕₀`-measurable (`BMFiltration` makes it independent of the increments); `fw_lawFlow_zero` (`p(0) = law(ξ)`) |
| p. 8 | `x₀` has a density, laws have densities (Remark 1) | (c) | not formalised: laws are measures (`Measure ℝ`); existence of densities needs Fokker–Planck / Malliavin theory |
| (2.5), p. 8 | The cost `J(v(·), m(·))` | (b) | `fw_runCost`, `fw_cost` (law form, Fubini order); finite-state form `BFY.FiniteStateMFG.fsm_cost` (a) |
| (2.6), p. 8 | `g` linear growth, `f, h` quadratic growth, so `J` is well defined | (b) | `fw_CoeffAssumptions.g_growth`, `fw_CostAssumptions`, `fw_feedback_sq_le`, `eq_2_5`, `fw_runCost_intervalIntegrable` |
| Instance | Ornstein–Uhlenbeck / scalar LQ model satisfies all hypotheses; the closed loop is admissible | (b) | `fw_ouModel`, `fw_ou_coeff`, `fw_ou_feedback`, `fw_ou_cost`, `fw_ou_adm`, `fw_ou_adm_bmPath` |

## Chapter 2 — §2.2 Definition of the problems (pp. 8–9)

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| §2.2 | Abstract mean field problem (control set, flows, law relation, cost) | (a) | `fw_Problem`; functional form `fw_ofLaw` |
| (2.7)–(2.8), p. 8 | Mean field game equilibrium | (a) | `fw_IsMFG`, `eq_2_8`; finite state `fw_fsm_isMFG_iff` (imports `BFY.FiniteStateMFG.fsm_IsMFG`) |
| (2.7)–(2.8), p. 8 | The same in the diffusion model, `n = 1` | (b) | `fw_diffProblem` with `fw_IsMFG` |
| (2.9)–(2.10), p. 8 | McKean–Vlasov equation, `m_v` the law of `x_v` | (a) | relational form: `fw_IsMFTC` quantifies over all McKean–Vlasov laws `adm v p p` |
| (2.9)–(2.10), p. 8 | Well-posedness of the McKean–Vlasov equation | (c) | not formalised: needs a fixed point in a space of measure flows (Wasserstein distance, Lipschitz dependence on the law); Mathlib has no Wasserstein metric |
| (2.11), p. 9 | MFTC: `J(v̂, m_v̂) ≤ J(v, m_v)` | (a) | `eq_2_11` (unique McKean–Vlasov laws) |
| (2.12), p. 9 | MFTC in the form of (2.8) | (a) | `fw_IsMFTC`, `eq_2_12`; finite state `fw_fsm_isMFTC_iff` (imports `BFY.FiniteStateMFG.fsm_IsMFTC`) |
| (2.12), p. 9 | The same in the diffusion model, `n = 1` | (b) | `fw_diffProblem` with `fw_IsMFTC` |
| p. 9 | "Compare (2.8) with (2.12): the difference is in the right-hand side" | (a) | `fw_adm_of_isMFG_or_isMFTC`; no interaction ⇒ the notions agree, `fw_isMFG_iff_isMFTC_of_indep`; they differ in general, `fw_toy`, `fw_toy_isMFG`, `fw_toy_isMFG_unique`, `fw_toy_isMFTC`, `fw_toy_gap` |
| p. 9 (with Ch 1) | MFTC optimal cost ≤ MFG equilibrium cost | (a) | `fw_mftc_le_mfg`; finite state `fw_fsm_mftc_le_mfg` (= `BFY.FiniteStateMFG.fsm_mftc_le_mfg`); diffusion `fw_diff_mftc_le_mfg` (b) |
| §2.2 | MFG as a fixed point of best response ∘ law | (a) | `fw_bestResponse`, `fw_mfgMap`, `fw_isMFG_iff_mem_mfgMap`, `fw_isMFG_iff_bestResponse`; finite state `fw_fsm_mfgMap_eq`, `fw_fsm_isMFG_iff_mem_mfgMap` (= `BFY.FiniteStateMFG.fsm_isMFG_iff_mem_mfgMap`) |
| §2.2 | Non-vacuity, finite state | (a) | `fw_fsmProblem`, `fw_fsm_twoState_exists` |
| §2.2 | Non-vacuity, diffusion | (b) | `fw_ou_cost_nonneg`, `fw_ou_cost_zero`, `fw_ou_mfg_mftc`, `fw_ou_mfg_mftc_bmPath` |
| Remark 1, p. 9 | `σ` uncontrolled and `m`-free, non-degeneracy, so one can work with densities in `L¹` | — | not formalised: narrative (the model indeed has `σ = σ(x)`, `fw_ScalarModel.sig`) |

## Beyond the text, deferred

| Item | Reason |
| --- | --- |
| Existence of MFG equilibria in the diffusion model via Schauder / Kakutani | needs Fokker–Planck well-posedness and compactness of law flows (c); finite-state existence is in `FiniteStateMFG` |
| Strong uniqueness for (2.3) with merely differentiable (or bounded measurable) drift and non-degenerate `σ` (Zvonkin, Veretennikov) | not in the text; would rescue the printed (2.4) but needs PDE estimates |
