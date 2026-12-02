# Source map: Bensoussan, Frehse and Yam, Chapter 4

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 4, "The Mean Field Type Control
Problems", printed pp. 15–29. Levels: (a) fully, in a setting where the mathematics exists
(finite state, scalar LQ, pure analysis); (b) the book's derivation under its regularity, stated
as hypotheses, with a proved instance; (c) out of reach. Names in `BFY.FiniteStateMFG` and
`BFY.MeanFieldGames` are imported from the dependencies `FiniteStateMFG` and `MeanFieldGames`;
all other names are in `BFY.MeanFieldTypeControl`. Corrections are numbered as in
[corrections](corrections.md).

## Section 4.1, HJB-FP approach (pp. 15–18)

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (4.1), p. 15 | `m ↦ f, g, h` differentiable in `m`, derivative kernel `∂f/∂m(x, m, v)(ξ)` | (a) | moment functionals: `var_moment_kernel` (with `BFY.MeanFieldGames.eq_3_16`); general case: an assumption (finite state: kernels `DmQ, Dmf, Dmh` in `FiniteStateMFG`) |
| (4.2), p. 15 | FP equation for the law of the state | (a) | `BFY.FiniteStateMFG.fsm_IsLaw` (imported); right-derivative laws `sl_IsRLaw`; diffusion: (c) (Fokker–Planck well-posedness) |
| (4.3), p. 15 | `J(v, m_v)` as a functional of the law | (a) | `BFY.FiniteStateMFG.fsm_cost` (imported) |
| (4.4), p. 16 | Linearised FP for `m̃` | (a) | `BFY.FiniteStateMFG.fsm_IsLinFP` (imported); diffusion: (c) (differentiability of the FP flow in the control) |
| (4.5), p. 16 | Gâteaux derivative of `J` | (a) | `BFY.FiniteStateMFG.fsm_gateaux` (imported) |
| (4.6), p. 16 | Adjoint equation for `u` | (a) | `BFY.FiniteStateMFG.fsm_adjCost`, `BFY.FiniteStateMFG.fsm_adjTerminal` (imported) |
| pp. 16–17 | `dJ/dθ = ∫∫(∂f/∂v + Du·∂g/∂v) v m` | (a) | `BFY.FiniteStateMFG.eq_4_5` (imported) |
| (4.7), p. 17 | First-order condition | (a) | `BFY.FiniteStateMFG.eq_4_7` (imported) |
| (4.8), p. 17 | `v̂ = v̂(x, m, Du)` with convexity | (a) | `eq_4_8` (correction 14) |
| (4.9), p. 17 | `f + g·Du = H` at `v̂` | (a) | `BFY.FiniteStateMFG.fsm_ham_eq_lag` (imported); `n = 1`: `BFY.MeanFieldGames.eq_3_7` |
| (4.10), p. 17 | Envelope property in `m` | (a) | `BFY.FiniteStateMFG.eq_4_10` (imported) |
| (4.11), p. 17 | `g(x, m, v̂) = G(x, m, Du)` | (a) | `BFY.FiniteStateMFG.fsm_envelope_q` (imported) |
| (4.12), p. 18 | MFTC HJB–FP system | (a)/(b) | finite state: the adjoint equation of `BFY.FiniteStateMFG.eq_4_5` with `fsm_IsLaw` (imported); `n = 1`: `mftc_model`, `mftc_lag`, `eq_4_12` (b); existence: (c) |
| (4.13), p. 18 | Optimal feedback | (a)/(b) | `eq_4_8`; `n = 1`: `eq_4_12` (first conjunct) |
| Remark 3, p. 18 | (3.11) vs (4.12), literature | — | narrative, not formalised |

## Section 4.2, other approaches (pp. 18–20)

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (4.14)–(4.15), p. 18 | Policy evaluation `u_v`, `J = ∫u_v(0)m₀` | (a) | `BFY.FiniteStateMFG.eq_4_15` (imported) |
| (4.16), p. 19 | Equation for `ũ` | (a) | `oa_tildeCost`, `oa_tildeTerminal`, `eq_4_16` (correction 12) |
| (4.17), p. 19 | `dJ/dθ = ∫ũ(0)m₀`; "(4.5) and (4.17) coincide" | (a) | `eq_4_17` |
| p. 19 | `∂L/∂v(x, m, v̂, Du) = 0`, `L = f + q·g` | (a) | `BFY.FiniteStateMFG.eq_4_7`, `BFY.FiniteStateMFG.fsm_lag` (imported) |
| p. 19 | "This requires convexity" | (a) | `eq_4_8`, `oa_convexity_needed` |
| p. 19 | The spike `v̄` | (a) | `sl_spike`, `sl_spike_on`, `sl_spike_off` |
| p. 20 | `m̄` solves FP with `v` on the spike | (a) | `sl_IsRLaw`, `sl_IsLaw.isRLaw` (correction 13) |
| p. 20 | The spike identity ("tedious calculation") | (a) | `BFY.FiniteStateMFG.fsm_cost_difference` (imported); `sl_cost_difference` (right-derivative laws) |
| p. 20 | "The left-hand side is positive" | (a) | nonnegative: `hopt` in `sl_spike_min` (correction 9) |
| p. 20 | Dividing by `ε`, `ε → 0`: `∫(L(m, v) − L(m, v̂))m ≥ 0` | (a) | `sl_spike_min`, with `jg_spike_limit`, `jg_avg_littleO`, `sl_gronwall`, `sl_deriv_bound`, `sl_gronwallBound_le`, `sl_off_bound`, `sl_on_bound`, `sl_coord_le`, `sl_sum_abs_le`, `sl_ae_ne` (correction 13) |
| p. 20 | Pointwise minimality `L(x, m, v, Du) ≥ L(x, m, v̂, Du)` | (a) | `sl_pointwise` (where `m_x(t) > 0`, correction 13) |

## Section 4.3, stochastic maximum principle (pp. 21–23)

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (4.18), p. 21 | The state `dX = g(X, P_X, V)dt + σ(X)dw` | (b) | `BFY.MeanFieldGames.mfg_IsState` (imported), hypothesis of `eq_4_19` |
| (4.19), p. 22 | The adjoint BSDE with the `E[∂²H/∂x∂m](X)` term | (b) | `eq_4_19`, `eq_4_19_expect` (corrections 1, 15); McKean–Vlasov FBSDE well-posedness: (c) |
| pp. 21–22 | Meaning of `E[∂²f/∂x∂m(X(t), P_X, V(t))](X(t))` | (a) | `var_integral_hasDerivAt`, `var_expect_hasDerivAt` |
| p. 22 | `∂²f/∂m∂x ≠ ∂²f/∂x∂m` | (a) | `var_cross_ne` (correction 10) |
| (4.20), p. 22 | `V` minimises `H(X, P_X, ·, Y)` | (b) | `eq_4_20` |
| Example 4, p. 22 | Moment model `f(x, ∫φm, v)`, `g(x, ∫χm, v)`, `h(x, ∫ψm)` | (b) | `BFY.MeanFieldGames.mfg_ex2Model` (imported) (correction 3) |
| Example 4, p. 23 | `∂²f/∂x∂m = ∂φ/∂x ∂f/∂η` (and for `g`, `h`) | (a) | `var_moment_kernel`, `eq_4_21_dxdm` |
| (4.21), p. 23 | The maximum principle for Example 4 | (b) | `eq_4_21` (correction 2) |
| (4.22), p. 23 | The minimum condition for Example 4 | (b) | `eq_4_22` |
| Instance | `f = v²/2 + (sin x − cos²x)/2 − κ sin x + κ∫sin m`, `m = δ₀`, `u = sin x` | (b) | `mp_instModel`, `mp_inst_hjbSol`, `mp_inst_smpReg`, `mp_inst_smp_bmPath` |
| p. 23 | "We recover the stochastic maximum principle of [1, 12]" | — | external reference, not formalised |

## Section 4.4, time inconsistency (pp. 23–29)

| Source | Claim | Level | Lean |
| --- | --- | --- | --- |
| (4.23)–(4.24), pp. 23–24 | The problem with `F(Ex(t))`, `Φ(Ex(T))` | (a) | scalar mean–variance instance (`MeanVariance` module docstring); general `n`: (c) |
| p. 24 | `f(x, m, v) = f(x, v) + F(∫ξm)`: the kernel | (a) | `eq_4_25_kernel` |
| p. 24 | `H(x, m, q) = H(x, q) + F(∫ξm)` | (a) | `eq_4_25_ham`; instance `mv_ham` |
| (4.25), p. 24 | The HJB–FP system: source `∑_k ∂F/∂η_k(∫ξm) x_k` | (a) | `eq_4_25_source` (correction 7) |
| (4.26), p. 24 | The mean map `Ψ`: backward equation | (a) | `eq_4_26_affine` (LQ), `eq_4_26_mv`; general: (c) |
| p. 25 | `∫ξm(ξ, t)dξ = Ψ(x₀, 0; t)` | (a) | `eq_4_26_mv` (instance); general (Kolmogorov backward equation): (c) |
| (4.27), p. 25 | The reduced precommitment HJB | (a) | `eq_4_27_mv`, `mv_u`, `mv_psi`, `mv_w`, `mv_k`, `mv_w_pos`, `mv_w_deriv`, `mv_riccati_unique` (instance) |
| p. 25 | The precommitment feedback depends on `x₀` | (a) | `mv_vpc`, `mv_remark5` |
| p. 25 | Björk–Murgoci equilibrium concept, Nash interpretation | — | narrative, not formalised |
| (4.28)–(4.29), p. 25 | `J_{x,t}(v)` for initial conditions `(x, t)` | (b) | the quantities `J`, `EV` of `jg_collect` (correction 8) |
| (4.30), p. 26 | `V(x, t) = J_{x,t}(v̂)` | (b) | `D_{v̂} = 0` in `eq_4_33_of_spike` |
| p. 26 | The spike `v̄`, the state `x̄` | (b) | hypotheses of `eq_4_33_of_spike` |
| (4.31), p. 26 | `Ψ(x, t; s) = E x̂_{xt}(s)` solves the backward equation | (a) | `eq_4_26_affine`, `eq_4_34_mv` (instances); general (Feynman–Kac in `ℝⁿ`): (c) |
| p. 26 | `E x̄(s) = E Ψ(x(t + ε), t + ε; s)` | (c) | Markov property of the SDE in `ℝⁿ`; not formalised |
| p. 27 | Itô expansions of `E F(Ψ)` and `F(E Ψ)` | (c) | `n`-dimensional Itô calculus; the comparison is `eq_4_32` |
| (4.32), p. 27 | The Jensen-gap estimate | (a) | `eq_4_32`, `jg_taylor3` (correction 4: `o(ε)`, correction 16) |
| p. 27 | Collected expansion of `J_{x,t}(v̄)` | (b) | `jg_collect` (correction 4) |
| p. 28 | The inequality, division by `ε` | (a)/(b) | `jg_nonneg_of_littleO`, `jg_bigO_insufficient` (correction 4) |
| (4.33), p. 28 | The equilibrium HJB equation (signs) | (b)/(a) | `eq_4_33_of_spike` (derivation); `mv_V`, `eq_4_33_mv` (instance) |
| (4.34), p. 28 | The equilibrium mean map | (a) | `eq_4_34_mv` (instance) |
| Remark 5, p. 28 | The equilibrium feedback does not depend on the initial condition | (a) | `mv_remark5` (instance) |
| Remark 5, pp. 28–29 | Extension to functionals depending on `(x, t)` | — | no statement, not formalised |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| Optimality of the precommitment feedback `mv_vpc` in the mean–variance instance (an LQ MFTC verification) | deferred |
| Spike optimality of the equilibrium feedback in the instance (via the Gaussian moments of `x + (s − t) + σ(w(s) − w(t))`) | deferred |
| The Jensen-gap estimate in `ℝⁿ` | deferred |
| The maximum principle (4.19) with the law flow `m(t) = P_{X(t)}` in an instance with a nonzero source | deferred (the instance uses the flow `δ₀`) |

## Out of reach (c)

Existence of solutions of (4.12) in general (Chapter 10 machinery); differentiability of
`θ ↦ m_{v̂+θv}` and of `θ ↦ J` in PDE spaces (the passage (4.3) → (4.4), (4.5)); McKean–Vlasov
FBSDE well-posedness for (4.19); `n`-dimensional Itô calculus and the Markov property for the
expansions of pp. 26–27.
