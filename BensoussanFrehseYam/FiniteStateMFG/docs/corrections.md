# Corrections and departures: FiniteStateMFG (tool project)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013). This project is a tool project beyond
the text (proposal §2 and decision 4): it formalises, at level (a), the finite-state
continuous-time counterpart of the book's general setup in Chapters 2–4 and 7, for the chapter
projects to import. Lean names are relative to `BFY.FiniteStateMFG`. Every book item touched is
located in the [source map](source-map.md).

## Departures

1. **The setting.** The book's state is a diffusion on `ℝⁿ` with a density `m(x, t)`; here the
   state space `X` is finite, the controlled drift `g(x, m, v)` with the operator `A` of (3.2)
   becomes a controlled generator `Q(x, m, v)` (jump rates `Q x m v y ≥ 0` for `y ≠ x`, rows
   summing to zero; `fsm_Model`), the Fokker–Planck equation (3.4) becomes the forward ODE
   `ṁ = m A(t)` (`fsm_fpField`) and the HJB equation (3.9) the backward ODE
   `−u̇ = H(x, m̄(t), u)` (`fsm_hjbField`). The second-order operator `A` and its adjoint `A*`
   (3.1)–(3.3) have no separate counterpart: diffusion and drift are both carried by `Q`, and
   `A*` becomes the transpose (`m ↦ mQ`). Laws are probability vectors
   (`IsDistribution`, `fsm_simplex`) instead of densities in `L¹`.

2. **Solutions and admissible feedbacks.** ODE solutions are differentiable within `[0, T]` at
   every point of `[0, T]` (`fsm_IsSol`). Existence and uniqueness of the forward, backward and
   HJB equations are proved when the generator and costs are continuous in time along the flow
   (`fsm_fp_exists`, `fsm_bw_exists`, `fsm_hjb_exists`), replacing the book's (2.4) and (2.6)
   (differentiability, growth). The book's "for all feedbacks `v(·)`" in (2.8), (2.11), (3.10)
   and (7.7) is read as "for all feedbacks that have a nonnegative law and an integrable running
   cost" (`fsm_IsLaw`, `fsm_IsMFG`, `fsm_IsMFTC`); the verification theorem (`fsm_verification`,
   `eq_3_10`) needs no regularity of the competing feedback in time beyond that. For feedbacks
   whose generator is continuous in time the law exists, is unique and is a probability vector
   (`fsm_law_exists`, `fsm_law_unique`).

3. **(2.4), p. 8 (imprecise, not a misprint).** The book infers unique solvability of (2.3) for a
   Lipschitz feedback from differentiability of `g, σ` in `(x, v)`; Lipschitz continuity in `x`
   is what is needed. In the finite-state setting the question disappears: the forward equation
   is linear in `m` with a bounded generator (`fsm_fpField_lipschitz`).

4. **The Hamiltonian (3.6)–(3.7).** `H = inf_v L` is an `iInf` (`fsm_ham`); the book assumes the
   infimum attained at a smooth `v̂(x, m, q)`. Here (3.7) is proved at any minimiser
   (`fsm_ham_eq_lag`) and, for a finite action set, the minimum is attained (`fsm_argmin`,
   `fsm_ham_eq_lag_argmin`, `fsm_ham_eq_inf'`); no smoothness of `v̂` is used except in the
   stationary existence theorem (departure 9).

5. **(4.4)–(4.7): the Gâteaux derivative.** The book differentiates the McKean–Vlasov flow
   `θ ↦ m_{v̂+θv}` and the cost `θ ↦ J(v̂ + θv)` without justification ("We can check that").
   Here the first variations of (4.1) are data (`DmQ`, `Dmf`, `Dmh`, `DvQ`, `Dvf`), the
   linearised equation (4.4) is a definition (`fsm_IsLinFP`), the Gâteaux expression (4.5) is a
   definition (`fsm_gateaux`), and the book's computation "(4.5) with the adjoint (4.6) gives
   `∫∫ (∂f/∂v + Du·∂g/∂v) v m`" is a theorem (`eq_4_5`), as is the first-order condition (4.7)
   (`eq_4_7`). The differentiability of `θ ↦ m_{v̂+θv}` and `θ ↦ J(v̂ + θv)` (dependence of ODE
   solutions on a parameter, and differentiation under the integral) is not proved: beyond the
   text, deferred.

6. **(4.7), p. 17: the first-order condition holds where `m > 0`.** The book concludes
   `∂f/∂v + (∂g*/∂v)Du = 0` from the vanishing of `∫∫ (…) v m` for all `v`. The conclusion holds
   only where the law charges the state; in the diffusion model the density is positive, but in
   a finite state space a state may carry no mass. The theorem proves `m_x(t) ∂L/∂v = 0` on
   `[0, T]` (`eq_4_7`), so `∂L/∂v = 0` wherever `m_x(t) > 0`.

7. **The spike identity, p. 20.** The book's seven-term identity is proved in a regrouped form
   that holds for every competing feedback `v̄`, not only spike modifications, and for any
   adjoint `u` solving `−u̇ = L(x, m, v̂, u) + Φ` (`fsm_cost_difference`); the book's form is the
   specialisation `v̄ = v̂` outside `(t, t + ε)` with `Φ`, `Ψ` the `∂H/∂m`, `∂h/∂m` terms of
   (4.12). "The left-hand side is positive" should read "nonnegative". The limit `ε → 0` that
   gives the pointwise minimum property needs `‖m̄ − m‖ = O(ε)` uniformly: not proved here; it is
   proved in the Chapter 4 project (`BFY.MeanFieldTypeControl.sl_spike_min`, `sl_pointwise`).

8. **Lasry–Lions uniqueness (decision 6; not stated in the book).** Proved for two MFG
   equilibria when the jump rates do not depend on `m`, the running cost is separable
   `f(x, m, v) = f₁(x, v) + f₀(x, m)` (so `H(x, m, q) = H₀(x, q) + f₀(x, m)`) with `f₀(x, ·)`
   continuous on the simplex and strictly monotone, and `h` monotone (`fsm_lasryLions`); the
   value functions then coincide too (`fsm_lasryLions_value`). The proof compares costs (each
   equilibrium feedback is a feasible deviation against the other flow) rather than
   differentiating `⟨u₁ − u₂, m₁ − m₂⟩`; strict monotonicity of `f₀` and continuity give equality
   of the flows at every time. Stationary version: `fsm_statLasryLions`.

9. **Existence.** Existence of an MFG equilibrium with controlled dynamics over a finite horizon
   (a fixed point of best response composed with the law on a space of flows) needs compactness
   of the flows (Arzelà–Ascoli) and continuous dependence of the HJB and Fokker–Planck solutions
   on the flow: beyond the text, deferred. Proved instead: (i) existence when the jump rates
   depend neither on `m` nor on the action (`fsm_mfg_exists_uncontrolled`); (ii) existence of a
   stationary equilibrium by Kakutani's theorem on the simplex, given a continuous selection of
   optimal stationary feedbacks (the book's smooth `v̂(x, m, q)` of (7.3)) (`fsm_statMFG_exists`);
   (iii) the fixed-point characterisation (`fsm_isMFG_iff_mem_mfgMap`).

10. **(4.16)–(4.17).** The identity "(4.5) = (4.17)", left to the reader, is not formalised; (4.5)
    is reduced to the adjoint form by `eq_4_5`. The identity itself is proved in the Chapter 4
    project (`BFY.MeanFieldTypeControl.eq_4_17`).

## Printed errors in the surveys, as they touch this project

Every printed error listed in the surveys of Chapters 2–5, 7 and 9 was checked against the
statements formalised here.

- Ch. 2, (2.4): see departure 3 (imprecision, not a misprint).
- Ch. 3, p. 13 "(3.1)" for the state equation, p. 14 "(3.14), (3.16)" for "(3.14), (3.15)":
  cross-reference slips in the stochastic maximum principle, which this project does not
  formalise (level (b), Chapter 3 project).
- Ch. 4, (4.19) and (4.21) "× tr" for "+ tr", Example 4 `f` for `g`, p. 24 "(3.3)" for "(4.23)",
  (4.32) `O(ε)` for `o(ε)`: in the stochastic maximum principle and the time-inconsistency
  section, not formalised here (Chapter 4 project). p. 20 "positive" for "nonnegative":
  departure 7. The items checked correct by the survey and formalised here — (4.4), (4.5),
  (4.6), (4.7), (4.10), the spike identity — are consistent with `fsm_IsLinFP`, `eq_4_5`,
  `eq_4_7`, `eq_4_10`, `fsm_cost_difference`.
- Ch. 5, (5.6) `A` for `A*`: the finite-state forward equation uses the transpose throughout
  (`fsm_fpField`); the remaining Ch. 5 slips concern the N-player system (Chapter 5 project).
- Ch. 7, (7.29) `αu` for `αũ` and `u_z` for `Du_z`: in the dual control problem (7.23)–(7.31),
  not formalised here (Chapter 7 project). The remark after (7.1) ("when `m₀` is a probability,
  the solution `m` is also a probability") is proved (`fsm_resolventLaw_isDistribution`).
- Ch. 9, (9.12) initial condition `m₀` for `0`: the linearised equation here has `m̃(0) = 0`
  (`fsm_IsLinFP`), consistent with the correction; the other Ch. 9 items concern the
  N-population system (Chapter 9 project).
