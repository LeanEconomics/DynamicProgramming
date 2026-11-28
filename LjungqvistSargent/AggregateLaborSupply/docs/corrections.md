# Corrections and departures: Ljungqvist and Sargent, Chapter 31

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 31, printed pp. 1315-1368. Each item says what the book says, what is proved, and
where.

## Printed errors

1. **The production function, p. 1347, against (31.8.5) and (31.8.9), p. 1348 and p. 1350.**
   The text states `F(L, K) = L^α K^{1−α}`, but the printed factor prices
   `w = (1 − α)(K/L)^α` and `r = α(K/L)^{α−1} − δ` are the marginal products of
   `K^α L^{1−α}`. For the stated `F`, `F_L = α(K/L)^{1−α}` and `F_K = (1 − α)(K/L)^{−α}`.
   We prove both sets of derivatives and use `G = K^α L^{1−α}` thereafter (so footnote 4 and
   (31.8.9) are consistent). Counterexample: `α = 1/4`, `K = L = 1`, where `F_L = 1/4` but the
   printed wage is `3/4`. Lean: `bew_F_mpl`, `bew_F_mpk`, `eq_31_8_5a`, `eq_31_8_5b`,
   `bew_counterexample`.
2. **The invariant distribution, p. 1348.** The printed formula
   `J(a°, z°) = ∫_{a′ ≤ a°, z′ ≤ z°} {∫ I(a′ = a′(a, z)) dπ(z′|z) dJ(a, z)} da′ dz′` integrates
   the indicator of the single point `a′ = a′(a, z)` against Lebesgue measure `da′`, which gives
   zero, so the formula would make `J ≡ 0`. The correct statement: `J` is invariant for the
   transition `(a, z) ↦ δ_{a′(a,z)} ⊗ π(·|z)`, and the image of `J` assigns to
   `{a′ ≤ a°, z′ ≤ z°}` the mass `∫ 1{a′(a, z) ≤ a°} π(z° | z) dJ(a, z)`. Lean:
   `bew_printed_zero`, `bew_invariant_cdf`.
3. **(31.4.9), p. 1331 ("we invite the readers to verify").** `T* = (1 − τ)(φ + 1)/B` is the
   only interior critical point compatible with the government budget (`eq_31_4_9_foc`), but
   with `φ > 0` lifetime income `WT^{φ+1}/(φ + 1)` is convex in `T` and the agent's objective
   given the transfer is not concave. `T*` is an equilibrium iff it beats not working, which
   is `(1 − τ)(1 + φ) ≤ log(1/τ)` (`eq_31_4_9`). Counterexample: `φ = 1`, `τ = 1/2`, `B = 2`
   (`B ≥ φ + 1`, `T* = 1/2`), where living on the transfer is strictly better since
   `log 2 < 1` (`eq_31_4_9_counterexample`); with `T = 0` the transfer would vanish, so there
   is then no equilibrium with `T* > 0`. The condition holds for `φ = 1`, `τ = 1/8`, `B = 2`
   (`eq_31_4_9_instance`). The general tool is `pl_iff`/`pl_value` in `PowerLog`. With `φ = 0`
   the objective is concave and (31.3.5) is an equilibrium (`eq_31_3_5`). The lottery outcome
   (31.4.10) is correct (`eq_31_4_10`).
4. **(31.6.13) and (31.6.14), p. 1342.** The same issue: maximised income `A′T^{1/(1−γ)}` is
   convex in `T`. The first-order condition and (31.6.12) hold at `T*` (`hc_foc_Tstar`,
   `eq_31_6_12`), and `T*` is an equilibrium iff `BT* ≤ log(k/(k − BT*))`, `k = 1/(1 − γ)`
   (`eq_31_6_13`; at `ε = 1` this reads `(1 − τ)/(1 − γ) ≤ log(1/τ)`). Counterexample:
   `ε = 1`, `γ = τ = 1/2`, `B = 2` (`(1 − γ)B ≥ 1`, `T* = 1/2`), where `BT* = 1 > log 2`
   (`eq_31_6_13_counterexample`); an instance where it holds: `ε = 1`, `γ = 1/2`, `τ = 1/8`,
   `B = 2` (`eq_31_6_13_instance`). The comparison "shorter than without rebates" holds as
   stated (`hc_shorter`), and the lottery results (31.6.15)-(31.6.16) are correct
   (`eq_31_6_15`, `hc_psi_lt`, `eq_31_6_16`).

## Imprecisions made precise

5. **(31.5.2) and (31.5.8).** The budgets integrate `n_j − n̲` over all agents (or instants),
   charging `−n̲` for each one that does not work. Effective labour must be counted for workers
   only; we use `e(n) = max{n − n̲, 0}` (`imEff`), which agrees with the book's reduced problem
   (31.5.3)-(31.5.4). Lean: `eq_31_5_3`, `eq_31_5_9`, `im_prescott`.
6. **p. 1328, "the sensitivity of career length ... is even larger" when agents retire after
   `R`.** True for the elasticity with respect to the net-of-tax rate: that of `T⁻` exceeds
   one, that of `T⁺` (`ss_sensitivity`). It is false for the absolute slope: with `B = 1`,
   `τ = 1/2`, `|dT⁻/dτ| = 1/√2 < 1 = |dT⁺/dτ|` (`ss_sensitivity_slope`).

## Numerical slips

7. **p. 1366, the RW bound "0.77".** Solving (31.11.3) for `v^RW` at `n_f = 0.385`,
   `ε_n = 0.5`, `ε_w = 0.75` gives `γ* ≈ 0.476` and an IES `≈ 0.76`; the printed `0.77`
   corresponds to the rounded `γ = 0.48` (IES `0.767`). Rounding, not an error. The root is
   numerical and is not formalised; at `γ = 1/2` the condition holds with IES `123/154 ≈ 0.80`
   (`pil_rw_half`). The `v^P` bound "2.4" is `log 2/log(4/3) ∈ (2.4, 2.5)` (`pil_rw_bound`).

## Departures

8. **§31.2, no Pontryagin principle** (proposal decision 8). The Hamiltonian (31.2.3) and the
   costate equations (31.2.4)-(31.2.5) are not formalised. Their use in the text (consumption is
   constant when `r = ρ`) is proved by Jensen's inequality in supergradient form
   (`ct_agent_bound`, strictly in `ct_constant_consumption`), and the three cases (31.2.6) by a
   Kuhn-Tucker argument on the reduced problem (`eq_31_2_6`). Utility is any function with a
   supergradient at `c̄` on the consumption set `S` (for a concave differentiable `u`,
   `ct_supergrad`; `u = log` with `S = (0, ∞)` in `eq_31_2_8`). Integrability of the plan is
   assumed. Labour paths may take values in `[0, 1]`, which contains `{0, 1}`.
9. **§31.2.2, the continuum of agents** is any probability space `(Ω, P)` (Lebesgue measure on
   `[0, 1]` is an instance), with the agent functionals assumed integrable in `j`
   (`eq_31_2_12`).
10. **§31.3.2, equilibrium.** An equilibrium career length is defined as `T̃ ∈ (0, 1)` maximising
    (31.3.8) on `[0, 1]` at the replacement rate it implies (`ssEq`); the book excludes `T̃ = 1`
    by noting that (31.3.7) would make `ρ` infinite. The Proposition is proved for `B ≥ 1`
    (`ss_proposition`).
11. **§31.4.4.** The verbal claim is formalised as: with `ρ = r > 0`, `φ > 0`, for a front-loaded
    career `[0, L]` and any longer career `[b, b + M]` with the same discounted disutility (such
    `b > 0` exists), the later career has strictly larger present value of earnings
    (`exp_backload`); with `φ = 0` they are equal (`exp_backload_flat`).
12. **§31.8.2.** The family's assignment is proved for work rules `n(z) ∈ [0, 1]` against any
    productivity distribution `G` (`bew_reservation`). Existence and uniqueness of `z*` in
    (31.8.12) are proved for a continuous, nonincreasing tail `H(z) = ∫_z^∞ z dG` with `H(0) > 0`
    (`bew_zstar_exists`, `bew_zstar_unique`). The incomplete-markets stationary equilibrium is
    not constructed (beyond the text, deferred); the comparison of wages is proved given
    existence (`bew_r_lt_rho`).
13. **§31.9, the value function.** The guess (31.9.1) is written as
    `V(a) = max_{ψ ∈ [0, 1]} [log((1 − β)a/β + wψ) − Bψ]/(1 − β)` (`ksV`) and shown equal to the
    printed three segments (`eq_31_9_1`). The state space is `a > a_lim = −βw/(1 − β)`, the
    natural borrowing limit implicit in the poor segment. The Bellman equation (31.9.4) is
    stated as "every choice gives at most `V(a)`, and some choice attains it" (`eq_31_9_4`), which
    is equivalent to `V(a) = max{W(a, 1), W(a, 0)}`. The attainment needs `β ≥ 1/2`; for
    `β < 1/2` it fails (`ks_beta_needed`), which shows the book's assumption `β > 1/2` is needed,
    not just convenient.
14. **§31.9, the sequence problem (beyond the text, proposal decision 5).** Plans have
    `n_t ∈ [0, 1]`, `c_t > 0`, the budget `a_{t+1} = a_t/β + wn_t − c_t`, and assets bounded
    below. Because log returns are unbounded, the value is stated through partial sums: every
    plan's partial sums are eventually below `V(a₀) + ε` (`ks_seq_upper`), and the policy plan's
    converge to `V(a₀)` (`ks_seq_attain`, `ks_sequence_value`). The bound is a direct
    supergradient/transversality argument with the constant shadow price `1/c*(a₀)`
    (`ks_seq_bound`); the declared dependencies `EulerTransversality` and `DeterministicDP`
    (SLP's Theorem 4.14) are not used, since their EReal/catching-up formulations would add
    hypotheses that the direct argument does not need.
15. **§31.9.3.** The existence of a stationary distribution of time-averaging agents with the
    complete-markets `K` and `L` is argued informally in the book and would need an explicit
    cyclic assignment; beyond the text, deferred. (31.9.9) is proved (`eq_31_9_9`).
16. **§31.11.2, fragility.** The IES of the blend `v^LS` at `n_f` is computed from its first
    and second derivatives (`pil_vP_shift_deriv`, `pil_blend_derivs`, `pilIES`); the base
    disutility `v₀` enters through `μ₁ ≥ 0`, `v₀′(n_f), v₀″(n_f) ≥ 0` and footnote 16's
    condition `μ₁v₀(n_f) < 1`, which holds for `v₀ = v^RW` with `γ = 1/2` at RW's numbers
    (`pil_fn16_instance`). The parameter values drawn in Figure 31.11.1 are not formalised.
