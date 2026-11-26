# Corrections and departures: Ljungqvist and Sargent, Chapter 11

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 11 (Fiscal Policies in a Growth Model), pp. 391–449 (chapter text). Lean names are
relative to `LS.FiscalPoliciesGrowth`. Every book item is located in the
[source map](source-map.md). This file covers the chapter text (pass 1); the exercises are
pending.

## Printed errors

1. **(11.10.16), p. 424: the closed form for `λ₂(γ)` is misprinted.** The book prints
   `λ₂ = γ / [a₁γ⁻¹ + a₂ + a₃(γ⁻¹ + a₄γ⁻² + a₅)^{1/2}]` with `a₁ = .975`, `a₂ = .0329`,
   `a₃ = .0642`, `a₄ = .00063`, `a₅ = .0011` (page image checked). With these numbers the
   printed formula exceeds 1 at `γ = 2` (`eq_11_10_16_printed_false`), whereas the stable root lies
   in `(0, 1)` for every `γ > 0` (`lam2_lt_one`), as Figure 11.10.1 shows; the printed formula also
   diverges as `γ → ∞`. The linearised Euler equation without taxes has `λ₁λ₂ = 1/β` and
   `λ₁ + λ₂ = 1 + 1/β + K/γ` with `K = −βc̄f''(k̄)` (`lin_lambda_prod_planner`, `lin_crra_sum`).
   Its smaller root is
   `λ₂ = γ / [a₁γ + a₂ + (a₃γ + a₄γ² + a₅)^{1/2}]` with `a₁ = (1 + β)/2`, `a₂ = βK/2`,
   `a₃ = βK(1 + β)/2`, `a₄ = (1 − β)²/4`, `a₅ = β²K²/4` (`lam2`, `lam2_root`, `eq_11_10_16`).
   At `β = .95` these give `a₁ = .975` and `a₄ = .000625 ≈ .00063`, and the printed `a₂, a₃, a₅`
   are consistent with `βK ≈ .0658`, so the printed coefficients belong to the corrected form;
   only the placement of `γ` and of `a₃` is wrong. The claims of p. 425 hold for the corrected
   form: `λ₂` increases in `γ` (`lam2_strictMonoOn`), tends to 0 as `γ → 0`
   (`lam2_tendsto_zero`) and to 1 as `γ → ∞` (`lam2_tendsto_one`).

2. **(11.13.10)–(11.13.11), p. 439: the consumption-tax factor is inverted.** From (11.13.9),
   `q_t/βᵗ = u'(c_t)/(1 + τ_{ct})`, and the no-arbitrage conditions, the national Euler equations
   carry the factor `(1 + τ_{ct})/(1 + τ_{c,t+1})`, as in (11.6.3) and (11.6.8e)
   (`eq_11_13_10`, `eq_11_13_11`); the book prints `(1 + τ_{c,t+1})/(1 + τ_{ct})`. The printed
   equation contradicts the correct one whenever `τ_c` changes between `t` and `t + 1`
   (`eq_11_13_10_printed_false`). The redundancy claim holds for the corrected pair
   (`tc_euler_redundant`).

3. **(11.10.14)–(11.10.15), p. 424: the shift matrices are one dimension too small.** With the
   printed `T × T` matrix and `x̄₀ = [0 ⋯ 0 1]'`, the first coordinate of `x̄_t` becomes 1 at
   `t = T − 1`, so `z_t = G_z x̄_t` jumps one period early (`eq_11_10_14_printed_off_by_one`;
   general form `hall_jump_path`, `eq_11_10_14`). A `(T + 1) × (T + 1)` matrix gives the jump of
   (11.10.9) at `t = T` (`eq_11_10_14_corrected`). Likewise the `T × T` pulse matrix (11.10.15)
   pulses at `T − 1`; on `ℝ^{n+1}` it pulses at `t = n` (`hall_pulse_path`, `eq_11_10_15`). The
   text's "jumps … at `T = 0`" is a typo for "at `t = T`".

4. **§11.10.2, p. 422: "If both `λᵢ`'s exceed `1/√β`, there exists no equilibrium allocation for
   which `∑βᵗk_t² < ∞`" is false as stated.** With `b = 0` and `k₀ = 0` the zero path is such an
   allocation (`la_both_large_printed_false`). What is true: when both roots exceed `β^{−1/2}`
   there is at most one solution in `ℓ²(β)`, whatever `k₀` (`la_both_large_unique`), so for all
   but at most one initial capital stock there is none; with `b = 0` there is none for any
   `k₀ ≠ 0` (`la_both_large_none`).

5. **p. 442 (§11.13.5.1):** "Figure 11.13.2 presents the transitional dynamics" for opening trade
   should be Figure 11.13.1 (11.13.2 is the foreseen-`g` experiment). Not formalised.

6. **Minor slips (not formalised).** §11.10.1, p. 421: "almost implies our earlier assumption that
   `λ₁λ₂ = 1`" — the earlier assumption was `|λ₁| > 1 > |λ₂|`. p. 436: "build up of capital in the
   periods before `t = 0`" should be `t = 10`. (11.12.5) has an unbalanced bracket. §11.13.4 lists
   (11.13.18) twice. (11.13.19) writes `B_{k0}` for `B^f_0`. p. 426: "`N_t` is total employment"
   while (11.11.1) uses `n_t`. p. 421, footnote 24: the solution remains valid for divergent `z`
   with `∑βᵗz_{jt}² < ∞` — proved as `la_p421_claim`.

## Departures and added precision

7. **Term structure (§11.3).** The book writes `m_{t,t+1} = 1/(1 + r_{t,t+1}) ≈ exp(−r_{t,t+1})`
   and then manipulates the exponentials as identities. We define `r_{t,t+1} = log(q_t/q_{t+1})`
   (continuously compounded), for which (11.3.2)–(11.3.3) are exact (`eq_11_3_2`, `eq_11_3_3`);
   the relation to the net rate is `exp(−r) ≤ 1/(1 + r)` with equality only at `r = 0`
   (`eq_11_3_1_approx`, `eq_11_3_1_approx_strict`).

8. **No-Ponzi condition (§11.4).** `q_T B_T → 0` always holds (`gd_no_ponzi`); the book's
   `q_T B_{T+1} → 0` is proved under bounded gross rates `q_T/q_{T+1}` (`gd_no_ponzi_shift`).

9. **The household (§11.5).** The no-arbitrage theorem (11.5.2) is proved in the form "if the
   capital part of wealth (11.5.1) is bounded above over all finitely supported capital plans,
   every arbitrage coefficient vanishes" (`eq_11_5_2`). The first-order condition (11.5.5a) is
   proved for the consumption problem that remains once (11.5.2) holds (`HHOptimal`), by a
   two-date perturbation along the budget line, for an optimum interior to the consumption set
   (`eq_11_5_5a`); its sufficiency uses concavity (`hh_foc_sufficient`, instance
   `hh_log_instance`). (11.5.5b) is proved in the interior and at the corner `n_t = 1`
   (`eq_11_5_5b_interior`, `eq_11_5_5b_corner`, `eq_11_5_5b`); the corner `n_t = 0`, on which the
   book is silent, is not covered. The competitive-equilibrium definition of p. 399 is not
   assembled into a single Lean structure: its components (budget feasibility, household and
   firm optimality conditions, feasibility) are proved separately and combined in (11.6.2)
   (`eq_11_6_2`, `eq_11_6_3_converse`).

10. **(11.6.9), p. 407** is stated for `γ ≥ 1`; it holds for every `γ > 0` (`eq_11_6_9`).

11. **Doctrine 1 (§11.8).** "The equilibrium allocation is identical with one that solves a
    planning problem" is proved as: the equilibrium Euler equation without distorting taxes is
    the planner's Euler equation (`doctrine_1_euler`), and an Euler path satisfying the
    transversality condition is optimal for the planner, by concavity, among paths with summable
    utility (`doctrine_1_planner_bound`, `doctrine_1_planner_optimal`). The claim on p. 405 that the
    planner's capital stock converges to the golden-rule level when `g_t` converges is not
    formalised (only the steady state, `eq_golden_rule`).

12. **Linear approximation (§11.10), beyond the text (proposal decision 5).** Real roots are
    assumed. Uniqueness of the `ℓ²(β)` solution by forward inversion needs only `βλ₁² > 1`
    (`la_unique`); existence in `ℓ²(β)` needs in addition `βλ₂² < 1` (`la_solution_wl2`), so
    with split roots the solution (11.10.8) is the unique one (`la_split_exists_unique`). The
    "continuum" of §11.10.2 is proved as: every `k₁` starts a solution in `ℓ²(β)`
    (`la_both_small`). Existence of equilibrium with distorting taxes for the nonlinear model is
    beyond the text and deferred.

13. **Hall's formulas (§11.10.3).** Stated for one component of `z` with scalar coefficients
    (`hall_k_before`, `hall_k_after`); the vector case is the sum over components. The
    state-space formulas (11.10.13) assume convergence of the vector forward series and
    invertibility of `I − λ₁⁻¹A_x` (`eq_11_10_13a`, `eq_11_10_13b`, `eq_11_10_13c`).

14. **p. 425: "As γ increases, λ₂ increases, more rapidly at first, more slowly later."**
    Monotonicity and the limits are proved; the concavity suggested by "more rapidly at first,
    more slowly later" is not formalised.

## Exercises

15. **Exercise 11.8, p. 460.** The feasibility constraint is printed `c_t + k_t + 1 = f(k_t) +
    (1 − δ)k_t`; it is `c_t + k_{t+1} = f(k_t) + (1 − δ)k_t`. The word "where" that follows is not
    followed by any specification of `u` and `f`; the analytic parts are proved for general
    concave `u`, `f` (and CRRA where the Euler equation is used): `exercise_11_8_d`,
    `exercise_11_7_b_cons`, `exercise_11_8_e_optimal`, `exercise_11_8_g_kbar`,
    `exercise_11_8_g_beats_shutdown`. Part e also writes the sale as `A_{−1} = k⁰` and then the
    budget with `A₀ = k₀`; the proofs use `A₀` as initial assets.

16. **Exercise 11.8g(ii) hint, p. 461.** The hint compares `zε^α` with the forgone interest
    `ρε`; the per-period cost of `ε` units of capital also includes depreciation, `(ρ + δ)ε`.
    The conclusion holds for every positive cost rate `a`: `aε < zε^α` for all small `ε > 0`
    (`exercise_11_8_g_hint`). The claim "it is optimal not to shut down" is proved as: keeping
    `k̄` (where `f'(k̄) = ρ + δ`) strictly beats selling everything (`exercise_11_8_g_beats_shutdown`).

17. **Exercise 11.10, p. 462.** `R̄_{t+1}` is printed with `f'(k_{t+1} − δ)`; it is
    `f'(k_{t+1}) − δ`, as in (11.6.8e). With continuously compounded rates the flat steady-state
    yield is exactly `log(1 + ρ)` (`exercise_11_10_a`).

18. **Exercise 11.18, p. 469.** "`lim_{c↓0} u'(c) = 0`" is false for the stated
    `u(x) = x^{1−γ}/(1 − γ)` (or `log x`): `u'(x) = x^{−γ} → +∞` as `x ↓ 0`
    (`exercise_11_18_inada`; counterexample `exercise_11_18_printed_false`).

19. **Exercise 11.1f, p. 451 ("Which policy is better?").** Proved as: the allocation of
    policy d is the constant path, which is optimal among all feasible paths
    (`exercise_11_1_f`), so it is at least as good as e; under policy e the constant path is
    not an equilibrium (`exercise_11_1_e_transition`). Strict preference would need uniqueness
    of the optimum and is not formalised.

20. **Exercises 11.3e, 11.4d, 11.7d, 11.17 (anticipation effects).** "Does the change have
    effects that precede it?" is proved in the form: the old steady state violates the Euler
    equation at the date before the change (`exercise_11_3_e` after the switch;
    `exercise_11_4_d_distorts`, `exercise_11_7_d_anticipation`, `exercise_11_17_anticipated` the
    date before), so the equilibrium path must leave it. The shapes of the transition paths are
    numerical and not formalised.

21. **Exercise 11.14d, pp. 465–466 ("What outcomes, if any, are identical?").** Only the steady
    state `k̄` and `R̄ = 1 + ρ` are identical, with steady-state consumption lower by `ḡ`
    (`exercise_11_14_d_steady`). The transition paths from `k̄/2` are not: a common capital
    path would force constant consumption under CRRA (`exercise_11_14_d_paths_differ`), while
    consumption rises strictly below the steady state (`exercise_11_6_b_cons`).

22. **Exercise 11.6, Part II, p. 458 ("Is welfare higher open or closed?").** Proved as: with
    `R = β⁻¹` the open-economy plan (`k = k̄` from `t = 0`, constant consumption
    `f(k̄) − δk̄ − ρ(k̄ − k⁰)`) gives at least the welfare of every closed-economy plan
    (`exercise_11_6_welfare`), using concavity and the present-value bound; optimality of the
    open plan among all open-economy plans is not separately formalised.

23. **Exercise 11.13 (linear utility).** The optimal path is the most-rapid-approach path
    `m_{t+1} = min(f(m_t) + (1 − δ)m_t, k̄)` (`exMrap`, `exercise_11_13_optimal`), proved under
    the extra hypothesis `f(k̄) ≥ δk̄` (so that `k̄` is sustainable). For `k₀ > k̄` the book's
    "jump to `k̄`" happens at `t = 1`, with `c₀ = f(k₀) + (1 − δ)k₀ − k̄` (`exercise_11_13_b`).
