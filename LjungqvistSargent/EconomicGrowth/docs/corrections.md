# Corrections and departures: Ljungqvist and Sargent, Chapter 15

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 15, Economic Growth, printed pp. 631–659. Lean names are relative to
`LS.EconomicGrowth`. Every book item is located in the [source map](source-map.md).

No printed equation of the chapter is wrong. (15.2.3)–(15.2.10), (15.3.1)–(15.3.2),
(15.4.1)–(15.4.3), (15.5.3)–(15.5.9), (15.6.6)–(15.6.16) and (15.7.2)–(15.7.13) are proved as
printed. One claim is false and is refuted in Lean; the rest are imprecisions.

## A false claim

1. **p. 652, Romer (1990): "the laissez-faire outcome continues to produce a smaller quantity of
   each input".** Not true in general. The planner puts more labour into research than the
   market does, so final-goods labour `φ_sL` is smaller than `φ_mL`. That lowers the marginal
   product of each input and can more than offset the monopoly distortion. At `α = 1/2`,
   `β = 9/10`, `η = L = 1`, `σ = 1`:
   - the laissez-faire rate is `R_m = 11/29`, which solves (15.7.13) in `(0, αηL)`;
   - `φ_m = 22/29`, and `Z_m = (α²/(1 + R_m))^{1/(1−α)}φ_mL = 319/12800`;
   - the planner's balanced path has `γ_s = 9/5`, `φ_s = 1/5` and `Z_s = 1/80 = 160/12800`, so
     `Z_s < Z_m`.

   Theorems: `rm90_inputs_printed_false` (the arithmetic) and `rm90_inputs_printed_false_optimal`
   (the planner's path is optimal). The planner's problem and its optimal balanced path
   (`rm90_planner_optimal`) are beyond the text, since the book asserts the comparison without
   deriving it. The other half of the claim is true: laissez-faire growth is below the optimum
   (`rm90_growth_below_optimum`). In Romer (1987) the input comparison is also true,
   `Z_m < Z_s` (`eq_15_6_16`).

## Imprecise claims

2. **"Positive growth as long as … ≥ 1"** appears in four places: p. 637 (`β[f′(1) + 1 − δ] ≥ 1`),
   p. 642 (`β(1 + A) ≥ 1`), p. 645 (`1 + R_m ≥ β⁻¹`) and p. 650 (15.7.8a). In each case the
   inequality `≥` gives only *nonnegative* growth; positive growth needs `>`. Theorems:
   `spill_growth_pos_iff`, `ul_growth_pos_iff`, `eq_15_6_11` and `eq_15_7_8a` prove both
   equivalences (`> 1` iff positive growth, `≥ 1` iff nonnegative growth).
   `spill_printed_growth_false` gives the equality case with zero growth: Cobb–Douglas with
   `α = 1/2`, `δ = 0`, `β = 2/3`.
3. **p. 642: "[β(1 + A)]^{1/σ} < 1 + A also ensures" finite utility.** The two conditions are in
   fact *equivalent* (`ul_feasible_iff_finite`).
4. **p. 650: unique φ.** The book says the left side of (15.7.7) is strictly below the right side
   at `φ = 1`. That holds only if `δ > 0` or (15.7.8a) is strict: at `δ = 0` and
   `β(1 + A) = 1` both sides equal `1`. `rebelo_unique_phi` assumes `0 < δ ≤ 1`.
5. **p. 641–642: the Uzawa–Lucas balanced path.** It needs `1 + µ ≥ 1` (that is,
   `β(1 + A) ≥ 1`); otherwise (15.5.8) forces `φ > 1`. It also needs the initial ratio `K₀/X₀`
   to equal its balanced-path value, since the two-sector model has transition dynamics.
   `ul_bgp_optimal` states both hypotheses.
6. **Exercise 15.6(c), p. 659.** The book prints `v_t = τ_t(r_tk_t + w_t, n_t)`. The comma is a
   typo; the intended expression is `τ_t(r_tk_t + w_tn_t)` (`exercise_15_6_c`).

## Departures in the formalisation

7. **Positive consumption.** In Lean, `ln 0 = 0` and `0^{1−σ} = 0`, junk values rather than
   `−∞`. So every feasible set requires strictly positive consumption (`akG`, `ulG`, `rmG`,
   `rebeloG`, and the sets in `exog_bgp_optimal` and `repro_bgp_optimal`), and positive states
   where the technology is only defined there. For `σ ≥ 1` this costs nothing.
8. **Optimality is catching-up optimality**
   (`DPExtensions.EulerTransversality.CatchingUp`): no feasible path is eventually ahead by more
   than any `ε > 0`. This makes sense whether or not the utility sums converge. Where both sums
   converge it gives the largest value (`euler_tvc_sufficient`). The book claims Pareto
   optimality without proof. Here it is proved for:
   - the exogenous-growth path (`exog_bgp_optimal`);
   - the AK paths (`basics_ak_optimal`, `eq_15_4_3`);
   - the one-sector and two-sector paths (`repro_bgp_optimal`, `ul_bgp_optimal`);
   - the Romer (1987) planner (`rm_planner_optimal`);
   - Rebelo's model (`rebelo_bgp_optimal`);
   - the Romer (1990) planner (`rm90_planner_optimal`).

   It is also proved for the spillover agent's problem (`spill_equilibrium`). The time-varying
   problems use a time-varying form of the Euler–transversality theorem (`basics_tv_sufficient`).
9. **Romer (1987) planner: symmetric allocations.** The planner is optimised over symmetric
   allocations `Z_t(i) = Z_t`, in the variables `(A_t, M_t = A_tZ_t)`, where the technology
   `L^{1−α}A^{1−α}M^α` is jointly concave. This is the book's own first step, which
   `eq_15_6_12` justifies pointwise. The general reduction from asymmetric allocations (Jensen's
   inequality on `[0, A_t]`) is not formalised.
10. **Footnote 5, `f(0) = 0`.** This is proved as the limit `f(K̂) → 0` as `K̂ → 0⁺` (`fn_5`),
    using the Barro–Sala-i-Martin argument from the Inada condition on `F₂`. The value `f(0)` is
    then fixed by continuity.
11. **Technology hypotheses.** The book's assumptions on `F` are collected in the structure `Tech`
    (marginal product continuous, positive and strictly decreasing, concavity, and the Inada
    conditions on `F₁` and `F₂`). The Cobb–Douglas instance is `cdTech`, which shows the
    hypotheses are consistent. The book's strict concavity `F₁₁ < 0` is replaced by strict
    monotonicity of `f′`, so no second derivatives are needed. Footnote 5's derivative
    `−(1 + K̂)f″(K̂) > 0` becomes strict monotonicity (`repro_lhs_strictMono`).
12. **Exercise 15.3(c), cycles.** With strictly concave utility, no period-two path satisfies the
    Euler equations unless it is a steady state (`exercise_15_3_c_no_cycle`). With linear utility,
    which is concave but not strictly concave, every split `k^o + k^e = K*` of the steady-state
    total gives an optimal period-two cycle (`exercise_15_3_c_cycle`, instance
    `exercise_15_3_c_example`).
13. **Exercise 15.6(a)–(b), dynamics.** Global convergence for every `k₀ > 0` and the transition
    path after the tax cut concern the dynamics of an equilibrium with distorting taxes. These
    are beyond the text and deferred, under the programme's item "existence of equilibrium with
    distorting taxes". The Euler equation, the unique steady state and the comparison of steady
    states are proved (`exercise_15_6_a`, `exercise_15_6_b`).
