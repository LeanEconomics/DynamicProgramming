# Corrections and departures: Ljungqvist and Sargent, Chapter 29

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 29, printed pp. 1207-1268. Each item says what the book says, what is proved, and
where.

## Printed errors

1. **(29.7.9), p. 1237: "where the last inequality invokes relationship (29.7.8)".** The step is
   an equality: with `μ = NG(p̄)(1 − ξ)` the two expressions for `Π + T` are equal.
   Lean: `eq_29_7_9`.
2. **Footnote 6, p. 1232: "none materially effects our illustration"** should read "affects"
   (typo; no theorem).
3. **p. 1232: "the aggregate production function in (29.6.2) is convex".** `F` is linear on
   `[0, Z]` and `Zg(N/Z)` beyond, with slope falling from `γ` to `g′(1) < γ` at the kink: it is
   *concave*, `F(N) = min{Nγ, Zg(N/Z)}`. What is convex is the aggregate technology (the set below
   the graph of `F`). Lean: `lot_F_concave`, `lot_F_eq_min`, `lot_g_slope`.

The survey's claim that there are no substantive equation errors was re-checked. Two apparent
discrepancies were checked against the page images and are text-extraction artifacts, not errors:
the second expression for `w̃` on p. 1219 is `rU/(1 + r) + φ·φ(r + s)c/((1 − φ)q(θ))` (the factor
`φ` before the fraction was lost in the text layer; `mp_wtilde`), and (29.7.14) is
`N[p̄ + (1 − p̄)(1 + p̄)/2 − w]` (`eq_29_7_14`, `lay_N_eq`).

## Imprecisions made precise

4. **§29.7.3, p. 1248: "the present value of a worker's total compensation for any completed job
   is identical for the two specifications".** The two-tier wages have present value
   `∑ₜβᵗwₐ,ₜ − β^{k+1}φτ` over a job of `k + 1` periods: they differ from the `wₐ` wages by the
   present value of `φτ` at separation, which is exactly the worker's share of the layoff tax that
   the Nash product (29.7.23) assigns to him when the match ends (`Eₐ − Uₐ = φSₐ = −φτ`), whereas
   in Mortensen and Pissarides's scheme the firm pays the whole tax (`J₊ = −τ`, worker's share
   `0`). Counting these separation payments, worker and firm present values agree. Lean:
   `mp_pv_worker`, `mp_pv_firm`, `mp_separation_shares`, `mp_two_tier`.
5. **§29.2.2, p. 1212: uniqueness of the stationary distribution "except for the case when the
   stationary equilibrium involves no reallocation of labor".** Proved for the book's finite
   ergodic set `X` with reallocation (`x⁺(θ₁) ≤ x⁻(θ_m)`), strictly positive transition
   probabilities, and thresholds `x⁻, x⁺` nondecreasing in `θ`. The last condition is implicit in
   the book: without it `X` need not be invariant. The proof is a two-step Doeblin argument
   (`island_gamma_doeblin`, `island_stationary_unique`, `mc_twoStep_existsUnique`). For the
   exception, with `x⁻(θ_m) < x⁺(θ₁)`, two distinct stationary distributions are exhibited
   (`island_no_realloc_nonunique`).
6. **p. 1211: "it can be seen that `x⁻(θ) < x⁺(θ)`".** Proved for any solutions of (29.2.4) and
   (29.2.5) (`island_thresholds`). That the thresholds exist and are monotone in `θ` is not
   argued in the book, and is not formalised.
7. **§29.6, p. 1232: restrictions (29.6.3) "guarantee an interior solution".** The book rejects
   `N = 0` and `N = 1` (`lot_reject_N0`, `lot_reject_N1`). Existence of an interior equilibrium is
   added, by the intermediate value theorem on each branch of `F′` and at the kink
   (`lot_interior_eq`). It assumes `u′` and `g′` are continuous.
8. **§29.4, footnotes 1-2.** Formalised as stated: the constrained planners' extra multipliers are
   common to all job types and drop out of the differences (`footnote_29_1`, `eq_29_4_13`,
   `eq_29_4_14`); the γ-constrained problem consolidates to the one-type problem with cost
   `∑ᵢCᵢ(γᵢv)` (`footnote_29_2`).

## Modelling departures

9. **Island functional equation (29.2.3).** Since the continuation value is evaluated at the same
   labour force `x`, (29.2.3) is, for each `x`, a functional equation on `Fin m → ℝ` in `θ`. It is
   solved as a `β`-contraction (`island_contracting`, `eq_29_2_3`). Productivity shocks are
   indexed from `0`. Monotonicity in `θ` uses the book's persistence (a c.d.f. condition), via
   Abel summation (`island_fosd`, `island_mono_theta`).
10. **§29.2.2: `x̄(v_u)` decreasing in `v_u`, and the determination of `v_u` from `x̄(v_u) = x̂`**
    (Figure 29.2.1). This is a heuristic argument in the book (it would need continuity and
    monotonicity of the thresholds in `v_u`). Not formalised.
11. **Planner problems** (29.3.15), (29.4.10), the separate-markets planner and Exercise 29.10.
    These are formalised as the book does them: the first-order conditions are derivatives of the
    Lagrangian (`eq_29_3_17`, `eq_29_3_18`, `eq_29_4_11`, `eq_29_4_12`, `sep_u_deriv`), and
    their stationary consequences are proved. That the conditions characterise the
    infinite-horizon optimum is not proved, and the book does not claim it.
12. **Cobb–Douglas `q(θ) = Aθ^{−α}`** exceeds one for small `θ`, so it is not literally a
    probability. The equilibrium equations are studied as equations in `θ > 0`
    (`mp_cd_existsUnique`).
13. **§29.5.** Utility is differentiable with `u′ > 0` strictly decreasing on `[0, ∞)` and finite
    `u′(0)`, as the book's case conditions require. The interior optimum in case 2 uses continuity
    of `u′`. An explicit instance, `u(c) = 1 − e^{−c}`, shows that the hypotheses of case 2 are
    satisfiable (`lot_case_2_example`). The log utility of §29.7.1 is treated separately and
    compared only over choices with positive consumption (`eq_29_7_12`), since Lean's `log 0 = 0`.
14. **§29.7.1, uniform example.** Requires `p̄(τ) = 1 − (1 − βξ)τ ∈ [0, 1]`. The derivative formula
    holds wherever `2p̄ + 1 − p̄² ≠ 0`. A verification that `V`, `Ṽ` and `w(τ)` solve (29.7.1) with
    break-even at `p₀ = 1` is added (`lay_uniform_verify`).
15. **§29.7.2, island model with layoff taxes.** The productivity distribution `G` has finite
    support (a probability vector on a finite type), so the Bellman equation is a contraction in
    finite dimensions (`eq_29_7_16`). The book allows a general `G`, and its proof of (29.7.19) and
    of the monotonicity of `p̄` goes through unchanged (`eq_29_7_19`, `eq_29_7_19_strict`,
    `lay_island_pbar_anti`). The strict inequality in (29.7.19) is proved at `p₀` when the worker
    stays there under `τ`; this is the book's "it cannot be optimal to constantly move".
16. **§29.7.2, (29.7.20)-(29.7.21).** The modified functional equation has a unique solution, and
    it is nonincreasing in the mobility cost (`eq_29_7_20`, `island_antitone_tau`). The claims
    that `τ` shifts `x̄(v_u)` down and lowers `v_u` are attributed to Lucas and Prescott and are not
    formalised (see item 10).
17. **§29.8, Kiyotaki–Wright.** The acceptance probability `Π` is written `Pa` in the code, since
    `Π` is a reserved token. The sign of `V_m − V_c`, the best-response correspondence and the three
    equilibria are proved for every solution of (29.8.2)-(29.8.3) (`kw_sign`, `kw_br`,
    `kw_three_equilibria`). The explicit solution with `π = Π` is (29.8.4)-(29.8.5)
    (`eq_29_8_4_5`).

## Exercises

18. **Exercise 29.1.** (c) is proved generally: at every `(θ, x)` with `x ≥ x⁺(θ)` the value is
    `βv_u` (`exercise_29_1_c`). (d) takes the values from (c) and from case i on p. 1210 as
    hypotheses (`exercise_29_1_d_eq2`). The existence of `x₂` uses the Inada condition (29.2.1)
    (`exercise_29_1_d_exists`). (e) evaluates the planner's present value for the policy that
    makes the distribution stationary from period 1 on, which part (b) shows happens
    (`exercise_29_1_e`).
19. **Exercise 29.2.** (b) The reservation wage is shown to be *nonincreasing* in `μ`, through the
    discount factor `β(1 − μ)` (`exercise_29_2_b`). (d) The outside value `Q` of drawing is taken
    as given, and its own fixed-point equation is not solved (`exercise_29_2_d`).
20. **Exercise 29.3.** `Q_B ≥ Q_R` holds for a monotone continuation value
    (`exercise_29_3_b_Q`). The reservation wages are compared given `Q_R < Q_B`
    (`exercise_29_3_b`).
21. **Exercise 29.4(a).** The result holds for every `φ`; the standard `φ = α` is not needed
    (`exercise_29_4_a`, `exercise_29_4_c`).
22. **Exercise 29.6(a).** The offer distribution is finite and the employment values are given.
    The value of unemployment is the unique fixed point and is strictly increasing in benefits
    (`exercise_29_6_a_exists`, `exercise_29_6_a_mono`). The joint fixed point of the full model in
    `(w, b, h)` is not formalised.
23. **Exercise 29.8(d).** "The economy jumps": the tightness condition contains no state variable,
    so `θ` moves to the new value at once (`exercise_29_8_d`). Uniqueness of the equilibrium path
    among all dynamic paths is not formalised.
24. **Exercise 29.9.** Home production on the job is taken to be `z(1 − x)` (`exercise_29_9_a`).
25. **Exercise 29.11.** `w*(2) > w*(1)` needs offers below `βEw` to have positive probability.
    This follows from the stated support `[a, b]`, since `a < βEw` (`exercise_29_11_b`).
