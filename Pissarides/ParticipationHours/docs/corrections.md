# Corrections and departures: Pissarides Chapter 7

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 7, Labor Force Participation and Hours of Work, printed pp. 167–180. Lean names are
relative to `Pissarides.ParticipationHours`. Every book item is located in the
[source map](source-map.md). Each item below was checked against the page images.

## Printed slips

1. **p. 173, a variable name.** "The difference between `H(1)` and `H(U/E)` consists of added
   workers": `E` is undefined; the fraction of participating secondary workers in households with
   an employed primary member is `H(U/W)`, as stated in the previous sentence and in (7.12).
   `eq_7_12` uses `H(U/W)`.

2. **p. 173, a false direction.** "the rest of the secondary workers are discouraged by higher
   unemployment, since `U/W` rises as `θ` falls." By (7.11), `U/W = θq(θ)/(r + θq(θ))`, which is
   strictly INCREASING in `θ` whenever the job-finding rate `θq(θ)` is (`workers_UW_strictMono`),
   so `U/W` falls as `θ` falls. `workers_UW_counter` refutes the printed claim (for any such `q`
   and `r > 0`, `U/W` is lower at `θ = 1` than at `θ = 2`). The book's conclusion stands: a lower
   `θ` lowers `U/W`, hence `H(U/W)`, which is the discouraged-worker effect.

## Imprecise claims

3. **p. 172, the discouraged-worker effect for all three reservation levels.** "when `θ` is
   lower, all three expressions ... `U/A`, `U/(A + W)`, and `U/(A + U)` are also lower". This needs
   nonhuman wealth `A > 0`: at `A = 0`, `U/A` is undefined and `U/(A + U) = 1` for every `θ`
   (`workers_A0`; the book itself says so on p. 173). For `A > 0` all three are strictly increasing
   in `θ`, at a fixed wage and at the equilibrium wage `βp(1 + cθ)` (`workers_lr_strictMono`,
   `workers_discouraged`, `workers_discouraged_eqmWage`).

4. **(7.14), p. 173, and (7.16), p. 174: an approximation printed as an identity.** (7.14),
   `H(1) − H(U/W) = H′(U/W)(1 − U/W)`, is introduced as "the approximation" but printed with `=`;
   (7.16) inherits it and is exact only when (7.14) is. Proved instead: (7.14) is the first-order
   expansion (`secondary_eq_7_14_firstOrder`: the remainder is `o(1 − U/W)`); its exact
   mean-value form `H(1) − H(U/W) = H′(ξ)(1 − U/W)`, `ξ ∈ (U/W, 1)`
   (`secondary_eq_7_14_mvt`); it is exact when `H` is affine on `[U/W, 1]`, e.g. a uniform
   distribution (`secondary_eq_7_14_affine`). The exact derivative (7.13) is `eq_7_13`; the exact
   form of (7.16), with `H′(ξ)` in the added-worker term, is `eq_7_16_exact`; the printed (7.16)
   is `eq_7_16`, under (7.14) as a hypothesis. Without (7.14), the sign conclusions survive
   one-sidedly when the density `H′` is monotone on `[U/W, 1]` (`secondary_sign_exact`).

5. **p. 174, when the added-worker effect dominates.** "`r` needs to be much higher than `λ` in
   (7.16) for the added-worker effect to dominate". The bracket `−λ/(λ + θq) + θq/(r + θq)` equals
   `((θq)² − λr)/((λ + θq)(r + θq))`, so under (7.14) the participation rate falls with `θ` iff
   `r > (θq)²/λ` (sharp; `secondary_bracket`, `secondary_addedWorker_dominates`). The threshold is
   `(θq)²/λ = λ((1 − u)/u)²`, which exceeds `λ` iff `u < 1/2`, and by a large factor at realistic
   unemployment rates, so the book's qualitative claim is right; the precise condition is stronger
   than "`r > λ`". Also proved: for `r = λ` the second term is the employment rate and the bracket
   is `1 − 2u`; the second term falls to the level of unemployment iff `r = (θq)²/λ`.

6. **(7.24)–(7.25), p. 177: first-order conditions only.** The book states that wages and hours
   "maximize" the Nash product and writes the first-order conditions. Proved: both conditions hold
   at any local maximum in `ℝ²` with positive surpluses (`eq_7_24_25`, via `hours_nash_foc` on the
   one-dimensional restrictions); and for fixed hours, (7.24) holds iff the wage is the global
   maximiser over wages with nonnegative surpluses (`eq_7_24_global`, from Miao's
   `dm_nash_solution`). Joint global optimality in `(w, h)` (a second-order argument) is not
   proved; the subsequent results (7.26)–(7.32) use only the first-order conditions, as the book
   does.

7. **(7.30)–(7.31), pp. 177–178: implicit nondegeneracy.** Dividing (7.25) by (7.24) needs
   `β(J − V)φ(1 − h) ≠ 0` and `w ≠ 0`; (7.31) needs `w > 0` (and `h, c, p, q(θ) > 0`,
   `r + λ > 0` for `p > w` from (7.27)). These are hypotheses of `eq_7_30` and `eq_7_31`.

8. **p. 169 and p. 170, "more people participate".** With `H` a cdf the participation rate is only
   weakly monotone (`H` may be flat). `participation_partial`, `participation_rate_mono` and
   `participation_p` prove the weak statements, and the strict ones for strictly increasing `H`.

## Formalisation choices

9. **The utility of leisure (7.17).** `φ` has derivative `dφ` everywhere, `φ > 0` on `(0, 1]`,
   `dφ > 0` on `[0, 1]` and `dφ` nonincreasing on `[0, 1]` (the book's `φ″ ≤ 0`, without assuming a
   second derivative). `hours_example_linear` shows `φ(x) = x` satisfies them. Hours are taken in
   `[0, 1)` (where `φ(1 − h) > 0`), interior optima in `(0, 1)`.

10. **Uniqueness and statics of (7.32).** In the printed form `φ′(1 − h)h/φ(1 − h) =
    1/(β(1 + cθ/h))` both sides increase in `h`; dividing by `h` gives
    `φ′(1 − h)/φ(1 − h) = 1/(β(h + cθ))` (`eq_7_32`), whose left side increases and right side
    decreases in `h`. This form gives at most one solution (`nash_eq_7_32_unique`) and the book's
    statics, hours strictly decreasing in `θ` (for `c > 0`) and in `β` (`nash_eq_7_32_statics`).
    Existence for general `φ` is not claimed by the book; for `φ(x) = x` the solution is
    `h = (1 − βcθ)/(1 + β)` (`nash_example_linear`).

11. **p. 179, the equilibrium equations "as before".** With bargained hours the job creation
    condition (7.27) and the wage (7.29) are Chapter 1's (1.24) with `z = 0` and the hourly hiring
    cost `c/h` (`nash_jobCreation`); `h` itself depends on `θ` through (7.32), so (1.24) is the same
    equation only for given hours.

12. **The secondary participation rate.** `q` is differentiable at `θ` with `θq′(θ) = −ηq(θ)`,
    and `H` differentiable at `U/W` (on `[U/W, 1]` for the exact form). `u` is Chapter 1's
    `matching_ssUnemp`; `secondary_P0` is (7.12).
