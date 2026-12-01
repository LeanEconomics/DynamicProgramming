# Corrections and departures: Pissarides Chapter 9

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 9, The Role of Policy, printed pp. 205–234. Lean names are relative to
`Pissarides.Policy`. Every book item is located in the [source map](source-map.md). The formulas
were checked against the page images (the text layer prints `t` for both `t` and `τ` and `r` for
both `r` and `ρ`). (9.14)–(9.17), (9.23), (9.24), (9.28)–(9.33), (9.37), (9.39), (9.41)–(9.46),
(9.48)–(9.56), (9.59)–(9.62) and (9.64) are re-derived in Lean as printed.

## Misprints

1. **p. 206: "it has to pay a tax `pT`".** The firing tax is `pF` everywhere else (pp. 207–232),
   and `T` is the tax function (9.1). The formalisation uses `pF` throughout (`instruments_T`,
   `destruction_JD`, `destruction_JC`).

2. **p. 228, (9.57): the factor `p` is missing on the `β`-term.** From (9.24) with
   `b = ρ(1 − t)(p + τ)` the wage is
   `w(x) = (1 − β)((z + b)/(1 − t) − τ) + β(x + cθ + rF)p + βa` (`eq_9_57`). The printed form,
   with `β(x + cθ + rF)`, equals it iff `p = 1` or `x + cθ + rF = 0` (`eq_9_57_printed`).

3. **p. 228, (9.58): the same missing `p`.** Under the compensation rule (9.54) with `F = a = 0`
   the gross wage is `w(x) = (1 − β)z + β(x + cθ)p` (`eq_9_58`). This is the policy-free wage
   (9.20) = (2.10), as the sentence after (9.58) says. The printed `(1 − β)z + β(x + cθ)` equals
   (9.20) iff `p = 1` or `x + cθ = 0` (`eq_9_58_printed`). Instance: `β = 1/2`, `p = 2`, `x = 1`,
   `c = θ = 1`, `z = 0` gives `1 ≠ 2` (second conjunct of `eq_9_58_printed`).

4. **p. 232, (9.65): `−dR/(r + λ) − F + H = 0`.** This mixes the change `dR` with the levels `F`
   and `H`. The exact statement compares two points on the job creation condition (9.33) at the
   same `θ`. From the policy-free economy it reads `−(R₁ − R₀)/(r + λ) − F + H = 0` exactly, not
   only to first order (`eq_9_65`). From any start `(F₀, H₀)` it reads
   `−ΔR/(r + λ) − ΔF + ΔH = 0` (`design_9_65_general`). The printed form is the general one only
   when the start has `F₀ = H₀`. From `F₀ = 1`, `H₀ = 0` with no change, the printed expression
   is `−1 ≠ 0` (`design_9_65_printed`).

5. **p. 220: "the usual concavity properties listed in (5.9)".** The search cost must be
   convex (`σ_ss > 0`), and the next lines assume `h″(s) ≥ 0`. The Lean statements use
   `h′ > 0` with `h′` nondecreasing (`intensity_sh_strictMono`, `intensity_unique`,
   `intensity_t`, `intensity_beveridge_t`). (Medium confidence that this is a slip, not a
   loose phrase.)

6. **p. 209: "McCleod and Malcomson 1993".** The author is MacLeod (spelled correctly on
   p. 203). Bibliographic only.

## False or imprecise claims

7. **p. 218: firing taxes always lower job creation.** The book says "differentiation of (9.30)
   and (9.33) with respect to `F` easily establishes that job creation falls as well". The
   derivative is proportional to `−(1 − β)λG(R)/(r + λG(R))`, so it is strictly negative only
   when `λG(R) > 0`. Globally (`statics_F`): a higher `F` (all else equal) lowers `R` strictly and
   never raises `θ`. It lowers `θ` strictly when `λG(R₂) > 0` at the new equilibrium. When `G`
   has no mass below `R` (all shocks at `x = 1`, the Chapter 1 job), `θ` is unchanged
   (`statics_F_dirac`). Instance: the point mass at `1`, `r = λ = 1`, `β = 1/2`,
   `c = p = 1`, `z = 5/8`, `q(θ) = 1/θ`. Then `(R, θ) = (1/2, 1/8)` solves the system at `F = 0`
   and `(1/4, 1/8)` solves it at `F = 1/8`.

8. **p. 228: positive revenue "for any value of unemployment compensation `b`".** Under the
   compensation rule (9.54) the revenue is (9.56), `T = t(wᵉ − z)(1 − u) − b`. Compensation
   leaves `u` and the gross wages (hence `wᵉ`) unchanged (`compensation_invariant`, `eq_9_58`),
   and `t < 1` (p. 205). So with `wᵉ > z`, `u < 1` and `b ≥ 0`, some `t ∈ [0, 1)` gives `T > 0`
   iff `b < (wᵉ − z)(1 − u)` (`compensation_revenue`). Counterexample: `wᵉ = 2`, `z = 1`,
   `u = 1/2`, `b = 1`; then every `t < 1` gives `T = t/2 − 1 < 0`
   (`compensation_revenue_counterexample`).

9. **pp. 210–211, (9.14)–(9.15): two different benefits.** (9.2) defines one benefit
   `b = ρ[w − T(w)]`. The printed (9.14) uses `b = ρ[w₀ − T(w₀)]` in the outside bargain, and
   (9.15) uses `b = ρ[w − T(w)]` in the inside bargain. Hence the common factor
   `1/(1 − ρ(1 − β))`. `eq_9_14` and `eq_9_15` prove the printed formulas under these
   hypotheses, and (9.17) is derived from the printed (9.14) (`eq_9_17`). With one return to
   search `rU` common to both bargains, whatever the benefit, the two-tier gap is
   `w₀ − w = β(r + λ)(H − F)p` (`wages_common_benefit`). The printed pair gives
   `β(r + λ)(H − F)p/(1 − ρ(1 − β))` (`wages_two_tier`). The sign, and so the book's claim
   `w₀ < w` iff `F > H`, is the same either way.

10. **Signs that need a hypothesis.** The book gives the effects of the replacement rate and of
    the marginal tax rate without conditions. They need, respectively, positive benefits and
    untaxed leisure `z > 0`:
    - The replacement rate raises wages (`wages_rho`) and lowers `θ` in (9.17)
      (`jobcreation_rho`) when the net wage `w + τ` is positive, i.e. when the benefit (9.2) is
      positive.
    - It raises `R` (via `statics_k_mono`, `statics_JD_shift`) and `α_r` (`acceptance_x_mono`)
      when `p + τ > 0`, i.e. when the benefit (9.22) is positive (`eq_9_22`).
    - The marginal tax rate acts only through untaxed leisure, so its effects (`wages_t`,
      `jobcreation_t`, `statics_k_mono`, `acceptance_x_mono`) need `z > 0`. With `z = 0` it has
      no effect, as p. 226 notes.

11. **Ambiguous unemployment effects (pp. 218–219).** For `H` or `F` alone the book says the
    effect on unemployment is ambiguous. In Lean this appears at the level of the Beveridge
    formula (9.34). When the destruction flow `λG(R)` and the job-finding rate `θq(θ)` both rise
    (or both fall), `u` can move either way (`statics_u_ambiguous`). This is not shown for
    equilibria of the full system.

## Formalisation choices

12. **Return to search.** (9.6) is used with the value of a new match, `θq(θ)(W₀ − U)`, together
    with the outside sharing rule and free entry. This gives
    `rU = z + b + β(1 − t)pcθ/(1 − β)` (`wages_rU`, `eq_9_42`). It is what the printed
    (9.14), (9.15), (9.23), (9.24) and (9.42) require.

13. **Worker's value with shocks.** The book does not print the worker's asset equation in §9.4.
    `eq_9_23` and `eq_9_24` use the natural generalisation of (2.5) and (9.7),
    `rW(x) = w(x) − T(w(x)) + λ∫_R W dG + λG(R)U − λW(x)`, with the Nash rule (9.13) at every
    productivity. `G` is a probability measure on `ℝ` and `G(R) = μ(−∞, R]`, as in Chapters 2
    and 6.

14. **Comparative statics.** Figures 9.1–9.3 and the book's differentiation are replaced by
    global comparisons of two equilibria (`statics_JD_shift`, `statics_JC_shift`, `statics_F`,
    `jobcreation_theta_lt`, `jobcreation_rho`, `jobcreation_t`, `acceptance_statics`). The JD
    side uses the integrated Leibniz bound `statics_D_gap`. Each instrument enters through the
    policy term `k` (`destruction_k`), the net hiring subsidy `H − F`, or the policy ratio `x`
    of §9.6 (`acceptance_x`).

15. **Stochastic matchings.** The conditional mean `α^e` of (9.46) is Chapter 6's
    `distribution_condMean`. Equilibria are characterised through Chapter 6's integral form
    `H(θ) = (1 − β)∫(α − RP(θ))⁺dG − (r + λ)c/q(θ)` (`eq_9_46`, `acceptance_statics`).

16. **Omitted demonstration, pp. 211–212.** The claim "the marginal tax rate in the case where
    the imputed value of leisure is proportional to productivity is absorbed entirely by
    workers" is formalised under one reading: `τ = 0` and `z = ζ(1 − t)p` (leisure proportional
    to net productivity). Then neither the gross wage (9.15) nor the job creation condition
    (9.17) depends on `t` (`wages_proportional_leisure`, `jobcreation_proportional_leisure`).
    The book does not specify the model.

17. **§9.9 design.** `design_neutral` takes the solution `R₁` of the policy job destruction
    condition at the policy-free tightness as a hypothesis (it exists by continuity of
    `R + (λ/(r + λ))Φ(R)`). The welfare claim at the end of §9.9 is not formalised.
