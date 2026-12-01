# Corrections and departures: Pissarides Chapter 4

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 4, Labor Turnover and On-the-Job Search, printed pp. 95–122. Lean names are relative to
`Pissarides.OnTheJobSearch`. Every book item is located in the [source map](source-map.md). The
formulas below were checked against the page images; no equation misprint was found.

## Claims that are false or not established by the text

1. **p. 117, "we do not know if `S` rises or falls"; "`G(S) − G(R)` is lower"; "the job-to-job
   quit rate ... is lower".** The book shows only that `S − R` narrows when `σ` rises, which does
   not imply that `G(S) − G(R)` falls for a general distribution `G`. In fact `S` itself strictly
   falls, for every `G`. With the job creation condition, (4.44) becomes
   `S = β + (1 − β)(R − σ/p) + βcθ − (r + λ)(σ/p)/(θq(θ))` (`cost_S_formula`); and comparing the
   job destruction conditions bounds the rise of `R − σ/p` by
   `(r + θ₂q(θ₂))Δ(R − σ/p) ≤ λΔ(σ/p)`. Together these give `S₂ < S₁` (`cost_S_falls`). Hence
   `G(S) − G(R)` falls for every `G` (`cost_G_gap`), the quit rate (4.59) falls
   (`cost_quit_falls`), and `S − R` narrows globally (`cost_gap_narrows`). The book's claims hold;
   only its argument was incomplete.

2. **p. 117, "The number of employees who search on the job, `e`, is lower at higher cost, by
   virtue of (4.57) and (4.58)".** False in general. By (4.57)–(4.58)
   `e = λ[G(S) − G(R)]θq(θ)/((λG(R) + θq(θ))(λ + θq(θ)))`, and the factor in `θq(θ)` falls with
   `θq(θ)` only when `θq(θ)² < λ²G(R)`. Counterexample (`cost_e_counterexample`): `r = 1/100`,
   `λ = 1/4`, `β = 1/2`, `c = 1/40`, `p = 1`, `z = 217/512`, `q(θ) = (13/25)/(10 + θ)` (matching
   `m = (13/25)uv/(10u + v)`, `q` strictly decreasing, `θq(θ)` increasing), and `G` with atoms
   `123/800` at `0`, `517/800` at `1/2` and `1/5` at `1` (`cost_mu`). At `σ = 0` the unique
   equilibrium is `R = 1/4`, `θ = 10`, `S = 3/4`; at `σ = 1/20` it is `R = 13/40`, `θ = 19/2`,
   `S = 2143/3040` (both with `S ≥ R`; uniqueness by `eqm_unique`). No mass of `G` lies between
   the thresholds, so `G(R)` and `G(S) − G(R)` are unchanged, and `e` rises from
   `13442/48705 ≈ 0.27599` to `117876/422951 ≈ 0.27870`. Sufficient condition for the book's claim
   (`cost_e_falls`): `e` falls if `θq(θ)² ≤ λ²G(R)` at the lower cost. Whether `e` falls for the
   uniform distribution is not settled here.

3. **p. 119, "both the number of workers who search on the job and the job-to-job quit rate
   increase. Because the rate of employment, `1 − u`, increases, the number of employed job
   seekers and the quit rate must also be higher".** For `e` this is false in general:
   `e/(1 − u) = λ[G(S) − G(R)]/(λ + θq(θ))` falls when `θq(θ)` rises and `G(S) − G(R)` does not
   change. Counterexample (`productivity_e_counterexample`): the data of item 2 at `σ = 0`;
   lowering `z` from `217/512` to `140243/357760` (equivalently raising `p`,
   `productivity_sigma_zero`) moves the equilibrium from `(R, θ, S) = (1/4, 10, 3/4)` to
   `(1/5, 11, 59/80)`; the quit rate rises from `6721/81600` to `73931/877600` but `e` falls from
   `13442/48705` to `6210204/22913039`. The quit rate rises whenever `G(S) − G(R)` does not fall
   (`productivity_quit_rises`), for example for the uniform distribution, where
   `G(S) − G(R) = S − R` (`productivity_uniform_gap`) and `S − R` widens
   (`productivity_gap_widens`). For a general `G` the rise of the quit rate is not established by
   the text, since at `σ = 0` `S = β + (1 − β)R + βcθ` can fall with `R`; no counterexample is
   constructed here.

4. **(4.29), p. 107, the wage gap "is unambiguously positive".** The book's argument from (4.32)
   gives `βpcθ/(1 − β) ≥ σ`, hence a gap `≥ 0`, with equality possible when the only searching job
   has `Jˢ(x) = 0`. Proved: the gap is nonnegative if some job with `Jˢ(x) ≥ 0` searches and
   strictly positive if some job with `Jˢ(x) > 0` searches (`search_wage_gap_pos`).

5. **p. 116, higher `σ` "implies lower `θ`".** The comparison of equilibria gives `θ₂ ≤ θ₁` in
   general (`cost_theta_R`); strictly lower `θ` needs `λ > 0` and jobs in the search range
   `(R, S)` with positive probability (`cost_theta_strict`). If no job searches, `σ` does not
   affect `θ`. `R` rises strictly in all cases.

6. **Notation, (4.51) and (4.61).** (4.51) uses `Λ` both for the option value and for its
   normalisation `Λ/(λ(1 − β)p)`; the latter is `option_Lam`. (4.61)–(4.62) write `∂S/∂θ` for the
   derivative of `S − R` at fixed `R` (the same number); it is `eq_4_62`, and (4.61) is the chain
   rule along a path `θ(σ)` (`eq_4_61`).

7. **p. 101, "If, however, the effect through tightness (and job creation) dominates, the
   influence of higher exit rate on unemployment is negative".** The exit rate does not enter the
   Beveridge curve and lowers `θ` (`turnover_theta_discount`), which raises `u`; the sentence is
   read as "adverse". It is not formalised as worded; unemployment rises whenever `R` does not fall
   (`turnover_u_mono`).

## Formalisation choices

8. **Value equations.** As in Chapter 2, the steady-state value equations (4.7)–(4.10),
   (4.20)–(4.25) are hypotheses, and the sharing rules are taken in the form
   `W(x) − U = βJ(x)/(1 − β)`. The `max(·, ·)` inside the integrals is kept. The book solves the
   resulting fixed point by guess-and-verify; here every derivation is from the hypotheses, and
   `eqm_solution_exists` shows that, for every solution of (4.47) and (4.55) with `S ≥ R`, the
   book's piecewise-linear values solve the whole system, with search exactly at `x ≤ S`. No
   contraction argument is given (beyond the text).

9. **The option value.** `Λ(R, θ, σ) = ∫ max(a(s − R), b(s − R − K), 0) dG(s)` with
   `a = 1/(r + λ + θq(θ))`, `b = 1/(r + λ)`, `K = βcθ/(1 − β) − σ/p` (`option_Lam`). Under (4.44) it
   equals `aΦ(R) + (b − a)Φ(S)` (`eq_4_51`). The envelope step is proved twice: (4.50) as a
   function of the split point is maximised at the `S` of (4.44) (`option_envelope_max`), and its
   derivative there is zero at a non-atom of `G` (`option_envelope_deriv`). The derivatives
   (4.53)–(4.54) are proved at non-atoms of `G` (`eq_4_53`, `eq_4_54`); (4.52) and (4.56) are
   proved globally (`eq_4_52`, `eq_4_56`, `option_H_le_shift`).

10. **Comparative statics.** The statics of `σ`, `p` and `z` are proved globally by comparing
    equilibria (`eqm_compare`): in `R − σ/p` the job creation condition does not involve `σ`
    (`eqm_JC_tilde`), and the system depends on `z/p` and `σ/p` only. The book's derivative
    formulas (4.61)–(4.62) are also proved (`eq_4_61`, `eq_4_62`). The hypotheses are `r > 0`,
    `λ ≥ 0`, `0 ≤ β < 1`, `c > 0`, `q` positive and strictly decreasing, and `θq(θ)` nondecreasing
    (the book's `η < 1`).

11. **Uniqueness and existence.** Uniqueness of `(R, θ)` (p. 114) is `eqm_unique`. Existence is
    proved at `σ = 0` (`eqm_exists_sigma_zero`, `eqm_existsUnique_sigma_zero`) under explicit
    boundary conditions (`q(θ) → ∞` as `θ → 0⁺`, `z/p < 1`). For `σ > 0` the book's assumption
    `S > R` restricts `θ` to `θ ≥ (1 − β)σ/(βpc)`, and the boundary behaviour there is not in the
    book (beyond the text, deferred).

12. **§4.1.** Since (4.14)–(4.15) are Chapter 2's conditions with the discount rate `r + λ₀ + d`
    (`turnover_JC_iff`, `turnover_JD_iff`), existence and uniqueness come from Chapter 2
    (`turnover_existsUnique`). The decline of `θ` with a higher effective discount rate is proved
    globally (`turnover_theta_discount`); the ambiguity of `R` is shown by two explicit equilibria
    in which `R` rises and falls (`turnover_R_ambiguous`). The integral `∫_R^1` is over `(R, ∞)`
    against a probability measure, as in Chapter 2.
