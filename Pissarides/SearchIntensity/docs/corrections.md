# Corrections and departures: Pissarides Chapter 5

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 5, Search Intensity and Job Advertising, printed pp. 123–144. Lean names are relative to
`Pissarides.SearchIntensity`. Every book item is located in the [source map](source-map.md). The
formulas were checked against the page images.

## Claims that are false or not established by the text

1. **p. 140, "the effect on job vacancies is generally ambiguous".** The claim is false under the
   book's own specification. With the time cost `σ(s, z) = zh(s)` (5.31), hours `h(s) < 1` (the
   normalisation on p. 137 that leaves leisure `1 − h(s) ≥ 0`) and `h` strictly convex, a rise in
   `p/z` raises `θ/s` as well as `θ`. Write `G = (z/p)h′(s)`, which is proportional to `θ/s` by
   (5.32), and `T(s) = (1 − h(s))/h′(s) + s`. Job creation then reads
   `(1 − β)(1 − G·T(s)) = (r + λ)c/q`, and `T` is strictly decreasing when `h < 1`. If `G` did not
   rise, `q = m(s/θ, a)` would not fall, but the left side would strictly fall, which is a
   contradiction. So `q` falls and `θ` rises, and
   `v = θu = λθ/(λ + θq)` strictly rises (`unemp_v_rises`; an instance with exact parameters is
   `share_v_rises_instance`). Only `h(s) < 1` at the new equilibrium is needed. Vacancies can fall only if
   `h(s) > 1` is allowed. Exact example (`share_v_counter`): `m = √X√Y`, `h(s) = s²/2`,
   `β = 1/2`, `z = 1`, `c = 57/7`, `a = 1`, `r = 3/76`, `λ = 1/38`. At `p = 57/14` the equilibrium
   is `(s, θ) = (2, 392/3249)`, with `h(2) = 2 > 1`; at `p = 114` it is `(14, 686/3249)`, and `v`
   falls.

2. **p. 140, "Although the overall effect [of higher `p` on wages] is of indeterminate sign, it
   is likely to be strongly positive."** Under (5.31)–(5.32) the effect is unambiguously
   positive. By (5.32), `βpcθ = (1 − β)zsh′(s)`, so the wage (5.23) is
   `w = βp + (1 − β)z(1 − h(s) + sh′(s))`. The term `1 − h + sh′` is nondecreasing in `s` for
   convex `h`, and `s` rises with `p`, so `w` strictly rises (`unemp_wage_rises`).

3. **p. 138, "equilibrium search intensity rises in ... the share of wages in the wage bargain,
   `β`".** This holds only at a given `θ` (`unemp_beta_given_theta`). In equilibrium it is false.
   Take Cobb–Douglas matching with `η = 1/2` (`m = μ√X√Y`) and `h(s) = s²/2`. Then (5.28) and
   (5.32) reduce to `(p − z − zs²/2)√(β(1 − β))μ√a√(pc) = (r + λ)pc√(zs)` (`share_reduced`), so
   `s` is a strictly increasing function of `β(1 − β)` (`share_beta`). It is hump-shaped in `β`,
   with its unique maximum at `β = η = 1/2` (`share_beta_max`). Counterexample
   (`share_beta_counter`): with `p = 3/2`, `z = 1`, `c = 1`, `a = 1`, `r = 1/20`, `λ = 1/10`,
   equilibria with feasible hours exist at `β = 1/2` and at `β = 3/4` (`share_exists`, by the
   intermediate value theorem), and in every such pair `s` is strictly lower at `β = 3/4`. The
   claims for `p` and `z` hold in equilibrium (`unemp_statics_p`, `unemp_statics_z`).

4. **p. 128, "The optimum in (5.11) is unique because the cost of efficiency units is increasing
   at the margin".** (5.9) assumes only `σ_ss ≥ 0`. With `σ_ss > 0` (strict convexity) the
   optimum is unique (`choice_optimum_unique`), and with convexity alone the first-order
   condition is necessary and sufficient (`choice_optimum_iff`). With a linear cost (`σ_ss = 0`,
   allowed by (5.9)) the value is constant or strictly monotone in the intensity
   (`choice_linear`). If (5.11) holds at one intensity it holds at all of them, and every
   intensity is optimal (`choice_linear_foc`; example `choice_linear_example`: `σ(s) = s`,
   `U(s) = 1` for all `s`). In equilibrium, linear cost makes the block (5.28)–(5.29) either a
   continuum along a ray or empty (`equilibrium_linear_iff`). Uniqueness of the `(s, θ)`
   equilibrium (`equilibrium_unique`) therefore needs `σ_ss > 0`.

5. **p. 128, "An increase in unemployment income has the opposite effect, for similar reasons
   (under the assumption `σ_sz ≥ 0`)".** `σ_sz ≥ 0` is not enough; `σ_z ≤ 1` is also needed,
   because from (5.14) the effect of `z` is `−σ_sz(r + λ + qʷ) − (1 − σ_z)qʷ/s` up to a positive
   factor. With both conditions intensity does not rise, and it strictly falls if either is
   strict (`choice_statics_z`). Counterexample (`choice_statics_z_counter`): `σ(s, z) =
   2z + s²/2` satisfies (5.9) with `σ_sz = 0`, but `σ_z = 2`. With `r + λ = 1`, `k = 1`, `w = 1`
   the unique solution of (5.14) is `s = 1` at `z = 1/2` and `s = 2` at `z = 3`. For the time
   cost `σ = zh(s)` with `h ≤ 1` the claim holds (`eq_5_31`).

## Imprecise statements and printed slips

6. **p. 133, "the curve for the intensity of search (5.29) is everywhere steeper than the curve
   for the number of jobs (5.28)".** The comparison is made, and is meaningful, at crossing
   points. There the slope of (5.28) is exactly `θ/s` (constant returns: `θq_θ = −sq_s`), and the
   slope of (5.29) is `(θ/s)(1 + sσ_ss/σ_s)`, larger iff `σ_ss > 0` (`equilibrium_slopes`). That
   suffices for uniqueness. The formalisation proves uniqueness globally instead
   (`equilibrium_unique`): along (5.29), `s/θ = βpc/((1 − β)σ_s(s))` falls with `s`, so `q` falls,
   while (5.28) needs `q` to rise.

7. **p. 132, line before (5.23): "unemployment income `z − σ(c, z)`".** Should be `z − σ(s, z)`,
   as (5.23) itself prints. (5.23) and (5.24)–(5.26) write `c` for the advertising cost `c(a)`
   of (5.28); the formalisation passes `c = c(a)` as a number.

8. **p. 130, under (5.17): "where `Vⱼ` is evaluated at the optimal `sⱼ`".** Should be the
   optimal `aⱼ`. (5.17)–(5.18) also write `∂qᵢ/∂aⱼ` for `∂qⱼ/∂aⱼ`.

9. **p. 134, increasing returns.** The book argues informally that multiplicity is possible with
   increasing returns. `equilibrium_irs` gives an exact example. With `m(X, Y) = XY` (homogeneous
   of degree 2), the strictly convex cost `σ(s) = s²/2`, `β = 1/2`, `p = 20`, `c = 1/20`,
   `z = 15/4`, `λ = 25/6` and `r = 115/48`, the steady state has the two equilibria
   `(s, θ, u) = (1, 1, 5/6)` and `(5/2, 25/4, 2/5)`. The book's further remark that increasing
   returns are "not sufficient" is not formalised.

## Formalisation choices

10. **Partial statics (pp. 128 and 130).** These are statements about the solution of the
    optimality conditions (5.14) and (5.20). They hold the market variables fixed, including the
    averages `s` and `a`. The conditions are written as `ψ(x) = k(y + C(x)) − C′(x)(R + kx) = 0`
    (`choice_psi`, `choice_psi_iff`), which is strictly decreasing when the cost is strictly
    convex (`choice_psi_strictAnti`). Each comparison of two solutions is then one inequality at
    the old solution.

11. **(5.10)–(5.11) and (5.16)–(5.17).** As in the book, the value of the other state (`W` or
    `J`) is taken as given in the agent's problem. The value is
    `V(x) = (y − C(x) + kxX)/(r + kx)` (`choice_value`), and its derivative is
    `(−C′ + k(X − V))/(r + kx)` (`choice_value_hasDerivAt`).

12. **(5.20).** The book derives it "using ... (1.8)". The formula
    `J − V = (p − w + pc)/(r + λ + q)` follows from `rJ = p − w + λ(V − J)`, which is (1.7)–(1.8)
    when `V = 0` (`eq_5_20`).

13. **Cost assumptions.** (5.9) and (5.15) are imposed as convexity on `x > 0` with a derivative
    there, and `σ_ss > 0` as strict convexity. Hours satisfy `h ≤ 1`, or `h < 1` where stated,
    at the equilibrium points used (a convex increasing `h` cannot satisfy `h ≤ 1` for every `s`),
    with `h′ > 0`. "Increasing" is read as strictly increasing, as in Miao's `DMMatchingFn`.

14. **Section 5.5 statics.** These compare any two equilibria, for a general constant-returns
    matching function. The `β` results use Cobb–Douglas matching with `η = 1/2` and
    `h(s) = s²/2`, which is enough to refute the unconditional claim.
