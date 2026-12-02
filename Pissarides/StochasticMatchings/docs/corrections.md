# Corrections and departures: Pissarides Chapter 6

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 6, Stochastic Job Matchings, printed pp. 145–166. Lean names are relative to
`Pissarides.StochasticMatchings`. Every book item is located in the [source map](source-map.md).
The formulas were checked against the page images. No equation misprints were found: (6.15),
(6.28)–(6.31) and (6.33)–(6.38) are re-derived in Lean as printed.

## Claims that are false or not established by the text

1. **p. 159, "a mean-preserving spread increases [`α^e`]" and "(6.34) ... influences the
   equilibrium `θ` only through the (conditional) productivity, `α^e`".** Both are false in
   general. The second ignores the term `1 − G(α_r)` in (6.34), which also moves under a spread.
   Counterexample (`statics_mps_condMean_counterexample`): `G = ½δ_{1/5} + ½δ_{9/10}`; spread the
   atom at `1/5` to `0` (weight `5/18`) and `9/20` (weight `2/9`). This is a mean-preserving
   spread in the sense of Sargent–Stachurski's `IsMPS` (`W + Z` with `E[Z | W] = 0`), proved
   directly. At `α_r = 2/5` the conditional mean falls from `9/10` to `99/130 ≈ 0.762`, while
   `1 − G(α_r)` rises from `1/2` to `13/18`. The book's conclusion still holds: by (6.33), (6.34) is
   `(1 − β)∫(α − α_r)⁺dG = (r + λ)c/q(θ)` (`equilibrium_integral_form`), and a mean-preserving
   spread raises the integral (`distribution_mps_Phi`; here `1/4 → 47/180`). So `θ` and `α_r` rise
   weakly (`statics_mps`); they rise strictly when the integral rises strictly at the old `α_r`
   (`statics_Phi_le`).

2. **p. 157, "The equation for tightness, (6.34), is a vertical line"; p. 156, "(6.34) is
   independent of `α_r`".** This holds only locally, at the crossing with the `RP` line. At a
   non-atom with density `g`, `∂(6.34)/∂α_r = g/(1 − G)·(LHS − (1 − β)(α_r − RP(θ)))`
   (`equilibrium_JC_hasDerivAt`). On the `RP` line this is `g/(1 − G)·LHS`, which is zero at the
   equilibrium (`equilibrium_envelope`, the book's envelope property). On the locus `LHS = 0` it is
   `−(1 − β)(α_r − RP(θ))g/(1 − G)`, nonzero off the `RP` line where `g > 0`
   (`equilibrium_locus_slope`). Explicit economy (`equilibrium_not_vertical`):
   `G = ½δ_{1/2} + ½δ_1`, `q(θ) = 1/(1 + θ)`, `β = 1/2`, `r = 1/2`, `λ = 1/4`, `c = 1/15`,
   `z/p = 0`, `θ = 3`; the left side of (6.34) is `0` at `α_r = 7/10` and `3/40` at
   `α_r = 3/10`. Uniqueness of the equilibrium is unaffected: on the `RP` line (6.34) becomes the
   strictly decreasing `H(θ)` (`equilibrium_H_strictAnti`, `equilibrium_exists_unique`).

3. **p. 160, "Higher recruitment costs for firms shift the `θ` line to the left and the `RP` line
   up, with ambiguous effects on the reservation productivity".** The effect is not ambiguous:
   `α_r` falls whenever the job-finding rate `θq(θ)` is increasing, which holds for every
   constant-returns matching function (Chapter 1's `matching_rates_monotone`). The proof is
   `statics_c`. Along `RP`, `α_r − z/p = β/(1 − β)·cθ`, and the expected hiring cost is
   `c/q(θ) = cθ/(θq(θ))`. If `α_r` rose, `cθ` would rise and `θq(θ)` would fall (`θ` falls), so
   `c/q(θ)` would rise. Then the integral form would force `∫(α − α_r)⁺dG` up and `α_r` down, a
   contradiction. Only the diagram is ambiguous.

4. **pp. 162–163, "The effect on wages [of higher `z`] is ambiguous because of three opposing
   influences ... It is, however, likely that the direct effect through the wage bargain
   dominates".** The direct effect always dominates. By (6.29) every wage is
   `w_j = (1 − β)z + βp(α_j + cθ) = (1 − β)pα_r + βpα_j` (`wages_decomp`), so the direct effect of
   `z` and the indirect effect through `θ` together equal `(1 − β)p` times the change in `α_r`.
   That change is positive (`statics_x`). Every wage rises, and so does the mean wage (6.31),
   because `α^e` is nondecreasing in `α_r` (`distribution_condMean_mono`). The proof is
   `unemp_wage_z`.

5. **p. 163, "Wages now are unambiguously higher [with higher `p`]".** This is true for each wage
   `w_j` (`unemp_wage_p`, for `α_j ≥ 0`), but not for the mean wage `w^e` (6.31). The mean wage
   also carries a composition effect through `α^e`, because `α_r` falls, and the book notes this
   effect for `z` but not for `p`. Counterexample (`unemp_meanwage_p_counterexample`):
   `G = ½δ_{2/5} + ½δ_1`, `β = 1/2`, `r = λ = 1/4`, `c = 1/10`, `q(θ) = 1/(1 + θ)`, `z = 23/100`.
   At `p = 1` the equilibrium is `θ = 19/10`, `α_r = 21/50`, `α^e = 1`, `w^e = 71/100`. At
   `p = 23/18` it is `θ = 21/10`, `α_r = 39/100`, `α^e = 7/10`, `w^e = 2507/3600 < 71/100`.

## Formalisation choices and hypotheses added

6. **Acceptance at the boundary.** The book's `α ≥ α_r` is read as `α > α_r`. Integrals are over
   `(α_r, ∞)` and `G(α_r) = μ(−∞, α_r]` (Miao's `jd_G`), as in Chapter 2. The two readings differ
   only at an atom of `G` at `α_r`, where both sides are indifferent.

7. **The conditional mean is avoided.** Every condition stated with `α^e` is converted by
   `(1 − G(a))(α^e(a) − a) = ∫(α − a)⁺dG` (`distribution_condMean_spec`). Equilibrium is stated as
   `H(θ) = (1 − β)Φ(RP(θ)) − (r + λ)c/q(θ) = 0` with `α_r = RP(θ)`, which is equivalent to
   (6.33)–(6.34) with `G(α_r) < 1` (`equilibrium_iff_H`).

8. **Existence needs boundary conditions** (`equilibrium_exists_unique`). These are support in
   `[0, 1]`, `G(z/p) < 1` (some matches beat `z/p`), `0 < β < 1`, `c > 0`, `r + λ > 0`, and `q`
   positive, strictly decreasing and continuous with `q(θ) → ∞` as `θ → 0⁺`. The book asserts
   that (6.34) "can be solved uniquely for `θ`".

9. **Comparative statics.** The results on `z/p`, `p`, distribution shifts, mean-preserving
   spreads, `β`, `c`, `r` and `λ` are proved globally, by comparing the two equilibria.
   (6.35)–(6.36) and (6.38) are proved by implicit differentiation along a solution path assumed
   differentiable, as in Chapter 2. The hypotheses are that `G` has no atom at `α_r`, that `q` is
   differentiable with `η = −θq′/q`, and, for (6.35), `η > 0` (the book: "`η` ... is a number
   between 0 and 1"). The global form of `0 < ∂α_r/∂(z/p) < 1` is
   `0 < α_r(x₂) − α_r(x₁) < x₂ − x₁` (`statics_x`). "Reaches a maximum at `β = η`" is proved as the
   sign of `∂α_r/∂β`, which is the sign of `η − β` (`eq_6_36`).

10. **Mean-preserving spreads** are Sargent–Stachurski's `IsMPS` (through AKMM's
    `eq_20_56_of_mps` and `mps_mean`). The equilibrium results for spreads are weak inequalities
    (`statics_mps`, `reswage_statics_mps`), as the book's argument gives no strictness. "Higher
    average productivity" is an additive shift of `G` (`statics_shift`, `reswage_statics_mean`).

11. **The partial reservation-wage model** (§6.2) takes the wage-offer distribution `F` as a
    probability measure. The reservation wage solves the continuous-time McCall equation
    `(r + λ)(w_r − z) = θq(θ)∫(w − w_r)⁺dF`, which is equivalent to (6.16) (`eq_6_16`). The effect
    of `θ` needs `θq(θ)` nondecreasing (`reswage_statics_theta`). The partial statics are weak
    except for `z`, which is strict.

12. **(6.37)–(6.38)** need `G` differentiable at `α_r` with density `g`. The conclusion that
    unemployment rises with `β` (`unemp_beta_u`) uses the book's assumption `∂q^w/∂θ > 0` and
    `g ≥ 0`. The ambiguity of (6.37) is shown with `G = δ_1` (slope `1/4`) and the uniform `G`
    (slope `−9/80`) (`unemp_6_37_ambiguous`). The ambiguity of vacancies uses two explicit
    economies (`unemp_v_ambiguous`). The effects of `z` and `p` on unemployment are proved
    globally under `θq(θ)` strictly increasing (`unemp_z`, `unemp_p`).

13. **(6.28).** The derivation uses the conditional expectation of (6.27),
    `W^e − U = β/(1 − β)J^e`, as a hypothesis of `wages_rU`. It follows from (6.27) by linearity
    of conditional means (`distribution_condAvg_affine`). The fixed-number-of-jobs hiring standard
    (p. 152) is not formalised, because the book says it "need not be derived".

## Numerical slips

None. The chapter has no numerical examples.
