# Corrections and departures: Ljungqvist and Sargent, Chapter 24

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 24, pp. 1011–1058. Lean names are in the namespace `LS.CredibleGovernmentI`;
`cg_` names are Miao's (dependency `DynamicGames`).

## Printed errors

1. **Definition 12, p. 1042 ("if" direction).** The book says a recursive strategy `(φ, v)` is an
   SPE if and only if `v ∈ V` and conditions (1)–(3) hold. The conditions are imposed only at the
   initial state `v`, so a recursive strategy can satisfy them and still prescribe a
   non-competitive pair after another history. Counterexample (Miao's, in Stokey's three-action
   example at `δ = 0.9`): `definition_24_12_counterexample`. True: the "if" direction with the
   conditions at every state of a bounded set of states closed under `V`, plus promise keeping
   (`definition_24_12_if`); the "only if" direction holds when states are promised values
   (`definition_24_12_only_if`).
2. **The stick-and-carrot SPE (24.12.3)–(24.12.4), p. 1046.** Only the stick's incentive
   constraint `ṽ ≥ (1 − δ) r(x#, H(x#)) + δṽ` is imposed. The carrot phase needs its own
   constraint `v^R ≥ (1 − δ) r(x^R, η) + δṽ` for all `η`. Counterexample (Miao's, Stokey's example
   at `δ = 0.9`: `ṽ = 8.73`, deviating from the carrot pays `10.857 > 9.7`):
   `eq_24_12_4_counterexample`. Corrected theorem with both constraints: `eq_24_12_4`.
3. **(24.6.2), p. 1030.** The left continuation strategy is printed `σ|(η, x_s; ν, y_s)`; it should
   be `σ|(ν, xˢ; η, yˢ)` (the `x`-history starts with `ν`, the `y`-history with `η`), consistent
   with the right side `σ|(ν, xˢ; η, y^{s−1}, η̃)`. Proved in corrected form: `eq_24_6_2`.
4. **§24.14.1, step 2, p. 1050.** "Solve `v̲ = (1 − δ) r[h(y#), y#] + δ v₂` for continuation value
   `v₁`" should read `δ v₁` (step 3 then generates `v₂, v₃, …`). Formalised as `rs_m1` with
   `rs_m1_closed`.
5. **§24.14.4, p. 1052: the cutoff `0.2194`.** "The cutoff value of `δ` below which reversion to
   Nash fails to support Ramsey forever is 0.2194." Reversion to Nash supports the Ramsey plan iff
   `δ ≥ G/(G + v^R − v^N)` with `G = r(ℓ(τ^R), 1/2) − W^c(τ^R)` the one-shot gain
   (`taxr_nash_reversion_cutoff`, from `rep_trigger_cutoff`). With the section's parameters
   (`α = .3`, `τ̄ = .6`) a high-precision recomputation (notes `scratch/ch24_check.py`) gives
   `τ^R = .30132`, `v^R = −.68009`, `v^N = −.78629` (the book's values, reproduced) and
   `G = .038239`, so the cutoff is `.26473`, not `.2194`. The decimal is not proved in Lean: `τ^R`
   is a transcendental maximiser, so this is not exact arithmetic on printed inputs.
6. **Proposition 2, p. 1040.** "A subgame perfect equilibrium `σ` associated with `v̲` is
   self-enforcing" is false read as a statement about every such SPE: the continuation after a
   deviation may be a different SPE with the same value. Counterexample (one household action,
   government actions `Bool`, `r ≡ 0`): `proposition_24_2_counterexample`. True (and what the
   argument of pp. 1039–1040 shows): from any SPE with value `v̲`, the profile (24.10.4) is a
   self-enforcing SPE with value `v̲`, the same first period and the same continuation after
   adherence (`proposition_24_2`).
7. **§24.13, claim 1, p. 1047: "`V` … is a compact subset `[v̲, v̄]`".** `V` is compact
   (`aps_V_isCompact`) and lies in `[min_C r, r(x^R, y^R)]` (`rs_V_subset_Icc`), but it need not be
   an interval. In the infinitely repeated second economy of Exercise 24.1 at `δ = 1/100`, `3` and
   `10` are SPE values (two Nash repetitions) and `5` is not (`ex_V_not_interval`). The same
   applies to "`B(W₀) = [w̲₁, w̄₁]`" in step 2 of the algorithm (p. 1038); the algorithm is proved
   with the iterates as sets (`aps_algorithm`).

## Departures and precisions

8. **(24.7.2), p. 1032.** The inequality is required "for all `η ∈ Y`", including `η = ỹ`, where
   it says `ṽ ≥ v^N`. It is sufficient for the trigger strategy to be an SPE, and conversely an
   SPE trigger strategy satisfies it at every `η ≠ ỹ` (`eq_24_7_2`); at `η = ỹ` it can fail when
   `(x̃, ỹ)` is itself a Nash equilibrium worse than `(x^N, y^N)`. The book claims only the
   sufficiency.
9. **Methods 1–3, §24.14.1–24.14.3, p. 1050.** The book does not check the incentive constraints
   at the prescription `ỹ` of step 4 (method 1), at `y**` (method 2) and at `ỹ` (method 3: "it can
   be checked"). They are explicit hypotheses of `rs_method1`, `rs_method2`, `rs_method3`; they
   are verified in the instance `exercise_24_3_j`.
10. **Exercise 24.1 (e), p. 1055.** The book does not fix the payoff of the finitely repeated
    economy. With the discounted sum (the truncation of (24.5.1), `fin_U`) the SPE supporting
    Ramsey in the first period works iff `δ ≥ 5/7` (gain `20 − 15 = 5` against the loss
    `δ(10 − 3)`; `exercise_24_1_e`). (With the infinite-horizon normalisation applied to a
    one-period continuation the threshold would be `5/12`.)
11. **Exercise 24.2 and Miao's Exercise 21.6.** The tables differ: LS print `u(x_H, x_H, y_L) = 20`,
    Miao `15`, so Miao's results (`V = [1, 10]` for `δ ≥ 5/8`, bounds `5/14`, `1/2`) do not
    transfer. Re-proved for LS's table: `V = [1, 10]` for `20/29 ≤ δ < 1` (`ex242_V`), Ramsey
    repetition needs `δ ≥ 10/19` (`exercise_24_2_l`). At `δ = (1/10)^{1/20}` the worst SPE path is
    `(x_L, y_L)` for exactly 20 periods (`δ²⁰ = 1/10`), then `(x_H, y_H)`, and `v_j = δ^{−j}`
    (`exercise_24_2_h`, `exercise_24_2_k`). The exact lowest `δ` in part (l) is deferred.
12. **Exercise 24.3, p. 1057.** The book bounds only `y ∈ [0, 10]`; the forecasts `x` are taken in
    `[0, 10]` too, and the best response stays in `[0, 10]` when `θU* ≤ 10`
    (`exercise_24_3_b`). Part (m) (`δ = .08`): proved that every SPE value lies strictly between
    `−56.25` and `−12.5` (`exercise_24_3_m`); the decimals, which solve the four equations
    (24.13.5)–(24.13.8), are not computed.
13. **Assumptions of §24.2.** `u` strictly concave and `C¹` is not used. The general theorems assume
    a bounded return `|r| ≤ M` and `0 ≤ δ < 1`; compactness of `B(W)` and of `V` assumes compact
    (Hausdorff) `X`, `Y`, closed `C` and continuous `r`. The value set's least element is a
    hypothesis where the book uses `min V` (`eq_24_8_1`, `aps_V_subset_B`, `proposition_24_2`);
    it is proved in every instance.
14. **§24.14.4.** The tax rates `Y = [0, τ̄]` and leisure `X = [0, 1]` are subtypes. The claim "for a
    sufficiently small `ε` the worst one-period competitive equilibrium is `[ℓ(τ̄), τ̄]`" is not
    formalised (not needed: the worst SPE value is `r(ℓ(τ̄), 1/2)`, `taxr_book_worst`). The
    decimals `τ^R = .3013`, `v^R = −.6801` are not formalised; `v^N = 3/5 − 2 log 2`,
    `v̲ = 3/4 + 2 log(17/40)` are proved in closed form, `v̲` is proved to be the worst SPE value at
    `δ = .8`, and `v_abreu > v^N` is proved.
15. **Minor.** The Lemma's proof (p. 1030) cites "property a of the lemma" for property (1).
    Footnote 12 (p. 1037) calls `ℝ` "the extended real line". Checked correct: `ℓ(τ)`, Nash
    `τ = 1/2`, Ramsey `τ < 1/2` (and `τ > 0`), (24.7.3), (24.13.4), step 2 of the algorithm
    (p. 1038, with `w̄₀`, `w̲₀` in the constraint), and `v^N`, `v̲`, `v_abreu` of §24.14.4.
    In Exercise 24.2 (f) the printed `.1^{.05}` is correct (the text layer drops the
    superscript).
