# Corrections and departures: Pissarides Chapter 1

Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press, 2000),
Chapter 1, The Labor Market, printed pp. 3–36. Lean names are relative to
`Pissarides.LaborMarket`. Every book item is located in the [source map](source-map.md). Each
item below was checked against the page images.

## Printed slips

1. **p. 12, a cross-reference.** "The Beveridge curve and job creation condition, (1.6) and
   (1.9)": the Beveridge curve is (1.5); (1.6) is the value of a vacancy. No claim is affected;
   the Beveridge curve is `eq_1_5`, `matching_beveridge_theta`, `matching_beveridge_vu`, and the job
   creation condition is `eq_1_9`.

2. **p. 14, line 2.** The expected capital gain of an unemployed worker is printed as
   `q(θ)(W − U)`; by (1.10) on p. 13 it is `θq(θ)(W − U)` (the worker's transition rate is
   `θq(θ)`, not the firm's `q(θ)`). `eq_1_12_13` uses (1.10) as printed on p. 13.

3. **pp. 9–10, argument order.** "The number of jobs created at any moment in time is `m(v, u)`"
   swaps the arguments of `m(uL, vL)` in (1.1); `m` need not be symmetric. `matching_jobFlows`
   uses `m(u, v)`.

## Imprecise claims

4. **p. 20, productivity and tightness.** "Higher labor productivity ... both wages and market
   tightness increase." Tightness rises only when unemployment income `z` is positive: for
   `z > 0`, `statics_p` proves `θ`, `w` and `v` rise and `u` falls; for `z = 0` the equilibrium
   tightness does not depend on `p` (`statics_p_z0`). The book gives the reason on the next page
   ("the productivity effect ... takes place because of the fixed income ... `z`").

5. **p. 23, mismatch and vacancies.** A fall in matching efficiency gives "more unemployment but
   ... no apparent change in vacancies". The model does not pin down the sign: with Cobb–Douglas
   matching `q_A(θ) = Aθ^{−1/2}`, `β = 1/2`, `p = 1`, `c = 1/100`, `z = 19/25`, vacancies rise from
   `16/9` to `20/9` when `A` falls from `1` to `1/5` at `r = λ = 1/2` (`statics_mismatch_v_up`), and
   fall from `624/199` to `156/55` when `A` falls from `4` to `4/5` at `r = 1/10`, `λ = 39/10`
   (`statics_mismatch_v_down`); in each case the stated tightness (`16`, then `4`) is the unique
   solution of (1.24). The unambiguous effects (lower `θ` and `w`, more `u`) are `statics_mismatch`.
   The analogous claim for `λ` (p. 22, "uncertain effect on vacancies") is correct as printed;
   both signs are proved in `statics_lam_v_up`, `statics_lam_v_down`.

6. **p. 25, "product `p` is multiplied by `[f(k) − (r + δ)k]` in all expressions".** This applies
   to output only: the hiring cost stays `pc`, as in the book's own (1.30)–(1.31). `eq_1_31`
   derives (1.30)–(1.31) from the asset equations; `eq_1_29_32` and `capital_statics_p` treat the
   capital model as the Chapter 1 model with output `P = p[f(k) − (r + δ)k]` and hiring cost
   `K = pc`.

## Departures

7. **p. 18, existence.** The book assumes "that `p` is sufficiently high to ensure the existence
   of a nontrivial equilibrium". `equilibrium_theta_exists` proves existence when `q` is continuous
   with `q(θ) → ∞` as `θ → 0⁺`, `0 < β < 1` and `p > z`; uniqueness (`equilibrium_theta_unique`)
   needs only `q` decreasing. `equilibrium_cd` shows the hypotheses hold for Cobb–Douglas
   matching. That `p > z` and `β < 1` are also necessary for a positive job value is
   `wages_surplus_requires`.

8. **The matching function.** Miao's `DMMatchingFn` is used: "increasing" is read as strictly
   increasing, the properties hold on the open orthant, and `m > 0` there. The elasticity results
   (`matching_elasticity`, `eq_1_39`) assume `m` differentiable in `u`; then `η(θ) ∈ (0, 1)`
   strictly, within the book's `[0, 1]`.

9. **p. 16, the Nash problem.** The book allows `0 ≤ β ≤ 1` in (1.16) and then treats
   `0 < β < 1`. `eq_1_16_17` proves that the sharing rule (1.17) characterises the maximiser over
   wages giving both sides a nonnegative surplus, for `0 < β < 1`; the case `β = 0` is covered by
   `wages_worker_surplus`.

10. **pp. 28–29, "only one rational expectations solution".** Formalised as: every path with
    tightness positive and bounded above on `t ≥ 0` satisfying (1.35), (1.36) and the wage equation
    (1.20) is the steady state at every date (`eq_1_35_36_unique`). The proof shows that any
    deviation of `J` from `J*` grows at least like `e^{(r+λ)t}` (`dynamics_instability`), so that
    every other path is unbounded; the constant path is a solution (`eq_1_35_36_steady`).

11. **p. 28, (1.17) "holds also in rates of change".** Formalised as (1.17) holding at every date;
    the rate version then follows by differentiation (`eq_1_20_dynamic`).

12. **(1.39), p. 29.** The book states the sign pattern only. `eq_1_39` computes the four entries
    as derivatives at the steady state, with `θ̇ = −q(θ)²/(pcq′(θ))·[(r + λ)pc/q(θ) − (1 − β)(p − z)
    + βpcθ]` (derived in `dynamics_thetaDot` by the chain rule), assuming `q` differentiable on
    `θ > 0` with `q′` continuous at `θ*` (true for Cobb–Douglas matching,
    `dynamics_cd_derivative`). The entry `∂θ̇/∂θ = r + λ − βq(θ*)²/q′(θ*)` is positive. The saddle
    conclusion (negative determinant, one negative and one positive root) is `dynamics_saddle_det`;
    the global statement used for the saddle path is `dynamics_saddle_path`, which does not rely on
    the linearisation.

13. **§1.6, the production function.** `f″ < 0` is used as concavity of `f` for (1.28)
    (`eq_1_28`) and as `f′` strictly decreasing for (1.29) (`eq_1_29`).

14. **p. 25, "the parametric effects ... are not altered by the introduction of capital".** Proved
    for productivity (`capital_statics_p`); the other comparative statics follow by the same
    substitution `p ↦ p[f(k) − (r + δ)k]`, `c ↦ c/[f(k) − (r + δ)k]` and are not restated.
