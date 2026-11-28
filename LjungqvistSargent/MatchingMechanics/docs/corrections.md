# Corrections and departures: Ljungqvist and Sargent, Chapter 30

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 30, "Matching Models Mechanics", printed pp. 1269-1314. Each item says what the
book says, what is proved, and where. All names are in the namespace `LS.MatchingMechanics`.

## Printed errors

1. **p. 1305, after (30.5.11): "β⁻¹[1 − β(1 − s)] = [1 − r − (1 − s)] = r + s".** Since
   `β⁻¹ = 1 + r`, the middle term is `1 + r − (1 − s)`. As printed it equals `s − r`, which is
   `r + s` only when `r = 0`. Lean: `ds_slip_30_5_11` (the correct chain and the iff for the
   printed one); (30.5.11) itself is right (`eq_30_5_11`).
2. **pp. 1310-1311, the planner's first-order condition for `uᵢ`.** The term in `λ_{i+1}` is
   printed `−β^iλ_{i+1}[1 − θᵢq(θᵢ) − s]`. Differentiating the Lagrangian (with the sign
   convention that the `θᵢ` condition uses) gives `+β^iλ_{i+1}[1 − θᵢq(θᵢ) − s]`
   (`dsp_foc_u`; the `θᵢ` derivative is `dsp_foc_theta`). Only the plus sign yields the stated
   (30.5.18). The printed sign gives `λᵢ = z − θc − β(1 − θq − s)(y + λ_{i+1})`, which agrees with
   (30.5.18) iff `β(1 − θq − s)λ_{i+1} = 0` (`dsp_printed_sign`). (30.5.17)-(30.5.20) and Hosios
   then hold as stated (`eq_30_5_17` … `eq_30_5_20`, `dsp_hosios`).
3. **p. 1283: productivities "uniformly spaced around a mean of one on the interval
   [0.9935, 1.00565]".** The midpoint of that interval is `0.999575`; the interval centred on one
   (and consistent with the axis of Fig. 30.3.1) is `[0.9935, 1.0065]`, with step `0.00325`. A
   numerical slip (probably a transposition). Lean: `sim_grid_slip`. The chain's serial
   correlation is exactly `ρ` for any uniformly spaced grid (`sim_autocorr`).
4. **pp. 1306-1307, §30.5.2: "Because workers have finite lives, equilibrium values of θᵢ have to
   be less than market tightness in the standard matching model with infinitely-lived workers",
   hence `Sᵢ > S_{i+1}` and `θᵢ > θ_{i+1}` ("a worker's job finding rate decreases with age").**
   This is false in general in the book's discrete-time model. With `α = 1/2`, `A = 1`,
   `β = 1/2`, `s = 1/2`, `φ = 3/4`, `c = 1/8`, `y = 1`, `z = 0`: `S_T = 1`, `θ_{T−1} = 1` (a
   job-finding probability of exactly one), `S_{T−1} = 7/8 < S_T`, and
   `θ_{T−2} = 49/64 < θ_{T−1}`, so the surplus rises from age `T − 1` to `T` and tightness and the
   job-finding rate rise from age `T − 2` to `T − 1` (`ds_counterexample`). The reason is that an
   old worker's low outside value can raise the match surplus above the infinitely-lived one: one
   finds `θ_{T−1} < θ^∞` iff `φθ^∞q(θ^∞) < 1 − s`. **Corrected statement** (`ds_monotone`): if
   `φθ^∞q(θ^∞) < α(1 − s)`, then `0 < Sᵢ < S^∞` at every age, `θᵢ < θ^∞` for `i < T`, and the
   surplus, the tightness and the job-finding rate all strictly decrease with age. The proof is a
   backward induction that uses the convexity of `S ↦ θ(S) ∝ S^{1/α}`. Under the same condition
   the young workers' tightness converges to `θ^∞` (`ds_tendsto`). An instance of the condition
   is `ds_instance`. Under Hosios (`φ = α`) the condition reads `θ^∞q(θ^∞) < 1 − s`. That always
   holds for a daily calibration such as the book's Fig. 30.5.1.
5. **Typos (no theorems):** p. 1272 "the last third equality"; p. 1288 "Hall and Milgrom'
   raised"; pp. 1288-1289 "demphasized"; p. 1300 "satisifies"; p. 1301 "reservation
   productivites".

## Imprecisions

6. **p. 1302, the caveat on the weights in `κ̂_{i+1}`.** The weights `uᵢ/u`, `i = 1, …, T − 1`,
   sum to `1 − u_T/u`: the missing weight is the oldest cohort's `u_T`, not the youngest's `u₁`
   (the book attributes the shortfall to `u₁`). The `κ̂` have weighted average exactly one
   (`olgp_kappa_weights`). Because the weights sum to less than one and `κ̂` falls with age, the
   argument proves `κ̂₂ > 1` (`olgp_kappa_young`). That is the "subsidy" `δ₁` at age one, where
   no worker is employed. Whether the employment of some age `i ≥ 2` is taxed (`κ̂_{i+1} > 1`)
   depends on the parameters. The book's phrasing "(when `κ̂_{i+1} > 1`)" is conditional, and
   `olgp_subsidy_signs` proves exactly that conditional statement.

## Departures in the formalisation

7. **Implicit differentiation (30.2.3), (30.2.14), (30.2.16), (30.2.26).** The book
   differentiates the equilibrium equation and so assumes that `θ(y)` is differentiable. Here
   the inverse function theorem gives a local tightness function that solves the equation near
   `y₀`. It is differentiable, and its elasticity is `Υ·y/(y − x)` (`eq_30_2_1`). Any
   differentiable solution has the same derivative (`fs_implicit_unique`). Every model is put in
   the template form `y − x = K·H(θ)`. The matching function is a general `q` with a strict
   derivative and elasticity `α`, and Cobb–Douglas is a proved instance (`fs_cdq_strict`,
   `eq_30_2_4_cd`).
8. **Sticky wages, p. 1279.** "There exists an equilibrium for any `ŵ ∈ [z, y − (r + s)c]`" is
   proved as: an equilibrium with `q(θ) ≤ 1` exists iff `ŵ ≤ y − (r + s)c`, and it is unique
   (`rc_sticky_exists_iff`, `rc_sticky_unique`). The lower bound `z` is the worker's participation
   constraint, which the book imposes and the equilibrium equation does not use.
9. **Hall–Milgrom, §30.2.8.** As in the book, the barely acceptable offers are characterised by
   the indifference conditions (30.2.19)-(30.2.20). The alternating-offer game and its
   subgame-perfect equilibrium are not formalised (the task marks them optional).
10. **The productivity distribution in §30.4.** The book says only that `G` is differentiable.
    The integration by parts (30.4.13) and footnote 16 assume that `G` has an integrable density
    on `[R, 1]`, with one-sided derivatives allowed at the endpoints, and that `G(1) = 1`
    (`eq_30_4_13`, `olg_fn16`). The recursions assume that `G` is continuous with `G < 1` below
    one. The derivative of the planner's Lagrangian in `Rᵢ` assumes a continuous density
    (`olgp_foc_R`). The uniform distribution satisfies every hypothesis, with
    `Φ(R) = (1 − R)²/2` (`olg_uniform`). Reservation productivities are indexed by the time to
    retirement (`olgRes`).
11. **Existence of the OLG market tightness (beyond the text).** The book computes `θ` and the
    `Rᵢ`, `uᵢ` jointly but does not prove that a solution exists. `olg_market_exists` proves one
    exists, using Cobb–Douglas matching and the intermediate value theorem on `[θ₀, θ̄]`. The
    upper end `θ̄` keeps the job-finding probability at most one, and the vacancy cost must not be
    too small: `β(1 − φ)q(θ̄)W(θ̄) ≤ c`. Uniqueness is neither claimed by the book nor proved.
12. **Planner first-order conditions (30.4.19)-(30.4.21), (30.5.17)-(30.5.19).** These are
    proved as derivatives of the Lagrangian, or of the terms that contain each variable, and are
    then rearranged as in the book. The existence of a planner optimum and the necessity of the
    conditions at an interior optimum are taken from the book.
13. **The optimal policy, pp. 1301-1302.** The "circular or fixed-point argument" is made
    precise in `olgp_implements`, under Hosios and `β = 1`. With the subsidies computed at the
    planner's allocation, every market reservation productivity that solves (30.4.33) equals the
    planner's, and the market's free-entry condition (30.4.31) is the planner's (30.4.22). So the
    planner's `(θ, R, u)` is a market equilibrium with the subsidies.
14. **Directed search.** The backward recursion uses Cobb–Douglas matching, so that
    `q(θᵢ) = c/(β(1 − φ)S_{i+1})` can be solved explicitly (`dsTheta`, `dsS`, `dsTight`). (30.5.15)
    is proved from the recursion (30.5.9) and free entry. The book instead substitutes (30.5.14)
    into the difference of the sums, which is equivalent. The block-recursive equilibrium
    (`ds_equilibrium`) assumes the surpluses are positive, which `ds_monotone` guarantees under its
    hypotheses.
15. **Discounting.** `β = 1/(1 + r)` is stated as the hypothesis `β(1 + r) = 1`.
