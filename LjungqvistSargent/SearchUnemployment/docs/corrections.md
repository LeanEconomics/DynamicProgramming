# Corrections and departures: Ljungqvist and Sargent, Chapter 6

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 6, pp. 157–222. Lean names are relative to `LS.SearchUnemployment`. Every book
item is located in the [source map](source-map.md). This file covers the chapter text (pass 1);
the exercises are added in a second pass.

## Errors and imprecisions

1. **p. 158, the event `{max(p₁, p₂) < p}`.** With `F(P) = Prob{p ≤ P}`, independence gives
   `Prob{p₁ < p ∧ p₂ < p} = F(p⁻)²`, not `F(p)²`, when `F` has an atom at `p`. For `p ≡ 1`
   and `p = 1` the left side is `0` and `F(1)² = 1` (`nrv_strict_event_counterexample`). The
   formulas (6.2.3)–(6.2.4) are right, and are proved with `{max ≤ p}`, whose probability is
   `F(p)ⁿ` (`nrv_maxDraw_cdf`, `eq_6_2_3`, `eq_6_2_4`).

2. **pp. 163–165, `h′ < 0`, `h″ > 0`, `g′(s) = F(s) > 0`, `g″(s) = F′(s) > 0`.** These need `F`
   to have a positive density. With atoms, `h` and `g` are not differentiable everywhere, so the
   derivative formulas are proved where `F` is continuous (`mc_h_deriv`, `mc_h_deriv2`,
   `eq_6_3_6`), and convexity and monotonicity without differentiability (`mc_h_convex`,
   `mc_h_antitone`, `eq_6_3_6`). The strict signs fail: for a point mass at `1`,
   `F(1/2) = g′(1/2) = F′(1/2) = 0` (`mc_g_counterexample`). The conclusions drawn from them
   (a unique reservation wage, increasing in `c`) hold: `mc_eq_6_3_3_iff`,
   `mc_wstar_strictMono`.

3. **p. 167, A1–A3.** The strict orderings need `t ≥ 1` and `0 < β < 1`; at `t = 0` A2 is A3.
   `quit_order` assumes `t ≥ 1`.

4. **p. 169, "the mean waiting time increases with … `c`".** Only weakly: `N̄ = 1/(1 − F(w̄))`
   and `F` may be flat at `w̄` (`wait_mean_mono_c`). With offers `0` or `10` with probability
   `1/2` each, `N̄ = 2` at `c = 1` and at `c = 2` (`wait_mean_not_strictMono`).

5. **pp. 170–171, "`v̂(w)` is strictly less than `v(w)`" and the reservation wage is "strictly
   lower with firings".** True when `β > 0`, `α > 0` and offers above the no-firing reservation
   wage have positive probability (`fire_lt`); weakly in general (`fire_le`). If every offer is
   `0` (and `c = 1`), the worker never works, and `v̂ = v` at `0` and the two reservation wages
   coincide (`fire_not_strict`). The assumption `α < 1` is not needed.

6. **p. 173, "the value function is increasing in both `θ` and `ε`".** Nondecreasing: `v` is
   flat in `ε` in the new-job and new-life regions, as Figure 6.5.1 shows (`neal_v_mono`,
   `neal_v_form`).

7. **p. 176, "We can solve (6.5.3) for the critical career value `θ̄`".** A root needs `C` to
   cross `Q`. `C` is continuous and strictly increasing (`neal_C_strictMono`,
   `neal_C_continuous`), so the root is unique when it exists, exists when `C(a) ≤ Q ≤ C(b)`
   (`neal_thetabar_exists`), and then the retained careers are `θ ≥ θ̄` (`eq_6_5_4`).
   (6.5.5) and the independence of `ε̄` from `θ` are proved for every retained career, whether or
   not `θ̄` exists (`eq_6_5_5`, `neal_epsbar_indep`).

8. **p. 178, the martingale argument.** The subjective measure on infinite histories is not
   constructed. Proved instead: the one-step identity `E(π_t | π_{t−1}) = π_{t−1}` under the
   predictive density (`learn_martingale`), the factorisation of the joint subjective density
   that makes `h(·; π_t)` the density of the next draw given the history (`learn_predictive`),
   the closed form of the posterior along a history (`learn_closed_form`), and the convergence
   theorem: a `[0, 1]`-valued martingale converges almost surely to a limit in `[0, 1]`
   (`learn_ae_tendsto`).

9. **p. 184, footnote 15.** `p̃ = c + ∫_{p̃}^B v(p′) dH(p)`: the integral is over all offers, from
   `p̲`, and the integration variable is `p′`. With `v(p) = min{p, p̃}` the correct condition is
   `p̃ = c + ∫ min{p′, p̃} dH(p′)` (`eq_6_7_2`), which gives (6.7.3) (`eq_6_7_3`).

10. **p. 184, `Ep = ∫_{p̲}^{p̃} (1 − H(p)) dp`.** True only for `p̲ = 0`. In general
    `Ep = p̲ + ∫_{p̲}^{p̃}(1 − H)` (`bj_mean_formula`); for a point mass at `p̲ = p̃ = 1`, `Ep = 1`
    while the printed integral is `0` (`bj_mean_counterexample`). The conclusion
    `p̃ = c + Ep` is right (`bj_ptilde_mean`).

11. **p. 187, special cases.** Case 3: "When `q` is strictly in the interior of `[p̲, p̃]`"
    should read `q ∈ (0, 1)` (`bj_case_interior`). Case 2: with `q = 0` the guess (6.7.7) gives
    `G = 1` on `(0, p̃]` (`bj_case_q0`) but `G(0) = 0` from its first branch, so `G(p) = 1` holds
    on `(p̲, p̃]`, not on `[p̲, p̃]`: the right-continuous c.d.f. of the point mass at `0` has
    `G(0) = 1`.

12. **p. 195, "These are Blackwell's sufficient conditions for the functional equation `Tv = v`
    to have a unique continuous solution".** `T` is monotone and discounts (`jov_T_mono`,
    `jov_T_disc`), but its fixed point grows linearly in `m₀ ∈ ℝ` and is unbounded
    (`jov_Vstar_unbounded`), so Blackwell's theorem on bounded functions does not apply.
    Replaced (decision 5) by a contraction in the weighted sup norm `sup |V(m)|/(κ + |m|)`, with
    modulus `β(κ + E|m₀|)/κ < 1` for `κ > βE|m₀|/(1 − β)` (`jov_T_weighted`, `jov_rho_lt_one`,
    `jov_T_iterate`); the fixed point exists, is continuous, and is the only integrable one
    (`jov_T_fixed`, `jov_T_unique`).

13. **pp. 198–199, §6.9.** (a) Step c of the algorithm, "Given `v₁ⁱ(m)`, evaluate (6.9.5)":
    (6.9.5) integrates `v₀`; the map is defined with `v₀` (`lhQmap`, `lh_algorithm`).
    (b) "`(Σ_{t+1})⁻¹ = (σ_a²)⁻¹ + (Σ_t)⁻¹`" should have `σ_u² = R` (`lh_sigma_inv`).
    (c) The last line of (6.9.6), "`t = 1, …, T − 1`", should be `t = 0, …, T − 1`: `m̄₀` is
    needed, and `eq_6_9_6` gives a unique reservation wage at every `t = 0, …, T`.

14. **p. 201, 6.A.1, "Under restrictions on `P` making `w` positively serially correlated, the
    optimal policy has the reservation wage form".** False, even when the rows of `P` are
    increasing in first-order stochastic dominance. With `w̃ = (1, 2, 10)`, `β = 9/10` and rows
    `δ₁, δ₃, δ₃`, the stationary distribution `(1/2, 0, 1/2)` gives
    `Cov(w_t, w_{t+1}) = 81/4 > 0`, and the value is `v = (10, 90, 100)`: the worker accepts
    `w̃₁ = 1` (its chain never leaves it), rejects `w̃₂ = 2` (next period brings `10` for sure) and
    accepts `w̃₃` (`appx_counterexample`). The reservation form does hold with independent offers
    (`appx_iid_reservation`).

15. **Cosmetic.** p. 195: "`Prob{θ ≥ θ̄ ∩ (m₀ ≥ m)}`" should have `m̄₀`. p. 181: "the lower line …
    and the lower panel" (Figure 6.6.3) should distinguish the filled and dotted lines in each
    panel. p. 185: "the fraction of its customers who will have received one offer and the
    fraction … who will have received only one offer" should end "two offers".

16. **Exercise 6.2(b), p. 207, "the worker's reservation wage is higher".** Only weakly: the
    best of two offers dominates one offer, so `w̄₂ ≥ w̄₁` (`exercise_6_2_b`), but for a
    degenerate offer distribution the best of two offers is the same offer and `w̄₂ = w̄₁`
    (`exercise_6_2_b_not_strict`).

17. **Exercise 6.8, p. 210, "the economy with the higher growth rate has the smaller reservation
    wage".** True (strictly) when `c > 0` (`exercise_6_8_mono`, from `ex_lin_antitone`). With
    `c = 0` the reservation wage solves `(1 − β)w̄ = β∫(w − w̄)⁺ dF` whatever the growth rate
    (`ex_lin_const`), so it does not depend on `φ`.

18. **Exercises 6.9, 6.10(b), 6.10(c) and 6.20(b): "decreases", "higher".** These orderings hold
    weakly (`exercise_6_9`, `exercise_6_10_b`, `exercise_6_20_b`). They are equalities in
    degenerate cases (in 6.9, when no offer exceeds `c`). For 6.10(c), "the result in part a no
    longer holds", the general weak inequality is `exercise_6_10_b`, and an explicit
    mean-preserving spread (`δ₁` against `½δ₀ + ½δ₂`, which satisfies the book's (i) and (iii)
    on `[0, 2]`, with `c = 1/2`) gives a strictly higher reservation wage at `T − 1`
    (`exercise_6_10_c`).

19. **Exercise 6.25(b), p. 220, "Can you prove that the worker's optimal strategy is to set a
    reservation wage?"** No, and not for the book's own matrix. With the data of part (c)
    (`β = .95`, `c = 1`), the exact value function is
    `v = (215/6, 40, 1164900/18839, 9077975/113034, 100)` (`exercise_6_25_c`). The worker accepts
    `w = 2` and `w = 5` and rejects `w = 1, 3, 4`, so there is no reservation wage
    (`exercise_6_25_b`). The matrix is not stochastically monotone: from `w = 2` the
    probability that the next wage is at least `2` is `41/50`, but from `w = 3` it is `3/4`
    (`ex625_not_monotone`). With `β = .99` (part d) the exact solution accepts only `w = 5`,
    which is a reservation policy (`exercise_6_25_d`). Correction 14 shows that stochastic
    monotonicity alone would not be enough either.

20. **Exercise 6.19(c), p. 217, "`wₙ₊₁ − w* ≅ K(wₙ − w*)²`".** The book's Taylor argument needs
    `F` to be differentiable. Policy improvement is Newton's method on `k(w) = w − f(w)` when `F`
    has no atom at `wₙ` (`exercise_6_19_c_newton`). For an `L`-Lipschitz c.d.f. (a density
    bounded by `L`), nonnegative offers and `c > 0`, the exact bound is
    `|wₙ₊₁ − w*| ≤ βL/(1 − β) · (wₙ − w*)²` (`exercise_6_19_c`). With atoms the policy-evaluation
    formula uses `F(wₙ⁻)` (`exercise_6_19_c_eval`), and the Newton identity can fail at an atom.

21. **Exercise 6.6(c), p. 209, "argue that the optimal amount of resources has not been devoted
    to search".** The argument needs the match value `B(s)` (given total search `s = c₁ + c₂`) to
    be differentiable and strictly concave, which the book leaves implicit. Under that
    assumption, an interior Nash choice has `B′(s) = 1` (`exercise_6_6_a`), an interior planner
    choice has `B′(s) = λ < 1` (`exercise_6_6_b`), and Nash search is strictly lower
    (`exercise_6_6_c`).

22. **Exercise 6.11(b)–(c), p. 211.** The comparative statics are proved holding the value of
    unemployment `U` fixed, through the reservation-wage equation `(1 − t)w̄ + ta = K` and the
    surplus `∫(E(w) − R)⁺ dF`: `w̄` falls and effort rises with `a` (`exercise_6_11_b`,
    `exercise_6_11_b_effort`), and a rise in `t` raises `w̄` iff `w̄ > a` (`exercise_6_11_c`).
    The response of `U` itself is not signed.

23. **Exercise 6.26(c), p. 222, "Is the Markov chain ergodic?"** State 3 is absorbing, so the
    chain is not irreducible: `(Pᵗ)₃₁ = (Pᵗ)₃₂ = 0` for all `t` (`exercise_6_26_c`). When
    `P₁₂ + P₁₃ > 0` and `P₂₃ > 0`, the invariant distribution is nevertheless unique and equal to
    `e₃` (`exercise_6_26_b`). Part (a)'s zero `P₂₁` and the Markov property (that `P₂₃` does
    not depend on the retained career) come from §6.5: `C(θ) ≥ Q` and the reservation job are
    the same for all retained careers (`exercise_6_26_a`, using `neal_epsbar_indep`).

24. **Cosmetic, Exercise 6.21, p. 218.** "`F(P) = Prob(p ≤ P)` where `P` is a non-decreasing,
    right-continuous function with `F(B) = 0, F(B) = 1`": `F`, not `P`, is the function, and the
    bounds are `F(B̲) = 0`, `F(B̄) = 1`. The underline and overline are lost in the printing.

## Departures in the setting

- Offer distributions are probability measures on `ℝ` (c.d.f. `lsCdf μ`); where the text has
  `F(0) = 0`, `F(B) = 1` this is the hypothesis that almost every offer lies in `[0, B]`. The
  McCall continuation value and reservation wage are Sargent–Stachurski's `hstar` and `wstar`.
- In §6.3.4 an offer is accepted when `w > w̄`, matching `λ = F(w̄)`.
- The mean-preserving-spread results are stated for c.d.f.s as functions, (i)–(iii) as printed;
  the derivative hypothesis of (iv)–(v) (Leibniz's rule for `r ↦ ∫₀ʸ F(θ, r) dθ`) is explicit
  in `mps_of_iv_v`, with the mixture family as an instance (`mps_mixture_iv_v`).
- Neal's model (§6.5) is solved for general career and job distributions with integrable means,
  by two nested scalar fixed points (the value `M(θ, Q)` of not staying put, then `Q`), rather
  than by iterating on `v`.
- In §6.6 the offer densities are with respect to an arbitrary reference measure.
- In §6.8–6.9 the posterior and predictive distributions are Mathlib's `gaussianReal`; the
  §6.9 recursion is proved for an arbitrary sequence of variances and instantiated with the
  Kalman values (`lhVar`, `lh_var_coe`).
- The infinite-horizon claims at the end of §6.9 (a time-invariant policy `m(σ²)`) are stated
  without argument in the text and are not formalised.
- Exercises 6.1–6.3 and 6.15: the McCall machinery is applied to the law of the best offer in
  hand (a mixture with a zero offer, the law of the better of two offers, a mixture of maxima).
  Exercise 6.20's `F_α` is the image of the uniform law on `(0, B]` under a map `T_α`, and its
  c.d.f. is proved to be the book's (`exercise_6_20_cdf`).
- Exercise 6.5 uses a finite menu of offer numbers. Exercise 6.24 uses a finite wage grid, as an
  algorithm does. Exercise 6.13's Bellman equation is formalised through its consumption-savings
  operator `ex613C`, with explicit integrability and boundedness hypotheses, and its Blackwell
  properties (`exercise_6_13_mono`, `exercise_6_13_disc`).
- Exercises 6.14(d), 6.15, 6.16, 6.22, 6.24 and 6.27 reduce the Bellman systems to fixed points
  of `β`-contractions on finitely many scalars (or a finite state space): the values of quitting
  and of the ineligible unemployed; the seasonal values; the stay and unemployment values;
  Neal's `M(θ, R)` and `R`.
- Exercise 6.10 is written backward from the horizon: with `k` periods left after the current one,
  the reservation wage is `Rₖ/aₖ`, where `aₖ = ∑_{j ≤ k} βʲ`.
