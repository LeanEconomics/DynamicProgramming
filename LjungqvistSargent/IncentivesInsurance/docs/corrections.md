# Corrections and departures: Ljungqvist and Sargent, Chapter 21

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 21, pp. 871–932. Lean names are in the namespace `LS.IncentivesInsurance`.

## Printed errors

1. **§21.6.4, p. 918, the planner's balance `K*_t`.** The book prints
   `K*_t = −Σ_{h_t} π(h_t) Σ_{j=1}^{t} R^{t−1} b*_j(h_j(h_t))`. Iterating (21.6.1) at equality
   from `K₀ = 0` gives the exponent `R^{t−j}`. With the corrected formula (21.6.1) holds with
   equality, `K*₀ = 0`, and `K*_T = 0` when transfers have zero present value: `hs_Kstar`,
   `hs_Kstar_spec`. Counterexample to the printed formula (one history, `R = 2`, `b*₁ = 1`,
   `b*₂ = −2`): `hs_Kstar_printed_false`.
2. **Footnote 8, p. 907.** The Taylor expansion
   `Σ_s ½[P(w̄) + (w_s − w̄)P'(w̄) + ½(w_s − w̄)²P''(w̄)]` with `w_{1,2} = w̄ ∓ ε` equals
   `P(w̄) + ½ε²P''(w̄)`, not the printed `P(w̄) + ε²P''(w̄)`. The main text's spreading cost
   `−0.5ε²P''(w̄)` is right: `ai_footnote_8`; counterexample `ai_footnote_8_printed_false`.
3. **Exercise 21.4(b), p. 930.** `b_min = (1 − y_max + .33)` should be `(a − y_max + .33)`: the
   exercise requires `B ⊂ (a − y_S, b]`, and with `a = 5`, `y_max = 15` the printed value `−13.67`
   lies below `a − y_S = −10`: `exercise_21_4_b_bmin`. In the same exercise (p. 929), "the planner
   could never extract more than `a − y_S`" should read `y_S − a`: `exercise_21_4_extract`.
4. **Exercise 21.3, p. 928.** `u(ω) = (1 − γ)⁻¹ w^{1−γ}` should be `(1 − γ)⁻¹ ω^{1−γ}` (the
   argument is the company wage `ω`). Notational; the exercise is the §21.3 model with the wage as
   endowment, so its analytic content is covered by the §21.3 theorems (e.g. `pr_Pvaut_pos`).
5. **Appendix 21.A, p. 925.** The display before (21.A.6) has `Π(c, w', q|â)` on the right; it
   must be `Π(c, w', q|a)` (the deviating agent faces the lotteries of the recommended action,
   reweighted by `P(q|â)/P(q|a)`); (21.A.6) itself is right: `eq_21_A_6`. (21.A.7) omits the sum
   over `A × Q × C × W` (`pt_obj` includes it).
6. **§21.6.4, p. 918 (minor).** The proof of condition (iii) begins "for some `i ∈ S`" and then
   uses `s`.

## Departures and sharpened statements

7. **(21.3.42), p. 892.** The book writes `P(v₀) = (B_t + βP(w_S))/(1 + r)^t` "for `t` such that the
   distribution of `c` has converged"; the distribution converges only in the limit
   (`Prob(c_t = c_S) = 1 − F(S−1)^{t+1} < 1`). Proved: the exact identity
   `P(v₀) = β^t (B_t + βR_t)` with `R_t` the value of the remaining profit stream (`eq_21_3_42`),
   `R_t → P(w_S)` (`bb_R_tendsto`), and the stated consequences (`bb_B_tendsto_of_zero`,
   `bb_B_tendsto_atTop`). `P(v₀)` is taken as the present value of the cross-section average
   profit flow (the book's law-of-large-numbers reading).
8. **(21.3.34b), (21.3.35b), p. 889.** The signs of `c̃''` and `P''` are replaced by strict
   convexity of `c̃` and strict concavity of `P` on each piece (no second derivative of `u⁻¹` is
   assumed): `eq_21_3_34b`, `eq_21_3_35b`.
9. **§21.3.5, strict concavity and `C¹` of `P`.** Proved for the explicit value function
   `gc_P` on `[v_aut, v̄]`, assembled from the pieces (and the constant-consumption piece on
   `[w_S, v̄]`): every piece is strictly concave with `P' = −(u⁻¹)'(Φ) < 0`, values and
   derivatives match at every kink (`eq_21_3_35a`, `eq_21_3_35b`, `eq_21_3_36_value`,
   `eq_21_3_36_deriv`), and a general gluing theorem (`gc_tangent`) gives a strict tangent line at
   every point, hence global strict concavity (`gc_P_tangent`, `gc_P_strictConcave`). The book's
   argument assumes `u⁻¹` strictly convex and differentiable; here it enters as strict tangent
   lines `g(a) + g'(a)(z − a) < g(z)` with `g'` nondecreasing.
10. **§21.3.2–§21.3.4, the first-order approach.** The book "proceeds under the assumption that
    `P` is differentiable" and strictly concave. The derivations (21.3.12)–(21.3.20) take these as
    explicit hypotheses on the derivative (`StrictAnti dP`, `dP < 0`). The verification is
    complete: with `P = gc_P`, the closed-form contract keeps the promise with equality,
    satisfies all participation constraints, and is optimal in (21.3.4) among all plans satisfying
    (21.3.5)–(21.3.8) (`gc_contract_optimal`, via `rc_sufficiency` with multipliers
    `μ = (u⁻¹)'(Φ(v₀))`, `λₛ = Πₛ[(u⁻¹)'(u(cₛ)) − μ]`). The bounds `[c_min, c_max]` are not
    binding: optimality holds for all of them.
11. **§21.5, the Thomas–Worrall model.** The model is Miao's `HIModel` (Miao §22.3), with
    `u : ℝ → ℝ`, `inf u = −∞`, in place of `u : (a, ∞) → ℝ` with `b_s ≥ a − y_s`. The book's
    Assumption (strict concavity of `P`) is Miao's `assumption_22_3_2`, used as a hypothesis, as in
    the book.
12. **p. 899, the limits of `P'`.** `lim_{v→−∞} P'(v) = 0` is proved for a differentiable `P` with
    decreasing derivative that is bounded on `(−∞, v₀]` (`ai_deriv_tendsto_atBot`, instance
    `ai_deriv_tendsto_atBot_instance`); boundedness holds on the book's domain `(a, ∞)`, where both
    bounds in (21.5.6) stay finite as `v → −∞`, but not for `u` defined on all of `ℝ`.
    `lim_{v→v_max} P'(v) = −∞` is proved from `P → −∞` at `v_max` (`ai_deriv_tendsto_vmax`).
    The claims `lim P''(v) = 0` at `−∞` and `= −∞` at `v_max` (p. 907) do not follow from the
    properties of `P` at the endpoints (a decreasing `P'` converging to `0` need not have `P''`
    converging) and are not formalised.
13. **§21.6.4, the step `δ > Rε`, p. 917.** The book says "by the envelope condition, (21.6.10)
    implies `δ > Rε`". Proved from (21.6.11) and (21.6.12) with `ε > 0` and strictly concave `u`:
    `eq_21_6_12`.
14. **§21.6.4, the Lemma, p. 917.** Proved without the mean value theorem (which needs
    differentiable value functions and monotone policies): compare the `Z`-maximiser at `m_a` with
    the `W`-maximiser at `m_b` and use the strictly decreasing increments of `u`. Only `δ > Rε` is
    used (not `ε > 0`): `hs_lemma`.
15. **Proposition 2, p. 913.** Proved: for every horizon `T`, the solution of (P2) with the
    transfers `b* = c* − y` is incentive compatible with respect to all reporting and storage
    strategies (`hs_cstar_IC`) and feasible with the corrected `K*` (`hs_Kstar_spec`); for `T = 2`,
    (21.6.8)–(21.6.9) are sufficient and the solution is unique (`eq_21_6_8_9`, `hs_P2_unique`,
    `hs_P2_optimal`). The converse (no incentive-feasible allocation does better, via (P3) and
    conditions (i)–(iii)) is not formalised; the general-`T` theorem is only cited in the book.
16. **Exercise 21.5(d).** States are relabelled by decreasing expenditure so that `y = −g`
    increases with the state index: `exercise_21_5_d`.
