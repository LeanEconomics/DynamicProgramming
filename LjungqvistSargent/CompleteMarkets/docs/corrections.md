# Corrections and departures: Ljungqvist and Sargent, Chapter 8

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 8 (Equilibrium with Complete Markets), pp. 249–330. Lean names are relative to
`LS.CompleteMarkets`. Every book item is located in the [source map](source-map.md). This file
covers pass 1 (§§8.1–8.13 and Appendix A), pass 2 (Appendices B–C, items 20–26) and pass 3
(the exercises, items 27–44).

## Printed errors

1. **p. 279, §8.9.4: `Q₁(s₂ = 0|s₁ = 0) = .5β`.** In Example 4, `s₁ = 1` with certainty; the
   price is `Q₁(s₂ = 0|s₁ = 1) = .5β` (from `π₂(s₂ = 0|s₁ = 1) = .5` and constant consumption).
   Proved: `ls_ex4_arrow_prices` (all six Arrow prices of the example).

2. **p. 279, §8.9.4: the second consumer's holding is printed `a¹₂(s₂ = 0) = −.5/(1 − β)`.** It is
   `a²₂(s₂ = 0) = −.5/(1 − β)`; consumer 1 holds `a¹₂(s₂ = 0) = .5/(1 − β)`
   (`ls_ex4_portfolios`, from `ls_ex4_wealth`).

3. **p. 283, footnote 15: "gross return".** `(p_{τ−1}(s_{t+1}) − p_τ(s_t))/p_τ(s_t)` is the net
   return; the gross return is `p_{τ−1}(s_{t+1})/p_τ(s_t)`, and only the gross return satisfies
   `Σ_{s'} Q(s'|s) R(s') = 1`. Proved: `ls_fn15_gross`; the printed return equals the gross return
   minus one and prices to `1 − p₁(s) ≠ 1` (`ls_fn15_printed`).

4. **pp. 283–284, §8.11.** "the yield of a sure claim to one unit of time `t + j` consumption"
   should read `t + τ` (the yield `ρ_τ`, `eq_8_11_1`); in the stacked system `V_t = D_t P_t` the
   last column is `d_{i,t+T}` and the last price `p_T(s_t)` (printed `d_{i,t+τ}` and `p_I(s_t)`);
   `D_t` is `I × T` (`eq_8_11_2`, `eq_8_11_3`).

5. **(8.9.13), p. 278: `Āⁱ(s'|s)`.** The debt limit is a function of the state only, `Āⁱ(s')`
   (8.9.5). Proved in the corrected form: `eq_8_9_13`, from the history recursion
   `ls_debtLimit_rec` and history independence `eq_8_9_5`.

6. **p. 285, §8.12, first display: `Πᵢ`.** The sum is over states `s`, with weights `Π_s`
   (`ls_rp_recursion`).

7. **p. 262, §8.6.5 (Example 4): histories newest first.** `π_t(0, 0, …, 0, 1, 1)` and
   `q⁰₂(0, 1, 1)` list the events newest first, contrary to the convention `sᵗ = [s₀, …, s_t]` of
   §8.2 (oldest first it is `(1, 1, 0, …, 0)`). The Lean histories are newest-first lists
   throughout (Miao's convention, without `s₀`), and the surviving histories are `ls_ex4Node`
   (`ls_ex4_pr_path`).

## Departures

8. **Propositions 1 and 2 hold at histories of positive probability.** As printed they claim
   `cⁱ_t(sᵗ) = cⁱ_τ(s̃^τ)` for all histories with the same aggregate endowment. At a history of
   probability zero the planner (and the consumer, whose price there is zero) is indifferent, so
   the claim fails there. Counterexample: on the deterministic tree of Example 3, endowments `1/2`
   each, `√c` utility, the allocation `ls_zeroProbAlloc` (`1/2` each, except `1/4, 3/4` at the
   unreachable history `s₁ = 1`) is an interior competitive equilibrium and solves the Pareto
   problem with positive weights, but consumer 1's consumption differs at `s⁰` and at
   `(s₀, s₁ = 1)` (`proposition_2_zero_probability_counterexample`). Proved forms: `proposition_1`,
   `proposition_1_fn`, `proposition_2`, `eq_8_9_3` (positive probability).

9. **Interior consumption and positive weights.** The first-order conditions (8.4.2)–(8.4.5),
   (8.5.4)–(8.5.7) are derived for interior allocations and positive Pareto weights, as the text
   does (its footnote 2 attributes interiority to the Inada condition). Interiority is a
   hypothesis (`hpos`) of every equilibrium theorem; LS's assumptions on `uᵢ` are `ls_Assumption`,
   with the instance `ls_assumption_sqrt`.

10. **Feasibility.** (8.2.2) is an inequality; the text substitutes it "at equality". An allocation
    feasible with inequality is weakly dominated for every consumer by one feasible at equality
    (`ls_feasible_le_dominated`), so the equality form (Miao's `po_Feasible`) is used.

11. **CRRA utility at `γ = 1`.** `(1 − γ)⁻¹ c^{1−γ}` (§8.6.1) is undefined at `γ = 1`; only the
    marginal utility `c^{−γ}` is used, and the CRRA results hold for every `γ > 0` (`eq_8_6_1`,
    `ls_crra_shares`, `eq_8_6_2`).

12. **The Negishi algorithm.** The text claims no convergence of step 4; what is proved is that a
    fixed point is an equilibrium, the direction of step 3, and the scaling remark
    (`ls_negishi_fixed_point`, `ls_negishi_step3`, `ls_negishi_scale`).

13. **§8.8.6: "no room to increase consumption" (strengthened).** The text argues informally from
    the tighter constraint `ã ≥ Υ` (`ls_tighter_limit`). Proved: summing the budgets (8.8.3) at the
    state prices, the natural debt limits make every sequentially affordable plan affordable at
    time 0 (`ls_sequential_to_AD_budget`), so the Arrow–Debreu allocation is optimal in the
    sequential economy (`ls_sequential_optimal`) and, with `Q̃` of (8.8.7), the natural debt limits,
    zero initial wealth and the portfolios `Υ`, forms a sequential equilibrium in the sense of the
    definition on p. 271 (`ls_equivalence`; concrete instance `ls_ex4_sequential`). Budgets and
    borrowing constraints are imposed at histories of positive probability: at unreachable
    histories `Q̃ = 0/0` and the Arrow–Debreu consumption need not be affordable.

14. **Proposition 3.** "Left as an exercise" in the text; proved by viewing the reopened market as
    the Arrow–Debreu economy on the subtree (`ls_subEconomy`, `proposition_3`,
    `proposition_3_affordable`).

15. **The recursive competitive equilibrium (§8.9.3).** The value functions `vⁱ(a, s)` and policies
    `hⁱ, gⁱ` at wealth levels other than the equilibrium ones are not formalised (that requires
    solving the consumer's dynamic program for all wealth). Along the equilibrium the Bellman
    recursion (8.9.8) holds (`eq_8_9_8_value`) and its optimality is Proposition 3; the budget,
    the debt limits and clearing are `ls_recursive_budget`.

16. **(8.9.13) determines the debt limits (beyond the text).** With `Q = β D⁻¹ π D`,
    `D = diag(u'(c̄))`, the matrix `I − Q` is invertible, so `Ā = (I − Q)⁻¹ ȳ` is the unique solution
    (`ls_fixed_beta_stochastic`, `ls_eq_8_9_13_unique`, `ls_eq_8_9_13_inverse`).

17. **(8.10.4)–(8.10.6).** The rearrangement (8.10.5) is proved for claims of finitely many
    horizons (`eq_8_10_5`); the arbitrage argument is formalised as: if attainable consumption is
    bounded over all positions in a redundant asset, its price discrepancy is zero
    (`eq_8_10_6`).

18. **§8.12: strict concavity of `P` (assumed by the text) is proved.** The frontier is computed in
    closed form: by Jensen's inequality along the tree, an allocation promising consumer 1 at least
    `u₁(c*)/(1 − β)` gives consumer 2 at most `u₂(1 − c*)/(1 − β)` (`ls_rp_jensen`,
    `ls_rp_frontier`), attained by the constant allocation (`ls_U_const`); hence
    `P(v) = u₂(1 − u₁⁻¹((1 − β)v))/(1 − β)` on `V` (`ls_rp_P`, `ls_rp_P_eq`), and `P` is strictly
    concave on `V` (`ls_rp_P_strictConcave`). The first-order-condition step `P'(w_s) = P'(v) ⇒
    w_s = v` (`ls_rp_ws_eq_v`) takes the differentiability of `P` on `V` as a hypothesis (the text
    uses `P'` without proof); the frontier is otherwise proved without it.

19. **Appendix A.** Efficient immiserization is proved along any sequence of nodes at which the
    planner's conditions hold, with the aggregate endowment bounded (`ls_impatient_consumption_tendsto_zero`,
    `ls_most_patient_consumes_all`); for the second, consumer 1 is strictly the most patient (with
    ties `β₁ = β₂` the text's "the most patient type" is a group).

20. **Appendix B: "`cⁱ_t(sᵗ) → 0`" holds almost surely.** The text's limit is a statement about
    random variables obtained from the law of large numbers; it is proved for almost every path of
    the i.i.d. product measure `Measure.infinitePi (fun _ ↦ μ)` (`eq_8_B_4`, `ls_blume_easley`).
    The step "the marginal utility in the denominator is bounded below because of the finite
    aggregate endowment" needs `u₁'` decreasing and `c¹_t ≤ Ȳ`; the step "`uᵢ'(cⁱ_t) → ∞` hence
    `cⁱ_t → 0`" needs `uᵢ'` decreasing on `(0, ∞)`. Both are explicit hypotheses, met by the
    logarithmic allocation `ls_logAlloc` (`ls_logAlloc_wrong_beliefs_vanish`). The text divides
    the sum over `τ = 0, …, t` (`t + 1` terms) by `t`; the limit is the same (`ls_avg_succ`).

21. **Footnote 17.** The text's Jensen argument is replaced by the equivalent tangent-line bound
    `log x ≤ x − 1` (strict for `x ≠ 1`); the statements are as printed (`ls_ent_nonneg`,
    `ls_ent_self`, `ls_ent_pos`, `ls_ent_eq_zero_iff`). The relative entropy is the finite sum
    `ls_ent`, not Mathlib's measure-theoretic `klDiv`.

22. **Appendix B, continuation planners and §8.B.5.** The claim that continuation allocations
    are continuations of the original allocation is proved at the level of first-order
    conditions: the continuation conditions are the original ones rescaled by the common factor
    `1/π¹_t(sᵗ)` (`ls_belief_continuation_foc`). The equivalence of Pareto optima and competitive
    equilibria under heterogeneous beliefs (§8.B.5) is likewise proved for the first-order
    conditions, `λᵢ = μᵢ⁻¹`, `θ = q⁰` (`ls_belief_AD_iff_planner`); pass 1's welfare theorems
    assume common beliefs.

23. **Appendix C: what diverges is `[c¹_t]^γ / c²_t`.** The text says (p. 301) that "the ratio of
    consumer 1's consumption to consumer 2's consumption diverges", reading off (8.C.13), whose
    left side is `[c¹_t]^γ / c²_t`. That ratio diverges and gives `c²_t → 0` because `c¹_t ≤ Y_t`
    and `γ > 0` (`ls_beker_chattopadhyay`). The plain ratio `c¹_t / c²_t` also diverges, but this
    uses market clearing `c¹_t + c²_t = Y_t` and `min Y > 0` (`ls_bc_ratio_diverges`). All limits
    hold almost surely.

24. **Appendix C, (8.C.14).** The Jensen step needs `γ ≠ 1` and a non-constant endowment (the text
    assumes both: `γ ∈ (0, 1) ∪ (1, ∞)` and `Y_{t+1}` stochastic) (`ls_xiLimit_true_neg`). The
    continuity step is made quantitative: there is `δ > 0` such that `L(π¹) < −δ` when
    `|π¹(s) − π(s)| < δ` for all `s` (`ls_xiLimit_near_neg`), and then `c²_t → 0` almost surely
    whenever also `log(β₁/β₂) > −δ` (`ls_bc_near`), which covers "marginally less patient" and
    "marginally incorrect beliefs" together.

25. **Appendix C: existence of the equilibrium is assumed.** As in the text, the limit theorem
    takes an equilibrium's Euler equations (in the form of the recursion (8.C.13), derived node by
    node in `eq_8_C_13_step`) as a hypothesis; existence of the incomplete-markets equilibrium for
    `γ ≠ 1` is not proved. The hypotheses are satisfiable (`ls_bc_instance`), but that instance is
    not shown to be an equilibrium.

26. **Footnote 21 and §8.C.3.** The guess-and-verify step is proved as in the text: the Bellman
    right side (⋆) is uniquely maximised at `b = β₂a/p` with value `log a/(1−β₂) + v̂_t`
    (`ls_footnote21_argmax`, `ls_footnote21_unique`, `ls_footnote21_value`); the text's alternative
    (limits of finite-horizon problems) and the transversality argument that would make the
    Bellman solution optimal are not formalised. In §8.C.3 the conjectured allocation is verified
    against both Euler equations, both budget constraints and market clearing, for any beliefs
    (`ls_beneficial_node`, `ls_beneficial_date0`), as in the text; consumer 1's full optimality is
    not separately proved.

## Exercises (pass 3)

27. **Exercise 8.1: who owns the endowment.** The text says "Person 2 has no labor but is endowed
    with `s` units of the consumption good", but `n₂` is person 2's labour; the endowment belongs
    to person 1 (as in Exercise 8.2, where household 1 is endowed). Solved with person 1 owning
    `s` (`exercise_8_1_b`, `exercise_8_1_e`, `ls_family_decentralise`).

28. **Exercises 8.1–8.2: nonnegative labour and the corner.** With `n₂ ≥ 0` the first-order
    solution `n₂ = λ₁/λ₂ + 1 − b/a` (feasibility `c₁ + c₂ ≤ a n₂ + b`) is optimal only when
    `bλ₂ ≤ a(λ₁ + λ₂)` (`ls_family_interior`); otherwise `n₂ = 0` and `cᵢ = λᵢ b/(λ₁ + λ₂)`
    (`ls_family_corner`). Part (f) holds in the interior region: `n₂` falls one for one with `s` in
    Exercise 8.1 (`exercise_8_1_f`) and rises with `s` in Exercise 8.2 (`exercise_8_2_f`).

29. **Exercise 8.2: "Preferences are identical with those described in exercise 8.25".** It means
    Exercise 8.1 (`exercise_8_2_b`).

30. **Exercise 8.3: starting point.** The text asks to show that `v_θ` is concave and
    `v_θ' = θu'(c₁) = (1 − θ)w'(c₂)`; we assume an interior Pareto optimal allocation solving the
    first-order condition at each `c` (as the text's formula presupposes), prove it is the maximum
    (`exercise_8_3_max`), and prove concavity and the derivative formula (`exercise_8_3_concave`,
    `exercise_8_3_deriv`); only concavity and differentiability of `u, w` are used.

31. **Exercise 8.6(d): convergence.** The price of the whole endowment stream is finite only if
    `ρ(B) < 1`, `B_{ij} = β P_{ij} λ_j^{1−γ}`; then it is `y₀((I − B)⁻¹1)_i` (`exercise_8_6_d`), and
    `ρ(B) < 1` holds for the book's numbers (`exercise_8_6_d_numbers`).

32. **Exercise 8.8: sign of `B_t`.** We report the government's *holdings* of Arrow securities,
    `B(peace) = 0`, `B(war) = 8/(10 − 3β) > 0` (`exercise_8_8_d`); with the book's "issued"
    convention `B(war) = −8/(10 − 3β)`. The smoothed tax is `R̄ = (2 + β)/(10 − 3β)`
    (`exercise_8_8_b_numbers`). Tax smoothing is proved for any convex `W` with `W'(R̄) ≥ 0`
    (`exercise_8_8_b`).

33. **Exercise 8.10(d): "The endowment of consumer 1 continues to be 1 each period".** It is `μ`
    (`exercise_8_10_d`).

34. **Exercise 8.10(e): higher or lower?** Neither uniformly: under `α > μ(1 + β⁻¹)` the gross rate
    is `k/(μβ) > 1/β` from even to odd periods and `μ/(kβ) < 1/β` from odd to even periods, with
    the two-period rate `1/β²` unchanged (`exercise_8_10_e`).

35. **Exercise 8.14: "booms `y_t(1) = ȳ⁰`".** Booms are `y_t(1) = ȳ¹`.

36. **Exercise 8.14(d): the type with the first endowment need not consume more.** `α₁ > 1/2`
    always for `γ ≤ 1` (`exercise_8_14_d_le_one`) but not for `γ > 1`: with `γ = 2`, `β = 1/2`,
    `ȳ⁰ = 1`, `ȳ¹ = 4`, `α₁ = 1/3` (`exercise_8_14_d_counterexample`).

37. **Exercise 8.14(e): default.** The answer depends on `γ`: for `γ ≥ 1` autarky is infinitely
    bad (`exercise_8_14_e_never`); for `γ < 1` default can pay (`exercise_8_14_e_values`,
    `exercise_8_14_e_default`: `γ = 1/2`, `β = 1/4`, `ȳ⁰ = 1`, `ȳ¹ = 4`).

38. **Exercises 8.18–8.19: equilibria exist.** With mutually singular beliefs a competitive
    equilibrium exists in both economies: in 8.18 it is autarky (`exercise_8_18_c`); in 8.19
    consumer 1 sells his whole history-2 endowment and his debt there equals his natural debt
    limit (`exercise_8_19_c`). Consumers' optimality allows zero consumption at nodes they
    believe impossible (`ls_log_optimal` admits zero weights).

39. **Equilibria in the exercises are verified, not re-derived from a definition.** For each
    computed equilibrium we prove the first-order conditions, budgets and market clearing (and,
    for the deterministic Exercises 8.9–8.10, consumer optimality via `ls_log_optimal`,
    `ls_linear_optimal`); the general definitions are those of pass 1 (`po_ADEquilibrium`,
    `ls_SequentialEquilibrium`) and are not restated per exercise. Stationary per-history
    consumption in the two-history economies (8.15, 8.17–8.19) is computed from date-1 values.

40. **Exercise 8.21: hypotheses.** The integral version assumes `f > 0` everywhere, `f̃ ≥ 0`, and
    integrability of `f`, `f̃` and `f̃ log(f̃/f)` (`exercise_8_21`).

41. **Exercise 8.22(c): the sense of convergence.** Almost surely on the i.i.d. path space of the
    true law, the difference `Q̃_t(s'|sᵗ) − β(y_t/y(s'))α²(s')` tends to `0`
    (`exercise_8_22_c`), under `α² = ` truth, `α¹ ≠ α²`, both positive.

42. **Exercise 8.23(c): the sum is printed `Σ_{i=s}^S`;** it is `Σ_{s=1}^S`. As in the text, `P`
    is assumed concave and differentiable (here: `P'` strictly decreasing) in part (e)
    (`exercise_8_23_e`, `exercise_8_23_e_envelope`).

43. **Exercises 8.24 and 8.25(d): what `Q` identifies.** In 8.24 `β` is the Perron root of `Q`
    for any number of states (`exercise_8_24_d_perron`), and with two states `Q` identifies `β`
    and `P` (`exercise_8_24_d`); with more states identifying `P` needs uniqueness of the Perron
    eigenvector (not formalised). In 8.25(d) the claim "cannot infer `β` and all elements of `P`"
    is true only for `β`: rescaling `β` and the growth rates leaves `Q` unchanged
    (`exercise_8_25_d`, `exercise_8_25_d_instance`), but `P` is identified whenever `Q` is
    invertible (`exercise_8_25_P_identified`).

44. **Exercise 8.26(c): the friend is wrong.** Bond prices need not identify `P₁₁, P₂₂`: with
    `c(1) = c(2)` every stochastic `P` gives `p_{t,t+h} = β^h` (`exercise_8_26_c`,
    `exercise_8_26_c_counterexample`).
