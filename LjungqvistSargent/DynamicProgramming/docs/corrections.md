# Corrections and departures: Ljungqvist and Sargent, Chapter 3

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 3, pp. 105–114. Lean names are relative to `LS.DynamicProgramming`. Every book item
is located in the [source map](source-map.md).

No printed formula of the chapter is wrong. The printed `v₁`, `v₂` (including the coefficient
`α(1 + αβ)`), the limiting policies and value, `F`, `E`, (3.1.13), (3.1.14) and `k_∞` are all
proved as printed (`bm_v1`, `bm_v2`, `bm_policy_limit`, `bm_value_limit`, `eq_3_1_12`,
`eq_3_1_13`, `eq_3_1_14`, `bm_capital`).

## Imprecise claims

1. **p. 105, the compact constraint set.** The book assumes that
   `{(x_{t+1}, x_t) : x_{t+1} ≤ g(x_t, u_t), u_t ∈ ℝᵏ}` is convex and compact while `x₀ ∈ ℝⁿ` is
   arbitrary. A set of pairs containing a pair for every `x_t ∈ ℝ` is never compact
   (`graph_not_compact`). The findings are proved on a convex state space `S` with SLP's
   Assumptions 4.3–4.4 and 4.7–4.8 (compact-valued continuous constraint, bounded continuous
   return) (`findings_1_2_3`).

2. **p. 107, finding 1: "a unique strictly concave solution".** With `r` only concave, as assumed
   on p. 105, the solution need not be strictly concave. On `[0, 1]` with `x_{t+1} = x_t`, the
   return `r ≡ 0` is concave, the constraint set is convex and compact, and the unique solution of
   (3.1.5) is `V ≡ 0`, which is not strictly concave (`finding_1_counterexample`). Strict
   concavity holds when `r` is strictly concave (SLP Assumption 4.7; `findings_1_2_3`).

3. **p. 109, footnote 6: policy iteration "converges quadratically".** Policy iteration is
   Newton's method (`fn_6_newton`). In general it converges at least linearly,
   `‖v* − v_{k+1}‖ ≤ β‖v* − v_k‖`. It converges quadratically,
   `(1 − β)‖v* − v_{k+1}‖ ≤ βL‖v* − v_k‖²`, only when the greedy transitions are `L`-Lipschitz in
   the value (Puterman and Brumelle 1979) (`fn_6_rates`).

4. **p. 108, guess and verify "relies on the uniqueness of the solution".** For the Brock–Mirman
   example returns are unbounded (`ln c → −∞`), so the bounded-returns uniqueness theorem does
   not apply. The guessed function is shown to be the value of the sequence problem directly:
   every feasible plan's partial sums are bounded by the finite-horizon values `v_T(k₀)`, which
   converge to `E + F ln k₀`, and the policy (3.1.14) attains it (`bm_pathwise_bound`,
   `bm_optimal`). Uniqueness of `E + F ln k` within the class `E′ + F′ ln k` is `eq_3_1_12`.

## Departures

5. **Exercise 3.1, the objective `E₀ ∑ βᵗ ln c_t`.** It is read as `∑ βᵗ E₀ ln c_t`, the limit of
   the expected partial sums (`exJ`, `exercise_3_1_a`). The optimality statement compares these
   limits (`exercise_3_1_e`).

6. **Exercise 3.1, the shocks.** Lognormality and independence are not used. The theorems assume
   only that `ε_t = ln θ_{t+1}` is integrable with mean zero, so they are stronger than the
   exercise. In `exercise_3_1_e` plans need not be adapted to the shocks. Consumption is
   `y_t − k_t`; a plan that disposes of output (`c_t < y_t − k_t`, allowed by the exercise's `≤`)
   has lower `ln c_t` and is dominated.

7. **Exercise 3.1, "the optimal policy function".** Besides one-step convergence
   (`exercise_3_1_c`, `exercise_3_1_d`), the limit policy `αβ` is shown optimal against all
   feasible plans in the sense of expected partial sums (`exercise_3_1_e`) and against the
   policy class `k′ = hy` (`exercise_3_1_f`).

8. **§3.2, the calculus results.** The stochastic first-order, envelope and Euler conditions are
   stated for a real state and control, with explicit measurability, integrability and domination
   hypotheses that justify passing the derivative under `E` (`sto_foc`, `sto_envelope`). The
   book's vector case is proved in the deterministic results (`eq_3_1_7`–`eq_3_1_9`) on normed
   spaces. Instances: `eq_3_1_17_brock_mirman` and `sto_euler_log`.

9. **§3.1, the form of the problem.** Findings 1–4 are proved in SLP's formulation: the choice is
   next period's state `x_{t+1} ∈ Γ(x_t)` with return `F(x_t, x_{t+1})`. This covers the book's
   `x_{t+1} = g(x_t, u_t)` whenever the control can be eliminated. The first-order and envelope
   conditions (3.1.7)–(3.1.9) are proved in the book's `(x, u)` form.
