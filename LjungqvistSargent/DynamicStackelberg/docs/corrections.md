# Corrections and departures: Ljungqvist and Sargent, Chapter 19

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 19, pp. 839–855. Lean names are relative to `LS.DynamicStackelberg`. Every book
item is located in the [source map](source-map.md).

Items are in page order; each is marked as a printed error, an imprecise claim or departure, or
a printed slip.

1. **p. 842, (19.2.6), "`φ₀ = Â₂₂⁻¹G₂₂`".** *(Imprecise claim or departure.)* Writing the second
   block of (19.2.3) in the form (19.2.6) needs `Â₂₂` invertible; the book does not say so. It is
   an explicit hypothesis, and `φ₁ = −Â₂₂⁻¹Â₂₁`, `φ₂ = Â₂₂⁻¹G₂₁`, `φ₃ = −Â₂₂⁻¹B̂₂`, which the book
   leaves implicit, are written out (`eq_19_2_6`).

2. **p. 842, Condition A, "the eigenvalues of `φ₀` are bounded in modulus by 1".**
   *(Imprecise claim or departure.)* Read as the strict bound `|eigenvalue| < 1` (Miao's
   `ls_Stable`), which is what solving forward needs: with an eigenvalue of modulus one and a
   constant forcing term the series (19.2.7) diverges. Under it, (19.2.7) is the unique bounded
   solution of (19.2.6) for bounded `z`, `u` (`eq_19_2_7`, `eq_19_2_7_unique`,
   `eq_19_2_7_exists`).

3. **p. 842, footnote 6, "It will suffice if the eigenvalues of `φ₀` are bounded in modulus by
   `β^{-.5}`".** *(Printed error.)* False as printed. For every `β ∈ (0, 1)` there is a scalar
   `φ₀ = a` with `1 < a < β^{-1/2}` (`footnote_19_6_exists`); with `w_t = 1` the forward series
   `∑ aʲ` diverges and `x_t = 1 + ax_{t+1}` has two different bounded solutions, `1/(1 − a)` and
   `1/(1 − a) + a^{-t}` (`footnote_19_6_false`), so (19.2.7) neither makes sense nor selects a
   solution. What is true: paths delivered by the leader's closed loop are only `√β`-stable, so
   they may grow like `β^{-t/2}`; for such paths (19.2.7) holds when the eigenvalues of `φ₀` are
   bounded in modulus by `β^{1/2}`, i.e. `β^{-1/2}φ₀` is stable (`footnote_19_6_corrected`, and
   along the Stackelberg plan `stack_forward`). This strengthens Condition A rather than weakening
   it; the printed exponent has the wrong sign.

4. **p. 844, "The problem takes the form of the linear quadratic dynamic programming problem
   studied in chapter 5".** *(Imprecise claim or departure.)* Chapter 5's theory assumes
   `R ⪰ 0`. The completing-the-square step, the maximisation over `u` and the Riccati equation
   (19.4.3)–(19.4.7) are proved here for symmetric `R`, `Q`, `P` with only `Q + βB'PB ≻ 0`
   (`eq_19_4_3`, `eq_19_4_7`, `eq_19_4_5`). The `R` of the §19.5 example is indefinite whenever
   `A₀ ≠ e` (`fringe_R_not_posSemidef`), so Chapter 5's optimality theorem does not cover it; the
   optimality of the recursive plan (`stackelberg_plan`) is proved under Chapter 5's conditions
   `R ≻ 0`, `Q ≻ 0`, `(√βA, √βB)` stabilizable, which hold in Exercise 19.1
   (`exercise_19_1_e`), but not for §19.5.

5. **p. 845, (19.4.9), "choose `x₀` by equating to zero the gradient".** *(Imprecise claim or
   departure.)* The first-order condition gives a maximum only when `P₂₂ ≻ 0`. Under `R ≻ 0` the
   positive semidefinite Riccati solution is positive definite (`stack_P_posDef`), hence
   `P₂₂ ≻ 0` (`stack_P22_posDef`), and `x₀ = −P₂₂⁻¹P₂₁z₀` is the unique maximiser
   (`eq_19_4_9`), with value `w(z₀) = −z₀'(P₁₁ − P₁₂P₂₂⁻¹P₂₁)z₀` (`eq_19_4_2_value`).

6. **p. 843, Definition of the Stackelberg problem.** *(Imprecise claim or departure.)* The
   maximisation is over feasible sequences whose discounted losses are summable (criterion
   (19.2.2) finite); the plan's value is attained as a `HasSum` (`stackelberg_plan`).

7. **p. 846, "a continuation of a Stackelberg plan is not a Stackelberg plan".** *(Imprecise
   claim or departure.)* Made precise: the continuation from date `t` of the plan's path is a
   Stackelberg plan from `z_t` iff `μ_{xt} = P₂₁z_t + P₂₂x_t = 0` (`time_inconsistency`). It is not
   true for every model and initial condition (see item 8); in Exercise 19.1 the continuation
   from date 1 fails to be a Stackelberg plan for every `m₀ ≠ 0` (`exercise_19_1_f`).

8. **p. 846, footnote 9, "`μ_{xt}` is zero at `t = 0` and different from zero at `t ≥ 1`".**
   *(Imprecise claim or departure.)* Not unconditional: from `z₀ = 0` the whole path and every
   shadow price is zero (`footnote_19_9_zero`). In Exercise 19.1, `μ_{x1} ≠ 0` for `m₀ ≠ 0`
   (`exercise_19_1_f`).

9. **p. 848, (19.5.4), "the first-order conditions for maximizing (19.5.3)".** *(Imprecise claim
   or departure.)* Stated for the deterministic version (certainty equivalence, as the book does)
   as the first-order condition in `q_{t+1}` of the two periods' profits that involve it
   (`fringe_deriv`, `eq_19_5_4`); these profits are strictly concave in `q_{t+1}`, so the
   condition gives the maximum (`eq_19_5_4_max`).

10. **p. 848, "where `λ ∈ (0, 1)` and the `kᵢ`s are constants".** *(Imprecise claim or
    departure.)* The book leaves `λ` and `kᵢ` unspecified. `λ` is the unique root in `(0, 1)` of
    `βcλ² − (c(1 + β) + β(h + A₁))λ + c` (`fringe_lambda_exists`, `fringe_lambda_unique`; the
    other root is `1/(βλ)`, `fringe_root_reciprocal`), and for bounded `q̄`, `Q`, `v`,
    `k₀ = βλ(A₀ − d)/(c(1 − βλ))`, `k₁ = −βλA₁/c`, `k₂ = βλ/c` (`fringe_forward`). "Sufficiently
    stable sequences" is taken as bounded.

11. **Exercise 19.1(a), p. 852.** *(Imprecise claim or departure.)* "Solve forward" selects the
    bounded solution; `∑ m_t² < ∞` is used only through the boundedness of `m`
    (`exercise_19_1_a_forward`). Along the optimal plan, the price is the forward sum only when
    `λ = α/(1 + α) < β^{1/2}` (item 3; `exercise_19_1_forward`).

12. **Exercise 19.2(b)–(d), pp. 853–854.** *(Imprecise claim or departure.)* The value `w` is
    finite only when `β(1 + g)² < 1` (`exercise_19_2_b`), and the maximisation in (3) has a unique
    solution when `βW ≥ 0` (`exercise_19_2_c`). The existence of a Markov perfect equilibrium
    (a fixed point `g ∈ (−1, 0)`) is proved although the exercise only asks for its definition and
    an algorithm (`exercise_19_2_d`).

13. **Printed slips.** *(Printed slip; not formalised.)* §19.1 cites "Calvo (1978)" and §19.2
    "Calvo (1979)" for the same example; Exercise 19.3 labels its demand curve "(19.1)"; Exercise
    19.3(c) has "ac a monopolist" for "act as a monopolist".
