# Corrections and departures: Ljungqvist and Sargent, Chapter 5

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 5, pp. 129–155. Lean names are relative to `LS.LinearQuadraticDP`. Every book item
is located in the [source map](source-map.md).

Items are in page order; each is marked as a printed error or as an imprecise claim or
departure.

1. **p. 131, "under particular conditions … (5.2.6) has a unique positive semidefinite solution
   approached by (5.2.7)".** *(Imprecise claim or departure.)* Made precise with Miao's
   Propositions 9.3.1–9.3.2: `R ≻ 0`, `Q ≻ 0` and `(√βA, √βB)` stabilizable (`eq_5_2_7`,
   `eq_5_2_9`), or `R = L'L` with `(√βA, L)` detectable (`eq_5_2_7_detectable`).

2. **p. 131, footnote 2, "if the eigenvalues of `A` are bounded in modulus below unity".**
   *(Imprecise claim or departure.)* Proved for the discounted problem with `√βA` stable (which
   the undiscounted `A` stable implies for `β ≤ 1`), for every `R ⪰ 0`; convergence holds from
   every `P₀ ⪰ 0` (`footnote_5_2`).

3. **p. 132, the policy improvement algorithm.** *(Imprecise claim or departure.)* The book states
   the algorithm; convergence is beyond the text (proposal decision 5) and is proved for `R ≻ 0`,
   `Q ≻ 0`: every iterate is admissible, costs decrease and converge to the Riccati solution
   (`policy_iteration`, `pi_converges`). `R ≻ 0` (or a detectability condition) is needed for the
   improved policy to be stable; the proof uses the Lyapunov inequality `T_{F'}P ⪯ P`
   (`pi_stable_of_le`).

4. **p. 133, Gaussian shocks.** *(Imprecise claim or departure.)* Only `Eε = 0` and `Eεε' = I`
   are used (Miao's `LSShockLaw`), for (5.3.4)–(5.3.6) and certainty equivalence (`eq_5_3_4`,
   `certainty_equivalence_5_3`).

5. **p. 133, (5.3.6) prints `B'P'B`.** *(Printed error, harmless.)* `P` is symmetric, so this is
   `B'PB` (`eq_5_3_6`).

6. **p. 134, "`Eε'C'PCε = trace(PCC)'`".** *(Printed error.)* It is `trace(PCC')`
   (`eq_5_3_trace`).

7. **p. 134, "through `d` the objective function (5.3.3) depends on `CC'`".** *(Printed error.)*
   (5.3.3) is `Eεε' = I`; the reference should be to the value function (5.3.4) (or the objective
   (5.3.1)) (`eq_5_3_4`).

8. **p. 136, stability through an eigenvalue decomposition.** *(Imprecise claim or departure.)*
   Proved over `ℂ` for diagonalisable `A − BF` (`stab_eigen_stable_iff`); without the
   distinct-eigenvalue assumption the same equivalence is Miao's `ls_stable_iff_tendsto`.

9. **p. 136, Proposition 1, "if a solution to the undiscounted regulator exists".** *(Imprecise
   claim or departure.)* Read as "along a path of finite cost" (`proposition_5_1`); for the
   Riccati solution the closed loop is then stable (`proposition_5_1_closed_loop`).

10. **p. 137, "under assumption A.2, `R` is similar to a triangular matrix `R*`".** *(Imprecise
    claim.)* The displayed `R = T'diag(R*₁₁, 0)T` with `T` nonsingular is a congruence to a block
    diagonal matrix, not a similarity to a triangular one. By the spectral theorem `T` can be
    taken orthogonal, and then it is also a similarity (`assumption_A2`); Proposition 2 is
    proved coordinatewise for the positive diagonal entries (`proposition_5_2`).

11. **p. 137, the stability Theorem.** *(Imprecise claim or departure.)* `Q ≻ 0` (maintained on
    p. 130) is used (`theorem_5_4`).

12. **p. 138, "a time `t = 0` counterpart to the second equation of system (5.5.1)".** *(Printed
    error.)* The equation is in (5.5.2) (`eq_5_5_2`).

13. **p. 140, the recursion `W_{12,t} = W₁₁^{t−1}W_{12,t−1} + W_{12,t−1}W₂₂^{t−1}`.** *(Printed
    error.)* False for `t ≥ 3`: with scalar blocks `2, 1, 3` it gives `W_{12,3} = 65`, while the
    upper-right entry of `W³` is `19` (`eq_5_5_9_printed_false`). The correct recursion is
    `W_{12,t} = W₁₁W_{12,t−1} + W₁₂W₂₂^{t−1}` (`w12`, `eq_5_5_9`).

14. **pp. 140–141, "Let `V^{ij}` denote the `(i, j)` piece of the partitioned `V⁻¹`".**
    *(Printed error, harmless.)* Stated twice.

15. **pp. 140–141, the triangularisation and (5.5.13).** *(Imprecise claim or departure.)* The
    argument is proved for a real `V` with `MV = VW`, `W` block upper triangular, every eigenvalue
    of `W₂₂` outside the unit circle and `V₁₁` invertible (which the book uses tacitly); the
    stability of `W₁₁` is not needed. The conclusion is strengthened (decision 5): the stable set
    `{y₀ : Mᵗy₀ → 0}` is exactly the graph of the stabilising Riccati solution `P`, and
    `P = V₂₁V₁₁⁻¹` (`lag_stable_graph`, `lag_M_graph`, `eq_5_5_13`). A worked instance of all
    hypotheses (`A = B = Q = R = 1`, `P = φ` the golden ratio) is `lag_example`. "`μ_t = Px_t` by
    (5.4.1)" is replaced by the graph invariance `M(x, Px) = ((A − BF)x, P(A − BF)x)`.

16. **p. 143, (5.6.3b) prints the last factor as `GΣ_tA`.** *(Printed error.)* It is `GΣ_tA'`; the
    printed form is not conformable unless `n = m`, and then it is a different matrix
    (`eq_5_6_3b`, `eq_5_6_3b_printed_false`).

17. **pp. 142–143, the Kalman filter.** *(Imprecise claim or departure.)* As in Chapter 2
    (`LS.TimeSeries`), the filter is the linear-projection (second-moment) version, equal to the
    conditional expectation in the Gaussian case, with `R = DD'` (`eq_5_6_2`, `eq_5_6_5`).

18. **p. 144, Appendix A, the discrete Sylvester equation.** *(Imprecise claim or departure.)*
    The criterion `λᵢδⱼ ≠ 1` is proved over `ℂ` for invertible `D` (`appA_sylvester`), and the
    Lyapunov case for invertible `A` (`appA_lyapunov`); "has a unique solution" is read as "for
    every `C`". The matrix derivatives `∂/∂A`, `∂/∂B` are stated entry by entry
    (`appA_deriv_A`, `appA_deriv_B`).

19. **p. 147, Exercise 5.5.** *(Imprecise claim or departure.)* The conditional expectation is
    taken through the decomposition `x_{t+j} = Aʲx_t + ∑ w_{t+k+1}A^{j−1−k}C`, whose shock terms
    have zero conditional mean (`exercise_5_5_decomp`); the sum is finite when `ρ(βA) < 1`
    (`exercise_5_5`).

20. **p. 147, Exercise 5.6(b).** *(Imprecise claim or departure.)* The sufficient condition proved:
    `0 < β < 1` and the roots of `μ² − √βρ₁μ − βρ₂ = 0` inside the unit circle make `√βA` stable
    (`exercise_5_6_b`), so the Lyapunov equation of 5.6(a) is uniquely solvable
    (`exercise_5_6_a`).

21. **p. 148, Exercise 5.7, assumptions.** *(Imprecise claim or departure.)* `γ₁ > γ₂ > 0` alone
    does not give two stationary rates above one; the analysis assumes `γ₂ + g < γ₁` and a
    positive discriminant `(γ₁ + γ₂ − g)² > 4γ₁γ₂` (`cagan_roots`), which hold at the book's
    numbers for `g = .05` and `g = .075` (`exercise_5_7_numbers`). Then `1 < λ₁ < λ₂ < γ₁/γ₂`,
    the equilibria are exactly the paths with `p₀ ≥ M₀/(γ₂(λ₂ − 1))` (`exercise_5_7_b`), the
    rates are `λ₁ ≈ 1.0010`, `λ₂ ≈ 1.9980`.

22. **p. 148, Exercise 5.7(d)–(e), the part references.** *(Printed error.)* Part (d) says "lower
    than the one you computed in part b" and (e) compares "part b and part c"; the rates are
    computed in parts (c) and (d) (`exercise_5_7_c`, `exercise_5_7_d`, `exercise_5_7_e`).

23. **p. 149, Exercise 5.8, "with a distorting taxes", `W(T) = w₁T_t + .5w₂T_t²`.** *(Printed
    error, harmless.)* Typographical; the loss is `W(T_t)` (`exercise_5_8_a`).

24. **p. 151, Exercise 5.9, "We assume that `βγ(1 − δ) = 1`".** *(Printed error.)* With
    `c + i = γk + d` and `k' = (1 − δ)k + i` the gross return on capital is `γ + 1 − δ`, so the
    Hall–Friedman condition is `β(γ + 1 − δ) = 1`; at `β = δ = 1/2`, `γ = 4` the printed condition
    holds while `β(γ + 1 − δ) = 9/4` (`exercise_5_9_return`).

25. **pp. 152–154, Exercises 5.11–5.12, "A competitive firms sells", "observes `P_t`".** *(Printed
    error, harmless.)* Typographical (`p_t`) (`exercise_5_11_a`, `exercise_5_12_a`).

26. **pp. 154–155, Exercises 5.13–5.14.** *(Printed error, harmless.)* `ε` denotes both the asset
    penalty and the shock (written `pen` in Lean), "`ǫ_{t+]}`" is a typo, and the income intercept
    `(1 − ρ₁ − ρ₂)` lacks the mean `μ_y` (`exercise_5_13_a`, `exercise_5_14_a`).
