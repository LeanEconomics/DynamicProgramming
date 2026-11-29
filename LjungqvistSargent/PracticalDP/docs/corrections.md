# Corrections and departures: Ljungqvist and Sargent, Chapter 4

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 4, pp. 115–128. Lean names are relative to `LS.PracticalDP`. Every book item is
located in the [source map](source-map.md).

Items are in page order; each is marked as a printed error or as an imprecise claim or
departure.

1. **p. 116, "satisfies equation (18.2.3)".** *(Printed error.)* A dangling cross-reference: the
   Bellman equation displayed just above is unnumbered in this chapter. Its grid version is (4.2.3)
   (`SavingsGrid.eq_4_2_3`).

2. **p. 116, the assumptions `β(1 + r) < 1` and `u` strictly increasing and concave.** *(Imprecise
   claim or departure.)* They are not needed for (4.2.3), its uniqueness, convergence of iteration
   and existence of an optimal grid policy (`SavingsGrid.eq_4_2_3`, `SavingsGrid.eq_4_2_3_unique`,
   `SavingsGrid.savings_vfi`, `SavingsGrid.savings_policy_exists`). What is needed, and not stated,
   is that some grid point is affordable in every state, so that the maximum in (4.2.3) is over a
   nonempty set (`SavingsGrid.affordable`); it holds for a nonnegative increasing grid with `r ≥ 0`
   and `ws̄ⱼ ≥ 0` (`savings_affordable_of`, instance `savingsExample`).

3. **p. 117, the bookkeeping (4.3.1)–(4.3.2).** *(Imprecise claim or departure.)* The row maximum
   runs over all grid points `h` and so ignores `c ≥ 0`. It is the Bellman operator of (4.2.3) only
   when every grid point is feasible (or `u` is extended to negative consumption); `bookT_eq_T` and
   `bookT_iterate_tendsto` state it for that problem. (4.3.1)–(4.3.2) are proved for general `m`,
   not only `m = 2` (`eq_4_3_1`, `eq_4_3_2`).

4. **p. 118, "Putterman".** *(Printed error.)* The name is Puterman (twice).

5. **p. 119, "Newton's method for finding the zero of `Bv = v`".** *(Printed error.)* Policy
   iteration is Newton's method for the zero of `B`, i.e. for `Bv = 0` (`eq_4_4_2`): the Newton step
   `v − (βP_{n+1} − I)⁻¹Bv` is `v_{P_{n+1}}` (`howard_newton`).

6. **p. 119, "`(βP_{n+1} − I)` can be regarded as the gradient of `Bv_{Pₙ}`".** *(Imprecise claim or
   departure.)* `B` is a maximum of affine maps and is not differentiable in general; `βP_{n+1} − I`
   is a subgradient: `Bu ≥ Bv + (βP_{n+1} − I)(u − v)` for all `u` (`howard_subgradient`).

7. **p. 120, "a′ = g(k, s)".** *(Printed error.)* The policy is `g(a, s)` (`howardJ`, `howardR`).

8. **p. 121, modified policy iteration.** *(Imprecise claim or departure.)* The book describes the
   scheme (for `k ≥ 2` Bellman iterations per round) without a convergence statement. We prove that
   from the value of a feasible policy every round improves at least as much as the Bellman
   iterations, the iterates increase to the value function with `‖wⱼ − v*‖ ≤ β^{(k+1)j}‖w₀ − v*‖`,
   and a fixed point of the scheme is the value function (`howard_mpi_step_ge`, `howard_mpi_rate`,
   `howard_mpi_converges`, `howard_mpi_stop`). Indexing: `howardMPIStep k` performs `k + 1` Bellman
   iterations, so the book's `k` is our `k + 1`.

9. **p. 122, `w = [1 − βP diag(λ^{1−γ})]⁻¹1`.** *(Imprecise claim or departure.)* The first `1` is
   the identity matrix `I` (the printed expression subtracts a matrix from a scalar). The inverse
   exists, and (4.6.3) has a unique solution, when `ρ(βP diag(λ^{1−γ})) < 1`, which the text does
   not state (`eq_4_6_3_solution`); `β maxⱼ λⱼ^{1−γ} < 1` suffices (`sb_specRad_lt_one`). Under it
   the series (4.6.1), computed path by path, converges to `u(c₀)w(λ₀)` (`eq_4_6_1`), and `w ≥ 1`
   (`sb_w_ge_one`). The guess-and-verify step needs `γ ≠ 1` (CRRA `u` is undefined at `γ = 1`) and
   `λⱼ > 0` (`eq_4_6_3`).

10. **p. 122, Example 2.** *(Imprecise claim or departure.)* The book allows `σ ≤ 0`; at `σ = 0`
    (4.6.5) is undefined (`2/σ`). It is the limit: `R_t(V) → E_t V` as `σ ↑ 0` (`sb_R_tendsto`). For
    `σ < 0`, `R_t` is monotone, shifts constants and lies below `E_t` (`sb_R_monotone`,
    `sb_R_add_const`, `sb_R_le_expect`). The book's state `(c, λ)` is continuous; we answer the
    exercise left to the reader on a finite state space with a given one-period return `h`: `V ↦ h +
    βR(V)` is a `β`-contraction with a unique, globally stable fixed point (`eq_4_6_4`).

11. **p. 123, Example 3 with i.i.d. growth.** *(Imprecise claim or departure.)* The text gives the
    procedure, not the closed forms. With i.i.d. growth `w ≡ 1/(1 − βEλ^{1−γ})` (`sb_iid_w`, with `ρ
    = βEλ^{1−γ}`, `sb_iid_specRad`), the right side of (4.6.6) is `u(c₀)/(1 − β(Eλ)^{1−γ})`
    (`sb_iid_rhs`, needing `β(Eλ)^{1−γ} < 1`, unstated), so `Ω` solves `(1 + Ω)^{1−γ} = (1 −
    βEλ^{1−γ})/(1 − β(Eλ)^{1−γ})` (`eq_4_6_6_iid`, `sb_omega_exists`), and every solution has `Ω ≥
    0` for `γ > 0`, `γ ≠ 1` (`sb_omega_nonneg`), by Jensen's inequality for `x^{1−γ}` proved from
    the weighted AM–GM inequality (`sb_jensen_rpow_neg`, `sb_jensen_rpow_le`); Mathlib has no
    convexity of `x^p` for `p < 0`.

12. **p. 125, `p(a) = 1 − exp(ra)`, `r > 0`.** *(Printed error.)* Sign error. With the printed `p`,
    `p(a) < 0` for every `a > 0`, so it is not a probability (`pn_printed_p_neg`). With `p(a) = 1 −
    exp(−ra)`: `p(a) ∈ [0, 1)` (`pn_p_mem`), `p′(a) = re^{−ra}`, `p′(0) = r` (`pn_p_hasDerivAt`),
    and (4.7.3) is the maximising effort (`eq_4_7_3`) with first-order condition `βp′(a)(Vᵉ − Vᵘ) =
    1` (`pn_effort_foc`). The bound of step 1, `V̄ᵘ = Vᵉ − 1/(βp′(0))`, is the threshold for
    positive effort (`pn_effort_pos_iff`). (4.7.3) also needs `Vᵉ > Vᵘ`: for `Vᵉ ≤ Vᵘ` the logarithm
    is undefined; `eq_4_7_3` assumes `Vu < Ve`.

13. **p. 126, (4.7.4) "for `x ∈ ℝ`".** *(Printed error.)* `Tₙ(x) = cos(n cos⁻¹x)` holds only on
    `[−1, 1]` (`eq_4_7_4`). Off `[−1, 1]` it fails: `T₁(2) = 2` but `cos(cos⁻¹2) = 1`
    (`pn_eq_4_7_4_counterexample`).

14. **p. 126, "x_k is the zero of the kth Chebyshev polynomial".** *(Printed error.)* The `x_k`, `k
    = 1, …, m`, are the `m` zeros of `T_m` (`eq_4_7_6`). The printed claim is false: for `m = 2`,
    `x₁ = cos(π/4)` and `T₁(x₁) = √2/2 ≠ 0` (`pn_node_not_kth_zero`).

15. **p. 126, "evaluate f(x) at n + 1 carefully chosen points".** *(Imprecise claim or departure.)*
    The next sentence (and (4.7.7)) uses `m ≥ n + 1` points; `eq_4_7_7` is proved for any `m ≥ n +
    1`.

16. **p. 127, the algorithm of §4.7.3.** *(Printed error.)* Typographical slips: "`V_rmaut`" is
    `V_aut` (a LaTeX `\rm` leak); "`cⱼ = 0, …, n`" means `cⱼ = 0`, `j = 0, …, n`; step 3 writes the
    interval as `[1, −1]`; in step 7 the minimisation is at the node, `C_{i+1}(V_ℓ) = min_{Vᵘ}
    C̃ᵢ(V_ℓ, Vᵘ)`, not `min_{Vᵘ} C̃ᵢ(Vᵘ)`; in step 8 "`C_{j+1}`" is `C_{i+1}`, and "return to step
    5" (which re-initialises the coefficients) should be "return to step 6". The algorithm makes no
    convergence claim and is not formalised.
