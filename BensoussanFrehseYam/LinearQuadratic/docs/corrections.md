# Corrections and departures: LinearQuadratic (Chapter 6)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 6, printed pp. 45–57. Every
formula below was read from the page images. Lean names are relative to `BFY.LinearQuadratic`
unless qualified. Every book item is located in the [source map](source-map.md).

## Printed errors

1. **(6.28), p. 49: the linear term lacks `x`.** The book writes
   `u(x, t) = ½x*P(t)x + ρ*(t) + τ(t)`: `ρ*(t)` is a row vector added to scalars. The text then
   uses `Du = Px + ρ` (in the `z` equation and in (6.31)), so the ansatz is
   `u = ½xᵀPx + ρ(t)ᵀx + τ(t)`. With it, (6.25) holds for all `x` iff (6.29), (6.31) and the
   (unprinted) `τ` equation hold (`eq_6_29_residual`, `eq_6_29_iff`), and (6.26) iff the printed
   terminal values (`eq_6_26_iff`). The printed form is ill-typed, so there is no counterexample
   to state.
2. **(6.32), p. 50: the sign of the `EX` term.** The drift prints
   `−(Q̄S − S*Q̄(I − S))EX(t)` and the terminal value `−(Q̄_TS_T − S_T*Q̄_T(I − S_T))EX(T)`. The
   `x`-gradient of `H + (EY)ᵀĀx − zᵀ(I − S)ᵀQ̄Sx` gives `−(Q̄S + SᵀQ̄(I − S))EX`
   (`eq_6_32_grad`), and only this sign gives the coefficient `Q + (I − S)ᵀQ̄(I − S)` of (6.34)
   (`eq_6_34_mean`, through `BFY.RiccatiODE.ric_eq_6_32_coeff`). The printed sign gives a
   different coefficient: `BFY.RiccatiODE.ric_eq_6_32_printed` (`Q = 0`, `Q̄ = 1`, `S = 2`:
   `−3 ≠ 1`).
3. **p. 54, the relation for `q(T)`: a stray factor `L`.** The book prints
   `q(T) = x₀e^{∫(r − α*(σσ*)⁻¹α)} + L(1 + γq(T))/γ[1 − e^{−∫α*(σσ*)⁻¹α}]`. Without `L` this is
   the value at `T` of the solution of the mean equation (`lq_mv_q_ode`), and its unique
   solution is (6.52) (`eq_6_52`). With a factor `L`, the value (6.52) satisfies the relation only
   if `L = 1` (when `∫β ≠ 0` and `x₀e^{∫r} + e^{∫β}/γ ≠ 0`): `lq_mv_stray_L`.
4. **(6.53), p. 55: a missing vector factor.** The book prints
   `v̂ = −(σσ*)⁻¹α + (1/x)(1 + γq(T))/γ · exp(−∫_t^T r)`, a vector in `ℝᵐ` plus a scalar. From
   (6.45) at the ansatz, `v̂ = (σσᵀ)⁻¹α · [−1 + (1 + γq(T))/(γx) · exp(−∫_t^T r)]` (`eq_6_53`). For
   `m = d = 1` the printed formula is a number and is wrong: `σ = 2`, `α = 1`, `x = 1`,
   `(1 + γq(T))/γ · e^{−∫r} = 1` give `3/4` printed against `0` (`lq_mv_eq_6_53_printed`).
5. **p. 56, the variance expansion uses `∂²Ψ/∂x²` for `(∂Ψ/∂x)²` and drops `γ`.** The book has
   `(EΨ(x(t + ε)))² − E(Ψ(x(t + ε))²) = −εx²(∂²Ψ/∂x²)|σ*v|² + o(ε)` and then
   `V ≥ EV(x(t + ε), t + ε) − (ε/2)x²(∂²Ψ/∂x²)|σ*v|² + o(ε)`. The left side is `−Var Ψ(x(t + ε))`,
   so the correct expansion is `−εx²Ψ_x²|σᵀv|² + o(ε)`, and the second display carries the factor
   `γ`: `−(γε/2)x²Ψ_x²|σᵀv|²`. Proved exactly for one Brownian motion, the frozen control and
   affine `Ψ(y) = py + k`: the gap is `−p²x²e^{2mε}(e^{c²ε} − 1)` (`eq_6_56_spike`), with right
   derivative `−p²x²c²` at `ε = 0` (`lq_tc_spike_deriv`, `lq_tc_spike_corrected`). The printed
   form (with `Ψ_xx = 0`) would make the gap `o(ε)`; this is false whenever `pxc ≠ 0`
   (`lq_tc_spike_printed`).
6. **(6.56), p. 56: the printed HJB equation has no finite maximum.** With `∂²Ψ/∂x²` in the
   bracket, and `V_xx = Ψ_xx = 0` for the stated solution, the bracket is `xV_x vᵀα`, which is
   unbounded above in `v` for `x ≠ 0`, `α ≠ 0` (`lq_tc_hjb_printed`), so the stated `V` cannot
   satisfy the printed equation. The corrected equation
   `V_t + V_x rx + max_v[xV_x vᵀα + (x²/2)(V_xx − γΨ_x²)vᵀσσᵀv] = 0` is solved by the corrected
   (6.57)–(6.58) for `x ≠ 0` (`eq_6_56`, `eq_6_57_psi`).
7. **(6.57)–(6.58), p. 56: the inverse on `σσ*` is missing.** The book prints `α*(σσ*)α` in `V`
   and `Ψ` and `(σσ*)α` in `v̂`; the maximiser of the corrected bracket is
   `e^{−∫_t^T r}/(xγ) · (σσᵀ)⁻¹α` and the rate in `V` must be `β = αᵀ(σσᵀ)⁻¹α`: with any other
   rate `b` the residual is `(β − b)/(2γ)` (`lq_tc_residual_rate`); for `σ = 2`, `α = 1`,
   `ασσᵀα = 4 ≠ 1/4` (`lq_tc_eq_6_57_printed`).
8. **(6.63), p. 57: `−R⁻¹B*r(t)` should be `−BR⁻¹B*r(t)`.** `R⁻¹Bᵀr ∈ ℝᵈ` cannot be added to a
   state drift in `ℝⁿ`; with the feedback (6.62) the drift `Ax + Āz + Bv̂(x)` is
   `(A − BR⁻¹BᵀP)x − BR⁻¹Bᵀr + Āz`, as in (6.5) and (6.7) (`eq_6_63_drift`). Ill-typed, so no
   counterexample.
9. **p. 50, "this system always has a solution, provided (6.35)" — precision.** True of the mean
   system (6.34) (`BFY.RiccatiODE.ric_mftc_mean_system_exists`). The MFTC ansatz also needs `P`
   solving (6.29), which (6.35) does not provide: for scalar data with (6.35) holding (both
   matrices `0`) and `Q_T + Q̄_T = −1`, (6.29) has no solution on `[0, T]`, `T ≥ 1`
   (`lq_mftc_needs_6_9`, through `BFY.RiccatiODE.ric_indefinite_blowup`). Under (6.35) together
   with the hypotheses of (6.9) the whole system (6.29)–(6.31) is solvable (`lq_mftc_solvable`).
10. **p. 56: the stated time-consistent solution fails at `x = 0`.** At `x = 0` the bracket of
    the corrected (6.56) vanishes for every `v`, and `V_t = −β/(2γ) ≠ 0` when `β ≠ 0`
    (`lq_tc_hjb_zero`); the feedback (6.58) has `x` in the denominator. The solution holds on
    `x ≠ 0` (`eq_6_56`).
11. **p. 46, "unique positive symmetric solution"; p. 48, "(6.17) equivalent to (6.21)".** Both
    are corrected in the tool project and only pointed to: "positive" is positive semidefinite
    (`BFY.RiccatiODE.ric_zero_solution`); solvability of (6.17) does not imply solvability of
    (6.21) (`BFY.RiccatiODE.ric_eq_6_17_solvable`). The converse direction holds (`eq_6_22`).
12. **Cosmetic.** `A ∗ Y` for `A*Y` in (6.15), (6.17), (6.32), (6.34); "stocastic" (p. 47);
    "`0(ε)`" for `o(ε)` (p. 56); `rxds` and `αdt` mixed in (6.54); "Conversely" (p. 50) means
    "in contrast"; "Frechet"/"Gateux" (p. 52).

## Departures

1. **The measure through its first moment.** The data (6.1)–(6.3) depend on `m` only through
   `z = ∫ξm(ξ)dξ`, which is the argument of `lq_f`, `lq_g`, `lq_h`, `lq_H`. The derivative in
   `m` (6.23) is the directional derivative along a change `w` of the first moment
   (`eq_6_23`), and (6.24) is stated for a finite weighted population (`eq_6_24`).
2. **The HJB equations as polynomial identities.** (6.4) and (6.25) are verified pointwise for the
   quadratic ansatz: gradient and Hessian as directional derivatives (`eq_6_6_grad`,
   `eq_6_6_hess`), the time derivative within `[0, T]` (`eq_6_6_time`), entrywise for matrices
   (the `BFY.RiccatiODE` convention).
3. **The Fokker–Planck equation through its first moment** (level (b)). `eq_6_7` assumes that the
   first moment of the flow moves as (6.5) prescribes for the test function `x`, with integrable
   first moments; the instance is the Dirac flow along a solution of (6.7) (`lq_eq_6_7_dirac`).
   Well-posedness of (6.5) is level (c).
4. **The maximum principle through expectations at a fixed time.** (6.15) and (6.32) are used
   through their drifts and terminal values (`eq_6_15_grad`, `eq_6_32_grad`) and the expectation
   step to (6.17), (6.34) (`eq_6_17_mean`, `eq_6_34_mean`); the forward–backward SDE is the
   Chapter 3/4 theorem for `n = 1`.
5. **The closed-loop SDE for `n = d = 1`.** `eq_6_63` uses `Cochrane.Monetarism.TidyR12SDEExist.
   sde_existsUnique` with continuous coefficient paths `P`, `r`, `z`; the Gaussian law of the
   state and `E x̂(t) = z(t)` are deferred (source map).
6. **Mean–variance coefficients.** `r` and `β = αᵀ(σσᵀ)⁻¹α` are continuous functions of time
   (the book allows time dependence); the vector `α`, the matrix `σ ∈ L(ℝᵈ; ℝᵐ)` and `σσᵀ ≻ 0`
   enter pointwise. The equation for `q` is verified for its closed form (`lq_mv_q_ode`) rather
   than derived from the Fokker–Planck equation (6.51).
7. **The spike expansion** is computed exactly for one Brownian motion and an affine `Ψ` (the case
   of (6.57)), using the geometric Brownian motion of `Monetarism` (`lq_tc_spike_state`), instead
   of the general Taylor argument of Section 4.4.
8. **Not formalised (level (c))**: Fokker–Planck equations with control in the volatility and
   Dirac data (6.40), (6.47), (6.51); the first variation (6.42)–(6.44); optimality of the
   precommitment feedback and the equilibrium property of (6.58); the approximate Nash property of
   Section 6.5.
