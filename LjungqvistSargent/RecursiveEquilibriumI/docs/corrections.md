# Corrections and departures: Ljungqvist and Sargent, Chapter 7

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 7, pp. 225–248. Lean names are relative to `LS.RecursiveEquilibriumI`. Every book
item is located in the [source map](source-map.md).

Items are in page order; each is marked as a printed error or as an imprecise claim or
departure.

1. **p. 227, (7.2.5)–(7.2.8), "applying the Benveniste–Scheinkman formula from chapter 3".**
   *(Imprecise claim or departure.)* Chapter 3's theory assumes bounded returns; the firm's and
   the planner's returns are unbounded quadratics. We prove the results directly against the
   admissible class `βᵗy_t² → 0` (the analogue of LS Chapter 5's `∑βᵗx_t'x_t < ∞`): the Euler
   equation plus transversality is sufficient (`qa_sufficient`), the Euler equation is necessary
   (`qa_euler_necessary`), the policy's value satisfies the Bellman equation (`qa_bellman`,
   `eq_7_2_5`, `eq_7_2_13`) and its derivative is the Benveniste–Scheinkman formula
   (`firm_envelope`, `eq_7_2_15`). The firm's policy is computed in closed form,
   `h(y, Y) = y + κ₀ − κ₂Y`, valid for `|H₁| ≤ 1` (`firmH`).

2. **p. 228, the recursive competitive equilibrium.** *(Imprecise claim or departure.)* The text
   does not say how many equilibria there are. Among linear laws with `|H₁| ≤ 1` there is exactly
   one; its `H₁` is the root in `(0, 1)` of `dβH₁² − (d(1 + β) + nA₁β)H₁ + d = 0` and
   `H₀ = (1 − H₁)A₀/A₁` (`ree_iff`, `ree_exists_unique`); the other root exceeds `1/β`.

3. **p. 228, "the mapping `M` is not a contraction … there exist admissible parameter values for
   which divergence of iterations on `M` prevails".** *(Imprecise claim or departure.)* Confirmed
   with an explicit example: for `β = 1/2`, `d = A₁ = n = 1`, `M` maps `H₁ = 0` to `1` and `1` to
   `0`, so iterating from `H₁ = 0` cycles and never converges, although the equilibrium
   `H₁ = 2 − √2` exists (`ree_iteration_diverges`, `ree_not_contraction`). "Divergence" is
   non-convergence (a two-cycle), not escape to infinity.

4. **p. 230, "if it is appropriate to apply the same terminal conditions … which it is".**
   *(Imprecise claim or departure.)* Made precise: a linear law with `|H₁| ≤ 1` is optimal for the
   planner from every `Y₀` iff it is a fixed point of `M` (`planner_iff_ree`).

5. **p. 232, "it suffices to take `X_t = [θ_t, N_{t+3}]`".** *(Imprecise claim or departure.)*
   We prove the parts that make it work: `N_{t+4} = δN_{t+3} + n_t` (`eq_7_4_1`) and the AR(1)
   forecast `θ_{t+j} = ρʲθ_t + σ∑ρ^{j−1−i}ε_{t+1+i}` (`eq_7_4_1_theta`). Rewriting the stochastic
   objective in terms of `X_t` (with `E_tθ_{t+3} = ρ³θ_t`) is not formalised.

6. **p. 233, the shadow wage `w̃_t = f₁ − f₂N_t + θ_t` written as `w̃_t = S_wX̃_t`.**
   *(Imprecise claim or departure.)* `w̃` is affine in `X̃_t = [θ_t, N_t, n_{t−1}, n_{t−2}, n_{t−3}]`;
   when `f₁ ≠ 0` no selector `S_w` works unless a constant is added to the state
   (`eq_7_4_2_shadow_affine`).

7. **p. 233, (7.4.5).** *(Printed error.)* The book prints
   `N_{t+j} = δ^{j−3}N_{t+1} + δ^{j−4}n_t + δ^{j−3}n_{t+1} + … + δn_{t+j−5} + n_{t+j−4}`. From
   `N_{t+1} = δN_t + n_{t−3}` the correct formula is
   `N_{t+j} = δ^{j−3}N_{t+3} + ∑_{i=0}^{j−4} δ^{j−4−i}n_{t+i}` (`eq_7_4_5`): the leading stock is
   `N_{t+3}`, not `N_{t+1}`, and the coefficient of `n_{t+1}` is `δ^{j−5}`, not `δ^{j−3}`.
   Counterexamples: with `δ = 1/2`, `N₀ = 1` and no entrants, `N₄ = 1/16` but the printed leading
   term gives `1/4` (`eq_7_4_5_printed_false`); raising `n₁` by one raises `N₅` by `1 = δ⁰`, not
   `δ²` (`eq_7_4_5_coeff`). The derivative formula after (7.4.5) is correct (`eq_7_4_5_deriv`).

8. **§7.4–§7.5, the expectations `E_t`.** *(Imprecise claim or departure.)* The household's and
   family's problems are formalised with a given (perfect foresight) wage sequence; by certainty
   equivalence (LS §5.3) their linear first-order conditions hold with `w_{t+j}` replaced by
   `E_tw_{t+j}`. The first-order conditions (7.4.6) and p. 237 are proved necessary
   (`eq_7_4_6`, `eq_7_5_foc`) under summability of the present values; the equilibrium
   construction from the stochastic planner (`Ã = A − BF`) is not formalised.

9. **p. 234, (7.5.1).** *(Printed error.)* The production function lacks the factor `.5` on the
   quadratic term that (7.5.5) and (7.5.8) carry; the shadow wages (7.5.7) `f₁ − f₂[U; S]` are the
   marginal products of the `.5` version, which we use (`eq_7_5_8`).

10. **p. 235, "where `U_t` is a stock of skilled labor and `S_t` is a stock of unskilled
    labor".** *(Printed error.)* The labels are swapped. (7.5.2) gives `U` one period of training
    and `S` three, the text then says unskilled labor takes one period and skilled three, the cost
    `(e/2)n²_{St}` is for the skilled pool and §7.5.1 calls the `U` present value "unskilled".
    So `U` is unskilled (lag `0` in `ttbStock`) and `S` skilled (lag `2`).

11. **p. 236, the present values `βS_U(I − (A − BF)βδ_U)⁻¹(A − BF)X_t` and
    `β³S_S(I − (A − BF)βδ_S)⁻¹(A − BF)³X_t`.** *(Imprecise claim or departure.)* The Neumann series
    needs the spectral radius of `βδ(A − BF)` below one, which we assume (`eq_7_5_pv_unskilled`,
    `eq_7_5_pv_skilled`).

12. **p. 237, (7.5.11).** *(Printed error.)* The left side is printed
    `βE_t∑_{j≥1}(βδ_U)ʲw_{U,t+j}`; consistent with the present value on p. 236 (and with the
    family's first-order condition) it is `βE_t∑_{j≥1}(βδ_U)^{j−1}w_{U,t+j}` (`eq_7_5_11`, from the
    general first-order condition `eq_7_5_foc`, which with `e > 0` reads
    `PV_S − PV_U = e·n_{St}`). Counterexample: with `β = δ_U = δ_S = 1/2`, `w_U ≡ 1`, `w_S ≡ 4` the
    corrected sides are both `2/3`, while the printed left side is `1/6`
    (`eq_7_5_11_printed_false`).

13. **p. 239, "if it exists, a Markov perfect equilibrium can be computed by iterating to
    convergence".** *(Imprecise claim or departure.)* Proved in the form: the Markov perfect
    equilibria are exactly the fixed points of the iteration (7.6.6)–(7.6.7) (`mpe_iff_fixed`).
    Convergence of the iteration is not claimed by the text and is not proved.

14. **p. 241, (7.7.4)–(7.7.7).** *(Imprecise claim or departure.)* The game is formalised with a
    discount factor `β` (Miao's `LSFinProblem`); the book's undiscounted recursions are the case
    `β = 1` (`LQGame.eq_7_7_4`–`LQGame.eq_7_7_7`). That the Riccati rule is a best response uses
    the book's assumptions `R_j, S_j ⪰ 0`, `Q_j ≻ 0` and `β > 0` (`LQGame.lq_best1`,
    `LQGame.lq_best2`); a solution of the coupled recursions is an MPE (`LQGame.lq_mpe`).

15. **p. 242, "(7.7.4) and (7.7.6) are a system of … linear equations in the … unknowns".**
    *(Imprecise claim or departure.)* Proved (`eq_7_7_linear`); the system need not have a
    unique solution in general (the text does not claim it does), so existence of an MPE is shown
    only in a case where it decouples, `B₂ = 0` (`LQGame.lq_mpe_exists_B2_zero`).

16. **p. 243, the demand schedule `S_t = dp_{it} + B`.** *(Printed error.)* With
    `S_t = [S_{1t}, S_{2t}]'` and `d` a `2 × 2` matrix, the price must be the vector
    `p_t = [p_{1t}, p_{2t}]'`. (Judd's example is not formalised.)

17. **p. 245, Exercise 7.2(a)(iii).** *(Printed numerical slip.)* The exact equilibrium at the
    printed parameters has `.95245906270392 < H₁ < .952459062703925` and
    `95.08187459215 < H₀ < 95.08187459216` (`exercise_7_2_a`); the printed
    `H₀ = 95.08187459215024` differs from the exact `95.0818745921503524…` in its last three
    digits (floating point). Candidates (i) and (ii) are not equilibria (`exercise_7_2_a`).

18. **p. 245, Exercise 7.1(c).** *(Imprecise claim or departure.)* The exercise asks for olrp.m
    output; the exact solution is `h₀ = 3781/39`, `h₁ = 1`, `h₂ = −361/7800`
    (`exercise_7_1_c`). Note `h₁ = 1`: the firm's output has a unit root in its own state.

19. **p. 247, Exercise 7.6(b), "`W_j(k)` is the value of
    `u(c_{T−j}) + βu(c_{T−j+1}) + … + β^{T−j}u(c_T)`".** *(Printed error.)* The sum has `j + 1`
    terms with weights `1, β, …, βʲ`; the last weight is `βʲ`, not `β^{T−j}`
    (`exercise_7_6_b_sum`). Counterexample: `u(c) = log(1 + c)`, `f(k) = k`, `β = 1/2`, `T = 3`,
    `σ₁ ≡ 0`, `k = e − 1`: `W₁(k) = 1/2` but the printed expression is `1/4`
    (`exercise_7_6_b_printed_false`).

20. **p. 248, Exercise 7.7.** *(Imprecise claim or departure.)* The reservation-wage form of the
    decision rule (b) is proved for employed values bounded across `U`
    (`exercise_7_7_a`, `exercise_7_7_b`); ties are resolved as acceptance. The acceptance rate (c)
    is `φ(U) = μ{w ≥ w̄(U)}`, which equals `1 − F(w̄(U))` only when the offer distribution has no
    atom at `w̄(U)` (`exercise_7_7_c`). The recursive competitive equilibrium (d) is shown
    non-vacuous by a degenerate offer distribution (`exercise_7_7_d`); existence for a general
    `F` is not formalised.
