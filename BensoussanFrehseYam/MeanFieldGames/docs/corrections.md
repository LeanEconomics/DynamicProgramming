# Corrections and departures: MeanFieldGames (Chapter 3)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 3 (The Mean Field Games,
pp. 11–14). Page numbers are the printed pages; every formula was checked on the page images.
Lean names are relative to `BFY.MeanFieldGames`. Every book item is located in the
[source map](source-map.md).

## Printed errors

1. **Cross-reference, p. 13 (before (3.12)).** "We first have from (3.1)": (3.1) is the definition
   `a = ½σσ*`. The state equation `dX = g(X, P_X, V) dt + σ(X) dw` restated as (3.12) is (2.7),
   the equation of `x̂` in the definition of the mean field game (p. 8). The formalisation states
   (3.12) as the state equation of the optimal state (`eq_3_12`, from `mfg_IsState`).
2. **Cross-reference, p. 14.** "The usual approach is to study (3.14), (3.16) directly": (3.16) is
   the data of Example 2; the forward–backward system is (3.14), (3.15) (`eq_3_14`, `eq_3_15`).
3. **Cross-reference, p. 14.** "We can then write the stochastic maximum principle (3.15) as
   follows": the stochastic maximum principle is (3.14)–(3.15); its Example 2 form is
   (3.17)–(3.18) (`eq_3_17`, `eq_3_18`).
4. **Typography, p. 14, (3.17).** `Y(T) = ∂h(X(T), Eψ(X(T))/∂x` lacks a closing parenthesis;
   read `∂h(X(T), Eψ(X(T)))/∂x` (`eq_3_17`, third conclusion).

No mathematical claim of the chapter is false as printed. Checked and correct: the sign of the
Fokker–Planck equation (3.4) against the dual operator (3.3) (`eq_3_3`, `eq_3_4`); the Itô
expansion of `dYᵢ` (the correction term `Σ a_kl ∂³u` with `a = ½σσ*`); the HJB equation
differentiated in `x` with no `∂v̂/∂x` term (envelope property; `mfg_hjb_dx`); the backward
equation (3.14) with the trace term (`mfg_smp`, `eq_3_14`); (3.17), in which no
`m`-derivative appears because the flow is frozen in a mean field game (`eq_3_17`).

## Departures

1. **Dimension.** The book works in `ℝⁿ` with controls in `ℝᵈ`. The diffusion results are proved
   for `n = d = 1` (level (b)): the Itô formula and the Itô processes available (`Monetarism`) are
   one-dimensional. Then `tr a D²φ = aφ''`, `A*φ = −(aφ)''`, `div(gm) = (gm)'`, and the trace term
   `tr((∂σ/∂x)* Z)` of (3.14) is `σ_x Z`. The `n`-dimensional statements are listed as level (c)
   in the source map.
2. **Duality (3.1)–(3.4).** The book uses the duality of `A` and `A*` without statement. It is
   proved for `φ ∈ C²` with compact support and `am ∈ C²`, `bm ∈ C¹` (`eq_3_3`,
   `mfg_drift_duality`, `eq_3_4`); the Fokker–Planck equation (3.4) itself (that the law of `x̂`
   has a density solving it) is not derived (it needs Fokker–Planck theory; level (c)).
   In the finite-state model `A*` is the transpose (`mfg_fsm_duality`, `mfg_fsm_gen_duality`).
3. **The HJB solution (3.9).** "Sufficiently smooth" is made explicit (`mfg_HJBSol`): `u ∈ C^{1,2}`
   with `u_t`, `u_x`, `u_xx` jointly continuous and bounded on `[0, T] × ℝ`, and a feedback `v̂`
   attaining the infimum (3.7) at every `(t, x)`. The HJB equation is written
   `−u_t − a u_xx = H(x, m(t), u_x)`, i.e. `−∂u/∂t + Au = H` with `Au = −a u_xx` written through the
   given second derivative `u_xx` rather than `deriv`.
4. **Admissible controls and the cost (3.10).** "For all `v(·)`" is read as: every control process
   `V(t)` (feedbacks `v(t, X(t))` included) whose state `X` is an Itô process with drift
   `g(X, m(t), V)` and diffusion `σ(X)` on `[0, T]`, with a.s. continuous paths (`mfg_IsState`),
   an integrable pathwise cost and an a.s. integrable running cost path. The Itô processes of
   `Monetarism` have bounded drift and diffusion, so the drift along the state must be bounded.
   The cost is `E[∫₀ᵀ f dt + h(X(T))]` with the time integral pathwise (`mfg_cost`), the book's
   (2.5); `BFY.Framework.fw_cost` writes it in Fubini form. The verification theorem is
   `mfg_verification_eq`, `mfg_verification_le` and, with a common initial state of law `m₀`,
   `eq_3_10`.
5. **The HJB–FP system (3.11).** The forward equation is replaced by its meaning, `m(t)` is the law
   of the optimal state (`eq_3_11`, `mfg_IsEquilibrium`), because the derivation of (3.4) from the
   SDE is out of reach. The finite-state form, with the forward ODE, is
   `BFY.FiniteStateMFG.eq_3_11` (level (a)).
6. **Envelope and Danskin properties (3.7)–(3.8).** The book assumes a smooth minimiser
   `v̂(x, m, q)`. Danskin's formula `D_qH = G` is proved for a selection `q ↦ v̂(q)` differentiable at
   `q` with `f, g` differentiable in `v` (`eq_3_8`); without differentiability of `v̂`, if `H` is
   differentiable its derivatives in `q` and `x` are those of `L` at the frozen `v̂`
   (`mfg_envelope_q`, `mfg_envelope_x`), assuming `L` bounded below.
7. **The stochastic maximum principle (3.12)–(3.15).** "A lot of smoothness" is made explicit
   (`mfg_SMPReg`): `u ∈ C^{1,3}` with equal mixed partials `u_xt = u_tx`, `u_xt`, `u_xxx` bounded
   and continuous, and `f, g, σ, h` differentiable in `x`. The derivation needs no
   differentiability of `v̂` (`mfg_hjb_dx`: the HJB equation makes `x ↦ H(x, m, u_x)`
   differentiable). The backward equation is stated as "`Y` is an Itô process with drift
   `−(∂H/∂x + σ_x Z)` and diffusion `Z`" (`mfg_smp`, `eq_3_14`). Existence and uniqueness of the
   McKean–Vlasov FBSDE by probabilistic methods (the "usual approach", [15, 31]) is not
   formalised.
8. **Example 2 (3.16)–(3.18).** For the SMP, `n = 1` and the moments are integrals against the law
   `m(t) = P_{X(t)}` of continuous `φ, χ, ψ`, so that `∫φ dm(t) = Eφ(X(t))` (`mfg_moment_eq`). The
   first variation (3.16) is proved at level (a) for densities on any measure space and
   vector-valued `φ` (`eq_3_16`).
9. **Non-vacuity.** Every hypothesis structure has a proved instance in a solved example
   (`mfg_cosModel`: `g = v + cos x`, `σ = 1`, `f = v²/2 + (sin x − cos²x)/2`, `h = sin x`,
   `u = sin x`, `v̂ = −cos x`, optimal state `x₀ + w(t)`) on the constructed Brownian motion
   `bmPath` of `Monetarism`, in place of the Ornstein–Uhlenbeck / scalar LQ instance: its value
   function has unbounded derivatives and its drift is unbounded, outside the bounded Itô processes
   used here.
