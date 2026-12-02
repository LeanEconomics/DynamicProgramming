# Corrections and departures: Framework (Chapters 1–2)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapters 1–2, pp. 1–10. Lean names are
relative to `BFY.Framework`. Every item is located in the [source map](source-map.md). No printed
formula of Chapters 1–2 is wrong; the items below are one imprecision and the departures of the
formalisation.

## Corrections

1. **(2.4), p. 8: "differentiable" where Lipschitz is needed.** The text assumes `g, σ, f, h`
   "differentiable in both x, v" and infers that (2.3) has a unique solution for a Lipschitz
   feedback. The existence theorem behind that inference needs `g` and `σ` Lipschitz in the state
   (and `g` in the control); differentiability, even with the linear growth (2.6), does not give it:
   `x ↦ x sin x` is differentiable with `|x sin x| ≤ |x|` but is not Lipschitz, since its
   derivative is `2πn` at `x = 2πn` (`fw_xsin_not_lipschitz`), so it is not an admissible
   coefficient (`fw_xsin_not_sdeCoeff`). We assume Lipschitz continuity
   (`fw_CoeffAssumptions.g_lip`, `fw_CoeffAssumptions.sig_lip`). The printed claim is not refuted:
   with non-degenerate `σ` (2.2), strong uniqueness for rougher drifts holds by Zvonkin–Veretennikov
   theory, which is beyond the text and not formalised. Also, `σ` and `h` do not depend on `v`, so
   "differentiable in both x, v" applies to them in `x` only.

## Departures

2. **Abstract relational form.** The text defines MFG and MFTC for the SDE (2.3). The abstract
   definitions (`fw_Problem`, `fw_IsMFG`, `fw_IsMFTC`) replace the SDE by a relation
   `adm v m p` ("`p` is a law flow of the state under `v` against the frozen flow `m`, with a
   well-defined cost") and a cost `J v m p`. In the book's functional form `fw_ofLaw` (unique
   law, cost depending on `(v, m)`) they are literally (2.8) and (2.12) (`eq_2_8`, `eq_2_12`).
3. **McKean–Vlasov uniqueness.** (2.9)–(2.11) presuppose that each feedback `v` has a unique
   McKean–Vlasov law `m_v`. `fw_IsMFTC` compares with every McKean–Vlasov law of every `v`; under
   uniqueness it is exactly (2.11) (`eq_2_11`). Well-posedness of McKean–Vlasov equations is level
   (c).
4. **Dimension.** The diffusion model is formalised for a scalar state and control (`n = d = 1`),
   the setting of the scalar SDE theory in `Monetarism`. The `n`-dimensional case is level (c).
5. **Time regularity of the drift.** The book allows feedbacks measurable in `t`. The scalar SDE
   theory used (`Cochrane.Monetarism.TidyR12SDEExist.sde_existsUnique`) requires the drift to be
   continuous in `t` (uniformly, with modulus growing like `1 + |x|`), so
   `fw_FeedbackAssumptions.time` asks this of `t ↦ g(x, m(t), v(t, x))`.
6. **Solutions in mean square.** "Continuous adapted process" becomes a mean-square continuous
   adapted square-integrable process (`MSIntegrand`), and uniqueness is a.s. at every `t ∈ [0, T]`
   (`eq_2_3`). The initial state `ξ` is `𝓕₀`-measurable and square integrable; the admissible
   filtration makes it independent of the Wiener increments, as the book requires.
7. **Laws, not densities.** `m(t)` enters `g, f, h` as a measure on `ℝ` in the diffusion problem
   (`fw_diffProblem`), not as an `L¹` density (Remark 1): the existence of densities is level (c).
   In `fw_ScalarModel` the mean field argument is an arbitrary type.
8. **The cost (2.5) in law form and Fubini order.** `J = ∫₀ᵀ ∫ f(x, m(t), v(t, x)) p(t)(dx) dt +
   ∫ h(x, m(T)) p(T)(dx)` (`fw_cost`), i.e. `∫₀ᵀ E[f] dt + E[h]` rather than `E[∫₀ᵀ f dt + h]`: a
   mean-square continuous solution carries no joint measurability in `(t, ω)`. Under (2.6) every
   time slice is integrable with a uniform bound and `|J| ≤ CT + C` (`eq_2_5`); interval
   integrability of the running cost follows once it is measurable in `t`
   (`fw_runCost_intervalIntegrable`), which the Ornstein–Uhlenbeck instance proves by continuity
   (`fw_ou_adm`).
9. **Admissibility.** As in `FiniteStateMFG`, the competitors in (2.8) and (2.12) are the feedbacks
   with a law flow and an integrable running and terminal cost (`fw_diffProblem`,
   `BFY.FiniteStateMFG.fsm_IsMFG`); the book's "∀ v(·)" leaves this implicit.
