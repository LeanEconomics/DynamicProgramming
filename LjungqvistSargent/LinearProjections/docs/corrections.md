# Corrections and departures: Ljungqvist and Sargent, Appendix B

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Appendix B, pp. 1385–1389. Lean names are relative to `LS.LinearProjections`. Every book
item is located in the [source map](source-map.md).

## Departures

1. **p. 1385, Theorem B.1.1: `Σ_xx` must be invertible.** Formula (B.1.1) uses `Σ_xx⁻¹`, and the
   minimiser is unique only when `Σ_xx` is nonsingular; the book does not say so. Every theorem
   of §B.1 carries the hypothesis `IsUnit (lp_cov μ X X)` (`theorem_B_1_1`, `eq_B_1_1`,
   `theorem_B_1_2`, `theorem_B_1_3`, `theorem_B_1_4`). Moments are made precise as square
   integrability of every component on a probability space. The concrete model `lpex_*`
   (two fair coins) satisfies all the hypotheses (`lpex_cov_isUnit`, `lpex_orthogonal`,
   `lpex_memLp`).

2. **p. 1386, proof of Theorem B.1.3.** "Follows from Theorem 21.3": there is no such theorem
   (a stale cross-reference). The orthogonality principle follows from Theorem B.1.2 and
   `E[Y − Ê[Y | X]] = 0`, which is how `theorem_B_1_3` is proved (from `theorem_B_1_2`).

3. **p. 1386, Theorem B.1.4: the index `n`.** With `h` regressors the book writes
   `Ê[Y | x₁, …, x_n, 1] = Ê[Y | x₁] + ⋯ + Ê[Y | x_n] − (n − 1)μ_y`, where `n` is the dimension of
   `Y`. The correct statement runs over the `h` regressors and subtracts `(h − 1)μ_y`
   (`theorem_B_1_4`, with `h = Fintype.card κ`). As printed the statement is not well formed when
   `n > h`; when `n ≤ h` it is the corrected theorem applied to the first `n` regressors (any
   finite index type is allowed), so no counterexample is needed. The hypothesis line also writes
   `X′ = (X₁, …, X_h)′` and `EX′ = μ′ = (…)′`, inconsistent transposes (cosmetic).

4. **p. 1386, Theorem B.1.4: invertibility.** Besides orthogonality, `theorem_B_1_4` assumes
   `Σ_xx` invertible, i.e. every `σₖₖ = Var Xₖ ≠ 0`: the single-regressor projections
   `Ê[Y | xₖ, 1]` need it (`lp_scalar_isUnit`, `theorem_B_1_4_summands`). Each `Ê[Y | xₖ]` of the
   book is read as `Ê[Y | xₖ, 1]` (a constant included), as the subtraction of `(h − 1)μ_y`
   requires.

5. **p. 1388, footnote 1: the expansion of `v v′`.** The book prints
   `v_{t+1}v′_{t+1} = diag(P′x_t) + diag(v_{t+1}) − P′ diag x_t P − P′x_t v′_{t+1}(P′x_t)′`; the
   last term is not a well-formed product. It is two terms,
   `− P′x_t v′_{t+1} − v_{t+1}(P′x_t)′` (`hmm_fn1_expansion`, using
   `P′x_t(P′x_t)′ = P′ diag(x_t) P`, `hmm_fn1_outer_mean`). The conditional covariances that follow
   are correct (`hmm_fn1_state_cov`, `hmm_fn1_obs_cov`).

6. **p. 1389, "1 is the unit vector".** In `ρ(t + 1) = ρ̃(t + 1)/⟨ρ̃(t + 1), 1⟩`, `1` is the vector
   of ones, not a unit vector (`hmm_filter_recursion`, `hmm_predictive_lik`).

7. **pp. 1388–1389, dating (notation only).** The book's history starts at `y₁`; Miao's path
   model, reused here, starts at date `0`, so `ηᵗ` is `ys : Fin (t + 1) → Z`. The filter's
   recursion is unaffected.

8. **Theorem B.1.2 as printed.** `Ê[(Y − Ê[Y | x]) | X′] = 0` is proved in both readings: the
   normal equations `E[(Y − Ê[Y | X])X′] = 0` with `E[Y − Ê[Y | X]] = 0` (`theorem_B_1_2`), and
   the linear projection of the error on `X` is zero (`theorem_B_1_2_proj`). Projecting on `x`
   (with a constant) or on `X` gives the same function (`lp_proj_centered`).
