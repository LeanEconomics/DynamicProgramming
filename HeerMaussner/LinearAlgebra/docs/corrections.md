# Corrections and departures: Heer and Maußner Chapter 12

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer,
2024), Chapter 12, Linear Algebra, printed pp. 727–745. Lean names are relative to
`HM.LinearAlgebra`. Every book item is located in the [source map](source-map.md).

## Printed errors

1. **(12.13), p. 733, last line.** Printed: `A²² = A₂₂ − A₂₁A₁₁⁻¹A₁₂`. The block `A²²` of `A⁻¹` is
   the *inverse* of the Schur complement, `A²² = (A₂₂ − A₂₁A₁₁⁻¹A₁₂)⁻¹` (`eq_12_13`, which also
   proves the other three lines as printed). Counterexample to the printed line: `1 × 1` blocks
   `A₁₁ = 1`, `A₁₂ = A₂₁ = 0`, `A₂₂ = 2` give `A²² = 1/2 ≠ 2` (`eq_12_13_printed_false`).

2. **(12.14), p. 733, last line.** Printed: `A²² = A₂₂⁻¹ + A₂₂⁻¹A₁₂A¹¹A₁₂A₂₂⁻¹`. The second
   factor must be `A₂₁`: `A²² = A₂₂⁻¹ + A₂₂⁻¹A₂₁A¹¹A₁₂A₂₂⁻¹` (`eq_12_14`). The printed product is
   not defined unless `A₁₁` and `A₂₂` have the same size, and then it is false: `A₁₁ = A₁₂ =
   A₂₂ = 1`, `A₂₁ = 0` give `A²² = 1`, the printed formula `2` (`eq_12_14_printed_false`).

3. **§12.7, p. 736, "`A := B′B` is clearly positive definite".** It is positive *semi*definite
   (`btb_psd`); it is positive definite iff `Bx = 0` only for `x = 0`, i.e. iff `rank B = n`
   (`btb_pd_iff`). Counterexample: `B = 0` (`btb_pd_printed_false`).

4. **§12.9.1, p. 739, "eigenvalues all real and nonnegative (that is, `A` is positive
   semidefinite)".** False for nonsymmetric matrices: `A = [[1, −4], [0, 1]]` has
   `|A − λI| = (1 − λ)²` but `x′Ax = −2` at `x = (1, 1)` (`psd_printed_false`). The root formula
   (12.31) also needs `A` to be diagonalisable, which this `A` is not
   (`psd_example_not_diagonalisable`); `eq_12_31` assumes `A = VΛV⁻¹` with `V` invertible.

5. **§12.9.4, p. 741, "We assume that `A` has full rank … In this case, it is possible to
   factorize `A = LU`"** with `L` unit lower triangular. False: `[[0, 1], [1, 0]]` is nonsingular
   and has no such factorisation (`lu_printed_false`); it factors after a row interchange
   (`lu_permuted_example`). Corrected statement: a nonsingular `A` has an LU factorisation iff all
   its leading principal minors are nonzero (`eq_12_36`, `lu_exists`), and the factors are then
   unique (`lu_unique`).

6. **§12.9.6, p. 744, the condition number of `XᵀX`.** The text measures the conditioning of
   `XᵀX` by `σ₁/σ_K`, which is the condition number of `X`. The eigenvalues of `XᵀX` are the
   `σᵢ²` (`svd_gram`, `svd_eigen`, `svd_eigen_only`), and for `σ₁ ≥ ⋯ ≥ σ_K > 0` the ratio of the
   largest to the smallest is `(σ₁/σ_K)²` (`svd_cond_gram`). Example: `X = diag(2, 1)` gives `4`,
   not `2` (`svd_cond_printed_false`).

7. **§12.9.6, p. 743, "the positive square roots of the eigenvalues of `AᵀA`".** The singular
   values are the *nonnegative* roots (`svd_sigma_sqrt`); a rank-deficient matrix has zero
   singular values, e.g. every SVD of the zero matrix has `Σ = 0` (`svd_zero_sigma`). When
   `m > n`, `AᵀA` also has `m − n` further (zero) eigenvalues not on the diagonal of `Σ`.

8. **§12.9.3, p. 740, "the eigenvalues of the pencil are `λᵢ = tᵢᵢ/sᵢᵢ` for `sᵢᵢ ≠ 0`".** This needs
   a regular pencil (`|A − λB| ≢ 0`), which the text does not state. For `A = B = 0` every `λ`
   solves `|A − λB| = 0`, while `S = T = 0` (with `U = V = I`) has no `sᵢᵢ ≠ 0`
   (`qz_singular_pencil`). `eq_12_34` assumes regularity.

## Typographical slips

9. **(12.18), p. 734:** the last row of `A ⊗ B` prints `sn2 B` for `an2 B` (`eq_12_18`).

10. **p. 743:** "Using (12.9.6) with `X ≡ A`" refers to equation (12.39) (§12.9.6 is the section).

11. **p. 737 and footnote 7:** `n = Σ_{i=1}^n mᵢ` sums the multiplicities of the `k` *distinct*
    roots, so the upper limit should be `k`. Counted with multiplicity there are `n` roots
    (`eig_card_roots`).

## Departures and scope

12. **Beyond the text, proved.** The book states without proof that the Schur form can have the
    eigenvalues "in any desired order" and that the QZ factors can be "constructed such that the
    eigenvalues `λᵢ` appear in ascending order with respect to their absolute values". Mathlib has
    neither Schur nor QZ; Miao proves QZ with a two-block ordering only. Here: Schur with any
    prescribed listing of the characteristic roots (`schur_any_order`, `eq_12_33`), and QZ fully
    sorted by `|tᵢᵢ/sᵢᵢ|` with infinite eigenvalues last (`qz_sorted`, `eq_12_34`). The ordering
    of `eq_12_34` is the book's (ascending); an arbitrary permutation of the QZ diagonal pairs is
    not formalised.

13. **Beyond the text, deferred.** The Jordan canonical form (12.30) with the uniqueness and
    ordering of its blocks, the real Jordan form, and the existence of the SVD (12.39) for an
    arbitrary real matrix (proposal decision 5(b)). The SVD consequences are proved for an SVD
    given as data; for full column rank the thin SVD is constructed (`svd_thin_exists`), so those
    hypotheses are met. The existence of `PA = LU` for every nonsingular `A` (partial pivoting) is
    not formalised.

14. **Conventions.** Gradients are stated as Fréchet derivatives `Df(x)h = g′h` (`gradCLM`).
    Definiteness is the book's, for any square matrix (`IsPSDQ`, `IsPDQ`); for symmetric matrices
    it is Mathlib's `PosDef`/`PosSemidef` (`qf_pd_iff_posDef`). Eigenvalue results are for complex
    matrices (a real matrix enters as `A.map (↑)`). The QZ pencil is the book's `A − λB`, which is
    Miao's pair `(B, A)` (`qz_regular_iff`). The Cholesky factor is unique only with a positive
    diagonal (`eq_12_37`; `cholesky_sign`: `L = ±I` both solve `LL′ = I`); the book's "the lower
    triangular matrix `L`" leaves the sign implicit. Forward substitution is stated for any lower
    triangular `L` with nonzero diagonal (division by `lᵢᵢ`, used for Cholesky), and reduces to the
    book's formula for unit `L` (`fwd_sub_unit`).
