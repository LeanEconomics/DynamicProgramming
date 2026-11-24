# Source map: Heer and Maußner Chapter 12

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods
and Applications*, 3rd edition (Springer, 2024), Chapter 12, Linear Algebra, printed pp. 727–745.
Page references are the printed pages. Lean names are relative to `HM.LinearAlgebra`. Departures
from the book are in [corrections](corrections.md). The chapter has no numbered theorems and no
end-of-chapter Problems.

Reused from dependencies. Miao `DifferenceEquations` (`Miao.DifferenceEquations`):
`IsRegular`, `IsGenEigenvalue`, `isGenEigenvalue_iff_det`, `exists_qz_ordered`,
`genEigenvalues_eq_diag`, `diag_ne_zero_of_regular`, `deflate`, `exists_unitary_col`,
`blockOne`, `blockOne_mem`, `star_blockOne`, `assemble_apply`, `assemble_upper`,
`det_conj_lincomb`, `det_upper_lincomb`, `det_of_col_zero`, `det_ne_zero_of_unitary`,
`proportional_of_cross` (QZ and Schur); `stableSubspace`, `tendsto_iff_mem_stable`,
`finrank_stableSubspace` (eigenspaces). AKMM `QuantitativeMethods`
(`AKMM.QuantitativeMethods`): `ch_exists`, `ch_unique` (Cholesky). Mathlib: Schur complements,
Kronecker and `vec`, the spectral theorem, Gram–Schmidt, `charpoly`.

## §12.1 Introduction (p. 727)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 727 | Literature pointers (Lang, Bronson, Golub–Van Loan, Magnus–Neudecker, …) | narrative, not formalised |

## §12.2 Complex numbers (pp. 727–729) — `ComplexNumbers`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 728 | modulus `r = √(α² + β²)` | `cn_modulus` |
| p. 727, Fig. 12.1 | polar form `c = r(cos θ + i sin θ)` | `cn_polar` |
| p. 728 | conjugate `c̄ = α − iβ` | `cn_conj` |
| p. 728 | sum and product of `c₁`, `c₂` | `cn_add`, `cn_mul` |
| p. 728, fn. 1 | polar product `r₁r₂[cos(θ₁+θ₂) + i sin(θ₁+θ₂)]` | `cn_polar_mul` |
| (12.1) | De Moivre `cᵗ = rᵗ[cos tθ + i sin tθ]` | `eq_12_1` |
| p. 728 | `|cᵗ| = rᵗ` | `cn_norm_pow` |
| (12.2) | `lim |cᵗ| = lim rᵗ = 0` for `r ∈ (0, 1)` | `eq_12_2` |
| p. 729 | `cᵗ → 0` iff `c` is inside the unit circle | `cn_pow_tendsto_zero_iff` |
| p. 729 | inside/on/outside the unit circle | definitions (moduli), no claim |

## §§12.3–12.5 Vectors, norms, linear independence (pp. 729–730) — `Norms`

| Source | Claim | Lean |
| --- | --- | --- |
| §12.3 | `z = y + bx` componentwise | `vec_axpy` |
| (12.3) | the three norm axioms | `eq_12_3` |
| p. 730 | `ℓ∞` norm `max |xᵢ|` | `norm_sup_eq` |
| p. 730 | `ℓ²` norm `(Σ xᵢ²)^{1/2}` | `norm_two_eq` |
| §12.5 | linear independence | `linIndep_iff_book` |
| §12.5 | `n` independent vectors form a basis; unique representation | `basis_representation` |

## §12.6 Matrices (pp. 730–734) — `MatrixAlgebra`, `PartitionedInverse`, `KroneckerVec`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 730 | diagonal, upper triangular, identity matrices | Mathlib `diagonal`, `IsUpperTriangular`, `1` |
| p. 731 | `ℓ²` matrix norm = norm of stacked columns | `matrix_norm_two_eq` (`Norms`) |
| (12.4) | `C = A + dB` elementwise | `eq_12_4` |
| (12.5a), (12.5b) | commutativity and associativity of `+` | `eq_12_5a`, `eq_12_5b` |
| (12.6) | the product `cᵢⱼ = Σ aᵢₗbₗⱼ` | `eq_12_6` |
| (12.7a)–(12.7c) | distributive and associative laws | `eq_12_7a`, `eq_12_7b`, `eq_12_7c` |
| p. 731 | `AB ≠ BA` in general | `mul_not_comm` |
| (12.8) | `2 × 2` determinant | `eq_12_8` |
| (12.9) | Laplace expansion along a row / column | `eq_12_9_row`, `eq_12_9_col` |
| (12.10a), (12.10b) | `|cA| = cⁿ|A|`, `|AB| = |A||B|` | `eq_12_10a`, `eq_12_10b` |
| p. 732 | row rank = column rank | `rank_row_eq_col` |
| p. 732 | transpose, Hermitian transpose | Mathlib `ᵀ`; `conjTranspose_apply'` |
| (12.11) | cofactor inverse, `AA⁻¹ = I` | `eq_12_11` |
| p. 733 | the inverse is unique | `inv_unique` |
| p. 733 | `|A| = 0` ⇒ no inverse | `no_inverse_of_det_zero` |
| p. 733 | zero row or dependent rows/columns ⇒ singular | `det_zero_of_zero_row`, `det_zero_of_dependent_rows`, `det_zero_of_dependent_cols` |
| (12.12) | partitioned `A` and `A⁻¹` | `fromBlocks`, `toBlocksᵢⱼ` |
| (12.13) | partitioned inverse, `A₁₁` invertible (corrected) | `eq_12_13`, `eq_12_13_printed_false`, `pi_det_eq_schur₁₁` |
| (12.14) | partitioned inverse, `A₂₂` invertible (corrected) | `eq_12_14`, `eq_12_14_printed_false`, `pi_det_eq_schur₂₂` |
| (12.15a)–(12.15d) | transpose rules | `eq_12_15a`, `eq_12_15b`, `eq_12_15c`, `eq_12_15d` |
| p. 734 | orthogonal and unitary matrices | `orthogonal_inv`, `unitary_inv` |
| (12.16) | trace | `eq_12_16` |
| (12.17a)–(12.17c) | trace rules | `eq_12_17a`, `eq_12_17b`, `eq_12_17c` |
| (12.18) | Kronecker product | `eq_12_18` |
| (12.19a)–(12.19e) | Kronecker rules | `eq_12_19a`, `eq_12_19b`, `eq_12_19c`, `eq_12_19d`, `eq_12_19e` |
| (12.20) | `vec` | `eq_12_20` |
| (12.21a) | `vec(A + B)` | `eq_12_21a` |
| (12.21b) | `vec(AB)`, two forms | `eq_12_21b_left`, `eq_12_21b_right` |
| (12.21c) | `vec(ABC)`, three forms | `eq_12_21c_left`, `eq_12_21c_mid`, `eq_12_21c_right` |

## §12.7 Linear and quadratic forms (pp. 735–736) — `QuadraticForms`

| Source | Claim | Lean |
| --- | --- | --- |
| (12.22) | linear form `a′x` | `eq_12_22` |
| (12.23), (12.24) | `∇(a′x) = ∇(x′a) = a` | `eq_12_23`, `eq_12_24` (gradient as `gradCLM`, `gradCLM_apply`) |
| (12.25a), (12.25b) | `∂(u′Bx)/∂x = B′u`, `∂(u′Bx)/∂u = Bx` | `eq_12_25a`, `eq_12_25b` |
| (12.26) | quadratic form and its three expansions | `eq_12_26_expand`, `eq_12_26_upper` |
| p. 736 | (semi)definiteness | `IsPSDQ`, `IsPDQ`, `IsNSDQ`, `IsNDQ`, `qf_neg_iff`, `qf_pd_iff_posDef` |
| p. 736 | `v′v = x′B′Bx ≥ 0` | `btb_psd` |
| p. 736 | "`B′B` is clearly positive definite" (corrected) | `btb_pd_iff`, `btb_pd_printed_false` |
| p. 736 | symmetrised `Ã = (A + A′)/2` | `qf_symmetrise` |
| (12.27) | `∇(x′Ax) = (A + A′)x = 2Ãx` | `eq_12_27` |

## §12.8 Eigenvalues and eigenvectors (pp. 737–738) — `Eigenvalues`

| Source | Claim | Lean |
| --- | --- | --- |
| (12.28) | `Av = λv ⇔ (A − λI)v = 0` | `eq_12_28` |
| p. 737 | left eigenvectors | `left_eigvec_iff` |
| p. 737 | nontrivial solutions iff `|A − λI| = 0`, a degree-`n` polynomial | `eig_iff_det`, `eig_det_eq_charpoly`, `eig_charpoly_degree` |
| p. 737 | Fundamental Theorem of Algebra: a root exists | `eig_exists` |
| p. 737, fn. 7 | `n` roots with multiplicity, `n = Σ mᵢ` | `eig_card_roots` |
| p. 737 | unitary matrices: `|λ| = 1` | `eig_unitary_norm` |
| p. 737 | eigenvectors are preserved by scaling; unit length | `eig_smul`, `eig_normalize` |
| p. 737 | geometric multiplicity | definition, no claim; not formalised |
| (12.29a), (12.29b) | `Σλᵢ = tr A`, `Πλᵢ = |A|` | `eq_12_29a`, `eq_12_29b` |
| p. 737 | generalised eigenvector of rank `m` | `IsGenEigvec`, `genEigvec_rank_one`, `genEigvec_mem`, `eig_toLin'_pow` |
| p. 738 | the generalised eigenvectors span the space | `genEigenspaces_span` |
| p. 738 | `Eˢ`, `Eᶜ`, `Eᵘ` partition the eigenspace | `stableE`, `centerE`, `unstableE`, `eigenspace_partition`, `eig_subspace_invariant` |
| p. 738 (use in Ch. 2–3) | `Aᵗv → 0` iff `v ∈ Eˢ`; `dim Eˢ` | `stableE_tendsto_iff`, `stableE_finrank` |

## §12.9 Matrix factorisation (pp. 738–745)

### §12.9.1 Jordan factorisation (pp. 738–740) — `Jordan`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 738 | `n` distinct eigenvalues: `Λ = V⁻¹AV` | `diag_of_distinct`, `diag_exists_of_distinct` |
| p. 738 | "it may not be possible to diagonalise `A`" | `not_diagonalisable`, `jordan_example` |
| (12.30) | Jordan canonical form `A = MJM⁻¹` | beyond the text, deferred (Jordan normal form not in Mathlib) |
| p. 739 | block sizes sum to the algebraic multiplicity; simple eigenvalue ⇒ `Jᵢ = λᵢ` | beyond the text, deferred (Jordan theory) |
| p. 739 | the blocks are unique and can be ordered by `|λ|` | beyond the text, deferred |
| p. 739 | real Jordan form | beyond the text, deferred; its `2 × 2` block has eigenvalues `α ± iβ`: `real_jordan_block_eig` |
| p. 739 | "real nonnegative eigenvalues (that is, positive semidefinite)" (corrected) | `psd_printed_false`, `psd_example_not_diagonalisable` |
| p. 739 | `A^{1/2}A^{1/2} = A` | `eq_12_31_sqrt` |
| (12.31) | `A^{1/r} = VΛ^{1/r}V⁻¹` for diagonalisable `A` | `eq_12_31`, `jordan_conj_pow` |
| p. 739 | use in §9.5.2 (1/8-year transition matrix) | application, Ch. 9 |
| (12.32) | symmetric PSD: `VVᵀ = I`, `A = PPᵀ`, `P = VΛ^{1/2}` | `eq_12_32` |

### §12.9.2 Schur factorisation (p. 740) — `Schur`

| Source | Claim | Lean |
| --- | --- | --- |
| (12.33) | `A = TST⁻¹`, `T` unitary, `S` upper triangular | `eq_12_33` |
| p. 740 | eigenvalues on the diagonal of `S` | `schur_diag_eq_roots` |
| p. 740 | eigenvalues in any desired order | `schur_any_order`, `schur_listing`, `eq_12_33` (with `schur_charpoly_deflate`, `schur_map_univ_succ`) |

### §12.9.3 QZ factorisation (pp. 740–741) — `QZ`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 740 | pencil, generalised eigenvalues `|A − λB| = 0` | `qz_regular_iff`; Miao `IsGenEigenvalue` |
| (12.34) | `S = UᴴBV`, `T = UᴴAV`, triangular, unitary | `eq_12_34` (regular pencil) |
| p. 740 | `λᵢ = tᵢᵢ/sᵢᵢ` for `sᵢᵢ ≠ 0` | `eq_12_34`; needs regularity: `qz_singular_pencil` |
| pp. 740–741 | `sᵢᵢ = 0`: `μᵢ = sᵢᵢ/tᵢᵢ = 0` solves `|μA − B| = 0`, infinite `λᵢ` | `qz_reverse_eigenvalue`, `qz_infinite_eigenvalue` |
| p. 741 | `s ≈ 0` "not truly ill-conditioned" | numerical judgement, not formalised |
| p. 741 | eigenvalues in ascending order of `|λ|` | `qz_sorted`, `eq_12_34` (`qzKey`, `qzKey_of_ne`, `qzKey_smul`, `qz_min_eigenpair`) |

### §12.9.4 LU and Cholesky factorisation (pp. 741–742) — `LUCholesky`

| Source | Claim | Lean |
| --- | --- | --- |
| (12.35) | the system `Ax = b` | `lu_solve` |
| (12.36) | full rank ⇒ `A = LU` (corrected) | `eq_12_36`, `lu_exists`, `lu_unique`, `lu_printed_false`, `lu_permuted_example` (with `IsUnitLower`, `leadBlock`, `lu_lower_mul_diag`, `lu_lead_mul`, `lu_lead_det_upper`, `lu_lead_det_lower`) |
| (12.37) | Cholesky `LL′ = A` | `eq_12_37`, `cholesky_sign` |
| p. 741 | forward substitution solves `Lx̃ = b` | `fwdSub`, `fwd_sub_formula`, `fwd_sub_unit`, `fwd_sub_solves` |
| p. 742 | back substitution solves `Ux = x̃` | `backSub`, `back_sub_formula`, `back_sub_solves`, `lu_row_split` |
| p. 742 | LU or Cholesky solves (12.35) | `lu_solve`, `cholesky_solve` |
| p. 742 | LAPACK `dgesv`, GAUSS, MATLAB `linsolve` | software, not formalised |

### §12.9.5 QR factorisation (p. 742) — `QR`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 742 | `A = QR`, `Q` orthogonal, `R` upper triangular | `qr_exists`, `IsUpperTrap` |
| p. 742 | solve `Ax = b` by `Rx = Qᵀb` and back substitution | `qr_solve` |
| (12.38) | column-pivoted QR, `QᵀAP = [R₁ R₂]` | `eq_12_38` |

### §12.9.6 Singular value decomposition (pp. 743–745) — `SVD`

| Source | Claim | Lean |
| --- | --- | --- |
| (12.39) | existence of `A = UDVᵀ` for every real `A` | beyond the text, deferred (matrix SVD); for full column rank, the thin SVD `svd_thin_exists`; full ⇒ thin `svd_full_to_thin`, `svd_UD`, `svdD`, `svdU1` |
| p. 743 | `Σ` = positive square roots of eig(`AᵀA`) (corrected: nonnegative) | `svd_gram`, `svd_eigen`, `svd_eigen_only`, `svd_sigma_sqrt`, `svd_zero_sigma` |
| p. 743 | `XᵀX = VΣᵀΣVᵀ`; `b = (XᵀX)⁻¹Xᵀy = VΣ⁻¹U₁ᵀy` | `svd_gram`, `svd_ls` |
| p. 744 | condition number of `XᵀX` is `σ₁/σ_K` (corrected: `(σ₁/σ_K)²`) | `svd_cond_gram`, `svd_cond_printed_false` |
| p. 744 | principal components `Z = XV`, `zᵢⱼ = σⱼuᵢⱼ`; `y = Zd + ε` | `svd_principal_components` |
| p. 744 | `Z_r` has condition number `σ₁/σ_r` | `svd_trunc_gram` |
| (12.40) | truncated estimator `b_r = VΣ_r⁻¹U₁ᵀy` | `eq_12_40`, `eq_12_40_full` |
| p. 744 | choosing `r` by a tolerated threshold | judgement, not formalised |
| pp. 744–745 | LAPACK, MATLAB, GAUSS routines; algorithms beyond scope | software, not formalised |

## Problems

The chapter has no end-of-chapter Problems.
