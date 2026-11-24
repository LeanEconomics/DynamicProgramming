# Heer and Maußner Chapter 12: Linear Algebra, in Lean

This is the `HeerMaussner/LinearAlgebra` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 12 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(727–745). Run the commands below from this directory. [Return to the library index](../../README.md).

Chapter 12 is the book's reference appendix on matrices: complex numbers, norms, matrix algebra,
partitioned inverses, Kronecker and vec rules, gradients of linear and quadratic forms,
definiteness, eigenvalues and the stable, centre and unstable eigenspaces, and seven
factorisations (Jordan, Schur, QZ, LU, Cholesky, QR, SVD) with least squares and the truncated
principal-components estimator. The book proves nothing; every stated fact is proved here in the
book's notation. Beyond the text, the Schur form with the eigenvalues in any prescribed order and
the QZ form sorted by modulus are proved (Mathlib has neither), as are LU existence and uniqueness,
pivoted QR and the thin SVD of a full-column-rank matrix. The Jordan normal form and the general
SVD are deferred. Eight printed errors are corrected with Lean counterexamples: the last lines of
(12.13) and (12.14), "`B′B` is positive definite", "nonnegative eigenvalues means positive
semidefinite", "full rank implies `A = LU`", the condition number of `XᵀX`, "positive" singular
values, and the eigenvalue formula of a singular pencil ([corrections](docs/corrections.md)). The
project depends on Miao's `DifferenceEquations` (QZ, eigenspaces) and AKMM's `QuantitativeMethods`
(Cholesky). The library contains **165 theorems**.

* **Complex numbers** (§12.2): modulus and polar form (`cn_modulus`, `cn_polar`), the polar product
  (`cn_polar_mul`), De Moivre (12.1) (`eq_12_1`), (12.2) (`eq_12_2`) and `cᵗ → 0 ⇔ |c| < 1`
  (`cn_pow_tendsto_zero_iff`).
* **Norms and bases** (§§12.3–12.5): the norm axioms (`eq_12_3`), sup and Euclidean norms
  (`norm_sup_eq`, `norm_two_eq`), unique basis representation (`basis_representation`), the matrix
  norm (`matrix_norm_two_eq`).
* **Matrix algebra** (§12.6): (12.4)–(12.11) and (12.15)–(12.17) (`eq_12_4` … `eq_12_17c`), the
  cofactor inverse (`eq_12_11`), singular matrices (`no_inverse_of_det_zero`,
  `det_zero_of_dependent_rows`), orthogonal and unitary matrices (`orthogonal_inv`,
  `unitary_inv`).
* **Partitioned inverses** (12.12)–(12.14), corrected (`eq_12_13`, `eq_12_14`,
  `eq_12_13_printed_false`, `eq_12_14_printed_false`).
* **Kronecker and vec** (12.18)–(12.21) (`eq_12_18`, `eq_12_19a` … `eq_12_19e`, `eq_12_21a` …
  `eq_12_21c_right`).
* **Linear and quadratic forms** (§12.7): gradients (12.23)–(12.27) (`eq_12_23`, `eq_12_25a`,
  `eq_12_27`), the expansions of (12.26), symmetrisation (`qf_symmetrise`), `B′B` positive
  semidefinite and definite iff full column rank (`btb_psd`, `btb_pd_iff`,
  `btb_pd_printed_false`).
* **Eigenvalues** (§12.8): (12.28), existence and `n` roots (`eig_exists`, `eig_card_roots`),
  unitary `|λ| = 1` (`eig_unitary_norm`), (12.29) (`eq_12_29a`, `eq_12_29b`), generalised
  eigenvectors (`IsGenEigvec`, `genEigenspaces_span`), `ℂⁿ = Eˢ ⊕ Eᶜ ⊕ Eᵘ`
  (`eigenspace_partition`, `stableE_tendsto_iff`, `stableE_finrank`).
* **Diagonalisation and roots** (§12.9.1): `Λ = V⁻¹AV` for distinct eigenvalues
  (`diag_of_distinct`), non-diagonalisable matrices (`not_diagonalisable`), (12.31) (`eq_12_31`),
  (12.32) (`eq_12_32`), the PSD correction (`psd_printed_false`).
* **Schur** (§12.9.2): (12.33) with the eigenvalues in any order (`schur_any_order`, `eq_12_33`,
  `schur_diag_eq_roots`).
* **QZ** (§12.9.3): (12.34) for a regular pencil, sorted by `|λ|` (`qz_sorted`, `eq_12_34`),
  infinite eigenvalues (`qz_infinite_eigenvalue`), the singular-pencil counterexample
  (`qz_singular_pencil`).
* **LU and Cholesky** (§12.9.4): LU iff nonzero leading minors (`lu_exists`, `eq_12_36`,
  `lu_unique`, `lu_printed_false`), Cholesky (`eq_12_37`), forward and back substitution
  (`fwd_sub_solves`, `back_sub_solves`, `lu_solve`, `cholesky_solve`).
* **QR** (§12.9.5): `A = QR` (`qr_exists`), the QR solve (`qr_solve`), pivoted QR (12.38)
  (`eq_12_38`).
* **SVD** (§12.9.6): the thin SVD (`svd_thin_exists`), `XᵀX = V diag(σ²) Vᵀ` (`svd_gram`),
  least squares `b = VΣ⁻¹U₁ᵀy` (`svd_ls`), the truncated estimator (12.40) (`eq_12_40`), the
  condition number of `XᵀX` corrected (`svd_cond_gram`, `svd_cond_printed_false`).

All names are in the namespace `HM.LinearAlgebra`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ComplexNumbers](HMLinearAlgebra/ComplexNumbers.lean) | 10 | Polar form, De Moivre (12.1), (12.2) (HM §12.2, pp. 727–729) |
| [Norms](HMLinearAlgebra/Norms.lean) | 7 | Norms (12.3), linear independence and bases (HM §§12.3–12.5, pp. 729–731) |
| [MatrixAlgebra](HMLinearAlgebra/MatrixAlgebra.lean) | 31 | (12.4)–(12.11), (12.15)–(12.17) (HM §12.6, pp. 730–734) |
| [PartitionedInverse](HMLinearAlgebra/PartitionedInverse.lean) | 6 | (12.12)–(12.14), corrected (HM p. 733) |
| [KroneckerVec](HMLinearAlgebra/KroneckerVec.lean) | 13 | (12.18)–(12.21) (HM pp. 734–735) |
| [QuadraticForms](HMLinearAlgebra/QuadraticForms.lean) | 15 | (12.22)–(12.27), definiteness, `B′B` (HM §12.7, pp. 735–736) |
| [Eigenvalues](HMLinearAlgebra/Eigenvalues.lean) | 20 | (12.28)–(12.29), generalised eigenvectors, `Eˢ ⊕ Eᶜ ⊕ Eᵘ` (HM §12.8, pp. 737–738) |
| [Jordan](HMLinearAlgebra/Jordan.lean) | 11 | Diagonalisation, (12.31), (12.32) (HM §12.9.1, pp. 738–740) |
| [Schur](HMLinearAlgebra/Schur.lean) | 6 | (12.33) with any eigenvalue order (HM §12.9.2, p. 740) |
| [QZ](HMLinearAlgebra/QZ.lean) | 9 | (12.34) sorted by modulus, infinite eigenvalues (HM §12.9.3, pp. 740–741) |
| [LUCholesky](HMLinearAlgebra/LUCholesky.lean) | 19 | (12.35)–(12.37), substitution (HM §12.9.4, pp. 741–742) |
| [QR](HMLinearAlgebra/QR.lean) | 3 | QR, the QR solve, (12.38) (HM §12.9.5, p. 742) |
| [SVD](HMLinearAlgebra/SVD.lean) | 15 | (12.39)–(12.40), least squares, condition numbers (HM §12.9.6, pp. 743–745) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
