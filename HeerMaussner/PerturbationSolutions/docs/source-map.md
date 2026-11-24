# Source map: Heer and Maußner Chapter 3

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods
and Applications*, 3rd edition (Springer, 2024), Chapter 3, Perturbation Methods: Solutions,
printed pp. 119–154 (including Appendices A.5–A.6). The chapter has no numbered theorems and no
end-of-chapter Problems. Page references are the printed pages. Lean names are relative to
`HM.PerturbationSolutions`. Departures from the book are in [corrections](corrections.md).

Reused from dependencies. `HMPerturbationTools` (`HM.PerturbationTools`): `crPd`, `crJac`,
`crHess`, `crThird`, `crHessTilde`, `crJacTilde`, `eq_2_27`, `eq_2_34`, `eq_2_35`,
`cr_entry_BI`, `cr_entry_IAH`, `cr_entry_BII` (the chain rules and layouts (2.33)–(2.37)),
`IsCanonShock`, `canon_prod2` (the shock (2.21d)), and the certainty-equivalence results
`eq_2_32a`, `eq_2_32b` used for (3.1), (3.47) and A.5. `HMLinearAlgebra` (`HM.LinearAlgebra`):
`eq_12_33` (Schur in any order), `eq_12_34` and `qz_sorted` (sorted QZ), `eq_12_38` (pivoted QR),
`eq_12_19c`, `eq_12_21c_*` (Kronecker and vec rules). Miao `DifferenceEquations`: QZ
(`theorem_1_4_4`) and Klein (`theorem_1_4_5`, through `HMLinearAlgebra`). Mathlib: Kronecker
products, `Matrix.vec`, `kronecker_mulVec_vec`, block matrices (`fromBlocks`, `fromRows`,
`fromCols`), `BlockTriangular`, `det_of_isUpperTriangular`.

## §3.1 Introduction (pp. 119–120)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 119–120 | outline, literature (Klein, Gomme–Klein, Binning, Meyer-Gohde–Saecker) | narrative, not formalised |

## §3.2.1 First-order policy functions (p. 120)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.1a)–(3.1c) | the first-order solution does not depend on `σ`; linear policies in `w̄ = (x̄, z)` | `HM.PerturbationTools.eq_2_32a` (dependency); the policies are the pair `(h^w_w, h^y_w)` of `ba_policy_iff` |

## §3.2.2 BA model (pp. 120–122) — `Klein`, `KleinQZ`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 120 | linearisation of (2.21a) at the stationary point | the Jacobian blocks `g_x', …, g_z` are data in `eq_3_2` |
| (3.2a)–(3.2c) | BA model with `A`, `B` | `eq_3_2` |
| (3.1), (3.2) | linear policy solves (3.2) iff `B[I; h^y]h^w = A[I; h^y]` | `ba_policy_iff` |
| (3.3) | QZ factorisation, eigenvalues `tᵢᵢ/sᵢᵢ`, sorted by modulus | `HM.LinearAlgebra.eq_12_34` (dependency) |
| (3.4)–(3.5) | transformed system, block triangular | hypotheses `hS`, `hT` of `eq_3_6`; `qz_blocks` |
| p. 122 | "`Sww` is invertible" (fn. 2) | `fn_2` |
| p. 122, fn. 3 | the `ỹ` block is unstable; bounded solutions have `ỹ = 0` | `fn_3` |
| (3.6) | `h^w_w = V_wwS_ww⁻¹T_wwV_ww⁻¹`, `h^y_w = V_ywV_ww⁻¹` solve (3.2) | `eq_3_6`, `klein_qz` |
| p. 122 | the solution is stable | `klein_stable`; `IsStableMat`, `isStableMat_zero` |
| p. 122 | the first `n(x)` rows of `h^w_w` are `h^x_w`; its `z`-rows are `[0 R]` | `ba_z_rows` |
| p. 122 | "requires that `V_ww` be invertible. Otherwise no solution exists" | `klein_unique`, `klein_no_solution`, `klein_qz` |
| p. 122 | the solution is unique despite non-unique QZ (Heiberger et al. 2015) | `klein_unique`, `klein_qz_independent`, `klein_qz` (beyond the text) |

## §3.2.3 System reduction (pp. 123–126) — `Reduction`, `Klein`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.7a)–(3.7b) | static and dynamic equations | `eq_3_7` |
| (3.8a) | `ū = C_u⁻¹[−C_x −C_z −C_v][x̄; z; v̄]` | `eq_3_8a` |
| (3.8b), (3.9a)–(3.9c) | reduced pencil `(Ã, B̃)` (signs corrected) | `eq_3_9`, `eq_3_9_printed_false` |
| p. 124 | "solved by factoring the pencil `(Ã, B̃)` as in §3.2.2" | `eq_3_6`, `klein_unique` |
| p. 123 | computing time and precision gains (Hernandez 2013; Heiberger et al. 2017) | numerical, not formalised |
| (3.10)–(3.13b) | Schur route: `h^w_w = T_wwS_wwT_ww⁻¹`, `h^v_w = T_vwT_ww⁻¹` | `eq_3_13` |
| (3.12) | "`E_tṽ_{t+1} = S_vvṽ_t` is unstable; set `ṽ = 0`" | `fn_3`, `klein_unique` (with `B = I`) |
| (3.14)–(3.15) | `h^u_w`, `h^y_w = [h^u_w; h^v_w]` | `eq_3_14` |
| (3.16a)–(3.16c) | QR-pivoted reordering gives an equivalent system | `eq_3_16` |
| (3.16a), fn. 5–6 | full row rank: `C̃_u` invertible after pivoted QR | `eq_3_16a_exists` (via `eq_12_38`) |
| (3.16d) | `h^y_w = Ph̃^y_w` | `eq_3_16d` |
| fn. 5 | the case `rank(C_y) < n(u)` (Hernandez 2013) | cited, not formalised |

## §3.2.4 Deterministic and stochastic components (pp. 126–130) — `Separate`, `Sylvester`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 126 | estimation motivation (Chari et al. 2007) | narrative, not formalised |
| (3.17a)–(3.18d) | reduced system `B̄E[x̄'; v̄'] = Ā[x̄; v̄] + C̄z` | `eq_3_18` |
| (3.19)–(3.21) | Schur form of `W̄`, `Q̄ = T̄ᴴV̄` | hypotheses of `eq_3_24` |
| (3.22) | `ΦR = S̄_vvΦ + Q̄_v` (printed `RΦ`) | `eq_3_22`, `eq_3_22_printed_false` |
| p. 128 | vec form `(Rᵀ ⊗ I − I ⊗ S̄_vv)vec Φ = vec Q̄_v` | `eq_3_22_vec` |
| p. 128 | `sylvester(R,Svv,Qv)` computes `Φ` | false as printed (see corrections), not formalised (software) |
| p. 128 | unique solvability of (3.22) (not stated in the book) | `sylvester_bijective_iff`, `sylvester_kron_isUnit_iff` (beyond the text) |
| (3.23) | `v̄ = −(T^{vv})⁻¹T^{vx}x̄ + (T^{vv})⁻¹Φz` | `eq_3_23`, `sep_tvv_unit` |
| (3.24) | `h^x_x = T̄_xxS̄_xxT̄_xx⁻¹`, `h^x_z = V̄_x + W̄_xv(T^{vv})⁻¹Φ`; the policy solves (3.19) | `eq_3_24` (with `sep_cancel`) |
| (3.25) | `h^u_x`, `h^u_z` (sign corrected) | `eq_3_25`, `eq_3_25_printed_false` |
| (3.26a)–(3.26b) | unreduced system `B̂`, `Â`, `Ĉ` | `eq_3_26` |
| (3.27) | QZ-transformed system | hypotheses of `eq_3_30` |
| (3.28) | `S̄_vvΦR − T̄_vvΦ = Q̄_v`; its vec form | `gsylOp`, `eq_3_28_vec` |
| p. 129 | the Sylvester form `ΦR − S̄_vv⁻¹T̄_vvΦ = S̄_vv⁻¹Q̄_v` (misprinted) | `eq_3_28_sylvester` |
| p. 130 | last row: `φₙ(sₙₙR − tₙₙI) = qₙ` | `gsyl_row` |
| (3.29) | row recursion; solvable "if not both `sₙₙ`, `tₙₙ` are zero" | `eq_3_29`, `gsyl_existsUnique`, `gsyl_homog`, `gsyl_injective`, `gsyl_unit_of_stable`; printed condition: `eq_3_29_printed_condition_false` |
| (3.30a)–(3.30b) | `h^v_x`, `h^v_z`, `h^x_x`, `h^x_z`; the policy solves (3.18) | `eq_3_30` |

## §3.3.1–§3.3.2 Second order, state variables (pp. 131–135) — `SecondOrder`, `Solvability`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 131 | `h_{wσ} = 0` (from §2.6.2) | `HM.PerturbationTools.eq_2_32b` (dependency) |
| p. 131 | the layouts `h^ξ_ww`, `h_σσ` | `HM.PerturbationTools.crHess` (dependency) |
| (3.31a)–(3.31b) | second-order expansion | definition of the expansion; layout (2.33b) from the dependency, not a separate theorem |
| (3.32a)–(3.32c) | `s`, `f`, `u` | `soState`, `soF`, `soU` (at `σ = 0`, as in §3.3.2) |
| (3.33) | `u` without `σ` | `soU`, `so_soU_contDiff`, `so_soF_contDiff` |
| (3.34) | `0 = (g ∘ f)_ww` by (2.34) | `so_crHess_zero`, `eq_3_42` (via `HM.PerturbationTools.eq_2_34`) |
| (3.35) | `f_w` | `eq_3_35` |
| (3.36) | `u_w = [[h^x_x, h^x_z], [0, R]]`, `h^y_wu_w` | `eq_3_36`, `eq_3_36_chain` |
| (3.37) | `(h^y ∘ u)_ww` | `eq_3_37` |
| (3.38) | `u_ww = [h^x_ww; 0]` | `eq_3_38_x`, `eq_3_38_z` |
| (3.39) | `f_ww` | `eq_3_39_xprime`, `eq_3_39_lin`, `eq_3_39_yprime`, `eq_3_39_y` |
| (3.40)–(3.42) | `−A₁ = B₁h^y_ww + B₃C₁h^y_wwC₂ + (B₂ + B₃C₃)h^x_ww` | `eq_3_42` (with `so_pd_clm`, `so_pd2_clm`, `so_lin_R`) |
| (3.43) | vec form | `eq_3_43` |
| (3.44)–(3.45) | generalised Sylvester form | `eq_3_45` |
| p. 135 | sizes `32 × 32`, `16 × 16`, `7425 × 7425`, `495 × 495`, factor `225` | `eq_3_43_sizes`, `eq_3_43_card` |
| p. 135 | LAPACK routines for (3.44) | software, not formalised |
| (3.42) | unique solvability (not stated in the book) | `eq_3_42_stacked`, `eq_3_42_unique`, `kron_sylvester_injective`, `kron_sylvester_bijective`, `kronOp`, `gsylb_homog`, `kron_blockTriangular`, `kron_diag_eig`, `kron_eig_transpose` (beyond the text) |

## §3.3.3 Second order, perturbation parameter (pp. 135–138) — `SigmaOrder`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.46) | `0 = E_t[(I ⊗ f_σᵀ)g_ssf_σ + g_sf_σσ]` | hypothesis `h346` of `eq_3_53` (the expectation of the `σ`-Hessian; the differentiation under `E_t` is not re-derived) |
| (3.47)–(3.48) | `f_σ = NΩε` | `soN`, `eq_3_48` |
| (3.49)–(3.51) | `f_σσ`, `M = M₁ + M₂`, `M₁ = M₁₁ + h^y_σσ`, `M₂ = h^y_xh^x_σσ` | `soFss`, `so_gs_fss` |
| p. 138 | `E_tΔᵢ = tr(NᵀgⁱₛₛNΩΩᵀ)` | `so_quad_expect` (from `so_trace_expect`, `so_cov`) |
| p. 138 | `E_tM₁₁ = (tr(h^{yᵢ}_zzΩΩᵀ))ᵢ` | `eq_3_51_expect` |
| (3.52) | `trm` | `trm`, `trm_expect`, `trm_kron_comm`, `so_block_IAH` |
| (3.53) | the linear system for `h^y_σσ`, `h^x_σσ` | `eq_3_53` |

## §3.4 Third order (pp. 139–143) — `ThirdOrderStates`, `ThirdOrder`, `Uncertainty`, `Solvability`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.54a)–(3.54b) | third-order expansion | definition of the expansion; layout (2.33c) from the dependency, not a separate theorem |
| (3.55a)–(3.55l) | the system for `h^y_www`, `h^x_www` | `eq_3_55a` (with `tsFirst`, `tsMid`, `tsKron`, `ts_chain`, `ts_pd3_clm`, `ts_crThird_zero`) |
| (3.56) | `(g_s ⊗ I_{n(w)²})f_www = Q₁h^x_www + Q₂P₆ + Q₃h^y_www` | `eq_3_56` |
| (3.57) | `P₆ = (h^y ∘ u)_www`; `u_www = [h^x_www; 0]` | `eq_3_57`, `ts_u_third_z` |
| (3.58) | vec form | `eq_3_58` |
| (3.59a)–(3.59b) | generalised Sylvester form; `m₁`, `m₂` | `eq_3_59`, `eq_3_59_sizes` |
| (3.55a) | unique solvability (not stated in the book) | `eq_3_55_unique` (beyond the text) |
| p. 142 | the vectors `h^y_σσw`, `h^x_σσw` | layout of `soPlace` |
| (3.60a) | `−A = B₁h^y_σσw + B₂h^x_σσw` | `eq_3_60` |
| (3.61) | system for `h_σσσ`; homogeneous with solution `0` when `S = 0` | `eq_3_61_S_zero`; `S = 0` for symmetric innovations: `HM.PerturbationTools.eq_2_22_third_moments_zero` (dependency) |

## §3.5 Implementation (pp. 144–145)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 144–145 | GAUSS and MATLAB toolboxes, `SolveModel`, LAPACK, welfare measures | software, not formalised |

## Appendix A.5: state-dependent uncertainty (pp. 146–151) — `Uncertainty`, `SigmaOrder`

| Source | Claim | Lean |
| --- | --- | --- |
| (A.5.1) | `0 = (g_s ⊗ I)E f_σσw + A₁ + A₂ + A₃` | hypothesis `hA51` of `eq_3_60` (differentiation under `E_t` via (2.38), `HM.PerturbationTools.eq_2_38`, not re-derived) |
| (A.5.2) | `A₁` | data of `eq_3_60` |
| (A.5.3)–(A.5.6) | `h^{yᵢ}_σxₖ`, `f_σw = L(I ⊗ Ωε)` | not formalised separately (entries of `crSigW` in the dependency) |
| (A.5.7), (A.5.8), `E(H₄)` | `E[(I ⊗ ηᵀ)Xη] = trm(XΩΩᵀ)` | `trm_expect` |
| (A.5.9) | `f_σσw` | `soPlace` |
| (A.5.10)–(A.5.11) | `H = H₁ + … + H₄`, derivatives of `u` | data of `eq_3_60` |
| (A.5.12) | `H₁ = (h^y_x ⊗ I)h^x_σσw` | `eq_A_5_12` |
| (A.5.13)–(A.5.15) | `H₂`, `H₃ = 0`, `H₄`, the structure of `h^{yᵢ}_uuu` | not formalised separately (entered as `V₁`, `V₂`, `U` in `eq_3_60`) |
| (A.5.16) | `E_t(H)` | hypothesis `hH` of `eq_3_60` |
| p. 150 | `(g_s ⊗ I)f_σσw = (g_x' ⊗ I)h^x_σσw + (g_y' ⊗ I)E H + (g_y ⊗ I)h^y_σσw` | `eq_A_5_split` |
| p. 151 | collecting terms gives (3.60a) | `eq_3_60` |

## Appendix A.6: perturbation parameter at third order (pp. 152–154) — `ThirdOrder`

| Source | Claim | Lean |
| --- | --- | --- |
| (A.6.1) | Binning's rule (2.35) in `σ` | `HM.PerturbationTools.eq_2_35` (dependency); expectation step not re-derived |
| (A.6.2) | `E[(ηᵀ ⊗ ηᵀ)Mη] = tr(MS)` | `thirdMoment`, `eq_A_6_2_expect` (with `M = (Nᵀ ⊗ Nᵀ)gⁱ_sssN` by (12.19c), `HM.LinearAlgebra.eq_12_19c`) |
| (A.6.3)–(A.6.5) | `X₂ = 3E[(I ⊗ f_σσᵀ)g_ssf_σ]`, `X₃` | instances of `eq_A_6_2_expect`; not formalised separately |
| (A.6.6) | `E[u_σᵀh^{yᵢ}_uuu_σσ] = 0` | `eq_A_6_6_zero` |
| p. 154 | `E(Δᵢ) = tr(Sh^{yᵢ}_zzz) + h^{yᵢ}_σσσ` | `eq_A_6_2_expect` |

## Beyond the text (proposal decision 5)

| Item | Lean |
| --- | --- |
| QZ eigenvalue reordering | `HM.LinearAlgebra.qz_sorted`, `eq_12_34` (dependency); block form `qz_blocks` |
| uniqueness of the stable solution, independence of the QZ | `klein_unique`, `klein_qz_independent`, `klein_qz` |
| Sylvester solvability through spectra | `sylvester_bijective_iff`, `sylvester_kron_isUnit_iff` |
| second- and third-order systems through Kronecker spectra | `kron_sylvester_injective`, `kron_sylvester_bijective`, `eq_3_42_unique`, `eq_3_55_unique` |

## Problems

The chapter has no end-of-chapter Problems.
