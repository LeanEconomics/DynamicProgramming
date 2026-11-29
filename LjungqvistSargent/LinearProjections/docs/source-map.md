# Source map: Ljungqvist and Sargent, Appendix B

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Appendix B, Linear Projections and Hidden Markov Models, pp. 1385–1389 (no exercises).
Page references are the printed pages. Lean names are relative to `LS.LinearProjections`.
Departures from the book are in [corrections](corrections.md).

Reused from dependencies. Miao `PartialInformation` (`Miao.PartialInformation`): `hm_e`,
`hm_condE`, `eq_10_13`, `eq_10_13_mds`, `eq_10_13_cov`, `eq_10_14`, `eq_10_14_mds`,
`eq_10_14_cov`, `hm_transpose_mulVec_e`, `hm_unit_outer`, `hm_vv_expansion`, `hm_markov`
(module `HMChain`); `hm_joint`, `hm_lik`, `hm_post`, `hm_pairLaw`, `hm_margLaw`,
`hm_bayes_joint`, `hm_bayes`, `hm_post_sum`, `hm_post_nonneg` (modules `HMChain`, `HMFilter`).
Not used: `eq_10_10` (Miao's Kalman-gain minimiser is a Loewner-order statement about the
filter's covariance algebra, not the general projection; the projection is proved here for
random vectors).

## §B.1 Linear projections (pp. 1385–1386) — `LinearProjection`, `Example`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1385 | Moments `EY = μ_Y`, `EX = μ_X`, `S_XX`, `S_YY`, `S_YX` exist | hypotheses `MemLp (· ) 2 μ` on every component, `IsProbabilityMeasure μ`; `lp_mean` |
| p. 1385 | `x = X − EX`, `y = Y − EY`; `Σ_xx`, `Σ_yy`, `Σ_yx` | `lp_cov` |
| p. 1385 | Definition B.1.1: `Ŷ = AX + a₀` minimising `E trace{(Y − Ŷ)(Y − Ŷ)′}` | `lp_mse`, `lp_IsLinearProjection`; `lp_trace_outer` |
| p. 1385 | `Ê[Y | X]` also written `Ê[Y | x, 1]` | `lp_proj_centered` |
| p. 1385 | Theorem B.1.1, (B.1.1): `Ê[Y | X] = μ_y + Σ_yxΣ_xx⁻¹(X − μ_x)` | `theorem_B_1_1` (iff: existence and uniqueness), `lp_isLinearProjection_proj`, `eq_B_1_1`; definitions `lp_coef`, `lp_proj` (correction 1) |
| p. 1386 | Proof of B.1.1: completing the square | `lp_mse_decomp`, `lp_gap_eq_zero`, `lp_gap_sq_nonneg`, `lp_gap`, `lp_err_add_gap`, `lp_proj_affine` |
| p. 1386 | Proof of B.1.1: normal equations | `lp_err_mean`, `lp_err_cross` |
| p. 1386 | Theorem B.1.2: `Ê[(Y − Ê[Y | x]) | X′] = 0`; errors orthogonal to each variable in `X` | `theorem_B_1_2` (normal equations), `theorem_B_1_2_proj` (the projection of the error is zero); `lp_err` |
| p. 1386 | Theorem B.1.3 (orthogonality principle): `E[(Y − Ê(Y | x)) x′] = 0` | `theorem_B_1_3` (correction 2) |
| p. 1386 | Theorem B.1.4 (orthogonal regressors), (B.1.2) | `theorem_B_1_4` (corrections 3, 4), `lp_cov_diagonal`, `lp_scalar_isUnit`, `theorem_B_1_4_summands` |
| p. 1386 | Proof of B.1.4: `Σ_xx` diagonal, apply (B.1.1) | `lp_cov_diagonal`, `theorem_B_1_4` |
| — | Projection of an affine function of `X` | `lp_isLinearProjection_of_affine`, `lp_proj_of_affine` |
| — | Integrability lemmas | `lp_memLp_affine`, `lp_integral_affine`, `lp_integral_mul_affine`, `lp_memLp_centered`, `lp_integral_centered`, `lp_integral_centered_mul`, `lp_err_apply`, `lp_err_memLp` |
| — | Concrete instance (hypotheses of B.1.1–B.1.4 hold): two fair coins | `lpex_mu`, `lpex_sgn`, `lpex_X`, `lpex_Y`, `lpex_C`, `lpex_integral`, `lpex_mean`, `lpex_cov`, `lpex_cov_isUnit`, `lpex_orthogonal`, `lpex_memLp`, `lpex_projection`, `lpex_theorem_B_1_4` |
| — | `Ê[Y | X] = E[Y | X]` for jointly Gaussian `(X, Y)` (used in Chapters 2 and 5, not claimed in the appendix) | beyond the text, deferred |

## §B.2 Hidden Markov models (pp. 1387–1388) — `HiddenMarkov`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1387 | States as unit vectors `e₁, …, e_N`; `Pᵢⱼ = Prob(x_{t+1} = eⱼ | x_t = eᵢ)` | `hm_e` (Miao); `hmm_markov` |
| p. 1387 | `E[x_{t+1} | x_t] = P′x_t` | `hmm_state_condMean` |
| p. 1387 | `v_{t+1} = x_{t+1} − P′x_t`, `x_{t+1} = P′x_t + v_{t+1}`, `E[v_{t+1} | x_t] = 0` | `hmm_state_mds` |
| p. 1387 | Signals as unit vectors `f₁, …, f_M`; `Qᵢⱼ = Prob(y_t = f_j | x_t = eᵢ)`; `E(y_t | x_t) = Q′x_t` | `hmm_obs_condMean` |
| pp. 1387–1388 | `u_t = y_t − E(y_t | x_t)`, `y_t = Q′x_t + u_t`, `E[u_t | x_t] = 0` | `hmm_obs_mds` |
| p. 1388 | The linear state-space system | `hmm_state_mds`, `hmm_obs_mds` |
| p. 1388, fn. 1 | `x_{t+1}x′_{t+1} = P′x_t(P′x_t)′ + P′x_t v′ + v(P′x_t)′ + v v′` and `x x′ = diag x = diag(P′x_t) + diag v` | `hmm_fn1_unit_outer`, `hm_vv_expansion` (Miao) |
| p. 1388, fn. 1 | `v v′ = diag(P′x_t) + diag(v) − P′ diag x_t P − …` | `hmm_fn1_outer_mean`, `hmm_fn1_expansion` (correction 5) |
| p. 1388, fn. 1 | `E[v v′ | x_t] = diag(P′x_t) − P′ diag x_t P` | `hmm_fn1_state_cov` |
| p. 1388, fn. 1 | `E[u u′ | x_t] = diag(Q′x_t) − Q′ diag x_t Q` | `hmm_fn1_obs_cov` |

## §B.3 Nonlinear filtering (pp. 1388–1389) — `HiddenMarkov`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1388 | `ρᵢ(t) = Prob{x_t = i | y₁ = η₁, …, y_t = η_t}`; `p(ξ_t, η₁, …, η_t)` | `hm_post`, `hm_joint`, `hm_lik` (Miao; correction 7 on dating) |
| p. 1389 | Assume `p(η₁, …, η_t) ≠ 0` | hypothesis `hm_lik … ≠ 0` |
| p. 1389 | `p(ξ_t | ηᵗ) = p(ξ_t, η_t | ηᵗ⁻¹)/p(η_t | ηᵗ⁻¹)` and the double-sum formula | `hmm_fn2_joint`, `hmm_predictive_lik`, `hmm_bayes_rule` |
| p. 1389, fn. 2 | `p(ξ_t, η_t | ηᵗ⁻¹) = Σ_{ξ_{t−1}} p(η_t | ξ_t) p(ξ_t | ξ_{t−1}) p(ξ_{t−1} | ηᵗ⁻¹)` | `hmm_fn2_joint` |
| p. 1389 | `ρᵢ(t + 1) = Σₛ Qᵢⱼ Pₛᵢ ρₛ(t) / Σₛ Σᵢ Qᵢⱼ Pₛᵢ ρₛ(t)` | `hmm_bayes_rule` |
| p. 1389 | `ρ̃(t + 1) = diag(Q_j)P′ρ(t)`, `ρ(t + 1) = ρ̃(t + 1)/⟨ρ̃(t + 1), 1⟩` | `hmm_rhoTilde`, `hmm_rhoTilde_apply`, `hmm_filter_recursion` (correction 6) |
| p. 1389 | `ρ(t)` is a conditional distribution | `hmm_filter_sum`, `hmm_filter_nonneg` |
