# Source map: Ljungqvist and Sargent, Chapter 25 (Credible Government Policies: II)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 25, printed pp. 1059–1081. Lean names are relative to `LS.CredibleGovernmentII`.
Departures are in [corrections](corrections.md).

Notation: an `Economy` holds `u, up (= u′), v, vp (= v′), f, β, mbar (= m̄), plo, phi (= π̲, π̄)`.
A period outcome is `a = (m, h, x)`; `Economy.theta a = u′(f(x))(m + x)`,
`Economy.Feas a θ′` is `a ∈ E`, (25.2.4) and the Euler condition (25.2.8) with continuation
`θ′`. `Economy.V` is the value `∑ β^t [u(f(x_t)) + v(m_t)]`, `Economy.W` is `w(θ) = J(θ)`.
Most results assume `Economy.Regular` (continuity) and `0 ≤ β < 1`. The chapter has no
exercises.

## §25.1 History-dependent policies (p. 1059) and §25.8 Concluding remarks (p. 1081)

| Source | Claim | Lean |
| --- | --- | --- |
| §25.1, §25.8 | Motivation, two sources of history dependence | not formalised: discursive |

## §25.2 The setting (pp. 1060–1063) — `Setting`, `Example`

| Source | Claim | Lean |
| --- | --- | --- |
| (25.2.1)–(25.2.3) | Household objective, budget, bound `m̄` | `Economy`, `Economy.V`, `Economy.ESet` |
| p. 1061 | Assumptions on `u`, `v`, `m_f` | hypotheses of `ce_constant_interior`; `Economy.Regular` |
| p. 1061 | `0 < π̲ < 1 < 1/β ≤ π̄` | `Economy.Params`, `setting_params_iff` |
| (25.2.4) | `−x = q(M − M₋₁)` is `−x = m(1 − h)` | `eq_25_2_4`, `Budget` |
| p. 1061 | `m ∈ [0, m̄]`, `h ∈ Π` imply `x ∈ X` | `set_25_2_X` |
| (25.2.5), p. 1061 | `y = f(x)`, `f > 0`, `f″ < 0` on `ℝ`, `f` even | corrected: `setting_f_not_pos_strictConcave`; example `ex_f_pos`, `ex_f_neg`, `ex_f_symm` |
| §25.2.2, p. 1062 | Within-period timing | built into `outc` (`Sustainable`) |
| §25.2.3, p. 1062 | Lagrangian and first-order conditions | not formalised: the FOCs are taken as given (footnote 1's necessity and sufficiency is not proved) |
| (25.2.6) | Substituting `m = qM`, `h = M₋₁/M`, `c = f(x)` into the FOCs | `eq_25_2_6` |
| (25.2.7)–(25.2.8) | `θ_{t+1} = u′(f(x_{t+1})) m_{t+1} h_{t+1}`; Euler in `θ` form | `eq_25_3_1`, `Economy.Euler`, `ce_iff` |
| §25.2.4, p. 1063 | `θ_{t+1}` intermediates the future | `ce_iff`, `ce_cons` |

## §25.3 Recursive Ramsey problem (pp. 1063–1069) — `Setting`, `Ramsey`, `Competitive`, `Example`

| Source | Claim | Lean |
| --- | --- | --- |
| (25.3.1) | `θ_t = u′(f(x_t))(m_t + x_t)` from `m h = m + x` | `eq_25_3_1` |
| (25.3.2) | Euler inequality as `θ ≤ u′x + v′m + βθ′` (= if `m < m̄`) | `eq_25_3_2`, `eq_25_3_2_euler` |
| p. 1063 | Ramsey problem over sequences | `ram_ramsey_attained` |
| (25.3.3)–(25.3.4) | Continuation Ramsey Bellman equation | `eq_25_3_3`, `eq_25_3_4` |
| (25.3.5) | Policy functions `x, m, h, g` | `eq_25_3_5` |
| (25.3.6)–(25.3.7) | Ramsey value `H` with the Euler constraint at `t = 0` | `eq_25_3_6` |
| p. 1065 | Iterating (25.3.5) from the Ramsey `θ` gives the Ramsey plan | `ram_plan_iterate` |
| p. 1065 | Time inconsistency `(x₀, h₀, m₀) ≠ (x₁, h₁, m₁)` | not formalised: a claim about computed solutions ("in general") |
| (25.3.8)–(25.3.9), fn 3 | `H = max J(θ)` | `eq_25_3_8` (with `θ ∈ Ω` added) |
| §25.3.3, p. 1066 | Operator from `Ω₀` to `Ω₁`, start from `Ω₀ ⊇ Ω`, iterate to convergence, `D` monotone | `Economy.B`, `ce_B_mono`, `ce_B_start`, `ce_B_iterate` |
| §25.3.4, p. 1066 | Example economy | `ex`, `ex_params`, `ex_XSet`, `ex_up_deriv`, `ex_vp_deriv`, `ex_vp_mf`, `ex_m_vp`, `ex_regular` |
| Figs 25.3.1–25.3.4 | Computed `J`, policies, time series | not formalised: numerical |
| p. 1067, fn 4 | Narrative of the gradual Ramsey deflation | not formalised: narrative of computed results |

## §25.4 Competitive equilibrium (p. 1069) — `Competitive`

| Source | Claim | Lean |
| --- | --- | --- |
| §25.4.1 | Government policy, price system, allocation, competitive equilibrium | `Economy.CE` (the §25.6 form; the household problem itself is not formalised, see §25.2.3) |

## §25.5 Inventory of key objects (pp. 1069–1072) — `Competitive`, `Ramsey`, `Sustainable`

| Source | Claim | Lean |
| --- | --- | --- |
| item 1 | `Ω` | `Economy.Omega` |
| item 2, (25.5.1) | Recursive competitive equilibrium; domain and range of `Ψ` in `Ω` | `eq_25_5_1` |
| item 3, fn 5 | Recursive Ramsey plan (Chang's Proposition 3) | `ram_plan_iterate`, `eq_25_3_5` |
| fn 6 | Atkeson–Chari–Kehoe implementation | not formalised: narrative |
| item 4, (25.5.2) | Recursive credible policy and the credibility inequality | `eq_25_5_2` (with `χ`, correction 4) |
| fn 7 | Credible plans without recursive representations | not formalised: remark |
| fn 8 | One-period deterrence suffices | `footnote_25_8` |
| p. 1072 | State `(w, θ)` encodes history dependence | `rstate`, `eq_25_5_2` |

## §25.6 Analysis (pp. 1072–1078) — `Competitive`, `Ramsey`, `ValueSets`

| Source | Claim | Lean |
| --- | --- | --- |
| Definition: CE, p. 1072 | `(m⃗, x⃗, h⃗) ∈ E^∞` with (25.2.4)–(25.2.6) | `Economy.CE`, `ce_iff` |
| p. 1072 | CE nonempty (`h_t = 1`) | `ce_nonempty`, `ce_constant_interior` |
| p. 1072 | CE compact | `ce_isClosed`, `ce_isCompact` |
| Proposition, p. 1072 | Continuation of a CE is a CE | `ce_shift` |
| p. 1072 | Ramsey problem; `θ₀ = u′(f(x₀))(m₀ + x₀)` | `ram_ramsey_attained`, `Economy.theta` |
| p. 1073 | `Ω`; nonempty compact subset of `ℝ₊` | `Economy.Omega`, `ce_omega_nonempty`, `ce_omega_isCompact`, `ce_omega_nonneg` |
| Definition `Γ(θ)`, p. 1073 | CE sequences starting from `θ` | `Economy.Gamma`, `ce_gamma_nonempty_iff`, `ce_gamma_isCompact` |
| p. 1073, steps 1–2 | `w(θ) = max_{Γ(θ)}`, Ramsey value `max_Ω w` | `Economy.W`, `ram_W_attained`, `eq_25_3_8` |
| Proposition (25.6.1)–(25.6.5) | Bellman equation for `w(θ)` | `eq_25_6_1` |
| p. 1074 | Operator `B` | `Economy.B` |
| Proposition (i), p. 1074 | Self-generation | `ce_B_selfGeneration` |
| Proposition (ii), p. 1074 | Factorization `Ω = B(Ω)` | `ce_B_factorization`, `ce_omega_subset_B` |
| p. 1074 | `Ω` largest fixed point; `B` monotone; limit of iterations | `ce_omega_largest`, `ce_B_mono`, `ce_B_isCompact`, `ce_B_iterate` |
| §25.6.1 | Histories, strategies | `spath`, `sact`, `hhist` |
| p. 1074 | `CE_π`, nonempty and compact | `Economy.CEpi`, `ce_CEpi_nonempty`, `ce_CEpi_isCompact`, `ce_CEpi_shift`, `ce_CEpi_mem_CEpi0` |
| Definition, p. 1074 | Admissible strategy | `Economy.Admissible` |
| p. 1075 | `CE_π⁰` | `Economy.CEpi0`, `ce_CEpi0_eq`, `ce_CEpi0_isCompact`, `ce_CEpi0_subset` |
| Remark, p. 1075 | Characterisation of `CE_π⁰` | `remark_25_6_1` (bracket corrected) |
| Definitions, p. 1075 | Allocation rule; competitive allocation rule | `outc`, `Economy.Competitive` |
| §25.6.2, p. 1075 | `S` | `Economy.S` |
| (25.6.6)–(25.6.9) | Operator `D` | `Economy.D`, `vs_D_eq_image` |
| Proposition (i)–(ii), p. 1076 | Self-generation; `S = D(S)` | `vs_D_selfGeneration`, `vs_D_factorization`, `vs_S_subset_D`, `vs_D_S_subset`, `vs_S_largest` |
| Proposition (i)–(ii), p. 1076 | `D` monotone; preserves compactness | `vs_D_mono`, `vs_D_isCompact` |
| p. 1076 | `S` compact; highest-`w` pair is the Ramsey pair | `vs_S_isCompact`, `vs_S_nonempty`, `vs_ramsey_point` |
| p. 1076 | Compute `S` by iterating `D` from a large set | `vs_D_start`, `vs_D_iterate`, `vs_D_iInter` |
| Figs 25.6.1–25.6.2, fn 9 | Computed value sets (Judd–Yeltekin–Conklin) | not formalised: numerical |

## §25.7 Sustainable plans (pp. 1078–1081) — `Sustainable`

| Source | Claim | Lean |
| --- | --- | --- |
| Definition, p. 1078 | Sustainable plan (i)–(iii) | `Economy.SP`, `Economy.Optimal` |
| Remark, p. 1078 | Continuation of an SP is an SP | `sp_continuation` |
| Definition, p. 1078 | Sustainable outcomes `Θ` | `Economy.Theta`, `sp_Theta_subset`, `sp_outcome_CE` |
| p. 1079 | `S̃`; compact subset of `W × Ω`; nonempty | `Economy.St`, `sp_St_subset_S`, `sp_St_bound`, `sp_St_isCompact`, `sp_St_nonempty` |
| p. 1079, items i–iii | Time-0 components of an SP | `sp_St_subset_Dt` |
| (25.7.1)–(25.7.5) | Operator `D̃` | `Economy.Dt`, `sp_Dt_iff`, `sp_inc_isClosed` |
| p. 1080 | `D̃` adds (25.7.3) to `D` | `sp_Dt_subset_D` |
| Proposition (i)–(ii), p. 1080 | Self-generation; `S̃ = D̃(S̃)` | `sp_Dt_selfGeneration`, `sp_Dt_factorization`, `sp_St_largest` |
| Proposition (i)–(ii), p. 1080 | `D̃` monotone; preserves compactness | `sp_Dt_mono`, `sp_Dt_isCompact` |
| p. 1080 | Highest and lowest value SP | `sp_best_worst` |
| p. 1080 | Compute `S̃` by iterating `D̃` from a large set | `sp_Dt_iterate` |
| p. 1075 | A fixed point of `D` is a good initial set for `D̃` | `sp_Dt_iterate_from_S` |
| p. 1080 | Raising `β` expands `S̃`; Ramsey sustainable at `β = .8`, not at `β = .3` | not formalised: numerical (computed sets) |
| p. 1081 | Recursive representation from any `(w₀, θ₀) ∈ S̃` | `sp_recursive_representation`, `rstate`, `rsigma`, `ralpha` |

## Supporting results

| Lean | Content |
| --- | --- |
| `ccons`, `ce_cons` | Prepending a first-period outcome to a continuation CE |
| `ce_ESet_isCompact`, `ce_theta_continuousOn`, `ce_ret_continuousOn`, `ce_lhs_continuousOn`, `ce_feas_isClosed`, `ce_feas_theta_isClosed`, `ce_theta0_continuousOn`, `ce_subset_pi`, `ce_nested` | Topology of the constraint sets |
| `ram_ret_bound`, `ram_summable`, `ram_V_summable`, `ram_V_rec`, `ram_V_cons`, `ram_V_bound`, `ram_V_continuousOn`, `ram_V_le_W`, `ram_W_bound` | Values of sequences |
| `ram_telescope_le`, `ram_telescope_eq` | Discounted telescoping (one-shot deviation) |
| `vs_S_bound`, `vs_DT_aux_isClosed`, `vs_dval_continuousOn`, `vs_DT_mono`, `vs_DT_isCompact`, `vs_DT_nested` | Admissible tuples of `D` |
| `sp_spath_eq`, `sp_hhist_cons`, `sp_sact_cons`, `sp_outc_cons`, `sp_hhist_append`, `sp_sact_append`, `sp_outc_append`, `sp_outc_h`, `sp_zero_CE` | Histories and outcomes |

## Beyond the text

None of the proposal's beyond-the-text items concerns Chapter 25.
