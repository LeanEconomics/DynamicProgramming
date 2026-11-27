# Source map: Ljungqvist and Sargent, Chapter 21 (Incentives and Insurance)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 21, printed pp. 871–932. Lean names are relative to `LS.IncentivesInsurance`;
names prefixed `Miao.` are from the dependency `RecursiveContracts` (Miao, Chapter 22). Departures
are in [corrections](corrections.md).

## §21.1–§21.2 Introduction and environment (pp. 871–875) — `ClosedForm`

| Source | Claim | Lean |
| --- | --- | --- |
| §21.1, pp. 871–872 | Promised values as the state; three environments | not formalised: discursive |
| (21.2.1), p. 872 | Preferences `E Σ βᵗ u(c_t)` | the objectives `rc_obj`, `hs_obj` |
| (21.2.2), p. 872 | `v_pool = u(Σ Πₛ yₛ)/(1 − β)` | `os_vpool`, `eq_21_2_2`, `os_tsum_const` |
| pp. 873–875 | Environments (a)–(c); Figures 21.2.1–21.2.2 | not formalised: description and figures |

## §21.3 One-sided no commitment (pp. 875–893) — `ClosedForm`, `RecursiveLC`, `Profits`, `Concavity`, `GlobalContract`, `BankBalance`

| Source | Claim | Lean |
| --- | --- | --- |
| (21.3.1), p. 876 | Moneylender's expected profit | `rc_obj` (recursive form), `pr_Pvaut` |
| (21.3.2), p. 876 | `v_aut = Σ Πₛ u(yₛ)/(1 − β)` | `os_vaut`, `eq_21_3_2`, `os_vaut_spec` |
| (21.3.3), p. 876 | Participation constraints on histories | recursive form (21.3.6): `rc_PC`; Markov sequence form `Miao.lc_IC` |
| p. 877 | Recursive representation `c = g(x, y)`, `x' = ℓ(x, y)` | not formalised: motivation |
| (21.3.4)–(21.3.8), p. 878 | Bellman problem and constraints | `rc_PK`, `rc_PC`, `rc_bounds`, `rc_feasible`, `rc_obj` |
| p. 878 | `P` decreasing; constraint set convex | Markov version `Miao.lc_bellman_antitone`, `Miao.lc_feasible_convex` |
| (21.3.9), p. 879 | The Lagrangian | `rc_lagr`, `rc_lagr_eq` |
| (21.3.10)–(21.3.11), p. 879 | First-order conditions | `eq_21_3_10`, `eq_21_3_11` |
| p. 879 | Envelope `P'(v) = −μ`; FOC sufficiency | envelope as hypothesis (`eq_21_3_13`); Markov derivation `Miao.eq_22_7`; sufficiency `rc_sufficiency` |
| (21.3.12), p. 879 | `u'(cₛ) = −P'(wₛ)⁻¹` | `eq_21_3_12` |
| (21.3.13), p. 879 | `P'(wₛ) = P'(v) − λₛ/Πₛ` | `eq_21_3_13` |
| p. 880 | `λₛ > 0`: `wₛ > v`, `cₛ < yₛ` | `rc_binding` |
| (21.3.14)–(21.3.16), p. 881 | Amnesia: `g₁(y)`, `ℓ₁(y)` well defined | `eq_21_3_16`, `rc_expansion_mono` |
| (21.3.17), p. 881 | `λₛ = 0`: `wₛ = v`, `cₛ = g₂(v)` | `eq_21_3_17` |
| (21.3.18)–(21.3.19), p. 882 | `c = max{g₁(y), g₂(v)}`, `w = max{ℓ₁(y), v}` | `eq_21_3_18_19` |
| (21.3.20), p. 882 | Cutoff `ȳ(v)` increasing; constraint binds only above it | `eq_21_3_20` |
| p. 883 | Promised values never decrease; full insurance after `y_S` | `eq_21_3_27b`; Markov/i.i.d. `Miao.lc_iid_full_insurance` |
| (21.3.21a)/(21.3.22a), pp. 883–884 | Binding participation constraint | `eq_21_3_22a` |
| (21.3.21b), p. 883 | `w_S = u(c_S)/(1 − β)` | `eq_21_3_21b` |
| (21.3.22b), p. 884 | The backward recursion | `eq_21_3_22b`, `os_w_eq` |
| (21.3.23), p. 884 | `v₀ = v_aut` | `eq_21_3_23` |
| (21.3.24), p. 884 | Formula for `wⱼ` | `eq_21_3_24`; closed form `os_w` |
| (21.3.25), p. 884 | `u(cⱼ) = u(yⱼ) − β Σ_{k ≤ j} Πₖ (u(yⱼ) − u(yₖ))` | `eq_21_3_25`, `os_uc`, `os_sum_diff`; existence of `cⱼ`: `pr_exists_c`, `pr_uc_mem` |
| p. 884 | `u(c₁) = u(y₁)`, `u(cⱼ) < u(yⱼ)` for `j ≥ 2`, `w₁ = v_aut` | `os_state_one`, `os_uc_lt`, `os_gap_pos` |
| pp. 884–885 | `wⱼ`, `cⱼ` increase with the record | `os_strictMono`, `os_w_succ`, `os_uc_succ`, `os_cum_le_one`, `os_cum_pos` |
| (21.3.26), p. 885 | `c̃` for `v₀ ∈ [w_{k−1}, w_k)` | `eq_21_3_26`, `os_Phi` |
| p. 885 | Low states' participation constraints hold | `os_low_states_PC` |
| p. 885 | "`c̃ > cⱼ` is plausible" | weak form in `os_low_states_PC` (hypothesis `u(c̃) ≥ u(c_{k−1})`); `eq_21_3_36` gives `Φ(w_{k−1}) = u(c_{k−1})` |
| pp. 885–886 | `v₀ ≥ w_S`: constant consumption, all constraints hold | `os_constant_contract` |
| (21.3.27), p. 886 | Record-state summary | `os_record`, `os_record_succ`, `eq_21_3_27a`, `eq_21_3_27b` |
| (21.3.28a), p. 886 | `P(w_S)` | `eq_21_3_28a` |
| (21.3.28b), p. 886 | Profit recursion | `eq_21_3_28b`, `pr_P`, `pr_K`, `pr_tail_eq`, `pr_denom_pos`, `pr_sum_Ioc_bot`, `pr_cum_succ` |
| (21.3.29), p. 887 | `cⱼ ≤ (1 − βF j) yⱼ + β Aⱼ`, strict for `j > 1` | `eq_21_3_29`, `pr_A`, `pr_chat` |
| (21.3.30), p. 887 | First-period profit of the limited obligation | `eq_21_3_30` |
| (21.3.31), p. 887 | Later profits of the limited obligation | `eq_21_3_31` |
| p. 888 | Limited obligation breaks even; zero for `y₁` | `pr_L`, `pr_L_eq`, `pr_L_nonneg`, `pr_L_one` |
| p. 888 | `P(v_aut)` is a constellation of limited obligations; **`P(v_aut) > 0`** | `pr_Pvaut_eq`, `pr_Pvaut_eq_P_one`, `pr_Pvaut_pos`; instance `pr_Pvaut_pos_log` |
| p. 888 | Zero-profit `c̃` | `pr_zero_profit` |
| p. 888 | `P(w_S) > 0` ⇒ `v₀ = v_pool` | `pr_P_S_pos_iff` |
| (21.3.32)–(21.3.33), p. 889 | `u(c̃(v₀)) = Φₖ(v₀)`, `c̃ = u⁻¹(Φₖ)` | `os_Phi`, `cv_ct`, `eq_21_3_33`, `cv_Phi_hasDerivAt`, `cv_Phi_affine` |
| (21.3.34a), p. 889 | `c̃' > 0` | `eq_21_3_34a` |
| (21.3.34b), p. 889 | `c̃` strictly convex | `eq_21_3_34b` |
| p. 889 | `P(v₀)` on a piece | `cv_P`, `cv_P_spec` |
| (21.3.35a), p. 889 | `P' = −(u⁻¹)'(Φₖ) < 0` | `eq_21_3_35a` |
| (21.3.35b), p. 890 | `P` strictly concave on a piece | `eq_21_3_35b` |
| (21.3.36), p. 890 | `Φₖ(wₖ) = Φ_{k+1}(wₖ)`; continuity and `C¹` of `P` | `eq_21_3_36`, `eq_21_3_36_value`, `eq_21_3_36_deriv`, `gc_Phi_self`, `gc_Phi_diff`, `gc_Phi_mono` |
| pp. 879, 889–890 | `P` strictly concave on `[v_aut, w_S]` (and beyond) | `gc_P`, `gc_idx`, `gc_b`, `gc_idx_eq`, `gc_P_piece`, `gc_piece_tangent`, `gc_tangent`, `gc_b_mono`, `gc_exists_piece`, `gc_strictConcave_of_tangent`, `gc_P_tangent`, `gc_P_strictConcave` |
| pp. 883–886, (21.3.4) | The closed-form contract (21.3.26)–(21.3.27) solves the Bellman equation | `gc_contract_optimal` |
| (21.3.37)–(21.3.38), p. 891 | Cross-section CDFs `(F j)^{t+1}` | `eq_21_3_38` |
| (21.3.39), p. 891 | Densities | `eq_21_3_39` |
| (21.3.40), p. 891 | Bank balance recursion | `bb_B`, `eq_21_3_40`, `bb_B_eq` |
| (21.3.41), p. 891 | Asymptotic balance recursion | `eq_21_3_41`, `bb_flow_tendsto` |
| (21.3.42), p. 892 | `P(v₀)` from the tail of `B_t` | `eq_21_3_42`, `bb_R`, `bb_summable`, `bb_R_tendsto` (corrected form, see corrections) |
| p. 892 | `P(v₀) = 0` ⇒ `B_t → (c_S − E y)/r ≥ 0`; `P(v₀) > 0` ⇒ `B_t → ∞` | `bb_B_tendsto_of_zero`, `bb_B_tendsto_atTop`, `pr_P_S_nonpos` |
| p. 892 | `Prob(c_t = c_S) → 1` | `bb_prob_cS_tendsto`, `bb_split_top` |
| §21.3.7, pp. 893–895 | Numerical example, Figures 21.3.3–21.3.4 | not formalised: numerical |

## §21.4 A Lagrangian method (pp. 893–897) — `Lagrangian`

| Source | Claim | Lean |
| --- | --- | --- |
| (21.4.1)–(21.4.2), pp. 894–895 | Constraints and Lagrangian | `eq_21_4_5` (left side, along a path) |
| (21.4.3), p. 895 | Abel summation | `eq_21_4_3_finite`, `eq_21_4_3` (via `Miao.lc_lagrangian_rewrite`) |
| (21.4.4), p. 896 | `μₜ = μ_{t−1} + αₜ` | `eq_21_4_4` (`Miao.lc_cumMult`) |
| (21.4.5), p. 896 | Transformed Lagrangian | `eq_21_4_5` (finite horizon) |
| (21.4.6a), p. 896 | `u'(cₜ) = 1/(μₜ + φ)`; `−(μₜ + φ) = P'(w)` | `eq_21_4_6a`, `lg_multiplier_eq_deriv` |
| (21.4.6b)–(21.4.6c), p. 896 | Complementary slackness | Markov sufficiency `Miao.lc_lagrangian_sufficiency` |
| pp. 896–897 | `cₜ` nondecreasing, constant iff `αₜ = 0` | `lg_consumption_path` |
| p. 897 | Parameterised expectations | not formalised: numerical method |

## §21.5 Insurance with asymmetric information (pp. 897–908) — `PrivateInfo`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 898 | Assumptions on `u`, Condition A | `Miao.HIModel`, `Miao.assumption_22_3_1` (corrections item 11) |
| (21.5.1)–(21.5.5), p. 898 | Bellman equation; existence and uniqueness | `eq_21_5_1` (`Miao.proposition_22_3_1`); `Miao.hi_T`, `Miao.hi_C`, `Miao.hi_Feasible` |
| (21.5.6), p. 899 | Bounds on `P` | `eq_21_5_6` (`Miao.hi_P_InF`) |
| p. 899 | `lim_{v→−∞} P'(v) = 0` | `ai_deriv_tendsto_atBot`, `ai_mvt`; instance `ai_deriv_tendsto_atBot_instance` |
| p. 899 | `lim_{v→v_max} P'(v) = −∞`, `P → −∞` | `ai_deriv_tendsto_vmax` (from `P → −∞`) |
| §21.5.1, p. 900 | `b_{s−1} ≥ bₛ`, `w_{s−1} ≤ wₛ` | `ai_monotone` (`Miao.lemma_22_3_1`) |
| §21.5.2, (21.5.7)–(21.5.8), p. 901 | Local constraints suffice | `ai_local_enough` (`Miao.lemma_22_3_2`) |
| §21.5.3, Proposition, pp. 901–902 | `P` concave | `ai_proposition_concave` (`Miao.proposition_22_3_1_concave`) |
| p. 902 | Assumption: `P` strictly concave | `Miao.assumption_22_3_2` |
| §21.5.4, p. 903 | Local downward constraints bind | `Miao.hi_proposition_22_3_2_concave`; `Miao.hi_repair` |
| §21.5.5, (21.5.9)–(21.5.10), p. 903 | Coinsurance | `ai_coinsurance` (`Miao.proposition_22_3_3`) |
| (21.5.11)–(21.5.13), p. 904 | First-order and envelope conditions | `Miao.hi_FOC` (hypotheses) |
| (21.5.14), p. 904 | `Σ Πₛ P'(wₛ) = P'(v)` | `eq_21_5_14`, `ai_telescope`; `Miao.eq_22_30`, `Miao.hi_martingale_of_shift` |
| §21.5.7, p. 905 | `μ = 0` ⇒ (21.3.12) | `ai_no_ic_binding` |
| §21.5.8, p. 905 | `w₁ < v < w_S` | `Miao.lemma_22_3_3` |
| p. 906 | Raising all `wₛ` by `1/β` preserves IC; cost `Σ Πₛ P'(wₛ)` | `Miao.hi_C_shift`, `Miao.hi_martingale_of_shift` |
| §21.5.9, p. 906 | `v_t → −∞` almost surely | `Miao.proposition_22_3_4`, `Miao.hi_poverty_martingale`; instance `Miao.hi_poverty_example` |
| footnote 7, p. 902 | Concavity suffices for immiseration | `Miao.proposition_22_3_4` uses only the martingale and spreading |
| p. 907, footnote 8 | Spreading cost `−0.5ε²P''(w̄)`; Taylor expansion | `ai_footnote_8`; printed error `ai_footnote_8_printed_false` |
| p. 907 | `lim P''` at the endpoints | not formalised: does not follow (corrections item 12) |
| p. 907 | Zero-profit `v₀`, no renegotiation | not formalised: discussion |
| §21.5.10–§21.5.11, p. 908 | Atkeson–Lucas; comparison with self-insurance | not formalised: cited literature |

## §21.6 Insurance with unobservable storage (pp. 909–921) — `HiddenStorage`, `StorageTwoPeriod`

| Source | Claim | Lean |
| --- | --- | --- |
| (21.6.1)–(21.6.2), p. 910 | Feasibility | `hs_feasible` |
| (21.6.3), p. 911 | `Γ(ŷ, k̂; b)` and the strategy set `Ω_T` | `hs_Gamma`, `hs_Omega`, `hs_adapted` |
| (21.6.4), p. 911 | Incentive compatibility | `hs_IC` |
| Proposition 1, (21.6.5)–(21.6.7), pp. 911–912 | Private storage is without loss of generality zero | `proposition_21_6_1`, `hs_bo`, `hs_Ko` |
| (P1), p. 912 | Efficient allocation | `hs_obj`, `hs_feasible`, `hs_IC` |
| Proposition 2, (P2), p. 913 | Efficient consumption = borrowing/lending allocation | `hs_P2feasible`; incentive compatibility of `c*` for every `T`: `hs_cstar_IC`, `hs_telescope`; converse not formalised (corrections item 15) |
| (21.6.8)–(21.6.9), p. 913 | First-order conditions of (P2) | `T = 2`: `eq_21_6_8_9`, `hs_P2_optimal`, `hs_EU` |
| p. 914 | `c*` unique | `T = 2`: `hs_P2_unique` |
| §21.6.4, p. 914 | Last-period transfers independent of reports; `(bₛ, eₛ)` encoding | not formalised: setup of (P3) |
| (P3), conditions (i)–(iii), pp. 915–918 | Characterisation of (P3) | not formalised (corrections item 15) |
| (21.6.10)–(21.6.12), pp. 916–917 | Perturbation; `δ > Rε` | `eq_21_6_12` |
| Lemma, p. 917 | `Z(m_a) = W(m_a)`, `m_b > m_a` ⇒ `Z(m_b) > W(m_b)` | `hs_lemma`, `hs_Zobj`, `hs_Wobj` |
| p. 918 | Certainty equivalent `Ψ̃` | not formalised: needs the savings value `Z` |
| p. 918 | `b*ₜ = c*ₜ − yₜ`, `K*ₜ` | `hs_Kstar`, `hs_Kstar_spec`; printed error `hs_Kstar_printed_false` |
| p. 918 | `(c*, 0, b*, K*)` incentive compatible w.r.t. `Ω₂` | `hs_cstar_IC` (any `T`) |
| §21.6.5, p. 919 | Role of the planner; Allen (1985) | not formalised: discussion |
| (21.6.13), p. 920 | Nonnegative aggregate storage | hypothesis of the decentralisation (storage `K*ₜ ≥ 0`) |
| (21.6.14)–(21.6.16), pp. 920–921 | Decentralisation: `a_T = 0`, bond market clears | `eq_21_6_16`, `hs_bond` |
| p. 921 | Reverse argument (equilibrium with `1 + r = R` is efficient) | not formalised: stated without proof |

## §21.7 and Appendix 21.A (pp. 922–925) — `PhelanTownsend`

| Source | Claim | Lean |
| --- | --- | --- |
| §21.7, p. 922 | Concluding remarks | not formalised: discursive |
| (21.A.1)–(21.A.3), p. 923 | Spear–Srivastava problem (finite outputs) | `pt_SS_PK`, `pt_SS_IC`, `pt_SS_obj`; continuum version `Miao.ha_principalValue`, `Miao.ha_IC`, `Miao.ha_PK` |
| (21.A.4)–(21.A.5), p. 924 | Lottery constraints | `pt_A4a`, `pt_A4bc`, `pt_A5` |
| (21.A.6), p. 925 | Likelihood-ratio incentive constraint | `pt_A6`; derivation `eq_21_A_6` |
| (21.A.7), p. 925 | Bellman equation; one step is an LP | `pt_obj`, `pt_feasible`, `pt_linear`, `pt_feasible_convex` |
| p. 925 | Lotteries often redundant | not formalised: empirical remark |

## Exercises (pp. 926–932) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 21.1(a), p. 926 | Bellman equation for `C(v, i)` with enforcement | `exercise_21_1_ab` |
| Ex 21.1(b), p. 926 | Constant consumption, constant promised value | `exercise_21_1_ab`; deterministic first best `Miao.lc_first_best` |
| Ex 21.1(c), p. 926 | Autarky Bellman equations | `exercise_21_1_c` (`Miao.lc_autarky_recursion`) |
| Ex 21.1(d), pp. 926–927 | Bellman equation with participation constraints; law of motion | `Miao.lc_BellmanAt`, `Miao.lc_optimal_contract`, `Miao.eq_22_11`; promised values can fall with Markov endowments: `Miao.lc_promise_decrease_counterexample` |
| Ex 21.2(a)–(e), p. 927 | Matlab: contract, profits, CDFs, savings, zero-profit `v` | not formalised: computational; formulas `eq_21_3_25`, `eq_21_3_28b`, `pr_Pvaut_pos`, `eq_21_3_38`, `eq_21_3_40`, `pr_zero_profit` |
| Ex 21.3(a)–(e), pp. 927–929 | Matlab: Thomas–Worrall (1988) wage contract | not formalised: computational; the §21.3 results with wages as endowments; printed `w` for `ω` (corrections item 4) |
| Ex 21.4(a), p. 930 | One Bellman step is a linear program | `exercise_21_4_a` |
| Ex 21.4(b), p. 930 | Grid parameters; `b_min` | `exercise_21_4_b_bmin` (printed error), `exercise_21_4_extract`; the computation is not formalised |
| Ex 21.4(c)–(d), p. 930 | Transition laws; CDFs (Matlab) | not formalised: computational |
| Ex 21.5(a), p. 931 | Bellman equation for the IMF | `exercise_21_5_a` (with `rc_feasible`, `rc_obj`) |
| Ex 21.5(b), p. 931 | Optimal sustainable contract at `v_aut` | the §21.3 closed forms with `u(c) = −W(−c)`, `y = −g`: `exercise_21_5_a`, `eq_21_3_25`, `eq_21_3_27a` |
| Ex 21.5(c), p. 932 | Taxes ratchet down; cohort effect | `exercise_21_5_c`, `ex_record_mono`; cohort effect: the distribution after `t` periods `eq_21_3_38` |
| Ex 21.5(d), p. 932 | IMF earns positive expected profit at `v_aut` | `exercise_21_5_d` |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| General-horizon Cole–Kocherlakota theorem (Proposition 2 converse for `T > 2`) | beyond the text, deferred (cited in the book) |
