# Source map: Ljungqvist and Sargent, Chapter 17

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 17, Self-Insurance, printed pp. 759–783, with five exercises. Lean names are
relative to `LS.SelfInsurance`. Departures from the book are in [corrections](corrections.md).

Reused from dependencies:
- **Miao `IncompleteMarkets`** (`Miao.IncompleteMarkets`): the income-fluctuation model
  `SIModel` and its `Solution` (value function, envelope condition), the Euler inequality
  `SIModel.Solution.euler` and (8.7) `eq_8_7`, monotonicity and continuity of the policies
  (`lemma_8_3_1`, `continuousOn_sav`), `D_le_low`, `D_continuousOn`; `ay_beta_R_lt_one`
  (stationary equilibria need `β(1 + r) < 1`, the remark of §17.9).
- **LS `Overview`** (`LS.Overview`): `overview_quadratic_deriv`, `eq_1_3_4` (Hall martingale),
  `eq_1_3_5` (the annuity rule), `overview_idSystem`, `overview_marginal_utility_converges`
  (supermartingale convergence), `overview_certainty_equivalence`,
  `overview_fn3_counterexample`.
- **Mathlib:** `Supermartingale`, `supermartingale_of_setIntegral_succ_le`,
  `Submartingale.ae_tendsto_limitProcess`, `Filtration.natural`,
  `iIndepFun.indep_comap_natural_of_lt`, `indepFun_iff_map_prod_eq_prod_map_map`,
  `integral_prod`, `measure_limsup_eq_one` (second Borel–Cantelli), `Measure.infinitePi`,
  `StrictConvexOn.map_sum_lt` (Jensen), `mgf_id_gaussianReal`, `condExp_indep_eq`.
- **LS `TimeSeries`**: declared; not needed (the Markov productivity process of §17.8 enters
  only through conditional expectations of `V₁`).

## 17.1–17.2 Introduction; the consumer's environment (pp. 759–761)

| Source | Claim | Lean |
| --- | --- | --- |
| §17.1 | Introduction | not formalised (narrative) |
| (17.2.1) | Objective `E₀ ∑ β^t u(c_t)` | setting of `nbImproves`, `SIModel` |
| (17.2.2) | `a_{t+1} = (1 + r)(a_t − c_t) + y_{t+1}`, `0 ≤ c_t ≤ a_t`, `a₀ = y₀` | `eq_17_2_2`, `nbFeasible`, `iid_ls_budget`, `iidPath` |
| p. 760 | `b_t = −a_t + y_t`; `a₀ = y₀` ⇔ `b₀ = 0` | `nb_assets_eq_income_iff`, `exercise_17_1_a` |
| (17.2.3) | Bellman equation | `eq_17_2_3` |
| p. 760 | `V` increasing, strictly concave, differentiable | hypothesis `SIModel.Solution` (correction 10); instance `iidSqrtSolution` |
| p. 761, fn 1–2 | Settling down vs impoverishment | not formalised (narrative, Ch 21) |

## 17.3 Nonstochastic endowment (pp. 761–767)

| Source | Claim | Lean |
| --- | --- | --- |
| (17.3.1) | Budget in debt | hypotheses of `nl_iterate_le`, `nl_iterate_eq` |
| (17.3.2) | No-borrowing `b_{t+1} ≤ 0` | `nbFeasible` (`s_t ≥ 0`) |
| (17.3.3) | Natural debt limit, recursion | `nlDebtLimit`, `eq_17_3_3` |
| (17.3.3) | The maximal repayable debt | `nl_debt_le_limit` |
| (17.3.4) | Present-value budget | `eq_17_3_4` |
| (17.3.5) | First-order conditions | `eq_17_3_5` (constant plan; correction 7) |
| (17.3.6) | `c/(1 − β) = ∑ β^t y_t` | `nlConstCons`, `eq_17_3_6` |
| (17.3.7) | `∑ β^j c_{t+j} + b_t = ∑ β^j y_{t+j}` | `eq_17_3_7` |
| p. 763 | `b_t = β^{−t}∑_{j<t} β^j (c − y_j) = ∑ β^j y_{t+j} − c/(1 − β) ≤ b̄_t` | `nlConstDebt`, `nl_constant_debt`, `nl_constant_debt_eq`, `nl_constant_debt_le_limit` |
| p. 763 | Perfect consumption smoothing | `nl_constant_optimal`, `nl_constant_optimal_tan` |
| p. 763, fn 3 | Pointer to Exercise 17.1 | see Exercise 17.1 |
| p. 763, fn 4 | Why `a_t` rather than `(b_t, y_t)` | not formalised (narrative) |
| (17.3.8) | `u'(c_t) ≥ u'(c_{t+1})`, `=` if `c_t < a_t` | `eq_17_3_8` |
| p. 764 | Conditions (a)/(b) | `nb_conditions_ab` |
| p. 764 | Consumption never falls; rises only when constrained | `nb_cons_mono`, `nb_sav_zero_of_lt` (two-date perturbations `nbTwoDate`, `nb_twoDate_sav`, `nb_twoDate_gain`) |
| (17.3.9) | `∑ β^j c_{t+j} = a_t + ∑_{j≥1} β^j y_{t+j}` | `eq_17_3_9`, `nb_budget_sum` |
| (17.3.10) | At binding dates `∑ β^j c_{t+j} = ∑ β^j y_{t+j}` | `eq_17_3_10` |
| p. 764 | Constant consumption after the last binding date | `nb_last_binding`, `nb_cons_le_annuity` |
| (17.3.11) | Annuity value `x_t` | `nbAnnuity`, `eq_17_3_11` |
| **Proposition 1** | `c̄ = lim c*_t = sup_t x_t` | `proposition_1` |
| p. 765 proof | `c̄ ≤ x̄` | `proposition_1` (via `nb_last_binding`, `nb_cons_le_annuity`; correction 8) |
| p. 766 proof | `c̄ ≥ x̄`, the `c^ε` construction | `nb_sav_small`, `nbBump`, `nb_bump_sav`, `proposition_1` |
| p. 766 | Jump dates coincide with record dates of `x_t` | corrected: `nb_jump_is_record`; converse false: `nb_record_not_jump` (correction 1) |
| p. 766 | Finite last jump: bounded monotone convergence | `proposition_1` |
| — | Sufficiency of (a)/(b) plus transversality | `nb_weighted_identity`, `nb_no_improve`, `nb_sufficiency`, `nb_sufficiency_tan` (correction 6) |
| — | Utility class is non-empty | `nb_utility_example` |
| (17.3.13a,b) | Periodic endowment: `x_even = 1/(1 + β)`, `x_odd = β/(1 + β)` | `nbPeriodic`, `eq_17_3_13`, `nb_periodic_debtLimit` |
| p. 767 | `c̄ = 1/(1 + β)` from date 0 | `nb_periodic_optimal`, `nb_periodic_limit` |
| p. 767 | Assets alternate between `1/(1 + β)` and `1` | `nb_periodic_assets`, `nb_periodic_sav` |

## 17.4 Quadratic preferences (pp. 767–769)

| Source | Claim | Lean |
| --- | --- | --- |
| (17.4.1) | `lim β^t b_t² = 0` ⇒ `β^t b_t → 0` | `qd_tv_of_sq` (pathwise; correction 9) |
| (17.4.2) | `b_t = ∑ β^j (y_{t+j} − c_{t+j})` | `eq_17_4_2` |
| fn 5 | Negative consumption and borrowing limits | not formalised (narrative) |
| p. 768 | `u'(c) = γ − c` | `qd_marginal_utility` |
| (17.4.3) | `E_t c_{t+1} = c_t` | `eq_17_4_3` |
| (17.4.4) | Permanent income rule | `eq_17_4_4`; hypotheses satisfiable: `qd_instance` |
| (17.4.5) | `b_{t+1} = b_t + rE_t∑ β^j y_{t+j} − (1 + r)y_t` | `eq_17_4_5` |
| (17.4.6) | `b_{t+1} = b_t + (1 + r)(y^p_t − y_t)` | `eq_17_4_6` |
| p. 768, fn 6 | Unit roots, cointegration | `qd_cointegration` (cointegrating relation); unit-root language not formalised |
| p. 769, fn 7 | Certainty equivalence | reused: `LS.Overview.overview_certainty_equivalence` |

## 17.5 Stochastic endowment: i.i.d. case (pp. 769–771)

| Source | Claim | Lean |
| --- | --- | --- |
| §17.2 | Finite distribution `Π_s` as an integral | `iid_integral_finite_law` |
| (17.5.1) | Euler inequality | `eq_17_5_1` |
| (17.5.2) | Benveniste–Scheinkman form | `eq_17_5_2` |
| p. 769 | `V'(a_t)` a nonnegative supermartingale | `iid_supermartingale_step`, `iid_setIntegral_step`, `iid_supermartingale` (`iidFiltration`, `iid_path_measurable`) |
| p. 769, fn 8–9 | Doob: `V'(a_t)` converges a.s. | `iid_marginal_converges`; Appendix `theorem_17_A` |
| p. 770 | Random income contradicts a finite limit of `a` | `iid_path_not_converge`, `iid_frequently` |
| p. 770 | Limit of `V'` is `0`, `a_t → ∞` | `iid_path_diverges`, `iid_divergence` (correction 11) |
| (17.5.3) | Assets not monotone | `eq_17_5_3` (with `iid_D_lt_low`, `iid_next_low_le`) |
| (17.5.4) | `u'(c) ≥ ∑ Π_s u'(c'_s)` | `eq_17_5_4` |
| p. 770 | Consumption diverges | `iid_cons_lower`, `iid_cons_tendsto`, `iid_divergence` |
| pp. 770–771 | Never optimal to fix consumption forever | implied by `iid_divergence`; not formalised separately (correction 11) |
| — | Probabilistic hypotheses satisfiable | `iid_canonical` |
| — | Regularity hypothesis satisfiable; without risk no divergence | `iidSqrtModel`, `iidSqrtSolution`, `iid_instance_annuity`, `iid_instance_no_divergence`, `iid_sqrt_tangent` |
| beyond the text (decision 5) | a.s. divergence of consumption at `βR = 1` | `iid_divergence` (in scope, proved) |

## 17.6 Stochastic endowment: general case (pp. 771–772)

| Source | Claim | Lean |
| --- | --- | --- |
| (17.6.1) | `u'(c_t) ≥ E[u'(c_{t+1}) | I_t]` | not formalised here (the general Euler inequality; Ch 1 `LS.Overview.overview_supermartingale`) |
| **Proposition 2** | Chamberlain–Wilson for sufficiently stochastic endowments | beyond the text, deferred (correction 15) |
| p. 772, fn 10 | Contrast with Proposition 1; pointer to Ex 17.3 | not formalised (narrative) |

## 17.7 Intuition (pp. 772–773)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 772 | Chamberlain–Wilson quotation | not formalised (narrative) |
| p. 773 | Jensen with `u''' > 0` | `int_jensen` |
| (17.7.1) | `c < ∑ Π_s c'_s` | `eq_17_7_1`; weak form `int_weak`; instance `int_instance` (correction 12) |
| p. 773 | Ratchet effect; quadratic utility | not formalised (narrative) |

## 17.8 Endogenous labour supply (pp. 774–777)

| Source | Claim | Lean |
| --- | --- | --- |
| (17.8.1) | `0 < β < +∞` | corrected: `eq_17_8_1`, `lab_eq_17_8_1_divergent` (correction 2) |
| A1–A3 | Assumptions on `u` | hypotheses where used |
| (17.8.2) | Budget | `eq_17_8_2` |
| (17.8.3)–(17.8.4) | Static problem `J(Y, e)` | hypotheses of `eq_17_8_6` |
| (17.8.5) | `u₂/u₁ ≥ ew`, `=` if `h < 1` | `eq_17_8_5`, `lab_foc_instance`, `lab_deriv_nonneg_of_left_max`, `lab_deriv_nonpos_of_right_max` |
| p. 775 | `J` bounded, increasing, concave, `C¹` (Zhu) | hypotheses (correction 13) |
| (17.8.6) | `J₁ = u₁(c(Y, e), h(Y, e))` | `eq_17_8_6`, `lab_envelope` |
| (17.8.7)–(17.8.9) | Intertemporal problem, Bellman equation | hypotheses of `eq_17_8_10`, `eq_17_8_12` |
| (17.8.10) | `V₁ = RJ₁(Y(A, e), e)` | `eq_17_8_10` |
| p. 776 | Properties of `V`, `A(A, e)`, `Y(A, e)` (Zhu) | hypotheses (correction 13) |
| (17.8.11) | `V₁(A, h) = RJ₁(A, e) = Ru₁` | corrected: `eq_17_8_11`; printed false: `lab_eq_17_8_11_printed`, `lab_eq_17_8_11_counterexample` (correction 3) |
| (17.8.12) | Euler inequality for assets | `eq_17_8_12` |
| p. 776 | `V₁`, `u₁` nonnegative supermartingale, converges | `lab_supermartingale_step`; convergence: `theorem_17_A` |
| p. 776 | Case 1: `c_t, A_t → ∞` | `lab_case_1`, `lab_case_1_instance` |
| p. 776 | Case 2: `h_t → 1`, `A_t → Ā`, `c_t → rĀ` | `lab_case_2` |
| p. 777 | A4 ⇒ `u₂/u₁` increasing in `c`, decreasing in `h` | `lab_mrs_increasing_c`, `lab_mrs_decreasing_h` |
| p. 777 | A4 ⇒ normal goods, `c(Y, e)`, `h(Y, e)` increasing | not formalised (Zhu's comparative statics) |
| p. 777 | A4′ ⇒ A4 | `lab_A4'_implies_A4` |
| Zhu's Proposition | `h(A, e) = 1` for large `A` | not formalised (quoted without proof); typo `c(A, Y)`, `h(A, Y)` (correction 4) |
| fn 11 | GHH preferences: MRS depends only on `h` | `lab_ghh_mrs` |

## 17.9 Concluding remarks (pp. 777–778)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 777 | Stationary equilibria need `r < β⁻¹ − 1` | reused: `Miao.IncompleteMarkets.ay_beta_R_lt_one` (Ch 18 material) |
| pp. 777–778 | Overaccumulation; Chapters 21–22 | not formalised (narrative) |

## Appendix A (p. 779)

| Source | Claim | Lean |
| --- | --- | --- |
| (i)–(iii) | Martingale, sub-, supermartingale | Mathlib `Martingale`, `Submartingale`, `Supermartingale`; `app_martingale_is_super` |
| Theorem | Supermartingale convergence | `theorem_17_A` (with `app_eLpNorm_le`) |

## Exercises (pp. 779–783)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 17.1(a) | `λ < 1`, no borrowing: constant `(1 − β)/(1 − βλ)`, `b_t ≤ 0` | `exercise_17_1_a` (`ex17_1_sav_a`) |
| Ex 17.1(b) | `λ > 1`, no borrowing: `c_t = λ^t`, `b_t = 0` | `exercise_17_1_b` |
| Ex 17.1(c) | Natural limits `λ^t/(1 − βλ)` | `exercise_17_1_c` |
| Ex 17.1(d)–(e) | Natural limits: constant `(1 − β)/(1 − βλ)`, debt `(λ^t − 1)/(1 − βλ)` | `exercise_17_1_de`, `exercise_17_1_de_optimal` |
| Ex 17.2(a) | Draw the tree | not formalised (drawing) |
| Ex 17.2(b) | `y₀ = 2`: saving the positive root of the quadratic | `exercise_17_2_b`, `exercise_17_2_tail`, `ex17_2_F`, `ex17_2_F_le`, `ex17_2_log_tangent` |
| Ex 17.2(c) | `y₀ = 1`: constraint binds | `exercise_17_2_c` |
| Ex 17.2(d) | Asymptotic distribution of `u'(c_t)` | `exercise_17_2_d` |
| Ex 17.2(e) | Conformity with Chamberlain–Wilson | `exercise_17_2_e` (the annuity value is known; discussion not formalised) |
| Ex 17.3(a) | Natural limit `(1 + r)⁻¹ b_{t+1} ≤ y₁/r` | `exercise_17_3_a` |
| Ex 17.3(b) | Asset form | `exercise_17_3_b` |
| Ex 17.3(c) | Divergence under natural limits | `exercise_17_3_c` (limits strictly tighter than natural; correction 14) |
| Ex 17.3(d) | Comparison of natural and ad hoc limits | not formalised (open-ended) |
| Ex 17.4 (2)–(3) | Aggregate endowment constant | `exercise_17_4_endowment` |
| Ex 17.4(a) | Define a competitive equilibrium | not formalised (definition; content in `exercise_17_4_c`) |
| Ex 17.4(b) | Equal-weight Pareto allocation | `exercise_17_4_b` |
| Ex 17.4(c) | Competitive equilibrium at constant consumption | `exercise_17_4_c` |
| Ex 17.4(d) | No-trade guess verified, `R_t = β⁻¹`, `b = 0` | `exercise_17_4_d`, `exercise_17_4_d_increment` |
| Ex 17.5(a) | `b_{t+1} = 0`, `c_t = y_t` | `exercise_17_5_a`, `exercise_17_5_a_euler` |
| Ex 17.5(b) | Permanent income discussion | not formalised (discussion) |
| Ex 17.5(c) | No precautionary saving | `exercise_17_5_a_euler` (`b ≡ 0`) |
