# Source map: Ljungqvist and Sargent, Chapter 1

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 1, Overview, printed pp. 3–25 (pp. 26–28 are the Part II divider). The chapter has
no exercises. Lean names are relative to `LS.Overview`. Departures from the book are in
[corrections](corrections.md).

Reused from dependencies:
- **Miao `RationalExpectations`** (`Miao.RationalExpectations`): `CondExpSystem` (abstract
  conditional expectations `E_t`; Mathlib's `L¹` conditional expectations are an instance,
  `condExpSystemL1_real`), `CondExpSystem.idem`, `tower_le_apply`, `norm_apply_le`.
- **Miao `CompleteMarkets`** (`Miao.CompleteMarkets`): `bp_E`, `bp_Cov`, `bp_Var`, `bp_sd`,
  `bp_E_mul_left`, `bp_cov_ge_neg_sd` (`Cov ≥ −σσ`), `bp_ccapm_euler` (the Euler equation from a
  one-asset perturbation).
- **Mathlib:** `condExp`, `condExp_mul_of_stronglyMeasurable_left` (pull-out),
  `Supermartingale`, `supermartingale_nat`, `martingale_nat`,
  `Submartingale.exists_ae_tendsto_of_bdd` (martingale convergence), `Fin.consEquiv`.

## 1.1–1.2 Warning; a common ancestor (p. 3)

| Source | Claim | Lean |
| --- | --- | --- |
| §1.1–1.2 | Narrative | not formalised (narrative) |

## 1.3 The savings problem (pp. 4–16)

| Source | Claim | Lean |
| --- | --- | --- |
| (1.3.1)–(1.3.2) | Objective and budget constraints | setting of `SavingsProblem`, `overview_budget_telescope` |
| (1.3.3) | Euler inequality, ratio form ⇔ multiplied form | `eq_1_3_3_le_iff` (correction 5) |
| (1.3.3) | Equality case (`A_{t+1} > A`) | `eq_1_3_3_eq_iff` |
| (1.3.3) | As the first-order condition of the full problem with its complementary slackness | not formalised here (Ch 17) |
| §1.3.1 | `u(c) = −(c − γ)²` has `u'(c) = −2(c − γ)` | `overview_quadratic_deriv` |
| (1.3.4) | `E_t c_{t+1} = c_t` | `eq_1_3_4` |
| (1.3.4) | Consumption is a martingale | `eq_1_3_4_martingale` |
| (1.3.4) ⇒ | `E_t c_{t+j} = c_t` | `overview_condExp_future` |
| (1.3.2) iterated | `∑ β^j c_{t+j} = ∑ β^j y_{t+j} + A_t − β^N A_{t+N}` | `overview_budget_telescope` |
| fn 2 | Boundary condition gives `β^N A_{t+N} → 0` | `overview_boundary_tendsto` |
| (1.3.5) | Human wealth converges | `overview_human_wealth_tendsto` |
| (1.3.5) | `c_t = (r/(1+r))(∑_j β^j E_t y_{t+j} + A_t)` | `eq_1_3_5` (correction 6) |
| (1.3.5) | Book's form with `E_t ∑_j` | `eq_1_3_5_book` |
| (1.3.5) | Hypotheses satisfiable | `overview_idSystem`, `overview_eq_1_3_5_instance` |
| p. 5 feature (1) | Consumption smoothed on average | content of `eq_1_3_5` |
| p. 5 feature (2) | Ricardian equivalence | `overview_ricardian` |
| p. 5 feature (3) | Certainty equivalence | `overview_certainty_equivalence` |
| p. 5 feature (4) | Equal MPCs out of financial and human wealth | content of `eq_1_3_5` (common factor `r/(1+r)`) |
| §1.3.2, p. 6 | `βR = 1`, Euler ⇒ marginal utility a (nonnegative) supermartingale | `overview_supermartingale` |
| fn 3 | `V'(A_t + y_t)` a supermartingale | `overview_fn3_supermartingale` |
| fn 3 / p. 6 | Supermartingale convergence of marginal utility | `overview_marginal_utility_converges` |
| fn 3 | "That in turn implies that A almost surely diverges" | corrected: `overview_fn3_counterexample` (correction 1) |
| p. 6 | `c_t, A_t → +∞` a.s. when income is genuinely random | not formalised here (Ch 17 in scope; Chamberlain–Wilson Prop 2 for general endowments beyond the text, deferred) |
| p. 6 | Income randomness expiring ⇒ convergence | not formalised (narrative preview of Ch 17) |
| fn 3 | `V'(A + y) = u'(c)` (Benveniste–Scheinkman) | hypothesis of `overview_fn3_supermartingale` (Ch 3, Ch 17) |
| (1.3.6) | Arrow-security first-order condition | `eq_1_3_6` |
| p. 7, fn 5 | Summing (1.3.6) gives (1.3.3) at equality, `R = 1/∑ Q` | `eq_1_3_6_sum` |
| fn 4 | Saving would not be used even if available | not formalised (preview of Ch 8) |
| (1.3.7) | No aggregate risk ⇒ `Q = βπ` ("it can be shown") | `eq_1_3_7`, `eq_1_3_7_instance` (correction 7) |
| fn 6 | `∑ Q = β`, `R = β⁻¹` | `overview_fn6` |
| p. 8 | `c^i_{t+1}(s_{t+1}) = c^i_t(s_t)`: idiosyncratic risk insured | `eq_1_3_7`, `eq_1_3_7_constant` |
| p. 8 | Distribution of wealth replicates itself | content of `eq_1_3_7_constant` |
| §1.3.4, fn 8 | Bewley models; question in fn 8 | not formalised (narrative, Ch 18) |
| Fig 1.3.1 | `E a(R)` curve | not formalised (figure; shape is Ch 18; monotonicity in the debt limit beyond the text, deferred); caption error, correction 3 |
| §1.3.5 | History dependence in consumption models | narrative; see §1.4 rows |
| p. 11 | `F_K(K, N) = f'(K/N)` under constant returns | `overview_crs_marginal_product` |
| (1.3.8) ⇒ (1.3.9) | `ρ + δ = f'(k)` at a steady state | `eq_1_3_9` (with `ℓ` constant), `eq_1_3_9_counterexample` (correction 2), `overview_sqrt_utility_deriv` |
| (1.3.10) ⇒ (1.3.11) | `ρ + δ = (1 − τ_k) f'(k)` | `eq_1_3_11` |
| p. 12 | Taxing capital lowers steady-state `k` | `overview_tax_lowers_capital` |
| (1.3.13) | Ramsey pseudo-utility `W` | `overview_ramseyW`, `overview_ramseyW_zero` |
| fn 9 | `Φ > 0` ⇒ planner's objective disagrees with households | not formalised (narrative, Ch 16) |
| (1.3.12) | Planner's Euler equation | hypothesis of `overview_chamley_judd` |
| p. 13 | Limits of Euler equations | `overview_euler_limit` |
| p. 13 | Chamley–Judd: (1.3.9) and (1.3.11) in the limit, `τ_k = 0` | `overview_chamley_judd` (correction 8) |
| (1.3.14) | Lucas tree Euler equation ⇔ functional equation for `p(X)` | `eq_1_3_14` |
| p. 13 | Existence of the pricing function `p(X)` | not formalised here (Ch 13) |
| (1.3.15)–(1.3.17) | SDF form of the Euler equations | `eq_1_3_17` |
| (1.3.18) | `q_t = E_t m o` | `eq_1_3_18` |
| p. 15 | `E_t m` is the risk-free price | `overview_riskfree_price` |
| (1.3.19) | `q/E m ≥ E o − (σ(m)/E m) σ(o)` | `eq_1_3_19`; attained: `eq_1_3_19_tight` (correction 9) |
| p. 15 | `E_t m_{t+1,1}` | typo, correction 4 |
| pp. 14–15 | Hansen–Singleton, market price of risk estimates, affine term structure | not formalised (empirical, narrative) |
| (1.3.20) | Household-`i` Euler inequality | instance of `eq_1_3_3_le_iff` per household; subsets on the corner: narrative (Ch 22) |
| p. 16 | Zhang, Alvarez–Jermann | not formalised (preview; decentralisation beyond the text, deferred) |

## 1.4 Recursive methods (pp. 16–25)

| Source | Claim | Lean |
| --- | --- | --- |
| (1.4.1a)–(1.4.1b) | Decision rules | `overview_assetPath` |
| p. 17 | `A_{t+1}` is a function of `A_0` and the history | `overview_assets_encode_history` |
| (1.4.2)–(1.4.3) | Bellman equation and policies | not formalised here (Ch 3–4; Appendix A) |
| (1.4.4) | Ex ante value `∑_s V(A_0, s) π_0(s)` | definition only; the same averaging is `eq_1_4_6` |
| §1.4.1–1.4.3 | Lucas critique, Kydland–Prescott, costate approach | not formalised (narrative, Ch 19) |
| p. 21 | History probabilities `π_t(s^t)` | `overview_histDens`, `overview_histDens_nonneg`, `overview_histDens_sum` |
| (1.4.5) | Value of an allocation rule | `overview_periodValue`, `overview_value`, `overview_periodValue_bound`, `overview_value_hasSum` |
| p. 21 | Continuation history and rule `c|s_0` | `overview_contPlan`, `overview_histDens_cons`, `overview_sum_hist_succ`, `overview_sum_hist_zero` |
| (1.4.6) | `v(c) = ∑_{s_0}[u(c_0(s_0)) + β v(c|s_0)] π_0(s_0)` | `eq_1_4_6`, `eq_1_4_6_hasSum`, `overview_periodValue_zero`, `overview_periodValue_succ` (correction 10) |
| (1.4.7) | i.i.d. case | `eq_1_4_7` |
| (1.4.8)–(1.4.9) | Optimal value; `v` as state; monotonicity of `v` in `A` | not formalised (constraints unspecified; Ch 8, 17, 21) |
| (1.4.10) | Planner's problem `P(v)` | objective `overview_plannerObjective`; the problem is Ch 21–22 |
| p. 24 | `v_aut`, the value of consuming the endowment | `overview_autarkyPlan`, `overview_contPlan_autarky`, `overview_autarky_value` |
| (1.4.11) | Participation constraints | `overview_participation` |
| (1.4.12) | Truth-telling constraints | `overview_truthTelling` |
| (1.4.7), (1.4.11), (1.4.12) | Autarky satisfies them | `overview_promiseKeeping`, `overview_autarky_contract` |
| p. 24 | Planner elicits truth by varying continuation values | `overview_truthTelling_constant_w` |
| p. 25 | Immiseration; Cole–Kocherlakota | not formalised (preview of Ch 21) |
| §1.4.6 | More applications | narrative |

## Exercises

Chapter 1 has no exercises.
