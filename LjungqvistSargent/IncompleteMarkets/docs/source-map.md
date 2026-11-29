# Source map: Ljungqvist and Sargent, Chapter 18

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 18, Incomplete Markets Models, printed pp. 785–836, with seven exercises. Lean names
are relative to `LS.IncompleteMarkets`. Departures from the book are in
[corrections](corrections.md).

Reused from dependencies:
- **Miao `IncompleteMarkets`** (`Miao.IncompleteMarkets`): the Huggett economy `BWEconomy`, its
  Bellman equation, stationary distributions and `EaSet`; `proposition_17_2_1(_policy)`,
  `definition_17_2_1`, `BWHuggettEqm`, `bw_natural_limit`; fiat money `bw_fiat_*`; seigniorage
  `bw_seign_*`; interest on currency `BWBewleyEqm`, `proposition_17_2_2`, `bw_backSolve`,
  `bw_backsolving`, `bw_bewley_real_balances_le`, `proposition_17_2_3_rates`, `bw_implicit_*`;
  `proposition_17_2_3_lt` (`β(1 + r) < 1`); Cobb–Douglas firm `ay_cdF`, `ay_cdFK`, `ay_cdFL`,
  `ay_Kd`, `ay_Kd_foc`, `ay_overaccumulation`; Krusell–Smith `BWRecEqm`, `bw_recEqm_example`,
  `bw_moments_first`, `bw_ks_fixed_point_of_exact`; the cycle economy `bw_cycle_*`.
- **LS `SelfInsurance`**: `iid_divergence`, `iidPath` (a.s. divergence at `β(1 + r) = 1`).
- **LS `Overview`** (transitive): `overview_marginal_utility_converges`.
- **Mathlib:** `ContractingWith`, `supermartingale_nat`, `condExp_smul`,
  `StrictConvexOn.map_sum_lt`, `strictConvexOn_of_deriv2_pos`, `ProbabilityTheory.cdf`,
  `ofReal_cdf`, `finProdFinEquiv`, `intermediate_value_Icc`.
- **Declared, not needed:** `Applications`, `HMStationaryDistributions`.

## 18.1–18.2 Introduction; a savings problem (pp. 785–794)

| Source | Claim | Lean |
| --- | --- | --- |
| §18.1 | Introduction | not formalised (narrative) |
| (18.2.1)–(18.2.2) | Grid savings problem | `SGProblem`, `SGProblem.feas`, `SGProblem.ret` |
| (18.2.3) | Bellman equation, unique solution, value iteration | `sgBellman`, `sg_bellman_apply`, `eq_18_2_3`; `fb_exists_unique`, `fb_value_iteration` |
| p. 788 | Policy `a′ = g(a, s)` attains the maximum | `sg_policy_exists`, `fb_attained` |
| (18.2.4) | Law of motion of `λ_t` | `sgLawStep`, `eq_18_2_4` |
| p. 789 | Stacked chain `I(a′, a, s)P(s, s′)` is stochastic | `sgChain`, `sg_chain_nonneg`, `sg_chain_rowsum` |
| p. 788 | Stationary `λ` = left unit eigenvector | `sg_stationary_iff` |
| p. 789 | Stacking `j = (i − 1)m + h`; unstacking `π∞` | `sg_index`, `sgStacked`, `sg_stacked_stationary_iff` |
| p. 789 | Ergodic interpretation of `π∞` | not formalised (assumed asymptotic stationarity, narrative) |
| p. 790 | `E(a)(r) = ∑ λ(a, s)g(a, s)` | `sgMeanAssets` |
| p. 790 | Two interpretations of `E(a)(r)` | not formalised (narrative) |
| p. 790–791 | Huggett's definition (a)–(c) | `SGHuggettEqm`, `sg_huggett_example`; measure form `eq_18_10_1` |
| §18.2.4 | Huggett's iteration on `r` | not formalised (algorithm; Miao's `AYComputation` covers bisection) |
| p. 792 | `a ≡ k`, `r ≡ r̃ − δ` | `sg_aiyagari_budget` |
| (18.2.5) | Cobb–Douglas prices are marginal products | `eq_18_2_5` |
| p. 793 | Aiyagari's definition (a)–(d) | `SGAiyagariEqm`, `sg_aiyagari_example` |
| §18.2.6 | Relaxation `K_{j+1} = ξK_j + (1 − ξ)K_j*`; footnote 5 | `sgRelax`, `sg_relax_fixed_iff`, `sg_relax_lipschitz` |
| footnotes 1–3 | Inada, deterministic policy, Matlab | narrative |

## 18.3–18.4 Unification; nonstochastic problem with `β(1 + r) < 1` (pp. 794–796)

| Source | Claim | Lean |
| --- | --- | --- |
| (18.3.1a)–(18.3.1c) | Problem on `[−φ, ∞)`; `β = 1/(1 + ρ)` | `ds_rate_iff`; Miao's `BWEconomy.Bellman` |
| (18.4.1)–(18.4.2) | Lagrangian, first-order conditions | inputs of `eq_18_4_3`, `ds_steady_state_lt` |
| (18.4.3) | `u′(c_{t+1}) > u′(c_t)`, `c_{t+1} < c_t` off the constraint | `eq_18_4_3` |
| p. 795 | Decreasing, bounded-below consumption converges | `ds_cons_converges` |
| (18.4.4) | `c̄ = ws − rφ` | `eq_18_4_4` |
| (18.4.5) | Present-value budget | `ds_budget_finite`, `eq_18_4_5` |
| (18.4.6) | `φ ≤ ws/r` (natural debt limit) | `eq_18_4_6`, `ds_natural_iff` |
| p. 796 | Steady state `ā = −φ` when `r < ρ` | `ds_steady_state_lt` |
| p. 796 | `β(1 + r) = 1`: `c = ws + ra₀`, `a_t = a₀` | `ds_rollover`, `ds_rollover_stationary` |

## 18.5 Borrowing limits (pp. 797–800)

| Source | Claim | Lean |
| --- | --- | --- |
| (18.5.1) | `a_t ≥ −(1 + r)^{−1}∑ ws_{t+j}(1 + r)^{−j}` | `bl_budget_finite`, `eq_18_5_1` |
| (18.5.2) | Natural limit `−s̄₁w/r` | `bl_pv_const`, `eq_18_5_2`, `bl_natural_iff` |
| (18.5.3)–(18.5.4) | `φ = min(b, s̄₁w/r)` | `eq_18_5_4`, `bl_bellman_natural` |
| p. 797 | Expected-value formulation incompatible with risk-free debt | not formalised (narrative) |
| p. 798 | `z_t = ws_t + (1 + r)â_t − rφ` | `bl_cash_on_hand` |
| (18.5.5a)–(18.5.5b) | Budget in `(z, â)` | `eq_18_5_5` |
| (18.5.6) | Bellman equation; `s` drops out when i.i.d. | `blObjective`, `eq_18_5_6`, `bl_iid_value` |
| (18.5.7) | Policy `â′ = A(z, s)` | `bl_iid_value` (maximisers) |
| p. 799 | `M_{t+1} − M_t` | `sm_increment` |
| (18.5.8)–(18.5.9) | Euler inequality ⇒ supermartingale | `eq_18_5_9` |
| p. 799 | `M_t` converges a.s. | `sm_converges` |
| p. 799, case 1 | `u′(c_t) → 0`, `c_t → ∞` a.s. | `sm_tendsto_zero_of_scaled`, `sm_cons_tendsto_top`, `sm_case1` |
| p. 799, case 2 | Nonstochastic: `u′(c) → ∞` | `sm_case2_example` |
| p. 799, case 3 | Chamberlain–Wilson borderline case | i.i.d.: `sm_case3_divergence`; general endowments beyond the text, deferred |
| p. 800 | Aiyagari's `z_max` contradiction | `sm_zmax_contradiction` |

## 18.6–18.7 `Ea(r)`; computed examples (pp. 800–805)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 800 | `Eâ(r) = Ea(r) + φ` | `ea_hat_mean` |
| p. 800 | `Ea(r) → ∞` as `r ↑ ρ` | hypothesis of `proposition_2_highest` (as in Miao) |
| footnote 8 | `Ea(r)` need not be monotone | narrative |
| Prop 1 | `Ea(0; φ) = Ea(0; 0) − φ`; rule independent of `φ` | `proposition_1`, `proposition_1_policy`, `proposition_1_mem` |
| Figs 18.6.1–18.6.3 | Curves | not formalised (figures); Fig 18.6.3's `r = 0` gap = `proposition_1_mem` |
| §18.7 | Tauchen, CRRA examples, Figs 18.7.1–18.7.2 | not formalised (numerical) |
| footnote 9 | Matlab programs | not formalised |

## 18.8–18.11 Bewley models, capital, credit, fiat money, seigniorage (pp. 806–813)

| Source | Claim | Lean |
| --- | --- | --- |
| (18.8.1) | `F_K − δ = ρ` gives `K₀` | `eq_18_8_1` |
| (18.9.1) | `Ea(r) = K(r)`; `K₁ > K₀` | `eq_18_9_1` |
| footnote 10 | Wage-adjusted curve | narrative |
| (18.10.1) | Huggett equilibrium `0 ∈ Ea(r; φ)` | `eq_18_10_1` |
| Prop 2 | `r < ρ` | `proposition_2_lt`, `proposition_2_rho` |
| Prop 2 | Natural limit gives the highest rate | `proposition_2_highest` (conditional on the deferred monotonicity of `Ea(r; φ)` in `φ`), `ea_highest_example` |
| §18.10.2 | Proximity of `r` to `ρ` (Huggett's calibration) | not formalised (numerical) |
| footnote 12 | `s̄₁ = 0` ⇒ natural limit `0` | `ea_natural_zero` |
| §18.10.3 | Inside money / free banking | not formalised (narrative) |
| (18.10.2) | `Ea(0) = M/p` | `eq_18_10_2` |
| p. 811 | Equilibria indexed by `φ ∈ (0, m̄)`; none for `φ > m̄` | `ea_fiat_family`, `ea_fiat_none` |
| (18.11.1) | Government budget | `eq_18_11_1` |
| (18.11.2) | `ā = G/(−r)`, `r < 0` | `eq_18_11_2` |
| p. 812 | Hyperbola increasing in `r` | `ea_seign_hyperbola_mono` |
| p. 812 | `p₀` from `ā = M₀/p₀ + G` | `ea_seign_initial_price` |
| p. 812 | Laffer curve: "typically" two equilibria | not formalised (imprecise) |
| p. 813 | Highest-return selection: `G` up lowers `r` | `ea_seign_selection` |
| p. 813 | Raising `φ` lowers `r` | not formalised (needs the deferred monotonicity) |

## 18.12 Exchange rate indeterminacy (pp. 813–814)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 813 | Equal returns ⇒ `e_t = e_{t−1}` | `xr_equal_returns` |
| (18.12.1)–(18.12.2) | Summed: `ā₁ + ā₂ = (G₁ + G₂)/(−r)` | `eq_18_12_1` |
| (18.12.3) | Time-0 budgets | `eq_18_12_3`, `xr_summed` |
| p. 814 | "a solution for any `e`" | false as derived: `xr_determinate`, `xr_book_claim_false`; summed equation only `xr_summed_indeterminate`; corrected `xr_indeterminate`, `xr_indeterminate_zero_deficit` (correction 1) |

## 18.13 Interest on currency (pp. 815–819)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 816 | `τ = r̃M/p` | `ic_tau` |
| p. 816 | Budget and the mapping to (18.3.1) | `ic_budget`, `ic_mapping` |
| p. 816 | `E m′/p = M/p` iff `Ea(r) = 0` | `ic_clearing` |
| Prop 3 | Same allocation and rate as Huggett with `φ = M/p` | `proposition_3` |
| p. 817 | Back-solving steps 1–3 | `ic_backsolving` |
| §18.13.2 | `τ = rM/p ≤ ws₁`, `M/p ≤ ws₁/r` | `ic_tax_le`, `ic_real_balances_le` |
| p. 817 | Supportable rates = Huggett rates with `0 < φ` | `ic_rates` |
| Prop 4 | Highest supportable rate = natural-limit rate | `proposition_4` (conditional on the deferred monotonicity) |
| p. 818 | Friedman's rule cannot be implemented | `ic_friedman` |
| §18.13.3 | Levine–Zame limit `ρ ↓ 0` | not formalised (narrative, heuristic) |
| p. 819 | `M_{t+1} = M_t(1 + g)`; `1 + r = (1 + g)^{−1}` | `ic_implicit_money`, `ic_implicit_rate` |
| p. 819 | `τ = (M_t/p_{t−1})r` | `ic_implicit_tax` |
| (18.13.1) | Budget with implicit interest | `eq_18_13_1` |
| p. 819 | Deflation retires money | `ic_implicit_deflation` |

## 18.14 Precautionary savings (pp. 820–822)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 820–821 | Two-period `a₁ˢ > a₁ⁿ` under `u‴ > 0` | `ps_strictConvex_of_third`, `ps_two_period` |
| footnote 17 | `c = MPC_T Ω` | `ps_footnote_17` |
| p. 821 | HARA `k`: quadratic `0`, CARA `1`, CRRA `(γ + 1)/γ > 1` | `ps_hara_quadratic`, `ps_cara_derivs`, `ps_hara_cara`, `ps_crra_derivs`, `ps_hara_crra` |
| p. 821–822 | Carroll–Kimball concavity, Sibley | not formalised (cited theorems) |
| footnote 18 | Quadratic: no precautionary saving | `ps_quadratic_no_precaution` |
| footnotes 16, 19 | Wang; asymptotic linearity | not formalised (cited, heuristic) |

## 18.15–18.16 Krusell–Smith; concluding remarks (pp. 822–827)

| Source | Claim | Lean |
| --- | --- | --- |
| (18.15.1)–(18.15.2) | Aiyagari's Bellman equation, budget | `eq_18_15_2` |
| (18.15.3a)–(18.15.3b) | Prices are marginal products | `eq_18_15_3`, `ks_product_exhaustion` |
| (18.15.4)–(18.15.5) | `K`, `N` as means | Miao's `bw_aggK`, `bw_aggL`; `ks_labour_constant` |
| (18.15.6)–(18.15.7d) | Bellman with `(λ, z)`; prices with `z` | Miao's `BWAggEconomy.Bellman`; `eq_18_15_7` |
| (18.15.8)–(18.15.9), footnote 21 | `K_t`, `N_t`; `N` constant | `ks_labour_constant` |
| Definition p. 825 | Recursive competitive equilibrium | Miao's `BWRecEqm`, `ks_rce_example` |
| pp. 825–826 | Moments; least-squares fixed point | `ks_first_moment`, `ks_consistent_of_exact` |
| pp. 826 | Approximate aggregation; wealth distributions | not formalised (numerical) |
| footnotes 20, 22–24 | DGMM sunspots; learning | not formalised (cited) |
| §18.16 | Concluding remarks | not formalised (narrative) |

## Exercises (pp. 827–835)

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 18.1 | Coupled Bellman equations; existence, uniqueness | `Ex181`, `ex181Bellman`, `ex181_prod_rowsum`, `exercise_18_1_a` |
| Ex 18.1 | Algorithm (value iteration) | `exercise_18_1_b` |
| Ex 18.2(a) | Bellman equation with mobility costs | `Ex182`, `ex182Bellman`, `exercise_18_2_a`, `exercise_18_2_a_good` |
| Ex 18.2(b)–(d) | Matlab decision rules, chain, invariant distribution | not formalised (computational) |
| Ex 18.3(a) | Bellman equation, reservation wage | `exercise_18_3_a_ve`, `exercise_18_3_a`, `ex183Vu` |
| Ex 18.3(b) | Difference equation; stationary condition | `ex183Next`, `exercise_18_3_b`, `exercise_18_3_b_unit` |
| Ex 18.3(c) | Stationary equilibrium | `Ex183Eqm`, `exercise_18_3_c` |
| Ex 18.3(d) | Describe a computation | not formalised (algorithm description) |
| Ex 18.4 | Bellman equation (corrected), equilibrium, `ν` | `Ex184`, `ex184Bellman`, `exercise_18_4_bellman`, `exercise_18_4_printed`, `exercise_18_4_budget`, `Ex184Eqm`, `ex184OnePoint`, `ex184_onePoint_feas`, `exercise_18_4_example` |
| Ex 18.5(a) | Four Bellman equations | `Ex185`, `ex185_trans_sum`, `ex185_trans_nonneg`, `ex185Bellman`, `exercise_18_5_a` |
| Ex 18.5(b) | Stationary equilibrium | `ex185Chain`, `Ex185Eqm`, `ex185OnePoint`, `ex185_onePoint_feas`, `exercise_18_5_b` |
| Ex 18.5(c) | Upgrade probability | `exercise_18_5_c` |
| Ex 18.5(d) | Discussion | not formalised (discussion) |
| Ex 18.6(a) | Huggett equilibrium | Miao's `BWHuggettEqm`, `exercise_18_6_a` |
| Ex 18.6(b) | `Λ` and `F` | `exercise_18_6_b` |
| Ex 18.6(c) | Graph | not formalised (figure) |
| Ex 18.6(d) | Government budget at time 0 | not formalised (set-up; the aggregate-transfer identity needs the quantile change of variables) |
| Ex 18.6(e) | Bewley equilibrium with fiat money | `exercise_18_6_e` |
| Ex 18.6(f) | Inverse probability integral transform; transfers | `exQuantile`, `exercise_18_6_galois`, `ex186_quantile_mono`, `exercise_18_6_f_quantile`, `exercise_18_6_f`, `exercise_18_6_f_printed_false`, `exercise_18_6_f_corrected` |
| Ex 18.6(g) | Welfare sorting | not formalised (computational) |
| Ex 18.7(a) | `A_{t+1} = (M_{t+1} − M₀)/p` | `exercise_18_7_a` |
| Ex 18.7(b) | Clearing at the same `p` | `exercise_18_7_b` |
| Ex 18.7(c) | `p = M₀/Ea(0)`; real bills | `exercise_18_7_c` |
| Ex 18.7(d) | Remark | not formalised (narrative) |

## Tools

| Module | Lean |
| --- | --- |
| `Basics` | `fbBellman`, `fb_sup'_le_add`, `fb_weighted_le`, `fb_dist_le`, `fb_contracting`, `fb_exists_unique`, `fb_value_iteration`, `fb_attained`, `fb_grid_kern_sum`, `fb_grid_kern_mass`, `fb_grid_kern_nonneg` |
| `SavingsGrid` | `sg_mem_feas`, `sgStochastic`, `sg_kern_sum`, `sgProb`, `sgOnePoint`, `sg_onePoint_stochastic`, `sg_onePoint_feas`, `sg_onePoint_solution` |

## Beyond the text, deferred

- Monotonicity of `Ea(r; φ)` in `φ` (Propositions 2 and 4, "highest rate"; §18.11 "raising `φ`
  lowers `r`").
- Chamberlain–Wilson's divergence for general (serially correlated) endowments.
