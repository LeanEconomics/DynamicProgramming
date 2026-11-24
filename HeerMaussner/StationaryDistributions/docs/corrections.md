# Corrections and departures: Heer and Maußner Chapter 8

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer,
2024), Chapter 8, Computation of Stationary Distributions, pp. 413–484. Lean names are relative to
`HM.StationaryDistributions`. Every book item is located in the [source map](source-map.md).

## Corrections

1. **p. 445, the stationary interest rate.** The book says "Huggett and Ospina (2001) show that
   the stationary interest rate is always *larger* in any equilibrium with idiosyncratic shocks";
   the result, and the book's own statement on p. 463, is that it is strictly *smaller* than the
   time-preference rate. Proved for stationary distributions with finite support and a Markov
   income chain with positive transition probabilities: `stationary_beta_R_le_one`,
   `stationary_beta_R_lt_one` (hypotheses satisfiable: `stationary_beta_R_instance`); for
   Example 8.4.1 `example_8_4_1_beta_R_lt_one`, for Huggett's economy
   `huggett_rate_lt_time_preference`.

2. **p. 445, the reported equilibrium of Example 8.4.1.** With `β = 0.995`, `τ = 1.724%`,
   `r = 0.513%` the book reports `β = 0.99500 ≈ 0.99499 = 1/(1 + r(1 − τ))`, "the deviation is due
   to numerical round-off errors". In fact `β(1 + (1 − τ)r) = 1.000016 > 1`
   (`example_8_4_1_printed_rate`), which no stationary equilibrium can satisfy
   (`example_8_4_1_beta_R_lt_one`): the computed value is an artefact of the truncated grid, not
   round-off around an equality.

3. **p. 418, steady-state consumption.** Printed `C = Y − δK = 0.4134`; the printed inputs give
   `0.5844 − 0.08·1.913 = 0.43136` (`gp_steady_C_value`), and only this value gives the printed
   `γ = 1.618` (with `0.4134`, `γ > 1.688`) (`gp_steady_gamma_value`).

4. **p. 418, steady-state capital.** Printed `K = (α/(r + δ))^{1/(1−α)} = 1.913`; the formula
   omits the factor `L`: `K = L(α/(r + δ))^{1/(1−α)}` (`gp_steady_capital`), and
   `(α/(r + δ))^{1/(1−α)} ∈ (6.37, 6.38)` while `0.3·(6.37, 6.38) ∋ 1.913`
   (`gp_steady_K_value`).

5. **p. 421, calibration target.** "The two poorest quintiles hold 1.35% of total wealth", but the
   calibration `µ¹ = 40%`, `k¹/K = 0.0135` gives them `0.4·0.0135 = 0.54%`; `1.35%` needs
   `k¹/K = 0.03375` (`gp_bottom_share_value`).

6. **p. 447, unemployment benefit.** "Our choice of `b = 1.299`": the calibrated value is
   `b = 1.199` (p. 436), one fourth of the representative-agent wage, which lies in
   `(1.199, 1.2)` (`calibration_b_value`).

7. **p. 451 and p. 455, run times (numerical slips, not formalised).** "Algorithm 8.4.2 takes 22%
   longer than Algorithm 8.4.3": Table 8.1 gives 1:27 against 1:17, i.e. `87/77 − 1 ≈ 13%`. The
   exponential-function run time is given as "3 hours 27 minutes" on p. 455 but 3:37 in
   Table 8.1. Timings are not formalised.

8. **p. 472, re-employment probability.** "Set `π(ε′ = ε₂|ε = 0) = 1 − π(ε′ = 0|ε = 0) = 0.35`":
   by (8.60), `π(0|0) = 0.35` and `π(ε₂|0) = 0.65` (`eq_8_60_reentry`).

9. **p. 472, diagonal of (8.54).** "The diagonal elements in (8.54) are in the range
   0.409–0.885": the maximum is `0.858`, as p. 468 states (`eq_8_54_diagonal`).

10. **p. 476, wage Gini.** "The resulting Gini coefficient of wages … amounts to 0.254": `0.254`
    is the Gini of the four productivities with equal weights; with the stated ergodic
    distribution it is `0.277` among the employed and `0.356` including the unemployed
    (`productivity_gini_values`).

11. **(8.60), p. 472, and p. 476, the productivity chain.** Row 5 of (8.60) sums to `1.0001`, not
    one (`eq_8_60_row_sums`). The unemployment share of every stationary distribution is
    `8/73 = 0.10959` (`eq_8_60_unemployment`), which rounds to `0.1096`, not the printed `0.1095`
    (the printed ergodic vector is stationary up to `10⁻⁴`: `eq_8_60_printed_ergodic`).

12. **Table 8.2, p. 463, prices.** For `r = 1.18%` the price `(1.0118)^{−1/6}` lies in
    `(0.9980, 0.9981)`, not the printed `0.9983`, which corresponds to an annual rate in
    `(1.02%, 1.03%)`; for `r = 3.08%` the price lies in `(0.99495, 0.995)` and rounds to `0.9950`,
    not `0.9949` (`table_8_2_prices`).

13. **Problem 8.7, seigniorage timing.** With the printed transfer `trₜ = (Mₜ − Mₜ₋₁)/Pₜ` and the
    budget `k_{t+1} + (1 + π_{t+1})m_{t+1} = …`, a steady state with money growth `θ` gives
    `c + δk = Y − θ²m/(1 + θ)`, so the goods market does not clear unless `θ = 0`
    (`problem_8_7_printed_timing`); with `trₜ = (Mₜ₊₁ − Mₜ)/Pₜ` it gives `c + δk = Y`
    (`problem_8_7_resource`), and superneutrality holds (`problem_8_7_superneutral`).

14. **§8.4.4, p. 455, initialisation of Algorithm 8.4.5.** "`ρ₁ = ρ₂ = 0` and
    `ρ₀ = 1/(a_max − a_min)`" is inconsistent with (8.45b)/(8.46a), whose integrals run from `−∞`:
    a nonzero constant is not integrable on `(−∞, a_max]` (`eq_8_46a_divergent`). It is the
    uniform density on `[a_min, a_max]` (`uniform_init_mass`).

15. **p. 439, the representative household.** "The household consists of `L` employed workers and
    `1 − L` employed workers": the second group is unemployed (text only).

16. **p. 426, the price `pₜ`.** With `pₜ = 1/Π_{j=0}^{t}(1 + r_j)`, `p₀ = 1/(1 + r₀)`
    (`gormanPrice_zero`), so `pₜ` is the price of period-`t` consumption in units of
    beginning-of-period-0 wealth, not "of the good at time 0". (8.19)–(8.26) are unaffected.

## Notes (not corrected)

- The mobility matrices (8.54)–(8.55) are survey estimates: (8.55)'s first row sums to `1.02` and
  (8.54)'s first column to `1.248`, while a quintile-to-quintile matrix of a fixed population is
  doubly stochastic (`eq_8_54_8_55_sums`).
- p. 449: "as observed empirically, the distribution is skewed to the left" — empirical wealth
  distributions are right-skewed; the statement concerns Figure 8.7 and is not formalised.
- p. 443, footnote 26: "Huggett (1993) establishes that `a′` is strictly non-decreasing in `a`" —
  the formalisation uses nondecreasing policies and the generalised inverse.

## Departures

1. **Distributions with finite support.** The stationarity conditions (8.38), (8.52), (8.72) are
   stated for finitely supported distributions in test-function form (`IsStationaryFin`), which
   is what the discretised algorithms of §8.4 compute; densities on `[a_min, ∞)` are not
   formalised. Under this hypothesis the interest-rate results (corrections 1–2) hold without the
   book's assumption that a borrowing constraint binds.
2. **Generalised inverse.** (8.38)/(8.42) assume `a′(ε, ·)` invertible (footnote 21); the
   formalisation uses nondecreasing policies on a grid and the generalised inverse
   `max{aᵢ : a′(ε, aᵢ) ≤ y}` (`invIdx`), with the book's boundary conventions.
3. **Gorman aggregation.** The intertemporal budget (8.19) and the optimality of the consumption
   rules assume summable present values and objectives, which the book leaves implicit. The CRRA
   case, which the book says "one can easily show", is proved (`gorman_crra_optimal`).
4. **Exponential family.** (8.45)–(8.46) are integrals; the book evaluates them by Gauss–Chebyshev
   quadrature. The injectivity of the moment map is proved on finitely many quadrature nodes with
   positive weights (`moments_determine_coefficients`).
5. **Comparative statics in the credit limit.** Table 8.2 and Problem 8.4 report numerically that
   the rate rises as the limit loosens; the formalisation proves this given excess asset demand
   strictly increasing in `r` and monotone in the limit (`huggett_rate_mono_limit`,
   `problem_8_4_rate_mono`); that monotonicity is not proved in the book and is not formalised.
6. **Monotone policies in §8.6.3.** The value function is proved increasing in wealth
   (`value_monotone_in_k`). The book's further facts that consumption increases and labour
   decreases in wealth need supermodularity arguments (Extensions/MonotonePolicies, not a
   dependency) and are not formalised.
7. **Problem 8.7.** The homogeneous steady state is stated with the resource constraint
   `c + δK = Y` (correction 13) and the steady-state money condition
   `u_m/u_c = (1 + θ)/β − 1` (`SidrauskiSteadyState`).
