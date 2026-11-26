# Corrections and departures: Ljungqvist and Sargent, Chapter 2

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 2 (Time Series), pp. 29–104. Lean names are relative to `LS.TimeSeries`. Every book
item is located in the [source map](source-map.md).

## Printed errors

1. **p. 33, Theorems 2.2.1–2.2.2: a nonempty state space is needed.** With no states there is no
   distribution at all, while `Pⁿ ≫ 0` holds vacuously (`chain_no_distribution_of_isEmpty`). The
   theorems (`theorem_2_2_1`, `theorem_2_2_2`) assume `[Nonempty S]`.

2. **p. 36, Theorem 2.2.3: the limit `E[y∞ | x₀]` is undefined for periodic chains.** For the swap
   chain `P = [[0, 1], [1, 0]]` and `ȳ = (1, 0)`, `E[y_s | x₀ = e₁]` alternates and has no limit
   (`lln_swap_not_tendsto`), while the time average converges. The correct limit is the
   conditional expectation of `y₀` given the invariant σ-field (a Cesàro limit), which is what
   `theorem_2_2_3` proves.

3. **p. 39, Example 2 and the first Remark.** For `P = I` every vector is an invariant function
   (`erg_identity_all_invariant`), not only `[0 α₁]'` and `[α₂ 0]'` (those are the non-constant
   ones). The Remark says each basis stationary distribution is "associated with a distinct unit
   eigenvalue"; they share the (repeated) eigenvalue `1` (`chain_example1_two`).

4. **Footnote 12 (§2.5).** "`EX'X`" should be `EXX'` (`reg_fn12`).

5. **Footnote 24 (§2.10.2).** "`Σ₁ = t/R`" is the precision: `1/Σ_t = t/R`, i.e. `Σ_t = R/t`, as
   the footnote's own conclusion says (`jov_fn24`). The innovation variance `Σ_{t+1} + R` is taken
   "from equation (5.6.5)"; it is (2.7.14)/(2.8.1) of this chapter.

6. **p. 72, Figure 2.11.4.** For `(1 − .98L)y_t = (1 − .7L)w_t` the impulse response after the
   first lag declines as `.98ʲ`, not `.99ʲ`: `h_j = .28 · .98^{j−1}` (`spec_fig_2_11_4`).

7. **p. 72, Figure 2.11.3.** The spectrum `1/|1 − .8e^{−4iω}|²` of `(1 − .8L⁴)y_t = w_t` peaks at
   `ω = 0` as well as at `π/2` and `π` (all with value 25) (`spec_fig_2_11_3`, `spec_normSq_ar4`).

8. **p. 74, footnote 30: `u‴ < 0` should be `u‴ > 0`.** It is convexity of `u′` (`u‴ > 0`) that
   gives `E_t u′(c_{t+1}) ≥ u′(E_t c_{t+1})` and hence, with the Euler equation and `u″ < 0`,
   `E_t c_{t+1} ≥ c_t` (`pih_fn30`). With `u‴ < 0` the inequality reverses: `u′(c) = 10 − c²/2`,
   `c' ∈ {0, 2}` equally likely, gives `E u′(c') = 9 < 9.5 = u′(Ec')`
   (`pih_fn30_counterexample`). The footnote's "consumption stochastically diverges to +∞" does
   not follow from the submartingale property alone (Chapter 17); it is not formalised here.

9. **p. 81, (2.12.28).** The text cites "formula (5.5.12)"; the form used, `−(V²²)⁻¹V²¹`, is
   (5.5.11). The formula is represented by `pih_unique_jump` (see departure 7).

10. **Exercises 2.4 and 2.5, pp. 86–88: the displayed `A` has a unit eigenvalue.** Its last row is
    `(0, …, 0, 1)`, so `det(A − I) = 0` (`ex4_last_row_unit`, `exercise_2_4_unit_root`,
    `exercise_2_5_unit_root`), contradicting "all of its eigenvalues in modulus bounded below
    unity". The eigenvalue of the constant must be excluded (Condition A2); its eigenvector is
    the mean (Hint 2, `exercise_2_4_mean`). Case v of Exercise 2.4 (`ρ₁ + ρ₂ = 1.1`) is not
    stationary (`exercise_2_4_b_v`).

11. **Exercise 2.27(e), p. 101: the signs of the stochastic discount factors are swapped.** With
    `u′ = γ − c` and `c¹_{t+1} − c¹_t = (1 − β)(y¹_{t+1} − .75)`,
    `m¹_{t+1} = β − .25β(1 − β)/(γ − c¹_t)` if `s_{t+1} = 0` and `β + …` if `s_{t+1} = 1`, and the
    reverse for consumer 2 (`exercise_2_27_e`); the printed value is false for every `β ∈ (0, 1)`
    (`exercise_2_27_e_printed_false`). Part (f), `E_t m = β`, holds either way
    (`exercise_2_27_f`). Also "`Prob(s_1 = 0)`" should be `s_t`.

12. **Exercise 2.29(2), p. 103: `µ_t = RΣⱼA′ʲx_{t+j}` should be `Σⱼ A′ʲRx_{t+j}`.** `R` and `A′ʲ`
    do not commute. Counterexample: `A = [[0, 1], [0, 0]]`, `R = diag(1, 2)`, `x_t = (0, 1)`: the
    printed `µ_t = (0, 4)` but `Rx_t + A′µ_{t+1} = (0, 3)` (`exercise_2_29_printed_false`); the
    corrected form is `exercise_2_29_forward`. The second part labelled "a." is (b).

13. **Cosmetic.** Exercise 2.16: `I_it = e_i x_t` should be `e_i′x_t`. Footnote 37: "Deaton and
    Paxton" is Paxson.

## Departures

1. **§2.4 (LinearStateSpace).** Assumption A1 (i.i.d. Gaussian shocks) is used only through
   independence from the past, mean zero and identity covariance (`lss_A1_implies_A2`); the
   moments are proved under Assumption A2 (Miao's model), not under the weaker A3 (A3 does not
   imply A2: Miao's `whiteNoise_not_mds`). In (2.4.18) the conditional expectation is applied term
   by term to (2.4.17).

2. **§2.4.5 (QuadraticSums).** The Lyapunov solution `ν` (and `σ`) is shown to exist uniquely when
   `√βA′` is stable (`qs_nu_unique`). Footnote 10's claim that a rule with no profitable
   one-period deviation is optimal is Chapter 4's policy improvement theorem and is not proved.

3. **§2.5 (Regression).** `EXX′` is assumed invertible (the book divides by it).

4. **§2.7 (KalmanFilter).** The filter is the linear-projection (second-moment) version, as in
   Miao: `x̂_t` is the best linear predictor, which is the conditional mean in the Gaussian case.
   `R = DD′` is written through a square root `D`.

5. **§2.9 (InnovationsVAR).** Conditioning on the semi-infinite past (Wold decomposition,
   fundamentalness) is beyond the text and deferred. Proved: the algebraic inversion
   (2.9.2)–(2.9.3) for bounded two-sided paths and the orthogonality (2.9.4) for the filter
   started at date 0.

6. **§2.11 (Spectrum).** (2.11.2) is proved for stable `A` (Condition A1); footnote 25's unit
   eigenvalue for the constant is not treated. The inversion formula for absolutely summable
   covariograms (beyond the text's proof) reuses AKMM's Appendix 14.A.

7. **§2.12 (PermanentIncome).** The conditional expectations are the linear-state-space closed
   forms `E_t z_{t+j} = Aʲz_t`; the rule (2.12.18) is verified along every shock path and the
   Euler equation is the integral over a mean-zero `w_{t+1}` (`eq_2_12_6`). The text assumes
   `A₂₂` stable but Example 1 has a unit root; the theorems need only a left inverse `M` of
   `I − βA` (`pih_M1_inv`, `pih_M2_inv`). The infinite sum (2.12.7) is the limit of partial sums
   (absolute convergence is not available). The no-explosion condition (2.12.4) and the
   invariant-subspace formula (2.12.28) are represented by `pih_unique_jump` (perfect foresight:
   `β^T b_T → 0` iff `c = (1 − β)(W − b₀)`); the eigenvector form of (2.12.28) is not formalised.
   §2.12.4's variance growth is the `(c, c)` entry of (2.4.11) (`pih_var_linear`).

8. **Appendix 2.A (DifferenceEquations).** The first-order equation is stated on `ℤ` and needs
   `λ ≠ 0` for `kλᵗ` at negative `t`; the second-order equation is stated for `t ≥ 1` with the
   initial condition `y₀`.

9. **Exercises.** 2.18(e) is proved for the distributions of `y_t` (absorption probabilities),
   not almost surely; 2.26(c) is proved as divergence of the posterior precision in every
   direction, not as the matrix limit `Σ_t → 0`; 2.23(d) as `Σ_t → 0` (mean-square convergence of
   beliefs). 2.8(d): the role of condition (4) is stated via the forward identity
   (`exercise_2_8_d`) and the non-vanishing bubble term (`exercise_2_8_d_bubble`); the
   convergence of the forward sum itself is not proved. 2.29(b) assumes `A′` stable. 2.30: the
   Markov perfect equilibrium is the stationary linear one (`ex30_IsMPE`, with an instance
   `exercise_2_30_mpe_instance`).
