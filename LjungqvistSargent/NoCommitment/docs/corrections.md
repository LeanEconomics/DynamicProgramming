# Corrections and departures: Ljungqvist and Sargent, Chapter 22

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 22, pp. 933–985. Lean names are in the namespace `LS.NoCommitment`.

## Printed errors

1. **Footnote 14, p. 978, the risk-free rate.** The book says that for the two-state example with
   `β = .85`, `γ = 1.1`, `y = .6`, "`c = .536`, which implies that the risk-free interest rate is
   `1.0146`". In the stationary allocation the kernel (22.15.3) (equivalently the formula of
   Exercise 22.5(i)) gives the bond price `β · ½[1 + u'(1 − c)/u'(c)]` (`dc_two_state_kernel`). With
   `u'(x) = x^{−γ}` and the book's own `c = .536` this price lies in `(.85, .9775)`, so the gross
   rate lies in `(1.02, β⁻¹)` and is not `1.0146` (`dc_footnote_14`; numerically, with
   `c = .53614`, the price is `.9234` and the rate `1.083`). The qualitative statement, a rate below
   `β⁻¹ = 1.1765`, is right: `dc_rate_lt`, `exercise_22_5_i`.
2. **Exercise 22.4(d), p. 982.** "Verify that the competitive equilibrium allocation is not
   self-enforcing in the sense that at each `t > 0`, some households would prefer autarky." The
   competitive equilibrium from these endowments is not `c = 1`: with prices `βᵗ` type 1's budget
   gives `c₁ = 1 + .5(1 − β)/(1 + β) = 19/18` and `c₂ = 17/18` (`exercise_22_4_b`), with values
   `−90/109` and `−90/107` (`exercise_22_4_c`), against autarky values `−1070/1287` (high endowment
   now) and `−1090/1287` (low) (`exercise_22_4_a`). At odd dates type 2 (high endowment) strictly
   prefers autarky (`exercise_22_4_d`), but at even dates neither household does
   (`exercise_22_4_d_even_false`). The claim holds at every odd date, not at every `t > 0`.
3. **Cosmetic.** §22.4.3, p. 942, "To establish strict equality for `s = S`" means equality
   (`eq_22_4_9_top`). Exercise 22.4 states `γ ≥ 1` with `u(c) = (1 − γ)⁻¹(c + b)^{1−γ}`, undefined at
   `γ = 1`; the exercise uses `γ = 2` (`u224`).

## Departures

4. **Regularity of the conditional frontiers (decision 6).** The book takes from Thomas and Worrall
   (1988) that (22.3.1) has a solution with each `Q_s` decreasing, strictly concave and `C¹` on
   `[0, x̄_s]`. Blackwell's discounting condition fails for this operator, since the participation
   constraint (22.3.1d) moves with `Q`; the operator is monotone (`bm_mono_Q`) and antitone in the
   promised value (`bm_antitone`), but existence and regularity are not re-proved. The shift
   identity (22.4.5) is proved for the operator with arbitrary continuation frontiers and for every
   fixed point (`bm_shift_operator`, `eq_22_4_5`); the regularity enters §22.4 as explicit
   hypotheses (strict concavity, derivatives, monotonicity) in `eq_22_4_4_upper`,
   `eq_22_4_4_lower`, `eq_22_4_9_top`, `eq_22_4_9_bottom`, `iv_degenerate`. A proved fixed point of
   the Bellman equation: `bm_linear_fixed_point`.
5. **The intervals as data.** §22.5–§22.11 use only the interval rule (22.4.3) and the ordering
   (22.4.4); there the intervals `[lo s, hi s]` are parameters with these properties (and, in §22.9,
   the symmetry (22.9.1c), which the book asserts from the symmetry of the environment). The value
   of an efficient contract is defined as the expected discounted utility along the interval rule,
   `pathVal`, a convergent series; (22.8.3)–(22.8.5) are then theorems (`eq_22_8_3`, `eq_22_8_4`).
6. **Continuity and differentiability (§22.8).** Continuity of `v(c△)` and `P(v(c△))` is proved at
   every `c△` at once from uniform convergence (`pv_continuous`), instead of the case analysis
   (22.8.6)–(22.8.7). The derivative (22.8.8) is proved where `S_o(c△)` is nonempty and `c△` is not
   an interval endpoint (`pv_hasDerivAt`, `eq_22_8_8`); the book's further claims that the
   derivative extends across changes of `S_o` and to the knife edge `c̄_k = c̲_{k+1}` ("it can be
   verified") are not formalised.
7. **Probability (§22.6).** Absorption at `c_max` "as soon as `y_S` is realized" is proved
   pathwise (`cd_absorb`), and the probability of not yet being absorbed after `t` periods is
   bounded by `(1 − Π_S)^t → 0` with finite product sums over histories (`cd_absorb_prob`,
   `cd_absorb_tendsto`). For the ergodic set the uniqueness of the invariant distribution is proved
   from the fact that `y_S` resets consumption to `c_max` (`cd_last_const`, `cd_invariant_unique`);
   existence (a finite Markov chain) is not formalised.
8. **Arguments left to the reader.** The lower-endpoint half of (22.4.4) and of (22.4.9)
   ("symmetric arguments") are proved: `eq_22_4_4_lower`, `eq_22_4_9_ge`, `eq_22_4_9_bottom`.
9. **Exercise 22.3(b).** History dependence does not improve on the memoryless contract of part
   (a) for the equal-weight planner: the symmetric stationary contract has a single continuation
   value (`exercise_22_3_b`, `sy_degenerate_two`), "amnesia overwhelms memory".
10. **Exercise 22.4(h).** Interest rates in the two economies coincide once full smoothing `č = 1`
    is self-enforcing, which happens exactly for `β ≥ 11/13`; at `β = 11/13` the constraint holds
    with equality (`exercise_22_4_h`).
11. **Beyond the text, deferred.** The Kehoe–Levine and Alvarez–Jermann decentralisations
    (existence of the equilibria, the second welfare theorem in the infinite-dimensional commodity
    space). Formalised are the finite-dimensional facts the text uses: convexity of the restricted
    budget sets on finitely many histories (`dc_KL_budget_convex`) and the kernel and interest-rate
    results (`eq_22_15_3`, `dc_max_ratio`, `dc_rate_le`, `dc_rate_lt`).
12. **Not formalised (numerical).** `c = .536` (§22.10), the three-state optimisation (22.11.6),
    the thresholds `Π ≈ .4` and `Π ≈ .94`, and all figures and plots.
