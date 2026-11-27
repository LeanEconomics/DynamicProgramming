# Corrections and departures: Ljungqvist and Sargent, Chapter 17

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 17, Self-Insurance, pp. 759–783. Lean names are relative to `LS.SelfInsurance`.
Every book item is located in the [source map](source-map.md).

## Errors

1. **p. 766: "The time series of consumption will thus be a discrete time step function whose
   jump dates `t` coincide with the dates at which `x_t` attains new highs."** Only one
   direction holds. Every jump date is a record date of `x_t` (`nb_jump_is_record`: if
   `c_t < c_{t+1}` then `x_s < x_{t+1}` for all `s ≤ t`), but a record date need not be a jump
   date. Counterexample (`nb_record_not_jump`): `β = 1/2`, `y = (1, 0, 4, 4, …)`; the plan
   `c = (2/3, 2/3, 4, 4, …)` is optimal for every admissible utility, `x₀ = 3/2 < x₁ = 2`, so
   date 1 is a record date, but `c₀ = c₁`. (The record at date 1 is driven by the income at
   date 2, which the consumer cannot borrow against at date 0.)

2. **(17.8.1), p. 774: "`0 < β < +∞`".** Since `r > 0` and `βR = 1`, `β = 1/(1 + r) ∈ (0, 1)`
   (`eq_17_8_1`). The printed range is also wrong as a standalone assumption: for `β ≥ 1` the
   functional (17.8.1) diverges even for bounded utility, e.g. `u ≡ M > 0`
   (`lab_eq_17_8_1_divergent`).

3. **(17.8.11), p. 776: "`V₁(A, h) = RJ₁(A, e) = Ru₁(c, h)`".** Should read
   `V₁(A, e) = RJ₁(Y, e) = Ru₁(c, h)` with `Y = Y(A, e)`, as in (17.8.10) (`eq_17_8_11`, from
   `eq_17_8_10` and `eq_17_8_6`). The printed middle term evaluates `J₁` at assets `A` instead of
   expenditure `Y`; it is false whenever `Y ≠ A` and `J` is strictly concave
   (`lab_eq_17_8_11_printed`), e.g. `J₁(Y) = 1/Y`, `R = 2`, `A = 1`, `ew = 1`, `A' = 0`, `Y = 3`
   (`lab_eq_17_8_11_counterexample`). The first argument `h` of `V₁` is also a typo for `e`.

4. **Zhu's Proposition, p. 777: "(a) `c(A, Y)` and `h(A, Y)` are both continuous and increasing
   in `A`".** Should read `c(A, e)` and `h(A, e)` (the policies are functions of the state
   `(A, e)`; part (b) uses `h(A, e)`). Zhu's proposition is quoted without proof and is not
   formalised.

## Departures

5. **Utility in the nonstochastic problem (§17.3).** The necessity results (conditions (a)/(b),
   (17.3.8), (17.3.9), Proposition 1) take `u : ℝ → ℝ` differentiable on `ℝ` with strictly
   decreasing positive derivative, the book's case "`c_t ≥ 0` is imposed"; an instance is
   `u(c) = −e^{−c}` (`nb_utility_example`). The sufficiency results also come in a form for
   utilities on `[0, ∞)` with an Inada condition (`nb_sufficiency_tan`,
   `nl_constant_optimal_tan`), used in the exercises.

6. **Optimality (§17.3.1).** An optimal plan is a feasible plan that no feasible plan changing
   consumption at finitely many dates improves (`nbOptimal`). This is the weakest notion the
   book's perturbation arguments use, so the necessity results apply to every stronger notion.
   The sufficiency theorem (`nb_no_improve`, `nb_sufficiency`), not in the book, gives concrete
   optimal plans (the examples, the counterexample of item 1, Exercise 17.1).

7. **(17.3.5).** The first-order conditions under the natural limit are not derived as
   necessary conditions; the constant plan is shown to satisfy them with equality, its debt to
   stay strictly below the limit (`eq_17_3_5`), and the plan to be optimal
   (`nl_constant_optimal`), which is the conclusion of the text.

8. **Proof of Proposition 1.** The book proves `c̄ ≤ x̄` by iterating the budget to a finite
   date `τ`; the formal proof applies (17.3.10) at the last binding date. (17.3.9)–(17.3.10) need
   the transversality `liminf β^t s_t = 0`, which is proved from optimality by the book's
   `c^ε` construction (`nb_sav_small`).

9. **Quadratic preferences (§17.4).** (17.4.1) is used pathwise; (17.4.2) is the limit of the
   partial sums. The permanent income rule (17.4.4) is derived in Chapter 1's abstract
   conditional-expectation setting with its boundary condition `∑ β^t ‖b_t‖² < ∞`, and the
   expected present value of income is shown to exist rather than assumed (reusing
   `LS.Overview.eq_1_3_5`).

10. **The i.i.d. model (§17.2, §17.5).** It is Miao's income-fluctuation problem
    `Miao.IncompleteMarkets.SIModel` with `b = 0` (`iid_ls_budget`): income has a general law
    on `[y_min, y_max]` (LS's finite distribution is the special case
    `iid_integral_finite_law`), and `u` is continuous at `0` with `u'(0+) = ∞`, which excludes
    the logarithm. The existence of a value function that is increasing, strictly concave and
    differentiable with `V'(a) = u'(c(a))` is the book's assumption (p. 760, "`V(a)` inherits
    some properties from `u(c)`") and is a hypothesis (`SIModel.Solution`); the hypothesis is
    consistent: `iidSqrtSolution` is a closed-form solution with `u = 2√c`, degenerate income and
    `β(1 + r) = 1`.

11. **Divergence (§17.5).** The book's argument (p. 770) is made precise: the supermartingale
    property is proved on the path space for the income filtration (`iid_supermartingale`);
    "the random nature of `y_s` contradicts a finite limit for `a`" needs income to fall
    infinitely often near `y_min` and near `y_max`, which holds almost surely by the second
    Borel–Cantelli lemma when both have positive probability (`iid_frequently`); and a positive
    limit of `V'` forces a finite limit of `a` by the continuity and strict monotonicity of `V'`
    (`iid_path_diverges`). The non-degeneracy hypothesis cannot be dropped: with constant
    income assets stay constant (`iid_instance_no_divergence`; cf. Chapter 1's footnote 3,
    `LS.Overview.overview_fn3_counterexample`). The step "assets diverge, so consumption
    diverges" is `iid_cons_lower`, `c(a) ≥ (1 − β)a + βa_min`. The separate claim that the
    individual "will never find it optimal to choose a time-invariant consumption level"
    (pp. 770–771) is implied by the divergence and is not formalised separately.

12. **(17.7.1).** Strict Jensen requires next period's consumption to take two values with
    positive probability (all state probabilities are taken positive); without strictness only
    `c ≤ E c'` follows (`int_weak`).

13. **Endogenous labour (§17.8).** Zhu's regularity results (boundedness, strict concavity and
    differentiability of `J` and `V`, monotonicity of the policies) are hypotheses: the envelope
    formulas (17.8.6) and (17.8.10) assume `J` and `V` differentiable and are proved by the
    envelope argument (`lab_envelope`); the static first-order condition (17.8.5) assumes
    `h* > 0` and `c* > 0` (the Inada conditions in A2) and a chain-rule derivative of
    `h ↦ u(Y − hew, h)`, with an instance (`lab_foc_instance`). The two cases after (17.8.12)
    are proved as implications (`lab_case_1`, `lab_case_2`), not as a dichotomy theorem.

14. **Exercises.** 17.2: the date-0 problem is reduced to the saving choice `s` with optimal
    constant continuation (`exercise_17_2_tail`, proved among positive plans because Lean's
    `log 0 = 0`); the date-0 maximisation is proved by concavity. 17.3(c): Miao's model needs a
    debt limit strictly tighter than the natural one (`b < y₁/r`); the divergence is proved for
    every such limit. 17.4(d): "verify" is the Euler equation, the budget and bond-market
    clearing; the sufficiency of the Euler equation for each household's problem is not
    formalised. 17.5: the Euler equation is verified through `E(y_{t+1}/y_t)^{−γ} = 1` and the
    scaling `E[(y_t g)^{−γ}] = y_t^{−γ}`.

## Beyond the text

15. **Chamberlain–Wilson Proposition 2** (p. 771) for general ("sufficiently stochastic")
    endowment processes is stated without proof in the book: beyond the text, deferred
    (proposal decision 5). The i.i.d. case is proved (`iid_divergence`).

## Checked and correct

(17.3.13a,b) (`eq_17_3_13`); the natural debt limit of Exercise 17.3(a), `y₁/r`
(`exercise_17_3_a`); the claim of Exercise 17.5 that `μ = ½γσ²` makes `b = 0` optimal
(`exercise_17_5_a`, `exercise_17_5_a_euler`).
