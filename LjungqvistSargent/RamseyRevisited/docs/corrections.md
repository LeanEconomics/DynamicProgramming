# Corrections and departures: Ljungqvist and Sargent, Chapter 20

Each item gives what the book says, what is true, and the Lean names. Pages are the printed
pages of the 4th edition.

1. **Sign of the envelope condition, (20.2.15), (20.2.17), (20.2.18), (20.2.20), p. 862–863.**
   The book attaches `Φ₁` to (20.2.10) and `Φ₀` to (20.2.13). It writes the labour condition as
   (20.2.16) `(1 + Φ₁)(u_c − u_ℓ) + Φ₁[…] = 0` and the time-0 term as `−Φ₀(u_cc − u_cℓ)b₀`
   (20.2.19), both matching (16.12.3). With that convention the promise condition is
   `βΠV_x(x′(s′), s′) + βΠΦ₁ = 0`, not `− βΠΦ₁`. So `V_x(x′(s′), s′) = V_x(x, s) = −Φ₁`,
   `V_x(x′(s₁), s₁) = −Φ₀` and `V_x(xₜ, sₜ) = −Φ₀`. The book prints `+Φ` throughout. Economically,
   `V` falls with scaled debt `x`, so `V_x ≤ 0` while `Φ ≥ 0`. §20.3.4 uses the consistent
   convention `βV_x = −μ`. The first-order and envelope conditions are proved without
   multipliers, by perturbation: `eq_20_2_17` (`V_x(x′(s′), s′) = V_x(x, s)`), `eq_20_2_15`,
   `cr_foc_n` and `eq_20_2_16` (with `Φ₁ = −V_x`), `cr_foc_pair` and `eq_20_2_18`,
   `eq_20_2_19`, `eq_20_2_20`. Counterexample to the printed sign: `qi_printed_sign_false`
   (one state, `β = 1/2`, `g = 0`, `x = 3/8`). There the unique `Φ₁` solving (20.2.16) is `1/2`,
   but `V_x = −1/2`. In the closed-form instance generally, `V_x = −Φ` (`qi_envelope`,
   `qi_eq_20_2_16`).

2. **Typo, p. 868.** "`μ(s) = −βV_x(x(s), x)`" should read `μ(s) = −βV_x(x(s), s)`, as in
   (20.3.11). Lean: `ar_foc_n_ql`, `ar_eq_ql`.

3. **"When V is concave in x", p. 863.** Concavity alone does not give state-variable degeneracy.
   `V_x(xₜ, sₜ) = −Φ₀` pins down `xₜ` only if `V_x(·, s)` is injective, which strict concavity
   (with differentiability) gives. A linear, hence concave, `V` has the same `V_x` at every `x`.
   Lean: `cr_degenerate` (under injectivity of `V_x(·, s)`), `cr_strictConcave_injOn`,
   counterexample `cr_concave_not_injective`; instance `qi_deriv_injOn`.

4. **Regularity of `V` (assumed by the book), §20.2.4–§20.2.7 and §20.3.3–§20.3.4.** The book
   assumes that `V(x, s)` exists on a domain of promised values and is concave and
   differentiable. The Lean results state this as explicit hypotheses:
   * the Bellman inequality `crBellmanUB` (or `crUB`, `arUB`) and attainment `crAttains`
     (`arAttains`);
   * open choice sets `D(s)` and `N(s)`;
   * differentiability of `V(·, s)` at the points used.

   A closed-form instance satisfies all of them (`QuadraticInstance`: `u = c − (1 − ℓ)²/2`,
   `V(x, s) = φ((1 − β)(x + G(s)))/(1 − β) − G(s)`; `qi_bellmanUB`, `qi_attains`,
   `qi_hasDerivAt`, `qi_time0`, `qi_remark`). For the AMSS martingale convergence (p. 868) the
   sign `V_x ≤ 0` is a hypothesis of `tm_converges`. The book derives it from free disposal
   through `T ≥ 0`.

5. **Uniqueness behind time invariance, §20.2.8, p. 864.** That `u_c(sₜ)` is a time-invariant
   function of `sₜ` for `t ≥ 1` needs (20.2.16) to have a unique root in `n` given `Φ` and
   `g(s)`, which the book takes for granted (as in Chapter 16). Lean: `lr_time_invariant` (under
   this hypothesis). The differences at `t = 0` hold outside the special cases (a)–(c)
   (`lr_time0_differs`, `lr_special_cases`, `lr_arrow_price0_iff`).

6. **Deferred, p. 868.** The claim that `V_x(x, s) → 0` almost surely when `gₜ` is perpetually
   random is the AMSS `Ψ → 0` argument, which the book only sketches. It is beyond the text and
   deferred. Almost-sure convergence itself is proved (`tm_converges`), as is the consequence
   that the labour tax tends to zero once `μ → 0` (`ar_tax_limit`).

No numerical slips were found; the chapter has no numerical examples.
