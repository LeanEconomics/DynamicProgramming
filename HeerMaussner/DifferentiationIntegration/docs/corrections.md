# Corrections and departures

Heer and Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer, 2024),
Chapter 14. Each item gives what the book prints, what is true, and the Lean names. Page numbers
are the printed ones.

## Errors in the text

1. **Round-off bound, p. 793.** `E(δ, h)` is printed with the numerator `f̃(x̄) − f̃(x̄ + h)` and
   without absolute values. It is `|f′(x̄) − (f̃(x̄ + h) − f̃(x̄))/h| ≤ Ch + 2δ/h`, with
   `|ē|, |e_h| ≤ δ` (`fd_roundoff_bound`). Counterexample to the printed form: `f(x) = x`, exact
   values (`δ = 0`), `C = 0`, where the left side is `2`
   (`fd_roundoff_printed_counterexample`).
2. **(14.7), p. 794.** For the central difference the sharp bound is `Ch²/2 + δ/h`
   (`eq_14_7_bound`, with `C = M/3 ≥ max|f⁽³⁾(ξ₁) + f⁽³⁾(ξ₂)|/6`), minimised at
   `(δ/C)^{1/3}` (`eq_14_7`). The printed `h** = (2δ/C)^{1/3}` minimises `Ch²/2 + 2δ/h`, i.e. it
   carries over the round-off term `2δ/h` of the forward formula (`eq_14_7_printed`). Both are
   proportional to `δ^{1/3}`, which is what the text uses. The printed range
   `ξ₁, ξ₂ ∈ [x̄, x̄ + h]` should be `ξ₁ ∈ [x̄, x̄ + h]`, `ξ₂ ∈ [x̄ − h, x̄]`.
3. **(14.8), p. 794.** The expansion is printed `c₁hᵏ + c₂hᵏ⁺¹ + c₃hᵏ⁺³ + …`; the third
   exponent is `k + 2`, as the book's own error formula for `D_{k+1}` uses (`eq_14_8`,
   `eq_14_8_coeffs`: the coefficients `−c₂/(2(2ᵏ − 1))` and `−3c₃/(4(2ᵏ − 1))`).
4. **(14.14), p. 797.** The last term is printed `− f(x̄ − eᵢhᵢ + eⱼhⱼ)`, repeating the third
   term. It is `− f(x̄ + eᵢhᵢ − eⱼhⱼ)` (`fourPoint`, `eq_14_14`, `eq_14_14_order`).
   Counterexample: for `f(y) = y₀` on `ℝ²` at `0`, all second partials vanish but the printed
   formula equals `1/(2hⱼ)` (`eq_14_14_printed_counterexample`).
5. **Remainder, p. 800.** Printed as `I − Iₙ = πf^{2K}(ξ)/(2^{2K−1}(2K)!)`; it is `I − I_K` with
   the `2K`-th derivative, for `f ∈ C²ᴷ` (`theorem_14_3_1_remainder`, from the general
   `gr_remainder`).
6. **(14.22), p. 801.** The prefactor is printed `π(b − a)/(2n)` while the sum runs over
   `k = 1, …, K`; it is `π(b − a)/(2K)` (`eq_14_22`). With `f(ψ(z))√(1 − z²) = 1` the printed
   formula equals `∫ₐᵇ f` if and only if `n = K` (`eq_14_22_printed`).
7. **(14.27), p. 803.** The density is printed with `π^{−n/2}`; it is `(2π)^{−n/2}`
   (`geDensity`, `eq_14_27_mass`: total mass one). With the printed constant the total mass is
   `2^{n/2} ≠ 1` (`eq_14_27_printed`). (14.29) with `π^{−n/2}` is correct (`eq_14_29`).
8. **p. 803.** `var(x) := E(xxᵀ)` should be `E[(x − µ)(x − µ)ᵀ]`: `E x² = σ² + µ²`
   (`gh_second_moment`), so for `x ~ N(1, 1)`, `E x² = 2 ≠ 1` (`gh_var_printed_counterexample`).
9. **(14.38), p. 807.** The node value is printed `s = √((n + 2)/2)`; it is `s = √(n + 2)/2`
   (`mgRule38`, `eq_14_38`: degree 5). With the printed value the rule is not exact for `z₁²` when
   `n ≥ 2`: it gives `3nπ^{n/2}/(2(n + 2))` instead of `π^{n/2}/2`
   (`eq_14_38_printed_counterexample`). (14.39)'s `√2Ωs` is consistent with the corrected `s`
   (`eq_14_39`).
10. **(14.41), p. 809.** The weight of the `2ⁿ` vertex terms is printed `(n − 2)/(2ⁿ(n + 2)²)`; it
    is `(n − 2)²/(2ⁿ(n + 2)²)`, as in (14.40) (`mgRule41`, `eq_14_41`). With the printed weight the
    weights sum to `(9n − 2)/(n + 2)² ≠ 1` for `n ≥ 4`, so the rule fails for `g = 1`
    (`eq_14_41_printed_counterexample`). The stray `1` in `√(n + 2)1Ωeⱼ` is dropped.
11. **Node counts, pp. 807–808.** The text says (14.38) is "the formula of degree 5 with `2ⁿ + 1`
    nodes"; it has `1 + 2n + 2n(n − 1) = 2n² + 1` nodes, as its heading says (`eq_14_38_card`).
    The heading of (14.40) reads "Degree 5, `2N² + 2N` nodes"; the rule has `2n + 2ⁿ` nodes, and
    it needs `n ≥ 3` (unstated) (`eq_14_40`).

## Minor slips

12. (14.19), p. 799: the sum runs over `i`; it is `k`.
13. p. 803: "monomial integration formulas in Subsection 14.3.3" should be Subsection 14.4.3.
14. p. 807: the weight is printed `e^{−z₁²}e^{z₂²} ⋯`; it is `e^{−z₁²}e^{−z₂²} ⋯ = e^{−zᵀz}`
    (`gaussInt`).
15. p. 807: the second heading "Degree 3, `2n` Nodes" should read `2ⁿ` nodes; (14.36) writes `f`
    for `g`; (14.35) sums over `i` but uses `eⱼ` (`eq_14_34`–`eq_14_37`).

## Imprecisions sharpened

16. **(14.5), p. 793.** "The approximation error is bounded by `Ch` and, thus, of first order"
    holds for `f ∈ C³` (`eq_14_5_bound`); for `f ∈ C⁴` the error is `O(h²)`
    (`eq_14_5_bound_C4`). Footnote 1 repeats the weaker claim.
17. **(14.14), p. 797.** "Since the terms `Cᵢ` are of order four, this error is of order two":
    the bound is `B(hᵢ + hⱼ)⁴/(24hᵢhⱼ)` (`eq_14_14`), which is `O(h²)` when `hᵢ` and `hⱼ` are
    proportional, e.g. `(2/3)Bh²` for `hᵢ = hⱼ = h` (`eq_14_14_order`).
18. **(14.20), p. 800.** No exactness degree is stated; the Gauss–Lobatto–Chebyshev rule is exact
    for degree `≤ 2K − 1` (`eq_14_20_exact`).

## Departures in the formalisation

* Derivative errors are stated with bounds `M` on `|f⁽ᵏ⁾|` over the stencil; `ξ` lies in the open
  interval. Richardson's expansion is finite with a bounded remainder (`eq_14_8`).
* Gaussian quadrature (existence, positivity, exactness, sharpness, remainder) is proved for a
  general weight with finite moments and a positive moment functional (`gqPositive`), following
  the proposal's decision 5; the book cites these facts. Remainders require `f ∈ C²ᵐ` on `ℝ` and
  `fω` integrable (unstated in the book).
* The book's `≈` for a rule is proved as exactness on the class of polynomials (or monomials) of
  the stated degree; the expectation forms (14.35)–(14.41) are exact for `g` with
  `g(√2Ωz + µ) = z^α`, `|α| ≤ d`, and (14.23), (14.33) for product integrands.
* Golub–Welsch assumes `aₖ > 0`, `cₖ > 0` (`k ≥ 2`) in (13.22), so that `βₖ > 0`.
* `Σ = ΩΩᵀ` with `Ω` nonsingular is a hypothesis; its existence (Cholesky, Jordan) is Chapter 12.
