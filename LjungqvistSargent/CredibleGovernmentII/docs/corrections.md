# Corrections and departures: Ljungqvist and Sargent, Chapter 25

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 25, pp. 1059–1081. Lean names are in the namespace `LS.CredibleGovernmentII`.

## Printed errors

1. **Assumptions on `f`, p. 1061.** The book assumes `f(x) > 0` and `f″(x) < 0` for all
   `x ∈ ℝ`. No function on `ℝ` is both positive and strictly concave (a non-constant concave
   function tends to `−∞` in some direction): `setting_f_not_pos_strictConcave`. The book's own
   example `f(x) = 180 − (0.4x)²` is negative at `x = 40` (`ex_f_neg`) and positive on
   `X = [−6, 9]` (`ex_f_pos`). True and used: positivity (indeed only continuity of `u′ ∘ f` and
   `u ∘ f`) on `X`.
2. **Label (25.3.4d) used twice, p. 1064.** It labels both `(m, h, x) ∈ E` and `θ′ ∈ Ω`; the second
   should be (25.3.4e). The constraint system is `eq_25_3_4`, the Bellman equation `eq_25_3_3`.
3. **Figure reference, p. 1067.** "Figure 25.3.1 shows `θ′` as a function of `θ`": that is
   Figure 25.3.2 (Figure 25.3.1 is `J(θ)`). Figures are not formalised.
4. **Credibility condition, p. 1071.** "… with continuation value `w_{t+1} = Ψ(h_t, w_t, θ_t)`":
   by (25.5.2) the continuation value is `χ(h_t, w_t, θ_t)`; `Ψ` gives `θ_{t+1}`. The recursive
   representation is proved with `χ` as the continuation value (`eq_25_5_2`, which also shows
   that after every history the continuation value equals the state's `w`).
5. **Remark, p. 1075.** `m u′[f((h − 1) m) − v′(m)] ≤ β θ′` has a misplaced bracket; it should
   be `m [u′(f((h − 1) m)) − v′(m)] ≤ β θ′`. Proved in corrected form: `remark_25_6_1`.
6. **"four-tuples `(x₀, h₀, m₀)`", p. 1066.** Only three objects are listed; the admissible
   tuples are `(x₀, h₀, m₀, θ₁)` (the definition of `B`, `Economy.B`, and `ce_B_iterate`).
7. **`θ_∞ ≡= lim θ_t`, p. 1066.** Doubled symbol (typo). Not formalised (numerical figure).
8. **Order of `E`, (25.6.2), p. 1073.** `(m, x, h) ∈ E` while `E = [0, m̄] × Π × X` is ordered
   `(m, h, x)`. Cosmetic; the library uses `(m, h, x)` throughout.
9. **(25.3.8), p. 1065.** `H = max J(θ)` subject to `θ = u′(f(x))(m + x)`, (25.3.7b)–(25.3.7c)
   omits `θ ∈ Ω`, outside of which `J` is undefined. With `θ ∈ Ω` added: `eq_25_3_8`.

## Departures and added hypotheses

10. **Continuity for compactness (pp. 1072–1080).** The compactness claims (CE, `Ω`, `Γ(θ)`,
    `B`, `D`, `D̃`, `S`, `S̃`) need continuity of the constraint functions. The book's `v′` is not
    continuous at `0` (Inada condition `v′(m) → ∞`), but `m v′(m)` can be. The hypothesis
    `Economy.Regular` asks for continuity of `u′ ∘ f`, `u ∘ f` on `X` and of `m ↦ m v′(m)`, `v` on
    `[0, m̄]`; it holds for the book's example (`ex_regular`), where `m v′(m) =
    (1/4000)(30 − m)√m/√(30 − 0.5m)` (`ex_m_vp`).
11. **Self-generation for `B` (p. 1074).** LS take `Q` nonempty and bounded; the proof needs
    neither (`ce_B_selfGeneration`), so `Ω` is the largest of all sets with `Q ⊆ B(Q)`
    (`ce_omega_largest`). For `D` and `D̃` a bound on the `w` coordinate is needed (LS's
    `Z ⊆ W × Ω` with `W` bounded): `vs_D_selfGeneration`, `sp_Dt_selfGeneration`.
12. **The algorithms (pp. 1066, 1074, 1076, 1080).** "Start from a big enough set" is formalised
    as a compact `Ω₀ ⊇ Ω` with `B(Ω₀) ⊆ Ω₀` (and likewise for `D`, `D̃`); explicit starting sets:
    `ce_B_start`, `vs_D_start`, and `S` for `D̃` (`sp_Dt_iterate_from_S`).
13. **CE is nonempty (p. 1072).** "A competitive equilibrium with `h_t = 1` for all `t ≥ 1`":
    `(m, h, x) = (0, 1, 0)` in every period is one with no further hypotheses (`ce_nonempty`);
    the constant-price-level equilibrium with interior `m`, `v′(m) = (1 − β) u′(f(0))`, needs
    Chang's satiation level `m_f ≤ m̄`, the Inada condition and continuity of `v′` on
    `(0, m_f]` (`ce_constant_interior`).
14. **Sustainable plans (§§25.6.1, 25.7).** Histories are lists of reals (newest first), so
    admissibility, competitiveness and optimality are required after every finite history,
    including the empty one and histories with actions outside `Π`. Optimality is "the induced
    sequence maximizes (25.2.1) over `CE_π` given `α`" (`Economy.Optimal`). For actions outside
    `CE_π⁰` the plans built from (25.5.2) keep the state unchanged
    (`sp_Dt_selfGeneration`, `sp_recursive_representation`).
15. **A sustainable plan exists (p. 1079).** The book asserts it; the library exhibits one: `h_t = 1`
    with the allocation rule `(m, x) = (0, 0)`, under which every action sequence has the same
    value (`sp_St_nonempty`). Hence `S̃` is nonempty and best and worst sustainable plans exist
    (`sp_best_worst`).
16. **Ramsey problem as a maximum (pp. 1064–1073).** The book writes `max`; attainment over
    infinite sequences is proved from compactness of `Γ(θ)` in the product topology and
    continuity of `V` (`ram_W_attained`, `ram_ramsey_attained`).
