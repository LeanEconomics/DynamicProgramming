# Pissarides Chapter 4: Labor Turnover and On-the-Job Search, in Lean

This is the `Pissarides/OnTheJobSearch` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 4 of Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press,
2000), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 4 adds labour turnover to the job creation and destruction model of Chapter 2: first
exogenous entry, exit and quits into unemployment, then optimal search on the job, with a second
reservation productivity `S` below which employed workers search, Nash wages that differ for
searchers and non-searchers, and a three-equation block for `(R, S, θ)`. The project proves the
unemployment ODE with turnover, the wage, job creation and destruction conditions and their
comparative statics; the search criteria and their reservation property and the too-little-search
result; the option value with the maximum inside the integral, in closed form, with the envelope
step proved both as a maximisation and as a zero derivative; a verification theorem showing that
the book's piecewise-linear values solve the full value system; uniqueness of `(R, θ)` and
existence at zero search cost; and the comparative statics of the search cost and of productivity,
proved globally by comparing equilibria. Two claims are refuted with explicit equilibria: the
number of employed job seekers need not fall when search costs rise, nor rise when productivity
rises. The search threshold `S` itself falls with the search cost for every distribution, which
the book leaves open; it implies the book's claims about `G(S) − G(R)` and the quit rate. These
and the formalisation choices are recorded in [corrections](docs/corrections.md); every book item
is located in the [source map](docs/source-map.md). The project depends on Pissarides Chapters 1
(`LaborMarket`) and 2 (`JobDestruction`) and on Miao's `SearchAndMatching`. The library contains
**124 theorems**.

* **Exogenous turnover** (§4.1): the derivation of (4.3) from (4.1) and its solution,
  uniqueness and convergence (`eq_4_2`, `eq_4_3`, `eq_4_3_solution`, `eq_4_3_unique`,
  `eq_4_3_converges`, `eq_4_4`); Beveridge-curve shifts, including unequal retirement rates
  (`turnover_beveridge_shift`, `turnover_retirement_differential`); wages and the job creation
  and destruction conditions (`eq_4_11`–`eq_4_15`), which are Chapter 2's at the discount rate
  `r + λ₀ + d` (`turnover_existsUnique`); the effects of entry, exit and quits
  (`turnover_entry`, `turnover_theta_discount`, `turnover_R_ambiguous`, `turnover_quits_u`).
* **Search on the job** (§4.2): the search criterion (4.22), the wage equations (4.26)–(4.29),
  the chain of criteria (4.30)–(4.33), the reservation property, no search at `x = 1` (4.18),
  and too little search relative to the joint optimum (4.34)–(4.35) (`search_too_little`).
* **The option value** (§4.3): `Λ = aΦ(R) + (b − a)Φ(S)` (`eq_4_51`), the split (4.48), the
  printed (4.50) and the envelope step (`option_envelope_max`, `option_envelope_deriv`), and
  (4.52)–(4.54), (4.56).
* **Equilibrium** (§4.3): the dynamics of employed job seekers (4.36)–(4.39), the derivation
  (4.40)–(4.47), (4.49), (4.55), the verification theorem `eqm_solution_exists`, the comparison
  `eqm_compare`, uniqueness `eqm_unique`, existence at `σ = 0` (`eqm_existsUnique_sigma_zero`).
* **The cost of search** (§4.4): (4.57)–(4.62); `θ` falls and `R` rises (`cost_theta_R`,
  `cost_theta_strict`); `S` falls (`cost_S_falls`), so `S − R`, `G(S) − G(R)` and the quit rate
  fall and unemployment rises; `e` can rise (`cost_e_counterexample`) and falls under a stated
  condition (`cost_e_falls`); wages and the Beveridge curve.
* **Productivity** (§4.5): `R` falls, `θ` rises, `S − R` widens and unemployment falls at `σ = 0`
  (`productivity_p`, `productivity_gap_widens`); `e` can fall (`productivity_e_counterexample`);
  wages; the reinforcing effect of `σ/p` (`productivity_sigma_pos`); vacancy chains.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Turnover](PISOnTheJobSearch/Turnover.lean) | 24 | (4.1)–(4.15): exogenous entry, exit and quits (Pissarides §4.1, pp. 95–103) |
| [Search](PISOnTheJobSearch/Search.lean) | 16 | (4.18)–(4.35): wages, search criteria, too little search (Pissarides §4.2, pp. 103–109) |
| [OptionValue](PISOnTheJobSearch/OptionValue.lean) | 18 | (4.48)–(4.56): the option value and the envelope step (Pissarides §4.3, pp. 112–113) |
| [Equilibrium](PISOnTheJobSearch/Equilibrium.lean) | 30 | (4.36)–(4.47), (4.55): the `(R, S, θ)` block, verification, uniqueness, existence (Pissarides §4.3, pp. 109–114) |
| [SearchCost](PISOnTheJobSearch/SearchCost.lean) | 26 | (4.57)–(4.62): the cost of search, `S` falls, the `e` counterexample (Pissarides §4.4, pp. 114–119) |
| [Productivity](PISOnTheJobSearch/Productivity.lean) | 10 | Higher productivity and vacancy chains (Pissarides §4.5, pp. 119–120) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
