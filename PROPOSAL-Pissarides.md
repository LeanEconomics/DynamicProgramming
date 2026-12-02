# Proposal: Pissarides, *Equilibrium Unemployment Theory*, in Lean

**Source.** Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition, MIT Press,
2000. The book has 273 PDF pages and 9 chapters (printed pp. 3–234) in three parts:

- **I, Foundations:** Ch 1–3 (the labour market with matching, Nash wages, steady state and
  dynamics; endogenous job destruction; long-run equilibrium and balanced growth).
- **II, Further analysis of the labour market:** Ch 4–7 (turnover and on-the-job search; search
  intensity and job advertising; stochastic job matchings; participation and hours).
- **III, Constrained efficiency and the role of policy:** Ch 8–9 (efficiency and Hosios; taxes,
  subsidies, employment protection and unemployment insurance).

The PDF in `~/Dropbox/Papers_and_Textbooks/Various Textbooks/` has a text layer. PDF page =
printed page + 21 throughout. **The text layer drops Greek letters** (θ prints as q, λ as l, β as
b), so every formula an agent relies on, and every claimed printed error, is read from the
rendered page image (`pis-work/page.sh <printed page>`). Citations give the 2nd edition's
section, equation number and printed page. Nothing from the book is reproduced in the
repository.

**Character.** A short theory book in **continuous time**: asset-value equations
(rJ = p − w − λJ, …), Poisson transition rates, an unemployment ODE and a saddle-path argument
for tightness. It has no numbered theorems and **no end-of-chapter exercises**; its content is
derivations, comparative statics (signs of partial derivatives of a two-equation system),
uniqueness claims and efficiency conditions. Most of its steady-state algebra has discrete-time
counterparts already in the repository, and the time-free parts reuse directly:

- Miao `EconomicDynamics/SearchAndMatching`: the matching function, Beveridge curve, Nash
  bargaining, the option-value integral Φ(R) = ∫_R^1 (s − R) dG with its derivative, the
  Mortensen–Pissarides 1994 steady state, the large firm, Hosios.
- Ljungqvist–Sargent `SearchMatchingLotteries` (Hosios in continuous-time form, layoff-tax
  two-tier wages), `MatchingMechanics`, `SearchUnemployment` (McCall, mean-preserving spreads).
- AKMM `FrictionalLaborMarkets` and, importantly, **`AKMM/ContinuousTime`**: the unemployment
  ODE with explicit solution, uniqueness and convergence, Poisson durations, Mangasarian
  sufficiency, continuous-time Solow, the Ramsey saddle path.
- EconomicGrowth (Solow–Swan golden rule, Ramsey–Cass–Koopmans) for Ch 3.

**Surveys.** On 2026-11-29 three survey agents read every chapter against the page images.
Their notes are in `notes-Pissarides/survey_chNN.md`, with `summary.tsv` and the check scripts in
`scratch/`. They estimate **≈515 new theorems** across 9 projects. They found **≈25 printed
errors** and **≈7 claims that are false or not proved by the text's argument**, each checked by
algebra on the page image or a script.

**Target.** `LeanEconomics/DynamicProgramming`, in a top-level folder `Pissarides/`, alongside
`AKMM/`, `HeerMaussner/`, `LjungqvistSargent/` and the Miao projects, on which it depends.

Status: decisions settled by the user 2026-11-29 ("Yes, as proposed": every §4 item as proposed); Phase 0 scaffold done 2026-11-29; Projects done: 1, 2, 3, 4, 5, 6, 7, 8, 9. COMPLETE 2026-12-01: final sequential rebuild of all 9 projects passed (build, fresh source elaboration and axiom audits), 900 theorems.

---

## 1. Layout and conventions

As for AKMM, Heer–Maußner and Ljungqvist–Sargent:

- **Projects.** One Lean 4 / Mathlib v4.34.0 project per chapter, each with a README library
  map, `docs/source-map.md`, `docs/corrections.md`, `proof-manifest.json`, the `scripts/verify.py`
  audit (build, fresh elaboration, axiom audit allowing only `propext`, `Classical.choice` and
  `Quot.sound`), one CI matrix line and a row in the root README.
- **Folder, library and namespace:** `Pissarides/<Project>`, library `PIS<Project>`, namespace
  `Pissarides.<Project>` (decision 2).
- **Docstrings** cite the book, e.g. `/-- Pissarides, (2.24), p. 46: ... -/`. The source map
  covers every numbered equation the text derives and every precise claim, each formalised or
  listed with a reason.
- **Corrections.** Where the book is false or imprecise as printed, the corrected statement is
  proved, with a Lean counterexample to the printed one where it is false.
- **Non-vacuity.** No Prop-valued hypothesis structure without a proved concrete instance. This
  matters because the book takes optimal-control first-order conditions as given (decision 6).
- **Depend, not copy.** Path requires within the repository; `newproject.sh` with a co-import
  test; `drop-deps.py` for unused dependencies; `commit-chapter.py`; ONE shared Mathlib, never
  `lake update` against it.
- **Branches.** `pis-chNN-<name>`, stacked as decided in decision 9. Commits only after
  `verify.py` passes; never pushed by the assistant. The programme runs in its own worktree.

---

## 2. Projects

Counts are survey estimates of new theorems. HM came out at about 2× its survey estimate, AKMM at
3× and LS at about 2.2×.

| Ch | Project | Content | Est. | Difficulty | Main reuse | Main obstacle |
| ---: | --- | --- | ---: | --- | --- | --- |
| 1 | `LaborMarket` | Matching function, job creation, worker values, Nash wage, steady state (θ, u, w) existence and uniqueness, capital, out-of-steady-state dynamics | 65 | low–medium | AKMM ContinuousTime (unemployment ODE, Poisson); Miao DMMatching (Beveridge curve, q elasticity); Nash lemmas | "the only rational-expectations path is the steady state": the only bounded solution of the unstable θ-ODE is constant |
| 2 | `JobDestruction` | Productivity shocks, reservation productivity R, the (R, θ) steady state, comparative statics (2.24)–(2.41), job creation and destruction flows, capital, dynamics | 85 | medium | Miao JDDistribution (Φ and its derivative), JDEndogenous, JDSteadyState; AKMM MeanPreserving | integrals against a general G with implicit differentiation of a 2×2 system; dynamics carry a cross-sectional productivity distribution (decision 5) |
| 3 | `BalancedGrowth` | Large firms, unemployment income, the capitalisation effect of growth, endogenous capital and interest, creative job destruction | 65 | medium | AKMM ContinuousTime Mangasarian, SolowContinuous; Miao DMLargeFirm, CRS lemmas; EG SolowSwan, RCK | the large firm's control problem (no Pontryagin in Mathlib, decision 6); parametric integrals for creative destruction |
| 4 | `OnTheJobSearch` | Exogenous turnover, search on the job, the reservation rules R and S, equilibrium, effects of higher productivity | 70 | low–medium | Miao jd_Phi, jd_JF_linear, jd_steady_state_existsUnique; AKMM EndogenousSeparation | the value system with max(Jˢ, Jⁿˢ) inside the integral; the envelope step in S |
| 5 | `SearchIntensity` | Matching with variable intensity and advertising, the choice of search intensity s and advertising a, equilibrium, comparative statics | 45 | low–medium | Miao DMMatchingFn, CRS lemmas, dm_q_elasticity; AKMM Diamond | CRS identities with augmented arguments m(su, av); single-crossing uniqueness |
| 6 | `StochasticMatchings` | Match-specific productivity, reservation wage and hiring standards, wages, equilibrium, mean-preserving spreads | 50 | low–medium | LS SearchUnemployment (McCall, MeanPreservingSpread); Miao jd_Phi; Nash lemmas | the truncated mean E(α ∣ α ≥ α_r), avoided via the integral form (1−β)∫(α−α_r)⁺dG |
| 7 | `ParticipationHours` | Participation, discouraged- and added-worker effects, hours of work | 30 | low | Miao Nash and worker-surplus lemmas; Ch 1 | a two-dimensional Nash condition in (w, h) |
| 8 | `Efficiency` | The planner on each margin (creation, destruction, intensity, advertising, acceptance, participation); Hosios β = η; rU maximised at β = η | 40 | medium | LS mp_hosios, mp_hosios_cd, mp_tangency_hosios; Miao dm_hosios; AKMM mangasarian | planner optimality without Pontryagin (decision 6); implicit-function statics with the Leibniz rule |
| 9 | `Policy` | Taxes, subsidies, firing taxes, UI: wages, job creation and destruction with policy, compensating packages, externality-correcting policy | 65 | low–medium | LS mp_two_tier (pattern); Miao Beveridge lemmas; Ch 2, Ch 8 | sign results for the (R, θ) system with an integral term |
| | | **Total** | **≈515** | | | |

Expect roughly 1,000–1,300 theorems by the earlier ratios. This is about half of HM and a fifth
of LS.

---

## 3. What the surveys found in the text

**Printed errors (≈25), a selection:**

- **Ch 2:** (2.49)–(2.50), aggregate capital and output omit the mass G(R)(1−u) of jobs still at
  x = 1; the correct form is K = L(1−u)pk[G(R) + ∫_R^1 x dG]. Also "W(R) < U" for W(x) < U
  (p. 42) and "x̄ ≥ rU" for x̄ ≥ rU/p (p. 51).
- **Ch 3:** (3.18) has ζ/(1−ζ) on cθ where 1/(1−ζ) is right (the βpcθ term of (1.31) was
  dropped); the slip carries into (3.20)–(3.21), (3.27), (3.30), (3.41) and (3.48)–(3.56) without
  changing any qualitative conclusion. (3.21) has a spurious β; (3.24) F₂ should be pF₂; (3.36)
  drops a factor (1−β), which makes its printed sign wrong in some parameter regions; (3.41)'s
  numerator (γ−1)/q should be (γ−1)c/q; (3.54)'s limits should be 0 to T.
- **Ch 5, 7:** σ(c, z) for σ(s, z) (p. 132); (5.23) c for c(a); H(U/E) for H(U/W) (p. 173);
  (7.14) is a first-order approximation printed with "=".
- **Ch 8:** (8.28) q_a(c, a, θ) for q_a(s, a, θ); (8.33) drops a factor e^{−rt}p, without which
  (8.34) does not follow; "av/cu" for av/su (p. 199, twice).
- **Ch 9:** (9.57)–(9.58) miss the factor p on the β-term, so (9.58) as printed does not reduce
  to the no-policy wage (9.20); (9.65) mixes the differential dR with the levels F and H; "pT"
  for pF (p. 206).
- **Ch 1:** a cross-reference "(1.6)" for (1.5) and q(θ)(W−U) for θq(θ)(W−U) (p. 14).

**Claims false or not proved by the text's argument (≈7):**

- **Ch 5, p. 138:** equilibrium search intensity s rising in β is false in general equilibrium:
  with Cobb–Douglas matching s is hump-shaped in β, maximal at β = η. It holds at given θ.
  Uniqueness of the individual optimum and of the (s, θ) equilibrium needs σ_ss > 0, not the
  assumed σ_ss ≥ 0 (a linear cost gives a ray of equilibria or none).
- **Ch 6, p. 159:** a mean-preserving spread need not raise α^e (counterexample 0.900 → 0.762);
  the conclusion that θ and α_r rise still holds, via the integral form. "(6.34) is a vertical
  line" holds only at the crossing; wages higher in p ignores composition.
- **Ch 4, p. 117:** "e is lower at higher σ" and "G(S) − G(R) falls" do not follow from the
  text's argument for a general G.

These go into each project's `docs/corrections.md`, with Lean proofs of the corrected statements
and counterexamples where the printed one is false. For the Ch 4 claims the target is a proof
under a stated condition on G (for example uniform G) with the general claim recorded as open
or refuted, never a numerical check.

---

## 4. Decisions (settled by the user, 2026-11-29, as proposed)

1. **Repository:** inside `LeanEconomics/DynamicProgramming`, folder `Pissarides/`. *Proposed:
   yes.* The alternative is a separate repository; the dependence on AKMM, Miao and LS argues
   for the same one.
2. **Names:** library `PIS<Project>`, namespace `Pissarides.<Project>`, projects as in §2.
   *Proposed: yes.*
3. **Order:** book order Ch 1 → 9, **one chapter at a time** (your preference from LS). Ch 8
   needs Ch 1, 2 and 5–7; Ch 9 needs Ch 2 and 8. *Proposed: yes.*
4. **Continuous time.** *Proposed:* asset-value equations are proved as the stationary
   solutions of the Bellman/HJB relations (algebra), and the transition equations (u̇, the
   unemployment ODE) as genuine ODEs via `AKMM/ContinuousTime` and Mathlib's `HasDerivAt`. No
   general HJB theory.
5. **Out-of-steady-state dynamics** (§1.7, §2.5).
   - *Proposed in scope:* the Ch 1 saddle-path claim, that the only bounded solution of the
     unstable θ-ODE is the steady state, and the unique convergent u-path, by elementary ODE
     arguments using the triangular sign pattern (1.39).
   - *Proposed deferred:* the Ch 2 dynamics with a cross-sectional productivity distribution
     as state and the jump-variable claim the book only asserts. Its reduced-form claims
     (impact responses given the book's assertion) are formalised as stated.
6. **Optimal control without Pontryagin** (the large firm in Ch 3, the planner in Ch 8).
   *Proposed:* prove optimality by Mangasarian sufficiency (AKMM `mangasarian`, generalised to
   two states if needed) wherever the problem is concave. That covers §8.1 after the change of
   control v = θu, and the large firm. Where it is not concave (the §8.2 planner in (u, y)),
   prove that the book's conditions are the derivatives of the current-value Hamiltonian, and
   derive the efficiency results from them, recording that optimality itself is not proved.
   This is what LS Ch 29–30 did.
7. **Distributions.** *Proposed:* G as a probability measure on [0, 1] (or ℝ with support
   bounds) with Mathlib integrals; continuous densities only where the book differentiates under
   the integral (the Leibniz rule for Φ).
8. **The errors:** recorded in `docs/corrections.md`; nothing is sent to the author by the
   assistant. Citations: 2nd edition printed pages.
9. **Base branch:** stack on the unpushed Ljungqvist–Sargent tip (`6df6617`) so Pissarides can
   depend on `LjungqvistSargent/*`. If your HM + LS PR is merged first, branch from
   `origin/main` instead. *Proposed: stack on the LS tip (identical content either way).*

---

## 5. Plan

**Phase 0.** Create a DynamicProgramming worktree on branch `pis-scaffold` from the base of
decision 9. Add the `Pissarides/` folder, this proposal and a root README section. The work
directory `~/.cache/lean-builds/pis-work` (text already split, offset constant, `page.sh` in
place) gets the LS tooling: `newproject.sh`, `setup-fn.sh`, `mktask.sh`, `check.sh`,
`finish.sh`, `drop-deps.py`, `commit-chapter.py` and a common brief that stresses reading
formulas from page images. Then a stub co-import test.

**Then, one chapter at a time:**

1. Declare the dependencies and run the co-import test.
2. Run a chapter agent (one pass; Ch 2 may need a second pass for §2.3–2.5).
3. Run `verify.py`.
4. Drop unused dependencies and re-verify.
5. Commit on a stacked branch, with the README row, CI line and proposal status updated.

One Lean process at a time; ONE shared Mathlib. At the end, a sequential rebuild of all nine
projects.
