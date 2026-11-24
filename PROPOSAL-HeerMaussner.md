# Proposal: Heer and Maußner, *Dynamic General Equilibrium Modeling*, in Lean

**Source.** Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition, Springer Texts in Business and Economics,
2024 (ISBN 978-3-031-51681-8). The book has 943 PDF pages and 16 chapters in three parts:

- **I, Representative agent models:** Ch 1 basic models; Ch 2–4 perturbation; Ch 5 weighted
  residuals; Ch 6 simulation-based methods; Ch 7 discrete-state value function iteration.
- **II, Heterogeneous agent models:** Ch 8 stationary distributions; Ch 9 dynamics of the
  distribution and Krusell–Smith; Ch 10 OLG with perfect foresight; Ch 11 OLG with uncertainty.
- **III, Numerical methods:** Ch 12 linear algebra; Ch 13 function approximation; Ch 14
  differentiation and integration; Ch 15 nonlinear equations and optimisation; Ch 16 difference
  equations and stochastic processes.

Each chapter's appendices (A.1–A.13) come at its end. The PDF in
`~/Dropbox/Papers_and_Textbooks/Various Textbooks/` has a text layer. The PDF page offset is not
constant: PDF = printed + 40 in Ch 1, falling to +31 by Ch 16. The true chapter start pages are
listed in `notes-HeerMaussner/` (see §5). Citations give the 3rd edition's section, equation
number and printed page. Nothing from the book is reproduced in the repository.

**Character.** This is a computational book, even more than AKMM. It has about 17 numbered
Theorem, Proposition, Lemma or Definition lines in total, many algorithms, and many calibrated
numbers, tables and simulations. There are 53 end-of-chapter Problems, all in Ch 1–11; Part III
has none. The mathematical content is of three kinds:

1. **Economics derivations:** first-order conditions, Euler equations, steady states, closed
   forms, Gorman aggregation, Calvo price and wage Phillips curves, accidental bequests, and the
   OLG accounting identities.
2. **Mathematics behind the methods:** Blanchard–Kahn/Klein solutions by QZ, the coefficient
   equations of second- and third-order perturbation (Sylvester equations), projection and
   collocation, Chebyshev and orthogonal-polynomial facts, interpolation and quadrature,
   Tauchen/Rouwenhorst moments, the HP filter, and Markov-chain stationary distributions.
3. **Correctness and convergence claims for the algorithms,** stated as theorems about the
   algorithm as a mathematical map: VI contraction and stopping rules, policy iteration,
   bisection, Newton, golden-section search, the Trick–Zin linear-programming characterisation,
   and the Krusell–Smith update.

Numbers, tables, timings, figures and code are listed as not formalised.

**Surveys.** On 2026-11-24 four survey agents read every chapter, appendix and Problem. Their
notes are in `notes-HeerMaussner/survey_chNN.md`, with `notes-HeerMaussner/summary.tsv` and the
check scripts in `notes-HeerMaussner/scratch/`. Each note has a section table, a formalisable
inventory with reuse tags, the obstacles, an assessment of each Problem, and the printed errors
with the check behind each. They estimate **≈1,140 new theorems** across 16 chapter projects
and found **≈127 substantive printed errors**, plus about 40 minor slips. The AKMM surveys
estimated 1,014 theorems and the book came out at 3,114, so ≈1,140 is likely an underestimate
by a similar factor.

**Target.** `LeanEconomics/DynamicProgramming`, in a top-level folder `HeerMaussner/`. It sits
alongside `AKMM/` and the Miao (`EconomicDynamics/`), Stokey–Lucas–Prescott, Sargent–Stachurski
and Meyn–Tweedie projects, on which it depends heavily.

Status: decisions settled by the user 2026-11-25 ("Yes, as proposed": every §4 item as proposed); Phase 0 scaffold done 2026-11-25; all 16 chapters done 2026-11-25 (2,233 theorems; Part III first, then Chapters 1–11, on stacked branches from `hm-ch12-linear-algebra` to `hm-ch06-simulation-methods`). Items listed as beyond the text, deferred (decision 5) are in each project's source map.

---

## 1. Layout and conventions

The conventions are those of the AKMM programme:

- **Projects.** One independent Lean 4 / Mathlib v4.34.0 project per chapter, built one chapter
  at a time. Each project has:
  - a README library map, `docs/source-map.md`, `docs/corrections.md` and `proof-manifest.json`;
  - the `scripts/verify.py` audit: build, fresh concatenated elaboration, and an axiom audit
    allowing only `propext`, `Classical.choice` and `Quot.sound`;
  - one CI matrix line (one project per line) and a row in the root README.
- **Folder, library and namespace:** `HeerMaussner/<Project>`, library `HM<Project>`, namespace
  `HM.<Project>` (decision 2).
- **Docstrings** cite the book, e.g. `/-- HM, (5.31d), p. 270: ... -/`. The source map covers
  every numbered result, every numbered equation the text derives, every precise claim and
  every Problem, each either formalised or listed with a reason.
- **Algorithms.** An algorithm is formalised as a function on the mathematical objects (grids,
  matrices, coefficient vectors, functions), and its claimed property is proved: fixed point,
  convergence, error bound, exactness, or termination. Running times, accuracy tables and
  simulated moments are not formalised.
- **Corrections.** Where the book is false or imprecise as printed, the corrected statement is
  proved, with a Lean counterexample to the printed one where it is false. Exact-arithmetic
  slips in printed numbers go in `docs/corrections.md` and get a `norm_num` theorem where the
  check is exact arithmetic on the book's own inputs (decision 7).
- **Non-vacuity.** No Prop-valued hypothesis structure without a proved concrete instance.
- **Depend, not copy.** Lake `require` with `path` for projects in this repository (Miao,
  SLP, Sargent–Stachurski, Meyn–Tweedie, Extensions, AKMM, earlier HM chapters), and `git`
  pinned to a commit for the other LeanEconomics repositories (EconomicGrowth,
  InternationalEconomics, MonetaryEconomics, LeanEconomics). The AKMM setup is reused unchanged:
  `newproject.sh`, `commit-chapter.py`, per-package symlinks to the ONE shared Mathlib, hand-made
  manifest entries, and never `lake update` against the shared packages.
- **Branches.** `hm-chNN-<name>`, stacked; committed only after `verify.py` passes; never pushed
  by the assistant. The programme runs in its own worktree of DynamicProgramming cut from
  `origin/main` (which now holds AKMM).

---

## 2. Chapter projects

"Reuse" names the closest existing material:

- **Miao** = `EconomicDynamics/*`
- **SLP** = `RecursiveMethods/*`
- **SS** = Sargent–Stachurski `FiniteStates/*`, `GeneralStates/*`
- **MT** = Meyn–Tweedie
- **AKMM** = `AKMM/*`
- **LE** = the LeanEconomics research repository
- **IE** = InternationalEconomics
- **ME** = MonetaryEconomics

Counts are survey estimates of new theorems.

| Ch | Project | Content to formalise | Est. | Difficulty | Reuse | Main obstacle |
| ---: | --- | --- | ---: | --- | --- | --- |
| 1 | `BasicModels` | Finite- and infinite-horizon Ramsey model (boundedness, phase diagram, convergence), stochastic Ramsey model, the benchmark business cycle model (FOCs, steady state, decentralisation), risk-aversion and Frisch elasticities (Swanson), A.1 closed form, A.2 restrictions on technology and preferences | 85 | low–medium | SLP DeterministicDP, StochasticDP; Extensions/EulerTransversality; AKMM DynamicOptimization, LaborSupply; Miao NeoclassicalGrowth | KKT with Slater not in Mathlib (use concavity sufficiency); A.2 functional equations |
| 2 | `PerturbationTools` | Linear-quadratic approximation and the stochastic LQ problem (A.3 Riccati), the canonical model (2.21), third moments, the derivative layouts and higher-order chain rules (2.34)–(2.38), A.4 third-order effects | 60 | medium | Mathlib Taylor, IFT, Kronecker; Miao LinearQuadratic, RationalExpectations | higher-order matrix chain rules in Kronecker/vec layouts |
| 3 | `PerturbationSolutions` | First-order solution by QZ (Blanchard–Kahn/Klein), the second- and third-order coefficient equations as Sylvester equations and their solvability, state-dependent uncertainty and the perturbation parameter (A.5, A.6) | 60 | high | Miao DifferenceEquations (complex QZ, Klein), RationalExpectations | QZ eigenvalue reordering and uniqueness of the deflating subspace; Sylvester solvability through Kronecker spectra |
| 4 | `PerturbationApplications` | Euler-residual and second-moment evaluation (spectra, HP gain, the bias formula (4.27)), pruning, the time-to-build model, the New Keynesian model (CES demand A.7, price and wage Phillips curves A.8–A.9, steady state, real frictions) | 110 | medium | AKMM RealBusinessCycles App 14.A, NominalFrictions; Miao NewKeynesian, RationalExpectations (Lyapunov); ME Galí/Woodford | stationarity of pruned 2nd/3rd-order systems; long NK algebra |
| 5 | `WeightedResiduals` | Projection, Galerkin, collocation and least squares as residual conditions; Chebyshev bases; the benchmark model; the search-and-matching model (Nash wage, matching function); the rare-disaster model (Epstein–Zin SDF, riskless rate, equity premium) | 95 | low–medium | Miao NumericalMethods (Gauss–Chebyshev, Gauss–Hermite, projection = collocation), SearchAndMatching, RecursiveUtility; AKMM FrictionalLaborMarkets, AssetPrices | weighted-L² completeness of Chebyshev polynomials; Smolyak bases |
| 6 | `SimulationMethods` | Finite-horizon Ramsey Euler conditions, the extended path method, parameterised expectations, genetic search (as definitions), the small open economy (no-Ponzi, debt-elastic rate), the limited-participation model | 70 | low–medium (turnpike high) | SLP DeterministicDynamics; IE SmallOpenEconomyDynamics; MT LimitTheorems; AKMM Money | turnpike theorem behind the extended path (decision 5) |
| 7 | `ValueFunctionIteration` | Discrete-grid VI (contraction, stopping rule, bounds on the policy), policy iteration, modified PI, the Trick–Zin LP characterisation, binary search on monotone policies, interpolation between grid points, stochastic VI with Tauchen/Rouwenhorst, irreversible investment | 45 | low–medium | SS FiniteStates MDP (HPI, OPI); AKMM ComputationalTools; Miao NumericalMethods (`np_pfi_newton`, `np_mpi`); Extensions PolicyIterationNewton, MonotonePolicies | none serious; the LP characterisation and a correct grid binary-search lemma are new |
| 8 | `StationaryDistributions` | Gorman preferences and aggregation, the Aiyagari/Huggett stationary equilibrium, the distribution via CDFs and inverse policies, Monte Carlo/histogram methods as maps, the risk-free rate in the exchange economy, heterogeneous productivity and Gini/Lorenz | 60 | medium | LE Aiyagari, Huggett; Miao IncompleteMarkets; Extensions StationaryDistributions; SS MarkovDynamics; AKMM Inequality | distribution as state (generalised inverses of monotone policies); Gorman with infinite horizon |
| 9 | `DistributionDynamics` | Transition dynamics as a map on distributions and the shooting fixed point, the Krusell–Smith update (OLS on a fixed simulated panel), the KS employment chain, the storage and intermediation economies | 40 | medium | Miao BWKrusellSmith; AKMM ValueIteration, Rouwenhorst, Inequality; LE Distribution; Miao ChainStationary | distribution-valued state; KS fixed point defined only on a simulated path; matrix roots P^{1/40} |
| 10 | `OLGPerfectForesight` | Household problem with survival, the steady state (exogenous labour as a linear system), the Laffer curve, aggregation and Walras' law, the transition path, the demographic transition (age shares, dependency ratio), A.10 accidental bequests, the Boppart–Krusell rates | 45 | low–medium | Miao OverlappingGenerations; AKMM FiscalPolicy (Laffer, OLGPensions), ComputationalTools; Miao FiniteHorizonDP | index bookkeeping over age × time × type; existence of steady state/transition is never claimed |
| 11 | `OLGUncertainty` | OLG with idiosyncratic productivity (Tauchen grid, earnings history, pensions), A.11 stationary DP, A.12 FOCs, A.13 AR(1) parameters, OLG with aggregate uncertainty and its Krusell–Smith fixed point | 40 | medium | HM Ch 10; LE Tauchen; AKMM Inequality; Miao BWKrusellSmith, Blanchard–Kahn | differentiability of the value function in (a, x) under a borrowing limit (Benveniste–Scheinkman, not given in the book) |
| 12 | `LinearAlgebra` | Norms, partitioned inverses, quadratic forms and definiteness, eigenvalues, LU, Cholesky, QR, Schur and QZ, SVD, Jordan form, Kronecker and vec | 45 | medium | Mathlib Kronecker/vec, Schur complements, spectral theorem, LDL; Miao QZ; AKMM Cholesky | Jordan normal form and matrix SVD not in Mathlib |
| 13 | `FunctionApproximation` | Function spaces, Taylor, IFT, Lagrange interpolation and its error, splines, orthogonal polynomials (Thm 13.7.1 Erdős–Turán), Chebyshev polynomials (zeros, extrema, discrete orthogonality, Clenshaw, regression), tensor and Smolyak grids, neural networks (as definitions) | 70 | medium–high | Mathlib Chebyshev, Lagrange, Weierstrass, Taylor, IFT; Miao NumericalMethods (splines, discrete orthogonality, truncation bound) | interpolation-error formula; Erdős–Turán; Smolyak exactness |
| 14 | `DifferentiationIntegration` | Finite-difference error orders, Richardson extrapolation, Newton–Cotes and Gaussian quadrature (exactness, nodes as orthogonal-polynomial zeros), Gauss–Hermite expectations, monomial rules for multivariate normals | 60 | medium | Mathlib Chebyshev–Gauss, trapezoid error, change of variables, multivariateGaussian; Miao Gauss-rule exactness | no general Gaussian quadrature theory or remainders; Golub–Welsch |
| 15 | `NonlinearEquations` | Stopping criteria, bisection, Newton–Raphson and modified Newton, secant, fixed-point/Gauss–Seidel iteration, multivariate Newton, Broyden, dogleg/trust region, golden-section, Nelder–Mead and BFGS (as definitions), genetic algorithms | 75 | high | AKMM ComputationalTools (bisection, scalar Newton, golden section); Mathlib contraction bounds, goldenRatio | multivariate Newton, Broyden/BFGS superlinear convergence (Dennis–Moré), line-search global convergence |
| 16 | `DifferenceEquations` | Linear difference equations and stability, Hartman–Grobman and the stable/unstable manifolds, stochastic processes (stationarity, AR/VAR moments), Markov chains (stationary distributions, ergodicity, Tauchen, Rouwenhorst), linear filters and the HP filter | 80 (≈30 without HG/manifold) | high (low–medium otherwise) | Miao DifferenceEquations, VARMoments, ChainStationary, ErgodicTheory; SS PositiveChains, Tauchen; AKMM Rouwenhorst, HPFilter | Hartman–Grobman and the C¹ stable manifold theorem are absent from Mathlib (decision 5) |
| | | **Total** | **≈1,140** | | | |

Problems: 38 of the 53 end-of-chapter Problems have analytic content (the rest are "compute X").
They go into the chapter projects as `Problems.lean` (decision 3).

---

## 3. What the surveys found in the text

There are ≈127 substantive printed errors, each with its check in the chapter survey. A
selection:

- **Ch 1:** the Antony–Maußner savings rate (p. 23) has δ and 1−δ swapped; (1.54) swaps w and r.
- **Ch 2:** the A.3 Riccati equation prints +DᵀCᵀD for −.
- **Ch 3:** (3.22) prints RΦ for ΦR, and the MATLAB call is wrong; (3.25) has a sign slip.
  The solvability argument for the row-by-row recursion (3.29) is insufficient as stated.
- **Ch 4:** the bias formula (4.27) has the wrong weights, and the "grand means remove the
  bias" claim is false with the book's divisor. "The capital–labour ratio rises with the
  markup" is false (it falls). (4.77b), (4.78q) and (4.78x) are each missing a factor.
  A.8 uses 1−ϕ for ϕ.
- **Ch 5:** the matching-function exponent (5.31d) is 1/τ, not 1−τ (only that reproduces
  τ = 1.2897). The rare-disaster riskless-rate claim is wrong: the drop also appears
  deterministically.
- **Ch 6:** the Step 2.2 system of Algorithm 6.2.1 is not square unless n(x) = n(y).
- **Ch 7:** v¹ = [I−βQ¹]u¹ lacks the inverse, and the grid-width ratio uses √(1−ρ) for
  √(1−ρ²). Algorithm 7.2.1 (binary search) never terminates for n ≤ 3.
- **Ch 8:** "the interest rate is always larger" should be "smaller". The reported Example
  8.4.1 equilibrium has β(1+(1−τ)r) > 1, a truncation artefact. π(ε₂|0) disagrees with its
  matrix.
- **Ch 9:** in the Krusell–Smith employment matrix one row sums to 1.0073. The steady-state
  Euler equation is printed as 1/β − δ.
- **Ch 10:** (10.41d) should have (R^b − (1+g_A)(1+n))B̃. The βφ^s claim compares the wrong
  quantities.
- **Ch 11:** the Tauchen half-width is σ_ξ/√(1−ρ²), and ν(θ) uses a variance as a standard
  deviation. The bequest sum (11.21) starts at s = 2.
- **Ch 12:** the partitioned-inverse formulas (12.13)–(12.14) are wrong. "B′B is positive
  definite" holds only up to semidefinite. "Full rank ⇒ LU exists" fails without pivoting.
- **Ch 13:** both the Chebyshev evaluation algorithm (13.8.2) and Clenshaw (13.8.3) are wrong
  as printed: at K = 2 Clenshaw returns γ₀ − γ₂ for every z. (13.4) defines the L² norm
  wrongly.
- **Ch 14:** the monomial rules (14.27), (14.38) and (14.41) have wrong constants (π^{−n/2} vs
  (2π)^{−n/2}, the node, and (n−2) vs (n−2)²).
- **Ch 15:** the linear-crossover child uses 2/3 for 3/2. Bisection uniqueness needs strict
  monotonicity. The second-order condition is misstated.
- **Ch 16:** Rouwenhorst Step 1 drops √(n−1), so the chain variance is σ²/(n−1). The rank
  argument for I−P′ is false (P = I). The HP matrix is pentadiagonal, not tridiagonal.

These go into each project's `docs/corrections.md`, with Lean proofs of the corrected
statements and counterexamples where the printed one is false.

---

## 4. Decisions (settled by the user, 2026-11-25, as proposed)

1. **Repository:** inside `LeanEconomics/DynamicProgramming`, folder `HeerMaussner/` (as you
   said). *Proposed: yes.*
2. **Names:** folder `HeerMaussner/<Project>`, library `HM<Project>`, namespace
   `HM.<Project>`, with project names as in §2. *Proposed: yes.*
3. **Problems:** formalise the analytic parts of the 38 Problems with analytic content, and
   list the 15 purely computational ones. *Proposed: yes (all A–C, as for MWG).*
4. **Order.** Part I uses Part III's tools: Chebyshev and quadrature in Ch 5, QZ in Ch 3,
   Newton in Ch 5–11, Markov chains in Ch 7–11. *Proposed:* do **Part III first (Ch 12 → 16),
   then Ch 1 → 11**, so that each chapter can depend on the tool chapters instead of proving
   tools inline. The alternative is book order, with tools proved where first used and moved
   later.
5. **Beyond-the-text results** the book uses but does not prove. Which are in scope?
   - (a) QZ eigenvalue reordering and uniqueness of the stable solution (Ch 3, 12)
   - (b) Jordan normal form and matrix SVD (Ch 12)
   - (c) Hartman–Grobman and the C¹ stable manifold theorem (Ch 16; ≈50 theorems)
   - (d) the turnpike theorem justifying the extended path method (Ch 6)
   - (e) multivariate Newton local convergence, Broyden/BFGS superlinear convergence (Ch 15)
   - (f) Erdős–Turán (Thm 13.7.1), the interpolation-error formula, general Gaussian
     quadrature with remainders (Ch 13–14)
   - (g) stationarity of pruned second- and third-order systems (Ch 4)
   - (h) KKT with Slater (Ch 1)
   - (i) existence of OLG steady states and transition paths (Ch 10–11; not claimed by the
     book)

   *Proposed:*
   - **In:** (a), (e) local Newton, (f) interpolation error and Gaussian quadrature, and
     (g). Each is a reusable library piece that a later chapter needs.
   - **First pass, list and decide later (like AKMM Phase 2):** (b), (c), (d), (e)
     superlinear, Erdős–Turán, (h) and (i).
6. **Algorithms with no convergence claim** (genetic search, Nelder–Mead, simulated
   annealing, neural networks, parameterised expectations). *Proposed:* formalise them as
   definitions, prove the elementary properties the text states (e.g. that crossover preserves
   bounds), and record that no convergence claim exists.
7. **Numerical misprints** (e.g. 0.885 vs 0.858, C = 0.4134 vs 0.4314, a Markov row summing to
   1.0073). *Proposed:* record all of them in `docs/corrections.md`. Prove one by `norm_num`
   only where it is exact arithmetic on the book's own printed inputs. Anything that needs a
   simulation or a solver stays a note with the survey's script as the source.
8. **Krusell–Smith (Ch 9, 11).** *Proposed:* state the KS "equilibrium" as the book defines
   it, a fixed point of the update for a fixed simulated shock path; prove the update
   properties (OLS exactness, fixed point ⇒ consistency on that path); and link to the LE
   Krusell–Smith existence programme without importing its heavy machinery.
9. **The errors:** recorded in `docs/corrections.md`. Nothing is sent to the authors by the
   assistant.
10. **Citations:** 3rd edition (2024) printed pages.

---

## 5. Plan

**Phase 0.** Create a new DynamicProgramming worktree from `origin/main`, branch `hm-scaffold`.
Add the `HeerMaussner/` folder, this proposal, a root README section, and the work directory
`~/.cache/lean-builds/hm-work`. The work directory holds:

- the per-chapter text at true chapter boundaries (`textfix/chNN.txt`, PDF start pages 43,
  118, 157, 193, 269, 349, 407, 449, 521, 579, 662, 761, 780, 823, 842, 878);
- `page.sh`, which converts printed to PDF pages using the drifting offset;
- `newproject.sh` and `commit-chapter.py`, adapted from AKMM;
- a common brief.

**Then, one chapter at a time:**

1. A base project with its dependencies declared.
2. A chapter agent, or a coordinator with sequential section helpers for the large chapters
   (4, 5, 1, 16). Agents write modules to disk early.
3. A closer pass for open items.
4. Verification in the real project.
5. A commit on a stacked branch, with the README row, CI line and proposal status updated.

At most two Lean processes at a time. ONE shared Mathlib.

**Scale.** ≈1,140 new theorems by survey count, likely 2–3× that in practice. Ch 4, 5, 16, 15
and 1 are the largest.
