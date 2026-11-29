# Proposal: Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, in Lean

**Source.** Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th
edition, MIT Press, 2018. The book has 1,477 PDF pages and 31 chapters in seven parts:

- **I, Imperialism of recursive methods:** Ch 1.
- **II, Tools:** Ch 2–6 (time series, dynamic programming, practical DP, linear-quadratic DP,
  search).
- **III, Competitive equilibria and applications:** Ch 7–16 (recursive competitive equilibrium,
  complete markets, OLG, Ricardian equivalence, fiscal policy in a growth model, asset pricing
  theory and empirics, growth, optimal taxation with commitment).
- **IV, Savings problems and Bewley models:** Ch 17–18.
- **V, Recursive contracts:** Ch 19–26 (Stackelberg, Ramsey problems revisited, incentives and
  insurance, equilibrium without commitment, unemployment insurance, credible government
  policies, international trade).
- **VI, Classical monetary and labour economics:** Ch 27–31 (fiscal-monetary theories of
  inflation, credit and currency, equilibrium search and matching, matching mechanics,
  aggregate labour supply).
- **VII, Technical appendices:** A (functional analysis) and B (linear projections and hidden
  Markov models).

The PDF in `~/Dropbox/Papers_and_Textbooks/Various Textbooks/` has a text layer. PDF page =
printed page + 39 throughout. The true chapter start pages are in
`notes-LjungqvistSargent/chapter-pages.txt`. A separate solutions PDF (304 pages) exists, but its
text layer is garbled; it is not used. Citations give the 4th edition's section, equation
number and printed page. Nothing from the book is reproduced in the repository.

**Character.** Unlike Heer–Maußner, this is a theory book. It has about 60 numbered Theorem,
Proposition, Lemma or Definition lines and dense derivations. It also has **about 255
end-of-chapter exercises**, of which the surveys judge **about 243 to have analytic content**.
The overlap with libraries already in the repository is large:

- Miao, whose chapters on DP, LQ, Kalman, complete markets, OLG, incomplete markets, search,
  recursive contracts and dynamic games often follow Ljungqvist–Sargent closely.
- Sargent–Stachurski (job search, MDPs, LQ).
- Stokey–Lucas–Prescott.
- AKMM (consumption, fiscal policy, asset prices, money, matching, labour supply, Balasko–Shell).
- Heer–Maußner (linear algebra, QZ/Klein, Markov chains, VFI, Krusell–Smith).

The surveys tag each target REUSE or NEW accordingly.

**Surveys.** On 2026-11-25 five survey agents read every chapter, appendix and exercise. Their
notes are in `notes-LjungqvistSargent/survey_chNN.md` (plus `survey_appA.md` and
`survey_appB.md`), with `summary.tsv` and the check scripts in `scratch/`. Each note has a
section table, a formalisable inventory with reuse tags, the obstacles, an assessment of every
exercise, and the printed errors with the check behind each. They estimate **≈2,580 new
theorems** across 33 projects (31 chapters and 2 appendices), roughly half of them from the
exercises. They found **≈134 printed errors**, each checked by algebra, a script or a rendered
page.

**Target.** `LeanEconomics/DynamicProgramming`, in a top-level folder `LjungqvistSargent/`. It
sits alongside `AKMM/`, `HeerMaussner/` and the Miao, Stokey–Lucas–Prescott,
Sargent–Stachurski and Meyn–Tweedie projects, on which it depends.

Status: decisions settled by the user 2026-11-25 ("Yes, as proposed": every §4 item as proposed); Phase 0 scaffold done 2026-11-25; Projects done: A, B, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31. COMPLETE 2026-11-29: final sequential rebuild of all 33 projects passed (build, fresh source elaboration and axiom audits), 5,666 theorems.

---

## 1. Layout and conventions

The conventions are those of the AKMM and Heer–Maußner programmes:

- **Projects.** One Lean 4 / Mathlib v4.34.0 project per chapter, and one per appendix. Each
  has:
  - a README library map, `docs/source-map.md`, `docs/corrections.md` and `proof-manifest.json`;
  - the `scripts/verify.py` audit (build, fresh elaboration, axiom audit allowing only
    `propext`, `Classical.choice` and `Quot.sound`);
  - one CI matrix line and a row in the root README.
- **Folder, library and namespace:** `LjungqvistSargent/<Project>`, library `LS<Project>`,
  namespace `LS.<Project>` (decision 2).
- **Docstrings** cite the book, e.g. `/-- LS, (11.10.16), p. 425: ... -/`. The source map covers
  every numbered result, every numbered equation the text derives, every precise claim and
  every exercise, each either formalised or listed with a reason.
- **Corrections.** Where the book is false or imprecise as printed, the corrected statement is
  proved, with a Lean counterexample to the printed one where it is false. Exact-arithmetic
  slips in printed numbers get a `norm_num` theorem; anything needing a solver stays a note.
- **Non-vacuity.** No Prop-valued hypothesis structure without a proved concrete instance. This
  matters here, because the book often *assumes* regularity of value functions (decision 6).
- **Depend, not copy.** Lake `require` with `path` for projects in this repository and `git`
  pinned for the other LeanEconomics repositories, using the AKMM/HM tooling:
  - `newproject.sh` with a co-import test of all declared dependencies;
  - `drop-deps.py` for dependencies that end up unused;
  - `commit-chapter.py`;
  - ONE shared Mathlib, and never `lake update` against it.
- **Branches.** `ls-chNN-<name>`, stacked on the Heer–Maußner tip, which is not yet pushed, so
  the LS projects can depend on `HeerMaussner/*`. Commits only after `verify.py` passes; never
  pushed by the assistant. The programme runs in its own worktree of DynamicProgramming.

---

## 2. Projects

"Reuse" names the closest existing material:

- **Miao** = `EconomicDynamics/*`
- **SLP** = `RecursiveMethods/*`
- **SS** = Sargent–Stachurski `FiniteStates/*`, `GeneralStates/*`
- **MT** = Meyn–Tweedie
- **HM** = `HeerMaussner/*`
- **AKMM** = `AKMM/*`
- **LE** = the LeanEconomics research repository
- **ME** = MonetaryEconomics (Galí, Woodford, Cochrane)
- **EG** = EconomicGrowth

Counts are survey estimates of new theorems, including exercises.

| Ch | Project | Content | Est. | Exercises | Difficulty | Main reuse | Main obstacle |
| ---: | --- | --- | ---: | ---: | --- | --- | --- |
| A | `FunctionalAnalysis` | Metric and Banach spaces, contraction mapping, Blackwell's conditions, policy iteration, the McCall operator | 15 | – | low | Mathlib contraction; SLP MathematicalPreliminaries; SS RDP/ADP | that (C[0,1], d₂) is not complete |
| B | `LinearProjections` | Least-squares projection, hidden Markov models | 12 | – | low | Miao PartialInformation (HMChain, HMFilter); Mathlib projections | none |
| 1 | `Overview` | The value decomposition of history-dependent plans (1.4.6) and previews | 12 | – | low | AKMM Consumption, Miao CompleteMarkets | none |
| 2 | `TimeSeries` | Markov chains (Thms 2.2.1–2.2.3), ergodicity, linear stochastic difference equations, VAR moments, prediction, the Kalman filter, spectra, LQ permanent income | 150 | 28/30 | medium | SS MarkovDynamics; Miao ErgodicTheory, RationalExpectations, PartialInformation; AKMM RBC App 14.A (spectral inversion, Herglotz) | Wold decomposition and fundamentalness (§2.9) not in Mathlib |
| 3 | `DynamicProgramming` | Bellman equation, Brock–Mirman closed form, policy improvement (Ex 3.1) | 15 | 1/1 | low | SLP DeterministicDP; Miao InfiniteHorizonDP (weighted norms); HM BasicModels | unbounded log returns (reused) |
| 4 | `PracticalDP` | Discretisation, Howard's algorithm as Newton, modified policy iteration, polynomial approximation | 30 | – | low | SS MDP, Extensions PolicyIterationNewton; HM ValueFunctionIteration, FunctionApproximation | none |
| 5 | `LinearQuadraticDP` | Optimal linear regulator, Riccati equation, the symplectic matrix with P = V₂₁V₁₁⁻¹, discounting, policy iteration, the Kalman filter as dual | 75 | 14/14 | medium | Miao LinearQuadratic, PartialInformation (`kf_dual_T`); HM PerturbationTools/Solutions (Sylvester, Klein) | stable invariant subspace = graph of the stabilising Riccati solution |
| 6 | `SearchUnemployment` | McCall model, mean-preserving spreads, finite horizons, Jovanovic matching, firing, Burdett–Judd, unemployment insurance, lake model | 175 | 27/27 | medium | SS JobSearch, OptimalStopping; GeneralStates AdditionalApplications; AKMM FrictionalLaborMarkets; Miao Applications | Jovanovic needs a weighted-norm contraction; the Burdett–Judd no-atom lemma |
| 7 | `RecursiveEquilibriumI` | Rational-expectations equilibrium in an LQ industry, Markov perfect equilibrium | 45 | 7/7 | low–medium | Miao LinearQuadratic (Riccati, certainty equivalence) | Bellman ⇒ Euler + TVC with unbounded quadratic returns; coupled Riccati recursions |
| 8 | `CompleteMarkets` | Arrow–Debreu and sequential trading on event trees, Pareto problem, Markov case, asset pricing, Blume–Easley survival (App B), Beker–Chattopadhyay (App C) | 260 | 28/28 | medium (appendices medium–high) | Miao CompleteMarkets (`POEventTree`, `rd_first_welfare`, natural debt limit); Mathlib `klDiv`, strong law | infinite event trees; a.s. limits on S^ℕ |
| 9 | `OverlappingGenerations` | Endowment OLG, offer curves, Balasko–Shell, fiat money, Kareken–Wallace, the inflation-tax Laffer curve | 150 | 13/13 | low–medium | AKMM Welfare (`bs_balasko_shell`), Money (Kareken–Wallace); Miao OverlappingGenerations | conventions for p = ∞ |
| 10 | `RicardianEquivalence` | Borrowing limits, Ricardian propositions 1–2, examples | 30 | – | low | AKMM FiscalPolicy Ricardian; Miao `rm_ricardian`; Extensions EulerTransversality | tsum budget sets and no-Ponzi limits |
| 11 | `FiscalPoliciesGrowth` | The nonstochastic growth model with taxes, steady states and comparative statics, foreseen tax changes, the linearised solution with forward inversion | 170 | 15/20 | medium | Miao NeoclassicalGrowth §14.1.2; AKMM FiscalPolicy LongRun, DebtDynamics; Miao Blanchard–Kahn | weighted ℓ² and forward inversion of (1 − λ₁L); existence with distorting taxes is never proved by the book (decision 5) |
| 12 | `RecursiveEquilibriumII` | RCE with Arrow securities, the stochastic growth model, Appendix 12.A | 35 | – | medium | Miao CompleteMarkets, NeoclassicalGrowth; AKMM CompetitiveEquilibrium | household Bellman over (a, X); summability for the wealth identity |
| 13 | `AssetPricingTheory` | Lucas tree, Euler equations, bubbles, Modigliani–Miller, Ricardian equivalence, term structure, options, Harrison–Kreps | 85 | 5/5 | medium | AKMM AssetPrices; Miao BPBubbles, BPTree; SLP Blackwell | TVC tails on event trees; general bubbles need martingales |
| 14 | `AssetPricingEmpirics` | Hansen–Jagannathan bounds, the equity premium, risk sensitivity and robustness, Riesz representation, affine term structure (App C) | 110 | 23/24 | medium–high | Miao RecursiveUtility (`aa_multiplier_isLeast`), BPAssetPricing; Mathlib Riesz, `mgf_gaussianReal` | multivariate Gaussian change of measure and lognormal calculus |
| 15 | `EconomicGrowth` | Exogenous growth, AK, externalities, two sectors, expanding varieties | 55 | 6/6 | low–medium | EG SolowSwan, RCK; AKMM Growth (continuous-time analogues) | discrete-time TVC for each balanced growth path |
| 16 | `OptimalTaxation` | The Ramsey problem with commitment: the primal approach, zero capital tax (Chamley–Judd), incomplete markets (AMSS), Zhu, state-contingent debt | 140 | 13/13 | high | AKMM FiscalPolicy (Ramsey primal, time consistency); Miao RMFiscal; Mathlib martingales | infinite-horizon implementability on event trees; Zhu's ergodic assumption; AMSS Ψ → 0 (decision 5) |
| 17 | `SelfInsurance` | The savings problem, the supermartingale argument, c_t → ∞ at βR = 1, Chamberlain–Wilson | 45 | 5/5 | medium | Miao IncompleteMarkets `SIModel`; Mathlib submartingale convergence | a.s. divergence at βR = 1; Chamberlain–Wilson Prop 2 (decision 5) |
| 18 | `IncompleteMarkets` | Bewley models: Huggett, Aiyagari, fiat money, seigniorage, interest on currency | 35 | 7/7 | medium | Miao IncompleteMarkets (very heavy); LE Aiyagari | monotonicity of Ea(r; φ) in φ (decision 5) |
| 19 | `DynamicStackelberg` | Stackelberg problems by LQ, the forward solution, time inconsistency, discretion | 25 | 3/3 | medium | Miao LQ (`ls_riccati_main`), CPRamsey, CPSaddlePath, CPDiscretion | Riccati with the augmented jump variable |
| 20 | `RamseyRevisited` | The Lucas–Stokey and AMSS problems in recursive form | 20 | – | medium–high | LS Ch 16; Miao PARecEconomy | domain, concavity and differentiability of V(x) (decision 6) |
| 21 | `IncentivesInsurance` | Limited commitment, Thomas–Worrall, i.i.d. closed forms, hidden storage (Cole–Kocherlakota), Phelan–Townsend | 65 | 3/5 | high | Miao RecursiveContracts (LC*, Thomas–Worrall, `proposition_22_3_4`) | regularity of P(v) (decision 6) |
| 22 | `NoCommitment` | Two-sided lack of commitment, Kehoe–Levine and Alvarez–Jermann decentralisation | 60 | 5/5 | high | Miao one-sided templates; Blackwell; Markov chains | regularity of the frontiers Q_s; infinite-dimensional decentralisation (decision 5) |
| 23 | `UnemploymentInsurance` | Shavell–Weiss and Hopenhayn–Nicolini, hidden effort, taxes after employment | 35 | 5/6 | medium | Miao HA*; SS job search | strict convexity and C¹ of C(V); the first-order approach (decision 6) |
| 24 | `CredibleGovernmentI` | APS: self-generation, the largest fixed point, Nash reversion, stick and carrot, Ramsey outcomes | 30 | 3/3 | medium | Miao DynamicGames / §21.4 CG* (APS in this form) | example-specific constructions; corrected Definition 12 |
| 25 | `CredibleGovernmentII` | Chang's recursive representation, sustainable plans | 40 | – | medium | Miao DynamicGames APS | APS with Chang's Euler inequality; compactness |
| 26 | `InternationalTrade` | Bond–Park tariffs; Atkeson's international lending with moral hazard | 80 | 2/2 | medium | Miao RecursiveContracts, DynamicGames | Atkeson's non-contraction fixed point; the first-order approach |
| 27 | `FiscalMonetaryInflation` | Unpleasant arithmetic, the inflation-tax Laffer curve, the Friedman rule (Correia–Teles), credibility of the Friedman rule, FTPL | 100 | 8/8 | medium | AKMM Money; ME Cochrane FTPL; Miao CGBarroGordon | Ramsey conditions on sequence spaces; credibility as SPE |
| 28 | `CreditCurrency` | Townsend turnpike, Bewley–Townsend credit and currency, commodity money | 125 | 11/11 | low–medium | Miao Complete/IncompleteMarkets; AKMM Money; Extensions EulerTransversality | optimality of periodic allocations with m ≥ 0 |
| 29 | `SearchMatchingLotteries` | Lucas–Prescott islands, Mortensen–Pissarides, Hosios, layoff taxes, Kiyotaki–Wright, lotteries | 165 | 11/11 | medium | Miao SearchAndMatching (`dm_hosios`); AKMM FrictionalLaborMarkets, IndivisibleLabor | the island functional equation and uniqueness of its stationary distribution |
| 30 | `MatchingMechanics` | Elasticities of matching models, the fundamental surplus, directed search, OLG matching | 85 | – | medium–low | AKMM/Miao steady states and Hosios | implicit differentiation; existence of tightness as a fixed point |
| 31 | `AggregateLaborSupply` | Indivisible labour, lotteries vs time averaging, Rogerson–Wallenius, Krusell et al. | 105 | 4 verify items | medium | AKMM IndivisibleLabor (`il_lottery`, `il_ljungqvist_sargent`) | continuous-time indivisible labour (by Jensen, no Pontryagin); verification for unbounded log returns |
| | | **Total** | **≈2,580** | **≈243 analytic** | | | |

---

## 3. What the surveys found in the text

There are ≈134 printed errors, each with its check in the chapter survey. A selection:

- **Ch 2:** in Ex 2.27e the stochastic discount factor signs are swapped (0.9447 vs 0.9553);
  footnote 30 should read u‴ > 0; Theorem 2.2.3's limit is undefined for periodic chains.
- **Ch 4–5:** p(a) = 1 − exp(ra) should be 1 − exp(−ra); the W₁₂,ₜ recursion on p. 140 is wrong
  for t ≥ 3; (5.6.3b) is missing a transpose; in Ex 5.9, βγ(1−δ) = 1 should be
  β(γ+1−δ) = 1.
- **Ch 6:** footnote 15's integration limit is wrong; Blackwell's conditions are invoked for an
  unbounded V; "positive serial correlation" is not enough for the reservation-wage form (Ex
  6.25's matrix is a counterexample).
- **Ch 8:** twelve index and endowment slips, e.g. Q₁(s₂=0 | s₁=0) where s₁ = 1 is meant.
- **Ch 9:** in Example 5 the tail is not unboundedly negative; "if one solution, at least two"
  fails at the peak of the Laffer curve.
- **Ch 11:** (11.10.16) is wrong (λ₂ → ∞ as printed; the corrected form matches the exact stable
  root to four decimals); the consumption-tax ratio in (11.13.10)–(11.13.11) is inverted.
- **Ch 12:** "Harrod-neutral" should be Hicks-neutral; the RCE prices drop s; the signs in
  (12.A.4)–(12.A.5) are wrong.
- **Ch 14:** four entries of Table 14.2.1 are ten times too large; the Riesz proof has the wrong
  normalisation; in Appendix C, A_o has eigenvalue 1, contrary to the text.
- **Ch 16:** the steady-state debt βg/(β−1) should be g/(β−1); the p. 725 verification drops
  nₜ twice.
- **Ch 20:** the envelope sign in (20.2.15)–(20.2.20) should be V_x = −Φ.
- **Ch 21–22:** K*ₜ has R^{t−1} for R^{t−j}; footnote 8 is missing a ½; footnote 14's
  risk-free rate does not follow from (22.15.3).
- **Ch 24:** the "if" direction of Definition 12 is false; the stick-and-carrot construction
  omits the carrot's incentive constraint; the Nash-reversion δ cutoff should be 0.2647, not
  0.2194.
- **Ch 26–28:** the (26.A.2) placement is wrong and the appendix FOC inequality is reversed;
  the sign in (27.5.14b) is wrong; the money-demand slope claims in Ch 28 are reversed, and
  Fig 28.7.3 is mislabelled (δ = 2 for δ = 1/2).
- **Ch 30–31:** the directed-search planner FOC has a wrong sign; (31.8.5) uses the marginal
  products of K^αL^{1−α} for F = L^αK^{1−α}.

These go into each project's `docs/corrections.md`, with Lean proofs of the corrected
statements and counterexamples where the printed one is false.

---

## 4. Decisions (settled by the user, 2026-11-25, as proposed)

1. **Repository:** inside `LeanEconomics/DynamicProgramming`, folder `LjungqvistSargent/`.
   *Proposed: yes.* The CI matrix would grow to about 160 projects; one project per line keeps
   merges clean.
2. **Names:** library `LS<Project>`, namespace `LS.<Project>`, project names as in §2.
   Appendices are projects `FunctionalAnalysis` and `LinearProjections`, and Chapter 1 is a
   small project of its own. *Proposed: yes.*
3. **Exercises:** formalise the analytic parts of all ≈243 analytic exercises (in each chapter's
   `Exercises.lean`, names `exercise_N_k_*`) and list the computational ones. *Proposed: yes.*
   This is about half the volume.
4. **Order:** the two appendices first (Ch 3 needs A, Ch 2 and 5 need B), then book order
   Ch 1 → 31, two chapters at a time where neither imports the other. *Proposed: yes.*
5. **Beyond-the-text results** the book uses or cites without proof.
   - *Proposed in scope*, each a moderate, reusable piece:
     - P = V₂₁V₁₁⁻¹ (the stable subspace of the symplectic matrix is the graph of the
       stabilising Riccati solution, Ch 5);
     - a weighted-norm contraction for unbounded search problems (Jovanovic, Ch 6);
     - a.s. divergence of consumption at βR = 1 (Ch 17–18, by martingale convergence);
     - spectral inversion for absolutely summable covariograms (reusing AKMM's Herglotz work,
       Ch 2);
     - the forward-inversion uniqueness of the linearised solution in weighted ℓ² (Ch 11);
     - a verification theorem for unbounded log returns (Ch 31);
     - existence and monotonicity in the Lucas–Prescott island model (Ch 29).
   - *Proposed: list as deferred:*
     - the Wold decomposition and fundamentalness (Ch 2);
     - existence of equilibrium with distorting taxes (Ch 11);
     - Zhu's Proposition 2 without its ergodicity assumption, and AMSS Ψ → 0 (Ch 16, 20);
     - Chamberlain–Wilson Proposition 2 for general endowments (Ch 17);
     - monotonicity of Ea(r; φ) in the debt limit (Ch 18);
     - the Kehoe–Levine and Alvarez–Jermann decentralisations (Ch 22);
     - the exact lowest δ in Ex 24.2(l).
6. **Value-function regularity the book assumes** (concavity and differentiability of P(v) in
   Ch 21, of the frontiers Q_s in Ch 22, of C(V) in Ch 23, of V(x) in Ch 20). *Proposed:* prove
   it where a library route exists (Miao's limited-commitment results for Ch 21; the
   Benveniste–Scheinkman pattern used in HM Ch 11). Elsewhere, state the book's results under
   an explicit regularity hypothesis *with a proved instance* (a closed-form case), as the
   non-vacuity rule requires, and record the assumption in the corrections.
7. **Event trees and infinite histories.** *Proposed:* finite-state Markov event trees with
   sums over histories for the equilibrium chapters; almost-sure results (Blume–Easley,
   self-insurance divergence, bubbles) on the path space via Mathlib's measure theory
   (`Measure.pi` or trajectory kernels, martingale convergence).
8. **Continuous time** (parts of Ch 31). *Proposed:* follow the book, using its Jensen route,
   not Pontryagin.
9. **Numerical misprints:** recorded in `docs/corrections.md`, with `norm_num` only for exact
   arithmetic on the book's printed inputs. *Proposed: as for HM.*
10. **The errors:** recorded in `docs/corrections.md`; nothing is sent to the authors by the
    assistant.
11. **Citations:** 4th edition (2018) printed pages.
12. **Base branch:** stack on the unpushed Heer–Maußner tip (`75f0d4c`, on
    `hm-ch06-simulation-methods`) so the LS projects can depend on `HeerMaussner/*`. The
    alternative is to wait until you push and merge HM, then branch from `origin/main`.
    *Proposed: stack on the HM tip.*

---

## 5. Plan

**Phase 0.** Create a new DynamicProgramming worktree on branch `ls-scaffold` from the base of
decision 12. Add the `LjungqvistSargent/` folder, this proposal and a root README section. The
work directory `~/.cache/lean-builds/ls-work` (text already split; offset constant) gets the
tooling adapted from HM: `page.sh`, `newproject.sh`, `setup-fn.sh`, `mktask.sh`,
`drop-deps.py`, `commit-chapter.py` and a common brief. Then a stub co-import test.

**Then, two chapters at a time:**

1. Declare the dependencies and run the co-import test.
2. Run a chapter agent. The big chapters (8, 6, 11, 9, 2, 29, 16, 31) get a coordinator with
   sequential section helpers, since transcripts get large; exercises can be their own pass.
3. Run `verify.py`.
4. Drop unused dependencies and re-verify.
5. Commit on a stacked branch, with the README row, CI line and proposal status updated.

At most two Lean processes at a time; ONE shared Mathlib.

**Scale.** ≈2,580 new theorems by survey count. HM came out at about 2× its survey estimate and
AKMM at 3×, so expect 4,000–6,000. Chapters 8, 6, 11, 29, 9, 2, 16, 28 and 14 are the largest.
This is roughly twice HM's size and comparable to MWG.
