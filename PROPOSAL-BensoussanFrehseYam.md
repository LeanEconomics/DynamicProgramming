# Proposal: Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field Type Control Theory*, in Lean

**Source.** Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type
Control Theory*, SpringerBriefs in Mathematics, Springer, 2013. 132 PDF pages, 10 chapters
(printed pp. 1–124):

1. Introduction (narrative).
2. General presentation: the model, the mean field game (MFG) and the mean field type control
   (MFTC) problem.
3. Mean field games: the HJB–Fokker–Planck (HJB-FP) system, the stochastic maximum principle.
4. Mean field type control: HJB-FP, other approaches, the maximum principle, time inconsistency.
5. Approximation of Nash games with N players.
6. Linear–quadratic models: MFG, MFTC, mean–variance, N-player approximation.
7. Stationary problems.
8. Different populations: multiclass agents, a major player (general and LQ).
9. Nash differential games with mean field effect.
10. Analytic techniques: a priori estimates (L∞, W^{1,2}, C^α, W^{2,p}) and existence.

The PDF has a text layer; the math is partly garbled, so formulas are read from page images.
The PDF offset drifts with blank pages (printed + 11 at the start down to printed + 4 in
Ch 10); `mfg-work/page.sh <printed page>` handles it, and the chapter texts are split at the
true headings.

**Character.** A research monograph, not a textbook: diffusions on ℝⁿ, the coupled backward HJB
and forward Fokker–Planck PDEs, first variations with respect to a measure, adjoint equations,
and parabolic PDE estimates. No exercises. Much of it rests on mathematics Mathlib does not
have: SDEs in ℝⁿ, Fokker–Planck well-posedness, Sobolev spaces on bounded domains, parabolic
Lᵖ and Hölder theory, propagation of chaos. So the plan formalises each result at one of three
**levels**, chosen per item by the surveys:

- **(a) fully**, in a setting where the mathematics exists: finite-state continuous-time models
  (controlled generator Q(x, m, v); HJB a backward ODE, Fokker–Planck ṁ = Qᵀm a forward ODE),
  linear–quadratic–Gaussian models reduced to mean and covariance ODEs and Riccati equations,
  discrete-time Lipschitz models with aggregate interactions;
- **(b) conditionally**, the book's derivation in its own diffusion setting given the regularity
  it assumes (smooth solutions of the HJB-FP system), always with a proved instance; the scalar
  SDE existence theorem now in LeanMonetaryEconomics (`TidyR12SDEExist.sde_existsUnique`, plus
  the Itô formula, Doob L² and two Brownian motions) makes one-dimensional verification
  theorems non-vacuous (scalar LQ closed loop, Ornstein–Uhlenbeck);
- **(c) out of reach**, listed in the source map with the missing mathematics named.

**Surveys.** On 2026-12-02 two agents read every chapter against the page images. Notes are in
`notes-BensoussanFrehseYam/survey_chNN.md` with `summary.tsv` and check scripts. They estimate
**≈150 new theorems** (a small book; expect 300–450 by the earlier ratios) and found **≈35
printed errors**, each checked on the image or by script.

**Target.** `LeanEconomics/DynamicProgramming`, folder `BensoussanFrehseYam/` (decision 1).

Status: decisions settled by the user 2026-12-02 ("Yes, as proposed": every §4 item as proposed); Phase 0 scaffold done 2026-12-02; Projects done: F, R, 2, 3, 4, 5, 6, 7, 8, 9, 10. COMPLETE 2026-12-03: final sequential rebuild of all 11 projects (2 tools, Ch 1-10) passed (build, fresh source elaboration and axiom audits), 752 theorems.

---

## 1. Layout and conventions

As for AKMM, Heer–Maußner, Ljungqvist–Sargent and Pissarides: one Lean 4 / Mathlib v4.34.0
project per chapter (Ch 1–2 merged), README library map, `docs/source-map.md`,
`docs/corrections.md`, `proof-manifest.json`, the `scripts/verify.py` audit, one CI line and a
root README row. Library `BFY<Project>`, namespace `BFY.<Project>`. Every numbered equation,
proposition and precise claim is in the source map, formalised at a stated level or listed with
the reason. Corrections get the corrected statement and, where the printed one is false, a Lean
counterexample. No hypothesis structure without a proved instance. Depend, do not copy; ONE
shared Mathlib; commits only after `verify.py` passes; never pushed by the assistant; one Lean
process at a time.

---

## 2. Projects

| Ch | Project | Content | Est. | Level mix a/b/c | Main reuse | Main obstacle |
| ---: | --- | --- | ---: | --- | --- | --- |
| – | `FiniteStateMFG` (tool) | Controlled generators, HJB backward ODE, Fokker–Planck forward ODE, verification, first variations in m, Lasry–Lions uniqueness, existence by Brouwer/Kakutani | 25 | tool | SS `FiniteStates/ContinuousTime` (`kolmogorov_forward/backward`), `Extensions/SetValuedFixedPoints`, SLP `FixedPointArguments` | a library of action-dependent generators does not exist yet |
| – | `RiccatiODE` (tool) | Continuous-time matrix Riccati equations: local existence (Picard–Lindelöf), symmetry, positivity, global existence for Q ⪰ 0, R ≻ 0, the LQ verification theorem | 20 | tool | Mathlib `IsPicardLindelof`, matrix exponential, `Matrix.PosSemidef`; LS/Miao discrete Riccati | global a priori bound |
| 1–2 | `Framework` | The model, definitions of MFG equilibrium and MFTC optimum, MFG as a fixed point, MFTC cost ≤ any MFG equilibrium cost | 5 | 60/15/25 | `FiniteStateMFG` | McKean–Vlasov well-posedness (c) |
| 3 | `MeanFieldGames` | Duality of A and A*, the envelope property of H, verification (3.10), the maximum principle from HJB, Example 2 | 12 | 40/40/20 | `FiniteStateMFG`; Monetary Itô formula (n = 1) | multidimensional Itô calculus |
| 4 | `MeanFieldTypeControl` | Adjoint duality (4.5)–(4.6), (4.5) = (4.17), the spike identity, moment first variations, the Jensen-gap estimate (4.32), mean–variance precommitment vs equilibrium, the equilibrium HJB (4.33) | 21 | 35/50/15 | `FiniteStateMFG`; Mathlib `fderiv`, Lp, `InnerProductSpace.toDual` | smooth dependence of the FP flow on the control (finite state removes it) |
| 5 | `NashApproximation` | Symmetric Nash among local feedbacks (5.12)–(5.19) finite-state, the law of large numbers step (5.26), O(1/√N) for aggregate interactions, a discrete-time ε-Nash theorem | 14 | 35/30/35 | Mathlib `strong_law_ae`, `IndepFun.variance_sum`, discrete Gronwall | propagation of chaos (c) |
| 6 | `LinearQuadratic` | LQ MFG and MFTC solutions, the mean–variance problem (precommitted and time-consistent), N-player approximation | 25 | 60/25/15 | `RiccatiODE`; `sde_existsUnique` for the scalar closed loop | matrix Riccati (the tool project) |
| 7 | `Stationary` | Stationary MFG, the resolvent α(αI − Lᵀ)⁻¹m₀, potential-game duality, the approximate N-player Nash | 18 | 60/20/20 | `FiniteStateMFG`; fixed-point tools; `strong_law_ae` | ergodic PDE (c) |
| 8 | `Populations` | Multiclass agents (finite state), the major player in the LQ case (8.71)–(8.90) | 25 | 40/30/30 | `FiniteStateMFG`, `RiccatiODE`; Monetary two-BM module | stochastic HJB with common noise, backward SPDEs (c) |
| 9 | `NashMeanField` | Nash differential games with mean field effect, interpretations, the approximate Nash equilibrium for large communities | 12 | 45/30/25 | fixed-point tools; `strong_law_ae` | FP well-posedness (c); Gⁱ ≠ ∂Hⁱ/∂qⁱ when the Nash point depends on qⁱ |
| 10 | `AnalyticTechniques` | The Moser-iteration numeric lemma, the inequality toolkit, discrete maximum principle, positivity and mass conservation, the Galerkin finite-dimensional fixed point, conditional energy and Moser estimates | 15 | 25/20/55 | Schauder (`schauder_closed`), Arzelà–Ascoli, Gronwall, Hölder | Sobolev spaces on domains, embeddings, parabolic theory: Props 8–11, 14 and Thm 17 are (c) |
| | | **Total** | **≈190** | | | |

---

## 3. What the surveys found

About 35 printed errors, among them:

- **Ch 4:** (4.19) and (4.21) "× tr" for "+ tr"; (4.32) and the next two displays have "+O(ε)"
  where o(ε) is needed, or dividing by ε proves nothing.
- **Ch 5:** (5.6) A for its adjoint A*; m for m_N in (5.17), (5.24); u_N for Du_N in (5.18).
  Gaps: O(1/√N) is claimed after only a.s. convergence (it holds for φ(∫K dμ) interactions, not
  for general weak*-continuous coefficients); the ε-Nash bound is not shown uniform over the
  deviating control.
- **Ch 6:** (6.32) has the wrong sign (only the corrected sign reproduces (6.31) and (6.34));
  (6.53) misses (σσᵀ)⁻¹α; on p. 56 the time-consistent problem has ∂²Ψ/∂x² for (∂Ψ/∂x)² and drops
  γ, so the HJB maximum is +∞ as printed; (6.57)–(6.58) miss the inverse on σσᵀ; (6.28) misses x.
- **Ch 8:** (8.11) integrates against the mixture instead of the class density; the O(1/√N)
  rate needs a convergence rate in (8.1) that is not stated; (8.45) G·Dũ for G_q Dũ.
- **Ch 9:** the initial condition of (9.12) should be 0; δ missing on the f₀ terms in (9.28);
  "Nash equilibrium" claimed from first-order conditions only; an O(1/√M) rate asserted.
- **Ch 10:** Proposition 7's bound max(sup|u(T)|, KT) is false (u = c + K(T − t) breaks it; the
  bound is sup|u(T)| + KT); Proposition 9's Green function is defined for t < t₀ but integrated
  over (t₀, T); Propositions 13 and 14 assume each other; max(1 + T|O|) for max(1, T|O|).
- Cross-reference slips in Ch 3, 4, 5, 7 and 8.

---

## 4. Decisions (settled by the user, 2026-12-02, as proposed)

1. **Repository:** `LeanEconomics/DynamicProgramming`, folder `BensoussanFrehseYam/`. *Proposed:
   yes.* It already holds the fixed-point theorems (Brouwer, Kakutani, Schauder–Tychonoff,
   Fan–Glicksberg), the finite-state continuous-time Markov chains, LQ control and discrete
   Riccati. Alternatives: LeanEconomics (has `LasryLions`) or a new repository.
2. **Names:** library `BFY<Project>`, namespace `BFY.<Project>`, projects as in §2, with Ch 1–2
   as one project. *Proposed: yes.*
3. **The three levels** (a)/(b)/(c) as above, the level recorded per item in the source map.
   *Proposed: yes.* Diffusion statements at level (b) are proved for n = 1 where the scalar SDE
   theory gives an instance; for general n they are stated under explicit hypotheses with an LQ
   instance where one can be proved.
4. **Two tool projects first**, `FiniteStateMFG` and `RiccatiODE`, built before the chapters that
   need them. *Proposed: yes.* They are beyond the text but carry most of the level-(a) work.
5. **Itô and SDE material from LeanMonetaryEconomics.** Its branch `w9-post-book` is pushed
   (87bb74f). *Proposed:* a git `require` pinned to that commit, subdirectory
   `Cochrane/Monetarism`, only in the projects that use it (Ch 3, 6, 8). The alternative is to
   leave the n = 1 diffusion items at level (b) without an SDE instance.
6. **Lasry–Lions uniqueness.** The LeanEconomics `Equilibrium/LasryLions` module is in a
   repository 266 commits ahead of origin, so it cannot be pinned. *Proposed:* prove the
   finite-state Lasry–Lions theorem in `FiniteStateMFG` in the book's form (it is short); if you
   push LeanEconomics first, depend on it instead.
7. **Chapter 10.** *Proposed:* formalise only the level-(a)/(b) items listed in §2, and list
   Propositions 8–11, 14 and Theorem 17 as "out of reach: needs Sobolev spaces on domains and
   parabolic regularity", with no attempt to build that theory.
8. **Errors:** recorded in `docs/corrections.md`; nothing is sent to the authors.
9. **Order:** the two tools, then Ch 1–2, 3, 4, 6, 5, 7, 8, 9, 10 (6 before 5 so the N-player
   LQ approximation can use it), one at a time.
10. **Base branch:** stack on the Pissarides tip (`84edcdf`, unpushed), as LS and Pissarides did.

---

## 5. Plan

**Phase 0.** A new DynamicProgramming worktree on `bfy-scaffold` from the base of decision 10;
the `BensoussanFrehseYam/` folder, this proposal and a root README section; tooling in
`~/.cache/lean-builds/mfg-work` adapted from Pissarides (text split, `page.sh` with the drifting
offset); a co-import test including the Monetarism git dependency.

**Then, one project at a time:** declare dependencies and co-import test; chapter agent;
`verify.py`; drop unused dependencies and re-verify; commit on a stacked branch with the README
row, CI line and proposal status. Finally a sequential rebuild of all projects.
