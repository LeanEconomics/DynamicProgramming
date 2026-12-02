# Corrections and departures: Populations (Chapter 8)

Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type Control
Theory* (SpringerBriefs in Mathematics, Springer, 2013), Chapter 8 (Different Populations,
pp. 67–87). Page numbers are the printed pages; every formula was checked on the page images.
Lean names are relative to `BFY.Populations` unless qualified. Every book item is located in the
[source map](source-map.md).

## Printed errors

1. **(8.11), p. 69: the class value integrates against the mixture.** The text has
   `J_{αⁱ}(v̂ⁱ(·)) = ∫ u_{αⁱ}(x, 0) m(x, 0) dx`, with the mixture `m(x, 0) = Σ_k π_k m_{k0}(x)`. Player
   `i`'s initial state has the class density `m_{αⁱ0}` (p. 69, first line), so by dynamic
   programming `J_{αⁱ}(v̂ⁱ) = ∫ u_{αⁱ}(x, 0) m_{αⁱ0}(x) dx`. Proved: `eq_8_11` (finite-state form:
   the cost of the class feedback is `Σₓ u_k(x, 0) m_{k0}(x)`, and the feedback is optimal); within
   the equilibrium, `eq_8_5`. Counterexample (`pop_eq_8_11_printed`): two states, no jumps, running
   cost `1` in state `0`, horizon `1`, two classes of weight `½` starting in states `0` and `1`; the
   multiclass equilibrium has class-0 cost `1`, while the printed formula gives `½`.
2. **p. 71: "independent and identically distributed".** The summands `φ(x̂ʲ(t)) − Eφ(x̂ʲ(t))`
   have the laws `m_{αʲ}(t)`, which differ across classes; they are independent but not
   identically distributed (`pop_not_identDistrib`: different class means rule out identical
   distribution). The conclusion survives in mean, with a rate, from independence alone:
   `E|(N − 1)⁻¹ Σ_{j≠i} (φ(x̂ʲ) − Eφ(x̂ʲ))| ≤ B/√(N − 1)` for `|φ| ≤ B` (`pop_fluct_le`, from
   `BFY.NashApproximation.na_integral_abs_sum_sub_le`). The almost sure statement for
   deterministic classes needs Kolmogorov's strong law for independent non-identically
   distributed variables, which Mathlib v4.34.0 does not have; it is not formalised (level (c)).
   The cost comparison (8.14) only uses the mean form.
3. **(8.14), (8.18): the `O(1/√N)` rate does not follow from (8.1).** Assumption (8.1) states only
   that the class frequencies converge, with no rate, and the deterministic part of the driving
   term, `(N − 1)⁻¹ Σ_{j≠i} c_{αʲ} − Σ_k π_k c_k` (`c_k = ∫ φ m_k`), decays only as fast as the
   frequencies. Proved: under the extra assumption `|N⁻¹ #{j < N : αʲ = k} − π_k| ≤ C/√N`, the
   deterministic term is within `2B(|K|C + 2)/√N` of its limit (`pop_others_rate`) and the driving
   term is `O(1/√N)` in mean (`pop_driving_rate`); without a rate the deterministic term still
   converges (`pop_others_tendsto`) and the driving term is bounded by `B/√(N − 1)` plus it
   (`pop_driving_le`). Counterexample (`pop_ceAlpha_not_rate`): put agent `j` in class `0` exactly
   when `⌊N^{3/4}⌋` steps up at `N = j + 1` (`pop_ceAlpha`), so class `0` holds `⌊N^{3/4}⌋` of the
   first `N` agents (`pop_ceAlpha_count`); (8.1) holds with `π = (0, 1)` (`pop_ceAlpha_freq81`),
   but with the bounded class integrals `c = (1, 0)` no constant `C` gives an error `≤ C/√N` for
   all `N ≥ 2` (along `N = n⁴` the error is at least `(n/2)/√N`). When the classes are drawn
   independently from `π`, (8.1) holds almost surely (`pop_freq81_ae`) and the `ε`-Nash property
   holds with the rate `C/√(N − 1)` (`pop_epsNash_randomClass`, `pop_epsNash_classwise`).
4. **(8.45), p. 78: `G·Dũ` for `G_q Dũ`.** The last term inside the divergence is printed
   `G(x, x₀(t), m(t), Du(x, t)).Dũ(x, t)`, a scalar where a vector is needed. The linearisation of
   `G(x, x₀, m, Du)` in `Du` along `Dũ` is `G_q(x, x₀, m, Du)Dũ`, as (8.49) and (8.53) use (`G*_q`).
   Proved in the LQ case: `eq_8_85_Gq` (`G_q = −BR⁻¹Bᵀ`). Counterexample (`pop_eq_8_45_printed`):
   in the scalar model with `A = R = 1` and all other data `0`, at `x = 1`, `Dũ = 1`: `G_q Dũ = 0`,
   `G·Dũ = 1`.
5. **p. 86, after (8.79): wrong cross-references.** "We need to solve the system of
   (6.41)–(6.44) and (6.37) and (6.39)" points to Chapter 6 (the mean–variance problem); the
   system to solve is (8.72), (8.74), (8.76)–(8.79). No theorem depends on it; the system is
   `pop_IsFullSys`.
6. **(8.47), p. 79 (and (8.51), p. 80): a missing closing parenthesis** in
   `ζ(x, t)H_{x₀}(x, x₀(t), m(t), Du(x, t)dx`. Cosmetic.

No other printed error was found; in particular the linear quadratic algebra (8.64)–(8.90) was
re-derived in Lean and agrees with the book (`eq_8_65`, `eq_8_68`, the derivatives of pp. 84–85,
`eq_8_70_iff`, `eq_8_74`, `eq_8_77`, `eq_8_78`, `eq_8_79_81`, `eq_8_83`, `eq_8_87_88`, `eq_8_59`);
(8.71) prints `P′`, which is correct.

## Departures

7. **Finite-state setting for §8.2.** The class diffusions on `ℝⁿ` are replaced by controlled
   continuous-time chains on a finite state space (`BFYFiniteStateMFG`); `A_k` and `div(G_k ·)`
   become the class generators. The book defines the multiclass equilibrium (8.5) but proves
   nothing about it; uniqueness (`pop_lasryLions`, for a coupling `f₀(x, m)` common to all classes,
   monotone in the mixture) and existence (`pop_exists_uncontrolled`, jump rates independent of
   `m` and of the action) are beyond the text. Uniqueness is of the mixture only: the class laws
   need not be unique. Existence with controlled rates needs a fixed point over flows (Schauder),
   deferred as in `BFYFiniteStateMFG`.
8. **Discrete time for the `N`-player game (8.6)–(8.18).** As in Chapter 5 (`BFYNashApproximation`),
   the diffusions are replaced by recursions `x_{t+1} = F_k(x_t, aggregate, control, noise)` on a
   normed space, the interaction is through an aggregate `(N − 1)⁻¹ Σ_{j≠i} K(xʲ)` (Chapter 5's
   `φ(∫K dμ)`), and the terminal cost and `K` are common to the classes (the running cost, the
   dynamics and the initial laws are class-specific). The `ε`-Nash theorem is proved for classes
   drawn independently from `π` (then all players are exchangeable and Chapter 5 applies);
   for deterministic classes the driving term is controlled (`pop_driving_le`,
   `pop_driving_rate`), and the full deterministic-class `ε`-Nash theorem would rerun Chapter 5's
   Gronwall argument with a class-dependent mean.
9. **The major player (§8.3): the deterministic skeleton.** With a common noise `w₀` the
   representative agent's HJB equation is a backward stochastic PDE and the adjoint system
   (8.47)–(8.55) a system of backward SDEs and SPDEs, level (c). Formalised: the case `σ₀ = 0`
   with `ξ₀` deterministic (so `x₀(·)`, `m(·)` and all coefficients are deterministic, `u = χ` and
   `K = 0`); the finite-state skeleton of (8.26)–(8.29) (`eq_8_29`); in the LQ case, the identities
   of the `dt` coefficients (which do not involve the `dw₀` coefficients `K_l`, `k_l`, `q_l`,
   `μ_l`, `ν_l`) and the deterministic systems. The population law enters the LQ data only through
   its mean `z`, so derivatives in `m` are taken along `z + θw` with `w = ∫ ξ m̃`; their functional
   form `ξᵀ(…)` is `pop_dm_points`. In the adjoint algebra (8.75)–(8.81) the law `m` and the field
   `ζ` are supported on finitely many points, so every integral is a finite sum; `∫ ζ = 0`, used
   implicitly by the book, is `pop_zeta_mass` (finite-state form of the mass balance of (8.53)).
10. **(8.74).** Proved as the identity for the mean of the closed-loop drift (`eq_8_74`); that the
    mean of the solution of the Fokker–Planck equation moves with that drift is the moment step
    "from the equation of `m(x, t)` we get easily", taken as in Chapter 6 (`eq_6_7`, level (b)).
11. **(8.59)** is proved in the LQ Nourian–Caines case without common noise (`eq_8_59`): the
    relation `p = Du₀(x₀(t), t)` for the quadratic value `u₀ = ½x₀ᵀΠx₀ + x₀ᵀρ + σ`. The general
    relation needs Peng's stochastic HJB equation (8.57), level (c).
12. **The closed loop (8.22) + (8.80)** is proved well posed in dimension one only and with
    deterministic `x₀(·)`, `z(·)` (`eq_8_22_closedLoop`), from the scalar SDE theory of `Monetarism`.
13. **Solvability of the major player's two-point boundary value problem** (8.76)–(8.79), and of
    the Nourian–Caines and Huang systems, is not addressed by the book; only the existence of a
    solution for centred data is recorded (`pop_sys_zero`). General solvability (a nonsymmetric
    Riccati equation for the coupled system) is beyond the text, deferred.
