/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.Benchmark
import RationalExpectations.VARMoments
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The canonical DSGE model

HM, §2.5–§2.6.1, pp. 92–97.

**The example (2.20).** The benchmark model of Example 1.6.1 written as eight residual equations
in `(k', z', u', k, z, u)`, `u = (y, c, i, L, w, r, λ)`, `z = ln Z` (`bmResid`); it is a
canonical model with `n(x) = 1`, `n(y) = 7`, `n(z) = 1` (`bmCanonical`), and its deterministic
stationary solution (2.24) is the stationary solution (1.65) (`eq_2_20_stationary`, via
`HM.BasicModels.eq_1_65`).

**The canonical model (2.21).** `0 = E_t g(x_{t+1}, y_{t+1}, z_{t+1}, x_t, y_t, z_t)` (2.21a),
`z_{t+1} = Rz_t + σΩε_{t+1}` (2.21b)–(2.21c) (`CanonicalModel`, `canonNext`); the composite
system (2.25) under the policies (2.23) `x_{t+1} = hˣ(x_t, z_t, σ)`, `y_t = hʸ(x_t, z_t, σ)`
(`canonComposite`, `canonResidual`, `IsCanonSolution`); expectations are over a finitely
supported shock with `E ε = 0`, `E εεᵀ = I` (2.21d) (`IsCanonShock`; the book's normal shocks are
not finitely supported, see the departure below).

* (2.24): a solution with `hˣ(x̄, 0, 0) = x̄`, `hʸ(x̄, 0, 0) = ȳ` has `g(x̄, ȳ, 0, x̄, ȳ, 0) = 0`
  (`eq_2_24`).
* p. 94: `Σ_η = E ηηᵀ = ΩΩᵀ` (`eq_2_21_cov`); a positive semidefinite `Σ_η` has the factorisation
  `Σ_η = CΛCᵀ`, `CCᵀ = I`, `Λ ≥ 0` diagonal (`omega_spectral`), and `Ω = CΛ^{1/2}Cᵀ` is a symmetric
  square root, `ΩΩᵀ = Σ_η` (`omega_sqrt`).
* (2.21e), (2.22a)–(2.22b): the entries of `η(ηᵀ ⊗ ηᵀ)` are `ηᵢηⱼηₖ` in the layout (2.22a)
  (`eq_2_21e`), and `sᵢⱼₖ = ∑ₛᵣₗ ΩᵢₛΩⱼᵣΩₖₗ E(εₛεᵣεₗ)` (`eq_2_22b`), so `S = 0` when all third
  moments of `ε` vanish (`eq_2_22_S_zero`); independent components with symmetric laws have all
  third moments zero (`eq_2_22_third_moments_zero`).
* p. 95: `z_{t+1} = Rz_t` converges to `0` from every start iff every eigenvalue of `R` is inside
  the unit circle (`canon_var_stable_iff`, footnote 12, from Miao), and then the second-moment
  (Lyapunov) equation `C = RCRᵀ + σ²ΩΩᵀ` of (2.21b) has exactly one solution
  (`canon_var_lyapunov`).

**Corrections.** p. 95: "Independence implies `σ_{srl} = E(εₛ)E(εᵣ)E(εₗ)`" is false when indices
coincide (`eq_2_22_product_false`: a mean-zero, unit-variance shock with `E ε³ = 3/2`); the
conclusion `σ_{srl} = 0` survives by the case split of `eq_2_22_third_moments_zero`, which uses
`E(εₛ²εₗ) = E(εₛ²)E(εₗ)` for `s ≠ l`. (2.20i) prints `+ε_{t+1}` for `−ε_{t+1}` (harmless for the
symmetric normal shock). Footnote 12 ends mid-sentence.

**Departure.** Expectations in (2.25) are finite sums over a finitely supported shock (as in
Miao's `IsFiniteShock`), so that differentiation commutes with `E` (used in
`HMPerturbationTools.CertaintyEquivalence`); the moment results (`eq_2_21_cov`, `eq_2_22b`,
`eq_2_22_third_moments_zero`) are for general probability measures.
-/

namespace HM.PerturbationTools

open Matrix MeasureTheory ProbabilityTheory Filter Topology

open scoped Kronecker

/-! ### The example (2.20) -/

/-- **HM, (2.20a)–(2.20h)**, p. 92 (deterministic part; (2.20i) is the exogenous process): the
eight residuals at `(k', z', u', k, z, u)` with `u = (y, c, i, L, w, r, λ)`, `Z = eᶻ`,
`a` the growth factor. -/
noncomputable def bmResid (α β δ η θ a : ℝ) (k1 _z1 : ℝ) (u1 : Fin 7 → ℝ) (k z : ℝ)
    (u : Fin 7 → ℝ) : Fin 8 → ℝ :=
  ![u 1 ^ (-η) * (1 - u 3) ^ (θ * (1 - η)) - u 6,
    θ * u 1 - u 4 * (1 - u 3),
    u 0 - Real.exp z * k ^ α * u 3 ^ (1 - α),
    u 4 - (1 - α) * u 0 / u 3,
    u 5 - α * u 0 / k,
    u 0 - u 1 - u 2,
    a * k1 - (1 - δ) * k - u 2,
    u 6 - β * a ^ (-η) * (u1 6 * (1 - δ + u1 5))]

/-- The state of the canonical model, `s = (x', y', z', x, y, z)` (HM, p. 98). -/
abbrev CanonState (nx ny nz : ℕ) : Type :=
  (Fin nx → ℝ) × (Fin ny → ℝ) × (Fin nz → ℝ) × (Fin nx → ℝ) × (Fin ny → ℝ) × (Fin nz → ℝ)

/-- The argument `w = (x, z, σ)` of the policy functions (2.23). -/
abbrev CanonArg (nx nz : ℕ) : Type := (Fin nx → ℝ) × (Fin nz → ℝ) × ℝ

/-- **HM, (2.21)**, p. 94: the canonical DSGE model: the equations (2.21a)
`0 = E_t g(x_{t+1}, y_{t+1}, z_{t+1}, x_t, y_t, z_t)` (`n(x) + n(y)` equations) and the exogenous
VAR(1) (2.21b)–(2.21c) `z_{t+1} = Rz_t + σΩε_{t+1}`. -/
structure CanonicalModel (nx ny nz : ℕ) where
  /-- the equilibrium conditions -/
  g : CanonState nx ny nz → Fin (nx + ny) → ℝ
  /-- the VAR(1) matrix of the exogenous states -/
  R : Matrix (Fin nz) (Fin nz) ℝ
  /-- the loading `Ω` of the innovations -/
  Om : Matrix (Fin nz) (Fin nz) ℝ

/-- HM, (2.20), p. 92: the benchmark model as a canonical model with `x = k`, `z = ln Z`,
`y = u = (y, c, i, L, w, r, λ)`, `R = ρ`, `Ω = σ_ε`. -/
noncomputable def bmCanonical (α β δ η θ a ρ σε : ℝ) : CanonicalModel 1 7 1 where
  g s := bmResid α β δ η θ a (s.1 0) (s.2.2.1 0) s.2.1 (s.2.2.2.1 0) (s.2.2.2.2.2 0) s.2.2.2.2.1
  R := !![ρ]
  Om := !![σε]

/-- **HM, (2.20) and (2.24)**, pp. 92 and 96: at a deterministic stationary point
`s = (k, 0, u, k, 0, u)` of (2.20) (`k, L, c, λ > 0`, `L < 1`, `α ∈ (0, 1)`), the residuals
vanish only if the stationary solution (1.65a)–(1.65d) holds. -/
theorem eq_2_20_stationary {α β δ η θ a : ℝ} {k : ℝ} {u : Fin 7 → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (ha : 0 < a) (hθ : 0 < θ) (hk : 0 < k) (hL0 : 0 < u 3)
    (hL1 : u 3 < 1) (hc : 0 < u 1) (hl : u 6 ≠ 0)
    (h0 : bmResid α β δ η θ a k 0 u k 0 u = 0) :
    u 0 / k = (a ^ η - β * (1 - δ)) / (α * β) ∧ u 1 / k = u 0 / k - (a - 1 + δ) ∧
      u 3 / (1 - u 3) = (1 - α) / θ * ((u 0 / k) / (u 1 / k)) ∧
      k / u 3 = (u 0 / k) ^ (1 / (α - 1)) := by
  have e : ∀ i, bmResid α β δ η θ a k 0 u k 0 u i = 0 := fun i => congrFun h0 i
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  have e7 := e 7
  simp only [bmResid, Fin.isValue, Real.exp_zero, one_mul, cons_val_one, cons_val_zero,
    cons_val] at e1 e2 e3 e4 e5 e6 e7
  refine HM.BasicModels.eq_1_65 (i := u 2) (w := u 4) (r := u 5) hα0 hα1 hβ ha hθ hk hL0 hL1 hc
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  have : u 6 * (1 - β * a ^ (-η) * (1 - δ + u 5)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hl
  · linarith

/-! ### The canonical model (2.21)–(2.25) -/

/-- **HM, (2.21d)**, p. 94: a finitely supported shock `ε` (value `e k` with probability `p k`)
with `E ε = 0` and `E εεᵀ = I`. -/
structure IsCanonShock {nz K : ℕ} (p : Fin K → ℝ) (e : Fin K → Fin nz → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ p k
  sum_one : ∑ k, p k = 1
  mean_zero : ∑ k, p k • e k = 0
  cov_id : ∀ i j, ∑ k, p k * (e k i * e k j) = if i = j then 1 else 0

/-- A concrete shock for (2.21d): `ε = ±1` with probability `1/2` each (`n(z) = 1`). -/
theorem isCanonShock_pm :
    IsCanonShock (nz := 1) (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![fun _ => 1, fun _ => -1] where
  nonneg k := by fin_cases k <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_two]
  mean_zero := by ext i; simp [Fin.sum_univ_two]
  cov_id i j := by
    fin_cases i; fin_cases j
    norm_num [Fin.sum_univ_two]

namespace CanonicalModel

variable {nx ny nz : ℕ} (M : CanonicalModel nx ny nz)

/-- **HM, (2.21b)–(2.21c)**, p. 94: `z_{t+1} = Rz_t + σΩε_{t+1}` at `w = (x, z, σ)`, `ε = e`. -/
def canonNext (w : CanonArg nx nz) (e : Fin nz → ℝ) : Fin nz → ℝ :=
  M.R *ᵥ w.2.1 + w.2.2 • (M.Om *ᵥ e)

/-- **HM, (2.25)**, p. 97: the vector `s_t` under the policies (2.23):
`(hˣ(w), hʸ(hˣ(w), Rz + σΩε, σ), Rz + σΩε, x, hʸ(w), z)`. -/
def canonComposite (hx : CanonArg nx nz → Fin nx → ℝ) (hy : CanonArg nx nz → Fin ny → ℝ)
    (w : CanonArg nx nz) (e : Fin nz → ℝ) : CanonState nx ny nz :=
  (hx w, hy (hx w, M.canonNext w e, w.2.2), M.canonNext w e, w.1, hy w, w.2.1)

/-- **HM, (2.25)**, p. 97: `E_t g(s_t)` under the policies, for the shock `(p, e)`. -/
def canonResidual (hx : CanonArg nx nz → Fin nx → ℝ) (hy : CanonArg nx nz → Fin ny → ℝ)
    {K : ℕ} (p : Fin K → ℝ) (e : Fin K → Fin nz → ℝ) (w : CanonArg nx nz) : Fin (nx + ny) → ℝ :=
  ∑ k, p k • M.g (M.canonComposite hx hy w (e k))

/-- HM, p. 97: the policies `hˣ`, `hʸ` solve the model: (2.25) holds for all `x`, `z`, `σ`. -/
def IsCanonSolution (hx : CanonArg nx nz → Fin nx → ℝ) (hy : CanonArg nx nz → Fin ny → ℝ)
    {K : ℕ} (p : Fin K → ℝ) (e : Fin K → Fin nz → ℝ) : Prop :=
  ∀ w, M.canonResidual hx hy p e w = 0

/-- **HM, (2.24)**, p. 96: at `σ = 0` the shock drops out, and a solution with
`hˣ(x̄, 0, 0) = x̄`, `hʸ(x̄, 0, 0) = ȳ` satisfies `g(x̄, ȳ, 0, x̄, ȳ, 0) = 0`. -/
theorem eq_2_24 {hx : CanonArg nx nz → Fin nx → ℝ} {hy : CanonArg nx nz → Fin ny → ℝ} {K : ℕ}
    {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp : ∑ k, p k = 1)
    (hsol : M.IsCanonSolution hx hy p e) {xb : Fin nx → ℝ} {yb : Fin ny → ℝ}
    (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb) :
    M.g (xb, yb, 0, xb, yb, 0) = 0 := by
  have h := hsol (xb, 0, 0)
  have hc : ∀ k, M.canonComposite hx hy (xb, 0, 0) (e k) = (xb, yb, 0, xb, yb, 0) := by
    intro k
    simp [canonComposite, canonNext, hxb, hyb]
  simp only [canonResidual, hc, ← Finset.sum_smul, hp, one_smul] at h
  exact h

/-- A concrete solved canonical model (non-vacuity of `IsCanonSolution`): `n(x) = n(y) = n(z) = 1`,
`g(s) = (x' − x, y)`, `hˣ(x, z, σ) = x`, `hʸ = 0`, any shock. -/
theorem canon_solution_example {K : ℕ} (p : Fin K → ℝ) (e : Fin K → Fin 1 → ℝ) :
    let M : CanonicalModel 1 1 1 := ⟨fun s => ![s.1 0 - s.2.2.2.1 0, s.2.1 0], 0, 0⟩
    M.IsCanonSolution (fun w => w.1) (fun _ => 0) p e := by
  intro M w
  ext i
  fin_cases i <;> simp [M, canonResidual, canonComposite]

end CanonicalModel

/-! ### Moments of the innovations -/

/-- Pointwise: `(Ωε)ᵢ(Ωε)ⱼ = ∑ₛ∑ᵣ ΩᵢₛΩⱼᵣ εₛεᵣ`. -/
theorem canon_prod2 {n : Type*} [Fintype n] (Om : Matrix n n ℝ) (v : n → ℝ) (i j : n) :
    (Om *ᵥ v) i * (Om *ᵥ v) j = ∑ s, ∑ r, Om i s * Om j r * (v s * v r) := by
  simp only [mulVec, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Pointwise: `(Ωε)ᵢ(Ωε)ⱼ(Ωε)ₖ = ∑ₛ∑ᵣ∑ₗ ΩᵢₛΩⱼᵣΩₖₗ εₛεᵣεₗ`. -/
theorem canon_prod3 {n : Type*} [Fintype n] (Om : Matrix n n ℝ) (v : n → ℝ) (i j k : n) :
    (Om *ᵥ v) i * (Om *ᵥ v) j * (Om *ᵥ v) k =
      ∑ s, ∑ r, ∑ l, Om i s * Om j r * Om k l * (v s * v r * v l) := by
  rw [canon_prod2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **HM, p. 94**: `Σ_η = E ηηᵀ = E Ωεεᵀ Ωᵀ = ΩIΩᵀ = ΩΩᵀ` for `η = Ωε` with `E εεᵀ = I` (and
integrable products). -/
theorem eq_2_21_cov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Type*} [Fintype n]
    [DecidableEq n] {ε : Ω → n → ℝ} (hint : ∀ s r, Integrable (fun ω => ε ω s * ε ω r) μ)
    (hcov : ∀ s r, ∫ ω, ε ω s * ε ω r ∂μ = (1 : Matrix n n ℝ) s r) (Om : Matrix n n ℝ)
    (i j : n) : ∫ ω, (Om *ᵥ ε ω) i * (Om *ᵥ ε ω) j ∂μ = (Om * Omᵀ) i j := by
  simp only [canon_prod2]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun r _ => (hint s r).const_mul _]
  simp only [fun s => integral_finsetSum (μ := μ) Finset.univ
    fun r _ => (hint s r).const_mul (Om i s * Om j r), integral_const_mul, hcov]
  simp [mul_apply, Matrix.one_apply]

/-- HM, p. 94: if `Σ_η = CΛCᵀ` with `CCᵀ = CᵀC = I` and `Λ = diag(λ)`, `λ ≥ 0`, then
`Ω = CΛ^{1/2}Cᵀ` is symmetric and `ΩΩᵀ = Σ_η` (Greene's square root). -/
theorem omega_sqrt {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ} {lam : n → ℝ}
    (hC : Cᵀ * C = 1) (hlam : ∀ i, 0 ≤ lam i) :
    let Om := C * diagonal (fun i => Real.sqrt (lam i)) * Cᵀ
    Omᵀ = Om ∧ Om * Omᵀ = C * diagonal lam * Cᵀ := by
  intro Om
  have hT : Omᵀ = Om := by
    simp [Om, transpose_mul, Matrix.mul_assoc]
  refine ⟨hT, ?_⟩
  rw [hT]
  simp only [Om]
  have hd : diagonal (fun i => Real.sqrt (lam i)) * diagonal (fun i => Real.sqrt (lam i)) =
      diagonal lam := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hlam i)
  calc C * diagonal (fun i => Real.sqrt (lam i)) * Cᵀ *
        (C * diagonal (fun i => Real.sqrt (lam i)) * Cᵀ)
      = C * diagonal (fun i => Real.sqrt (lam i)) * (Cᵀ * C) *
          diagonal (fun i => Real.sqrt (lam i)) * Cᵀ := by simp only [Matrix.mul_assoc]
    _ = C * diagonal lam * Cᵀ := by rw [hC, Matrix.mul_one, Matrix.mul_assoc C, hd]

/-- HM, p. 94: every positive semidefinite `Σ_η` is `CΛCᵀ` with `C` orthogonal (`CCᵀ = CᵀC = I`)
and `Λ` diagonal with the (nonnegative) eigenvalues (the spectral theorem). -/
theorem omega_spectral {n : Type*} [Fintype n] [DecidableEq n] {Sg : Matrix n n ℝ}
    (hS : Sg.PosSemidef) :
    ∃ C : Matrix n n ℝ, ∃ lam : n → ℝ, C * Cᵀ = 1 ∧ Cᵀ * C = 1 ∧ (∀ i, 0 ≤ lam i) ∧
      Sg = C * diagonal lam * Cᵀ := by
  refine ⟨(hS.1.eigenvectorUnitary : Matrix n n ℝ), hS.1.eigenvalues, ?_, ?_,
    hS.eigenvalues_nonneg, ?_⟩
  · have := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · conv_lhs => rw [hS.1.spectral_theorem]
    simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- **HM, (2.21e) and (2.22a)**, p. 94: the matrix `η(ηᵀ ⊗ ηᵀ)` (`n(z) × n(z)²`) has entry
`ηᵢηⱼηₖ` in row `i` and column `(j, k)`, the column order of (2.22a). -/
theorem eq_2_21e {n : Type*} (η : n → ℝ) (i j k : n) :
    (replicateCol (Unit × Unit) η * (replicateRow Unit η ⊗ₖ replicateRow Unit η)) i (j, k) =
      η i * η j * η k := by
  simp [mul_apply, mul_assoc]

/-- **HM, (2.22b)**, p. 94: `sᵢⱼₖ = E(ηᵢηⱼηₖ) = ∑ₛ∑ᵣ∑ₗ ΩᵢₛΩⱼᵣΩₖₗ E(εₛεᵣεₗ)` for `η = Ωε`. -/
theorem eq_2_22b {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Type*} [Fintype n]
    {ε : Ω → n → ℝ} (hint : ∀ s r l, Integrable (fun ω => ε ω s * ε ω r * ε ω l) μ)
    (Om : Matrix n n ℝ) (i j k : n) :
    ∫ ω, (Om *ᵥ ε ω) i * (Om *ᵥ ε ω) j * (Om *ᵥ ε ω) k ∂μ =
      ∑ s, ∑ r, ∑ l, Om i s * Om j r * Om k l * ∫ ω, ε ω s * ε ω r * ε ω l ∂μ := by
  simp only [canon_prod3]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun r _ =>
    integrable_finsetSum _ fun l _ => (hint s r l).const_mul _]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun l _ =>
    (hint s r l).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint s r l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]

/-- HM, p. 95: `S` is the zero matrix if `E(εₛεᵣεₗ) = 0` for all `s, r, l`. -/
theorem eq_2_22_S_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Type*} [Fintype n]
    {ε : Ω → n → ℝ} (hint : ∀ s r l, Integrable (fun ω => ε ω s * ε ω r * ε ω l) μ)
    (h0 : ∀ s r l, ∫ ω, ε ω s * ε ω r * ε ω l ∂μ = 0) (Om : Matrix n n ℝ) (i j k : n) :
    ∫ ω, (Om *ᵥ ε ω) i * (Om *ᵥ ε ω) j * (Om *ᵥ ε ω) k ∂μ = 0 := by
  rw [eq_2_22b hint]
  simp [h0]

/-- A symmetric law has zero third moment: if `X` and `−X` have the same distribution then
`E X³ = 0`. -/
theorem canon_third_moment_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) (hsym : μ.map X = μ.map (fun ω => -X ω)) : ∫ ω, X ω ^ 3 ∂μ = 0 := by
  have h1 : ∫ ω, X ω ^ 3 ∂μ = ∫ x, x ^ 3 ∂(μ.map X) := by
    rw [integral_map hX.aemeasurable (continuous_pow 3).aestronglyMeasurable]
  have h2 : ∫ ω, (-X ω) ^ 3 ∂μ = ∫ x, x ^ 3 ∂(μ.map (fun ω => -X ω)) := by
    rw [integral_map (φ := fun ω => -X ω) (by fun_prop : Measurable fun ω => -X ω).aemeasurable
      (continuous_pow 3).aestronglyMeasurable]
  have h3 : ∫ ω, (-X ω) ^ 3 ∂μ = -∫ ω, X ω ^ 3 ∂μ := by
    rw [← integral_neg]; congr 1; funext ω; ring
  rw [← hsym, ← h1] at h2
  linarith

/-- **HM, p. 95**: if the components of `ε` are independent, have mean zero and symmetric
laws, then `σ_{srl} = E(εₛεᵣεₗ) = 0` for all `s, r, l`, hence `S = 0`. Cases: all indices
distinct (`E εₛ · E(εᵣεₗ)`), exactly two equal (`E εₛ² · E εₗ`), all equal (symmetry). -/
theorem eq_2_22_third_moments_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : Type*} {ε : Ω → n → ℝ} (hmeas : ∀ s, Measurable fun ω => ε ω s)
    (hind : iIndepFun (fun s ω => ε ω s) μ) (hmean : ∀ s, ∫ ω, ε ω s ∂μ = 0)
    (hsym : ∀ s, μ.map (fun ω => ε ω s) = μ.map (fun ω => -ε ω s)) (s r l : n) :
    ∫ ω, ε ω s * ε ω r * ε ω l ∂μ = 0 := by
  have am : ∀ s, AEStronglyMeasurable (fun ω => ε ω s) μ := fun s =>
    (hmeas s).aestronglyMeasurable
  have am2 : ∀ s r, AEStronglyMeasurable (fun ω => ε ω s * ε ω r) μ := fun s r =>
    ((hmeas s).mul (hmeas r)).aestronglyMeasurable
  -- `E[(ε_a ε_b) ε_c] = 0` when `c ∉ {a, b}`
  have left : ∀ a b c, a ≠ c → b ≠ c → ∫ ω, ε ω a * ε ω b * ε ω c ∂μ = 0 := by
    intro a b c hac hbc
    have hi := hind.indepFun_mul_left hmeas a b c hac hbc
    have := hi.integral_fun_mul_eq_mul_integral (am2 a b) (am c)
    simp only [Pi.mul_apply] at this
    rw [this, hmean c, mul_zero]
  -- `E[ε_a (ε_b ε_c)] = 0` when `a ∉ {b, c}`
  have right : ∀ a b c, a ≠ b → a ≠ c → ∫ ω, ε ω a * ε ω b * ε ω c ∂μ = 0 := by
    intro a b c hab hac
    have hi := hind.indepFun_mul_right hmeas a b c hab hac
    have := hi.integral_fun_mul_eq_mul_integral (am a) (am2 b c)
    simp only [Pi.mul_apply] at this
    simp only [mul_assoc]
    rw [this, hmean a, zero_mul]
  by_cases hsl : s = l
  · subst hsl
    by_cases hsr : s = r
    · subst hsr
      have := canon_third_moment_symm (hmeas s) (hsym s)
      simpa [pow_three, mul_assoc] using this
    · have e : ∀ ω, ε ω s * ε ω r * ε ω s = ε ω s * ε ω s * ε ω r := fun ω => by ring
      simp only [e]
      exact left s s r hsr hsr
  · by_cases hrl : r = l
    · subst hrl
      by_cases hsr : s = r
      · exact absurd hsr hsl
      · exact right s r r hsr hsr
    · exact left s r l hsl hrl

/-- **HM, p. 95: "independence implies `σ_{srl} = E(εₛ)E(εᵣ)E(εₗ)`" is false for coinciding
indices**: the shock `ε = 2` with probability `1/5`, `ε = −1/2` with probability `4/5` has
`E ε = 0`, `E ε² = 1` (as in (2.21d)) but `E ε³ = 3/2 ≠ 0 = (E ε)³`. -/
theorem eq_2_22_product_false :
    let p : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let e : Fin 2 → ℝ := ![2, -1 / 2]
    ∑ k, p k * e k = 0 ∧ ∑ k, p k * e k ^ 2 = 1 ∧ ∑ k, p k * e k ^ 3 = 3 / 2 ∧
      ∑ k, p k * e k ^ 3 ≠ (∑ k, p k * e k) ^ 3 := by
  intro p e
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [p, e, Fin.sum_univ_two]

/-! ### The exogenous VAR -/

/-- HM, p. 95: the solution of `z_{t+1} = Rz_t` is `z_t = Rᵗz₀`. -/
theorem canon_var_orbit {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ)
    {z : ℕ → n → ℝ} (hz : ∀ t, z (t + 1) = R *ᵥ z t) (t : ℕ) : z t = (R ^ t) *ᵥ z 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [hz, ih, mulVec_mulVec, pow_succ']

/-- HM, p. 95 and footnote 12: `z_{t+1} = Rz_t` approaches the zero vector from every start iff
all eigenvalues of `R` lie inside the unit circle (Miao's `isStableMatrix_iff_tendsto`). -/
theorem canon_var_stable_iff {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) :
    Miao.RationalExpectations.IsStableMatrix (R.map Complex.ofRealHom) ↔
      ∀ z : ℕ → n → ℝ, (∀ t, z (t + 1) = R *ᵥ z t) → Tendsto z atTop (𝓝 0) := by
  rw [Miao.RationalExpectations.isStableMatrix_iff_tendsto]
  constructor
  · intro h z hz
    exact (h (z 0)).congr fun t => (canon_var_orbit R hz t).symm
  · intro h v
    exact h (fun t => (R ^ t) *ᵥ v) fun t => by rw [pow_succ', ← mulVec_mulVec]

/-- HM, p. 95 (covariance stationarity of (2.21b), Lütkepohl): for `R` with all eigenvalues
inside the unit circle, the second-moment equation `C = RCRᵀ + σ²ΩΩᵀ` has exactly one
solution, `∑ⱼ Rʲσ²ΩΩᵀRᵀʲ` (Miao's `lyap_fixed`, `lyap_unique`). -/
theorem canon_var_lyapunov {n : Type*} [Fintype n] [DecidableEq n] (R Om : Matrix n n ℝ)
    (σ : ℝ) (hR : Miao.RationalExpectations.IsStableMatrix (R.map Complex.ofRealHom)) :
    ∃ C : Matrix n n ℝ, C = R * C * Rᵀ + σ ^ 2 • (Om * Omᵀ) ∧
      ∀ C' : Matrix n n ℝ, C' = R * C' * Rᵀ + σ ^ 2 • (Om * Omᵀ) → C' = C := by
  refine ⟨Miao.RationalExpectations.var_lyapSol R (σ ^ 2 • (Om * Omᵀ)),
    (Miao.RationalExpectations.lyap_fixed R hR _).symm, fun C' hC' => ?_⟩
  exact Miao.RationalExpectations.lyap_unique R hR _ C' hC'.symm

end HM.PerturbationTools
