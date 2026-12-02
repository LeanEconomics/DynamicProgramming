/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISEfficiency.ReturnToSearch
import PISJobDestruction.Equilibrium
import SearchAndMatching.JDSteadyState
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# §8.2: efficiency with endogenous job destruction

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §8.2, pp. 188–190, and the Beveridge
curve (8.38) of §8.6, pp. 200–201.

The decentralised equilibrium (8.12)–(8.13) is Chapter 2's job creation and job destruction
conditions (`JobDestruction.equilibrium_JC`, `JobDestruction.equilibrium_JD`, with `G` a
probability measure `μ` and `∫_R^1 (s − R)dG = jd_Phi μ R`). The planner maximises
`∫e^{−rt}(y + uz − pcθu)dt` (8.14) subject to (8.15)–(8.16), with states `u`, `y`.

* `destruction_hamiltonian`, `eq_8_17_8_20`: the Euler conditions (8.17)–(8.20) are the
  derivatives of the present-value Hamiltonian; `destruction_leibniz`: with a continuous density
  `g`, `G(R) = ∫_0^R g` has derivative `g(R)` and `∫_R^1 psg(s)ds` has derivative `−pRg(R)`
  (the derivatives used in (8.20)).
* `destruction_option_identity`: `∫_R^1 ps dG = p[∫_R^1 (s − R)dG + R(1 − G(R))]`.
* `eq_8_21_8_22`: in the steady state the Euler conditions give (8.21)–(8.22), i.e.
  Chapter 2's (2.14)–(2.15) at the share `η`.
* `destruction_hosios`: at the efficient `(θ, R)`, (8.12)–(8.13) hold iff `β = η` (`R < 1`).
* `eq_8_23`: (8.13) with (8.11) is `pR + λp/(r + λ)∫_R^1 (s − R)dG = rU`;
  `destruction_lhs_hasDerivAt` (the Leibniz rule, via Miao's `jd_Phi_hasDerivAt`): its
  left-hand side has derivative `p(r + λG(R))/(r + λ)`; `destruction_lhs_strictMono`.
* `destruction_max`, `destruction_max_mf`: for every constant-returns matching function the
  equilibrium `R` and `rU` at any `β` are at most their efficient values ("job destruction is
  always too low"); `destruction_max_cd`: strictly, for `β ≠ η`, under Cobb–Douglas matching.
* `eq_8_38`, `destruction_beveridge`: (8.38), and with `R < R*` the Beveridge curve lies closer
  to the origin (Figure 8.1; via Miao's `jd_beveridge_shift`).

Departure: as in §8.1, the Euler conditions are identified with the Hamiltonian derivatives;
the planner's problem in `(u, y)` is not jointly concave (the term `(1 − u)∫_R^1 ps dG` is
bilinear), and optimality of (8.21)–(8.22) is not proved (see `docs/corrections.md`). The global
comparisons `destruction_max*` do not need it: they compare the equilibrium with the solution of
(8.21)–(8.22).
-/

namespace Pissarides.Efficiency

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (8.14)–(8.16), pp. 188–189: the planner's present-value Hamiltonian for job
creation and destruction, with `G(R)` the destruction probability and
`I(R) = ∫_R^1 ps dG(s)`:
`e^{−rt}(y + uz − pcθu) + μ₁[λG(R)(1 − u) − θq(θ)u] + μ₂[pθq(θ)u + λ(1 − u)I(R) − λy]`. -/
noncomputable def destruction_hamiltonian (q G I : ℝ → ℝ) (r p z c lam t u y θ R μ₁ μ₂ : ℝ) :
    ℝ :=
  Real.exp (-r * t) * (y + u * z - p * c * θ * u) + μ₁ * (lam * G R * (1 - u) - θ * q θ * u) +
    μ₂ * (p * θ * q θ * u + lam * (1 - u) * I R - lam * y)

/-- Pissarides, (8.17)–(8.20), p. 189: the Euler conditions are the Hamiltonian conditions.
`∂H/∂u + μ̇₁ = 0` is (8.17), `∂H/∂y + μ̇₂ = 0` is (8.18), `∂H/∂θ = 0` is (8.19) (with
`η = −θq′/q`) and `∂H/∂R = 0` is (8.20) (with `G′(R) = g` and `I′(R) = −pRg`). -/
theorem eq_8_17_8_20 {q G I : ℝ → ℝ} {r p z c lam t u y θ R μ₁ μ₂ q' g η : ℝ}
    (hq : HasDerivAt q q' θ) (hq0 : q θ ≠ 0) (hη : η = -θ * q' / q θ)
    (hG : HasDerivAt G g R) (hI : HasDerivAt I (-(p * R * g)) R) :
    HasDerivAt (fun x ↦ destruction_hamiltonian q G I r p z c lam t x y θ R μ₁ μ₂)
        (Real.exp (-r * t) * (z - p * c * θ) - (lam * G R + θ * q θ) * μ₁ +
          μ₂ * (p * θ * q θ - lam * I R)) u ∧
      HasDerivAt (fun x ↦ destruction_hamiltonian q G I r p z c lam t u x θ R μ₁ μ₂)
        (Real.exp (-r * t) - μ₂ * lam) y ∧
      HasDerivAt (fun x ↦ destruction_hamiltonian q G I r p z c lam t u y x R μ₁ μ₂)
        (-(Real.exp (-r * t) * p * c * u) - μ₁ * (1 - η) * q θ * u +
          μ₂ * p * (1 - η) * q θ * u) θ ∧
      HasDerivAt (fun x ↦ destruction_hamiltonian q G I r p z c lam t u y θ x μ₁ μ₂)
        (lam * g * (1 - u) * μ₁ - (1 - u) * lam * p * R * g * μ₂) R := by
  set E := Real.exp (-r * t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ ↦ y + x * z - p * c * θ * x) (1 * z - p * c * θ * 1) u :=
      (((hasDerivAt_id' u).mul_const z).const_add y).sub ((hasDerivAt_id' u).const_mul _)
    have h2 : HasDerivAt (fun x : ℝ ↦ lam * G R * (1 - x) - θ * q θ * x)
        (lam * G R * -1 - θ * q θ * 1) u :=
      (((hasDerivAt_id' u).const_sub 1).const_mul _).sub ((hasDerivAt_id' u).const_mul _)
    have h3 : HasDerivAt (fun x : ℝ ↦ p * θ * q θ * x + lam * (1 - x) * I R - lam * y)
        (p * θ * q θ * 1 + lam * -1 * I R) u :=
      ((((hasDerivAt_id' u).const_mul _).add ((((hasDerivAt_id' u).const_sub 1).const_mul
        lam).mul_const (I R))).sub_const _)
    have e : E * (z - p * c * θ) - (lam * G R + θ * q θ) * μ₁ + μ₂ * (p * θ * q θ - lam * I R) =
        E * (1 * z - p * c * θ * 1) + μ₁ * (lam * G R * -1 - θ * q θ * 1) +
          μ₂ * (p * θ * q θ * 1 + lam * -1 * I R) := by ring
    rw [e]
    exact ((h1.const_mul E).add (h2.const_mul μ₁)).add (h3.const_mul μ₂)
  · have h1 : HasDerivAt (fun x : ℝ ↦ x + u * z - p * c * θ * u) 1 y :=
      ((hasDerivAt_id' y).add_const _).sub_const _
    have h3 : HasDerivAt (fun x : ℝ ↦ p * θ * q θ * u + lam * (1 - u) * I R - lam * x)
        (-(lam * 1)) y :=
      ((hasDerivAt_id' y).const_mul lam).const_sub _
    have e : E - μ₂ * lam = E * 1 + 0 + μ₂ * -(lam * 1) := by ring
    rw [e]
    have h2 : HasDerivAt (fun _ : ℝ ↦ μ₁ * (lam * G R * (1 - u) - θ * q θ * u)) 0 y :=
      hasDerivAt_const _ _
    have := ((h1.const_mul E).add h2).add (h3.const_mul μ₂)
    convert this using 1
    funext x
    simp only [destruction_hamiltonian, Pi.add_apply]
    rfl
  · have hθq : HasDerivAt (fun x ↦ x * q x) (1 * q θ + θ * q') θ := (hasDerivAt_id' θ).mul hq
    have h1 : HasDerivAt (fun x : ℝ ↦ y + u * z - p * c * x * u) (-(p * c * 1 * u)) θ :=
      (((hasDerivAt_id' θ).const_mul (p * c)).mul_const u).const_sub _
    have h2 : HasDerivAt (fun x : ℝ ↦ lam * G R * (1 - u) - x * q x * u)
        (-((1 * q θ + θ * q') * u)) θ :=
      (hθq.mul_const u).const_sub _
    have h3 : HasDerivAt (fun x : ℝ ↦ p * (x * q x) * u + lam * (1 - u) * I R - lam * y)
        (p * (1 * q θ + θ * q') * u) θ := by
      simpa using ((hθq.const_mul p).mul_const u).add_const (lam * (1 - u) * I R - lam * y)
    have e : -(E * p * c * u) - μ₁ * (1 - η) * q θ * u + μ₂ * p * (1 - η) * q θ * u =
        E * -(p * c * 1 * u) + μ₁ * -((1 * q θ + θ * q') * u) +
          μ₂ * (p * (1 * q θ + θ * q') * u) := by
      rw [hη]; field_simp; ring
    rw [e]
    have := ((h1.const_mul E).add (h2.const_mul μ₁)).add (h3.const_mul μ₂)
    convert this using 1
    funext x
    simp only [destruction_hamiltonian, Pi.add_apply]
    ring
  · have h2 : HasDerivAt (fun x ↦ lam * G x * (1 - u) - θ * q θ * u) (lam * g * (1 - u)) R :=
      ((hG.const_mul lam).mul_const (1 - u)).sub_const _
    have h3 : HasDerivAt (fun x ↦ p * θ * q θ * u + lam * (1 - u) * I x - lam * y)
        (lam * (1 - u) * -(p * R * g)) R :=
      ((hI.const_mul (lam * (1 - u))).const_add _).sub_const _
    have h1 : HasDerivAt (fun _ : ℝ ↦ E * (y + u * z - p * c * θ * u)) 0 R := hasDerivAt_const _ _
    have e : lam * g * (1 - u) * μ₁ - (1 - u) * lam * p * R * g * μ₂ =
        0 + μ₁ * (lam * g * (1 - u)) + μ₂ * (lam * (1 - u) * -(p * R * g)) := by ring
    rw [e]
    exact (h1.add (h2.const_mul μ₁)).add (h3.const_mul μ₂)

/-- Pissarides, (8.15)–(8.16) and (8.20), p. 189 (the Leibniz rule): for a continuous density
`g`, `G(R) = ∫_0^R g` has derivative `g(R)`, and `I(R) = ∫_R^1 psg(s)ds` has derivative
`−pRg(R)`. -/
theorem destruction_leibniz {g : ℝ → ℝ} (hg : Continuous g) (p R : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g R) R ∧
      HasDerivAt (fun x ↦ ∫ s in x..(1 : ℝ), p * s * g s) (-(p * R * g R)) R := by
  have hf : Continuous fun s ↦ p * s * g s := by fun_prop
  refine ⟨intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 R)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt, ?_⟩
  exact intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable R 1)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- Pissarides, (8.16)–(8.17) and (8.22), p. 189: the output of continuing jobs splits as
`∫_R^1 ps dG = p[∫_R^1 (s − R)dG + R(1 − G(R))]` (with `∫_R^1` over `(R, ∞)`). -/
theorem destruction_option_identity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) (p R : ℝ) :
    ∫ s in Set.Ioi R, p * s ∂μ = p * (jd_Phi μ R + R * (1 - jd_G μ R)) := by
  rw [jd_Phi_eq_setIntegral, jd_one_sub_G, integral_const_mul]
  congr 1
  have h1 : IntegrableOn (fun s ↦ s - R) (Set.Ioi R) μ :=
    (hint.sub (integrable_const R)).integrableOn
  have h2 : ∫ s in Set.Ioi R, (s - R) ∂μ + ∫ _s in Set.Ioi R, R ∂μ = ∫ s in Set.Ioi R, s ∂μ := by
    rw [← integral_add h1 (integrable_const R).integrableOn]
    simp
  rw [← h2, setIntegral_const, smul_eq_mul, mul_comm]

/-- Pissarides, (8.21)–(8.22), p. 189: "Evaluating the Euler conditions in the steady state and
getting rid of the co-states `μ₁` and `μ₂`". If (8.17)–(8.20) hold at a date with
`μ̇ᵢ = −rμᵢ` (constant current-value costates), `0 < u < 1`, `G′(R) = g > 0`, `λ > 0`,
`q(θ) > 0`, `η < 1`, and `I = ∫_R^1 ps dG = p[∫_R^1 (s − R)dG + R(1 − G(R))]`, then (8.21)
and (8.22) hold: Chapter 2's job creation and destruction conditions at the share `η`. -/
theorem eq_8_21_8_22 {μ : Measure ℝ} {q : ℝ → ℝ} {r p z c lam t u θ R g I μ₁ μ₂ μ₁' μ₂' η : ℝ}
    (hrl : 0 < r + lam) (hlam : 0 < lam) (hp : 0 < p) (hu0 : 0 < u) (hu1 : u < 1) (hg : 0 < g)
    (hq : 0 < q θ) (hη : η < 1) (hI : I = p * (jd_Phi μ R + R * (1 - jd_G μ R)))
    (h17 : Real.exp (-r * t) * (z - p * c * θ) - (lam * jd_G μ R + θ * q θ) * μ₁ + μ₁' +
      μ₂ * (p * θ * q θ - lam * I) = 0)
    (h18 : Real.exp (-r * t) - μ₂ * lam + μ₂' = 0)
    (h19 : -(Real.exp (-r * t) * p * c * u) - μ₁ * (1 - η) * q θ * u +
      μ₂ * p * (1 - η) * q θ * u = 0)
    (h20 : lam * g * (1 - u) * μ₁ - (1 - u) * lam * p * R * g * μ₂ = 0)
    (hss₁ : μ₁' = -r * μ₁) (hss₂ : μ₂' = -r * μ₂) :
    JobDestruction.equilibrium_JC q r lam η c R θ ∧
      JobDestruction.equilibrium_JD μ r lam η p c z R θ := by
  have hE := Real.exp_pos (-r * t)
  generalize Real.exp (-r * t) = E at *
  subst hss₁ hss₂ hI
  have h1η : 0 < 1 - η := by linarith
  have hμ₂ : μ₂ = E / (r + lam) := by
    rw [eq_div_iff hrl.ne']; linarith
  have hμ₁ : μ₁ = p * R * μ₂ := by
    have h0 : (lam * g * (1 - u)) * (μ₁ - p * R * μ₂) = 0 := by linear_combination h20
    have hne : lam * g * (1 - u) ≠ 0 := by
      have : 0 < 1 - u := by linarith
      positivity
    linarith [(mul_eq_zero.mp h0).resolve_left hne]
  have hJC : (1 - η) * (1 - R) * q θ = c * (r + lam) := by
    have h0 : u * (E * (p * ((1 - η) * (1 - R) * q θ - c * (r + lam)))) = 0 := by
      rw [hμ₁, hμ₂] at h19
      field_simp at h19
      linear_combination h19
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hu0.ne'
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hE.ne'
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hp.ne'
    linarith
  refine ⟨?_, ?_⟩
  · unfold JobDestruction.equilibrium_JC
    rw [div_eq_div_iff hrl.ne' hq.ne']
    linarith
  · unfold JobDestruction.equilibrium_JD
    rw [hμ₁, hμ₂] at h17
    field_simp at h17
    have h0 : E * ((1 - η) * p * (r + lam) * (R * p - z) - η * c * (r + lam) * p * θ * p +
        lam * (1 - η) * p * jd_Phi μ R * p) = 0 := by
      linear_combination (-(1 - η) * p) * h17 + (E * p * θ * p) * hJC
    have hK := (mul_eq_zero.mp h0).resolve_left hE.ne'
    have hpne := hp.ne'
    have h1ηne := h1η.ne'
    have hrlne := hrl.ne'
    have e : R - z / p - η * c / (1 - η) * θ + lam / (r + lam) * jd_Phi μ R =
        ((1 - η) * p * (r + lam) * (R * p - z) - η * c * (r + lam) * p * θ * p +
          lam * (1 - η) * p * jd_Phi μ R * p) / ((1 - η) * p * (r + lam) * p) := by
      field_simp
    rw [e, hK, zero_div]

/-- Pissarides, (8.21)–(8.22) versus (8.12)–(8.13), p. 189: "social efficiency is again feasible
and is obtained if the share of labor is `η(θ)`": at a solution `(θ, R)`, `R < 1`, of
(8.21)–(8.22), the equilibrium conditions (8.12)–(8.13) hold iff `β = η`. -/
theorem destruction_hosios {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β η p c z R θ : ℝ}
    (hrl : 0 < r + lam) (hR : R < 1)
    (hCs : JobDestruction.equilibrium_JC q r lam η c R θ)
    (hDs : JobDestruction.equilibrium_JD μ r lam η p c z R θ) :
    (JobDestruction.equilibrium_JC q r lam β c R θ ∧
        JobDestruction.equilibrium_JD μ r lam β p c z R θ) ↔ β = η := by
  constructor
  · rintro ⟨hC, -⟩
    unfold JobDestruction.equilibrium_JC at hC hCs
    rw [← hCs, div_left_inj' hrl.ne'] at hC
    have h1R : (1 - R) ≠ 0 := by linarith
    have := mul_right_cancel₀ h1R hC
    linarith
  · rintro rfl
    exact ⟨hCs, hDs⟩

/-- Pissarides, (8.23), p. 190: "we note from (8.13) and (8.11), that the reservation
productivity satisfies `pR + λp/(r + λ)∫_R^1 (s − R)dG(s) = rU`", with
`rU = z + β/(1 − β)pcθ` (`p > 0`). -/
theorem eq_8_23 {μ : Measure ℝ} {r lam β p c z R θ : ℝ} (hp : 0 < p) :
    JobDestruction.equilibrium_JD μ r lam β p c z R θ ↔
      p * R + lam * p / (r + lam) * jd_Phi μ R = z + β / (1 - β) * p * c * θ := by
  have hz : p * (z / p) = z := by field_simp
  have e1 : p * R + lam * p / (r + lam) * jd_Phi μ R =
      p * (R + lam / (r + lam) * jd_Phi μ R) := by ring
  have e2 : z + β / (1 - β) * p * c * θ = p * (z / p + β * c / (1 - β) * θ) := by
    rw [mul_add, hz]; ring
  rw [e1, e2, JobDestruction.equilibrium_JD_iff]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hp.ne' h⟩

/-- Pissarides, (8.23), p. 190 (the Leibniz rule for `∫_R^1 (s − R)dG`, reusing Miao's
`jd_Phi_hasDerivAt`): at a non-atom `R` of `G`, the left-hand side of (8.23) has derivative
`p(r + λG(R))/(r + λ)`. -/
theorem destruction_lhs_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) {r lam p R : ℝ} (hrl : 0 < r + lam) (hR : μ {R} = 0) :
    HasDerivAt (fun x ↦ p * x + lam * p / (r + lam) * jd_Phi μ x)
      (p * (r + lam * jd_G μ R) / (r + lam)) R := by
  have h := ((hasDerivAt_id' R).const_mul p).add ((jd_Phi_hasDerivAt hint hR).const_mul
    (lam * p / (r + lam)))
  convert h using 1
  rw [← jd_one_sub_G]
  field_simp
  ring

/-- Pissarides, (8.23), p. 190: for `r > 0`, `λ ≥ 0`, `p > 0` the left-hand side of (8.23),
the expected profit from the marginal job, is strictly increasing in `R` (Chapter 2's
`distribution_D_strictMono`). -/
theorem destruction_lhs_strictMono {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) {r lam p : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hp : 0 < p) :
    StrictMono (fun x ↦ p * x + lam * p / (r + lam) * jd_Phi μ x) := by
  have ha0 : 0 ≤ lam / (r + lam) := div_nonneg hlam (by linarith)
  have ha1 : lam / (r + lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  intro x y hxy
  have h := JobDestruction.distribution_D_strictMono hint ha0 ha1 hxy
  simp only at h ⊢
  have e : ∀ w, p * w + lam * p / (r + lam) * jd_Phi μ w =
      p * (w + lam / (r + lam) * jd_Phi μ w) := fun w ↦ by ring
  rw [e, e]
  exact mul_lt_mul_of_pos_left h hp

/-- Pissarides, p. 190, the core comparison: "the decentralized value of the reservation
productivity is always too low ... at given unemployment, there is always too little job
destruction". Let `F(x) = xq(x)` lie below its tangent at `θ*` with slope `F′ = q(θ*)(1 − η)`,
`(θ*, R*)` solve (8.21)–(8.22) and `(θ, R)` solve (8.12)–(8.13) at `β < 1`. Then `R ≤ R*` and
`rU ≤ rU*`; and `R = R*` forces equality in the tangent inequality. -/
theorem destruction_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) {q F : ℝ → ℝ} {r lam β η p c z R θ Rs θs F' : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs)
    (hq : ∀ x > 0, 0 < q x) (hβ1 : β < 1) (hη1 : η < 1) (hF : ∀ x > 0, F x = x * q x)
    (hF' : F' = q θs * (1 - η)) (htan : F θ ≤ F θs + F' * (θ - θs))
    (hC : JobDestruction.equilibrium_JC q r lam β c R θ)
    (hD : JobDestruction.equilibrium_JD μ r lam β p c z R θ)
    (hCs : JobDestruction.equilibrium_JC q r lam η c Rs θs)
    (hDs : JobDestruction.equilibrium_JD μ r lam η p c z Rs θs) :
    R ≤ Rs ∧ z + β / (1 - β) * p * c * θ ≤ z + η / (1 - η) * p * c * θs ∧
      (R = Rs → F θ = F θs + F' * (θ - θs)) := by
  have hrl : 0 < r + lam := by linarith
  have hL := destruction_lhs_strictMono hint hr hlam hp
  have hx := (eq_8_23 hp).mp hD
  have hxs := (eq_8_23 hp).mp hDs
  set x := β / (1 - β) * p * c * θ with hxdef
  set xs := η / (1 - η) * p * c * θs with hxsdef
  have hqθ := hq θ hθ
  have hqs := hq θs hθs
  -- the surplus identity `x = p[F(θ)(1 − R)/(r + λ) − cθ]`
  have hid : ∀ b T S, b < 1 → 0 < S → JobDestruction.equilibrium_JC q r lam b c T S →
        b / (1 - b) * p * c * S = p * (S * q S * (1 - T) / (r + lam) - c * S) := by
    intro b T S hb hS hJC
    unfold JobDestruction.equilibrium_JC at hJC
    have h1 : 0 < 1 - b := by linarith
    have hqS := hq S hS
    rw [div_eq_div_iff hrl.ne' hqS.ne'] at hJC
    have e : b / (1 - b) * p * c * S - p * (S * q S * (1 - T) / (r + lam) - c * S) =
        p * S * (c * (r + lam) - (1 - b) * (1 - T) * q S) / ((1 - b) * (r + lam)) := by
      field_simp
      ring
    rw [← sub_eq_zero, e, hJC, sub_self, mul_zero, zero_div]
  have hfoc : F' * (1 - Rs) / (r + lam) = c := by
    unfold JobDestruction.equilibrium_JC at hCs
    rw [hF']
    field_simp at hCs ⊢
    linarith
  have h1Rs : 0 < 1 - Rs := by
    have : 0 < F' * (1 - Rs) / (r + lam) := by rw [hfoc]; exact hc
    have hF'0 : 0 < F' := by rw [hF']; exact mul_pos hqs (by linarith)
    have := (div_pos_iff.mp this)
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · exact pos_of_mul_pos_right h hF'0.le
    · linarith
  have hx' := hid β R θ hβ1 hθ hC
  have hxs' := hid η Rs θs hη1 hθs hCs
  rw [← hF θ hθ] at hx'
  rw [← hF θs hθs] at hxs'
  have hFθ : 0 < F θ := by rw [hF θ hθ]; exact mul_pos hθ hqθ
  -- `x − xs ≤ pF(θ)(Rs − R)/(r + λ)`, with the gap from the tangent inequality
  have hkey : x - xs = p * (1 - Rs) / (r + lam) * (F θ - (F θs + F' * (θ - θs))) +
      p * F θ * (Rs - R) / (r + lam) := by
    rw [hxdef, hxsdef, hx', hxs', ← hfoc]
    field_simp
    ring
  have hgap : p * (1 - Rs) / (r + lam) * (F θ - (F θs + F' * (θ - θs))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hRle : R ≤ Rs := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := hL hlt
    have h2 : p * F θ * (Rs - R) / (r + lam) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hp hFθ) (by linarith)) hrl
    linarith
  refine ⟨hRle, ?_, fun he ↦ ?_⟩
  · have := hL.monotone hRle
    linarith
  · subst he
    have hxe : x = xs := by linarith
    have h3 : p * (1 - R) / (r + lam) * (F θ - (F θs + F' * (θ - θs))) = 0 := by
      rw [sub_self, mul_zero, zero_div, add_zero] at hkey
      linarith
    have hpos : p * (1 - R) / (r + lam) ≠ 0 := by positivity
    have := (mul_eq_zero.mp h3).resolve_left hpos
    linarith

/-- Pissarides, p. 190, for every constant-returns matching function `m` (with `q`
differentiable at `θ*`, `η* = η(θ*) < 1`): the equilibrium reservation productivity and return
to search at any `β < 1` are at most their efficient values, `R ≤ R*` and `rU ≤ rU*`. -/
theorem destruction_max_mf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) (MF : DMMatchingFn) {r lam β p c z R θ Rs θs q' : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs)
    (hβ1 : β < 1) (hη1 : dm_xi MF θs < 1) (hq' : HasDerivAt (dm_q MF) q' θs)
    (hC : JobDestruction.equilibrium_JC (dm_q MF) r lam β c R θ)
    (hD : JobDestruction.equilibrium_JD μ r lam β p c z R θ)
    (hCs : JobDestruction.equilibrium_JC (dm_q MF) r lam (dm_xi MF θs) c Rs θs)
    (hDs : JobDestruction.equilibrium_JD μ r lam (dm_xi MF θs) p c z Rs θs) :
    R ≤ Rs ∧ z + β / (1 - β) * p * c * θ ≤
      z + dm_xi MF θs / (1 - dm_xi MF θs) * p * c * θs := by
  obtain ⟨h1, h2, -⟩ := destruction_max hint hr hlam hp hc hθ hθs (fun x hx ↦ dm_q_pos MF hx) hβ1
    hη1 (fun x hx ↦ (dm_jobFinding MF hx).symm) rfl (rts_tangent MF hθ hθs hq') hC hD hCs hDs
  exact ⟨h1, h2⟩

/-- Pissarides, p. 190: "if job creation is not at the efficient level, job destruction is
always too low", strictly, under Cobb–Douglas matching `m = m₀u^ηv^{1−η}`: if `β ≠ η` then
`R < R*` and `rU < rU*`. -/
theorem destruction_max_cd {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) {m₀ η : ℝ} (hm : 0 < m₀) (hη0 : 0 < η) (hη1 : η < 1)
    {r lam β p c z R θ Rs θs : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hp : 0 < p) (hc : 0 < c)
    (hθ : 0 < θ) (hθs : 0 < θs) (hβ1 : β < 1) (hne : β ≠ η)
    (hC : JobDestruction.equilibrium_JC (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam β c R θ)
    (hD : JobDestruction.equilibrium_JD μ r lam β p c z R θ)
    (hCs : JobDestruction.equilibrium_JC (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam η c Rs θs)
    (hDs : JobDestruction.equilibrium_JD μ r lam η p c z Rs θs) :
    R < Rs ∧ z + β / (1 - β) * p * c * θ < z + η / (1 - η) * p * c * θs := by
  set MF := dm_cdMatching m₀ η hm hη0 hη1
  have hF : ∀ x > 0, MF.M 1 x = x * dm_q MF x := fun x hx ↦ (dm_jobFinding MF hx).symm
  have htan : MF.M 1 θ ≤ MF.M 1 θs + dm_q MF θs * (1 - η) * (θ - θs) := by
    by_cases he : θ = θs
    · rw [he]; simp
    · exact (rts_tangent_cd hm hη0 hη1 hθ hθs he).le
  obtain ⟨h1, h2, h3⟩ := destruction_max hint hr hlam hp hc hθ hθs (fun x hx ↦ dm_q_pos MF hx)
    hβ1 hη1 hF rfl htan hC hD hCs hDs
  have hRne : R ≠ Rs := by
    intro he
    have hteq := h3 he
    have hθe : θ = θs := by
      by_contra hθne
      have := rts_tangent_cd hm hη0 hη1 hθ hθs hθne
      linarith
    subst he hθe
    have hR1 : R < 1 := JobDestruction.equilibrium_R_lt_one (by linarith) hη1 hc
      (dm_q_pos MF hθ) hCs
    exact hne ((destruction_hosios (by linarith) hR1 hCs hDs).mp ⟨hC, hD⟩)
  refine ⟨lt_of_le_of_ne h1 hRne, lt_of_le_of_ne h2 fun he ↦ hRne ?_⟩
  have hx := (eq_8_23 hp).mp hD
  have hxs := (eq_8_23 hp).mp hDs
  exact (destruction_lhs_strictMono hint hr hlam hp).injective (by linarith)

/-- Pissarides, (8.38), p. 200: the steady state of (8.15), `λG(R)(1 − u) = θq(θ)u`, is
`u = λG(R)/(λG(R) + θq(θ))`. -/
theorem eq_8_38 {lam G f u : ℝ} (hpos : 0 < lam * G + f) :
    lam * G * (1 - u) = f * u ↔ u = lam * G / (lam * G + f) := by
  rw [eq_div_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 201 and Figure 8.1: "the Beveridge curve in (8.38) lies too close to the
origin if `β ≠ η`". With `R ≤ R*`, at every tightness steady-state unemployment
`λG(R)/(λG(R) + θq)` is at most its value at `R*`; and if `G(R) < G(R*)` then, in
vacancy–unemployment space, at every unemployment rate the curve at `R` has fewer vacancies than
the curve at `R*` (Miao's `jd_beveridge_shift`). -/
theorem destruction_beveridge {μ : Measure ℝ} [IsFiniteMeasure μ] {q : ℝ → ℝ}
    {lam R Rs f u v v' : ℝ} (hlam : 0 < lam) (hf : 0 < f) (hRR : R ≤ Rs)
    (hmono : StrictMonoOn (fun θ ↦ θ * q θ) (Set.Ioi 0)) (hu0 : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv' : 0 < v') :
    lam * jd_G μ R / (lam * jd_G μ R + f) ≤ lam * jd_G μ Rs / (lam * jd_G μ Rs + f) ∧
      (jd_G μ R < jd_G μ Rs → lam * jd_G μ Rs * (1 - u) = v * q (v / u) →
        lam * jd_G μ R * (1 - u) = v' * q (v' / u) → v' < v) := by
  have hG : jd_G μ R ≤ jd_G μ Rs := measureReal_mono (Set.Iic_subset_Iic.mpr hRR)
  have hG0 : 0 ≤ jd_G μ R := measureReal_nonneg
  refine ⟨?_, fun hlt hBC hBC' ↦ ?_⟩
  · have hd1 : 0 < lam * jd_G μ R + f := add_pos_of_nonneg_of_pos (mul_nonneg hlam.le hG0) hf
    have hd2 : 0 < lam * jd_G μ Rs + f :=
      add_pos_of_nonneg_of_pos (mul_nonneg hlam.le (hG0.trans hG)) hf
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith [mul_le_mul_of_nonneg_left hG (mul_nonneg hlam.le hf.le)]
  · exact jd_beveridge_shift hmono hu0 hu1 hv hv' (mul_lt_mul_of_pos_left hlt hlam) hBC hBC'

end Pissarides.Efficiency
