/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISJobDestruction.Capital
import PISJobDestruction.Flows

/-!
# §2.5: out-of-steady-state dynamics (reduced form)

Pissarides, §2.5, pp. 59–63. The book asserts, without derivation ("an exercise not pursued
here", p. 60), that after an unanticipated parameter change `R`, `θ` and `w(x)` jump to their new
steady-state values. The full dynamics, with the cross-sectional distribution of productivity as
a state variable and the transversality argument behind the jump, are beyond the text and are
deferred. Here the book's assertion is a hypothesis (`R(t) = R′`, `θ(t) = θ′` for `t ≥ 0`), with a
proved instance (`dynamics_jump_instance`), and its reduced-form consequences are proved.

* `dynamics_destroyed`: starting from the steady-state cross-section of employed jobs
  (`capital_crossSection`), a new reservation productivity `R′ < 1` destroys at once the jobs on
  `(R, R′]`, of mass `(1 − u)[G(max(R, R′)) − G(R)]`.
* `dynamics_jump`, `dynamics_no_jump`, `dynamics_asymmetry`: if `R′ > R` the mass
  `[G(R′) − G(R)](1 − u)` is destroyed on impact; if `R′ ≤ R` nothing jumps (p. 60).
* `dynamics_u_path`: under the assertion, unemployment then follows (2.2) with job destruction
  rate `λG(R′)` and job-finding rate `θ′q(θ′)` from its post-impact value, converges to the new
  steady state, and the job creation rate converges to the new job destruction rate `λG(R′)`.
* `dynamics_ratio_mono`, `dynamics_impact_p_up`, `dynamics_impact_p_down`, `dynamics_impact_mps`,
  `dynamics_impact_mps_neg`: the impact responses of Figure 2.3 (pp. 61–63).

Correction (p. 60): the interval written "`(R′, R)`" (twice), with `R′ > R`, is `(R, R′)`.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, p. 60: starting from the steady-state cross-section of employed jobs, a new
reservation productivity `R′ < 1` (with `R < 1`) destroys at once the jobs with productivity at
most `R′`, of mass `(1 − u)[G(max(R, R′)) − G(R)]`. -/
theorem dynamics_destroyed (μ : Measure ℝ) [IsProbabilityMeasure μ] {R R' u : ℝ} (hR' : R' < 1)
    (hu1 : u ≤ 1) :
    (capital_crossSection μ R u).real (Set.Iic R') =
      (1 - u) * (jd_G μ (max R R') - jd_G μ R) := by
  have hi : Integrable ((Set.Iic R').indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [← integral_indicator_one measurableSet_Iic, capital_crossSection_integral hu1 hi,
    setIntegral_indicator measurableSet_Iic]
  have h1 : (1 : ℝ) ∉ Set.Iic R' := by simp [hR']
  simp only [Set.indicator_of_notMem h1, mul_zero, zero_add, Pi.one_apply, integral_const,
    smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
  rw [Set.Ioi_inter_Iic]
  rcases le_total R R' with h | h
  · rw [max_eq_right h]
    have hU : Set.Iic R ∪ Set.Ioc R R' = Set.Iic R' := Set.Iic_union_Ioc_eq_Iic h
    have hD : Disjoint (Set.Iic R) (Set.Ioc R R') :=
      Set.disjoint_left.mpr fun x hx hx' => absurd hx (not_le.mpr hx'.1)
    have := measureReal_union hD measurableSet_Ioc (μ := μ)
    rw [hU] at this
    unfold jd_G
    rw [this]
    ring
  · rw [max_eq_left h, Set.Ioc_eq_empty (not_lt.mpr h)]
    simp

/-- Pissarides, p. 60: "Suppose that a parametric change increases the equilibrium reservation
productivity from `R` to some other value `R′`. ... the jobs with idiosyncratic productivity `x`
in the range `R ≤ x < R′` become unprofitable and close down. If initially the economy was in a
steady state, the set of jobs that close down has nontrivial mass `[G(R′) − G(R)](1 − u)`. The
job destruction flow and the unemployment rate immediately increase by this number": for
`R < R′ < 1` the destroyed mass is `(1 − u)[G(R′) − G(R)]`, and unemployment jumps to
`u + (1 − u)[G(R′) − G(R)]`. -/
theorem dynamics_jump (μ : Measure ℝ) [IsProbabilityMeasure μ] {R R' u : ℝ} (hRR : R < R')
    (hR' : R' < 1) (hu1 : u ≤ 1) :
    (capital_crossSection μ R u).real (Set.Iic R') = (1 - u) * (jd_G μ R' - jd_G μ R) ∧
      u + (capital_crossSection μ R u).real (Set.Iic R') =
        u + (jd_G μ R' - jd_G μ R) * (1 - u) := by
  rw [dynamics_destroyed μ hR' hu1, max_eq_right hRR.le]
  exact ⟨rfl, by ring⟩

/-- Pissarides, p. 60: "The jump in unemployment is asymmetric, in the sense that it does not
take place if the reservation productivity falls": for `R′ ≤ R` (and `R′ < 1`) no job of the
steady-state cross-section is destroyed on impact. -/
theorem dynamics_no_jump (μ : Measure ℝ) [IsProbabilityMeasure μ] {R R' u : ℝ} (hRR : R' ≤ R)
    (hR' : R' < 1) (hu1 : u ≤ 1) : (capital_crossSection μ R u).real (Set.Iic R') = 0 := by
  rw [dynamics_destroyed μ hR' hu1, max_eq_left hRR, sub_self, mul_zero]

/-- Pissarides, pp. 60 and 63 ("there is an asymmetry in the behavior of the job destruction
rate, with a bigger initial jump when the change is positive"): for `u < 1` and `R′ < 1`, the
mass destroyed on impact is positive iff `R < R′` and `G(R) < G(R′)`. -/
theorem dynamics_asymmetry (μ : Measure ℝ) [IsProbabilityMeasure μ] {R R' u : ℝ} (hR' : R' < 1)
    (hu1 : u < 1) :
    0 < (capital_crossSection μ R u).real (Set.Iic R') ↔ R < R' ∧ jd_G μ R < jd_G μ R' := by
  rw [dynamics_destroyed μ hR' hu1.le]
  have hu : 0 < 1 - u := by linarith
  constructor
  · intro h
    have hG : jd_G μ R < jd_G μ (max R R') := by
      by_contra hc
      have hc' := not_lt.mp hc
      have := mul_nonpos_of_nonneg_of_nonpos hu.le
        (show jd_G μ (max R R') - jd_G μ R ≤ 0 by linarith)
      linarith
    rcases le_total R R' with h' | h'
    · rcases h'.lt_or_eq with h'' | h''
      · rw [max_eq_right h''.le] at hG; exact ⟨h'', hG⟩
      · rw [h'', max_self] at hG; exact absurd hG (lt_irrefl _)
    · rw [max_eq_left h'] at hG; exact absurd hG (lt_irrefl _)
  · rintro ⟨h1, h2⟩
    rw [max_eq_right h1.le]
    exact mul_pos hu (by linarith)

/-- Pissarides, pp. 59–60 (the reduced form of the dynamics): under the book's assertion that `R`
and `θ` are at their new steady-state values `R′`, `θ′` for all `t ≥ 0`, unemployment follows
(2.2), `u̇ = λG(R′)(1 − u) − θ′q(θ′)u`, from its post-impact value; then
`u(t) = u* + (u(0) − u*)e^{−(λG(R′) + θ′q(θ′))t}`, `u(t) → u* = λG(R′)/(λG(R′) + θ′q(θ′))`, and the
job creation rate `θ′q(θ′)u(t)/(1 − u(t))` converges to the job destruction rate `λG(R′)`
("Slower dynamic adjustments in unemployment follow this jump ... according to equation
(2.2)"). -/
theorem dynamics_u_path (μ : Measure ℝ) {q Rp θp u : ℝ → ℝ} {lam R' θ' : ℝ}
    (hlG : 0 < lam * jd_G μ R') (hf : 0 < θ' * q θ')
    (hjump : ∀ t, 0 ≤ t → Rp t = R' ∧ θp t = θ')
    (hu : ∀ t, 0 ≤ t → HasDerivAt u
      (lam * jd_G μ (Rp t) * (1 - u t) - θp t * q (θp t) * u t) t) :
    (∀ t, 0 ≤ t → u t = lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ') +
      (u 0 - lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ')) *
        Real.exp (-(lam * jd_G μ R' + θ' * q θ') * t)) ∧
      Tendsto u atTop (𝓝 (lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ'))) ∧
      Tendsto (fun t => θ' * q θ' * u t / (1 - u t)) atTop (𝓝 (lam * jd_G μ R')) := by
  have hu' : ∀ t, 0 ≤ t → HasDerivAt u
      (lam * jd_G μ R' * (1 - u t) - θ' * q θ' * u t) t := fun t ht => by
    obtain ⟨h1, h2⟩ := hjump t ht
    have := hu t ht
    rw [h1, h2] at this
    exact this
  have hs : lam * jd_G μ R' + θ' * q θ' ≠ 0 := by linarith
  have hconv := (eq_2_2_converges (GR := jd_G μ R') hlG hf hu').1
  refine ⟨fun t ht => eq_2_2_unique hs hu' ht, hconv, ?_⟩
  set us := lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ') with hus
  have hus1 : 1 - us ≠ 0 := by
    have := (eq_2_3 (u := 0) hlG hf).2.2
    rw [← hus] at this
    linarith
  have hlim := (hconv.const_mul (θ' * q θ')).div (tendsto_const_nhds.sub hconv) hus1
  have e : θ' * q θ' * us / (1 - us) = lam * jd_G μ R' := by
    rw [div_eq_iff hus1, hus]
    field_simp
    ring
  rw [e] at hlim
  exact hlim

/-- Pissarides, pp. 59–60 (the assertion of `dynamics_u_path` has an instance): if `(R′, θ′)` is
an equilibrium (2.14)–(2.15) with `λG(R′) + θ′q(θ′) ≠ 0`, then for any post-impact unemployment
`u₁` the constant paths `R(t) = R′`, `θ(t) = θ′` satisfy (2.14)–(2.15) at every `t ≥ 0`, and the
solution of (2.2) from `u₁` satisfies all hypotheses of `dynamics_u_path`. -/
theorem dynamics_jump_instance (μ : Measure ℝ) {q : ℝ → ℝ} {r lam β p c z R' θ' u₁ : ℝ}
    (hs : lam * jd_G μ R' + θ' * q θ' ≠ 0) (hC : equilibrium_JC q r lam β c R' θ')
    (hD : equilibrium_JD μ r lam β p c z R' θ') :
    ∃ Rp θp u : ℝ → ℝ, (∀ t, 0 ≤ t → Rp t = R' ∧ θp t = θ') ∧
      (∀ t, 0 ≤ t → equilibrium_JC q r lam β c (Rp t) (θp t) ∧
        equilibrium_JD μ r lam β p c z (Rp t) (θp t)) ∧ u 0 = u₁ ∧
      ∀ t, 0 ≤ t → HasDerivAt u (lam * jd_G μ (Rp t) * (1 - u t) - θp t * q (θp t) * u t) t := by
  refine ⟨fun _ => R', fun _ => θ', fun s => lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ') +
    (u₁ - lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ')) *
      Real.exp (-(lam * jd_G μ R' + θ' * q θ') * s),
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨hC, hD⟩, by simp, fun t _ => ?_⟩
  exact eq_2_2_solution lam (jd_G μ R') (θ' * q θ') u₁ t hs

/-- Pissarides, p. 61 (the job creation rate at given employment): `u ↦ u/(1 − u)` is strictly
increasing on `(−∞, 1)`, so for `0 ≤ f ≤ f′` and `0 ≤ u ≤ u′ < 1`,
`fu/(1 − u) ≤ f′u′/(1 − u′)`. -/
theorem dynamics_ratio_mono {f f' u u' : ℝ} (hf : 0 ≤ f) (hff : f ≤ f') (hu : 0 ≤ u)
    (huu : u ≤ u') (hu' : u' < 1) : f * u / (1 - u) ≤ f' * u' / (1 - u') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : f * u ≤ f' * u' := mul_le_mul hff huu hu (by linarith)
  have h2 : 0 ≤ f' * u' := by nlinarith
  nlinarith

/-- Pissarides, p. 61 and Figure 2.3, panel a (a rise in `p`): `R` falls to `R′ ≤ R` and the
job-finding rate rises from `f = θq(θ)` to `f′ = θ′q(θ′) > f`. On impact no jobs are destroyed, the
job destruction rate does not rise, `λG(R′) ≤ λG(R)`, and the job creation rate at the given
`u ∈ (0, 1)` jumps up, `fu/(1 − u) < f′u/(1 − u)` ("from its initial value A to a new value B");
starting from the old steady state, the new steady-state unemployment is lower. -/
theorem dynamics_impact_p_up (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam R R' u f f' : ℝ}
    (hlam : 0 ≤ lam) (hRR : R' ≤ R) (hR' : R' < 1) (hu0 : 0 < u) (hu1 : u < 1) (hf : 0 < f)
    (hff : f < f') (hlG : 0 < lam * jd_G μ R)
    (hss : u = lam * jd_G μ R / (lam * jd_G μ R + f)) :
    (capital_crossSection μ R u).real (Set.Iic R') = 0 ∧ lam * jd_G μ R' ≤ lam * jd_G μ R ∧
      f * u / (1 - u) < f' * u / (1 - u) ∧
      lam * jd_G μ R' / (lam * jd_G μ R' + f') < u := by
  have hG : lam * jd_G μ R' ≤ lam * jd_G μ R :=
    mul_le_mul_of_nonneg_left (jd_G_mono μ hRR) hlam
  have hG' : 0 ≤ lam * jd_G μ R' := mul_nonneg hlam (jd_G_mem μ R').1
  refine ⟨dynamics_no_jump μ hRR hR' hu1.le, hG,
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hff hu0) (by linarith), ?_⟩
  rw [hss, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, pp. 61–62 and Figure 2.3, panel b (a fall in `p`): `R` rises to `R′ ∈ (R, 1)`
and the job-finding rate falls to `f′`. On impact the mass `[G(R′) − G(R)](1 − u)` is destroyed
and unemployment jumps to `u₁ = u + [G(R′) − G(R)](1 − u) ≥ u`; the job destruction rate then
stays at `λG(R′) ≥ λG(R)`; and because `u₁ ≥ u` the job creation rate `f′u₁/(1 − u₁)` "does not
fall by the full amount that would have fallen at given `u`" (when `G(R′) < 1`). -/
theorem dynamics_impact_p_down (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam R R' u f' : ℝ}
    (hlam : 0 ≤ lam) (hRR : R < R') (hR' : R' < 1) (hu0 : 0 ≤ u) (hu1 : u < 1) (hf' : 0 ≤ f')
    (hG1 : jd_G μ R' < 1) :
    (capital_crossSection μ R u).real (Set.Iic R') = (jd_G μ R' - jd_G μ R) * (1 - u) ∧
    u ≤ u + (jd_G μ R' - jd_G μ R) * (1 - u) ∧ u + (jd_G μ R' - jd_G μ R) * (1 - u) < 1 ∧
      lam * jd_G μ R ≤ lam * jd_G μ R' ∧
      f' * u / (1 - u) ≤ f' * (u + (jd_G μ R' - jd_G μ R) * (1 - u)) /
        (1 - (u + (jd_G μ R' - jd_G μ R) * (1 - u))) := by
  have hGG := jd_G_mono μ hRR.le
  have hG0 := (jd_G_mem μ R).1
  have h1 : u ≤ u + (jd_G μ R' - jd_G μ R) * (1 - u) := by nlinarith
  have h2 : u + (jd_G μ R' - jd_G μ R) * (1 - u) < 1 := by nlinarith
  refine ⟨?_, h1, h2, mul_le_mul_of_nonneg_left hGG hlam,
    dynamics_ratio_mono hf' le_rfl hu0 h1 h2⟩
  rw [(dynamics_jump μ hRR hR' hu1.le).1]
  ring

/-- Pissarides, pp. 61–63 (a mean-preserving spread): "After the spread, both the reservation
productivity and market tightness increase. On impact, a mass of jobs is destroyed ... the job
creation rate first rises": with `R < R′ < 1`, `f < f′`, `G(R′) < 1`, unemployment rises on impact
to `u₁ ≥ u`, the job destruction rate does not fall, and the job creation rate rises,
`fu/(1 − u) < f′u₁/(1 − u₁)`. -/
theorem dynamics_impact_mps (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam R R' u f f' : ℝ}
    (hlam : 0 ≤ lam) (hRR : R < R') (hR' : R' < 1) (hu0 : 0 < u) (hu1 : u < 1) (hf : 0 ≤ f)
    (hff : f < f') (hG1 : jd_G μ R' < 1) :
    (capital_crossSection μ R u).real (Set.Iic R') = (jd_G μ R' - jd_G μ R) * (1 - u) ∧
    u ≤ u + (jd_G μ R' - jd_G μ R) * (1 - u) ∧ lam * jd_G μ R ≤ lam * jd_G μ R' ∧
      f * u / (1 - u) < f' * (u + (jd_G μ R' - jd_G μ R) * (1 - u)) /
        (1 - (u + (jd_G μ R' - jd_G μ R) * (1 - u))) := by
  obtain ⟨h0, h1, h2, h3, -⟩ :=
    dynamics_impact_p_down μ hlam hRR hR' hu0.le hu1 (hf.trans hff.le) hG1
  refine ⟨h0, h1, h3, lt_of_lt_of_le ?_ (dynamics_ratio_mono (hf.trans hff.le) le_rfl hu0.le h1 h2)⟩
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hff hu0) (by linarith)

/-- Pissarides, p. 63: "If the distribution of idiosyncratic productivities takes a negative
mean-preserving spread both the job destruction and job creation rates fall": with `R′ ≤ R`,
`R′ < 1` and `f′ < f`, nothing is destroyed on impact, `λG(R′) ≤ λG(R)`, and the job creation
rate at the given `u ∈ (0, 1)` falls. -/
theorem dynamics_impact_mps_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam R R' u f f' : ℝ}
    (hlam : 0 ≤ lam) (hRR : R' ≤ R) (hR' : R' < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hff : f' < f) :
    (capital_crossSection μ R u).real (Set.Iic R') = 0 ∧ lam * jd_G μ R' ≤ lam * jd_G μ R ∧
      f' * u / (1 - u) < f * u / (1 - u) :=
  ⟨dynamics_no_jump μ hRR hR' hu1.le, mul_le_mul_of_nonneg_left (jd_G_mono μ hRR) hlam,
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hff hu0) (by linarith)⟩

end Pissarides.JobDestruction
