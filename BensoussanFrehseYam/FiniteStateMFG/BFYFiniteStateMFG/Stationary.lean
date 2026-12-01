/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Equilibrium
import ContinuousTime.CTMDP
import SetValuedFixedPoints.Kakutani

/-!
# Stationary (discounted) finite-state mean field games

Tool project beyond the text of Bensoussan, Frehse and Yam (2013), Chapter 7, pp. 59–61, in the
finite-state setting: a stationary feedback `v : X → V` has the generator `L_v`, the
`α`-discounted occupation law `p_{v,α} = α ∫₀^∞ e^{−αt} m₀ e^{tL_v} dt` (7.8) and the value
`u_v = (αI − L_v)⁻¹ f_v` (the first equation of (7.1) for fixed `v`).

* **The resolvent law** `p = α m₀ (αI − L)⁻¹` (`fsm_resolventLaw`) is the unique solution of the
  second equation of (7.1), `p (αI − L) = α m₀` (`fsm_resolventLaw_spec`,
  `fsm_resolventLaw_unique`), and is a probability vector when `m₀` is
  (`fsm_resolventLaw_isDistribution`: the remark after (7.1)). Positivity of `(αI − L)⁻¹` is
  Sargent–Stachurski's Proposition 10.2.3 (`constant_discounting`).
* **Value identities** (7.9), (7.12), (7.13) (`eq_7_13`): `α ⟨m₀, u_v⟩ = ⟨p_{v,α}, f_v⟩`.
* **Discounted verification** (`fsm_stat_verification`): a solution of the stationary HJB
  equation `αu = min_v L(x, m, v, u)` with minimising feedback `v̂` is the value of `v̂`, and
  `v̂` minimises the cost (comparison principle for the M-matrix `αI − L_v`). The stationary HJB
  equation has a solution for a finite action set (`fsm_stat_hjb_exists`), from Sargent and
  Stachurski's Theorem 10.2.4 (`CTMDP.optimality`) with rewards `−f`.
* **Stationary MFG** (7.7)–(7.8) (`fsm_IsStatMFG`); the system (7.1) gives one (`eq_7_1`), and
  at equilibrium `αJ = ⟨m, f(·, m, v̂)⟩` (`eq_7_12`).
* **Existence by Kakutani** (`fsm_statMFG_exists`): given a continuous optimal stationary
  feedback selection, the correspondence `m ↦ {p ∈ Δ : p(αI − L(m)) = αm₀}` has nonempty convex
  values and a closed graph on the simplex, so it has a fixed point.
* **Lasry–Lions uniqueness, stationary** (`fsm_statLasryLions`).
* **Invariant laws** (the ergodic setting of Lasry–Lions mentioned in Section 7.1): every
  intensity matrix has an invariant probability vector (`fsm_exists_invariant`), by Brouwer's
  theorem applied to the stochastic matrix `I + L/c`.
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X] [DecidableEq X]

/-- BFY, (7.8), p. 60 [level (a)]: finite-state form: the `α`-discounted occupation law
`p_{L,α} = α m₀ (αI − L)⁻¹`. -/
noncomputable def fsm_resolventLaw (L : Matrix X X ℝ) (α : ℝ) (m₀ : X → ℝ) : X → ℝ :=
  α • (m₀ ᵥ* (α • (1 : Matrix X X ℝ) - L)⁻¹)

/-- `αI − L` is invertible for an intensity matrix and `α > 0`. -/
theorem fsm_isUnit_det [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) : IsUnit (α • (1 : Matrix X X ℝ) - L).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (constant_discounting hL hα 0).2.1

/-- BFY, (7.1), second equation, p. 59 [level (a)]: finite-state form: the resolvent law
solves `p (αI − L) = α m₀`, i.e. `−pL + αp = αm₀`. -/
theorem fsm_resolventLaw_spec [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) (m₀ : X → ℝ) :
    fsm_resolventLaw L α m₀ ᵥ* (α • (1 : Matrix X X ℝ) - L) = α • m₀ := by
  rw [fsm_resolventLaw, smul_vecMul, vecMul_vecMul, nonsing_inv_mul _ (fsm_isUnit_det hL hα),
    vecMul_one]

/-- BFY, (7.8), p. 60 [level (a)]: finite-state form: the resolvent law is the
`α`-discounted occupation law, `p_y = α ∫₀^∞ e^{−αt} (m₀ e^{tL})_y dt`. The integral is
Sargent–Stachurski's lifetime value (Proposition 10.2.3). -/
theorem eq_7_8 [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ} (hα : 0 < α)
    (m₀ : X → ℝ) (y : X) :
    fsm_resolventLaw L α m₀ y =
      α * ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) * (m₀ ᵥ* NormedSpace.exp (t • L)) y := by
  obtain ⟨hs, -, -, hlv, -, -⟩ := constant_discounting hL hα (Pi.single y 1)
  have hsneg : spectralBound (L - α • (1 : Matrix X X ℝ)) < 0 := by rw [hs]; linarith
  have hint := integrableOn_exp_mulVec hsneg (Pi.single y 1)
  have hcomp : ∀ x t, projCLM x (NormedSpace.exp (t • (L - α • (1 : Matrix X X ℝ))) *ᵥ
      Pi.single y 1) = Real.exp (-(t * α)) * NormedSpace.exp (t • L) x y := fun x t => by
    simp [projCLM, exp_smul_sub_smul_one]
  have hentry : ∀ x, (α • (1 : Matrix X X ℝ) - L)⁻¹ x y =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) * NormedSpace.exp (t • L) x y := by
    intro x
    have h1 : (α • (1 : Matrix X X ℝ) - L)⁻¹ x y =
        ((α • (1 : Matrix X X ℝ) - L)⁻¹ *ᵥ Pi.single y 1) x := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [h1, ← hlv, lifetimeValue]
    have hc := (projCLM x).integral_comp_comm hint
    refine Eq.trans ?_ (hc.symm.trans
      (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => hcomp x t))
    rfl
  have hintx : ∀ x, MeasureTheory.IntegrableOn
      (fun t => Real.exp (-(t * α)) * NormedSpace.exp (t • L) x y) (Ioi 0) := fun x =>
    MeasureTheory.IntegrableOn.congr_fun ((projCLM x).integrable_comp hint)
      (fun t _ => hcomp x t) measurableSet_Ioi
  simp only [fsm_resolventLaw, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, hentry]
  congr 1
  simp only [← MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_finsetSum _ (fun x _ => (hintx x).const_mul (m₀ x))]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The resolvent law is the unique solution of `p (αI − L) = α m₀`. -/
theorem fsm_resolventLaw_unique [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) {m₀ p : X → ℝ} (hp : p ᵥ* (α • (1 : Matrix X X ℝ) - L) = α • m₀) :
    p = fsm_resolventLaw L α m₀ := by
  have h := congrArg (fun w => w ᵥ* (α • (1 : Matrix X X ℝ) - L)⁻¹) hp
  simp only [vecMul_vecMul, mul_nonsing_inv _ (fsm_isUnit_det hL hα), vecMul_one] at h
  rw [h, fsm_resolventLaw, smul_vecMul]

/-- BFY, remark after (7.1), p. 59 [level (a)]: "when `m₀` is a probability, the solution `m` is
also a probability". -/
theorem fsm_resolventLaw_isDistribution [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L)
    {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) :
    IsDistribution (fsm_resolventLaw L α m₀) := by
  have hinv := (constant_discounting hL hα 0).2.2.1
  refine ⟨fun y => ?_, ?_⟩
  · simp only [fsm_resolventLaw, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct]
    exact mul_nonneg hα.le (Finset.sum_nonneg fun x _ => mul_nonneg (hm₀.nonneg x) (hinv x y))
  · have h := congrArg (fun w => ∑ y, w y) (fsm_resolventLaw_spec hL hα m₀)
    have hsplit : ∀ p : X → ℝ,
        ∑ y, (p ᵥ* (α • (1 : Matrix X X ℝ) - L)) y = α * ∑ y, p y := fun p => by
      simp only [vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, fsm_sum_vecMul_eq_zero hL, sub_zero, Finset.mul_sum]
    simp only [hsplit, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hm₀.sum_eq_one,
      mul_one] at h
    exact (mul_eq_left₀ hα.ne').1 h

/-- The value of a stationary feedback: `u = (αI − L)⁻¹ c`, the solution of `αu − Lu = c`
(the first equation of (7.1) with the feedback fixed). -/
noncomputable def fsm_statValue (L : Matrix X X ℝ) (α : ℝ) (c : X → ℝ) : X → ℝ :=
  (α • (1 : Matrix X X ℝ) - L)⁻¹ *ᵥ c

/-- The value solves `(αI − L)u = c`. -/
theorem fsm_statValue_spec [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) (c : X → ℝ) : (α • (1 : Matrix X X ℝ) - L) *ᵥ fsm_statValue L α c = c := by
  rw [fsm_statValue, mulVec_mulVec, mul_nonsing_inv _ (fsm_isUnit_det hL hα), one_mulVec]

/-- **Comparison principle**: if `(αI − L)w ≤ c` then `w ≤ (αI − L)⁻¹ c`, since the inverse is
nonnegative. -/
theorem fsm_le_statValue [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) {w c : X → ℝ} (hw : ∀ x, ((α • (1 : Matrix X X ℝ) - L) *ᵥ w) x ≤ c x) :
    ∀ x, w x ≤ fsm_statValue L α c x := by
  have hinv := (constant_discounting hL hα 0).2.2.1
  have hw' : w = (α • (1 : Matrix X X ℝ) - L)⁻¹ *ᵥ ((α • (1 : Matrix X X ℝ) - L) *ᵥ w) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (fsm_isUnit_det hL hα), one_mulVec]
  intro x
  rw [hw', fsm_statValue, ← sub_nonneg, ← Pi.sub_apply, ← mulVec_sub]
  simp only [mulVec, dotProduct, Pi.sub_apply]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (hinv x y) (sub_nonneg.2 (hw y))

/-- BFY, (7.9), (7.12), (7.13), pp. 60–61 [level (a)]: finite-state form:
`α ⟨m₀, u_v⟩ = ⟨p_{v,α}, c_v⟩`: `α J(v, m) = ∫ p_{v,α} f(·, m, v)`. -/
theorem eq_7_13 (L : Matrix X X ℝ) (α : ℝ) (m₀ c : X → ℝ) :
    α * (m₀ ⬝ᵥ fsm_statValue L α c) = fsm_resolventLaw L α m₀ ⬝ᵥ c := by
  rw [fsm_statValue, dotProduct_mulVec, fsm_resolventLaw, smul_dotProduct, smul_eq_mul]

/-- The stationary generator `L_v(x, y) = Q(x, m, v(x))(y)` and running cost `f(x, m, v(x))`;
the cost (7.6) of the stationary feedback `v` against `m`, `J(v, m) = ⟨m₀, u_v⟩` (which is
`E ∫₀^∞ e^{−αt} f dt`, cf. (7.9)). -/
noncomputable def fsm_statCost (M : fsm_Model X V) (α : ℝ) (m₀ m : X → ℝ) (v : X → V) : ℝ :=
  m₀ ⬝ᵥ fsm_statValue (fsm_gen M m v) α (fun x => M.f x m (v x))

/-- BFY, (7.9)–(7.10), p. 60 [level (a)]: discounted verification. If `u` solves the
stationary HJB equation `αu(x) = L(x, m, v̂(x), u) ≤ L(x, m, v, u)` for all `v`, then
`u = u_{v̂}`, `u ≤ u_v` for every stationary feedback `v`, and `J(v̂, m) ≤ J(v, m)` for every
nonnegative `m₀`. -/
theorem fsm_stat_verification [Nonempty X] (M : fsm_Model X V) {α : ℝ} (hα : 0 < α)
    {m u : X → ℝ} {vhat : X → V} (hu : ∀ x, α * u x = fsm_lag M x m (vhat x) u)
    (hmin : ∀ x w, fsm_lag M x m (vhat x) u ≤ fsm_lag M x m w u) :
    u = fsm_statValue (fsm_gen M m vhat) α (fun x => M.f x m (vhat x)) ∧
      (∀ v : X → V, ∀ x, u x ≤ fsm_statValue (fsm_gen M m v) α (fun x => M.f x m (v x)) x) ∧
      ∀ {m₀ : X → ℝ}, (∀ x, 0 ≤ m₀ x) → ∀ v,
        fsm_statCost M α m₀ m vhat ≤ fsm_statCost M α m₀ m v := by
  have hgen : ∀ (v : X → V) (x : X), ((α • (1 : Matrix X X ℝ) - fsm_gen M m v) *ᵥ u) x =
      α * u x - ∑ y, M.Q x m (v x) y * u y := fun v x => by
    simp [fsm_gen, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
  have hcomp : ∀ v : X → V, ∀ x,
      u x ≤ fsm_statValue (fsm_gen M m v) α (fun x => M.f x m (v x)) x := fun v =>
    fsm_le_statValue (fsm_gen_isIntensity M m v) hα fun x => by
      rw [hgen, hu x]
      have := hmin x (v x)
      simp only [fsm_lag] at this ⊢
      linarith
  have heq : u = fsm_statValue (fsm_gen M m vhat) α (fun x => M.f x m (vhat x)) := by
    have hsolve : (α • (1 : Matrix X X ℝ) - fsm_gen M m vhat) *ᵥ u =
        fun x => M.f x m (vhat x) := funext fun x => by
      rw [hgen, hu x, fsm_lag]
      ring
    rw [← hsolve, fsm_statValue, mulVec_mulVec,
      nonsing_inv_mul _ (fsm_isUnit_det (fsm_gen_isIntensity M m vhat) hα), one_mulVec]
  refine ⟨heq, hcomp, fun {m₀} hm₀ v => ?_⟩
  simp only [fsm_statCost, ← heq, dotProduct]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcomp v x) (hm₀ x)

omit [DecidableEq X] in
/-- **Existence for the stationary HJB equation** (finite action set): `αu = min_v L(x, m, v, u)`
has a solution with a minimising feedback, from Sargent and Stachurski's Theorem 10.2.4 with
rewards `−f`. -/
theorem fsm_stat_hjb_exists [Nonempty X] [Finite V] [Nonempty V] (M : fsm_Model X V)
    {α : ℝ} (hα : 0 < α) (m : X → ℝ) :
    ∃ (u : X → ℝ) (vhat : X → V), (∀ x, α * u x = fsm_lag M x m (vhat x) u) ∧
      ∀ x w, fsm_lag M x m (vhat x) u ≤ fsm_lag M x m w u := by
  classical
  have := Fintype.ofFinite V
  let C : CTMDP X V :=
    { Γ := fun _ => Finset.univ, Γ_nonempty := fun _ => Finset.univ_nonempty, δ := α,
      δ_pos := hα, r := fun x a => -M.f x m a, Q := fun x a y => M.Q x m a y,
      Q_nonneg := fun x a _ y hxy => M.rate_nonneg x m a y hxy,
      Q_sum := fun x a _ => M.rate_sum x m a }
  obtain ⟨vstar, -, hHJB, -⟩ := C.optimality
  have hhjb : C.IsHJB vstar := (hHJB vstar).2 rfl
  obtain ⟨σ, hσ⟩ := C.exists_greedy vstar
  have hflow : ∀ x a, C.flow vstar x a = -M.f x m a + ∑ y, vstar y * M.Q x m a y :=
    fun _ _ => rfl
  have hsup : ∀ x, α * vstar x = C.flow vstar x (σ.1 x) := fun x => by
    have h := hhjb x
    refine h.trans (le_antisymm (Finset.sup'_le _ _ fun a ha => hσ x a ha)
      (Finset.le_sup' _ (σ.2 x)))
  refine ⟨-vstar, σ.1, fun x => ?_, fun x w => ?_⟩
  · have h := hsup x
    rw [hflow] at h
    simp only [fsm_lag, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    simp only [mul_comm (M.Q x m _ _)] at h ⊢
    linarith
  · have h := hσ x w (Finset.mem_univ w)
    rw [hflow, hflow] at h
    simp only [fsm_lag, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    simp only [mul_comm (M.Q x m _ _)] at h ⊢
    linarith

/-- BFY, (7.7)–(7.8), p. 60 [level (a)]: finite-state form: `(v̂, m)` is a stationary mean
field game equilibrium: `m` is the `α`-discounted occupation law of `v̂` and `v̂` minimises the
discounted cost against `m` among stationary feedbacks. -/
def fsm_IsStatMFG (M : fsm_Model X V) (α : ℝ) (m₀ : X → ℝ) (vhat : X → V) (m : X → ℝ) :
    Prop :=
  m = fsm_resolventLaw (fsm_gen M m vhat) α m₀ ∧
    ∀ v, fsm_statCost M α m₀ m vhat ≤ fsm_statCost M α m₀ m v

/-- BFY, (7.1), p. 59 [level (a)]: finite-state form: a solution `(u, m)` of the stationary
HJB–FP system `αu = min_v L(x, m, v, u)` (attained at `v̂`), `m(αI − L_{v̂}) = αm₀`, gives a
stationary MFG equilibrium (for `m₀ ≥ 0`), with cost `⟨m₀, u⟩` (7.9). -/
theorem eq_7_1 [Nonempty X] (M : fsm_Model X V) {α : ℝ} (hα : 0 < α) {m₀ m u : X → ℝ}
    (hm₀ : ∀ x, 0 ≤ m₀ x) {vhat : X → V} (hu : ∀ x, α * u x = fsm_lag M x m (vhat x) u)
    (hmin : ∀ x w, fsm_lag M x m (vhat x) u ≤ fsm_lag M x m w u)
    (hm : m ᵥ* (α • (1 : Matrix X X ℝ) - fsm_gen M m vhat) = α • m₀) :
    fsm_IsStatMFG M α m₀ vhat m ∧ fsm_statCost M α m₀ m vhat = m₀ ⬝ᵥ u := by
  obtain ⟨heq, -, hle⟩ := fsm_stat_verification M hα hu hmin
  refine ⟨⟨fsm_resolventLaw_unique (fsm_gen_isIntensity M m vhat) hα hm, hle hm₀⟩, ?_⟩
  rw [fsm_statCost, ← heq]

/-- BFY, (7.12), p. 61 [level (a)]: at a stationary equilibrium,
`α J(v̂, m) = ⟨m, f(·, m, v̂)⟩`. -/
theorem eq_7_12 (M : fsm_Model X V) {α : ℝ} {m₀ m : X → ℝ} {vhat : X → V}
    (h : fsm_IsStatMFG M α m₀ vhat m) :
    α * fsm_statCost M α m₀ m vhat = m ⬝ᵥ fun x => M.f x m (vhat x) := by
  rw [fsm_statCost, eq_7_13]
  exact congrArg (· ⬝ᵥ _) h.1.symm

/-- BFY, Section 7.2, p. 61 [level (a)]: existence of a stationary MFG equilibrium by Kakutani. If a
stationary feedback `σ(m)` optimal against `m` is selected for every probability vector `m`, with
jump rates `m ↦ Q(x, m, σ(m)(x))(y)` continuous on the simplex, then a stationary MFG equilibrium
exists. The correspondence `m ↦ {p ∈ Δ : p(αI − L_{σ(m)}(m)) = αm₀}` has nonempty convex values
in the simplex and a closed graph. -/
theorem fsm_statMFG_exists [Nonempty X] (M : fsm_Model X V) {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) (σ : (X → ℝ) → X → V)
    (hopt : ∀ m ∈ fsm_simplex, ∀ v, fsm_statCost M α m₀ m (σ m) ≤ fsm_statCost M α m₀ m v)
    (hcont : ∀ x y, ContinuousOn (fun m => M.Q x m (σ m x) y) fsm_simplex) :
    ∃ m ∈ fsm_simplex, fsm_IsStatMFG M α m₀ (σ m) m := by
  set F : (X → ℝ) → Set (X → ℝ) := fun m =>
    {p | p ∈ fsm_simplex ∧ p ᵥ* (α • (1 : Matrix X X ℝ) - fsm_gen M m (σ m)) = α • m₀} with hF
  have hlaw : ∀ m, fsm_resolventLaw (fsm_gen M m (σ m)) α m₀ ∈ F m := fun m =>
    ⟨fsm_resolventLaw_isDistribution (fsm_gen_isIntensity M m (σ m)) hα hm₀,
      fsm_resolventLaw_spec (fsm_gen_isIntensity M m (σ m)) hα m₀⟩
  have hconv : ∀ m ∈ fsm_simplex, Convex ℝ (F m) := fun m _ => by
    intro p hp q hq a b ha hb hab
    refine ⟨fsm_convex_simplex hp.1 hq.1 ha hb hab, ?_⟩
    rw [add_vecMul, smul_vecMul, smul_vecMul, hp.2, hq.2, smul_smul, smul_smul, ← add_smul,
      ← add_mul, hab, one_mul]
  -- the graph is closed
  have hgraph : IsClosed (DPExtensions.SetValuedFixedPoints.graphOn fsm_simplex F) := by
    have hK : IsClosed (fsm_simplex ×ˢ fsm_simplex : Set ((X → ℝ) × (X → ℝ))) :=
      fsm_isClosed_simplex.prod fsm_isClosed_simplex
    have hφ : ContinuousOn (fun q : (X → ℝ) × (X → ℝ) =>
        q.2 ᵥ* (α • (1 : Matrix X X ℝ) - fsm_gen M q.1 (σ q.1)))
        (fsm_simplex ×ˢ fsm_simplex) := by
      refine continuousOn_pi.2 fun y => ?_
      simp only [vecMul, dotProduct]
      refine continuousOn_finsetSum _ fun x _ => ?_
      refine ((continuous_apply x).comp continuous_snd).continuousOn.mul ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, fsm_gen, Matrix.of_apply]
      exact continuousOn_const.sub ((hcont x y).comp continuous_fst.continuousOn
        fun q hq => hq.1)
    have := hφ.preimage_isClosed_of_isClosed hK (isClosed_singleton (x := α • m₀))
    convert this using 1
    ext q
    simp only [DPExtensions.SetValuedFixedPoints.graphOn, hF, mem_inter_iff,
      mem_prod, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  obtain ⟨m, hmK, hmF⟩ := DPExtensions.SetValuedFixedPoints.kakutani fsm_isCompact_simplex
    fsm_convex_simplex fsm_simplex_nonempty (fun m _ => ⟨_, hlaw m⟩) hconv
    (fun m _ p hp => hp.1) hgraph
  exact ⟨m, hmK, fsm_resolventLaw_unique (fsm_gen_isIntensity M m (σ m)) hα hmF.2,
    hopt m hmK⟩

/-- **Lasry–Lions uniqueness, stationary** [level (a)]: if the jump rates do not depend on `m`
and `f(x, m, v) = f₁(x, v) + f₀(x, m)` with `f₀` strictly monotone on the simplex, two stationary
MFG equilibria (from a probability vector `m₀`) have the same law. -/
theorem fsm_statLasryLions [Nonempty X] (M : fsm_Model X V)
    (hQ : ∀ x m m' v y, M.Q x m v y = M.Q x m' v y) {f₁ : X → V → ℝ}
    {f₀ : X → (X → ℝ) → ℝ} (hf : ∀ x m v, M.f x m v = f₁ x v + f₀ x m)
    (hf₀ : ∀ m ∈ fsm_simplex, ∀ m' ∈ fsm_simplex, m ≠ m' →
      0 < ∑ x, (m x - m' x) * (f₀ x m - f₀ x m'))
    {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) {v₁ v₂ : X → V}
    {m₁ m₂ : X → ℝ} (h₁ : fsm_IsStatMFG M α m₀ v₁ m₁) (h₂ : fsm_IsStatMFG M α m₀ v₂ m₂) :
    m₁ = m₂ := by
  have hgen : ∀ m m' (v : X → V), fsm_gen M m v = fsm_gen M m' v := fun m m' v => by
    ext x y
    simp only [fsm_gen, Matrix.of_apply, hQ x m m']
  -- `α J(v, m̄) = ⟨p_v, f₁(v)⟩ + ⟨p_v, f₀(m̄)⟩` with the law `p_v` independent of `m̄`
  have hJ : ∀ (mb mv : X → ℝ) (v : X → V), α * fsm_statCost M α m₀ mb v =
      fsm_resolventLaw (fsm_gen M mv v) α m₀ ⬝ᵥ (fun x => f₁ x (v x)) +
        fsm_resolventLaw (fsm_gen M mv v) α m₀ ⬝ᵥ (fun x => f₀ x mb) := fun mb mv v => by
    rw [fsm_statCost, eq_7_13, hgen mb mv, ← dotProduct_add]
    congr 1
    funext x
    simp [hf]
  have hs₁ : m₁ ∈ fsm_simplex := by
    rw [h₁.1]; exact fsm_resolventLaw_isDistribution (fsm_gen_isIntensity M _ _) hα hm₀
  have hs₂ : m₂ ∈ fsm_simplex := by
    rw [h₂.1]; exact fsm_resolventLaw_isDistribution (fsm_gen_isIntensity M _ _) hα hm₀
  have hle₁ := mul_le_mul_of_nonneg_left (h₁.2 v₂) hα.le
  have hle₂ := mul_le_mul_of_nonneg_left (h₂.2 v₁) hα.le
  rw [hJ m₁ m₁ v₁, hJ m₁ m₂ v₂, ← h₁.1, ← h₂.1] at hle₁
  rw [hJ m₂ m₂ v₂, hJ m₂ m₁ v₁, ← h₁.1, ← h₂.1] at hle₂
  by_contra hne
  have hpos := hf₀ m₁ hs₁ m₂ hs₂ hne
  have hsplit : ∑ x, (m₁ x - m₂ x) * (f₀ x m₁ - f₀ x m₂) =
      (m₁ ⬝ᵥ fun x => f₀ x m₁) - (m₂ ⬝ᵥ fun x => f₀ x m₁) +
        ((m₂ ⬝ᵥ fun x => f₀ x m₂) - (m₁ ⬝ᵥ fun x => f₀ x m₂)) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  linarith

omit [DecidableEq X] in
/-- BFY, Section 7.1, p. 59 [level (a)]: invariant laws (the ergodic setting). Every intensity
matrix `L` has an invariant probability vector, `pL = 0`. -/
theorem fsm_exists_invariant [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) :
    ∃ p ∈ fsm_simplex, p ᵥ* L = 0 := by
  classical
  set c : ℝ := 1 + ∑ x, |L x x| with hc
  have hc0 : 0 < c := by positivity
  have hdiag : ∀ x, |L x x| ≤ c := fun x => by
    have := Finset.single_le_sum (f := fun x => |L x x|) (fun x _ => abs_nonneg _)
      (Finset.mem_univ x)
    linarith
  set P : Matrix X X ℝ := 1 + c⁻¹ • L with hP
  have hPnn : ∀ x y, 0 ≤ P x y := fun x y => by
    simp only [hP, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have h1 : |c⁻¹ * L x x| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_of_pos hc0, inv_mul_le_iff₀ hc0, mul_one]
        exact hdiag x
      linarith [neg_abs_le (c⁻¹ * L x x)]
    · simp only [hxy, ↓reduceIte, zero_add]
      exact mul_nonneg (inv_nonneg.2 hc0.le) (hL.1 x y hxy)
  have hmaps : MapsTo (fun p => p ᵥ* P) fsm_simplex fsm_simplex := fun p hp => by
    refine ⟨fun y => ?_, ?_⟩
    · simp only [vecMul, dotProduct]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (hPnn x y)
    · change ∑ y, (p ᵥ* (1 + c⁻¹ • L)) y = 1
      rw [vecMul_add, vecMul_one, vecMul_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, fsm_sum_vecMul_eq_zero hL, mul_zero, add_zero, hp.sum_eq_one]
  have hcont : ContinuousOn (fun p : X → ℝ => p ᵥ* P) fsm_simplex :=
    (Continuous.matrix_vecMul continuous_id continuous_const).continuousOn
  obtain ⟨p, hpK, hfix⟩ := DPExtensions.SetValuedFixedPoints.brouwer fsm_isCompact_simplex
    fsm_convex_simplex fsm_simplex_nonempty hcont hmaps
  refine ⟨p, hpK, ?_⟩
  have h := hfix
  rw [hP, vecMul_add, vecMul_one, vecMul_smul] at h
  have h2 : c⁻¹ • (p ᵥ* L) = 0 := by
    have := congrArg (fun w => w - p) h
    simpa using this
  exact (smul_eq_zero.1 h2).resolve_left (inv_ne_zero hc0.ne')

end BFY.FiniteStateMFG
