/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Stationary
import BFYFiniteStateMFG.MeanFieldTypeControl

/-!
# Instances: equilibria exist, and a two-state model

Tool project beyond the text of Bensoussan, Frehse and Yam (2013). The hypotheses of the
library are shown to be satisfiable.

* **Existence of an MFG equilibrium with uncontrolled dynamics** (`fsm_mfg_exists_uncontrolled`):
  if the jump rates depend neither on `m` nor on the action (finite action set, running cost
  continuous in `m`), then an MFG equilibrium (2.7)–(2.8) exists for every horizon. The law is
  the forward flow `m₀ e^{tQ}`, the HJB equation against it has a solution, and the pointwise
  minimiser of `f(x, m̄(t), ·)` is an optimal feedback (`eq_3_11`).
* **A two-state model** (`fsm_twoState`): two states, two actions, switching at rate one, running
  cost `f(x, m, v) = [v = false] + m_x` (a congestion cost), no terminal cost. In it:
  an MFG equilibrium exists (`fsm_twoState_mfg_exists`) and is unique in its flow by
  Lasry–Lions (`fsm_twoState_mfg_unique`, using `fsm_twoState_strictMono`); the always-`true`
  feedback is an optimal mean field type control (`fsm_twoState_mftc`); the MFTC cost is at most
  the MFG cost (`fsm_twoState_mftc_le_mfg`); and a stationary MFG equilibrium exists by Kakutani
  (`fsm_twoState_statMFG_exists`).
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]

/-- With jump rates independent of `m` and of the action, a law of one feedback against one
flow is a law of every feedback against every flow. -/
theorem fsm_IsLaw.of_uncontrolled (M : fsm_Model X V)
    (hQ : ∀ x m m' v v' y, M.Q x m v y = M.Q x m' v' y) {T : ℝ} {m₀ : X → ℝ}
    {mbar mbar' p : ℝ → X → ℝ} {v v' : ℝ → X → V} (hp : fsm_IsLaw M T m₀ mbar v p) :
    fsm_IsLaw M T m₀ mbar' v' p := by
  have hgen : fsm_genPath M mbar' v' = fsm_genPath M mbar v := by
    funext t
    ext x y
    simp only [fsm_genPath, fsm_gen, Matrix.of_apply, hQ x (mbar' t) (mbar t) (v' t x) (v t x)]
  exact ⟨hp.1, by rw [hgen]; exact hp.2.1, hp.2.2⟩

/-- **Existence of an MFG equilibrium with uncontrolled dynamics** [level (a)]: if the jump rates
depend neither on `m` nor on the action, the action set is finite and the running cost is
continuous in `m` on the simplex, then for every horizon `T ≥ 0` and initial law `m₀` an MFG
equilibrium (2.7)–(2.8) exists. -/
theorem fsm_mfg_exists_uncontrolled [Finite V] [Nonempty V] (M : fsm_Model X V)
    (hQ : ∀ x m m' v v' y, M.Q x m v y = M.Q x m' v' y)
    (hfc : ∀ x v, ContinuousOn (fun m => M.f x m v) fsm_simplex) {T : ℝ} (hT : 0 ≤ T)
    {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) : ∃ vhat mbar, fsm_IsMFG M T m₀ vhat mbar := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hconst : ∀ (mb : ℝ → X → ℝ) (v : ℝ → X → V) x y,
      ContinuousOn (fun t => M.Q x (mb t) (v t x) y) (Icc 0 T) := fun mb v x y =>
    continuousOn_const.congr fun t _ => hQ x (mb t) 0 (v t x) v₀ y
  obtain ⟨p, hp, hpd⟩ := fsm_law_exists M hT hm₀ (mbar := fun _ => m₀)
    (v := fun _ _ => v₀) (hconst _ _)
  have hpc : ContinuousOn p (Icc 0 T) := hp.2.1.continuousOn
  have hfp : ∀ x v, ContinuousOn (fun t => M.f x (p t) v) (Icc 0 T) := fun x v =>
    (hfc x v).comp hpc fun t ht => hpd t ht
  -- the pointwise minimiser of the running cost
  set vhat : ℝ → X → V := fun t x =>
    Classical.choose (Finite.exists_min fun v => M.f x (p t) v) with hvhat
  have hvmin : ∀ t x v, M.f x (p t) (vhat t x) ≤ M.f x (p t) v := fun t x =>
    Classical.choose_spec (Finite.exists_min fun v => M.f x (p t) v)
  obtain ⟨u, huT, hu⟩ := fsm_hjb_exists M hT
    (fun x v y => continuousOn_const.congr fun t _ => hQ x (p t) 0 v v y) hfp
  have hlagmin : ∀ t x v, fsm_lag M x (p t) (vhat t x) (u t) ≤ fsm_lag M x (p t) v (u t) := by
    intro t x v
    simp only [fsm_lag]
    have : ∑ y, M.Q x (p t) (vhat t x) y * u t y = ∑ y, M.Q x (p t) v y * u t y :=
      Finset.sum_congr rfl fun y _ => by rw [hQ x (p t) (p t) (vhat t x) v y]
    rw [this]
    linarith [hvmin t x v]
  have hufb : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (fun x => -fsm_lag M x (p t) (vhat t x) (u t)) (Icc 0 T) t := by
    intro t ht
    have h := hu t ht
    have heq : fsm_hjbField M p t (u t) = fun x => -fsm_lag M x (p t) (vhat t x) (u t) :=
      funext fun x => by rw [fsm_hjbField, fsm_ham_eq_lag M (hlagmin t x)]
    rw [heq] at h
    exact h
  have hlaw : fsm_IsLaw M T m₀ p vhat p := fsm_IsLaw.of_uncontrolled M hQ hp
  have hrun : fsm_runCost M p vhat p =
      fun t => ∑ x, p t x * Finset.univ.inf' Finset.univ_nonempty (fun v => M.f x (p t) v) := by
    funext t
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact le_antisymm (Finset.le_inf' _ _ fun v _ => hvmin t x v)
      (Finset.inf'_le _ (Finset.mem_univ _))
  have hint : IntervalIntegrable (fsm_runCost M p vhat p) volume 0 T := by
    rw [hrun]
    refine ContinuousOn.intervalIntegrable_of_Icc hT (continuousOn_finsetSum _ fun x _ => ?_)
    exact ((continuous_apply x).comp_continuousOn hpc).mul
      (ContinuousOn.finset_inf'_apply _ fun v _ => hfp x v)
  exact ⟨vhat, p, (eq_3_11 M hT hufb (fun t _ => hlagmin t) huT hlaw hint).1⟩

/-- **The two-state model**: states `Fin 2`, actions `Bool`, switching at rate one whatever the
action, running cost `f(x, m, v) = [v = false] + m_x` (an effort cost and a congestion cost),
no terminal cost. -/
def fsm_twoState : fsm_Model (Fin 2) Bool where
  Q x _ _ y := if x = y then -1 else 1
  f x m v := (if v then 0 else 1) + m x
  h _ _ := 0
  rate_nonneg x _ _ y hxy := by simp [hxy]
  rate_sum x _ _ := by fin_cases x <;> simp [Fin.sum_univ_two]

/-- The two-state congestion cost `f₀(x, m) = m_x` is strictly monotone:
`∑_x (m_x − m'_x)(m_x − m'_x) > 0` for `m ≠ m'`. -/
theorem fsm_twoState_strictMono :
    ∀ m ∈ (fsm_simplex : Set (Fin 2 → ℝ)), ∀ m' ∈ (fsm_simplex : Set (Fin 2 → ℝ)), m ≠ m' →
      0 < ∑ x, (m x - m' x) * ((fun x (m : Fin 2 → ℝ) => m x) x m -
        (fun x (m : Fin 2 → ℝ) => m x) x m') := by
  intro m _ m' _ hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have hx' : 0 < (m x - m' x) * (m x - m' x) := mul_self_pos.2 (sub_ne_zero.2 hx)
  calc 0 < (m x - m' x) * (m x - m' x) := hx'
    _ ≤ ∑ y, (m y - m' y) * (m y - m' y) :=
      Finset.single_le_sum (f := fun y => (m y - m' y) * (m y - m' y))
        (fun y _ => mul_self_nonneg _) (Finset.mem_univ x)

/-- The two-state model has uncontrolled, `m`-independent jump rates. -/
theorem fsm_twoState_rates (x : Fin 2) (m m' : Fin 2 → ℝ) (v v' : Bool) (y : Fin 2) :
    fsm_twoState.Q x m v y = fsm_twoState.Q x m' v' y := rfl

/-- The two-state running cost is separable, `f = f₁(v) + m_x`. -/
theorem fsm_twoState_sep (x : Fin 2) (m : Fin 2 → ℝ) (v : Bool) :
    fsm_twoState.f x m v = (fun (_ : Fin 2) (v : Bool) => if v then (0 : ℝ) else 1) x v +
      (fun x (m : Fin 2 → ℝ) => m x) x m := rfl

/-- **An MFG equilibrium exists in the two-state model**, for every horizon and initial law. -/
theorem fsm_twoState_mfg_exists {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → ℝ}
    (hm₀ : IsDistribution m₀) : ∃ vhat mbar, fsm_IsMFG fsm_twoState T m₀ vhat mbar :=
  fsm_mfg_exists_uncontrolled fsm_twoState fsm_twoState_rates
    (fun x _ => (continuous_const.add (continuous_apply x)).continuousOn) hT hm₀

/-- **Lasry–Lions in the two-state model**: all MFG equilibria have the same flow. -/
theorem fsm_twoState_mfg_unique {T : ℝ} {m₀ : Fin 2 → ℝ} (hm₀ : IsDistribution m₀)
    {v₁ v₂ : ℝ → Fin 2 → Bool} {m₁ m₂ : ℝ → Fin 2 → ℝ}
    (h₁ : fsm_IsMFG fsm_twoState T m₀ v₁ m₁) (h₂ : fsm_IsMFG fsm_twoState T m₀ v₂ m₂) :
    EqOn m₁ m₂ (Icc 0 T) :=
  fsm_lasryLions fsm_twoState (fun x m m' v y => fsm_twoState_rates x m m' v v y)
    fsm_twoState_sep (fun x => (continuous_apply x).continuousOn) fsm_twoState_strictMono
    (fun _ _ _ _ => by simp [fsm_twoState]) hm₀ h₁ h₂

/-- **An optimal mean field type control in the two-state model**: the always-`true` feedback
(no effort cost) with its law. -/
theorem fsm_twoState_mftc {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → ℝ} (hm₀ : IsDistribution m₀) :
    ∃ mw, fsm_IsMFTC fsm_twoState T m₀ (fun _ _ => true) mw := by
  have hconst : ∀ (mb : ℝ → Fin 2 → ℝ) (v : ℝ → Fin 2 → Bool) x y,
      ContinuousOn (fun t => fsm_twoState.Q x (mb t) (v t x) y) (Icc 0 T) := fun _ _ _ _ =>
    continuousOn_const
  obtain ⟨p, hp, hpd⟩ := fsm_law_exists fsm_twoState hT hm₀ (mbar := fun _ => m₀)
    (v := fun _ _ => true) (hconst _ _)
  have hlaw : fsm_IsLaw fsm_twoState T m₀ p (fun _ _ => true) p :=
    fsm_IsLaw.of_uncontrolled fsm_twoState fsm_twoState_rates hp
  have hpc : ContinuousOn p (Icc 0 T) := hp.2.1.continuousOn
  have hint : IntervalIntegrable (fsm_runCost fsm_twoState p (fun _ _ => true) p) volume 0 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT (continuousOn_finsetSum _ fun x _ => ?_)
    have hx : ContinuousOn (fun t => p t x) (Icc 0 T) := (continuous_apply x).comp_continuousOn hpc
    simp only [fsm_twoState, ↓reduceIte, zero_add]
    exact hx.mul hx
  refine ⟨p, hlaw, hint, fun v p' hp' hint' => ?_⟩
  -- every feedback has the same law
  have heq : EqOn p' p (Icc 0 T) :=
    fsm_law_unique fsm_twoState (hconst _ _) hp' (fsm_IsLaw.of_uncontrolled fsm_twoState
      fsm_twoState_rates hp)
  have hle : ∫ t in (0)..T, fsm_runCost fsm_twoState p (fun _ _ => true) p t ≤
      ∫ t in (0)..T, fsm_runCost fsm_twoState p' v p' t := by
    refine intervalIntegral.integral_mono_on hT hint hint' fun t ht => ?_
    simp only [fsm_runCost, heq ht]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp.2.2 t ht x)
    simp only [fsm_twoState, ↓reduceIte, zero_add]
    cases v t x <;> simp
  simp only [fsm_cost]
  have hT' : fsm_twoState.h = fun _ _ => (0 : ℝ) := rfl
  simp only [hT', mul_zero, Finset.sum_const_zero, add_zero]
  exact hle

/-- **MFTC cost ≤ MFG cost in the two-state model** (`fsm_mftc_le_mfg` applied). -/
theorem fsm_twoState_mftc_le_mfg {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → ℝ}
    (hm₀ : IsDistribution m₀) : ∃ mw vhat mbar, fsm_IsMFG fsm_twoState T m₀ vhat mbar ∧
      fsm_cost fsm_twoState T mw (fun _ _ => true) mw ≤ fsm_cost fsm_twoState T mbar vhat mbar := by
  obtain ⟨mw, hw⟩ := fsm_twoState_mftc hT hm₀
  obtain ⟨vhat, mbar, hv⟩ := fsm_twoState_mfg_exists hT hm₀
  exact ⟨mw, vhat, mbar, hv, fsm_mftc_le_mfg fsm_twoState hw hv⟩

/-- **A stationary MFG equilibrium exists in the two-state model**, by Kakutani
(`fsm_statMFG_exists`): the always-`true` feedback is optimal against every law. -/
theorem fsm_twoState_statMFG_exists {α : ℝ} (hα : 0 < α) {m₀ : Fin 2 → ℝ}
    (hm₀ : IsDistribution m₀) :
    ∃ m ∈ fsm_simplex, fsm_IsStatMFG fsm_twoState α m₀ (fun _ => true) m := by
  have hopt : ∀ m ∈ (fsm_simplex : Set (Fin 2 → ℝ)), ∀ v : Fin 2 → Bool,
      fsm_statCost fsm_twoState α m₀ m (fun _ => true) ≤ fsm_statCost fsm_twoState α m₀ m v := by
    intro m _ v
    have hgen : fsm_gen fsm_twoState m v = fsm_gen fsm_twoState m (fun _ => true) := by
      ext x y; rfl
    have hL := fsm_gen_isIntensity fsm_twoState m (fun _ => true)
    have hcmp := fsm_le_statValue hL hα (w := fsm_statValue (fsm_gen fsm_twoState m
      (fun _ => true)) α fun x => fsm_twoState.f x m true) (c := fun x => fsm_twoState.f x m (v x))
      (fun x => by
        rw [fsm_statValue_spec hL hα]
        simp only [fsm_twoState]
        cases v x <;> simp)
    simp only [fsm_statCost, hgen, dotProduct]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcmp x) (hm₀.nonneg x)
  exact fsm_statMFG_exists fsm_twoState hα hm₀ (fun _ _ => true) hopt
    (fun _ _ => continuousOn_const)

end BFY.FiniteStateMFG
