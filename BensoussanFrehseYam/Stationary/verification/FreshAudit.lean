import BFYFiniteStateMFG.Stationary
import Mathlib.MeasureTheory.Integral.ExpDecay
import ContinuousTime.Irreducible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import BFYNashApproximation.Rate
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The stationary set-up (BFY §7.1–7.2, pp. 59–61)

Bensoussan, Frehse and Yam (2013), Chapter 7, Sections 7.1–7.2, pp. 59–61, in the finite-state
setting of the tool project `BFYFiniteStateMFG`. The stationary system (7.1), the occupation
law (7.8), the verification (7.9)–(7.10), the value identities (7.12)–(7.13), existence (Kakutani)
and Lasry–Lions uniqueness are proved there (`BFY.FiniteStateMFG.eq_7_1`, `eq_7_8`, `eq_7_12`,
`eq_7_13`, `fsm_stat_verification`, `fsm_statMFG_exists`, `fsm_statLasryLions`) and are imported,
not re-proved. This module adds the remaining items of §7.1–7.2 and the tools used later.

* **The model of Chapter 7** (`st_Model`): as in the book from (7.2) on, the dynamics `g(x, v)`
  do not depend on `m`; finite-state form: jump rates `Q(x, v, y)` and a cost `f(x, v)`, with the
  mean field entering through an additive term `F(x, m)` (`st_toFsm`: (7.14), (7.21), (7.36)).
* **(7.2)–(7.4), (7.20)–(7.21)**: the Hamiltonian splits, `H(x, m, q) = H(x, q) + F(x, m)`
  (`eq_7_21`).
* **(7.6)**: the cost of a stationary feedback is the discounted integral of the running cost
  against the law `m₀ e^{tL}` of the state, `J = ∫₀^∞ e^{−αt} ⟨m₀ e^{tL}, c⟩ dt` (`eq_7_6`).
* **(7.11) and p. 61**: `α ∫₀^∞ e^{−αt} p(t) dt` satisfies the second equation of (7.1)
  (`st_occupation_solves`).
* **Tools**: positivity of the occupation law where `m₀ > 0` (`st_resolventLaw_pos`),
  `(αI − L)⁻¹ 1 = α⁻¹ 1` (`st_statValue_const`), uniqueness of the stationary HJB solution
  (`st_hjb_unique`) and its stability in the running cost (`st_hjb_stability`).
-/

namespace BFY.Stationary

open Set Filter Topology Matrix MeasureTheory
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]

/-- BFY, (7.2), p. 59 [level (a)]: finite-state form of the model of Chapter 7: the dynamics
`g(x, v)` do not depend on `m`, so the jump rates are `Q(x, v, y)`; `f(x, v)` is the part of the
running cost that does not depend on `m`. -/
structure st_Model (X V : Type*) [Fintype X] where
  /-- The controlled jump rates `x → y`. -/
  Q : X → V → X → ℝ
  /-- The running cost `f(x, v)`. -/
  f : X → V → ℝ
  /-- Jump rates are nonnegative off the diagonal. -/
  rate_nonneg : ∀ x v y, x ≠ y → 0 ≤ Q x v y
  /-- Rows sum to zero. -/
  rate_sum : ∀ x v, ∑ y, Q x v y = 0

/-- The finite-state mean field model with running cost `f(x, v) + F(x, m)` (the form (7.14),
(7.21), (7.36) of the chapter) and no terminal cost. -/
def st_toFsm (M : st_Model X V) (F : X → (X → ℝ) → ℝ) : fsm_Model X V where
  Q x _ v y := M.Q x v y
  f x m v := M.f x v + F x m
  h _ _ := 0
  rate_nonneg x _ v y hxy := M.rate_nonneg x v y hxy
  rate_sum x _ v := M.rate_sum x v

/-- The generator `L_v(x, y) = Q(x, v(x), y)` of a stationary feedback. -/
def st_gen (M : st_Model X V) (v : X → V) : Matrix X X ℝ :=
  Matrix.of fun x y => M.Q x (v x) y

/-- The generator of a feedback is an intensity matrix. -/
theorem st_gen_isIntensity (M : st_Model X V) (v : X → V) : IsIntensity (st_gen M v) :=
  ⟨fun x y hxy => M.rate_nonneg x (v x) y hxy, fun x => M.rate_sum x (v x)⟩

/-- The generator of `st_toFsm M F` does not depend on `m` or `F`. -/
theorem st_gen_toFsm (M : st_Model X V) (F : X → (X → ℝ) → ℝ) (m : X → ℝ) (v : X → V) :
    fsm_gen (st_toFsm M F) m v = st_gen M v := rfl

/-- BFY, (7.20) and (7.2), pp. 59, 62 [level (a)]: finite-state form: the Lagrangian
`L(x, v, q) = f(x, v) + q·g(x, v)`, here `f(x, v) + ∑_y Q(x, v, y) q(y)`. -/
def st_lag (M : st_Model X V) (x : X) (v : V) (q : X → ℝ) : ℝ :=
  M.f x v + ∑ y, M.Q x v y * q y

/-- BFY, (7.20), p. 62 [level (a)]: finite-state form: `H(x, q) = inf_v L(x, v, q)`. -/
noncomputable def st_ham (M : st_Model X V) (x : X) (q : X → ℝ) : ℝ :=
  ⨅ v, st_lag M x v q

/-- The Lagrangian of `st_toFsm M F` is `L(x, v, q) + F(x, m)`. -/
theorem st_lag_toFsm (M : st_Model X V) (F : X → (X → ℝ) → ℝ) (x : X) (m : X → ℝ) (v : V)
    (q : X → ℝ) : fsm_lag (st_toFsm M F) x m v q = st_lag M x v q + F x m := by
  simp only [fsm_lag, st_lag, st_toFsm]
  ring

/-- BFY, (7.2)–(7.4) and (7.21)–(7.22), pp. 59–62 [level (a)]: finite-state form: at a minimiser
`v̂(x, q)` of the Lagrangian, `H(x, m, q) = H(x, q) + F(x, m)` and `H(x, q) = L(x, v̂, q)`; the
minimiser does not depend on `m`, so `G(x, m, q) = G(x, q)` is the row `Q(x, v̂(x, q), ·)`. -/
theorem eq_7_21 (M : st_Model X V) (F : X → (X → ℝ) → ℝ) {x : X} {m q : X → ℝ} {vhat : V}
    (hmin : ∀ w, st_lag M x vhat q ≤ st_lag M x w q) :
    fsm_ham (st_toFsm M F) x m q = st_ham M x q + F x m ∧
      st_ham M x q = st_lag M x vhat q := by
  have h2 : st_ham M x q = st_lag M x vhat q :=
    IsLeast.csInf_eq ⟨⟨vhat, rfl⟩, fun _ ⟨v, hv⟩ => hv ▸ hmin v⟩
  refine ⟨?_, h2⟩
  rw [fsm_ham_eq_lag (st_toFsm M F) (vhat := vhat) fun w => by
    rw [st_lag_toFsm, st_lag_toFsm]; linarith [hmin w], st_lag_toFsm, h2]

variable [DecidableEq X]

/-- The entries of `e^{tL}` lie in `[0, 1]` for an intensity matrix and `t ≥ 0`. -/
theorem st_exp_entry_le_one [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {t : ℝ}
    (ht : 0 ≤ t) (x y : X) : NormedSpace.exp (t • L) x y ≤ 1 := by
  have h := congrFun (exp_smul_mulVec_one hL t) x
  simp only [mulVec, dotProduct, mul_one] at h
  rw [← h]
  exact Finset.single_le_sum (fun z _ => exp_smul_nonneg hL ht x z) (Finset.mem_univ y)

/-- The law `m₀ e^{tL}` is bounded by `∑ |m₀|` for `t ≥ 0`. -/
theorem st_abs_law_le [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {t : ℝ} (ht : 0 ≤ t)
    (m₀ : X → ℝ) (y : X) : |(m₀ ᵥ* NormedSpace.exp (t • L)) y| ≤ ∑ x, |m₀ x| := by
  simp only [vecMul, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (exp_smul_nonneg hL ht x y)]
  exact mul_le_of_le_one_right (abs_nonneg _) (st_exp_entry_le_one hL ht x y)

/-- The discounted law `t ↦ e^{−αt} (m₀ e^{tL})_y` is integrable on `(0, ∞)`. -/
theorem st_integrableOn_law [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) (m₀ : X → ℝ) (y : X) :
    IntegrableOn (fun t => Real.exp (-(t * α)) * (m₀ ᵥ* NormedSpace.exp (t • L)) y)
      (Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-α * t)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hα
  refine (hexp.mul_const (∑ x, |m₀ x|)).mono' ?_ ?_
  · have hc : Continuous fun t : ℝ => (m₀ ᵥ* NormedSpace.exp (t • L)) y := by
      simp only [vecMul, dotProduct]
      exact continuous_finsetSum _ fun x _ =>
        continuous_const.mul ((continuous_exp_smul L).matrix_elem x y)
    exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).mul
      hc).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs,
      show -(t * α) = -α * t by ring]
    exact mul_le_mul_of_nonneg_left (st_abs_law_le hL (le_of_lt ht) m₀ y) (Real.exp_pos _).le

/-- BFY, (7.6) and (7.9), p. 60 [level (a)]: finite-state form: the discounted cost of a
stationary feedback with generator `L` and running cost `c` is
`J = ⟨m₀, u⟩ = ∫₀^∞ e^{−αt} ⟨m₀ e^{tL}, c⟩ dt`, the expectation of `∫₀^∞ e^{−αt} c(x(t)) dt`
for the chain started from `m₀`, whose law at time `t` is `m₀ e^{tL}`. -/
theorem eq_7_6 [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ} (hα : 0 < α)
    (m₀ c : X → ℝ) :
    m₀ ⬝ᵥ fsm_statValue L α c =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) * ((m₀ ᵥ* NormedSpace.exp (t • L)) ⬝ᵥ c) := by
  have h := eq_7_13 L α m₀ c
  have hsum : fsm_resolventLaw L α m₀ ⬝ᵥ c =
      α * ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) *
        ((m₀ ᵥ* NormedSpace.exp (t • L)) ⬝ᵥ c) := by
    simp only [dotProduct, eq_7_8 hL hα, Finset.mul_sum]
    rw [integral_finsetSum _ fun y _ => by
      simpa only [mul_assoc] using (st_integrableOn_law hL hα m₀ y).mul_const (c y),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← integral_mul_const]
    congr 2
    funext t
    ring
  rw [hsum] at h
  exact mul_left_cancel₀ hα.ne' h

/-- BFY, (7.11) and p. 61 [level (a)]: finite-state form: "if we compute
`α ∫₀^∞ e^{−αt} p_{v̂}(t) dt` we easily see that it satisfies the second equation (7.1)": the
discounted occupation law of the law `p(t) = m₀ e^{tL}` of the Fokker–Planck equation (7.11)
solves `m (αI − L) = α m₀`. -/
theorem st_occupation_solves [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) (m₀ : X → ℝ) :
    (fun y => α * ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) *
        (m₀ ᵥ* NormedSpace.exp (t • L)) y) ᵥ* (α • (1 : Matrix X X ℝ) - L) = α • m₀ := by
  have h : (fun y => α * ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) *
      (m₀ ᵥ* NormedSpace.exp (t • L)) y) = fsm_resolventLaw L α m₀ :=
    funext fun y => (eq_7_8 hL hα m₀ y).symm
  rw [h]
  exact fsm_resolventLaw_spec hL hα m₀

/-- The occupation law is positive where `m₀` is: `p_y (α − L_yy) ≥ α m₀(y)`. -/
theorem st_resolventLaw_pos [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) {y : X} (hy : 0 < m₀ y) :
    0 < fsm_resolventLaw L α m₀ y := by
  set p := fsm_resolventLaw L α m₀ with hp
  have hpd := fsm_resolventLaw_isDistribution hL hα hm₀
  have h := congrFun (fsm_resolventLaw_spec hL hα m₀) y
  simp only [vecMul, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Pi.smul_apply] at h
  have hsplit : ∑ x, p x * L x y = p y * L y y + ∑ x ∈ Finset.univ.erase y, p x * L x y :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ y)).symm
  have hoff : 0 ≤ ∑ x ∈ Finset.univ.erase y, p x * L x y :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hpd.nonneg x)
      (hL.1 x y (Finset.ne_of_mem_erase hx))
  have hdiag : ∑ x, p x * (α * if x = y then 1 else 0) = α * p y := by
    simp [mul_comm]
  rw [hdiag, hsplit] at h
  have hLyy : L y y ≤ 0 := by
    have hrow := hL.2 y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at hrow
    have : 0 ≤ ∑ x ∈ Finset.univ.erase y, L y x :=
      Finset.sum_nonneg fun x hx => hL.1 y x (Finset.ne_of_mem_erase hx).symm
    linarith
  by_contra hle
  push Not at hle
  have hp0 : p y = 0 := le_antisymm hle (hpd.nonneg y)
  rw [hp0] at h
  nlinarith [mul_pos hα hy]

/-- The value of a constant cost: `(αI − L)⁻¹ c 1 = (c / α) 1`. -/
theorem st_statValue_const [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) (c : ℝ) : fsm_statValue L α (fun _ => c) = fun _ => c / α := by
  symm
  have hsol : (α • (1 : Matrix X X ℝ) - L) *ᵥ (fun _ => c / α) = fun _ => c := by
    funext x
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : (L *ᵥ fun _ => c / α) x = 0 := by
      simp [mulVec, dotProduct, ← Finset.sum_mul, hL.2 x]
    rw [h0]
    field_simp
    ring
  rw [← hsol, fsm_statValue, mulVec_mulVec, nonsing_inv_mul _ (fsm_isUnit_det hL hα),
    one_mulVec]

/-- `(αI − L)⁻¹` is monotone and maps `|c| ≤ B` to `|u| ≤ B / α`. -/
theorem st_abs_statValue_le [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) {c : X → ℝ} {B : ℝ} (hc : ∀ x, |c x| ≤ B) (x : X) :
    |fsm_statValue L α c x| ≤ B / α := by
  have hinv := (constant_discounting hL hα 0).2.2.1
  have hB := st_statValue_const hL hα B
  have hlin : ∀ d : X → ℝ, fsm_statValue L α d x =
      ∑ y, (α • (1 : Matrix X X ℝ) - L)⁻¹ x y * d y := fun d => rfl
  have h1 : fsm_statValue L α c x ≤ B / α := by
    rw [← congrFun hB x, hlin, hlin]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (le_of_abs_le (hc y)) (hinv x y)
  have h2 : -(B / α) ≤ fsm_statValue L α c x := by
    rw [← congrFun hB x, hlin, hlin, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun y _ => by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hc y)) (hinv x y)
  exact abs_le.2 ⟨h2, h1⟩

omit [DecidableEq X] in
/-- **Uniqueness of the stationary HJB solution**: two solutions of `αu = min_v L(x, m, v, u)`
(with minimisers) coincide. -/
theorem st_hjb_unique [Nonempty X] (M : fsm_Model X V) {α : ℝ} (hα : 0 < α) {m u₁ u₂ : X → ℝ}
    {v₁ v₂ : X → V} (hu₁ : ∀ x, α * u₁ x = fsm_lag M x m (v₁ x) u₁)
    (hmin₁ : ∀ x w, fsm_lag M x m (v₁ x) u₁ ≤ fsm_lag M x m w u₁)
    (hu₂ : ∀ x, α * u₂ x = fsm_lag M x m (v₂ x) u₂)
    (hmin₂ : ∀ x w, fsm_lag M x m (v₂ x) u₂ ≤ fsm_lag M x m w u₂) : u₁ = u₂ := by
  classical
  obtain ⟨h₁, hle₁, -⟩ := fsm_stat_verification M hα hu₁ hmin₁
  obtain ⟨h₂, hle₂, -⟩ := fsm_stat_verification M hα hu₂ hmin₂
  funext x
  refine le_antisymm ?_ ?_
  · have := hle₁ v₂ x
    rwa [← h₂] at this
  · have := hle₂ v₁ x
    rwa [← h₁] at this

omit [DecidableEq X] in
/-- **Stability of the stationary HJB equation** in the coupling term: if `u_i` solves
`αu = min_v [f(x, v) + Q u] + F_i(x)` (`i = 1, 2`) and `|F₁ − F₂| ≤ ε`, then
`|u₁ − u₂| ≤ ε / α`. -/
theorem st_hjb_stability [Nonempty X] (M : st_Model X V) {α : ℝ} (hα : 0 < α)
    {F₁ F₂ : X → (X → ℝ) → ℝ} {m u₁ u₂ : X → ℝ} {v₁ v₂ : X → V}
    (hu₁ : ∀ x, α * u₁ x = fsm_lag (st_toFsm M F₁) x m (v₁ x) u₁)
    (hmin₁ : ∀ x w, fsm_lag (st_toFsm M F₁) x m (v₁ x) u₁ ≤ fsm_lag (st_toFsm M F₁) x m w u₁)
    (hu₂ : ∀ x, α * u₂ x = fsm_lag (st_toFsm M F₂) x m (v₂ x) u₂)
    (hmin₂ : ∀ x w, fsm_lag (st_toFsm M F₂) x m (v₂ x) u₂ ≤ fsm_lag (st_toFsm M F₂) x m w u₂)
    {ε : ℝ} (hε : ∀ x, |F₁ x m - F₂ x m| ≤ ε) (x : X) : |u₁ x - u₂ x| ≤ ε / α := by
  classical
  obtain ⟨h₁, hle₁, -⟩ := fsm_stat_verification _ hα hu₁ hmin₁
  obtain ⟨h₂, hle₂, -⟩ := fsm_stat_verification _ hα hu₂ hmin₂
  -- the value of a fixed feedback is affine in the coupling term
  have hval : ∀ (v : X → V) (Fa Fb : X → (X → ℝ) → ℝ),
      fsm_statValue (fsm_gen (st_toFsm M Fa) m v) α (fun x => (st_toFsm M Fa).f x m (v x)) =
        fsm_statValue (fsm_gen (st_toFsm M Fb) m v) α (fun x => (st_toFsm M Fb).f x m (v x)) +
          fsm_statValue (st_gen M v) α (fun x => Fa x m - Fb x m) := fun v Fa Fb => by
    simp only [fsm_statValue, st_gen_toFsm, ← mulVec_add]
    congr 1
    funext y
    simp only [st_toFsm, Pi.add_apply]
    ring
  have hb : ∀ (v : X → V) (Fa Fb : X → (X → ℝ) → ℝ), (∀ x, |Fa x m - Fb x m| ≤ ε) →
      ∀ x, |fsm_statValue (st_gen M v) α (fun x => Fa x m - Fb x m) x| ≤ ε / α :=
    fun v Fa Fb h x => st_abs_statValue_le (st_gen_isIntensity M v) hα h x
  have hε' : ∀ x, |F₂ x m - F₁ x m| ≤ ε := fun x => by rw [abs_sub_comm]; exact hε x
  have hA : u₁ x ≤ u₂ x + ε / α := by
    have h := hle₁ v₂ x
    rw [hval v₂ F₁ F₂, ← h₂, Pi.add_apply] at h
    linarith [le_of_abs_le (hb v₂ F₁ F₂ hε x)]
  have hB : u₂ x ≤ u₁ x + ε / α := by
    have h := hle₂ v₁ x
    rw [hval v₁ F₂ F₁, ← h₁, Pi.add_apply] at h
    linarith [le_of_abs_le (hb v₁ F₂ F₁ hε' x)]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end BFY.Stationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The ergodic interpretation: the limit `α → 0` (BFY §7.1, p. 59)

Bensoussan, Frehse and Yam (2013), Section 7.1, p. 59, contrast their discounted stationary
problem with the ergodic problem of Lasry and Lions ("To obtain stationary problems, Lasry and
Lions consider ergodic situations"). In the finite-state setting the two are linked by an Abelian
limit, proved here at level (a):

* **Abelian limit of the occupation law** (`st_resolventLaw_tendsto`): if the generator `L` has a
  unique invariant probability vector `π`, the discounted occupation law
  `p_α = α m₀ (αI − L)⁻¹` of (7.8) converges to `π` as `α → 0⁺`, for every initial law `m₀`.
  Proof: `p_α` lies in the compact simplex, `p_α L = α(p_α − m₀) → 0`, so every cluster point is
  invariant, hence equal to `π`.
* **The ergodic cost** (`st_ergodic_cost`): `α J_α = α ⟨m₀, u_α⟩ → ⟨π, c⟩`.
* **Irreducible generators** (`st_unique_invariant_of_irreducible`): if `L + cI` is irreducible
  for some `c > 0`, the invariant law is unique (Sargent–Stachurski's Exercise 2.3.2 (iv) applied
  to the uniformised chain `I + L/c`), so the Abelian limit holds
  (`st_resolventLaw_tendsto_of_irreducible`).
* **Instance** (`st_twoState_tendsto`): the symmetric two-state chain, `p_α → (1/2, 1/2)`.

The existence of an invariant law for every intensity matrix (Brouwer) is
`BFY.FiniteStateMFG.fsm_exists_invariant`, imported.
-/

namespace BFY.Stationary

open Set Filter Topology Matrix
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `p_α L = α (p_α − m₀)`: the occupation law is invariant up to `O(α)`. -/
theorem st_resolventLaw_vecMul [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) (m₀ : X → ℝ) :
    fsm_resolventLaw L α m₀ ᵥ* L = α • (fsm_resolventLaw L α m₀ - m₀) := by
  have h := fsm_resolventLaw_spec hL hα m₀
  rw [vecMul_sub, vecMul_smul, vecMul_one] at h
  rw [smul_sub, ← h]
  abel

/-- BFY, Section 7.1, p. 59 [level (a)]: the ergodic interpretation, finite-state form (Abelian
limit). If `L` has a unique invariant probability vector `π`, the `α`-discounted occupation law
converges to `π` as `α → 0⁺`, for every initial probability vector `m₀`. -/
theorem st_resolventLaw_tendsto [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L)
    {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) {π₀ : X → ℝ}
    (huniq : ∀ p ∈ fsm_simplex, p ᵥ* L = 0 → p = π₀) :
    Tendsto (fun α => fsm_resolventLaw L α m₀) (𝓝[>] 0) (𝓝 π₀) := by
  have hmem : ∀ᶠ α in 𝓝[>] (0 : ℝ), fsm_resolventLaw L α m₀ ∈ fsm_simplex :=
    eventually_nhdsWithin_of_forall fun α hα => fsm_resolventLaw_isDistribution hL hα hm₀
  -- `p_α L → 0`
  have hlim : Tendsto (fun α => fsm_resolventLaw L α m₀ ᵥ* L) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun y => ?_
    have hbd : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        |(fsm_resolventLaw L α m₀ ᵥ* L) y| ≤ α * (1 + |m₀ y|) :=
      eventually_nhdsWithin_of_forall fun α hα => by
        have hα' : (0 : ℝ) < α := hα
        have hd := fsm_resolventLaw_isDistribution hL hα' hm₀
        rw [st_resolventLaw_vecMul hL hα' m₀]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos hα']
        refine mul_le_mul_of_nonneg_left ?_ hα'.le
        refine (abs_sub _ _).trans (add_le_add_left ?_ _)
        rw [abs_of_nonneg (hd.nonneg y)]
        exact fsm_le_one_of_mem_simplex hd y
    have hα0 : Tendsto (fun α : ℝ => α * (1 + |m₀ y|)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun α : ℝ => α * (1 + |m₀ y|)) (𝓝 0) (𝓝 (0 * (1 + |m₀ y|))) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hbd) hα0
  refine fsm_isCompact_simplex.tendsto_nhds_of_unique_mapClusterPt hmem fun q hq hcl => ?_
  refine huniq q hq ?_
  have hcont : ContinuousAt (fun p : X → ℝ => p ᵥ* L) q :=
    (Continuous.matrix_vecMul continuous_id continuous_const).continuousAt
  have hcl' := hcl.continuousAt_comp hcont
  have hne : NeBot (𝓝 (q ᵥ* L) ⊓ 𝓝 0) :=
    NeBot.mono hcl' (inf_le_inf_left _ hlim)
  exact eq_of_nhds_neBot hne

/-- BFY, Section 7.1, p. 59 [level (a)]: the ergodic cost: with a unique invariant law `π`,
`α J_α = α ⟨m₀, (αI − L)⁻¹ c⟩ → ⟨π, c⟩` as `α → 0⁺` (the constant of the ergodic problem). -/
theorem st_ergodic_cost [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) {π₀ : X → ℝ} (huniq : ∀ p ∈ fsm_simplex, p ᵥ* L = 0 → p = π₀)
    (c : X → ℝ) :
    Tendsto (fun α => α * (m₀ ⬝ᵥ fsm_statValue L α c)) (𝓝[>] 0) (𝓝 (π₀ ⬝ᵥ c)) := by
  simp only [eq_7_13]
  exact ((continuous_id.dotProduct continuous_const).tendsto π₀).comp
    (st_resolventLaw_tendsto hL hm₀ huniq)

/-- An irreducible `L + cI` (`c > 0`) gives a unique invariant probability vector of `L`, and it
is everywhere positive. -/
theorem st_unique_invariant_of_irreducible [Nonempty X] {L : Matrix X X ℝ}
    (hL : IsIntensity L) {c : ℝ} (hc : 0 < c)
    (hirr : SargentStachurski.ContinuousTime.Irreducible (L + c • 1)) :
    ∃ π₀ ∈ fsm_simplex, π₀ ᵥ* L = 0 ∧ (∀ x, 0 < π₀ x) ∧
      ∀ p ∈ fsm_simplex, p ᵥ* L = 0 → p = π₀ := by
  set P : Matrix X X ℝ := c⁻¹ • (L + c • 1) with hP
  have hPeq : P = 1 + c⁻¹ • L := by
    rw [hP, smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, add_comm]
  have hmarkov : IsMarkov P := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [hP, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hc.le) (hirr.1 x y)
    · simp only [hPeq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hL.2 x, mul_zero, add_zero, Matrix.one_apply, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
  have hPirr : SargentStachurski.ContinuousTime.Irreducible P := by
    refine ⟨hmarkov.nonneg, fun x y => ?_⟩
    obtain ⟨k, hk, hpos⟩ := hirr.2 x y
    refine ⟨k, hk, ?_⟩
    rw [hP, smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (pow_pos (inv_pos.2 hc) k) hpos
  have hiff : ∀ p : X → ℝ, p ᵥ* P = p ↔ p ᵥ* L = 0 := fun p => by
    rw [hPeq, vecMul_add, vecMul_one, vecMul_smul]
    constructor
    · intro h
      have h2 : c⁻¹ • (p ᵥ* L) = 0 := by
        have := congrArg (fun w => w - p) h
        simpa using this
      exact (smul_eq_zero.1 h2).resolve_left (inv_ne_zero hc.ne')
    · intro h
      rw [h, smul_zero, add_zero]
  obtain ⟨ψ, hψ, hψP, hψpos, huniq⟩ := hmarkov.exists_unique_stationary_of_irreducible hPirr
  exact ⟨ψ, hψ, (hiff ψ).1 hψP, hψpos, fun p hp hpL => huniq p hp ((hiff p).2 hpL)⟩

/-- BFY, Section 7.1, p. 59 [level (a)]: the Abelian limit for an irreducible generator: if
`L + cI` is irreducible (`c > 0`), the occupation law converges, as `α → 0⁺`, to the unique
invariant law, which is everywhere positive. -/
theorem st_resolventLaw_tendsto_of_irreducible [Nonempty X] {L : Matrix X X ℝ}
    (hL : IsIntensity L) {c : ℝ} (hc : 0 < c)
    (hirr : SargentStachurski.ContinuousTime.Irreducible (L + c • 1)) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) :
    ∃ π₀ ∈ fsm_simplex, π₀ ᵥ* L = 0 ∧ (∀ x, 0 < π₀ x) ∧
      Tendsto (fun α => fsm_resolventLaw L α m₀) (𝓝[>] 0) (𝓝 π₀) := by
  obtain ⟨π₀, hπ, hπL, hpos, huniq⟩ := st_unique_invariant_of_irreducible hL hc hirr
  exact ⟨π₀, hπ, hπL, hpos, st_resolventLaw_tendsto hL hm₀ huniq⟩

/-- The symmetric two-state generator (switching at rate one). -/
def st_twoStateGen : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

/-- The symmetric two-state generator is an intensity matrix. -/
theorem st_twoStateGen_isIntensity : IsIntensity st_twoStateGen := by
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · fin_cases x <;> fin_cases y <;> simp_all [st_twoStateGen]
  · fin_cases x <;> simp [st_twoStateGen, Fin.sum_univ_two]

/-- **Instance** of the Abelian limit: for the symmetric two-state chain and any initial law,
the occupation law tends to `(1/2, 1/2)` as `α → 0⁺`. -/
theorem st_twoState_tendsto {m₀ : Fin 2 → ℝ} (hm₀ : IsDistribution m₀) :
    Tendsto (fun α => fsm_resolventLaw st_twoStateGen α m₀) (𝓝[>] 0)
      (𝓝 fun _ => 1 / 2) := by
  have hirr : SargentStachurski.ContinuousTime.Irreducible (st_twoStateGen + (2 : ℝ) • 1) := by
    refine irreducible_of_pos fun x y => ?_
    fin_cases x <;> fin_cases y <;> norm_num [st_twoStateGen]
  obtain ⟨π₀, hπ, hπL, -, hlim⟩ :=
    st_resolventLaw_tendsto_of_irreducible st_twoStateGen_isIntensity two_pos hirr hm₀
  have hhalf : π₀ = fun _ => 1 / 2 := by
    have h0 := congrFun hπL 0
    have hs := hπ.sum_eq_one
    simp only [vecMul, dotProduct, Fin.sum_univ_two, st_twoStateGen] at h0 hs
    norm_num at h0
    funext x
    fin_cases x <;> simp <;> linarith
  rwa [hhalf] at hlim

end BFY.Stationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Potential games: the stationary MFG as a first-order condition (BFY §7.3, pp. 61–62)

Bensoussan, Frehse and Yam (2013), Section 7.3, (7.14)–(7.22), pp. 61–62, at level (a) in the
finite-state setting. The control at each state is a real number `v(x)`; the jump rates
`Q(x, v, y)` and the cost `f(x, v)` are differentiable in `v`; the mean field term is the
gradient `∂Φ/∂m` of a differentiable potential `Φ` (7.14), represented by its Fréchet derivative
`Φ'(m)` with `∂Φ/∂m(m)(x) = Φ'(m)(δ_x)` (`st_DΦ`).

* **(7.15)–(7.16)**: the occupation law `p_{v,α}` (`st_law`, `eq_7_15`) and the potential
  `αJ(v) = ⟨p_{v,α}, f_v⟩ + Φ(p_{v,α})` (`st_potJ`).
* **(7.17)–(7.18)**: the Gâteaux derivative
  `d/dθ αJ(v + θṽ)|₀ = ∑_x p_{v,α}(x) ∂L/∂v(x, v(x), u_v) ṽ(x)`, with `u_v` the solution of the
  adjoint equation `αu − L_v u = f_v + ∂Φ/∂m(p_{v,α})` (`st_adj`, `eq_7_18`, `eq_7_17`). The proof
  differentiates the occupation law through the resolvent identity
  `p_θ − p_0 = p_θ (L_θ − L_0)(αI − L_0)⁻¹` (`st_law_sub`).
* **(7.19)** (`eq_7_19`): at a minimiser of `J`, `∂L/∂v(x, v(x), u_v) = 0` at every state `x`
  with `p_{v,α}(x) > 0`. As printed, (7.19) is claimed at every `x`; this is false at states the
  occupation law does not charge (`st_eq_7_19_counterexample`).
* **(7.20)–(7.22) and p. 62** (`st_potential_isStatMFG`): with `m₀ > 0` and `L(x, ·, u)` convex, a
  minimiser of `J` attains the minimum of the Lagrangian, so `(u_v, p_{v,α})` solves the stationary
  system (7.1) with `H(x, m, q) = H(x, q) + ∂Φ/∂m(m)(x)` (7.21), and `(v, p_{v,α})` is a
  stationary MFG equilibrium (by `BFY.FiniteStateMFG.eq_7_1`).
-/

namespace BFY.Stationary

open Set Filter Topology Matrix
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- BFY, (7.15), p. 61 [level (a)]: finite-state form: the occupation law
`p_{v,α} = α m₀ (αI − L_v)⁻¹` of the feedback `v`. -/
noncomputable def st_law {V : Type*} (M : st_Model X V) (α : ℝ) (m₀ : X → ℝ) (v : X → V) :
    X → ℝ :=
  fsm_resolventLaw (st_gen M v) α m₀

/-- BFY, (7.14), p. 61 [level (a)]: finite-state form: `∂Φ/∂m(m)(x) = Φ'(m)(δ_x)`. -/
noncomputable def st_DΦ (Φ' : (X → ℝ) → (X → ℝ) →L[ℝ] ℝ) (m : X → ℝ) (x : X) : ℝ :=
  Φ' m (Pi.single x 1)

/-- BFY, (7.16), p. 61 [level (a)]: finite-state form: the potential
`αJ(v) = ⟨p_{v,α}, f(·, v)⟩ + Φ(p_{v,α})`. -/
noncomputable def st_potJ (M : st_Model X ℝ) (Φ : (X → ℝ) → ℝ) (α : ℝ) (m₀ v : X → ℝ) : ℝ :=
  st_law M α m₀ v ⬝ᵥ (fun x => M.f x (v x)) + Φ (st_law M α m₀ v)

/-- BFY, (7.18), p. 62 [level (a)]: finite-state form: the adjoint state `u_v`, the solution of
`αu − L_v u = f(·, v) + ∂Φ/∂m(p_{v,α})`. -/
noncomputable def st_adj (M : st_Model X ℝ) (Φ' : (X → ℝ) → (X → ℝ) →L[ℝ] ℝ) (α : ℝ)
    (m₀ v : X → ℝ) : X → ℝ :=
  fsm_statValue (st_gen M v) α (fun x => M.f x (v x) + st_DΦ Φ' (st_law M α m₀ v) x)

/-- BFY, (7.15), p. 61 [level (a)]: the occupation law solves `p(αI − L_v) = αm₀` (the
finite-state form of `A*p + div(g p) + αp = αm₀`) and is a probability vector. -/
theorem eq_7_15 [Nonempty X] {V : Type*} (M : st_Model X V) {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) (v : X → V) :
    st_law M α m₀ v ᵥ* (α • (1 : Matrix X X ℝ) - st_gen M v) = α • m₀ ∧
      IsDistribution (st_law M α m₀ v) :=
  ⟨fsm_resolventLaw_spec (st_gen_isIntensity M v) hα m₀,
    fsm_resolventLaw_isDistribution (st_gen_isIntensity M v) hα hm₀⟩

/-- BFY, (7.18), p. 62 [level (a)]: the adjoint state solves
`αu_v − L_v u_v = f(·, v) + ∂Φ/∂m(p_{v,α})`. -/
theorem eq_7_18 [Nonempty X] (M : st_Model X ℝ) (Φ' : (X → ℝ) → (X → ℝ) →L[ℝ] ℝ) {α : ℝ}
    (hα : 0 < α) (m₀ v : X → ℝ) (x : X) :
    α * st_adj M Φ' α m₀ v x - ∑ y, M.Q x (v x) y * st_adj M Φ' α m₀ v y =
      M.f x (v x) + st_DΦ Φ' (st_law M α m₀ v) x := by
  have h := congrFun (fsm_statValue_spec (st_gen_isIntensity M v) hα
    (fun x => M.f x (v x) + st_DΦ Φ' (st_law M α m₀ v) x)) x
  rw [← h]
  simp [st_adj, st_gen, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]

/-- The derivative `Φ'(m)` acts through the gradient: `Φ'(m) w = ∑_x w(x) ∂Φ/∂m(m)(x)`. -/
theorem st_fderiv_eq_sum (Φ' : (X → ℝ) → (X → ℝ) →L[ℝ] ℝ) (m w : X → ℝ) :
    Φ' m w = ∑ x, w x * st_DΦ Φ' m x := by
  have hw : w = ∑ x, w x • (Pi.single x 1 : X → ℝ) := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, st_DΦ]

/-- **The resolvent identity**: `p_w − p_v = (p_w (L_w − L_v))(αI − L_v)⁻¹`. -/
theorem st_law_sub [Nonempty X] {V : Type*} (M : st_Model X V) {α : ℝ} (hα : 0 < α)
    (m₀ : X → ℝ) (v w : X → V) :
    st_law M α m₀ w - st_law M α m₀ v =
      (st_law M α m₀ w ᵥ* (st_gen M w - st_gen M v)) ᵥ*
        (α • (1 : Matrix X X ℝ) - st_gen M v)⁻¹ := by
  have hv := fsm_resolventLaw_spec (st_gen_isIntensity M v) hα m₀
  have hw := fsm_resolventLaw_spec (st_gen_isIntensity M w) hα m₀
  have hunit := fsm_isUnit_det (st_gen_isIntensity M v) hα
  have key : (st_law M α m₀ w - st_law M α m₀ v) ᵥ* (α • (1 : Matrix X X ℝ) - st_gen M v) =
      st_law M α m₀ w ᵥ* (st_gen M w - st_gen M v) := by
    rw [sub_vecMul]
    simp only [st_law] at hv hw ⊢
    rw [hv, ← hw, ← vecMul_sub]
    congr 1
    abel
  rw [← key, vecMul_vecMul, mul_nonsing_inv _ hunit, vecMul_one]

/-- A convex function with zero derivative at `a` is minimal at `a`. -/
theorem st_le_of_convex_deriv_zero {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {a : ℝ}
    (hd : HasDerivAt g 0 a) (b : ℝ) : g a ≤ g b := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · have h := hg.le_slope_of_hasDerivAt (mem_univ a) (mem_univ b) hab hd
    rw [slope_def_field] at h
    have : 0 ≤ g b - g a := by
      have := div_nonneg_iff.1 h
      rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · linarith
    linarith
  · exact le_rfl
  · have h := hg.slope_le_of_hasDerivAt (mem_univ b) (mem_univ a) hab hd
    rw [slope_def_field] at h
    have hpos : 0 < a - b := by linarith
    have : (g a - g b) ≤ 0 := by
      by_contra hc
      push Not at hc
      linarith [div_pos hc hpos]
    linarith

/-- BFY, (7.17), p. 61 [level (a)]: finite-state form: the Gâteaux derivative of the potential,
`d/dθ αJ(v + θṽ)|_{θ=0} = ∑_x p_{v,α}(x) ∂L/∂v(x, v(x), u_v) ṽ(x)`, where
`∂L/∂v(x, v, q) = ∂f/∂v(x, v) + ∑_y ∂Q/∂v(x, v, y) q(y)` and `u_v` solves (7.18). -/
theorem eq_7_17 [Nonempty X] (M : st_Model X ℝ) {Φ : (X → ℝ) → ℝ}
    {Φ' : (X → ℝ) → (X → ℝ) →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) (v vt : X → ℝ) {dQ : X → X → ℝ} {df : X → ℝ}
    (hQ : ∀ x y, HasDerivAt (fun w => M.Q x w y) (dQ x y) (v x))
    (hf : ∀ x, HasDerivAt (fun w => M.f x w) (df x) (v x))
    (hΦ : HasFDerivAt Φ (Φ' (st_law M α m₀ v)) (st_law M α m₀ v)) :
    HasDerivAt (fun θ : ℝ => st_potJ M Φ α m₀ (v + θ • vt))
      (∑ x, st_law M α m₀ v x * (df x + ∑ y, dQ x y * st_adj M Φ' α m₀ v y) * vt x) 0 := by
  set p : ℝ → X → ℝ := fun θ => st_law M α m₀ (v + θ • vt) with hp
  set Lg : ℝ → Matrix X X ℝ := fun θ => st_gen M (v + θ • vt) with hLg
  set R : Matrix X X ℝ := (α • (1 : Matrix X X ℝ) - st_gen M v)⁻¹ with hR
  set D : Matrix X X ℝ := Matrix.of fun x z => dQ x z * vt x with hD
  have hv0 : v + (0 : ℝ) • vt = v := by rw [zero_smul, add_zero]
  have hp0 : p 0 = st_law M α m₀ v := by simp only [hp, hv0]
  have hL0 : Lg 0 = st_gen M v := by simp only [hLg, hv0]
  -- entries of the generator along the line
  have hLd : ∀ x z, HasDerivAt (fun θ => Lg θ x z) (dQ x z * vt x) 0 := fun x z => by
    have haff : HasDerivAt (fun θ : ℝ => v x + θ * vt x) (vt x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (vt x)).const_add (v x)
    have := (hQ x z).comp_of_eq (0 : ℝ) haff (by simp)
    simpa [hLg, st_gen, Function.comp_def] using this
  -- the resolvent identity along the line
  have hid : ∀ θ y, p θ y - p 0 y = ∑ z, (∑ x, p θ x * (Lg θ x z - Lg 0 x z)) * R z y :=
    fun θ y => by
      have h := congrFun (st_law_sub M hα m₀ v (v + θ • vt)) y
      rw [hp0, hL0]
      simpa [hp, hLg, hR, vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib] using h
  have hpd : ∀ θ, IsDistribution (p θ) := fun θ =>
    fsm_resolventLaw_isDistribution (st_gen_isIntensity M _) hα hm₀
  -- continuity of the law
  have hcont : ∀ y, Tendsto (fun θ => p θ y) (𝓝 0) (𝓝 (p 0 y)) := fun y => by
    have hsmall : Tendsto (fun θ => ∑ z, ∑ x, |Lg θ x z - Lg 0 x z| * |R z y|) (𝓝 0)
        (𝓝 0) := by
      have : Tendsto (fun θ => ∑ z, ∑ x, |Lg θ x z - Lg 0 x z| * |R z y|) (𝓝 0)
          (𝓝 (∑ z : X, ∑ x : X, |Lg 0 x z - Lg 0 x z| * |R z y|)) :=
        tendsto_finsetSum _ fun z _ => tendsto_finsetSum _ fun x _ =>
          ((((hLd x z).continuousAt.tendsto).sub tendsto_const_nhds).abs).mul_const _
      simpa using this
    have hbd : ∀ θ, ‖p θ y - p 0 y‖ ≤ ∑ z, ∑ x, |Lg θ x z - Lg 0 x z| * |R z y| := fun θ => by
      rw [hid, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [abs_mul, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => ?_)) (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg ((hpd θ).nonneg x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (fsm_le_one_of_mem_simplex (hpd θ) x)
    have := squeeze_zero_norm hbd hsmall
    simpa using this.add_const (p 0 y)
  -- the derivative of the law
  have hpder : ∀ y, HasDerivAt (fun θ => p θ y) (((p 0 ᵥ* D) ᵥ* R) y) 0 := fun y => by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : ∀ θ, slope (fun θ => p θ y) 0 θ =
        ∑ z, (∑ x, p θ x * slope (fun θ => Lg θ x z) 0 θ) * R z y := fun θ => by
      simp only [slope_def_field, sub_zero]
      rw [hid θ y, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [show slope (fun θ => p θ y) 0 = fun θ =>
        ∑ z, (∑ x, p θ x * slope (fun θ => Lg θ x z) 0 θ) * R z y from funext hslope]
    have hval : ((p 0 ᵥ* D) ᵥ* R) y = ∑ z, (∑ x, p 0 x * (dQ x z * vt x)) * R z y := by
      simp [vecMul, dotProduct, hD]
    rw [hval]
    refine tendsto_finsetSum _ fun z _ => (tendsto_finsetSum _ fun x _ => ?_).mul_const _
    exact ((hcont x).mono_left nhdsWithin_le_nhds).mul
      (hasDerivAt_iff_tendsto_slope.1 (hLd x z))
  have hpi : HasDerivAt p ((p 0 ᵥ* D) ᵥ* R) 0 := hasDerivAt_pi.2 hpder
  have hΦ' : HasFDerivAt Φ (Φ' (p 0)) (p 0) := by rw [hp0]; exact hΦ
  have hΦc := hΦ'.comp_hasDerivAt (0 : ℝ) hpi
  -- the running-cost term
  have hfd : ∀ x, HasDerivAt (fun θ : ℝ => M.f x (v x + θ * vt x)) (df x * vt x) 0 := fun x => by
    have haff : HasDerivAt (fun θ : ℝ => v x + θ * vt x) (vt x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (vt x)).const_add (v x)
    simpa [Function.comp_def] using (hf x).comp_of_eq (0 : ℝ) haff (by simp)
  have hdot : HasDerivAt (fun θ => ∑ x, p θ x * M.f x (v x + θ * vt x))
      (∑ x, (((p 0 ᵥ* D) ᵥ* R) x * M.f x (v x + 0 * vt x) + p 0 x * (df x * vt x))) 0 :=
    HasDerivAt.fun_sum fun x _ => (hpder x).mul (hfd x)
  have hall := hdot.add hΦc
  have hfun : (fun θ : ℝ => st_potJ M Φ α m₀ (v + θ • vt)) =
      (fun θ => ∑ x, p θ x * M.f x (v x + θ * vt x)) + Φ ∘ p := by
    funext θ
    simp [st_potJ, hp, dotProduct]
  rw [hfun]
  refine hall.congr_deriv ?_
  -- the value of the derivative
  set u := st_adj M Φ' α m₀ v with hu
  have hc : (fun x => M.f x (v x) + st_DΦ Φ' (p 0) x) =
      (α • (1 : Matrix X X ℝ) - st_gen M v) *ᵥ u := by
    rw [hu, st_adj, ← hp0, fsm_statValue_spec (st_gen_isIntensity M v) hα]
  have hdual : ∑ x, ((p 0 ᵥ* D) ᵥ* R) x * (M.f x (v x) + st_DΦ Φ' (p 0) x) =
      ∑ x, p 0 x * vt x * ∑ y, dQ x y * u y := by
    have h1 : ((p 0 ᵥ* D) ᵥ* R) ⬝ᵥ (fun x => M.f x (v x) + st_DΦ Φ' (p 0) x) =
        p 0 ⬝ᵥ (D *ᵥ u) := by
      rw [hc, ← dotProduct_mulVec, mulVec_mulVec, hR, nonsing_inv_mul _
        (fsm_isUnit_det (st_gen_isIntensity M v) hα), one_mulVec, dotProduct_mulVec]
    simp only [dotProduct] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mulVec, dotProduct, hD, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [st_fderiv_eq_sum, ← hp0]
  simp only [zero_mul, add_zero]
  rw [← Finset.sum_add_distrib]
  have hsplit : ∀ x, ((p 0 ᵥ* D) ᵥ* R) x * M.f x (v x) + p 0 x * (df x * vt x) +
      ((p 0 ᵥ* D) ᵥ* R) x * st_DΦ Φ' (p 0) x =
      ((p 0 ᵥ* D) ᵥ* R) x * (M.f x (v x) + st_DΦ Φ' (p 0) x) + p 0 x * df x * vt x :=
    fun x => by ring
  simp only [hsplit]
  rw [Finset.sum_add_distrib, hdual, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- BFY, (7.19), p. 62 [level (a)], corrected: at a minimiser `v` of `J`, the first-order
condition `∂L/∂v(x, v(x), u_v) = 0` holds at every state `x` charged by the occupation law,
`p_{v,α}(x) > 0`. (As printed, (7.19) is claimed at every `x`: see
`st_eq_7_19_counterexample`.) -/
theorem eq_7_19 [Nonempty X] (M : st_Model X ℝ) {Φ : (X → ℝ) → ℝ}
    {Φ' : (X → ℝ) → (X → ℝ) →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) {v : X → ℝ} (hopt : ∀ w, st_potJ M Φ α m₀ v ≤ st_potJ M Φ α m₀ w)
    {dQ : X → X → ℝ} {df : X → ℝ} (hQ : ∀ x y, HasDerivAt (fun w => M.Q x w y) (dQ x y) (v x))
    (hf : ∀ x, HasDerivAt (fun w => M.f x w) (df x) (v x))
    (hΦ : HasFDerivAt Φ (Φ' (st_law M α m₀ v)) (st_law M α m₀ v)) {x : X}
    (hx : 0 < st_law M α m₀ v x) :
    df x + ∑ y, dQ x y * st_adj M Φ' α m₀ v y = 0 := by
  have hd := eq_7_17 M hα hm₀ v (Pi.single x 1) hQ hf hΦ
  have hmin : IsLocalMin (fun θ : ℝ => st_potJ M Φ α m₀ (v + θ • Pi.single x 1)) 0 :=
    Filter.Eventually.of_forall fun θ => by
      simpa only [zero_smul, add_zero] using hopt (v + θ • Pi.single x 1)
  have h0 := hmin.hasDerivAt_eq_zero hd
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy])
    (fun h => absurd (Finset.mem_univ x) h)] at h0
  simp only [Pi.single_eq_same, mul_one] at h0
  exact (mul_eq_zero.1 h0).resolve_left hx.ne'

/-- BFY, (7.20)–(7.22) and p. 62 [level (a)]: the stationary MFG system as a necessary condition
of optimality for the potential game. If `v` minimises `J`, `m₀ > 0` and the Lagrangian
`L(x, ·, u_v)` is convex at every state, then `v(x)` minimises the Lagrangian, `(u_v, p_{v,α})`
solves the system (7.1) with `H(x, m, q) = H(x, q) + ∂Φ/∂m(m)(x)` (7.21), and `(v, p_{v,α})` is a
stationary MFG equilibrium of the model with running cost `f(x, v) + ∂Φ/∂m(m)(x)` (7.14). -/
theorem st_potential_isStatMFG [Nonempty X] (M : st_Model X ℝ) {Φ : (X → ℝ) → ℝ}
    {Φ' : (X → ℝ) → (X → ℝ) →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) (hpos : ∀ x, 0 < m₀ x) {v : X → ℝ}
    (hopt : ∀ w, st_potJ M Φ α m₀ v ≤ st_potJ M Φ α m₀ w)
    {dQ : X → X → ℝ} {df : X → ℝ} (hQ : ∀ x y, HasDerivAt (fun w => M.Q x w y) (dQ x y) (v x))
    (hf : ∀ x, HasDerivAt (fun w => M.f x w) (df x) (v x))
    (hΦ : HasFDerivAt Φ (Φ' (st_law M α m₀ v)) (st_law M α m₀ v))
    (hconv : ∀ x, ConvexOn ℝ univ fun w => st_lag M x w (st_adj M Φ' α m₀ v)) :
    (∀ x w, st_lag M x (v x) (st_adj M Φ' α m₀ v) ≤ st_lag M x w (st_adj M Φ' α m₀ v)) ∧
      (∀ x, α * st_adj M Φ' α m₀ v x = fsm_lag (st_toFsm M fun x m => st_DΦ Φ' m x) x
        (st_law M α m₀ v) (v x) (st_adj M Φ' α m₀ v)) ∧
      fsm_IsStatMFG (st_toFsm M fun x m => st_DΦ Φ' m x) α m₀ v (st_law M α m₀ v) ∧
      fsm_statCost (st_toFsm M fun x m => st_DΦ Φ' m x) α m₀ (st_law M α m₀ v) v =
        m₀ ⬝ᵥ st_adj M Φ' α m₀ v := by
  set u := st_adj M Φ' α m₀ v with hu
  set F : X → (X → ℝ) → ℝ := fun x m => st_DΦ Φ' m x with hF
  have hlagmin : ∀ x w, st_lag M x (v x) u ≤ st_lag M x w u := fun x w => by
    have hd : HasDerivAt (fun w => st_lag M x w u) (df x + ∑ y, dQ x y * u y) (v x) :=
      (hf x).add (HasDerivAt.fun_sum fun y _ => (hQ x y).mul_const (u y))
    have hz := eq_7_19 M hα hm₀ hopt hQ hf hΦ
      (st_resolventLaw_pos (st_gen_isIntensity M v) hα hm₀ (hpos x))
    rw [← hu] at hz
    rw [hz] at hd
    exact st_le_of_convex_deriv_zero (hconv x) hd w
  have hhjb : ∀ x, α * u x = fsm_lag (st_toFsm M F) x (st_law M α m₀ v) (v x) u := fun x => by
    rw [st_lag_toFsm, st_lag]
    have := eq_7_18 M Φ' hα m₀ v x
    rw [← hu] at this
    simp only [hF]
    linarith
  have hmin : ∀ x w, fsm_lag (st_toFsm M F) x (st_law M α m₀ v) (v x) u ≤
      fsm_lag (st_toFsm M F) x (st_law M α m₀ v) w u := fun x w => by
    rw [st_lag_toFsm, st_lag_toFsm]
    linarith [hlagmin x w]
  have hm : st_law M α m₀ v ᵥ* (α • (1 : Matrix X X ℝ) -
      fsm_gen (st_toFsm M F) (st_law M α m₀ v) v) = α • m₀ := by
    rw [st_gen_toFsm]
    exact (eq_7_15 M hα hm₀ v).1
  obtain ⟨h1, h2⟩ := eq_7_1 (st_toFsm M F) hα (fun x => hm₀.nonneg x) hhjb hmin hm
  exact ⟨hlagmin, hhjb, h1, h2⟩

/-- The model of the counterexample: no jumps, cost `f(x, v) = v²`. -/
def st_ceModel : st_Model (Fin 2) ℝ where
  Q _ _ _ := 0
  f _ w := w ^ 2
  rate_nonneg _ _ _ _ := le_rfl
  rate_sum _ _ := by simp

/-- BFY, (7.19), p. 62 [level (a)]: **counterexample** to (7.19) as printed ("a necessary
condition of optimality is `∂L/∂v(x, v(x), Du_v(x)) = 0`", at every `x`). Two states, no jumps,
`f(x, v) = v²`, `Φ = 0`, `α = 1`, `m₀ = δ₀`. The feedback `v = (0, 1)` minimises `J`, but at the
uncharged state `1` the derivative of the Lagrangian is `2v(1) = 2 ≠ 0`; at the charged state `0`
it vanishes, as `eq_7_19` says. -/
theorem st_eq_7_19_counterexample :
    IsDistribution (Pi.single 0 1 : Fin 2 → ℝ) ∧
      (∀ w, st_potJ st_ceModel (fun _ => 0) 1 (Pi.single 0 1) ![0, 1] ≤
        st_potJ st_ceModel (fun _ => 0) 1 (Pi.single 0 1) w) ∧
      (∀ x y, HasDerivAt (fun w => st_ceModel.Q x w y) 0 (![0, 1] x)) ∧
      (∀ x, HasDerivAt (fun w => st_ceModel.f x w) (2 * ![0, 1] x) (![0, 1] x)) ∧
      st_law st_ceModel 1 (Pi.single 0 1) ![0, 1] 1 = 0 ∧
      2 * ![(0 : ℝ), 1] 0 = 0 ∧ 2 * ![(0 : ℝ), 1] 1 ≠ 0 := by
  have hgen : ∀ v : Fin 2 → ℝ, st_gen st_ceModel v = 0 := fun v => by
    ext x y
    simp [st_gen, st_ceModel]
  have hlaw : ∀ v : Fin 2 → ℝ, st_law st_ceModel 1 (Pi.single 0 1) v = Pi.single 0 1 :=
    fun v => by
      have hL : IsIntensity (st_gen st_ceModel v) := st_gen_isIntensity _ v
      refine (fsm_resolventLaw_unique hL one_pos ?_).symm
      rw [hgen, sub_zero, one_smul, one_smul, vecMul_one]
  have hJ : ∀ v : Fin 2 → ℝ, st_potJ st_ceModel (fun _ => 0) 1 (Pi.single 0 1) v = v 0 ^ 2 :=
    fun v => by
      rw [st_potJ, hlaw]
      simp [dotProduct, Fin.sum_univ_two, st_ceModel]
  refine ⟨⟨fun x => ?_, by simp⟩, fun w => ?_, fun x y => ?_, fun x => ?_, ?_, by simp,
    by simp⟩
  · fin_cases x <;> simp
  · rw [hJ, hJ]
    have := sq_nonneg (w 0)
    simpa using this
  · simpa [st_ceModel] using hasDerivAt_const (![(0 : ℝ), 1] x) (0 : ℝ)
  · simpa [st_ceModel] using hasDerivAt_pow 2 (![(0 : ℝ), 1] x)
  · rw [hlaw]
    simp

end BFY.Stationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The dual problem: control of the HJB equation (BFY §7.3, pp. 62–63)

Bensoussan, Frehse and Yam (2013), Section 7.3, (7.23)–(7.31), pp. 62–63, at level (a) in the
finite-state setting with a finite action set `V`. The mean field term is `z(x)` in the HJB
equation (7.25), viewed as a control; the potential `Φ` enters through its conjugate (7.23).

* **(7.23)–(7.24)**: the conjugate `Φ*(z) = sup_m [Φ(m) − ⟨z, m⟩]` (`st_conj`); at a maximiser
  `m_z` it equals `Φ(m_z) − ⟨z, m_z⟩` (`st_conj_eq`) and, if `Φ` is differentiable there,
  `∂Φ/∂m(m_z) = z` (`eq_7_24`).
* **(7.25)–(7.26)**: the HJB equation with control `z`, `αu = min_v [f(x, v) + Q u] + z`
  (`st_IsHJB`), which has a unique solution `u_z` (`st_hjb_exists`, `st_IsHJB.unique`, `st_uz`);
  the objective `K(z) = Φ*(z) + α⟨m₀, u_z⟩` (`st_K`).
* **(7.27)** (Danskin): if the maximiser `m_{z+θz̃}` is continuous in `θ` at `0`,
  `d/dθ Φ*(z + θz̃)|₀ = −⟨m_z, z̃⟩` (`eq_7_27`).
* **(7.28)–(7.29)**: if the minimising feedback `v̂` of (7.25) is strict, `u_{z+θz̃}` is
  differentiable with derivative `ũ`, the solution of `αũ − L_{v̂} ũ = z̃` (`eq_7_28`, `eq_7_29`).
  As printed, (7.29) reads `Aũ + αu = Dũ·g(x, v̂(x, u_z(x))) + z̃`: the term `αu` should be `αũ`
  and the feedback is `v̂(x, Du_z(x))`; the same `u_z` for `Du_z` appears in (7.30).
* **(7.30)–(7.31)**: `m̄_z`, the occupation law of `v̂`, gives `α⟨m₀, ũ⟩ = ⟨m̄_z, z̃⟩` (`eq_7_30`),
  so `d/dθ K(z + θz̃)|₀ = ⟨m̄_z − m_z, z̃⟩` (`eq_7_31`).
* **p. 63**: at a minimiser `z` of `K`, `m̄_z = m_z =: m`, `z = ∂Φ/∂m(m)`, and `(u_z, m)` solves the
  system (7.1): `(v̂, m)` is a stationary MFG equilibrium of the potential model, and
  `K(z) = αJ(v̂)` (`st_dual_isStatMFG`).
* **Instance**: the quadratic potential `Φ(m) = −|m|²/2`, with `m_z = −z` and `Φ*(z) = |z|²/2`
  (`st_quadΦ_max`, `st_quadΦ_conj`).
-/

namespace BFY.Stationary

open Set Filter Topology Matrix
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]

/-- BFY, (7.23), p. 62 [level (a)]: finite-state form: the conjugate
`Φ*(z) = sup_m [Φ(m) − ∑_x z(x) m(x)]`. -/
noncomputable def st_conj (Φ : (X → ℝ) → ℝ) (z : X → ℝ) : ℝ :=
  ⨆ m, (Φ m - z ⬝ᵥ m)

/-- At a maximiser `m_z`, `Φ*(z) = Φ(m_z) − ⟨z, m_z⟩`. -/
theorem st_conj_eq {Φ : (X → ℝ) → ℝ} {z mz : X → ℝ} (hmax : ∀ m, Φ m - z ⬝ᵥ m ≤ Φ mz - z ⬝ᵥ mz) :
    st_conj Φ z = Φ mz - z ⬝ᵥ mz :=
  le_antisymm (ciSup_le hmax) (le_ciSup ⟨_, forall_mem_range.2 hmax⟩ mz)

/-- BFY, (7.24), p. 62 [level (a)]: at a point of supremum `m_z` of (7.23) where `Φ` is
differentiable, `∂Φ/∂m(m_z)(x) = z(x)`. -/
theorem eq_7_24 [DecidableEq X] {Φ : (X → ℝ) → ℝ} {Φ' : (X → ℝ) → (X → ℝ) →L[ℝ] ℝ}
    {z mz : X → ℝ} (hmax : ∀ m, Φ m - z ⬝ᵥ m ≤ Φ mz - z ⬝ᵥ mz) (hΦ : HasFDerivAt Φ (Φ' mz) mz)
    (x : X) : st_DΦ Φ' mz x = z x := by
  have hline : HasDerivAt (fun θ : ℝ => mz + θ • Pi.single x 1) (Pi.single x 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single x (1 : ℝ))).const_add mz
  have hΦl := hΦ.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hlin : HasDerivAt (fun θ : ℝ => z ⬝ᵥ (mz + θ • Pi.single x 1)) (z x) 0 := by
    have h : (fun θ : ℝ => z ⬝ᵥ (mz + θ • Pi.single x 1)) = fun θ => z ⬝ᵥ mz + θ * z x := by
      funext θ
      simp [dotProduct_add, dotProduct_smul]
    rw [h]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z x)).const_add (z ⬝ᵥ mz)
  have hmaxl : IsLocalMax (fun θ : ℝ => Φ (mz + θ • Pi.single x 1) -
      z ⬝ᵥ (mz + θ • Pi.single x 1)) 0 :=
    Filter.Eventually.of_forall fun θ => by
      have h := hmax (mz + θ • Pi.single x 1)
      simp only [zero_smul, add_zero]
      exact h
  have h0 := hmaxl.hasDerivAt_eq_zero (hΦl.sub hlin)
  rw [st_DΦ]
  linarith

/-- BFY, (7.25), p. 62 [level (a)]: finite-state form: `u` solves the HJB equation with control
`z`, `αu(x) = L(x, v̂(x), u) + z(x)` with `v̂(x)` minimising the Lagrangian, i.e.
`αu = H(x, u) + z`. -/
def st_IsHJB (M : st_Model X V) (α : ℝ) (z u : X → ℝ) (vhat : X → V) : Prop :=
  (∀ x, α * u x = st_lag M x (vhat x) u + z x) ∧ ∀ x w, st_lag M x (vhat x) u ≤ st_lag M x w u

/-- The HJB equation (7.25) in the form of `BFYFiniteStateMFG` (coupling `F(x, m) = z(x)`). -/
theorem st_IsHJB.toFsm {M : st_Model X V} {α : ℝ} {z u : X → ℝ} {vhat : X → V}
    (h : st_IsHJB M α z u vhat) (m : X → ℝ) :
    (∀ x, α * u x = fsm_lag (st_toFsm M fun x _ => z x) x m (vhat x) u) ∧
      ∀ x w, fsm_lag (st_toFsm M fun x _ => z x) x m (vhat x) u ≤
        fsm_lag (st_toFsm M fun x _ => z x) x m w u :=
  ⟨fun x => by rw [st_lag_toFsm, h.1 x], fun x w => by
    rw [st_lag_toFsm, st_lag_toFsm]; linarith [h.2 x w]⟩

/-- The HJB equation (7.25) has a solution (finite action set). -/
theorem st_hjb_exists [Nonempty X] [Finite V] [Nonempty V] (M : st_Model X V) {α : ℝ}
    (hα : 0 < α) (z : X → ℝ) : ∃ u vhat, st_IsHJB M α z u vhat := by
  obtain ⟨u, vhat, hu, hmin⟩ := fsm_stat_hjb_exists (st_toFsm M fun x _ => z x) hα 0
  refine ⟨u, vhat, fun x => ?_, fun x w => ?_⟩
  · rw [hu x, st_lag_toFsm]
  · have := hmin x w
    rw [st_lag_toFsm, st_lag_toFsm] at this
    linarith

/-- The solution of (7.25) is unique. -/
theorem st_IsHJB.unique [Nonempty X] {M : st_Model X V} {α : ℝ} (hα : 0 < α) {z u₁ u₂ : X → ℝ}
    {v₁ v₂ : X → V} (h₁ : st_IsHJB M α z u₁ v₁) (h₂ : st_IsHJB M α z u₂ v₂) : u₁ = u₂ :=
  st_hjb_unique _ hα (h₁.toFsm 0).1 (h₁.toFsm 0).2 (h₂.toFsm 0).1 (h₂.toFsm 0).2

/-- BFY, (7.25), p. 62 [level (a)]: the state `u_z`, the solution of (7.25). -/
noncomputable def st_uz [Nonempty X] [Finite V] [Nonempty V] (M : st_Model X V) {α : ℝ}
    (hα : 0 < α) (z : X → ℝ) : X → ℝ :=
  (st_hjb_exists M hα z).choose

/-- `u_z` solves (7.25). -/
theorem st_uz_spec [Nonempty X] [Finite V] [Nonempty V] (M : st_Model X V) {α : ℝ} (hα : 0 < α)
    (z : X → ℝ) : ∃ vhat, st_IsHJB M α z (st_uz M hα z) vhat :=
  (st_hjb_exists M hα z).choose_spec

/-- BFY, (7.26), p. 63 [level (a)]: the objective `K(z) = Φ*(z) + α ⟨m₀, u_z⟩`. -/
noncomputable def st_K [Nonempty X] [Finite V] [Nonempty V] (M : st_Model X V)
    (Φ : (X → ℝ) → ℝ) {α : ℝ} (hα : 0 < α) (m₀ z : X → ℝ) : ℝ :=
  st_conj Φ z + α * (m₀ ⬝ᵥ st_uz M hα z)

/-- BFY, (7.27), p. 63 [level (a)]: Danskin's formula for the conjugate. If `m_z` is a maximiser
of (7.23) for every `z` and `θ ↦ m_{z+θz̃}` is continuous at `0`, then
`d/dθ Φ*(z + θz̃)|_{θ=0} = −⟨m_z, z̃⟩`. -/
theorem eq_7_27 {Φ : (X → ℝ) → ℝ} {mz : (X → ℝ) → X → ℝ}
    (hmax : ∀ z m, Φ m - z ⬝ᵥ m ≤ Φ (mz z) - z ⬝ᵥ mz z) (z zt : X → ℝ)
    (hcont : ContinuousAt (fun θ : ℝ => mz (z + θ • zt)) 0) :
    HasDerivAt (fun θ : ℝ => st_conj Φ (z + θ • zt)) (-(mz z ⬝ᵥ zt)) 0 := by
  set g : ℝ → ℝ := fun θ => st_conj Φ (z + θ • zt) with hg
  set c : ℝ → ℝ := fun θ => mz (z + θ • zt) ⬝ᵥ zt with hc
  have hz0 : z + (0 : ℝ) • zt = z := by rw [zero_smul, add_zero]
  have hc0 : c 0 = mz z ⬝ᵥ zt := by simp only [hc, hz0]
  have hgθ : ∀ θ, g θ = Φ (mz (z + θ • zt)) - (z + θ • zt) ⬝ᵥ mz (z + θ • zt) :=
    fun θ => st_conj_eq (hmax _)
  -- the two one-sided bounds
  have hbd : ∀ θ, 0 ≤ g θ - g 0 + θ * c 0 ∧ g θ - g 0 + θ * c 0 ≤ θ * (c 0 - c θ) := by
    intro θ
    have h1 := hmax (z + θ • zt) (mz z)
    have h2 := hmax z (mz (z + θ • zt))
    have hg0 : g 0 = Φ (mz z) - z ⬝ᵥ mz z := by rw [hgθ, hz0]
    rw [hgθ θ, hg0, hc0]
    simp only [hc, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm zt] at h1 h2 ⊢
    constructor <;> nlinarith
  have hcl : Tendsto c (𝓝 0) (𝓝 (c 0)) :=
    ((continuous_id.dotProduct continuous_const).continuousAt.comp hcont).tendsto
  rw [hasDerivAt_iff_tendsto_slope, ← hc0]
  have hlim : Tendsto (fun θ => |c θ - c 0|) (𝓝[≠] 0) (𝓝 0) := by
    have := ((hcl.sub_const (c 0)).abs).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hlim)
  refine eventually_nhdsWithin_of_forall fun θ hθ => ?_
  have hθ0 : θ ≠ 0 := hθ
  obtain ⟨hlo, hhi⟩ := hbd θ
  rw [norm_norm, Real.norm_eq_abs, slope_def_field, sub_zero, sub_neg_eq_add]
  have heq : (g θ - g 0) / θ + c 0 = (g θ - g 0 + θ * c 0) / θ := by
    field_simp
  rw [heq, abs_div, div_le_iff₀ (abs_pos.2 hθ0), abs_of_nonneg hlo]
  calc g θ - g 0 + θ * c 0 ≤ θ * (c 0 - c θ) := hhi
    _ ≤ |θ * (c 0 - c θ)| := le_abs_self _
    _ = |c θ - c 0| * |θ| := by rw [abs_mul, abs_sub_comm, mul_comm]

variable [DecidableEq X]

/-- BFY, (7.29), p. 63 [level (a)], corrected: `ũ = (αI − L_{v̂})⁻¹ z̃` solves
`αũ − L_{v̂} ũ = z̃`, the linearisation of (7.25) at the feedback `v̂(x, Du_z(x))` (the book
prints `αu` for `αũ` and `v̂(x, u_z(x))` for `v̂(x, Du_z(x))`). -/
theorem eq_7_29 [Nonempty X] (M : st_Model X V) {α : ℝ} (hα : 0 < α) (vhat : X → V)
    (zt : X → ℝ) (x : X) :
    α * fsm_statValue (st_gen M vhat) α zt x -
      ∑ y, M.Q x (vhat x) y * fsm_statValue (st_gen M vhat) α zt y = zt x := by
  have h := congrFun (fsm_statValue_spec (st_gen_isIntensity M vhat) hα zt) x
  rw [← h]
  simp [st_gen, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]

/-- BFY, (7.28), p. 63 [level (a)]: if the minimising feedback `v̂` of (7.25) at `z` is strict,
then `θ ↦ u_{z+θz̃}(x)` is differentiable at `0` with derivative `ũ(x)`, where `ũ` solves the
(corrected) linearised equation (7.29): for small `θ` the same `v̂` stays optimal and
`u_{z+θz̃} = u_z + θũ`. -/
theorem eq_7_28 [Nonempty X] [Finite V] [Nonempty V] (M : st_Model X V) {α : ℝ} (hα : 0 < α)
    {z : X → ℝ} {vhat : X → V} (hu : st_IsHJB M α z (st_uz M hα z) vhat)
    (hstrict : ∀ x w, w ≠ vhat x →
      st_lag M x (vhat x) (st_uz M hα z) < st_lag M x w (st_uz M hα z)) (zt : X → ℝ) (x : X) :
    HasDerivAt (fun θ : ℝ => st_uz M hα (z + θ • zt) x)
      (fsm_statValue (st_gen M vhat) α zt x) 0 := by
  set u := st_uz M hα z with hudef
  set ut := fsm_statValue (st_gen M vhat) α zt with hut
  have hlag : ∀ x w (θ : ℝ), st_lag M x w (u + θ • ut) =
      st_lag M x w u + θ * ∑ y, M.Q x w y * ut y := fun x w θ => by
    simp only [st_lag, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  -- `u + θ ũ` solves (7.25) at `z + θ z̃` for small `θ`
  have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), st_IsHJB M α (z + θ • zt) (u + θ • ut) vhat := by
    have hmin : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ x w,
        st_lag M x (vhat x) (u + θ • ut) ≤ st_lag M x w (u + θ • ut) := by
      refine eventually_all.2 fun x => eventually_all.2 fun w => ?_
      by_cases hw : w = vhat x
      · exact Filter.Eventually.of_forall fun θ => by rw [hw]
      · have hpos : 0 < st_lag M x w u - st_lag M x (vhat x) u := sub_pos.2 (hstrict x w hw)
        have ht : Tendsto (fun θ : ℝ => st_lag M x w u - st_lag M x (vhat x) u +
            θ * (∑ y, M.Q x w y * ut y - ∑ y, M.Q x (vhat x) y * ut y)) (𝓝 0)
            (𝓝 (st_lag M x w u - st_lag M x (vhat x) u)) := by
          have hcf : Continuous fun θ : ℝ => st_lag M x w u - st_lag M x (vhat x) u +
              θ * (∑ y, M.Q x w y * ut y - ∑ y, M.Q x (vhat x) y * ut y) := by fun_prop
          simpa using hcf.tendsto 0
        filter_upwards [ht.eventually_const_lt hpos] with θ hθ
        rw [hlag, hlag]
        nlinarith
    filter_upwards [hmin] with θ hθ
    refine ⟨fun x => ?_, hθ⟩
    have h1 := hu.1 x
    have h2 := eq_7_29 M hα vhat zt x
    rw [← hut] at h2
    rw [hlag, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    linear_combination h1 + θ * h2
  have heq : (fun θ : ℝ => st_uz M hα (z + θ • zt) x) =ᶠ[𝓝 0] fun θ => u x + θ * ut x := by
    filter_upwards [hev] with θ hθ
    obtain ⟨v', hv'⟩ := st_uz_spec M hα (z + θ • zt)
    rw [hv'.unique hα hθ]
    simp
  have hlin : HasDerivAt (fun θ : ℝ => u x + θ * ut x) (ut x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ut x)).const_add (u x)
  exact hlin.congr_of_eventuallyEq heq

omit [DecidableEq X] in
/-- **Instance** of the hypotheses of (7.28): with a single action every solution of (7.25) is
attained at the (only) feedback, and the minimiser is strict. -/
theorem st_unit_strict [Nonempty X] (M : st_Model X Unit) {α : ℝ} (hα : 0 < α) (z : X → ℝ) :
    st_IsHJB M α z (st_uz M hα z) (fun _ => ()) ∧
      ∀ x (w : Unit), w ≠ () →
        st_lag M x () (st_uz M hα z) < st_lag M x w (st_uz M hα z) := by
  obtain ⟨vhat, hv⟩ := st_uz_spec M hα z
  have : vhat = fun _ => () := funext fun _ => rfl
  exact ⟨this ▸ hv, fun _ w hw => absurd rfl hw⟩

/-- BFY, (7.30), p. 63 [level (a)], corrected: `m̄_z`, the occupation law of `v̂(x, Du_z(x))`,
solves `m̄(αI − L_{v̂}) = αm₀`, and "from (7.29) to (7.30) we obtain easily"
`α⟨m₀, ũ⟩ = ⟨m̄_z, z̃⟩`. -/
theorem eq_7_30 [Nonempty X] (M : st_Model X V) {α : ℝ} (hα : 0 < α) (m₀ : X → ℝ)
    (vhat : X → V) (zt : X → ℝ) :
    st_law M α m₀ vhat ᵥ* (α • (1 : Matrix X X ℝ) - st_gen M vhat) = α • m₀ ∧
      α * (m₀ ⬝ᵥ fsm_statValue (st_gen M vhat) α zt) = st_law M α m₀ vhat ⬝ᵥ zt :=
  ⟨fsm_resolventLaw_spec (st_gen_isIntensity M vhat) hα m₀, eq_7_13 _ α m₀ zt⟩

/-- BFY, (7.31), p. 63 [level (a)]: `d/dθ K(z + θz̃)|_{θ=0} = ⟨m̄_z − m_z, z̃⟩`, under the
hypotheses of (7.27) (a continuous maximiser) and (7.28) (a strict minimising feedback). -/
theorem eq_7_31 [Nonempty X] [Finite V] [Nonempty V] (M : st_Model X V) {Φ : (X → ℝ) → ℝ}
    {α : ℝ} (hα : 0 < α) (m₀ : X → ℝ) {mz : (X → ℝ) → X → ℝ}
    (hmax : ∀ z m, Φ m - z ⬝ᵥ m ≤ Φ (mz z) - z ⬝ᵥ mz z) {z : X → ℝ} {vhat : X → V}
    (hu : st_IsHJB M α z (st_uz M hα z) vhat)
    (hstrict : ∀ x w, w ≠ vhat x →
      st_lag M x (vhat x) (st_uz M hα z) < st_lag M x w (st_uz M hα z)) (zt : X → ℝ)
    (hcont : ContinuousAt (fun θ : ℝ => mz (z + θ • zt)) 0) :
    HasDerivAt (fun θ : ℝ => st_K M Φ hα m₀ (z + θ • zt))
      ((st_law M α m₀ vhat - mz z) ⬝ᵥ zt) 0 := by
  have h1 := eq_7_27 hmax z zt hcont
  have h2 : HasDerivAt (fun θ : ℝ => α * (m₀ ⬝ᵥ st_uz M hα (z + θ • zt)))
      (α * (m₀ ⬝ᵥ fsm_statValue (st_gen M vhat) α zt)) 0 := by
    refine HasDerivAt.const_mul α ?_
    simp only [dotProduct]
    exact HasDerivAt.fun_sum fun x _ => (eq_7_28 M hα hu hstrict zt x).const_mul (m₀ x)
  rw [(eq_7_30 M hα m₀ vhat zt).2] at h2
  have h := h1.add h2
  have hd : -(mz z ⬝ᵥ zt) + st_law M α m₀ vhat ⬝ᵥ zt = (st_law M α m₀ vhat - mz z) ⬝ᵥ zt := by
    rw [sub_dotProduct]
    ring
  rw [← hd]
  exact h

/-- BFY, p. 63 [level (a)]: the dual interpretation of (7.1). If `z` minimises `K` (with a
continuous maximiser `m_·` of (7.23), `Φ` differentiable at `m_z`, and a strict minimising
feedback `v̂` of (7.25)), then `m̄_z = m_z =: m`, `z = ∂Φ/∂m(m)` (7.24), the pair `(u_z, m)` solves
the system (7.1) with `H(x, m, q) = H(x, q) + ∂Φ/∂m(m)(x)`, `(v̂, m)` is a stationary MFG
equilibrium of the potential model, and `K(z) = αJ(v̂) = ⟨m, f(·, v̂)⟩ + Φ(m)`. -/
theorem st_dual_isStatMFG [Nonempty X] [Finite V] [Nonempty V] (M : st_Model X V)
    {Φ : (X → ℝ) → ℝ} {Φ' : (X → ℝ) → (X → ℝ) →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ}
    (hm₀ : ∀ x, 0 ≤ m₀ x) {mz : (X → ℝ) → X → ℝ}
    (hmax : ∀ z m, Φ m - z ⬝ᵥ m ≤ Φ (mz z) - z ⬝ᵥ mz z) {z : X → ℝ}
    (hmin : ∀ z', st_K M Φ hα m₀ z ≤ st_K M Φ hα m₀ z') {vhat : X → V}
    (hu : st_IsHJB M α z (st_uz M hα z) vhat)
    (hstrict : ∀ x w, w ≠ vhat x →
      st_lag M x (vhat x) (st_uz M hα z) < st_lag M x w (st_uz M hα z))
    (hcont : ∀ zt, ContinuousAt (fun θ : ℝ => mz (z + θ • zt)) 0)
    (hΦ : HasFDerivAt Φ (Φ' (mz z)) (mz z)) :
    st_law M α m₀ vhat = mz z ∧ (∀ x, st_DΦ Φ' (mz z) x = z x) ∧
      fsm_IsStatMFG (st_toFsm M fun x m => st_DΦ Φ' m x) α m₀ vhat (mz z) ∧
      st_K M Φ hα m₀ z = mz z ⬝ᵥ (fun x => M.f x (vhat x)) + Φ (mz z) := by
  -- the derivative of `K` vanishes in every direction
  have hzero : ∀ zt, (st_law M α m₀ vhat - mz z) ⬝ᵥ zt = 0 := fun zt => by
    have hd := eq_7_31 M hα m₀ hmax hu hstrict zt (hcont zt)
    have hlm : IsLocalMin (fun θ : ℝ => st_K M Φ hα m₀ (z + θ • zt)) 0 :=
      Filter.Eventually.of_forall fun θ => by
        simpa only [zero_smul, add_zero] using hmin (z + θ • zt)
    exact hlm.hasDerivAt_eq_zero hd
  have hm : st_law M α m₀ vhat = mz z := by
    funext x
    have := hzero (Pi.single x 1)
    simp only [dotProduct_single, mul_one, Pi.sub_apply] at this
    linarith
  have hgrad := eq_7_24 (hmax z) hΦ
  -- the HJB equation of the potential model at `m = m_z`
  set F : X → (X → ℝ) → ℝ := fun x m => st_DΦ Φ' m x with hF
  have hhjb : ∀ x, α * st_uz M hα z x =
      fsm_lag (st_toFsm M F) x (mz z) (vhat x) (st_uz M hα z) := fun x => by
    rw [st_lag_toFsm, hu.1 x]
    simp only [hF, hgrad x]
  have hlmin : ∀ x w, fsm_lag (st_toFsm M F) x (mz z) (vhat x) (st_uz M hα z) ≤
      fsm_lag (st_toFsm M F) x (mz z) w (st_uz M hα z) := fun x w => by
    rw [st_lag_toFsm, st_lag_toFsm]
    linarith [hu.2 x w]
  have hfp : mz z ᵥ* (α • (1 : Matrix X X ℝ) - fsm_gen (st_toFsm M F) (mz z) vhat) =
      α • m₀ := by
    rw [st_gen_toFsm, ← hm]
    exact fsm_resolventLaw_spec (st_gen_isIntensity M vhat) hα m₀
  obtain ⟨hmfg, hcost⟩ := eq_7_1 (st_toFsm M F) hα hm₀ hhjb hlmin hfp
  refine ⟨hm, hgrad, hmfg, ?_⟩
  -- strong duality: `K(z) = Φ(m) + ⟨m, f(·, v̂)⟩`
  have hval : st_uz M hα z = fsm_statValue (st_gen M vhat) α
      (fun x => M.f x (vhat x) + z x) := by
    refine (fsm_stat_verification (st_toFsm M fun x _ => z x) hα ((hu.toFsm 0).1)
      ((hu.toFsm 0).2)).1.trans ?_
    rfl
  have hK : α * (m₀ ⬝ᵥ st_uz M hα z) = mz z ⬝ᵥ (fun x => M.f x (vhat x)) + z ⬝ᵥ mz z := by
    rw [hval, eq_7_13, ← st_law, hm, show (fun x => M.f x (vhat x) + z x) =
      (fun x => M.f x (vhat x)) + z from rfl, dotProduct_add, dotProduct_comm z]
  rw [st_K, st_conj_eq (hmax z), hK]
  ring

/-- The quadratic potential `Φ(m) = −|m|²/2` (strictly concave). -/
noncomputable def st_quadΦ (m : X → ℝ) : ℝ := -(m ⬝ᵥ m) / 2

omit [DecidableEq X] in
/-- **Instance** of the maximiser hypothesis of (7.23)–(7.27): for `Φ(m) = −|m|²/2`, `m_z = −z`
attains the supremum, and `z ↦ m_z` is continuous. -/
theorem st_quadΦ_max (z m : X → ℝ) :
    st_quadΦ m - z ⬝ᵥ m ≤ st_quadΦ (-z) - z ⬝ᵥ (-z) := by
  have h : 0 ≤ (m + z) ⬝ᵥ (m + z) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun x _ => mul_self_nonneg _
  simp only [st_quadΦ, dotProduct_add, add_dotProduct, dotProduct_neg, neg_dotProduct,
    dotProduct_comm m z] at h ⊢
  linarith

omit [DecidableEq X] in
/-- **Instance**: the conjugate of the quadratic potential is `Φ*(z) = |z|²/2`, and the
maximiser `θ ↦ m_{z+θz̃} = −(z + θz̃)` is continuous. -/
theorem st_quadΦ_conj (z zt : X → ℝ) :
    st_conj st_quadΦ z = (z ⬝ᵥ z) / 2 ∧
      ContinuousAt (fun θ : ℝ => -(z + θ • zt)) 0 := by
  refine ⟨?_, (continuous_const.add (continuous_id.smul continuous_const)).neg.continuousAt⟩
  rw [st_conj_eq (st_quadΦ_max z)]
  simp only [st_quadΦ, dotProduct_neg, neg_dotProduct, neg_neg]
  ring

end BFY.Stationary

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The approximate `N`-player Nash equilibrium (BFY §7.4, pp. 64–66)

Bensoussan, Frehse and Yam (2013), Section 7.4, (7.32)–(7.40), pp. 64–66, at level (a) in the
finite-state setting with a finite action set. Each player `i` controls an independent chain with
generator `L_{vⁱ}` (local feedbacks, dynamics not depending on the others), and pays
`f(xⁱ, vⁱ) + f₀(xⁱ, μ)`, where `μ = (N − 1)⁻¹ ∑_{j ≠ i} α ∫₀^∞ e^{−αs} δ_{xʲ(s)} ds` is the average
of the others' discounted occupation measures (7.34): a random probability vector that does not
depend on player `i`'s control.

* **(7.32)–(7.34)**: the reduction of player `i`'s cost. If `xⁱ(t)` has law `m₀ e^{tL_v}` and is
  independent of `μ`, then `E f₀(xⁱ(t), μ) = ∑_x P(xⁱ(t) = x) E f₀(x, μ)` (`st_indep_expect`),
  so player `i`'s cost is the single-agent discounted cost with coupling `F(x) = E f₀(x, μ)`
  (`st_nCost`, `eq_7_34`).
* **(7.35)–(7.37)**: if `u_N` solves `αu_N = H(x, u_N) + E f₀(x, μ_N)` (7.36), the copies of
  `v̂_N` form a Nash equilibrium with value `J^{N,i}(v̂_N) = ⟨m₀, u_N⟩` (`eq_7_37`).
* **(7.38)–(7.39)**: `m_N = α ∫₀^∞ e^{−αt} p̂_N(t) dt` solves (7.39) (`eq_7_39`), and it is the
  mean of each player's discounted occupation measure (`st_occupation_mean`, by Fubini).
* **The law of large numbers step (p. 66)**: for the average of `N − 1` pairwise independent
  occupation measures with mean `m_N`, `E|⟨φ, μ_N⟩ − ⟨φ, m_N⟩| ≤ ‖φ‖_∞ / √(N − 1)`
  (`st_lln_rate`, from `BFY.NashApproximation.na_integral_abs_sum_sub_le`); for an aggregate
  coupling `f₀(x, m) = Ψ(x, ⟨K_x, m⟩)` with `Ψ` Lipschitz,
  `|E f₀(x, μ_N) − f₀(x, m_N)| ≤ Lip ‖K_x‖_∞ / √(N − 1)` (`st_coupling_rate`), and
  `E f₀(x, μ_N) → f₀(x, m)` when `m_N → m` (`st_coupling_tendsto`). The book invokes the strong law
  for a family that changes with `N` (a triangular array: the `x̂ʲ` depend on `u_N`); the bound
  here holds for each `N` uniformly in the family, which is what the limit needs.
* **(7.40)** (`eq_7_40`): if `m_N → m` and `E f₀(x, μ_N) → f₀(x, m)`, then `u_N → u` and, along a
  subsequence on which `v̂_N = v̄` (finitely many feedbacks), `(u, m)` solves the stationary system
  (7.40) with feedback `v̄`, a stationary MFG equilibrium. The book's diffusion version (Sobolev
  estimates, weak* compactness) is level (c).
-/

namespace BFY.Stationary

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- BFY, (7.34), p. 64 [level (a)]: the independence step. If the `X`-valued `ξ` (player `i`'s
state) is independent of `μ` (the others' occupation measure), then
`E g(ξ, μ) = ∑_x P(ξ = x) E g(x, μ)`. -/
theorem st_indep_expect [IsProbabilityMeasure P] [MeasurableSpace X]
    [MeasurableSingletonClass X] {E : Type*} [MeasurableSpace E] {ξ : Ω → X} {μ : Ω → E}
    (hξ : Measurable ξ) (hind : IndepFun ξ μ P) (g : X → E → ℝ) (hg : ∀ x, Measurable (g x))
    (hgi : ∀ x, Integrable (fun ω => g x (μ ω)) P) (hμ : Measurable μ) :
    ∫ ω, g (ξ ω) (μ ω) ∂P = ∑ x, P.real (ξ ⁻¹' {x}) * ∫ ω, g x (μ ω) ∂P := by
  classical
  have hpt : ∀ ω, g (ξ ω) (μ ω) =
      ∑ x, (ξ ⁻¹' {x}).indicator (1 : Ω → ℝ) ω * g x (μ ω) := fun ω => by
    rw [Finset.sum_eq_single (ξ ω)]
    · simp [Set.indicator]
    · intro x _ hx
      simp [Set.indicator, Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hpt]
  have hmeas : ∀ x, MeasurableSet (ξ ⁻¹' {x}) := fun x => hξ (measurableSet_singleton x)
  rw [integral_finsetSum _ fun x _ => ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hind' : IndepFun ((ξ ⁻¹' {x}).indicator (1 : Ω → ℝ)) (fun ω => g x (μ ω)) P := by
      have h1 : (ξ ⁻¹' {x}).indicator (1 : Ω → ℝ) =
          (({x} : Set X).indicator (1 : X → ℝ)) ∘ ξ := by
        funext ω
        simp [Set.indicator, Pi.single_apply]
      rw [h1]
      exact hind.comp (measurable_of_finite _) (hg x)
    have := hind'.integral_mul_eq_mul_integral
      ((measurable_one.indicator (hmeas x)).aestronglyMeasurable)
      (((hg x).comp hμ).aestronglyMeasurable)
    simp only [Pi.mul_def] at this
    rw [this, integral_indicator_one (hmeas x)]
  · refine ((hgi x).indicator (hmeas x)).congr (ae_of_all _ fun ω => ?_)
    by_cases h : ξ ω = x <;> simp [Set.indicator, h]

/-- BFY, (7.34), p. 64 [level (a)]: finite-state form: the cost of player `i` using the
feedback `v` when the others' occupation measure is the random vector `μ`:
`⟨m₀, (αI − L_v)⁻¹ (f(·, v) + E f₀(·, μ))⟩`. -/
noncomputable def st_nCost [DecidableEq X] (M : st_Model X V) (f₀ : X → (X → ℝ) → ℝ)
    (P : Measure Ω) (μ : Ω → X → ℝ) (α : ℝ) (m₀ : X → ℝ) (v : X → V) : ℝ :=
  m₀ ⬝ᵥ fsm_statValue (st_gen M v) α (fun x => M.f x (v x) + ∫ ω, f₀ x (μ ω) ∂P)

/-- BFY, (7.32)–(7.34), p. 64 [level (a)]: finite-state form: if player `i`'s state `ξ(t)` has the
law `m₀ e^{tL_v}` of (7.33) and is independent of the others' occupation measure `μ` (the
trajectories (7.32) are independent), then player `i`'s cost (7.34),
`∫₀^∞ e^{−αt} E[f(ξ(t), v(ξ(t))) + f₀(ξ(t), μ)] dt`, is `st_nCost`, the single-agent discounted
cost with coupling `E f₀(x, μ)`. -/
theorem eq_7_34 [DecidableEq X] [Nonempty X] [IsProbabilityMeasure P] [MeasurableSpace X]
    [MeasurableSingletonClass X] (M : st_Model X V) {f₀ : X → (X → ℝ) → ℝ}
    (hf₀ : ∀ x, Measurable (f₀ x)) {B : ℝ} (hB : ∀ x m, |f₀ x m| ≤ B) {α : ℝ} (hα : 0 < α)
    (m₀ : X → ℝ) (v : X → V) {μ : Ω → X → ℝ} (hμ : Measurable μ) {ξ : ℝ → Ω → X}
    (hξ : ∀ t, Measurable (ξ t)) (hind : ∀ t, IndepFun (ξ t) μ P)
    (hlaw : ∀ t, 0 < t → ∀ x, P.real (ξ t ⁻¹' {x}) = (m₀ ᵥ* NormedSpace.exp (t • st_gen M v)) x) :
    st_nCost M f₀ P μ α m₀ v = ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) *
      ∫ ω, (M.f (ξ t ω) (v (ξ t ω)) + f₀ (ξ t ω) (μ ω)) ∂P := by
  rw [st_nCost, eq_7_6 (st_gen_isIntensity M v) hα]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  congr 1
  have hfi : ∀ x, Integrable (fun ω => f₀ x (μ ω)) P := fun x =>
    Integrable.of_bound ((hf₀ x).comp hμ).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB x (μ ω))
  have hgi : ∀ x, Integrable (fun ω => M.f x (v x) + f₀ x (μ ω)) P := fun x =>
    (integrable_const _).add (hfi x)
  rw [st_indep_expect (hξ t) (hind t) (fun x e => M.f x (v x) + f₀ x e)
    (fun x => measurable_const.add (hf₀ x)) hgi hμ]
  simp only [dotProduct, hlaw t ht]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_add (integrable_const _) (hfi x), integral_const]
  simp

variable [DecidableEq X]

/-- **Instance** of the hypotheses of `eq_7_34`: with the jump-free model `st_ceModel`, the
initial law `δ₀`, the probability space `(Fin 2, δ₀)`, the state process `ξ(t) = id` and a
deterministic occupation measure `μ`, the state is measurable, independent of `μ`, and has the
law `m₀ e^{tL_v}` of (7.33). -/
theorem st_eq_7_34_instance (v : Fin 2 → ℝ) (μ₀ : Fin 2 → ℝ) :
    (∀ _t : ℝ, Measurable fun ω : Fin 2 => ω) ∧
      (∀ _t : ℝ, IndepFun (fun ω : Fin 2 => ω) (fun _ => μ₀) (Measure.dirac 0)) ∧
      ∀ t : ℝ, 0 < t → ∀ x, (Measure.dirac (0 : Fin 2)).real ((fun ω => ω) ⁻¹' {x}) =
        (Pi.single 0 1 ᵥ* NormedSpace.exp (t • st_gen st_ceModel v)) x := by
  have hgen : st_gen st_ceModel v = 0 := by
    ext x y
    simp [st_gen, st_ceModel]
  refine ⟨fun _ => measurable_id, fun _ => indepFun_const_right _ _, fun t _ x => ?_⟩
  rw [hgen, smul_zero, NormedSpace.exp_zero, vecMul_one]
  fin_cases x <;> simp [Measure.real]

/-- BFY, (7.35)–(7.37), pp. 64–65 [level (a)]: finite-state form. If `u_N` solves (7.36),
`αu_N = min_v [f(x, v) + Q u_N] + E f₀(x, μ_N)`, with minimising feedback `v̂_N`, where `μ_N` is
the occupation measure of the other players (who use `v̂_N`), then
`J^{N,i}(v̂_N) = ⟨m₀, u_N⟩` (7.37) and no player gains by deviating to any feedback `v`:
the copies of `v̂_N` form a Nash equilibrium (for `m₀ ≥ 0`). -/
theorem eq_7_37 [Nonempty X] (M : st_Model X V) (f₀ : X → (X → ℝ) → ℝ) (μ : Ω → X → ℝ)
    {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ} (hm₀ : ∀ x, 0 ≤ m₀ x) {uN : X → ℝ} {vN : X → V}
    (huN : st_IsHJB M α (fun x => ∫ ω, f₀ x (μ ω) ∂P) uN vN) :
    st_nCost M f₀ P μ α m₀ vN = m₀ ⬝ᵥ uN ∧
      ∀ v, st_nCost M f₀ P μ α m₀ vN ≤ st_nCost M f₀ P μ α m₀ v := by
  obtain ⟨heq, -, hle⟩ := fsm_stat_verification _ hα (huN.toFsm 0).1 (huN.toFsm 0).2
  refine ⟨?_, fun v => hle hm₀ v⟩
  rw [heq]
  rfl

/-- BFY, (7.38)–(7.39), p. 65 [level (a)]: finite-state form: `m_N = α ∫₀^∞ e^{−αt} p̂_N(t) dt`,
with `p̂_N(t) = m₀ e^{tL_{v̂_N}}` the law (7.38) of each `x̂ⁱ(t)`, solves (7.39),
`m_N (αI − L_{v̂_N}) = α m₀`, and is a probability vector. -/
theorem eq_7_39 [Nonempty X] (M : st_Model X V) {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) (vN : X → V) :
    (∀ y, st_law M α m₀ vN y = α * ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) *
      (m₀ ᵥ* NormedSpace.exp (t • st_gen M vN)) y) ∧
      st_law M α m₀ vN ᵥ* (α • (1 : Matrix X X ℝ) - st_gen M vN) = α • m₀ ∧
      IsDistribution (st_law M α m₀ vN) :=
  ⟨fun y => eq_7_8 (st_gen_isIntensity M vN) hα m₀ y, eq_7_15 M hα hm₀ vN⟩

/-- BFY, p. 66 [level (a)]: finite-state form: the mean of a player's discounted occupation
measure `α ∫₀^∞ e^{−αs} δ_{ξ(s)} ds` is the occupation law `m = α ∫₀^∞ e^{−αs} p(s) ds`, when `ξ(s)`
has law `p(s) = m₀ e^{sL}` (Fubini). -/
theorem st_occupation_mean [Nonempty X] [IsProbabilityMeasure P] [MeasurableSpace X]
    [MeasurableSingletonClass X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ} (hα : 0 < α)
    (m₀ : X → ℝ) {ξ : ℝ → Ω → X} (hξ : Measurable (Function.uncurry ξ))
    (hlaw : ∀ t, 0 < t → ∀ x, P.real (ξ t ⁻¹' {x}) = (m₀ ᵥ* NormedSpace.exp (t • L)) x)
    (y : X) :
    ∫ ω, (α * ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) * (({y} : Set X).indicator 1 (ξ t ω)))
      ∂P = fsm_resolventLaw L α m₀ y := by
  rw [eq_7_8 hL hα, integral_const_mul]
  congr 1
  set h : Ω → ℝ → ℝ := fun ω t => Real.exp (-(t * α)) * (({y} : Set X).indicator 1 (ξ t ω))
    with hh
  have hexp : Integrable (fun t : ℝ => Real.exp (-(t * α))) (volume.restrict (Ioi 0)) := by
    have := exp_neg_integrableOn_Ioi 0 hα
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only
    ring_nf
  have hmeas : Measurable (Function.uncurry h) := by
    have h1 : Measurable fun q : Ω × ℝ => ξ q.2 q.1 := hξ.comp measurable_swap
    exact ((Real.continuous_exp.measurable.comp ((measurable_snd.mul_const α).neg)).mul
      ((measurable_of_finite (({y} : Set X).indicator (1 : X → ℝ))).comp h1))
  have hint : Integrable (Function.uncurry h) (P.prod (volume.restrict (Ioi 0))) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hexp).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry, hh, one_mul, norm_mul, Real.norm_eq_abs, Real.abs_exp]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    by_cases hq : ξ q.2 q.1 = y <;> simp [Set.indicator, hq]
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [hh]
  rw [integral_const_mul, ← hlaw t ht y]
  congr 1
  have : (fun ω => ({y} : Set X).indicator (1 : X → ℝ) (ξ t ω)) =
      (ξ t ⁻¹' {y}).indicator 1 := by
    funext ω
    simp [Set.indicator]
  rw [this, integral_indicator_one]
  exact (hξ.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton y)

omit [DecidableEq X] in
/-- BFY, p. 66 [level (a)]: the law of large numbers step, with rate, finite-state form. For
`n ≥ 1` pairwise independent random occupation measures `Oⱼ` (probability vectors) with common
mean `m_N`, the average `μ_N = n⁻¹ ∑ⱼ Oⱼ` satisfies `E|⟨μ_N, φ⟩ − ⟨m_N, φ⟩| ≤ B / √n` whenever
`|φ| ≤ B`. The bound holds for each family, so it applies to the `N`-dependent families of §7.4. -/
theorem st_lln_rate [Nonempty X] [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) (O : ℕ → Ω → X → ℝ)
    (hO : ∀ j, Measurable (O j)) (hsimp : ∀ j ω, O j ω ∈ fsm_simplex)
    (hind : Pairwise fun j k => IndepFun (O j) (O k) P) {mN : X → ℝ}
    (hmean : ∀ j y, ∫ ω, O j ω y ∂P = mN y) (φ : X → ℝ) {B : ℝ} (hB : ∀ y, |φ y| ≤ B) :
    ∫ ω, |((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, O j ω) ⬝ᵥ φ - mN ⬝ᵥ φ| ∂P ≤ B / √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary X))
  set Y : ℕ → Ω → ℝ := fun j ω => O j ω ⬝ᵥ φ with hY
  have hYm : ∀ j, Measurable (Y j) := fun j => by
    simp only [hY, dotProduct]
    exact Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp (hO j)).mul_const _
  have hYb : ∀ j ω, |Y j ω| ≤ B := fun j ω => by
    have hd := hsimp j ω
    simp only [hY, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ y, |O j ω y * φ y| ≤ ∑ y, O j ω y * B := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hd.nonneg y)]
          exact mul_le_mul_of_nonneg_left (hB y) (hd.nonneg y)
      _ = B := by rw [← Finset.sum_mul, hd.sum_eq_one, one_mul]
  have hYi : ∀ j, ∫ ω, Y j ω ∂P = mN ⬝ᵥ φ := fun j => by
    simp only [hY, dotProduct]
    rw [integral_finsetSum _ fun y _ => ?_]
    · exact Finset.sum_congr rfl fun y _ => by rw [integral_mul_const, hmean j y]
    · refine Integrable.of_bound (((measurable_pi_apply y).comp (hO j)).mul_const _
        ).aestronglyMeasurable (|φ y|) (ae_of_all _ fun ω => ?_)
      have hd := hsimp j ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd.nonneg y)]
      exact mul_le_of_le_one_left (abs_nonneg _) (fsm_le_one_of_mem_simplex hd y)
  have hYind : Set.Pairwise ↑(Finset.range n) fun j k => IndepFun (Y j) (Y k) P :=
    fun j _ k _ hjk => by
      have hc : Measurable fun m : X → ℝ => m ⬝ᵥ φ := by
        simp only [dotProduct]
        exact Finset.measurable_sum _ fun y _ => (measurable_pi_apply y).mul_const _
      exact (hind hjk).comp hc hc
  have hrate := BFY.NashApproximation.na_integral_abs_sum_sub_le Y (Finset.range n)
    (fun j _ => hYm j) B hB0 (fun j _ ω => hYb j ω) hYind
  simp only [hYi, Finset.card_range] at hrate
  have hpt : ∀ ω, |((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, O j ω) ⬝ᵥ φ - mN ⬝ᵥ φ| =
      (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, (Y j ω - mN ⬝ᵥ φ)| := fun ω => by
    rw [smul_dotProduct, sum_dotProduct, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, smul_eq_mul, ← abs_of_pos (inv_pos.2 hn0), ← abs_mul,
      abs_of_pos (inv_pos.2 hn0), mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
  simp only [hpt]
  rw [integral_const_mul]
  calc (n : ℝ)⁻¹ * ∫ ω, |∑ j ∈ Finset.range n, (Y j ω - mN ⬝ᵥ φ)| ∂P
      ≤ (n : ℝ)⁻¹ * (B * √(n : ℝ)) := mul_le_mul_of_nonneg_left hrate (inv_nonneg.2 hn0.le)
    _ = B / √(n : ℝ) := by
      have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hn0
      field_simp
      rw [Real.sq_sqrt hn0.le]
      ring

omit [DecidableEq X] in
/-- BFY, p. 66 [level (a)]: the coupling converges at rate `1/√(N − 1)` for an aggregate
interaction `f₀(x, m) = Ψ(⟨m, K⟩)` with `Ψ` Lipschitz and `|K| ≤ B`:
`|E f₀(x, μ_N) − f₀(x, m_N)| ≤ Lip · B / √n`, `μ_N` the average of `n` pairwise independent
occupation measures with mean `m_N`. -/
theorem st_coupling_rate [Nonempty X] [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (O : ℕ → Ω → X → ℝ)
    (hO : ∀ j, Measurable (O j)) (hsimp : ∀ j ω, O j ω ∈ fsm_simplex)
    (hind : Pairwise fun j k => IndepFun (O j) (O k) P) {mN : X → ℝ}
    (hmean : ∀ j y, ∫ ω, O j ω y ∂P = mN y) (K : X → ℝ) {B : ℝ} (hB : ∀ y, |K y| ≤ B)
    (Ψ : ℝ → ℝ) {Lip : ℝ} (hLip : 0 ≤ Lip) (hΨ : ∀ a b, |Ψ a - Ψ b| ≤ Lip * |a - b|) :
    |∫ ω, Ψ (((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, O j ω) ⬝ᵥ K) ∂P - Ψ (mN ⬝ᵥ K)| ≤
      Lip * (B / √(n : ℝ)) := by
  have hc : Continuous fun m : X → ℝ => m ⬝ᵥ K := continuous_id.dotProduct continuous_const
  have hΨc : Continuous Ψ := by
    refine Metric.continuous_iff.2 fun a ε hε => ⟨ε / (Lip + 1), by positivity, fun b hb => ?_⟩
    rw [Real.dist_eq] at hb ⊢
    calc |Ψ b - Ψ a| ≤ Lip * |b - a| := hΨ b a
      _ ≤ (Lip + 1) * |b - a| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (Lip + 1) * (ε / (Lip + 1)) := mul_lt_mul_of_pos_left hb (by linarith)
      _ = ε := by field_simp
  set A : Ω → X → ℝ := fun ω => (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, O j ω with hA
  have hAm : Measurable A := by
    simp only [hA]
    exact Measurable.const_smul (Finset.measurable_sum (Finset.range n) fun j _ => hO j)
      ((n : ℝ)⁻¹)
  have hAs : ∀ ω, A ω ∈ fsm_simplex := fun ω => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun y => ?_, ?_⟩
    · simp only [hA, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hn0.le)
        (Finset.sum_nonneg fun j _ => (hsimp j ω).nonneg y)
    · simp only [hA, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [(hsimp _ ω).sum_eq_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      exact inv_mul_cancel₀ hn0.ne'
  have hint : Integrable (fun ω => Ψ (A ω ⬝ᵥ K)) P := by
    refine Integrable.of_bound ((hΨc.comp hc).measurable.comp hAm).aestronglyMeasurable
      (|Ψ 0| + Lip * B) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hbd : |A ω ⬝ᵥ K| ≤ B := by
      have hd := hAs ω
      simp only [dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ y, |A ω y * K y| ≤ ∑ y, A ω y * B := Finset.sum_le_sum fun y _ => by
            rw [abs_mul, abs_of_nonneg (hd.nonneg y)]
            exact mul_le_mul_of_nonneg_left (hB y) (hd.nonneg y)
        _ = B := by rw [← Finset.sum_mul, hd.sum_eq_one, one_mul]
    have := hΨ (A ω ⬝ᵥ K) 0
    rw [sub_zero] at this
    calc |Ψ (A ω ⬝ᵥ K)| ≤ |Ψ (A ω ⬝ᵥ K) - Ψ 0| + |Ψ 0| := by
          have := abs_sub_abs_le_abs_sub (Ψ (A ω ⬝ᵥ K)) (Ψ 0)
          linarith
      _ ≤ |Ψ 0| + Lip * B := by nlinarith
  have hlln := st_lln_rate hn O hO hsimp hind hmean K hB
  have hc0 : ∫ _ω, Ψ (mN ⬝ᵥ K) ∂P = Ψ (mN ⬝ᵥ K) := by simp
  rw [← hc0, ← integral_sub hint (integrable_const _)]
  calc |∫ ω, (Ψ (A ω ⬝ᵥ K) - Ψ (mN ⬝ᵥ K)) ∂P|
      ≤ ∫ ω, |Ψ (A ω ⬝ᵥ K) - Ψ (mN ⬝ᵥ K)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, Lip * |A ω ⬝ᵥ K - mN ⬝ᵥ K| ∂P := by
        refine integral_mono (hint.sub (integrable_const _)).abs ?_ fun ω => hΨ _ _
        refine Integrable.const_mul ?_ Lip
        refine Integrable.of_bound ((hc.measurable.comp hAm).sub_const _).abs.aestronglyMeasurable
          (2 * B + 2 * |mN ⬝ᵥ K|) (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_abs]
        have hd := hAs ω
        have hbd : |A ω ⬝ᵥ K| ≤ B := by
          simp only [dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ y, |A ω y * K y| ≤ ∑ y, A ω y * B := Finset.sum_le_sum fun y _ => by
                rw [abs_mul, abs_of_nonneg (hd.nonneg y)]
                exact mul_le_mul_of_nonneg_left (hB y) (hd.nonneg y)
            _ = B := by rw [← Finset.sum_mul, hd.sum_eq_one, one_mul]
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary X))
        calc |A ω ⬝ᵥ K - mN ⬝ᵥ K| ≤ |A ω ⬝ᵥ K| + |mN ⬝ᵥ K| := abs_sub _ _
          _ ≤ 2 * B + 2 * |mN ⬝ᵥ K| := by linarith [abs_nonneg (mN ⬝ᵥ K)]
    _ = Lip * ∫ ω, |A ω ⬝ᵥ K - mN ⬝ᵥ K| ∂P := integral_const_mul _ _
    _ ≤ Lip * (B / √(n : ℝ)) := mul_le_mul_of_nonneg_left hlln hLip

omit [Fintype X] [DecidableEq X] in
/-- BFY, p. 66 [level (a)]: "if `f₀(x, m)` is continuous in `m` … we will get
`E f₀(x, μ_N) → f₀(x, m)`": if `|E f₀(x, μ_N) − f₀(x, m_N)| → 0` (e.g. by `st_coupling_rate`),
`m_N → m` and `f₀(x, ·)` is continuous at `m`, then `E f₀(x, μ_N) → f₀(x, m)`. -/
theorem st_coupling_tendsto {F : ℕ → ℝ} {f₀ : (X → ℝ) → ℝ} {mN : ℕ → X → ℝ} {m : X → ℝ}
    (hgap : Tendsto (fun N => |F N - f₀ (mN N)|) atTop (𝓝 0))
    (hm : Tendsto mN atTop (𝓝 m)) (hf₀ : ContinuousAt f₀ m) :
    Tendsto F atTop (𝓝 (f₀ m)) := by
  have h1 : Tendsto (fun N => f₀ (mN N)) atTop (𝓝 (f₀ m)) := hf₀.tendsto.comp hm
  have h2 : Tendsto (fun N => F N - f₀ (mN N)) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 hgap
  simpa using h2.add h1

/-- BFY, (7.40), p. 66 [level (a)]: finite-state form of the limit `N → ∞`. Let `u_N` solve (7.36)
with coupling `F_N(x) = E f₀(x, μ_N)` and minimising feedback `v̂_N`, and `m_N` be the occupation
law of `v̂_N` (7.39). If `m_N → m` and `F_N(x) → f₀(x, m)` for every `x`, then `u_N → u` for a
solution `u` of `αu = H(x, u) + f₀(x, m)`, and there is a feedback `v̄` (equal to `v̂_N` for
infinitely many `N`) such that `(u, m)` solves the stationary system (7.40),
`m = p_{v̄,α}`, and `(v̄, m)` is a stationary MFG equilibrium. -/
theorem eq_7_40 [Nonempty X] [Finite V] [Nonempty V] (M : st_Model X V)
    (f₀ : X → (X → ℝ) → ℝ) {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ} (hm₀ : IsDistribution m₀)
    {F : ℕ → X → ℝ} {uN : ℕ → X → ℝ} {vN : ℕ → X → V}
    (huN : ∀ N, st_IsHJB M α (F N) (uN N) (vN N)) {m : X → ℝ}
    (hm : Tendsto (fun N => st_law M α m₀ (vN N)) atTop (𝓝 m))
    (hF : ∀ x, Tendsto (fun N => F N x) atTop (𝓝 (f₀ x m))) :
    ∃ (u : X → ℝ) (vbar : X → V), Tendsto uN atTop (𝓝 u) ∧
      st_IsHJB M α (fun x => f₀ x m) u vbar ∧ m = st_law M α m₀ vbar ∧
      (∃ᶠ N in atTop, vN N = vbar) ∧ fsm_IsStatMFG (st_toFsm M f₀) α m₀ vbar m := by
  obtain ⟨u, vstar, hu⟩ := st_hjb_exists M hα fun x => f₀ x m
  -- `u_N → u` by stability
  have huconv : Tendsto uN atTop (𝓝 u) := by
    refine tendsto_pi_nhds.2 fun x => ?_
    have hbd : ∀ N, |uN N x - u x| ≤ (∑ y, |F N y - f₀ y m|) / α := fun N => by
      have h1 := (huN N).toFsm m
      have h2 := hu.toFsm m
      refine st_hjb_stability M hα (F₁ := fun x _ => F N x) (F₂ := fun x _ => f₀ x m)
        h1.1 h1.2 h2.1 h2.2 (fun y => ?_) x
      exact Finset.single_le_sum (f := fun y => |F N y - f₀ y m|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ y)
    have hlim : Tendsto (fun N => (∑ y, |F N y - f₀ y m|) / α) atTop (𝓝 0) := by
      have : Tendsto (fun N => (∑ y, |F N y - f₀ y m|) / α) atTop
          (𝓝 ((∑ y : X, |f₀ y m - f₀ y m|) / α)) :=
        (tendsto_finsetSum _ fun y _ => ((hF y).sub_const _).abs).div_const α
      simpa using this
    have := squeeze_zero_norm (fun N => by rw [Real.norm_eq_abs]; exact hbd N) hlim
    simpa using this.add_const (u x)
  -- a feedback used infinitely often
  obtain ⟨vbar, hinf⟩ := Finite.exists_infinite_fiber vN
  have hfreq : ∃ᶠ N in atTop, vN N = vbar := by
    rw [Nat.frequently_atTop_iff_infinite]
    exact Set.infinite_coe_iff.1 hinf
  obtain ⟨φ, hφ, hφv⟩ := extraction_of_frequently_atTop hfreq
  have hφt := hφ.tendsto_atTop
  have hmbar : m = st_law M α m₀ vbar := by
    have h := hm.comp hφt
    have hc : (fun N => st_law M α m₀ (vN N)) ∘ φ = fun _ => st_law M α m₀ vbar := by
      funext n
      simp [hφv n]
    rw [hc] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hlagc : ∀ x w, Continuous fun q : X → ℝ => st_lag M x w q := fun x w =>
    continuous_const.add (continuous_finsetSum _ fun y _ => continuous_const.mul
      (continuous_apply y))
  have hus : Tendsto (fun n => uN (φ n)) atTop (𝓝 u) := huconv.comp hφt
  have hHJB : st_IsHJB M α (fun x => f₀ x m) u vbar := by
    refine ⟨fun x => ?_, fun x w => ?_⟩
    · have hl : Tendsto (fun n => α * uN (φ n) x) atTop (𝓝 (α * u x)) :=
        ((continuous_apply x).tendsto u |>.comp hus).const_mul α
      have hr : Tendsto (fun n => st_lag M x (vbar x) (uN (φ n)) + F (φ n) x) atTop
          (𝓝 (st_lag M x (vbar x) u + f₀ x m)) :=
        ((hlagc x (vbar x)).tendsto u |>.comp hus).add ((hF x).comp hφt)
      refine tendsto_nhds_unique hl (hr.congr fun n => ?_)
      have := (huN (φ n)).1 x
      rw [hφv n] at this
      exact this.symm
    · refine le_of_tendsto_of_tendsto' ((hlagc x (vbar x)).tendsto u |>.comp hus)
        ((hlagc x w).tendsto u |>.comp hus) fun n => ?_
      have := (huN (φ n)).2 x w
      rw [hφv n] at this
      exact this
  have hfp : m ᵥ* (α • (1 : Matrix X X ℝ) - fsm_gen (st_toFsm M f₀) m vbar) = α • m₀ := by
    rw [st_gen_toFsm, hmbar]
    exact (eq_7_15 M hα hm₀ vbar).1
  have hjb' : ∀ x, α * u x = fsm_lag (st_toFsm M f₀) x m (vbar x) u := fun x => by
    rw [st_lag_toFsm, hHJB.1 x]
  have hmin' : ∀ x w, fsm_lag (st_toFsm M f₀) x m (vbar x) u ≤
      fsm_lag (st_toFsm M f₀) x m w u := fun x w => by
    rw [st_lag_toFsm, st_lag_toFsm]
    linarith [hHJB.2 x w]
  exact ⟨u, vbar, huconv, hHJB, hmbar, hfreq,
    (eq_7_1 (st_toFsm M f₀) hα (fun x => hm₀.nonneg x) hjb' hmin' hfp).1⟩

end BFY.Stationary

set_option linter.style.longLine false
#print axioms BFY.Stationary.st_Model
#print axioms BFY.Stationary.st_Model.mk
#print axioms BFY.Stationary.st_Model.Q
#print axioms BFY.Stationary.st_Model.f
#print axioms BFY.Stationary.st_Model.rate_nonneg
#print axioms BFY.Stationary.st_Model.rate_sum
#print axioms BFY.Stationary.st_toFsm
#print axioms BFY.Stationary.st_gen
#print axioms BFY.Stationary.st_gen_isIntensity
#print axioms BFY.Stationary.st_gen_toFsm
#print axioms BFY.Stationary.st_lag
#print axioms BFY.Stationary.st_ham
#print axioms BFY.Stationary.st_lag_toFsm
#print axioms BFY.Stationary.eq_7_21
#print axioms BFY.Stationary.st_exp_entry_le_one
#print axioms BFY.Stationary.st_abs_law_le
#print axioms BFY.Stationary.st_integrableOn_law
#print axioms BFY.Stationary.eq_7_6
#print axioms BFY.Stationary.st_occupation_solves
#print axioms BFY.Stationary.st_resolventLaw_pos
#print axioms BFY.Stationary.st_statValue_const
#print axioms BFY.Stationary.st_abs_statValue_le
#print axioms BFY.Stationary.st_hjb_unique
#print axioms BFY.Stationary.st_hjb_stability
#print axioms BFY.Stationary.st_resolventLaw_vecMul
#print axioms BFY.Stationary.st_resolventLaw_tendsto
#print axioms BFY.Stationary.st_ergodic_cost
#print axioms BFY.Stationary.st_unique_invariant_of_irreducible
#print axioms BFY.Stationary.st_resolventLaw_tendsto_of_irreducible
#print axioms BFY.Stationary.st_twoStateGen
#print axioms BFY.Stationary.st_twoStateGen_isIntensity
#print axioms BFY.Stationary.st_twoState_tendsto
#print axioms BFY.Stationary.st_law
#print axioms BFY.Stationary.st_DΦ
#print axioms BFY.Stationary.st_potJ
#print axioms BFY.Stationary.st_adj
#print axioms BFY.Stationary.eq_7_15
#print axioms BFY.Stationary.eq_7_18
#print axioms BFY.Stationary.st_fderiv_eq_sum
#print axioms BFY.Stationary.st_law_sub
#print axioms BFY.Stationary.st_le_of_convex_deriv_zero
#print axioms BFY.Stationary.eq_7_17
#print axioms BFY.Stationary.eq_7_19
#print axioms BFY.Stationary.st_potential_isStatMFG
#print axioms BFY.Stationary.st_ceModel
#print axioms BFY.Stationary.st_eq_7_19_counterexample
#print axioms BFY.Stationary.st_conj
#print axioms BFY.Stationary.st_conj_eq
#print axioms BFY.Stationary.eq_7_24
#print axioms BFY.Stationary.st_IsHJB
#print axioms BFY.Stationary.st_IsHJB.toFsm
#print axioms BFY.Stationary.st_hjb_exists
#print axioms BFY.Stationary.st_IsHJB.unique
#print axioms BFY.Stationary.st_uz
#print axioms BFY.Stationary.st_uz_spec
#print axioms BFY.Stationary.st_K
#print axioms BFY.Stationary.eq_7_27
#print axioms BFY.Stationary.eq_7_29
#print axioms BFY.Stationary.eq_7_28
#print axioms BFY.Stationary.st_unit_strict
#print axioms BFY.Stationary.eq_7_30
#print axioms BFY.Stationary.eq_7_31
#print axioms BFY.Stationary.st_dual_isStatMFG
#print axioms BFY.Stationary.st_quadΦ
#print axioms BFY.Stationary.st_quadΦ_max
#print axioms BFY.Stationary.st_quadΦ_conj
#print axioms BFY.Stationary.st_indep_expect
#print axioms BFY.Stationary.st_nCost
#print axioms BFY.Stationary.eq_7_34
#print axioms BFY.Stationary.st_eq_7_34_instance
#print axioms BFY.Stationary.eq_7_37
#print axioms BFY.Stationary.eq_7_39
#print axioms BFY.Stationary.st_occupation_mean
#print axioms BFY.Stationary.st_lln_rate
#print axioms BFY.Stationary.st_coupling_rate
#print axioms BFY.Stationary.st_coupling_tendsto
#print axioms BFY.Stationary.eq_7_40
