/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Stationary
import Mathlib.MeasureTheory.Integral.ExpDecay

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
