/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYStationary.Setup
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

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
