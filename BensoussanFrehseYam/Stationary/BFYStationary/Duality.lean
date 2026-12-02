/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYStationary.Potential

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
