/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYRiccatiODE.Scalar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Time inconsistency: precommitment versus equilibrium in a mean–variance problem

Bensoussan, Frehse and Yam (2013), Section 4.4, pp. 23–29, at level (a) in a scalar
linear–quadratic instance of (4.23)–(4.24):
`dx = v dt + σ dw`, `J = E[∫₀ᵀ v²/2 dt + (γ/2)x(T)² − x(T)] − (γ/2)(Ex(T))²`, i.e.
`g(x, v) = v`, `f(x, v) = v²/2`, `h(x) = (γ/2)x² − x`, `F = 0`, `Φ(η) = −(γ/2)η²`: the cost is
`E∫ v²/2 + (γ/2) Var x(T) − E x(T)`, with `γ > 0` and `a = σ²/2`. Then
`H(x, q) = inf_v (v²/2 + qv) = −q²/2` at `v̂(q) = −q` (`mv_ham`).

* **The mean map `Ψ` is affine in the LQ case** (`eq_4_26_affine`): for an affine feedback drift
  `G(x, t) = α(t)x + β(t)`, `Ψ(x, t; s) = φ(t)x + ψ(t)` with `φ' = −αφ`, `ψ' = −βφ` solves the
  backward equation (4.26)/(4.31) `−Ψ_t − aΨ_xx − Ψ_x G = 0` (`Ψ_xx = 0`, whatever `a`).
* **The precommitment system (4.26)–(4.27)** in closed form (`eq_4_26_mv`, `eq_4_27_mv`): with
  `w(t) = 1/γ + T − t` and `k = x₀ + T + 1/γ`,
  `u(x, t) = (x − k)²/(2w(t)) + a log(γw(t)) − (x₀ + T) − 1/(2γ) − γ(x₀ + T)²`,
  `Ψ(x, t; s) = k − (k − x) w(s)/w(t)`, the feedback `v̂(x, t) = −u_x = (k − x)/w(t)`, and the mean
  `Ψ(x₀, 0; s) = x₀ + s`. The curvature `u_xx = 1/w` is the scalar Riccati solution
  `p' = p²`, `p(T) = γ`, unique by `BFY.RiccatiODE.ric_unique` and `ric_scalar_rational`
  (`mv_riccati_unique`).
* **The equilibrium system (4.33)–(4.34)** in closed form (`eq_4_33_mv`, `eq_4_34_mv`):
  `V(x, t) = −x + (aγ − 1/2)(T − t)`, `Ψ(x, t; s) = x + s − t`, feedback `v̂ = −V_x = 1`;
  (4.33) holds with the signs as printed: `−V_t − aV_xx = H(x, V_x) + F(x)
  − a(∫_t^T F''Ψₓ² ds + Φ''(Ψ)Ψₓ²) = −1/2 + aγ`.
* **Remark 5 and p. 25** (`mv_remark5`): the precommitment feedback depends on `x₀` (two initial
  conditions give different feedbacks at every `(x, t)`), the equilibrium feedback does not; the
  two agree along the precommitment mean path `x = x₀ + t`.

Departures: an instance, not the general claim; the systems are verified as PDEs (derivatives
as `HasDerivAt`), and the optimality of the precommitment feedback and the spike optimality of
the equilibrium feedback are not proved here (they are the content of (4.12) and of the
derivation of (4.33), formalised at level (b) in `JensenGap`).
-/

namespace BFY.MeanFieldTypeControl

open Set

/-- BFY, p. 24 [level (a)] (mean–variance instance): `v̂ = −q` minimises
`L(x, v, q) = v²/2 + qv`, and `H(x, q) = inf_v (v²/2 + qv) = −q²/2`. -/
theorem mv_ham (q : ℝ) :
    (∀ v : ℝ, (-q) ^ 2 / 2 + q * (-q) ≤ v ^ 2 / 2 + q * v) ∧
      ⨅ v : ℝ, (v ^ 2 / 2 + q * v) = -q ^ 2 / 2 := by
  have hmin : ∀ v : ℝ, (-q) ^ 2 / 2 + q * (-q) ≤ v ^ 2 / 2 + q * v := fun v => by
    nlinarith [sq_nonneg (v + q)]
  refine ⟨hmin, ?_⟩
  have hinf : ⨅ v : ℝ, (v ^ 2 / 2 + q * v) = (-q) ^ 2 / 2 + q * (-q) :=
    IsLeast.csInf_eq ⟨⟨-q, rfl⟩, fun _ ⟨v, hv⟩ => hv ▸ hmin v⟩
  rw [hinf]
  ring

/-- BFY, (4.26) and (4.31), pp. 24, 26 [level (a)]: **`Ψ` is affine in the LQ case**. If the
feedback drift is affine, `G(x, t) = α(t)x + β(t)`, and `φ' = −αφ`, `ψ' = −βφ`, then
`Ψ(x, t) = φ(t)x + ψ(t)` has `Ψ_x = φ`, `Ψ_xx = 0` and solves `−Ψ_t − aΨ_xx − Ψ_x G = 0` for every
diffusion coefficient `a`. -/
theorem eq_4_26_affine {α β φ ψ φ' ψ' : ℝ → ℝ} (a : ℝ) {t : ℝ} (hφ : HasDerivAt φ (φ' t) t)
    (hψ : HasDerivAt ψ (ψ' t) t) (hφ' : φ' t = -α t * φ t) (hψ' : ψ' t = -β t * φ t) (x : ℝ) :
    HasDerivAt (fun r => φ r * x + ψ r) (φ' t * x + ψ' t) t ∧
      HasDerivAt (fun y => φ t * y + ψ t) (φ t) x ∧
      HasDerivAt (fun _ : ℝ => φ t) 0 x ∧
      -(φ' t * x + ψ' t) - a * 0 - φ t * (α t * x + β t) = 0 := by
  refine ⟨(hφ.mul_const x).add hψ, ?_, hasDerivAt_const x _, ?_⟩
  · simpa using ((hasDerivAt_id x).const_mul (φ t)).add_const (ψ t)
  · rw [hφ', hψ']
    ring

/-- The horizon weight `w(t) = 1/γ + T − t` of the mean–variance instance. -/
noncomputable def mv_w (γ T t : ℝ) : ℝ := γ⁻¹ + T - t

/-- The precommitment target `k = x₀ + T + 1/γ`. -/
noncomputable def mv_k (γ T x₀ : ℝ) : ℝ := x₀ + T + γ⁻¹

/-- BFY, (4.27), p. 25 [level (a)] (instance): the precommitment value function
`u(x, t) = (x − k)²/(2w(t)) + a log(γw(t)) − (x₀ + T) − 1/(2γ) − γ(x₀ + T)²`. -/
noncomputable def mv_u (γ a T x₀ t x : ℝ) : ℝ :=
  (x - mv_k γ T x₀) ^ 2 / (2 * mv_w γ T t) + a * Real.log (γ * mv_w γ T t) - (x₀ + T)
    - 1 / (2 * γ) - γ * (x₀ + T) ^ 2

/-- BFY, p. 25 [level (a)] (instance): the precommitment feedback
`v̂(x, t) = −u_x(x, t) = (k − x)/w(t)`. -/
noncomputable def mv_vpc (γ T x₀ t x : ℝ) : ℝ := (mv_k γ T x₀ - x) / mv_w γ T t

/-- BFY, (4.26), p. 24 [level (a)] (instance): the precommitment mean map
`Ψ(x, t; s) = k − (k − x) w(s)/w(t)`. -/
noncomputable def mv_psi (γ T x₀ s t x : ℝ) : ℝ :=
  mv_k γ T x₀ - (mv_k γ T x₀ - x) * mv_w γ T s / mv_w γ T t

/-- The horizon weight is positive up to the horizon: `w(t) ≥ 1/γ > 0` for `t ≤ T`. -/
theorem mv_w_pos {γ T t : ℝ} (hγ : 0 < γ) (ht : t ≤ T) : 0 < mv_w γ T t := by
  unfold mv_w
  have := inv_pos.2 hγ
  linarith

/-- `dw/dt = −1`. -/
theorem mv_w_deriv (γ T t : ℝ) : HasDerivAt (mv_w γ T) (-1) t := by
  unfold mv_w
  simpa using (hasDerivAt_id t).const_sub (γ⁻¹ + T)

/-- BFY, (4.26), pp. 24–25 [level (a)] (instance): **the precommitment mean map**. For
`t, s ≤ T`, `Ψ(x, t; s) = k − (k − x)w(s)/w(t)` solves `−Ψ_t − aΨ_xx − Ψ_x G = 0` with the
precommitment drift `G(x, t) = v̂(x, t) = (k − x)/w(t)` (here `Ψ_t = −(k − x)w(s)/w(t)²`,
`Ψ_x = w(s)/w(t)`, `Ψ_xx = 0`), `Ψ(x, s; s) = x`, and `∫ξ m(ξ, s) dξ = Ψ(x₀, 0; s) = x₀ + s`. -/
theorem eq_4_26_mv {γ : ℝ} (hγ : 0 < γ) (a : ℝ) {T t s : ℝ} (hT : 0 ≤ T) (ht : t ≤ T)
    (hs : s ≤ T) (x₀ x : ℝ) :
    HasDerivAt (fun r => mv_psi γ T x₀ s r x)
      (-(mv_k γ T x₀ - x) * mv_w γ T s / mv_w γ T t ^ 2) t ∧
    HasDerivAt (mv_psi γ T x₀ s t) (mv_w γ T s / mv_w γ T t) x ∧
    HasDerivAt (fun _ : ℝ => mv_w γ T s / mv_w γ T t) 0 x ∧
    (-(-(mv_k γ T x₀ - x) * mv_w γ T s / mv_w γ T t ^ 2) - a * 0
      - mv_w γ T s / mv_w γ T t * mv_vpc γ T x₀ t x = 0) ∧
    mv_psi γ T x₀ s s x = x ∧ mv_psi γ T x₀ s 0 x₀ = x₀ + s := by
  have hw := mv_w_pos hγ ht
  refine ⟨?_, ?_, hasDerivAt_const x _, ?_, ?_, ?_⟩
  · have h := ((mv_w_deriv γ T t).inv hw.ne').const_mul ((mv_k γ T x₀ - x) * mv_w γ T s)
    have h2 := h.const_sub (mv_k γ T x₀)
    refine (h2.congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun r => by simp only [mv_psi, div_eq_mul_inv, Pi.inv_apply]
  · have h := (((hasDerivAt_id x).const_sub (mv_k γ T x₀)).mul_const
      (mv_w γ T s / mv_w γ T t)).const_sub (mv_k γ T x₀)
    refine (h.congr_deriv (by simp)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y => by simp only [mv_psi, id]; ring
  · simp only [mv_vpc]
    field_simp
    ring
  · have hws := mv_w_pos hγ hs
    simp only [mv_psi]
    field_simp
    ring
  · have hw0 := mv_w_pos (t := 0) hγ hT
    have hws := mv_w_pos hγ hs
    have e : (mv_k γ T x₀ - x₀) * mv_w γ T s / mv_w γ T 0 = mv_w γ T s := by
      have : mv_k γ T x₀ - x₀ = mv_w γ T 0 := by simp only [mv_k, mv_w]; ring
      rw [this]
      field_simp
    rw [mv_psi, e]
    simp only [mv_k, mv_w]
    ring

/-- BFY, (4.27), p. 25 [level (a)] (instance): **the precommitment HJB equation**. For `t ≤ T`,
`u = mv_u` has `u_t = (x − k)²/(2w²) − a/w`, `u_x = (x − k)/w`, `u_xx = 1/w`, and solves
`−u_t − au_xx = H(x, u_x) + F(Ψ(x₀, 0; t)) + F'(Ψ(x₀, 0; t))x` (`F = 0`) with the terminal
condition `u(x, T) = h(x) + Φ(Ψ(x₀, 0; T)) + Φ'(Ψ(x₀, 0; T))x`, `Φ(η) = −(γ/2)η²`; the
feedback is `v̂ = −u_x = (k − x)/w` (`mv_vpc`). -/
theorem eq_4_27_mv {γ : ℝ} (hγ : 0 < γ) (a : ℝ) {T t : ℝ} (hT : 0 ≤ T) (ht : t ≤ T)
    (x₀ x : ℝ) :
    HasDerivAt (fun r => mv_u γ a T x₀ r x)
      ((x - mv_k γ T x₀) ^ 2 / (2 * mv_w γ T t ^ 2) - a / mv_w γ T t) t ∧
    HasDerivAt (mv_u γ a T x₀ t) ((x - mv_k γ T x₀) / mv_w γ T t) x ∧
    HasDerivAt (fun y => (y - mv_k γ T x₀) / mv_w γ T t) (1 / mv_w γ T t) x ∧
    -((x - mv_k γ T x₀) ^ 2 / (2 * mv_w γ T t ^ 2) - a / mv_w γ T t) - a * (1 / mv_w γ T t) =
      (⨅ v : ℝ, (v ^ 2 / 2 + (x - mv_k γ T x₀) / mv_w γ T t * v)) + 0 + 0 * x ∧
    mv_u γ a T x₀ T x = (γ / 2 * x ^ 2 - x) + (-(γ / 2) * mv_psi γ T x₀ T 0 x₀ ^ 2)
      + (-γ * mv_psi γ T x₀ T 0 x₀) * x ∧
    -((x - mv_k γ T x₀) / mv_w γ T t) = mv_vpc γ T x₀ t x := by
  have hw := mv_w_pos hγ ht
  have hγw : γ * mv_w γ T t ≠ 0 := (mul_pos hγ hw).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := ((mv_w_deriv γ T t).inv hw.ne').const_mul ((x - mv_k γ T x₀) ^ 2 / 2)
    have h2 := (((mv_w_deriv γ T t).const_mul γ).log hγw).const_mul a
    have h := (((h1.add h2).sub_const (x₀ + T)).sub_const (1 / (2 * γ))).sub_const
      (γ * (x₀ + T) ^ 2)
    refine (h.congr_deriv (by field_simp; ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun r => by
      simp only [mv_u, Pi.inv_apply, Pi.add_apply]
      ring
  · have h1 := (((hasDerivAt_id x).sub_const (mv_k γ T x₀)).pow 2).div_const (2 * mv_w γ T t)
    have h := (((h1.add_const (a * Real.log (γ * mv_w γ T t))).sub_const (x₀ + T)).sub_const
      (1 / (2 * γ))).sub_const (γ * (x₀ + T) ^ 2)
    refine (h.congr_deriv (by simp only [id]; field_simp; ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y => by simp only [mv_u, id, Pi.pow_apply]
  · exact (((hasDerivAt_id x).sub_const (mv_k γ T x₀)).div_const (mv_w γ T t)).congr_deriv
      (by simp)
  · rw [(mv_ham _).2]
    field_simp
    ring
  · rw [(eq_4_26_mv hγ a hT le_rfl le_rfl x₀ x).2.2.2.2.2]
    have hT0 : mv_w γ T T = γ⁻¹ := by simp [mv_w]
    simp only [mv_u, mv_k, hT0, mul_inv_cancel₀ hγ.ne', Real.log_one, mul_zero, add_zero]
    field_simp
    ring
  · simp only [mv_vpc]
    ring

/-- BFY, (4.27), p. 25 [level (a)] (instance; `BFY.RiccatiODE` tools): **the curvature of the
precommitment value is the unique Riccati solution**. Every solution of `p' = p²` on `[0, T]`
with `p(T) = γ` is `p(t) = 1/w(t) = u_xx`: uniqueness `ric_unique` applied with the closed form
`ric_scalar_rational` (`d = 1/γ`). -/
theorem mv_riccati_unique {γ T : ℝ} (hγ : 0 < γ) {p : ℝ → ℝ}
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (p t ^ 2) (Icc 0 T) t) (hpT : p T = γ) :
    ∀ t ∈ Icc 0 T, p t = 1 / mv_w γ T t := by
  have hP := (BFY.RiccatiODE.ric_sc_isSol_iff 0 0 1 0 (s := 0) (T := T) p).2
    (fun t ht => (hp t ht).congr_deriv (by ring))
  have hR := BFY.RiccatiODE.ric_scalar_rational (inv_pos.2 hγ) T
  intro t ht
  have h := BFY.RiccatiODE.ric_unique hP hR (by
    simp only [hpT, add_sub_cancel_right, one_div, inv_inv]) t ht
  have h1 := congrFun (congrFun h ()) ()
  simpa [BFY.RiccatiODE.ric_sc, mv_w] using h1

/-- BFY, (4.33), p. 28 [level (a)] (instance): the equilibrium value
`V(x, t) = −x + (aγ − 1/2)(T − t)`. -/
noncomputable def mv_V (a γ T t x : ℝ) : ℝ := -x + (a * γ - 1 / 2) * (T - t)

/-- BFY, (4.33), p. 28 [level (a)] (instance): **the equilibrium HJB equation, with the signs as
printed**. `V = mv_V` has `V_t = −(aγ − 1/2)`, `V_x = −1`, `V_xx = 0` and, with
`Ψ(x, t; s) = x + s − t` (so `Ψₓ = 1`), `F = 0`, `Φ'' = −γ`,
`−V_t − aV_xx = H(x, V_x) + F(x) − a(∫_t^T F''(Ψ)Ψₓ² ds + Φ''(Ψ(x, t; T))Ψₓ²)`,
`V(x, T) = h(x) + Φ(x)`. -/
theorem eq_4_33_mv (a γ T t x : ℝ) :
    HasDerivAt (fun r => mv_V a γ T r x) (-(a * γ - 1 / 2)) t ∧
    HasDerivAt (mv_V a γ T t) (-1) x ∧ HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 x ∧
    -(-(a * γ - 1 / 2)) - a * 0 = (⨅ v : ℝ, (v ^ 2 / 2 + (-1) * v)) + 0
      - a * ((∫ _ in t..T, (0 : ℝ) * 1 ^ 2) + (-γ) * 1 ^ 2) ∧
    mv_V a γ T T x = (γ / 2 * x ^ 2 - x) + (-(γ / 2) * x ^ 2) := by
  refine ⟨?_, ?_, hasDerivAt_const x _, ?_, ?_⟩
  · have h := (((hasDerivAt_id t).const_sub T).const_mul (a * γ - 1 / 2)).const_add (-x)
    refine h.congr_deriv (by ring)
  · exact ((hasDerivAt_id x).neg).add_const ((a * γ - 1 / 2) * (T - t))
  · rw [(mv_ham _).2]
    simp only [zero_mul, intervalIntegral.integral_zero]
    ring
  · simp only [mv_V]
    ring

/-- BFY, (4.34), p. 28 [level (a)] (instance): **the equilibrium mean map**:
`Ψ(x, t; s) = x + s − t` has `Ψ_t = −1`, `Ψ_x = 1`, `Ψ_xx = 0`, solves
`−Ψ_t − aΨ_xx − Ψ_x G(x, V_x) = 0` with `G(x, q) = g(x, v̂(q)) = −q` at `q = V_x = −1`, and
`Ψ(x, s; s) = x`. -/
theorem eq_4_34_mv (a s t x : ℝ) :
    HasDerivAt (fun r => x + s - r) (-1) t ∧ HasDerivAt (fun y => y + s - t) 1 x ∧
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x ∧ -(-1 : ℝ) - a * 0 - 1 * (-(-1 : ℝ)) = 0 ∧
      x + s - s = x := by
  refine ⟨?_, ?_, hasDerivAt_const x _, by ring, by ring⟩
  · simpa using (hasDerivAt_id t).const_sub (x + s)
  · simpa using ((hasDerivAt_id x).add_const s).sub_const t

/-- BFY, p. 25 and Remark 5, p. 28 [level (a)] (instance): **the precommitment feedback depends
on the initial condition, the equilibrium feedback does not**. For `x₀ ≠ x₀'` the precommitment
feedbacks `(k − x)/w(t)` differ at every `(x, t)`, `t ≤ T`; the equilibrium feedback
`−V_x = 1` (with `V = mv_V`, which does not involve `x₀`) is the same for all initial
conditions; and the two agree along the precommitment mean path `x = x₀ + t`. -/
theorem mv_remark5 {γ : ℝ} (hγ : 0 < γ) (a : ℝ) {T : ℝ} :
    (∀ x₀ x₀', x₀ ≠ x₀' → ∀ t ≤ T, ∀ x, mv_vpc γ T x₀ t x ≠ mv_vpc γ T x₀' t x) ∧
    (∀ t x, HasDerivAt (mv_V a γ T t) (-1) x) ∧
    ∀ x₀, ∀ t ≤ T, mv_vpc γ T x₀ t (x₀ + t) = 1 := by
  refine ⟨fun x₀ x₀' hne t ht x h => hne ?_, fun t x => (eq_4_33_mv a γ T t x).2.1,
    fun x₀ t ht => ?_⟩
  · have hw := mv_w_pos hγ ht
    simp only [mv_vpc, mv_k] at h
    rw [div_left_inj' hw.ne'] at h
    linarith
  · have hw := mv_w_pos hγ ht
    simp only [mv_vpc]
    rw [div_eq_one_iff_eq hw.ne']
    simp only [mv_k, mv_w]
    ring

end BFY.MeanFieldTypeControl
