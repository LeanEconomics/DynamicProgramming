/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Examples
import BFYMeanFieldTypeControl.JensenGap
import Mathlib.Analysis.ODE.Gronwall

/-!
# The spike variation of p. 20 and its limit `ε → 0`, finite-state

Bensoussan, Frehse and Yam (2013), Section 4.2, p. 20, at level (a) in the finite-state setting
of `FiniteStateMFG`.

The book changes the optimal feedback `v̂` into `v̄ = v` on `(t, t + ε)` (a spike), writes
`J(v̄, m̄) − J(v̂, m)` exactly (the "tedious calculation"; its finite-state, regrouped form is
`BFY.FiniteStateMFG.fsm_cost_difference`), divides by `ε` and lets `ε → 0` to get
`∫ (L(x, m(t), v, Du) − L(x, m(t), v̂, Du)) m(x, t) dx ≥ 0`, then the pointwise minimality of
`v̂`. The tool project deferred the limit. It needs `m̄ − m = O(ε)` uniformly (Grönwall) and
second-order Taylor bounds in `m`; with these the remainder is `O(ε²)`, so `o(ε)`.

* **Laws of piecewise feedbacks** (`sl_IsRLaw`, `sl_IsLaw.isRLaw`): a spike feedback jumps at
  `t` and `t + ε`, so its law has only right derivatives there; `sl_IsRLaw` asks for right
  derivatives on `[0, T)` and continuity. Laws in the sense of `fsm_IsLaw` are such laws.
* **The spike** (`sl_spike`): `v̄ = w` on `[t, t + ε)`, `v̂` elsewhere.
* **The cost-difference identity for such laws** (`sl_cost_difference`): the regrouped identity
  of `fsm_cost_difference`, proved with right derivatives.
* **Grönwall** (`sl_deriv_bound`, `sl_gronwallBound_le`, `sl_gronwall`): with rates bounded by
  `B` and `LQ`-Lipschitz in `m`, `‖m̄(s) − m(s)‖ ≤ 2NBε e^{2KT}` on `[0, T]`
  (`N = #X`, `K = N(B + LQ) + 1`).
* **Second-order bounds** (`sl_off_bound`, `sl_on_bound`): off the spike the integrand of the
  identity is `O(δ²)` (the `−∑(m̄ − m)Φ` term is the first variation of `∑ m̄ L(m̄)`), on the
  spike it is `∑ m (L(m, w) − L(m, v̂)) + O(δ)`, with `δ = sup ‖m̄ − m‖`; the terminal term is
  `O(δ²)`.
* **The limit** (`sl_spike_min`): if `v̂` is optimal against the spikes, `u` solves the MFTC
  adjoint equation (4.12) and the Taylor bounds hold, then at every `t ∈ [0, T)` where
  `s ↦ ∑ m (L(m, w, u) − L(m, v̂, u))` is right continuous,
  `∑_x m_x(t) (L(x, m(t), w_x, u(t)) − L(x, m(t), v̂_x(t), u(t))) ≥ 0`; and so
  `L(x, m(t), v, u(t)) ≥ L(x, m(t), v̂_x(t), u(t))` wherever `m_x(t) > 0` (`sl_pointwise`).

Corrections (see `docs/corrections.md`): "The left-hand side is positive" is "nonnegative"; the
minimality holds where `m_x(t) > 0` (where `m` vanishes the cost does not see the control), at
points of right continuity rather than "a.e. `x, t`".
-/

namespace BFY.MeanFieldTypeControl

open Set Filter Topology MeasureTheory Matrix
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]

/-- BFY, (4.2), p. 15, and p. 20 [level (a)]: finite-state form: `p` is the McKean–Vlasov law
of a (possibly discontinuous in time) feedback `v` from `m₀`: `p(0) = m₀`, `p` continuous on
`[0, T]`, nonnegative, with right derivative `ṗ(s) = p(s) A_{v(s)}(p(s))` at every `s ∈ [0, T)`. -/
def sl_IsRLaw (M : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) (v : ℝ → X → V) (p : ℝ → X → ℝ) :
    Prop :=
  p 0 = m₀ ∧ ContinuousOn p (Icc 0 T) ∧
    (∀ s ∈ Ico 0 T, HasDerivWithinAt p (p s ᵥ* fsm_gen M (p s) (v s)) (Ici s) s) ∧
    ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ p s x

/-- A McKean–Vlasov law in the sense of `FiniteStateMFG` (`fsm_IsLaw`) is a law in the sense
of `sl_IsRLaw`. -/
theorem sl_IsLaw.isRLaw (M : fsm_Model X V) {T : ℝ} {m₀ : X → ℝ} {v : ℝ → X → V}
    {p : ℝ → X → ℝ} (hp : fsm_IsLaw M T m₀ p v p) : sl_IsRLaw M T m₀ v p :=
  ⟨hp.1, hp.2.1.continuousOn,
    fun s hs => fsm_hasDerivWithinAt_Ici hs (hp.2.1 s (Ico_subset_Icc_self hs)), hp.2.2⟩

/-- BFY, p. 19 [level (a)]: the spike modification of `v̂`: `v̄(s) = w` for `s ∈ [t, t + ε)`,
`v̄(s) = v̂(s)` otherwise. -/
noncomputable def sl_spike (vh : ℝ → X → V) (w : X → V) (t ε : ℝ) : ℝ → X → V :=
  fun s => if t ≤ s ∧ s < t + ε then w else vh s

omit [Fintype X] in
/-- Off `[t, t + ε)` the spike is `v̂`. -/
theorem sl_spike_off {vh : ℝ → X → V} {w : X → V} {t ε s : ℝ} (hs : ¬(t ≤ s ∧ s < t + ε)) :
    sl_spike vh w t ε s = vh s := by
  simp only [sl_spike, hs, ite_false]

omit [Fintype X] in
/-- On `[t, t + ε)` the spike is `w`. -/
theorem sl_spike_on {vh : ℝ → X → V} {w : X → V} {t ε s : ℝ} (hs : t ≤ s ∧ s < t + ε) :
    sl_spike vh w t ε s = w := by
  simp only [sl_spike, hs, and_self, ite_true]

/-- BFY, p. 20 [level (a)]: **the cost-difference identity for laws with right derivatives**
(the regrouped form of `fsm_cost_difference`, for a competitor whose law is only right
differentiable, e.g. a spike): with `u` solving `−u̇ = L(x, m, v̂, u) + Φ`,
`J(v̄, m̄) − J(v̂, m) = ∫₀ᵀ [∑ m̄ (L(m, v̄, u) − L(m, v̂, u)) + ∑ m̄ (L(m̄, v̄, u) − L(m, v̄, u))
− ∑ (m̄ − m) Φ] dt + ∑ m̄(T) h(m̄(T)) − ∑ m(T) h(m(T)) − ⟨m̄(T) − m(T), u(T)⟩`. -/
theorem sl_cost_difference (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T)
    {m₀ : X → ℝ} {vh vb : ℝ → X → V} {m mb u Φ : ℝ → X → ℝ}
    (hm : sl_IsRLaw M T m₀ vh m) (hmb : sl_IsRLaw M T m₀ vb mb)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u
      (fun x => -(fsm_lag M x (m t) (vh t x) (u t) + Φ t x)) (Icc 0 T) t)
    (hint : IntervalIntegrable (fsm_runCost M m vh m) volume 0 T)
    (hintb : IntervalIntegrable (fsm_runCost M mb vb mb) volume 0 T)
    (hψ : IntervalIntegrable (fun t => ∑ x, mb t x *
        (fsm_lag M x (m t) (vb t x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) +
      ∑ x, mb t x * (fsm_lag M x (mb t) (vb t x) (u t) - fsm_lag M x (m t) (vb t x) (u t)) -
      ∑ x, (mb t x - m t x) * Φ t x) volume 0 T) :
    fsm_cost M T mb vb mb - fsm_cost M T m vh m =
      (∫ t in (0)..T, (∑ x, mb t x *
          (fsm_lag M x (m t) (vb t x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) +
        ∑ x, mb t x * (fsm_lag M x (mb t) (vb t x) (u t) - fsm_lag M x (m t) (vb t x) (u t)) -
        ∑ x, (mb t x - m t x) * Φ t x)) +
      (∑ x, mb T x * M.h x (mb T) - ∑ x, m T x * M.h x (m T) - (mb T - m T) ⬝ᵥ u T) := by
  set ψ : ℝ → ℝ := fun t => ∑ x, mb t x *
        (fsm_lag M x (m t) (vb t x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) +
      ∑ x, mb t x * (fsm_lag M x (mb t) (vb t x) (u t) - fsm_lag M x (m t) (vb t x) (u t)) -
      ∑ x, (mb t x - m t x) * Φ t x with hψdef
  set D : ℝ → ℝ := fun t => ψ t - fsm_runCost M mb vb mb t + fsm_runCost M m vh m t with hD
  have hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => (mb s - m s) ⬝ᵥ u s) (D t)
      (Ici t) t := by
    intro t ht
    have h := fsm_hasDerivWithinAt_dot ((hmb.2.2.1 t ht).sub (hm.2.2.1 t ht))
      (fsm_hasDerivWithinAt_Ici ht (hu t (Ico_subset_Icc_self ht)))
    convert h using 1
    rw [sub_dotProduct, ← dotProduct_mulVec, ← dotProduct_mulVec]
    simp only [hD, hψdef, fsm_runCost, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fsm_lag, mulVec, dotProduct, fsm_gen, Matrix.of_apply]
    ring
  have hcont : ContinuousOn (fun s => (mb s - m s) ⬝ᵥ u s) (Icc 0 T) := by
    have huc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
    simp only [dotProduct]
    refine continuousOn_finsetSum _ fun x _ => ?_
    exact (((continuous_apply x).comp_continuousOn hmb.2.1).sub
      ((continuous_apply x).comp_continuousOn hm.2.1)).mul
      ((continuous_apply x).comp_continuousOn huc)
  have hDi : IntervalIntegrable D volume 0 T := (hψ.sub hintb).add hint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcont
    (fun t ht => (hderiv t (Ioo_subset_Ico_self ht)).mono Ioi_subset_Ici_self) hDi
  rw [hD, intervalIntegral.integral_add (hψ.sub hintb) hint,
    intervalIntegral.integral_sub hψ hintb, hm.1, hmb.1, sub_self, zero_dotProduct] at hftc
  simp only [fsm_cost]
  linarith

/-- **The derivative bound for the Grönwall step**: if the rates are bounded by `B` and
`LQ`-Lipschitz in `m`, `‖q‖ ≤ 1`, and `|Q(x, q, v_x)(y) − Q(x, q, v'_x)(y)| ≤ c`, then
`‖p A_v(p) − q A_{v'}(q)‖ ≤ N(B + LQ)‖p − q‖ + Nc`, `N = #X`. -/
theorem sl_deriv_bound (M : fsm_Model X V) {B LQ c : ℝ} (hB : ∀ x m' v y, |M.Q x m' v y| ≤ B)
    (hLQ0 : 0 ≤ LQ)
    (hLQ : ∀ x m' m'' v y, |M.Q x m' v y - M.Q x m'' v y| ≤ LQ * ‖m' - m''‖)
    {p q : X → ℝ} {v v' : X → V} (hq : ‖q‖ ≤ 1)
    (hc : ∀ x y, |M.Q x q (v x) y - M.Q x q (v' x) y| ≤ c) :
    ‖p ᵥ* fsm_gen M p v - q ᵥ* fsm_gen M q v'‖ ≤
      Fintype.card X * (B + LQ) * ‖p - q‖ + Fintype.card X * c := by
  have hNc : 0 ≤ (Fintype.card X : ℝ) * c := by
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · simp [Fintype.card_eq_zero]
    · exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hc x x))
  have e : p ᵥ* fsm_gen M p v - q ᵥ* fsm_gen M q v' =
      (p - q) ᵥ* fsm_gen M p v + (q ᵥ* (fsm_gen M p v - fsm_gen M q v)) +
        (q ᵥ* (fsm_gen M q v - fsm_gen M q v')) := by
    rw [sub_vecMul, vecMul_sub, vecMul_sub]
    abel
  have h1 : ‖(p - q) ᵥ* fsm_gen M p v‖ ≤ (Fintype.card X * B) * ‖p - q‖ :=
    fsm_norm_vecMul_le (fun x y => hB x p (v x) y) _
  have h2 : ‖q ᵥ* (fsm_gen M p v - fsm_gen M q v)‖ ≤
      (Fintype.card X * (LQ * ‖p - q‖)) * ‖q‖ :=
    fsm_norm_vecMul_le (fun x y => by
      simp only [Matrix.sub_apply, fsm_gen, Matrix.of_apply]
      exact hLQ x p q (v x) y) _
  have h3 : ‖q ᵥ* (fsm_gen M q v - fsm_gen M q v')‖ ≤ (Fintype.card X * c) * ‖q‖ :=
    fsm_norm_vecMul_le (fun x y => by
      simp only [Matrix.sub_apply, fsm_gen, Matrix.of_apply]
      exact hc x y) _
  have hN : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  have hpq : 0 ≤ ‖p - q‖ := norm_nonneg _
  rw [e]
  calc _ ≤ ‖(p - q) ᵥ* fsm_gen M p v‖ + ‖q ᵥ* (fsm_gen M p v - fsm_gen M q v)‖ +
        ‖q ᵥ* (fsm_gen M q v - fsm_gen M q v')‖ := norm_add₃_le
    _ ≤ (Fintype.card X * B) * ‖p - q‖ + (Fintype.card X * (LQ * ‖p - q‖)) * 1 +
        (Fintype.card X * c) * 1 := by
      gcongr
      · exact h2.trans (mul_le_mul_of_nonneg_left hq (by positivity))
      · exact h3.trans (mul_le_mul_of_nonneg_left hq hNc)
    _ = _ := by ring

/-- `gronwallBound 0 K β x ≤ β x e^{Kx}` for `K > 0`, `β ≥ 0`. -/
theorem sl_gronwallBound_le {K β x : ℝ} (hK : 0 < K) (hβ : 0 ≤ β) :
    gronwallBound 0 K β x ≤ β * x * Real.exp (K * x) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  simp only [zero_mul, zero_add]
  have he := Real.add_one_le_exp (-(K * x))
  have hpos := Real.exp_pos (K * x)
  have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
    have h2 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  nlinarith [mul_le_mul_of_nonneg_left h1 hβ]

/-- The sup-norm bound gives coordinate bounds. -/
theorem sl_coord_le {e : X → ℝ} {δ : ℝ} (he : ‖e‖ ≤ δ) (x : X) : |e x| ≤ δ := by
  have h := norm_le_pi_norm e x
  rw [Real.norm_eq_abs] at h
  exact h.trans he

/-- A sum of `N = #X` terms each bounded by `C` is bounded by `NC`. -/
theorem sl_sum_abs_le {f : X → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |∑ x, f x| ≤ Fintype.card X * C := by
  calc |∑ x, f x| ≤ ∑ x, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : X, C := Finset.sum_le_sum fun x _ => hf x
    _ = Fintype.card X * C := by simp [Finset.card_univ]

/-- BFY, p. 20 [level (a)]: **the integrand off the spike is second order**. If `Φ` is the first
variation `Φ_ξ = ∑_x m_x ∂L_x/∂m(ξ)` and `L_x` has the second-order Taylor bound and is
Lipschitz in `m` (constant `K`), then for `0 ≤ m ≤ 1` and `‖m̄ − m‖ ≤ δ`,
`|∑ m̄ (L(m̄) − L(m)) − ∑ (m̄ − m)Φ| ≤ 2NKδ²`. -/
theorem sl_off_bound {mb m Φ : X → ℝ} {Lf : X → (X → ℝ) → ℝ} {D : X → X → ℝ} {K δ : ℝ}
    (hK : 0 ≤ K) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (hδ : ‖mb - m‖ ≤ δ)
    (hΦ : ∀ ξ, Φ ξ = ∑ x, m x * D x ξ)
    (hTay : ∀ x, |Lf x mb - Lf x m - ∑ ξ, D x ξ * (mb ξ - m ξ)| ≤ K * ‖mb - m‖ ^ 2)
    (hLip : ∀ x, |Lf x mb - Lf x m| ≤ K * ‖mb - m‖) :
    |∑ x, mb x * (Lf x mb - Lf x m) - ∑ x, (mb x - m x) * Φ x| ≤
      2 * Fintype.card X * K * δ ^ 2 := by
  have h0 : 0 ≤ ‖mb - m‖ := norm_nonneg _
  have hδ0 : 0 ≤ δ := h0.trans hδ
  have hsw := fsm_sum_swap m (fun ξ => mb ξ - m ξ) D
  have key : ∑ x, mb x * (Lf x mb - Lf x m) - ∑ x, (mb x - m x) * Φ x =
      ∑ x, m x * (Lf x mb - Lf x m - ∑ ξ, D x ξ * (mb ξ - m ξ)) +
        ∑ x, (mb x - m x) * (Lf x mb - Lf x m) := by
    have e1 : ∑ x, (mb x - m x) * Φ x = ∑ x, m x * ∑ ξ, D x ξ * (mb ξ - m ξ) := by
      rw [hsw]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [hΦ ξ]
      congr 1
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [e1]
    simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]
    ring
  rw [key]
  have hb1 : ∀ x, |m x * (Lf x mb - Lf x m - ∑ ξ, D x ξ * (mb ξ - m ξ))| ≤ K * δ ^ 2 := by
    intro x
    rw [abs_mul, abs_of_nonneg (hm x).1]
    calc m x * |Lf x mb - Lf x m - ∑ ξ, D x ξ * (mb ξ - m ξ)| ≤ 1 * (K * ‖mb - m‖ ^ 2) :=
          mul_le_mul (hm x).2 (hTay x) (abs_nonneg _) zero_le_one
      _ ≤ K * δ ^ 2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hδ 2) hK
  have hb2 : ∀ x, |(mb x - m x) * (Lf x mb - Lf x m)| ≤ K * δ ^ 2 := by
    intro x
    rw [abs_mul]
    have hx : |mb x - m x| ≤ δ := sl_coord_le hδ x
    calc |mb x - m x| * |Lf x mb - Lf x m| ≤ δ * (K * δ) :=
          mul_le_mul hx ((hLip x).trans (mul_le_mul_of_nonneg_left hδ hK)) (abs_nonneg _) hδ0
      _ = K * δ ^ 2 := by ring
  calc _ ≤ |∑ x, m x * (Lf x mb - Lf x m - ∑ ξ, D x ξ * (mb ξ - m ξ))| +
        |∑ x, (mb x - m x) * (Lf x mb - Lf x m)| := abs_add_le _ _
    _ ≤ Fintype.card X * (K * δ ^ 2) + Fintype.card X * (K * δ ^ 2) :=
        add_le_add (sl_sum_abs_le hb1) (sl_sum_abs_le hb2)
    _ = 2 * Fintype.card X * K * δ ^ 2 := by ring

/-- BFY, p. 20 [level (a)]: **the integrand on the spike**. With `G_x = L(x, m, w_x) −
L(x, m, v̂_x)`, `|G|, |Φ| ≤ K`, `L(·, w)` `K`-Lipschitz in `m`, `0 ≤ m ≤ 1`, `‖m̄ − m‖ ≤ δ`:
`|∑ m̄ G + ∑ m̄ (L(m̄, w) − L(m, w)) − ∑ (m̄ − m)Φ − ∑ m G| ≤ NK(3δ + δ²)`. -/
theorem sl_on_bound {mb m Φ G : X → ℝ} {Lf : X → (X → ℝ) → ℝ} {K δ : ℝ} (hK : 0 ≤ K)
    (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (hδ : ‖mb - m‖ ≤ δ) (hG : ∀ x, |G x| ≤ K)
    (hΦb : ∀ x, |Φ x| ≤ K) (hLip : ∀ x, |Lf x mb - Lf x m| ≤ K * ‖mb - m‖) :
    |(∑ x, mb x * G x + ∑ x, mb x * (Lf x mb - Lf x m) - ∑ x, (mb x - m x) * Φ x)
      - ∑ x, m x * G x| ≤ Fintype.card X * K * (3 * δ + δ ^ 2) := by
  have h0 : 0 ≤ ‖mb - m‖ := norm_nonneg _
  have hδ0 : 0 ≤ δ := h0.trans hδ
  have key : (∑ x, mb x * G x + ∑ x, mb x * (Lf x mb - Lf x m) - ∑ x, (mb x - m x) * Φ x)
      - ∑ x, m x * G x = ∑ x, ((mb x - m x) * G x + mb x * (Lf x mb - Lf x m)
        - (mb x - m x) * Φ x) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_mul]
    ring
  rw [key]
  refine (sl_sum_abs_le (C := K * (3 * δ + δ ^ 2)) fun x => ?_).trans (le_of_eq (by ring))
  have hx : |mb x - m x| ≤ δ := sl_coord_le hδ x
  have hmb : |mb x| ≤ 1 + δ := by
    have : mb x = m x + (mb x - m x) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ hx)
    rw [abs_of_nonneg (hm x).1]
    exact (hm x).2
  have hL : |Lf x mb - Lf x m| ≤ K * δ := (hLip x).trans (mul_le_mul_of_nonneg_left hδ hK)
  calc |(mb x - m x) * G x + mb x * (Lf x mb - Lf x m) - (mb x - m x) * Φ x|
      ≤ |(mb x - m x) * G x| + |mb x * (Lf x mb - Lf x m)| + |(mb x - m x) * Φ x| := by
        refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ δ * K + (1 + δ) * (K * δ) + δ * K := by
        rw [abs_mul, abs_mul, abs_mul]
        exact add_le_add (add_le_add (mul_le_mul hx (hG x) (abs_nonneg _) hδ0)
          (mul_le_mul hmb hL (abs_nonneg _) (by linarith)))
          (mul_le_mul hx (hΦb x) (abs_nonneg _) hδ0)
    _ = K * (3 * δ + δ ^ 2) := by ring


/-- BFY, p. 20 [level (a)]: **`m̄ − m = O(ε)` uniformly** (Grönwall, in three phases: before,
during and after the spike). With rates bounded by `B`, `LQ`-Lipschitz in `m`, and `‖m(s)‖ ≤ 1`,
the laws of `v̂` and of its spike on `[t, t + ε)` satisfy
`‖m̄(s) − m(s)‖ ≤ 2NBε e^{2KT}` on `[0, T]`, `N = #X`, `K = N(B + LQ) + 1`. -/
theorem sl_gronwall (M : fsm_Model X V) {T t ε B LQ : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (htε : t + ε ≤ T) {m₀ : X → ℝ} {vh : ℝ → X → V} {w : X → V} {m mb : ℝ → X → ℝ}
    (hm : sl_IsRLaw M T m₀ vh m) (hmb : sl_IsRLaw M T m₀ (sl_spike vh w t ε) mb)
    (hB : ∀ x m' v y, |M.Q x m' v y| ≤ B) (hLQ0 : 0 ≤ LQ)
    (hLQ : ∀ x m' m'' v y, |M.Q x m' v y - M.Q x m'' v y| ≤ LQ * ‖m' - m''‖)
    (hB0 : 0 ≤ B) (hmn : ∀ s ∈ Icc 0 T, ‖m s‖ ≤ 1) :
    ∀ s ∈ Icc 0 T, ‖mb s - m s‖ ≤
      2 * (Fintype.card X : ℝ) * B * ε *
        Real.exp (2 * ((Fintype.card X : ℝ) * (B + LQ) + 1) * T) := by
  set N : ℝ := (Fintype.card X : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set K : ℝ := N * (B + LQ) + 1 with hKdef
  have hK : 0 < K := by positivity
  set f : ℝ → X → ℝ := fun s => mb s - m s with hf
  set f' : ℝ → X → ℝ := fun s => mb s ᵥ* fsm_gen M (mb s) (sl_spike vh w t ε s) -
    m s ᵥ* fsm_gen M (m s) (vh s) with hf'
  have htT : t ≤ T := by linarith
  have hfc : ContinuousOn f (Icc 0 T) := hmb.2.1.sub hm.2.1
  have hfd : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (f' s) (Ici s) s := fun s hs =>
    (hmb.2.2.1 s hs).sub (hm.2.2.1 s hs)
  have hbound : ∀ s ∈ Ico 0 T, ∀ c : ℝ, (∀ x y, |M.Q x (m s) (sl_spike vh w t ε s x) y -
      M.Q x (m s) (vh s x) y| ≤ c) → ‖f' s‖ ≤ K * ‖f s‖ + N * c := by
    intro s hs c hc
    have h := sl_deriv_bound M hB hLQ0 hLQ (p := mb s) (hmn s (Ico_subset_Icc_self hs)) hc
    have hfs : 0 ≤ ‖f s‖ := norm_nonneg _
    calc ‖f' s‖ ≤ N * (B + LQ) * ‖mb s - m s‖ + N * c := h
      _ ≤ K * ‖f s‖ + N * c := by
        rw [hKdef]
        nlinarith
  have hoff : ∀ s, ¬(t ≤ s ∧ s < t + ε) → ∀ x y, |M.Q x (m s) (sl_spike vh w t ε s x) y -
      M.Q x (m s) (vh s x) y| ≤ 0 := by
    intro s hs x y
    rw [sl_spike_off hs, sub_self, abs_zero]
  have hall : ∀ s x y, |M.Q x (m s) (sl_spike vh w t ε s x) y - M.Q x (m s) (vh s x) y| ≤
      2 * B := fun s x y =>
    (abs_sub _ _).trans (by linarith [hB x (m s) (sl_spike vh w t ε s x) y, hB x (m s) (vh s x) y])
  -- phase 1: `[0, t]`
  have h1 : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ 0 := by
    intro s hs
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := 0) (K := K)
      (ε := 0) (a := 0) (b := t) (hfc.mono (Icc_subset_Icc le_rfl htT))
      (fun x hx => hfd x ⟨hx.1, lt_of_lt_of_le hx.2 htT⟩)
      (by simp [hf, hm.1, hmb.1])
      (fun x hx => by
        have := hbound x ⟨hx.1, lt_of_lt_of_le hx.2 htT⟩ 0
          (hoff x (fun h => absurd h.1 (not_le.2 hx.2)))
        simpa using this) s hs
    rwa [gronwallBound_ε0_δ0] at h
  -- phase 2: `[t, t + ε]`
  set β : ℝ := N * (2 * B) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have h2 : ∀ s ∈ Icc t (t + ε), ‖f s‖ ≤ β * ε * Real.exp (K * T) := by
    intro s hs
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := 0) (K := K)
      (ε := β) (a := t) (b := t + ε) (hfc.mono (Icc_subset_Icc ht htε))
      (fun x hx => hfd x ⟨ht.trans hx.1, lt_of_lt_of_le hx.2 htε⟩)
      (h1 t ⟨ht, le_rfl⟩)
      (fun x hx => hbound x ⟨ht.trans hx.1, lt_of_lt_of_le hx.2 htε⟩ (2 * B) (hall x)) s hs
    refine h.trans ((sl_gronwallBound_le hK hβ0).trans ?_)
    have hst : 0 ≤ s - t := by linarith [hs.1]
    have hst' : s - t ≤ ε := by linarith [hs.2]
    have he : Real.exp (K * (s - t)) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hK.le)
    have hp := Real.exp_pos (K * (s - t))
    calc β * (s - t) * Real.exp (K * (s - t)) ≤ β * ε * Real.exp (K * (s - t)) := by
          gcongr
      _ ≤ β * ε * Real.exp (K * T) := by gcongr
  -- phase 3: `[t + ε, T]`
  have h3 : ∀ s ∈ Icc (t + ε) T, ‖f s‖ ≤ β * ε * Real.exp (K * T) * Real.exp (K * T) := by
    intro s hs
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f')
      (δ := β * ε * Real.exp (K * T)) (K := K) (ε := 0) (a := t + ε) (b := T)
      (hfc.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx => hfd x ⟨by linarith [hx.1], hx.2⟩)
      (h2 (t + ε) ⟨by linarith, le_rfl⟩)
      (fun x hx => by
        have := hbound x ⟨by linarith [hx.1], hx.2⟩ 0
          (hoff x (fun h => absurd h.2 (not_lt.2 hx.1)))
        simpa using this) s hs
    rw [gronwallBound_ε0] at h
    refine h.trans ?_
    gcongr
    nlinarith [hs.1, hs.2]
  intro s hs
  have hfin : β * ε * Real.exp (K * T) * Real.exp (K * T) =
      2 * N * B * ε * Real.exp (2 * K * T) := by
    have e : Real.exp (K * T) * Real.exp (K * T) = Real.exp (2 * K * T) := by
      rw [← Real.exp_add]
      ring_nf
    rw [mul_assoc (β * ε), e, hβ]
    ring
  have hpos : 0 ≤ β * ε * Real.exp (K * T) := by positivity
  have hone : 1 ≤ Real.exp (K * T) := Real.one_le_exp (by nlinarith)
  rw [← hfin]
  rcases le_total s t with hst | hst
  · exact (h1 s ⟨hs.1, hst⟩).trans (by positivity)
  · rcases le_total s (t + ε) with hst' | hst'
    · exact (h2 s ⟨hst, hst'⟩).trans (le_mul_of_one_le_right hpos hone)
    · exact h3 s ⟨hst', hs.2⟩


/-- Points are null for Lebesgue measure: almost every `x` differs from `c`. -/
theorem sl_ae_ne (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  rw [ae_iff]
  simp [measure_singleton]

/-- BFY, p. 20 [level (a)]: **the spike limit: the minimum property**, finite-state. Let `m` be
the McKean–Vlasov law of `v̂` (from a probability `m₀`), `u` solve the MFTC adjoint equation
(4.12) `−u̇ = L(x, m, v̂, u) + Φ`, `Φ_x = ∑_ξ m_ξ ∂L(ξ, m, v̂_ξ, u)/∂m(x)`,
`u(T) = h(·, m(T)) + ∑_ξ m_ξ(T) ∂h(ξ, m(T))/∂m(·)`, and let `v̂` be optimal against the spikes
`v̄_ε = w` on `[t, t + ε)` (laws `m̄_ε`). Assume rates bounded by `B` and `LQ`-Lipschitz in `m`,
second-order Taylor bounds and Lipschitz bounds (constant `K`) for `L(·, ·, v, u(s))` and `h` in
`m` along `m`, `|Φ| ≤ K`, `|L(m, w, u) − L(m, v̂, u)| ≤ K`, and integrability. If
`φ(s) = ∑_x m_x(s)(L(x, m(s), w_x, u(s)) − L(x, m(s), v̂_x(s), u(s)))` is right continuous at
`t ∈ [0, T)`, then `φ(t) ≥ 0`: "dividing by `ε` and letting `ε` go to `0`" (p. 20). -/
theorem sl_spike_min (M : fsm_Model X V) {T t ε₀ B LQ K : ℝ} (ht : t ∈ Ico 0 T) (hε₀ : 0 < ε₀)
    {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) {vh : ℝ → X → V} {w : X → V}
    {m u Φ : ℝ → X → ℝ} {mb : ℝ → ℝ → X → ℝ} {DmL : ℝ → X → V → X → ℝ} {Dmh : X → X → ℝ}
    (hm : fsm_IsLaw M T m₀ m vh m)
    (hu : ∀ s ∈ Icc 0 T, HasDerivWithinAt u
      (fun x => -(fsm_lag M x (m s) (vh s x) (u s) + Φ s x)) (Icc 0 T) s)
    (hΦ : ∀ s x, Φ s x = ∑ ξ, m s ξ * DmL s ξ (vh s ξ) x)
    (huT : ∀ x, u T x = M.h x (m T) + ∑ ξ, m T ξ * Dmh ξ x)
    (hmb : ∀ ε ∈ Ioo 0 ε₀, sl_IsRLaw M T m₀ (sl_spike vh w t ε) (mb ε))
    (hopt : ∀ ε ∈ Ioo 0 ε₀,
      fsm_cost M T m vh m ≤ fsm_cost M T (mb ε) (sl_spike vh w t ε) (mb ε))
    (hB0 : 0 ≤ B) (hB : ∀ x m' v y, |M.Q x m' v y| ≤ B) (hLQ0 : 0 ≤ LQ)
    (hLQ : ∀ x m' m'' v y, |M.Q x m' v y - M.Q x m'' v y| ≤ LQ * ‖m' - m''‖) (hK : 0 ≤ K)
    (hTay : ∀ s ∈ Icc 0 T, ∀ x v (m' : X → ℝ), |fsm_lag M x m' v (u s) -
      fsm_lag M x (m s) v (u s) - ∑ ξ, DmL s x v ξ * (m' ξ - m s ξ)| ≤ K * ‖m' - m s‖ ^ 2)
    (hLip : ∀ s ∈ Icc 0 T, ∀ x v (m' : X → ℝ),
      |fsm_lag M x m' v (u s) - fsm_lag M x (m s) v (u s)| ≤ K * ‖m' - m s‖)
    (hTayh : ∀ x (m' : X → ℝ),
      |M.h x m' - M.h x (m T) - ∑ ξ, Dmh x ξ * (m' ξ - m T ξ)| ≤ K * ‖m' - m T‖ ^ 2)
    (hLiph : ∀ x (m' : X → ℝ), |M.h x m' - M.h x (m T)| ≤ K * ‖m' - m T‖)
    (hΦb : ∀ s ∈ Icc 0 T, ∀ x, |Φ s x| ≤ K)
    (hgap : ∀ s ∈ Icc 0 T, ∀ x,
      |fsm_lag M x (m s) (w x) (u s) - fsm_lag M x (m s) (vh s x) (u s)| ≤ K)
    (hφc : ContinuousWithinAt (fun s => ∑ x, m s x *
      (fsm_lag M x (m s) (w x) (u s) - fsm_lag M x (m s) (vh s x) (u s))) (Ici t) t)
    (hφi : IntervalIntegrable (fun s => ∑ x, m s x *
      (fsm_lag M x (m s) (w x) (u s) - fsm_lag M x (m s) (vh s x) (u s))) volume 0 T)
    (hint : IntervalIntegrable (fsm_runCost M m vh m) volume 0 T)
    (hintb : ∀ ε ∈ Ioo 0 ε₀,
      IntervalIntegrable (fsm_runCost M (mb ε) (sl_spike vh w t ε) (mb ε)) volume 0 T)
    (hψ : ∀ ε ∈ Ioo 0 ε₀, IntervalIntegrable (fun s => ∑ x, mb ε s x *
        (fsm_lag M x (m s) (sl_spike vh w t ε s x) (u s) - fsm_lag M x (m s) (vh s x) (u s)) +
      ∑ x, mb ε s x * (fsm_lag M x (mb ε s) (sl_spike vh w t ε s x) (u s) -
        fsm_lag M x (m s) (sl_spike vh w t ε s x) (u s)) -
      ∑ x, (mb ε s x - m s x) * Φ s x) volume 0 T) :
    0 ≤ ∑ x, m t x * (fsm_lag M x (m t) (w x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) := by
  set φ : ℝ → ℝ := fun s => ∑ x, m s x *
    (fsm_lag M x (m s) (w x) (u s) - fsm_lag M x (m s) (vh s x) (u s)) with hφdef
  set N : ℝ := (Fintype.card X : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Cg : ℝ := 2 * N * B * Real.exp (2 * (N * (B + LQ) + 1) * T) with hCgdef
  have hCg : 0 ≤ Cg := by positivity
  have hT : 0 ≤ T := ht.1.trans ht.2.le
  have hmI : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ m s x ∧ m s x ≤ 1 := fun s hs x =>
    ⟨hm.2.2 s hs x, fsm_le_one_of_mem_simplex (fsm_IsLaw.isDistribution M hm₀ hm s hs) x⟩
  have hmn : ∀ s ∈ Icc 0 T, ‖m s‖ ≤ 1 := fun s hs =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hmI s hs x).1]
      exact (hmI s hs x).2
  have hmR := sl_IsLaw.isRLaw M hm
  set ε₁ : ℝ := min ε₀ (T - t) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε₀ (sub_pos.2 ht.2)
  set R : ℝ → ℝ := fun ε => (fsm_cost M T (mb ε) (sl_spike vh w t ε) (mb ε) -
    fsm_cost M T m vh m) - ∫ s in t..t + ε, φ s with hRdef
  set g : ℝ → ℝ := fun ε => 2 * N * K * Cg ^ 2 * ε * (T + 1) +
    N * K * (3 * Cg * ε + Cg ^ 2 * ε ^ 2) with hgdef
  -- the key estimate `|R(ε)| ≤ ε g(ε)`
  have hRb : ∀ ε ∈ Ioo 0 ε₁, |R ε| ≤ ε * g ε := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hεε₀ : ε ∈ Ioo 0 ε₀ := ⟨hε0, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have htε : t + ε < T := by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]
    set δ : ℝ := Cg * ε with hδdef
    have hδ0 : 0 ≤ δ := by positivity
    have hgr := sl_gronwall M ht.1 hε0 htε.le hmR (hmb ε hεε₀) hB hLQ0 hLQ hB0 hmn
    have hδ : ∀ s ∈ Icc 0 T, ‖mb ε s - m s‖ ≤ δ := fun s hs =>
      (hgr s hs).trans (le_of_eq (by rw [hδdef, hCgdef, hN]; ring))
    have hid := sl_cost_difference M hT hmR (hmb ε hεε₀) hu hint (hintb ε hεε₀) (hψ ε hεε₀)
    set ψ : ℝ → ℝ := fun s => ∑ x, mb ε s x *
        (fsm_lag M x (m s) (sl_spike vh w t ε s x) (u s) - fsm_lag M x (m s) (vh s x) (u s)) +
      ∑ x, mb ε s x * (fsm_lag M x (mb ε s) (sl_spike vh w t ε s x) (u s) -
        fsm_lag M x (m s) (sl_spike vh w t ε s x) (u s)) -
      ∑ x, (mb ε s x - m s x) * Φ s x with hψdef
    have hψi : IntervalIntegrable ψ volume 0 T := hψ ε hεε₀
    -- pointwise bounds
    have hoffb : ∀ s ∈ Icc 0 T, ¬(t ≤ s ∧ s < t + ε) →
        |ψ s| ≤ 2 * N * K * δ ^ 2 := by
      intro s hs hns
      have e : ψ s = ∑ x, mb ε s x * (fsm_lag M x (mb ε s) (vh s x) (u s) -
          fsm_lag M x (m s) (vh s x) (u s)) - ∑ x, (mb ε s x - m s x) * Φ s x := by
        simp only [hψdef, sl_spike_off hns, sub_self, mul_zero, Finset.sum_const_zero,
          zero_add]
      rw [e]
      exact sl_off_bound (Lf := fun x m' => fsm_lag M x m' (vh s x) (u s))
        (D := fun x ξ => DmL s x (vh s x) ξ) hK (hmI s hs) (hδ s hs) (hΦ s)
        (fun x => hTay s hs x (vh s x) (mb ε s)) (fun x => hLip s hs x (vh s x) (mb ε s))
    have honb : ∀ s ∈ Icc 0 T, (t ≤ s ∧ s < t + ε) →
        |ψ s - φ s| ≤ N * K * (3 * δ + δ ^ 2) := by
      intro s hs hon
      have e : ψ s = ∑ x, mb ε s x * (fsm_lag M x (m s) (w x) (u s) -
          fsm_lag M x (m s) (vh s x) (u s)) + ∑ x, mb ε s x *
          (fsm_lag M x (mb ε s) (w x) (u s) - fsm_lag M x (m s) (w x) (u s)) -
          ∑ x, (mb ε s x - m s x) * Φ s x := by
        simp only [hψdef, sl_spike_on hon]
      rw [e]
      exact sl_on_bound (Lf := fun x m' => fsm_lag M x m' (w x) (u s))
        (G := fun x => fsm_lag M x (m s) (w x) (u s) - fsm_lag M x (m s) (vh s x) (u s))
        hK (hmI s hs) (hδ s hs) (hgap s hs) (hΦb s hs) (fun x => hLip s hs x (w x) (mb ε s))
    -- the terminal term
    have hTb : |∑ x, mb ε T x * M.h x (mb ε T) - ∑ x, m T x * M.h x (m T) -
        (mb ε T - m T) ⬝ᵥ u T| ≤ 2 * N * K * δ ^ 2 := by
      have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
      have e : ∑ x, mb ε T x * M.h x (mb ε T) - ∑ x, m T x * M.h x (m T) -
          (mb ε T - m T) ⬝ᵥ u T = ∑ x, mb ε T x * (M.h x (mb ε T) - M.h x (m T)) -
          ∑ x, (mb ε T x - m T x) * (∑ ξ, m T ξ * Dmh ξ x) := by
        simp only [dotProduct, Pi.sub_apply, huT, mul_add, mul_sub, sub_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [e]
      exact sl_off_bound (Lf := fun x m' => M.h x m') (D := Dmh) hK (hmI T hTT) (hδ T hTT)
        (fun ξ => rfl) (fun x => hTayh x (mb ε T)) (fun x => hLiph x (mb ε T))
    -- the three pieces of the integral
    have hsub : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → uIcc a b ⊆ uIcc 0 T := fun a b ha hab hb => by
      rw [uIcc_of_le hab, uIcc_of_le hT]
      exact Icc_subset_Icc ha hb
    have i1 : IntervalIntegrable ψ volume 0 t := hψi.mono_set (hsub 0 t le_rfl ht.1 ht.2.le)
    have i2 : IntervalIntegrable ψ volume t (t + ε) :=
      hψi.mono_set (hsub t (t + ε) ht.1 (by linarith) htε.le)
    have i3 : IntervalIntegrable ψ volume (t + ε) T :=
      hψi.mono_set (hsub (t + ε) T (by linarith [ht.1]) htε.le le_rfl)
    have iφ : IntervalIntegrable φ volume t (t + ε) :=
      hφi.mono_set (hsub t (t + ε) ht.1 (by linarith) htε.le)
    have hI1 : ‖∫ s in (0)..t, ψ s‖ ≤ 2 * N * K * δ ^ 2 * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [sl_ae_ne t] with s hst hs
      rw [uIoc_of_le ht.1] at hs
      rw [Real.norm_eq_abs]
      exact hoffb s ⟨hs.1.le, hs.2.trans ht.2.le⟩
        (fun h => hst (le_antisymm hs.2 h.1))
    have hI2 : ‖∫ s in t..t + ε, (ψ s - φ s)‖ ≤ N * K * (3 * δ + δ ^ 2) * |t + ε - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [sl_ae_ne (t + ε)] with s hst hs
      rw [uIoc_of_le (by linarith)] at hs
      rw [Real.norm_eq_abs]
      exact honb s ⟨ht.1.trans hs.1.le, hs.2.trans htε.le⟩
        ⟨hs.1.le, lt_of_le_of_ne hs.2 hst⟩
    have hI3 : ‖∫ s in (t + ε)..T, ψ s‖ ≤ 2 * N * K * δ ^ 2 * |T - (t + ε)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [sl_ae_ne T] with s _ hs
      rw [uIoc_of_le htε.le] at hs
      rw [Real.norm_eq_abs]
      exact hoffb s ⟨by linarith [hs.1, ht.1], hs.2⟩ (fun h => absurd h.2 (not_lt.2 hs.1.le))
    have hsplit : (∫ s in (0)..T, ψ s) = (∫ s in (0)..t, ψ s) + (∫ s in t..t + ε, ψ s) +
        ∫ s in (t + ε)..T, ψ s := by
      rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
        intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
    have hR : R ε = (∫ s in (0)..t, ψ s) + (∫ s in t..t + ε, (ψ s - φ s)) +
        (∫ s in (t + ε)..T, ψ s) + (∑ x, mb ε T x * M.h x (mb ε T) -
          ∑ x, m T x * M.h x (m T) - (mb ε T - m T) ⬝ᵥ u T) := by
      rw [hRdef]
      simp only
      rw [hid, hsplit, intervalIntegral.integral_sub i2 iφ]
      ring
    rw [hR]
    rw [Real.norm_eq_abs] at hI1 hI2 hI3
    rw [sub_zero, abs_of_nonneg ht.1] at hI1
    rw [show t + ε - t = ε by ring, abs_of_pos hε0] at hI2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T - (t + ε))] at hI3
    have hNK : 0 ≤ N * K := mul_nonneg hN0 hK
    have hfin : 2 * N * K * δ ^ 2 * t + N * K * (3 * δ + δ ^ 2) * ε +
        2 * N * K * δ ^ 2 * (T - (t + ε)) + 2 * N * K * δ ^ 2 + 2 * N * K * δ ^ 2 * ε =
        ε * g ε := by
      simp only [hgdef, hδdef]
      ring
    have hpos : 0 ≤ 2 * N * K * δ ^ 2 * ε := by positivity
    calc _ ≤ |∫ s in (0)..t, ψ s| + |∫ s in t..t + ε, (ψ s - φ s)| +
          |∫ s in (t + ε)..T, ψ s| + |∑ x, mb ε T x * M.h x (mb ε T) -
            ∑ x, m T x * M.h x (m T) - (mb ε T - m T) ⬝ᵥ u T| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact abs_add_le _ _
      _ ≤ 2 * N * K * δ ^ 2 * t + N * K * (3 * δ + δ ^ 2) * ε +
          2 * N * K * δ ^ 2 * (T - (t + ε)) + 2 * N * K * δ ^ 2 := by
          gcongr
      _ ≤ ε * g ε := by linarith
  -- the limit
  have hnhds : Ioo 0 ε₁ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₁0
  refine jg_spike_limit (r := R) hφc ?_ ?_ ?_
  · filter_upwards [hnhds] with ε hε
    exact hφi.mono_set (by
      have htε : t + ε ≤ T := by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]
      rw [uIcc_of_le (by linarith [hε.1] : t ≤ t + ε), uIcc_of_le hT]
      exact Icc_subset_Icc ht.1 htε)
  · filter_upwards [hnhds] with ε hε
    have := hopt ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    simp only [hRdef]
    linarith
  · refine squeeze_zero_norm' ?_ (?_ : Tendsto g (𝓝[>] 0) (𝓝 0))
    · filter_upwards [hnhds] with ε hε
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hε.1, div_le_iff₀ hε.1]
      have := hRb ε hε
      linarith
    · have hc : Continuous g := by rw [hgdef]; fun_prop
      have := hc.tendsto 0
      rw [hgdef] at this ⊢
      simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this

/-- BFY, p. 20 [level (a)]: **from the averaged inequality to pointwise minimality**: if
`∑_y m_y (L(y, m, w_y, q) − L(y, m, v̂_y, q)) ≥ 0` for `w = v̂` changed to `v` at the state `x`,
and `m_x > 0`, then `L(x, m, v, q) ≥ L(x, m, v̂_x, q)`. -/
theorem sl_pointwise [DecidableEq X] (M : fsm_Model X V) {m q : X → ℝ} {vh : X → V} {x : X}
    {v : V} (hpos : 0 < m x)
    (h : 0 ≤ ∑ y, m y * (fsm_lag M y m (Function.update vh x v y) q - fsm_lag M y m (vh y) q)) :
    fsm_lag M x m (vh x) q ≤ fsm_lag M x m v q := by
  rw [Finset.sum_eq_single x (fun y _ hy => by
      rw [Function.update_of_ne hy, sub_self, mul_zero])
    (fun hx => absurd (Finset.mem_univ x) hx), Function.update_self] at h
  have := (mul_nonneg_iff_of_pos_left hpos).1 h
  linarith


/-! ## Instances -/

/-- The one-state model with one action and zero costs: the trivial instance of `sl_spike_min`. -/
def sl_trivModel : fsm_Model Unit Unit where
  Q _ _ _ _ := 0
  f _ _ _ := 0
  h _ _ := 0
  rate_nonneg _ _ _ _ _ := le_rfl
  rate_sum _ _ _ := by simp

/-- In the trivial model the constant law `1` is the law of every feedback. -/
theorem sl_triv_isLaw (T : ℝ) (v : ℝ → Unit → Unit) :
    fsm_IsLaw sl_trivModel T (fun _ => 1) (fun _ _ => 1) v (fun _ _ => 1) := by
  refine ⟨rfl, fun s _ => ?_, fun _ _ _ => zero_le_one⟩
  convert hasDerivWithinAt_const s (Icc 0 T) (fun _ : Unit => (1 : ℝ)) using 1
  funext x
  simp [fsm_fpField, fsm_genPath, fsm_gen, vecMul, dotProduct, sl_trivModel]

/-- BFY, p. 20 [level (a)] (non-vacuity of `sl_spike_min`): all its hypotheses hold in the
one-state, one-action model with zero costs (`m = 1`, `u = 0`, `Φ = 0`, `B = LQ = K = 0`). -/
theorem sl_triv_spike_min {T t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ ∑ x : Unit, (fun _ _ => (1 : ℝ)) t x *
      (fsm_lag sl_trivModel x ((fun _ _ => (1 : ℝ)) t) () ((fun _ _ => (0 : ℝ)) t) -
        fsm_lag sl_trivModel x ((fun _ _ => (1 : ℝ)) t) () ((fun _ _ => (0 : ℝ)) t)) := by
  have hL : ∀ x m v q, fsm_lag sl_trivModel x m v q = 0 := fun x m v q => by
    simp [fsm_lag, sl_trivModel]
  have hsp : ∀ ε, sl_spike (X := Unit) (fun (_ : ℝ) (_ : Unit) => ()) (fun _ => ()) t ε =
      fun _ _ => () :=
    fun _ => Subsingleton.elim _ _
  have hrun : ∀ (mb : ℝ → Unit → ℝ) (v : ℝ → Unit → Unit) (p : ℝ → Unit → ℝ),
      fsm_runCost sl_trivModel mb v p = fun _ => 0 := fun _ _ _ => by
    funext s
    simp [fsm_runCost, sl_trivModel]
  refine sl_spike_min sl_trivModel (B := 0) (LQ := 0) (K := 0) (ε₀ := 1) ht one_pos
    (m₀ := fun _ => 1) ⟨fun _ => zero_le_one, by simp⟩ (vh := fun _ _ => ()) (w := fun _ => ())
    (m := fun _ _ => 1) (u := fun _ _ => 0) (Φ := fun _ _ => 0) (mb := fun _ _ _ => 1)
    (DmL := fun _ _ _ _ => 0) (Dmh := fun _ _ => 0) (sl_triv_isLaw T _)
    (fun s _ => by
      convert hasDerivWithinAt_const s (Icc 0 T) (fun _ : Unit => (0 : ℝ)) using 1
      funext x
      simp [hL])
    (fun _ _ => by simp) (fun _ => by simp [sl_trivModel])
    (fun ε _ => by rw [hsp]; exact sl_IsLaw.isRLaw _ (sl_triv_isLaw T _))
    (fun ε _ => le_of_eq (by rw [hsp])) le_rfl (fun _ _ _ _ => by simp [sl_trivModel]) le_rfl
    (fun _ _ _ _ _ => by simp [sl_trivModel]) le_rfl
    (fun _ _ _ _ _ => by simp [hL]) (fun _ _ _ _ _ => by simp [hL])
    (fun _ _ => by simp [sl_trivModel]) (fun _ _ => by simp [sl_trivModel])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [hL]) ?_ ?_ ?_ ?_ ?_
  · simp only [hL, sub_self, mul_zero, Finset.sum_const_zero]
    exact continuousWithinAt_const
  · simp only [hL, sub_self, mul_zero, Finset.sum_const_zero]
    exact intervalIntegrable_const
  · rw [hrun]
    exact intervalIntegrable_const
  · intro ε _
    rw [hrun]
    exact intervalIntegrable_const
  · intro ε _
    simp only [hL, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    exact intervalIntegrable_const

/-- The two-state model with no transitions and an effort cost `[v = false]`. -/
def sl_nullModel : fsm_Model (Fin 2) Bool where
  Q _ _ _ _ := 0
  f _ _ v := if v then 0 else 1
  h _ _ := 0
  rate_nonneg _ _ _ _ _ := le_rfl
  rate_sum _ _ _ := by simp

/-- BFY, p. 20 [level (a)] (correction 13): **the minimality holds only where `m > 0`**. In
`sl_nullModel` started at `m₀ = δ₀`, the feedback `v̂(x) = [x = 0]` (no effort at state `0`,
effort at the never visited state `1`) is an optimal mean field type control, but at the state
`1`, where `m₁ ≡ 0`, `v̂` does not minimise the Lagrangian: `L(1, m, true, q) < L(1, m, v̂_1, q)`
for every `q`. -/
theorem sl_null_state {T : ℝ} (hT : 0 ≤ T) :
    fsm_IsMFTC sl_nullModel T (fun x => if x = 0 then 1 else 0)
        (fun _ x => decide (x = 0)) (fun _ x => if x = 0 then 1 else 0) ∧
      ∀ t q, (fun (_ : ℝ) (x : Fin 2) => if x = 0 then (1 : ℝ) else 0) t 1 = 0 ∧
        fsm_lag sl_nullModel 1 ((fun _ x => if x = 0 then (1 : ℝ) else 0) t) true q <
          fsm_lag sl_nullModel 1 ((fun _ x => if x = 0 then (1 : ℝ) else 0) t)
            ((fun _ x => decide (x = 0)) t 1) q := by
  set m₀ : Fin 2 → ℝ := fun x => if x = 0 then 1 else 0 with hm₀
  have hlaw : ∀ v : ℝ → Fin 2 → Bool, fsm_IsLaw sl_nullModel T m₀ (fun _ => m₀) v (fun _ => m₀) :=
    fun v => ⟨rfl, fun s _ => by
      convert hasDerivWithinAt_const s (Icc 0 T) m₀ using 1
      funext x
      simp [fsm_fpField, fsm_genPath, fsm_gen, vecMul, dotProduct, sl_nullModel],
      fun _ _ x => by simp only [hm₀]; split_ifs <;> norm_num⟩
  have hc : ∀ (mb : ℝ → Fin 2 → ℝ) (v : ℝ → Fin 2 → Bool) x y,
      ContinuousOn (fun t => sl_nullModel.Q x (mb t) (v t x) y) (Icc 0 T) :=
    fun _ _ _ _ => continuousOn_const
  have hrun0 : fsm_runCost sl_nullModel (fun _ => m₀) (fun _ x => decide (x = 0)) (fun _ => m₀)
      = fun _ => 0 := by
    funext s
    simp [fsm_runCost, sl_nullModel, hm₀, Fin.sum_univ_two]
  refine ⟨⟨hlaw _, by rw [hrun0]; exact intervalIntegrable_const, fun v p hp hint => ?_⟩,
    fun t q => ⟨by simp [hm₀], by simp [fsm_lag, sl_nullModel]⟩⟩
  have heq : EqOn p (fun _ => m₀) (Icc 0 T) :=
    fsm_law_unique sl_nullModel (hc p v) hp
      ((hlaw v).of_rates_indep sl_nullModel (fun _ _ _ _ _ => rfl))
  have hpT : p T = m₀ := heq ⟨hT, le_rfl⟩
  have hh : ∀ x (m' : Fin 2 → ℝ), sl_nullModel.h x m' = 0 := fun _ _ => rfl
  simp only [fsm_cost, hrun0, hh, intervalIntegral.integral_zero, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine intervalIntegral.integral_nonneg hT fun s hs => ?_
  simp only [fsm_runCost]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.2.2 s hs x) (by
    simp only [sl_nullModel]
    split_ifs <;> norm_num)

end BFY.MeanFieldTypeControl
