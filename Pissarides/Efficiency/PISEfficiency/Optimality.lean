/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISEfficiency.Planner
import AKMMContinuousTime.Mangasarian
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# §8.1: optimality of the planner's steady state (Mangasarian sufficiency)

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §8.1, pp. 184–185. The book states
that "the optimal path of unemployment and market tightness satisfies (8.2) and the Euler
conditions" (8.3)–(8.4). Mathlib has no Pontryagin principle, so necessity is not formalised;
instead the sufficiency of the Euler conditions is proved (decision 6 of the proposal).

After the change of control `v = θu` and state `n = 1 − u` (employment), the planner's problem
is `max ∫e^{−rt}[pn + z(1 − n) − pcv]dt` subject to `ṅ = m(1 − n, v) − λn`: the objective is
linear and the dynamics are jointly concave (the matching function is concave), so
Mangasarian's argument applies. AKMM's `mangasarian` covers `ẋ = G(t, x) − c` with a concave
utility of the control; it is generalised here to an objective `f(x, v)` and dynamics
`g(x, v)` with supporting-hyperplane (concavity) inequalities.

* `optimality_support`: a concave function on a convex subset of `ℝ²` with a Fréchet derivative
  `D` at `a` lies below its tangent plane: `f(b) ≤ f(a) + D(b − a)`.
* `optimality_euler`, `optimality_partials_pos`: Euler's theorem `D(x, y) = m(x, y)` for the
  constant-returns matching function, and `m_u, m_v > 0`.
* `optimality_cd_hasFDerivAt`: Cobb–Douglas matching is Fréchet differentiable on the orthant
  (so the differentiability hypotheses below are met).
* `optimality_mangasarian`: Mangasarian sufficiency for one state and one control.
* `optimality_book_coordinates`: in the variables `(u, v)`, with `θ = v/u`, `q = m(u, v)/v`
  and `η = u m_u/m`, `m_v = (1 − η)q`, `m_u = ηθq`, and (8.5) is the stationary costate equation
  `(r + λ + m_u)pc = (p − z)m_v`.
* `optimality_steady_state`: the steady state `(u, θ)` solving (8.2) and (8.5) is
  catching-up optimal against every feasible path from the same initial unemployment.
-/

namespace Pissarides.Efficiency

open Filter Topology Miao.SearchAndMatching MeasureTheory

/-- Pissarides, §8.1, p. 184 (concavity of the planner's problem): a concave function on a
convex set `S ⊆ ℝ²` with Fréchet derivative `D` at `a ∈ S` lies below its tangent plane at every
`b ∈ S`, `f(b) ≤ f(a) + D(b − a)`. -/
theorem optimality_support {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    (hf : ConcaveOn ℝ S f) {a b : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S) (hD : HasFDerivAt f D a) :
    f b ≤ f a + D (b - a) := by
  set φ : ℝ → ℝ := fun t ↦ f (a + t • (b - a)) with hφdef
  have hpath : HasDerivAt (fun t : ℝ ↦ a + t • (b - a)) (b - a) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (b - a)).const_add a
  have hD' : HasFDerivAt f D (a + (0 : ℝ) • (b - a)) := by simpa using hD
  have hφ : HasDerivAt φ (D (b - a)) 0 := hD'.comp_hasDerivAt (0 : ℝ) hpath
  have hlim := hφ.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f b - f a ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hc := hf.2 ha hb (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
    have e : (1 - t) • a + t • b = a + t • (b - a) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [e] at hc
    simp only [φ, zero_add, zero_smul, add_zero, smul_eq_mul] at hc ⊢
    rw [le_inv_mul_iff₀ ht0]
    linarith
  have := ge_of_tendsto hlim hev
  linarith

/-- A continuous linear functional on `ℝ²` is `D(a, b) = aD(1, 0) + bD(0, 1)`. -/
theorem optimality_clm_apply (D : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    D (a, b) = a * D (1, 0) + b * D (0, 1) := by
  have e : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Pissarides, p. 185 ("Because of the assumption of constant returns in the job-matching
technology"): Euler's theorem. If the matching function `m` has Fréchet derivative `D` at
`(x, y)` in the open orthant, then `D(x, y) = x m_x + y m_y = m(x, y)`. -/
theorem optimality_euler (MF : DMMatchingFn) {x y : ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} (hx : 0 < x)
    (hy : 0 < y) (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (x, y)) :
    D (x, y) = MF.M x y := by
  have hpath : HasDerivAt (fun t : ℝ ↦ (t * x, t * y)) (x, y) 1 := by
    have h1 := (hasDerivAt_id' (1 : ℝ)).mul_const x
    have h2 := (hasDerivAt_id' (1 : ℝ)).mul_const y
    simpa using h1.prodMk h2
  have hD' : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D
      ((fun t : ℝ ↦ (t * x, t * y)) 1) := by simpa using hD
  have h1 := hD'.comp_hasDerivAt 1 hpath
  have h2 : HasDerivAt (fun t : ℝ ↦ t * MF.M x y) (1 * MF.M x y) 1 :=
    (hasDerivAt_id' 1).mul_const _
  have heq : ((fun w : ℝ × ℝ ↦ MF.M w.1 w.2) ∘ fun t : ℝ ↦ (t * x, t * y)) =ᶠ[𝓝 1]
      fun t ↦ t * MF.M x y := by
    filter_upwards [Ioi_mem_nhds one_pos] with t ht
    simp only [Function.comp_apply]
    exact MF.homog t x y ht hx hy
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa using this

/-- Pissarides, p. 185: the partial derivatives of the matching function are positive,
`m_u = D(1, 0) > 0` and `m_v = D(0, 1) > 0` (monotonicity and concavity). -/
theorem optimality_partials_pos (MF : DMMatchingFn) {x y : ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    (hx : 0 < x) (hy : 0 < y) (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (x, y)) :
    0 < D (1, 0) ∧ 0 < D (0, 1) := by
  have hmem : ∀ a b : ℝ, 0 < a → 0 < b → ((a, b) : ℝ × ℝ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    fun a b ha hb ↦ ⟨ha, hb⟩
  have h1 := optimality_support MF.concave (hmem x y hx hy) (hmem (x + 1) y (by linarith) hy) hD
  have h2 := optimality_support MF.concave (hmem x y hx hy) (hmem x (y + 1) hx (by linarith)) hD
  have e1 : ((x + 1, y) : ℝ × ℝ) - (x, y) = (1, 0) := by ext <;> simp
  have e2 : ((x, y + 1) : ℝ × ℝ) - (x, y) = (0, 1) := by ext <;> simp
  rw [e1] at h1
  rw [e2] at h2
  have m1 := MF.mono_u x (x + 1) y hx (by linarith) hy
  have m2 := MF.mono_v x y (y + 1) hx hy (by linarith)
  constructor <;> linarith

/-- Pissarides, (8.8), p. 185: the Cobb–Douglas matching function `m₀u^αv^{1−α}` is Fréchet
differentiable at every point of the open orthant. -/
theorem optimality_cd_hasFDerivAt {m₀ α : ℝ} (hm : 0 < m₀) (hα0 : 0 < α) (hα1 : α < 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun w : ℝ × ℝ ↦ (dm_cdMatching m₀ α hm hα0 hα1).M w.1 w.2) D (x, y) := by
  have h1 : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) _ (x, y) := hasFDerivAt_fst (𝕜 := ℝ)
  have h2 : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) _ (x, y) := hasFDerivAt_snd (𝕜 := ℝ)
  exact ⟨_, ((h1.rpow_const (p := α) (Or.inl hx.ne')).const_mul m₀).mul
    (h2.rpow_const (p := 1 - α) (Or.inl hy.ne'))⟩

/-- Pissarides, §8.1, pp. 184–185 (decision 6): **Mangasarian sufficiency** for
`max ∫e^{−rt}f(x, v)dt` subject to `ẋ = g(x, v)`. Let the candidate `(x, v)` and costate
`μ ≥ 0` satisfy the state equation, the costate equation
`μ̇ = −(e^{−rt}f_x + μg_x)` and the first-order condition `e^{−rt}f_v + μg_v = 0`. If the
competitor `(x′, v′)` starts at the same state, satisfies the state equation, and `f`, `g` lie
below their tangent planes at the candidate (concavity), then for every `T ≥ 0`
`∫_0^T e^{−rt}f(x′, v′) ≤ ∫_0^T e^{−rt}f(x, v) + μ(T)(x(T) − x′(T))`. -/
theorem optimality_mangasarian {r : ℝ} {f g fx fv gx gv : ℝ → ℝ → ℝ} {x v μ x' v' : ℝ → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (g (x t) (v t)) t)
    (hμ : ∀ t, 0 ≤ t → HasDerivAt μ
      (-(Real.exp (-r * t) * fx (x t) (v t) + μ t * gx (x t) (v t))) t)
    (hfoc : ∀ t, 0 ≤ t → Real.exp (-r * t) * fv (x t) (v t) + μ t * gv (x t) (v t) = 0)
    (hμ0 : ∀ t, 0 ≤ t → 0 ≤ μ t)
    (hx' : ∀ t, 0 ≤ t → HasDerivAt x' (g (x' t) (v' t)) t) (h0 : x' 0 = x 0)
    (hf : ∀ t, 0 ≤ t → f (x' t) (v' t) ≤ f (x t) (v t) + fx (x t) (v t) * (x' t - x t) +
      fv (x t) (v t) * (v' t - v t))
    (hg : ∀ t, 0 ≤ t → g (x' t) (v' t) ≤ g (x t) (v t) + gx (x t) (v t) * (x' t - x t) +
      gv (x t) (v t) * (v' t - v t))
    (hc : ContinuousOn (fun t ↦ f (x t) (v t)) (Set.Ici 0))
    (hc' : ContinuousOn (fun t ↦ f (x' t) (v' t)) (Set.Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f (x' t) (v' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f (x t) (v t)) + μ T * (x T - x' T) := by
  have hE : Continuous fun t : ℝ ↦ Real.exp (-r * t) := by fun_prop
  have huc : ContinuousOn (fun t ↦ Real.exp (-r * t) * f (x t) (v t)) (Set.Ici 0) :=
    hE.continuousOn.mul hc
  have huc' : ContinuousOn (fun t ↦ Real.exp (-r * t) * f (x' t) (v' t)) (Set.Ici 0) :=
    hE.continuousOn.mul hc'
  set F : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * f (x' t) (v' t) -
    Real.exp (-r * t) * f (x t) (v t) with hFdef
  have hF : ContinuousOn F (Set.Ici 0) := huc'.sub huc
  have hsub : ∀ s : ℝ, 0 ≤ s → Set.uIcc 0 s ⊆ Set.Ici 0 := fun s hs ↦ by
    rw [Set.uIcc_of_le hs]
    exact Set.Icc_subset_Ici_self
  have hint : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable F volume 0 s := fun s hs ↦
    (hF.mono (hsub s hs)).intervalIntegrable
  set Φ : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..t, F s) + μ t * (x' t - x t) with hΦdef
  have hD : ∀ t, 0 < t → HasDerivAt Φ (F t +
      (-(Real.exp (-r * t) * fx (x t) (v t) + μ t * gx (x t) (v t)) * (x' t - x t) +
        μ t * (g (x' t) (v' t) - g (x t) (v t)))) t := by
    intro t ht
    have hFo : ContinuousOn F (Set.Ioi 0) := hF.mono Set.Ioi_subset_Ici_self
    have h1 := intervalIntegral.integral_hasDerivAt_right (hint t ht.le)
      (hFo.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hFo.continuousAt (Ioi_mem_nhds ht))
    exact h1.add ((hμ t ht.le).mul ((hx' t ht.le).sub (hx t ht.le)))
  have hneg : ∀ t, 0 < t → F t +
      (-(Real.exp (-r * t) * fx (x t) (v t) + μ t * gx (x t) (v t)) * (x' t - x t) +
        μ t * (g (x' t) (v' t) - g (x t) (v t))) ≤ 0 := by
    intro t ht
    have hE0 := (Real.exp_pos (-r * t)).le
    have h1 := mul_le_mul_of_nonneg_left (hf t ht.le) hE0
    have h2 := mul_le_mul_of_nonneg_left (hg t ht.le) (hμ0 t ht.le)
    have h3 := congrArg (· * (v' t - v t)) (hfoc t ht.le)
    simp only [zero_mul] at h3
    simp only [hFdef]
    nlinarith
  have hanti : AntitoneOn Φ (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · have hprim := intervalIntegral.continuousOn_primitive_interval' (hint T hT)
        (Set.left_mem_uIcc (a := (0 : ℝ)) (b := T))
      rw [Set.uIcc_of_le hT] at hprim
      refine hprim.add fun t ht ↦ ?_
      exact (((hμ t ht.1).mul ((hx' t ht.1).sub (hx t ht.1))).continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hD t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hD t ht.1).deriv]
      exact hneg t ht.1
  have hle := hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  simp only [Φ, intervalIntegral.integral_same, zero_add, h0, sub_self, mul_zero] at hle
  have hsplit : ∫ s in (0 : ℝ)..T, F s =
      (∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f (x' t) (v' t)) -
        ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f (x t) (v t) :=
    intervalIntegral.integral_sub ((huc'.mono (hsub T hT)).intervalIntegrable)
      ((huc.mono (hsub T hT)).intervalIntegrable)
  rw [hsplit] at hle
  linarith

/-- Pissarides, (8.3)–(8.5), pp. 184–185, in the variables `(u, v)`: with `θ = v/u`,
`q = q(θ) = m(u, v)/v` and `η = u m_u/m(u, v)` (the elasticity of `m` with respect to `u`,
equal to `η(θ)` by `planner_eta_elasticity`), Euler's theorem gives `m_v = (1 − η)q` and
`m_u = ηθq`, and (8.5) is equivalent to the stationary costate equation
`(r + λ + m_u)pc = (p − z)m_v`. -/
theorem optimality_book_coordinates (MF : DMMatchingFn) {D : ℝ × ℝ →L[ℝ] ℝ}
    {r p z c lam u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (u, v)) :
    let η := u * D (1, 0) / MF.M u v
    D (0, 1) = (1 - η) * dm_q MF (v / u) ∧ D (1, 0) = η * (v / u) * dm_q MF (v / u) ∧
      (LaborMarket.equilibrium_gap (dm_q MF) r lam η p z (p * c) (v / u) = 0 ↔
        (r + lam + D (1, 0)) * (p * c) = (p - z) * D (0, 1)) := by
  intro η
  have hM : 0 < MF.M u v := MF.pos u v hu hv
  have hq : dm_q MF (v / u) = MF.M u v / v := ((eq_18_1 MF hu hv).1).symm
  have he := optimality_euler MF hu hv hD
  rw [optimality_clm_apply] at he
  have hq0 : 0 < dm_q MF (v / u) := by rw [hq]; positivity
  have h01 : D (0, 1) = (1 - η) * dm_q MF (v / u) := by
    simp only [η]
    rw [hq]
    field_simp
    linarith
  have h10 : D (1, 0) = η * (v / u) * dm_q MF (v / u) := by
    simp only [η]
    rw [hq]
    field_simp
  refine ⟨h01, h10, ?_⟩
  clear_value η
  unfold LaborMarket.equilibrium_gap
  rw [h01, h10]
  generalize dm_q MF (v / u) = q at *
  generalize v / u = θ at *
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

/-- Pissarides, §8.1, pp. 184–185 (decision 6): **the planner's steady state is optimal**. Let
`(u, v)`, `0 < u < 1`, `v > 0`, be a steady state of (8.2), `λ(1 − u) = m(u, v)`, at which
`θ = v/u` solves (8.5) (with `η = u m_u/m`, see `optimality_book_coordinates`), and let `m` be
differentiable at `(u, v)`. Then for every feasible path `(n′, v′)` of employment and vacancies
from employment `1 − u` (`ṅ′ = m(1 − n′, v′) − λn′`, `0 < n′ < 1`, `v′ > 0` continuous), the
welfare (8.1) of the competitor over `[0, T]` is eventually at most that of the steady state
plus any `δ > 0` (catching-up optimality). -/
theorem optimality_steady_state (MF : DMMatchingFn) {D : ℝ × ℝ →L[ℝ] ℝ} {r p z c lam u v : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hc : 0 < c) (hu0 : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (u, v))
    (hflow : lam * (1 - u) = MF.M u v)
    (h85 : LaborMarket.equilibrium_gap (dm_q MF) r lam (u * D (1, 0) / MF.M u v) p z (p * c)
      (v / u) = 0)
    {n' v' : ℝ → ℝ}
    (hn' : ∀ t, 0 ≤ t → HasDerivAt n' (MF.M (1 - n' t) (v' t) - lam * n' t) t)
    (hn'0 : n' 0 = 1 - u) (hn'b : ∀ t, 0 ≤ t → 0 < n' t ∧ n' t < 1)
    (hv'0 : ∀ t, 0 ≤ t → 0 < v' t) (hv'c : ContinuousOn v' (Set.Ici 0)) :
    ∀ δ > 0, ∀ᶠ T in atTop,
      ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * (p * n' t + z * (1 - n' t) - p * c * v' t) ≤
        (∫ t in (0 : ℝ)..T, Real.exp (-r * t) * (p * (1 - u) + z * u - p * c * v)) + δ := by
  obtain ⟨-, -, hiff⟩ := optimality_book_coordinates (r := r) (p := p) (z := z) (c := c)
    (lam := lam) MF hu0 hv hD
  have hss := hiff.mp h85
  obtain ⟨h10, h01⟩ := optimality_partials_pos MF hu0 hv hD
  set mbar := p * c / D (0, 1) with hmbar
  have hmbar0 : 0 ≤ mbar := by positivity
  -- the problem in Mangasarian form
  set f : ℝ → ℝ → ℝ := fun n w ↦ p * n + z * (1 - n) - p * c * w with hfdef
  set g : ℝ → ℝ → ℝ := fun n w ↦ MF.M (1 - n) w - lam * n with hgdef
  set μ : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * mbar with hμdef
  have key : ∀ T, 0 ≤ T →
      ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f (n' t) (v' t) ≤
        (∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f ((fun _ ↦ 1 - u) t) ((fun _ ↦ v) t)) +
          μ T * ((fun _ : ℝ ↦ 1 - u) T - n' T) := by
    intro T hT
    refine optimality_mangasarian (f := f) (g := g) (fx := fun _ _ ↦ p - z)
      (fv := fun _ _ ↦ -(p * c)) (gx := fun _ _ ↦ -D (1, 0) - lam) (gv := fun _ _ ↦ D (0, 1))
      (μ := μ) ?_ ?_ ?_ ?_ hn' ?_ ?_ ?_ ?_ ?_ hT
    · intro t _
      have : g (1 - u) v = 0 := by simp only [hgdef, sub_sub_cancel]; linarith
      rw [this]
      exact hasDerivAt_const t _
    · intro t _
      have h := ((hasDerivAt_id' t).const_mul (-r)).exp.mul_const mbar
      convert h using 1
      simp only [hμdef, hmbar]
      generalize Real.exp (-r * t) = E
      field_simp
      linear_combination E * hss
    · intro t _
      simp only [hμdef, hmbar]
      field_simp
      ring
    · intro t _
      exact mul_nonneg (Real.exp_pos _).le hmbar0
    · rw [hn'0]
    · intro t _
      simp only [hfdef]
      linarith
    · intro t ht
      obtain ⟨hn1, hn2⟩ := hn'b t ht
      have hs := optimality_support MF.concave (a := (u, v)) (b := (1 - n' t, v' t))
        ⟨hu0, hv⟩ ⟨by simp only [Set.mem_Ioi]; linarith, hv'0 t ht⟩ hD
      have e : ((1 - n' t, v' t) : ℝ × ℝ) - (u, v) = (1 - n' t - u, v' t - v) := by
        ext <;> simp
      rw [e, optimality_clm_apply] at hs
      simp only [hgdef, sub_sub_cancel]
      nlinarith
    · simp only [hfdef]
      exact continuousOn_const
    · have hn'c : ContinuousOn n' (Set.Ici 0) := fun t ht ↦
        (hn' t ht).continuousAt.continuousWithinAt
      simp only [hfdef]
      exact ((continuousOn_const.mul hn'c).add
        (continuousOn_const.mul (continuousOn_const.sub hn'c))).sub
        (continuousOn_const.mul hv'c)
  intro δ hδ
  have hlim : Tendsto (fun T ↦ Real.exp (-r * T) * mbar) atTop (𝓝 0) := by
    simpa using (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hr).mul_const mbar
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), eventually_ge_atTop (0 : ℝ)] with T h1 h2
  have hk := key T h2
  obtain ⟨hn1, -⟩ := hn'b T h2
  have hterm : μ T * ((fun _ : ℝ ↦ 1 - u) T - n' T) ≤ δ := by
    have hE0 : 0 ≤ Real.exp (-r * T) * mbar := mul_nonneg (Real.exp_pos _).le hmbar0
    simp only [hμdef]
    nlinarith
  simp only [hfdef, sub_sub_cancel] at hk hterm
  linarith

end Pissarides.Efficiency
