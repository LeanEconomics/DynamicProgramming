/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMPerturbationTools.Ramsey
import HMPerturbationTools.LQ
import HMPerturbationTools.CertaintyEquivalence

/-!
# Problems of Chapter 2

HM, pp. 115–117.

* **Problem 2.1** (the saddle path by shooting): the analytic parts. The stationary solution of
  (P.2.1.1) for `u(C) = (C^{1−η} − 1)/(1 − η)`, `f(K) = K^α + (1 − δ)K`
  (`problem_2_1_steady_state`); the Jacobian (2.6) at that point, with `Δ > 1 + 1/β`
  (`problem_2_1_jacobian`); `K̄ = δ^{1/(α−1)}` is the capital stock with `f(K̄) = K̄`
  (`problem_2_1_Kbar`); and why the forward iteration cannot start at `(K, C)`: (P.2.1.1) maps
  the stationary point to itself (`problem_2_1_fixed`), so the iterates never leave it
  (`problem_2_1_stuck`). Items 2–3 (Schur factorisation, `g'(K)` from (2.9a)) are
  `ramsey_schur` and `ramsey_policy_linear`; the numerical wings (items 4–5) are computational.
* **Problem 2.2**: differentiating the policy identities twice gives the linear system
  `h'' + g'' = f''`, `a₂₁h'' + a₂₂g'' = b₂` with the printed `a₂₁`, `a₂₂`, `b₂`
  (`problem_2_2`).
* **Problem 2.3** (certainty equivalence, deterministic LQ): with `v(x) = xᵀPx`, `P` solving
  (2.19) and `R + βBᵀPB` negative definite, `u = −Fx` (2.18) attains
  `max_u {g(x, u) + βv(Ax + Bu)} = v(x)` uniquely (`problem_2_3_sufficient`); conversely, if
  `xᵀPx` solves the deterministic Bellman equation then `P` solves (2.19)
  (`problem_2_3_necessary`, by polarisation `lq_quad_ext`).
* **Problem 2.4** (derive (A.4.3)): the derivation by repeated differentiation of (2.31b) is
  not formalised (see `HMPerturbationTools.CertaintyEquivalence`); its step 3, "evaluate the
  expectational terms using (2.21d)", is `problem_2_4_expectation`: every term linear in
  `ε_{t+1}` has expectation zero.

**Correction (Problem 2.2).** The intermediate first-derivative system prints
`βu''(g(h(K)))f'(h(K))h'(K)g'(K)`; the last factor is `g'(h(K))` (the chain rule), which agrees
with `g'(K)` only at the stationary point. Differentiating the printed identity again would give
`a₂₂ = u''(1 − βf'h')`; the printed `a₂₂ = u''(1 − βf'(h')²)` is the correct one, and
`problem_2_2` proves the printed `a₂₁`, `a₂₂`, `b₂` from the correct identity.
-/

namespace HM.PerturbationTools

open Filter Topology Matrix

/-! ### Problem 2.1 -/

/-- **Problem 2.1**, item 1 (HM, p. 115): for `f(K) = K^α + (1 − δ)K` with `0 < α < 1`,
`0 ≤ δ ≤ 1`, `0 < β < 1`, the stationary solution of (P.2.1.1) is
`K = ((1/β − 1 + δ)/α)^{1/(α−1)}`, `C = K^α − δK`: it satisfies `1 = β(1 − δ + αK^{α−1})` (2.4b)
and `K = K^α + (1 − δ)K − C` (2.4a). -/
theorem problem_2_1_steady_state {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    let K := ((1 / β - 1 + δ) / α) ^ (1 / (α - 1))
    0 < K ∧ 1 = β * (1 - δ + α * K ^ (α - 1)) ∧ K = K ^ α + (1 - δ) * K - (K ^ α - δ * K) := by
  intro K
  have hx : 0 < (1 / β - 1 + δ) / α := by
    have : 1 < 1 / β := by rw [lt_div_iff₀ hβ0]; linarith
    positivity
  have hK : 0 < K := Real.rpow_pos_of_pos hx _
  have hKa : K ^ (α - 1) = (1 / β - 1 + δ) / α := by
    simp only [K]
    rw [← Real.rpow_mul hx.le, one_div_mul_cancel (by linarith : α - 1 ≠ 0), Real.rpow_one]
  refine ⟨hK, ?_, by ring⟩
  rw [hKa]
  field_simp
  ring

/-- **Problem 2.1**, item 1 (HM, p. 115): the Jacobian (2.6) at the stationary point for
`u'(C) = C^{−η}`, `u''(C) = −ηC^{−η−1}`, `f''(K) = α(α − 1)K^{α−2}`:
`βu'f''/u'' = βα(1 − α)K^{α−2}C/η`, so `Δ = 1 + 1/β + βα(1 − α)K^{α−2}C/η > 1 + 1/β`. -/
theorem problem_2_1_jacobian {α β η K C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hη : 0 < η) (hK : 0 < K) (hC : 0 < C) :
    ramseyDelta β (C ^ (-η)) (-η * C ^ (-η - 1)) (α * (α - 1) * K ^ (α - 2)) =
      1 + 1 / β + β * α * (1 - α) * K ^ (α - 2) * C / η ∧
      1 + 1 / β < ramseyDelta β (C ^ (-η)) (-η * C ^ (-η - 1)) (α * (α - 1) * K ^ (α - 2)) := by
  have hCe : C ^ (-η - 1) = C ^ (-η) / C := Real.rpow_sub_one hC.ne' _
  have hCp : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  have hKp : 0 < K ^ (α - 2) := Real.rpow_pos_of_pos hK _
  constructor
  · rw [ramseyDelta, hCe]
    field_simp
    ring
  · apply ramsey_delta_gt hβ hCp
    · rw [hCe]
      have : 0 < C ^ (-η) / C := div_pos hCp hC
      nlinarith
    · have : α * (α - 1) < 0 := mul_neg_of_pos_of_neg hα0 (by linarith)
      nlinarith

/-- **Problem 2.1**, item 4 (HM, p. 115): `K̄ = δ^{1/(α−1)}` (`0 < δ`, `α ≠ 1`) is the capital stock
at which zero consumption keeps capital constant: `K̄^α + (1 − δ)K̄ = K̄`. -/
theorem problem_2_1_Kbar {α δ : ℝ} (hα : α ≠ 1) (hδ : 0 < δ) :
    let Kb := δ ^ (1 / (α - 1))
    Kb ^ α + (1 - δ) * Kb = Kb := by
  intro Kb
  have hKb : 0 < Kb := Real.rpow_pos_of_pos hδ _
  have h1 : Kb ^ (α - 1) = δ := by
    simp only [Kb]
    rw [← Real.rpow_mul hδ.le, one_div_mul_cancel (sub_ne_zero.2 hα), Real.rpow_one]
  have h2 : Kb ^ α = δ * Kb := by
    rw [← h1, ← Real.rpow_add_one hKb.ne', sub_add_cancel]
  rw [h2]
  ring

/-- **Problem 2.1**, item 4 (HM, p. 115): "the iterations cannot start at `(K, C)`": if
`(K_t, C_t) = (K, C)` is the stationary point (`1 = β(1 − δ + αK^{α−1})`, `C = K^α − δK`) and
`(K_{t+1}, C_{t+1})` (with `C_{t+1} > 0`) satisfies (P.2.1.1), then
`(K_{t+1}, C_{t+1}) = (K, C)`. -/
theorem problem_2_1_fixed {α β δ η K C K1 C1 : ℝ} (hη : η ≠ 0) (hC : 0 < C) (hC1 : 0 < C1)
    (hss : 1 = β * (1 - δ + α * K ^ (α - 1))) (hCss : C = K ^ α - δ * K)
    (h1 : K1 = K ^ α + (1 - δ) * K - C)
    (h2 : 1 = β * (C1 / C) ^ (-η) * (1 - δ + α * K1 ^ (α - 1))) :
    K1 = K ∧ C1 = C := by
  have hK1 : K1 = K := by rw [h1, hCss]; ring
  refine ⟨hK1, ?_⟩
  rw [hK1] at h2
  have hq : (C1 / C) ^ (-η) = 1 := by
    rw [show β * (C1 / C) ^ (-η) * (1 - δ + α * K ^ (α - 1)) =
      (C1 / C) ^ (-η) * (β * (1 - δ + α * K ^ (α - 1))) by ring, ← hss, mul_one] at h2
    exact h2.symm
  have hr : 0 < C1 / C := div_pos hC1 hC
  have : C1 / C = 1 := by
    have h := congrArg (fun y => y ^ (-η)⁻¹) hq
    simp only [Real.one_rpow] at h
    rwa [← Real.rpow_mul hr.le, mul_inv_cancel₀ (neg_ne_zero.2 hη), Real.rpow_one] at h
  field_simp at this
  linarith

/-- **Problem 2.1**, item 4 (HM, p. 115): starting the forward iteration of (P.2.1.1) at the
stationary point keeps every iterate there, so it never traces the saddle path. -/
theorem problem_2_1_stuck {α β δ η K C : ℝ} (hη : η ≠ 0) (hC : 0 < C)
    (hss : 1 = β * (1 - δ + α * K ^ (α - 1))) (hCss : C = K ^ α - δ * K) {Kt Ct : ℕ → ℝ}
    (hpos : ∀ t, 0 < Ct t) (h0 : Kt 0 = K ∧ Ct 0 = C)
    (hK : ∀ t, Kt (t + 1) = Kt t ^ α + (1 - δ) * Kt t - Ct t)
    (hEu : ∀ t, 1 = β * (Ct (t + 1) / Ct t) ^ (-η) * (1 - δ + α * Kt (t + 1) ^ (α - 1)))
    (t : ℕ) : Kt t = K ∧ Ct t = C := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨hk, hc⟩ := ih
    have h1 := hK t
    have h2 := hEu t
    rw [hk, hc] at h1
    rw [hc] at h2
    exact problem_2_1_fixed hη hC (hpos _) hss hCss h1 h2

/-! ### Problem 2.2 -/

/-- **Problem 2.2** (HM, pp. 115–116): let `h` and `g` (the policies `K_{t+1} = h(K_t)`,
`C_t = g(K_t)`) satisfy `h(K) − f(K) + g(K) = 0` and `u'(g(K)) − βu'(g(h(K)))f'(h(K)) = 0` near
the stationary `K` (`h(K) = K`, `g(K) = C`). Differentiating twice at `K`:
`h'' + g'' = f''` and `a₂₁h'' + a₂₂g'' = b₂` with `a₂₁ = −β(u'f'' + u''f'g')`,
`a₂₂ = u''(1 − βf'(h')²)`, `b₂ = −u'''(g')²(1 − βf'(h')²) + β(h')²(u'f''' + 2u''f''g')`.
Here `fp, fpp = f', f''`, `up, upp = u', u''`, `h1f, g1f = h', g'`. -/
theorem problem_2_2 {h g f fp fpp up upp h1f g1f : ℝ → ℝ} {β K C h2 g2 f3 u3 : ℝ}
    (hhK : h K = K) (hgK : g K = C)
    (hh : ∀ k, HasDerivAt h (h1f k) k) (hg : ∀ k, HasDerivAt g (g1f k) k)
    (hf : ∀ k, HasDerivAt f (fp k) k) (hfp : ∀ k, HasDerivAt fp (fpp k) k)
    (hup : ∀ c, HasDerivAt up (upp c) c)
    (hh1 : HasDerivAt h1f h2 K) (hg1 : HasDerivAt g1f g2 K) (hfpp : HasDerivAt fpp f3 K)
    (hupp : HasDerivAt upp u3 C)
    (hE1 : ∀ᶠ k in 𝓝 K, h k - f k + g k = 0)
    (hE2 : ∀ᶠ k in 𝓝 K, up (g k) - β * up (g (h k)) * fp (h k) = 0) :
    h2 + g2 = fpp K ∧
      -β * (up C * fpp K + upp C * fp K * g1f K) * h2 +
          upp C * (1 - β * fp K * h1f K ^ 2) * g2 =
        -u3 * g1f K ^ 2 * (1 - β * fp K * h1f K ^ 2) +
          β * h1f K ^ 2 * (up C * f3 + 2 * upp C * fpp K * g1f K) := by
  -- first derivatives of the identities vanish near `K`
  have hE1' : ∀ᶠ k in 𝓝 K, h1f k - fp k + g1f k = 0 := by
    filter_upwards [hE1.eventually_nhds] with k hk
    exact (((hh k).sub (hf k)).add (hg k)).unique
      ((hasDerivAt_const k (0 : ℝ)).congr_of_eventuallyEq hk)
  have hD2 : ∀ k, HasDerivAt (fun k => up (g k) - β * up (g (h k)) * fp (h k))
      (upp (g k) * g1f k - β * (upp (g (h k)) * (g1f (h k) * h1f k) * fp (h k) +
        up (g (h k)) * (fpp (h k) * h1f k))) k := by
    intro k
    have a1 : HasDerivAt (fun k => up (g k)) (upp (g k) * g1f k) k := (hup (g k)).comp k (hg k)
    have a2 : HasDerivAt (fun k => g (h k)) (g1f (h k) * h1f k) k := (hg (h k)).comp k (hh k)
    have a3 : HasDerivAt (fun k => up (g (h k))) (upp (g (h k)) * (g1f (h k) * h1f k)) k :=
      (hup (g (h k))).comp k a2
    have a4 : HasDerivAt (fun k => fp (h k)) (fpp (h k) * h1f k) k := (hfp (h k)).comp k (hh k)
    exact HasDerivAt.congr_deriv (a1.sub ((a3.const_mul β).mul a4)) (by ring)
  have hE2' : ∀ᶠ k in 𝓝 K, upp (g k) * g1f k - β * (upp (g (h k)) * (g1f (h k) * h1f k) *
      fp (h k) + up (g (h k)) * (fpp (h k) * h1f k)) = 0 := by
    filter_upwards [hE2.eventually_nhds] with k hk
    exact (hD2 k).unique ((hasDerivAt_const k (0 : ℝ)).congr_of_eventuallyEq hk)
  constructor
  · have hd := (hh1.sub (hfp K)).add hg1
    have := hd.unique ((hasDerivAt_const K (0 : ℝ)).congr_of_eventuallyEq hE1')
    linarith
  · -- second derivative of the second identity at `K`
    have b1 : HasDerivAt (fun k => upp (g k)) (u3 * g1f K) K := by
      have : HasDerivAt upp u3 (g K) := by rw [hgK]; exact hupp
      exact this.comp K (hg K)
    have b2 : HasDerivAt (fun k => g (h k)) (g1f K * h1f K) K := by
      have : HasDerivAt g (g1f K) (h K) := by rw [hhK]; exact hg K
      exact this.comp K (hh K)
    have b3 : HasDerivAt (fun k => upp (g (h k))) (u3 * (g1f K * h1f K)) K := by
      have : HasDerivAt upp u3 (g (h K)) := by rw [hhK, hgK]; exact hupp
      exact this.comp K b2
    have b4 : HasDerivAt (fun k => g1f (h k)) (g2 * h1f K) K := by
      have : HasDerivAt g1f g2 (h K) := by rw [hhK]; exact hg1
      exact this.comp K (hh K)
    have b5 : HasDerivAt (fun k => fp (h k)) (fpp K * h1f K) K := by
      have : HasDerivAt fp (fpp K) (h K) := by rw [hhK]; exact hfp K
      exact this.comp K (hh K)
    have b6 : HasDerivAt (fun k => up (g (h k))) (upp C * (g1f K * h1f K)) K := by
      have : HasDerivAt up (upp C) (g (h K)) := by rw [hhK, hgK]; exact hup C
      exact this.comp K b2
    have b7 : HasDerivAt (fun k => fpp (h k)) (f3 * h1f K) K := by
      have : HasDerivAt fpp f3 (h K) := by rw [hhK]; exact hfpp
      exact this.comp K (hh K)
    have hd := (b1.mul hg1).sub ((((b3.mul (b4.mul hh1)).mul b5).add
      (b6.mul (b7.mul hh1))).const_mul β)
    have h0 := hd.unique ((hasDerivAt_const K (0 : ℝ)).congr_of_eventuallyEq hE2')
    simp only [hhK, hgK, Pi.mul_apply] at h0
    linear_combination h0

/-! ### Problem 2.3 -/

/-- Polarisation: symmetric matrices with the same quadratic form are equal. -/
theorem lq_quad_ext {X : Type*} [Fintype X] {M N : Matrix X X ℝ}
    (hM : Mᵀ = M) (hN : Nᵀ = N) (h : ∀ x, x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (N *ᵥ x)) : M = N := by
  classical
  have hq : ∀ x, x ⬝ᵥ ((M - N) *ᵥ x) = 0 := fun x => by
    rw [sub_mulVec, dotProduct_sub, h, sub_self]
  have hD : (M - N)ᵀ = M - N := by rw [transpose_sub, hM, hN]
  have hB : ∀ x y, y ⬝ᵥ ((M - N) *ᵥ x) = 0 := by
    intro x y
    have h1 := Miao.LinearQuadratic.SS.LQProblem.quad_add hD x y
    rw [hq, hq x, hq y] at h1
    linarith
  rw [← sub_eq_zero]
  ext i j
  have := hB (Pi.single j 1) (Pi.single i 1)
  simpa [dotProduct, mulVec, Pi.single_apply] using this

namespace LQModel

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq U] (M : LQModel X U)

/-- **Problem 2.3** (HM, p. 116), sufficiency: for the deterministic LQ problem, if `P` and `R`
are symmetric, `R + βBᵀPB` is negative definite and `P` solves (2.19), then
`v(x) = xᵀPx = max_u {g(x, u) + βv(Ax + Bu)}`, attained exactly at `u = −Fx` (2.18): the same
`F` and `P` as in the stochastic problem. -/
theorem problem_2_3_sufficient {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R)
    (hG : (-(M.lqG P)).PosDef) (hric : M.lqRiccati P = P) (hβ : M.β ≠ 1) (x : X → ℝ) :
    IsGreatest (Set.range fun u => M.lqReturn x u +
        M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u)))) (x ⬝ᵥ (P *ᵥ x)) ∧
      ∀ u, M.lqReturn x u + M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u))) =
        x ⬝ᵥ (P *ᵥ x) → u = -(M.lqF P *ᵥ x) := by
  obtain ⟨hstar, hmax⟩ := M.eq_2_18_2_19 hP hR hG hric hβ 0 x
  have hd : M.lqConst P 0 = 0 := by simp [lqConst]
  have hrhs : ∀ u, M.lqRHS P 0 (M.lqConst P 0) x u = M.lqReturn x u +
      M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u))) := fun u => by
    simp [lqRHS, hd]
  have hv : lqValue P (M.lqConst P 0) x = x ⬝ᵥ (P *ᵥ x) := by simp [lqValue, hd]
  simp only [hrhs, hv] at hstar hmax
  refine ⟨⟨⟨_, hstar⟩, ?_⟩, fun u hu => (hmax u).2 (hu.trans hstar.symm)⟩
  rintro _ ⟨u, rfl⟩
  exact hstar ▸ (hmax u).1

/-- **Problem 2.3** (HM, p. 116), necessity: if `Q`, `R`, `P` are symmetric, `R + βBᵀPB` is
negative definite and `v(x) = xᵀPx` solves the deterministic Bellman equation
`v(x) = max_u {g(x, u) + βv(Ax + Bu)}` for every `x`, then `P` solves the DARE (2.19). -/
theorem problem_2_3_necessary {P : Matrix X X ℝ} (hP : Pᵀ = P)
    (hQ : M.Qᵀ = M.Q) (hR : M.Rᵀ = M.R) (hG : (-(M.lqG P)).PosDef)
    (hbell : ∀ x, IsGreatest (Set.range fun u => M.lqReturn x u +
        M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u)))) (x ⬝ᵥ (P *ᵥ x))) :
    M.lqRiccati P = P := by
  have hGu : IsUnit (M.lqG P).det := by
    have := (hG.isUnit).neg
    rw [neg_neg] at this
    exact (isUnit_iff_isUnit_det _).1 this
  have hneg : ∀ w : U → ℝ, w ⬝ᵥ (M.lqG P *ᵥ w) ≤ 0 := by
    intro w
    have hpd := (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hG).2
    by_cases hw : w = 0
    · subst hw; simp
    · have := hpd hw
      rw [neg_mulVec, dotProduct_neg] at this
      linarith
  refine lq_quad_ext (M.lq_riccati_symm hQ hR hP) hP fun x => ?_
  have hsq := fun u => M.lq_complete_square hP hR hGu x u
  have hval : IsGreatest (Set.range fun u => M.lqReturn x u +
      M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u))))
      (x ⬝ᵥ (M.lqRiccati P *ᵥ x)) := by
    refine ⟨⟨-(M.lqF P *ᵥ x), ?_⟩, ?_⟩
    · simp only
      rw [hsq, neg_add_cancel, mulVec_zero, dotProduct_zero, add_zero]
    · rintro _ ⟨u, rfl⟩
      simp only
      rw [hsq]
      linarith [hneg (u + M.lqF P *ᵥ x)]
  exact (hval.unique (hbell x))

end LQModel

/-! ### Problem 2.4 -/

/-- **Problem 2.4**, step 3 (HM, p. 117): evaluating the expectational terms with (2.21d): for a
finitely supported shock with `E ε = 0`, every term `L(ε_{t+1})` linear in the shock has
expectation zero, `∑ₖ pₖ L(εₖ) = 0` (the terms carrying `Ω_r ε_{t+1}` in (A.4.1)–(A.4.3)). -/
theorem problem_2_4_expectation {nz K : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp0 : ∑ k, p k • e k = 0)
    (L : (Fin nz → ℝ) →ₗ[ℝ] V) : ∑ k, p k • L (e k) = 0 := by
  rw [show ∑ k, p k • L (e k) = L (∑ k, p k • e k) by rw [map_sum]; simp only [map_smul], hp0,
    map_zero]

end HM.PerturbationTools
