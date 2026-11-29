/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferenceEquations.LinearStability
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Nonlinear difference equations: local asymptotic stability

HM, §16.2.2, pp. 851–854, for `x_t = f(x_{t−1})` (16.4) on `ℝⁿ` with a fixed point `x* = f(x*)`.

* `IsFixedPoint`, `IsHyperbolic` (no eigenvalue of the Jacobian on the unit circle),
  `IsLocAsympStable`, the basin `basinOf`, and the local stable and unstable manifolds
  `wsLoc` and `wuLoc` (pp. 852–853, with `f⁻¹` given as a map `g`).
* **(16.5)** (`eq_16_5`): the linear approximation `f(x* + h) = x* + J(x*)h + o(‖h‖)`.
* **Local asymptotic stability** (p. 852, the consequence the book draws from Theorem 16.2.2):
  if `f` is differentiable at `x*` with Jacobian `J` and every eigenvalue of `J` lies inside the
  unit circle, then for every `ε > 0` there is `δ > 0` such that every orbit starting within `δ`
  of `x*` stays within `ε` and converges to `x*` (`local_stable_of_jacobian`); so `x*` is locally
  asymptotically stable (`isLocAsympStable_of_jacobian`) and the local stable manifold of any
  ball around `x*` contains a smaller ball (`ball_subset_wsLoc`). This is proved directly (an
  iterate `f^m` contracts near `x*`), without Hartman–Grobman, and needs neither a `C¹` map nor
  a diffeomorphism.
* `wuLoc_eq_wsLoc_inv`: the local unstable manifold of `f` is the local stable manifold of `f⁻¹`.

Theorem 16.2.2 (Hartman–Grobman) and Theorem 16.2.3 (the stable manifold theorem) are beyond the
text and deferred.
-/

namespace HM.DifferenceEquations

open Filter Topology Matrix Metric
open scoped Matrix

variable {X : Type*} [MetricSpace X]

/-- A sequence converges if each of its `m` residue-class subsequences converges to the same
limit. -/
theorem tendsto_of_residues {u : ℕ → X} {L : X} {m : ℕ} (hm : 0 < m)
    (h : ∀ r < m, Tendsto (fun q => u (m * q + r)) atTop (𝓝 L)) : Tendsto u atTop (𝓝 L) := by
  rw [tendsto_def]
  intro s hs
  have hall : ∀ᶠ q in atTop, ∀ r : Fin m, u (m * q + r) ∈ s :=
    eventually_all.2 fun r => h r r.2 hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  rw [mem_atTop_sets]
  refine ⟨m * N, fun n hn => ?_⟩
  have hq : N ≤ n / m := (Nat.le_div_iff_mul_le hm).2 (by rw [mul_comm]; exact hn)
  have := hN (n / m) hq ⟨n % m, Nat.mod_lt n hm⟩
  rw [Nat.div_add_mod] at this
  exact this

/-- HM, p. 851: `x*` is a fixed point (rest point, stationary equilibrium) of `f`. -/
def IsFixedPoint (f : X → X) (xs : X) : Prop := f xs = xs

/-- HM, p. 852: the fixed point `x*` is **locally asymptotically stable**: for all `x₀`
sufficiently close to `x*`, `f^t(x₀) → x*`. -/
def IsLocAsympStable (f : X → X) (xs : X) : Prop :=
  ∃ δ > 0, ∀ x, dist x xs < δ → Tendsto (fun t => f^[t] x) atTop (𝓝 xs)

/-- HM, p. 855: the **basin** of `x*`, the initial points whose orbits converge to `x*` (the book
writes the set of orbits, `{x_t | lim x_t = x*}`). -/
def basinOf (f : X → X) (xs : X) : Set X := {x | Tendsto (fun t => f^[t] x) atTop (𝓝 xs)}

/-- HM, p. 853: the **local stable manifold** `Wˢ_loc(x*)` relative to `U`: the points of `U`
whose orbits stay in `U` and converge to `x*`. -/
def wsLoc (f : X → X) (U : Set X) (xs : X) : Set X :=
  {x | x ∈ U ∧ Tendsto (fun t => f^[t] x) atTop (𝓝 xs) ∧ ∀ t, f^[t] x ∈ U}

/-- HM, p. 853: the **local unstable manifold** `Wᵘ_loc(x*)` relative to `U`, for an invertible
`f` with inverse `g`: the points of `U` whose backward orbits `f^{−t}(x) = gᵗ(x)` stay in `U` and
converge to `x*`. -/
def wuLoc (g : X → X) (U : Set X) (xs : X) : Set X :=
  {x | x ∈ U ∧ Tendsto (fun t => g^[t] x) atTop (𝓝 xs) ∧ ∀ t, g^[t] x ∈ U}

/-- HM, p. 853: the local unstable manifold of `f` is the local stable manifold of `f⁻¹`. -/
theorem wuLoc_eq_wsLoc_inv (g : X → X) (U : Set X) (xs : X) : wuLoc g U xs = wsLoc g U xs :=
  rfl

/-- The fixed point lies on its local stable manifold whenever `x* ∈ U`. -/
theorem fixed_mem_wsLoc {f : X → X} {U : Set X} {xs : X} (hfix : IsFixedPoint f xs)
    (hU : xs ∈ U) : xs ∈ wsLoc f U xs := by
  have : ∀ t, f^[t] xs = xs := fun t => Function.iterate_fixed hfix t
  refine ⟨hU, ?_, fun t => by rw [this]; exact hU⟩
  simp only [this]
  exact tendsto_const_nhds

/-- The local stable manifold lies in the basin. -/
theorem wsLoc_subset_basin (f : X → X) (U : Set X) (xs : X) : wsLoc f U xs ⊆ basinOf f xs :=
  fun _ hx => hx.2.1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- HM, p. 852: `x*` is a **hyperbolic** fixed point if the Jacobian `J(x*)` has no eigenvalue on
the unit circle. -/
def IsHyperbolic (J : Matrix ι ι ℝ) : Prop :=
  ∀ μ : ℂ, (J.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ ≠ 1

/-- A matrix whose eigenvalues all lie inside the unit circle is hyperbolic. -/
theorem isHyperbolic_of_stable (J : Matrix ι ι ℝ)
    (hJ : ∀ μ : ℂ, (J.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) : IsHyperbolic J :=
  fun μ hμ => (hJ μ hμ).ne

omit [DecidableEq ι] in
/-- **(16.5)** (HM, p. 852): the linear approximation of `f` at the fixed point,
`f(x* + h) = x* + J(x*)h + o(‖h‖)`, when `f` is differentiable at `x*` with Jacobian `J`. -/
theorem eq_16_5 (f : (ι → ℝ) → ι → ℝ) (xs : ι → ℝ) (hfix : f xs = xs)
    (L : (ι → ℝ) →L[ℝ] ι → ℝ) (J : Matrix ι ι ℝ) (hL : ∀ v, L v = J *ᵥ v)
    (hf : HasFDerivAt f L xs) :
    (fun h => f (xs + h) - xs - J *ᵥ h) =o[𝓝 0] fun h => h := by
  have h1 := hf.isLittleO
  have hc : Tendsto (fun h : ι → ℝ => xs + h) (𝓝 0) (𝓝 xs) := by
    simpa using (tendsto_const_nhds (x := xs)).add (tendsto_id (x := 𝓝 (0 : ι → ℝ)))
  have h2 := h1.comp_tendsto hc
  refine h2.congr (fun h => ?_) (fun h => ?_)
  · simp [hfix, hL]
  · simp

/-- The `m`-th power of the derivative acts as `Jᵐ`. -/
theorem clm_pow_apply (L : (ι → ℝ) →L[ℝ] ι → ℝ) (J : Matrix ι ι ℝ) (hL : ∀ v, L v = J *ᵥ v)
    (m : ℕ) (v : ι → ℝ) : (L ^ m) v = (J ^ m) *ᵥ v := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    change (L ^ m) (L v) = _
    rw [ih, hL, mulVec_mulVec, pow_succ]

/-- HM, p. 852: **local asymptotic stability from the eigenvalues of the Jacobian.** If `f` is
differentiable at the fixed point `x*` with Jacobian `J` whose eigenvalues all lie inside the unit
circle, then for every `ε > 0` there is `δ ∈ (0, ε]` such that every orbit starting within `δ` of
`x*` stays within `ε` of `x*` and converges to `x*`. -/
theorem local_stable_of_jacobian (f : (ι → ℝ) → ι → ℝ) (xs : ι → ℝ) (hfix : f xs = xs)
    (L : (ι → ℝ) →L[ℝ] ι → ℝ) (J : Matrix ι ι ℝ) (hL : ∀ v, L v = J *ᵥ v)
    (hf : HasFDerivAt f L xs)
    (hJ : ∀ μ : ℂ, (J.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ x, dist x xs < δ →
      (∀ t, f^[t] x ∈ ball xs ε) ∧ Tendsto (fun t => f^[t] x) atTop (𝓝 xs) := by
  -- geometric decay of `Jᵏ`
  obtain ⟨K, a, ha0, ha1, hK0, hK⟩ := Miao.DifferenceEquations.hasGeomDecay_of_isStableMatrix J
    ((Miao.DifferenceEquations.isStableMatrix_iff_roots J).2 hJ)
  -- an `m ≥ 1` with `K aᵐ ≤ 1/4`
  have hlim : Tendsto (fun m : ℕ => K * a ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul K
  obtain ⟨m, hm, hm1⟩ := ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
    (eventually_ge_atTop 1)).exists
  have hmpos : 0 < m := hm1
  have hfixm : ∀ r, f^[r] xs = xs := fun r => Function.iterate_fixed hfix r
  -- `f^m` has derivative `Jᵐ` at `x*`
  have hfm := hf.iterate hfix m
  have hlo := hfm.isLittleO.def (show (0 : ℝ) < 1 / 4 by norm_num)
  have hcontr : ∀ᶠ x in 𝓝 xs, ‖f^[m] x - xs‖ ≤ 1 / 2 * ‖x - xs‖ := by
    filter_upwards [hlo] with x hx
    rw [hfixm m, clm_pow_apply L J hL] at hx
    have hJm := hK m (x - xs)
    have hKm : K * a ^ m * ‖x - xs‖ ≤ 1 / 4 * ‖x - xs‖ :=
      mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)
    calc ‖f^[m] x - xs‖ = ‖(f^[m] x - xs - (J ^ m) *ᵥ (x - xs)) + (J ^ m) *ᵥ (x - xs)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖f^[m] x - xs - (J ^ m) *ᵥ (x - xs)‖ + ‖(J ^ m) *ᵥ (x - xs)‖ := norm_add_le _ _
      _ ≤ 1 / 2 * ‖x - xs‖ := by linarith
  -- the first `m` iterates stay in the `ε`-ball near `x*`
  have hiter : ∀ᶠ x in 𝓝 xs, ∀ r : Fin m, f^[r] x ∈ ball xs ε := eventually_all.2 fun r => by
    have hc := (hf.continuousAt.iterate hfix r).tendsto
    rw [hfixm r] at hc
    exact hc.eventually (ball_mem_nhds xs hε)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 (hcontr.and hiter)
  set δ := min δ₀ ε with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hε
  refine ⟨δ, hδ, min_le_right _ _, fun x hx => ?_⟩
  -- the iterates of `f^m` stay in the `δ`-ball and contract geometrically
  have hgeo : ∀ q : ℕ, dist (f^[m * q] x) xs ≤ (1 / 2) ^ q * dist x xs := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hin : dist (f^[m * q] x) xs < δ₀ := by
        have : (1 / 2 : ℝ) ^ q * dist x xs ≤ dist x xs :=
          mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (by norm_num) (by norm_num))
        linarith [min_le_left δ₀ ε]
      have hc := (hball hin).1
      rw [show m * (q + 1) = m + m * q by ring, Function.iterate_add_apply]
      simp only [dist_eq_norm] at ih ⊢
      calc ‖f^[m] (f^[m * q] x) - xs‖ ≤ 1 / 2 * ‖f^[m * q] x - xs‖ := hc
        _ ≤ 1 / 2 * ((1 / 2) ^ q * ‖x - xs‖) := by linarith
        _ = (1 / 2) ^ (q + 1) * ‖x - xs‖ := by ring
  have hin : ∀ q, dist (f^[m * q] x) xs < δ₀ := fun q => by
    have : (1 / 2 : ℝ) ^ q * dist x xs ≤ dist x xs :=
      mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (by norm_num) (by norm_num))
    linarith [hgeo q, min_le_left δ₀ ε]
  refine ⟨fun t => ?_, ?_⟩
  · rw [← Nat.div_add_mod t m, add_comm, Function.iterate_add_apply]
    exact (hball (hin (t / m))).2 ⟨t % m, Nat.mod_lt t hmpos⟩
  · have hq : Tendsto (fun q => f^[m * q] x) atTop (𝓝 xs) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hgeo ?_)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const (dist x xs)
    refine tendsto_of_residues hmpos fun r _ => ?_
    have hcr := (hf.continuousAt.iterate hfix r).tendsto
    rw [hfixm r] at hcr
    refine (hcr.comp hq).congr fun q => ?_
    rw [Function.comp_apply, add_comm, Function.iterate_add_apply]

/-- HM, p. 852: if all eigenvalues of `J(x*)` are inside the unit circle, `x*` is locally
asymptotically stable. -/
theorem isLocAsympStable_of_jacobian (f : (ι → ℝ) → ι → ℝ) (xs : ι → ℝ) (hfix : f xs = xs)
    (L : (ι → ℝ) →L[ℝ] ι → ℝ) (J : Matrix ι ι ℝ) (hL : ∀ v, L v = J *ᵥ v)
    (hf : HasFDerivAt f L xs)
    (hJ : ∀ μ : ℂ, (J.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) :
    IsLocAsympStable f xs := by
  obtain ⟨δ, hδ, -, h⟩ := local_stable_of_jacobian f xs hfix L J hL hf hJ one_pos
  exact ⟨δ, hδ, fun x hx => (h x hx).2⟩

/-- HM, p. 853: with all eigenvalues of `J(x*)` inside the unit circle, the local stable manifold
of every ball `U` around `x*` contains a ball around `x*`. -/
theorem ball_subset_wsLoc (f : (ι → ℝ) → ι → ℝ) (xs : ι → ℝ) (hfix : f xs = xs)
    (L : (ι → ℝ) →L[ℝ] ι → ℝ) (J : Matrix ι ι ℝ) (hL : ∀ v, L v = J *ᵥ v)
    (hf : HasFDerivAt f L xs)
    (hJ : ∀ μ : ℂ, (J.charpoly.map Complex.ofRealHom).IsRoot μ → ‖μ‖ < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ball xs δ ⊆ wsLoc f (ball xs ε) xs := by
  obtain ⟨δ, hδ, hδε, h⟩ := local_stable_of_jacobian f xs hfix L J hL hf hJ hε
  refine ⟨δ, hδ, fun x hx => ⟨?_, (h x hx).2, (h x hx).1⟩⟩
  exact mem_ball.2 (lt_of_lt_of_le (mem_ball.1 hx) hδε)

end HM.DifferenceEquations
