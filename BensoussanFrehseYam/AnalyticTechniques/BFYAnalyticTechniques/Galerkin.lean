/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import SetValuedFixedPoints.Schauder
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Galerkin step: existence for the forward–backward system (10.50)–(10.51)

Bensoussan, Frehse and Yam (2013), Section 10.4, pp. 120–122. For a fixed number `R` of basis
functions the Galerkin coefficients `c(t)` (of `u`) and `b(t)` (of `m`) solve the coupled system

  `−ċ + Mc = Φ(t, c, b)`, `c(T) = h(b(T))`;  `ḃ + Nb = Ψ(t, c, b)`, `b(0) = b₀`,

backward in `c` and forward in `b`, with `M`, `N` the stiffness matrices
`(D_k(a_{kl}φ_r), D_lφ_ρ)` and `(D_lφ_r, a_{kl}D_kφ_ρ)` and `Φ`, `Ψ`, `h` bounded and continuous
(p. 122: "`Φ(u^R, m^R)` and `Ψ(u^R, m^R)` are bounded by an absolute constant"). The book: "one
uses a fixed-point argument … a map from a compact subset of `(C[0, T])^R × (C[0, T])^R` into
itself. The compactness is provided by the Arzelà–Ascoli theorem. The map is continuous."

Proved here, level (a), on any finite-dimensional real normed space `V` (`V = ℝ^{NR}` in the
book): the system has a solution (`eq_10_50_51`; book form with matrices `eq_10_50_51_matrix`).
The fixed-point map sends a pair `(c̄, b̄)` of continuous functions on `[0, T]` to

  `c(t) = h(b̄(T)) + ∫_T^t (Mc̄ − Φ(s, c̄, b̄)) ds`,  `b(t) = b₀ + ∫₀ᵗ (Ψ(s, c̄, b̄) − Nb̄) ds`,

whose fixed points are exactly the solutions. Departure from the book's map (which solves the two
linear equations with the right-hand sides frozen): ours freezes the linear terms too, and
compensates by the exponential weights `|c(t)| ≤ ρe^{λ(T−t)}`, `|b(t)| ≤ ρe^{λt}` with
`λ = 2(‖M‖ + ‖N‖) + 1`; the set of pairs with these bounds and a common Lipschitz constant is
convex, closed and, by Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`), compact
(`at_galSet_convex`, `at_galSet_isClosed`, `at_galSet_isCompact`); the map sends it into itself
(`at_galMap_mapsTo`) and is continuous on it by uniform continuity of `Φ`, `Ψ`, `h` on compact
sets (`at_galMap_continuousOn`). Schauder's theorem (`DPExtensions.SetValuedFixedPoints.schauder`)
gives the fixed point.
-/

namespace BFY.AnalyticTechniques

open Set Real BoundedContinuousFunction intervalIntegral Metric
open scoped NNReal Interval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The extension of a function on `[0, T]` to `ℝ`, constant outside `[0, T]`. -/
noncomputable def at_ext {T : ℝ} (hT : 0 ≤ T) (f : Icc (0 : ℝ) T →ᵇ V) : ℝ → V :=
  IccExtend hT f

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The extension is continuous (helper). -/
theorem at_ext_continuous {T : ℝ} (hT : 0 ≤ T) (f : Icc (0 : ℝ) T →ᵇ V) :
    Continuous (at_ext hT f) :=
  f.continuous.Icc_extend'

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The extension agrees with `f` on `[0, T]` (helper). -/
theorem at_ext_of_mem {T : ℝ} (hT : 0 ≤ T) (f : Icc (0 : ℝ) T →ᵇ V) {s : ℝ}
    (hs : s ∈ Icc 0 T) : at_ext hT f s = f ⟨s, hs⟩ :=
  IccExtend_of_mem _ _ hs

/-- Primitives of continuous functions are continuous (helper). -/
theorem at_continuous_primitive {g : ℝ → V} (hg : Continuous g) (a : ℝ) :
    Continuous fun b => ∫ x in a..b, g x :=
  continuous_iff_continuousAt.2 fun b =>
    (hg.integral_hasStrictDerivAt a b).hasDerivAt.continuousAt

/-- The integrand `Mc̄ − Φ(s, c̄, b̄)` of the backward equation (10.50). -/
noncomputable def at_galIc {T : ℝ} (hT : 0 ≤ T) (M : V →L[ℝ] V) (Φ : C(ℝ × (V × V), V))
    (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) (s : ℝ) : V :=
  M (at_ext hT f.1 s) - Φ (s, (at_ext hT f.1 s, at_ext hT f.2 s))

/-- The integrand `Ψ(s, c̄, b̄) − Nb̄` of the forward equation (10.51). -/
noncomputable def at_galIb {T : ℝ} (hT : 0 ≤ T) (N : V →L[ℝ] V) (Ψ : C(ℝ × (V × V), V))
    (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) (s : ℝ) : V :=
  Ψ (s, (at_ext hT f.1 s, at_ext hT f.2 s)) - N (at_ext hT f.2 s)

omit [FiniteDimensional ℝ V] in
/-- The integrand of (10.50) is continuous (helper). -/
theorem at_galIc_continuous {T : ℝ} (hT : 0 ≤ T) (M : V →L[ℝ] V) (Φ : C(ℝ × (V × V), V))
    (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) : Continuous (at_galIc hT M Φ f) :=
  (M.continuous.comp (at_ext_continuous hT f.1)).sub (Φ.continuous.comp
    (continuous_id.prodMk ((at_ext_continuous hT f.1).prodMk (at_ext_continuous hT f.2))))

omit [FiniteDimensional ℝ V] in
/-- The integrand of (10.51) is continuous (helper). -/
theorem at_galIb_continuous {T : ℝ} (hT : 0 ≤ T) (N : V →L[ℝ] V) (Ψ : C(ℝ × (V × V), V))
    (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) : Continuous (at_galIb hT N Ψ f) :=
  (Ψ.continuous.comp (continuous_id.prodMk ((at_ext_continuous hT f.1).prodMk
    (at_ext_continuous hT f.2)))).sub (N.continuous.comp (at_ext_continuous hT f.2))

/-- The new backward coefficient `c(t) = h(b̄(T)) + ∫_T^t (Mc̄ − Φ(s, c̄, b̄)) ds`. -/
noncomputable def at_galCf {T : ℝ} (hT : 0 ≤ T) (M : V →L[ℝ] V) (Φ : C(ℝ × (V × V), V))
    (h : C(V, V)) (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) (t : ℝ) : V :=
  h (f.2 ⟨T, right_mem_Icc.2 hT⟩) + ∫ s in T..t, at_galIc hT M Φ f s

/-- The new forward coefficient `b(t) = b₀ + ∫₀ᵗ (Ψ(s, c̄, b̄) − Nb̄) ds`. -/
noncomputable def at_galBf {T : ℝ} (hT : 0 ≤ T) (N : V →L[ℝ] V) (Ψ : C(ℝ × (V × V), V))
    (b₀ : V) (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) (t : ℝ) : V :=
  b₀ + ∫ s in (0 : ℝ)..t, at_galIb hT N Ψ f s

/-- BFY, p. 122: the fixed-point map of the Galerkin step on pairs of continuous functions on
`[0, T]`. -/
noncomputable def at_galMap {T : ℝ} (hT : 0 ≤ T) (M N : V →L[ℝ] V) (Φ Ψ : C(ℝ × (V × V), V))
    (h : C(V, V)) (b₀ : V) (f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) :
    (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V) :=
  (mkOfCompact ⟨fun t => at_galCf hT M Φ h f t, (continuous_const.add
    (at_continuous_primitive (at_galIc_continuous hT M Φ f) T)).comp continuous_subtype_val⟩,
   mkOfCompact ⟨fun t => at_galBf hT N Ψ b₀ f t, (continuous_const.add
    (at_continuous_primitive (at_galIb_continuous hT N Ψ f) 0)).comp continuous_subtype_val⟩)

/-- BFY, p. 122: the convex set on which the Galerkin map is a self-map: weighted bounds
`|c(t)| ≤ ρe^{λ(T−t)}`, `|b(t)| ≤ ρe^{λt}` and a common Lipschitz constant `L`. -/
def at_galSet (T ρ lam L : ℝ) : Set ((Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) :=
  {f | (∀ t : Icc (0 : ℝ) T, ‖f.1 t‖ ≤ ρ * exp (lam * (T - t)) ∧ ‖f.2 t‖ ≤ ρ * exp (lam * t)) ∧
    ∀ s t : Icc (0 : ℝ) T,
      ‖f.1 s - f.1 t‖ ≤ L * |(s : ℝ) - t| ∧ ‖f.2 s - f.2 t‖ ≤ L * |(s : ℝ) - t|}

omit [FiniteDimensional ℝ V] in
/-- The Galerkin set is convex (helper). -/
theorem at_galSet_convex {T ρ lam L : ℝ} : Convex ℝ (at_galSet (V := V) T ρ lam L) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun t => ⟨?_, ?_⟩, fun s t => ⟨?_, ?_⟩⟩
  · calc ‖(a • f + b • g).1 t‖ = ‖a • f.1 t + b • g.1 t‖ := rfl
      _ ≤ a * ‖f.1 t‖ + b * ‖g.1 t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (ρ * exp (lam * (T - t))) + b * (ρ * exp (lam * (T - t))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 t).1 ha)
            (mul_le_mul_of_nonneg_left (hg.1 t).1 hb)
      _ = ρ * exp (lam * (T - t)) := by rw [← add_mul, hab, one_mul]
  · calc ‖(a • f + b • g).2 t‖ = ‖a • f.2 t + b • g.2 t‖ := rfl
      _ ≤ a * ‖f.2 t‖ + b * ‖g.2 t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (ρ * exp (lam * t)) + b * (ρ * exp (lam * t)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 t).2 ha)
            (mul_le_mul_of_nonneg_left (hg.1 t).2 hb)
      _ = ρ * exp (lam * t) := by rw [← add_mul, hab, one_mul]
  · calc ‖(a • f + b • g).1 s - (a • f + b • g).1 t‖ =
          ‖a • (f.1 s - f.1 t) + b • (g.1 s - g.1 t)‖ := by
          congr 1
          change a • f.1 s + b • g.1 s - (a • f.1 t + b • g.1 t) = _
          rw [smul_sub, smul_sub]; abel
      _ ≤ a * ‖f.1 s - f.1 t‖ + b * ‖g.1 s - g.1 t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (L * |(s : ℝ) - t|) + b * (L * |(s : ℝ) - t|) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.2 s t).1 ha)
            (mul_le_mul_of_nonneg_left (hg.2 s t).1 hb)
      _ = L * |(s : ℝ) - t| := by rw [← add_mul, hab, one_mul]
  · calc ‖(a • f + b • g).2 s - (a • f + b • g).2 t‖ =
          ‖a • (f.2 s - f.2 t) + b • (g.2 s - g.2 t)‖ := by
          congr 1
          change a • f.2 s + b • g.2 s - (a • f.2 t + b • g.2 t) = _
          rw [smul_sub, smul_sub]; abel
      _ ≤ a * ‖f.2 s - f.2 t‖ + b * ‖g.2 s - g.2 t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (L * |(s : ℝ) - t|) + b * (L * |(s : ℝ) - t|) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.2 s t).2 ha)
            (mul_le_mul_of_nonneg_left (hg.2 s t).2 hb)
      _ = L * |(s : ℝ) - t| := by rw [← add_mul, hab, one_mul]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The Galerkin set is closed (helper). -/
theorem at_galSet_isClosed {T ρ lam L : ℝ} : IsClosed (at_galSet (V := V) T ρ lam L) := by
  have hev : ∀ t : Icc (0 : ℝ) T, Continuous fun g : Icc (0 : ℝ) T →ᵇ V => g t :=
    fun t => (continuous_apply t).comp continuous_coe
  have e : at_galSet (V := V) T ρ lam L =
      (⋂ t : Icc (0 : ℝ) T, {f : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V) |
        ‖f.1 t‖ ≤ ρ * exp (lam * (T - t))} ∩ {f | ‖f.2 t‖ ≤ ρ * exp (lam * t)}) ∩
      ⋂ s : Icc (0 : ℝ) T, ⋂ t : Icc (0 : ℝ) T, {f : (Icc (0 : ℝ) T →ᵇ V) ×
        (Icc (0 : ℝ) T →ᵇ V) | ‖f.1 s - f.1 t‖ ≤ L * |(s : ℝ) - t|} ∩
        {f | ‖f.2 s - f.2 t‖ ≤ L * |(s : ℝ) - t|} := by
    ext f
    simp only [at_galSet, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun t => IsClosed.inter ?_ ?_)
    (isClosed_iInter fun s => isClosed_iInter fun t => IsClosed.inter ?_ ?_)
  · exact isClosed_le (continuous_norm.comp ((hev t).comp continuous_fst)) continuous_const
  · exact isClosed_le (continuous_norm.comp ((hev t).comp continuous_snd)) continuous_const
  · exact isClosed_le (continuous_norm.comp (((hev s).comp continuous_fst).sub
      ((hev t).comp continuous_fst))) continuous_const
  · exact isClosed_le (continuous_norm.comp (((hev s).comp continuous_snd).sub
      ((hev t).comp continuous_snd))) continuous_const

/-- The bounded Lipschitz functions on `[0, T]` have compact closure (Arzelà–Ascoli; helper). -/
theorem at_isCompact_closure_lip {T R L : ℝ} :
    IsCompact (closure {g : Icc (0 : ℝ) T →ᵇ V | (∀ t, ‖g t‖ ≤ R) ∧
      ∀ s t : Icc (0 : ℝ) T, ‖g s - g t‖ ≤ L * |(s : ℝ) - t|}) := by
  refine arzela_ascoli (closedBall 0 R) (isCompact_closedBall 0 R) _
    (fun g t hg => mem_closedBall_zero_iff.2 (hg.1 t)) ?_
  refine (LipschitzWith.uniformEquicontinuous _ (Real.toNNReal L) fun g => ?_).equicontinuous
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
  exact (g.2.2 s t).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))

/-- The Galerkin set is compact (helper). -/
theorem at_galSet_isCompact {T ρ lam L : ℝ} (hlam : 0 ≤ lam) :
    IsCompact (at_galSet (V := V) T ρ lam L) := by
  set R := |ρ| * exp (lam * T)
  set A := {g : Icc (0 : ℝ) T →ᵇ V | (∀ t, ‖g t‖ ≤ R) ∧
      ∀ s t : Icc (0 : ℝ) T, ‖g s - g t‖ ≤ L * |(s : ℝ) - t|}
  have hc : IsCompact (closure A ×ˢ closure A) :=
    at_isCompact_closure_lip.prod at_isCompact_closure_lip
  refine hc.of_isClosed_subset at_galSet_isClosed fun f hf => ⟨subset_closure ⟨fun t => ?_,
    fun s t => (hf.2 s t).1⟩, subset_closure ⟨fun t => ?_, fun s t => (hf.2 s t).2⟩⟩
  · refine (hf.1 t).1.trans (mul_le_mul (le_abs_self ρ) (exp_le_exp.2 ?_) (exp_pos _).le
      (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith [t.2.1]) hlam
  · refine (hf.1 t).2.trans (mul_le_mul (le_abs_self ρ) (exp_le_exp.2 ?_) (exp_pos _).le
      (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left t.2.2 hlam

/-- `∫_t^T (A e^{λ(T−s)} + B) ds = (A/λ)(e^{λ(T−t)} − 1) + B(T − t)` (helper). -/
theorem at_integral_exp_left {A B lam T t : ℝ} (hlam : lam ≠ 0) :
    ∫ s in t..T, (A * exp (lam * (T - s)) + B) =
      A / lam * (exp (lam * (T - t)) - 1) + B * (T - t) := by
  have hd : ∀ x ∈ uIcc t T, HasDerivAt (fun s => -(A / lam) * exp (lam * (T - s)) + B * s)
      (A * exp (lam * (T - x)) + B) x := by
    intro x _
    have h1 := ((((hasDerivAt_id' x).const_sub T).const_mul lam).exp.const_mul
      (-(A / lam))).add ((hasDerivAt_id' x).const_mul B)
    convert h1 using 1
    field_simp
  have hc : Continuous fun s => A * exp (lam * (T - s)) + B := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable t T)]
  simp only [sub_self, mul_zero, exp_zero]
  ring

/-- `∫₀ᵗ (B + A e^{λs}) ds = Bt + (A/λ)(e^{λt} − 1)` (helper). -/
theorem at_integral_exp_right {A B lam t : ℝ} (hlam : lam ≠ 0) :
    ∫ s in (0 : ℝ)..t, (B + A * exp (lam * s)) = B * t + A / lam * (exp (lam * t) - 1) := by
  have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun s => B * s + A / lam * exp (lam * s))
      (B + A * exp (lam * x)) x := by
    intro x _
    have h1 := ((hasDerivAt_id' x).const_mul B).add
      ((((hasDerivAt_id' x).const_mul lam).exp).const_mul (A / lam))
    convert h1 using 1
    field_simp
  have hc : Continuous fun s => B + A * exp (lam * s) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)]
  simp only [mul_zero, exp_zero]
  ring

/-- BFY, p. 122: the weight `λ = 2(‖M‖ + ‖N‖) + 1` of the Galerkin set. -/
noncomputable def at_galLam (M N : V →L[ℝ] V) : ℝ := 2 * (‖M‖ + ‖N‖) + 1

/-- BFY, p. 122: the radius `ρ = 2(B_h + BT + ‖b₀‖) + 1` of the Galerkin set. -/
noncomputable def at_galRho (T B Bh : ℝ) (b₀ : V) : ℝ := 2 * (Bh + B * T + ‖b₀‖) + 1

/-- BFY, p. 122: the Lipschitz constant `(‖M‖ + ‖N‖)ρe^{λT} + B` of the Galerkin set. -/
noncomputable def at_galLip (T B ρ lam : ℝ) (M N : V →L[ℝ] V) : ℝ :=
  (‖M‖ + ‖N‖) * (ρ * exp (lam * T)) + B

/-- BFY, p. 122 [level (a)]: the Galerkin map sends the set `at_galSet` with the constants
`at_galRho`, `at_galLam`, `at_galLip` into itself ("a map from a compact subset … into
itself"). -/
theorem at_galMap_mapsTo {T : ℝ} (hT : 0 ≤ T) (M N : V →L[ℝ] V) (Φ Ψ : C(ℝ × (V × V), V))
    (h : C(V, V)) (b₀ : V) {B Bh : ℝ} (hΦ : ∀ z, ‖Φ z‖ ≤ B) (hΨ : ∀ z, ‖Ψ z‖ ≤ B)
    (hh : ∀ v, ‖h v‖ ≤ Bh) :
    MapsTo (at_galMap hT M N Φ Ψ h b₀)
      (at_galSet T (at_galRho T B Bh b₀) (at_galLam M N)
        (at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N))
      (at_galSet T (at_galRho T B Bh b₀) (at_galLam M N)
        (at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N)) := by
  set ρ := at_galRho T B Bh b₀ with hρ
  set lam := at_galLam M N with hlam
  set L := at_galLip T B ρ lam M N with hL
  have hB : 0 ≤ B := (norm_nonneg _).trans (hΦ 0)
  have hBh : 0 ≤ Bh := (norm_nonneg _).trans (hh 0)
  have hM := norm_nonneg M
  have hN := norm_nonneg N
  have hlam0 : 0 < lam := by rw [hlam, at_galLam]; positivity
  have hρ0 : 0 < ρ := by rw [hρ, at_galRho]; positivity
  intro f hf
  have he1 : ∀ s ∈ Icc 0 T, ‖at_ext hT f.1 s‖ ≤ ρ * exp (lam * (T - s)) := fun s hs => by
    rw [at_ext_of_mem hT _ hs]; exact (hf.1 ⟨s, hs⟩).1
  have he2 : ∀ s ∈ Icc 0 T, ‖at_ext hT f.2 s‖ ≤ ρ * exp (lam * s) := fun s hs => by
    rw [at_ext_of_mem hT _ hs]; exact (hf.1 ⟨s, hs⟩).2
  have hIc : ∀ s ∈ Icc 0 T, ‖at_galIc hT M Φ f s‖ ≤ ‖M‖ * ρ * exp (lam * (T - s)) + B :=
    fun s hs => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hΦ _))
      rw [mul_assoc]
      exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he1 s hs) hM)
  have hIb : ∀ s ∈ Icc 0 T, ‖at_galIb hT N Ψ f s‖ ≤ B + ‖N‖ * ρ * exp (lam * s) :=
    fun s hs => by
      refine (norm_sub_le _ _).trans (add_le_add (hΨ _) ?_)
      rw [mul_assoc]
      exact (N.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he2 s hs) hN)
  have hE1 : ∀ s ∈ Icc 0 T, exp (lam * (T - s)) ≤ exp (lam * T) := fun s hs =>
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hlam0.le)
  have hE2 : ∀ s ∈ Icc 0 T, exp (lam * s) ≤ exp (lam * T) := fun s hs =>
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hlam0.le)
  have hIcL : ∀ s ∈ Icc 0 T, ‖at_galIc hT M Φ f s‖ ≤ L := fun s hs => by
    refine (hIc s hs).trans ?_
    rw [hL, at_galLip, mul_assoc]
    have := mul_le_mul_of_nonneg_left (hE1 s hs) hρ0.le
    have h1 := mul_le_mul_of_nonneg_left this hM
    have h2 : ‖M‖ * (ρ * exp (lam * T)) ≤ (‖M‖ + ‖N‖) * (ρ * exp (lam * T)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hIbL : ∀ s ∈ Icc 0 T, ‖at_galIb hT N Ψ f s‖ ≤ L := fun s hs => by
    refine (hIb s hs).trans ?_
    rw [hL, at_galLip, mul_assoc]
    have := mul_le_mul_of_nonneg_left (hE2 s hs) hρ0.le
    have h1 := mul_le_mul_of_nonneg_left this hN
    have h2 : ‖N‖ * (ρ * exp (lam * T)) ≤ (‖M‖ + ‖N‖) * (ρ * exp (lam * T)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMl : ‖M‖ / lam ≤ 1 / 2 := by
    rw [div_le_iff₀ hlam0, hlam, at_galLam]; linarith
  have hNl : ‖N‖ / lam ≤ 1 / 2 := by
    rw [div_le_iff₀ hlam0, hlam, at_galLam]; linarith
  have hsub : ∀ s t : Icc (0 : ℝ) T, ∀ x ∈ Ι (t : ℝ) s, x ∈ Icc 0 T := fun s t x hx =>
    uIcc_subset_Icc t.2 s.2 (uIoc_subset_uIcc hx)
  refine ⟨fun t => ⟨?_, ?_⟩, fun s t => ⟨?_, ?_⟩⟩
  · change ‖at_galCf hT M Φ h f t‖ ≤ ρ * exp (lam * (T - t))
    have hint : ‖∫ s in (t : ℝ)..T, at_galIc hT M Φ f s‖ ≤
        ∫ s in (t : ℝ)..T, (‖M‖ * ρ * exp (lam * (T - s)) + B) := by
      refine norm_integral_le_of_norm_le t.2.2 (Filter.Eventually.of_forall fun s hs =>
        hIc s ⟨t.2.1.trans hs.1.le, hs.2⟩) ?_
      exact (by fun_prop : Continuous fun s => ‖M‖ * ρ * exp (lam * (T - s)) + B)
        |>.intervalIntegrable _ _
    rw [at_integral_exp_left hlam0.ne'] at hint
    have hE : 1 ≤ exp (lam * (T - t)) := one_le_exp (mul_nonneg hlam0.le (by linarith [t.2.2]))
    have hk : ‖M‖ * ρ / lam * (exp (lam * (T - t)) - 1) ≤ ρ / 2 * (exp (lam * (T - t)) - 1) := by
      rw [mul_comm ‖M‖ ρ, mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hMl hρ0.le
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hρB : Bh + B * (T - t) ≤ ρ / 2 := by
      rw [hρ, at_galRho]
      nlinarith [norm_nonneg b₀, mul_nonneg hB t.2.1]
    calc ‖at_galCf hT M Φ h f t‖
        ≤ ‖h (f.2 ⟨T, right_mem_Icc.2 hT⟩)‖ + ‖∫ s in T..(t : ℝ), at_galIc hT M Φ f s‖ :=
          norm_add_le _ _
      _ = ‖h (f.2 ⟨T, right_mem_Icc.2 hT⟩)‖ + ‖∫ s in (t : ℝ)..T, at_galIc hT M Φ f s‖ := by
          rw [integral_symm, norm_neg]
      _ ≤ ρ * exp (lam * (T - t)) := by nlinarith [hh (f.2 ⟨T, right_mem_Icc.2 hT⟩)]
  · change ‖at_galBf hT N Ψ b₀ f t‖ ≤ ρ * exp (lam * t)
    have hint : ‖∫ s in (0 : ℝ)..t, at_galIb hT N Ψ f s‖ ≤
        ∫ s in (0 : ℝ)..t, (B + ‖N‖ * ρ * exp (lam * s)) := by
      refine norm_integral_le_of_norm_le t.2.1 (Filter.Eventually.of_forall fun s hs =>
        hIb s ⟨hs.1.le, hs.2.trans t.2.2⟩) ?_
      exact (by fun_prop : Continuous fun s => B + ‖N‖ * ρ * exp (lam * s))
        |>.intervalIntegrable _ _
    rw [at_integral_exp_right hlam0.ne'] at hint
    have hE : 1 ≤ exp (lam * t) := one_le_exp (mul_nonneg hlam0.le t.2.1)
    have hk : ‖N‖ * ρ / lam * (exp (lam * t) - 1) ≤ ρ / 2 * (exp (lam * t) - 1) := by
      rw [mul_comm ‖N‖ ρ, mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hNl hρ0.le
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hρB : ‖b₀‖ + B * t ≤ ρ / 2 := by
      rw [hρ, at_galRho]
      nlinarith [mul_le_mul_of_nonneg_left t.2.2 hB]
    calc ‖at_galBf hT N Ψ b₀ f t‖ ≤ ‖b₀‖ + ‖∫ s in (0 : ℝ)..t, at_galIb hT N Ψ f s‖ :=
          norm_add_le _ _
      _ ≤ ρ * exp (lam * t) := by nlinarith
  · change ‖at_galCf hT M Φ h f s - at_galCf hT M Φ h f t‖ ≤ L * |(s : ℝ) - t|
    have hc := (at_galIc_continuous hT M Φ f).intervalIntegrable (μ := MeasureTheory.volume)
    rw [at_galCf, at_galCf, add_sub_add_left_eq_sub, integral_interval_sub_left (hc _ _) (hc _ _)]
    exact norm_integral_le_of_norm_le_const fun x hx => hIcL x (hsub s t x hx)
  · change ‖at_galBf hT N Ψ b₀ f s - at_galBf hT N Ψ b₀ f t‖ ≤ L * |(s : ℝ) - t|
    have hc := (at_galIb_continuous hT N Ψ f).intervalIntegrable (μ := MeasureTheory.volume)
    rw [at_galBf, at_galBf, add_sub_add_left_eq_sub, integral_interval_sub_left (hc _ _) (hc _ _)]
    exact norm_integral_le_of_norm_le_const fun x hx => hIbL x (hsub s t x hx)


/-- BFY, p. 122 [level (a)]: the Galerkin map is continuous on the set `at_galSet` ("the map
is continuous"), by uniform continuity of `Φ`, `Ψ` and `h` on compact sets. -/
theorem at_galMap_continuousOn {T : ℝ} (hT : 0 ≤ T) (M N : V →L[ℝ] V)
    (Φ Ψ : C(ℝ × (V × V), V)) (h : C(V, V)) (b₀ : V) {ρ lam L : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn (at_galMap hT M N Φ Ψ h b₀) (at_galSet T ρ lam L) := by
  set R := |ρ| * exp (lam * T)
  set S : Set (ℝ × (V × V)) := Icc 0 T ×ˢ (closedBall 0 R ×ˢ closedBall 0 R)
  have hS : IsCompact S :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have uΦ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous Φ.continuous.continuousOn)
  have uΨ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous Ψ.continuous.continuousOn)
  have uh := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : V) R).uniformContinuousOn_of_continuous h.continuous.continuousOn)
  -- values of members of the set lie in the ball of radius `R`
  have hR1 : ∀ f ∈ at_galSet (V := V) T ρ lam L, ∀ t : Icc (0 : ℝ) T, f.1 t ∈ closedBall 0 R :=
    fun f hf t => mem_closedBall_zero_iff.2 ((hf.1 t).1.trans (mul_le_mul (le_abs_self ρ)
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [t.2.1]) hlam)) (exp_pos _).le
      (abs_nonneg _)))
  have hR2 : ∀ f ∈ at_galSet (V := V) T ρ lam L, ∀ t : Icc (0 : ℝ) T, f.2 t ∈ closedBall 0 R :=
    fun f hf t => mem_closedBall_zero_iff.2 ((hf.1 t).2.trans (mul_le_mul (le_abs_self ρ)
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left t.2.2 hlam)) (exp_pos _).le (abs_nonneg _)))
  have hmemS : ∀ f ∈ at_galSet (V := V) T ρ lam L, ∀ s ∈ Icc 0 T,
      (s, (at_ext hT f.1 s, at_ext hT f.2 s)) ∈ S := fun f hf s hs => by
    rw [at_ext_of_mem hT _ hs, at_ext_of_mem hT _ hs]
    exact ⟨hs, hR1 f hf _, hR2 f hf _⟩
  have hsubT : ∀ t : Icc (0 : ℝ) T, ∀ x ∈ Ι (T : ℝ) t, x ∈ Icc 0 T := fun t x hx =>
    uIcc_subset_Icc (right_mem_Icc.2 hT) t.2 (uIoc_subset_uIcc hx)
  have hsub0 : ∀ t : Icc (0 : ℝ) T, ∀ x ∈ Ι (0 : ℝ) t, x ∈ Icc 0 T := fun t x hx =>
    uIcc_subset_Icc (left_mem_Icc.2 hT) t.2 (uIoc_subset_uIcc hx)
  rw [Metric.continuousOn_iff]
  intro f hf ε hε
  set η := ε / (8 * (T + 1)) with hη_def
  have hη : 0 < η := by positivity
  set κ := ‖M‖ + ‖N‖ + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨δ1, hδ1, H1⟩ := uΦ η hη
  obtain ⟨δ2, hδ2, H2⟩ := uΨ η hη
  obtain ⟨δ3, hδ3, H3⟩ := uh (ε / 4) (by positivity)
  set δ := min (min δ1 δ2) (min δ3 (η / κ)) with hδ_def
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun g hg hgf => ?_⟩
  have hd1 : ∀ t : Icc (0 : ℝ) T, dist (g.1 t) (f.1 t) < δ := fun t =>
    lt_of_le_of_lt ((dist_coe_le_dist t).trans (le_max_left _ _)) hgf
  have hd2 : ∀ t : Icc (0 : ℝ) T, dist (g.2 t) (f.2 t) < δ := fun t =>
    lt_of_le_of_lt ((dist_coe_le_dist t).trans (le_max_right _ _)) hgf
  have hδle1 : δ ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδle2 : δ ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδle3 : δ ≤ δ3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδle4 : δ ≤ η / κ := (min_le_right _ _).trans (min_le_right _ _)
  -- closeness of the arguments of `Φ`, `Ψ`
  have harg : ∀ s ∈ Icc 0 T, dist (s, (at_ext hT g.1 s, at_ext hT g.2 s))
      (s, (at_ext hT f.1 s, at_ext hT f.2 s)) < δ := fun s hs => by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, at_ext_of_mem hT _ hs, at_ext_of_mem hT _ hs,
      at_ext_of_mem hT _ hs, at_ext_of_mem hT _ hs]
    exact max_lt hδ (max_lt (hd1 _) (hd2 _))
  have hMκ : ‖M‖ * (η / κ) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ hκ0, hκ]
    nlinarith [norm_nonneg N, norm_nonneg M]
  have hNκ : ‖N‖ * (η / κ) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ hκ0, hκ]
    nlinarith [norm_nonneg N, norm_nonneg M]
  have hIc : ∀ s ∈ Icc 0 T, ‖at_galIc hT M Φ g s - at_galIc hT M Φ f s‖ ≤ 2 * η := by
    intro s hs
    have e : at_galIc hT M Φ g s - at_galIc hT M Φ f s =
        M (at_ext hT g.1 s - at_ext hT f.1 s) -
          (Φ (s, (at_ext hT g.1 s, at_ext hT g.2 s)) - Φ (s, (at_ext hT f.1 s, at_ext hT f.2 s)))
        := by simp only [at_galIc, map_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖M (at_ext hT g.1 s - at_ext hT f.1 s)‖ ≤ η := by
      refine (M.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans hMκ)
      rw [← dist_eq_norm, at_ext_of_mem hT _ hs, at_ext_of_mem hT _ hs]
      exact ((hd1 _).trans_le hδle4).le
    have h2 := H1 _ (hmemS g hg s hs) _ (hmemS f hf s hs) ((harg s hs).trans_le hδle1)
    rw [dist_eq_norm] at h2
    linarith
  have hIb : ∀ s ∈ Icc 0 T, ‖at_galIb hT N Ψ g s - at_galIb hT N Ψ f s‖ ≤ 2 * η := by
    intro s hs
    have e : at_galIb hT N Ψ g s - at_galIb hT N Ψ f s =
        (Ψ (s, (at_ext hT g.1 s, at_ext hT g.2 s)) - Ψ (s, (at_ext hT f.1 s, at_ext hT f.2 s))) -
          N (at_ext hT g.2 s - at_ext hT f.2 s) := by simp only [at_galIb, map_sub]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖N (at_ext hT g.2 s - at_ext hT f.2 s)‖ ≤ η := by
      refine (N.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans hNκ)
      rw [← dist_eq_norm, at_ext_of_mem hT _ hs, at_ext_of_mem hT _ hs]
      exact ((hd2 _).trans_le hδle4).le
    have h2 := H2 _ (hmemS g hg s hs) _ (hmemS f hf s hs) ((harg s hs).trans_le hδle2)
    rw [dist_eq_norm] at h2
    linarith
  have hηT : 2 * η * T ≤ ε / 4 := by
    rw [hη_def]
    rw [show 2 * (ε / (8 * (T + 1))) * T = ε / 4 * (T / (T + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  have hTT : ∀ t : Icc (0 : ℝ) T, |(t : ℝ) - T| ≤ T := fun t => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [t.2.2])]; linarith [t.2.1]
  have hT0 : ∀ t : Icc (0 : ℝ) T, |(t : ℝ) - 0| ≤ T := fun t => by
    rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
  have hc1 : dist (at_galMap hT M N Φ Ψ h b₀ g).1 (at_galMap hT M N Φ Ψ h b₀ f).1 ≤ ε / 2 := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    change dist (at_galCf hT M Φ h g t) (at_galCf hT M Φ h f t) ≤ ε / 2
    have hcg := (at_galIc_continuous hT M Φ g).intervalIntegrable (μ := MeasureTheory.volume)
    have hcf := (at_galIc_continuous hT M Φ f).intervalIntegrable (μ := MeasureTheory.volume)
    rw [dist_eq_norm, at_galCf, at_galCf, add_sub_add_comm, ← integral_sub (hcg _ _) (hcf _ _)]
    refine (norm_add_le _ _).trans ?_
    have h3 := H3 _ (hR2 g hg ⟨T, right_mem_Icc.2 hT⟩) _ (hR2 f hf ⟨T, right_mem_Icc.2 hT⟩)
      ((hd2 ⟨T, right_mem_Icc.2 hT⟩).trans_le hδle3)
    rw [dist_eq_norm] at h3
    have h4 := norm_integral_le_of_norm_le_const fun x hx => hIc x (hsubT t x hx)
    have h5 : 2 * η * |(t : ℝ) - T| ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left (hTT t) (by positivity)).trans hηT
    linarith
  have hb1 : dist (at_galMap hT M N Φ Ψ h b₀ g).2 (at_galMap hT M N Φ Ψ h b₀ f).2 ≤ ε / 2 := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    change dist (at_galBf hT N Ψ b₀ g t) (at_galBf hT N Ψ b₀ f t) ≤ ε / 2
    have hcg := (at_galIb_continuous hT N Ψ g).intervalIntegrable (μ := MeasureTheory.volume)
    have hcf := (at_galIb_continuous hT N Ψ f).intervalIntegrable (μ := MeasureTheory.volume)
    rw [dist_eq_norm, at_galBf, at_galBf, add_sub_add_left_eq_sub,
      ← integral_sub (hcg _ _) (hcf _ _)]
    have h4 := norm_integral_le_of_norm_le_const fun x hx => hIb x (hsub0 t x hx)
    have h5 : 2 * η * |(t : ℝ) - 0| ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left (hT0 t) (by positivity)).trans hηT
    linarith
  rw [Prod.dist_eq]
  exact lt_of_le_of_lt (max_le hc1 hb1) (by linarith)

/-- BFY, (10.50)–(10.51), pp. 121–122 [level (a)]: the Galerkin step. On a finite-dimensional
real normed space `V`, for continuous linear `M`, `N`, bounded continuous `Φ`, `Ψ`, `h` and any
`b₀`, the forward–backward system `−ċ + Mc = Φ(t, c, b)`, `c(T) = h(b(T))`,
`ḃ + Nb = Ψ(t, c, b)`, `b(0) = b₀` has a solution on `[0, T]`. -/
theorem eq_10_50_51 {T : ℝ} (hT : 0 ≤ T) (M N : V →L[ℝ] V) (Φ Ψ : C(ℝ × (V × V), V))
    (h : C(V, V)) (b₀ : V) {B Bh : ℝ} (hΦ : ∀ z, ‖Φ z‖ ≤ B) (hΨ : ∀ z, ‖Ψ z‖ ≤ B)
    (hh : ∀ v, ‖h v‖ ≤ Bh) :
    ∃ c b : ℝ → V, c T = h (b T) ∧ b 0 = b₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt c (M (c t) - Φ (t, (c t, b t))) (Icc 0 T) t ∧
      HasDerivWithinAt b (Ψ (t, (c t, b t)) - N (b t)) (Icc 0 T) t := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hΦ 0)
  have hlam : 0 ≤ at_galLam M N := by rw [at_galLam]; positivity
  have hρ : 0 ≤ at_galRho T B Bh b₀ := by
    rw [at_galRho]; have := (norm_nonneg _).trans (hh 0); positivity
  have hL : 0 ≤ at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N := by
    rw [at_galLip]; positivity
  have h0 : (0 : (Icc (0 : ℝ) T →ᵇ V) × (Icc (0 : ℝ) T →ᵇ V)) ∈
      at_galSet T (at_galRho T B Bh b₀) (at_galLam M N)
        (at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N) := by
    refine ⟨fun t => ⟨?_, ?_⟩, fun s t => ⟨?_, ?_⟩⟩
    · change ‖(0 : Icc (0 : ℝ) T →ᵇ V) t‖ ≤ _
      rw [BoundedContinuousFunction.coe_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hρ (exp_pos _).le
    · change ‖(0 : Icc (0 : ℝ) T →ᵇ V) t‖ ≤ _
      rw [BoundedContinuousFunction.coe_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hρ (exp_pos _).le
    · change ‖(0 : Icc (0 : ℝ) T →ᵇ V) s - (0 : Icc (0 : ℝ) T →ᵇ V) t‖ ≤ _
      simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_self, norm_zero]
      exact mul_nonneg hL (abs_nonneg _)
    · change ‖(0 : Icc (0 : ℝ) T →ᵇ V) s - (0 : Icc (0 : ℝ) T →ᵇ V) t‖ ≤ _
      simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_self, norm_zero]
      exact mul_nonneg hL (abs_nonneg _)
  have hK := at_galSet_isCompact (V := V) (T := T) (ρ := at_galRho T B Bh b₀)
    (L := at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N) hlam
  have hKc := at_galSet_convex (V := V) (T := T) (ρ := at_galRho T B Bh b₀)
    (lam := at_galLam M N) (L := at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N)
  have hcont := at_galMap_continuousOn hT M N Φ Ψ h b₀ (ρ := at_galRho T B Bh b₀)
    (L := at_galLip T B (at_galRho T B Bh b₀) (at_galLam M N) M N) hlam
  obtain ⟨f, -, hfix⟩ := DPExtensions.SetValuedFixedPoints.schauder hK hKc ⟨0, h0⟩ hcont
    (at_galMap_mapsTo hT M N Φ Ψ h b₀ hΦ hΨ hh)
  have hc1 : ∀ s ∈ Icc 0 T, at_ext hT f.1 s = at_galCf hT M Φ h f s := fun s hs => by
    rw [at_ext_of_mem hT _ hs]
    exact (congrArg (fun p => p.1 ⟨s, hs⟩) hfix).symm
  have hb1 : ∀ s ∈ Icc 0 T, at_ext hT f.2 s = at_galBf hT N Ψ b₀ f s := fun s hs => by
    rw [at_ext_of_mem hT _ hs]
    exact (congrArg (fun p => p.2 ⟨s, hs⟩) hfix).symm
  refine ⟨at_galCf hT M Φ h f, at_galBf hT N Ψ b₀ f, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · rw [at_galCf, integral_same, add_zero, ← hb1 T (right_mem_Icc.2 hT),
      at_ext_of_mem hT _ (right_mem_Icc.2 hT)]
  · rw [at_galBf, integral_same, add_zero]
  · have hd := (((at_galIc_continuous hT M Φ f).integral_hasStrictDerivAt T t).hasDerivAt
      ).const_add (h (f.2 ⟨T, right_mem_Icc.2 hT⟩))
    have e : at_galIc hT M Φ f t =
        M (at_galCf hT M Φ h f t) - Φ (t, (at_galCf hT M Φ h f t, at_galBf hT N Ψ b₀ f t)) := by
      rw [at_galIc, hc1 t ht, hb1 t ht]
    rw [← e]
    exact hd.hasDerivWithinAt
  · have hd := (((at_galIb_continuous hT N Ψ f).integral_hasStrictDerivAt 0 t).hasDerivAt
      ).const_add b₀
    have e : at_galIb hT N Ψ f t =
        Ψ (t, (at_galCf hT M Φ h f t, at_galBf hT N Ψ b₀ f t)) - N (at_galBf hT N Ψ b₀ f t) := by
      rw [at_galIb, hc1 t ht, hb1 t ht]
    rw [← e]
    exact hd.hasDerivWithinAt

/-- BFY, (10.50)–(10.51), p. 121 [level (a)], in the book's matrix form: for matrices `M`, `N`
on `ℝ^X` (`X` finite, e.g. populations × basis functions) and bounded continuous `Φ`, `Ψ`, `h`,
the system `−ċ + Mc = Φ(t, c, b)`, `c(T) = h(b(T))`, `ḃ + Nb = Ψ(t, c, b)`, `b(0) = b₀` has a
solution on `[0, T]`. -/
theorem eq_10_50_51_matrix {X : Type*} [Fintype X] {T : ℝ} (hT : 0 ≤ T)
    (M N : Matrix X X ℝ) (Φ Ψ : C(ℝ × ((X → ℝ) × (X → ℝ)), X → ℝ)) (h : C(X → ℝ, X → ℝ))
    (b₀ : X → ℝ) {B Bh : ℝ} (hΦ : ∀ z, ‖Φ z‖ ≤ B) (hΨ : ∀ z, ‖Ψ z‖ ≤ B)
    (hh : ∀ v, ‖h v‖ ≤ Bh) :
    ∃ c b : ℝ → X → ℝ, c T = h (b T) ∧ b 0 = b₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt c (M.mulVec (c t) - Φ (t, (c t, b t))) (Icc 0 T) t ∧
      HasDerivWithinAt b (Ψ (t, (c t, b t)) - N.mulVec (b t)) (Icc 0 T) t :=
  eq_10_50_51 hT (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M))
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)) Φ Ψ h b₀ hΦ hΨ hh


end BFY.AnalyticTechniques
