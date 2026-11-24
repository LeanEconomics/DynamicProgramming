import EulerTransversality.GrowthModel
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import DeterministicApplications.OneSectorGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import AKMMDynamicOptimization.ValueFunctionExamples
import AKMMDynamicOptimization.SaddlePathExistence
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import AKMMLaborSupply.BalancedGrowth
import AKMMDynamicOptimization.CRRA
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The deterministic finite-horizon Ramsey model

HM, §1.2, pp. 4–9. The farmer maximises `U(C_t, …, C_{t+T})` subject to
`K_{t+s+1} + C_{t+s} ≤ f(K_{t+s})`, `C_{t+s} ≥ 0`, `K_{t+s+1} ≥ 0` (1.3), with `K_t` given.

* `fh_concave_le_fderiv`: a concave function differentiable at a point lies below its tangent
  plane there (Mathlib has only the one-variable version; we restrict to the segment).
* **Theorem 1.2.1, "if"** (`theorem_1_2_1_if`): for concave `f`, `hᵢ` on a convex set, the KKT
  conditions at `x*` (gradient of the Lagrangian (1.4) zero, `λᵢ ≥ 0`, `λᵢhᵢ(x*) = 0`) imply that
  `x*` maximises `f` on `D = {x ∈ U | hᵢ(x) ≥ 0}`. In `ℝⁿ` the componentwise condition of the book
  is equivalent to the vanishing of the derivative (`theorem_1_2_1_if_components`). The "only if"
  direction (necessity under the Slater condition) is the KKT theorem with Slater, which the
  programme defers (decision 5); the book cites it from Sundaram.
* **(1.5) ⇒ (1.6)** (`eq_1_6`): with positive consumption and positive marginal utilities, the
  first-order conditions (1.5a)–(1.5f) give `µ = 0`, binding resource constraints, `K_{t+T+1} = 0`
  and the Euler equations (1.6c); positive consumption forces `K_{t+s+1} > 0` for `s < T` since
  `f(0) = 0`.
* **(1.6) is sufficient** (`eq_1_6_sufficient`): if `U` and `f` are concave, marginal utilities
  are nonnegative and (1.6a)–(1.6c) hold, the path is optimal. This is the concavity sufficiency
  the programme uses in place of the KKT theorem with Slater (decision 5).
-/

namespace HM.BasicModels

open Filter Topology

/-- **Tangent-plane inequality for concave functions.** If `f` is concave on a convex `U`,
`x, y ∈ U`, and `f` has derivative `f'` at `x`, then `f(y) ≤ f(x) + f'(y − x)` (used for
Theorem 1.2.1, HM p. 7). -/
theorem fh_concave_le_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {f : E → ℝ} (hf : ConcaveOn ℝ U f) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    {f' : E →L[ℝ] ℝ} (hd : HasFDerivAt f f' x) : f y ≤ f x + f' (y - x) := by
  set g : ℝ → ℝ := f ∘ AffineMap.lineMap x y with hg
  have hconc : ConcaveOn ℝ (AffineMap.lineMap x y ⁻¹' U) g := hf.comp_affineMap _
  have hline : ∀ t : ℝ, AffineMap.lineMap x y t = t • (y - x) + x := fun t =>
    AffineMap.lineMap_apply_module' x y t
  have h0 : (0 : ℝ) ∈ AffineMap.lineMap x y ⁻¹' U := by
    simp only [Set.mem_preimage, hline, zero_smul, zero_add]; exact hx
  have h1 : (1 : ℝ) ∈ AffineMap.lineMap x y ⁻¹' U := by
    simp only [Set.mem_preimage, hline, one_smul, sub_add_cancel]; exact hy
  have hl : HasDerivAt (fun t : ℝ => t • (y - x) + x) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).add_const x
  have hd' : HasFDerivAt f f' ((fun t : ℝ => t • (y - x) + x) 0) := by
    simpa using hd
  have hgd : HasDerivAt g (f' (y - x)) 0 := by
    have := hd'.comp_hasDerivAt (0 : ℝ) hl
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [hg, Function.comp_apply, hline]
  have := DPExtensions.EulerTransversality.concave_tangent hconc h0 h1 hgd
  simp only [hg, Function.comp_apply, hline, zero_smul, zero_add, one_smul, sub_add_cancel,
    sub_zero, mul_one] at this
  exact this

/-- **Theorem 1.2.1 (KKT), "if" direction** (HM, p. 7). Let `f` and `h₁, …, h_l` be concave on a
convex set `U`, differentiable at `x* ∈ U`, and suppose the KKT conditions hold: the derivative of
the Lagrangian (1.4) `L = f + ∑ λᵢhᵢ` vanishes at `x*`, `λᵢ ≥ 0` and `λᵢhᵢ(x*) = 0`. Then `x*`
maximises `f` over `D = {x ∈ U | hᵢ(x) ≥ 0}`. (No Slater condition is needed for this
direction.) -/
theorem theorem_1_2_1_if {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    [Fintype ι] {U : Set E} {f : E → ℝ} {h : ι → E → ℝ} (hf : ConcaveOn ℝ U f)
    (hh : ∀ i, ConcaveOn ℝ U (h i)) {x : E} (hx : x ∈ U) {f' : E →L[ℝ] ℝ}
    {h' : ι → E →L[ℝ] ℝ} (hdf : HasFDerivAt f f' x) (hdh : ∀ i, HasFDerivAt (h i) (h' i) x)
    {lam : ι → ℝ} (hgrad : ∀ v, f' v + ∑ i, lam i * h' i v = 0) (hlam : ∀ i, 0 ≤ lam i)
    (hcs : ∀ i, lam i * h i x = 0) :
    ∀ y ∈ U, (∀ i, 0 ≤ h i y) → f y ≤ f x := by
  intro y hy hhy
  have h1 := fh_concave_le_fderiv hf hx hy hdf
  have h2 : ∀ i, lam i * h i y ≤ lam i * h i x + lam i * h' i (y - x) := fun i => by
    have := mul_le_mul_of_nonneg_left (fh_concave_le_fderiv (hh i) hx hy (hdh i)) (hlam i)
    linarith
  have h3 : ∑ i, lam i * h i y ≤ ∑ i, (lam i * h i x + lam i * h' i (y - x)) :=
    Finset.sum_le_sum fun i _ => h2 i
  rw [Finset.sum_add_distrib] at h3
  have h4 : ∑ i, lam i * h i x = 0 := Finset.sum_eq_zero fun i _ => hcs i
  have h5 : 0 ≤ ∑ i, lam i * h i y := Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hhy i)
  have h6 := hgrad (y - x)
  linarith

/-- **Theorem 1.2.1 in `ℝⁿ`** (HM, p. 7–8): the book's componentwise conditions
`∂f(x*)/∂x_j + ∑ᵢ λᵢ ∂hᵢ(x*)/∂x_j = 0`, `j = 1, …, n`, imply the vanishing of the derivative
of the Lagrangian, so with `λᵢ ≥ 0` and `λᵢhᵢ(x*) = 0` the point `x*` maximises `f` on `D`. -/
theorem theorem_1_2_1_if_components {n : ℕ} {ι : Type*} [Fintype ι] {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {h : ι → (Fin n → ℝ) → ℝ} (hf : ConcaveOn ℝ U f)
    (hh : ∀ i, ConcaveOn ℝ U (h i)) {x : Fin n → ℝ} (hx : x ∈ U) {f' : (Fin n → ℝ) →L[ℝ] ℝ}
    {h' : ι → (Fin n → ℝ) →L[ℝ] ℝ} (hdf : HasFDerivAt f f' x)
    (hdh : ∀ i, HasFDerivAt (h i) (h' i) x) {lam : ι → ℝ}
    (hgrad : ∀ j, f' (Pi.single j 1) + ∑ i, lam i * h' i (Pi.single j 1) = 0)
    (hlam : ∀ i, 0 ≤ lam i) (hcs : ∀ i, lam i * h i x = 0) :
    ∀ y ∈ U, (∀ i, 0 ≤ h i y) → f y ≤ f x := by
  refine theorem_1_2_1_if hf hh hx hdf hdh (fun v => ?_) hlam hcs
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  have hc : ∑ i, lam i * ∑ j, v j * h' i (Pi.single j 1) =
      ∑ j, v j * ∑ i, lam i * h' i (Pi.single j 1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hc, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by rw [← mul_add, hgrad j, mul_zero]

/-- **(1.5) ⇒ (1.6)** (HM, pp. 8–9). Let `mu s = ∂U/∂C_{t+s} > 0` and `C_{t+s} > 0`, and let
the plan be feasible (`K ≥ 0`, `C_{t+s} + K_{t+s+1} ≤ f(K_{t+s})`) with `f(0) = 0`. If the
multipliers `λ, µ, ω` satisfy (1.5a)–(1.5f), then (1.6a)–(1.6c) hold:
`K_{t+s+1} = f(K_{t+s}) − C_{t+s}` for `s < T`, `0 = f(K_{t+T}) − C_{t+T}`, and
`mu s / mu (s+1) = f'(K_{t+s+1})`; moreover `µ = 0`, `λ = mu` and `K_{t+T+1} = 0`. -/
theorem eq_1_6 {T : ℕ} {f : ℝ → ℝ} {f' C K mu lam μ ω : ℕ → ℝ} (hf0 : f 0 = 0)
    (hC : ∀ s ≤ T, 0 < C s) (hmu : ∀ s ≤ T, 0 < mu s) (hK : ∀ s ≤ T, 0 ≤ K (s + 1))
    (hres : ∀ s ≤ T, K (s + 1) + C s ≤ f (K s))
    (h5a : ∀ s ≤ T, 0 = mu s - lam s + μ s)
    (h5b : ∀ s < T, 0 = -lam s + lam (s + 1) * f' (s + 1) + ω (s + 1))
    (h5c : 0 = -lam T + ω (T + 1))
    (h5d : ∀ s ≤ T, 0 = lam s * (f (K s) - C s - K (s + 1)))
    (h5e : ∀ s ≤ T, 0 = μ s * C s) (h5f : ∀ s ≤ T, 0 = ω (s + 1) * K (s + 1)) :
    (∀ s ≤ T, μ s = 0 ∧ lam s = mu s) ∧ K (T + 1) = 0 ∧
      (∀ s < T, K (s + 1) = f (K s) - C s) ∧ 0 = f (K T) - C T ∧
      (∀ s < T, mu s / mu (s + 1) = f' (s + 1)) := by
  have hμ : ∀ s ≤ T, μ s = 0 := fun s hs => by
    rcases mul_eq_zero.1 (h5e s hs).symm with h | h
    · exact h
    · exact absurd h (hC s hs).ne'
  have hlam : ∀ s ≤ T, lam s = mu s := fun s hs => by linarith [h5a s hs, hμ s hs]
  have hbind : ∀ s ≤ T, f (K s) - C s - K (s + 1) = 0 := fun s hs => by
    rcases mul_eq_zero.1 (h5d s hs).symm with h | h
    · exact absurd h (by rw [hlam s hs]; exact (hmu s hs).ne')
    · exact h
  have hKT : K (T + 1) = 0 := by
    have hω : ω (T + 1) = mu T := by linarith [hlam T le_rfl]
    rcases mul_eq_zero.1 (h5f T le_rfl).symm with h | h
    · exact absurd h (by rw [hω]; exact (hmu T le_rfl).ne')
    · exact h
  have hKpos : ∀ s < T, 0 < K (s + 1) := fun s hs => by
    rcases (hK s hs.le).lt_or_eq with h | h
    · exact h
    · have h1 := hres (s + 1) hs
      have h2 := hK (s + 1) hs
      rw [← h, hf0] at h1
      linarith [hC (s + 1) hs]
  have hω0 : ∀ s < T, ω (s + 1) = 0 := fun s hs => by
    rcases mul_eq_zero.1 (h5f s hs.le).symm with h | h
    · exact h
    · exact absurd h (hKpos s hs).ne'
  refine ⟨fun s hs => ⟨hμ s hs, hlam s hs⟩, hKT, fun s hs => by linarith [hbind s hs.le], ?_,
    fun s hs => ?_⟩
  · linarith [hbind T le_rfl]
  · have h1 := h5b s hs
    rw [hω0 s hs, hlam s hs.le, hlam (s + 1) hs] at h1
    rw [div_eq_iff (hmu (s + 1) hs).ne']
    linarith

/-- **(1.6) is sufficient** (HM, p. 9; concavity sufficiency in place of Theorem 1.2.1). Let `U`
be concave on `C ≥ 0` with derivative `U'` at `C*` and nonnegative marginal utilities
`mu s = U'(e_s)`, `f` concave on `[0, ∞)` with derivative `f' s` at `K*_s` (`1 ≤ s ≤ T`). If
`(C*, K*)` is feasible from `K₀ = k₀`, satisfies (1.6a)–(1.6b) (`C*_s = f(K*_s) − K*_{s+1}`,
`K*_{T+1} = 0`) and the Euler equations (1.6c) `mu s = mu (s+1) f'(K*_{s+1})`, then every feasible
plan has `U(C) ≤ U(C*)`. -/
theorem eq_1_6_sufficient {T : ℕ} {U : (Fin (T + 1) → ℝ) → ℝ}
    {U' : (Fin (T + 1) → ℝ) →L[ℝ] ℝ} {f : ℝ → ℝ} {f' mu : ℕ → ℝ} {k0 : ℝ}
    {Cs : Fin (T + 1) → ℝ} {Ks : ℕ → ℝ} (hU : ConcaveOn ℝ (Set.Ici 0) U)
    (hdU : HasFDerivAt U U' Cs) (hmuU : ∀ s : Fin (T + 1), U' (Pi.single s 1) = mu s)
    (hmu0 : ∀ s ≤ T, 0 ≤ mu s) (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hdf : ∀ s, 1 ≤ s → s ≤ T → HasDerivAt f (f' s) (Ks s))
    (hK0 : Ks 0 = k0) (hKs : ∀ s ≤ T + 1, 0 ≤ Ks s) (hCs0 : ∀ s, 0 ≤ Cs s)
    (h6a : ∀ s : Fin (T + 1), Cs s = f (Ks s) - Ks (s + 1)) (h6b : Ks (T + 1) = 0)
    (h6c : ∀ s < T, mu s = mu (s + 1) * f' (s + 1)) :
    ∀ (C : Fin (T + 1) → ℝ) (K : ℕ → ℝ), K 0 = k0 →
      (∀ s : Fin (T + 1), 0 ≤ C s ∧ 0 ≤ K (s + 1) ∧ K (s + 1) + C s ≤ f (K s)) →
      U C ≤ U Cs := by
  intro C K hK0' hfeas
  have hCmem : C ∈ Set.Ici (0 : Fin (T + 1) → ℝ) := fun s => (hfeas s).1
  have hCsmem : Cs ∈ Set.Ici (0 : Fin (T + 1) → ℝ) := fun s => hCs0 s
  have h1 := fh_concave_le_fderiv hU hCsmem hCmem hdU
  have hlin : U' (C - Cs) = ∑ s : Fin (T + 1), (C s - Cs s) * mu s := by
    have hv : C - Cs = ∑ s : Fin (T + 1), (C s - Cs s) • (Pi.single s (1 : ℝ)) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, hmuU]
  -- extend `C`, `Cs` to `ℕ`
  set c : ℕ → ℝ := fun s => if h : s < T + 1 then C ⟨s, h⟩ else 0 with hc
  set cs : ℕ → ℝ := fun s => if h : s < T + 1 then Cs ⟨s, h⟩ else 0 with hcs
  have hsum : ∑ s : Fin (T + 1), (C s - Cs s) * mu s =
      ∑ s ∈ Finset.range (T + 1), (c s - cs s) * mu s := by
    rw [← Fin.sum_univ_eq_sum_range (fun s => (c s - cs s) * mu s) (T + 1)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs := s.isLt
    simp only [hc, hcs, hs, ↓reduceDIte, Fin.eta]
  have hcK : ∀ s ≤ T, 0 ≤ c s ∧ 0 ≤ K (s + 1) ∧ K (s + 1) + c s ≤ f (K s) := fun s hs => by
    have hs' : s < T + 1 := Nat.lt_succ_of_le hs
    have := hfeas ⟨s, hs'⟩
    simp only [hc, hs', ↓reduceDIte]
    exact this
  have hcs6 : ∀ s ≤ T, cs s = f (Ks s) - Ks (s + 1) := fun s hs => by
    have hs' : s < T + 1 := Nat.lt_succ_of_le hs
    have := h6a ⟨s, hs'⟩
    simp only [hcs, hs', ↓reduceDIte]
    exact this
  have hKnn : ∀ s ≤ T + 1, 0 ≤ K s := fun s hs => by
    rcases s with _ | s
    · rw [hK0', ← hK0]; exact hKs 0 (Nat.zero_le _)
    · exact (hcK s (by omega)).2.1
  -- term bound
  have hterm : ∀ s ≤ T, (c s - cs s) * mu s ≤
      (if s = 0 then 0 else mu s * f' s * (K s - Ks s)) - mu s * (K (s + 1) - Ks (s + 1)) := by
    intro s hs
    have hres := (hcK s hs).2.2
    have hcsv := hcs6 s hs
    have hfb : f (K s) - f (Ks s) ≤ if s = 0 then 0 else f' s * (K s - Ks s) := by
      split_ifs with h0
      · subst h0; rw [hK0', ← hK0]; simp
      · have := DPExtensions.EulerTransversality.concave_tangent hf
          (Set.mem_Ici.2 (hKs s (by omega))) (Set.mem_Ici.2 (hKnn s (by omega)))
          (hdf s (Nat.one_le_iff_ne_zero.2 h0) hs)
        linarith
    have hm := hmu0 s hs
    have : (c s - cs s) * mu s ≤
        (f (K s) - f (Ks s) - (K (s + 1) - Ks (s + 1))) * mu s :=
      mul_le_mul_of_nonneg_right (by linarith) hm
    have h2 := mul_le_mul_of_nonneg_right hfb hm
    split_ifs at h2 ⊢ with h0
    · linarith
    · nlinarith
  -- telescoping
  have htel : ∀ n, 1 ≤ n → n ≤ T + 1 →
      ∑ s ∈ Finset.range n, (c s - cs s) * mu s ≤ -(mu (n - 1) * (K n - Ks n)) := by
    intro n hn1 hn
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have ht := hterm n (by omega)
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp only [Finset.range_zero, Finset.sum_empty, ↓reduceIte] at ht ⊢
        simpa using ht
      · have ih' := ih h0 (by omega)
        have he := h6c (n - 1) (by omega)
        rw [Nat.sub_add_cancel h0] at he
        simp only [Nat.add_sub_cancel, Nat.pos_iff_ne_zero.1 h0, ↓reduceIte] at ht ⊢
        rw [he] at ih'
        linarith
  have hfin := htel (T + 1) (by omega) le_rfl
  rw [Nat.add_sub_cancel, h6b] at hfin
  have hKT := hKnn (T + 1) le_rfl
  have hmT := hmu0 T le_rfl
  have : 0 ≤ mu T * (K (T + 1) - 0) := by rw [sub_zero]; exact mul_nonneg hmT hKT
  rw [hlin, hsum] at h1
  linarith

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The deterministic infinite-horizon Ramsey model

HM, §1.3.1–1.3.3, pp. 9–16.

* **Recursive utility** (1.7)–(1.8): iterating `U_t = u(C_t) + βU_{t+1}` gives
  `U_t = ∑_{s<n} βˢu(C_{t+s}) + βⁿU_{t+n}` (`eq_1_8_finite`), hence (1.8) when `βⁿU_{t+n} → 0`
  (`eq_1_8`). If the one-period utilities are nonnegative and grow by a factor `g` with
  `βg < 1`, the sum is finite (`eq_1_8_summable`).
* **Boundedness of capital** (1.10): for `f(K) = K^α`, `K ≤ K^α ⇔ K ≤ 1`, so `K̄ = 1`
  (`eq_1_10`); in general every admissible sequence is bounded by `max{K̄, K₀}` and consumption
  by `f(max{K̄, K₀})` (`ih_capital_bounded`); with zero consumption capital tends to `K̄ = 1`
  (`fig_1_1_converges`, Figure 1.1).
* **Euler equation** (1.11) ⇒ (1.13) (`eq_1_13`), and transversality (1.14) is necessary
  (`eq_1_14_necessary`) and, together with (1.13), sufficient (`eq_1_13_eq_1_14_iff`), from the
  growth model of `Extensions/EulerTransversality`.
* **Dynamic programming**: properties 1)–3) of `v` and `h` (`ih_bellman_properties`, from SLP
  Exercise 5.1 in `RecursiveMethods/DeterministicApplications`): the Bellman equation (1.16) has
  a unique bounded continuous solution, strictly increasing and strictly concave, with a
  continuous policy, and value function iteration from any `v₀` (in particular `v₀ = 0`)
  converges at rate `βⁿ`. The envelope condition (1.18) (`eq_1_18`) and the Euler equation from
  dynamic programming (`ih_euler_from_dp`), p. 16.

Departure: (1.10) is stated with `f` weakly below the 45° line at `K̄` (`f(K̄) ≤ K̄`), which
follows from (1.10) by continuity and is needed for the bound `max{K̄, K₀}`.
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, (1.7)–(1.8), p. 10: iterating the recursive definition `U_t = u(C_t) + βU_{t+1}`
`n` times gives `U_t = ∑_{s<n} βˢ u(C_{t+s}) + βⁿ U_{t+n}`. -/
theorem eq_1_8_finite {u : ℝ → ℝ} {β : ℝ} {C U : ℕ → ℝ}
    (h17 : ∀ t, U t = u (C t) + β * U (t + 1)) (t n : ℕ) :
    U t = ∑ s ∈ Finset.range n, β ^ s * u (C (t + s)) + β ^ n * U (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, h17 (t + n), pow_succ, ← add_assoc t n 1]
    ring

/-- HM, (1.8), p. 10: if `βⁿU_{t+n} → 0` (e.g. `U` bounded and `0 ≤ β < 1`), the partial sums
of `∑ βˢ u(C_{t+s})` converge to `U_t`, i.e. `U_t = ∑_{s=0}^∞ βˢ u(C_{t+s})`. -/
theorem eq_1_8 {u : ℝ → ℝ} {β : ℝ} {C U : ℕ → ℝ} (h17 : ∀ t, U t = u (C t) + β * U (t + 1))
    (t : ℕ) (hlim : Tendsto (fun n => β ^ n * U (t + n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ s ∈ Finset.range n, β ^ s * u (C (t + s))) atTop (𝓝 (U t)) := by
  have h : Tendsto (fun n => U t - β ^ n * U (t + n)) atTop (𝓝 (U t - 0)) :=
    tendsto_const_nhds.sub hlim
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [eq_1_8_finite h17 t n]
  ring

/-- HM, p. 11: the sum (1.8) is finite if the one-period utilities are nonnegative and their
growth factor `g_u = u(C_{t+s+1})/u(C_{t+s})` is at most `g` with `βg < 1`. -/
theorem eq_1_8_summable {a : ℕ → ℝ} {β g : ℝ} (hβ : 0 ≤ β) (hg : 0 ≤ g) (hβg : β * g < 1)
    (ha : ∀ s, 0 ≤ a s) (hgrow : ∀ s, a (s + 1) ≤ g * a s) :
    Summable fun s => β ^ s * a s := by
  have hbound : ∀ s, a s ≤ g ^ s * a 0 := fun s => by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ]
      calc a (s + 1) ≤ g * a s := hgrow s
        _ ≤ g * (g ^ s * a 0) := mul_le_mul_of_nonneg_left ih hg
        _ = g ^ s * g * a 0 := by ring
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (pow_nonneg hβ s) (ha s))
    (fun s => ?_) ((summable_geometric_of_lt_one (mul_nonneg hβ hg) hβg).mul_right (a 0))
  calc β ^ s * a s ≤ β ^ s * (g ^ s * a 0) := mul_le_mul_of_nonneg_left (hbound s)
        (pow_nonneg hβ s)
    _ = (β * g) ^ s * a 0 := by rw [mul_pow]; ring

/-- HM, (1.10), p. 11: for `f(K) = K^α`, `α < 1` (the book has `0 < α < 1`), and `K > 0`,
`K ≤ K^α` iff `K ≤ 1`; so the maximal sustainable capital stock is
`K̄ = 1^{1/(α−1)} = 1`, and `K^α < K` for `K > 1`. -/
theorem eq_1_10 {α : ℝ} (hα1 : α < 1) :
    (∀ K : ℝ, 0 < K → (K ≤ K ^ α ↔ K ≤ 1)) ∧ (1 : ℝ) ^ (1 / (α - 1)) = 1 ∧
      ∀ K : ℝ, 1 < K → K ^ α < K := by
  have hlt : ∀ K : ℝ, 1 < K → K ^ α < K := fun K hK => by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hK hα1
  refine ⟨fun K hK => ⟨fun h => ?_, fun h => ?_⟩, Real.one_rpow _, hlt⟩
  · by_contra h'
    exact absurd h (not_le.2 (hlt K (lt_of_not_ge h')))
  · simpa using Real.rpow_le_rpow_of_exponent_ge hK h hα1.le

/-- HM, p. 11: under (1.10) (`f(K) < K` for `K > K̄`, and `f(K̄) ≤ K̄`) with `f` monotone,
every admissible sequence `0 ≤ K_{t+1} ≤ f(K_t)` is bounded by `K_max = max{K̄, K₀}`, and
consumption `C_t ≤ f(K_t) − K_{t+1}` never exceeds `f(K_max)`. -/
theorem ih_capital_bounded {f : ℝ → ℝ} {Kbar : ℝ} (hf : MonotoneOn f (Set.Ici 0))
    (hKbar : 0 ≤ Kbar) (h110 : ∀ K, Kbar < K → f K < K) (hfK : f Kbar ≤ Kbar) {K C : ℕ → ℝ}
    (hK0 : 0 ≤ K 0) (hK : ∀ t, 0 ≤ K (t + 1)) (hC : ∀ t, 0 ≤ C t)
    (hres : ∀ t, K (t + 1) + C t ≤ f (K t)) :
    ∀ t, K t ≤ max Kbar (K 0) ∧ C t ≤ f (max Kbar (K 0)) := by
  set M := max Kbar (K 0)
  have hM0 : 0 ≤ M := le_max_of_le_left hKbar
  have hfM : f M ≤ M := by
    rcases (le_max_left Kbar (K 0)).lt_or_eq with h | h
    · exact (h110 M h).le
    · have hMK : M = Kbar := h.symm
      rw [hMK]; exact hfK
  have hKnn : ∀ t, 0 ≤ K t := fun t => by
    rcases t with _ | t
    · exact hK0
    · exact hK t
  have hKb : ∀ t, K t ≤ M := fun t => by
    induction t with
    | zero => exact le_max_right _ _
    | succ t ih =>
      have := hf (hKnn t) hM0 ih
      linarith [hres t, hC t]
  exact fun t => ⟨hKb t, by linarith [hres t, hK t, hf (hKnn t) hM0 (hKb t)]⟩

/-- HM, Figure 1.1, p. 12: with `f(K) = K^α` and zero consumption, `K_{t+1} = K_t^α` converges
to `K̄ = 1` from any `K₀ > 0`. -/
theorem fig_1_1_converges {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K : ℕ → ℝ} (hK0 : 0 < K 0)
    (hK : ∀ t, K (t + 1) = K t ^ α) : Tendsto K atTop (𝓝 1) := by
  have hpos : ∀ t, 0 < K t := fun t => by
    induction t with
    | zero => exact hK0
    | succ t ih => rw [hK]; exact Real.rpow_pos_of_pos ih _
  have hlog : ∀ t, Real.log (K t) = α ^ t * Real.log (K 0) := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hK, Real.log_rpow (hpos t), ih, pow_succ]; ring
  have h1 : Tendsto (fun t => α ^ t * Real.log (K 0)) atTop (𝓝 (0 * Real.log (K 0))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const _
  rw [zero_mul] at h1
  have h2 : Tendsto (fun t => Real.exp (Real.log (K t))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp (h1.congr fun t => (hlog t).symm)
  rw [Real.exp_zero] at h2
  exact h2.congr fun t => Real.exp_log (hpos t)

/-- HM, (1.11) ⇒ (1.13), p. 13. If `C_t > 0` and `K_{t+1} > 0` (so `µ_t = ω_{t+1} = 0` by
(1.11d)–(1.11e)), `u′ > 0`, and the multipliers satisfy (1.11a)–(1.11c) at every date, then the
resource constraint binds, `C_t = f(K_t) − K_{t+1}`, and the Euler equation (1.13)
`u′(f(K_t) − K_{t+1}) / u′(f(K_{t+1}) − K_{t+2}) − βf′(K_{t+1}) = 0` holds. -/
theorem eq_1_13 {u' f f' : ℝ → ℝ} {β : ℝ} {C K lam μ ω : ℕ → ℝ} (hC : ∀ t, 0 < C t)
    (hK : ∀ t, 0 < K (t + 1)) (hu' : ∀ t, 0 < u' (C t))
    (h11a : ∀ t, u' (C t) = lam t - μ t) (h11b : ∀ t, lam t = β * lam (t + 1) * f' (K (t + 1))
      + ω (t + 1)) (h11c : ∀ t, 0 = lam t * (f (K t) - C t - K (t + 1)))
    (h11d : ∀ t, 0 = μ t * C t) (h11e : ∀ t, 0 = ω (t + 1) * K (t + 1)) :
    (∀ t, C t = f (K t) - K (t + 1)) ∧
      ∀ t, u' (f (K t) - K (t + 1)) / u' (f (K (t + 1)) - K (t + 2)) - β * f' (K (t + 1)) = 0 := by
  have hμ : ∀ t, μ t = 0 := fun t => by
    rcases mul_eq_zero.1 (h11d t).symm with h | h
    · exact h
    · exact absurd h (hC t).ne'
  have hω : ∀ t, ω (t + 1) = 0 := fun t => by
    rcases mul_eq_zero.1 (h11e t).symm with h | h
    · exact h
    · exact absurd h (hK t).ne'
  have hlam : ∀ t, lam t = u' (C t) := fun t => by rw [h11a, hμ, sub_zero]
  have hbind : ∀ t, C t = f (K t) - K (t + 1) := fun t => by
    rcases mul_eq_zero.1 (h11c t).symm with h | h
    · exact absurd h (by rw [hlam]; exact (hu' t).ne')
    · linarith
  refine ⟨hbind, fun t => ?_⟩
  rw [← hbind, ← hbind, div_sub' (hu' (t + 1)).ne', div_eq_zero_iff]
  left
  have := h11b t
  rw [hω, add_zero, hlam, hlam] at this
  linarith

/-- HM, (1.14), p. 13: **the transversality condition is necessary** in the Ramsey model (1.9)
(Kamihigashi): for `β < 1`, `f(0) ≥ 0`, an optimal feasible path with finite lifetime utility has
`βˢλ_{t+s}K_{t+s+1} → 0`, where `λ_{t+s} = u′(C_{t+s})` by (1.11a). From
`Extensions/EulerTransversality`. -/
theorem eq_1_14_necessary (M : DPExtensions.EulerTransversality.GrowthModel) (hβ1 : M.β < 1)
    (hf0 : 0 ≤ M.f 0) {ks : ℕ → ℝ} (hks : ∀ t, (ks t, ks (t + 1)) ∈ M.G)
    (hopt : DPExtensions.EulerTransversality.CatchingUp M.G M.F M.β ks)
    (hsum : Summable fun t => M.β ^ t * M.u (M.c ks t)) {lam : ℕ → ℝ}
    (hdu : ∀ t, HasDerivAt M.u (lam t) (M.c ks t)) (hdu0 : ∀ t, 0 ≤ lam t) :
    Tendsto (fun s => M.β ^ s * lam s * ks (s + 1)) atTop (𝓝 0) :=
  M.growth_tvc_necessary hβ1 hf0 hks hopt hsum hdu hdu0

/-- HM, (1.13)–(1.14), p. 13: in the Ramsey model (1.9) with concave `u`, `f`, a feasible path
with finite lifetime utility satisfying the Euler equation (1.13) (in the form
`u′(C_t) = βu′(C_{t+1})f′(K_{t+1})`) is optimal **iff** it satisfies the transversality
condition, so (1.13), `K_t` and (1.14) determine the optimal path. From
`Extensions/EulerTransversality`. -/
theorem eq_1_13_eq_1_14_iff (M : DPExtensions.EulerTransversality.GrowthModel) (hβ1 : M.β < 1)
    (hf0 : 0 ≤ M.f 0) {ks : ℕ → ℝ} (hks : ∀ t, (ks t, ks (t + 1)) ∈ M.G)
    (hsum : Summable fun t => M.β ^ t * M.u (M.c ks t)) {du df : ℕ → ℝ}
    (hdu : ∀ t, HasDerivAt M.u (du t) (M.c ks t)) (hdf : ∀ t, HasDerivAt M.f (df t) (ks t))
    (hdu0 : ∀ t, 0 ≤ du t) (hdf0 : ∀ t, 0 ≤ df t)
    (heuler : ∀ t, du t = M.β * du (t + 1) * df (t + 1)) :
    DPExtensions.EulerTransversality.CatchingUp M.G M.F M.β ks ↔
      Tendsto (fun t => M.β ^ t * (du t * df t * ks t)) atTop (𝓝 0) :=
  M.optimal_iff_tvc hβ1 hf0 hks hsum hdu hdf hdu0 hdf0 heuler

open StokeyLucasPrescott.DeterministicApplications BoundedContinuousFunction in
/-- HM, §1.3.3, p. 15, properties 1)–3) (cited from SLP, proved in
`RecursiveMethods/DeterministicApplications`, Exercise 5.1): with `u` continuous, strictly
increasing and strictly concave, `f` continuous, strictly increasing and strictly concave,
`f(0) = 0` and a maximal sustainable stock `K̄` (on `[0, K̄]`), the Bellman equation (1.16) has a
unique bounded continuous solution `v`; it is strictly increasing and strictly concave, the
policy `h` is a continuous function, and value function iteration from any `v₀` converges to
`v`, with `‖vₙ − v‖ ≤ βⁿ‖v₀ − v‖` (in particular from `v₀ = 0`). -/
theorem ih_bellman_properties {u f : ℝ → ℝ} {β Kbar : ℝ} [Nonempty (Set.Icc (0 : ℝ) Kbar)]
    (h : GrowthHyp u f β Kbar) (hu : StrictConcaveOn ℝ (Set.Ici 0) u)
    (hf : StrictConcaveOn ℝ (Set.Ici 0) f) :
    ∃ v : Set.Icc (0 : ℝ) Kbar →ᵇ ℝ,
      bellman (growth_assumption43 h) (growth_assumption44 h) v = v ∧
      (∀ w, bellman (growth_assumption43 h) (growth_assumption44 h) w = w → w = v) ∧
      StrictMono v ∧ IsStrictConcaveS (convex_Icc 0 Kbar) v ∧
      Continuous (argmaxFn (growthΓ f Kbar) (obj (growthF u f Kbar) β v)) ∧
      ∀ v₀ : Set.Icc (0 : ℝ) Kbar →ᵇ ℝ,
        Tendsto (fun n => (bellman (growth_assumption43 h) (growth_assumption44 h))^[n] v₀)
          atTop (𝓝 v) := by
  obtain ⟨v, hv, huniq, -, hmono, -⟩ := ex_5_1ab h
  obtain ⟨hconc, -, hcont⟩ := ex_5_1c h hu hf hv
  obtain ⟨w, hw, -, hrate, -⟩ := theorem_4_6 (growth_assumption43 h) (growth_assumption44 h)
  have hwv : w = v := huniq w hw
  subst hwv
  refine ⟨w, hv, huniq, hmono, hconc, hcont, fun v₀ => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (hrate v₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.β_pos.le h.β_lt).mul_const (dist v₀ w)

/-- HM, (1.17)–(1.18), p. 16: **the envelope condition.** If `v(K) = u(f(K) − h(K)) + βv(h(K))`
near `K` (the Bellman equation (1.16) as an identity), all functions are differentiable, and the
first-order condition (1.17) `u′(f(K) − h(K)) = βv′(h(K))` holds, then
`v′(K) = u′(C)f′(K)` with `C = f(K) − h(K)`. -/
theorem eq_1_18 {u v f h : ℝ → ℝ} {u' f' h' v'K v'h β K : ℝ}
    (hid : ∀ᶠ x in 𝓝 K, v x = u (f x - h x) + β * v (h x))
    (hv : HasDerivAt v v'K K) (hu : HasDerivAt u u' (f K - h K)) (hf : HasDerivAt f f' K)
    (hh : HasDerivAt h h' K) (hvh : HasDerivAt v v'h (h K)) (h117 : u' = β * v'h) :
    v'K = u' * f' := by
  have hR : HasDerivAt (fun x => u (f x - h x) + β * v (h x))
      (u' * (f' - h') + β * (v'h * h')) K :=
    (hu.comp K (hf.sub hh)).add ((hvh.comp K hh).const_mul β)
  have := hv.unique (hR.congr_of_eventuallyEq hid)
  rw [this, h117]
  ring

/-- HM, p. 16: **the Euler equation from dynamic programming.** If (1.17) holds at `K`
(`u′(f(K) − K′) = βv′(K′)`) and the envelope condition (1.18) holds at `K′`
(`v′(K′) = u′(f(K′) − K″)f′(K′)`), then `1 = β u′(f(K′) − K″)/u′(f(K) − K′) · f′(K′)`, which is
(1.13). -/
theorem ih_euler_from_dp {u' f f' v' : ℝ → ℝ} {β K K' K'' : ℝ}
    (hpos : 0 < u' (f K - K')) (h117 : u' (f K - K') = β * v' K')
    (h118 : v' K' = u' (f K' - K'') * f' K') :
    1 = β * (u' (f K' - K'') / u' (f K - K')) * f' K' := by
  rw [h118] at h117
  field_simp
  linarith

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The saddle path

HM, §1.3.4, pp. 17–20. The system (1.19): `K_{t+1} = f(K_t) − C_t`,
`1 = βu′(C_{t+1})f′(K_{t+1})/u′(C_t)`.

* The `C_{t+1} = C_t` locus is `C_t = f(K_t) − K*` with `f′(K*) = 1/β`; below it consumption
  falls, above it consumption rises (`sp_consumption_arrows`).
* The `K_{t+1} = K_t` locus is `C_t = f(K_t) − K_t`; below it capital rises, above it capital
  falls (`sp_capital_arrows`); it peaks at `K_m` with `f′(K_m) = 1` (`sp_golden_rule`).
* Figure 1.3: `Δ₁ < Δ₂`, so a path in `A₂` cannot cross into `A₁` (`fig_1_3`).
* At `K̄` (`f(K̄) = K̄ > 0`, `f` strictly concave, `f(0) = 0`), `f′(K̄) < 1`
  (`sp_deriv_lt_one_at_Kbar`); along a solution of (1.19) converging to `K̄`,
  `βᵗu′(C_t)K_{t+1} → ∞` (`sp_tvc_violated`), so the transversality condition (1.14) fails and
  such a path is not optimal (`sp_not_optimal`).

The book's growth factor `c > 1/β` of `u′` is replaced by the equivalent statement that
`βᵗu′(C_t)` grows eventually at least geometrically with factor `1/ρ > 1`, where
`f′(K̄) < ρ < 1`.
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, p. 17: **the vertical arrows.** Let `u′` be positive and strictly decreasing, `f′`
strictly decreasing, `βf′(K*) = 1`, and let `(K_t, C_t)`, `(K_{t+1}, C_{t+1})` satisfy (1.19)
with positive consumption. If `C_t < f(K_t) − K*` then `C_{t+1} < C_t`; if
`C_t > f(K_t) − K*` then `C_{t+1} > C_t`; on the locus `C_t = f(K_t) − K*`, `C_{t+1} = C_t`. -/
theorem sp_consumption_arrows {u' f f' : ℝ → ℝ} {β Kstar Kt Ct Ct1 : ℝ} (hβ : 0 < β)
    (hu' : StrictAntiOn u' (Set.Ioi 0)) (hu'pos : ∀ c, 0 < c → 0 < u' c)
    (hf' : StrictAnti f') (hKstar : β * f' Kstar = 1) (hCt : 0 < Ct) (hCt1 : 0 < Ct1)
    (h119b : u' Ct = β * u' Ct1 * f' (f Kt - Ct)) :
    (Ct < f Kt - Kstar → Ct1 < Ct) ∧ (f Kt - Kstar < Ct → Ct < Ct1) ∧
      (Ct = f Kt - Kstar → Ct1 = Ct) := by
  have hp := hu'pos Ct1 hCt1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : β * f' (f Kt - Ct) < 1 := by
      rw [← hKstar]; exact mul_lt_mul_of_pos_left (hf' (by linarith)) hβ
    have h2 : u' Ct < u' Ct1 := by nlinarith
    by_contra h3
    rcases (not_lt.1 h3).lt_or_eq with h4 | h4
    · exact absurd h2 (not_lt.2 (hu' hCt hCt1 h4).le)
    · rw [h4] at h2; exact lt_irrefl _ h2
  · have h1 : 1 < β * f' (f Kt - Ct) := by
      rw [← hKstar]; exact mul_lt_mul_of_pos_left (hf' (by linarith)) hβ
    have h2 : u' Ct1 < u' Ct := by nlinarith
    by_contra h3
    rcases (not_lt.1 h3).lt_or_eq with h4 | h4
    · exact absurd h2 (not_lt.2 (hu' hCt1 hCt h4).le)
    · rw [h4] at h2; exact lt_irrefl _ h2
  · have h1 : β * f' (f Kt - Ct) = 1 := by rw [← hKstar, h]; congr 2; ring
    have h2 : u' Ct = u' Ct1 := by rw [h119b, mul_right_comm, h1, one_mul]
    by_contra h3
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · exact absurd h2 (hu' hCt1 hCt h4).ne
    · exact absurd h2 (hu' hCt hCt1 h4).ne'

/-- HM, p. 18: **the horizontal arrows.** With `K_{t+1} = f(K_t) − C_t` (1.19a), capital rises
iff `(K_t, C_t)` lies below the locus `C_t = f(K_t) − K_t`, falls iff above, and is constant on
it. -/
theorem sp_capital_arrows {f : ℝ → ℝ} {Kt Ct : ℝ} :
    (Kt < f Kt - Ct ↔ Ct < f Kt - Kt) ∧ (f Kt - Ct < Kt ↔ f Kt - Kt < Ct) ∧
      (f Kt - Ct = Kt ↔ Ct = f Kt - Kt) :=
  ⟨by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith⟩

/-- HM, p. 18: the locus `C = f(K) − K` attains its maximum at `K_m` with `f′(K_m) = 1`
(`f` concave on `[0, ∞)`). -/
theorem sp_golden_rule {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {Km : ℝ} (hKm : 0 ≤ Km)
    (hd : HasDerivAt f 1 Km) : ∀ K, 0 ≤ K → f K - K ≤ f Km - Km := by
  intro K hK
  have := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.2 hKm)
    (Set.mem_Ici.2 hK) hd
  linarith

/-- HM, Figure 1.3, p. 19–20: let `P₀ = (K₀, C₀)` lie on the locus `C₀ = f(K₀) − K₀` and
`P₁ = (K₁, C₀)` with `K₁ < K₀`. With `f` strictly increasing, the horizontal step from `P₁`,
`Δ₁ = f(K₁) − C₀ − K₁ = f(K₁) − f(K₀) + K₀ − K₁`, is shorter than `Δ₂ = K₀ − K₁`, so the next
capital stock `f(K₁) − C₀` stays to the left of `K₀`: no path leaves `A₂` into `A₁`. -/
theorem fig_1_3 {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 0)) {K0 K1 C0 : ℝ} (hK1 : 0 ≤ K1)
    (hK10 : K1 < K0) (hC0 : C0 = f K0 - K0) :
    f K1 - C0 - K1 = f K1 - f K0 + K0 - K1 ∧ f K1 - C0 - K1 < K0 - K1 ∧ f K1 - C0 < K0 := by
  have h := hf (Set.mem_Ici.2 hK1) (Set.mem_Ici.2 (hK1.trans hK10.le)) hK10
  refine ⟨by rw [hC0]; ring, by rw [hC0]; linarith, by rw [hC0]; linarith⟩

/-- HM, p. 20: **`f′(K̄) < 1`.** If `f` is strictly concave on `[0, ∞)`, `f(0) = 0` and
`f(K̄) = K̄ > 0`, then the derivative of `f` at `K̄` is below one (so below `1/β`). -/
theorem sp_deriv_lt_one_at_Kbar {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) {Kbar d : ℝ} (hK : 0 < Kbar) (hfK : f Kbar = Kbar)
    (hd : HasDerivAt f d Kbar) : d < 1 := by
  have h1 := hf.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hK.le) hK.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, hf0, hfK] at h1
  have h2 := DPExtensions.EulerTransversality.concave_tangent hf.concaveOn
    (Set.mem_Ici.2 hK.le) (Set.mem_Ici.2 (by positivity : (0 : ℝ) ≤ 1 / 2 * Kbar)) hd
  rw [hfK] at h2
  nlinarith

/-- HM, p. 20: **paths converging to `K̄` violate the transversality condition.** Let the Euler
equation (1.19b) `u′(C_t) = βu′(C_{t+1})f′(K_{t+1})` hold with `u′(C_t) > 0`, `f′(K_t) > 0`, and
let `K_t → K̄ > 0` with `f′(K_t) → f′(K̄) < 1`. Then `βᵗu′(C_t)K_{t+1} → ∞`. -/
theorem sp_tvc_violated {β Kbar dKbar : ℝ} (hβ : 0 < β) {mu fp K : ℕ → ℝ}
    (hmu : ∀ t, 0 < mu t) (hfp : ∀ t, 0 < fp t) (heuler : ∀ t, mu t = β * mu (t + 1) * fp (t + 1))
    (hK : Tendsto K atTop (𝓝 Kbar)) (hKbar : 0 < Kbar) (hfpK : Tendsto fp atTop (𝓝 dKbar))
    (hd : dKbar < 1) : Tendsto (fun t => β ^ t * mu t * K (t + 1)) atTop atTop := by
  set ρ := (dKbar + 1) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hdρ : dKbar < ρ := by rw [hρ]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfpK.eventually (gt_mem_nhds hdρ))
  set a : ℕ → ℝ := fun t => β ^ t * mu t with ha
  have hapos : ∀ t, 0 < a t := fun t => mul_pos (pow_pos hβ t) (hmu t)
  have hρpos : 0 < ρ := lt_trans (hfp N) (hN N le_rfl)
  have hstep : ∀ t, N ≤ t → a t / ρ ≤ a (t + 1) := fun t ht => by
    have hf := hN (t + 1) (by omega)
    have h1 : a t = a (t + 1) * fp (t + 1) := by
      simp only [ha, heuler t, pow_succ]; ring
    rw [div_le_iff₀ hρpos, h1]
    exact mul_le_mul_of_nonneg_left hf.le (hapos _).le
  have hgeo : ∀ n, a N * (1 / ρ) ^ n ≤ a (N + n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hstep (N + n) (by omega)
      rw [pow_succ, ← mul_assoc, ← add_assoc]
      calc a N * (1 / ρ) ^ n * (1 / ρ) ≤ a (N + n) * (1 / ρ) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ = a (N + n) / ρ := by ring
        _ ≤ a (N + n + 1) := this
  have hpow : Tendsto (fun n : ℕ => a N * (1 / ρ) ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by rw [lt_div_iff₀ hρpos]; linarith)).const_mul_atTop
      (hapos N)
  have hshift : Tendsto (fun n => a (N + n)) atTop atTop :=
    tendsto_atTop_mono hgeo hpow
  have ha_top : Tendsto a atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat N]
    exact hshift.congr fun n => by rw [add_comm]
  have hK1 : Tendsto (fun t => K (t + 1)) atTop (𝓝 Kbar) := hK.comp (tendsto_add_atTop_nat 1)
  exact ha_top.atTop_mul_pos hKbar hK1

/-- HM, p. 20: **a path converging to `K̄` is not optimal.** In the Ramsey model (1.9) with
`β < 1`, `f(0) ≥ 0`, a feasible path with finite lifetime utility, positive marginal utilities
and products satisfying the Euler equation, `K_t → K̄ > 0` and `f′(K_t) → f′(K̄) < 1`, is not
optimal: by (1.14) optimality would force `βᵗu′(C_t)K_{t+1} → 0`. -/
theorem sp_not_optimal (M : DPExtensions.EulerTransversality.GrowthModel) (hβ1 : M.β < 1)
    (hf0 : 0 ≤ M.f 0) {ks : ℕ → ℝ} (hks : ∀ t, (ks t, ks (t + 1)) ∈ M.G)
    (hsum : Summable fun t => M.β ^ t * M.u (M.c ks t)) {du df : ℕ → ℝ}
    (hdu : ∀ t, HasDerivAt M.u (du t) (M.c ks t)) (hdu0 : ∀ t, 0 < du t) (hdf0 : ∀ t, 0 < df t)
    (heuler : ∀ t, du t = M.β * du (t + 1) * df (t + 1)) {Kbar dKbar : ℝ}
    (hK : Tendsto ks atTop (𝓝 Kbar)) (hKbar : 0 < Kbar) (hfpK : Tendsto df atTop (𝓝 dKbar))
    (hd : dKbar < 1) : ¬ DPExtensions.EulerTransversality.CatchingUp M.G M.F M.β ks := by
  intro hopt
  have h0 := eq_1_14_necessary M hβ1 hf0 hks hopt hsum hdu fun t => (hdu0 t).le
  have hinf := sp_tvc_violated M.β_pos hdu0 hdf0 heuler hK hKbar hfpK hd
  exact not_tendsto_nhds_of_tendsto_atTop hinf 0 h0

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Example 1.3.1 and Appendix A.1: logarithmic utility and Cobb–Douglas technology

HM, Example 1.3.1 (p. 15), (1.20) and Figure 1.4 (p. 21), Appendix A.1 (pp. 68–69). With
`u(C) = ln C` and `f(K) = K^α`:

* **Value function iteration from `v₀ = 0`** (A.1). `v₁(K) = α ln K`, attained at `K′ = 0`
  (`appendix_a_1_first_step`). If `v_s(K) = b_s ln K + A_{s−1}` with
  `b_s = α ∑_{i<s} (αβ)ⁱ`, the next step is attained at
  `K′ = (∑_{i=1}^{s} (αβ)ⁱ / ∑_{i=0}^{s} (αβ)ⁱ) K^α` and gives
  `v_{s+1}(K) = b_{s+1} ln K + A_s` with `A_s = ln(1/(1 + βb_s)) + βb_s ln(βb_s/(1 + βb_s)) +
  βA_{s−1}` (`appendix_a_1_step`).
* **The limit**: the policy coefficients converge to `αβ` (`appendix_a_1_policy_limit`), and
  `v_s(K) → v(K) = a + b ln K` for every `K > 0` (`appendix_a_1_value_limit`), using a lemma on
  linear recursions with convergent forcing (`lx_linear_rec_tendsto`).
* **Undetermined coefficients**: `b = α(1 + βb)` and the constant equation force
  `b = α/(1 − αβ)` and `a = (ln(1 − αβ) + αβ/(1 − αβ) ln αβ)/(1 − β)`
  (`appendix_a_1_coefficients`), and `v = a + b ln K` solves the Bellman equation (1.16) with
  policy `K′ = αβK^α` (`example_1_3_1`, from AKMM Example 4.7 with `A = 1`).
* **(1.20) is the saddle path** (`eq_1_20_saddle`, from AKMM): a solution of (1.19) converges iff
  `C₀ = (1 − αβ)K₀^α`; above, capital becomes nonpositive in finite time; below, the
  transversality expression diverges.
* **Figure 1.4**: under `K_{t+1} = αβK_t^α`, `K_t → K* = (αβ)^{1/(1−α)}`
  (`fig_1_4_converges`).
-/

namespace HM.BasicModels

open Filter Topology

/-- The coefficient `b_s = α ∑_{i<s} (αβ)ⁱ` of `ln K` in the `s`-th value-function iterate
(HM, Appendix A.1, p. 68). -/
noncomputable def lxB (α β : ℝ) (s : ℕ) : ℝ := α * ∑ i ∈ Finset.range s, (α * β) ^ i

/-- The constant `g(b) = ln(1/(1 + βb)) + βb ln(βb/(1 + βb))` produced by one Bellman step
(HM, Appendix A.1, pp. 68–69). -/
noncomputable def lxG (β b : ℝ) : ℝ :=
  Real.log (1 / (1 + β * b)) + β * b * Real.log (β * b / (1 + β * b))

/-- The constants `A_s` of Appendix A.1 (p. 68): `A₀ = 0`, `A_{s+1} = g(b_{s+1}) + βA_s`. -/
noncomputable def lxA (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | s + 1 => lxG β (lxB α β (s + 1)) + β * lxA α β s

/-- The value-function iterates `v₀ = 0`, `v_{s+1}(K) = b_{s+1} ln K + A_s` (HM, A.1). -/
noncomputable def lxV (α β : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | s + 1 => fun K => lxB α β (s + 1) * Real.log K + lxA α β s

/-- HM, Appendix A.1, p. 68: **the first step.** `v₁(K) = max_{0 ≤ K′ < K^α} ln(K^α − K′)`
is attained at `K′ = 0` and equals `α ln K = b₁ ln K + A₀`. -/
theorem appendix_a_1_first_step {α β K : ℝ} (hK : 0 < K) :
    (∀ K' ∈ Set.Ico 0 (K ^ α), Real.log (K ^ α - K') + β * lxV α β 0 K' ≤ lxV α β 1 K) ∧
      Real.log (K ^ α - 0) + β * lxV α β 0 0 = lxV α β 1 K ∧ lxV α β 1 K = α * Real.log K := by
  obtain ⟨h1, h2⟩ := AKMM.DynamicOptimization.eq_4_23 (A := 1) (α := α) one_pos hK
  simp only [one_mul, Real.log_one, zero_add] at h1 h2
  have hv1 : lxV α β 1 K = α * Real.log K := by simp [lxV, lxB, lxA]
  have e0 : ∀ x, lxV α β 0 x = 0 := fun _ => rfl
  refine ⟨fun K' hK' => ?_, ?_, hv1⟩
  · rw [e0, mul_zero, add_zero, hv1, ← h2]; exact h1 K' hK'
  · rw [e0, mul_zero, add_zero, hv1, h2]

/-- `β b_s = ∑_{i=1}^{s} (αβ)ⁱ` and `b_{s+1} = α(1 + βb_s)` (HM, A.1, p. 68). -/
theorem appendix_a_1_coeff (α β : ℝ) (s : ℕ) :
    β * lxB α β s = ∑ i ∈ Finset.range s, (α * β) ^ (i + 1) ∧
      lxB α β (s + 1) = α * (1 + β * lxB α β s) := by
  have h1 : β * lxB α β s = ∑ i ∈ Finset.range s, (α * β) ^ (i + 1) := by
    simp only [lxB, Finset.mul_sum, pow_succ]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [lxB, Finset.sum_range_succ', pow_zero]
  ring

/-- HM, Appendix A.1, p. 68: **one step of value function iteration.** For `s ≥ 1`, if
`v_s(K) = b_s ln K + A_{s−1}`, then `max_{0<K′<K^α} ln(K^α − K′) + βv_s(K′)` is attained at
`K′ = p K^α` with `p = ∑_{i=1}^{s} (αβ)ⁱ / ∑_{i=0}^{s} (αβ)ⁱ`, and its value is
`v_{s+1}(K) = b_{s+1} ln K + A_s`. -/
theorem appendix_a_1_step {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 0 < K) (s : ℕ) :
    (∀ K' ∈ Set.Ioo 0 (K ^ α),
        Real.log (K ^ α - K') + β * lxV α β (s + 1) K' ≤ lxV α β (s + 2) K) ∧
      Real.log (K ^ α - (∑ i ∈ Finset.Ico 1 (s + 2), (α * β) ^ i) /
          (∑ i ∈ Finset.range (s + 2), (α * β) ^ i) * K ^ α) +
        β * lxV α β (s + 1) ((∑ i ∈ Finset.Ico 1 (s + 2), (α * β) ^ i) /
          (∑ i ∈ Finset.range (s + 2), (α * β) ^ i) * K ^ α) = lxV α β (s + 2) K := by
  have hq : 0 < α * β := mul_pos hα hβ
  have hb : 0 < lxB α β (s + 1) := by
    unfold lxB
    exact mul_pos hα (Finset.sum_pos (fun i _ => pow_pos hq i) (by simp))
  obtain ⟨h1, h2⟩ := AKMM.DynamicOptimization.example_4_7_iterate (A := 1) (α := α)
    (a' := lxA α β s) one_pos hβ hb hK
  obtain ⟨hc1, hc2⟩ := appendix_a_1_coeff α β (s + 1)
  set b := lxB α β (s + 1) with hbdef
  have hB : 0 < β * b := mul_pos hβ hb
  -- the policy coefficient
  have hp : (∑ i ∈ Finset.Ico 1 (s + 2), (α * β) ^ i) /
      (∑ i ∈ Finset.range (s + 2), (α * β) ^ i) = β * b / (1 + β * b) := by
    have hn : ∑ i ∈ Finset.Ico 1 (s + 2), (α * β) ^ i = β * b := by
      rw [Finset.sum_Ico_eq_sum_range, hc1]
      exact Finset.sum_congr (by simp) fun i _ => by rw [add_comm]
    have hd : ∑ i ∈ Finset.range (s + 2), (α * β) ^ i = 1 + β * b := by
      rw [Finset.sum_range_succ', hc1, pow_zero, add_comm]
    rw [hn, hd]
  have hvs : ∀ x, lxV α β (s + 1) x = lxA α β s + b * Real.log x := fun x => by
    simp only [lxV, hbdef]; ring
  have hvs2 : lxV α β (s + 2) K = Real.log (1 - β * b * 1 / (1 + β * b)) + β * lxA α β s +
      β * b * Real.log (β * b * 1 / (1 + β * b)) + α * (1 + β * b) * Real.log K := by
    have e1 : lxV α β (s + 2) K = lxB α β (s + 2) * Real.log K + lxA α β (s + 1) := rfl
    have e2 : lxA α β (s + 1) = lxG β b + β * lxA α β s := rfl
    have e3 : (1 : ℝ) - β * b * 1 / (1 + β * b) = 1 / (1 + β * b) := by
      field_simp; ring
    rw [e1, e2, hc2, e3, lxG]
    simp only [mul_one]
    ring
  simp only [one_mul] at h1 h2
  refine ⟨fun K' hK' => ?_, ?_⟩
  · rw [hvs, hvs2, ← h2]
    exact h1 K' hK'
  · have e4 : β * b / (1 + β * b) * K ^ α = β * b * K ^ α / (1 + β * b) := by ring
    rw [hp, e4, hvs, hvs2, ← h2]

/-- HM, Appendix A.1, p. 68: **the policy coefficients converge**,
`∑_{i=1}^{s} (αβ)ⁱ / ∑_{i=0}^{s} (αβ)ⁱ → αβ`, so the policies converge to (1.20)
`K′ = αβK^α`. -/
theorem appendix_a_1_policy_limit {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq1 : α * β < 1) :
    Tendsto (fun s : ℕ => (∑ i ∈ Finset.Ico 1 (s + 1), (α * β) ^ i) /
      (∑ i ∈ Finset.range (s + 1), (α * β) ^ i)) atTop (𝓝 (α * β)) := by
  have hq : 0 < α * β := mul_pos hα hβ
  have hD : Tendsto (fun s : ℕ => ∑ i ∈ Finset.range (s + 1), (α * β) ^ i) atTop
      (𝓝 (1 - α * β)⁻¹) :=
    (hasSum_geometric_of_lt_one hq.le hq1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hne : (1 - α * β)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  have hlim := (hD.sub_const 1).div hD hne
  have hval : ((1 - α * β)⁻¹ - 1) / (1 - α * β)⁻¹ = α * β := by
    have : 1 - α * β ≠ 0 := by linarith
    field_simp; ring
  rw [hval] at hlim
  refine hlim.congr fun s => ?_
  simp only [Pi.div_apply]
  have hn : ∑ i ∈ Finset.Ico 1 (s + 1), (α * β) ^ i =
      ∑ i ∈ Finset.range (s + 1), (α * β) ^ i - 1 := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ' (fun i => (α * β) ^ i), pow_zero,
      Nat.add_sub_cancel, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  rw [hn]

/-- A linear recursion with convergent forcing: if `x_{n+1} = c_n + βx_n` with `0 ≤ β < 1` and
`c_n → c`, then `x_n → c/(1 − β)` (used for the constants `A_s` of HM, Appendix A.1). -/
theorem lx_linear_rec_tendsto {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x c : ℕ → ℝ} {cl : ℝ}
    (hrec : ∀ n, x (n + 1) = c n + β * x n) (hc : Tendsto c atTop (𝓝 cl)) :
    Tendsto x atTop (𝓝 (cl / (1 - β))) := by
  set L := cl / (1 - β) with hL
  have h1β : 0 < 1 - β := by linarith
  have hLeq : L = cl + β * L := by rw [hL]; field_simp; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc (ε * (1 - β) / 2) (by positivity)
  have hbound : ∀ m, |x (N + m) - L| ≤ β ^ m * |x N - L| + ε / 2 := fun m => by
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have hcN := hN (N + m) (by omega)
      rw [Real.dist_eq] at hcN
      have he : x (N + (m + 1)) - L = (c (N + m) - cl) + β * (x (N + m) - L) := by
        rw [← add_assoc, hrec]; linarith [hLeq]
      rw [he]
      calc |c (N + m) - cl + β * (x (N + m) - L)|
          ≤ |c (N + m) - cl| + |β * (x (N + m) - L)| := abs_add_le _ _
        _ = |c (N + m) - cl| + β * |x (N + m) - L| := by rw [abs_mul, abs_of_nonneg hβ0]
        _ ≤ ε * (1 - β) / 2 + β * (β ^ m * |x N - L| + ε / 2) := by
            gcongr
        _ = β ^ (m + 1) * |x N - L| + ε / 2 := by ring
  have hpow : Tendsto (fun m : ℕ => β ^ m * |x N - L|) atTop (𝓝 (0 * |x N - L|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const _
  rw [zero_mul] at hpow
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N + M, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = N + m := ⟨n - N, by omega⟩
  rw [Real.dist_eq]
  have := hbound m
  have := hM m (by omega)
  linarith

/-- HM, Appendix A.1, pp. 68–69: **value function iteration converges** in Example 1.3.1. For
`0 < α, β < 1` and every `K > 0`, `v_s(K) → a + b ln K` with `b = α/(1 − αβ)` and
`a = (ln(1 − αβ) + αβ/(1 − αβ) ln αβ)/(1 − β)`. -/
theorem appendix_a_1_value_limit {α β K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    Tendsto (fun s => lxV α β (s + 1) K) atTop
      (𝓝 (1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) +
        α / (1 - α * β) * Real.log K)) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  set b := α / (1 - α * β) with hbdef
  have hbpos : 0 < b := div_pos hα0 h1q
  have hB : Tendsto (fun s => lxB α β (s + 1)) atTop (𝓝 b) := by
    have := ((hasSum_geometric_of_lt_one hq.le hq1).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).const_mul α
    simpa [lxB, hbdef, div_eq_mul_inv] using this
  -- continuity of `g` at `b`
  have hβb : 0 < 1 + β * b := by positivity
  have hgc : ContinuousAt (lxG β) b := by
    unfold lxG
    have h1 : ContinuousAt (fun y : ℝ => 1 + β * y) b := by fun_prop
    refine ContinuousAt.add ?_ ?_
    · exact ((continuousAt_const.div h1 hβb.ne').log (one_div_pos.2 hβb).ne')
    · refine (continuousAt_const.mul continuousAt_id).mul ?_
      exact ((continuousAt_const.mul continuousAt_id).div h1 hβb.ne').log
        (div_pos (mul_pos hβ0 hbpos) hβb).ne'
  have hG : Tendsto (fun s => lxG β (lxB α β (s + 1))) atTop (𝓝 (lxG β b)) :=
    hgc.tendsto.comp hB
  have hA := lx_linear_rec_tendsto hβ0.le hβ1 (x := lxA α β)
    (c := fun s => lxG β (lxB α β (s + 1))) (fun n => rfl) hG
  have hgb : lxG β b / (1 - β) =
      1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) := by
    have e1 : β * b = α * β / (1 - α * β) := by rw [hbdef]; ring
    have e2 : 1 + β * b = 1 / (1 - α * β) := by rw [e1]; field_simp; ring
    have e3 : β * b / (1 + β * b) = α * β := by rw [e2, e1]; field_simp
    rw [lxG, e3, e2, one_div_one_div, e1]
    ring
  rw [hgb] at hA
  have h := hA.add (hB.mul_const (Real.log K))
  refine h.congr fun s => ?_
  simp only [lxV]
  ring

/-- HM, Appendix A.1, p. 69: **undetermined coefficients.** If `v = a + b ln K` reproduces itself
under the Bellman step, i.e. `b = α(1 + βb)` and `a = βa + ln(1/(1 + βb)) + βb ln(βb/(1 + βb))`,
then `b = α/(1 − αβ)` and `a = (ln(1 − αβ) + αβ/(1 − αβ) ln αβ)/(1 − β)`. -/
theorem appendix_a_1_coefficients {α β a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hb : b = α * (1 + β * b))
    (ha : a = β * a + Real.log (1 / (1 + β * b)) + β * b * Real.log (β * b / (1 + β * b))) :
    b = α / (1 - α * β) ∧
      a = 1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) := by
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 1 - α * β ≠ 0 := by linarith
  have hb' : b = α / (1 - α * β) := by
    rw [eq_div_iff h1q]; linarith
  refine ⟨hb', ?_⟩
  have e1 : β * b = α * β / (1 - α * β) := by rw [hb']; ring
  have e2 : 1 + β * b = 1 / (1 - α * β) := by rw [e1]; field_simp; ring
  have e3 : β * b / (1 + β * b) = α * β := by rw [e2, e1]; field_simp
  rw [e3, e2, one_div_one_div, e1] at ha
  have h1β : 1 - β ≠ 0 := by linarith
  have h2 : a * (1 - β) = Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β) := by
    linarith
  rw [← h2]
  field_simp

/-- HM, Example 1.3.1, p. 15: with `u = ln`, `f(K) = K^α`, `v(K) = a + b ln K`, where
`a = (ln(1 − αβ) + αβ/(1 − αβ) ln αβ)/(1 − β)` and `b = α/(1 − αβ)`, solves the Bellman
equation (1.16): `ln(K^α − K′) + βv(K′) ≤ v(K)` for all `0 < K′ < K^α`, with equality at the
policy (1.20) `K′ = αβK^α`. From AKMM Example 4.7 with `A = 1`. -/
theorem example_1_3_1 {α β K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K) :
    (∀ K' ∈ Set.Ioo 0 (K ^ α), Real.log (K ^ α - K') + β * (1 / (1 - β) *
        (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) +
        α / (1 - α * β) * Real.log K') ≤
      1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) +
        α / (1 - α * β) * Real.log K) ∧
    Real.log (K ^ α - α * β * K ^ α) + β * (1 / (1 - β) *
        (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) +
        α / (1 - α * β) * Real.log (α * β * K ^ α)) =
      1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) +
        α / (1 - α * β) * Real.log K := by
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 1 - α * β ≠ 0 := by linarith
  have ha : (1 / (1 - β)) * (1 / (1 - α * β)) * (Real.log 1 + (1 - α * β) *
      Real.log (1 - α * β) + α * β * Real.log (α * β)) =
      1 / (1 - β) * (Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) := by
    have h1β : 1 - β ≠ 0 := by linarith
    have h1q' : 1 - β * α ≠ 0 := by rw [mul_comm]; exact h1q
    rw [Real.log_one]; field_simp; ring
  obtain ⟨h1, h2⟩ := AKMM.DynamicOptimization.example_4_7 (A := 1) one_pos hα0 hα1 hβ0 hβ1 hK
  simp only [one_mul, mul_one] at h1 h2
  rw [ha] at h1 h2
  exact ⟨h1, h2⟩

/-- HM, (1.20) and §1.3.4, pp. 20–21: **the policy (1.20) is the saddle path** in Example 1.3.1.
For a solution of (1.19) with `u = ln`, `f(K) = K^α` (`δ = 1`), positive consumption and
`K₀ > 0`: if capital stays positive, the path converges to `(K*, C*)`,
`K* = (αβ)^{1/(1−α)}`, iff `C₀ = (1 − αβ)K₀^α`, i.e. `K₁ = αβK₀^α`; if `C₀` is above, capital
becomes nonpositive in finite time; if below, `C_t → 0` and the transversality expression
diverges. From AKMM (`saddle_logCobbDouglas`, `A = 1`). -/
theorem eq_1_20_saddle {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    {k c : ℕ → ℝ}
    (hs : AKMM.DynamicOptimization.saddleSystem (fun x => 1 * x ^ α)
      (fun x => α * 1 * x ^ (α - 1)) (fun x => 1 / x) β 1 k c)
    (hc : ∀ t, 0 < c t) (hk0 : 0 < k 0) :
    ((∀ t, 0 < k t) → ((Tendsto k atTop (𝓝 ((α * β * 1) ^ (1 / (1 - α)))) ∧
        Tendsto c atTop (𝓝 ((1 - α * β) * 1 * ((α * β * 1) ^ (1 / (1 - α))) ^ α))) ↔
        c 0 = (1 - α * β) * 1 * k 0 ^ α)) ∧
      ((1 - α * β) * 1 * k 0 ^ α < c 0 → ∃ T, (∀ s, s ≤ T → 0 < k s) ∧ k (T + 1) ≤ 0) ∧
      ((∀ t, 0 < k t) → c 0 < (1 - α * β) * 1 * k 0 ^ α →
        Tendsto c atTop (𝓝 0) ∧
        Tendsto (fun t => β ^ (t + 1) * (1 / c (t + 1)) *
          (α * 1 * k (t + 1) ^ (α - 1) + 1 - 1) * k (t + 1)) atTop atTop) :=
  AKMM.DynamicOptimization.saddle_logCobbDouglas one_pos hα0 hα1 hβ0 hβ1 hs hc hk0

/-- HM, Figure 1.4, p. 21: under (1.20) `K_{t+1} = αβK_t^α` capital converges to the stationary
stock `K* = (αβ)^{1/(1−α)}` from any `K₀ > 0`, and `K*` is the fixed point of (1.20). -/
theorem fig_1_4_converges {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) {K : ℕ → ℝ}
    (hK0 : 0 < K 0) (hK : ∀ t, K (t + 1) = α * β * K t ^ α) :
    α * β * ((α * β) ^ (1 / (1 - α))) ^ α = (α * β) ^ (1 / (1 - α)) ∧
      Tendsto K atTop (𝓝 ((α * β) ^ (1 / (1 - α)))) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  set Ks := (α * β) ^ (1 / (1 - α)) with hKs
  have hKspos : 0 < Ks := Real.rpow_pos_of_pos hq _
  have hlogKs : Real.log Ks = Real.log (α * β) / (1 - α) := by
    rw [hKs, Real.log_rpow hq]; ring
  have h1α : 1 - α ≠ 0 := by linarith
  have hfix : α * β * Ks ^ α = Ks := by
    have h1 : Real.log (α * β * Ks ^ α) = Real.log Ks := by
      rw [Real.log_mul hq.ne' (Real.rpow_pos_of_pos hKspos _).ne', Real.log_rpow hKspos,
        hlogKs]
      field_simp; ring
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos hq (Real.rpow_pos_of_pos hKspos _)))
      (Set.mem_Ioi.2 hKspos) h1
  refine ⟨hfix, ?_⟩
  have hpos : ∀ t, 0 < K t := fun t => by
    induction t with
    | zero => exact hK0
    | succ t ih => rw [hK]; exact mul_pos hq (Real.rpow_pos_of_pos ih _)
  have hlog : ∀ t, Real.log (K t) - Real.log Ks = α ^ t * (Real.log (K 0) - Real.log Ks) :=
    fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, mul_comm (α ^ t) α, mul_assoc, ← ih, hK,
        Real.log_mul hq.ne' (Real.rpow_pos_of_pos (hpos t) _).ne', Real.log_rpow (hpos t),
        hlogKs]
      field_simp; ring
  have h1 : Tendsto (fun t => α ^ t * (Real.log (K 0) - Real.log Ks)) atTop
      (𝓝 (0 * (Real.log (K 0) - Real.log Ks))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const _
  rw [zero_mul] at h1
  have h2 : Tendsto (fun t => Real.exp (Real.log (K t) - Real.log Ks + Real.log Ks)) atTop
      (𝓝 (Real.exp (0 + Real.log Ks))) :=
    (Real.continuous_exp.tendsto _).comp ((h1.congr fun t => (hlog t).symm).add_const _)
  rw [zero_add, Real.exp_log hKspos] at h2
  exact h2.congr fun t => by rw [sub_add_cancel, Real.exp_log (hpos t)]

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Models with analytical solution

HM, §1.3.5, pp. 21–24.

* **Hercowitz–Sampson** (log utility, `K′ = K^{1−δ}I^δ`, `I = K^α − C`): the partial derivatives
  of the transition (`hs_partials`); the value function `a + b ln K` with
  `b = α/(1 − β(1 − δ) − αβδ)` solves the Bellman equation with the constant investment rate
  `s = αβδ/(1 − β(1 − δ))` (`hs_bellman`); the policies are `K′ = k₀K^{k₁}`,
  `C = (1 − k₀^{1/δ})K^α` with `k₀ = s^δ`, `k₁ = 1 − δ + αδ` (`hs_policy`).
* **Isoelastic maximisation** (`an_ces_max`): `(Y − k)^{1−η}/(1 − η) + P k^{1−η}/(1 − η)` is
  maximised on `(0, Y)` at `k = sY` with `(s/(1 − s))^η = P`, with value
  `(1 − s)^{−η}Y^{1−η}/(1 − η)`.
* **Benhabib–Rustichini** (two vintages, `η = ε`): `V = (PK₁^{1−η} + QK₂^{1−η} + R)/(1 − η)` solves
  the Bellman equation with `K₁′ = sY` iff `s^η = βa₁ + β²a₂δ^{1−η}` (`br_bellman`), the book's
  savings rate (p. 23).
* **Antony–Maußner** (CES adjustment costs): `V = (BK^{1−ε} + D)/(1 − ε)` solves the Bellman
  equation with `I = sY` where `s^ε = (1 − b)βδ/(1 − β(1 − δ)) = ∑_{j≥1}(1 − b)δ(1 − δ)^{j−1}βʲ`
  (`am_bellman`, `am_series`). The book prints `∑(1 − b)(1 − δ)δ^{j−1}βʲ`, with `δ` and `1 − δ`
  swapped; the two differ unless `δ = 1/2` (`am_printed_false`).
* **The linear-quadratic model**: (1.22b) from the Euler equation (`eq_1_22b`); the coefficient
  equations (1.23) have the two roots `c₂ = 0` and `c₂ = A − 1/(βA)` (`eq_1_23`; the book gives
  only the second); the policy `K′ = K/(βA) − c₁`, `K*`, `C* = u₁/u₂` (`lq_steady`); for
  `A > 1/β` capital converges, consumption tends to `u₁/u₂` and the transversality condition
  holds (`lq_converges`).
-/

namespace HM.BasicModels

open Filter Topology

/-! ### Hercowitz–Sampson -/

/-- HM, (1.21), p. 22 (and Problem 1.3, part 1): the partial derivatives of the transition
`K′ = K^{1−δ}(K^α − C)^δ`: with respect to `C` it is `−δK′/I`, with respect to `K` it is
`K′((1 − δ)/K + αδK^{α−1}/I)`, where `I = K^α − C > 0`. -/
theorem hs_partials {α δ K C : ℝ} (hK : 0 < K) (hI : 0 < K ^ α - C) :
    HasDerivAt (fun c => K ^ (1 - δ) * (K ^ α - c) ^ δ)
      (-(δ * (K ^ (1 - δ) * (K ^ α - C) ^ δ) / (K ^ α - C))) C ∧
    HasDerivAt (fun k => k ^ (1 - δ) * (k ^ α - C) ^ δ)
      (K ^ (1 - δ) * (K ^ α - C) ^ δ * ((1 - δ) / K + α * δ * K ^ (α - 1) / (K ^ α - C))) K := by
  have hIr : (K ^ α - C) ^ (δ - 1) = (K ^ α - C) ^ δ / (K ^ α - C) := by
    rw [Real.rpow_sub_one hI.ne']
  have hKr : K ^ (1 - δ - 1) = K ^ (1 - δ) / K := by rw [Real.rpow_sub_one hK.ne']
  constructor
  · have h1 : HasDerivAt (fun c => K ^ α - c) (-1) C := by
      simpa using (hasDerivAt_id C).const_sub (K ^ α)
    have h2 := (h1.rpow_const (p := δ) (Or.inl hI.ne')).const_mul (K ^ (1 - δ))
    convert h2 using 1
    rw [hIr]; ring
  · have h1 : HasDerivAt (fun k => k ^ α - C) (α * K ^ (α - 1)) K :=
      (Real.hasDerivAt_rpow_const (Or.inl hK.ne')).sub_const C
    have h2 := h1.rpow_const (p := δ) (Or.inl hI.ne')
    have h3 : HasDerivAt (fun k => k ^ (1 - δ)) ((1 - δ) * K ^ (1 - δ - 1)) K :=
      Real.hasDerivAt_rpow_const (Or.inl hK.ne')
    convert h3.mul h2 using 1
    rw [hIr, hKr]
    field_simp

/-- HM, p. 22 and Problem 1.3: **the Hercowitz–Sampson value function.** Let `0 < α, β, δ < 1`,
`s = αβδ/(1 − β(1 − δ))`, `b = α/(1 − β(1 − δ) − αβδ)` and `a = (ln(1 − s) + βbδ ln s)/(1 − β)`.
Then `V(K) = a + b ln K` solves the Bellman equation
`V(K) = max_{0<I<K^α} ln(K^α − I) + βV(K^{1−δ}I^δ)`, and the maximum is attained at `I = sK^α`. -/
theorem hs_bellman {α β δ K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 < δ) (hK : 0 < K) :
    let s := α * β * δ / (1 - β * (1 - δ))
    let b := α / (1 - β * (1 - δ) - α * β * δ)
    let a := (Real.log (1 - s) + β * b * δ * Real.log s) / (1 - β)
    (∀ I ∈ Set.Ioo 0 (K ^ α), Real.log (K ^ α - I) +
        β * (a + b * Real.log (K ^ (1 - δ) * I ^ δ)) ≤ a + b * Real.log K) ∧
      Real.log (K ^ α - s * K ^ α) + β * (a + b * Real.log (K ^ (1 - δ) * (s * K ^ α) ^ δ)) =
        a + b * Real.log K := by
  intro s b a
  have hD : 0 < 1 - β * (1 - δ) - α * β * δ := by nlinarith [mul_pos hβ0 hδ0]
  have hE : 0 < 1 - β * (1 - δ) := by nlinarith
  have h1β : (1 : ℝ) - β ≠ 0 := by linarith
  have hb : 0 < b := div_pos hα0 hD
  have hB : 0 < β * b * δ := by positivity
  have hY : 0 < K ^ α := Real.rpow_pos_of_pos hK α
  have hD' := hD.ne'
  have hE' := hE.ne'
  have e1 : β * b * δ = α * β * δ / (1 - β * (1 - δ) - α * β * δ) := by
    simp only [b]; field_simp
  have e2 : 1 + β * b * δ = (1 - β * (1 - δ)) / (1 - β * (1 - δ) - α * β * δ) := by
    rw [e1]; field_simp; ring
  have hs : β * b * δ / (1 + β * b * δ) = s := by
    rw [e2, e1]; simp only [s]; field_simp
  have hbD : b * (1 - β * (1 - δ) - α * β * δ) = α := by simp only [b]; field_simp
  have ea : a * (1 - β) = Real.log (1 - s) + β * b * δ * Real.log s := by
    simp only [a]; field_simp
  clear_value a b s
  have hs0 : 0 < s := by rw [← hs]; positivity
  have hs1 : s < 1 := by rw [← hs, div_lt_one (by positivity)]; linarith
  have hlogT : ∀ I, 0 < I → Real.log (K ^ (1 - δ) * I ^ δ) =
      (1 - δ) * Real.log K + δ * Real.log I := fun I hI => by
    rw [Real.log_mul (Real.rpow_pos_of_pos hK _).ne' (Real.rpow_pos_of_pos hI _).ne',
      Real.log_rpow hK, Real.log_rpow hI]
  have hmax := fun (I : ℝ) (h0 : 0 < I) (h1 : I < K ^ α) =>
    AKMM.DynamicOptimization.vfe_log_max hY hB h0 h1
  have hsY : β * b * δ * K ^ α / (1 + β * b * δ) = s * K ^ α := by rw [← hs]; ring
  have hval : Real.log (K ^ α - s * K ^ α) + β * b * δ * Real.log (s * K ^ α) +
      β * (a + b * (1 - δ) * Real.log K) = a + b * Real.log K := by
    have e3 : K ^ α - s * K ^ α = (1 - s) * K ^ α := by ring
    rw [e3, Real.log_mul (by linarith) hY.ne', Real.log_mul hs0.ne' hY.ne', Real.log_rpow hK]
    have eb : α + β * b * δ * α + β * b * (1 - δ) = b := by linarith [hbD]
    linear_combination (-1 : ℝ) * ea + Real.log K * eb
  refine ⟨fun I hI => ?_, ?_⟩
  · have h1 := hmax I hI.1 hI.2
    rw [hsY] at h1
    rw [hlogT I hI.1]
    linarith [hval]
  · rw [hlogT _ (mul_pos hs0 hY)]
    linarith [hval]

/-- HM, p. 22 and Problem 1.3, parts 2–4: **the Hercowitz–Sampson policies.** With investment
`I = sK^α`, `s = αβδ/(1 − β(1 − δ))`, next period's capital is `K′ = k₀K^{k₁}` with
`k₀ = s^δ = (αβδ/(1 − β(1 − δ)))^δ`, `k₁ = 1 − δ + αδ`, and consumption is
`C = c₀K^{c₁} = (1 − k₀^{1/δ})K^α` with `c₀ = 1 − s`, `c₁ = α`. -/
theorem hs_policy {α β δ K : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ)
    (hK : 0 < K) :
    let s := α * β * δ / (1 - β * (1 - δ))
    K ^ (1 - δ) * (s * K ^ α) ^ δ = s ^ δ * K ^ (1 - δ + α * δ) ∧
      K ^ α - s * K ^ α = (1 - (s ^ δ) ^ (1 / δ)) * K ^ α := by
  intro s
  have hE : 0 < 1 - β * (1 - δ) := by nlinarith
  have hs0 : 0 < s := by positivity
  refine ⟨?_, ?_⟩
  · rw [Real.mul_rpow hs0.le (Real.rpow_nonneg hK.le _), ← Real.rpow_mul hK.le,
      Real.rpow_add hK]
    ring
  · rw [← Real.rpow_mul hs0.le, mul_one_div_cancel hδ0.ne', Real.rpow_one]
    ring

/-! ### Isoelastic utility: the maximisation step -/

/-- HM, §1.3.5, pp. 22–23: **the isoelastic maximisation.** For `η > 0`, `η ≠ 1`, `Y > 0`,
`0 < s < 1` and `P = (s/(1 − s))^η`, the function `(Y − k)^{1−η}/(1 − η) + P k^{1−η}/(1 − η)` is
maximised on `(0, Y)` at `k = sY`, and its maximum is `(1 − s)^{−η}Y^{1−η}/(1 − η)`. -/
theorem an_ces_max {η Y P s : ℝ} (hη0 : 0 < η) (hη1 : η ≠ 1) (hY : 0 < Y) (hs0 : 0 < s)
    (hs1 : s < 1) (hP : P = (s / (1 - s)) ^ η) :
    (∀ k ∈ Set.Ioo 0 Y, (Y - k) ^ (1 - η) / (1 - η) + P * (k ^ (1 - η) / (1 - η)) ≤
      (Y - s * Y) ^ (1 - η) / (1 - η) + P * ((s * Y) ^ (1 - η) / (1 - η))) ∧
    (Y - s * Y) ^ (1 - η) / (1 - η) + P * ((s * Y) ^ (1 - η) / (1 - η)) =
      (1 - s) ^ (-η) * Y ^ (1 - η) / (1 - η) := by
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη1)
  have h1s : 0 < 1 - s := by linarith
  have hP0 : 0 < P := by rw [hP]; exact Real.rpow_pos_of_pos (div_pos hs0 h1s) _
  set φ : ℝ → ℝ := fun k => (Y - k) ^ (1 - η) / (1 - η) + P * (k ^ (1 - η) / (1 - η)) with hφ
  set φ' : ℝ → ℝ := fun k => -(Y - k) ^ (-η) + P * k ^ (-η) with hφ'
  have hd : ∀ k ∈ Set.Ioo 0 Y, HasDerivAt φ (φ' k) k := by
    intro k hk
    have hYk : 0 < Y - k := sub_pos.2 hk.2
    have h1 : HasDerivAt (fun k => Y - k) (-1) k := by
      simpa using (hasDerivAt_id k).const_sub Y
    have h2 := (h1.rpow_const (p := 1 - η) (Or.inl hYk.ne')).div_const (1 - η)
    have h3 := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hk.1.ne')).div_const
      (1 - η)).const_mul P
    convert h2.add h3 using 1
    simp only [hφ', sub_sub_cancel_left]
    field_simp
  have hconc : ConcaveOn ℝ (Set.Ioo 0 Y) φ := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioo 0 Y)
      (fun k hk => (hd k hk).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun k hk => (hd k hk).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro a ha b hb hab
      rw [(hd a ha).deriv, (hd b hb).deriv]
      simp only [hφ']
      have e1 : (Y - b) ^ (-η) ≥ (Y - a) ^ (-η) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.2 hb.2) (by linarith) (by linarith)
      have e2 : b ^ (-η) ≤ a ^ (-η) := Real.rpow_le_rpow_of_nonpos ha.1 hab (by linarith)
      nlinarith
  have hsY : s * Y ∈ Set.Ioo 0 Y := ⟨mul_pos hs0 hY, by nlinarith⟩
  have hzero : φ' (s * Y) = 0 := by
    simp only [hφ', hP]
    have e1 : Y - s * Y = (1 - s) * Y := by ring
    rw [e1, Real.div_rpow hs0.le h1s.le, Real.mul_rpow h1s.le hY.le, Real.mul_rpow hs0.le hY.le,
      Real.rpow_neg h1s.le, Real.rpow_neg hs0.le]
    have : s ^ η ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
    field_simp
    ring
  refine ⟨fun k hk => ?_, ?_⟩
  · have := DPExtensions.EulerTransversality.concave_tangent hconc hsY hk (hd _ hsY)
    rw [hzero, zero_mul, add_zero] at this
    exact this
  · have e1 : Y - s * Y = (1 - s) * Y := by ring
    have hx' : (1 : ℝ) - η = 1 + -η := by ring
    have ha : (1 - s) ^ (1 - η) = (1 - s) * (1 - s) ^ (-η) := by
      rw [hx', Real.rpow_add h1s, Real.rpow_one]
    have hb : s ^ (1 - η) = s * s ^ (-η) := by
      rw [hx', Real.rpow_add hs0, Real.rpow_one]
    have hc : s ^ η * s ^ (-η) = 1 := by
      rw [← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero]
    have hPe : P = s ^ η * (1 - s) ^ (-η) := by
      rw [hP, Real.div_rpow hs0.le h1s.le, div_eq_mul_inv, ← Real.rpow_neg h1s.le]
    have hPs : P * s ^ (1 - η) = s * (1 - s) ^ (-η) := by
      rw [hPe, hb]; linear_combination (s * (1 - s) ^ (-η)) * hc
    have h2 : P * (s ^ (1 - η) * Y ^ (1 - η) / (1 - η)) =
        s * (1 - s) ^ (-η) * Y ^ (1 - η) / (1 - η) := by rw [← hPs]; ring
    rw [e1, Real.mul_rpow h1s.le hY.le, Real.mul_rpow hs0.le hY.le, ha, h2]
    ring

/-- HM, p. 23 (and Problem 1.4): **the Benhabib–Rustichini savings rate.** Let `η = ε > 0`,
`η ≠ 1`, `0 < β < 1`, output `Y = (a₁K₁^{1−η} + a₂K₂^{1−η} + e)^{1/(1−η)}` (`e = a₃L^{1−η}` is
the labour term; `e = 0` in Problem 1.4), `K₂′ = δK₁`, `K₁′ = Y − C`. If
`s^η = βa₁ + β²a₂δ^{1−η}` with `0 < s < 1`, then with `Q = (1 − s)^{−η}a₂`,
`P = (1 − s)^{−η}a₁ + βQδ^{1−η}`, `R = (1 − s)^{−η}e/(1 − β)`, the function
`V(K₁, K₂) = (PK₁^{1−η} + QK₂^{1−η} + R)/(1 − η)` solves the Bellman equation, the maximum being
attained at `K₁′ = sY`. -/
theorem br_bellman {η β δ a₁ a₂ e s K₁ K₂ : ℝ} (hη0 : 0 < η) (hη1 : η ≠ 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hs0 : 0 < s) (hs1 : s < 1)
    (hsη : s ^ η = β * a₁ + β ^ 2 * a₂ * δ ^ (1 - η)) (hK₁ : 0 < K₁)
    (hX : 0 < a₁ * K₁ ^ (1 - η) + a₂ * K₂ ^ (1 - η) + e) :
    let Y := (a₁ * K₁ ^ (1 - η) + a₂ * K₂ ^ (1 - η) + e) ^ (1 / (1 - η))
    let Q := (1 - s) ^ (-η) * a₂
    let P := (1 - s) ^ (-η) * a₁ + β * Q * δ ^ (1 - η)
    let R := (1 - s) ^ (-η) * e / (1 - β)
    let V := fun k₁ k₂ : ℝ => (P * k₁ ^ (1 - η) + Q * k₂ ^ (1 - η) + R) / (1 - η)
    (∀ k ∈ Set.Ioo 0 Y, (Y - k) ^ (1 - η) / (1 - η) + β * V k (δ * K₁) ≤ V K₁ K₂) ∧
      (Y - s * Y) ^ (1 - η) / (1 - η) + β * V (s * Y) (δ * K₁) = V K₁ K₂ := by
  intro Y Q P R V
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη1)
  have h1β : (1 : ℝ) - β ≠ 0 := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX _
  have hYx : Y ^ (1 - η) = a₁ * K₁ ^ (1 - η) + a₂ * K₂ ^ (1 - η) + e := by
    simp only [Y]
    rw [← Real.rpow_mul hX.le, one_div_mul_cancel hx, Real.rpow_one]
  have hβP : β * P = (s / (1 - s)) ^ η := by
    simp only [P, Q]
    rw [Real.div_rpow hs0.le h1s.le, hsη, Real.rpow_neg h1s.le]
    field_simp
  have hR : R * (1 - β) = (1 - s) ^ (-η) * e := by
    simp only [R]; field_simp
  have hPdef : P = (1 - s) ^ (-η) * a₁ + β * Q * δ ^ (1 - η) := rfl
  have hQdef : Q = (1 - s) ^ (-η) * a₂ := rfl
  clear_value Y P Q R
  obtain ⟨hmax, hval⟩ := an_ces_max hη0 hη1 hY hs0 hs1 hβP
  have hδK : (δ * K₁) ^ (1 - η) = δ ^ (1 - η) * K₁ ^ (1 - η) :=
    Real.mul_rpow hδ.le hK₁.le
  have hVrhs : ∀ k, (Y - k) ^ (1 - η) / (1 - η) + β * V k (δ * K₁) =
      (Y - k) ^ (1 - η) / (1 - η) + β * P * (k ^ (1 - η) / (1 - η)) +
        β * (Q * (δ ^ (1 - η) * K₁ ^ (1 - η)) + R) / (1 - η) := fun k => by
    simp only [V, hδK]; ring
  have hnum : (1 - s) ^ (-η) * (a₁ * K₁ ^ (1 - η) + a₂ * K₂ ^ (1 - η) + e) +
      β * (Q * (δ ^ (1 - η) * K₁ ^ (1 - η)) + R) = P * K₁ ^ (1 - η) + Q * K₂ ^ (1 - η) + R := by
    rw [hPdef, hQdef]; linear_combination (-1 : ℝ) * hR
  have hfinal : (1 - s) ^ (-η) * Y ^ (1 - η) / (1 - η) +
      β * (Q * (δ ^ (1 - η) * K₁ ^ (1 - η)) + R) / (1 - η) = V K₁ K₂ := by
    simp only [V]
    rw [hYx, ← hnum]
    ring
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hVrhs, ← hfinal, ← hval]
    have := hmax k hk
    linarith
  · rw [hVrhs, ← hfinal, ← hval]

/-- HM, p. 23: **the Antony–Maußner savings rate**, corrected. Let `ε > 0`, `ε ≠ 1`,
`0 < β < 1`, `0 < δ < 1`, output `Y = (bL^{1−ε} + (1 − b)K^{1−ε})^{1/(1−ε)}`, the transition
`K′^{1−ε} = (1 − δ)K^{1−ε} + δI^{1−ε}` and utility `C^{1−ε}/(1 − ε)` (`η = ε`). If
`s^ε = (1 − b)βδ/(1 − β(1 − δ))` with `0 < s < 1`, then with `B = (1 − s)^{−ε}(1 − b)/(1 −
β(1 − δ))` and `D = (1 − s)^{−ε}bL^{1−ε}/(1 − β)`, `V(K) = (BK^{1−ε} + D)/(1 − ε)` solves the
Bellman equation, the maximum being attained at `I = sY`. -/
theorem am_bellman {ε β δ b L s K : ℝ} (hε0 : 0 < ε) (hε1 : ε ≠ 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 < δ) (hs0 : 0 < s) (hs1 : s < 1)
    (hsε : s ^ ε = (1 - b) * β * δ / (1 - β * (1 - δ)))
    (hX : 0 < b * L ^ (1 - ε) + (1 - b) * K ^ (1 - ε)) :
    let Y := (b * L ^ (1 - ε) + (1 - b) * K ^ (1 - ε)) ^ (1 / (1 - ε))
    let B := (1 - s) ^ (-ε) * (1 - b) / (1 - β * (1 - δ))
    let D := (1 - s) ^ (-ε) * (b * L ^ (1 - ε)) / (1 - β)
    let V := fun x : ℝ => (B * x + D) / (1 - ε)
    (∀ I ∈ Set.Ioo 0 Y, (Y - I) ^ (1 - ε) / (1 - ε) +
        β * V ((1 - δ) * K ^ (1 - ε) + δ * I ^ (1 - ε)) ≤ V (K ^ (1 - ε))) ∧
      (Y - s * Y) ^ (1 - ε) / (1 - ε) +
        β * V ((1 - δ) * K ^ (1 - ε) + δ * (s * Y) ^ (1 - ε)) = V (K ^ (1 - ε)) := by
  intro Y B D V
  have hx : (1 : ℝ) - ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε1)
  have h1β : (1 : ℝ) - β ≠ 0 := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hE : 0 < 1 - β * (1 - δ) := by nlinarith
  have hE' := hE.ne'
  have hY : 0 < Y := Real.rpow_pos_of_pos hX _
  have hYx : Y ^ (1 - ε) = b * L ^ (1 - ε) + (1 - b) * K ^ (1 - ε) := by
    simp only [Y]
    rw [← Real.rpow_mul hX.le, one_div_mul_cancel hx, Real.rpow_one]
  have hβB : β * B * δ = (s / (1 - s)) ^ ε := by
    simp only [B]
    rw [Real.div_rpow hs0.le h1s.le, hsε, Real.rpow_neg h1s.le]
    field_simp
  have hB : B * (1 - β * (1 - δ)) = (1 - s) ^ (-ε) * (1 - b) := by
    simp only [B]; field_simp
  have hD : D * (1 - β) = (1 - s) ^ (-ε) * (b * L ^ (1 - ε)) := by
    simp only [D]; field_simp
  clear_value Y B D
  obtain ⟨hmax, hval⟩ := an_ces_max hε0 hε1 hY hs0 hs1 hβB
  have hVrhs : ∀ I, (Y - I) ^ (1 - ε) / (1 - ε) +
      β * V ((1 - δ) * K ^ (1 - ε) + δ * I ^ (1 - ε)) =
      (Y - I) ^ (1 - ε) / (1 - ε) + β * B * δ * (I ^ (1 - ε) / (1 - ε)) +
        β * (B * ((1 - δ) * K ^ (1 - ε)) + D) / (1 - ε) := fun I => by
    simp only [V]; ring
  have hnum : (1 - s) ^ (-ε) * (b * L ^ (1 - ε) + (1 - b) * K ^ (1 - ε)) +
      β * (B * ((1 - δ) * K ^ (1 - ε)) + D) = B * K ^ (1 - ε) + D := by
    linear_combination (-1 : ℝ) * hD + (-K ^ (1 - ε)) * hB
  have hfinal : (1 - s) ^ (-ε) * Y ^ (1 - ε) / (1 - ε) +
      β * (B * ((1 - δ) * K ^ (1 - ε)) + D) / (1 - ε) = V (K ^ (1 - ε)) := by
    simp only [V]
    rw [hYx, ← hnum]
    ring
  refine ⟨fun I hI => ?_, ?_⟩
  · rw [hVrhs, ← hfinal, ← hval]
    have := hmax I hI
    linarith
  · rw [hVrhs, ← hfinal, ← hval]

/-- HM, p. 23: the series in the Antony–Maußner savings rate, with the exponents placed
correctly: `∑_{j≥1} (1 − b)δ(1 − δ)^{j−1}βʲ = (1 − b)βδ/(1 − β(1 − δ))` for `0 ≤ β < 1`,
`0 ≤ δ ≤ 1`. -/
theorem am_series {β δ b : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    HasSum (fun j : ℕ => (1 - b) * δ * (1 - δ) ^ j * β ^ (j + 1))
      ((1 - b) * β * δ / (1 - β * (1 - δ))) := by
  have hq0 : 0 ≤ β * (1 - δ) := mul_nonneg hβ0 (by linarith)
  have hq1 : β * (1 - δ) < 1 := by nlinarith
  have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((1 - b) * δ * β)
  have hne : 1 - β * (1 - δ) ≠ 0 := by linarith
  convert h using 1
  · funext j; rw [mul_pow, pow_succ]; ring
  · field_simp

/-- HM, p. 23: **the printed Antony–Maußner savings rate is wrong.** The book prints
`s^ε = ∑_{j≥1}(1 − b)(1 − δ)δ^{j−1}βʲ`, with `δ` and `1 − δ` swapped. At `β = 1/2`, `δ = 1/4`,
`b = 1/2` the printed series sums to `3/14`, while the savings rate that solves the model has
`s^ε = 1/10` (`am_bellman`, `am_series`). -/
theorem am_printed_false :
    HasSum (fun j : ℕ => (1 - 1 / 2 : ℝ) * (1 - 1 / 4) * (1 / 4) ^ j * (1 / 2) ^ (j + 1))
      (3 / 14) ∧
    HasSum (fun j : ℕ => (1 - 1 / 2 : ℝ) * (1 / 4) * (1 - 1 / 4) ^ j * (1 / 2) ^ (j + 1))
      (1 / 10) ∧ (3 / 14 : ℝ) ≠ 1 / 10 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1)).mul_left ((1 - 1 / 2 : ℝ) * (1 - 1 / 4) * (1 / 2))
    convert h using 1
    · funext j
      rw [show (1 / 8 : ℝ) = 1 / 4 * (1 / 2) by norm_num, mul_pow, pow_succ]
      ring
    · norm_num
  · have h := am_series (b := 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
    convert h using 1
    norm_num

/-! ### The linear-quadratic model -/

/-- HM, (1.22b), p. 24: with `u(C) = u₁C − u₂C²/2` (`u′(C) = u₁ − u₂C`) and `f(K) = AK`, the
Euler equation `u′(C_t) = βAu′(C_{t+1})` is equivalent to
`C_{t+1} = (u₁/u₂)(1 − 1/(βA)) + C_t/(βA)`. -/
theorem eq_1_22b {u₁ u₂ β A Ct Ct1 : ℝ} (hu₂ : 0 < u₂) (hβ : 0 < β) (hA : 0 < A) :
    u₁ - u₂ * Ct = β * A * (u₁ - u₂ * Ct1) ↔
      Ct1 = u₁ / u₂ * (1 - 1 / (β * A)) + 1 / (β * A) * Ct := by
  have hβA : 0 < β * A := mul_pos hβ hA
  have hu : u₂ ≠ 0 := hu₂.ne'
  have hT : u₂ * (β * A) * (u₁ / u₂ * (1 - 1 / (β * A)) + 1 / (β * A) * Ct) =
      u₁ * (β * A) - u₁ + u₂ * Ct := by field_simp
  constructor <;> intro h
  · apply mul_left_cancel₀ (mul_ne_zero hu hβA.ne')
    rw [hT]; linear_combination h
  · rw [h]; field_simp; ring

/-- HM, (1.23), p. 24: **undetermined coefficients in the LQ model.** The guess `C = c₁ + c₂K`
satisfies (1.22b) along (1.22a) for every `K` iff `c₂(A − c₂) = c₂/(βA)` (the `K` coefficient)
and (1.23a) `0 = c₁(1 − c₂ − 1/(βA)) − (u₁/u₂)(1 − 1/(βA))`. The first condition has the two
roots `c₂ = 0` and (1.23b) `c₂ = A − 1/(βA)`; the book reports only the second. -/
theorem eq_1_23 {u₁ u₂ β A c₁ c₂ : ℝ} :
    ((∀ K, c₁ + c₂ * (A * K - c₁ - c₂ * K) = u₁ / u₂ * (1 - 1 / (β * A)) +
        1 / (β * A) * (c₁ + c₂ * K)) ↔
      ((c₂ = 0 ∨ c₂ = A - 1 / (β * A)) ∧
        0 = c₁ * (1 - c₂ - 1 / (β * A)) - u₁ / u₂ * (1 - 1 / (β * A)))) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hc : c₂ * (A - c₂ - 1 / (β * A)) = 0 := by linear_combination h1 - h0
    refine ⟨?_, by linear_combination -h0⟩
    rcases mul_eq_zero.1 hc with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro ⟨hc2, hc1⟩ K
    have hc : c₂ * (A - c₂ - 1 / (β * A)) = 0 := by
      rcases hc2 with h | h <;> rw [h] <;> ring
    linear_combination -hc1 + K * hc

/-- HM, p. 24: **the LQ policy and steady state.** With `c₂ = A − 1/(βA)` and
`c₁ = (u₁/u₂)(1 − 1/(βA))/(1 − A)` (`A ≠ 1`, from (1.23a)), the capital policy is
`h(K) = AK − c₁ − c₂K = K/(βA) − c₁`; its fixed point is `K* = c₁/(1/(βA) − 1)` (`βA ≠ 1`), and
consumption there is `C* = c₁ + c₂K* = u₁/u₂`. -/
theorem lq_steady {u₁ u₂ β A : ℝ} (hu₂ : 0 < u₂) (hβ : 0 < β) (hA : 0 < A) (hA1 : A ≠ 1)
    (hβA : β * A ≠ 1) :
    let c₂ := A - 1 / (β * A)
    let c₁ := u₁ / u₂ * (1 - 1 / (β * A)) / (1 - A)
    let Ks := c₁ / (1 / (β * A) - 1)
    (0 = c₁ * (1 - c₂ - 1 / (β * A)) - u₁ / u₂ * (1 - 1 / (β * A))) ∧
      (∀ K, A * K - c₁ - c₂ * K = 1 / (β * A) * K - c₁) ∧
      1 / (β * A) * Ks - c₁ = Ks ∧ c₁ + c₂ * Ks = u₁ / u₂ := by
  intro c₂ c₁ Ks
  have h1A : 1 - A ≠ 0 := sub_ne_zero.2 (Ne.symm hA1)
  have hq : 1 / (β * A) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, div_eq_one_iff_eq (mul_pos hβ hA).ne']; exact fun h => hβA h.symm
  have hβA0 : β * A ≠ 0 := (mul_pos hβ hA).ne'
  refine ⟨?_, fun K => by simp only [c₂]; ring, ?_, ?_⟩
  · simp only [c₁, c₂]; field_simp; ring
  · simp only [Ks]; field_simp; ring
  · simp only [Ks, c₁, c₂]
    have hu : u₂ ≠ 0 := hu₂.ne'
    have hq' : 1 - β * A ≠ 0 := fun h => hβA (by linarith)
    field_simp
    ring

/-- HM, p. 24: **convergence in the LQ model.** If `A > 1/β` (`0 < β`), then from any `K₀` the
capital stock under `K_{t+1} = K_t/(βA) − c₁` converges to `K* = c₁/(1/(βA) − 1)`; consumption
`C_t = c₁ + c₂K_t` converges to `c₁ + c₂K*`, and if the latter equals the bliss level `u₁/u₂`
the transversality condition `βᵗu′(C_t)K_{t+1} → 0` holds. -/
theorem lq_converges {u₁ u₂ β A c₁ c₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 1 / β < A)
    {K : ℕ → ℝ} (hK : ∀ t, K (t + 1) = 1 / (β * A) * K t - c₁)
    (hCs : c₁ + c₂ * (c₁ / (1 / (β * A) - 1)) = u₁ / u₂) (hu₂ : 0 < u₂) :
    Tendsto K atTop (𝓝 (c₁ / (1 / (β * A) - 1))) ∧
      Tendsto (fun t => c₁ + c₂ * K t) atTop (𝓝 (u₁ / u₂)) ∧
      Tendsto (fun t => β ^ t * (u₁ - u₂ * (c₁ + c₂ * K t)) * K (t + 1)) atTop (𝓝 0) := by
  have hA0 : 0 < A := lt_trans (by positivity) hA
  have hβA : 1 < β * A := by rwa [div_lt_iff₀ hβ0, mul_comm] at hA
  set q := 1 / (β * A) with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hqdef, div_lt_one (by positivity)]; exact hβA
  set Ks := c₁ / (q - 1) with hKs
  have hfix : q * Ks - c₁ = Ks := by
    rw [hKs]; field_simp [(by linarith : q - 1 ≠ 0)]; ring
  have herr : ∀ t, K t - Ks = q ^ t * (K 0 - Ks) := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hK, pow_succ, mul_comm (q ^ t) q, mul_assoc, ← ih]; linarith [hfix]
  have hKlim : Tendsto K atTop (𝓝 Ks) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (K 0 - Ks)).add_const
      Ks
    rw [zero_mul, zero_add] at h
    exact h.congr fun t => by rw [← herr]; ring
  have hClim : Tendsto (fun t => c₁ + c₂ * K t) atTop (𝓝 (u₁ / u₂)) := by
    rw [← hCs]; exact tendsto_const_nhds.add (hKlim.const_mul c₂)
  refine ⟨hKlim, hClim, ?_⟩
  have hmu : Tendsto (fun t => u₁ - u₂ * (c₁ + c₂ * K t)) atTop (𝓝 (u₁ - u₂ * (u₁ / u₂))) :=
    tendsto_const_nhds.sub (hClim.const_mul u₂)
  rw [mul_div_cancel₀ _ hu₂.ne', sub_self] at hmu
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  have := (hb.mul hmu).mul (hKlim.comp (tendsto_add_atTop_nat 1))
  simpa using this

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The stochastic Ramsey model

HM, §1.4, pp. 25–31. Expectations are over a finite set of next-period shocks `z_j` with
probabilities `p_j` (a row of the Markov transition matrix, p. 29).

* **Example 1.4.1** (`example_1_4_1`): the derivative of two-period expected utility with
  respect to `K₁`, and the first-order condition `u′(C₀) = βE₀[u′(C₁)Z₁f′(K₁)]`.
* **(1.25)–(1.27)** (`eq_1_27`): with `C_t > 0`, `K_{t+1} > 0` (so `µ_t = ω_{t+1} = 0`) and
  `λ = u′(C)` at `t` and in every state at `t + 1`, the first-order conditions give the
  stochastic Euler equation (1.27).
* **Stochastic dynamic programming** (§1.4.3, Problem 1.5): the envelope condition
  `v_K(K, z_i) = u′(C)(z_i f′(K) + 1 − δ)` (`sto_envelope`) and, with the first-order condition of
  the Bellman equation, the stochastic Euler equation (1.27) (`sto_euler_from_dp`).
* **Example 1.4.2** (`example_1_4_2`): with `u = ln`, `f(K) = K^α`, `δ = 1` and
  `K_{t+1} = AZ_tK_t^α`, the term inside the expectation of (1.27) equals `αβ/A` in every state;
  so (1.27) holds for every shock distribution iff `A = αβ` (`example_1_4_2_iff`).
* **The distribution of capital** (p. 31): for a fixed `Z` capital converges to
  `K(Z) = (αβZ)^{1/(1−α)}` (`sto_fixed_Z_converges`); `ln K` is linear in `ln Z`, so a stationary
  mean of `ln K` equals `(ln αβ + E ln Z)/(1 − α)` (`sto_mean_log_capital`), which lies strictly
  below `ln K*` whenever `Z` is nondegenerate with mean `1` (`sto_mean_log_capital_lt`): the
  distribution of capital is not centred at `K*`.

The transversality condition (1.28) and its necessity (Kamihigashi 2005) are cited by the book
and not formalised here (the deterministic case is `eq_1_14_necessary`).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, Example 1.4.1, p. 25: **the two-period stochastic farmer.** The derivative with respect
to `K₁` of `u(f(K₀) − K₁) + β(πu(Z f(K₁)) + (1 − π)u(Z̄ f(K₁)))` is
`−u′(C₀) + β(u′(Zf(K₁))Zf′(K₁)π + u′(Z̄f(K₁))Z̄f′(K₁)(1 − π))`; it vanishes iff
`u′(C₀) = βE₀[u′(C₁)Z₁f′(K₁)]`. -/
theorem example_1_4_1 {u u' f : ℝ → ℝ} {β π Z Zbar K0 K1 f'K1 : ℝ}
    (hu0 : HasDerivAt u (u' (f K0 - K1)) (f K0 - K1))
    (hu1 : HasDerivAt u (u' (Z * f K1)) (Z * f K1))
    (hu2 : HasDerivAt u (u' (Zbar * f K1)) (Zbar * f K1)) (hf : HasDerivAt f f'K1 K1) :
    HasDerivAt (fun k => u (f K0 - k) + β * (π * u (Z * f k) + (1 - π) * u (Zbar * f k)))
      (-u' (f K0 - K1) + β * (u' (Z * f K1) * Z * f'K1 * π +
        u' (Zbar * f K1) * Zbar * f'K1 * (1 - π))) K1 ∧
    (-u' (f K0 - K1) + β * (u' (Z * f K1) * Z * f'K1 * π +
        u' (Zbar * f K1) * Zbar * f'K1 * (1 - π)) = 0 ↔
      u' (f K0 - K1) = β * (u' (Z * f K1) * Z * f'K1 * π +
        u' (Zbar * f K1) * Zbar * f'K1 * (1 - π))) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  have h0 : HasDerivAt (fun k => u (f K0 - k)) (u' (f K0 - K1) * (-1)) K1 :=
    hu0.comp K1 (by simpa using (hasDerivAt_id K1).const_sub (f K0))
  have h1 : HasDerivAt (fun k => u (Z * f k)) (u' (Z * f K1) * (Z * f'K1)) K1 :=
    hu1.comp K1 (hf.const_mul Z)
  have h2 : HasDerivAt (fun k => u (Zbar * f k)) (u' (Zbar * f K1) * (Zbar * f'K1)) K1 :=
    hu2.comp K1 (hf.const_mul Zbar)
  convert h0.add (((h1.const_mul π).add (h2.const_mul (1 - π))).const_mul β) using 1
  ring

/-- HM, (1.25)–(1.27), pp. 27–28: **the stochastic Euler equation.** Let next period's shock
take values `z j` with probabilities `p j`. If `C_t > 0`, `K_{t+1} > 0`, `u′ > 0`, the
multipliers satisfy (1.26a) `u′(C_t) = λ_t − µ_t`, (1.26b)
`λ_t = β∑_j p_j λ_{t+1,j}(1 − δ + z_j f′(K_{t+1})) + ω_{t+1}`, (1.25c)–(1.25e), and next period
`λ_{t+1,j} = u′(C_{t+1,j})` with `C_{t+1,j} = z_j f(K_{t+1}) + (1 − δ)K_{t+1} − K_{t+2,j}`, then
(1.27) holds:
`1 = β∑_j p_j u′(C_{t+1,j})/u′(C_t) · (1 − δ + z_j f′(K_{t+1}))`, where
`C_t = Z_t f(K_t) + (1 − δ)K_t − K_{t+1}`. -/
theorem eq_1_27 {ι : Type*} [Fintype ι] {u' f : ℝ → ℝ} {β δ Zt Kt Kt1 Ct lamt μt ωt1 f'K : ℝ}
    {p z lam1 Kt2 : ι → ℝ} (hC : 0 < Ct) (hK : 0 < Kt1) (hu' : 0 < u' Ct)
    (h26a : u' Ct = lamt - μt)
    (h26b : lamt = β * ∑ j, p j * (lam1 j * (1 - δ + z j * f'K)) + ωt1)
    (h25c : 0 = lamt * (Zt * f Kt + (1 - δ) * Kt - Ct - Kt1)) (h25d : 0 = μt * Ct)
    (h25e : 0 = ωt1 * Kt1)
    (hlam1 : ∀ j, lam1 j = u' (z j * f Kt1 + (1 - δ) * Kt1 - Kt2 j)) :
    Ct = Zt * f Kt + (1 - δ) * Kt - Kt1 ∧
      1 = β * ∑ j, p j * (u' (z j * f Kt1 + (1 - δ) * Kt1 - Kt2 j) /
        u' (Zt * f Kt + (1 - δ) * Kt - Kt1) * (1 - δ + z j * f'K)) := by
  have hμ : μt = 0 := by
    rcases mul_eq_zero.1 h25d.symm with h | h
    · exact h
    · exact absurd h hC.ne'
  have hω : ωt1 = 0 := by
    rcases mul_eq_zero.1 h25e.symm with h | h
    · exact h
    · exact absurd h hK.ne'
  have hlam : lamt = u' Ct := by rw [h26a, hμ, sub_zero]
  have hbind : Ct = Zt * f Kt + (1 - δ) * Kt - Kt1 := by
    rcases mul_eq_zero.1 h25c.symm with h | h
    · exact absurd h (by rw [hlam]; exact hu'.ne')
    · linarith
  refine ⟨hbind, ?_⟩
  rw [← hbind]
  rw [hω, add_zero, hlam] at h26b
  have : ∑ j, p j * (u' (z j * f Kt1 + (1 - δ) * Kt1 - Kt2 j) / u' Ct * (1 - δ + z j * f'K)) =
      (∑ j, p j * (lam1 j * (1 - δ + z j * f'K))) / u' Ct := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hlam1]; ring
  rw [this, mul_div_assoc', eq_div_iff hu'.ne', one_mul]
  exact h26b

/-- HM, §1.4.3, p. 29 (and Problem 1.5): **the stochastic envelope condition.** For a Markov
chain with states `z_i` and transition probabilities `P i j`, suppose the Bellman equation holds
as an identity near `K`:
`v_i(x) = u(z_i f(x) + (1 − δ)x − h_i(x)) + β∑_j P_{ij} v_j(h_i(x))`, all functions are
differentiable, and the first-order condition `u′(C) = β∑_j P_{ij} v_j′(h_i(K))` holds. Then
`v_i′(K) = u′(C)(z_i f′(K) + 1 − δ)`. -/
theorem sto_envelope {ι : Type*} [Fintype ι] {u f h vi : ℝ → ℝ} {v : ι → ℝ → ℝ} {P : ι → ℝ}
    {zi β δ K u'C f'K h'K v'K : ℝ} {v'h : ι → ℝ}
    (hid : ∀ᶠ x in 𝓝 K, vi x = u (zi * f x + (1 - δ) * x - h x) + β * ∑ j, P j * v j (h x))
    (hv : HasDerivAt vi v'K K) (hu : HasDerivAt u u'C (zi * f K + (1 - δ) * K - h K))
    (hf : HasDerivAt f f'K K) (hh : HasDerivAt h h'K K) (hvj : ∀ j, HasDerivAt (v j) (v'h j) (h K))
    (hfoc : u'C = β * ∑ j, P j * v'h j) : v'K = u'C * (zi * f'K + 1 - δ) := by
  have hC : HasDerivAt (fun x => zi * f x + (1 - δ) * x - h x) (zi * f'K + (1 - δ) * 1 - h'K) K :=
    ((hf.const_mul zi).add ((hasDerivAt_id K).const_mul (1 - δ))).sub hh
  have hS : HasDerivAt (fun x => ∑ j, P j * v j (h x)) (∑ j, P j * (v'h j * h'K)) K :=
    HasDerivAt.fun_sum fun j _ => ((hvj j).comp K hh).const_mul (P j)
  have hR := (hu.comp K hC).add (hS.const_mul β)
  have := hv.unique (hR.congr_of_eventuallyEq hid)
  rw [this]
  have e : ∑ j, P j * (v'h j * h'K) = (∑ j, P j * v'h j) * h'K := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hfoc]
  ring

/-- HM, §1.4.3, p. 29, and Problem 1.5: **the stochastic Euler equation from dynamic
programming.** If the first-order condition of the Bellman equation holds in state `i`,
`u′(C_t) = β∑_j P_{ij} v_j′(K′)`, and the envelope condition holds in every state `j` at `K′`,
`v_j′(K′) = u′(C_{t+1,j})(z_j f′(K′) + 1 − δ)`, then (1.27):
`1 = β∑_j P_{ij} u′(C_{t+1,j})/u′(C_t) · (1 − δ + z_j f′(K′))`. -/
theorem sto_euler_from_dp {ι : Type*} [Fintype ι] {β δ u'Ct f'K : ℝ} {P z u'C1 v' : ι → ℝ}
    (hpos : 0 < u'Ct) (hfoc : u'Ct = β * ∑ j, P j * v' j)
    (henv : ∀ j, v' j = u'C1 j * (z j * f'K + 1 - δ)) :
    1 = β * ∑ j, P j * (u'C1 j / u'Ct * (1 - δ + z j * f'K)) := by
  have e : ∑ j, P j * (u'C1 j / u'Ct * (1 - δ + z j * f'K)) = (∑ j, P j * v' j) / u'Ct := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [henv]; ring
  rw [e, mul_div_assoc', ← hfoc, div_self hpos.ne']

/-- HM, Example 1.4.2, pp. 29–30: with `u = ln`, `f(K) = K^α`, `δ = 1` and the guess
`K_{t+1} = AZ_tK_t^α` (`0 < A < 1`), consumption is `C_t = (1 − A)Z_tK_t^α`, and for every
realisation `Z_{t+1} > 0` the term inside the expectation of (1.27) is
`β (C_t/C_{t+1}) αZ_{t+1}K_{t+1}^{α−1} = αβ/A`. -/
theorem example_1_4_2 {α β A Zt Zt1 Kt : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hZt : 0 < Zt)
    (hZt1 : 0 < Zt1) (hKt : 0 < Kt) :
    Zt * Kt ^ α - A * Zt * Kt ^ α = (1 - A) * Zt * Kt ^ α ∧
      β * ((1 - A) * Zt * Kt ^ α / ((1 - A) * Zt1 * (A * Zt * Kt ^ α) ^ α)) *
        (α * Zt1 * (A * Zt * Kt ^ α) ^ (α - 1)) = α * β / A := by
  refine ⟨by ring, ?_⟩
  have hK1 : 0 < A * Zt * Kt ^ α := by positivity
  have h1A : (1 : ℝ) - A ≠ 0 := by linarith
  rw [Real.rpow_sub_one hK1.ne']
  have : (A * Zt * Kt ^ α) ^ α ≠ 0 := (Real.rpow_pos_of_pos hK1 _).ne'
  field_simp

/-- HM, Example 1.4.2, p. 30: **the stochastic Euler equation (1.27) holds for every shock
distribution iff `A = αβ`.** For probabilities `p_j ≥ 0` summing to one over realisations
`z_j > 0`, `β∑_j p_j (C_t/C_{t+1,j}) αz_jK_{t+1}^{α−1} = 1` iff `A = αβ`. -/
theorem example_1_4_2_iff {ι : Type*} [Fintype ι] {α β A Zt Kt : ℝ} {p z : ι → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA0 : 0 < A) (hA1 : A < 1) (hZt : 0 < Zt) (hKt : 0 < Kt)
    (hz : ∀ j, 0 < z j) (hp : ∑ j, p j = 1) :
    β * ∑ j, p j * ((1 - A) * Zt * Kt ^ α / ((1 - A) * z j * (A * Zt * Kt ^ α) ^ α) *
        (α * z j * (A * Zt * Kt ^ α) ^ (α - 1))) = 1 ↔ A = α * β := by
  have h : ∀ j, (1 - A) * Zt * Kt ^ α / ((1 - A) * z j * (A * Zt * Kt ^ α) ^ α) *
      (α * z j * (A * Zt * Kt ^ α) ^ (α - 1)) = α / A := fun j => by
    have := (example_1_4_2 (β := 1) (α := α) hA0 hA1 hZt (hz j) hKt).2
    rw [one_mul, mul_one] at this
    exact this
  simp only [h, ← Finset.sum_mul, hp, one_mul]
  constructor
  · intro h1
    field_simp at h1
    linarith
  · intro h1
    rw [h1]
    field_simp

/-- HM, p. 31: **for a fixed shock `Z > 0`, capital converges to `K(Z) = (αβZ)^{1/(1−α)}`**
under `K_{t+1} = αβZK_t^α`. -/
theorem sto_fixed_Z_converges {α β Z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hZ : 0 < Z)
    {K : ℕ → ℝ} (hK0 : 0 < K 0) (hK : ∀ t, K (t + 1) = α * β * Z * K t ^ α) :
    Tendsto K atTop (𝓝 ((α * β * Z) ^ (1 / (1 - α)))) := by
  have h := (fig_1_4_converges hα0 hα1 (mul_pos hβ0 hZ) hK0
    (fun t => by rw [hK]; ring)).2
  simpa only [mul_assoc] using h

/-- HM, p. 31: **the mean of log capital.** Under `K_{t+1} = αβZ_tK_t^α`,
`ln K_{t+1} = ln(αβ) + ln Z_t + α ln K_t`; hence if `ln K` has a stationary mean `m` and `ln Z`
has mean `µ` (so `m = ln(αβ) + µ + αm`), then `m = (ln(αβ) + µ)/(1 − α)`. -/
theorem sto_mean_log_capital {α β Zt Kt m μ : ℝ} (hα1 : α < 1) (hq : 0 < α * β) (hZt : 0 < Zt)
    (hKt : 0 < Kt) (hm : m = Real.log (α * β) + μ + α * m) :
    Real.log (α * β * Zt * Kt ^ α) = Real.log (α * β) + Real.log Zt + α * Real.log Kt ∧
      m = (Real.log (α * β) + μ) / (1 - α) := by
  refine ⟨?_, ?_⟩
  · rw [Real.log_mul (mul_pos hq hZt).ne' (Real.rpow_pos_of_pos hKt _).ne',
      Real.log_mul hq.ne' hZt.ne', Real.log_rpow hKt]
  · rw [eq_div_iff (by linarith)]; linarith

/-- HM, p. 31: **the distribution of capital is not centred at `K*`.** If `Z` takes two
distinct positive values with probabilities `π ∈ (0, 1)` and `1 − π` and mean `1`, then
`E ln Z < 0`, so the stationary mean of `ln K`, `(ln αβ + E ln Z)/(1 − α)`, is strictly below
`ln K* = ln(αβ)/(1 − α)`. -/
theorem sto_mean_log_capital_lt {α β π z₁ z₂ : ℝ} (hα1 : α < 1) (h : 0 < α * β) (hπ0 : 0 < π)
    (hπ1 : π < 1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hne : z₁ ≠ z₂)
    (hmean : π * z₁ + (1 - π) * z₂ = 1) :
    (Real.log (α * β) + (π * Real.log z₁ + (1 - π) * Real.log z₂)) / (1 - α) <
      Real.log ((α * β) ^ (1 / (1 - α))) := by
  have hj := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 hz₁) (Set.mem_Ioi.2 hz₂) hne hπ0
    (by linarith : 0 < 1 - π) (by ring)
  simp only [smul_eq_mul, hmean, Real.log_one] at hj
  have h1α : (1 : ℝ) - α ≠ 0 := by linarith
  rw [Real.log_rpow h, div_lt_iff₀ (by linarith)]
  have e : 1 / (1 - α) * Real.log (α * β) * (1 - α) = Real.log (α * β) := by field_simp
  rw [e]
  linarith

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Growth, labour supply and the transformation to stationary variables

HM, §1.5.2, pp. 32–39. `F` has constant returns to scale: `F(λx, λy) = λF(x, y)` for `λ > 0`.

* (1.33) `Y = A Z̄ F(K/A, L)` (`eq_1_33`); the log-difference of output under the
  difference-stationary process (1.34) is `ln a + ε_t + ln[F(k_t, L_t)/F(k_{t−1}, L_{t−1})]`
  (`eq_1_34`).
* (1.36) ⇒ (1.37), (1.38) (`eq_1_37_1_38`); the marginal products are homogeneous of degree zero:
  `F₁(K, AL) = F₁(K/A, L)`, `F₂(K, AL) = F₂(K/A, L)` (`gr_F1_hom0`, `gr_F2_hom0`); the growth
  factor of capital `g_K = Y/K − C/K + 1 − δ` (`gr_gK`).
* **Trend in hours** (1.40): `g_l = a^ψg_L = 1` iff `g_L = a^{−ψ}`; then `g_Y = ag_L = a^{1−ψ}`
  and `h = C^{ψ/(1−ψ)}L` is constant (`eq_1_40`).
* **Boppart–Krusell (1.41), "if"**: for `u = (Cv(h))^{1−η}/(1 − η)`, `h = C^{ψ/(1−ψ)}L`, the
  partial derivatives (`bk_partials`); along a path with `h` constant, `u_C` falls by the factor
  `g^{−η}` and the marginal rate of substitution grows by `g^{1/(1−ψ)}` (`eq_1_41_if`). The
  converse (Boppart and Krusell's theorem) is cited by the book and not formalised.
* **The stationary system** (1.42)–(1.44) (`eq_1_42`, `eq_1_43`, `eq_1_44`) and its steady state.
  The printed stationary resource constraint `0 = F(k, L) − (1 − δ − a)k − c` has the wrong sign:
  the steady state of (1.44) is `0 = F(k, L) + (1 − δ − a)k − c` (`gr_steady_resource`), and the
  printed equation fails unless `(1 − δ − a)k = 0` (`gr_steady_resource_printed_false`).
* **The detrended problem** (p. 39): along `C_s = A_sc_s`, `A_s = A₀aˢ`,
  `βˢu(C_s, 1 − L_s) = A₀^{1−η}β̃ˢu(c_s, 1 − L_s)` with `β̃ = βa^{1−η}`, and the resource
  constraints correspond (`gr_detrended`). The book's objective `∑β̃ˢc^{1−η}v(1 − L)` drops the
  factor `1/(1 − η)`; for `η > 1` that reverses the ranking of consumption plans
  (`gr_detrended_printed_false`).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, (1.33), p. 34: with constant returns, `Z̄F(K, AL) = A Z̄ F(K/A, L)` for `A > 0`. -/
theorem eq_1_33 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {A Zbar K L : ℝ} (hA : 0 < A) : Zbar * F K (A * L) = A * Zbar * F (K / A) L := by
  have := hF A (K / A) L hA
  rw [mul_div_cancel₀ K hA.ne'] at this
  rw [this]; ring

/-- HM, (1.34), p. 34: **difference-stationary output.** If `Y_t = A_tF(K_t/A_t, L_t)` (`Z ≡ 1`)
with `F > 0` and `A_t = A_{t−1}ae^{ε_t}`, then
`ln Y_t − ln Y_{t−1} = ln a + ε_t + ln[F(K_t/A_t, L_t)/F(K_{t−1}/A_{t−1}, L_{t−1})]`. -/
theorem eq_1_34 {F0 F1 A0 a ε : ℝ} (hF0 : 0 < F0) (hF1 : 0 < F1) (hA0 : 0 < A0) (ha : 0 < a) :
    Real.log ((A0 * a * Real.exp ε) * F1) - Real.log (A0 * F0) =
      Real.log a + ε + Real.log (F1 / F0) := by
  rw [Real.log_mul (by positivity) hF1.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hA0.ne' ha.ne', Real.log_exp, Real.log_mul hA0.ne' hF0.ne',
    Real.log_div hF1.ne' hF0.ne']
  ring

/-- HM, (1.36) ⇒ (1.37)–(1.38), pp. 35–36: from `u₁ = Λ_t`, `u₂ = Λ_tF₂A_t` and
`Λ_t = βΛ_{t+1}(1 − δ + F₁′)` (with `u₁ > 0`), `u₂/u₁ = A_tF₂` (1.37) and
`u₁(t)/u₁(t+1) = β(1 − δ + F₁′)` (1.38). -/
theorem eq_1_37_1_38 {u1 u2 u1' Λ Λ' F2 F1' A β δ : ℝ} (hu1 : 0 < u1) (hu1' : 0 < u1')
    (h36a : 0 = u1 - Λ) (h36b : 0 = -u2 + Λ * F2 * A) (h36a' : 0 = u1' - Λ')
    (h36c : 0 = -Λ + β * Λ' * (1 - δ + F1')) :
    u2 / u1 = A * F2 ∧ u1 / u1' = β * (1 - δ + F1') := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hu1.ne']; have : Λ = u1 := by linarith
    rw [this] at h36b; linarith
  · rw [div_eq_iff hu1'.ne']; have : Λ' = u1' := by linarith
    rw [this] at h36c; linarith

/-- HM, p. 36: **`F₁` is homogeneous of degree zero.** If `F` has constant returns and the
partial derivative of `F` in its first argument is `d₁` at `(K, AL)` and `d₂` at `(K/A, L)`, then
`d₁ = d₂`: `F₁(K, AL) = F₁(K/A, L)`. -/
theorem gr_F1_hom0 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {A K L d₁ d₂ : ℝ} (hA : 0 < A) (h1 : HasDerivAt (fun k => F k (A * L)) d₁ K)
    (h2 : HasDerivAt (fun k => F k L) d₂ (K / A)) : d₁ = d₂ := by
  have heq : (fun k => F k (A * L)) = fun k => A * F (k / A) L := by
    funext k; rw [← hF A (k / A) L hA, mul_div_cancel₀ k hA.ne']
  have hk : HasDerivAt (fun k => k / A) (1 / A) K := by
    simpa using (hasDerivAt_id K).div_const A
  have h3 := (h2.comp K hk).const_mul A
  rw [heq] at h1
  have := h1.unique h3
  rw [this]; field_simp

/-- HM, pp. 38, 44: **`F₂` is homogeneous of degree zero.** If `F` has constant returns and
the partial derivative of `F` in its second argument is `d₁` at `(K, AL)` and `d₂` at
`(K/A, L)`, then `d₁ = d₂`: `F₂(K, AL) = F₂(K/A, L)`. -/
theorem gr_F2_hom0 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {A K L d₁ d₂ : ℝ} (hA : 0 < A) (h1 : HasDerivAt (fun n => F K n) d₁ (A * L))
    (h2 : HasDerivAt (fun n => F (K / A) n) d₂ L) : d₁ = d₂ := by
  have heq : (fun n => F K n) = fun n => A * F (K / A) (n / A) := by
    funext n; rw [← hF A (K / A) (n / A) hA, mul_div_cancel₀ K hA.ne', mul_div_cancel₀ n hA.ne']
  have hn : HasDerivAt (fun n => n / A) (1 / A) (A * L) := by
    simpa using (hasDerivAt_id (A * L)).div_const A
  have h2' : HasDerivAt (fun n => F (K / A) n) d₂ ((A * L) / A) := by
    rwa [mul_div_cancel_left₀ L hA.ne']
  have h3 := (h2'.comp (A * L) hn).const_mul A
  rw [heq] at h1
  have := h1.unique h3
  rw [this]; field_simp

/-- HM, p. 36 and Appendix A.2, p. 70: the growth factor of capital from the resource
constraint, `g_K = K_{t+1}/K_t = Y_t/K_t − C_t/K_t + 1 − δ = (S_t/Y_t)(Y_t/K_t) + 1 − δ`,
with savings `S_t = Y_t − C_t`. -/
theorem gr_gK {Y C K δ : ℝ} (hK : 0 < K) (hY : 0 < Y) :
    (Y - C + (1 - δ) * K) / K = Y / K - C / K + (1 - δ) ∧
      (Y - C + (1 - δ) * K) / K = (Y - C) / Y * (Y / K) + (1 - δ) := by
  constructor <;> field_simp

/-- HM, (1.40), p. 37: **the trend in hours.** For `a > 0`: `l_t = A_t^ψL_t` is
constant (`g_l = a^ψg_L = 1`) iff `g_L = a^{−ψ}`; then output grows by `g_Y = ag_L = a^{1−ψ}`,
and with `g_C = g_Y` the variable `h = C^{ψ/(1−ψ)}L` is constant: `g_C^{ψ/(1−ψ)}g_L = 1`
(`ψ ≠ 1`). -/
theorem eq_1_40 {a ψ gL : ℝ} (ha : 0 < a) (hψ : ψ ≠ 1) :
    (a ^ ψ * gL = 1 ↔ gL = a ^ (-ψ)) ∧
      (gL = a ^ (-ψ) → a * gL = a ^ (1 - ψ) ∧ (a * gL) ^ (ψ / (1 - ψ)) * gL = 1) := by
  have hpos : 0 < a ^ ψ := Real.rpow_pos_of_pos ha ψ
  have hinv : a ^ (-ψ) = (a ^ ψ)⁻¹ := Real.rpow_neg ha.le ψ
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [hinv]; field_simp; linarith
  · rw [h, hinv]; field_simp
  · have hY : a * gL = a ^ (1 - ψ) := by
      rw [h, Real.rpow_sub ha, Real.rpow_one, Real.rpow_neg ha.le]; field_simp
    refine ⟨hY, ?_⟩
    have h1ψ : (1 : ℝ) - ψ ≠ 0 := sub_ne_zero.2 (Ne.symm hψ)
    rw [hY, ← Real.rpow_mul ha.le, mul_div_cancel₀ ψ h1ψ, h, ← Real.rpow_add ha, add_neg_cancel,
      Real.rpow_zero]

/-- The Boppart–Krusell utility `u(C, L) = (Cv(h))^{1−η}/(1 − η)`, `h = C^{φ}L` with
`φ = ψ/(1 − ψ)` (HM, (1.41), p. 38). -/
noncomputable def bkU (η φ : ℝ) (v : ℝ → ℝ) (C L : ℝ) : ℝ :=
  (C * v (C ^ φ * L)) ^ (1 - η) / (1 - η)

/-- HM, (1.41), p. 38: **the partial derivatives of the Boppart–Krusell utility.** For `C > 0`,
`v(h) > 0` and `v′(h) = d` at `h = C^φL`: `u_C = (Cv)^{−η}(v + φhd)` and
`u_L = (Cv)^{−η}C^{1+φ}d`. -/
theorem bk_partials {η φ C L d : ℝ} {v : ℝ → ℝ} (hη : η ≠ 1) (hC : 0 < C)
    (hv : 0 < v (C ^ φ * L)) (hd : HasDerivAt v d (C ^ φ * L)) :
    HasDerivAt (fun x => bkU η φ v x L)
      ((C * v (C ^ φ * L)) ^ (-η) * (v (C ^ φ * L) + φ * (C ^ φ * L) * d)) C ∧
    HasDerivAt (fun y => bkU η φ v C y) ((C * v (C ^ φ * L)) ^ (-η) * (C ^ (1 + φ) * d)) L := by
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hX : 0 < C * v (C ^ φ * L) := mul_pos hC hv
  have hneg : (C * v (C ^ φ * L)) ^ (1 - η - 1) = (C * v (C ^ φ * L)) ^ (-η) := by ring_nf
  unfold bkU
  constructor
  · have hh : HasDerivAt (fun x => x ^ φ * L) (φ * C ^ (φ - 1) * L) C :=
      (Real.hasDerivAt_rpow_const (Or.inl hC.ne')).mul_const L
    have hin : HasDerivAt (fun x => x * v (x ^ φ * L))
        (1 * v (C ^ φ * L) + C * (d * (φ * C ^ (φ - 1) * L))) C :=
      (hasDerivAt_id C).mul (hd.comp C hh)
    have := (hin.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η)
    convert this using 1
    rw [hneg, Real.rpow_sub_one hC.ne']
    field_simp
  · have hh : HasDerivAt (fun y => C ^ φ * y) (C ^ φ * 1) L := (hasDerivAt_id L).const_mul _
    have hin : HasDerivAt (fun y => C * v (C ^ φ * y)) (C * (d * (C ^ φ * 1))) L :=
      (hd.comp L hh).const_mul C
    have := (hin.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η)
    convert this using 1
    rw [hneg, Real.rpow_add hC, Real.rpow_one]
    field_simp

/-- HM, (1.41), p. 38: **Boppart–Krusell preferences are consistent with a trend in hours.**
Scale consumption by `g > 0` and hours by `g^{−φ}`, so that `h = C^φL` is unchanged. Then the
marginal utility of consumption is multiplied by `g^{−η}` (so the intertemporal MRS is constant,
requirement 2) and the marginal disutility of hours by `g^{−η}g^{1+φ}` (so the intratemporal
MRS grows by `g^{1+φ} = g^{1/(1−ψ)}`, requirement 1). -/
theorem eq_1_41_if {η φ C L g d : ℝ} {v : ℝ → ℝ} (hC : 0 < C) (hg : 0 < g)
    (hv : 0 < v (C ^ φ * L)) :
    (g * C) ^ φ * (g ^ (-φ) * L) = C ^ φ * L ∧
      (g * C * v ((g * C) ^ φ * (g ^ (-φ) * L))) ^ (-η) *
          (v ((g * C) ^ φ * (g ^ (-φ) * L)) + φ * ((g * C) ^ φ * (g ^ (-φ) * L)) * d) =
        g ^ (-η) * ((C * v (C ^ φ * L)) ^ (-η) * (v (C ^ φ * L) + φ * (C ^ φ * L) * d)) ∧
      (g * C * v ((g * C) ^ φ * (g ^ (-φ) * L))) ^ (-η) * ((g * C) ^ (1 + φ) * d) =
        g ^ (-η) * g ^ (1 + φ) * ((C * v (C ^ φ * L)) ^ (-η) * (C ^ (1 + φ) * d)) := by
  have hh : (g * C) ^ φ * (g ^ (-φ) * L) = C ^ φ * L := by
    rw [Real.mul_rpow hg.le hC.le, Real.rpow_neg hg.le]
    have : g ^ φ ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
    field_simp
  have hX : 0 ≤ C * v (C ^ φ * L) := (mul_pos hC hv).le
  refine ⟨hh, ?_, ?_⟩
  · rw [hh, mul_assoc, Real.mul_rpow hg.le hX]; ring
  · rw [hh, mul_assoc, Real.mul_rpow hg.le hX, Real.mul_rpow hg.le hC.le]; ring

/-- HM, (1.42), p. 38: with (1.39) `u = C^{1−η}v(1 − L)/(1 − η)`, `u₁ = C^{−η}v`,
`u₂ = C^{1−η}v′/(1 − η)`, the static condition (1.37) `u₂/u₁ = A F₂(K, AL)` with
`F₂(K, AL) = F₂(K/A, L)` becomes `v′/((1 − η)v) · C/A = F₂(K/A, L)`. -/
theorem eq_1_42 {η C A v v' F2 : ℝ} (hη : η ≠ 1) (hC : 0 < C) (hA : 0 < A) (hv : v ≠ 0) :
    C ^ (1 - η) * v' / (1 - η) / (C ^ (-η) * v) = A * F2 ↔
      v' / ((1 - η) * v) * (C / A) = F2 := by
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hc : C ^ (1 - η) = C * C ^ (-η) := by
    rw [sub_eq_add_neg, Real.rpow_add hC, Real.rpow_one]
  have hp : C ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  rw [hc]
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · field_simp at h ⊢; linarith

/-- HM, (1.43), p. 38: the intertemporal condition in stationary variables. With
`A_{t+1} = aA_t`,
`C_t^{−η}v_t/(C_{t+1}^{−η}v_{t+1}) = a^η(C_t/A_t)^{−η}v_t/((C_{t+1}/A_{t+1})^{−η}v_{t+1})`. -/
theorem eq_1_43 {η a At Ct Ct1 vt vt1 : ℝ} (ha : 0 < a) (hAt : 0 < At) (hCt : 0 < Ct)
    (hCt1 : 0 < Ct1) :
    Ct ^ (-η) * vt / (Ct1 ^ (-η) * vt1) =
      a ^ η * (Ct / At) ^ (-η) * vt / ((Ct1 / (a * At)) ^ (-η) * vt1) := by
  rw [Real.div_rpow hCt.le hAt.le, Real.div_rpow hCt1.le (by positivity),
    Real.mul_rpow ha.le hAt.le, Real.rpow_neg ha.le, Real.rpow_neg hAt.le]
  have h1 : a ^ η ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have h2 : At ^ η ≠ 0 := (Real.rpow_pos_of_pos hAt _).ne'
  have h3 : Ct1 ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hCt1 _).ne'
  rcases eq_or_ne vt1 0 with h | h
  · simp [h]
  field_simp

/-- HM, (1.44), p. 38: with constant returns, `K_{t+1} = F(K_t, A_tL_t) + (1 − δ)K_t − C_t` and
`A_{t+1} = aA_t` give `K_{t+1}/(A_{t+1}/a) = F(K_t/A_t, L_t) + (1 − δ)K_t/A_t − C_t/A_t`. -/
theorem eq_1_44 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {a At Kt Lt Ct δ : ℝ} (ha : 0 < a) (hAt : 0 < At) :
    (F Kt (At * Lt) + (1 - δ) * Kt - Ct) / (a * At / a) =
      F (Kt / At) Lt + (1 - δ) * (Kt / At) - Ct / At := by
  have h := hF At (Kt / At) Lt hAt
  rw [mul_div_cancel₀ Kt hAt.ne'] at h
  rw [h, mul_div_cancel_left₀ At ha.ne']
  field_simp

/-- HM, p. 39: **the stationary resource constraint.** In a steady state of (1.44)
(`ak = F(k, L) + (1 − δ)k − c`), `0 = F(k, L) + (1 − δ − a)k − c`. -/
theorem gr_steady_resource {Fk k c a δ : ℝ} (h : a * k = Fk + (1 - δ) * k - c) :
    0 = Fk + (1 - δ - a) * k - c := by linarith

/-- HM, p. 39: **the printed stationary resource constraint is wrong.** The book prints
`0 = F(k, L) − (1 − δ − a)k − c`. At a steady state of (1.44) this holds only if
`(1 − δ − a)k = 0`; e.g. with `a = 1.003`, `δ = 0.014` (Table 1.1) and `k > 0` it fails. -/
theorem gr_steady_resource_printed_false {Fk k c a δ : ℝ} (h : a * k = Fk + (1 - δ) * k - c) :
    (0 = Fk - (1 - δ - a) * k - c ↔ (1 - δ - a) * k = 0) ∧
      (a = 1.003 → δ = 0.014 → 0 < k → ¬ 0 = Fk - (1 - δ - a) * k - c) := by
  refine ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, fun ha hδ hk h' => ?_⟩
  subst ha hδ
  have : (1 - 0.014 - 1.003 : ℝ) * k = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · norm_num at h1
  · exact hk.ne' h1

/-- HM, p. 39: **the detrended problem.** With `u(C, 1 − L) = C^{1−η}v(1 − L)/(1 − η)`,
`C_s = A_sc_s`, `A_s = A₀aˢ` (`A₀, a > 0`, `c_s ≥ 0`):
`βˢu(C_s, 1 − L_s) = A₀^{1−η}β̃ˢ c_s^{1−η}v(1 − L_s)/(1 − η)` with `β̃ = βa^{1−η}`; and the
resource constraint `C_s ≤ F(K_s, A_sL_s) + (1 − δ)K_s − K_{s+1}` is equivalent to
`c_s ≤ F(k_s, L_s) + (1 − δ)k_s − ak_{s+1}` with `k_s = K_s/A_s`. -/
theorem gr_detrended {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {η β a A0 cs vs ks ks1 Ls δ : ℝ} (s : ℕ) (ha : 0 < a) (hA0 : 0 < A0) (hc : 0 ≤ cs) :
    β ^ s * ((A0 * a ^ s * cs) ^ (1 - η) * vs / (1 - η)) =
        A0 ^ (1 - η) * ((β * a ^ (1 - η)) ^ s * (cs ^ (1 - η) * vs / (1 - η))) ∧
      (A0 * a ^ s * cs ≤ F (A0 * a ^ s * ks) (A0 * a ^ s * Ls) + (1 - δ) * (A0 * a ^ s * ks) -
          A0 * a ^ (s + 1) * ks1 ↔ cs ≤ F ks Ls + (1 - δ) * ks - a * ks1) := by
  have hAs : 0 < A0 * a ^ s := mul_pos hA0 (pow_pos ha s)
  refine ⟨?_, ?_⟩
  · rw [Real.mul_rpow hAs.le hc, Real.mul_rpow hA0.le (pow_pos ha s).le, mul_pow,
      ← Real.rpow_natCast (a ^ (1 - η)) s, ← Real.rpow_mul ha.le,
      ← Real.rpow_natCast a s, ← Real.rpow_mul ha.le, mul_comm (1 - η) (s : ℝ)]
    ring
  · rw [hF _ ks Ls hAs, pow_succ]
    constructor <;> intro h
    · have : A0 * a ^ s * cs ≤ A0 * a ^ s * (F ks Ls + (1 - δ) * ks - a * ks1) := by
        linarith
      exact le_of_mul_le_mul_left this hAs
    · nlinarith [mul_le_mul_of_nonneg_left h hAs.le]

/-- HM, p. 39: **the printed detrended objective is wrong for `η > 1`.** Dropping `1/(1 − η)`
from `c^{1−η}v/(1 − η)` reverses preferences when `η > 1`: with `η = 2`, `v = 1`, the book's
objective `c^{1−η}v` ranks `c = 1` above `c = 2`, while utility ranks `c = 2` above `c = 1`. -/
theorem gr_detrended_printed_false :
    (2 : ℝ) ^ (1 - (2 : ℝ)) * 1 < (1 : ℝ) ^ (1 - (2 : ℝ)) * 1 ∧
      (1 : ℝ) ^ (1 - (2 : ℝ)) * 1 / (1 - 2) < (2 : ℝ) ^ (1 - (2 : ℝ)) * 1 / (1 - 2) := by
  norm_num

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Appendix A.2: restrictions on technology and preferences

HM, Appendix A.2, pp. 70–74, and §1.5.2, pp. 33, 36.

**Technology.**
* (A.2.1a)–(A.2.1b): with constant returns, `Y = BK·F(1, X)`, `X = (A/B)(L/K)`, so
  `g_Y = b g_K g_F` and `g_X = a g_L/(b g_K)` (`eq_A_2_1`).
* A constant elasticity `f′(X)X/f(X) = κ` on `(0, ∞)` forces `f(X) = f(1)X^κ`
  (`a2_power_of_elasticity`); so `F(BK, AL) = Z(BK)^α(AL)^{1−α}`, which can be rewritten as purely
  labour-augmenting, `ZK^α(ÃL)^{1−α}` with `Ã = AB^{α/(1−α)}` (`a2_labour_augmenting`).
* **Correction.** The book argues that because `f(X₀c^{t+1})/f(X₀c^t)` is constant for every
  `X₀`, the elasticity of `f` must be constant. This does not follow: for any `c > 0`, `c ≠ 1`,
  `f(X) = X^κ(2 + sin(2π ln X/ln c))` has `f(cX) = c^κf(X)` for all `X > 0`, but its elasticity
  is `κ + π/ln c` at `X = 1` and `κ` at `X = c^{1/4}` (`a2_printed_false`). The ratio condition
  only makes the elasticity log-periodic. What does force a power function is that the ratio
  `f(cX)/f(X)` be independent of `X` for **every** `c > 0`: then `f(cX)f(1) = f(c)f(X)`, and
  differentiating at `c = 1` gives a constant elasticity (`a2_elasticity_of_cauchy`).

**Preferences** (from AKMM Chapter 12, Appendix 12.A, whose argument is the same as HM's).
* (A.2.2): if the marginal rate of substitution is homogeneous of degree one in `C`, it is
  `C p(1 − L)` (`eq_A_2_2`).
* (A.2.3)–(A.2.7): if for each leisure level the Euler ratio `u₁(aC, ·)/u₁(C, ·)` does not depend
  on `C`, then `Cu₁₁/u₁ = −η`, `u₁ = C^{−η}v₁` (A.2.6) and `u` is
  `C^{1−η}v₁/(1 − η) + v₂` or `v₁ ln C + v₂` (A.2.7) (`eq_A_2_7`).
* (1.39), "only if": within that class, homogeneity of degree one of the marginal rate of
  substitution forces `η` and `v₂` to be constant (`eq_1_39_only_if`); "if": KPR utility has
  `u₁` homogeneous of degree `−η` and the MRS of degree one in `C` (`eq_1_39_if`).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, (A.2.1a)–(A.2.1b), p. 70: with constant returns and `B_t, K_t > 0`,
`Y_t = F(B_tK_t, A_tL_t) = B_tK_t F(1, X_t)` with `X_t = (A_t/B_t)(L_t/K_t)`; hence with
`B_{t+1} = bB_t`, `A_{t+1} = aA_t`, the growth factor of output is `g_Y = b g_K g_F`, and
`g_X = a g_L/(b g_K)`. -/
theorem eq_A_2_1 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {a b A B K L K' L' : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (hK' : 0 < K') (hL : 0 < L) :
    F (B * K) (A * L) = B * K * F 1 ((A / B) * (L / K)) ∧
      F (b * B * K') (a * A * L') / F (B * K) (A * L) =
        b * (K' / K) * (F 1 ((a * A / (b * B)) * (L' / K')) / F 1 ((A / B) * (L / K))) ∧
      (a * A / (b * B)) * (L' / K') / ((A / B) * (L / K)) = a * (L' / L) / (b * (K' / K)) := by
  have hfac : ∀ B K A L : ℝ, 0 < B → 0 < K → F (B * K) (A * L) = B * K * F 1 (A / B * (L / K)) :=
    fun B K A L hB hK => by
      have := hF (B * K) 1 (A / B * (L / K)) (mul_pos hB hK)
      rw [mul_one] at this
      rw [← this]; congr 1; field_simp
  have h1 := hfac B K A L hB hK
  have h2 := hfac (b * B) K' (a * A) L' (mul_pos hb hB) hK'
  refine ⟨h1, ?_, ?_⟩
  · rw [show b * B * K' = (b * B) * K' by ring, show a * A * L' = (a * A) * L' by ring, h2, h1]
    have : B * K ≠ 0 := (mul_pos hB hK).ne'
    field_simp
  · field_simp

/-- HM, Appendix A.2, p. 71: **a constant elasticity gives a power function.** If `f` is
differentiable on `(0, ∞)` with `f′(X)X = κf(X)`, then `f(X) = f(1)X^κ` for all `X > 0`
(with `κ = 1 − α`: `f(X) = ZX^{1−α}`). -/
theorem a2_power_of_elasticity {f f' : ℝ → ℝ} {κ : ℝ} (hf : ∀ X, 0 < X → HasDerivAt f (f' X) X)
    (hel : ∀ X, 0 < X → f' X * X = κ * f X) : ∀ X, 0 < X → f X = f 1 * X ^ κ := by
  set g : ℝ → ℝ := fun X => f X * X ^ (-κ) with hg
  have hgd : ∀ X, 0 < X → HasDerivAt g 0 X := fun X hX => by
    have h := (hf X hX).mul (Real.hasDerivAt_rpow_const (p := -κ) (Or.inl hX.ne'))
    convert h using 1
    rw [Real.rpow_sub_one hX.ne']
    have := hel X hX
    field_simp
    linear_combination (-(X ^ (-κ))) * this
  have hconst : ∀ X, 0 < X → g X = g 1 := fun X hX =>
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun y hy => (hgd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hgd y hy).deriv]; rfl) hX (Set.mem_Ioi.2 one_pos)
  intro X hX
  have h := hconst X hX
  simp only [hg, Real.one_rpow, mul_one] at h
  have hp : X ^ (-κ) * X ^ κ = 1 := by
    rw [← Real.rpow_add hX, neg_add_cancel, Real.rpow_zero]
  calc f X = f X * X ^ (-κ) * X ^ κ := by rw [mul_assoc, hp, mul_one]
    _ = f 1 * X ^ κ := by rw [h]

/-- HM, Appendix A.2, p. 71, **corrected**: if `f > 0` is differentiable on `(0, ∞)` and the
ratio `f(cX)/f(X)` does not depend on `X` for **every** `c > 0` (equivalently
`f(cX)f(1) = f(c)f(X)`), then the elasticity of `f` is the constant `f′(1)/f(1)`, so `f` is a
power function. -/
theorem a2_elasticity_of_cauchy {f f' : ℝ → ℝ} (hf : ∀ X, 0 < X → HasDerivAt f (f' X) X)
    (h1 : f 1 ≠ 0) (hcauchy : ∀ c X, 0 < c → 0 < X → f (c * X) * f 1 = f c * f X) :
    (∀ X, 0 < X → f' X * X = f' 1 / f 1 * f X) ∧ ∀ X, 0 < X → f X = f 1 * X ^ (f' 1 / f 1) := by
  have hel : ∀ X, 0 < X → f' X * X = f' 1 / f 1 * f X := fun X hX => by
    have hL : HasDerivAt (fun c => f (c * X) * f 1) (f' (1 * X) * X * f 1) 1 :=
      ((hf (1 * X) (by simpa using hX)).comp 1 ((hasDerivAt_id (1 : ℝ)).mul_const X)).mul_const
        (f 1) |>.congr_deriv (by simp)
    have hR : HasDerivAt (fun c => f c * f X) (f' 1 * f X) 1 := (hf 1 one_pos).mul_const _
    have heq : (fun c => f (c * X) * f 1) =ᶠ[𝓝 1] fun c => f c * f X := by
      filter_upwards [lt_mem_nhds one_pos] with c hc using hcauchy c X hc hX
    have := hL.unique (hR.congr_of_eventuallyEq heq)
    rw [one_mul] at this
    field_simp
    linarith
  exact ⟨hel, a2_power_of_elasticity hf hel⟩

/-- HM, Appendix A.2, p. 71: **the book's inference is invalid.** For any `c > 0`, `c ≠ 1`, and
`κ`, the function `f(X) = X^κ(2 + sin(2π ln X/ln c))` satisfies `f(cX) = c^κf(X)` for every
`X > 0` (so `f(X₀c^{t+1})/f(X₀c^t)` is constant for every `X₀`), yet its elasticity
`f′(X)X/f(X)` is `κ + π/ln c` at `X = 1` and `κ` at `X = c^{1/4}`. -/
theorem a2_printed_false {c κ : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) :
    let f : ℝ → ℝ := fun X => X ^ κ * (2 + Real.sin (2 * Real.pi * Real.log X / Real.log c))
    (∀ X, 0 < X → f (c * X) = c ^ κ * f X) ∧
      ∃ d₁ d₂ X₂, 0 < X₂ ∧ HasDerivAt f d₁ 1 ∧ HasDerivAt f d₂ X₂ ∧
        d₁ * 1 / f 1 = κ + Real.pi / Real.log c ∧ d₂ * X₂ / f X₂ = κ ∧
        κ + Real.pi / Real.log c ≠ κ := by
  intro f
  have hlc : Real.log c ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.1 h with h | h | h
    · exact hc.ne' h
    · exact hc1 h
    · linarith
  have hd : ∀ X, 0 < X → HasDerivAt f (κ * X ^ (κ - 1) * (2 + Real.sin (2 * Real.pi *
      Real.log X / Real.log c)) + X ^ κ * (Real.cos (2 * Real.pi * Real.log X / Real.log c) *
      (2 * Real.pi * X⁻¹ / Real.log c))) X := fun X hX => by
    have h1 := Real.hasDerivAt_rpow_const (p := κ) (Or.inl hX.ne')
    have hθ := ((Real.hasDerivAt_log hX.ne').const_mul (2 * Real.pi)).div_const (Real.log c)
    exact h1.mul (hθ.sin.const_add 2)
  set X₂ := Real.exp (Real.log c / 4) with hX₂
  have hX₂0 : 0 < X₂ := Real.exp_pos _
  have hθ₂ : 2 * Real.pi * Real.log X₂ / Real.log c = Real.pi / 2 := by
    rw [hX₂, Real.log_exp]; field_simp; ring
  have hd1 : HasDerivAt f (κ * 2 + 2 * Real.pi / Real.log c) 1 := by simpa using hd 1 one_pos
  refine ⟨fun X hX => ?_, _, _, X₂, hX₂0, hd1, hd X₂ hX₂0, ?_, ?_, ?_⟩
  · simp only [f]
    rw [Real.mul_rpow hc.le hX.le, Real.log_mul hc.ne' hX.ne']
    have : 2 * Real.pi * (Real.log c + Real.log X) / Real.log c =
        2 * Real.pi * Real.log X / Real.log c + 2 * Real.pi := by field_simp; ring
    rw [this, Real.sin_add_two_pi]
    ring
  · simp only [f, Real.log_one, mul_zero, zero_div, Real.sin_zero, Real.one_rpow, add_zero,
      mul_one]
    field_simp
  · simp only [f, hθ₂, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul, mul_zero, add_zero]
    rw [Real.rpow_sub_one hX₂0.ne']
    have : X₂ ^ κ ≠ 0 := (Real.rpow_pos_of_pos hX₂0 _).ne'
    field_simp
  · intro h
    have : Real.pi / Real.log c = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h' | h'
    · exact Real.pi_ne_zero h'
    · exact hlc h'

/-- HM, Appendix A.2, p. 71: Cobb–Douglas technical progress is always labour-augmenting:
`Z(BK)^α(AL)^{1−α} = ZK^α(ÃL)^{1−α}` with `Ã = AB^{α/(1−α)}` (all positive, `α ≠ 1`). -/
theorem a2_labour_augmenting {Z A B K L α : ℝ} (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (hL : 0 < L) (hα : α ≠ 1) :
    Z * (B * K) ^ α * (A * L) ^ (1 - α) = Z * K ^ α * (A * B ^ (α / (1 - α)) * L) ^ (1 - α) := by
  have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  have hBp : 0 < B ^ (α / (1 - α)) := Real.rpow_pos_of_pos hB _
  rw [Real.mul_rpow hB.le hK.le, Real.mul_rpow hA.le hL.le,
    Real.mul_rpow (mul_pos hA hBp).le hL.le, Real.mul_rpow hA.le hBp.le, ← Real.rpow_mul hB.le,
    div_mul_cancel₀ α h1α]
  ring

/-- HM, (A.2.2), p. 72: if the marginal rate of substitution `m(C) = u₂/u₁` is homogeneous of
degree one in consumption (`m(gC) = g m(C)` for `g > 0`, as required along a balanced path), then
`m(C) = C p` with `p = m(1)`, i.e. `u₂/u₁ = C p(1 − L)`. -/
theorem eq_A_2_2 {m : ℝ → ℝ} (hm : ∀ g C, 0 < g → 0 < C → m (g * C) = g * m C) :
    ∀ C, 0 < C → m C = C * m 1 := fun C hC => by
  simpa using hm C 1 hC one_pos

/-- HM, (A.2.3)–(A.2.7), pp. 72–73 (from AKMM, (12.A.1)–(12.A.2)): fix a leisure level and let
`u = u(·, 1 − L)` have `u₁ > 0` and `u₁₁` on `(0, ∞)`. If the Euler ratio is the same at every
consumption level on every balanced path (for every growth factor `1 + γ > 0` there is `M` with
`u₁((1 + γ)C) = Mu₁(C)`), then for some `η`: `Cu₁₁/u₁ = −η` (A.2.3), `u₁ = u₁(1)C^{−η}`
(A.2.6), and (A.2.7) `u = u₁(1)C^{1−η}/(1 − η) + v₂` (`η ≠ 1`) or `u₁(1) ln C + u(1)`
(`η = 1`). -/
theorem eq_A_2_7 {u u1 u11 : ℝ → ℝ} (hu : ∀ c, 0 < c → HasDerivAt u (u1 c) c)
    (hu1 : ∀ c, 0 < c → HasDerivAt u1 (u11 c) c) (hpos : ∀ c, 0 < c → 0 < u1 c)
    (hbgp : ∀ γ, -1 < γ → ∃ M, ∀ c, 0 < c → u1 ((1 + γ) * c) = M * u1 c) :
    ∃ η, (∀ c, 0 < c → c * u11 c / u1 c = -η) ∧ (∀ c, 0 < c → u1 c = u1 1 * c ^ (-η)) ∧
      (η = 1 → ∀ c, 0 < c → u c = u1 1 * Real.log c + u 1) ∧
      (η ≠ 1 → ∃ v₂, ∀ c, 0 < c → u c = u1 1 * c ^ (1 - η) / (1 - η) + v₂) :=
  AKMM.LaborSupply.eq_12_A_2 hu hu1 hpos hbgp

/-- HM, (1.39) and (A.2.7), pp. 36, 73–74, **"only if"** (from AKMM `eq_12_37_only_if`): within
the class `u = v₁(ℓ)C^{1−η(ℓ)}/(1 − η(ℓ)) + v₂(ℓ)` (leisure `ℓ ∈ (0, 1)`, `v₁ > 0`,
`η(ℓ) ≠ 1`, all differentiable), if the marginal rate of substitution is homogeneous of degree
one in `C` at every leisure level, then `η` and `v₂` are constant: `u` is
`C^{1−η}v₁(ℓ)/(1 − η)` up to an additive constant, the form (1.39). -/
theorem eq_1_39_only_if {a s b a' s' b' : ℝ → ℝ} {Ul : ℝ → ℝ → ℝ}
    (ha : ∀ l ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt a (a' l) l)
    (hs : ∀ l ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (s' l) l)
    (hb : ∀ l ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt b (b' l) l)
    (hapos : ∀ l ∈ Set.Ioo (0 : ℝ) 1, 0 < a l) (hs1 : ∀ l ∈ Set.Ioo (0 : ℝ) 1, s l ≠ 1)
    (hUl : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ C, 0 < C →
      HasDerivAt (fun x => a x * C ^ (1 - s x) / (1 - s x) + b x) (Ul l C) l)
    (hhom : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ g, 0 < g → ∀ C, 0 < C →
      Ul l (g * C) * (a l * C ^ (-s l)) = g * Ul l C * (a l * (g * C) ^ (-s l))) :
    ∃ η v₂, ∀ l ∈ Set.Ioo (0 : ℝ) 1, s l = η ∧ b l = v₂ :=
  AKMM.LaborSupply.eq_12_37_only_if ha hs hb hapos hs1 hUl hhom

/-- HM, (1.39), p. 36, **"if"** (from AKMM `kpr_homog`): for `u = C^{1−η}v(ℓ)/(1 − η)`
(`η ≠ 1`) or `ln C + v(ℓ)`, scaling consumption by `g > 0` multiplies `u₁` by `g^{−η}` (so the
Euler ratio is constant along a balanced path) and the marginal rate of substitution `u₂/u₁` by
`g` (so it grows with the wage at constant hours). -/
theorem eq_1_39_if {η g C l : ℝ} {v v' : ℝ → ℝ} (hg : 0 < g) (hC : 0 < C)
    (hU : AKMM.LaborSupply.kprUC η v C l ≠ 0) :
    AKMM.LaborSupply.kprUC η v (g * C) l = g ^ (-η) * AKMM.LaborSupply.kprUC η v C l ∧
      AKMM.LaborSupply.kprUl η v' (g * C) l / AKMM.LaborSupply.kprUC η v (g * C) l =
        g * (AKMM.LaborSupply.kprUl η v' C l / AKMM.LaborSupply.kprUC η v C l) := by
  obtain ⟨h1, h2⟩ := AKMM.LaborSupply.kpr_homog (σ := η) (v := v) (v' := v') (l := l) hg hC
  refine ⟨h1, ?_⟩
  rw [h1, h2]
  have hp : g ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
  have he : g ^ (1 - η) = g * g ^ (-η) := by
    rw [sub_eq_add_neg, Real.rpow_add hg, Real.rpow_one]
  rw [he]
  field_simp

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Parameterisations of utility and important elasticities

HM, §1.5.3, pp. 39–43, and (1.49a) on p. 36.

* **Risk aversion**: for strictly concave `u` a gamble is worse than its mean,
  `pu(C₁) + (1 − p)u(C₂) < u(C̄)`, the certainty equivalent is below the mean, and for linear `u`
  they coincide (`pr_risk_aversion`). The CRRA function (1.45) has `R(C) = η` (`eq_1_45`) and tends
  to `ln C` as `η → 1` (`fn_19`, from AKMM).
* **The intertemporal elasticity of substitution** (1.46): along an indifference curve through
  `C₁ = C₂ = C`, the ratio of the derivatives of `ln(C₂/C₁)` and `ln MRS` is
  `−u′(C)/(Cu″(C)) = 1/R(C)` (`eq_1_46`), so `1/η` for (1.45) (`eq_1_46_crra`).
* **Frisch elasticity** (1.48): solving the differentials of footnote 22 gives
  `dL = −u₁u₁₁/(u₂₂u₁₁ − u₁₂u₂₁) dw` (`eq_1_48`); the printed footnote omits the factor `w` on
  `u₁₁dC + u₁₂dL`, which is harmless since that bracket is `du₁ = 0`. Strict concavity makes the
  elasticity positive (`pr_frisch_pos`).
* **Power utility** `κC^p(1 − L)^q + d` (covering (1.49a) and (1.49b)): partial derivatives
  (`pw_partials`), the Frisch elasticity `(1 − p)/(1 − p − q) · (1 − L)/L`, Swanson's
  `λ = (1 − L)/C` and `R = 1 − p − q` (`pw_frisch_swanson`). Hence (1.50a), (1.50b), (1.52a),
  (1.52b) (`eq_1_50a_1_52a`, `eq_1_50b_1_52b`), and for (1.49a) the second-order conditions
  `u₁₁ < 0`, `u₁₁u₂₂ − u₁₂² > 0` hold iff `η > θ/(1 + θ)` (`eq_1_49a_concave`).
* **GHH** (1.49c): partials (`ghh_partials`), Frisch `1/ν₁` (`eq_1_50c`), `λ = 0` and the
  consumption-only relative risk aversion `ηC/(C − ν₀L^{1+ν₁}/(1 + ν₁))` (`ghh_swanson`).
* **Separable** (1.49d): partials (`sep_partials`), Frisch `(1 − L)/(γ₁L)` (`eq_1_50d`), and
  Swanson's `R = ηγ₁(1 + s)/(γ₁ + ηs)` with `s = γ₀(1 − L)^{1−γ₁}C^{η−1}` (`sep_swanson`).

Swanson's result that the IES equals `1/R` iff `λ = (L̄ − L)/C` is cited and not formalised; we
prove that `λ = (1 − L)/C` holds for (1.49a) and (1.49b).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, p. 40: **risk aversion.** For `u` strictly concave on `D`, `C₁ ≠ C₂` in `D` and
`p ∈ (0, 1)`, the expected utility of the gamble is below the utility of its mean,
`pu(C₁) + (1 − p)u(C₂) < u(C̄)`; if `u` is also strictly increasing, the certainty equivalent
`C̃` (`u(C̃) = E(u)`) is below `C̄`. For linear `u` the two coincide. -/
theorem pr_risk_aversion {u : ℝ → ℝ} {D : Set ℝ} {p C₁ C₂ Ct : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h1 : C₁ ∈ D) (h2 : C₂ ∈ D) (hne : C₁ ≠ C₂) :
    (StrictConcaveOn ℝ D u → p * u C₁ + (1 - p) * u C₂ < u (p * C₁ + (1 - p) * C₂)) ∧
      (StrictConcaveOn ℝ D u → StrictMono u → u Ct = p * u C₁ + (1 - p) * u C₂ →
        Ct < p * C₁ + (1 - p) * C₂) ∧
      (∀ a b : ℝ, p * (a * C₁ + b) + (1 - p) * (a * C₂ + b) = a * (p * C₁ + (1 - p) * C₂) + b) := by
  have hlt : StrictConcaveOn ℝ D u → p * u C₁ + (1 - p) * u C₂ < u (p * C₁ + (1 - p) * C₂) :=
    fun hu => by simpa [smul_eq_mul] using hu.2 h1 h2 hne hp0 (by linarith) (by ring)
  refine ⟨hlt, fun hu hmono hCt => ?_, fun a b => by ring⟩
  have := hlt hu
  rw [← hCt] at this
  exact hmono.lt_iff_lt.1 this

/-- HM, (1.45), p. 41: the CRRA function `u(C) = (C^{1−η} − 1)/(1 − η)` (`η ≠ 1`, `C > 0`) has
`u′(C) = C^{−η}`, `u″(C) = −ηC^{−η−1}`, and relative risk aversion `R(C) = −Cu″/u′ = η`. -/
theorem eq_1_45 {η C : ℝ} (hη : η ≠ 1) (hC : 0 < C) :
    HasDerivAt (fun x => (x ^ (1 - η) - 1) / (1 - η)) (C ^ (-η)) C ∧
      HasDerivAt (fun x => x ^ (-η)) (-η * C ^ (-η - 1)) C ∧
      -(C * (-η * C ^ (-η - 1))) / C ^ (-η) = η := by
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  refine ⟨?_, Real.hasDerivAt_rpow_const (Or.inl hC.ne'), ?_⟩
  · have := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hC.ne')).sub_const 1).div_const
      (1 - η)
    convert this using 1
    rw [show (1 : ℝ) - η - 1 = -η by ring]
    field_simp
  · rw [Real.rpow_sub_one hC.ne']
    have : C ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
    field_simp

/-- HM, footnote 19, p. 41: `(C^{1−η} − 1)/(1 − η) → ln C` as `η → 1` (from AKMM). -/
theorem fn_19 {C : ℝ} (hC : 0 < C) :
    Tendsto (fun η => (C ^ (1 - η) - 1) / (1 - η)) (𝓝[≠] 1) (𝓝 (Real.log C)) :=
  AKMM.DynamicOptimization.crra_tendsto_log hC

/-- HM, (1.46) and footnote 21, p. 42: **the IES equals `1/R`.** Let `u` have derivative `u′`
near `C > 0`, `u′` have derivative `u″ ≠ 0` at `C`, `u′ > 0`, and let `C₂ = g(C₁)` describe the
indifference curve `u(C₁) + βu(C₂) = Ū` through `(C, C)` (`g(C) = C`, `g` differentiable at `C`).
Then `g′(C) = −1/β`, and the derivatives of `ln(C₂/C₁) = ln g(C₁) − ln C₁` and of
`ln MRS = ln u′(C₁) − ln β − ln u′(g(C₁))` at `C` have ratio `−u′(C)/(Cu″(C))`. -/
theorem eq_1_46 {u u' g : ℝ → ℝ} {β C u'' g' Ubar : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hu : ∀ᶠ x in 𝓝 C, HasDerivAt u (u' x) x) (hu' : HasDerivAt u' u'' C) (hpos : 0 < u' C)
    (hu'' : u'' ≠ 0) (hgC : g C = C) (hg : HasDerivAt g g' C)
    (hind : ∀ᶠ x in 𝓝 C, u x + β * u (g x) = Ubar) :
    g' = -1 / β ∧
      HasDerivAt (fun x => Real.log (g x) - Real.log x) (g' / C - 1 / C) C ∧
      HasDerivAt (fun x => Real.log (u' x) - Real.log β - Real.log (u' (g x)))
        (u'' / u' C - u'' * g' / u' C) C ∧
      (g' / C - 1 / C) / (u'' / u' C - u'' * g' / u' C) = -u' C / (C * u'') := by
  have huC : HasDerivAt u (u' C) C := hu.self_of_nhds
  have hug : HasDerivAt u (u' (g C)) (g C) := by rw [hgC]; exact huC
  have hI : HasDerivAt (fun x => u x + β * u (g x)) (u' C + β * (u' (g C) * g')) C :=
    huC.add ((hug.comp C hg).const_mul β)
  have hI0 : HasDerivAt (fun x => u x + β * u (g x)) 0 C :=
    (hasDerivAt_const C Ubar).congr_of_eventuallyEq hind
  have hg' : g' = -1 / β := by
    have := hI.unique hI0
    rw [hgC] at this
    field_simp
    nlinarith [this]
  have hu'g : HasDerivAt u' u'' (g C) := by rw [hgC]; exact hu'
  refine ⟨hg', ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x => Real.log (g x) - Real.log x) (g' / g C - C⁻¹) C :=
      (hg.log (by rw [hgC]; exact hC.ne')).sub (Real.hasDerivAt_log hC.ne')
    rw [hgC] at h1
    rw [one_div]
    exact h1
  · have ha : HasDerivAt (fun x => Real.log (u' x)) (u'' / u' C) C := hu'.log hpos.ne'
    have hb : HasDerivAt (fun x => Real.log (u' (g x))) (u'' * g' / u' C) C := by
      have := (hu'g.comp C hg).log (by simp only [Function.comp_apply, hgC]; exact hpos.ne')
      simpa only [Function.comp_apply, hgC] using this
    exact (ha.sub_const _).sub hb
  · have hden : u'' / u' C - u'' * (-1 / β) / u' C = u'' * (β + 1) / (β * u' C) := by
      field_simp; ring
    have hβ1 : β + 1 ≠ 0 := by linarith
    rw [hg', hden, div_eq_div_iff (by positivity) (mul_ne_zero hC.ne' hu'')]
    field_simp
    ring

/-- HM, p. 42: for the isoelastic function (1.45), `−u′(C)/(Cu″(C)) = 1/η`. -/
theorem eq_1_46_crra {η C : ℝ} (hη : η ≠ 0) (hC : 0 < C) :
    -C ^ (-η) / (C * (-η * C ^ (-η - 1))) = 1 / η := by
  rw [Real.rpow_sub_one hC.ne']
  have : C ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  field_simp

/-- HM, (1.48) and footnote 22, pp. 42–43: **the Frisch elasticity.** If the differentials
satisfy `du₁ = u₁₁dC + u₁₂dL = 0` and the differential of the labour-supply condition
`wu₁ = −u₂`, `u₁dw + w(u₁₁dC + u₁₂dL) = −u₂₁dC − u₂₂dL` (with `u₂₁ = u₁₂`, `u₁₁ ≠ 0`,
`u₂₂u₁₁ − u₁₂u₂₁ ≠ 0`), then `dL = −u₁u₁₁/(u₂₂u₁₁ − u₁₂u₂₁) dw`, so
`d ln L/d ln w = −u₁u₁₁/(u₂₂u₁₁ − u₁₂u₂₁) · w/L`. The footnote prints the second differential
without the factor `w`; since `u₁₁dC + u₁₂dL = 0` the conclusion is the same. -/
theorem eq_1_48 {u1 u11 u12 u21 u22 w dC dL dw : ℝ} (hD : u22 * u11 - u12 * u21 ≠ 0)
    (hdu1 : u11 * dC + u12 * dL = 0) :
    (u1 * dw + w * (u11 * dC + u12 * dL) = -u21 * dC - u22 * dL ↔
      u1 * dw + (u11 * dC + u12 * dL) = -u21 * dC - u22 * dL) ∧
    (u1 * dw + w * (u11 * dC + u12 * dL) = -u21 * dC - u22 * dL →
      dL = -(u1 * u11) / (u22 * u11 - u12 * u21) * dw) := by
  have hz : w * (u11 * dC + u12 * dL) = 0 := by rw [hdu1, mul_zero]
  refine ⟨by rw [hz, hdu1], fun h => ?_⟩
  have key : u1 * u11 * dw = -(u22 * u11 - u12 * u21) * dL := by
    linear_combination u11 * h - u21 * hdu1 - u11 * w * hdu1
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hD]
  linarith [key]

/-- HM, p. 42: **strict concavity makes the Frisch elasticity positive**: with `u₁ > 0`,
`u₁₁ < 0`, `u₁₁u₂₂ − u₁₂² > 0`, `u₂ < 0`, `L > 0`, the elasticity
`−u₁u₁₁/(u₂₂u₁₁ − u₁₂²) · w/L` with `w = −u₂/u₁` is positive. -/
theorem pr_frisch_pos {u1 u2 u11 u12 u22 L : ℝ} (hu1 : 0 < u1) (hu2 : u2 < 0) (hu11 : u11 < 0)
    (hD : 0 < u22 * u11 - u12 ^ 2) (hL : 0 < L) :
    0 < -(u1 * u11) / (u22 * u11 - u12 ^ 2) * ((-u2 / u1) / L) := by
  have h1 : 0 < -(u1 * u11) := by nlinarith
  have h2 : 0 < -u2 / u1 := div_pos (by linarith) hu1
  positivity

/-! ### Power utility: (1.49a) and (1.49b) -/

/-- Power utility `κC^p(1 − L)^q + d` (HM, (1.49a)–(1.49b), pp. 42–43). -/
noncomputable def pwU (κ p q d C L : ℝ) : ℝ := κ * C ^ p * (1 - L) ^ q + d

/-- HM, (1.49a)–(1.49b): **partial derivatives of power utility.** For `C > 0`, `L < 1`:
`u₁ = κpC^{p−1}(1 − L)^q`, `u₂ = −κqC^p(1 − L)^{q−1}`, `u₁₁ = κp(p − 1)C^{p−2}(1 − L)^q`,
`u₁₂ = −κpqC^{p−1}(1 − L)^{q−1}`, `u₂₂ = κq(q − 1)C^p(1 − L)^{q−2}`. -/
theorem pw_partials {κ p q d C L : ℝ} (hC : 0 < C) (hL : L < 1) :
    HasDerivAt (fun x => pwU κ p q d x L) (κ * p * C ^ (p - 1) * (1 - L) ^ q) C ∧
    HasDerivAt (fun y => pwU κ p q d C y) (-(κ * q * C ^ p * (1 - L) ^ (q - 1))) L ∧
    HasDerivAt (fun x => κ * p * x ^ (p - 1) * (1 - L) ^ q)
      (κ * p * (p - 1) * C ^ (p - 2) * (1 - L) ^ q) C ∧
    HasDerivAt (fun y => κ * p * C ^ (p - 1) * (1 - y) ^ q)
      (-(κ * p * q * C ^ (p - 1) * (1 - L) ^ (q - 1))) L ∧
    HasDerivAt (fun y => -(κ * q * C ^ p * (1 - y) ^ (q - 1)))
      (κ * q * (q - 1) * C ^ p * (1 - L) ^ (q - 2)) L := by
  have hx : 0 < 1 - L := by linarith
  have hl : HasDerivAt (fun y : ℝ => 1 - y) (-1) L := by
    simpa using (hasDerivAt_id L).const_sub 1
  have hxq := hl.rpow_const (p := q) (Or.inl hx.ne')
  have hxq1 := hl.rpow_const (p := q - 1) (Or.inl hx.ne')
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold pwU
    convert ((((Real.hasDerivAt_rpow_const (p := p) (Or.inl hC.ne')).const_mul κ).mul_const
      ((1 - L) ^ q)).add_const d) using 1
    ring
  · unfold pwU
    convert ((hxq.const_mul (κ * C ^ p)).add_const d) using 1
    ring
  · convert (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hC.ne')).const_mul
      (κ * p)).mul_const ((1 - L) ^ q)) using 1
    rw [show p - 1 - 1 = p - 2 by ring]; ring
  · convert hxq.const_mul (κ * p * C ^ (p - 1)) using 1
    ring
  · convert (hxq1.const_mul (κ * q * C ^ p)).neg using 1
    rw [show q - 1 - 1 = q - 2 by ring]; ring

/-- HM, (1.48), (1.51): **Frisch elasticity and Swanson's risk aversion for power utility.**
At the partial derivatives of `κC^p(1 − L)^q + d` (`pw_partials`; `C > 0`, `0 < L < 1`,
`κ, p, q ≠ 0`, `p + q ≠ 0`, `p + q ≠ 1`), with `w = −u₂/u₁`:
the Frisch elasticity is `(1 − p)/(1 − p − q) · (1 − L)/L`, Swanson's `λ` is `(1 − L)/C`, and
`R(C, L) = 1 − p − q`. -/
theorem pw_frisch_swanson {κ p q C L : ℝ} (hκ : κ ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : p + q ≠ 0) (hpq1 : 1 - p - q ≠ 0) (hC : 0 < C) (hL0 : 0 < L) (hL1 : L < 1) :
    let u1 := κ * p * C ^ (p - 1) * (1 - L) ^ q
    let u2 := -(κ * q * C ^ p * (1 - L) ^ (q - 1))
    let u11 := κ * p * (p - 1) * C ^ (p - 2) * (1 - L) ^ q
    let u12 := -(κ * p * q * C ^ (p - 1) * (1 - L) ^ (q - 1))
    let u22 := κ * q * (q - 1) * C ^ p * (1 - L) ^ (q - 2)
    let w := -u2 / u1
    let lam := (u1 * u12 - u2 * u11) / (u1 * u22 - u2 * u12)
    (-(u1 * u11) / (u22 * u11 - u12 ^ 2) * (w / L) = (1 - p) / (1 - p - q) * ((1 - L) / L)) ∧
      lam = (1 - L) / C ∧
      (-u11 + lam * u12) / u1 * ((C + w * (1 - L)) / (1 + w * lam)) = 1 - p - q := by
  intro u1 u2 u11 u12 u22 w lam
  have hx : 0 < 1 - L := by linarith
  set P := C ^ p with hP
  set Q := (1 - L) ^ q with hQ
  have hP0 : 0 < P := Real.rpow_pos_of_pos hC p
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hx q
  have e1 : C ^ (p - 1) = P / C := Real.rpow_sub_one hC.ne' p
  have e2 : C ^ (p - 2) = P / C ^ 2 := by
    rw [Real.rpow_sub hC, Real.rpow_two]
  have e3 : (1 - L) ^ (q - 1) = Q / (1 - L) := Real.rpow_sub_one hx.ne' q
  have e4 : (1 - L) ^ (q - 2) = Q / (1 - L) ^ 2 := by
    rw [Real.rpow_sub hx, Real.rpow_two]
  have hu1 : u1 = κ * p * P * Q / C := by simp only [u1, e1]; ring
  have hu2 : u2 = -(κ * q * P * Q / (1 - L)) := by simp only [u2, e3]; ring
  have hu11 : u11 = κ * p * (p - 1) * P * Q / C ^ 2 := by simp only [u11, e2]; ring
  have hu12 : u12 = -(κ * p * q * P * Q / (C * (1 - L))) := by
    simp only [u12, e1, e3]; field_simp
  have hu22 : u22 = κ * q * (q - 1) * P * Q / (1 - L) ^ 2 := by simp only [u22, e4]; ring
  have hx' := hx.ne'
  have hC' := hC.ne'
  have hw : w = q * C / (p * (1 - L)) := by
    simp only [w, hu1, hu2]; field_simp
  have hlam : lam = (1 - L) / C := by
    simp only [lam, hu1, hu2, hu11, hu12, hu22]
    have hk : κ * κ * p * q * P * P * Q * Q ≠ 0 := by positivity
    field_simp
    ring
  have hD : u22 * u11 - u12 ^ 2 =
      κ ^ 2 * p * q * (1 - p - q) * P ^ 2 * Q ^ 2 / (C ^ 2 * (1 - L) ^ 2) := by
    rw [hu22, hu11, hu12]; field_simp; ring
  have hP' := hP0.ne'
  have hQ' := hQ0.ne'
  refine ⟨?_, hlam, ?_⟩
  · rw [hD, hw, hu1, hu11]
    have hL' := hL0.ne'
    field_simp
    ring
  · rw [hlam, hw, hu1, hu11, hu12]
    have h1 : 1 + q * C / (p * (1 - L)) * ((1 - L) / C) = (p + q) / p := by field_simp
    have h2 : C + q * C / (p * (1 - L)) * (1 - L) = C * (p + q) / p := by field_simp
    rw [h1, h2]
    field_simp
    ring

/-- HM, (1.49a), p. 42: the KPR form `((C(1 − L)^θ)^{1−η} − 1)/(1 − η)` is the power utility
`κC^p(1 − L)^q + d` with `κ = 1/(1 − η)`, `p = 1 − η`, `q = θ(1 − η)`, `d = −1/(1 − η)`. -/
theorem eq_1_49a_form {η θ C L : ℝ} (hC : 0 < C) (hL : L < 1) :
    ((C * (1 - L) ^ θ) ^ (1 - η) - 1) / (1 - η) =
      pwU (1 / (1 - η)) (1 - η) (θ * (1 - η)) (-1 / (1 - η)) C L := by
  have hx : 0 < 1 - L := by linarith
  unfold pwU
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
  ring

/-- HM, (1.49b), p. 43: `((C^γ(1 − L)^{1−γ})^{1−η} − 1)/(1 − η)` is the power utility with
`κ = 1/(1 − η)`, `p = γ(1 − η)`, `q = (1 − γ)(1 − η)`, `d = −1/(1 − η)`. -/
theorem eq_1_49b_form {η γ C L : ℝ} (hC : 0 < C) (hL : L < 1) :
    ((C ^ γ * (1 - L) ^ (1 - γ)) ^ (1 - η) - 1) / (1 - η) =
      pwU (1 / (1 - η)) (γ * (1 - η)) ((1 - γ) * (1 - η)) (-1 / (1 - η)) C L := by
  have hx : 0 < 1 - L := by linarith
  unfold pwU
  rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hx.le _),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hC.le]
  ring

/-- HM, (1.50a) and (1.52a), p. 43: for (1.49a) (`p = 1 − η`, `q = θ(1 − η)`), the Frisch
elasticity `(1 − p)/(1 − p − q) · (1 − L)/L` is `(1 − L)/L · η/(η − θ(1 − η))` and Swanson's
`R = 1 − p − q = η − θ(1 − η)`. -/
theorem eq_1_50a_1_52a {η θ L : ℝ} :
    (1 - (1 - η)) / (1 - (1 - η) - θ * (1 - η)) * ((1 - L) / L) =
        (1 - L) / L * (η / (η - θ * (1 - η))) ∧
      1 - (1 - η) - θ * (1 - η) = η - θ * (1 - η) := by
  constructor <;> ring

/-- HM, (1.50b) and (1.52b), p. 43: for (1.49b) (`p = γ(1 − η)`, `q = (1 − γ)(1 − η)`), the
Frisch elasticity is `(1 − L)/L · (1 − γ(1 − η))/η` and Swanson's `R = η`. -/
theorem eq_1_50b_1_52b {η γ L : ℝ} :
    (1 - γ * (1 - η)) / (1 - γ * (1 - η) - (1 - γ) * (1 - η)) * ((1 - L) / L) =
        (1 - L) / L * ((1 - γ * (1 - η)) / η) ∧
      1 - γ * (1 - η) - (1 - γ) * (1 - η) = η := by
  constructor <;> ring

/-- HM, p. 36 (and footnote 38, p. 61): **concavity of (1.49a).** For `θ > 0`, `η ≠ 1`,
`C > 0`, `L < 1`, the second partial derivatives of (1.49a) satisfy `u₁₁ < 0` iff `η > 0`, and
`u₁₁u₂₂ − u₁₂² > 0` iff `η > θ/(1 + θ)` (the book's restriction for strict concavity). -/
theorem eq_1_49a_concave {η θ C L : ℝ} (hθ : 0 < θ) (hη : η ≠ 1) (hC : 0 < C) (hL : L < 1) :
    let κ := 1 / (1 - η)
    let p := 1 - η
    let q := θ * (1 - η)
    let u11 := κ * p * (p - 1) * C ^ (p - 2) * (1 - L) ^ q
    let u12 := -(κ * p * q * C ^ (p - 1) * (1 - L) ^ (q - 1))
    let u22 := κ * q * (q - 1) * C ^ p * (1 - L) ^ (q - 2)
    (u11 < 0 ↔ 0 < η) ∧ (0 < u11 * u22 - u12 ^ 2 ↔ θ / (1 + θ) < η) := by
  intro κ p q u11 u12 u22
  have hx : 0 < 1 - L := by linarith
  have h1η : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hP0 : 0 < C ^ p := Real.rpow_pos_of_pos hC p
  have hQ0 : 0 < (1 - L) ^ q := Real.rpow_pos_of_pos hx q
  have e1 : C ^ (p - 1) = C ^ p / C := Real.rpow_sub_one hC.ne' p
  have e2 : C ^ (p - 2) = C ^ p / C ^ 2 := by rw [Real.rpow_sub hC, Real.rpow_two]
  have e3 : (1 - L) ^ (q - 1) = (1 - L) ^ q / (1 - L) := Real.rpow_sub_one hx.ne' q
  have e4 : (1 - L) ^ (q - 2) = (1 - L) ^ q / (1 - L) ^ 2 := by
    rw [Real.rpow_sub hx, Real.rpow_two]
  simp only [u11, u12, u22, e1, e2, e3, e4]
  generalize C ^ p = P at hP0 ⊢
  generalize (1 - L) ^ q = Q at hQ0 ⊢
  simp only [κ, p, q]
  have hC' := hC.ne'
  have hx' := hx.ne'
  have hu11 : 1 / (1 - η) * (1 - η) * (1 - η - 1) * (P / C ^ 2) * Q = -η * (P * Q / C ^ 2) := by
    field_simp; ring
  have hdet : 1 / (1 - η) * (1 - η) * (1 - η - 1) * (P / C ^ 2) * Q *
      (1 / (1 - η) * (θ * (1 - η)) * (θ * (1 - η) - 1) * P * (Q / (1 - L) ^ 2)) -
      (-(1 / (1 - η) * (1 - η) * (θ * (1 - η)) * (P / C) * (Q / (1 - L)))) ^ 2 =
      θ * (η * (1 + θ) - θ) * (P * Q / (C * (1 - L))) ^ 2 := by
    field_simp; ring
  rw [hdet, hu11]
  have hPQ : 0 < (P * Q / (C * (1 - L))) ^ 2 := by positivity
  have hPQ' : 0 < P * Q / C ^ 2 := by positivity
  refine ⟨⟨fun h => ?_, fun h => by nlinarith⟩, ?_⟩
  · by_contra h'
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    constructor <;> intro h
    · have h1 : 0 < θ * (η * (1 + θ) - θ) := pos_of_mul_pos_left h hPQ.le
      have h2 : 0 < η * (1 + θ) - θ := pos_of_mul_pos_right h1 hθ.le
      linarith
    · have : 0 < η * (1 + θ) - θ := by linarith
      positivity

/-- GHH utility `(C − ν₀L^{1+ν₁}/(1 + ν₁))^{1−η}/(1 − η)` (HM, (1.49c), p. 43). -/
noncomputable def ghhU (η ν₀ ν₁ C L : ℝ) : ℝ :=
  (C - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)) ^ (1 - η) / (1 - η)

/-- HM, (1.49c): **partial derivatives of GHH utility.** With `X = C − ν₀L^{1+ν₁}/(1 + ν₁) > 0`,
`L > 0`, `ν₁ ≠ −1`, `η ≠ 1`: `u₁ = X^{−η}`, `u₂ = −ν₀L^{ν₁}X^{−η}`, `u₁₁ = −ηX^{−η−1}`,
`u₁₂ = ην₀L^{ν₁}X^{−η−1}`, `u₂₂ = −ν₀ν₁L^{ν₁−1}X^{−η} − ην₀²L^{2ν₁}X^{−η−1}`. -/
theorem ghh_partials {η ν₀ ν₁ C L : ℝ} (hη : η ≠ 1) (hν : 1 + ν₁ ≠ 0) (hL : 0 < L)
    (hX : 0 < C - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)) :
    let X := C - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)
    HasDerivAt (fun x => ghhU η ν₀ ν₁ x L) (X ^ (-η)) C ∧
    HasDerivAt (fun y => ghhU η ν₀ ν₁ C y) (-(ν₀ * L ^ ν₁ * X ^ (-η))) L ∧
    HasDerivAt (fun x => (x - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)) ^ (-η)) (-η * X ^ (-η - 1)) C ∧
    HasDerivAt (fun y => (C - ν₀ / (1 + ν₁) * y ^ (1 + ν₁)) ^ (-η))
      (η * ν₀ * L ^ ν₁ * X ^ (-η - 1)) L ∧
    HasDerivAt (fun y => -(ν₀ * y ^ ν₁ * (C - ν₀ / (1 + ν₁) * y ^ (1 + ν₁)) ^ (-η)))
      (-(ν₀ * ν₁ * L ^ (ν₁ - 1) * X ^ (-η)) - η * ν₀ ^ 2 * L ^ (2 * ν₁) * X ^ (-η - 1)) L := by
  intro X
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hXL : HasDerivAt (fun y => C - ν₀ / (1 + ν₁) * y ^ (1 + ν₁)) (-(ν₀ * L ^ ν₁)) L := by
    have := ((Real.hasDerivAt_rpow_const (p := 1 + ν₁) (Or.inl hL.ne')).const_mul
      (ν₀ / (1 + ν₁))).const_sub C
    convert this using 1
    rw [show 1 + ν₁ - 1 = ν₁ by ring]; field_simp
  have hXC : HasDerivAt (fun x => x - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)) 1 C := by
    simpa using (hasDerivAt_id C).sub_const (ν₀ / (1 + ν₁) * L ^ (1 + ν₁))
  have hL2 : L ^ (2 * ν₁) = L ^ ν₁ * L ^ ν₁ := by rw [two_mul, Real.rpow_add hL]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ghhU
    convert (hXC.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η) using 1
    rw [show 1 - η - 1 = -η by ring, one_mul, mul_div_cancel_left₀ _ hx]
  · unfold ghhU
    convert (hXL.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η) using 1
    simp only [X]
    rw [show 1 - η - 1 = -η by ring]
    field_simp
  · convert hXC.rpow_const (p := -η) (Or.inl hX.ne') using 1; ring
  · convert hXL.rpow_const (p := -η) (Or.inl hX.ne') using 1; ring
  · have h1 := (Real.hasDerivAt_rpow_const (p := ν₁) (Or.inl hL.ne')).const_mul ν₀
    have h2 := hXL.rpow_const (p := -η) (Or.inl hX.ne')
    convert (h1.mul h2).neg using 1
    rw [hL2]; ring

/-- HM, (1.50c), p. 43: for GHH utility the Frisch elasticity is `1/ν₁`. -/
theorem eq_1_50c {η ν₀ ν₁ X L : ℝ} (hη : 0 < η) (hν₀ : 0 < ν₀) (hν₁ : 0 < ν₁) (hX : 0 < X)
    (hL : 0 < L) :
    let u1 := X ^ (-η)
    let u2 := -(ν₀ * L ^ ν₁ * X ^ (-η))
    let u11 := -η * X ^ (-η - 1)
    let u12 := η * ν₀ * L ^ ν₁ * X ^ (-η - 1)
    let u22 := -(ν₀ * ν₁ * L ^ (ν₁ - 1) * X ^ (-η)) - η * ν₀ ^ 2 * L ^ (2 * ν₁) * X ^ (-η - 1)
    (-(u1 * u11) / (u22 * u11 - u12 ^ 2) * ((-u2 / u1) / L)) = 1 / ν₁ := by
  intro u1 u2 u11 u12 u22
  have hP0 : 0 < X ^ (-η) := Real.rpow_pos_of_pos hX _
  have hM0 : 0 < L ^ ν₁ := Real.rpow_pos_of_pos hL _
  have e1 : X ^ (-η - 1) = X ^ (-η) / X := Real.rpow_sub_one hX.ne' _
  have e2 : L ^ (ν₁ - 1) = L ^ ν₁ / L := Real.rpow_sub_one hL.ne' _
  have e3 : L ^ (2 * ν₁) = L ^ ν₁ * L ^ ν₁ := by rw [two_mul, Real.rpow_add hL]
  have hD : u22 * u11 - u12 ^ 2 = η * ν₀ * ν₁ * L ^ ν₁ * (X ^ (-η)) ^ 2 / (L * X) := by
    simp only [u11, u12, u22, e1, e2, e3]
    field_simp
    ring
  rw [hD]
  simp only [u1, u2, u11, e1]
  generalize X ^ (-η) = P at hP0 ⊢
  generalize L ^ ν₁ = M at hM0 ⊢
  have hX' := hX.ne'
  have hL' := hL.ne'
  have hP' := hP0.ne'
  have hM' := hM0.ne'
  have hη' := hη.ne'
  have hν₀' := hν₀.ne'
  have hν₁' := hν₁.ne'
  field_simp

/-- HM, Problem 1.2, part 2, p. 75: **Swanson's consumption-only risk aversion for GHH utility.**
At the GHH partials, `λ = (u₁u₁₂ − u₂u₁₁)/(u₁u₂₂ − u₂u₁₂) = 0`, and
`R(C) = (−u₁₁ + λu₁₂)/u₁ · C/(1 + wλ) = ηC/X` with `X = C − ν₀L^{1+ν₁}/(1 + ν₁)`. -/
theorem ghh_swanson {η ν₀ ν₁ X L C : ℝ} (hX : 0 < X) :
    let u1 := X ^ (-η)
    let u2 := -(ν₀ * L ^ ν₁ * X ^ (-η))
    let u11 := -η * X ^ (-η - 1)
    let u12 := η * ν₀ * L ^ ν₁ * X ^ (-η - 1)
    let u22 := -(ν₀ * ν₁ * L ^ (ν₁ - 1) * X ^ (-η)) - η * ν₀ ^ 2 * L ^ (2 * ν₁) * X ^ (-η - 1)
    let lam := (u1 * u12 - u2 * u11) / (u1 * u22 - u2 * u12)
    lam = 0 ∧ (-u11 + lam * u12) / u1 * (C / (1 + (-u2 / u1) * lam)) = η * C / X := by
  intro u1 u2 u11 u12 u22 lam
  have hP0 : 0 < X ^ (-η) := Real.rpow_pos_of_pos hX _
  have e1 : X ^ (-η - 1) = X ^ (-η) / X := Real.rpow_sub_one hX.ne' _
  have hlam : lam = 0 := by
    simp only [lam, u1, u2, u11, u12]
    rw [div_eq_zero_iff]; left; ring
  refine ⟨hlam, ?_⟩
  rw [hlam]
  simp only [u1, u11, e1, zero_mul, add_zero, mul_zero, div_one]
  have := hX.ne'
  field_simp

/-! ### Separable utility (1.49d) -/

/-- Separable utility `C^{1−η}/(1 − η) + γ₀(1 − L)^{1−γ₁}/(1 − γ₁)` (HM, (1.49d), p. 43). -/
noncomputable def sepU (η γ₀ γ₁ C L : ℝ) : ℝ :=
  C ^ (1 - η) / (1 - η) + γ₀ * (1 - L) ^ (1 - γ₁) / (1 - γ₁)

/-- HM, (1.49d): **partial derivatives of separable utility.** For `C > 0`, `L < 1`, `η ≠ 1`,
`γ₁ ≠ 1`: `u₁ = C^{−η}`, `u₂ = −γ₀(1 − L)^{−γ₁}`, `u₁₁ = −ηC^{−η−1}`, `u₁₂ = 0`,
`u₂₂ = −γ₀γ₁(1 − L)^{−γ₁−1}`. -/
theorem sep_partials {η γ₀ γ₁ C L : ℝ} (hη : η ≠ 1) (hγ : γ₁ ≠ 1) (hC : 0 < C) (hL : L < 1) :
    HasDerivAt (fun x => sepU η γ₀ γ₁ x L) (C ^ (-η)) C ∧
    HasDerivAt (fun y => sepU η γ₀ γ₁ C y) (-(γ₀ * (1 - L) ^ (-γ₁))) L ∧
    HasDerivAt (fun x => x ^ (-η)) (-η * C ^ (-η - 1)) C ∧
    HasDerivAt (fun _ : ℝ => C ^ (-η)) 0 L ∧
    HasDerivAt (fun y => -(γ₀ * (1 - y) ^ (-γ₁))) (-(γ₀ * γ₁ * (1 - L) ^ (-γ₁ - 1))) L := by
  have hx : 0 < 1 - L := by linarith
  have h1η : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have h1γ : (1 : ℝ) - γ₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have hl : HasDerivAt (fun y : ℝ => 1 - y) (-1) L := by
    simpa using (hasDerivAt_id L).const_sub 1
  refine ⟨?_, ?_, Real.hasDerivAt_rpow_const (Or.inl hC.ne'), hasDerivAt_const _ _, ?_⟩
  · unfold sepU
    convert ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hC.ne')).div_const
      (1 - η)).add_const (γ₀ * (1 - L) ^ (1 - γ₁) / (1 - γ₁)) using 1
    rw [show 1 - η - 1 = -η by ring]; field_simp
  · unfold sepU
    convert (((hl.rpow_const (p := 1 - γ₁) (Or.inl hx.ne')).const_mul γ₀).div_const
      (1 - γ₁)).const_add (C ^ (1 - η) / (1 - η)) using 1
    rw [show 1 - γ₁ - 1 = -γ₁ by ring]; field_simp
  · convert ((hl.rpow_const (p := -γ₁) (Or.inl hx.ne')).const_mul γ₀).neg using 1
    ring

/-- HM, (1.50d), p. 43: for separable utility (1.49d) the Frisch elasticity is
`(1 − L)/L · 1/γ₁` (`u₁₂ = 0`). -/
theorem eq_1_50d {η γ₀ γ₁ C L : ℝ} (hη : 0 < η) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hC : 0 < C)
    (hL0 : 0 < L) (hL1 : L < 1) :
    let u1 := C ^ (-η)
    let u2 := -(γ₀ * (1 - L) ^ (-γ₁))
    let u11 := -η * C ^ (-η - 1)
    let u22 := -(γ₀ * γ₁ * (1 - L) ^ (-γ₁ - 1))
    (-(u1 * u11) / (u22 * u11 - 0 ^ 2) * ((-u2 / u1) / L)) = (1 - L) / L * (1 / γ₁) := by
  intro u1 u2 u11 u22
  have hx : 0 < 1 - L := by linarith
  have hP : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  have hQ : 0 < (1 - L) ^ (-γ₁) := Real.rpow_pos_of_pos hx _
  have e1 : C ^ (-η - 1) = C ^ (-η) / C := Real.rpow_sub_one hC.ne' _
  have e2 : (1 - L) ^ (-γ₁ - 1) = (1 - L) ^ (-γ₁) / (1 - L) := Real.rpow_sub_one hx.ne' _
  simp only [u1, u2, u11, u22, e1, e2]
  have := hC.ne'
  have := hx.ne'
  have := hL0.ne'
  have hk : η * γ₀ * γ₁ * C ^ (-η) * (1 - L) ^ (-γ₁) ≠ 0 := by positivity
  field_simp
  ring

/-- HM, Problem 1.2, part 1, p. 75: **Swanson's risk aversion (1.51) for separable utility
(1.49d).** At the partials of (1.49d), `λ = η(1 − L)/(γ₁C)` and
`R(C, L) = ηγ₁(1 + s)/(γ₁ + ηs)` with `s = w(1 − L)/C = γ₀(1 − L)^{1−γ₁}C^{η−1}`; `R = η` only
in the limit `s → 0`. -/
theorem sep_swanson {η γ₀ γ₁ C L : ℝ} (hη : 0 < η) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hC : 0 < C)
    (hL1 : L < 1) :
    let u1 := C ^ (-η)
    let u2 := -(γ₀ * (1 - L) ^ (-γ₁))
    let u11 := -η * C ^ (-η - 1)
    let u12 := (0 : ℝ)
    let u22 := -(γ₀ * γ₁ * (1 - L) ^ (-γ₁ - 1))
    let w := -u2 / u1
    let lam := (u1 * u12 - u2 * u11) / (u1 * u22 - u2 * u12)
    let s := w * (1 - L) / C
    lam = η * (1 - L) / (γ₁ * C) ∧
      s = γ₀ * (1 - L) ^ (1 - γ₁) * C ^ (η - 1) ∧
      (-u11 + lam * u12) / u1 * ((C + w * (1 - L)) / (1 + w * lam)) =
        η * γ₁ * (1 + s) / (γ₁ + η * s) := by
  intro u1 u2 u11 u12 u22 w lam s
  have hx : 0 < 1 - L := by linarith
  have hP : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  have hQ : 0 < (1 - L) ^ (-γ₁) := Real.rpow_pos_of_pos hx _
  have e1 : C ^ (-η - 1) = C ^ (-η) / C := Real.rpow_sub_one hC.ne' _
  have e2 : (1 - L) ^ (-γ₁ - 1) = (1 - L) ^ (-γ₁) / (1 - L) := Real.rpow_sub_one hx.ne' _
  have hC' := hC.ne'
  have hx' := hx.ne'
  have hw : w = γ₀ * (1 - L) ^ (-γ₁) / C ^ (-η) := by simp only [w, u2, u1]; ring
  have hlam : lam = η * (1 - L) / (γ₁ * C) := by
    simp only [lam, u1, u2, u11, u12, u22, e1, e2]
    have hk : γ₀ * γ₁ * C ^ (-η) * (1 - L) ^ (-γ₁) ≠ 0 := by positivity
    field_simp
    ring
  have hs : s = γ₀ * (1 - L) ^ (1 - γ₁) * C ^ (η - 1) := by
    simp only [s, hw]
    rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le, Real.rpow_neg hC.le,
      Real.rpow_sub_one hC']
    field_simp
  refine ⟨hlam, hs, ?_⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hws : w = s * C / (1 - L) := by simp only [s]; field_simp
  rw [hlam, hws]
  simp only [u11, u1, u12, e1, mul_zero, add_zero]
  have hk : 0 < γ₁ + η * s := by positivity
  have h1 : 1 + s * C / (1 - L) * (η * (1 - L) / (γ₁ * C)) = (γ₁ + η * s) / γ₁ := by
    field_simp
  have h2 : C + s * C / (1 - L) * (1 - L) = C * (1 + s) := by field_simp
  rw [h1, h2]
  field_simp

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The decentralised economy

HM, §1.5.4, pp. 44–47. Firms rent capital at `r` and effective labour at `w` and produce with a
constant-returns technology; households own capital and supply labour.

* **Firms**: the first-order condition (1.53) `r = F₁(K, AL) = F₁(K/(AL), 1)` (`eq_1_53`),
  uniqueness of the scaled capital–labour ratio (`dc_ratio_unique`, footnote 25), Euler's theorem
  for homogeneous functions `F(K, N) = F₁K + F₂N` (`fn_26`), and the profit identity
  `D = AL(F₂(k̃, 1) − w)` (`dc_profit`).
* **(1.54) corrected**: the factor-market conditions are `w = F₂(K, AL)`, `r = F₁(K, AL)`; the book
  prints `w = F₁`, `r = F₂`. With `F = K^{1/2}N^{1/2}` at `(K, N) = (1, 4)`, `F₁ = 1 ≠ 1/4 = F₂`,
  so the printed `r = F₂` contradicts (1.53) (`eq_1_54_printed_false`).
* **Households**: aggregation over the unit mass (`dc_representative`); the derivative of the
  Lagrangian in `L_t` is `−u₂ + Λ_tw_tA_t`, so (1.57b) must read `u₂ = Λ_tw_tA_t`
  (`eq_1_57b`); the book prints `u₂ = Λ_tw_t`, which contradicts (1.58a) whenever `A_t ≠ 1`
  (`eq_1_57b_printed_false`).
* **(1.57) ⇒ (1.58)** (`eq_1_58`): with the corrected (1.57b) and the factor prices (1.54),
  the household's conditions and budget give the planner's conditions (1.37), (1.38) and the
  resource constraint (1.58c).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, (1.53), p. 44: **the firm's first-order condition.** With constant returns, the
marginal product of capital at `(K, AL)` equals that at `(K/(AL), 1)`: `F₁(K, AL) = F₁(k̃, 1)`,
`k̃ = K/(AL)` (`AL > 0`). -/
theorem eq_1_53 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {A L K d₁ d₂ : ℝ} (hAL : 0 < A * L) (h1 : HasDerivAt (fun k => F k (A * L)) d₁ K)
    (h2 : HasDerivAt (fun k => F k 1) d₂ (K / (A * L))) : d₁ = d₂ := by
  have h1' : HasDerivAt (fun k => F k (A * L * 1)) d₁ K := by simpa using h1
  exact gr_F1_hom0 hF hAL h1' h2

/-- HM, footnote 25, p. 44: since `F₁(·, 1)` is strictly decreasing, the rental rate `r`
determines the scaled capital–labour ratio uniquely. -/
theorem dc_ratio_unique {F1 : ℝ → ℝ} (hF1 : StrictAntiOn F1 (Set.Ioi 0)) {k₁ k₂ r : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : F1 k₁ = r) (h₂ : F1 k₂ = r) : k₁ = k₂ :=
  hF1.injOn hk₁ hk₂ (h₁.trans h₂.symm)

/-- HM, footnote 26, p. 45: **Euler's theorem.** If `F(λx) = λF(x)` for `λ > 0` and `F` is
differentiable at `x = (K, N)`, then `F(K, N) = F₁(K, N)K + F₂(K, N)N` with
`F₁ = F′(1, 0)`, `F₂ = F′(0, 1)`. -/
theorem fn_26 {F : ℝ × ℝ → ℝ} (hF : ∀ l : ℝ, ∀ x : ℝ × ℝ, 0 < l → F (l • x) = l * F x)
    {K N : ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} (hd : HasFDerivAt F F' (K, N)) :
    F (K, N) = F' (1, 0) * K + F' (0, 1) * N := by
  have hpath : HasDerivAt (fun l : ℝ => l • ((K, N) : ℝ × ℝ)) ((1 : ℝ) • ((K, N) : ℝ × ℝ)) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul_const ((K, N) : ℝ × ℝ)
  rw [one_smul] at hpath
  have hd' : HasFDerivAt F F' ((fun l : ℝ => l • ((K, N) : ℝ × ℝ)) 1) := by simpa using hd
  have h1 := hd'.comp_hasDerivAt (1 : ℝ) hpath
  have heq : (fun l : ℝ => l * F (K, N)) =ᶠ[𝓝 1] F ∘ fun l : ℝ => l • ((K, N) : ℝ × ℝ) := by
    filter_upwards [lt_mem_nhds one_pos] with l hl
    simp only [Function.comp_apply, hF l (K, N) hl]
  have h2 : HasDerivAt (F ∘ fun l : ℝ => l • ((K, N) : ℝ × ℝ)) (F (K, N)) 1 := by
    have := (hasDerivAt_id (1 : ℝ)).mul_const (F (K, N))
    simp only [one_mul] at this
    exact this.congr_of_eventuallyEq heq.symm
  have := h2.unique h1
  rw [this]
  have hv : ((K, N) : ℝ × ℝ) = K • ((1 : ℝ), (0 : ℝ)) + N • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- HM, p. 45: **the profit identity.** With constant returns, `k̃ = K/(AL)`, the rental rate
`r = F₁(k̃, 1)` and Euler's theorem `F(k̃, 1) = F₁(k̃, 1)k̃ + F₂(k̃, 1)`, profits are
`D = F(K, AL) − rK − wAL = AL(F₂(k̃, 1) − w)`. -/
theorem dc_profit {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {A L K w F1 F2 : ℝ} (hAL : 0 < A * L)
    (heuler : F (K / (A * L)) 1 = F1 * (K / (A * L)) + F2) :
    F K (A * L) - F1 * K - w * (A * L) = A * L * (F2 - w) := by
  have h := hF (A * L) (K / (A * L)) 1 hAL
  rw [mul_div_cancel₀ K hAL.ne', mul_one] at h
  rw [h, heuler]
  have e : A * L * (K / (A * L)) = K := mul_div_cancel₀ K hAL.ne'
  linear_combination F1 * e

/-- HM, (1.54), p. 45, **corrected**: the factor-market conditions are `w_t = F₂(K_t, A_tL_t)`
and `r_t = F₁(K_t, A_tL_t)`. **The printed version is wrong**: for `F(K, N) = K^{1/2}N^{1/2}` at
`(K, N) = (1, 4)`, `F₁ = 1` and `F₂ = 1/4`, so the printed `r = F₂` contradicts the firm's
condition (1.53) `r = F₁`, and the printed `w = F₁` exceeds the marginal product of labour. -/
theorem eq_1_54_printed_false :
    HasDerivAt (fun k => √k * √4) 1 1 ∧ HasDerivAt (fun n => √1 * √n) (1 / 4) 4 ∧
      (1 : ℝ) ≠ 1 / 4 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, by norm_num⟩
  · have := (Real.hasDerivAt_sqrt (one_ne_zero)).mul_const (√4)
    convert this using 1
    rw [h4, Real.sqrt_one]; norm_num
  · have := (Real.hasDerivAt_sqrt (by norm_num : (4 : ℝ) ≠ 0)).const_mul (√1)
    convert this using 1
    rw [h4, Real.sqrt_one]; norm_num

/-- HM, p. 46: **the representative household.** If every household `h ∈ [0, 1]` chooses the
same `x̄`, the aggregate `∫₀¹ x(h) dh` equals `x̄`. -/
theorem dc_representative (xbar : ℝ) : ∫ _ in (0 : ℝ)..1, xbar = xbar := by
  simp

/-- HM, (1.57b), p. 46, **corrected**: the derivative of the Lagrangian
`u(C_t, 1 − L_t) + Λ_t(w_tA_tL_t + (1 − δ + r_t)K_t − C_t − K_{t+1})` with respect to `L_t` is
`−u₂ + Λ_tw_tA_t`, so the first-order condition is `u₂ = Λ_tw_tA_t`. -/
theorem eq_1_57b {u : ℝ → ℝ → ℝ} {C L u2 Λ w A rest : ℝ}
    (hu : HasDerivAt (fun x => u C x) u2 (1 - L)) :
    HasDerivAt (fun y => u C (1 - y) + Λ * (w * A * y + rest)) (-u2 + Λ * w * A) L := by
  have hl : HasDerivAt (fun y : ℝ => 1 - y) (-1) L := by
    simpa using (hasDerivAt_id L).const_sub 1
  have h1 : HasDerivAt (fun y => u C (1 - y)) (u2 * -1) L := hu.comp L hl
  have h2 : HasDerivAt (fun y => Λ * (w * A * y + rest)) (Λ * (w * A)) L := by
    simpa using (((hasDerivAt_id L).const_mul (w * A)).add_const rest).const_mul Λ
  convert h1.add h2 using 1
  ring

/-- HM, (1.57b), p. 46: **the printed first-order condition is wrong.** With the printed
`u₂ = Λ_tw_t` and `u₁ = Λ_t ≠ 0`, `u₂/u₁ = w_t`, which differs from (1.58a)
`u₂/u₁ = A_tF₂` (with `w_t = F₂ ≠ 0`) whenever `A_t ≠ 1`. -/
theorem eq_1_57b_printed_false {u1 u2 Λ w A : ℝ} (hΛ : Λ ≠ 0) (hw : w ≠ 0) (hA : A ≠ 1)
    (h57a : u1 = Λ) (h57b : u2 = Λ * w) : u2 / u1 ≠ A * w := by
  rw [h57a, h57b, mul_div_cancel_left₀ w hΛ]
  intro h
  exact hA (by
    have := mul_right_cancel₀ hw (show 1 * w = A * w by rw [one_mul]; exact h)
    exact this.symm)

/-- HM, (1.57)–(1.58), pp. 46–47: **the decentralised equilibrium satisfies the planner's
conditions.** With (1.57a) `u₁ = Λ_t`, the corrected (1.57b) `u₂ = Λ_tw_tA_t`, (1.57c)
`Λ_t = βΛ_{t+1}(1 − δ + r_{t+1})`, factor prices `w_t = F₂`, `r_{t+1} = F₁′`, the budget (1.55)
at equality and Euler's theorem `F = F₁K + F₂AL`: (1.58a) `u₂/u₁ = A_tF₂`, (1.58b)
`u₁/u₁′ = β(1 − δ + F₁′)` and (1.58c) `K_{t+1} = F + (1 − δ)K_t − C_t`. -/
theorem eq_1_58 {u1 u2 u1' Λ Λ' w r r' A L K K' C β δ F F1 F2 F1' : ℝ} (hu1 : 0 < u1)
    (hu1' : 0 < u1') (h57a : u1 = Λ) (h57b : u2 = Λ * w * A) (h57a' : u1' = Λ')
    (h57c : Λ = β * Λ' * (1 - δ + r')) (hw : w = F2) (hr : r = F1) (hr' : r' = F1')
    (h55 : K' - K = w * A * L + (r - δ) * K - C) (heuler : F = F1 * K + F2 * (A * L)) :
    u2 / u1 = A * F2 ∧ u1 / u1' = β * (1 - δ + F1') ∧ K' = F + (1 - δ) * K - C := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h57b, ← h57a, hw, div_eq_iff hu1.ne']; ring
  · rw [div_eq_iff hu1'.ne', h57a, h57c, h57a', hr']; ring
  · rw [heuler]; rw [hw, hr] at h55; linarith

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The benchmark business cycle model and Euler equation residuals

HM, §1.6–1.7, pp. 47–67: Example 1.6.1 with `Y = ZK^α(AL)^{1−α}`, `A_{t+1} = aA_t`, utility
`C^{1−η}(1 − L)^{θ(1−η)}/(1 − η)`.

* **Firm** (p. 49): `∂Y/∂K = αY/K` and `∂Y/∂(AL) = (1 − α)Y/(AL)`, so
  `w = (1 − α)(Y/A)/L`, `r = αY/K` (`ex_1_6_1_firm`).
* **The scaled system (1.64)** from (1.63) (`eq_1_64a`, `eq_1_64b`, `eq_1_64cde`, `eq_1_64fg`,
  `eq_1_64h`).
* **The stationary solution (1.65a)–(1.65d)** (`eq_1_65`) and its uniqueness (`eq_1_65_unique`).
  The text says "solve the third equation (1.65b) for `L`"; the equation for `L` is (1.65c).
* **Labour market** (pp. 61–62): `w = θλ^{−1/η}(1 − L)^{θ(1−η)/η − 1}` (`bm_labour_supply`), upward
  sloping iff `η > θ/(1 + θ)` (`bm_labour_supply_slope`); labour demand
  `w = (1 − α)Zk^αL^{−α}` from (1.64c)–(1.64d) (the text cites (1.64h)) is downward sloping
  (`bm_labour_demand`).
* **(1.66)** (p. 52): with `ln Z_{t+1} − ln Z_t = a + ε_t`, the policy `K_{t+1} = αβZ_tK_t^α`
  gives `ln K_{t+1} − ln K_t = a + α(ln K_t − ln K_{t−1}) + ε_{t−1}` (`eq_1_66`); the book prints
  `ε_t`, which is the same process only if `ε_t = ε_{t−1}` (`eq_1_66_printed`).
* **Euler equation residuals (1.67)** (p. 67): with `u′` positive and strictly decreasing,
  `R(K) = 0` iff `R̃(K) = 0` (`eq_1_67`); for CRRA `u′(C) = C^{−η}`,
  `1 + R̃ = (1 − R)^{−1/η}` (`eq_1_67_crra`).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, Example 1.6.1, p. 49: **the firm's first-order conditions.** For
`Y = ZK^α(AL)^{1−α}` (`K, AL > 0`), `∂Y/∂K = αY/K` and `∂Y/∂(AL) = (1 − α)Y/(AL)`, so the
real wage per efficiency unit is `w = (1 − α)(Y/A)/L` and the rental rate `r = αY/K`. -/
theorem ex_1_6_1_firm {α Z K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    HasDerivAt (fun k => Z * k ^ α * N ^ (1 - α)) (α * (Z * K ^ α * N ^ (1 - α)) / K) K ∧
      HasDerivAt (fun n => Z * K ^ α * n ^ (1 - α))
        ((1 - α) * (Z * K ^ α * N ^ (1 - α)) / N) N := by
  constructor
  · have := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul Z).mul_const
      (N ^ (1 - α))
    convert this using 1
    rw [Real.rpow_sub_one hK.ne']; ring
  · have := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hN.ne')).const_mul (Z * K ^ α)
    convert this using 1
    rw [Real.rpow_sub_one hN.ne']; ring

/-- HM, (1.64a), p. 49: in stationary variables `c = C/A`, `λ = A^ηΛ` (`A > 0`), (1.63a)
`C^{−η}(1 − L)^{θ(1−η)} = Λ` is equivalent to `c^{−η}(1 − L)^{θ(1−η)} = λ`. -/
theorem eq_1_64a {η θ A C L Λ : ℝ} (hA : 0 < A) (hC : 0 < C) :
    C ^ (-η) * (1 - L) ^ (θ * (1 - η)) = Λ ↔
      (C / A) ^ (-η) * (1 - L) ^ (θ * (1 - η)) = A ^ η * Λ := by
  rw [Real.div_rpow hC.le hA.le, Real.rpow_neg hA.le]
  have h1 : A ^ η ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  constructor <;> intro h
  · rw [← h]; field_simp
  · field_simp at h; linarith

/-- HM, (1.64b), p. 50: (1.63a) and (1.63b) `θC^{1−η}(1 − L)^{θ(1−η)−1} = Λ_tw_tA_t` give
`θc = w(1 − L)` with `c = C/A` (`C, A > 0`, `L < 1`). -/
theorem eq_1_64b {η θ A C L Λ w : ℝ} (hA : 0 < A) (hC : 0 < C) (hL : L < 1)
    (h63a : C ^ (-η) * (1 - L) ^ (θ * (1 - η)) = Λ)
    (h63b : θ * C ^ (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) = Λ * w * A) :
    θ * (C / A) = w * (1 - L) := by
  have hx : 0 < 1 - L := by linarith
  rw [← h63a, Real.rpow_sub_one hx.ne', show (1 : ℝ) - η = 1 + -η by ring,
    Real.rpow_add hC, Real.rpow_one] at h63b
  have hP : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  have hQ : 0 < (1 - L) ^ (θ * (1 + -η)) := Real.rpow_pos_of_pos hx _
  have h2 : θ * C = w * A * (1 - L) := by
    field_simp at h63b; linarith
  field_simp
  linarith

/-- HM, (1.64c)–(1.64e), p. 50: with `y = Y/A`, `k = K/A`, `Y = ZK^α(AL)^{1−α}` becomes
`y = Zk^αL^{1−α}`, the wage `w = (1 − α)(Y/A)/L = (1 − α)y/L` and `r = αY/K = αy/k`. -/
theorem eq_1_64cde {α Z A K L : ℝ} (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) :
    Z * K ^ α * (A * L) ^ (1 - α) / A = Z * (K / A) ^ α * L ^ (1 - α) ∧
      α * (Z * K ^ α * (A * L) ^ (1 - α)) / K =
        α * (Z * K ^ α * (A * L) ^ (1 - α) / A) / (K / A) := by
  refine ⟨?_, by field_simp⟩
  rw [Real.mul_rpow hA.le hL.le, Real.div_rpow hK.le hA.le]
  have h1 : A ^ α ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have h2 : A ^ (1 - α) = A / A ^ α := by
    rw [Real.rpow_sub hA, Real.rpow_one]
  rw [h2]
  field_simp

/-- HM, (1.64f)–(1.64g), p. 50: the budget at equality `I + C = wAL + rK + D` with profits
`D = Y − rK − wAL` (1.62) gives `Y = C + I`, and `K_{t+1} − (1 − δ)K_t = I_t` with
`A_{t+1} = aA_t` gives `ak_{t+1} − (1 − δ)k_t = i_t` (`a, A_t > 0`). -/
theorem eq_1_64fg {Y C I w A L r K D a δ At Kt Kt1 It : ℝ} (ha : 0 < a) (hAt : 0 < At)
    (hbud : I + C = w * A * L + r * K + D) (hD : D = Y - r * K - w * A * L)
    (hK : Kt1 - (1 - δ) * Kt = It) :
    Y = C + I ∧ a * (Kt1 / (a * At)) - (1 - δ) * (Kt / At) = It / At := by
  have ha' := ha.ne'
  refine ⟨by rw [hD] at hbud; linarith, ?_⟩
  rw [← hK]
  field_simp

/-- HM, (1.64h), p. 50: in stationary variables `λ_t = A_t^ηΛ_t`, `A_{t+1} = aA_t`, the Euler
equation (1.63c) `Λ_t = βE_tΛ_{t+1}(1 − δ + r_{t+1})` (a finite expectation `∑_j p_j`) becomes
`λ_t = βa^{−η}E_tλ_{t+1}(1 − δ + r_{t+1})`. -/
theorem eq_1_64h {ι : Type*} [Fintype ι] {η β δ a At Λt : ℝ} {p Λ1 r1 : ι → ℝ} (ha : 0 < a)
    (hAt : 0 < At) (h63c : Λt = β * ∑ j, p j * (Λ1 j * (1 - δ + r1 j))) :
    At ^ η * Λt = β * a ^ (-η) * ∑ j, p j * ((a * At) ^ η * Λ1 j * (1 - δ + r1 j)) := by
  rw [h63c, Real.mul_rpow ha.le hAt.le, Real.rpow_neg ha.le]
  have h1 : a ^ η ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have e : ∑ j, p j * (a ^ η * At ^ η * Λ1 j * (1 - δ + r1 j)) =
      a ^ η * At ^ η * ∑ j, p j * (Λ1 j * (1 - δ + r1 j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  field_simp

/-- HM, (1.65a)–(1.65d), pp. 50–51: **the stationary solution.** In a deterministic steady state
of (1.64) (`Z = 1`, `k, L, c > 0`, `L < 1`, `α ∈ (0, 1)`, `θ > 0`):
(1.65a) `y/k = (a^η − β(1 − δ))/(αβ)`, (1.65b) `c/k = y/k − (a − 1 + δ)`,
(1.65c) `L/(1 − L) = ((1 − α)/θ)(y/k)/(c/k)`, (1.65d) `k/L = (y/k)^{1/(α−1)}`. -/
theorem eq_1_65 {α β δ η θ a y k c i L w r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ha : 0 < a) (hθ : 0 < θ) (hk : 0 < k) (hL0 : 0 < L) (hL1 : L < 1) (hc : 0 < c)
    (h64b : θ * c = w * (1 - L)) (h64c : y = k ^ α * L ^ (1 - α)) (h64d : w = (1 - α) * y / L)
    (h64e : r = α * y / k) (h64f : y = c + i) (h64g : a * k = (1 - δ) * k + i)
    (h64h : 1 = β * a ^ (-η) * (1 - δ + r)) :
    y / k = (a ^ η - β * (1 - δ)) / (α * β) ∧ c / k = y / k - (a - 1 + δ) ∧
      L / (1 - L) = (1 - α) / θ * ((y / k) / (c / k)) ∧ k / L = (y / k) ^ (1 / (α - 1)) := by
  have hx : 0 < 1 - L := by linarith
  have haη : a ^ (-η) * a ^ η = 1 := by rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  have hkL : 0 < k / L := div_pos hk hL0
  have hyk : y / k = (k / L) ^ (α - 1) := by
    rw [h64c, Real.div_rpow hk.le hL0.le, Real.rpow_sub_one hk.ne', Real.rpow_sub_one hL0.ne',
      Real.rpow_sub hL0, Real.rpow_one]
    have : L ^ α ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
    have : k ^ α ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h64e] at h64h
    have h1 : a ^ η = β * (1 - δ + α * y / k) := by
      have := congrArg (· * a ^ η) h64h
      rw [one_mul, show β * a ^ (-η) * (1 - δ + α * y / k) * a ^ η =
        β * (1 - δ + α * y / k) * (a ^ (-η) * a ^ η) by ring, haη, mul_one] at this
      exact this
    rw [h1]; field_simp; ring
  · have : i = (a - 1 + δ) * k := by linarith
    rw [h64f, this]; field_simp; ring
  · rw [h64d] at h64b
    field_simp
    field_simp at h64b
    linarith
  · rw [hyk, ← Real.rpow_mul hkL.le, mul_one_div_cancel (by linarith : α - 1 ≠ 0),
      Real.rpow_one]

/-- HM, p. 51: **the stationary hours are unique**: `L ↦ L/(1 − L)` is injective on `(0, 1)`,
so (1.65c) determines `L` (the book says "(1.65b)"); explicitly `L = x/(1 + x)`. -/
theorem eq_1_65_unique {L L' x : ℝ} (hL1 : L < 1) (hL'1 : L' < 1) (h : L / (1 - L) = x)
    (h' : L' / (1 - L') = x) : L = L' ∧ L = x / (1 + x) := by
  have hx : 0 < 1 - L := by linarith
  have hx' : 0 < 1 - L' := by linarith
  have e1 : L = x * (1 - L) := by rw [← h]; field_simp
  have e2 : L' = x * (1 - L') := by rw [← h']; field_simp
  have h1x : 1 + x ≠ 0 := by
    intro h0
    have : x = -1 := by linarith
    rw [this] at e1; linarith
  refine ⟨?_, ?_⟩
  · have : L * (1 + x) = L' * (1 + x) := by linarith
    exact mul_right_cancel₀ h1x this
  · rw [eq_div_iff h1x]; linarith

/-- HM, p. 61: **the labour supply schedule.** From (1.64a) `c^{−η}(1 − L)^{θ(1−η)} = λ` and
(1.64b) `θc = w(1 − L)` (`c, λ > 0`, `L < 1`, `η > 0`):
`w = θλ^{−1/η}(1 − L)^{θ(1−η)/η − 1}`. -/
theorem bm_labour_supply {η θ c L lam w : ℝ} (hη : 0 < η) (hc : 0 < c) (hL : L < 1)
    (h64a : c ^ (-η) * (1 - L) ^ (θ * (1 - η)) = lam) (h64b : θ * c = w * (1 - L)) :
    w = θ * lam ^ (-1 / η) * (1 - L) ^ (θ * (1 - η) / η - 1) := by
  have hx : 0 < 1 - L := by linarith
  have hc' : c = lam ^ (-1 / η) * (1 - L) ^ (θ * (1 - η) / η) := by
    rw [← h64a, Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hc.le, ← Real.rpow_mul hx.le, show -η * (-1 / η) = 1 by field_simp,
      Real.rpow_one, mul_assoc, ← Real.rpow_add hx,
      show θ * (1 - η) * (-1 / η) + θ * (1 - η) / η = 0 by ring, Real.rpow_zero, mul_one]
  rw [Real.rpow_sub_one hx.ne']
  have : w = θ * c / (1 - L) := by field_simp; linarith
  rw [this, hc']
  ring

/-- HM, p. 61 and footnote 38: **the labour supply schedule slopes upward iff
`η > θ/(1 + θ)`.** For `θ, η > 0` the exponent `θ(1 − η)/η − 1` is negative iff
`η > θ/(1 + θ)`, and then, for `λ > 0`, `L ↦ θλ^{−1/η}(1 − L)^{θ(1−η)/η − 1}` is strictly
increasing on `L < 1`. -/
theorem bm_labour_supply_slope {η θ lam : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hlam : 0 < lam) :
    (θ * (1 - η) / η - 1 < 0 ↔ θ / (1 + θ) < η) ∧
      (θ / (1 + θ) < η → StrictMonoOn
        (fun L => θ * lam ^ (-1 / η) * (1 - L) ^ (θ * (1 - η) / η - 1)) (Set.Iio 1)) := by
  have hiff : θ * (1 - η) / η - 1 < 0 ↔ θ / (1 + θ) < η := by
    rw [sub_neg, div_lt_one hη, div_lt_iff₀ (by linarith)]
    constructor <;> intro h <;> nlinarith
  refine ⟨hiff, fun h L₁ hL₁ L₂ hL₂ hL => ?_⟩
  have he := hiff.2 h
  have hx₂ : 0 < 1 - L₂ := by simp only [Set.mem_Iio] at hL₂; linarith
  have hc : 0 < θ * lam ^ (-1 / η) := mul_pos hθ (Real.rpow_pos_of_pos hlam _)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx₂ (by linarith) he) hc

/-- HM, p. 61: **labour demand.** From (1.64c)–(1.64d) (the text cites (1.64h)),
`w = (1 − α)y/L = (1 − α)Zk^αL^{−α}`, which is strictly decreasing in `L > 0` for
`0 < α < 1`, `Z, k > 0`. -/
theorem bm_labour_demand {α Z k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hk : 0 < k) :
    (∀ L, 0 < L → (1 - α) * (Z * k ^ α * L ^ (1 - α)) / L = (1 - α) * Z * k ^ α * L ^ (-α)) ∧
      StrictAntiOn (fun L => (1 - α) * Z * k ^ α * L ^ (-α)) (Set.Ioi 0) := by
  refine ⟨fun L hL => ?_, fun L₁ hL₁ L₂ _ hL => ?_⟩
  · rw [Real.rpow_neg hL.le, Real.rpow_sub hL, Real.rpow_one]
    have : L ^ α ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
    field_simp
  · have hc : 0 < (1 - α) * Z * k ^ α := by
      have := Real.rpow_pos_of_pos hk α
      have : 0 < 1 - α := by linarith
      positivity
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hL₁ hL (by linarith)) hc

/-- HM, (1.66), p. 52: with `K_{t+1} = αβZ_tK_t^α` and `K_t = αβZ_{t−1}K_{t−1}^α` (all positive)
and `ln Z_t − ln Z_{t−1} = a + ε_{t−1}` (the book's `ln Z_{t+1} − ln Z_t = a + ε_t` one period
earlier), `ln K_{t+1} − ln K_t = a + α(ln K_t − ln K_{t−1}) + ε_{t−1}`. The book prints `ε_t`; the
two agree only if `ε_t = ε_{t−1}`. -/
theorem eq_1_66 {α β a Zt Zt' Kt Kt' εt εt' : ℝ} (hq : 0 < α * β) (hZt : 0 < Zt)
    (hZt' : 0 < Zt') (hKt' : 0 < Kt') (hKt : Kt = α * β * Zt' * Kt' ^ α)
    (hZ : Real.log Zt - Real.log Zt' = a + εt') :
    Real.log (α * β * Zt * Kt ^ α) - Real.log Kt =
        a + α * (Real.log Kt - Real.log Kt') + εt' ∧
      (Real.log (α * β * Zt * Kt ^ α) - Real.log Kt =
        a + α * (Real.log Kt - Real.log Kt') + εt ↔ εt' = εt) := by
  have hKtpos : 0 < Kt := by
    rw [hKt]; exact mul_pos (mul_pos hq hZt') (Real.rpow_pos_of_pos hKt' _)
  have e1 : Real.log (α * β * Zt * Kt ^ α) = Real.log (α * β) + Real.log Zt + α * Real.log Kt := by
    rw [Real.log_mul (mul_pos hq hZt).ne' (Real.rpow_pos_of_pos hKtpos _).ne',
      Real.log_mul hq.ne' hZt.ne', Real.log_rpow hKtpos]
  have e2 : Real.log Kt = Real.log (α * β) + Real.log Zt' + α * Real.log Kt' := by
    rw [hKt, Real.log_mul (mul_pos hq hZt').ne' (Real.rpow_pos_of_pos hKt' _).ne',
      Real.log_mul hq.ne' hZt'.ne', Real.log_rpow hKt']
  have h1 : Real.log (α * β * Zt * Kt ^ α) - Real.log Kt =
      a + α * (Real.log Kt - Real.log Kt') + εt' := by
    linear_combination e1 - e2 + hZ
  exact ⟨h1, by constructor <;> intro h <;> linarith⟩

/-- HM, (1.67), p. 67: **Euler equation residuals.** Let `u′` be positive and strictly
decreasing on `(0, ∞)`, `C = f(K) − ĥ(K) > 0` and let `C̃ > 0` solve (1.67c)
`u′(C̃) = βu′(C′)f′(ĥ(K))` (`= B`). Then the Judd–Guu residual `R = 1 − B/u′(C)` vanishes iff the
Christiano–Fisher residual `R̃ = C̃/C − 1` vanishes; in particular both vanish at the exact
policy, where (1.13) holds. -/
theorem eq_1_67 {u' : ℝ → ℝ} {C Ct B : ℝ} (hu' : StrictAntiOn u' (Set.Ioi 0))
    (hpos : 0 < u' C) (hC : 0 < C) (hCt : 0 < Ct) (h67c : u' Ct = B) :
    1 - B / u' C = 0 ↔ Ct / C - 1 = 0 := by
  rw [sub_eq_zero, sub_eq_zero, eq_comm, div_eq_one_iff_eq hpos.ne', div_eq_one_iff_eq hC.ne',
    ← h67c]
  exact ⟨fun h => hu'.injOn hCt hC h, fun h => by rw [h]⟩

/-- HM, (1.67), p. 67: for CRRA marginal utility `u′(C) = C^{−η}` (`η > 0`), the two residuals
are linked by `1 + R̃ = C̃/C = (1 − R)^{−1/η}`, where `1 − R = B/u′(C)` and `u′(C̃) = B`. -/
theorem eq_1_67_crra {η C Ct B : ℝ} (hη : 0 < η) (hC : 0 < C) (hCt : 0 < Ct)
    (h67c : Ct ^ (-η) = B) : Ct / C = (B / C ^ (-η)) ^ (-1 / η) := by
  rw [← h67c, ← Real.div_rpow hCt.le hC.le, ← Real.rpow_mul (div_pos hCt hC).le,
    show -η * (-1 / η) = 1 by field_simp, Real.rpow_one]

end HM.BasicModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# End-of-chapter Problems

HM, Chapter 1, Problems 1.1–1.7, pp. 75–77. All seven have analytic content.

* **Problem 1.1**: the finite-horizon Ramsey problem (1.3) meets the assumptions of
  Theorem 1.2.1: its constraint functions are concave (`problem_1_1_concave`) and, if `K_t > 0`
  and `f > 0` on `(0, ∞)`, a Slater point exists (`problem_1_1_slater`).
* **Problem 1.2**: Swanson's risk aversion for (1.49d) and the consumption-only coefficient for
  (1.49c) (`problem_1_2_1`, `problem_1_2_2`, from `sep_swanson`, `ghh_swanson`).
* **Problem 1.3** (Hercowitz–Sampson): the Euler equation from the first-order conditions
  (`problem_1_3_1`); investment and consumption from `K′ = k₀K^{k₁}` (`problem_1_3_2`); the
  constant-savings guess satisfies the Euler equation iff `s = αβδ/(1 − β(1 − δ))`, i.e.
  `k₀ = (αβδ/(1 − β(1 − δ)))^δ` (`problem_1_3_4`); see also `hs_bellman`, `hs_policy`.
* **Problem 1.4** (two vintages): `K₁′ = sY` solves the problem iff
  `s^η = βa + β²(1 − a)δ^{1−η}` (`problem_1_4`, from `br_bellman`). The problem prints
  `1 − s = [βa + β²(1 − a)δ^{1−η}]^{1/η}`, which is false (`problem_1_4_printed_false`).
* **Problem 1.5**: stochastic dynamic programming gives (1.27) (`problem_1_5`, from
  `sto_envelope` and `sto_euler_from_dp`).
* **Problem 1.6** (benchmark with `η = 1`, `δ = 1`): `k_{t+1} = (αβ/a)Z_tk_t^αL_t^{1−α}` and
  constant hours `L = (1 − α)/(1 − α + θ(1 − αβ))` (`problem_1_6`).
* **Problem 1.7** (adjustment costs with flexible hours): the coefficients of the log-linear
  guesses (`problem_1_7`).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, Problem 1.1, p. 75: **the constraint functions of (1.3) are concave.** For decision
vectors `x = (C, K)` (sequences), the resource constraint
`h_s(x) = f(K_s) − C_s − K_{s+1}` is concave on `{x | K ≥ 0}` when `f` is concave on `[0, ∞)`;
the nonnegativity constraints `C_s ≥ 0`, `K_{s+1} ≥ 0` are linear. -/
theorem problem_1_1_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) (s : ℕ) :
    ConcaveOn ℝ {x : (ℕ → ℝ) × (ℕ → ℝ) | ∀ n, 0 ≤ x.2 n}
      (fun x => f (x.2 s) - x.1 s - x.2 (s + 1)) := by
  refine ⟨fun x hx y hy a b ha hb hab n => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx n)) (mul_nonneg hb (hy n))
  · have h := hf.2 (Set.mem_Ici.2 (hx s)) (Set.mem_Ici.2 (hy s)) ha hb hab
    simp only [smul_eq_mul] at h
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    nlinarith

/-- HM, Problem 1.1, p. 75: **the Slater condition holds for (1.3).** If `K_t = k₀ > 0` and
`f > 0` on `(0, ∞)`, the plan `K_{s+1} = f(K_s)/3`, `C_s = f(K_s)/3` satisfies every constraint
strictly: `C_s > 0`, `K_{s+1} > 0` and `C_s + K_{s+1} < f(K_s)`. -/
theorem problem_1_1_slater {f : ℝ → ℝ} {k0 : ℝ} (hk0 : 0 < k0) (hf : ∀ k, 0 < k → 0 < f k) :
    ∃ C K : ℕ → ℝ, K 0 = k0 ∧ ∀ s, 0 < C s ∧ 0 < K (s + 1) ∧ K (s + 1) + C s < f (K s) := by
  let K : ℕ → ℝ := fun n => Nat.rec k0 (fun _ x => f x / 3) n
  have hK : ∀ n, K (n + 1) = f (K n) / 3 := fun n => rfl
  have hpos : ∀ n, 0 < K n := fun n => by
    induction n with
    | zero => exact hk0
    | succ n ih => rw [hK]; exact div_pos (hf _ ih) (by norm_num)
  refine ⟨fun s => f (K s) / 3, K, rfl, fun s => ⟨div_pos (hf _ (hpos s)) (by norm_num),
    hpos (s + 1), ?_⟩⟩
  rw [hK]
  linarith [hf _ (hpos s)]

/-- HM, Problem 1.2, part 1, p. 75: Swanson's coefficient of relative risk aversion (1.51) for
the separable utility (1.49d) is `R(C, L) = ηγ₁(1 + s)/(γ₁ + ηs)`,
`s = γ₀(1 − L)^{1−γ₁}C^{η−1}` (from `sep_swanson`). -/
theorem problem_1_2_1 {η γ₀ γ₁ C L : ℝ} (hη : 0 < η) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hC : 0 < C)
    (hL1 : L < 1) :
    let u1 := C ^ (-η)
    let u2 := -(γ₀ * (1 - L) ^ (-γ₁))
    let u11 := -η * C ^ (-η - 1)
    let u22 := -(γ₀ * γ₁ * (1 - L) ^ (-γ₁ - 1))
    let w := -u2 / u1
    let lam := (u1 * 0 - u2 * u11) / (u1 * u22 - u2 * 0)
    let s := γ₀ * (1 - L) ^ (1 - γ₁) * C ^ (η - 1)
    (-u11 + lam * 0) / u1 * ((C + w * (1 - L)) / (1 + w * lam)) =
      η * γ₁ * (1 + s) / (γ₁ + η * s) := by
  intro u1 u2 u11 u22 w lam s
  have h := sep_swanson hη hγ₀ hγ₁ hC hL1
  simp only at h
  obtain ⟨-, hs, hR⟩ := h
  simp only [u1, u2, u11, u22, w, lam, s]
  rw [← hs]
  exact hR

/-- HM, Problem 1.2, part 2, p. 75: Swanson's consumption-only coefficient of relative risk
aversion for the GHH utility (1.49c) is `ηC/(C − ν₀L^{1+ν₁}/(1 + ν₁))`, since `λ = 0`
(from `ghh_swanson`). -/
theorem problem_1_2_2 {η ν₀ ν₁ L C : ℝ} (hX : 0 < C - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)) :
    let X := C - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)
    let u1 := X ^ (-η)
    let u2 := -(ν₀ * L ^ ν₁ * X ^ (-η))
    let u11 := -η * X ^ (-η - 1)
    let u12 := η * ν₀ * L ^ ν₁ * X ^ (-η - 1)
    let u22 := -(ν₀ * ν₁ * L ^ (ν₁ - 1) * X ^ (-η)) - η * ν₀ ^ 2 * L ^ (2 * ν₁) * X ^ (-η - 1)
    let lam := (u1 * u12 - u2 * u11) / (u1 * u22 - u2 * u12)
    (-u11 + lam * u12) / u1 * (C / (1 + (-u2 / u1) * lam)) = η * C / X := by
  intro X u1 u2 u11 u12 u22 lam
  exact (ghh_swanson (η := η) (ν₀ := ν₀) (ν₁ := ν₁) (L := L) (C := C) hX).2

/-- HM, Problem 1.3, part 1, p. 75: **the Euler equation of the Hercowitz–Sampson model.** If the
first-order conditions for `C_t` and `K_{t+1}` hold,
`1/C_t = Λ_tδK_{t+1}/I_t` (at `t` and `t + 1`) and
`Λ_t = βΛ_{t+1}K_{t+2}((1 − δ)/K_{t+1} + αδK_{t+1}^{α−1}/I_{t+1})` (the partial derivatives of
`K^{1−δ}(K^α − C)^δ`, `hs_partials`), then
`I_t/C_t = β((1 − δ)I_{t+1} + αδK_{t+1}^α)/C_{t+1}`. -/
theorem problem_1_3_1 {α β δ Ct Ct1 It It1 Kt1 Kt2 Λt Λt1 : ℝ} (hδ : 0 < δ) (hCt : 0 < Ct)
    (hCt1 : 0 < Ct1) (hIt : 0 < It) (hIt1 : 0 < It1) (hK1 : 0 < Kt1) (hK2 : 0 < Kt2)
    (hfoc : 1 / Ct = Λt * δ * Kt1 / It) (hfoc' : 1 / Ct1 = Λt1 * δ * Kt2 / It1)
    (heul : Λt = β * Λt1 * Kt2 * ((1 - δ) / Kt1 + α * δ * Kt1 ^ (α - 1) / It1)) :
    It / Ct = β * ((1 - δ) * It1 + α * δ * Kt1 ^ α) / Ct1 := by
  have hΛ : Λt = It / (δ * Ct * Kt1) := by field_simp at hfoc ⊢; linarith
  have hΛ' : Λt1 = It1 / (δ * Ct1 * Kt2) := by field_simp at hfoc' ⊢; linarith
  rw [hΛ, hΛ', Real.rpow_sub_one hK1.ne'] at heul
  field_simp at heul ⊢
  linear_combination heul

/-- HM, Problem 1.3, part 2, p. 75: if `K_{t+1} = K_t^{1−δ}I_t^δ = k₀K_t^{k₁}` with
`k₁ = 1 − δ + αδ`, then investment is `I_t = k₀^{1/δ}K_t^α` and consumption
`C_t = (1 − k₀^{1/δ})K_t^α`. -/
theorem problem_1_3_2 {α δ k0 K I : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hI : 0 < I) (hk0 : 0 < k0)
    (hpol : K ^ (1 - δ) * I ^ δ = k0 * K ^ (1 - δ + α * δ)) :
    I = k0 ^ (1 / δ) * K ^ α ∧ K ^ α - I = (1 - k0 ^ (1 / δ)) * K ^ α := by
  have hKd : 0 < K ^ (1 - δ) := Real.rpow_pos_of_pos hK _
  have h1 : I ^ δ = k0 * K ^ (α * δ) := by
    apply mul_left_cancel₀ hKd.ne'
    rw [hpol, Real.rpow_add hK]; ring
  have h2 : I = (I ^ δ) ^ (1 / δ) := by
    rw [← Real.rpow_mul hI.le, mul_one_div_cancel hδ.ne', Real.rpow_one]
  have hI' : I = k0 ^ (1 / δ) * K ^ α := by
    rw [h2, h1, Real.mul_rpow hk0.le (Real.rpow_nonneg hK.le _), ← Real.rpow_mul hK.le,
      mul_assoc, mul_one_div_cancel hδ.ne', mul_one]
  exact ⟨hI', by rw [hI']; ring⟩

/-- HM, Problem 1.3, parts 3–4, p. 76: with the constant-savings guess `I = sY`, `C = (1 − s)Y`
(`c₀ = 1 − s`, `c₁ = α`), the Euler equation of `problem_1_3_1`,
`s/(1 − s) = β((1 − δ)s + αδ)/(1 − s)`, holds iff `s = αβδ/(1 − β(1 − δ))`; then
`k₀ = s^δ = (αβδ/(1 − β(1 − δ)))^δ` and `k₁ = 1 − δ + αδ` (`hs_policy`). -/
theorem problem_1_3_4 {α β δ s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ)
    (hs1 : s < 1) :
    s / (1 - s) = β * ((1 - δ) * s + α * δ) / (1 - s) ↔ s = α * β * δ / (1 - β * (1 - δ)) := by
  have h1s : (1 : ℝ) - s ≠ 0 := by linarith
  have hE : (1 : ℝ) - β * (1 - δ) ≠ 0 := by nlinarith
  rw [div_left_inj' h1s, eq_div_iff hE]
  constructor <;> intro h <;> linarith

/-- HM, Problem 1.4, p. 76: **the vintage model is solved by `K₁′ = sY`** with
`s^η = βa + β²(1 − a)δ^{1−η}`: `V(K₁, K₂) = (PK₁^{1−η} + QK₂^{1−η})/(1 − η)` with
`Q = (1 − s)^{−η}(1 − a)`, `P = (1 − s)^{−η}a + βQδ^{1−η}` solves the Bellman equation with
the maximum at `K₁′ = sY` (`br_bellman` with `a₁ = a`, `a₂ = 1 − a`, no labour term). -/
theorem problem_1_4 {η β δ a s K₁ K₂ : ℝ} (hη0 : 0 < η) (hη1 : η ≠ 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hs0 : 0 < s) (hs1 : s < 1)
    (hsη : s ^ η = β * a + β ^ 2 * (1 - a) * δ ^ (1 - η)) (hK₁ : 0 < K₁)
    (hX : 0 < a * K₁ ^ (1 - η) + (1 - a) * K₂ ^ (1 - η) + 0) :
    let Y := (a * K₁ ^ (1 - η) + (1 - a) * K₂ ^ (1 - η) + 0) ^ (1 / (1 - η))
    let Q := (1 - s) ^ (-η) * (1 - a)
    let P := (1 - s) ^ (-η) * a + β * Q * δ ^ (1 - η)
    let R := (1 - s) ^ (-η) * 0 / (1 - β)
    let V := fun k₁ k₂ : ℝ => (P * k₁ ^ (1 - η) + Q * k₂ ^ (1 - η) + R) / (1 - η)
    (∀ k ∈ Set.Ioo 0 Y, (Y - k) ^ (1 - η) / (1 - η) + β * V k (δ * K₁) ≤ V K₁ K₂) ∧
      (Y - s * Y) ^ (1 - η) / (1 - η) + β * V (s * Y) (δ * K₁) = V K₁ K₂ :=
  br_bellman hη0 hη1 hβ0 hβ1 hδ hs0 hs1 hsη hK₁ hX

/-- HM, Problem 1.4, p. 76: **the printed savings rate is wrong.** The problem prints
`1 − s = [βa + β²(1 − a)δ^{1−η}]^{1/η}`. At `η = 2`, `β = 1/6`, `a = δ = 1/2` the right-hand
side is `1/3`, so the printed formula gives `s = 2/3`, but `(2/3)^2 ≠ 1/9 = βa + β²(1 − a)δ^{−1}`,
while the correct `s = 1/3` satisfies `s^η = βa + β²(1 − a)δ^{1−η}`. -/
theorem problem_1_4_printed_false :
    (1 / 6 : ℝ) * (1 / 2) + (1 / 6) ^ 2 * (1 - 1 / 2) * (1 / 2) ^ (1 - (2 : ℝ)) = 1 / 9 ∧
      ((1 / 9 : ℝ)) ^ (1 / (2 : ℝ)) = 1 / 3 ∧ (1 / 3 : ℝ) ^ (2 : ℝ) = 1 / 9 ∧
      (1 - 1 / 3 : ℝ) ^ (2 : ℝ) ≠ 1 / 9 := by
  have h2 : (1 / 2 : ℝ) ^ (1 - (2 : ℝ)) = 2 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have h3 : ((1 / 9 : ℝ)) ^ (1 / (2 : ℝ)) = 1 / 3 := by
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨by rw [h2]; norm_num, h3, by rw [Real.rpow_two]; norm_num, ?_⟩
  rw [Real.rpow_two]; norm_num

/-- HM, Problem 1.5, p. 76: **the stochastic Euler equation (1.27) from dynamic programming.**
With the envelope condition `v_j′(K′) = u′(C_{t+1,j})(z_jf′(K′) + 1 − δ)` in every state
(`sto_envelope`) and the first-order condition `u′(C_t) = β∑_j P_{ij}v_j′(K′)` of the Bellman
equation, `1 = β∑_j P_{ij} u′(C_{t+1,j})/u′(C_t) (1 − δ + z_jf′(K′))` (`sto_euler_from_dp`). -/
theorem problem_1_5 {ι : Type*} [Fintype ι] {β δ u'Ct f'K : ℝ} {P z u'C1 v' : ι → ℝ}
    (hpos : 0 < u'Ct) (hfoc : u'Ct = β * ∑ j, P j * v' j)
    (henv : ∀ j, v' j = u'C1 j * (z j * f'K + 1 - δ)) :
    1 = β * ∑ j, P j * (u'C1 j / u'Ct * (1 - δ + z j * f'K)) :=
  sto_euler_from_dp hpos hfoc henv

/-- HM, Problem 1.6, p. 77: **the benchmark model with `η = 1`, `δ = 1`.** With
`u = ln C + θ ln(1 − L)` the scaled conditions are `λ = 1/c`, `θc = w(1 − L)`,
`w = (1 − α)y/L`, `λ_t = (β/a)E_tλ_{t+1}αy_{t+1}/k_{t+1}`, `ak_{t+1} = y_t − c_t`. With the guess
`ak_{t+1} = sy_t`, `c = (1 − s)y` (so `y_{t+1}/c_{t+1} = 1/(1 − s)` in every state), the Euler
equation holds iff `s = αβ`, i.e. `k_{t+1} = (αβ/a)Z_tk_t^αL_t^{1−α}`; and the labour condition
holds iff hours are the constant `L = (1 − α)/(1 − α + θ(1 − αβ))`. -/
theorem problem_1_6 {α β θ a y k' L s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hθ : 0 < θ) (ha : 0 < a) (hy : 0 < y) (hs1 : s < 1) (hk' : a * k' = s * y)
    (hk'0 : 0 < k') (hL0 : 0 < L) :
    (1 / ((1 - s) * y) = β / a * (α / ((1 - s) * k')) ↔ s = α * β) ∧
      (s = α * β → (θ * ((1 - s) * y) = (1 - α) * y / L * (1 - L) ↔
        L = (1 - α) / (1 - α + θ * (1 - α * β)))) := by
  have h1s : 0 < 1 - s := by linarith
  refine ⟨?_, fun hs => ?_⟩
  · rw [show β / a * (α / ((1 - s) * k')) = α * β / (a * (1 - s) * k') by
      field_simp, div_eq_div_iff (by positivity) (by positivity)]
    constructor <;> intro h
    · have h2 : (1 - s) * (a * k' - α * β * y) = 0 := by linear_combination h
      have h3 : a * k' - α * β * y = 0 := by
        rcases mul_eq_zero.1 h2 with h4 | h4
        · exact absurd h4 h1s.ne'
        · exact h4
      have h5 : s * y = α * β * y := by linarith
      exact mul_right_cancel₀ hy.ne' h5
    · subst h
      linear_combination (1 - α * β) * hk'
  · subst hs
    have hd : 0 < 1 - α + θ * (1 - α * β) := by nlinarith
    rw [eq_div_iff hd.ne']
    constructor <;> intro h
    · field_simp at h
      nlinarith
    · have : (1 - α) * y / L * (1 - L) = θ * ((1 - α * β) * y) := by
        field_simp
        nlinarith
      linarith

/-- HM, Problem 1.7, p. 77: **adjustment costs with flexible hours.** With
`u = ln C − θL^{1+ω}/(1 + ω)`, `K′ = K^{1−δ}I^δ` and `Y = ZK^αL^{1−α}`, take
`s = αβδ/(1 − β(1 − δ))`, `I = sY`, `C = (1 − s)Y`. The intratemporal condition
`θL^ω = (1/C)(1 − α)Y/L` holds iff `L = n₁ = ((1 − α)/(θ(1 − s)))^{1/(1+ω)}` (so `n₂ = n₃ = 0`);
then `C = c₁Z^{c₂}K^{c₃}` with `c₁ = (1 − s)n₁^{1−α}`, `c₂ = 1`, `c₃ = α`, and
`K′ = k₁Z^{k₂}K^{k₃}` with `k₁ = s^δn₁^{(1−α)δ}`, `k₂ = δ`, `k₃ = 1 − δ + αδ`; the Euler equation
holds by `problem_1_3_4`. -/
theorem problem_1_7 {α δ θ ω s Z K L : ℝ} (hα1 : α < 1) (hθ : 0 < θ) (hω : 0 < ω)
    (hs0 : 0 < s) (hs1 : s < 1) (hZ : 0 < Z) (hK : 0 < K) (hL : 0 < L) :
    (θ * L ^ ω = 1 / ((1 - s) * (Z * K ^ α * L ^ (1 - α))) *
        ((1 - α) * (Z * K ^ α * L ^ (1 - α)) / L) ↔
      L = ((1 - α) / (θ * (1 - s))) ^ (1 / (1 + ω))) ∧
    (1 - s) * (Z * K ^ α * L ^ (1 - α)) = (1 - s) * L ^ (1 - α) * Z ^ (1 : ℝ) * K ^ α ∧
    K ^ (1 - δ) * (s * (Z * K ^ α * L ^ (1 - α))) ^ δ =
      s ^ δ * (L ^ (1 - α)) ^ δ * Z ^ δ * K ^ (1 - δ + α * δ) := by
  have h1s : 0 < 1 - s := by linarith
  have hY : 0 < Z * K ^ α * L ^ (1 - α) := by positivity
  have hLω : L ^ ω * L = L ^ (1 + ω) := by
    rw [Real.rpow_add hL, Real.rpow_one, mul_comm]
  refine ⟨?_, by rw [Real.rpow_one]; ring, ?_⟩
  · have hiff : θ * L ^ ω = 1 / ((1 - s) * (Z * K ^ α * L ^ (1 - α))) *
        ((1 - α) * (Z * K ^ α * L ^ (1 - α)) / L) ↔ L ^ (1 + ω) = (1 - α) / (θ * (1 - s)) := by
      rw [← hLω]
      field_simp
    rw [hiff]
    have h1ω : (1 : ℝ) + ω ≠ 0 := by linarith
    constructor <;> intro h
    · rw [← h, ← Real.rpow_mul hL.le, mul_one_div_cancel h1ω, Real.rpow_one]
    · rw [h, ← Real.rpow_mul (div_pos (by linarith) (by positivity)).le, one_div_mul_cancel h1ω,
        Real.rpow_one]
  · rw [Real.mul_rpow hs0.le hY.le, Real.mul_rpow (mul_pos hZ (Real.rpow_pos_of_pos hK _)).le
      (Real.rpow_pos_of_pos hL _).le, Real.mul_rpow hZ.le (Real.rpow_pos_of_pos hK _).le,
      ← Real.rpow_mul hK.le, Real.rpow_add hK]
    ring

end HM.BasicModels

set_option linter.style.longLine false
#print axioms HM.BasicModels.fh_concave_le_fderiv
#print axioms HM.BasicModels.theorem_1_2_1_if
#print axioms HM.BasicModels.theorem_1_2_1_if_components
#print axioms HM.BasicModels.eq_1_6
#print axioms HM.BasicModels.eq_1_6_sufficient
#print axioms HM.BasicModels.eq_1_8_finite
#print axioms HM.BasicModels.eq_1_8
#print axioms HM.BasicModels.eq_1_8_summable
#print axioms HM.BasicModels.eq_1_10
#print axioms HM.BasicModels.ih_capital_bounded
#print axioms HM.BasicModels.fig_1_1_converges
#print axioms HM.BasicModels.eq_1_13
#print axioms HM.BasicModels.eq_1_14_necessary
#print axioms HM.BasicModels.eq_1_13_eq_1_14_iff
#print axioms HM.BasicModels.ih_bellman_properties
#print axioms HM.BasicModels.eq_1_18
#print axioms HM.BasicModels.ih_euler_from_dp
#print axioms HM.BasicModels.sp_consumption_arrows
#print axioms HM.BasicModels.sp_capital_arrows
#print axioms HM.BasicModels.sp_golden_rule
#print axioms HM.BasicModels.fig_1_3
#print axioms HM.BasicModels.sp_deriv_lt_one_at_Kbar
#print axioms HM.BasicModels.sp_tvc_violated
#print axioms HM.BasicModels.sp_not_optimal
#print axioms HM.BasicModels.lxB
#print axioms HM.BasicModels.lxG
#print axioms HM.BasicModels.lxA
#print axioms HM.BasicModels.lxV
#print axioms HM.BasicModels.appendix_a_1_first_step
#print axioms HM.BasicModels.appendix_a_1_coeff
#print axioms HM.BasicModels.appendix_a_1_step
#print axioms HM.BasicModels.appendix_a_1_policy_limit
#print axioms HM.BasicModels.lx_linear_rec_tendsto
#print axioms HM.BasicModels.appendix_a_1_value_limit
#print axioms HM.BasicModels.appendix_a_1_coefficients
#print axioms HM.BasicModels.example_1_3_1
#print axioms HM.BasicModels.eq_1_20_saddle
#print axioms HM.BasicModels.fig_1_4_converges
#print axioms HM.BasicModels.hs_partials
#print axioms HM.BasicModels.hs_bellman
#print axioms HM.BasicModels.hs_policy
#print axioms HM.BasicModels.an_ces_max
#print axioms HM.BasicModels.br_bellman
#print axioms HM.BasicModels.am_bellman
#print axioms HM.BasicModels.am_series
#print axioms HM.BasicModels.am_printed_false
#print axioms HM.BasicModels.eq_1_22b
#print axioms HM.BasicModels.eq_1_23
#print axioms HM.BasicModels.lq_steady
#print axioms HM.BasicModels.lq_converges
#print axioms HM.BasicModels.example_1_4_1
#print axioms HM.BasicModels.eq_1_27
#print axioms HM.BasicModels.sto_envelope
#print axioms HM.BasicModels.sto_euler_from_dp
#print axioms HM.BasicModels.example_1_4_2
#print axioms HM.BasicModels.example_1_4_2_iff
#print axioms HM.BasicModels.sto_fixed_Z_converges
#print axioms HM.BasicModels.sto_mean_log_capital
#print axioms HM.BasicModels.sto_mean_log_capital_lt
#print axioms HM.BasicModels.eq_1_33
#print axioms HM.BasicModels.eq_1_34
#print axioms HM.BasicModels.eq_1_37_1_38
#print axioms HM.BasicModels.gr_F1_hom0
#print axioms HM.BasicModels.gr_F2_hom0
#print axioms HM.BasicModels.gr_gK
#print axioms HM.BasicModels.eq_1_40
#print axioms HM.BasicModels.bkU
#print axioms HM.BasicModels.bk_partials
#print axioms HM.BasicModels.eq_1_41_if
#print axioms HM.BasicModels.eq_1_42
#print axioms HM.BasicModels.eq_1_43
#print axioms HM.BasicModels.eq_1_44
#print axioms HM.BasicModels.gr_steady_resource
#print axioms HM.BasicModels.gr_steady_resource_printed_false
#print axioms HM.BasicModels.gr_detrended
#print axioms HM.BasicModels.gr_detrended_printed_false
#print axioms HM.BasicModels.eq_A_2_1
#print axioms HM.BasicModels.a2_power_of_elasticity
#print axioms HM.BasicModels.a2_elasticity_of_cauchy
#print axioms HM.BasicModels.a2_printed_false
#print axioms HM.BasicModels.a2_labour_augmenting
#print axioms HM.BasicModels.eq_A_2_2
#print axioms HM.BasicModels.eq_A_2_7
#print axioms HM.BasicModels.eq_1_39_only_if
#print axioms HM.BasicModels.eq_1_39_if
#print axioms HM.BasicModels.pr_risk_aversion
#print axioms HM.BasicModels.eq_1_45
#print axioms HM.BasicModels.fn_19
#print axioms HM.BasicModels.eq_1_46
#print axioms HM.BasicModels.eq_1_46_crra
#print axioms HM.BasicModels.eq_1_48
#print axioms HM.BasicModels.pr_frisch_pos
#print axioms HM.BasicModels.pwU
#print axioms HM.BasicModels.pw_partials
#print axioms HM.BasicModels.pw_frisch_swanson
#print axioms HM.BasicModels.eq_1_49a_form
#print axioms HM.BasicModels.eq_1_49b_form
#print axioms HM.BasicModels.eq_1_50a_1_52a
#print axioms HM.BasicModels.eq_1_50b_1_52b
#print axioms HM.BasicModels.eq_1_49a_concave
#print axioms HM.BasicModels.ghhU
#print axioms HM.BasicModels.ghh_partials
#print axioms HM.BasicModels.eq_1_50c
#print axioms HM.BasicModels.ghh_swanson
#print axioms HM.BasicModels.sepU
#print axioms HM.BasicModels.sep_partials
#print axioms HM.BasicModels.eq_1_50d
#print axioms HM.BasicModels.sep_swanson
#print axioms HM.BasicModels.eq_1_53
#print axioms HM.BasicModels.dc_ratio_unique
#print axioms HM.BasicModels.fn_26
#print axioms HM.BasicModels.dc_profit
#print axioms HM.BasicModels.eq_1_54_printed_false
#print axioms HM.BasicModels.dc_representative
#print axioms HM.BasicModels.eq_1_57b
#print axioms HM.BasicModels.eq_1_57b_printed_false
#print axioms HM.BasicModels.eq_1_58
#print axioms HM.BasicModels.ex_1_6_1_firm
#print axioms HM.BasicModels.eq_1_64a
#print axioms HM.BasicModels.eq_1_64b
#print axioms HM.BasicModels.eq_1_64cde
#print axioms HM.BasicModels.eq_1_64fg
#print axioms HM.BasicModels.eq_1_64h
#print axioms HM.BasicModels.eq_1_65
#print axioms HM.BasicModels.eq_1_65_unique
#print axioms HM.BasicModels.bm_labour_supply
#print axioms HM.BasicModels.bm_labour_supply_slope
#print axioms HM.BasicModels.bm_labour_demand
#print axioms HM.BasicModels.eq_1_66
#print axioms HM.BasicModels.eq_1_67
#print axioms HM.BasicModels.eq_1_67_crra
#print axioms HM.BasicModels.problem_1_1_concave
#print axioms HM.BasicModels.problem_1_1_slater
#print axioms HM.BasicModels.problem_1_2_1
#print axioms HM.BasicModels.problem_1_2_2
#print axioms HM.BasicModels.problem_1_3_1
#print axioms HM.BasicModels.problem_1_3_2
#print axioms HM.BasicModels.problem_1_3_4
#print axioms HM.BasicModels.problem_1_4
#print axioms HM.BasicModels.problem_1_4_printed_false
#print axioms HM.BasicModels.problem_1_5
#print axioms HM.BasicModels.problem_1_6
#print axioms HM.BasicModels.problem_1_7
