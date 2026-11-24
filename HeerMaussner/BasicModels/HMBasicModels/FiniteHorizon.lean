/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EulerTransversality.GrowthModel
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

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
