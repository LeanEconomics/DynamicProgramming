/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Forward
import BFYAnalyticTechniques.Truncation
import BFYAnalyticTechniques.Energy
import Mathlib.Analysis.MeanInequalities

/-!
# Maximum principle, positivity, mass and `L^p` bounds on a finite state space

Bensoussan, Frehse and Yam (2013), Sections 10.2.1, 10.3.2, 10.3.4 and 10.4, pp. 102, 111, 116,
118. In the finite-state setting of the tool project `FiniteStateMFG` the operator
`−∂ₜ + A − G̃·D` of the book becomes `−∂ₜ − Q(t)` with `Q(t)` an intensity matrix (the generator
of the controlled chain), and the Fokker–Planck equation becomes `ṁ = mA(t)`.

* A positivity principle for quasi-positive Lipschitz fields (`at_nonneg_of_quasiPositive`), by
  the positive-part device of `fsm_fp_nonneg`; its backward linear case
  `−u̇ = Q(t)u + f(t)`, `f ≥ 0`, `u(T) ≥ 0` ⇒ `u ≥ 0` (`at_bw_nonneg`).
* **Proposition 7** (p. 102). The book's proof ends with
  `|u(x₀, t₀)| ≤ max(sup|u(x, T)|, KT)`, which is false: `u = c + K(T − t)` satisfies
  `−u_t + Au = K` and `|u(T)| = c` but `u(0) = c + KT` (`prop_10_7_printed_false`, in the
  diffusion setting and on one state). The maximum principle gives
  `|u(x, t)| ≤ sup|u(T)| + K(T − t) ≤ sup|u(T)| + KT`, and (10.16) is unaffected. Level (b):
  `at_MaxPrinciple` packages the weak maximum principle the book invokes (for classical solutions
  with the Neumann condition, which needs Hopf's lemma, absent from Mathlib) and `prop_10_7`,
  `prop_10_7_K0` prove the corrected bound from it. Level (a): the finite-state operator
  `−u̇ − Qu` satisfies it (`at_discMaxPrinciple`), giving `prop_10_7_discrete`.
* (10.32) (p. 111) for a doubly stochastic generator (zero row and column sums; the finite-state
  form of (10.31)): `∑ m(t)^p ≤ ∑ m₀^p` for `p ≥ 1` (`eq_10_32_lp`) and
  `0 ≤ m(t) ≤ max m₀` (`eq_10_32`). The intermediate claim `‖m‖_{L^∞(L^p)} ≤ ‖m₀‖_{L^∞}` is false
  (`eq_10_32_printed_false`); it should read `‖m₀‖_{L^p}`.
* Corollary 16 (p. 116): mass conservation and the `L^∞(L¹)` bound (`cor_10_16_discrete`).
* Proposition 18 (p. 118): the regularised forward equation `ṁ = mA + β_ε⁺(m)D` has a solution,
  which is nonnegative and conserves mass (`prop_10_18_discrete`).
-/

namespace BFY.AnalyticTechniques

open Set Matrix BFY.FiniteStateMFG SargentStachurski.ContinuousTime
open scoped NNReal

variable {X : Type*} [Fintype X]

/-- **Positivity for quasi-positive fields** [level (a)]: if `F(t, ·)` is Lipschitz, `F(·, w)`
continuous on `[0, T]`, and `F(t, w)ₓ ≥ 0` whenever `w ≥ 0` and `wₓ = 0`, then every solution of
`ṁ = F(t, m)` with `m(0) ≥ 0` stays nonnegative on `[0, T]`. -/
theorem at_nonneg_of_quasiPositive {F : ℝ → (X → ℝ) → (X → ℝ)} {T : ℝ} (hT : 0 ≤ T)
    {K : ℝ≥0} (hcont : ∀ w, ContinuousOn (F · w) (Icc 0 T))
    (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t))
    (hqp : ∀ t ∈ Icc 0 T, ∀ w : X → ℝ, (∀ y, 0 ≤ w y) → ∀ x, w x = 0 → 0 ≤ F t w x)
    {m : ℝ → X → ℝ} (hm : fsm_IsSol F T m) (h0 : ∀ x, 0 ≤ m 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x := by
  set G : ℝ → (X → ℝ) → (X → ℝ) := fun t w => F t (fsm_pos w) with hG
  have hGc : ∀ w, ContinuousOn (G · w) (Icc 0 T) := fun w => hcont _
  have hGl : ∀ t ∈ Icc 0 T, LipschitzWith K (G t) := fun t ht => by
    have := (hlip t ht).comp fsm_pos_lipschitz
    rwa [mul_one] at this
  obtain ⟨β, hβ0, hβ⟩ := fsm_ode_exists hT hGc hGl (m 0)
  have hβnn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ β t x := by
    intro t ht x
    refine fsm_nonneg_of_deriv (g := fun s => β s x)
      (fun s hs => (hasDerivWithinAt_pi.1 (hβ s hs)) x) (by rw [hβ0]; exact h0 x)
      (fun s hs hneg => ?_) t ht
    exact hqp s hs _ (fun y => le_max_right _ _) x (max_eq_right hneg.le)
  have hβsol : fsm_IsSol F T β := by
    intro t ht
    have h := hβ t ht
    have hp : fsm_pos (β t) = β t := funext fun x => max_eq_left (hβnn t ht x)
    simp only [hG, hp] at h
    exact h
  have heq := fsm_ode_unique hlip hm hβsol hβ0.symm
  intro t ht x
  rw [heq ht]
  exact hβnn t ht x

/-- The backward field `w ↦ −(Q(t)w + f(t))`: `u` solves `−u̇ = Q(t)u + f(t)`. -/
def at_bwField (Q : ℝ → Matrix X X ℝ) (f : ℝ → X → ℝ) (t : ℝ) (w : X → ℝ) : X → ℝ :=
  -(Q t *ᵥ w + f t)

/-- **Comparison for the backward equation** [level (a)]: if `Q(t)` has nonnegative off-diagonal
entries, `Q` and `f` are continuous, `f ≥ 0` and `u(T) ≥ 0`, then the solution of
`−u̇ = Q(t)u + f(t)` is nonnegative on `[0, T]`. -/
theorem at_bw_nonneg {Q : ℝ → Matrix X X ℝ} {f : ℝ → X → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hoff : ∀ t ∈ Icc 0 T, ∀ x y, x ≠ y → 0 ≤ Q t x y)
    (hQ : ∀ x y, ContinuousOn (fun t => Q t x y) (Icc 0 T))
    (hf : ∀ x, ContinuousOn (fun t => f t x) (Icc 0 T)) (hf0 : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ f t x)
    {u : ℝ → X → ℝ} (hu : fsm_IsSol (at_bwField Q f) T u) (hT0 : ∀ x, 0 ≤ u T x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ u t x := by
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  set A : ℝ → Matrix X X ℝ := fun s => (Q (T - s))ᵀ with hA
  have hAc : ∀ x y, ContinuousOn (fun s => A s x y) (Icc 0 T) := fun x y =>
    (hQ y x).comp (continuousOn_const.sub continuousOn_id) hmaps
  obtain ⟨K, hK⟩ := fsm_fpField_lipschitz hAc
  set F : ℝ → (X → ℝ) → (X → ℝ) := fun s w => fsm_fpField A s w + f (T - s) with hF
  have hFc : ∀ w, ContinuousOn (F · w) (Icc 0 T) := fun w =>
    (fsm_fpField_continuousOn hAc w).add (continuousOn_pi.2 fun x =>
      (hf x).comp (continuousOn_const.sub continuousOn_id) hmaps)
  have hFl : ∀ s ∈ Icc 0 T, LipschitzWith K (F s) := fun s hs => by
    have := (hK s hs).add (LipschitzWith.const (f (T - s)))
    rwa [add_zero] at this
  have hv : fsm_IsSol F T (fun s => u (T - s)) := by
    intro s hs
    have h := fsm_hasDerivWithinAt_reverse (α' := fun t => at_bwField Q f t (u t)) hu s hs
    convert h using 1
    simp only [hF, fsm_fpField, hA, vecMul_transpose, at_bwField, neg_neg]
  have hqp : ∀ s ∈ Icc 0 T, ∀ w : X → ℝ, (∀ y, 0 ≤ w y) → ∀ x, w x = 0 → 0 ≤ F s w x := by
    intro s hs w hw x hx
    simp only [hF, fsm_fpField, hA, vecMul_transpose, Pi.add_apply, mulVec, dotProduct]
    refine add_nonneg (Finset.sum_nonneg fun y _ => ?_) (hf0 _ (hmaps hs) x)
    by_cases hxy : x = y
    · rw [← hxy, hx, mul_zero]
    · exact mul_nonneg (hoff _ (hmaps hs) x y hxy) (hw y)
  have hvn := at_nonneg_of_quasiPositive hT hFc hFl hqp hv (by simpa using hT0)
  intro t ht x
  have := hvn (T - t) (hmaps ht) x
  simpa using this

/-- BFY, Proposition 7, p. 102 [level (b)]: the weak maximum principle that the proof of
Proposition 7 invokes, for the linear operator `L = −∂ₜ + A − G̃·D` on admissible functions
(classical `C^{2,1}` solutions with the Neumann condition (10.6)) on `S × [0, T]`: admissible
functions are closed under `w ↦ c + K(T − t) ± w`, `L` maps these to `K ± Lw` (`A` and `G̃·D`
annihilate functions of `t` alone), and `Lw ≥ 0`, `w(T) ≥ 0` imply `w ≥ 0`. -/
structure at_MaxPrinciple (S : Type*) (T : ℝ) where
  /-- The admissible functions. -/
  adm : Set (S → ℝ → ℝ)
  /-- The operator `−∂ₜ + A − G̃·D`. -/
  L : (S → ℝ → ℝ) → S → ℝ → ℝ
  adm_sub : ∀ u ∈ adm, ∀ c K : ℝ, (fun x t => c + K * (T - t) - u x t) ∈ adm
  adm_add : ∀ u ∈ adm, ∀ c K : ℝ, (fun x t => c + K * (T - t) + u x t) ∈ adm
  L_sub : ∀ u ∈ adm, ∀ c K : ℝ, ∀ x, ∀ t ∈ Icc 0 T,
    L (fun x t => c + K * (T - t) - u x t) x t = K - L u x t
  L_add : ∀ u ∈ adm, ∀ c K : ℝ, ∀ x, ∀ t ∈ Icc 0 T,
    L (fun x t => c + K * (T - t) + u x t) x t = K + L u x t
  maxp : ∀ w ∈ adm, (∀ x, ∀ t ∈ Icc 0 T, 0 ≤ L w x t) → (∀ x, 0 ≤ w x T) →
    ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ w x t

/-- BFY, Proposition 7, p. 102 [level (b)], corrected: if `−u_t + Au − G̃·Du = Kσ` with
`|σ| ≤ 1`, i.e. `|Lu| ≤ K`, and `|u(x, T)| ≤ c`, then `|u(x, t)| ≤ c + K(T − t)`. -/
theorem prop_10_7 {S : Type*} {T : ℝ} (P : at_MaxPrinciple S T) {u : S → ℝ → ℝ}
    (hu : u ∈ P.adm) {c K : ℝ} (hL : ∀ x, ∀ t ∈ Icc 0 T, |P.L u x t| ≤ K)
    (hc : ∀ x, |u x T| ≤ c) : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ c + K * (T - t) := by
  intro x t ht
  have h1 := P.maxp _ (P.adm_sub u hu c K)
    (fun y s hs => by rw [P.L_sub u hu c K y s hs]; linarith [(abs_le.1 (hL y s hs)).2])
    (fun y => by simp only [sub_self, mul_zero, add_zero]; linarith [(abs_le.1 (hc y)).2])
    x t ht
  have h2 := P.maxp _ (P.adm_add u hu c K)
    (fun y s hs => by rw [P.L_add u hu c K y s hs]; linarith [(abs_le.1 (hL y s hs)).1])
    (fun y => by simp only [sub_self, mul_zero, add_zero]; linarith [(abs_le.1 (hc y)).1])
    x t ht
  rw [abs_le]
  constructor <;> linarith

/-- BFY, (10.16), p. 102 [level (b)]: `‖u‖_{L^∞(L^∞)} ≤ K₀` with `K₀ = sup|u(T)| + KT`. -/
theorem prop_10_7_K0 {S : Type*} {T : ℝ} (P : at_MaxPrinciple S T) {u : S → ℝ → ℝ}
    (hu : u ∈ P.adm) {c K : ℝ} (hK : 0 ≤ K) (hL : ∀ x, ∀ t ∈ Icc 0 T, |P.L u x t| ≤ K)
    (hc : ∀ x, |u x T| ≤ c) : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ c + K * T := fun x t ht =>
  (prop_10_7 P hu hL hc x t ht).trans (by nlinarith [ht.1])

/-- The admissible functions of the finite-state instance: continuously differentiable in time
on `[0, T]`. -/
def at_discAdm (T : ℝ) : Set (X → ℝ → ℝ) :=
  {u | ∃ u' : X → ℝ → ℝ, (∀ x, ContinuousOn (u' x) (Icc 0 T)) ∧
    ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u x) (u' x t) (Icc 0 T) t}

/-- The finite-state operator `Lu = −u̇ − Q(t)u`. -/
noncomputable def at_discL (Q : ℝ → Matrix X X ℝ) (T : ℝ) (u : X → ℝ → ℝ) (x : X) (t : ℝ) :
    ℝ :=
  -derivWithin (u x) (Icc 0 T) t - ∑ y, Q t x y * u y t

omit [Fintype X] in
/-- The shifted functions `c + K(T − t) ± u` have the derivatives `−K ± u'` (helper). -/
theorem at_hasDerivWithinAt_shift {u : X → ℝ → ℝ} {u' : X → ℝ → ℝ} {T c K σ : ℝ} {x : X}
    {t : ℝ} (h : HasDerivWithinAt (u x) (u' x t) (Icc 0 T) t) :
    HasDerivWithinAt (fun s => c + K * (T - s) + σ * u x s) (-K + σ * u' x t) (Icc 0 T) t := by
  have h2 := (((((hasDerivAt_id' t).hasDerivWithinAt (s := Icc 0 T)).const_sub T).const_mul
    K).const_add c).add (h.const_mul σ)
  convert h2 using 1
  ring

omit [Fintype X] in
/-- The shifted functions are admissible (helper). -/
theorem at_discAdm_shift {T : ℝ} {u : X → ℝ → ℝ} (hu : u ∈ at_discAdm (X := X) T)
    (c K σ : ℝ) : (fun x t => c + K * (T - t) + σ * u x t) ∈ at_discAdm (X := X) T := by
  obtain ⟨u', hc, hd⟩ := hu
  exact ⟨fun x t => -K + σ * u' x t, fun x => continuousOn_const.add
    (continuousOn_const.mul (hc x)), fun x t ht => at_hasDerivWithinAt_shift (hd x t ht)⟩

/-- `L(c + K(T − t) + σu) = K + σLu` for the finite-state operator (helper). -/
theorem at_discL_shift {Q : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 < T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (Q t)) {u : X → ℝ → ℝ}
    (hu : u ∈ at_discAdm (X := X) T) (c K σ : ℝ) (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    at_discL Q T (fun x t => c + K * (T - t) + σ * u x t) x t = K + σ * at_discL Q T u x t := by
  obtain ⟨u', _, hd⟩ := hu
  have hU := uniqueDiffOn_Icc hT t ht
  simp only [at_discL]
  rw [(at_hasDerivWithinAt_shift (c := c) (K := K) (σ := σ) (hd x t ht)).derivWithin hU,
    (hd x t ht).derivWithin hU]
  have hrow := (hgen t ht).2 x
  have e : ∑ y, Q t x y * (c + K * (T - t) + σ * u y t) =
      (c + K * (T - t)) * ∑ y, Q t x y + σ * ∑ y, Q t x y * u y t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, hrow]
  ring

/-- The finite-state weak maximum principle (helper): an admissible `w` with `−ẇ − Qw ≥ 0` and
`w(T) ≥ 0` is nonnegative on `[0, T]`. -/
theorem at_disc_maxp {Q : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 < T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (Q t))
    (hQ : ∀ x y, ContinuousOn (fun t => Q t x y) (Icc 0 T)) {w : X → ℝ → ℝ}
    (hw : w ∈ at_discAdm (X := X) T) (hL : ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ at_discL Q T w x t)
    (hwT : ∀ x, 0 ≤ w x T) : ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ w x t := by
  obtain ⟨w', hc, hd⟩ := hw
  set g : ℝ → X → ℝ := fun t x => -w' x t - ∑ y, Q t x y * w y t with hg
  have hgL : ∀ t ∈ Icc 0 T, ∀ x, g t x = at_discL Q T w x t := fun t ht x => by
    simp only [hg, at_discL, (hd x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
  have hwc : ∀ y, ContinuousOn (w y) (Icc 0 T) := fun y t ht => (hd y t ht).continuousWithinAt
  have hgc : ∀ x, ContinuousOn (fun t => g t x) (Icc 0 T) := fun x =>
    (hc x).neg.sub (continuousOn_finsetSum _ fun y _ => (hQ x y).mul (hwc y))
  have hsol : fsm_IsSol (at_bwField Q g) T (fun t x => w x t) := by
    intro t ht
    refine hasDerivWithinAt_pi.2 fun x => ?_
    convert hd x t ht using 1
    simp only [at_bwField, hg, Pi.neg_apply, Pi.add_apply, mulVec, dotProduct]
    ring
  have h := at_bw_nonneg hT.le (fun t ht x y hxy => (hgen t ht).1 x y hxy) hQ hgc
    (fun t ht x => by rw [hgL t ht x]; exact hL x t ht) hsol hwT
  intro x t ht
  exact h t ht x

/-- BFY, Proposition 7, p. 102 [level (a)]: the finite-state operator `−u̇ − Q(t)u`, with `Q(t)`
an intensity matrix continuous in `t`, satisfies the weak maximum principle `at_MaxPrinciple` on
functions continuously differentiable in time. -/
noncomputable def at_discMaxPrinciple {Q : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 < T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (Q t))
    (hQ : ∀ x y, ContinuousOn (fun t => Q t x y) (Icc 0 T)) : at_MaxPrinciple X T where
  adm := at_discAdm T
  L := at_discL Q T
  adm_sub u hu c K := by
    have := at_discAdm_shift hu c K (-1)
    simpa [neg_one_mul, ← sub_eq_add_neg] using this
  adm_add u hu c K := by
    have := at_discAdm_shift hu c K 1
    simpa using this
  L_sub u hu c K x t ht := by
    have := at_discL_shift hT hgen hu c K (-1) x ht
    simpa [neg_one_mul, ← sub_eq_add_neg] using this
  L_add u hu c K x t ht := by
    have := at_discL_shift hT hgen hu c K 1 x ht
    simpa using this
  maxp w hw hL hwT := at_disc_maxp hT hgen hQ hw hL hwT

/-- BFY, Proposition 7, p. 102 [level (a)], finite-state form, corrected: if `u` is continuously
differentiable in time with derivative `u'`, `|−u' − Q(t)u| ≤ K` on `[0, T]` and `|u(T)| ≤ c`,
then `|u(x, t)| ≤ c + K(T − t)`. -/
theorem prop_10_7_discrete {Q : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 < T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (Q t))
    (hQ : ∀ x y, ContinuousOn (fun t => Q t x y) (Icc 0 T)) {u u' : X → ℝ → ℝ}
    (hc' : ∀ x, ContinuousOn (u' x) (Icc 0 T))
    (hd : ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u x) (u' x t) (Icc 0 T) t) {c K : ℝ}
    (hL : ∀ x, ∀ t ∈ Icc 0 T, |-u' x t - ∑ y, Q t x y * u y t| ≤ K)
    (hc : ∀ x, |u x T| ≤ c) : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ c + K * (T - t) := by
  refine prop_10_7 (at_discMaxPrinciple hT hgen hQ) ⟨u', hc', hd⟩ (fun x t ht => ?_) hc
  change |at_discL Q T u x t| ≤ K
  rw [at_discL, (hd x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
  exact hL x t ht

/-- BFY, Proposition 7, p. 102 [level (a)]: the printed bound
`|u(x₀, t₀)| ≤ max(sup|u(x, T)|, KT)` is false. For `c, K, T > 0`, `u(x, t) = c + K(T − t)`
(any `x ∈ E`) has `∂ₜu = −K` and `Dₓu = 0`, so `−u_t + Au = K = K|Du|² + Kσ` with `σ = 1`, and
`|u(T)| = c`, but `|u(x, 0)| = c + KT > max(c, KT)`. -/
theorem prop_10_7_printed_false {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c K T : ℝ} (hc : 0 < c) (hK : 0 < K) (hT : 0 < T) :
    (∀ t : ℝ, HasDerivAt (fun s => c + K * (T - s)) (-K) t) ∧
    (∀ (t : ℝ) (x : E), HasFDerivAt (fun _ : E => c + K * (T - t)) (0 : E →L[ℝ] ℝ) x) ∧
    |c + K * (T - T)| = c ∧ max c (K * T) < |c + K * (T - 0)| := by
  refine ⟨fun t => ?_, fun t x => hasFDerivAt_const _ x, ?_, ?_⟩
  · have := (((hasDerivAt_id' t).const_sub T).const_mul K).const_add c
    convert this using 1
    ring
  · rw [sub_self, mul_zero, add_zero, abs_of_pos hc]
  · rw [sub_zero, abs_of_pos (by positivity)]
    exact max_lt (by nlinarith) (by linarith)

/-- The finite-state instance with one state and `Q = 0` (helper for the counterexample). -/
noncomputable def at_oneStateMP {T : ℝ} (hT : 0 < T) : at_MaxPrinciple Unit T :=
  at_discMaxPrinciple (X := Unit) (Q := fun _ => 0) hT
    (fun _ _ => ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩) (fun _ _ => continuousOn_const)

/-- BFY, Proposition 7, p. 102 [level (a)]: the counterexample inside the finite-state instance:
on one state with `Q = 0`, `u(t) = c + K(T − t)` is admissible, `|Lu| ≤ K`, `|u(T)| ≤ c`, and
`|u(0)| > max(c, KT)`. -/
theorem prop_10_7_printed_false_discrete {c K T : ℝ} (hc : 0 < c) (hK : 0 < K) (hT : 0 < T) :
    (fun (_ : Unit) t => c + K * (T - t)) ∈ (at_oneStateMP hT).adm ∧
      (∀ x, ∀ t ∈ Icc 0 T, |(at_oneStateMP hT).L (fun _ t => c + K * (T - t)) x t| ≤ K) ∧
      |c + K * (T - T)| ≤ c ∧ max c (K * T) < |c + K * (T - 0)| := by
  have hd : ∀ (x : Unit), ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ((fun (_ : Unit) t => c + K * (T - t)) x) ((fun _ _ => -K) x t)
        (Icc 0 T) t := fun x t _ => by
    have := (((hasDerivAt_id' t).const_sub T).const_mul K).const_add c
    convert this.hasDerivWithinAt using 1
    beta_reduce
    ring
  have h := (prop_10_7_printed_false (E := ℝ) hc hK hT).2.2
  refine ⟨⟨fun _ _ => -K, fun _ => continuousOn_const, hd⟩, fun x t ht => ?_, h.1.le, h.2⟩
  unfold at_oneStateMP at_discMaxPrinciple
  dsimp only
  rw [at_discL, (hd x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
  simp [abs_of_pos hK]

end BFY.AnalyticTechniques
