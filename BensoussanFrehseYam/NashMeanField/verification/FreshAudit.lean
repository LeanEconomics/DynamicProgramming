import SetValuedFixedPoints.Kakutani
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Matrix.Mul
import BFYFiniteStateMFG.HJB
import BFYFiniteStateMFG.MeanFieldTypeControl
import BFYNashApproximation.EpsNash
import BFYPopulations.MajorClosedLoop
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Nash point of the Lagrangians (9.1)–(9.4)

Bensoussan, Frehse and Yam (2013), Section 9.2, pp. 89–90, at level (a). The state `x` is a
fixed parameter throughout and is suppressed: player `i`'s payoff is a function `Fⁱ(v)` of the
vector of controls `v = (v¹, …, vᴺ)`, and the Lagrangian (9.1) is
`Lⁱ(v, qⁱ) = fⁱ(v) + qⁱ·gⁱ(v)` (`nmf_lagr`).

* **Nash points** (`nmf_IsNashPt`): `v̂ⁱ ∈ C` minimises `w ↦ Fⁱ(v̂ with vⁱ = w)` over `C` for
  every `i`. The book defines `v̂` by the first-order system (9.2) only. A Nash point satisfies
  (9.2) at interior points (`eq_9_2`); the converse holds when each payoff is convex in its own
  control (`nmf_isNashPt_of_convex`, from the line lemma `nmf_convex_line`) and fails without
  convexity (`nmf_foc_not_nashPt`).
* **Existence by Kakutani** (`nmf_nashPt_exists`): continuous payoffs, convex in the own control,
  on a nonempty compact convex action set `C` of a real normed space, have a Nash point; the
  best-response correspondence on `Cᴺ` has nonempty convex values and a closed graph.
* **The Hamiltonian and the drift** (9.3)–(9.4): `Hⁱ = Lⁱ(v̂, qⁱ)` (`nmf_ham`),
  `Gⁱ = gⁱ(v̂)` (`nmf_drift`).
* **The envelope identity, corrected** (`nmf_envelope`): along a differentiable path of Nash
  points, `d/dθ Hⁱ(qⁱ + θq̃) = q̃·Gⁱ + Σ_{j ≠ i} ∂Lⁱ/∂vʲ · v̂ʲ'`. The book's one-population
  identity `D_{qⁱ}Hⁱ = Gⁱ` holds when the other players' Nash controls do not move
  (`nmf_envelope_of_others_fixed`) and fails in general (`nmf_envelope_fails`).
* **A linear–quadratic instance** with two scalar players,
  `Lⁱ = (vⁱ)²/2 + c v¹v² + qⁱ(vⁱ + e vʲ)` (`nmf_lqLag`): for `c² ≠ 1` the Nash point is unique
  and explicit (`nmf_lq_isNashPt_iff`), it exists on every box by Kakutani
  (`nmf_lq_nashPt_exists_box`), and for `c = 1/2`, `e = 0` it gives the counterexample to the
  envelope identity.

Departures: the state `x` is suppressed (everything is pointwise in `x`); the action sets are a
common set `C` (the book has `ℝᵈ`); in the envelope identity controls are scalar.
-/

namespace BFY.NashMeanField

open Set Filter Topology

variable {N : ℕ} {E : Type*}

/-- BFY, (9.2), p. 90 [level (a)]: a **Nash point** of the payoffs `Fⁱ` among actions in `C`:
`v̂ⁱ ∈ C` and `Fⁱ(v̂) ≤ Fⁱ(v̂ with vⁱ = w)` for every player `i` and every `w ∈ C`. -/
def nmf_IsNashPt (F : Fin N → (Fin N → E) → ℝ) (C : Set E) (v : Fin N → E) : Prop :=
  (∀ i, v i ∈ C) ∧ ∀ i, ∀ w ∈ C, F i v ≤ F i (Function.update v i w)

/-- BFY, (9.1), p. 90 [level (a)]: the Lagrangian `Lⁱ(v, qⁱ) = fⁱ(v) + qⁱ·gⁱ(v)` (the state `x`
fixed and suppressed). -/
def nmf_lagr {n : ℕ} (f : Fin N → (Fin N → E) → ℝ) (g : Fin N → (Fin N → E) → Fin n → ℝ)
    (i : Fin N) (v : Fin N → E) (qi : Fin n → ℝ) : ℝ :=
  f i v + ∑ k, qi k * g i v k

/-- BFY, (9.3), p. 90 [level (a)]: the Hamiltonian `Hⁱ(q) = Lⁱ(v̂, qⁱ)` at the Nash point `v̂`. -/
def nmf_ham {n : ℕ} (f : Fin N → (Fin N → E) → ℝ) (g : Fin N → (Fin N → E) → Fin n → ℝ)
    (q : Fin N → Fin n → ℝ) (vh : Fin N → E) (i : Fin N) : ℝ :=
  nmf_lagr f g i vh (q i)

/-- BFY, (9.4), p. 90 [level (a)]: the drift `Gⁱ(q) = gⁱ(v̂)` at the Nash point `v̂`. -/
def nmf_drift {n : ℕ} (g : Fin N → (Fin N → E) → Fin n → ℝ) (vh : Fin N → E) (i : Fin N) :
    Fin n → ℝ :=
  g i vh

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- BFY, (9.2), p. 90 [level (a)]: **a Nash point satisfies the first-order system (9.2)**: if
`C` is a neighbourhood of `v̂ⁱ` and `θ ↦ Fⁱ(v̂ with vⁱ = v̂ⁱ + θe)` has derivative `D` at `0`,
then `D = 0`. -/
theorem eq_9_2 {F : Fin N → (Fin N → E) → ℝ} {C : Set E} {v : Fin N → E}
    (hv : nmf_IsNashPt F C v) (i : Fin N) (hC : C ∈ 𝓝 (v i)) (e : E) {D : ℝ}
    (hD : HasDerivAt (fun θ : ℝ => F i (Function.update v i (v i + θ • e))) D 0) : D = 0 := by
  have hlim : Tendsto (fun θ : ℝ => v i + θ • e) (𝓝 0) (𝓝 (v i)) :=
    (by fun_prop : Continuous fun θ : ℝ => v i + θ • e).tendsto' 0 (v i) (by simp)
  have hmin : IsLocalMin (fun θ : ℝ => F i (Function.update v i (v i + θ • e))) 0 := by
    filter_upwards [hlim hC] with θ hθ
    simp only [zero_smul, add_zero, Function.update_eq_self]
    exact hv.2 i _ hθ
  exact hmin.hasDerivAt_eq_zero hD

/-- **A convex function on `[0, 1]` lies above its tangent at `0`**: if `φ` is convex on
`[0, 1]` with right derivative `d` at `0`, then `φ(0) + d ≤ φ(1)`. -/
theorem nmf_convex_line {φ : ℝ → ℝ} {d : ℝ} (hc : ConvexOn ℝ (Icc 0 1) φ)
    (hd : HasDerivWithinAt φ d (Ici 0) 0) : φ 0 + d ≤ φ 1 := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext θ
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩
      exact lt_of_le_of_ne h1 (Ne.symm h2)
    · intro h
      exact ⟨h.le, h.ne'⟩
  rw [hset] at ht
  have hle : ∀ᶠ θ in 𝓝[>] (0 : ℝ), slope φ 0 θ ≤ φ 1 - φ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
    have h1 := hc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 hθ.2.le) hθ.1.le (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h1
    rw [slope_def_field, sub_zero, div_le_iff₀ hθ.1]
    nlinarith
  have := le_of_tendsto ht hle
  linarith

/-- BFY, (9.2), p. 90, and p. 92 [level (a)]: **a sufficient condition: (9.2) gives a Nash
point under convexity.** If `C` is convex, each payoff is convex in its own control on `C`, and
at `v̂ ∈ Cᴺ` every one-sided directional derivative `d/dθ Fⁱ(v̂ with vⁱ = v̂ⁱ + θ(w − v̂ⁱ))` at
`θ = 0⁺` is nonnegative (in particular when (9.2) holds), then `v̂` is a Nash point. -/
theorem nmf_isNashPt_of_convex {F : Fin N → (Fin N → E) → ℝ} {C : Set E} {v : Fin N → E}
    (hC : Convex ℝ C) (hvC : ∀ i, v i ∈ C)
    (hconv : ∀ i, ConvexOn ℝ C fun w => F i (Function.update v i w))
    (d : Fin N → E → ℝ)
    (hd : ∀ i, ∀ w ∈ C, HasDerivWithinAt
      (fun θ : ℝ => F i (Function.update v i (AffineMap.lineMap (v i) w θ))) (d i w) (Ici 0) 0)
    (hd0 : ∀ i, ∀ w ∈ C, 0 ≤ d i w) : nmf_IsNashPt F C v := by
  refine ⟨hvC, fun i w hw => ?_⟩
  have hφ : ConvexOn ℝ (Icc 0 1)
      (fun θ : ℝ => F i (Function.update v i (AffineMap.lineMap (v i) w θ))) := by
    have h := (hconv i).comp_affineMap (AffineMap.lineMap (v i) w)
    refine h.subset (fun θ hθ => ?_) (convex_Icc 0 1)
    exact hC.lineMap_mem (hvC i) hw hθ
  have h := nmf_convex_line hφ (hd i w hw)
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    Function.update_eq_self] at h
  linarith [hd0 i w hw]

/-- BFY, (9.2), p. 90 [level (a)]: **the first-order system (9.2) does not give a Nash point**:
for one player with payoff `F(v) = −v²`, `v̂ = 0` satisfies (9.2) (the derivative of
`θ ↦ F(θ)` at `0` is `0`) but is not a Nash point (it is a maximum). -/
theorem nmf_foc_not_nashPt :
    HasDerivAt (fun θ : ℝ => (fun (_ : Fin 1) (v : Fin 1 → ℝ) => -(v 0) ^ 2) 0
        (Function.update (fun _ => (0 : ℝ)) 0 (0 + θ • (1 : ℝ)))) 0 0 ∧
      ¬ nmf_IsNashPt (fun (_ : Fin 1) (v : Fin 1 → ℝ) => -(v 0) ^ 2) Set.univ fun _ => 0 := by
  constructor
  · have h : (fun θ : ℝ => (fun (_ : Fin 1) (v : Fin 1 → ℝ) => -(v 0) ^ 2) 0
        (Function.update (fun _ => (0 : ℝ)) 0 (0 + θ • (1 : ℝ)))) = fun θ => -θ ^ 2 := by
      funext θ
      simp
    rw [h]
    convert (hasDerivAt_pow 2 (0 : ℝ)).neg using 1
    simp
  · rintro ⟨-, h⟩
    have := h 0 1 (Set.mem_univ _)
    norm_num at this

/-- BFY, (9.2), p. 90 [level (a)]: **existence of a Nash point by Kakutani's theorem.** If the
action set `C` is a nonempty compact convex subset of a real normed space, each payoff `Fⁱ` is
continuous and convex in the own control on `C`, then a Nash point in `Cᴺ` exists. -/
theorem nmf_nashPt_exists {F : Fin N → (Fin N → E) → ℝ} {C : Set E} (hCc : IsCompact C)
    (hCv : Convex ℝ C) (hCn : C.Nonempty) (hF : ∀ i, Continuous (F i))
    (hconv : ∀ i v, ConvexOn ℝ C fun w => F i (Function.update v i w)) :
    ∃ v, nmf_IsNashPt F C v := by
  classical
  set K : Set (Fin N → E) := Set.pi univ fun _ => C with hK
  set BR : (Fin N → E) → Set (Fin N → E) := fun v =>
    {b | ∀ i, b i ∈ C ∧ ∀ w ∈ C, F i (Function.update v i (b i)) ≤ F i (Function.update v i w)}
    with hBR
  have hupd : ∀ i (v : Fin N → E), Continuous fun w : E => Function.update v i w :=
    fun i v => continuous_const.update i continuous_id
  have hKc : IsCompact K := isCompact_univ_pi fun _ => hCc
  have hKv : Convex ℝ K := convex_pi fun _ _ => hCv
  have hKn : K.Nonempty := by
    obtain ⟨c, hc⟩ := hCn
    exact ⟨fun _ => c, fun _ _ => hc⟩
  have hne : ∀ v ∈ K, (BR v).Nonempty := by
    intro v _
    have hmin : ∀ i, ∃ w ∈ C, IsMinOn (fun w => F i (Function.update v i w)) C w := fun i =>
      hCc.exists_isMinOn hCn ((hF i).comp (hupd i v)).continuousOn
    choose b hb hbmin using hmin
    exact ⟨b, fun i => ⟨hb i, fun w hw => hbmin i hw⟩⟩
  have hconvBR : ∀ v ∈ K, Convex ℝ (BR v) := by
    intro v _ b₁ hb₁ b₂ hb₂ a₁ a₂ ha₁ ha₂ hab i
    have hm := hCv (hb₁ i).1 (hb₂ i).1 ha₁ ha₂ hab
    refine ⟨by simpa using hm, fun w hw => ?_⟩
    have hc := (hconv i v).2 (hb₁ i).1 (hb₂ i).1 ha₁ ha₂ hab
    simp only [smul_eq_mul] at hc
    have e1 := (hb₁ i).2 w hw
    have e2 := (hb₂ i).2 w hw
    simp only [Pi.add_apply, Pi.smul_apply]
    have h1 := mul_le_mul_of_nonneg_left e1 ha₁
    have h2 := mul_le_mul_of_nonneg_left e2 ha₂
    have h3 : a₁ * F i (Function.update v i w) + a₂ * F i (Function.update v i w) =
        F i (Function.update v i w) := by rw [← add_mul, hab, one_mul]
    linarith
  have hsub : ∀ v ∈ K, BR v ⊆ K := fun v _ b hb i _ => (hb i).1
  have hgraph : IsClosed (DPExtensions.SetValuedFixedPoints.graphOn K BR) := by
    have heq : DPExtensions.SetValuedFixedPoints.graphOn K BR =
        (K ×ˢ K) ∩ ⋂ i, ⋂ w ∈ C, {p : (Fin N → E) × (Fin N → E) |
          F i (Function.update p.1 i (p.2 i)) ≤ F i (Function.update p.1 i w)} := by
      ext p
      simp only [DPExtensions.SetValuedFixedPoints.graphOn, hBR, hK, Set.mem_ofPred_eq,
        mem_inter_iff, mem_prod, Set.mem_pi, mem_univ, forall_const, mem_iInter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun i => (h2 i).1⟩, fun i w hw => (h2 i).2 w hw⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun i => ⟨h2 i, h3 i⟩⟩
    rw [heq]
    refine (hKc.prod hKc).isClosed.inter (isClosed_iInter fun i => isClosed_biInter fun w _ =>
      isClosed_le ?_ ?_)
    · exact (hF i).comp (continuous_fst.update i ((continuous_apply i).comp continuous_snd))
    · exact (hF i).comp (continuous_fst.update i continuous_const)
  obtain ⟨v, hvK, hvF⟩ :=
    DPExtensions.SetValuedFixedPoints.kakutani hKc hKv hKn hne hconvBR hsub hgraph
  refine ⟨v, fun i => (hvF i).1, fun i w hw => ?_⟩
  have := (hvF i).2 w hw
  rwa [Function.update_eq_self] at this

/-- BFY, (3.8) and (9.3)–(9.4), p. 90 [level (a)]: **the envelope identity for a Nash point,
corrected.** Let `v(θ)` be a path of controls (scalar per player) with `v'(0) = v'`, and let
`fⁱ`, `gⁱ` be differentiable at `v(0)` with derivatives `f'`, `g'`. If `v(0)` satisfies player
`i`'s first-order condition (9.2) at `qⁱ`, then the Hamiltonian along the path,
`θ ↦ fⁱ(v(θ)) + (qⁱ + θq̃)·gⁱ(v(θ))`, has derivative
`q̃·gⁱ(v(0)) + Σ_{j ≠ i} ∂Lⁱ/∂vʲ · v'ʲ` at `0`: the other players' responses contribute. -/
theorem nmf_envelope {n : ℕ} {f : (Fin N → ℝ) → ℝ} {g : (Fin N → ℝ) → Fin n → ℝ}
    {f' : (Fin N → ℝ) →L[ℝ] ℝ} {g' : (Fin N → ℝ) →L[ℝ] (Fin n → ℝ)} {v : ℝ → Fin N → ℝ}
    {v' : Fin N → ℝ} (q qt : Fin n → ℝ) (i : Fin N)
    (hf : HasFDerivAt f f' (v 0)) (hg : HasFDerivAt g g' (v 0)) (hv : HasDerivAt v v' 0)
    (hfoc : f' (Pi.single i 1) + ∑ k, q k * g' (Pi.single i 1) k = 0) :
    HasDerivAt (fun θ => f (v θ) + ∑ k, (q k + θ * qt k) * g (v θ) k)
      (∑ k, qt k * g (v 0) k + ∑ j ∈ Finset.univ.erase i,
        (f' (Pi.single j 1) + ∑ k, q k * g' (Pi.single j 1) k) * v' j) 0 := by
  have hfv : HasDerivAt (fun θ => f (v θ)) (f' v') 0 := hf.comp_hasDerivAt 0 hv
  have hgv : HasDerivAt (fun θ => g (v θ)) (g' v') 0 := hg.comp_hasDerivAt 0 hv
  have hk : ∀ k, HasDerivAt (fun θ => (q k + θ * qt k) * g (v θ) k)
      (qt k * g (v 0) k + (q k + 0 * qt k) * g' v' k) 0 := by
    intro k
    have h1 : HasDerivAt (fun θ : ℝ => q k + θ * qt k) (qt k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (qt k)).const_add (q k)
    exact h1.mul (hasDerivAt_pi.1 hgv k)
  have hsum := hfv.add (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hk k)
  convert hsum using 1
  have hdec : v' = ∑ j, v' j • (Pi.single j 1 : Fin N → ℝ) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  have hf' : f' v' = ∑ j, v' j * f' (Pi.single j 1) := by
    conv_lhs => rw [hdec]
    simp [map_sum, map_smul]
  have hg' : ∀ k, g' v' k = ∑ j, v' j * g' (Pi.single j 1) k := by
    intro k
    conv_lhs => rw [hdec]
    simp [map_sum, map_smul, Finset.sum_apply]
  simp only [zero_mul, add_zero, hf', hg', Finset.sum_add_distrib]
  have htot : ∑ j, (f' (Pi.single j 1) + ∑ k, q k * g' (Pi.single j 1) k) * v' j =
      ∑ j ∈ Finset.univ.erase i, (f' (Pi.single j 1) + ∑ k, q k * g' (Pi.single j 1) k) * v' j :=
    by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hfoc, zero_mul, zero_add]
  rw [← htot]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k j => q k * (v' j * g' (Pi.single j 1) k))]
  have e1 : ∑ j, v' j * f' (Pi.single j 1) = ∑ j, f' (Pi.single j 1) * v' j :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e2 : ∑ y, ∑ x, q x * (v' y * g' (Pi.single y 1) x) =
      ∑ y, ∑ x, q x * g' (Pi.single y 1) x * v' y :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2]
  ring

/-- BFY, (3.8) with (9.3)–(9.4), p. 90 [level (a)]: **when the book's identity holds**: if, in
addition, the other players' Nash controls do not move with `qⁱ` (`v'ʲ = 0` for `j ≠ i`, as for
one population), the derivative of the Hamiltonian is `q̃·Gⁱ`, i.e. `D_{qⁱ}Hⁱ = Gⁱ`. -/
theorem nmf_envelope_of_others_fixed {n : ℕ} {f : (Fin N → ℝ) → ℝ}
    {g : (Fin N → ℝ) → Fin n → ℝ} {f' : (Fin N → ℝ) →L[ℝ] ℝ}
    {g' : (Fin N → ℝ) →L[ℝ] (Fin n → ℝ)} {v : ℝ → Fin N → ℝ} {v' : Fin N → ℝ}
    (q qt : Fin n → ℝ) (i : Fin N)
    (hf : HasFDerivAt f f' (v 0)) (hg : HasFDerivAt g g' (v 0)) (hv : HasDerivAt v v' 0)
    (hfoc : f' (Pi.single i 1) + ∑ k, q k * g' (Pi.single i 1) k = 0)
    (hfix : ∀ j, j ≠ i → v' j = 0) :
    HasDerivAt (fun θ => f (v θ) + ∑ k, (q k + θ * qt k) * g (v θ) k)
      (∑ k, qt k * g (v 0) k) 0 := by
  have h := nmf_envelope q qt i hf hg hv hfoc
  have h0 : ∑ j ∈ Finset.univ.erase i,
      (f' (Pi.single j 1) + ∑ k, q k * g' (Pi.single j 1) k) * v' j = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hfix j (Finset.ne_of_mem_erase hj), mul_zero]
  rwa [h0, add_zero] at h

/-- BFY, (9.1), p. 90 [level (a)]: the two-player scalar linear–quadratic Lagrangian
`Lⁱ(v, qⁱ) = (vⁱ)²/2 + c v⁰v¹ + qⁱ(vⁱ + e vʲ)`, `j = i + 1` the other player. -/
noncomputable def nmf_lqLag (c e : ℝ) (q : Fin 2 → ℝ) (i : Fin 2) (v : Fin 2 → ℝ) : ℝ :=
  v i ^ 2 / 2 + c * v 0 * v 1 + q i * (v i + e * v (i + 1))

/-- The candidate Nash point `v̂ⁱ = (c qʲ − qⁱ)/(1 − c²)` of the linear–quadratic Lagrangians. -/
noncomputable def nmf_lqHat (c : ℝ) (q : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (c * q (i + 1) - q i) / (1 - c ^ 2)

/-- BFY, (9.1), p. 90 [level (a)]: the linear–quadratic Lagrangian is of the form (9.1) with
`fⁱ(v) = (vⁱ)²/2 + c v⁰v¹` and `gⁱ(v) = vⁱ + e vʲ` (`n = 1`). -/
theorem nmf_lqLag_eq (c e : ℝ) (q : Fin 2 → ℝ) (i : Fin 2) (v : Fin 2 → ℝ) :
    nmf_lqLag c e q i v = nmf_lagr (fun i (v : Fin 2 → ℝ) => v i ^ 2 / 2 + c * v 0 * v 1)
      (fun i (v : Fin 2 → ℝ) (_ : Fin 1) => v i + e * v (i + 1)) i v (fun _ => q i) := by
  simp [nmf_lqLag, nmf_lagr]

/-- Player `i`'s linear–quadratic payoff as a function of the own control. -/
theorem nmf_lqLag_update (c e : ℝ) (q : Fin 2 → ℝ) (i : Fin 2) (v : Fin 2 → ℝ) (w : ℝ) :
    nmf_lqLag c e q i (Function.update v i w) =
      w ^ 2 / 2 + (c * v (i + 1) + q i) * w + q i * e * v (i + 1) := by
  fin_cases i <;> simp [nmf_lqLag] <;> ring

/-- BFY, (9.2), p. 90 [level (a)]: **the linear–quadratic Nash point is unique and explicit**:
for `c² ≠ 1`, `v` is a Nash point (actions in `ℝ`) iff `vⁱ = (c qʲ − qⁱ)/(1 − c²)`. -/
theorem nmf_lq_isNashPt_iff {c : ℝ} (hc : c ^ 2 ≠ 1) (e : ℝ) (q : Fin 2 → ℝ) (v : Fin 2 → ℝ) :
    nmf_IsNashPt (nmf_lqLag c e q) Set.univ v ↔ v = nmf_lqHat c q := by
  have h1c : (1 : ℝ) - c ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have hself : ∀ i, nmf_lqLag c e q i v =
      v i ^ 2 / 2 + (c * v (i + 1) + q i) * v i + q i * e * v (i + 1) := by
    intro i
    have := nmf_lqLag_update c e q i v (v i)
    rwa [Function.update_eq_self] at this
  have hbest : ∀ i, nmf_IsNashPt (nmf_lqLag c e q) Set.univ v →
      v i = -(c * v (i + 1) + q i) := by
    intro i hv
    have h := hv.2 i (-(c * v (i + 1) + q i)) (Set.mem_univ _)
    rw [nmf_lqLag_update, hself] at h
    nlinarith [sq_nonneg (v i + (c * v (i + 1) + q i))]
  constructor
  · intro hv
    have h0 := hbest 0 hv
    have h1 := hbest 1 hv
    simp only [show (0 : Fin 2) + 1 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl] at h0 h1
    funext i
    fin_cases i
    · simp only [nmf_lqHat, Fin.zero_eta, show (0 : Fin 2) + 1 = 1 from rfl]
      field_simp
      linear_combination h0 - c * h1
    · simp only [nmf_lqHat, Fin.mk_one, show (1 : Fin 2) + 1 = 0 from rfl]
      field_simp
      linear_combination h1 - c * h0
  · rintro rfl
    refine ⟨fun _ => Set.mem_univ _, fun i w _ => ?_⟩
    rw [nmf_lqLag_update, hself]
    have hopt : nmf_lqHat c q i = -(c * nmf_lqHat c q (i + 1) + q i) := by
      fin_cases i
      · simp only [nmf_lqHat, Fin.zero_eta, show (0 : Fin 2) + 1 = 1 from rfl,
          show (1 : Fin 2) + 1 = 0 from rfl]
        field_simp
        ring
      · simp only [nmf_lqHat, Fin.mk_one, show (1 : Fin 2) + 1 = 0 from rfl,
          show (0 : Fin 2) + 1 = 1 from rfl]
        field_simp
        ring
    rw [hopt]
    nlinarith [sq_nonneg (w + (c * nmf_lqHat c q (i + 1) + q i))]

/-- BFY, (9.2), p. 90 [level (a)]: **instance of the Kakutani existence theorem**: on every box
`[−R, R]` the linear–quadratic Lagrangians have a Nash point. -/
theorem nmf_lq_nashPt_exists_box (c e : ℝ) (q : Fin 2 → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ v, nmf_IsNashPt (nmf_lqLag c e q) (Icc (-R) R) v := by
  refine nmf_nashPt_exists isCompact_Icc (convex_Icc _ _) ⟨0, by simp [hR]⟩ (fun i => ?_)
    (fun i v => ?_)
  · unfold nmf_lqLag
    fun_prop
  · refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [nmf_lqLag_update, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- BFY, (3.8) and (9.3)–(9.4), p. 90 [level (a)]: **the book's envelope identity
`D_{qⁱ}Hⁱ = Gⁱ` fails for a Nash point.** In the linear–quadratic game with `c = 1/2`, `e = 0`,
along `q(θ) = (1 + θ, 0)` the Hamiltonian of player `0` at the Nash point is `−(8/9)(1 + θ)²`,
with derivative `−16/9` at `0`, while `G⁰ = g⁰(v̂) = v̂⁰ = −4/3`. The difference `−4/9` is the
term `∂L⁰/∂v¹ · ∂v̂¹/∂q⁰ = (c v̂⁰)(c/(1 − c²))` of `nmf_envelope`. -/
theorem nmf_envelope_fails :
    HasDerivAt (fun θ : ℝ => nmf_lqLag (1 / 2) 0 ![1 + θ, 0] 0 (nmf_lqHat (1 / 2) ![1 + θ, 0]))
      (-16 / 9) 0 ∧
    nmf_IsNashPt (nmf_lqLag (1 / 2) 0 ![1, 0]) Set.univ (nmf_lqHat (1 / 2) ![1, 0]) ∧
    nmf_lqHat (1 / 2) ![1, 0] 0 + 0 * nmf_lqHat (1 / 2) ![1, 0] 1 = -4 / 3 ∧
    (-16 / 9 : ℝ) ≠ -4 / 3 := by
  refine ⟨?_, (nmf_lq_isNashPt_iff (by norm_num) 0 _ _).2 rfl, ?_, by norm_num⟩
  · have h : (fun θ : ℝ => nmf_lqLag (1 / 2) 0 ![1 + θ, 0] 0
        (nmf_lqHat (1 / 2) ![1 + θ, 0])) = fun θ => -(8 / 9) * (1 + θ) ^ 2 := by
      funext θ
      simp only [nmf_lqLag, nmf_lqHat, show (0 : Fin 2) + 1 = 1 from rfl,
        show (1 : Fin 2) + 1 = 0 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h]
    have h1 : HasDerivAt (fun θ : ℝ => 1 + θ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 := (h1.pow 2).const_mul (-(8 / 9) : ℝ)
    convert h2 using 1
    norm_num
  · simp only [nmf_lqHat, show (0 : Fin 2) + 1 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end BFY.NashMeanField

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The system of `N` HJB–FP pairs in finite state (9.5)–(9.6), (9.17)–(9.24)

Bensoussan, Frehse and Yam (2013), Sections 9.2, 9.4 and 9.5, pp. 90–94, at level (a) in the
finite-state continuous-time setting of the tool project `FiniteStateMFG`.

**Model** (`nmf_Model`). `N` players; player `i`'s representative state jumps from `x` to `y` at
rate `Qⁱ(x, m, v)(y)`, where `v = (v¹, …, vᴺ)` are the controls of all players applied at `x` (the
book's `gⁱ(x, v(x))`: "each player sees the feedbacks of his or her opponents acting on his or her
own trajectory") and `m = (m¹, …, mᴺ)` the vector of laws; running cost `fⁱ(x, m, v)`, terminal
cost `hⁱ(x, m)`. This is the general form (9.23)–(9.24) of Section 9.5; the form (9.1)–(9.6) of
Section 9.2, with `Qⁱ(x, v)`, `fⁱ(x, v) + f₀ⁱ(x, mⁱ)` and `hⁱ(x, mⁱ)`, is `nmf_basic`
(`nmf_basic_lag`: the right side of (9.5) is `Hⁱ(x, Du) + f₀ⁱ(x, mⁱ)`).

* the Lagrangian (9.1) `Lⁱ(x, m, v, qⁱ) = fⁱ + Σ_y Qⁱ(y) qⁱ_y` (`nmf_lag`); a Nash point of the
  Lagrangians (9.2) at `q = (u¹(t), …, uᴺ(t))` (`NashPoint.nmf_IsNashPt`); the generator, the
  law (9.6)/(9.21) and the cost (9.18) of a feedback profile against flows `m(t)` (`nmf_gen`,
  `nmf_IsLaw`, `nmf_cost`); Nash equilibria of the game (9.17)–(9.18) for fixed flows
  (`nmf_IsNash`), and mean field Nash equilibria (`nmf_IsMFNash`);
* the HJB system (9.5)/(9.19) with Nash-point feedback (`nmf_IsHJB`) and the full system
  (9.5)–(9.6) (`nmf_IsSystem`);
* **verification** (9.19)–(9.22): a solution of the HJB system gives a Nash equilibrium of the
  game for the given flows (`eq_9_19`) with value `⟨m₀ⁱ, uⁱ(0)⟩` (`eq_9_22`); with the
  Fokker–Planck equations, a solution of the system is a mean field Nash equilibrium (`eq_9_5`).
  The proof applies `FiniteStateMFG.fsm_verification` to player `i`'s problem with the others'
  feedbacks frozen (`nmf_devModel`, time carried by the flow `nmf_clock`);
* the law exists and is a probability vector (`nmf_law_exists`);
* **the first-order system (9.2) is not enough** (`nmf_foc_not_nash`): with `f(v) = −v²` the
  stationary control satisfies (9.2), the HJB and FP equations hold, yet it is not a Nash
  equilibrium;
* **existence** (beyond the text): with uncontrolled jump rates and a static Nash point of the
  running costs at each state, the system (9.5)–(9.6) has a solution
  (`nmf_system_exists_uncontrolled`); in a two-state, two-player instance with actions in
  `[−1, 1]` the static Nash point comes from Kakutani's theorem (`nmf_exModel`,
  `nmf_exModel_system_exists`, `nmf_exModel_mfNash_exists`).

Departures: finite state instead of diffusions on `ℝⁿ` (`A`, `A*` and `div(Gⁱm)` become the
generator and its transpose); Nash points are genuine minimisers, not solutions of (9.2); Nash
equilibria are among feedbacks whose deviation laws exist with integrable running cost.
-/

namespace BFY.NashMeanField

open Set Filter Topology Matrix MeasureTheory

/-- BFY, (9.1), (9.23)–(9.24), pp. 90, 94 [level (a)]: finite-state data of the `N`-player
game: jump rates `Q i x m v y` of player `i`'s state (controls `v` of all players applied at `x`,
laws `m` of all players), running cost `f i x m v`, terminal cost `h i x m`. -/
structure nmf_Model (N : ℕ) (X V : Type*) [Fintype X] where
  /-- The controlled jump rates of player `i`. -/
  Q : Fin N → X → (Fin N → X → ℝ) → (Fin N → V) → X → ℝ
  /-- The running cost of player `i`. -/
  f : Fin N → X → (Fin N → X → ℝ) → (Fin N → V) → ℝ
  /-- The terminal cost of player `i`. -/
  h : Fin N → X → (Fin N → X → ℝ) → ℝ
  /-- Jump rates are nonnegative. -/
  rate_nonneg : ∀ i x m v y, x ≠ y → 0 ≤ Q i x m v y
  /-- Rows sum to zero. -/
  rate_sum : ∀ i x m v, ∑ y, Q i x m v y = 0

variable {N : ℕ} {X V : Type*} [Fintype X]

/-- The vector of controls `(v¹(t, x), …, vᴺ(t, x))` of a feedback profile at `(t, x)`. -/
def nmf_ctrl (v : Fin N → ℝ → X → V) (t : ℝ) (x : X) : Fin N → V := fun k => v k t x

/-- BFY, (9.1), p. 90 [level (a)]: the Lagrangian `Lⁱ(x, m, v, qⁱ) = fⁱ + Σ_y Qⁱ(x, m, v)(y) qⁱ_y`
(finite-state form of `fⁱ + qⁱ·gⁱ`). -/
def nmf_lag (M : nmf_Model N X V) (i : Fin N) (x : X) (m : Fin N → X → ℝ) (w : Fin N → V)
    (q : X → ℝ) : ℝ :=
  M.f i x m w + ∑ y, M.Q i x m w y * q y

/-- The generator of player `i`'s state under the feedback profile `v` against the flows `m`. -/
def nmf_gen (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ) (i : Fin N) (v : Fin N → ℝ → X → V)
    (t : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => M.Q i x (m t) (nmf_ctrl v t x) y

/-- The running cost `Σ_x p_x fⁱ(x, m(t), v(t, x))` of player `i`. -/
def nmf_runCost (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) (t : ℝ) : ℝ :=
  ∑ x, p t x * M.f i x (m t) (nmf_ctrl v t x)

/-- BFY, (9.18), p. 93 [level (a)]: player `i`'s cost of the profile `v` with state law `p`
against the flows `m`: `∫₀ᵀ Σ_x p_x fⁱ dt + Σ_x p_x(T) hⁱ(x, m(T))`. -/
noncomputable def nmf_cost (M : nmf_Model N X V) (T : ℝ) (m : ℝ → Fin N → X → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, nmf_runCost M m i v p t) + ∑ x, p T x * M.h i x (m T)

/-- BFY, (9.6), (9.9), (9.21), pp. 90–94 [level (a)]: `p` is the law of player `i`'s state under
the profile `v` against the flows `m`, from `m₀`: `ṗ = p A(t)`, `p(0) = m₀`, `p ≥ 0`. -/
def nmf_IsLaw (M : nmf_Model N X V) (T : ℝ) (m₀ : X → ℝ) (m : ℝ → Fin N → X → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) : Prop :=
  p 0 = m₀ ∧ BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField (nmf_gen M m i v)) T p ∧
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ p t x

/-- BFY, (9.17)–(9.18), p. 93 [level (a)]: `v̂` is a **Nash equilibrium of the game for the
flows `m`**: no player `i` lowers the cost (9.18) by a unilateral deviation `w` (among feedbacks
with a law and integrable running cost). -/
def nmf_IsNash (M : nmf_Model N X V) (T : ℝ) (m₀ : Fin N → X → ℝ) (m : ℝ → Fin N → X → ℝ)
    (vh : Fin N → ℝ → X → V) : Prop :=
  ∀ i (w : ℝ → X → V) (ph p : ℝ → X → ℝ), nmf_IsLaw M T (m₀ i) m i vh ph →
    nmf_IsLaw M T (m₀ i) m i (Function.update vh i w) p →
    IntervalIntegrable (nmf_runCost M m i vh ph) volume 0 T →
    IntervalIntegrable (nmf_runCost M m i (Function.update vh i w) p) volume 0 T →
    nmf_cost M T m i vh ph ≤ nmf_cost M T m i (Function.update vh i w) p

/-- BFY, (9.19)–(9.21), pp. 93–94 [level (a)]: a **mean field Nash equilibrium**: `v̂` is a Nash
equilibrium of the game for the flows `m`, and each `mⁱ` is the law of player `i` under `v̂`. -/
def nmf_IsMFNash (M : nmf_Model N X V) (T : ℝ) (m₀ : Fin N → X → ℝ) (vh : Fin N → ℝ → X → V)
    (m : ℝ → Fin N → X → ℝ) : Prop :=
  (∀ i, nmf_IsLaw M T (m₀ i) m i vh (fun t => m t i)) ∧ nmf_IsNash M T m₀ m vh

/-- BFY, (9.5), (9.19), (9.23), pp. 90–94 [level (a)]: the **HJB system** for the flows `m`:
at every `(t, x)` the controls `v̂(t, x)` are a Nash point of the Lagrangians at
`q = (u¹(t), …, uᴺ(t))`, and `−u̇ⁱ = Lⁱ(x, m(t), v̂(t, x), uⁱ(t))` (`= Hⁱ(x, m, Du)`),
`uⁱ(T) = hⁱ(·, m(T))`. -/
def nmf_IsHJB (M : nmf_Model N X V) (T : ℝ) (m : ℝ → Fin N → X → ℝ) (u : Fin N → ℝ → X → ℝ)
    (vh : Fin N → ℝ → X → V) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x, nmf_IsNashPt (fun i w => nmf_lag M i x (m t) w (u i t)) Set.univ
      (nmf_ctrl vh t x)) ∧
    (∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u i)
      (fun x => -nmf_lag M i x (m t) (nmf_ctrl vh t x) (u i t)) (Icc 0 T) t) ∧
    ∀ i x, u i T x = M.h i x (m T)

/-- BFY, (9.5)–(9.6), (9.23)–(9.24), pp. 90, 94 [level (a)]: the **system of `N` HJB–FP pairs**:
the HJB system for the flows `m`, and each `mⁱ` the law of player `i` under `v̂` from `m₀ⁱ`. -/
def nmf_IsSystem (M : nmf_Model N X V) (T : ℝ) (m₀ : Fin N → X → ℝ) (u : Fin N → ℝ → X → ℝ)
    (m : ℝ → Fin N → X → ℝ) (vh : Fin N → ℝ → X → V) : Prop :=
  nmf_IsHJB M T m u vh ∧ ∀ i, nmf_IsLaw M T (m₀ i) m i vh (fun t => m t i)

/-- The flow `t ↦ (t, …, t)`, which carries time into the `m` argument of a
`FiniteStateMFG.fsm_Model`. -/
def nmf_clock : ℝ → X → ℝ := fun t _ => t

/-- Player `i`'s control problem with the other players' feedbacks `v̂` and the flows `m` frozen,
as a `FiniteStateMFG.fsm_Model` whose population argument carries time (`nmf_clock`). -/
def nmf_devModel (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ) (vh : Fin N → ℝ → X → V)
    (i : Fin N) : BFY.FiniteStateMFG.fsm_Model X V where
  Q x μ a y := M.Q i x (m (μ x)) (Function.update (nmf_ctrl vh (μ x) x) i a) y
  f x μ a := M.f i x (m (μ x)) (Function.update (nmf_ctrl vh (μ x) x) i a)
  h x μ := M.h i x (m (μ x))
  rate_nonneg x _ _ y hxy := M.rate_nonneg i x _ _ y hxy
  rate_sum x _ _ := M.rate_sum i x _ _

omit [Fintype X] in
/-- The controls of a unilateral deviation:
`(v̂ with vⁱ = w)(t, x) = v̂(t, x) with vⁱ = w(t, x)`. -/
theorem nmf_ctrl_update [DecidableEq (Fin N)] (vh : Fin N → ℝ → X → V) (i : Fin N)
    (w : ℝ → X → V) (t : ℝ) (x : X) :
    nmf_ctrl (Function.update vh i w) t x = Function.update (nmf_ctrl vh t x) i (w t x) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [nmf_ctrl]
  · simp [nmf_ctrl, Function.update_of_ne hk]

/-- The generator of the deviation model is that of the deviation profile. -/
theorem nmf_devModel_gen (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ)
    (vh : Fin N → ℝ → X → V) (i : Fin N) (w : ℝ → X → V) :
    BFY.FiniteStateMFG.fsm_genPath (nmf_devModel M m vh i) nmf_clock w =
      nmf_gen M m i (Function.update vh i w) := by
  classical
  funext t
  ext x y
  simp [BFY.FiniteStateMFG.fsm_genPath, BFY.FiniteStateMFG.fsm_gen, nmf_gen, nmf_devModel,
    nmf_clock, nmf_ctrl_update]

/-- The running cost of the deviation model is that of the deviation profile. -/
theorem nmf_devModel_runCost (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ)
    (vh : Fin N → ℝ → X → V) (i : Fin N) (w : ℝ → X → V) (p : ℝ → X → ℝ) :
    BFY.FiniteStateMFG.fsm_runCost (nmf_devModel M m vh i) nmf_clock w p =
      nmf_runCost M m i (Function.update vh i w) p := by
  classical
  funext t
  simp [BFY.FiniteStateMFG.fsm_runCost, nmf_runCost, nmf_devModel, nmf_clock, nmf_ctrl_update]

/-- The cost of the deviation model is the cost (9.18) of the deviation profile. -/
theorem nmf_devModel_cost (M : nmf_Model N X V) (T : ℝ) (m : ℝ → Fin N → X → ℝ)
    (vh : Fin N → ℝ → X → V) (i : Fin N) (w : ℝ → X → V) (p : ℝ → X → ℝ) :
    BFY.FiniteStateMFG.fsm_cost (nmf_devModel M m vh i) T nmf_clock w p =
      nmf_cost M T m i (Function.update vh i w) p := by
  rw [BFY.FiniteStateMFG.fsm_cost, nmf_devModel_runCost, nmf_cost]
  rfl

/-- The Lagrangian of the deviation model is player `i`'s Lagrangian at the deviation. -/
theorem nmf_devModel_lag (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ)
    (vh : Fin N → ℝ → X → V) (i : Fin N) (x : X) (t : ℝ) (a : V) (q : X → ℝ) :
    BFY.FiniteStateMFG.fsm_lag (nmf_devModel M m vh i) x (nmf_clock t) a q =
      nmf_lag M i x (m t) (Function.update (nmf_ctrl vh t x) i a) q := rfl

/-- BFY, (9.19), pp. 93–94 [level (a)]: **verification: the HJB system gives a Nash
equilibrium** of the game (9.17)–(9.18) for the flows `m`. -/
theorem eq_9_19 (M : nmf_Model N X V) {T : ℝ} (hT : 0 ≤ T) (m₀ : Fin N → X → ℝ)
    {m : ℝ → Fin N → X → ℝ} {u : Fin N → ℝ → X → ℝ} {vh : Fin N → ℝ → X → V}
    (hhjb : nmf_IsHJB M T m u vh) : nmf_IsNash M T m₀ m vh := by
  classical
  intro i w ph p hph hp hiph hip
  have hself : ∀ t x, Function.update (nmf_ctrl vh t x) i (vh i t x) = nmf_ctrl vh t x :=
    fun t x => Function.update_eq_self i _
  have hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt (u i) (fun x => -BFY.FiniteStateMFG.fsm_lag
      (nmf_devModel M m vh i) x (nmf_clock t) (vh i t x) (u i t)) (Icc 0 T) t := by
    intro t ht
    simp only [nmf_devModel_lag, hself]
    exact hhjb.2.1 i t ht
  have hmin : ∀ t ∈ Icc 0 T, ∀ x a,
      BFY.FiniteStateMFG.fsm_lag (nmf_devModel M m vh i) x (nmf_clock t) (vh i t x) (u i t) ≤
        BFY.FiniteStateMFG.fsm_lag (nmf_devModel M m vh i) x (nmf_clock t) a (u i t) := by
    intro t ht x a
    simp only [nmf_devModel_lag, hself]
    exact (hhjb.1 t ht x).2 i a (Set.mem_univ _)
  have huT : ∀ x, u i T x = (nmf_devModel M m vh i).h x (nmf_clock T) := hhjb.2.2 i
  have hvh : Function.update vh i (vh i) = vh := Function.update_eq_self i vh
  have hpw : BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField
      (BFY.FiniteStateMFG.fsm_genPath (nmf_devModel M m vh i) nmf_clock w)) T p := by
    rw [nmf_devModel_gen]
    exact hp.2.1
  have hph' : BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField
      (BFY.FiniteStateMFG.fsm_genPath (nmf_devModel M m vh i) nmf_clock (vh i))) T ph := by
    rw [nmf_devModel_gen, hvh]
    exact hph.2.1
  have hle := BFY.FiniteStateMFG.fsm_verification (nmf_devModel M m vh i) hT hu hmin huT hpw
    hp.2.2 (by rw [nmf_devModel_runCost]; exact hip)
  have heq := BFY.FiniteStateMFG.fsm_verification_eq (nmf_devModel M m vh i) hT hu huT hph'
    (by rw [nmf_devModel_runCost, hvh]; exact hiph)
  rw [nmf_devModel_cost] at hle heq
  rw [hvh] at heq
  rw [heq, hph.1, ← hp.1]
  exact hle

/-- BFY, (9.22), p. 94 [level (a)]: **the equilibrium value**: if `u` solves the HJB system and
`p̂` is the law of player `i` under `v̂` from `m₀ⁱ` with integrable running cost, then
`Jⁱ(v̂, m) = ⟨m₀ⁱ, uⁱ(0)⟩`. -/
theorem eq_9_22 (M : nmf_Model N X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ}
    {m : ℝ → Fin N → X → ℝ} {u : Fin N → ℝ → X → ℝ} {vh : Fin N → ℝ → X → V}
    (hhjb : nmf_IsHJB M T m u vh) (i : Fin N) {ph : ℝ → X → ℝ}
    (hph : nmf_IsLaw M T m₀ m i vh ph)
    (hint : IntervalIntegrable (nmf_runCost M m i vh ph) volume 0 T) :
    nmf_cost M T m i vh ph = m₀ ⬝ᵥ u i 0 := by
  classical
  have hself : ∀ t x, Function.update (nmf_ctrl vh t x) i (vh i t x) = nmf_ctrl vh t x :=
    fun t x => Function.update_eq_self i _
  have hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt (u i) (fun x => -BFY.FiniteStateMFG.fsm_lag
      (nmf_devModel M m vh i) x (nmf_clock t) (vh i t x) (u i t)) (Icc 0 T) t := by
    intro t ht
    simp only [nmf_devModel_lag, hself]
    exact hhjb.2.1 i t ht
  have hvh : Function.update vh i (vh i) = vh := Function.update_eq_self i vh
  have hph' : BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField
      (BFY.FiniteStateMFG.fsm_genPath (nmf_devModel M m vh i) nmf_clock (vh i))) T ph := by
    rw [nmf_devModel_gen, hvh]
    exact hph.2.1
  have heq := BFY.FiniteStateMFG.fsm_verification_eq (nmf_devModel M m vh i) hT hu (hhjb.2.2 i)
    hph' (by rw [nmf_devModel_runCost, hvh]; exact hint)
  rw [nmf_devModel_cost, hvh] at heq
  rw [heq, hph.1]

/-- BFY, (9.5)–(9.6) and (9.19)–(9.22), pp. 90–94 [level (a)]: **a solution of the system of
HJB–FP pairs is a mean field Nash equilibrium**: `v̂` is a Nash equilibrium of the game for the
flows `m`, and each `mⁱ` is the law of player `i` under `v̂`. -/
theorem eq_9_5 (M : nmf_Model N X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin N → X → ℝ}
    {u : Fin N → ℝ → X → ℝ} {m : ℝ → Fin N → X → ℝ} {vh : Fin N → ℝ → X → V}
    (hs : nmf_IsSystem M T m₀ u m vh) : nmf_IsMFNash M T m₀ vh m :=
  ⟨hs.2, eq_9_19 M hT m₀ hs.1⟩

/-- BFY, (9.6), (9.21), pp. 90, 94 [level (a)]: **the Fokker–Planck equation is well posed in
finite state**: for a profile whose jump rates are continuous in time, player `i`'s law from a
probability vector `m₀` exists and stays a probability vector. -/
theorem nmf_law_exists (M : nmf_Model N X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ}
    (hm₀ : SargentStachurski.ContinuousTime.IsDistribution m₀) (m : ℝ → Fin N → X → ℝ)
    (i : Fin N) (v : Fin N → ℝ → X → V)
    (hc : ∀ x y, ContinuousOn (fun t => M.Q i x (m t) (nmf_ctrl v t x) y) (Icc 0 T)) :
    ∃ p, nmf_IsLaw M T m₀ m i v p ∧
      ∀ t ∈ Icc 0 T, SargentStachurski.ContinuousTime.IsDistribution (p t) := by
  classical
  have hself : ∀ t x, Function.update (nmf_ctrl v t x) i (v i t x) = nmf_ctrl v t x :=
    fun t x => Function.update_eq_self i _
  have hv : Function.update v i (v i) = v := Function.update_eq_self i v
  obtain ⟨p, hp, hd⟩ := BFY.FiniteStateMFG.fsm_law_exists (nmf_devModel M m v i) hT hm₀
    (mbar := nmf_clock) (v := v i) (fun x y => by
      simp only [nmf_devModel, nmf_clock, hself]
      exact hc x y)
  refine ⟨p, ⟨hp.1, ?_, hp.2.2⟩, hd⟩
  have h := hp.2.1
  rw [nmf_devModel_gen, hv] at h
  exact h

/-- BFY, (9.1)–(9.6), pp. 90 [level (a)]: the **model of Section 9.2** as an `nmf_Model`:
jump rates `Qⁱ(x, v)` (the drift `gⁱ(x, v)`), running cost `fⁱ(x, v) + f₀ⁱ(x, mⁱ)`, terminal
cost `hⁱ(x, mⁱ)`. -/
def nmf_basic (Q : Fin N → X → (Fin N → V) → X → ℝ) (f : Fin N → X → (Fin N → V) → ℝ)
    (f₀ h : Fin N → X → (X → ℝ) → ℝ) (hQ0 : ∀ i x v y, x ≠ y → 0 ≤ Q i x v y)
    (hQs : ∀ i x v, ∑ y, Q i x v y = 0) : nmf_Model N X V where
  Q i x _ v y := Q i x v y
  f i x m v := f i x v + f₀ i x (m i)
  h i x m := h i x (m i)
  rate_nonneg i x _ v y hxy := hQ0 i x v y hxy
  rate_sum i x _ v := hQs i x v

/-- BFY, (9.3) and (9.5), p. 90 [level (a)]: in the model of Section 9.2 the Lagrangian is
`Lⁱ(x, v, qⁱ) + f₀ⁱ(x, mⁱ)`, so the HJB equation of `nmf_IsHJB` is (9.5):
`−u̇ⁱ = Hⁱ(x, Du) + f₀ⁱ(x, mⁱ(t))`, and its Nash points are those of the `Lⁱ` alone. -/
theorem nmf_basic_lag (Q : Fin N → X → (Fin N → V) → X → ℝ) (f : Fin N → X → (Fin N → V) → ℝ)
    (f₀ h : Fin N → X → (X → ℝ) → ℝ) (hQ0 : ∀ i x v y, x ≠ y → 0 ≤ Q i x v y)
    (hQs : ∀ i x v, ∑ y, Q i x v y = 0) (i : Fin N) (x : X) (m : Fin N → X → ℝ)
    (w : Fin N → V) (q : X → ℝ) :
    nmf_lag (nmf_basic Q f f₀ h hQ0 hQs) i x m w q =
      (f i x w + ∑ y, Q i x w y * q y) + f₀ i x (m i) := by
  simp only [nmf_lag, nmf_basic]
  ring

/-- The running cost `f(v) = −v²` of the counterexample `nmf_ceModel`. -/
def nmf_ceF : Fin 1 → Unit → (Fin 1 → ℝ) → ℝ := fun _ _ v => -(v 0) ^ 2

/-- BFY, (9.2), (9.17)–(9.20), pp. 90–94 [level (a)]: **the first-order system (9.2) does not
give a Nash equilibrium.** One player, one state, actions in `ℝ`, no jumps, running cost
`f(v) = −v²`, no `f₀`, no terminal cost (`nmf_ceModel`). The control `v̂ = 0` solves (9.2),
`u = 0` solves the backward equation (9.5) with it, `m = 1` is the law (9.6); but for `T > 0`
the deviation `w = 1` lowers the cost from `0` to `−T`, so `v̂` is not a Nash equilibrium. -/
def nmf_ceModel : nmf_Model 1 Unit ℝ :=
  nmf_basic (fun _ _ _ _ => 0) nmf_ceF (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => by simp)

/-- BFY, (9.2) and p. 92 [level (a)]: **first-order conditions without a Nash equilibrium** in
`nmf_ceModel` (see there). -/
theorem nmf_foc_not_nash {T : ℝ} (hT : 0 < T) :
    (∀ t x, HasDerivAt (fun a => nmf_lag nmf_ceModel 0 x (fun _ _ => 1)
        (Function.update (nmf_ctrl (fun _ _ _ => (0 : ℝ)) t x) 0 a) 0) 0 0) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun _ (_ : Unit) => (0 : ℝ))
      (fun x => -nmf_lag nmf_ceModel 0 x (fun _ _ => 1)
        (nmf_ctrl (fun _ _ _ => (0 : ℝ)) t x) 0) (Icc 0 T) t) ∧
    nmf_IsLaw nmf_ceModel T (fun _ => 1) (fun _ _ _ => 1) 0 (fun _ _ _ => 0) (fun _ _ => 1) ∧
    ¬ nmf_IsNash nmf_ceModel T (fun _ _ => 1) (fun _ _ _ => 1) (fun _ _ _ => 0) := by
  have hlag : ∀ x m (w : Fin 1 → ℝ) (q : Unit → ℝ), nmf_lag nmf_ceModel 0 x m w q = -(w 0) ^ 2 := by
    intro x m w q
    simp [nmf_lag, nmf_ceModel, nmf_basic, nmf_ceF]
  have hlaw : ∀ v : Fin 1 → ℝ → Unit → ℝ,
      nmf_IsLaw nmf_ceModel T (fun _ => 1) (fun _ _ _ => 1) 0 v (fun _ _ => 1) := by
    intro v
    refine ⟨rfl, fun t _ => ?_, fun _ _ _ => zero_le_one⟩
    have h0 : BFY.FiniteStateMFG.fsm_fpField (nmf_gen nmf_ceModel (fun _ _ _ => 1) 0 v) t
        (fun _ => 1) = 0 := by
      funext x
      simp [BFY.FiniteStateMFG.fsm_fpField, nmf_gen, nmf_ceModel, nmf_basic, vecMul,
        dotProduct]
    rw [h0]
    exact hasDerivWithinAt_const _ _ _
  refine ⟨fun t x => ?_, fun t _ => ?_, hlaw _, fun hN => ?_⟩
  · simp only [hlag, Function.update_self]
    convert (hasDerivAt_pow 2 (0 : ℝ)).neg using 1
    simp
  · have h : (fun x => -nmf_lag nmf_ceModel 0 x (fun _ _ => 1)
        (nmf_ctrl (fun _ _ _ => (0 : ℝ)) t x) 0) = fun _ => 0 := by
      funext x
      simp [hlag, nmf_ctrl]
    rw [h]
    exact hasDerivWithinAt_const _ _ _
  · have hrun : ∀ v : Fin 1 → ℝ → Unit → ℝ, nmf_runCost nmf_ceModel (fun _ _ _ => 1) 0 v
        (fun _ _ => 1) = fun t => -(v 0 t ()) ^ 2 := by
      intro v
      funext t
      simp [nmf_runCost, nmf_ceModel, nmf_basic, nmf_ctrl, nmf_ceF]
    have h := hN 0 (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (hlaw _) (hlaw _)
      (by rw [hrun]; exact intervalIntegrable_const)
      (by rw [hrun]; simp only [Function.update_self]; exact intervalIntegrable_const)
    simp only [nmf_cost, hrun, Function.update_self] at h
    simp [nmf_ceModel, nmf_basic] at h
    linarith

/-- BFY, (9.5)–(9.6), pp. 90 [level (a)], beyond the text: **existence with uncontrolled
dynamics.** In the model of Section 9.2, if the jump rates do not depend on the controls
(`Qⁱ(x, v)(y) = Rⁱ(x, y)`), the running costs `fⁱ(x, ·)` have a Nash point at every state, and
`f₀ⁱ(x, ·)` is continuous, then for probability vectors `m₀ⁱ` the system (9.5)–(9.6) has a
solution. (The Nash point of the Lagrangians then does not depend on `q`.) -/
theorem nmf_system_exists_uncontrolled (Q : Fin N → X → (Fin N → V) → X → ℝ)
    (f : Fin N → X → (Fin N → V) → ℝ) (f₀ h : Fin N → X → (X → ℝ) → ℝ)
    (hQ0 : ∀ i x v y, x ≠ y → 0 ≤ Q i x v y) (hQs : ∀ i x v, ∑ y, Q i x v y = 0)
    (R : Fin N → X → X → ℝ) (hQR : ∀ i x v y, Q i x v y = R i x y)
    (hnash : ∀ x, ∃ w, nmf_IsNashPt (fun i w => f i x w) Set.univ w)
    (hf₀ : ∀ i x, Continuous (f₀ i x)) {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin N → X → ℝ}
    (hm₀ : ∀ i, SargentStachurski.ContinuousTime.IsDistribution (m₀ i)) :
    ∃ u m vh, nmf_IsSystem (nmf_basic Q f f₀ h hQ0 hQs) T m₀ u m vh ∧
      ∀ i t x, vh i t x = vh i 0 x := by
  choose ws hws using hnash
  set A : Fin N → ℝ → Matrix X X ℝ := fun i _ => Matrix.of (R i) with hA
  have hAc : ∀ i x y, ContinuousOn (fun t => A i t x y) (Icc 0 T) := fun _ _ _ =>
    continuousOn_const
  have hAint : ∀ i, ∀ t ∈ Icc 0 T, SargentStachurski.ContinuousTime.IsIntensity (A i t) := by
    intro i t _
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · simp only [hA, Matrix.of_apply, ← hQR i x (ws x) y]
      exact hQ0 i x _ y hxy
    · simp only [hA, Matrix.of_apply, ← hQR i x (ws x)]
      exact hQs i x _
  have hm : ∀ i, ∃ p : ℝ → X → ℝ, p 0 = m₀ i ∧
      BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField (A i)) T p :=
    fun i => BFY.FiniteStateMFG.fsm_fp_exists hT (hAc i) (m₀ i)
  choose p hp0 hpsol using hm
  have hpd : ∀ i, ∀ t ∈ Icc 0 T, SargentStachurski.ContinuousTime.IsDistribution (p i t) :=
    fun i => BFY.FiniteStateMFG.fsm_fp_isDistribution hT (hAint i) (hAc i) (hpsol i)
      (by rw [hp0]; exact hm₀ i)
  have hc : ∀ i x, ContinuousOn (fun t => f i x (ws x) + f₀ i x (p i t)) (Icc 0 T) :=
    fun i x => continuousOn_const.add ((hf₀ i x).comp_continuousOn (hpsol i).continuousOn)
  have hu : ∀ i, ∃ u : ℝ → X → ℝ, u T = (fun x => h i x (p i T)) ∧
      BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_bwField (A i)
        (fun t x => f i x (ws x) + f₀ i x (p i t))) T u :=
    fun i => BFY.FiniteStateMFG.fsm_bw_exists hT (hAc i) (hc i) _
  choose u huT husol using hu
  set vh : Fin N → ℝ → X → V := fun i _ x => ws x i with hvh
  have hctrl : ∀ t x, nmf_ctrl vh t x = ws x := fun _ _ => rfl
  have hgen : ∀ i, nmf_gen (nmf_basic Q f f₀ h hQ0 hQs) (fun t k => p k t) i vh = A i := by
    intro i
    funext t
    ext x y
    simp [nmf_gen, nmf_basic, hA, hQR]
  refine ⟨u, fun t k => p k t, vh, ⟨⟨fun t _ x => ⟨fun _ => Set.mem_univ _, fun i a _ => ?_⟩,
    fun i t ht => ?_, fun i x => ?_⟩, fun i => ⟨hp0 i, ?_, fun t ht x => (hpd i t ht).nonneg x⟩⟩,
    fun _ _ _ => rfl⟩
  · simp only [nmf_basic_lag, hctrl, hQR]
    have := (hws x).2 i a (Set.mem_univ _)
    linarith
  · have h := husol i t ht
    convert h using 1
    funext x
    simp only [nmf_basic_lag, hctrl, BFY.FiniteStateMFG.fsm_bwField, hA, hQR, Pi.neg_apply,
      Pi.add_apply, mulVec, dotProduct, Matrix.of_apply]
    ring
  · rw [huT i]
    rfl
  · rw [hgen]
    exact hpsol i

/-- Lifting a Nash point in `Cᴺ` of payoffs on `Eᴺ` to the action type `C` (a subtype). -/
theorem nmf_isNashPt_subtype {E : Type*} {F : Fin N → (Fin N → E) → ℝ} {C : Set E}
    {v : Fin N → E} (hv : nmf_IsNashPt F C v) :
    nmf_IsNashPt (fun i (w : Fin N → C) => F i fun k => (w k : E)) Set.univ
      (fun k => ⟨v k, hv.1 k⟩) := by
  classical
  refine ⟨fun _ => Set.mem_univ _, fun i a _ => ?_⟩
  have h : (fun k => ((Function.update (fun k => (⟨v k, hv.1 k⟩ : C)) i a k : C) : E)) =
      Function.update v i (a : E) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  simp only [h]
  exact hv.2 i a a.2

/-- The jump rates of the example `nmf_exModel`: switching at rate one. -/
def nmf_exQ : Fin 2 → Fin 2 → (Fin 2 → Icc (-1 : ℝ) 1) → Fin 2 → ℝ :=
  fun _ x _ y => if x = y then -1 else 1

/-- The running cost of the example `nmf_exModel`. -/
noncomputable def nmf_exF : Fin 2 → Fin 2 → (Fin 2 → Icc (-1 : ℝ) 1) → ℝ :=
  fun i x w => nmf_lqLag (1 / 2) 1 (fun _ => ((x : ℕ) : ℝ)) i fun k => (w k : ℝ)

/-- The example: two players, two states switching at rate one regardless of the controls,
actions in `[−1, 1]`, running cost the linear–quadratic Lagrangian `nmf_lqLag (1/2) 1` with
`qⁱ = x` (state-dependent), a congestion cost `f₀ⁱ(x, mⁱ) = mⁱ_x`, no terminal cost. -/
noncomputable def nmf_exModel : nmf_Model 2 (Fin 2) (Icc (-1 : ℝ) 1) :=
  nmf_basic nmf_exQ nmf_exF (fun _ x μ => μ x) (fun _ _ _ => 0)
    (fun _ x _ y hxy => by simp [nmf_exQ, hxy])
    (fun _ x _ => by fin_cases x <;> simp [nmf_exQ, Fin.sum_univ_two])

/-- BFY, (9.5)–(9.6), p. 90 [level (a)]: **non-vacuity: the system has a solution in the
example**, for every horizon and initial probability vectors; the static Nash point of the
running costs comes from Kakutani's theorem (`nmf_lq_nashPt_exists_box`). -/
theorem nmf_exModel_system_exists {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → Fin 2 → ℝ}
    (hm₀ : ∀ i, SargentStachurski.ContinuousTime.IsDistribution (m₀ i)) :
    ∃ u m vh, nmf_IsSystem nmf_exModel T m₀ u m vh ∧ ∀ i t x, vh i t x = vh i 0 x := by
  refine nmf_system_exists_uncontrolled _ _ _ _ _ _ (fun _ x y => if x = y then -1 else 1)
    (fun _ _ _ _ => rfl) (fun x => ?_) (fun _ x => continuous_apply x) hT hm₀
  obtain ⟨v, hv⟩ := nmf_lq_nashPt_exists_box (1 / 2) 1 (fun _ => ((x : ℕ) : ℝ)) zero_le_one
  exact ⟨_, nmf_isNashPt_subtype hv⟩

/-- BFY, (9.19)–(9.22), pp. 93–94 [level (a)]: **non-vacuity: a mean field Nash equilibrium
exists in the example** (`eq_9_5` applied to `nmf_exModel_system_exists`). -/
theorem nmf_exModel_mfNash_exists {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → Fin 2 → ℝ}
    (hm₀ : ∀ i, SargentStachurski.ContinuousTime.IsDistribution (m₀ i)) :
    ∃ vh m, nmf_IsMFNash nmf_exModel T m₀ vh m := by
  obtain ⟨u, m, vh, hs, -⟩ := nmf_exModel_system_exists hT hm₀
  exact ⟨vh, m, eq_9_5 nmf_exModel hT hs⟩

end BFY.NashMeanField

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The dual game: players controlling laws (9.7)–(9.16)

Bensoussan, Frehse and Yam (2013), Section 9.3, pp. 91–93, at level (a) in finite state, for
the model of Section 9.2 (`FiniteState.nmf_basic`). Player `i` chooses a feedback `vⁱ`; the
law `pⁱ` of his or her representative state solves (9.9) (`nmf_IsDualLaw`, generator
`nmf_dualGen`), and the cost (9.10) is
`Jⁱ(v) = ∫₀ᵀ (Σ_x pⁱ_x fⁱ(x, v) + Φⁱ(pⁱ(t))) dt + Ψⁱ(pⁱ(T))` (`nmf_dualCost`), where (9.7)–(9.8)
`f₀ⁱ = ∂Φⁱ/∂m`, `hⁱ = ∂Ψⁱ/∂m`.

* **The Gâteaux derivative** (9.11)–(9.14), scalar own control: with `m̃` the solution of the
  linearised equation (9.12) **with `m̃(0) = 0`** (`nmf_IsLinFP`) and `u` the solution of the
  adjoint equation (9.13), the expression (9.11) (`nmf_gateaux`) equals
  `∫₀ᵀ Σ_x pⁱ_x ∂Lⁱ/∂vⁱ(x, v, uⁱ) ṽⁱ_x dt` (`eq_9_14`), by the duality of the forward and
  backward equations. The linearised equation is solvable (`nmf_linFP_exists`).
* **The printed initial condition of (9.12) is wrong** (`nmf_eq_9_12_printed`): with
  `m̃(0) = m₀ⁱ` the expression (9.11) is `T ≠ 0` in a direction `ṽ = 0`, where the derivative
  is `0`.
* **First-order condition** (p. 92): if the Gâteaux expression vanishes in every continuous
  direction, then `pⁱ_x ∂Lⁱ/∂vⁱ(x, v̂, uⁱ) = 0`, i.e. (9.2) holds wherever the law charges the
  state (`nmf_dual_foc`, from `FiniteStateMFG.eq_4_7`).
* **"Hence v̂ is a Nash equilibrium" needs more than (9.2).** The book derives only the
  first-order condition. It does not suffice: in `FiniteState.nmf_ceModel` the stationary
  control is not a Nash equilibrium of the dual game (`nmf_foc_not_dualNash`). A sufficient
  condition (`nmf_dual_nash`): `v̂` comes from a solution of the system (9.5)–(9.6) whose
  controls are genuine Nash points, and `Φⁱ`, `Ψⁱ` are convex with `f₀ⁱ`, `hⁱ` as gradients
  (`nmf_IsSubgrad`, which follows from convexity and (9.7) by `nmf_isSubgrad_of_convex`). The
  proof compares with the game for fixed flows (`FiniteState.eq_9_19`).
* **Non-vacuity** (`nmf_exModel_dualNash`): in the two-state example, with the congestion
  potential `Φⁱ(m) = Σ_x m_x²/2` (`nmf_quadPot`, whose gradient is the congestion cost
  `f₀ⁱ(x, m) = m_x`), a Nash equilibrium of the dual game exists.

Departures: finite state; the Gâteaux derivative of (9.11) is taken as the expression (9.11),
as in `FiniteStateMFG` (differentiability of the law in the control is not proved); the
probabilistic interpretation (9.15)–(9.16) is not formalised (no path measures here).
-/

namespace BFY.NashMeanField

open Set Filter Topology Matrix MeasureTheory

variable {N : ℕ} {X V : Type*} [Fintype X]

/-- BFY, (9.9), p. 91 [level (a)]: the generator of player `i`'s state under the profile `v`. -/
def nmf_dualGen (Q : Fin N → X → (Fin N → V) → X → ℝ) (i : Fin N) (v : Fin N → ℝ → X → V)
    (t : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => Q i x (nmf_ctrl v t x) y

/-- BFY, (9.9), p. 91 [level (a)]: `p` is the law of player `i`'s state under `v` from `m₀`. -/
def nmf_IsDualLaw (Q : Fin N → X → (Fin N → V) → X → ℝ) (T : ℝ) (m₀ : X → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) : Prop :=
  p 0 = m₀ ∧ BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField (nmf_dualGen Q i v)) T p ∧
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ p t x

/-- The running integrand `Σ_x p_x fⁱ(x, v) + Φⁱ(p)` of (9.10). -/
def nmf_dualRun (f : Fin N → X → (Fin N → V) → ℝ) (Φ : Fin N → (X → ℝ) → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) (t : ℝ) : ℝ :=
  ∑ x, p t x * f i x (nmf_ctrl v t x) + Φ i (p t)

/-- BFY, (9.10), p. 91 [level (a)]: player `i`'s cost in the dual game,
`∫₀ᵀ (Σ_x p_x fⁱ(x, v) + Φⁱ(p)) dt + Ψⁱ(p(T))`. -/
noncomputable def nmf_dualCost (f : Fin N → X → (Fin N → V) → ℝ) (Φ Ψ : Fin N → (X → ℝ) → ℝ)
    (T : ℝ) (i : Fin N) (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, nmf_dualRun f Φ i v p t) + Ψ i (p T)

/-- The forcing `r_y = Σ_x p_x ∂Qⁱ(x, v)(y)/∂vⁱ ṽ_x` of the linearised equation (9.12). -/
def nmf_forcing (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ) (i : Fin N) (v : Fin N → ℝ → X → ℝ)
    (vt p : ℝ → X → ℝ) (t : ℝ) : X → ℝ :=
  fun y => ∑ x, p t x * DvQ i x (nmf_ctrl v t x) y * vt t x

/-- BFY, (9.12), p. 92 [level (a)], corrected: `m̃` solves the linearised Fokker–Planck equation
`m̃̇ = m̃ A(t) + r(t)` **with `m̃(0) = 0`** (the book prints `p(x, 0) = m₀(x)`). -/
def nmf_IsLinFP (Q : Fin N → X → (Fin N → ℝ) → X → ℝ) (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ)
    (T : ℝ) (i : Fin N) (v : Fin N → ℝ → X → ℝ) (vt p mt : ℝ → X → ℝ) : Prop :=
  mt 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt mt
    (mt t ᵥ* nmf_dualGen Q i v t + nmf_forcing DvQ i v vt p t) (Icc 0 T) t

/-- The running integrand of the Gâteaux expression (9.11):
`Σ_x (m̃_x fⁱ + p_x ∂fⁱ/∂vⁱ ṽ_x + f₀ⁱ(x, p) m̃_x)`. -/
def nmf_gateauxRun (f : Fin N → X → (Fin N → ℝ) → ℝ) (f₀ : Fin N → X → (X → ℝ) → ℝ)
    (Dvf : Fin N → X → (Fin N → ℝ) → ℝ) (i : Fin N) (v : Fin N → ℝ → X → ℝ)
    (vt p mt : ℝ → X → ℝ) (t : ℝ) : ℝ :=
  ∑ x, (mt t x * f i x (nmf_ctrl v t x) + p t x * Dvf i x (nmf_ctrl v t x) * vt t x +
    f₀ i x (p t) * mt t x)

/-- BFY, (9.11), p. 92 [level (a)]: the Gâteaux expression
`∫₀ᵀ Σ_x (m̃ fⁱ + p ∂fⁱ/∂vⁱ ṽ + f₀ⁱ(x, p) m̃) dt + Σ_x hⁱ(x, p(T)) m̃_x(T)`. -/
noncomputable def nmf_gateaux (f : Fin N → X → (Fin N → ℝ) → ℝ)
    (f₀ h : Fin N → X → (X → ℝ) → ℝ) (Dvf : Fin N → X → (Fin N → ℝ) → ℝ) (T : ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → ℝ) (vt p mt : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, nmf_gateauxRun f f₀ Dvf i v vt p mt t) + ∑ x, h i x (p T) * mt T x

/-- The adjoint cost `fⁱ(x, v) + f₀ⁱ(x, p)` of (9.13). -/
def nmf_adjCost (f : Fin N → X → (Fin N → ℝ) → ℝ) (f₀ : Fin N → X → (X → ℝ) → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → ℝ) (p : ℝ → X → ℝ) (t : ℝ) : X → ℝ :=
  fun x => f i x (nmf_ctrl v t x) + f₀ i x (p t)

/-- The integrand `Σ_x p_x (∂fⁱ/∂vⁱ + Σ_y ∂Qⁱ(y)/∂vⁱ u_y) ṽ_x = Σ_x p_x ∂Lⁱ/∂vⁱ ṽ_x` of (9.14). -/
def nmf_focRun (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ) (Dvf : Fin N → X → (Fin N → ℝ) → ℝ)
    (i : Fin N) (v : Fin N → ℝ → X → ℝ) (vt p u : ℝ → X → ℝ) (t : ℝ) : ℝ :=
  ∑ x, p t x * (Dvf i x (nmf_ctrl v t x) + ∑ y, DvQ i x (nmf_ctrl v t x) y * u t y) * vt t x

/-- BFY, (9.11)–(9.14), p. 92 [level (a)]: **the Gâteaux derivative through the adjoint.** If
`m̃` solves the linearised equation (9.12) (with `m̃(0) = 0`) and `u` the adjoint equation (9.13)
`−u̇ = A(t)u + fⁱ + f₀ⁱ(·, p)`, `u(T) = hⁱ(·, p(T))`, then the expression (9.11) equals
`∫₀ᵀ Σ_x p_x ∂Lⁱ/∂vⁱ(x, v, u) ṽ_x dt`. -/
theorem eq_9_14 (Q : Fin N → X → (Fin N → ℝ) → X → ℝ) (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ)
    (f : Fin N → X → (Fin N → ℝ) → ℝ) (f₀ h : Fin N → X → (X → ℝ) → ℝ)
    (Dvf : Fin N → X → (Fin N → ℝ) → ℝ) {T : ℝ} (hT : 0 ≤ T) (i : Fin N)
    {v : Fin N → ℝ → X → ℝ} {vt p mt u : ℝ → X → ℝ}
    (hmt : nmf_IsLinFP Q DvQ T i v vt p mt)
    (hu : BFY.FiniteStateMFG.fsm_IsSol
      (BFY.FiniteStateMFG.fsm_bwField (nmf_dualGen Q i v) (nmf_adjCost f f₀ i v p)) T u)
    (huT : u T = fun x => h i x (p T))
    (ha : IntervalIntegrable (nmf_gateauxRun f f₀ Dvf i v vt p mt) volume 0 T)
    (hc : IntervalIntegrable (nmf_focRun DvQ Dvf i v vt p u) volume 0 T) :
    nmf_gateaux f f₀ h Dvf T i v vt p mt = ∫ t in (0)..T, nmf_focRun DvQ Dvf i v vt p u t := by
  have hdiff : ∀ t, nmf_forcing DvQ i v vt p t ⬝ᵥ u t - mt t ⬝ᵥ nmf_adjCost f f₀ i v p t =
      nmf_focRun DvQ Dvf i v vt p u t - nmf_gateauxRun f f₀ Dvf i v vt p mt t := by
    intro t
    have h2 : nmf_forcing DvQ i v vt p t ⬝ᵥ u t =
        ∑ x, p t x * vt t x * ∑ y, DvQ i x (nmf_ctrl v t x) y * u t y := by
      simp only [nmf_forcing, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h2]
    simp only [nmf_focRun, nmf_gateauxRun, nmf_adjCost, dotProduct, mul_add, add_mul,
      Finset.sum_add_distrib]
    have e1 : ∀ x, p t x * Dvf i x (nmf_ctrl v t x) * vt t x =
        p t x * Dvf i x (nmf_ctrl v t x) * vt t x := fun _ => rfl
    have e2 : ∑ x, p t x * (∑ y, DvQ i x (nmf_ctrl v t x) y * u t y) * vt t x =
        ∑ x, p t x * vt t x * ∑ y, DvQ i x (nmf_ctrl v t x) y * u t y :=
      Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ x, mt t x * f i x (nmf_ctrl v t x) = ∑ x, mt t x * f i x (nmf_ctrl v t x) := rfl
    have e4 : ∑ x, f₀ i x (p t) * mt t x = ∑ x, mt t x * f₀ i x (p t) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    clear e1 e3
    rw [e2, e4]
    ring
  have hdual := BFY.FiniteStateMFG.fsm_duality hT hmt.2 hu (by
    simp only [hdiff]
    exact hc.sub ha)
  simp only [hdiff, hmt.1, zero_dotProduct, sub_zero] at hdual
  rw [intervalIntegral.integral_sub hc ha] at hdual
  have hterm : ∑ x, h i x (p T) * mt T x = mt T ⬝ᵥ u T := by
    rw [huT]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [nmf_gateaux, hterm]
  linarith

/-- BFY, (9.12), p. 92 [level (a)]: **the linearised equation is solvable** for a generator,
derivative data, law and direction continuous on `[0, T]`. -/
theorem nmf_linFP_exists (Q : Fin N → X → (Fin N → ℝ) → X → ℝ)
    (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ) {T : ℝ} (hT : 0 ≤ T) (i : Fin N)
    {v : Fin N → ℝ → X → ℝ} {vt p : ℝ → X → ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => nmf_dualGen Q i v t x y) (Icc 0 T))
    (hr : ∀ y, ContinuousOn (fun t => nmf_forcing DvQ i v vt p t y) (Icc 0 T)) :
    ∃ mt, nmf_IsLinFP Q DvQ T i v vt p mt := by
  obtain ⟨K, hK⟩ := BFY.FiniteStateMFG.fsm_fpField_lipschitz hA
  obtain ⟨mt, h0, hsol⟩ := BFY.FiniteStateMFG.fsm_ode_exists
    (F := fun t w => BFY.FiniteStateMFG.fsm_fpField (nmf_dualGen Q i v) t w +
      nmf_forcing DvQ i v vt p t) hT
    (fun w => (BFY.FiniteStateMFG.fsm_fpField_continuousOn hA w).add (continuousOn_pi.2 hr))
    (fun t ht => LipschitzWith.of_dist_le_mul fun w w' => by
      rw [dist_add_right]
      exact (hK t ht).dist_le_mul w w') 0
  exact ⟨mt, h0, fun t ht => hsol t ht⟩

/-- The zero rates (and zero derivative data) of one player in one state. -/
def nmf_zQ : Fin 1 → Unit → (Fin 1 → ℝ) → Unit → ℝ := fun _ _ _ _ => 0

/-- The zero profile of one player in one state. -/
def nmf_zv : Fin 1 → ℝ → Unit → ℝ := fun _ _ _ => 0

/-- The running cost `1` of one player in one state. -/
def nmf_oneF : Fin 1 → Unit → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 1

/-- BFY, (9.11)–(9.12), p. 92 [level (a)]: **the printed initial condition of (9.12) is wrong.**
One player, one state, no jumps, running cost `1`, no `f₀`, `h`, `Φ`, `Ψ`: the direction
`ṽ = 0` does not change the cost (its derivative is `0`), but the solution `m̃ = 1` of (9.12) with
the printed initial value `m̃(0) = m₀ = 1` makes (9.11) equal to `T`. -/
theorem nmf_eq_9_12_printed {T : ℝ} (hT : 0 < T) :
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun (_ : ℝ) (_ : Unit) => (1 : ℝ))
      ((fun (_ : Unit) => (1 : ℝ)) ᵥ* nmf_dualGen nmf_zQ 0 nmf_zv t +
        nmf_forcing nmf_zQ 0 nmf_zv (fun _ _ => 0) (fun _ _ => 1) t) (Icc 0 T) t) ∧
    nmf_gateaux nmf_oneF (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) T 0 nmf_zv
      (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 1) = T ∧
    HasDerivAt (fun θ : ℝ => nmf_dualCost nmf_oneF (fun _ _ => 0) (fun _ _ => 0) T 0
      (Function.update nmf_zv 0 fun _ _ => 0 + θ * 0) (fun _ _ => 1)) 0 0 ∧
    T ≠ 0 := by
  refine ⟨fun t _ => ?_, ?_, ?_, hT.ne'⟩
  · have h0 : (fun (_ : Unit) => (1 : ℝ)) ᵥ* nmf_dualGen nmf_zQ 0 nmf_zv t +
        nmf_forcing nmf_zQ 0 nmf_zv (fun _ _ => 0) (fun _ _ => 1) t = 0 := by
      funext y
      simp [nmf_dualGen, nmf_forcing, nmf_zQ, vecMul, dotProduct]
    rw [h0]
    exact hasDerivWithinAt_const _ _ _
  · simp [nmf_gateaux, nmf_gateauxRun, nmf_oneF]
  · simp only [mul_zero, add_zero]
    exact hasDerivAt_const _ _

/-- BFY, p. 92 [level (a)]: **the first-order condition of the dual game.** Let the generator,
the derivative data and the running costs along `v̂` be continuous on `[0, T]`, `T > 0`, `p` the
law of player `i` under `v̂` and `u` the adjoint (9.13). If the Gâteaux expression (9.11)
vanishes for every continuous direction `ṽ` (and every solution `m̃` of (9.12)), then
`p_x(t) ∂Lⁱ/∂vⁱ(x, v̂, u(t)) = 0`: (9.2) holds wherever the law charges the state. -/
theorem nmf_dual_foc (Q : Fin N → X → (Fin N → ℝ) → X → ℝ)
    (DvQ : Fin N → X → (Fin N → ℝ) → X → ℝ) (f : Fin N → X → (Fin N → ℝ) → ℝ)
    (f₀ h : Fin N → X → (X → ℝ) → ℝ) (Dvf : Fin N → X → (Fin N → ℝ) → ℝ) {T : ℝ} (hT : 0 < T)
    (i : Fin N) {v : Fin N → ℝ → X → ℝ} {p u : ℝ → X → ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => nmf_dualGen Q i v t x y) (Icc 0 T))
    (hDvQ : ∀ x y, ContinuousOn (fun t => DvQ i x (nmf_ctrl v t x) y) (Icc 0 T))
    (hDvf : ∀ x, ContinuousOn (fun t => Dvf i x (nmf_ctrl v t x)) (Icc 0 T))
    (hf : ∀ x, ContinuousOn (fun t => f i x (nmf_ctrl v t x)) (Icc 0 T))
    (hf₀ : ∀ x, Continuous (f₀ i x))
    (hp : BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField (nmf_dualGen Q i v)) T p)
    (hu : BFY.FiniteStateMFG.fsm_IsSol
      (BFY.FiniteStateMFG.fsm_bwField (nmf_dualGen Q i v) (nmf_adjCost f f₀ i v p)) T u)
    (huT : u T = fun x => h i x (p T))
    (hstat : ∀ vt : ℝ → X → ℝ, (∀ x, ContinuousOn (vt · x) (Icc 0 T)) →
      ∀ mt, nmf_IsLinFP Q DvQ T i v vt p mt → nmf_gateaux f f₀ h Dvf T i v vt p mt = 0) :
    ∀ t ∈ Icc 0 T, ∀ x,
      p t x * (Dvf i x (nmf_ctrl v t x) + ∑ y, DvQ i x (nmf_ctrl v t x) y * u t y) = 0 := by
  have hpc : ∀ x, ContinuousOn (p · x) (Icc 0 T) := fun x =>
    (continuous_apply x).comp_continuousOn hp.continuousOn
  have huc : ∀ x, ContinuousOn (u · x) (Icc 0 T) := fun x =>
    (continuous_apply x).comp_continuousOn hu.continuousOn
  have hG : ∀ x, ContinuousOn (fun t => Dvf i x (nmf_ctrl v t x) +
      ∑ y, DvQ i x (nmf_ctrl v t x) y * u t y) (Icc 0 T) := fun x =>
    (hDvf x).add (continuousOn_finsetSum _ fun y _ => (hDvQ x y).mul (huc y))
  refine BFY.FiniteStateMFG.eq_4_7 hT hpc hG fun vt hvt => ?_
  have hr : ∀ y, ContinuousOn (fun t => nmf_forcing DvQ i v vt p t y) (Icc 0 T) := fun y =>
    continuousOn_finsetSum _ fun x _ => ((hpc x).mul (hDvQ x y)).mul (hvt x)
  obtain ⟨mt, hmt⟩ := nmf_linFP_exists Q DvQ hT.le i hA hr
  have hmtc : ∀ x, ContinuousOn (mt · x) (Icc 0 T) := fun x =>
    (continuous_apply x).comp_continuousOn fun t ht => (hmt.2 t ht).continuousWithinAt
  have hfc : ∀ x, ContinuousOn (fun t => f₀ i x (p t)) (Icc 0 T) := fun x =>
    (hf₀ x).comp_continuousOn hp.continuousOn
  have ha : IntervalIntegrable (nmf_gateauxRun f f₀ Dvf i v vt p mt) volume 0 T :=
    (continuousOn_finsetSum _ fun x _ => (((hmtc x).mul (hf x)).add
      (((hpc x).mul (hDvf x)).mul (hvt x))).add ((hfc x).mul (hmtc x))).intervalIntegrable_of_Icc
      hT.le
  have hc : IntervalIntegrable (nmf_focRun DvQ Dvf i v vt p u) volume 0 T :=
    (continuousOn_finsetSum _ fun x _ => ((hpc x).mul (hG x)).mul (hvt x)).intervalIntegrable_of_Icc
      hT.le
  have h := eq_9_14 Q DvQ f f₀ h Dvf hT.le i hmt hu huT ha hc
  rw [hstat vt hvt mt hmt] at h
  exact h.symm

/-- BFY, (9.7)–(9.8), p. 91 [level (a)]: `F` is a **gradient of the convex potential `Φ`** in
the sense of the supporting-hyperplane inequality `Φ(p) + Σ_x F(x, p)(p'_x − p_x) ≤ Φ(p')`. -/
def nmf_IsSubgrad (Φ : (X → ℝ) → ℝ) (F : X → (X → ℝ) → ℝ) : Prop :=
  ∀ p p' : X → ℝ, Φ p + ∑ x, F x p * (p' x - p x) ≤ Φ p'

/-- BFY, (9.7)–(9.8), p. 91 [level (a)]: **a convex potential lies above its tangent**: if `Φ`
is convex along every segment and its derivative along `p + θ(p' − p)` at `θ = 0⁺` is
`Σ_x F(x, p)(p'_x − p_x)` (that is, `F = ∂Φ/∂m`, (9.7)), then `F` is a gradient of `Φ`. -/
theorem nmf_isSubgrad_of_convex {Φ : (X → ℝ) → ℝ} {F : X → (X → ℝ) → ℝ}
    (hconv : ∀ p p' : X → ℝ, ConvexOn ℝ (Icc 0 1) fun θ : ℝ => Φ (p + θ • (p' - p)))
    (hder : ∀ p p' : X → ℝ, HasDerivWithinAt (fun θ : ℝ => Φ (p + θ • (p' - p)))
      (∑ x, F x p * (p' x - p x)) (Ici 0) 0) : nmf_IsSubgrad Φ F := by
  intro p p'
  have h := nmf_convex_line (hconv p p') (hder p p')
  simpa using h

/-- BFY, (9.7), p. 91 [level (a)]: the congestion potential `Φ(m) = Σ_x m_x²/2`. -/
noncomputable def nmf_quadPot (m : X → ℝ) : ℝ := ∑ x, m x ^ 2 / 2

/-- BFY, (9.7), p. 91 [level (a)]: the congestion cost `f₀(x, m) = m_x` is the gradient of the
convex potential `Σ_x m_x²/2`. -/
theorem nmf_quadPot_subgrad : nmf_IsSubgrad (nmf_quadPot (X := X)) fun x m => m x := by
  intro p p'
  simp only [nmf_quadPot, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (p' x - p x)]

/-- BFY, (9.9)–(9.10) and p. 92 [level (a)]: `v̂`, with laws `m`, is a **Nash equilibrium of the
dual game**: `mⁱ` is the law of player `i` under `v̂`, and no unilateral deviation `w` with a law
`p` and integrable running cost lowers the cost (9.10). -/
def nmf_IsDualNash (Q : Fin N → X → (Fin N → V) → X → ℝ) (f : Fin N → X → (Fin N → V) → ℝ)
    (Φ Ψ : Fin N → (X → ℝ) → ℝ) (T : ℝ) (m₀ : Fin N → X → ℝ) (vh : Fin N → ℝ → X → V)
    (m : Fin N → ℝ → X → ℝ) : Prop :=
  (∀ i, nmf_IsDualLaw Q T (m₀ i) i vh (m i)) ∧
    ∀ i (w : ℝ → X → V) (p : ℝ → X → ℝ), nmf_IsDualLaw Q T (m₀ i) i (Function.update vh i w) p →
      IntervalIntegrable (nmf_dualRun f Φ i (Function.update vh i w) p) volume 0 T →
      nmf_dualCost f Φ Ψ T i vh (m i) ≤ nmf_dualCost f Φ Ψ T i (Function.update vh i w) p

/-- BFY, p. 92 [level (a)]: **a sufficient condition for "v̂ is a Nash equilibrium for (9.9),
(9.10)".** Let `(u, m, v̂)` solve the system (9.5)–(9.6) of the model of Section 9.2 (its controls
are genuine Nash points of the Lagrangians), let `f₀ⁱ`, `hⁱ` be gradients of convex potentials
`Φⁱ`, `Ψⁱ` (9.7)–(9.8), with `Φⁱ` and `f₀ⁱ(x, ·)` continuous and the running costs along `v̂`
continuous in time. Then `v̂` is a Nash equilibrium of the dual game. -/
theorem nmf_dual_nash (Q : Fin N → X → (Fin N → V) → X → ℝ) (f : Fin N → X → (Fin N → V) → ℝ)
    (f₀ h : Fin N → X → (X → ℝ) → ℝ) (hQ0 : ∀ i x v y, x ≠ y → 0 ≤ Q i x v y)
    (hQs : ∀ i x v, ∑ y, Q i x v y = 0) (Φ Ψ : Fin N → (X → ℝ) → ℝ)
    (hΦ : ∀ i, nmf_IsSubgrad (Φ i) (f₀ i)) (hΨ : ∀ i, nmf_IsSubgrad (Ψ i) (h i))
    (hΦc : ∀ i, Continuous (Φ i)) (hf₀c : ∀ i x, Continuous (f₀ i x)) {T : ℝ} (hT : 0 ≤ T)
    {m₀ : Fin N → X → ℝ} {u : Fin N → ℝ → X → ℝ} {m : ℝ → Fin N → X → ℝ}
    {vh : Fin N → ℝ → X → V} (hs : nmf_IsSystem (nmf_basic Q f f₀ h hQ0 hQs) T m₀ u m vh)
    (hfvh : ∀ i x, ContinuousOn (fun t => f i x (nmf_ctrl vh t x)) (Icc 0 T)) :
    nmf_IsDualNash Q f Φ Ψ T m₀ vh fun i t => m t i := by
  have hNash := eq_9_19 _ hT m₀ hs.1
  refine ⟨fun i => hs.2 i, fun i w p hp hint => ?_⟩
  set M := nmf_basic Q f f₀ h hQ0 hQs with hM
  have hlaw : ∀ v q, nmf_IsDualLaw Q T (m₀ i) i v q → nmf_IsLaw M T (m₀ i) m i v q :=
    fun v q hq => hq
  have hmc : ContinuousOn (fun t => m t i) (Icc 0 T) := (hs.2 i).2.1.continuousOn
  have hpc : ContinuousOn p (Icc 0 T) := hp.2.1.continuousOn
  have hcomp : ∀ x, ContinuousOn (fun t => m t i x) (Icc 0 T) := fun x =>
    (continuous_apply x).comp_continuousOn hmc
  have hpcx : ∀ x, ContinuousOn (fun t => p t x) (Icc 0 T) := fun x =>
    (continuous_apply x).comp_continuousOn hpc
  have hf₀m : ∀ x, ContinuousOn (fun t => f₀ i x (m t i)) (Icc 0 T) := fun x =>
    (hf₀c i x).comp_continuousOn hmc
  have hΦp : IntervalIntegrable (fun t => Φ i (p t)) volume 0 T :=
    ((hΦc i).comp_continuousOn hpc).intervalIntegrable_of_Icc hT
  have hΦm : IntervalIntegrable (fun t => Φ i (m t i)) volume 0 T :=
    ((hΦc i).comp_continuousOn hmc).intervalIntegrable_of_Icc hT
  have hpf₀ : IntervalIntegrable (fun t => ∑ x, p t x * f₀ i x (m t i)) volume 0 T :=
    (continuousOn_finsetSum _ fun x _ => (hpcx x).mul (hf₀m x)).intervalIntegrable_of_Icc hT
  have hmf₀ : IntervalIntegrable (fun t => ∑ x, m t i x * f₀ i x (m t i)) volume 0 T :=
    (continuousOn_finsetSum _ fun x _ => (hcomp x).mul (hf₀m x)).intervalIntegrable_of_Icc hT
  have hvhrun : IntervalIntegrable (nmf_dualRun f Φ i vh fun t => m t i) volume 0 T :=
    ((continuousOn_finsetSum _ fun x _ => (hcomp x).mul (hfvh i x)).add
      ((hΦc i).comp_continuousOn hmc)).intervalIntegrable_of_Icc hT
  -- the runs of the game for fixed flows
  have hrunw : nmf_runCost M m i (Function.update vh i w) p = fun t =>
      nmf_dualRun f Φ i (Function.update vh i w) p t - Φ i (p t) +
        ∑ x, p t x * f₀ i x (m t i) := by
    funext t
    simp only [nmf_runCost, nmf_dualRun, hM, nmf_basic, mul_add, Finset.sum_add_distrib]
    ring
  have hrunvh : nmf_runCost M m i vh (fun t => m t i) = fun t =>
      nmf_dualRun f Φ i vh (fun t => m t i) t - Φ i (m t i) +
        ∑ x, m t i x * f₀ i x (m t i) := by
    funext t
    simp only [nmf_runCost, nmf_dualRun, hM, nmf_basic, mul_add, Finset.sum_add_distrib]
    ring
  have hiw : IntervalIntegrable (nmf_runCost M m i (Function.update vh i w) p) volume 0 T := by
    rw [hrunw]
    exact (hint.sub hΦp).add hpf₀
  have hivh : IntervalIntegrable (nmf_runCost M m i vh (fun t => m t i)) volume 0 T := by
    rw [hrunvh]
    exact (hvhrun.sub hΦm).add hmf₀
  have hle := hNash i w (fun t => m t i) p (hs.2 i) (hlaw _ _ hp) hivh hiw
  -- the potentials lie above their tangents at `m`
  have hpt : ∀ t, nmf_dualRun f Φ i vh (fun t => m t i) t - nmf_runCost M m i vh (fun t => m t i) t
      ≤ nmf_dualRun f Φ i (Function.update vh i w) p t -
        nmf_runCost M m i (Function.update vh i w) p t := by
    intro t
    rw [hrunw, hrunvh]
    have := hΦ i (m t i) (p t)
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    have e : ∑ x, f₀ i x (m t i) * p t x = ∑ x, p t x * f₀ i x (m t i) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have e' : ∑ x, f₀ i x (m t i) * m t i x = ∑ x, m t i x * f₀ i x (m t i) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e, e'] at this
    linarith
  have hint_le := intervalIntegral.integral_mono_on hT (hvhrun.sub hivh) (hint.sub hiw)
    fun t _ => hpt t
  rw [intervalIntegral.integral_sub hvhrun hivh, intervalIntegral.integral_sub hint hiw] at hint_le
  have hterm := hΨ i (m T i) (p T)
  have hc1 : nmf_cost M T m i vh (fun t => m t i) =
      (∫ t in (0)..T, nmf_runCost M m i vh (fun t => m t i) t) + ∑ x, m T i x * h i x (m T i) :=
    rfl
  have hc2 : nmf_cost M T m i (Function.update vh i w) p =
      (∫ t in (0)..T, nmf_runCost M m i (Function.update vh i w) p t) +
        ∑ x, p T x * h i x (m T i) := rfl
  rw [hc1, hc2] at hle
  simp only [mul_sub, Finset.sum_sub_distrib] at hterm
  have e : ∑ x, h i x (m T i) * p T x = ∑ x, p T x * h i x (m T i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e' : ∑ x, h i x (m T i) * m T i x = ∑ x, m T i x * h i x (m T i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, e'] at hterm
  simp only [nmf_dualCost]
  linarith

/-- BFY, p. 92 [level (a)]: **the first-order conditions do not give a Nash equilibrium of the
dual game**: in `nmf_ceModel` (no potentials), `v̂ = 0` with law `1` is not a Nash equilibrium of
(9.9)–(9.10), although it satisfies (9.2), (9.5) and (9.6) (`nmf_foc_not_nash`). -/
theorem nmf_foc_not_dualNash {T : ℝ} (hT : 0 < T) :
    ¬ nmf_IsDualNash (fun (_ : Fin 1) (_ : Unit) _ _ => (0 : ℝ)) nmf_ceF (fun _ _ => 0)
      (fun _ _ => 0) T (fun _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 1) := by
  rintro ⟨-, h⟩
  have hlaw : nmf_IsDualLaw (fun (_ : Fin 1) (_ : Unit) _ _ => (0 : ℝ)) T 1 0
      (Function.update (fun _ _ _ => (0 : ℝ)) 0 fun _ _ => 1) (fun _ _ => 1) := by
    refine ⟨rfl, fun t _ => ?_, fun _ _ _ => zero_le_one⟩
    have h0 : BFY.FiniteStateMFG.fsm_fpField (nmf_dualGen (fun (_ : Fin 1) (_ : Unit) _ _ =>
        (0 : ℝ)) 0 (Function.update (fun _ _ _ => (0 : ℝ)) 0 fun _ _ => 1)) t
        (fun _ => 1) = 0 := by
      funext x
      simp [BFY.FiniteStateMFG.fsm_fpField, nmf_dualGen, vecMul, dotProduct]
    rw [h0]
    exact hasDerivWithinAt_const _ _ _
  have hrun : nmf_dualRun nmf_ceF (fun _ _ => 0) 0
      (Function.update (fun _ _ _ => (0 : ℝ)) 0 fun _ _ => 1) (fun _ _ => 1) = fun _ => -1 := by
    funext t
    simp [nmf_dualRun, nmf_ceF, nmf_ctrl]
  have hle := h 0 (fun _ _ => 1) (fun _ _ => 1) hlaw (by rw [hrun]; exact intervalIntegrable_const)
  simp only [nmf_dualCost, hrun] at hle
  simp [nmf_dualRun, nmf_ceF, nmf_ctrl] at hle
  linarith

/-- BFY, pp. 91–92 [level (a)]: **non-vacuity of `nmf_dual_nash`**: in the two-state example
`nmf_exModel` with the congestion potential `Φⁱ = nmf_quadPot` (gradient `f₀ⁱ(x, m) = m_x`) and
`Ψⁱ = 0`, a Nash equilibrium of the dual game exists. -/
theorem nmf_exModel_dualNash {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → Fin 2 → ℝ}
    (hm₀ : ∀ i, SargentStachurski.ContinuousTime.IsDistribution (m₀ i)) :
    ∃ vh m, nmf_IsDualNash nmf_exQ nmf_exF (fun _ => nmf_quadPot) (fun _ _ => 0) T m₀ vh m := by
  obtain ⟨u, m, vh, hs, hconst⟩ := nmf_exModel_system_exists hT hm₀
  refine ⟨vh, _, nmf_dual_nash nmf_exQ nmf_exF (fun _ x μ => μ x) (fun _ _ _ => 0) _ _
    (fun _ => nmf_quadPot) (fun _ _ => 0) (fun _ => nmf_quadPot_subgrad)
    (fun _ _ _ => by simp) (fun _ => by unfold nmf_quadPot; fun_prop)
    (fun _ x => continuous_apply x) hT hs (fun i x => ?_)⟩
  have h : (fun t => nmf_exF i x (nmf_ctrl vh t x)) = fun _ => nmf_exF i x (nmf_ctrl vh 0 x) := by
    funext t
    congr 1
    funext k
    exact hconst k t x
  rw [h]
  exact continuousOn_const

end BFY.NashMeanField

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Approximate Nash equilibrium for large communities (9.25)–(9.28)

Bensoussan, Frehse and Yam (2013), Section 9.6, pp. 95–97, at level (a) in the discrete-time
setting of Chapter 5's ε-Nash theorem (`BFYNashApproximation.EpsNash`).

**The game** (9.25)–(9.26). `N` communities of `M` agents; agent `(i, j)` has its own random
block `w^{i,j}` (initial state and noise), its state moves by community `i`'s transition, which
takes the vector `v^{·j} = (v^{1,j}, …, v^{N,j})` of the `j`-th agents' policies (the book's
`gⁱ(x^{i,j}, v^{·j}(x^{i,j}))`: the feedbacks `v^{k,j}`, `k ≠ i`, act on the state of `(i, j)`),
and community `i`'s aggregate interaction `(M − 1)⁻¹ Σ_{l ≠ j} Kⁱ(x^{i,l})`
(`nmf_commTraj`, `nmf_commJ`). Each community `i` is a Chapter 5 model `CM i` whose policies are
vectors of policies.

* **Decoupling** (`nmf_commTraj_eq`, `nmf_commJ_eq`): community `i`'s trajectories and costs are
  those of Chapter 5's `M`-player game for `CM i` with policy profile `j ↦ v^{·j}`; the other
  communities enter only through the policies of the same index `j`.
* **The ε-Nash theorem with rate** (`eq_9_28`): if `v̂` is a Nash equilibrium of the `N`-player
  representative game with consistent aggregates `āⁱ` (9.17)–(9.22) — community `i`'s
  representative cannot gain by changing `v̂ⁱ` alone — then all agents of community `i` playing
  `v̂ⁱ` is an ε-Nash equilibrium of the large game with `εᵢ = 6 Bᵢ Γᵢ(1)/√(M − 1)`, uniform over
  deviations. This derives the book's `O(1/√M)` for aggregate interactions `φ(∫K dμ)`, which
  the book asserts after an argument that gives only convergence.
* **The value of the large game** (p. 96, `nmf_comm_value_rate`):
  `|E J^{i,j}(v̂) − E Jⁱ(v̂, āⁱ)| ≤ 3 Bᵢ Γᵢ(1)/√(M − 1)` (the book: `→ 0`).
* **Non-vacuity** (`nmf_commPull`, `nmf_dtHyp_pull`, `nmf_eq_9_28_example`): communities whose
  dynamics use only their own policy, each Chapter 5's example model, satisfy all hypotheses.

For a general weak*-continuous `f₀ⁱ(x, ·)` there is convergence without a rate
(`BFYNashApproximation.eq_5_26`, `na_fN_tendsto`) and the rate fails
(`BFYNashApproximation.na_ce_not_rate`), so the `O(1/√M)` of p. 97 needs the aggregate form.
The `f₀¹` terms of (9.28) are printed with the empirical mean `(M − 1)⁻¹ Σ x̂^{1,l}` for the
empirical measure `(M − 1)⁻¹ Σ δ_{x̂^{1,l}}`; here the argument is the empirical aggregate.
-/

namespace BFY.NashMeanField

open MeasureTheory ProbabilityTheory

variable {N M : ℕ} {W E Pol : Type*}

/-- BFY, (9.25), p. 95 [level (a)]: the trajectories of all agents: agent `(i, j)` moves by
community `i`'s transition with the policy vector `v^{·j}` and community `i`'s aggregate of the
others. -/
noncomputable def nmf_commTraj (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol))
    (v : Fin N → Fin M → Pol) (w : Fin N → Fin M → W) : ℕ → Fin N → Fin M → E
  | 0 => fun i j => (CM i).x0 (w i j)
  | t + 1 => fun i j => (CM i).step (fun k => v k j) t (w i j) (nmf_commTraj CM v w t i j)
      (BFY.NashApproximation.na_agg (CM i) (nmf_commTraj CM v w t i) j)

/-- BFY, (9.26), p. 95 [level (a)]: the realised cost of agent `(i, j)`. -/
noncomputable def nmf_commJ (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol))
    (v : Fin N → Fin M → Pol) (T : ℕ) (i : Fin N) (j : Fin M) (w : Fin N → Fin M → W) : ℝ :=
  ∑ t ∈ Finset.range T, (CM i).cost (fun k => v k j) t (w i j) (nmf_commTraj CM v w t i j)
      (BFY.NashApproximation.na_agg (CM i) (nmf_commTraj CM v w t i) j) +
    (CM i).term (nmf_commTraj CM v w T i j)
      (BFY.NashApproximation.na_agg (CM i) (nmf_commTraj CM v w T i) j)

/-- BFY, (9.25), p. 95 [level (a)]: **decoupling**: community `i`'s trajectories are those of
Chapter 5's `M`-player game for `CM i` with the policy profile `j ↦ v^{·j}`. -/
theorem nmf_commTraj_eq (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol))
    (v : Fin N → Fin M → Pol) (w : Fin N → Fin M → W) (t : ℕ) (i : Fin N) :
    nmf_commTraj CM v w t i = BFY.NashApproximation.na_Ytraj (CM i) (fun j k => v k j) (w i) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    simp only [nmf_commTraj, BFY.NashApproximation.na_Ytraj, ih]

/-- BFY, (9.26), p. 95 [level (a)]: **decoupling of the costs**: agent `(i, j)`'s cost is player
`j`'s cost in Chapter 5's game for `CM i` with the profile `j ↦ v^{·j}`. -/
theorem nmf_commJ_eq (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol))
    (v : Fin N → Fin M → Pol) (T : ℕ) (i : Fin N) (j : Fin M) (w : Fin N → Fin M → W) :
    nmf_commJ CM v T i j w =
      BFY.NashApproximation.na_JN (CM i) (fun j k => v k j) T j (w i) := by
  simp only [nmf_commJ, BFY.NashApproximation.na_JN, nmf_commTraj_eq]

/-- BFY, p. 96 [level (a)]: an **ε-Nash equilibrium of the community game** among policies in
`adm i` for community `i`: no agent `(i, j)` lowers the cost by more than `εᵢ` by a unilateral
deviation. -/
def nmf_IsCommEpsNash (J : (Fin N → Fin M → Pol) → Fin N → Fin M → ℝ) (adm : Fin N → Set Pol)
    (ε : Fin N → ℝ) (v : Fin N → Fin M → Pol) : Prop :=
  ∀ i j, ∀ c ∈ adm i, J v i j ≤ J (Function.update v i (Function.update (v i) j c)) i j + ε i

/-- The policy vectors open to community `i`'s representative when the others use `v̂`:
`p i ∈ adm i` and `p k = v̂ k` for `k ≠ i`. -/
def nmf_admC (adm : Fin N → Set Pol) (vhat : Fin N → Pol) (i : Fin N) : Set (Fin N → Pol) :=
  {p | p i ∈ adm i ∧ ∀ k, k ≠ i → p k = vhat k}

/-- The profile of policy vectors after agent `(i, j)` deviates to `c` from the replicated `v̂`. -/
theorem nmf_dev_profile (vhat : Fin N → Pol)
    (i : Fin N) (j : Fin M) (c : Pol) :
    (fun j' k => Function.update (fun i' (_ : Fin M) => vhat i') i
        (Function.update (fun _ => vhat i) j c) k j') =
      Function.update (fun _ => vhat) j (Function.update vhat i c) := by
  funext j' k
  by_cases hk : k = i
  · subst hk
    by_cases hj : j' = j
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  · by_cases hj : j' = j
    · subst hj
      simp [Function.update_of_ne hk]
    · simp [Function.update_of_ne hk, Function.update_of_ne hj]

variable [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- BFY, (9.27)–(9.28), p. 97 [level (a)], corrected: **the approximate Nash equilibrium for
large communities, with rate `O(1/√M)`.** For each community `i`, let the standing hypotheses of
Chapter 5 hold for `CM i` on the policy vectors `nmf_admC adm v̂ i`, the blocks of community `i`
be independent, `āⁱ` be consistent with `v̂` (`E Kⁱ(x̂ⁱ_t) = āⁱ_t`) and `v̂` be a Nash equilibrium
of the representative game (`v̂` is optimal for community `i`'s representative against `āⁱ`
among vectors that change only the `i`-th policy). Then all agents of community `i` using `v̂ⁱ`
is an ε-Nash equilibrium with `εᵢ = 6 Bᵢ Γᵢ(1)/√(M − 1)`. -/
theorem eq_9_28 [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E]
    (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol)) (adm : Fin N → Set Pol)
    (vhat : Fin N → Pol) (hvhat : ∀ i, vhat i ∈ adm i) {Lx La Lf Lh LK B Mc : Fin N → ℝ}
    (H : ∀ i, BFY.NashApproximation.na_DTHyp (CM i) (nmf_admC adm vhat i) (Lx i) (La i) (Lf i)
      (Lh i) (LK i) (B i) (Mc i)) (hM : 2 ≤ M) (abar : Fin N → ℕ → ℝ)
    (Wf : Fin N → Fin M → Ω → W) (hW : ∀ i j, Measurable (Wf i j))
    (hind : ∀ i, iIndepFun (Wf i) P)
    (hcons : ∀ i j t, ∫ ω, (CM i).K (BFY.NashApproximation.na_traj (CM i) vhat (abar i)
      (Wf i j ω) t) ∂P = abar i t) (T : ℕ)
    (hopt : ∀ i j, ∀ c ∈ nmf_admC adm vhat i,
      ∫ ω, BFY.NashApproximation.na_Jsingle (CM i) vhat (abar i) T (Wf i j ω) ∂P ≤
        ∫ ω, BFY.NashApproximation.na_Jsingle (CM i) c (abar i) T (Wf i j ω) ∂P) :
    nmf_IsCommEpsNash (fun v i j => ∫ ω, nmf_commJ CM v T i j (fun i j => Wf i j ω) ∂P) adm
      (fun i => 6 * B i * BFY.NashApproximation.na_Gamma (Lx i) (La i) (Lf i) (Lh i) (LK i) 1 T /
        √((M : ℝ) - 1)) (fun i _ => vhat i) := by
  intro i j c hc
  have hmem : vhat ∈ nmf_admC adm vhat i := ⟨hvhat i, fun _ _ => rfl⟩
  have hdev : Function.update vhat i c ∈ nmf_admC adm vhat i := by
    refine ⟨by simpa using hc, fun k hk => ?_⟩
    simp [Function.update_of_ne hk]
  have h := BFY.NashApproximation.na_epsNash_rate (CM i) (nmf_admC adm vhat i) (H i) hM vhat hmem
    (abar i) (Wf i) (hW i) (hind i) (hcons i) T (hopt i) j _ hdev
  simp only [nmf_commJ_eq]
  rw [nmf_dev_profile]
  exact h

/-- BFY, p. 96 [level (a)], with rate: **the value of the large game is close to the
representative value**: `|E J^{i,j}(v̂) − E Jⁱ(v̂, āⁱ)| ≤ 3 Bᵢ Γᵢ(1)/√(M − 1)` (the book shows
only `→ 0`). -/
theorem nmf_comm_value_rate [IsProbabilityMeasure P] [BorelSpace E]
    [SecondCountableTopology E]
    (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol)) (adm : Fin N → Set Pol)
    (vhat : Fin N → Pol) (hvhat : ∀ i, vhat i ∈ adm i) {Lx La Lf Lh LK B Mc : Fin N → ℝ}
    (H : ∀ i, BFY.NashApproximation.na_DTHyp (CM i) (nmf_admC adm vhat i) (Lx i) (La i) (Lf i)
      (Lh i) (LK i) (B i) (Mc i)) (hM : 2 ≤ M) (abar : Fin N → ℕ → ℝ)
    (Wf : Fin N → Fin M → Ω → W) (hW : ∀ i j, Measurable (Wf i j))
    (hind : ∀ i, iIndepFun (Wf i) P)
    (hcons : ∀ i j t, ∫ ω, (CM i).K (BFY.NashApproximation.na_traj (CM i) vhat (abar i)
      (Wf i j ω) t) ∂P = abar i t) (T : ℕ) (i : Fin N) (j : Fin M) :
    |∫ ω, nmf_commJ CM (fun i _ => vhat i) T i j (fun i j => Wf i j ω) ∂P -
        ∫ ω, BFY.NashApproximation.na_Jsingle (CM i) vhat (abar i) T (Wf i j ω) ∂P| ≤
      3 * B i * BFY.NashApproximation.na_Gamma (Lx i) (La i) (Lf i) (Lh i) (LK i) 1 T /
        √((M : ℝ) - 1) := by
  have hmem : vhat ∈ nmf_admC adm vhat i := ⟨hvhat i, fun _ _ => rfl⟩
  have h := BFY.NashApproximation.eq_5_36 (CM i) (nmf_admC adm vhat i) (H i) hM (fun _ => vhat)
    (fun _ => hmem) vhat j (fun _ _ => rfl) (abar i) (Wf i) (hW i) (hind i) (hcons i) T j
  simp only [nmf_commJ_eq]
  refine h.trans ?_
  rw [BFY.NashApproximation.na_Gamma_linear]
  have hg := BFY.NashApproximation.na_Gamma_one_nonneg (H i).Lx_nonneg (H i).La_nonneg
    (H i).Lf_nonneg (H i).Lh_nonneg (H i).LK_nonneg T
  have hr := BFY.NashApproximation.na_rN_le (H i).B_nonneg hM
  calc BFY.NashApproximation.na_rN (B i) M *
        BFY.NashApproximation.na_Gamma (Lx i) (La i) (Lf i) (Lh i) (LK i) 1 T
      ≤ 3 * B i / √((M : ℝ) - 1) *
        BFY.NashApproximation.na_Gamma (Lx i) (La i) (Lf i) (Lh i) (LK i) 1 T := by gcongr
    _ = 3 * B i * BFY.NashApproximation.na_Gamma (Lx i) (La i) (Lf i) (Lh i) (LK i) 1 T /
        √((M : ℝ) - 1) := by ring

/-- A community model whose dynamics and costs use only its own policy: Chapter 5's model `M₀`
read through the `i`-th component of the policy vector. -/
def nmf_commPull {W E Pol : Type*} (M₀ : BFY.NashApproximation.na_DTModel W E Pol) (i : Fin N) :
    BFY.NashApproximation.na_DTModel W E (Fin N → Pol) where
  x0 := M₀.x0
  step p := M₀.step (p i)
  cost p := M₀.cost (p i)
  term := M₀.term
  K := M₀.K

/-- The standing hypotheses pass to `nmf_commPull` on any set of policy vectors whose `i`-th
components are admissible. -/
theorem nmf_dtHyp_pull (M₀ : BFY.NashApproximation.na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : BFY.NashApproximation.na_DTHyp M₀ adm Lx La Lf Lh LK B Mc)
    (i : Fin N) (S : Set (Fin N → Pol)) (hS : ∀ p ∈ S, p i ∈ adm) :
    BFY.NashApproximation.na_DTHyp (nmf_commPull M₀ i) S Lx La Lf Lh LK B Mc :=
  ⟨H.Lx_nonneg, H.La_nonneg, H.Lf_nonneg, H.Lh_nonneg, H.LK_nonneg, H.B_nonneg,
    fun p hp => H.step_lip (p i) (hS p hp), fun p hp => H.cost_lip (p i) (hS p hp), H.term_lip,
    H.K_lip, H.K_bdd, fun p hp => H.cost_bdd (p i) (hS p hp), H.term_bdd, H.x0_meas,
    fun p hp => H.step_meas (p i) (hS p hp), fun p hp => H.cost_meas (p i) (hS p hp),
    H.term_meas, H.K_meas⟩

/-- The single-agent trajectory of `nmf_commPull` is that of `M₀` under the `i`-th policy. -/
theorem nmf_traj_pull {W E Pol : Type*} (M₀ : BFY.NashApproximation.na_DTModel W E Pol)
    (i : Fin N) (p : Fin N → Pol) (abar : ℕ → ℝ) (w : W) (t : ℕ) :
    BFY.NashApproximation.na_traj (nmf_commPull M₀ i) p abar w t =
      BFY.NashApproximation.na_traj M₀ (p i) abar w t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [BFY.NashApproximation.na_traj, ih]; rfl

/-- BFY, (9.28), p. 97 [level (a)]: **non-vacuity of `eq_9_28`**: `N` communities of `M ≥ 2`
agents, each community Chapter 5's example model (`na_exModel`) read through its own policy, all
agents playing `false`, on the product of point masses: an ε-Nash equilibrium with
`ε = 6 Γ(1)/√(M − 1)` in every community. -/
theorem nmf_eq_9_28_example (hM : 2 ≤ M) (T : ℕ) :
    nmf_IsCommEpsNash (fun v i j => ∫ ω, nmf_commJ (fun i => nmf_commPull
        BFY.NashApproximation.na_exModel i) v T i j (fun i j => ω (i, j))
        ∂(Measure.pi fun _ : Fin N × Fin M => Measure.dirac ())) (fun _ => Set.univ)
      (fun _ => 6 * 1 * BFY.NashApproximation.na_Gamma (1 / 2) (1 / 2) 0 0 1 1 T /
        √((M : ℝ) - 1)) (fun _ _ => false) := by
  classical
  have hz : ∀ w t, BFY.NashApproximation.na_traj BFY.NashApproximation.na_exModel false
      (fun _ => 0) w t = 0 := by
    intro w t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [BFY.NashApproximation.na_traj, ih]
      simp [BFY.NashApproximation.na_exModel]
  have hall : iIndepFun (fun (ij : Fin N × Fin M) (ω : Fin N × Fin M → Unit) => ω ij)
      (Measure.pi fun _ : Fin N × Fin M => Measure.dirac ()) :=
    iIndepFun_pi (X := fun _ (u : Unit) => u) fun _ => measurable_id.aemeasurable
  refine eq_9_28 (fun i => nmf_commPull BFY.NashApproximation.na_exModel i) (fun _ => Set.univ)
    (fun _ => false) (fun _ => Set.mem_univ _)
    (fun i => nmf_dtHyp_pull _ _ BFY.NashApproximation.na_dtHyp_example i _
      fun _ _ => Set.mem_univ _) hM (fun _ _ => 0) (fun i j ω => ω (i, j))
    (fun i j => measurable_pi_apply _)
    (fun i => hall.precomp (g := fun j : Fin M => (i, j)) fun a b h => (Prod.ext_iff.1 h).2)
    ?_ T ?_
  · intro i j t
    simp only [nmf_traj_pull, hz]
    simp [nmf_commPull, BFY.NashApproximation.na_exModel, BFY.NashApproximation.na_exK]
  · intro i j c _
    have h0 : ∀ w, BFY.NashApproximation.na_Jsingle (nmf_commPull
        BFY.NashApproximation.na_exModel i) (fun _ => false) (fun _ => 0) T w = 0 := by
      intro w
      simp [BFY.NashApproximation.na_Jsingle, nmf_commPull, BFY.NashApproximation.na_exModel]
    simp only [h0, integral_zero]
    refine integral_nonneg fun ω => ?_
    simp only [BFY.NashApproximation.na_Jsingle, nmf_commPull, BFY.NashApproximation.na_exModel]
    refine add_nonneg (Finset.sum_nonneg fun t _ => ?_) le_rfl
    split_ifs <;> norm_num

end BFY.NashMeanField

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The equilibrium trajectories (9.15), (9.20), (9.25) in dimension one

Bensoussan, Frehse and Yam (2013), Sections 9.3, 9.4 and 9.6, pp. 93–96, at level (b) in
dimension one, for linear drifts and affine feedbacks.

Player `i`'s state moves by `dxⁱ = gⁱ(xⁱ, v(xⁱ))dt + σ dwⁱ`, where all players' feedbacks act on
`xⁱ`. For a linear drift `gⁱ(x, v) = a x + Σ_k b_k vᵏ` and affine feedbacks
`v̂ᵏ(t, x) = −(Pᵏ(t)x + rᵏ(t))` (the form of a linear–quadratic Nash equilibrium), the closed loop
(9.20) is `dx̂ⁱ = (a x̂ⁱ − Σ_k b_k(Pᵏ(t)x̂ⁱ + rᵏ(t)))dt + σ dwⁱ`.

* **The closed loop is well posed** (`eq_9_20_closedLoop`): for continuous `Pᵏ`, `rᵏ` it has a
  mean-square continuous solution on `[0, T]`, unique a.s. at every time. It is the closed loop
  of Chapter 8 (`BFYPopulations.eq_8_22_closedLoop`, from the scalar SDE theorem
  `TidyR12SDEExist.sde_existsUnique` of `Monetarism`) with slope `Σ_k b_k Pᵏ` and intercept
  `Σ_k b_k rᵏ`. The same holds for each replica `x̂^{i,j}` of (9.25) on its own Brownian motion.
* **Non-vacuity** (`eq_9_20_bmPath`): on the constructed Brownian motion of `Monetarism`.

The state equations (9.15), (9.17), (9.25) in `ℝⁿ` with general Lipschitz feedbacks, and the
statement that the law of `x̂ⁱ(t)` solves (9.6), are level (c) (SDEs in `ℝⁿ`, Fokker–Planck
well-posedness).
-/

namespace BFY.NashMeanField

open Set MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoIntegral Cochrane.Monetarism.TidyR7ItoProducts
  Cochrane.Monetarism.TidyR7ItoUnbounded Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR12SDEPicard Cochrane.Monetarism.TidyR12SDEExist
  Cochrane.Monetarism.TidyR12SDETools
open scoped NNReal

/-- The closed-loop drift with affine feedbacks is Chapter 8's drift with slope `Σ_k b_k Pᵏ`
and intercept `Σ_k b_k rᵏ`. -/
theorem nmf_cl_drift_eq {N : ℕ} (a : ℝ) (b : Fin N → ℝ) (P r : Fin N → ℝ → ℝ) (u x : ℝ) :
    a * x + ∑ k, b k * -(P k u * x + r k u) =
      a * x + 0 * (fun _ : ℝ => (0 : ℝ)) u + 0 * (fun _ : ℝ => (0 : ℝ)) u -
        1 * ((fun s => ∑ k, b k * P k s) u * x + (fun s => ∑ k, b k * r k s) u) := by
  simp only [mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  ring_nf

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (9.20), p. 94, and (9.25), p. 95 [level (b)], dimension one: **the equilibrium
closed loop is well posed.** For the drift `a x + Σ_k b_k vᵏ` and continuous affine feedbacks
`v̂ᵏ = −(Pᵏ(t)x + rᵏ(t))`, a Brownian motion `W` with an admissible filtration and a
square-integrable `𝓕₀`-measurable `ξ`, the SDE
`dx = (a x + Σ_k b_k(−(Pᵏ(t)x + rᵏ(t))))dt + σ dw`, `x(0) = ξ`, has a mean-square continuous
solution on `[0, T]`, and every mean-square continuous solution agrees with it a.s. at every
`t ∈ [0, T]`. -/
theorem eq_9_20_closedLoop {N : ℕ} (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (a σ : ℝ) (b : Fin N → ℝ) {P r : Fin N → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ k, ContinuousOn (P k) (Icc 0 T)) (hr : ∀ k, ContinuousOn (r k) (Icc 0 T))
    {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 μ) (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ X : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 X 0 T ∧ X 0 =ᵐ[μ] ξ ∧
      (∀ t ∈ Icc 0 T, X t =ᵐ[μ] fun ω => ξ ω
        + dtInt μ 𝓕 (fun u ω => a * X u ω + ∑ k, b k * -(P k u * X u ω + r k u)) 0 t ω
        + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) ∧
      ∀ Y : ℝ → Ω → ℝ, MSIntegrand μ 𝓕 Y 0 T →
        (∀ t ∈ Icc 0 T, Y t =ᵐ[μ] fun ω => ξ ω
          + dtInt μ 𝓕 (fun u ω => a * Y u ω + ∑ k, b k * -(P k u * Y u ω + r k u)) 0 t ω
          + itoInt μ 𝓕 W (fun _ _ => σ) 0 t ω) →
        ∀ t ∈ Icc 0 T, Y t =ᵐ[μ] X t := by
  have hPs : ContinuousOn (fun s => ∑ k, b k * P k s) (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hP k)
  have hrs : ContinuousOn (fun s => ∑ k, b k * r k s) (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hr k)
  have hdrift : ∀ Z : ℝ → Ω → ℝ,
      (fun u ω => a * Z u ω + ∑ k, b k * -(P k u * Z u ω + r k u)) =
        fun u ω => a * Z u ω + 0 * (fun _ : ℝ => (0 : ℝ)) u + 0 * (fun _ : ℝ => (0 : ℝ)) u -
          1 * ((fun s => ∑ k, b k * P k s) u * Z u ω + (fun s => ∑ k, b k * r k s) u) :=
    fun Z => by
      funext u ω
      exact nmf_cl_drift_eq a b P r u (Z u ω)
  obtain ⟨X, h1, h2, h3, h4⟩ := BFY.Populations.eq_8_22_closedLoop hB hW h𝓕 a 0 0 1 σ hT hPs
    hrs continuousOn_const continuousOn_const hξ2 hξ
  refine ⟨X, h1, h2, fun t ht => ?_, fun Y hY hYeq t ht => h4 Y hY (fun s hs => ?_) t ht⟩
  · rw [hdrift X]
    exact h3 t ht
  · have := hYeq s hs
    rwa [hdrift Y] at this

/-- BFY, (9.20), p. 94 [level (b)] (non-vacuity of `eq_9_20_closedLoop` on a constructed
probability space): on the Brownian motion `bmPath` of `Monetarism` with its natural filtration,
the equilibrium closed loop from a deterministic initial state `x₀` has a mean-square continuous
solution on `[0, T]`. -/
theorem eq_9_20_bmPath {N : ℕ} (a σ x₀ : ℝ) (b : Fin N → ℝ) {P r : Fin N → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ k, ContinuousOn (P k) (Icc 0 T))
    (hr : ∀ k, ContinuousOn (r k) (Icc 0 T)) :
    ∃ X : ℝ → (ℕ → ℝ) → ℝ, MSIntegrand Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath) X 0 T ∧
      ∀ t ∈ Icc 0 T, X t =ᵐ[Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq] fun ω => x₀
        + dtInt Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
          (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
            Cochrane.Monetarism.TidyR7BrownianExist.bmPath
            Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
          (fun u ω => a * X u ω + ∑ k, b k * -(P k u * X u ω + r k u)) 0 t ω
        + itoInt Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
          (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
            Cochrane.Monetarism.TidyR7BrownianExist.bmPath
            Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
          Cochrane.Monetarism.TidyR7BrownianExist.bmPath (fun _ _ => σ) 0 t ω := by
  have hB := Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨X, h1, -, h3, -⟩ := eq_9_20_closedLoop hB
    Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
    a σ b hT hP hr (memLp_const x₀) stronglyMeasurable_const
  exact ⟨X, h1, h3⟩

end BFY.NashMeanField

set_option linter.style.longLine false
#print axioms BFY.NashMeanField.nmf_IsNashPt
#print axioms BFY.NashMeanField.nmf_lagr
#print axioms BFY.NashMeanField.nmf_ham
#print axioms BFY.NashMeanField.nmf_drift
#print axioms BFY.NashMeanField.eq_9_2
#print axioms BFY.NashMeanField.nmf_convex_line
#print axioms BFY.NashMeanField.nmf_isNashPt_of_convex
#print axioms BFY.NashMeanField.nmf_foc_not_nashPt
#print axioms BFY.NashMeanField.nmf_nashPt_exists
#print axioms BFY.NashMeanField.nmf_envelope
#print axioms BFY.NashMeanField.nmf_envelope_of_others_fixed
#print axioms BFY.NashMeanField.nmf_lqLag
#print axioms BFY.NashMeanField.nmf_lqHat
#print axioms BFY.NashMeanField.nmf_lqLag_eq
#print axioms BFY.NashMeanField.nmf_lqLag_update
#print axioms BFY.NashMeanField.nmf_lq_isNashPt_iff
#print axioms BFY.NashMeanField.nmf_lq_nashPt_exists_box
#print axioms BFY.NashMeanField.nmf_envelope_fails
#print axioms BFY.NashMeanField.nmf_Model
#print axioms BFY.NashMeanField.nmf_Model.mk
#print axioms BFY.NashMeanField.nmf_Model.Q
#print axioms BFY.NashMeanField.nmf_Model.f
#print axioms BFY.NashMeanField.nmf_Model.h
#print axioms BFY.NashMeanField.nmf_Model.rate_nonneg
#print axioms BFY.NashMeanField.nmf_Model.rate_sum
#print axioms BFY.NashMeanField.nmf_ctrl
#print axioms BFY.NashMeanField.nmf_lag
#print axioms BFY.NashMeanField.nmf_gen
#print axioms BFY.NashMeanField.nmf_runCost
#print axioms BFY.NashMeanField.nmf_cost
#print axioms BFY.NashMeanField.nmf_IsLaw
#print axioms BFY.NashMeanField.nmf_IsNash
#print axioms BFY.NashMeanField.nmf_IsMFNash
#print axioms BFY.NashMeanField.nmf_IsHJB
#print axioms BFY.NashMeanField.nmf_IsSystem
#print axioms BFY.NashMeanField.nmf_clock
#print axioms BFY.NashMeanField.nmf_devModel
#print axioms BFY.NashMeanField.nmf_ctrl_update
#print axioms BFY.NashMeanField.nmf_devModel_gen
#print axioms BFY.NashMeanField.nmf_devModel_runCost
#print axioms BFY.NashMeanField.nmf_devModel_cost
#print axioms BFY.NashMeanField.nmf_devModel_lag
#print axioms BFY.NashMeanField.eq_9_19
#print axioms BFY.NashMeanField.eq_9_22
#print axioms BFY.NashMeanField.eq_9_5
#print axioms BFY.NashMeanField.nmf_law_exists
#print axioms BFY.NashMeanField.nmf_basic
#print axioms BFY.NashMeanField.nmf_basic_lag
#print axioms BFY.NashMeanField.nmf_ceF
#print axioms BFY.NashMeanField.nmf_ceModel
#print axioms BFY.NashMeanField.nmf_foc_not_nash
#print axioms BFY.NashMeanField.nmf_system_exists_uncontrolled
#print axioms BFY.NashMeanField.nmf_isNashPt_subtype
#print axioms BFY.NashMeanField.nmf_exQ
#print axioms BFY.NashMeanField.nmf_exF
#print axioms BFY.NashMeanField.nmf_exModel
#print axioms BFY.NashMeanField.nmf_exModel_system_exists
#print axioms BFY.NashMeanField.nmf_exModel_mfNash_exists
#print axioms BFY.NashMeanField.nmf_dualGen
#print axioms BFY.NashMeanField.nmf_IsDualLaw
#print axioms BFY.NashMeanField.nmf_dualRun
#print axioms BFY.NashMeanField.nmf_dualCost
#print axioms BFY.NashMeanField.nmf_forcing
#print axioms BFY.NashMeanField.nmf_IsLinFP
#print axioms BFY.NashMeanField.nmf_gateauxRun
#print axioms BFY.NashMeanField.nmf_gateaux
#print axioms BFY.NashMeanField.nmf_adjCost
#print axioms BFY.NashMeanField.nmf_focRun
#print axioms BFY.NashMeanField.eq_9_14
#print axioms BFY.NashMeanField.nmf_linFP_exists
#print axioms BFY.NashMeanField.nmf_zQ
#print axioms BFY.NashMeanField.nmf_zv
#print axioms BFY.NashMeanField.nmf_oneF
#print axioms BFY.NashMeanField.nmf_eq_9_12_printed
#print axioms BFY.NashMeanField.nmf_dual_foc
#print axioms BFY.NashMeanField.nmf_IsSubgrad
#print axioms BFY.NashMeanField.nmf_isSubgrad_of_convex
#print axioms BFY.NashMeanField.nmf_quadPot
#print axioms BFY.NashMeanField.nmf_quadPot_subgrad
#print axioms BFY.NashMeanField.nmf_IsDualNash
#print axioms BFY.NashMeanField.nmf_dual_nash
#print axioms BFY.NashMeanField.nmf_foc_not_dualNash
#print axioms BFY.NashMeanField.nmf_exModel_dualNash
#print axioms BFY.NashMeanField.nmf_commTraj
#print axioms BFY.NashMeanField.nmf_commJ
#print axioms BFY.NashMeanField.nmf_commTraj_eq
#print axioms BFY.NashMeanField.nmf_commJ_eq
#print axioms BFY.NashMeanField.nmf_IsCommEpsNash
#print axioms BFY.NashMeanField.nmf_admC
#print axioms BFY.NashMeanField.nmf_dev_profile
#print axioms BFY.NashMeanField.eq_9_28
#print axioms BFY.NashMeanField.nmf_comm_value_rate
#print axioms BFY.NashMeanField.nmf_commPull
#print axioms BFY.NashMeanField.nmf_dtHyp_pull
#print axioms BFY.NashMeanField.nmf_traj_pull
#print axioms BFY.NashMeanField.nmf_eq_9_28_example
#print axioms BFY.NashMeanField.nmf_cl_drift_eq
#print axioms BFY.NashMeanField.eq_9_20_closedLoop
#print axioms BFY.NashMeanField.eq_9_20_bmPath
