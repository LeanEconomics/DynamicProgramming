/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import SetValuedFixedPoints.Kakutani
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Matrix.Mul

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
