/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Equilibrium

/-!
# Mean field type control: adjoint equation, Gâteaux derivative, first-order condition

Tool project beyond the text of Bensoussan, Frehse and Yam (2013), Sections 4.1–4.2,
pp. 15–20, in the finite-state setting with a scalar action `v ∈ ℝ`. The first variations in `m`
of (4.1) are given as functions: `∂Q(x, m, v)(y)/∂m(ξ)` (`DmQ x m v y ξ`), `∂f(x, m, v)/∂m(ξ)`
(`Dmf x m v ξ`), `∂h(x, m)/∂m(ξ)` (`Dmh x m ξ`), and the control derivatives `∂Q/∂v` (`DvQ`),
`∂f/∂v` (`Dvf`).

* **The linearised Fokker–Planck equation (4.4)** (`fsm_IsLinFP`):
  `m̃̇ = m̃ (A + K) + r`, `m̃(0) = 0`, where `A = A_{v̂}(m)` is the generator, the kernel
  `K(ξ, y) = ∑_x m_x ∂Q(x, m, v̂)(y)/∂m(ξ)` carries the `∂g/∂m` term (`fsm_mKernel`) and
  `r_y = ∑_x m_x ∂Q(x, m, v̂)(y)/∂v · ṽ_x` the `∂g/∂v` term (`fsm_vForcing`).
* **The adjoint equation (4.6)**: `−u̇ = (A + K)u + c`, `u(T) = h + ∫ ∂h/∂m · m`, with
  `c_x = f(x, m, v̂) + ∑_ξ ∂f(ξ, m, v̂)/∂m(x) m_ξ` (`fsm_adjCost`, `fsm_adjTerminal`): the
  generator transposed against `K` is the `Du·∂g/∂m` term of (4.6).
* **(4.5) through the adjoint** (`eq_4_5`): the Gâteaux expression (4.5) (`fsm_gateaux`) equals
  `∫₀ᵀ ∑_x m_x (∂f/∂v + ∑_y ∂Q/∂v(y) u_y) ṽ_x dt`, by the duality identity.
* **First-order condition (4.7)** (`eq_4_7`): if that expression vanishes in every continuous
  direction `ṽ`, then `m_x(t) ∂L/∂v(x, m(t), v̂, u(t)) = 0` for all `t, x`: the fundamental lemma of
  the calculus of variations, weighted by `m`.
* **Envelope properties** (3.8), (4.10), (4.11) (`fsm_envelope`, `eq_4_10`, `fsm_envelope_q`): at
  a minimiser, directional derivatives of `H` equal those of `L` with `v̂` frozen; in `q` this is
  `D_q H = G`.
* **Cost representation (4.15)** for mean field type control (`eq_4_15`).
* **The cost-difference ("spike") identity of p. 20** (`fsm_cost_difference`), in a regrouped form
  valid for every competing feedback `v̄`: `J(v̄, m̄) − J(v̂, m)` equals
  `∫ ∑ m̄ (L(m, v̄, u) − L(m, v̂, u))` plus terms in `m̄ − m` and `L(m̄, ·) − L(m, ·)`.

The differentiability of `θ ↦ m_{v̂ + θṽ}` and of `θ ↦ J(v̂ + θṽ)` (the passage (4.3) → (4.4),
(4.5)) is taken from the book as the definition of the Gâteaux expression; see
`docs/corrections.md`.
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X : Type*} [Fintype X]

/-- The kernel `K(ξ, y) = ∑_x m_x ∂Q(x, m, v̂(x))(y)/∂m(ξ)`: the `∂g/∂m` term of (4.4) and (4.6). -/
def fsm_mKernel (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ) (m : X → ℝ) (vh : X → ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun ξ y => ∑ x, m x * DmQ x m (vh x) y ξ

/-- The forcing `r_y = ∑_x m_x ∂Q(x, m, v̂(x))(y)/∂v · ṽ_x`: the `∂g/∂v` term of (4.4). -/
def fsm_vForcing (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (m vh vt : X → ℝ) : X → ℝ :=
  fun y => ∑ x, m x * DvQ x m (vh x) y * vt x

/-- BFY, (4.4), p. 16 [level (a)]: finite-state form: `m̃` solves the linearised
Fokker–Planck equation `m̃̇_y = ∑_x m̃_x Q(x, m, v̂)(y) + ∑_x m_x (∑_ξ ∂Q(x)(y)/∂m(ξ) m̃_ξ +
∂Q(x)(y)/∂v ṽ_x)`, `m̃(0) = 0`. -/
def fsm_IsLinFP (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (T : ℝ) (m : ℝ → X → ℝ) (vh vt mt : ℝ → X → ℝ) : Prop :=
  mt 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt mt
    (mt t ᵥ* (fsm_gen M (m t) (vh t) + fsm_mKernel DmQ (m t) (vh t)) +
      fsm_vForcing DvQ (m t) (vh t) (vt t)) (Icc 0 T) t

/-- Exchanging the order of a double sum: `∑_x a_x ∑_ξ D(x, ξ) b_ξ = ∑_ξ b_ξ ∑_x D(x, ξ) a_x`. -/
theorem fsm_sum_swap (a b : X → ℝ) (D : X → X → ℝ) :
    ∑ x, a x * ∑ ξ, D x ξ * b ξ = ∑ ξ, b ξ * ∑ x, D x ξ * a x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun x _ => by ring

/-- The right side of (4.4) written out: it is the book's expression. -/
theorem fsm_linFP_apply (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (m vh vt mt : X → ℝ) (y : X) :
    (mt ᵥ* (fsm_gen M m vh + fsm_mKernel DmQ m vh) + fsm_vForcing DvQ m vh vt) y =
      ∑ x, mt x * M.Q x m (vh x) y +
        ∑ x, m x * (∑ ξ, DmQ x m (vh x) y ξ * mt ξ + DvQ x m (vh x) y * vt x) := by
  have hK : ∑ x, mt x * ∑ i, m i * DmQ i m (vh i) y x =
      ∑ x, m x * ∑ ξ, DmQ x m (vh x) y ξ * mt ξ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ξ _ => by ring
  have hv : ∑ x, m x * DvQ x m (vh x) y * vt x = ∑ x, m x * (DvQ x m (vh x) y * vt x) :=
    Finset.sum_congr rfl fun x _ => by ring
  simp only [Pi.add_apply, vecMul_add, fsm_vForcing, vecMul, dotProduct, fsm_gen, fsm_mKernel,
    Matrix.of_apply]
  rw [hK, hv]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- The cost term of the adjoint equation (4.6): `f(x, m, v̂) + ∑_ξ ∂f(ξ, m, v̂)/∂m(x) m_ξ`. -/
def fsm_adjCost (M : fsm_Model X ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ) (m vh : X → ℝ) : X → ℝ :=
  fun x => M.f x m (vh x) + ∑ ξ, Dmf ξ m (vh ξ) x * m ξ

/-- The terminal value of the adjoint equation (4.6): `h(x, m) + ∑_ξ ∂h(ξ, m)/∂m(x) m_ξ`. -/
def fsm_adjTerminal (M : fsm_Model X ℝ) (Dmh : X → (X → ℝ) → X → ℝ) (m : X → ℝ) : X → ℝ :=
  fun x => M.h x m + ∑ ξ, Dmh ξ m x * m ξ

/-- The right side of the adjoint equation (4.6) written out: `(A + K)u + c` is
`∑_y Q(x, m, v̂)(y) u_y + ∑_ξ m_ξ ∑_y ∂Q(ξ)(y)/∂m(x) u_y + f(x, m, v̂) + ∑_ξ ∂f(ξ)/∂m(x) m_ξ`. -/
theorem fsm_adjoint_apply (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (Dmf : X → (X → ℝ) → ℝ → X → ℝ) (m vh u : X → ℝ) (x : X) :
    ((fsm_gen M m vh + fsm_mKernel DmQ m vh) *ᵥ u + fsm_adjCost M Dmf m vh) x =
      ∑ y, M.Q x m (vh x) y * u y + ∑ ξ, m ξ * ∑ y, DmQ ξ m (vh ξ) y x * u y +
        M.f x m (vh x) + ∑ ξ, Dmf ξ m (vh ξ) x * m ξ := by
  simp only [Pi.add_apply, add_mulVec, mulVec, dotProduct, fsm_gen, fsm_mKernel, Matrix.of_apply,
    fsm_adjCost, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun y ξ => m ξ * DmQ ξ m (vh ξ) y x * u y)]
  simp only [mul_assoc]
  ring

/-- The running integrand of the Gâteaux expression (4.5). -/
def fsm_gateauxRun (M : fsm_Model X ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ)
    (Dvf : X → (X → ℝ) → ℝ → ℝ) (m vh vt mt : X → ℝ) : ℝ :=
  ∑ x, (m x * ∑ ξ, Dmf x m (vh x) ξ * mt ξ + M.f x m (vh x) * mt x + Dvf x m (vh x) * vt x * m x)

/-- BFY, (4.5), p. 16 [level (a)]: finite-state form: the Gâteaux expression
`∫₀ᵀ ∑_x [m_x ∑_ξ ∂f/∂m(ξ) m̃_ξ + f m̃_x + ∂f/∂v ṽ_x m_x] dt +
∑_x [h m̃_x(T) + m_x(T) ∑_ξ ∂h/∂m(ξ) m̃_ξ(T)]`. -/
noncomputable def fsm_gateaux (M : fsm_Model X ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ)
    (Dvf : X → (X → ℝ) → ℝ → ℝ) (Dmh : X → (X → ℝ) → X → ℝ) (T : ℝ)
    (m vh vt mt : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t)) +
    ∑ x, (M.h x (m T) * mt T x + m T x * ∑ ξ, Dmh x (m T) ξ * mt T ξ)

/-- The integrand `∑_x m_x (∂f/∂v + ∑_y ∂Q(y)/∂v u_y) ṽ_x` of the Gâteaux derivative. -/
def fsm_focRun (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (Dvf : X → (X → ℝ) → ℝ → ℝ)
    (m vh vt u : X → ℝ) : ℝ :=
  ∑ x, m x * (Dvf x m (vh x) + ∑ y, DvQ x m (vh x) y * u y) * vt x

/-- BFY, (4.5) ⇒ (4.7), pp. 16–17 [level (a)]: finite-state form: if `m̃` solves the
linearised equation (4.4) and `u` the adjoint equation (4.6), the Gâteaux expression (4.5) equals
`∫₀ᵀ ∑_x m_x (∂f/∂v + ∑_y ∂Q(x)(y)/∂v u_y) ṽ_x dt`. -/
theorem eq_4_5 (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ)
    (Dvf : X → (X → ℝ) → ℝ → ℝ) (Dmh : X → (X → ℝ) → X → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {m vh vt mt u : ℝ → X → ℝ} (hmt : fsm_IsLinFP M DmQ DvQ T m vh vt mt)
    (hu : fsm_IsSol (fsm_bwField (fun t => fsm_gen M (m t) (vh t) + fsm_mKernel DmQ (m t) (vh t))
      (fun t => fsm_adjCost M Dmf (m t) (vh t))) T u)
    (huT : u T = fsm_adjTerminal M Dmh (m T))
    (ha : IntervalIntegrable (fun t => fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t))
      volume 0 T)
    (hc : IntervalIntegrable (fun t => fsm_focRun DvQ Dvf (m t) (vh t) (vt t) (u t)) volume 0 T) :
    fsm_gateaux M Dmf Dvf Dmh T m vh vt mt =
      ∫ t in (0)..T, fsm_focRun DvQ Dvf (m t) (vh t) (vt t) (u t) := by
  -- pointwise identities
  have hP1 : ∀ t, fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t) =
      mt t ⬝ᵥ fsm_adjCost M Dmf (m t) (vh t) + ∑ x, Dvf x (m t) (vh t x) * vt t x * m t x := by
    intro t
    have hs := fsm_sum_swap (m t) (mt t) (fun x ξ => Dmf x (m t) (vh t x) ξ)
    have hf : ∑ x, M.f x (m t) (vh t x) * mt t x = ∑ x, mt t x * M.f x (m t) (vh t x) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [fsm_gateauxRun, fsm_adjCost, dotProduct, Finset.sum_add_distrib, mul_add]
    rw [hs, hf]
    ring
  have hP2 : ∀ t, fsm_vForcing DvQ (m t) (vh t) (vt t) ⬝ᵥ u t =
      ∑ x, m t x * vt t x * ∑ y, DvQ x (m t) (vh t x) y * u t y := by
    intro t
    simp only [fsm_vForcing, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hdiff : ∀ t, fsm_vForcing DvQ (m t) (vh t) (vt t) ⬝ᵥ u t -
      mt t ⬝ᵥ fsm_adjCost M Dmf (m t) (vh t) =
      fsm_focRun DvQ Dvf (m t) (vh t) (vt t) (u t) -
        fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t) := by
    intro t
    rw [hP1, hP2, fsm_focRun]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    have : ∀ x, m t x * (∑ y, DvQ x (m t) (vh t x) y * u t y) * vt t x =
        m t x * vt t x * ∑ y, DvQ x (m t) (vh t x) y * u t y := fun x => by ring
    simp only [this]
    have : ∀ x, m t x * Dvf x (m t) (vh t x) * vt t x =
        Dvf x (m t) (vh t x) * vt t x * m t x := fun x => by ring
    simp only [this]
    ring
  have hdual := fsm_duality hT hmt.2 hu (by
    simp only [hdiff]
    exact hc.sub ha)
  simp only [hdiff, hmt.1, zero_dotProduct, sub_zero] at hdual
  rw [intervalIntegral.integral_sub hc ha] at hdual
  -- the terminal term is `⟨m̃(T), u(T)⟩`
  have hterm : ∑ x, (M.h x (m T) * mt T x + m T x * ∑ ξ, Dmh x (m T) ξ * mt T ξ) =
      mt T ⬝ᵥ u T := by
    rw [huT]
    have hs := fsm_sum_swap (m T) (mt T) (fun x ξ => Dmh x (m T) ξ)
    have hh : ∑ x, M.h x (m T) * mt T x = ∑ x, mt T x * M.h x (m T) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [fsm_adjTerminal, dotProduct, Finset.sum_add_distrib, mul_add]
    rw [hs, hh, add_comm]
  rw [fsm_gateaux, hterm]
  linarith

/-- BFY, (4.7), p. 17 [level (a)]: finite-state form (the fundamental lemma of the calculus of
variations, weighted by `m`): if `∫₀ᵀ ∑_x m_x G_x ṽ_x dt = 0` for every continuous direction
`ṽ`, with `m` and `G` continuous, then `m_x(t) G_x(t) = 0` on `[0, T]`. With
`G = ∂f/∂v + ∑_y ∂Q(y)/∂v u_y = ∂L/∂v(x, m, v̂, u)`, which by `eq_4_5` is the Gâteaux
derivative, this is the first-order condition (4.7) wherever `m_x(t) > 0`. -/
theorem eq_4_7 {T : ℝ} (hT : 0 < T) {m G : ℝ → X → ℝ}
    (hm : ∀ x, ContinuousOn (m · x) (Icc 0 T)) (hG : ∀ x, ContinuousOn (G · x) (Icc 0 T))
    (hstat : ∀ vt : ℝ → X → ℝ, (∀ x, ContinuousOn (vt · x) (Icc 0 T)) →
      ∫ t in (0)..T, ∑ x, m t x * G t x * vt t x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x, m t x * G t x = 0 := by
  have hmG : ∀ x, ContinuousOn (fun t => m t x * G t x) (Icc 0 T) := fun x => (hm x).mul (hG x)
  have h0 := hstat (fun t x => m t x * G t x) hmG
  intro t ht x
  by_contra hne
  have hpos : 0 < ∫ s in (0)..T, ∑ y, m s y * G s y * (m s y * G s y) := by
    refine intervalIntegral.integral_pos hT (continuousOn_finsetSum _ fun y _ =>
      (hmG y).mul (hmG y)) (fun s _ => Finset.sum_nonneg fun y _ => mul_self_nonneg _)
      ⟨t, ht, ?_⟩
    calc 0 < m t x * G t x * (m t x * G t x) := mul_self_pos.2 hne
      _ ≤ ∑ y, m t y * G t y * (m t y * G t y) :=
        Finset.single_le_sum (f := fun y => m t y * G t y * (m t y * G t y))
          (fun y _ => mul_self_nonneg _) (Finset.mem_univ x)
  linarith

/-- **Envelope theorem** (finite-dimensional, along a line): if `H ≤ L` everywhere with equality
at `0`, and both are differentiable at `0`, their derivatives agree. -/
theorem fsm_envelope {Hf Lf : ℝ → ℝ} {H' L' : ℝ} (hle : ∀ θ, Hf θ ≤ Lf θ) (heq : Hf 0 = Lf 0)
    (hH : HasDerivAt Hf H' 0) (hL : HasDerivAt Lf L' 0) : H' = L' := by
  have hmin : IsLocalMin (fun θ => Lf θ - Hf θ) 0 :=
    Filter.Eventually.of_forall fun θ => by simp only [heq, sub_self]; linarith [hle θ]
  have := hmin.hasDerivAt_eq_zero (hL.sub hH)
  linarith

/-- BFY, (4.10), p. 17 [level (a)]: finite-state form (finite action set): if `v̂` minimises
`L(ξ, m, ·, q)` and both `θ ↦ H(ξ, m + θm̃, q)` and `θ ↦ L(ξ, m + θm̃, v̂, q)` are
differentiable at `0`, their derivatives agree: `∂H/∂m · m̃ = (∂f/∂m + q·∂g/∂m) · m̃` at `v̂`. -/
theorem eq_4_10 {V : Type*} [Finite V] (M : fsm_Model X V) {ξ : X} {m mt q : X → ℝ} {vhat : V}
    (hmin : ∀ v, fsm_lag M ξ m vhat q ≤ fsm_lag M ξ m v q) {H' L' : ℝ}
    (hH : HasDerivAt (fun θ : ℝ => fsm_ham M ξ (m + θ • mt) q) H' 0)
    (hL : HasDerivAt (fun θ : ℝ => fsm_lag M ξ (m + θ • mt) vhat q) L' 0) : H' = L' := by
  refine fsm_envelope (fun θ => ciInf_le (Set.finite_range _).bddBelow vhat) ?_ hH hL
  simp only [zero_smul, add_zero]
  exact fsm_ham_eq_lag M hmin

/-- BFY, (3.8) and (4.11), pp. 12, 17 [level (a)]: finite-state form (finite action set): the
envelope property `D_q H(x, m, q) = G(x, m, q)`: if `v̂` minimises `L(x, m, ·, q)` and
`θ ↦ H(x, m, q + θq̃)` is differentiable at `0`, its derivative is
`∑_y Q(x, m, v̂)(y) q̃_y`. -/
theorem fsm_envelope_q {V : Type*} [Finite V] (M : fsm_Model X V) {x : X} {m q qt : X → ℝ}
    {vhat : V} (hmin : ∀ v, fsm_lag M x m vhat q ≤ fsm_lag M x m v q) {H' : ℝ}
    (hH : HasDerivAt (fun θ : ℝ => fsm_ham M x m (q + θ • qt)) H' 0) :
    H' = ∑ y, M.Q x m vhat y * qt y := by
  have hLf : (fun θ : ℝ => fsm_lag M x m vhat (q + θ • qt)) =
      fun θ => fsm_lag M x m vhat q + θ * ∑ y, M.Q x m vhat y * qt y := by
    funext θ
    simp only [fsm_lag, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hL : HasDerivAt (fun θ : ℝ => fsm_lag M x m vhat (q + θ • qt))
      (∑ y, M.Q x m vhat y * qt y) 0 := by
    rw [hLf]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ y, M.Q x m vhat y * qt y)).const_add
      (fsm_lag M x m vhat q)
  refine fsm_envelope (fun θ => ciInf_le (Set.finite_range _).bddBelow vhat) ?_ hH hL
  simp only [zero_smul, add_zero]
  exact fsm_ham_eq_lag M hmin

/-- BFY, (4.14)–(4.15), p. 19 [level (a)]: finite-state form: for a feedback `v` with
McKean–Vlasov law `p` (from `m₀`), and `u` solving the linear equation (4.14)
`−u̇ = A_v(p) u + f(·, p, v)`, `u(T) = h(·, p(T))`, the cost is `J(v, p) = ⟨m₀, u(0)⟩`. -/
theorem eq_4_15 {V : Type*} (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ}
    {v : ℝ → X → V} {p u : ℝ → X → ℝ} (hp : fsm_IsLaw M T m₀ p v p)
    (hu : fsm_IsSol (fsm_bwField (fsm_genPath M p v) fun t x => M.f x (p t) (v t x)) T u)
    (huT : ∀ x, u T x = M.h x (p T))
    (hint : IntervalIntegrable (fsm_runCost M p v p) volume 0 T) :
    fsm_cost M T p v p = m₀ ⬝ᵥ u 0 := by
  have h := fsm_cost_eq_initial hT hp.2.1 hu (funext huT) hint
  rw [← hp.1, ← h]
  rfl

/-- BFY, p. 20 [level (a)]: the cost-difference (spike) identity, finite-state, regrouped:
let `m` be the McKean–Vlasov law of `v̂` and `m̄` that of any feedback `v̄` (both from `m₀`), and
let `u` solve `−u̇ = L(x, m, v̂, u) + Φ`, `u(T) = h(·, m(T)) + Ψ` (for the MFTC adjoint system
(4.12), `Φ = ∫ ∂H/∂m · m` and `Ψ = ∫ ∂h/∂m · m(T)`). Then
`J(v̄, m̄) − J(v̂, m) = ∫₀ᵀ [∑ m̄ (L(m, v̄, u) − L(m, v̂, u)) + ∑ m̄ (L(m̄, v̄, u) − L(m, v̄, u))
− ∑ (m̄ − m) Φ] dt + ∑ m̄(T) h(m̄(T)) − ∑ m(T) h(m(T)) − ⟨m̄(T) − m(T), u(T)⟩`. -/
theorem fsm_cost_difference {V : Type*} (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T)
    {m₀ : X → ℝ} {vh vb : ℝ → X → V} {m mb u Φ : ℝ → X → ℝ}
    (hm : fsm_IsLaw M T m₀ m vh m) (hmb : fsm_IsLaw M T m₀ mb vb mb)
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
  -- the derivative of `⟨m̄ − m, u⟩`
  set D : ℝ → ℝ := fun t => ψ t - fsm_runCost M mb vb mb t + fsm_runCost M m vh m t with hD
  have hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (mb s - m s) ⬝ᵥ u s) (D t)
      (Icc 0 T) t := by
    intro t ht
    have h := fsm_hasDerivWithinAt_dot ((hmb.2.1 t ht).sub (hm.2.1 t ht)) (hu t ht)
    convert h using 1
    rw [sub_dotProduct, fsm_fpField, fsm_fpField, ← dotProduct_mulVec, ← dotProduct_mulVec]
    simp only [hD, hψdef, fsm_runCost, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fsm_lag, mulVec, dotProduct, fsm_genPath, fsm_gen, Matrix.of_apply]
    ring
  have hDi : IntervalIntegrable D volume 0 T := (hψ.sub hintb).add hint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩)) hDi
  rw [hD, intervalIntegral.integral_add (hψ.sub hintb) hint,
    intervalIntegral.integral_sub hψ hintb, hm.1, hmb.1, sub_self, zero_dotProduct] at hftc
  simp only [fsm_cost]
  linarith

end BFY.FiniteStateMFG
