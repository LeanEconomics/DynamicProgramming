/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PartialInformation.KFFilter
import Mathlib.Probability.ConditionalExpectation

/-!
# Stochastic linear difference equations

Ljungqvist and Sargent (LS), §2.4–§2.4.4, pp. 42–49.

The state `x_{t+1} = Ax_t + Cw_{t+1}` (2.4.1) is Miao's model `var_Model` (copied into
`Miao.PartialInformation`): `x₀` square integrable and `ℱ₀`-measurable, and `w` a martingale
difference sequence with `E_tw_{t+1}w'_{t+1} = I`, i.e. **Assumption A2** (2.4.2). Moments are
`var_mean` (`Ex`) and `var_mom` (`EXY'`).

* Examples 1–3 (pp. 44): the second-order autoregression with a constant (`lss_example1`), the
  ARMA(1, 1) (`lss_example2`) and the fourth-order VAR in companion form (2.4.5)
  (`lss_example3`), as pathwise equivalences.
* Assumptions A1–A3: shocks independent of the past with mean `0` and identity covariance (the
  part of A1 that is used) satisfy A2 (`lss_A1_implies_A2`), and A2 implies the white noise A3
  (`lss_A2_implies_A3`).
* Definition 2.4.2 (`lss_IsStable`); the special form (2.4.6) (`lss_blockA`): its powers
  (`lss_block_pow`), the unit eigenvectors `(µ₁, 0)` (`lss_block_unit_eigvec`), `x_{1,t} = x_{1,0}`
  (`lss_block_first_const`) and `µ_t → (µ_{1,0}, 0)` (`lss_block_mean_tendsto`).
* First and second moments: (2.4.7) (`eq_2_4_7`), (2.4.8) (`eq_2_4_8`), the centred recursion
  (2.4.9) (`eq_2_4_9`), `Σ_{t+1} = AΣ_tA' + CC'` (`lss_cov_rec`), the Lyapunov equation (2.4.10)
  under Condition A1 (`eq_2_4_10`), the autocovariances (2.4.11) (`eq_2_4_11`) and their images
  (2.4.12) (`eq_2_4_12`); the table of §2.4.2: `E(x_t − E₀x_t)(x_t − E₀x_t)' =
  Σ_{h<t}AʰCC'A'ʰ` (`lss_table_cond_cov`).
* Impulse responses (§2.4.3): (2.4.14) (`eq_2_4_14`), (2.4.15) (`eq_2_4_15`), (2.4.16)
  (`eq_2_4_16`) and `hⱼ = AʲC` (`lss_impulse_response`).
* Prediction (§2.4.4): `E_tx_{t+j} = Aʲx_t` (2.4.17) (`eq_2_4_17`); the Neumann series for a
  stable matrix (`lss_neumann`) and the discounted forecast (2.4.18)
  `Σⱼ βʲGAʲx = G(I − βA)⁻¹x` (`eq_2_4_18`).

**Departures.** The book's Assumption A1 (i.i.d. Gaussian shocks) is used only through
independence of `w_{t+1}` from the past, mean zero and `Ew_{t+1}w'_{t+1} = I`, which is what
`lss_A1_implies_A2` assumes. That A3 does not imply A2 is Miao's `whiteNoise_not_mds`. The
moments are proved for Assumption A2 (Miao's model), not for the weaker A3. In the discounted
forecast (2.4.18) the conditional expectation is applied term by term to (2.4.17).
-/

namespace LS.TimeSeries

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Miao.PartialInformation

/-! ### Examples 1–3 (p. 44) -/

/-- **Example 1** (LS, p. 44): `z_{t+1} = α + ρ₁z_t + ρ₂z_{t−1} + w_{t+1}` in the form (2.4.3)
with state `[z_t z_{t−1} 1]'` (here `z_t` is `z (t + 1)`). -/
theorem lss_example1 (α ρ₁ ρ₂ : ℝ) (z w : ℕ → ℝ) :
    (∀ t, ![z (t + 2), z (t + 1), 1] =
      !![ρ₁, ρ₂, α; 1, 0, 0; 0, 0, 1] *ᵥ ![z (t + 1), z t, 1] + w (t + 1) • ![1, 0, 0]) ↔
      ∀ t, z (t + 2) = α + ρ₁ * z (t + 1) + ρ₂ * z t + w (t + 1) := by
  constructor
  · intro h t
    have := congrFun (h t) 0
    simp at this
    linarith
  · intro h t
    funext i
    fin_cases i <;> simp [h t]
    all_goals ring

/-- **Example 2** (LS, p. 44): `z_{t+1} = ρz_t + w_{t+1} + γw_t` in the form (2.4.3) with state
`[z_t w_t]'` and observation `z_t = [1 0]x_t`. -/
theorem lss_example2 (ρ γ : ℝ) (z w : ℕ → ℝ) :
    (∀ t, ![z (t + 1), w (t + 1)] = !![ρ, γ; 0, 0] *ᵥ ![z t, w t] + w (t + 1) • ![1, 1]) ↔
      ∀ t, z (t + 1) = ρ * z t + w (t + 1) + γ * w t := by
  constructor
  · intro h t
    have := congrFun (h t) 0
    simp at this
    linarith
  · intro h t
    funext i
    fin_cases i <;> simp [h t]
    all_goals ring

/-- The companion matrix of (2.4.5) for the fourth-order vector autoregression (2.4.4): block row
`0` is `[A₁ A₂ A₃ A₄]`, block row `a + 1` is the identity in block column `a`. -/
def lss_companion {n : Type*} [DecidableEq n] (A : Fin 4 → Matrix n n ℝ) :
    Matrix (Fin 4 × n) (Fin 4 × n) ℝ :=
  fun p q => if p.1 = 0 then A q.1 p.2 q.2 else if q.1.val + 1 = p.1.val ∧ p.2 = q.2 then 1 else 0

/-- **Example 3** (LS, p. 44): the VAR (2.4.4) `z_{t+1} = Σ_{j=1}^4 Aⱼz_{t+1−j} + C_yw_{t+1}` is
the first-order system (2.4.5) with state `[z_t z_{t−1} z_{t−2} z_{t−3}]'` (here `z_t` is
`z (t + 3)`). -/
theorem lss_example3 {n : Type*} [Fintype n] [DecidableEq n] (A : Fin 4 → Matrix n n ℝ)
    (z : ℕ → n → ℝ) (e : ℕ → n → ℝ) :
    (∀ t, (fun p : Fin 4 × n => z (t + 4 - p.1.val) p.2) =
      lss_companion A *ᵥ (fun p : Fin 4 × n => z (t + 3 - p.1.val) p.2) +
        fun p => if p.1 = 0 then e (t + 1) p.2 else 0) ↔
      ∀ t, z (t + 4) = ∑ j : Fin 4, A j *ᵥ z (t + 3 - j.val) + e (t + 1) := by
  have hrow : ∀ (t : ℕ) (a : Fin 4) (i : n), (lss_companion A *ᵥ
      (fun p : Fin 4 × n => z (t + 3 - p.1.val) p.2)) (a, i) =
      if a = 0 then (∑ j : Fin 4, A j *ᵥ z (t + 3 - j.val)) i
      else z (t + 3 - (a.val - 1)) i := by
    intro t a i
    simp only [mulVec, dotProduct, lss_companion, Fintype.sum_prod_type]
    by_cases ha : a = 0
    · simp only [ha, ite_true, Finset.sum_apply]
      rfl
    · simp only [ha, ite_false]
      rw [Finset.sum_eq_single ⟨a.val - 1, by omega⟩]
      · rw [Finset.sum_eq_single i]
        · have : (a.val - 1) + 1 = a.val := by have := Fin.pos_iff_ne_zero.2 ha; omega
          simp [this]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ¬ (b.val + 1 = a.val) := by
          intro h; apply hb; ext; simp; omega
        simp [this]
      · simp
  constructor
  · intro h t
    funext i
    have := congrFun (h t) (0, i)
    rw [Pi.add_apply, hrow] at this
    simpa using this
  · intro h t
    funext p
    obtain ⟨a, i⟩ := p
    rw [Pi.add_apply, hrow]
    by_cases ha : a = 0
    · subst ha
      simp [h t, Pi.add_apply]
    · simp only [ha, ite_false, add_zero]
      congr 1
      have := a.isLt
      have := Fin.pos_iff_ne_zero.2 ha
      omega

/-! ### Assumptions A1–A3 -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] in
/-- LS, p. 43: Assumption A1 implies Assumption A2. If each `w_{t+1}` is independent of the
information `ℱ_t`, has mean zero and `Ew_{t+1}w'_{t+1} = I` (as an i.i.d. `N(0, I)` sequence
does), then `E[w_{t+1} | ℱ_t] = 0` and `E[w_{t+1}w'_{t+1} | ℱ_t] = I` (2.4.2). -/
theorem lss_A1_implies_A2 [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {w : ℕ → Ω → k → ℝ}
    (hmem : ∀ t i, MemLp (fun ω => w t ω i) 2 μ) (hmeas : ∀ t i, Measurable[ℱ t] fun ω => w t ω i)
    (hind : ∀ t, Indep (MeasurableSpace.comap (w (t + 1)) MeasurableSpace.pi) (ℱ t) μ)
    (hmean : ∀ t i, ∫ ω, w (t + 1) ω i ∂μ = 0)
    (hvar : ∀ t i j, ∫ ω, w (t + 1) ω i * w (t + 1) ω j ∂μ = if i = j then 1 else 0) :
    var_ShockMDS μ ℱ w := by
  have hcoord : ∀ t i, Measurable[MeasurableSpace.comap (w (t + 1)) MeasurableSpace.pi]
      fun ω => w (t + 1) ω i := fun t i =>
    (measurable_pi_apply i).comp (Measurable.of_comap_le le_rfl)
  have hle : ∀ t, MeasurableSpace.comap (w (t + 1)) MeasurableSpace.pi ≤ m0 := fun t =>
    (measurable_pi_iff.2 fun i => (hmeas (t + 1) i).mono (ℱ.le (t + 1)) le_rfl).comap_le
  refine ⟨hmem, hmeas, fun t i => ?_, fun t i j => ?_⟩
  · have h := condExp_indep_eq (hle t) (ℱ.le t) (hcoord t i).stronglyMeasurable (hind t)
    refine h.trans (Eventually.of_forall fun ω => ?_)
    simp [hmean t i]
  · have h := condExp_indep_eq (hle t) (ℱ.le t)
      ((hcoord t i).mul (hcoord t j)).stronglyMeasurable (hind t)
    refine h.trans (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    exact hvar t i j

omit [Fintype k] in
/-- LS, p. 43: Assumption A2 implies Assumption A3: the shocks are a white noise with
`Ew_{t+1} = 0`, `Ew_{t+1}w'_{s+1} = 0` (`s ≠ t`) and `Ew_{t+1}w'_{t+1} = I`. -/
theorem lss_A2_implies_A3 {ℱ : Filtration ℕ m0} [IsProbabilityMeasure μ] {w : ℕ → Ω → k → ℝ}
    (hw : var_ShockMDS μ ℱ w) : var_IsWhiteNoise μ (fun t => w (t + 1)) 1 :=
  mds_whiteNoise hw

/-! ### Definition 2.4.2 and the special form (2.4.6) -/

/-- **Definition 2.4.2** (LS, p. 45): a real square matrix is **stable** if all its eigenvalues
are strictly less than one in modulus. -/
def lss_IsStable {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Prop :=
  IsStableMatrix (A.map Complex.ofRealHom)

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The transition matrix `[[1, 0], [0, Ã]]` of (2.4.6) (LS, p. 45), the first block being the
constant. -/
def lss_blockA (At : Matrix m m ℝ) : Matrix (Unit ⊕ m) (Unit ⊕ m) ℝ :=
  Matrix.fromBlocks 1 0 0 At

/-- LS, (2.4.6), p. 45: `Aᵗ = [[1, 0], [0, Ãᵗ]]`. -/
theorem lss_block_pow (At : Matrix m m ℝ) (t : ℕ) :
    lss_blockA At ^ t = Matrix.fromBlocks 1 0 0 (At ^ t) := by
  induction t with
  | zero => simp [lss_blockA, Matrix.fromBlocks_one]
  | succ t ih => rw [pow_succ, ih, lss_blockA, Matrix.fromBlocks_multiply]; simp [pow_succ]

/-- LS, p. 45: for stable `Ã`, `(A − I)µ = 0` iff `µ₂ = 0`: the unit eigenvectors of `A` are
`(µ₁, 0)` with `µ₁` arbitrary. -/
theorem lss_block_unit_eigvec {At : Matrix m m ℝ} (hA : lss_IsStable At)
    (v : Unit ⊕ m → ℝ) : (lss_blockA At - 1) *ᵥ v = 0 ↔ ∀ i, v (Sum.inr i) = 0 := by
  have hfix : ∀ u : m → ℝ, At *ᵥ u = u → u = 0 := by
    intro u hu
    have hpow : ∀ t, At ^ t *ᵥ u = u := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, ← mulVec_mulVec, hu, ih]
    have h := tendsto_of_isStableMatrix At hA u
    simp only [hpow] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  rw [sub_mulVec, one_mulVec, sub_eq_zero]
  constructor
  · intro h i
    have h2 : At *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr := by
      funext j
      have := congrFun h (Sum.inr j)
      simpa [lss_blockA, Matrix.fromBlocks_mulVec] using this
    exact congrFun (hfix _ h2) i
  · intro h
    funext p
    rcases p with u | i
    · simp [lss_blockA, mulVec, dotProduct, h]
    · simp [lss_blockA, mulVec, dotProduct, h]

omit [DecidableEq k] in
omit [DecidableEq m] in
/-- LS, p. 45: the first equation of (2.4.6) gives `x_{1,t+1} = x_{1,t}`, hence
`x_{1,t} = x_{1,0}` for all `t`. -/
theorem lss_block_first_const {At : Matrix m m ℝ} {Ct : Matrix m k ℝ} {x : ℕ → Unit ⊕ m → ℝ}
    {w : ℕ → k → ℝ}
    (hx : ∀ t, x (t + 1) = lss_blockA At *ᵥ x t + Matrix.fromRows 0 Ct *ᵥ w (t + 1)) (t : ℕ) :
    x t (Sum.inl ()) = x 0 (Sum.inl ()) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hx t]
    simp [lss_blockA, Matrix.fromBlocks_mulVec, ih]

/-- LS, p. 46 (and footnote 6), under Condition A2: the means `µ_t = Aᵗµ₀` converge to the unit
eigenvector `(µ_{1,0}, 0)`. -/
theorem lss_block_mean_tendsto {At : Matrix m m ℝ} (hA : lss_IsStable At)
    (μ0 : Unit ⊕ m → ℝ) :
    Tendsto (fun t => lss_blockA At ^ t *ᵥ μ0) atTop
      (𝓝 (Sum.elim (fun u => μ0 (Sum.inl u)) 0)) := by
  have h := tendsto_of_isStableMatrix At hA (μ0 ∘ Sum.inr)
  rw [tendsto_pi_nhds]
  rintro (u | i)
  · simp [lss_block_pow, mulVec, dotProduct]
  · have hi := (continuous_apply i).tendsto _ |>.comp h
    simpa [lss_block_pow, mulVec, dotProduct, Function.comp_def] using hi

/-! ### First and second moments -/

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ℱ : Filtration ℕ m0} {A : Matrix n n ℝ} {C : Matrix n k ℝ} {x : ℕ → Ω → n → ℝ}
  {w : ℕ → Ω → k → ℝ}

omit [DecidableEq n] in
/-- LS, (2.4.7), p. 46: taking expectations of (2.4.1), `µ_{t+1} = Aµ_t`. -/
theorem eq_2_4_7 [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) (t : ℕ) :
    var_mean μ (x (t + 1)) = A *ᵥ var_mean μ (x t) :=
  var_mean_rec h t

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
/-- LS, (2.4.8), p. 46: a stationary mean, `µ_{t+1} = µ_t = µ` with `µ_{t+1} = Aµ_t`, satisfies
`(I − A)µ = 0`. -/
theorem eq_2_4_8 [DecidableEq n] {μv : n → ℝ} (hμ : A *ᵥ μv = μv) : (1 - A) *ᵥ μv = 0 := by
  rw [sub_mulVec, one_mulVec, hμ, sub_self]

/-- The centred state `x_t − µ_t`. -/
noncomputable def lss_centred (μ : Measure Ω) (x : ℕ → Ω → n → ℝ) (t : ℕ) : Ω → n → ℝ :=
  fun ω => x t ω - var_mean μ (x t)

omit [DecidableEq n] in
/-- LS, (2.4.9), p. 46: `x_{t+1} − µ_{t+1} = A(x_t − µ_t) + Cw_{t+1}`; the centred state is again
a solution of (2.4.1) with the same shocks. -/
theorem eq_2_4_9 [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) :
    var_Model n μ ℱ A C (lss_centred μ x) w := by
  refine ⟨fun t ω => ?_, fun i => ?_, fun i => ?_, h.shock⟩
  · simp only [lss_centred, h.eq21 t ω, var_mean_rec h t, mulVec_sub]
    abel
  · exact (h.z0_memLp i).sub (memLp_const _)
  · exact (h.z0_meas i).sub measurable_const

/-- The covariance matrix `Σ_t = E(x_t − µ_t)(x_t − µ_t)'`. -/
noncomputable def lss_cov (μ : Measure Ω) (x : ℕ → Ω → n → ℝ) (t : ℕ) : Matrix n n ℝ :=
  var_mom μ (lss_centred μ x t) (lss_centred μ x t)

omit [DecidableEq n] in
/-- LS, p. 46: the covariance matrices obey `Σ_{t+1} = AΣ_tA' + CC'`. -/
theorem lss_cov_rec [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) (t : ℕ) :
    lss_cov μ x (t + 1) = A * lss_cov μ x t * Aᵀ + C * Cᵀ :=
  var_mom_rec (eq_2_4_9 h) t

/-- LS, (2.4.10), p. 47, under Condition A1 (`A` stable): the discrete Lyapunov equation
`Σ∞ = AΣ∞A' + CC'` has exactly one solution, `Σⱼ AʲCC'A'ʲ`, and `Σ_t → Σ∞` from any initial
covariance. -/
theorem eq_2_4_10 [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) (hA : lss_IsStable A) :
    var_lyapMap A (C * Cᵀ) (var_lyapSol A (C * Cᵀ)) = var_lyapSol A (C * Cᵀ) ∧
      (∀ S, A * S * Aᵀ + C * Cᵀ = S → S = var_lyapSol A (C * Cᵀ)) ∧
      ∀ i j, Tendsto (fun t => lss_cov μ x t i j) atTop (𝓝 (var_lyapSol A (C * Cᵀ) i j)) :=
  ⟨lyap_fixed A hA _, fun S hS => lyap_unique A hA _ S hS,
    var_mom_tendsto (eq_2_4_9 h) hA⟩

/-- LS, (2.4.11), p. 47: the autocovariances `Σ_{t+j,t} = E(x_{t+j} − µ_{t+j})(x_t − µ_t)' =
AʲΣ_t`. -/
theorem eq_2_4_11 [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) (t j : ℕ) :
    var_mom μ (lss_centred μ x (t + j)) (lss_centred μ x t) = A ^ j * lss_cov μ x t :=
  var_autocov (eq_2_4_9 h) t j

/-- LS, (2.4.12), p. 47: for `y_t = Gx_t`,
`E(y_{t+j} − µ_{y,t+j})(y_t − µ_{y,t})' = GΣ_{t+j,t}G' = GAʲΣ_tG'`. -/
theorem eq_2_4_12 [IsProbabilityMeasure μ] {p : Type*} (h : var_Model n μ ℱ A C x w)
    (G : Matrix p n ℝ) (t j : ℕ) :
    var_mom μ (kf_app G (lss_centred μ x (t + j))) (kf_app G (lss_centred μ x t)) =
      G * (A ^ j * lss_cov μ x t) * Gᵀ := by
  classical
  have hc := eq_2_4_9 h
  rw [kf_mom_app_left (fun i => hc.z_memLp _ i) (kf_L2_app (fun i => hc.z_memLp _ i) G),
    kf_mom_app_right (fun i => hc.z_memLp _ i) (fun i => hc.z_memLp _ i), eq_2_4_11 h]
  simp only [Matrix.mul_assoc]

/-- LS, the table of §2.4.2, p. 48: when `x₀` is known (`Σ₀ = 0`),
`E(x_t − E₀x_t)(x_t − E₀x_t)' = Σ_{h<t} AʰCC'A'ʰ`. -/
theorem lss_table_cond_cov [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w)
    (h0 : lss_cov μ x 0 = 0) (t : ℕ) :
    lss_cov μ x t = ∑ j ∈ Finset.range t, A ^ j * (C * Cᵀ) * (A ^ j)ᵀ := by
  have := var_mom_iterate (eq_2_4_9 h) t
  rw [lss_cov, this]
  change (var_lyapMap A (C * Cᵀ))^[t] (lss_cov μ x 0) = _
  rw [h0, var_lyap_iterate]
  simp

/-! ### Impulse responses (§2.4.3) -/

omit [DecidableEq n] [DecidableEq k] in
/-- LS, (2.4.14), p. 48: iterating (2.4.1), `x_t = Aᵗx₀ + Σ_{j<t} AʲCw_{t−j}`. -/
theorem eq_2_4_14 [DecidableEq n] {x : ℕ → n → ℝ} {e : ℕ → k → ℝ}
    (hrec : ∀ t, x (t + 1) = A *ᵥ x t + C *ᵥ e (t + 1)) (t : ℕ) :
    x t = (A ^ t) *ᵥ x 0 + ∑ j ∈ Finset.range t, (A ^ j * C) *ᵥ e (t - j) := by
  simpa using var_ma_shift hrec 0 t

omit [DecidableEq k] in
/-- LS, (2.4.15), p. 48: `y_t = GAᵗx₀ + G Σ_{j<t} AʲCw_{t−j}`. -/
theorem eq_2_4_15 {p : Type*} {x : ℕ → n → ℝ} {e : ℕ → k → ℝ}
    (hrec : ∀ t, x (t + 1) = A *ᵥ x t + C *ᵥ e (t + 1)) (G : Matrix p n ℝ) (t : ℕ) :
    G *ᵥ x t = G *ᵥ ((A ^ t) *ᵥ x 0) + G *ᵥ ∑ j ∈ Finset.range t, (A ^ j * C) *ᵥ e (t - j) := by
  rw [eq_2_4_14 hrec t, mulVec_add]

/-- LS, (2.4.16), p. 49: when `x₀` is known, the `t`-step conditional covariance of `y_t = Gx_t`
is `G[Σ_{h<t} AʰCC'A'ʰ]G'`. -/
theorem eq_2_4_16 [IsProbabilityMeasure μ] {p : Type*} (h : var_Model n μ ℱ A C x w)
    (h0 : lss_cov μ x 0 = 0) (G : Matrix p n ℝ) (t : ℕ) :
    var_mom μ (kf_app G (lss_centred μ x t)) (kf_app G (lss_centred μ x t)) =
      G * (∑ j ∈ Finset.range t, A ^ j * (C * Cᵀ) * (A ^ j)ᵀ) * Gᵀ := by
  classical
  have := eq_2_4_12 h G t 0
  rw [pow_zero, Matrix.one_mul, lss_table_cond_cov h h0] at this
  simpa using this

omit [DecidableEq k] in
/-- LS, p. 48–49: the impulse response function. A shock `v` to `w_{s+1}` changes `x_{s+1+j}` by
`hⱼv = AʲCv` and leaves `x` unchanged before `s + 1`. -/
theorem lss_impulse_response {x x' : ℕ → n → ℝ} {e e' : ℕ → k → ℝ}
    (hrec : ∀ t, x (t + 1) = A *ᵥ x t + C *ᵥ e (t + 1))
    (hrec' : ∀ t, x' (t + 1) = A *ᵥ x' t + C *ᵥ e' (t + 1)) (h0 : x' 0 = x 0) (s : ℕ)
    (v : k → ℝ) (he : ∀ t, e' t = if t = s + 1 then e t + v else e t) :
    (∀ t ≤ s, x' t = x t) ∧ ∀ j, x' (s + 1 + j) - x (s + 1 + j) = (A ^ j * C) *ᵥ v :=
  var_impulse_response hrec hrec' h0 s v he

/-! ### Prediction (§2.4.4) -/

/-- LS, (2.4.17), p. 49: `E_tx_{t+j} = Aʲx_t`, where `E_t` conditions on `ℱ_t ⊇ σ(x_t, …, x₀)`. -/
theorem eq_2_4_17 [IsProbabilityMeasure μ] (h : var_Model n μ ℱ A C x w) (t j : ℕ) (i : n) :
    μ[fun ω => x (t + j) ω i | ℱ t] =ᵐ[μ] fun ω => (A ^ j *ᵥ x t ω) i := by
  induction j generalizing i with
  | zero =>
    simp only [add_zero, pow_zero, one_mulVec]
    exact (condExp_of_stronglyMeasurable (ℱ.le t) (h.z_meas t i).stronglyMeasurable
      ((h.z_memLp t i).integrable one_le_two)).eventuallyEq
  | succ j ih =>
    have hrec : (fun ω => x (t + (j + 1)) ω i) =
        ∑ c, (fun ω => A i c * x (t + j) ω c) + ∑ l, fun ω => C i l * w (t + j + 1) ω l := by
      funext ω
      rw [← Nat.add_assoc, h.eq21]
      simp [mulVec, dotProduct, Finset.sum_apply]
    rw [hrec]
    have hx : ∀ c, Integrable (fun ω => A i c * x (t + j) ω c) μ := fun c =>
      ((h.z_memLp (t + j) c).integrable one_le_two).const_mul _
    have hw : ∀ l, Integrable (fun ω => C i l * w (t + j + 1) ω l) μ := fun l =>
      ((h.shock.memLp (t + j + 1) l).integrable one_le_two).const_mul _
    refine (condExp_add (integrable_finsetSum' _ fun c _ => hx c)
      (integrable_finsetSum' _ fun l _ => hw l) _).trans ?_
    have h1 := condExp_finsetSum (s := Finset.univ) (fun c _ => hx c) (ℱ t)
    have h2 := condExp_finsetSum (s := Finset.univ) (fun l _ => hw l) (ℱ t)
    have hc : ∀ c, μ[fun ω => A i c * x (t + j) ω c | ℱ t] =ᵐ[μ]
        fun ω => A i c * (A ^ j *ᵥ x t ω) c := fun c => by
      have := condExp_smul (μ := μ) (A i c) (fun ω => x (t + j) ω c) (ℱ t)
      have e : (A i c • fun ω => x (t + j) ω c) = fun ω => A i c * x (t + j) ω c := by
        funext ω; simp
      rw [e] at this
      refine this.trans ?_
      filter_upwards [ih c] with ω hω
      simp only [Pi.smul_apply, smul_eq_mul, hω]
    have hl : ∀ l, μ[fun ω => C i l * w (t + j + 1) ω l | ℱ t] =ᵐ[μ] 0 := fun l => by
      have := condExp_smul (μ := μ) (C i l) (fun ω => w (t + j + 1) ω l) (ℱ t)
      have e : (C i l • fun ω => w (t + j + 1) ω l) = fun ω => C i l * w (t + j + 1) ω l := by
        funext ω; simp
      rw [e] at this
      refine this.trans ?_
      have htower := condExp_condExp_of_le (μ := μ) (f := fun ω => w (t + j + 1) ω l)
        (ℱ.mono (Nat.le_add_right t j)) (ℱ.le (t + j))
      have hz : μ[μ[fun ω => w (t + j + 1) ω l | ℱ (t + j)] | ℱ t] =ᵐ[μ] 0 := by
        refine (condExp_congr_ae (h.shock.mds (t + j) l)).trans ?_
        rw [condExp_zero]
      filter_upwards [htower.symm.trans hz] with ω hω
      simp [hω]
    have hsum1 : (∑ c, μ[fun ω => A i c * x (t + j) ω c | ℱ t]) =ᵐ[μ]
        ∑ c, fun ω => A i c * (A ^ j *ᵥ x t ω) c := by
      have := fun c => hc c
      filter_upwards [Filter.eventually_all.2 this] with ω hω
      simp only [Finset.sum_apply, hω]
    have hsum2 : (∑ l, μ[fun ω => C i l * w (t + j + 1) ω l | ℱ t]) =ᵐ[μ] 0 := by
      filter_upwards [Filter.eventually_all.2 hl] with ω hω
      simp only [Finset.sum_apply, hω, Pi.zero_apply, Finset.sum_const_zero]
    filter_upwards [h1, h2, hsum1, hsum2] with ω e1 e2 e3 e4
    rw [Pi.add_apply, e1, e2, e3, e4]
    simp only [Finset.sum_apply, Pi.zero_apply, add_zero]
    rw [pow_succ', ← mulVec_mulVec]
    rfl

omit [DecidableEq k] in
/-- The Neumann series of a stable matrix: `I − M` is invertible and `Σⱼ Mʲv = (I − M)⁻¹v`. -/
theorem lss_neumann {M : Matrix n n ℝ} (hM : lss_IsStable M) (v : n → ℝ) :
    IsUnit (1 - M) ∧ HasSum (fun j : ℕ => M ^ j *ᵥ v) ((1 - M)⁻¹ *ᵥ v) := by
  obtain ⟨K, a, ha0, ha1, hK, hd⟩ := hasGeomDecay_of_isStableMatrix M hM
  have hsum : Summable fun j : ℕ => M ^ j *ᵥ v :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one ha0 ha1).mul_left (K * ‖v‖))
      fun j => by
        refine (hd j v).trans (le_of_eq ?_)
        ring
  have hunit : IsUnit (1 - M) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u u' huu
    have hd0 : M *ᵥ (u - u') = u - u' := by
      have : (1 - M) *ᵥ (u - u') = 0 := by rw [mulVec_sub, huu, sub_self]
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at this
      exact this.symm
    have hpow : ∀ t, M ^ t *ᵥ (u - u') = u - u' := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, ← mulVec_mulVec, hd0, ih]
    have h := tendsto_of_isStableMatrix M hM (u - u')
    simp only [hpow] at h
    exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h)
  refine ⟨hunit, ?_⟩
  have hfix : (1 - M) *ᵥ ∑' j : ℕ, M ^ j *ᵥ v = v := by
    let L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - M))
    have hL : ∀ u, L u = (1 - M) *ᵥ u := fun u => rfl
    rw [← hL, L.map_tsum hsum]
    simp only [hL, sub_mulVec, one_mulVec]
    have hs' : Summable fun j : ℕ => M ^ (j + 1) *ᵥ v := (summable_nat_add_iff 1).2 hsum
    have hterm : ∀ j : ℕ, M ^ j *ᵥ v - M *ᵥ (M ^ j *ᵥ v) = M ^ j *ᵥ v - M ^ (j + 1) *ᵥ v :=
      fun j => by rw [mulVec_mulVec, ← pow_succ']
    simp only [hterm]
    rw [hsum.tsum_sub hs', hsum.tsum_eq_zero_add]
    simp
  have hinv : ∑' j : ℕ, M ^ j *ᵥ v = (1 - M)⁻¹ *ᵥ v := by
    calc ∑' j : ℕ, M ^ j *ᵥ v = (1 - M)⁻¹ *ᵥ ((1 - M) *ᵥ ∑' j : ℕ, M ^ j *ᵥ v) := by
          rw [mulVec_mulVec,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit), one_mulVec]
      _ = (1 - M)⁻¹ *ᵥ v := by rw [hfix]
  rw [← hinv]
  exact hsum.hasSum

omit [DecidableEq k] in
/-- LS, (2.4.18), p. 49: if `βA` is stable, `Σⱼ βʲ GAʲx = G(I − βA)⁻¹x`; with (2.4.17),
`E_t Σⱼ βʲy_{t+j} = G(I − βA)⁻¹x_t`. -/
theorem eq_2_4_18 {p : Type*} {β : ℝ} (hβA : lss_IsStable (β • A))
    (G : Matrix p n ℝ) (v : n → ℝ) :
    HasSum (fun j : ℕ => β ^ j • (G *ᵥ (A ^ j *ᵥ v))) (G *ᵥ ((1 - β • A)⁻¹ *ᵥ v)) := by
  classical
  have h := (lss_neumann hβA v).2
  have hG := h.map (Matrix.mulVecLin G) (Matrix.mulVecLin G).continuous_of_finiteDimensional
  refine hG.congr_fun fun j => ?_
  simp [smul_pow, smul_mulVec]

end LS.TimeSeries
