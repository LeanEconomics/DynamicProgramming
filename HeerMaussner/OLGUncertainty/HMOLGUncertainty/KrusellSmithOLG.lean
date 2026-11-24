/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMOLGUncertainty.Envelope
import IncompleteMarkets.BWKrusellSmith
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Krusell–Smith algorithm for the OLG model (§11.3.4)

Heer and Maußner (HM), §11.3.4, Algorithm 11.3.1, (11.55)–(11.65), pp. 693–708.

* **Aggregate state** (footnotes 77 and 86): with employment given by `L̃ = g_L(Z, K̃)` and
  pensions tied to the steady-state hours `l̄`, factor prices and pensions are functions of
  `(Z, K̃)` (`ksPrices`, `ks_olg_state_sufficient`).
* **Laws of motion** (11.63)–(11.65): the regime-dummy specification
  `y = ω₀ + ω₁x + ω₂1_{Z=Z_b} + ω₃1_{Z=Z_b}x` is the pair of regime-wise linear laws with
  intercepts `ω₀, ω₀ + ω₂` and slopes `ω₁, ω₁ + ω₃` (`lawDummy_good`, `lawDummy_bad`,
  `lawDummy_of_regimes`).
* **Algorithm 11.3.1 as a map** (Steps 3–6): for a FIXED simulated shock path `Z_t` and sample
  `[T₀, T)`, `ksOLGUpdate` regresses (by OLS within each regime, Miao's `bw_olsIntercept`,
  `bw_olsSlope`) `ln K̃_{t+1}` and `ln L̃_t` on `ln K̃_t` and `T̃r_t` on `K̃_t` on the paths
  simulated under the current coefficients, and returns the coefficients in dummy form.
  The book's equilibrium is a fixed point of this update (`ksOLGEquilibrium`). The damped
  update of Step 6 (weight `λ = 0.3`) has the same fixed points (`ksOLG_damped_fixed_iff`), and
  if the simulated paths obey the perceived laws exactly (with variation of `ln K̃_t` in each
  regime) the coefficients are a fixed point (`ksOLG_fixed_point_of_exact`, via Miao's
  `bw_ols_exact`).
* **Correction, ω_K (p. 705)**: read in the order of (11.63), the printed
  `ω_K = (0.0412, 0.0175, 0.9251, −0.0070)` maps every `K̃ ∈ [1.456, 2.184]` in good times to
  `K̃′ < 1.456`, contradicting the stated range of the simulation
  (`p705_omegaK_printed_inconsistent`); with the second and third entries swapped both regime
  fixed points lie in the range (`p705_omegaK_swapped_consistent`).
* **The Euler residual (11.60)**: the residual vanishes at the Euler equation (11.36) only if
  next period's consumption `c′` is read as `(1 + g_A)c̃′` (`eq_11_60_iff`, by homogeneity of
  `u_c`); with detrended `c̃′`, as the surrounding text suggests, it omits the factor
  `(1 + g_A)^{γ(1−η)−1}` (`eq_11_60_detrended_reading_counterexample`).
* **The corner test on p. 700 (correction)**: the text sets `k̃′ = 0` "if `rf(z̃) < 0`" at
  `k̃′ = 0`. With `rf = u_c − βφ^sE[u′_c](1 + (1 − τ^k)r)` the objective has slope proportional to
  `−rf` in `k̃′`, so `rf(0) < 0` means saving pays and `k̃′ = 0` is NOT optimal
  (`p700_negative_residual_not_corner`, with a concrete instance
  `p700_corner_test_counterexample`); the correct test is `rf(0) ≥ 0`, sufficient for a concave
  objective (`p700_corner_test_corrected`).
* `p706_grid_count` (correction): `70 · 2 · 2 · 50 · 2 · 7 = 196,000`, not `28,000`.
-/

namespace HM.OLGUncertainty

open Finset Filter Topology HM.OLGPerfectForesight Miao.IncompleteMarkets

/-! ### Prices as functions of the aggregate state -/

/-- HM, (11.44) and §11.3.4, items 2 and 4: wage, interest rate and pension at aggregate state
`(Z, K̃)` with employment `L̃ = g_L(Z, K̃)`: `w = (1 − α)ZK̃^αL̃^{−α}`,
`r = αZK̃^{α−1}L̃^{1−α} − δ`,
`p̃en = repl·(1 − τ^l − τ^p)wl̄` with the steady-state hours `l̄` (case 1). -/
noncomputable def ksPrices {Z : Type*} (zval : Z → ℝ) (α δ repl τ lbar : ℝ) (gL : Z → ℝ → ℝ)
    (z : Z) (K : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - α) * zval z * K ^ α * gL z K ^ (-α),
    α * zval z * K ^ (α - 1) * gL z K ^ (1 - α) - δ,
    repl * (1 - τ) * ((1 - α) * zval z * K ^ α * gL z K ^ (-α)) * lbar)

/-- **HM, footnotes 77 and 86, pp. 696 and 704.** Since employment is a function of `(Z, K̃)`
and pensions use the fixed steady-state hours `l̄`, two dates with the same `(Z_t, K̃_t)` have
the same wage, interest rate and pension: `(Z, K̃)` is a sufficient aggregate state for the
household. -/
theorem ks_olg_state_sufficient {Z : Type*} (zval : Z → ℝ) (α δ repl τ lbar : ℝ)
    (gL : Z → ℝ → ℝ) {zs : ℕ → Z} {K : ℕ → ℝ} {t t' : ℕ} (hz : zs t = zs t') (hK : K t = K t') :
    ksPrices zval α δ repl τ lbar gL (zs t) (K t)
      = ksPrices zval α δ repl τ lbar gL (zs t') (K t') := by
  rw [hz, hK]

/-! ### Laws of motion with regime dummies (11.63)–(11.65) -/

/-- HM, (11.63)–(11.65), p. 704: `y = ω₀ + ω₁x + ω₂1_{Z=Z_b} + ω₃1_{Z=Z_b}x` (with
`x = ln K̃_t`, `y = ln K̃_{t+1}` or `ln L̃_t`, and `x = K̃_t`, `y = T̃r_t` for transfers). -/
def lawDummy (ω : Fin 4 → ℝ) (bad : Prop) [Decidable bad] (x : ℝ) : ℝ :=
  ω 0 + ω 1 * x + (if bad then ω 2 + ω 3 * x else 0)

/-- In good times the law has intercept `ω₀` and slope `ω₁`. -/
theorem lawDummy_good (ω : Fin 4 → ℝ) (x : ℝ) : lawDummy ω False x = ω 0 + ω 1 * x := by
  simp [lawDummy]

/-- In bad times the law has intercept `ω₀ + ω₂` and slope `ω₁ + ω₃`. -/
theorem lawDummy_bad (ω : Fin 4 → ℝ) (x : ℝ) :
    lawDummy ω True x = (ω 0 + ω 2) + (ω 1 + ω 3) * x := by
  simp [lawDummy]; ring

/-- The dummy coefficients of the regime laws `(b₀^g, b₁^g)` and `(b₀^b, b₁^b)`. -/
def toDummy (b0g b1g b0b b1b : ℝ) : Fin 4 → ℝ := ![b0g, b1g, b0b - b0g, b1b - b1g]

/-- The regime-wise laws are the dummy law with `toDummy` coefficients. -/
theorem lawDummy_of_regimes (b0g b1g b0b b1b x : ℝ) :
    lawDummy (toDummy b0g b1g b0b b1b) False x = b0g + b1g * x ∧
      lawDummy (toDummy b0g b1g b0b b1b) True x = b0b + b1b * x := by
  refine ⟨by simp [lawDummy, toDummy], by simp [lawDummy, toDummy]; ring⟩

/-- `toDummy` recovers dummy coefficients from their regime laws. -/
theorem toDummy_regimes (ω : Fin 4 → ℝ) : toDummy (ω 0) (ω 1) (ω 0 + ω 2) (ω 1 + ω 3) = ω := by
  ext i
  fin_cases i <;> simp [toDummy]

/-! ### Algorithm 11.3.1 as a fixed-point problem for a fixed shock path -/

variable {Z : Type*} [DecidableEq Z]

/-- The coefficients of the three laws `(ω_K, ω_L, ω_Tr)`. -/
abbrev KSCoeffs := (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ)

/-- The periods of the sample `[T₀, T)` in the bad (`b = true`) or good regime. -/
noncomputable def ksRegimeSample (zs : ℕ → Z) (zb : Z) (T0 T : ℕ) (b : Bool) : Finset ℕ :=
  (Finset.Ico T0 T).filter fun t => (zs t = zb) = (b = true)

/-- Regress `y` on `x` within each regime and return dummy coefficients (Step 5). -/
noncomputable def ksRegimeOLS (zs : ℕ → Z) (zb : Z) (T0 T : ℕ) (x y : ℕ → ℝ) : Fin 4 → ℝ :=
  toDummy (bw_olsIntercept (ksRegimeSample zs zb T0 T false) x y)
    (bw_olsSlope (ksRegimeSample zs zb T0 T false) x y)
    (bw_olsIntercept (ksRegimeSample zs zb T0 T true) x y)
    (bw_olsSlope (ksRegimeSample zs zb T0 T true) x y)

/-- **HM, Algorithm 11.3.1, Steps 3–5, pp. 698–708, for a fixed shock path `Z_t`.** `sim ω`
returns the paths `(K̃_t, L̃_t, T̃r_t)` obtained by solving the household problem under the laws
`ω` (Step 3) and simulating the distribution (Step 4); the update regresses (Step 5)
`ln K̃_{t+1}` and `ln L̃_t` on `ln K̃_t`, and `T̃r_t` on `K̃_t`, within each regime. -/
noncomputable def ksOLGUpdate (sim : KSCoeffs → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (zs : ℕ → Z)
    (zb : Z) (T0 T : ℕ) (ω : KSCoeffs) : KSCoeffs :=
  (ksRegimeOLS zs zb T0 T (fun t => Real.log ((sim ω).1 t)) (fun t => Real.log ((sim ω).1 (t + 1))),
    ksRegimeOLS zs zb T0 T (fun t => Real.log ((sim ω).1 t)) (fun t => Real.log ((sim ω).2.1 t)),
    ksRegimeOLS zs zb T0 T (fun t => (sim ω).1 t) (fun t => (sim ω).2.2 t))

/-- **HM, Algorithm 11.3.1, Step 6: the equilibrium for the fixed shock path** is a fixed point
of the update: the perceived laws reproduce themselves in the simulated data. -/
def ksOLGEquilibrium (sim : KSCoeffs → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (zs : ℕ → Z) (zb : Z)
    (T0 T : ℕ) (ω : KSCoeffs) : Prop :=
  ksOLGUpdate sim zs zb T0 T ω = ω

/-- HM, p. 708: "We update the coefficients by 30% in each outer loop": `ω ↦ ω + λ(U(ω) − ω)`. -/
noncomputable def ksOLGDamped (lam : ℝ) (sim : KSCoeffs → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ))
    (zs : ℕ → Z) (zb : Z) (T0 T : ℕ) (ω : KSCoeffs) : KSCoeffs :=
  ω + lam • (ksOLGUpdate sim zs zb T0 T ω - ω)

/-- HM, p. 708: for `λ ≠ 0` (the book uses `λ = 0.3`) the damped update has exactly the fixed
points of the update, i.e. the equilibria. -/
theorem ksOLG_damped_fixed_iff {lam : ℝ} (hlam : lam ≠ 0)
    (sim : KSCoeffs → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (zs : ℕ → Z) (zb : Z) (T0 T : ℕ)
    (ω : KSCoeffs) :
    ksOLGDamped lam sim zs zb T0 T ω = ω ↔ ksOLGEquilibrium sim zs zb T0 T ω := by
  unfold ksOLGDamped ksOLGEquilibrium
  constructor
  · intro h
    have h1 : lam • (ksOLGUpdate sim zs zb T0 T ω - ω) = 0 := by
      have := congrArg (fun v => v - ω) h
      simpa using this
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hlam
    · exact sub_eq_zero.1 h2
  · intro h
    rw [h, sub_self, smul_zero, add_zero]

/-- Regime-wise OLS returns the regime coefficients of an exact dummy law. -/
theorem ksRegimeOLS_exact {zs : ℕ → Z} {zb : Z} {T0 T : ℕ} {x y : ℕ → ℝ} {ω : Fin 4 → ℝ}
    (hlaw : ∀ t, T0 ≤ t → t < T → y t = lawDummy ω (zs t = zb) (x t))
    (hvar : ∀ b, ∑ t ∈ ksRegimeSample zs zb T0 T b,
      (x t - bw_mean (ksRegimeSample zs zb T0 T b) x) ^ 2 ≠ 0) :
    ksRegimeOLS zs zb T0 T x y = ω := by
  have hg : ∀ t ∈ ksRegimeSample zs zb T0 T false, y t = ω 0 + ω 1 * x t := by
    intro t ht
    simp only [ksRegimeSample, Finset.mem_filter, Finset.mem_Ico] at ht
    rw [hlaw t ht.1.1 ht.1.2]
    have : ¬ zs t = zb := by simpa using ht.2
    simp [lawDummy, this]
  have hb : ∀ t ∈ ksRegimeSample zs zb T0 T true, y t = (ω 0 + ω 2) + (ω 1 + ω 3) * x t := by
    intro t ht
    simp only [ksRegimeSample, Finset.mem_filter, Finset.mem_Ico] at ht
    rw [hlaw t ht.1.1 ht.1.2]
    have : zs t = zb := by simpa using ht.2
    simp [lawDummy, this]; ring
  obtain ⟨hg1, hg0⟩ := bw_ols_exact hg (hvar false)
  obtain ⟨hb1, hb0⟩ := bw_ols_exact hb (hvar true)
  unfold ksRegimeOLS
  rw [hg1, hg0, hb1, hb0, toDummy_regimes]

/-- **HM, pp. 705–708: exact laws give an equilibrium.** If the paths simulated under `ω`
obey the perceived laws (11.63)–(11.65) exactly on the sample and `ln K̃_t` (respectively
`K̃_t`) varies within each regime, then `ω` is a fixed point of the update. -/
theorem ksOLG_fixed_point_of_exact {sim : KSCoeffs → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)}
    {zs : ℕ → Z} {zb : Z} {T0 T : ℕ} {ω : KSCoeffs}
    (hK : ∀ t, T0 ≤ t → t < T →
      Real.log ((sim ω).1 (t + 1)) = lawDummy ω.1 (zs t = zb) (Real.log ((sim ω).1 t)))
    (hL : ∀ t, T0 ≤ t → t < T →
      Real.log ((sim ω).2.1 t) = lawDummy ω.2.1 (zs t = zb) (Real.log ((sim ω).1 t)))
    (hTr : ∀ t, T0 ≤ t → t < T → (sim ω).2.2 t = lawDummy ω.2.2 (zs t = zb) ((sim ω).1 t))
    (hvarlog : ∀ b, ∑ t ∈ ksRegimeSample zs zb T0 T b, (Real.log ((sim ω).1 t)
      - bw_mean (ksRegimeSample zs zb T0 T b) (fun t => Real.log ((sim ω).1 t))) ^ 2 ≠ 0)
    (hvarlev : ∀ b, ∑ t ∈ ksRegimeSample zs zb T0 T b, ((sim ω).1 t
      - bw_mean (ksRegimeSample zs zb T0 T b) (fun t => (sim ω).1 t)) ^ 2 ≠ 0) :
    ksOLGEquilibrium sim zs zb T0 T ω := by
  unfold ksOLGEquilibrium ksOLGUpdate
  rw [ksRegimeOLS_exact hK hvarlog, ksRegimeOLS_exact hL hvarlog,
    ksRegimeOLS_exact hTr hvarlev]

/-! ### The printed coefficients `ω_K` (p. 705) -/

/-- `exp x ≤ 1/(1 − x)` for `x < 1`. -/
theorem ks_exp_le_inv {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  calc Real.exp x = 1 / Real.exp (-x) := by rw [Real.exp_neg, one_div, inv_inv]
    _ ≤ 1 / (1 - x) := one_div_le_one_div_of_le hpos h

/-- `exp x ≤ (1/(1 − x/8))⁸` for `x < 8`. -/
theorem ks_exp_le_inv8 {x : ℝ} (hx : x < 8) : Real.exp x ≤ (1 / (1 - x / 8)) ^ 8 := by
  have h := ks_exp_le_inv (x := x / 8) (by linarith)
  rw [show x = ((8 : ℕ) : ℝ) * (x / 8) by push_cast; ring, Real.exp_nat_mul]
  have h8 : ((8 : ℕ) : ℝ) * (x / 8) / 8 = x / 8 := by push_cast; ring
  rw [h8]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h 8

/-- **HM, p. 705 (correction).** Read in the order of (11.63), the printed
`ω_K = (0.0412, 0.0175, 0.9251, −0.0070)` gives in good times
`K̃′ = exp(0.0412 + 0.0175 ln K̃) < 1.456` for every `K̃ ∈ [1.456, 2.184]`: the simulated capital
would leave the interval `[1.456, 2.184]` in which the text says it always stays. -/
theorem p705_omegaK_printed_inconsistent {K : ℝ} (hK : K ∈ Set.Icc (1.456 : ℝ) 2.184) :
    Real.exp (lawDummy ![0.0412, 0.0175, 0.9251, -0.0070] False (Real.log K)) < 1.456 := by
  rw [lawDummy_good]
  have hlog : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos (by linarith [hK.1])
  have hx : (![0.0412, 0.0175, 0.9251, -0.0070] : Fin 4 → ℝ) 0
      + (![0.0412, 0.0175, 0.9251, -0.0070] : Fin 4 → ℝ) 1 * Real.log K
      ≤ 0.0412 + 0.0175 * 1.184 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hK.2]
  calc Real.exp _ ≤ Real.exp (0.0412 + 0.0175 * 1.184) := Real.exp_le_exp.2 hx
    _ ≤ 1 / (1 - (0.0412 + 0.0175 * 1.184)) := ks_exp_le_inv (by norm_num)
    _ < 1.456 := by norm_num

/-- HM, p. 705: with the second and third entries swapped,
`ω_K = (0.0412, 0.9251, 0.0175, −0.0070)`, the regime laws have fixed points
`K̃_g = exp(0.0412/(1 − 0.9251)) ≈ 1.73` and `K̃_b = exp(0.0587/(1 − 0.9181)) ≈ 2.05`, both in the
stated range `[1.456, 2.184]`. -/
theorem p705_omegaK_swapped_consistent :
    let ω : Fin 4 → ℝ := ![0.0412, 0.9251, 0.0175, -0.0070]
    let Kg := Real.exp (0.0412 / (1 - 0.9251))
    let Kb := Real.exp ((0.0412 + 0.0175) / (1 - (0.9251 - 0.0070)))
    lawDummy ω False (Real.log Kg) = Real.log Kg ∧ lawDummy ω True (Real.log Kb) = Real.log Kb ∧
      1.456 < Kg ∧ Kg < 2.184 ∧ 1.456 < Kb ∧ Kb < 2.184 := by
  intro ω Kg Kb
  have hg := Real.add_one_le_exp (0.0412 / (1 - 0.9251))
  have hb := Real.add_one_le_exp ((0.0412 + 0.0175) / (1 - (0.9251 - 0.0070)))
  have hg' := ks_exp_le_inv8 (x := 0.0412 / (1 - 0.9251)) (by norm_num)
  have hb' := ks_exp_le_inv8 (x := (0.0412 + 0.0175) / (1 - (0.9251 - 0.0070))) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Kg, ω, lawDummy_good, Real.log_exp, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · simp only [Kb, ω, lawDummy_bad, Real.log_exp]
    simp
    field_simp
    ring
  · simp only [Kg]; norm_num at hg ⊢; linarith
  · simp only [Kg]; norm_num at hg' ⊢; linarith
  · simp only [Kb]; norm_num at hb ⊢; linarith
  · simp only [Kb]; norm_num at hb' ⊢; linarith

/-! ### The Euler residual (11.60) and the corner test of p. 700 -/

/-- Marginal utility is homogeneous: `u_c((1 + g_A)c̃, l) = (1 + g_A)^{γ(1−η)−1}u_c(c̃, l)` with
`u_c(c, l) = γc^{γ(1−η)−1}(1 − l)^{(1−γ)(1−η)}`. -/
theorem uc_homogeneous {γ η g c l : ℝ} (hg : 0 < 1 + g) (hc : 0 ≤ c) :
    γ * (((1 + g) * c) ^ (γ * (1 - η) - 1) * (1 - l) ^ ((1 - γ) * (1 - η)))
      = (1 + g) ^ (γ * (1 - η) - 1)
        * (γ * (c ^ (γ * (1 - η) - 1) * (1 - l) ^ ((1 - γ) * (1 - η)))) := by
  rw [Real.mul_rpow hg.le hc]
  ring

/-- **HM, (11.60), p. 700.** Reading next period's consumption as `c′ = (1 + g_A)c̃′`
(consumption in units of current productivity), the residual
`u_c(c̃, l) − βφ^sE[u_c(c′, l′)](1 + (1 − τ^k)r)` vanishes iff the Euler equation (11.36),
`u_c(c̃, l) = β(1 + g_A)^{γ(1−η)−1}φ^s(1 + (1 − τ^k)r)E[u_c(c̃′, l′)]`, holds. -/
theorem eq_11_60_iff {ι : Type*} (S : Finset ι) {γ η g β φ R uc : ℝ} {p c' l' : ι → ℝ}
    (hg : 0 < 1 + g) (hc : ∀ j, 0 ≤ c' j) :
    uc - β * φ * (∑ j ∈ S, p j * (γ * (((1 + g) * c' j) ^ (γ * (1 - η) - 1)
        * (1 - l' j) ^ ((1 - γ) * (1 - η))))) * R = 0 ↔
      uc = β * (1 + g) ^ (γ * (1 - η) - 1) * φ * R
        * ∑ j ∈ S, p j * (γ * (c' j ^ (γ * (1 - η) - 1) * (1 - l' j) ^ ((1 - γ) * (1 - η)))) := by
  simp only [uc_homogeneous hg (hc _)]
  rw [sub_eq_zero]
  have : ∑ j ∈ S, p j * ((1 + g) ^ (γ * (1 - η) - 1)
      * (γ * (c' j ^ (γ * (1 - η) - 1) * (1 - l' j) ^ ((1 - γ) * (1 - η)))))
      = (1 + g) ^ (γ * (1 - η) - 1) * ∑ j ∈ S, p j * (γ * (c' j ^ (γ * (1 - η) - 1)
        * (1 - l' j) ^ ((1 - γ) * (1 - η)))) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this]
  constructor <;> intro h <;> rw [h] <;> ring

/-- HM, (11.60), p. 700 (correction): with detrended next-period consumption `c̃′` in place of
`c′`, the residual lacks the factor `(1 + g_A)^{γ(1−η)−1}` of (11.36): for `g_A > 0` and
`γ(1 − η) ≠ 1` there is a gross return at which (11.36) holds (`c̃ = c̃′`, `l = l′`, marginal
utility `u > 0`) and the residual is not zero. -/
theorem eq_11_60_detrended_reading_counterexample {g e u : ℝ} (hg : 0 < g) (he : e ≠ 0)
    (hu : 0 < u) : ∃ bR : ℝ, u = bR * (1 + g) ^ e * u ∧ u - bR * u ≠ 0 := by
  have hpos : 0 < (1 + g) ^ e := Real.rpow_pos_of_pos (by linarith) e
  have hne : (1 + g) ^ e ≠ 1 := by
    intro h
    have := congrArg Real.log h
    rw [Real.log_rpow (by linarith), Real.log_one] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact he h1
    · exact (Real.log_pos (by linarith : (1 : ℝ) < 1 + g)).ne' h1
  refine ⟨1 / (1 + g) ^ e, by field_simp, ?_⟩
  intro h
  have : u * (1 - 1 / (1 + g) ^ e) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · apply hne
    field_simp at h1
    linarith

/-- **HM, p. 700 (correction): a negative residual at `k̃′ = 0` rules out the corner.** If the
objective `G(k̃′)` has derivative `−κ·rf(0)` at `0` with `κ > 0` (the residual (11.60) times the
positive factor `(1 + g_A)/(1 + τ^c)`), and `rf(0) < 0`, then saving a little is strictly better:
there is `k̃′ > 0` with `G(k̃′) > G(0)`. The text's rule "if `rf(z̃) < 0`, `k̃′ = 0`" is
reversed. -/
theorem p700_negative_residual_not_corner {G : ℝ → ℝ} {κ rf0 : ℝ} (hκ : 0 < κ) (hrf : rf0 < 0)
    (hG : HasDerivAt G (-κ * rf0) 0) : ∃ k, 0 < k ∧ G 0 < G k := by
  have hpos : 0 < -κ * rf0 := by nlinarith
  have ht := hG.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (G (0 + t) - G 0) :=
    ht.eventually (lt_mem_nhds hpos)
  obtain ⟨t, ht1, ht2⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht2 : 0 < t := ht2
  refine ⟨t, ht2, ?_⟩
  rw [smul_eq_mul, zero_add] at ht1
  have := (mul_pos_iff_of_pos_left (inv_pos.2 ht2)).1 ht1
  linarith

/-- HM, p. 700, corrected: if the objective is concave on `[0, K]` and `rf(0) ≥ 0` (so its slope
`−κ·rf(0)` at `0` is nonpositive), then `k̃′ = 0` is optimal on `[0, K]`. -/
theorem p700_corner_test_corrected {G : ℝ → ℝ} {κ rf0 K : ℝ} (hκ : 0 < κ) (hrf : 0 ≤ rf0)
    (hconc : ConcaveOn ℝ (Set.Icc 0 K) G) (hG : HasDerivAt G (-κ * rf0) 0) :
    ∀ k ∈ Set.Icc 0 K, G k ≤ G 0 := by
  intro k hk
  rcases hk.1.eq_or_lt with h | h
  · rw [← h]
  · have hs := hconc.slope_le_of_hasDerivAt ⟨le_rfl, hk.1.trans hk.2⟩ hk h hG
    rw [slope_def_field, sub_zero] at hs
    have : (G k - G 0) / k ≤ 0 := hs.trans (by nlinarith)
    have := (div_nonpos_iff.1 this)
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith

/-- **HM, p. 700: a concrete instance of the reversed test.** For the retiree with utility (11.3)
(`γ = 1/2`, `η = 3`, so `u(c, 1) = −1/(2c)`, `u_c = c^{−2}/2`), resources `2`, `βφ^sR = 1`,
`g_A = τ^c = 0` and next-period income `1/10`, the residual at `k̃′ = 0` is
`u_c(2) − u_c(1/10) = 1/8 − 50 < 0`, yet `k̃′ = 0.95` beats `k̃′ = 0`. -/
theorem p700_corner_test_counterexample :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-2 : ℝ) - 1 / 2 * (1 / 10 : ℝ) ^ (-2 : ℝ) < 0 ∧
      cdUtil (1 / 2) 3 (2 - 0) 0 + cdUtil (1 / 2) 3 (0 + 1 / 10) 0
        < cdUtil (1 / 2) 3 (2 - 0.95) 0 + cdUtil (1 / 2) 3 (0.95 + 1 / 10) 0 := by
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_two, Real.rpow_two]
    norm_num
  · rw [a12_instance_util (by norm_num), a12_instance_util (by norm_num),
      a12_instance_util (by norm_num), a12_instance_util (by norm_num)]
    norm_num

/-- HM, p. 706 (correction): the number of grid points is
`70 · 2 · 2 · 50 · 2 · 7 = 196,000`, not `28,000`. -/
theorem p706_grid_count : 70 * 2 * 2 * 50 * 2 * 7 = 196000 ∧ 70 * 2 * 2 * 50 * 2 * 7 ≠ 28000 := by
  norm_num

/-- HM, pp. 699 and 705: the initial employment `L̃ = 0.78 · 0.30 = 0.234` and the grid for
aggregate capital `[0.8K̃, 1.2K̃] = [1.456, 2.184]` around `K̃ = 1.820`. -/
theorem p699_p705_numbers :
    (0.78 : ℝ) * 0.30 = 0.234 ∧ (0.8 : ℝ) * 1.820 = 1.456 ∧ (1.2 : ℝ) * 1.820 = 2.184 := by
  norm_num

/-- HM, p. 673: with two technology values, the number of shock histories of length `n` is
`2^n`. -/
theorem p673_shock_paths (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- HM, pp. 679–685, Example 11.3.1: the steady state has `180 + 279 + 1 + 1 + 3 = 464`
equations (labour conditions, Euler equations, the two budgets, three aggregation conditions)
in `279 + 180 + 1 + 1 + 3 = 464` unknowns; the dynamic system has `280` states, `280 + 180 + 13 =
473` controls and `2` shocks, `755` equations in all; local determinacy requires
`280 + 2 = 282` stable eigenvalues (Blanchard–Kahn). -/
theorem p680_p685_counts :
    180 + 279 + 1 + 1 + 3 = 464 ∧ 279 + 180 + 1 + 1 + 3 = 464 ∧ 280 + 180 + 13 = 473 ∧
      280 + 473 + 2 = 755 ∧ 280 + 2 = 282 := by
  norm_num

end HM.OLGUncertainty
