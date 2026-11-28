/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Time averaging in a Bewley model

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.8,
pp. 1347-1356 (Chang and Kim 2007).

**Correction 1 (production).** The text states `F(L, K) = L^α K^{1−α}` (p. 1347), but
(31.8.5a)-(31.8.5b), and (31.8.9), are the marginal products of `K^α L^{1−α}`. For the stated
`F`, `F_L = α(K/L)^{1−α}` and `F_K = (1 − α)(K/L)^{−α}` (`bew_F_mpl`, `bew_F_mpk`); the printed
formulas hold for `G = K^α L^{1−α}` (`eq_31_8_5a`, `eq_31_8_5b`); for `α = 1/4`, `K = L = 1` the
printed wage is `3/4` while `F_L = 1/4` (`bew_counterexample`). We use `G` from here on.

**Correction 2 (invariant distribution).** The printed formula for `J(a°, z°)` integrates the
indicator of `a′ = a′(a, z)` against Lebesgue measure `da′`, which is zero
(`bew_printed_zero`). The correct statement: `J` is invariant for the kernel
`(a, z) ↦ δ_{a′(a,z)} ⊗ π(·|z)`, whose image of `J` gives
`J(a°, z°) = ∫ 1{a′(a, z) ≤ a°} π(z°|z) dJ(a, z)` (`bew_invariant_cdf`).

* Euler's theorem and goods-market clearing in a steady state (`bew_euler`,
  `bew_goods_market`).
* §31.8.2, complete markets. The family sends its most productive members to work: with
  shadow price `λ`, the cutoff `z* = B/(λw)` maximises `λw∫zn(z)dG − B∫n dG` over all work
  rules `n ∈ [0, 1]` (`bew_reservation`); (31.8.8)-(31.8.10): `1 + r = 1/β` and `c = wz*/B`
  (`eq_31_8_9`, `eq_31_8_10`); the modified golden rule determines `K/L` uniquely
  (`bew_kappa`); (31.8.11)-(31.8.12) (`eq_31_8_12`); for a continuous decreasing tail
  `H(z) = ∫_{z*}^∞ z dG` with `H(0) > 0` there is a unique `z* ≥ 0` (`bew_zstar_exists`,
  `bew_zstar_unique`).
* p. 1354, given a stationary equilibrium of the incomplete-markets economy with `r < 1/β − 1`:
  its capital-labour ratio and wage exceed the complete-markets ones (`bew_r_lt_rho`). The
  existence of that equilibrium is not proved (beyond the text).
* (31.9.9), the case `z ≡ 1` (`eq_31_9_9`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology MeasureTheory ProbabilityTheory

/-- The production function **as printed** on p. 1347, `F(L, K) = L^α K^{1−α}`. -/
noncomputable def bewF (α L K : ℝ) : ℝ := L ^ α * K ^ (1 - α)

/-- The production function **implied by (31.8.5)**, `G(L, K) = K^α L^{1−α}`. -/
noncomputable def bewG (α L K : ℝ) : ℝ := K ^ α * L ^ (1 - α)

/-- **Correction 1**: the marginal product of labour of the printed `F` is `α(K/L)^{1−α}`. -/
theorem bew_F_mpl {α L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    HasDerivAt (fun L => bewF α L K) (α * (K / L) ^ (1 - α)) L := by
  have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hL.ne')).mul_const (K ^ (1 - α))
  refine h.congr_deriv ?_
  rw [Real.div_rpow hK.le hL.le, show α - 1 = -(1 - α) by ring, Real.rpow_neg hL.le]
  field_simp

/-- **Correction 1**: the marginal product of capital of the printed `F` is
`(1 − α)(K/L)^{−α}`. -/
theorem bew_F_mpk {α L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    HasDerivAt (fun K => bewF α L K) ((1 - α) * (K / L) ^ (-α)) K := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hK.ne')).const_mul (L ^ α)
  refine h.congr_deriv ?_
  rw [Real.div_rpow hK.le hL.le, show 1 - α - 1 = -α by ring, Real.rpow_neg hL.le]
  field_simp

/-- **(31.8.5a)**, LS p. 1348, corrected: for `G = K^α L^{1−α}`, `G_L = (1 − α)(K/L)^α`. -/
theorem eq_31_8_5a {α L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    HasDerivAt (fun L => bewG α L K) ((1 - α) * (K / L) ^ α) L := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul (K ^ α)
  refine h.congr_deriv ?_
  rw [Real.div_rpow hK.le hL.le, show 1 - α - 1 = -α by ring, Real.rpow_neg hL.le]
  field_simp

/-- **(31.8.5b)**, LS p. 1348, corrected: for `G = K^α L^{1−α}`, `G_K = α(K/L)^{α−1}`. -/
theorem eq_31_8_5b {α L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    HasDerivAt (fun K => bewG α L K) (α * (K / L) ^ (α - 1)) K := by
  have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).mul_const (L ^ (1 - α))
  refine h.congr_deriv ?_
  rw [Real.div_rpow hK.le hL.le, show α - 1 = -(1 - α) by ring, Real.rpow_neg hL.le,
    Real.rpow_neg hK.le]
  field_simp

/-- **Counterexample to (31.8.5a) for the printed `F`**: with `α = 1/4`, `K = L = 1`, the
marginal product of labour is `1/4`, but the printed wage `(1 − α)(K/L)^α` is `3/4`. -/
theorem bew_counterexample :
    HasDerivAt (fun L => bewF (1 / 4) L 1) (1 / 4) 1 ∧
      (1 - 1 / 4 : ℝ) * (1 / 1 : ℝ) ^ (1 / 4 : ℝ) = 3 / 4 ∧ (1 / 4 : ℝ) ≠ 3 / 4 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have := bew_F_mpl (α := 1 / 4) one_pos one_pos
  simpa using this

/-- **Euler's theorem**: `G = (1 − α)(K/L)^α L + α(K/L)^{α−1} K`. -/
theorem bew_euler {α L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    bewG α L K = (1 - α) * (K / L) ^ α * L + α * (K / L) ^ (α - 1) * K := by
  unfold bewG
  rw [Real.div_rpow hK.le hL.le, Real.div_rpow hK.le hL.le]
  have h1 : K ^ (α - 1) * K = K ^ α := by rw [← Real.rpow_add_one hK.ne']; ring_nf
  have h2 : L ^ (1 - α) = L / L ^ α := by
    rw [Real.rpow_sub hL, Real.rpow_one]
  have h3 : L ^ (α - 1) = L ^ α / L := by rw [Real.rpow_sub_one hL.ne']
  have hLa : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  rw [h2, h3, ← h1]
  field_simp
  ring

/-- **Goods-market clearing** (LS p. 1349): with factor prices (31.8.5) and a steady-state
budget `K = (1 + r)K + wL − c`, output plus undepreciated capital is `K + c`. -/
theorem bew_goods_market {α δ L K c : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hbud : K = (1 + (α * (K / L) ^ (α - 1) - δ)) * K + (1 - α) * (K / L) ^ α * L - c) :
    bewG α L K + (1 - δ) * K = K + c := by
  rw [bew_euler hL hK]; linarith

/-- **(31.8.9)**, LS p. 1350: from (31.8.8a) `1/c = λ`, (31.8.8b) `λ = βV′(a′)` and the
Benveniste-Scheinkman formula `V′ = (1 + r)/c` in a steady state, `1 + r = 1/β`; with (31.8.5b),
`1/β = 1 − δ + α(K/L)^{α−1}`. -/
theorem eq_31_8_9 {α δ β c r lam κ : ℝ} (hβ : 0 < β) (hc : 0 < c) (h8a : 1 / c - lam = 0)
    (h8b : -lam + β * ((1 + r) / c) = 0) (hr : r = α * κ ^ (α - 1) - δ) :
    1 + r = 1 / β ∧ 1 / β = 1 - δ + α * κ ^ (α - 1) := by
  have h : 1 + r = 1 / β := by
    have : β * (1 + r) = 1 := by
      field_simp at h8a h8b; nlinarith
    field_simp; linarith
  exact ⟨h, by rw [← h, hr]; ring⟩

/-- The steady-state capital-labour ratio `κ* = ((1/β − 1 + δ)/α)^{1/(α−1)}`. -/
noncomputable def bewKappa (α β δ : ℝ) : ℝ := ((1 / β - 1 + δ) / α) ^ (α - 1)⁻¹

/-- **The modified golden rule determines `K/L`** (LS p. 1350, step one): for `α ∈ (0, 1)` and
`1/β − 1 + δ > 0`, `κ*` solves `ακ^{α−1} − δ = 1/β − 1`, and it is the only `κ > 0` that does. -/
theorem bew_kappa {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < 1 / β - 1 + δ) :
    0 < bewKappa α β δ ∧ α * bewKappa α β δ ^ (α - 1) - δ = 1 / β - 1 ∧
      ∀ κ, 0 < κ → α * κ ^ (α - 1) - δ = 1 / β - 1 → κ = bewKappa α β δ := by
  have hx : 0 < (1 / β - 1 + δ) / α := div_pos hρ hα0
  have hpos : 0 < bewKappa α β δ := Real.rpow_pos_of_pos hx _
  have hpow : bewKappa α β δ ^ (α - 1) = (1 / β - 1 + δ) / α := by
    unfold bewKappa; exact Real.rpow_inv_rpow hx.le (by linarith)
  refine ⟨hpos, by rw [hpow]; field_simp; ring, fun κ hκ h => ?_⟩
  have hk : κ ^ (α - 1) = bewKappa α β δ ^ (α - 1) := by
    rw [hpow]; field_simp; linarith
  rcases lt_trichotomy κ (bewKappa α β δ) with h1 | h1 | h1
  · exact absurd hk (Real.rpow_lt_rpow_of_neg hκ h1 (by linarith)).ne'
  · exact h1
  · exact absurd hk (Real.rpow_lt_rpow_of_neg hpos h1 (by linarith)).ne

/-- **The incomplete-markets wage is higher** (LS p. 1354), given existence: if the incomplete-
markets interest rate `r_I = ακ_I^{α−1} − δ` is below `1/β − 1 = ακ_C^{α−1} − δ`, then
`κ_I > κ_C` and `w_I = (1 − α)κ_I^α > w_C`. -/
theorem bew_r_lt_rho {α β δ κI κC : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hI : 0 < κI) (hC : 0 < κC)
    (hrC : α * κC ^ (α - 1) - δ = 1 / β - 1) (hrI : α * κI ^ (α - 1) - δ < 1 / β - 1) :
    κC < κI ∧ (1 - α) * κC ^ α < (1 - α) * κI ^ α := by
  have hlt : κC < κI := by
    by_contra h
    push Not at h
    have : κC ^ (α - 1) ≤ κI ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hI h (by linarith)
    nlinarith
  exact ⟨hlt, mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hC.le hlt hα0) (by linarith)⟩

/-- **The family's assignment** (LS p. 1349): with shadow price `λ > 0`, wage `w > 0` and the
cutoff `z* = B/(λw)`, the rule "work iff `z ≥ z*`" maximises `∫(λwz − B)n(z) dG(z)` over all
work rules `n` with values in `[0, 1]`. -/
theorem bew_reservation {G : Measure ℝ} {lam w B : ℝ} (hlam : 0 < lam) (hw : 0 < w)
    {n : ℝ → ℝ} (hn : ∀ z, n z ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun z => (lam * w * z - B) * n z) G)
    (hi' : Integrable (fun z => (lam * w * z - B) * (Ici (B / (lam * w))).indicator 1 z) G) :
    ∫ z, (lam * w * z - B) * n z ∂G ≤
      ∫ z, (lam * w * z - B) * (Ici (B / (lam * w))).indicator 1 z ∂G := by
  refine integral_mono hi hi' fun z => ?_
  have hlw : 0 < lam * w := mul_pos hlam hw
  by_cases hz : z ∈ Ici (B / (lam * w))
  · simp only [indicator_of_mem hz, Pi.one_apply, mul_one]
    have : 0 ≤ lam * w * z - B := by
      have := mem_Ici.1 hz; rw [div_le_iff₀ hlw] at this; linarith
    nlinarith [(hn z).2]
  · simp only [indicator_of_notMem hz, mul_zero]
    have : lam * w * z - B < 0 := by
      have := not_le.1 (mt mem_Ici.2 hz); rw [lt_div_iff₀ hlw] at this; linarith
    nlinarith [(hn z).1]

/-- **(31.8.10)**, LS p. 1350: from (31.8.8a) `λ = 1/c` and (31.8.8c)
`BG′(z*) − λwz*G′(z*) = 0` with `G′(z*) ≠ 0`, consumption is `c = wz*/B`. -/
theorem eq_31_8_10 {B w c lam zs g : ℝ} (hB : 0 < B) (hc : 0 < c) (hg : g ≠ 0)
    (h8a : 1 / c - lam = 0) (h8c : B * g + lam * w * (-zs * g) = 0) : c = w * zs / B := by
  have h1 : B = lam * w * zs := by
    have := mul_right_cancel₀ hg (by linarith : B * g = lam * w * zs * g)
    exact this
  have hl : lam = 1 / c := by linarith
  have hwz : w * zs ≠ 0 := by
    intro h0
    have : B = 0 := by rw [h1]; linear_combination lam * h0
    linarith
  rw [h1, hl]; field_simp; exact (div_self hwz).symm

/-- **(31.8.11)-(31.8.12)**, LS p. 1350: substituting `K = a = a′`, `1 + r = 1/β` and
`c = wz*/B` into (31.8.7), and dividing by `L = ∫_{z*}^∞ z dG > 0`,
`K/L = (1/β)(K/L) + w − wz*/(B L)`. -/
theorem eq_31_8_12 {β K L w zs B c : ℝ} (hL : 0 < L)
    (h87 : K = 1 / β * K + w * L - c) (hc : c = w * zs / B) :
    K / L = 1 / β * (K / L) + w - w * zs / (B * L) := by
  rw [hc] at h87
  field_simp
  field_simp at h87
  linear_combination h87

/-- (31.8.12) as an equation for `z*`: given `κ = K/L` and `w`, with `L = H(z*) > 0`, (31.8.12)
holds iff `H(z*) = wz*/(B(w + κ(1/β − 1)))`. -/
theorem bew_zstar_eq {β κ w zs B H : ℝ} (hH : 0 < H) (hB : 0 < B)
    (hd : 0 < w + κ * (1 / β - 1)) :
    κ = 1 / β * κ + w - w * zs / (B * H) ↔ H = w * zs / (B * (w + κ * (1 / β - 1))) := by
  rw [eq_div_iff (by positivity)]
  constructor
  · intro h
    have : w * zs / (B * H) = w + κ * (1 / β - 1) := by linarith
    rw [div_eq_iff (by positivity)] at this
    linarith
  · intro h
    have : w * zs / (B * H) = w + κ * (1 / β - 1) := by
      rw [div_eq_iff (by positivity)]; linarith
    linarith

/-- **Uniqueness of `z*`** (LS p. 1350, step three): if the tail `H` is antitone on `[0, ∞)`
and `s > 0`, the equation `H(z) = sz` has at most one solution `z ≥ 0`. -/
theorem bew_zstar_unique {H : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hH : AntitoneOn H (Ici 0))
    {z₁ z₂ : ℝ} (h1 : 0 ≤ z₁) (h2 : 0 ≤ z₂) (e1 : H z₁ = s * z₁) (e2 : H z₂ = s * z₂) :
    z₁ = z₂ := by
  rcases lt_trichotomy z₁ z₂ with h | h | h
  · have := hH (mem_Ici.2 h1) (mem_Ici.2 h2) h.le
    nlinarith
  · exact h
  · have := hH (mem_Ici.2 h2) (mem_Ici.2 h1) h.le
    nlinarith

/-- **Existence of `z*`** (LS p. 1350, step three): if `H` is continuous and antitone on
`[0, ∞)` with `H(0) > 0`, and `s > 0`, then `H(z) = sz` for some `z ≥ 0`. -/
theorem bew_zstar_exists {H : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hH : AntitoneOn H (Ici 0))
    (hc : ContinuousOn H (Ici 0)) (h0 : 0 < H 0) : ∃ z, 0 ≤ z ∧ H z = s * z := by
  set M := H 0 / s + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hφc : ContinuousOn (fun z => H z - s * z) (Icc 0 M) :=
    (hc.mono fun z hz => mem_Ici.2 hz.1).sub (continuousOn_const.mul continuousOn_id)
  have hφ0 : 0 ≤ H 0 - s * 0 := by linarith
  have hφM : H M - s * M ≤ 0 := by
    have := hH (mem_Ici.2 le_rfl) (mem_Ici.2 hM0) hM0
    have : s * M = H 0 + s := by rw [hM]; field_simp
    linarith
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hM0 hφc ⟨hφM, hφ0⟩
  exact ⟨z, hz.1, by simp only at hz0; linarith⟩

/-- **(31.9.9)**, LS p. 1363: with productivity `z ≡ 1`, `c = w/B` and
`L = w/(B(w + κ(1/β − 1)))` solve `K/L = (1/β)K/L + w − w/(BL)`. -/
theorem eq_31_9_9 {β κ w B : ℝ} (hB : 0 < B) (hw : 0 < w) (hd : 0 < w + κ * (1 / β - 1)) :
    κ = 1 / β * κ + w - w / (B * (w / (B * (w + κ * (1 / β - 1))))) := by
  have : w / (B * (w / (B * (w + κ * (1 / β - 1))))) = w + κ * (1 / β - 1) := by
    field_simp
  rw [this]; ring

/-- **Correction 2**: the printed inner integral vanishes, `∫_{a′ ≤ a°} 1{a′ = x} da′ = 0`, so
the printed formula would make `J ≡ 0`. -/
theorem bew_printed_zero (x a0 : ℝ) :
    ∫ a' in Iic a0, ({x} : Set ℝ).indicator (fun _ => (1 : ℝ)) a' = 0 := by
  rw [integral_indicator (measurableSet_singleton x), Measure.restrict_restrict
    (measurableSet_singleton x)]
  simp only [setIntegral_const, smul_eq_mul, mul_one]
  rw [Measure.real, measure_mono_null inter_subset_left Real.volume_singleton,
    ENNReal.toReal_zero]

/-- **Correction 2, the correct formula** (LS p. 1348): for the decision rule `g = a′(a, z)` and
the productivity kernel `π`, the image of `J` under the transition `δ_{g(a,z)} ⊗ π(·|z)` assigns
to `{a′ ≤ a°, z′ ≤ z°}` the mass `∫ 1{g(a, z) ≤ a°} π((−∞, z°]|z) dJ(a, z)`. `J` is invariant iff
it equals this image. -/
theorem bew_invariant_cdf (π : Kernel ℝ ℝ) [IsMarkovKernel π] {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) (J : Measure (ℝ × ℝ)) (a0 z0 : ℝ) :
    J.bind (Kernel.deterministic g hg ×ₖ π.comap Prod.snd measurable_snd)
        (Iic a0 ×ˢ Iic z0) =
      ∫⁻ p, (Iic a0).indicator 1 (g p) * π p.2 (Iic z0) ∂J := by
  rw [Measure.bind_apply (measurableSet_Iic.prod measurableSet_Iic)
    (Kernel.measurable _).aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [Kernel.prod_apply_prod, Kernel.deterministic_apply' hg _ measurableSet_Iic,
    Kernel.comap_apply]
  rfl

end LS.AggregateLaborSupply
