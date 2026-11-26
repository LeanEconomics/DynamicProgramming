/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumI.TimeToBuild
import LinearQuadratic.SSSpectralRadius

/-!
# Equilibrium occupational choice

Ljungqvist and Sargent (LS), §7.5, pp. 234–238, equations (7.5.1)–(7.5.11).

Unskilled labor `U` takes one period of training and skilled labor `S` three (the book's
sentence on p. 235 swaps the two labels; see below):
`U_{t+1} = δ_UU_t + n_{Ut}` and `S_{t+1} = δ_SS_t + n_{S,t−2}` (7.5.2), with
`n_{Ut} + n_{St} = n_t` (7.5.3). In the notation of `TimeToBuild`, `U` has lag `L = 0` and `S`
has lag `L = 2`.

* **Present values (p. 236).** If the state follows `X_{t+1} = MX_t` (`M = A − BF`, forecasts
  of the stochastic system) and wages are `w̃_{t+j} = S_wM^jX_t`, then for
  `ρ(βδM) < 1`: `β∑_{j≥1}(βδ_U)^{j−1}S_UM^jX = βS_U(I − βδ_UM)⁻¹MX` (`eq_7_5_pv_unskilled`) and
  `β³∑_{j≥3}(βδ_S)^{j−3}S_SM^jX = β³S_S(I − βδ_SM)⁻¹M³X` (`eq_7_5_pv_skilled`), by the Neumann
  series.
* The firm's static problem (7.5.8) is solved iff wages equal marginal products
  `w = f₁ − f₂[U; S]` (the shadow wages (7.5.7)) for symmetric positive semidefinite `f₂`
  (`eq_7_5_8`).
* **The family's first-order condition** (p. 237): at an optimum of (7.5.9),
  `β³∑_k(βδ_S)ᵏw_{S,t+3+k} − β∑_k(βδ_U)ᵏw_{U,t+1+k} = e·n_{St}` (`eq_7_5_foc`); with `e = 0` this is
  the present-value equalisation (7.5.11), **corrected**:
  `β∑_{j≥1}(βδ_U)^{j−1}w_{U,t+j} = β³∑_{j≥3}(βδ_S)^{j−3}w_{S,t+j}` (`eq_7_5_11`). The printed
  left side `β∑_{j≥1}(βδ_U)ʲw_{U,t+j}` has an extra factor `βδ_U` and is inconsistent with the
  present value on p. 236 (`eq_7_5_11_printed_false`).

**Departures.** As in `TimeToBuild`, the family's problem is treated with a given wage sequence
(certainty equivalence). Printed slips: the labels "skilled"/"unskilled" on p. 235 are swapped
relative to (7.5.2) and the rest of the section, and (7.5.1) lacks the factor `.5` that (7.5.5)
and (7.5.8) carry.
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Neumann series for a matrix with `ρ(cM) < 1`, mapped by `Z ↦ s·(Z(Mᵐv))`:
`∑ₖ cᵏ s·M^{k+m}v = s·(I − cM)⁻¹Mᵐv`. -/
theorem occ_neumann_hasSum [Nonempty X] (c : ℝ) (M : Matrix X X ℝ)
    (hρ : Miao.LinearQuadratic.SS.specRad (c • M) < 1) (s v : X → ℝ) (m : ℕ) :
    HasSum (fun k : ℕ => c ^ k * (s ⬝ᵥ ((M ^ (k + m)) *ᵥ v)))
      (s ⬝ᵥ ((1 - c • M)⁻¹ *ᵥ ((M ^ m) *ᵥ v))) := by
  obtain ⟨-, hinv⟩ := Miao.LinearQuadratic.SS.neumann_series (c • M) hρ
  have hs := Miao.LinearQuadratic.SS.summable_pow (c • M) hρ
  let Φ : Matrix X X ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun Z => s ⬝ᵥ (Z *ᵥ ((M ^ m) *ᵥ v))
      map_add' := fun Z W => by simp only [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r Z => by
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
  have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have h := (hs.hasSum).map Φ hΦ
  rw [hinv]
  convert h using 1
  funext k
  simp only [Function.comp_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mulVec_mulVec, pow_add]

/-- LS, p. 236: the present value of entering school to become an unskilled worker,
`β∑_{j≥1}(βδ_U)^{j−1}w̃_{U,t+j} = βS_U(I − (A − BF)βδ_U)⁻¹(A − BF)X_t`, where
`w̃_{U,t+j} = S_U(A − BF)ʲX_t` (written with `j = k + 1`). -/
theorem eq_7_5_pv_unskilled [Nonempty X] {β δU : ℝ} (M : Matrix X X ℝ)
    (hρ : Miao.LinearQuadratic.SS.specRad ((β * δU) • M) < 1) (SU x : X → ℝ) :
    HasSum (fun k : ℕ => β * (β * δU) ^ k * (SU ⬝ᵥ ((M ^ (k + 1)) *ᵥ x)))
      (β * (SU ⬝ᵥ ((1 - (β * δU) • M)⁻¹ *ᵥ (M *ᵥ x)))) := by
  have h := (occ_neumann_hasSum (β * δU) M hρ SU x 1).mul_left β
  simp only [pow_one] at h
  convert h using 2
  ring

/-- LS, p. 236: the present value of entering school at `t` to become a skilled worker,
`β³∑_{j≥3}(βδ_S)^{j−3}w̃_{S,t+j} = β³S_S(I − (A − BF)βδ_S)⁻¹(A − BF)³X_t` (with `j = k + 3`). -/
theorem eq_7_5_pv_skilled [Nonempty X] {β δS : ℝ} (M : Matrix X X ℝ)
    (hρ : Miao.LinearQuadratic.SS.specRad ((β * δS) • M) < 1) (SS x : X → ℝ) :
    HasSum (fun k : ℕ => β ^ 3 * (β * δS) ^ k * (SS ⬝ᵥ ((M ^ (k + 3)) *ᵥ x)))
      (β ^ 3 * (SS ⬝ᵥ ((1 - (β * δS) • M)⁻¹ *ᵥ ((M ^ 3) *ᵥ x)))) := by
  have h := (occ_neumann_hasSum (β * δS) M hρ SS x 3).mul_left (β ^ 3)
  convert h using 2
  ring

omit [DecidableEq X] in
/-- LS, (7.5.7)–(7.5.8), p. 237: the firm's static problem
`max_x f₀ + f₁·x − .5x'f₂x − w·x` (`x = [U; S]`, `f₂` symmetric positive semidefinite) is solved
by `x` iff each wage equals the marginal product, `w = f₁ − f₂x`. -/
theorem eq_7_5_8 {f0 : ℝ} {f1 w x : X → ℝ} {f2 : Matrix X X ℝ} (hsym : f2ᵀ = f2)
    (hpsd : ∀ h, 0 ≤ h ⬝ᵥ (f2 *ᵥ h)) :
    (∀ x', f0 + f1 ⬝ᵥ x' - x' ⬝ᵥ (f2 *ᵥ x') / 2 - w ⬝ᵥ x' ≤
        f0 + f1 ⬝ᵥ x - x ⬝ᵥ (f2 *ᵥ x) / 2 - w ⬝ᵥ x) ↔ w = f1 - f2 *ᵥ x := by
  have key : ∀ h, f0 + f1 ⬝ᵥ (x + h) - (x + h) ⬝ᵥ (f2 *ᵥ (x + h)) / 2 - w ⬝ᵥ (x + h) =
      f0 + f1 ⬝ᵥ x - x ⬝ᵥ (f2 *ᵥ x) / 2 - w ⬝ᵥ x + (f1 - f2 *ᵥ x - w) ⬝ᵥ h -
        h ⬝ᵥ (f2 *ᵥ h) / 2 := by
    intro h
    have hc : h ⬝ᵥ (f2 *ᵥ x) = x ⬝ᵥ (f2 *ᵥ h) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_comm h]
    rw [dotProduct_comm (f2 *ᵥ x) h, hc]
    ring
  constructor
  · intro hopt
    set g := f1 - f2 *ᵥ x - w
    set q := g ⬝ᵥ (f2 *ᵥ g)
    have hq : 0 ≤ q := hpsd g
    set τ := (g ⬝ᵥ g) / (q + 1)
    have h1 := hopt (x + τ • g)
    rw [key] at h1
    simp only [dotProduct_smul, mulVec_smul, smul_dotProduct, smul_eq_mul] at h1
    have hgg : 0 ≤ g ⬝ᵥ g := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)
    have h2 : τ * (g ⬝ᵥ g) - τ * (τ * q) / 2 ≤ 0 := by linarith
    have h3 : τ * (g ⬝ᵥ g) - τ * (τ * q) / 2 = (g ⬝ᵥ g) ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) := by
      simp only [τ]; field_simp; ring
    rw [h3] at h2
    have h4 : (g ⬝ᵥ g) ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) = 0 :=
      le_antisymm h2 (by positivity)
    have h5 : g ⬝ᵥ g = 0 := by
      rw [div_eq_zero_iff, mul_eq_zero] at h4
      rcases h4 with (h | h) | h
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
      · linarith
      · nlinarith
    have hg : g = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (g j)).1 h5 i
        (Finset.mem_univ i)
      simpa using this
    have : w = f1 - f2 *ᵥ x - g := by simp [g]
    rw [this, hg, sub_zero]
  · intro hw x'
    have h1 := key (x' - x)
    rw [add_sub_cancel] at h1
    rw [h1, hw, sub_self, zero_dotProduct, add_zero]
    linarith [hpsd (x' - x)]

/-- The family's objective (7.5.9) (perfect foresight): with total entrants `n`, the skilled
allocation `n_S`, `n_U = n − n_S`, `U` with lag 0 and `S` with lag 2,
`∑ βˢ(w_{Us}U_s + w_{Ss}S_s − (e/2)n_{Ss}²)`. -/
noncomputable def famObj (β δU δS e U0 S0 : ℝ) (preU preS n wU wS nS : ℕ → ℝ) : ℝ :=
  ∑' s, β ^ s * (wU s * ttbStock δU U0 0 preU (fun r => n r - nS r) s +
    wS s * ttbStock δS S0 2 preS nS s - e / 2 * nS s ^ 2)

/-- The skilled allocation `n_S` is optimal for the family. -/
def FamOptimal (β δU δS e U0 S0 : ℝ) (preU preS n wU wS nSs : ℕ → ℝ) : Prop :=
  ∀ nS : ℕ → ℝ, Summable (fun s => β ^ s * (wU s * ttbStock δU U0 0 preU (fun r => n r - nS r) s +
    wS s * ttbStock δS S0 2 preS nS s - e / 2 * nS s ^ 2)) →
    famObj β δU δS e U0 S0 preU preS n wU wS nS ≤ famObj β δU δS e U0 S0 preU preS n wU wS nSs

/-- LS, p. 237: **the family's first-order condition**: at an optimum (with summable present
values), `β³∑_k(βδ_S)ᵏw_{S,t+3+k} − β∑_k(βδ_U)ᵏw_{U,t+1+k} = e·n_{St}`. -/
theorem eq_7_5_foc {β δU δS e U0 S0 : ℝ} {preU preS n wU wS nSs : ℕ → ℝ} (hβ : 0 < β)
    (he : 0 ≤ e) (hopt : FamOptimal β δU δS e U0 S0 preU preS n wU wS nSs)
    (hU : Summable fun s => β ^ s * wU s * ttbStock δU U0 0 preU (fun r => n r - nSs r) s)
    (hS : Summable fun s => β ^ s * wS s * ttbStock δS S0 2 preS nSs s)
    (hn : Summable fun s => β ^ s * nSs s ^ 2)
    (hDU : ∀ t, Summable fun k => (β * δU) ^ k * wU (t + 0 + 1 + k))
    (hDS : ∀ t, Summable fun k => (β * δS) ^ k * wS (t + 2 + 1 + k)) (t : ℕ) :
    β ^ 3 * ∑' k, (β * δS) ^ k * wS (t + 2 + 1 + k) -
      β * ∑' k, (β * δU) ^ k * wU (t + 0 + 1 + k) = e * nSs t := by
  set PS := β ^ 3 * ∑' k, (β * δS) ^ k * wS (t + 2 + 1 + k)
  set PU := β * ∑' k, (β * δU) ^ k * wU (t + 0 + 1 + k)
  set ε := (PS - PU - e * nSs t) / (1 + e)
  set nS := Function.update nSs t (nSs t + ε)
  have hnU : (fun r => n r - nS r) = Function.update (fun r => n r - nSs r) t
      ((n t - nSs t) + -ε) := by
    funext r
    by_cases h : r = t
    · subst h; simp [nS]; ring
    · simp [nS, h]
  obtain ⟨hS', hpvS⟩ := ttb_pv_perturb (pre := preS) t ε hS (hDS t)
  obtain ⟨hU', hpvU⟩ := ttb_pv_perturb (pre := preU) t (-ε) hU (hDU t)
  rw [← hnU] at hU' hpvU
  have hsq : ∀ s, β ^ s * nS s ^ 2 = β ^ s * nSs s ^ 2 +
      (if s = t then β ^ t * ((nSs t + ε) ^ 2 - nSs t ^ 2) else 0) := by
    intro s
    by_cases h : s = t
    · subst h; simp [nS]; ring
    · simp [nS, h]
  have hfin : Summable fun s => (if s = t then β ^ t * ((nSs t + ε) ^ 2 - nSs t ^ 2) else 0) :=
    summable_of_ne_finset_zero (s := {t}) fun s hs => by simp at hs; simp [hs]
  have hn' : Summable fun s => β ^ s * nS s ^ 2 := by
    simp only [hsq]; exact hn.add hfin
  have hobj : ∀ m : ℕ → ℝ,
      Summable (fun s => β ^ s * wU s * ttbStock δU U0 0 preU (fun r => n r - m r) s) →
      Summable (fun s => β ^ s * wS s * ttbStock δS S0 2 preS m s) →
      Summable (fun s => β ^ s * m s ^ 2) →
      Summable (fun s => β ^ s * (wU s * ttbStock δU U0 0 preU (fun r => n r - m r) s +
        wS s * ttbStock δS S0 2 preS m s - e / 2 * m s ^ 2)) ∧
      famObj β δU δS e U0 S0 preU preS n wU wS m =
        ∑' s, β ^ s * wU s * ttbStock δU U0 0 preU (fun r => n r - m r) s +
        ∑' s, β ^ s * wS s * ttbStock δS S0 2 preS m s - e / 2 * ∑' s, β ^ s * m s ^ 2 := by
    intro m h1 h2 h3
    have eq : (fun s => β ^ s * (wU s * ttbStock δU U0 0 preU (fun r => n r - m r) s +
        wS s * ttbStock δS S0 2 preS m s - e / 2 * m s ^ 2)) =
        fun s => β ^ s * wU s * ttbStock δU U0 0 preU (fun r => n r - m r) s +
          β ^ s * wS s * ttbStock δS S0 2 preS m s - e / 2 * (β ^ s * m s ^ 2) := by
      funext s; ring
    refine ⟨by rw [eq]; exact (h1.add h2).sub (h3.mul_left _), ?_⟩
    rw [famObj, eq, (h1.add h2).tsum_sub (h3.mul_left _), h1.tsum_add h2, tsum_mul_left]
  obtain ⟨hs1, ho1⟩ := hobj nS hU' hS' hn'
  obtain ⟨-, ho2⟩ := hobj nSs hU hS hn
  have hle := hopt nS hs1
  rw [ho1, ho2, hpvS, hpvU] at hle
  have htsq : ∑' s, β ^ s * nS s ^ 2 = ∑' s, β ^ s * nSs s ^ 2 +
      β ^ t * ((nSs t + ε) ^ 2 - nSs t ^ 2) := by
    rw [tsum_congr hsq, hn.tsum_add hfin, tsum_ite_eq]
  rw [htsq] at hle
  have hbt : 0 < β ^ t := pow_pos hβ t
  have hgain : ε * (β ^ (t + 2 + 1) * ∑' k, (β * δS) ^ k * wS (t + 2 + 1 + k)) +
      -ε * (β ^ (t + 0 + 1) * ∑' k, (β * δU) ^ k * wU (t + 0 + 1 + k)) -
      e / 2 * (β ^ t * ((nSs t + ε) ^ 2 - nSs t ^ 2)) =
      β ^ t * (ε ^ 2 * (1 + e / 2)) := by
    have hε : ε * (1 + e) = PS - PU - e * nSs t := by
      simp only [ε]; field_simp
    have e1 : β ^ (t + 2 + 1) = β ^ t * β ^ 3 := by rw [← pow_add]
    have e2 : β ^ (t + 0 + 1) = β ^ t * β := by rw [add_zero, pow_succ]
    rw [e1, e2]
    simp only [PS, PU] at hε
    linear_combination (-(β ^ t * ε)) * hε
  have h0 : β ^ t * (ε ^ 2 * (1 + e / 2)) ≤ 0 := by linarith
  have h1 : ε = 0 := by
    have h0' : 0 ≤ β ^ t * (ε ^ 2 * (1 + e / 2)) := by positivity
    have := le_antisymm h0 h0'
    rw [mul_eq_zero, mul_eq_zero] at this
    rcases this with h | h | h
    · exact absurd h hbt.ne'
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
    · linarith
  have : PS - PU - e * nSs t = 0 := by
    have hε : ε * (1 + e) = PS - PU - e * nSs t := by
      simp only [ε]; field_simp
    rw [← hε, h1, zero_mul]
  linarith

/-- LS, (7.5.11), p. 237, **corrected**: with `e = 0` the family equates present values,
`β∑_{j≥1}(βδ_U)^{j−1}w_{U,t+j} = β³∑_{j≥3}(βδ_S)^{j−3}w_{S,t+j}` (written with `k = j − 1`,
`k = j − 3`). -/
theorem eq_7_5_11 {β δU δS U0 S0 : ℝ} {preU preS n wU wS nSs : ℕ → ℝ} (hβ : 0 < β)
    (hopt : FamOptimal β δU δS 0 U0 S0 preU preS n wU wS nSs)
    (hU : Summable fun s => β ^ s * wU s * ttbStock δU U0 0 preU (fun r => n r - nSs r) s)
    (hS : Summable fun s => β ^ s * wS s * ttbStock δS S0 2 preS nSs s)
    (hn : Summable fun s => β ^ s * nSs s ^ 2)
    (hDU : ∀ t, Summable fun k => (β * δU) ^ k * wU (t + 0 + 1 + k))
    (hDS : ∀ t, Summable fun k => (β * δS) ^ k * wS (t + 2 + 1 + k)) (t : ℕ) :
    β * ∑' k, (β * δU) ^ k * wU (t + 1 + k) = β ^ 3 * ∑' k, (β * δS) ^ k * wS (t + 3 + k) := by
  have h := eq_7_5_foc hβ le_rfl hopt hU hS hn hDU hDS t
  simp only [zero_mul, add_zero] at h
  linarith

/-- A proved instance of family optimality: with zero wages and `e = 0` every allocation is
optimal. -/
theorem fam_optimal_zero_wage (β δU δS U0 S0 : ℝ) (preU preS n nSs : ℕ → ℝ) :
    FamOptimal β δU δS 0 U0 S0 preU preS n 0 0 nSs := by
  intro nS _
  simp [famObj]

/-- LS, (7.5.11), p. 237, **as printed, false**: with `β = δ_U = δ_S = 1/2` and constant wages
`w_U = 1`, `w_S = 4`, the corrected condition holds (both sides `2/3`), while the printed left
side `β∑_{j≥1}(βδ_U)ʲw_U = 1/6`. -/
theorem eq_7_5_11_printed_false :
    (1 / 2 : ℝ) * ∑' k : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ k * 1 =
        (1 / 2) ^ 3 * ∑' k : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ k * 4 ∧
      (1 / 2 : ℝ) * ∑' j : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ (j + 1) * 1 ≠
        (1 / 2) ^ 3 * ∑' k : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ k * 4 := by
  have hg : ∑' k : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ k = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hg' : ∑' j : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ (j + 1) = 1 / 3 := by
    simp only [pow_succ, tsum_mul_right, hg]; norm_num
  simp only [mul_one, tsum_mul_right, hg, hg']
  norm_num

end LS.RecursiveEquilibriumI
