/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAggregateLaborSupply.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Krusell et al.: guess and verify the value function

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.9.1-31.9.2,
pp. 1357-1362 (Krusell, Mukoyama, Rogerson and Şahin 2008). A deterministic Chang-Kim agent
with `z ≡ 1`, `1 + r = 1/β`, utility `log c − Bn`, `n ∈ {0, 1}`, budget
`a′ = a/β + wn − c`, `B > 1`.

**Method.** We write the guess (31.9.1) as a *lottery value*:
`V(a) = max_{ψ ∈ [0, 1]} [log((1 − β)a/β + wψ) − Bψ]/(1 − β)`, the value of consuming the
annuity of wealth plus a fraction `ψ` of the wage forever (`ksV`, `ks_phi_le`). This is the
time-averaging/lottery insight of §31.2. The Bellman inequality then follows from concavity of
the logarithm alone: for every choice `(n, a′)`,
`(1 − β)[log c − Bn] + β(1 − β)V(a′) ≤ φ(a, (1 − β)n + βψ*(a′)) ≤ (1 − β)V(a)`
(`ks_bellman_le`). This verifies (31.9.4) on all segments at once, including the corner regions
and the strict preferences the book leaves to the reader (see `KrusellPolicy`).

* The thresholds (31.9.2), (31.9.3), (31.9.6), (31.9.8) (`ksAlo`, `ksAhi`, `ksAsHi`, `ksAsLo`;
  `eq_31_9_2`, `eq_31_9_3`),
  footnote 11 (`a̲ < 0` iff `B > 1`, `ks_alo_neg`), footnote 14 (`a⋆ < a^⋆` iff `β > 1/2`,
  `ks_fn14`), and the ordering `a̲ < a⋆ < a^⋆ < ā` (`ks_order`).
* **(31.9.1)**: the three segments of `V` (`eq_31_9_1`).
* `V` is concave and `C¹` on `(a_lim, ∞)`, `a_lim = −βw/(1 − β)`, with
  `V′(a) = 1/(βc*(a))` (`ks_supergrad`, `ks_V_concave`, `ks_V_hasDerivAt`), strictly increasing
  (`ks_V_strictMono`); smooth pasting at `a̲` and `ā` with slope `B/(βw)`
  (`ks_smooth_pasting`).
* (31.9.5)-(31.9.8) and footnotes 12-13 (`eq_31_9_5`, `eq_31_9_7`, `ks_fn12`, `ks_fn13`).
* **The Bellman inequality** for every choice `(n, a′)`, with the equality conditions
  (`ks_bellman`, `ks_bellman_le`, `ks_bellman_eq`). The policies, the strict preferences and
  (31.9.4) itself are in `KrusellPolicy`; the sequence problem in `KrusellSequence`.
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

/-- The natural borrowing limit `a_lim = −βw/(1 − β)`. -/
noncomputable def ksAlim (β w : ℝ) : ℝ := -(β * w) / (1 - β)

/-- (31.9.2): `a̲ = βw(B⁻¹ − 1)/(1 − β)`. -/
noncomputable def ksAlo (β w B : ℝ) : ℝ := β * w / (1 - β) * (1 / B - 1)

/-- (31.9.3): `ā = βwB⁻¹/(1 − β)`. -/
noncomputable def ksAhi (β w B : ℝ) : ℝ := β * w / (1 - β) * (1 / B)

/-- (31.9.8): `a⋆ = a̲ + βw`. -/
noncomputable def ksAsLo (β w B : ℝ) : ℝ := ksAlo β w B + β * w

/-- (31.9.6): `a^⋆ = ā − βw`. -/
noncomputable def ksAsHi (β w B : ℝ) : ℝ := ksAhi β w B - β * w

/-- The unconstrained lottery weight `(w/B − (1 − β)a/β)/w`. -/
noncomputable def ksRaw (β w B a : ℝ) : ℝ := (w / B - (1 - β) * a / β) / w

/-- The optimal lottery weight `ψ*(a) ∈ [0, 1]`. -/
noncomputable def ksPsi (β w B a : ℝ) : ℝ := max 0 (min 1 (ksRaw β w B a))

/-- Optimal consumption `c*(a) = (1 − β)a/β + wψ*(a)`. -/
noncomputable def ksC (β w B a : ℝ) : ℝ := (1 - β) * a / β + w * ksPsi β w B a

/-- The flow value `φ(a, ψ) = log((1 − β)a/β + wψ) − Bψ`. -/
noncomputable def ksPhi (β w B a ψ : ℝ) : ℝ := Real.log ((1 - β) * a / β + w * ψ) - B * ψ

/-- The guessed value function (31.9.1), `V(a) = φ(a, ψ*(a))/(1 − β)`. -/
noncomputable def ksV (β w B a : ℝ) : ℝ := (Real.log (ksC β w B a) - B * ksPsi β w B a) / (1 - β)

variable {β w B : ℝ}

theorem ks_psi_mem (a : ℝ) : ksPsi β w B a ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ks_raw_eq (hβ0 : 0 < β) (hw : 0 < w) (a : ℝ) :
    ksRaw β w B a = 1 / B - (1 - β) * a / (β * w) := by
  unfold ksRaw; field_simp

/-- `ψ*(a) = 1` iff `a ≤ a̲` (the poor region). -/
theorem ks_raw_ge_one_iff (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} :
    1 ≤ ksRaw β w B a ↔ a ≤ ksAlo β w B := by
  rw [ks_raw_eq hβ0 hw, ksAlo]
  have h1 : 0 < 1 - β := by linarith
  constructor
  · intro h
    have : (1 - β) * a / (β * w) ≤ 1 / B - 1 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]; linarith
  · intro h
    rw [div_mul_eq_mul_div, le_div_iff₀ h1] at h
    have : (1 - β) * a / (β * w) ≤ 1 / B - 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith

/-- `raw(a) ≤ 0` iff `a ≥ ā` (the rich region). -/
theorem ks_raw_le_zero_iff (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} :
    ksRaw β w B a ≤ 0 ↔ ksAhi β w B ≤ a := by
  rw [ks_raw_eq hβ0 hw, ksAhi]
  have h1 : 0 < 1 - β := by linarith
  constructor
  · intro h
    have : 1 / B ≤ (1 - β) * a / (β * w) := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ h1]; linarith
  · intro h
    rw [div_mul_eq_mul_div, div_le_iff₀ h1] at h
    have : 1 / B ≤ (1 - β) * a / (β * w) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

/-- The poor region `a ≤ a̲`: `ψ* = 1`, `c* = (1 − β)a/β + w`. -/
theorem ks_poor (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} (ha : a ≤ ksAlo β w B) :
    ksPsi β w B a = 1 ∧ ksC β w B a = (1 - β) * a / β + w := by
  have h := (ks_raw_ge_one_iff hβ0 hβ1 hw).2 ha
  have : ksPsi β w B a = 1 := by
    unfold ksPsi; rw [min_eq_left h, max_eq_right zero_le_one]
  exact ⟨this, by unfold ksC; rw [this, mul_one]⟩

/-- The rich region `a ≥ ā`: `ψ* = 0`, `c* = (1 − β)a/β`. -/
theorem ks_rich (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} (ha : ksAhi β w B ≤ a) :
    ksPsi β w B a = 0 ∧ ksC β w B a = (1 - β) * a / β := by
  have h := (ks_raw_le_zero_iff hβ0 hβ1 hw).2 ha
  have : ksPsi β w B a = 0 := by
    unfold ksPsi; rw [max_eq_left (le_trans (min_le_right _ _) h)]
  exact ⟨this, by unfold ksC; rw [this, mul_zero, add_zero]⟩

/-- The middle region `a̲ ≤ a ≤ ā`: `ψ* = raw(a)` and `c* = w/B`. -/
theorem ks_mid (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} (h1 : ksAlo β w B ≤ a)
    (h2 : a ≤ ksAhi β w B) : ksPsi β w B a = ksRaw β w B a ∧ ksC β w B a = w / B := by
  have hlo : ksRaw β w B a ≤ 1 := by
    rcases h1.eq_or_lt with h | h
    · rw [← h]
      have := (ks_raw_ge_one_iff (B := B) hβ0 hβ1 hw).2 le_rfl
      rw [ks_raw_eq hβ0 hw, ksAlo]
      rw [ks_raw_eq hβ0 hw, ksAlo] at this
      have e : (1 - β) * (β * w / (1 - β) * (1 / B - 1)) / (β * w) = 1 / B - 1 := by
        field_simp [show (1 - β) ≠ 0 by linarith]
      rw [e]; linarith
    · by_contra hc; push Not at hc
      exact absurd ((ks_raw_ge_one_iff hβ0 hβ1 hw).1 hc.le) (not_le.2 h)
  have hhi : 0 ≤ ksRaw β w B a := by
    rcases h2.eq_or_lt with h | h
    · rw [h, ks_raw_eq hβ0 hw, ksAhi]
      have e : (1 - β) * (β * w / (1 - β) * (1 / B)) / (β * w) = 1 / B := by
        field_simp [show (1 - β) ≠ 0 by linarith]
      rw [e]; linarith
    · by_contra hc; push Not at hc
      exact absurd ((ks_raw_le_zero_iff hβ0 hβ1 hw).1 hc.le) (not_le.2 h)
  have hp : ksPsi β w B a = ksRaw β w B a := by
    unfold ksPsi; rw [min_eq_right hlo, max_eq_right hhi]
  refine ⟨hp, ?_⟩
  unfold ksC; rw [hp, ksRaw]; field_simp; ring

/-- `c*(a) > 0` above the natural borrowing limit. -/
theorem ks_C_pos (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) : 0 < ksC β w B a := by
  have h1 : 0 < 1 - β := by linarith
  rcases le_or_gt a (ksAlo β w B) with h | h
  · rw [(ks_poor hβ0 hβ1 hw h).2]
    unfold ksAlim at ha
    rw [div_lt_iff₀ h1] at ha
    have : 0 < (1 - β) * a + β * w := by linarith
    have e : (1 - β) * a / β + w = ((1 - β) * a + β * w) / β := by field_simp
    rw [e]; positivity
  rcases le_or_gt a (ksAhi β w B) with h' | h'
  · rw [(ks_mid hβ0 hβ1 hw h.le h').2]; positivity
  · rw [(ks_rich hβ0 hβ1 hw h'.le).2]
    have : 0 < ksAhi β w B := by unfold ksAhi; positivity
    have : 0 < a := by linarith
    positivity

/-- **The Kuhn-Tucker condition for `ψ*`**: `(w/c*(a) − B)(ψ − ψ*(a)) ≤ 0` on `[0, 1]`. -/
theorem ks_kkt (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) {ψ : ℝ} (hψ : ψ ∈ Icc (0 : ℝ) 1) :
    (w / ksC β w B a - B) * (ψ - ksPsi β w B a) ≤ 0 := by
  have hc := ks_C_pos hβ0 hβ1 hw hB ha
  rcases le_or_gt a (ksAlo β w B) with h | h
  · obtain ⟨hp, hcc⟩ := ks_poor hβ0 hβ1 hw h
    rw [hp]
    have hraw := (ks_raw_ge_one_iff (B := B) hβ0 hβ1 hw).2 h
    have : B ≤ w / ksC β w B a := by
      rw [le_div_iff₀ hc, hcc]
      unfold ksRaw at hraw
      rw [le_div_iff₀ hw] at hraw
      have : B * ((1 - β) * a / β + w) ≤ B * (w / B) := by
        apply mul_le_mul_of_nonneg_left _ hB.le; linarith
      rw [show B * (w / B) = w by field_simp] at this
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hψ.2])
  rcases le_or_gt a (ksAhi β w B) with h' | h'
  · rw [(ks_mid hβ0 hβ1 hw h.le h').2]
    have : w / (w / B) - B = 0 := by field_simp; ring
    rw [this, zero_mul]
  · obtain ⟨hp, hcc⟩ := ks_rich hβ0 hβ1 hw h'.le
    rw [hp]
    have hraw := (ks_raw_le_zero_iff (B := B) hβ0 hβ1 hw).2 h'.le
    have : w / ksC β w B a ≤ B := by
      rw [div_le_iff₀ hc, hcc]
      unfold ksRaw at hraw
      rw [div_nonpos_iff] at hraw
      rcases hraw with ⟨_, h1⟩ | ⟨h1, _⟩
      · linarith
      · have : w / B ≤ (1 - β) * a / β := by linarith
        have := mul_le_mul_of_nonneg_left this hB.le
        rw [show B * (w / B) = w by field_simp] at this
        linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hψ.1])

/-- **`ψ*(a)` maximises `φ(a, ·)` on `[0, 1]`**, strictly. -/
theorem ks_phi_le (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a ψ : ℝ}
    (ha : ksAlim β w < a) (hψ : ψ ∈ Icc (0 : ℝ) 1) (hpos : 0 < (1 - β) * a / β + w * ψ) :
    ksPhi β w B a ψ ≤ ksPhi β w B a (ksPsi β w B a) ∧
      (ψ ≠ ksPsi β w B a → ksPhi β w B a ψ < ksPhi β w B a (ksPsi β w B a)) := by
  have hc := ks_C_pos hβ0 hβ1 hw hB ha
  have hk := ks_kkt hβ0 hβ1 hw hB ha hψ
  have e : (1 - β) * a / β + w * ψ - ksC β w B a = w * (ψ - ksPsi β w B a) := by
    unfold ksC; ring
  have e2 : (w * (ψ - ksPsi β w B a)) / ksC β w B a =
      w / ksC β w B a * (ψ - ksPsi β w B a) := by field_simp
  unfold ksPhi
  rw [show (1 - β) * a / β + w * ksPsi β w B a = ksC β w B a from rfl]
  constructor
  · have := basic_log_le_tangent hpos hc
    rw [e, e2] at this
    nlinarith
  · intro hne
    have hne' : (1 - β) * a / β + w * ψ ≠ ksC β w B a := by
      intro h; apply hne
      have : w * (ψ - ksPsi β w B a) = 0 := by rw [← e, h, sub_self]
      have := (mul_eq_zero.1 this).resolve_left hw.ne'
      linarith
    have := basic_log_lt_tangent hpos hc hne'
    rw [e, e2] at this
    nlinarith

/-- `(1 − β)V(a) = φ(a, ψ*(a))`. -/
theorem ks_V_phi (hβ1 : β < 1) (a : ℝ) :
    (1 - β) * ksV β w B a = ksPhi β w B a (ksPsi β w B a) := by
  unfold ksV ksPhi ksC
  field_simp [show (1 - β) ≠ 0 by linarith]

/-- **The Bellman inequality by Jensen** (the core of §31.9.2): for `a, a′ > a_lim`,
`n ∈ [0, 1]` (in particular `n ∈ {0, 1}`) and `c = a/β + wn − a′ > 0`,
`log c − Bn + βV(a′) ≤ V(a)`. Equality forces `c = c*(a′)` and
`(1 − β)n + βψ*(a′) = ψ*(a)`; otherwise the inequality is strict. -/
theorem ks_bellman (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a n a' : ℝ}
    (ha : ksAlim β w < a) (hn : n ∈ Icc (0 : ℝ) 1) (ha' : ksAlim β w < a')
    (hc : 0 < a / β + w * n - a') :
    Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' ≤ ksV β w B a ∧
      ((a / β + w * n - a' ≠ ksC β w B a' ∨
          (1 - β) * n + β * ksPsi β w B a' ≠ ksPsi β w B a) →
        Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' < ksV β w B a) := by
  have h1β : 0 < 1 - β := by linarith
  set c := a / β + w * n - a' with hcdef
  have hc' := ks_C_pos hβ0 hβ1 hw hB ha'
  set ψh := (1 - β) * n + β * ksPsi β w B a' with hψh
  have hψh_mem : ψh ∈ Icc (0 : ℝ) 1 := by
    have := ks_psi_mem (β := β) (w := w) (B := B) a'
    constructor <;> nlinarith [hn.1, hn.2, this.1, this.2]
  have hsum : (1 - β) * c + β * ksC β w B a' = (1 - β) * a / β + w * ψh := by
    rw [hcdef, hψh]; simp only [ksC]; field_simp; ring
  have hpos : 0 < (1 - β) * a / β + w * ψh := by rw [← hsum]; positivity
  -- Jensen for the logarithm
  have hJ : (1 - β) * Real.log c + β * Real.log (ksC β w B a') ≤
      Real.log ((1 - β) * c + β * ksC β w B a') := by
    have := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 hc) (mem_Ioi.2 hc') h1β.le hβ0.le
      (by ring)
    simpa [smul_eq_mul] using this
  have hφ := ks_phi_le hβ0 hβ1 hw hB ha hψh_mem hpos
  have hVa := ks_V_phi (w := w) (B := B) hβ1 a
  have hVa' : (1 - β) * (β * ksV β w B a') =
      β * (Real.log (ksC β w B a') - B * ksPsi β w B a') := by
    unfold ksV; field_simp
  have key : (1 - β) * (Real.log c - B * n + β * ksV β w B a') =
      (1 - β) * Real.log c + β * Real.log (ksC β w B a') - B * ψh := by
    rw [mul_add, hVa', hψh]; ring
  have hphi : ksPhi β w B a ψh = Real.log ((1 - β) * c + β * ksC β w B a') - B * ψh := by
    unfold ksPhi; rw [hsum]
  constructor
  · have : (1 - β) * (Real.log c - B * n + β * ksV β w B a') ≤ (1 - β) * ksV β w B a := by
      rw [key, hVa]; linarith [hφ.1]
    exact le_of_mul_le_mul_left this h1β
  · intro hne
    have : (1 - β) * (Real.log c - B * n + β * ksV β w B a') < (1 - β) * ksV β w B a := by
      rw [key, hVa]
      rcases hne with hne | hne
      · have hJs : (1 - β) * Real.log c + β * Real.log (ksC β w B a') <
            Real.log ((1 - β) * c + β * ksC β w B a') := by
          have := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 hc) (mem_Ioi.2 hc') hne h1β hβ0
            (by ring)
          simpa [smul_eq_mul] using this
        linarith [hφ.1]
      · linarith [hφ.2 hne]
    exact lt_of_mul_lt_mul_left this h1β.le

/-- `ks_bellman`, the weak inequality. -/
theorem ks_bellman_le (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a n a' : ℝ}
    (ha : ksAlim β w < a) (hn : n ∈ Icc (0 : ℝ) 1) (ha' : ksAlim β w < a')
    (hc : 0 < a / β + w * n - a') :
    Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' ≤ ksV β w B a :=
  (ks_bellman hβ0 hβ1 hw hB ha hn ha' hc).1

/-- **Equality in the Bellman inequality**: if `c = c*(a′)` and
`(1 − β)n + βψ*(a′) = ψ*(a)`, then `log c − Bn + βV(a′) = V(a)`. -/
theorem ks_bellman_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a n a' : ℝ}
    (ha' : ksAlim β w < a') (hcc : a / β + w * n - a' = ksC β w B a')
    (hψ : (1 - β) * n + β * ksPsi β w B a' = ksPsi β w B a) :
    Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' = ksV β w B a := by
  have h1β : 0 < 1 - β := by linarith
  have hc' := ks_C_pos hβ0 hβ1 hw hB ha'
  -- `c*(a) = (1 − β)c + βc*(a′) = c*(a′)`
  have hCa : ksC β w B a = ksC β w B a' := by
    have : ksC β w B a = (1 - β) * (a / β + w * n - a') + β * ksC β w B a' := by
      simp only [ksC]; rw [← hψ]; field_simp; ring
    rw [this, hcc]; ring
  have e : (1 - β) * (Real.log (a / β + w * n - a') - B * n + β * ksV β w B a') =
      (1 - β) * ksV β w B a := by
    unfold ksV
    rw [hcc, hCa, ← hψ]
    field_simp
    ring
  exact mul_left_cancel₀ h1β.ne' e

/-! ### Thresholds -/

/-- **Footnote 11**, LS p. 1358: `a̲ < 0` iff `B > 1`. -/
theorem ks_alo_neg (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    ksAlo β w B < 0 ↔ 1 < B := by
  unfold ksAlo
  have hc : 0 < β * w / (1 - β) := div_pos (mul_pos hβ0 hw) (by linarith)
  constructor
  · intro h
    have : 1 / B - 1 < 0 := by
      by_contra h'; push Not at h'; nlinarith
    rw [sub_neg, div_lt_one hB] at this; exact this
  · intro h
    have : 1 / B - 1 < 0 := by rw [sub_neg, div_lt_one hB]; exact h
    nlinarith

/-- **Footnote 14**, LS pp. 1362-1363: `a⋆ < a^⋆` iff `β > 1/2`. -/
theorem ks_fn14 (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    ksAsLo β w B < ksAsHi β w B ↔ 1 / 2 < β := by
  unfold ksAsLo ksAsHi ksAlo ksAhi
  have h1 : 0 < 1 - β := by linarith
  have e : β * w / (1 - β) * (1 / B) - β * w - (β * w / (1 - β) * (1 / B - 1) + β * w) =
      β * w * (2 * β - 1) / (1 - β) := by field_simp; ring
  constructor
  · intro h
    have : 0 < β * w * (2 * β - 1) / (1 - β) := by linarith
    have : 0 < β * w * (2 * β - 1) := by
      by_contra h'; push Not at h'
      exact absurd this (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h' h1.le))
    have := (pos_iff_pos_of_mul_pos this).1 (mul_pos hβ0 hw)
    linarith
  · intro h
    have : 0 < β * w * (2 * β - 1) / (1 - β) := by
      have : 0 < 2 * β - 1 := by linarith
      positivity
    linarith

/-- `a_lim < a̲` for every `β ∈ (0, 1)`. -/
theorem ks_order_lim (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    ksAlim β w < ksAlo β w B := by
  unfold ksAlim ksAlo
  have : 0 < 1 - β := by linarith
  have e : β * w / (1 - β) * (1 / B - 1) - -(β * w) / (1 - β) =
      β * w / (1 - β) * (1 / B) := by field_simp; ring
  have : 0 < β * w / (1 - β) * (1 / B) := by positivity
  linarith

/-- LS p. 1362: for `β > 1/2`, `a̲ < a⋆ < a^⋆ < ā`; and `a_lim < a̲`. -/
theorem ks_order (hβ0 : 1 / 2 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    ksAlim β w < ksAlo β w B ∧ ksAlo β w B < ksAsLo β w B ∧
      ksAsLo β w B < ksAsHi β w B ∧ ksAsHi β w B < ksAhi β w B := by
  have hβ : 0 < β := by linarith
  refine ⟨ks_order_lim hβ hβ1 hw hB, ?_, (ks_fn14 hβ hβ1 hw hB).2 hβ0, ?_⟩
  · unfold ksAsLo; nlinarith
  · unfold ksAsHi; nlinarith

/-- `a̲` is a fixed point of working with `c = w/B`: `a̲/β + w − w/B = a̲`; and `ā` of not working:
`ā/β − w/B = ā`. -/
theorem ks_fixed (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) :
    ksAlo β w B / β + w - w / B = ksAlo β w B ∧ ksAhi β w B / β - w / B = ksAhi β w B := by
  have : (1 - β) ≠ 0 := by linarith
  unfold ksAlo ksAhi
  constructor <;> field_simp <;> ring

/-- **(31.9.2)**, LS p. 1358: the highest constant consumption from working forever,
`w + ra = w + (1 − β)a/β`, equals `w/B` iff `a = a̲`. -/
theorem eq_31_9_2 (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) {a : ℝ} :
    w + (1 - β) / β * a = w / B ↔ a = ksAlo β w B := by
  have h1 : (1 - β) ≠ 0 := by linarith
  unfold ksAlo
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **(31.9.3)**, LS p. 1358: the highest constant consumption from never working,
`ra = (1 − β)a/β`, equals `w/B` iff `a = ā`. -/
theorem eq_31_9_3 (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) {a : ℝ} :
    (1 - β) / β * a = w / B ↔ a = ksAhi β w B := by
  have h1 : (1 - β) ≠ 0 := by linarith
  unfold ksAhi
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp

/-- **(31.9.5)**, LS p. 1360: with `V′(a′) = B/(βw)` the working first-order condition
`1/((1 + r)a + w − a′) = βV′(a′)` gives `a′ = a/β + w − w/B`, and consumption `w/B`. -/
theorem eq_31_9_5 (hβ0 : 0 < β) (hw : 0 < w) (hB : 0 < B) {a a' : ℝ}
    (hpos : 0 < a / β + w - a') :
    1 / (a / β + w - a') = β * (B / (β * w)) ↔ a' = a / β + w - w / B := by
  rw [show β * (B / (β * w)) = B / w by field_simp, div_eq_div_iff hpos.ne' hw.ne']
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **(31.9.7)**, LS p. 1361: not working, `a′ = a/β − w/B`, consumption `w/B`. -/
theorem eq_31_9_7 (hβ0 : 0 < β) (hw : 0 < w) (hB : 0 < B) {a a' : ℝ}
    (hpos : 0 < a / β - a') :
    1 / (a / β - a') = β * (B / (β * w)) ↔ a' = a / β - w / B := by
  rw [show β * (B / (β * w)) = B / w by field_simp, div_eq_div_iff hpos.ne' hw.ne']
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **Footnote 12 / (31.9.6)**, LS p. 1360: `a^⋆/β + w − w/B = ā`. -/
theorem ks_fn12 (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) :
    ksAsHi β w B / β + w - w / B = ksAhi β w B := by
  have := (ks_fixed (w := w) hβ0 hβ1 hB).2
  unfold ksAsHi; field_simp; field_simp at this; linarith

/-- **Footnote 13 / (31.9.8)**, LS p. 1361: `a⋆/β − w/B = a̲`. -/
theorem ks_fn13 (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) :
    ksAsLo β w B / β - w / B = ksAlo β w B := by
  have := (ks_fixed (w := w) hβ0 hβ1 hB).1
  unfold ksAsLo; field_simp; field_simp at this; linarith

/-! ### The value function -/

/-- **(31.9.1)**, LS p. 1357: the three segments of the guessed value function. -/
theorem eq_31_9_1 (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ} :
    (a ≤ ksAlo β w B →
      ksV β w B a = (Real.log ((1 - β) / β * a + w) - B) / (1 - β)) ∧
    (ksAlo β w B ≤ a → a ≤ ksAhi β w B →
      ksV β w B a = 1 / (1 - β) * (Real.log (w / B) - 1) + B / (β * w) * a) ∧
    (ksAhi β w B ≤ a → ksV β w B a = Real.log ((1 - β) / β * a) / (1 - β)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · obtain ⟨hp, hc⟩ := ks_poor hβ0 hβ1 hw h
    unfold ksV; rw [hp, hc]; ring_nf
  · obtain ⟨hp, hc⟩ := ks_mid hβ0 hβ1 hw h h'
    unfold ksV; rw [hp, hc, ks_raw_eq hβ0 hw]
    field_simp
    ring
  · obtain ⟨hp, hc⟩ := ks_rich hβ0 hβ1 hw h
    unfold ksV; rw [hp, hc]; ring_nf

/-- **The supergradient of `V`**: for `x, y > a_lim`, `V(x) ≤ V(y) + (x − y)/(βc*(y))`. -/
theorem ks_supergrad (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {x y : ℝ}
    (hx : ksAlim β w < x) (hy : ksAlim β w < y) :
    ksV β w B x ≤ ksV β w B y + (x - y) / (β * ksC β w B y) := by
  have h1β : 0 < 1 - β := by linarith
  have hcx := ks_C_pos hβ0 hβ1 hw hB hx
  have hcy := ks_C_pos hβ0 hβ1 hw hB hy
  have hk := ks_kkt hβ0 hβ1 hw hB hy (ks_psi_mem (β := β) (w := w) (B := B) x)
  have ht := basic_log_le_tangent hcx hcy
  have e : ksC β w B x - ksC β w B y =
      (1 - β) * (x - y) / β + w * (ksPsi β w B x - ksPsi β w B y) := by unfold ksC; ring
  rw [e] at ht
  have hx' := ks_V_phi (w := w) (B := B) hβ1 x
  have hy' := ks_V_phi (w := w) (B := B) hβ1 y
  unfold ksPhi at hx' hy'
  rw [show (1 - β) * x / β + w * ksPsi β w B x = ksC β w B x from rfl] at hx'
  rw [show (1 - β) * y / β + w * ksPsi β w B y = ksC β w B y from rfl] at hy'
  have e2 : ((1 - β) * (x - y) / β + w * (ksPsi β w B x - ksPsi β w B y)) / ksC β w B y =
      (1 - β) * ((x - y) / (β * ksC β w B y)) +
        w / ksC β w B y * (ksPsi β w B x - ksPsi β w B y) := by
    field_simp
  rw [e2] at ht
  have : (1 - β) * ksV β w B x ≤ (1 - β) * (ksV β w B y + (x - y) / (β * ksC β w B y)) := by
    nlinarith
  exact le_of_mul_le_mul_left this h1β

/-- **`V` is concave** on `(a_lim, ∞)` (LS p. 1360). -/
theorem ks_V_concave (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    ConcaveOn ℝ (Ioi (ksAlim β w)) (ksV β w B) := by
  refine ⟨convex_Ioi _, fun x hx y hy s t hs ht hst => ?_⟩
  have hx' := sub_pos.2 (mem_Ioi.1 hx)
  have hy' := sub_pos.2 (mem_Ioi.1 hy)
  have hz : ksAlim β w < s * x + t * y := by
    have e : s * x + t * y - ksAlim β w = s * (x - ksAlim β w) + t * (y - ksAlim β w) := by
      rw [show t = 1 - s by linarith]; ring
    rcases hs.eq_or_lt with h | h
    · have ht1 : t = 1 := by linarith
      rw [← h, ht1]; simp only [zero_mul, one_mul, zero_add]; exact mem_Ioi.1 hy
    · nlinarith [mul_pos h hx', mul_nonneg ht hy'.le]
  set z := s * x + t * y with hzdef
  have h1 := ks_supergrad (B := B) hβ0 hβ1 hw hB hx hz
  have h2 := ks_supergrad (B := B) hβ0 hβ1 hw hB hy hz
  set G := 1 / (β * ksC β w B z) with hG
  have e1 : (x - z) / (β * ksC β w B z) = (x - z) * G := by rw [hG]; ring
  have e2 : (y - z) / (β * ksC β w B z) = (y - z) * G := by rw [hG]; ring
  rw [e1] at h1
  rw [e2] at h2
  have e : s * (x - z) + t * (y - z) = 0 := by
    rw [hzdef, show t = 1 - s by linarith]; ring
  have e3 : G * (s * (x - z) + t * (y - z)) = 0 := by rw [e, mul_zero]
  simp only [smul_eq_mul]
  rw [← hzdef]
  have e4 : s * ksV β w B z + t * ksV β w B z = ksV β w B z := by rw [← add_mul, hst, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

/-- `c*` is continuous. -/
theorem ks_C_continuous : Continuous (ksC β w B) := by
  unfold ksC ksPsi ksRaw
  fun_prop

/-- **`V` is differentiable** with `V′(a) = 1/(βc*(a))` on `(a_lim, ∞)`: it is `C¹`
(LS p. 1360). -/
theorem ks_V_hasDerivAt (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) : HasDerivAt (ksV β w B) (1 / (β * ksC β w B a)) a := by
  set g : ℝ → ℝ := fun y => 1 / (β * ksC β w B y) with hg
  have hca := ks_C_pos hβ0 hβ1 hw hB ha
  have hgc : ContinuousAt g a := by
    apply ContinuousAt.div continuousAt_const
      (continuousAt_const.mul ks_C_continuous.continuousAt)
    exact (mul_pos hβ0 hca).ne'
  rw [hasDerivAt_iff_tendsto]
  have hev : ∀ᶠ x in 𝓝 a, ksAlim β w < x := lt_mem_nhds ha
  have hbound : ∀ᶠ x in 𝓝 a, ‖x - a‖⁻¹ * ‖ksV β w B x - ksV β w B a - (x - a) • g a‖ ≤
      |g x - g a| := by
    filter_upwards [hev] with x hx
    have h1 := ks_supergrad (B := B) hβ0 hβ1 hw hB hx ha
    have h2 := ks_supergrad (B := B) hβ0 hβ1 hw hB ha hx
    simp only [Real.norm_eq_abs, smul_eq_mul]
    have e1 : (x - a) / (β * ksC β w B a) = (x - a) * g a := by simp only [hg]; ring
    have e2 : (a - x) / (β * ksC β w B x) = -((x - a) * g x) := by simp only [hg]; ring
    have hu : ksV β w B x - ksV β w B a - (x - a) * g a ≤ 0 := by linarith
    have hl : (g x - g a) * (x - a) ≤ ksV β w B x - ksV β w B a - (x - a) * g a := by
      linarith
    have hD : |ksV β w B x - ksV β w B a - (x - a) * g a| ≤ |g x - g a| * |x - a| := by
      rw [abs_of_nonpos hu]
      have := neg_abs_le ((g x - g a) * (x - a))
      rw [abs_mul] at this
      linarith
    rcases eq_or_ne x a with h | h
    · subst h; simp
    have hxa : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 h)
    rw [inv_mul_le_iff₀ hxa]
    linarith [mul_comm (|g x - g a|) (|x - a|)]
  have hlim : Tendsto (fun x => |g x - g a|) (𝓝 a) (𝓝 0) := by
    have h3 : ContinuousAt (fun x => |g x - g a|) a := (hgc.sub continuousAt_const).abs
    simpa using h3.tendsto
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) hbound hlim

/-- **`V` is strictly increasing** on `(a_lim, ∞)`. -/
theorem ks_V_strictMono (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {x y : ℝ}
    (hx : ksAlim β w < x) (hxy : x < y) : ksV β w B x < ksV β w B y := by
  have hy : ksAlim β w < y := hx.trans hxy
  have h := ks_supergrad (B := B) hβ0 hβ1 hw hB hx hy
  have hc := ks_C_pos hβ0 hβ1 hw hB hy
  have : (x - y) / (β * ksC β w B y) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

/-- **Smooth pasting**, LS p. 1359: the poor segment has slope `B/(βw)` at `a̲` and the rich
segment has slope `B/(βw)` at `ā`, the slope of the linear segment; and `V′ = B/(βw)` on
`[a̲, ā]`. -/
theorem ks_smooth_pasting (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) :
    HasDerivAt (fun a => (Real.log ((1 - β) / β * a + w) - B) / (1 - β)) (B / (β * w))
        (ksAlo β w B) ∧
      HasDerivAt (fun a => Real.log ((1 - β) / β * a) / (1 - β)) (B / (β * w))
        (ksAhi β w B) ∧
      ∀ a ∈ Icc (ksAlo β w B) (ksAhi β w B),
        HasDerivAt (ksV β w B) (B / (β * w)) a := by
  have h1β : 0 < 1 - β := by linarith
  have hlo : (1 - β) / β * ksAlo β w B + w = w / B := by
    unfold ksAlo; field_simp; ring
  have hhi : (1 - β) / β * ksAhi β w B = w / B := by
    unfold ksAhi; field_simp
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · have hd : HasDerivAt (fun a => (1 - β) / β * a + w) ((1 - β) / β) (ksAlo β w B) := by
      simpa using ((hasDerivAt_id _).const_mul ((1 - β) / β)).add_const w
    have := ((hd.log (by rw [hlo]; positivity)).sub_const B).div_const (1 - β)
    convert this using 1
    rw [hlo]; field_simp
  · have hd : HasDerivAt (fun a => (1 - β) / β * a) ((1 - β) / β) (ksAhi β w B) := by
      simpa using (hasDerivAt_id _).const_mul ((1 - β) / β)
    have := (hd.log (by rw [hhi]; positivity)).div_const (1 - β)
    convert this using 1
    rw [hhi]; field_simp
  · have hlim : ksAlim β w < a := (ks_order_lim hβ0 hβ1 hw hB).trans_le ha.1
    have := ks_V_hasDerivAt hβ0 hβ1 hw hB hlim
    rw [(ks_mid hβ0 hβ1 hw ha.1 ha.2).2] at this
    convert this using 1
    field_simp

end LS.AggregateLaborSupply
