/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Exercises6
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exercises 9.11 (unpleasant monetarist arithmetic), 9.12 (Grandmont–Hall), 9.13 (BKW)

LS, Exercises 9.11–9.13, pp. 375–378.

**Exercise 9.11.** Demand for real balances `g(R)`, `R` the return on currency; Laffer curve
`h(R) = g(R)(1 − R)`, positive on `(R̲, 1)`, `≤ 0` for `R ≤ R̲` and `R ≥ 1`, increasing on
`[R̲, R_m]`, decreasing on `[R_m, 1]`, continuous; bonds pay `R₂ > 1`.
* A stationary equilibrium with `B(t) = B`, `M(t)p(t) = g(R)` satisfies
  `h(R) = D + B(R₂ − 1)` (`exercise_9_11_stationary`).
* (a) For `B = 0` and `0 < D < h(R_m)` there are exactly two stationary equilibria
  (`exercise_9_11_a`, from `ls_ex911_two`).
* (b) Every `0 < B < (h(R_m) − D)/(R₂ − 1)` also gives (two) stationary equilibria
  (`exercise_9_11_b`).
* (c) Among stationary equilibria on the side `R ≥ R_m` of the Laffer curve (the assumption on
  Laffer-curve effects), a lower `B` gives a higher return and a strictly lower inflation rate
  `1/R` (`exercise_9_11_c`).
* The hypotheses hold for `g(R) = R − ½`, `h(R) = (R − ½)(1 − R)`, `R̲ = ½`, `R_m = ¾`
  (`ls_ex911_instance`).

**Exercise 9.12.** With aggregate saving `f` strictly increasing, `f(1) > 0`, `p̄ = H(0)/f(1)` and
interest on currency, the unique equilibrium with valued currency has `1 + r(t) = 1`,
`p(t) = p̄`, `H(t) = H(0)` (`exercise_9_12`); log saving is an instance (`ls_ex912_instance`).

**Exercise 9.13.** Endowment `(w₁, w₂)`, `0 < w₂ < w₁`, log utility, purchases `g` per young
financed by money creation: §9.5 with `τ = 0`, `d = g`.
* (a)–(b) Stationary equilibria solve `f(R)(1 − R) = g`, `f(R) = w₁/2 − w₂/(2R) > 0`; for
  `0 < g < (√w₁ − √w₂)²/2` one exists (`exercise_9_13_b`).
* (c) Below the peak there is always a second one (`exercise_9_13_c`). **Correction**: at the
  peak `g = (√w₁ − √w₂)²/2` there is exactly one (`exercise_9_13_c_counterexample`).
* (d) Every young generation prefers the high-return stationary equilibrium
  (`exercise_9_13_d`).
* (e) With bonds paying `R`, minimum `F = s = f(R)` and `B = s`, the stationary forced-saving
  equilibrium exists whenever a monetary one does (`exercise_9_13_e`).
* (f) The utility-maximising scheme is `B* = F = (w₁ − w₂ + g)/2`,
  `1 + r₂ = (w₁ − w₂ − g)/(w₁ − w₂ + g)`, giving `c₁ = c₂ = (w₁ + w₂ − g)/2`; the minimum binds and
  agents prefer it to not saving (`exercise_9_13_f`, `exercise_9_13_f_participation`).
* (g) It maximises utility among all stationary allocations leaving `g` to the government
  (`exercise_9_13_g`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **Exercise 9.11: stationary equilibria** (LS, p. 375). If `M(t−1)p(t−1) = M(t)p(t) = g`,
`p(t) = Rp(t−1)`, and the budget (2) holds with `B(t) = B(t−1) = B`, then
`g(1 − R) = D + B(R₂ − 1)`. -/
theorem exercise_9_11_stationary {g R D B R₂ M₀ M₁ p₀ p₁ : ℝ} (hp : p₁ = R * p₀)
    (h₀ : M₀ * p₀ = g) (h₁ : M₁ * p₁ = g) (hbud : D = p₁ * (M₁ - M₀) + B - B * R₂) :
    g * (1 - R) = D + B * (R₂ - 1) := by
  have : p₁ * M₀ = R * g := by rw [hp, ← h₀]; ring
  rw [hbud]
  nlinarith

/-- **Two solutions on a hump-shaped Laffer curve** (LS, Exercise 9.11). Let `h` be continuous on
`[R̲, 1]`, `h ≤ 0` for `0 < R ≤ R̲` and `R ≥ 1`, strictly increasing on `[R̲, R_m]` and strictly
decreasing on `[R_m, 1]`. For `0 < K < h(R_m)`, `h(R) = K` has exactly two positive solutions
`R̲ < R₁ < R_m < R₂ < 1`. -/
theorem ls_ex911_two {h : ℝ → ℝ} {Rl Rm K : ℝ} (hRl : 0 < Rl) (hlm : Rl < Rm) (hm1 : Rm < 1)
    (hc : ContinuousOn h (Set.Icc Rl 1)) (hout : ∀ R, 0 < R → (R ≤ Rl ∨ 1 ≤ R) → h R ≤ 0)
    (hinc : StrictMonoOn h (Set.Icc Rl Rm)) (hdec : StrictAntiOn h (Set.Icc Rm 1))
    (hK : 0 < K) (hKm : K < h Rm) :
    ∃ R₁ R₂, Rl < R₁ ∧ R₁ < Rm ∧ Rm < R₂ ∧ R₂ < 1 ∧ h R₁ = K ∧ h R₂ = K ∧
      ∀ R, 0 < R → h R = K → R = R₁ ∨ R = R₂ := by
  have hl : h Rl ≤ 0 := hout Rl hRl (Or.inl le_rfl)
  have h1 : h 1 ≤ 0 := hout 1 one_pos (Or.inr le_rfl)
  obtain ⟨R₁, hR₁, e₁⟩ := intermediate_value_Icc hlm.le (hc.mono (Set.Icc_subset_Icc le_rfl
    hm1.le)) ⟨by linarith, hKm.le⟩
  obtain ⟨R₂, hR₂, e₂⟩ := intermediate_value_Icc' hm1.le (hc.mono (Set.Icc_subset_Icc hlm.le
    le_rfl)) ⟨by linarith, hKm.le⟩
  have a1 : Rl < R₁ := lt_of_le_of_ne hR₁.1 (by rintro rfl; linarith)
  have a2 : R₁ < Rm := lt_of_le_of_ne hR₁.2 (by rintro rfl; linarith)
  have a3 : Rm < R₂ := lt_of_le_of_ne hR₂.1 (by rintro rfl; linarith)
  have a4 : R₂ < 1 := lt_of_le_of_ne hR₂.2 (by rintro rfl; linarith)
  refine ⟨R₁, R₂, a1, a2, a3, a4, e₁, e₂, fun R hR hRK => ?_⟩
  have hin : Rl < R ∧ R < 1 := by
    by_contra hn
    rw [not_and_or, not_lt, not_lt] at hn
    have := hout R hR hn
    linarith
  rcases le_total R Rm with hle | hle
  · left
    exact hinc.injOn ⟨hin.1.le, hle⟩ ⟨a1.le, a2.le⟩ (hRK.trans e₁.symm)
  · right
    exact hdec.injOn ⟨hle, hin.2.le⟩ ⟨a3.le, a4.le⟩ (hRK.trans e₂.symm)

/-- **Exercise 9.11(a): two stationary equilibria with `B = 0`** (LS, p. 375). Under the Laffer
curve hypotheses and `0 < D < h(R_m)`, `h(R) = D` has exactly two positive solutions. -/
theorem exercise_9_11_a {h : ℝ → ℝ} {Rl Rm D : ℝ} (hRl : 0 < Rl) (hlm : Rl < Rm) (hm1 : Rm < 1)
    (hc : ContinuousOn h (Set.Icc Rl 1)) (hout : ∀ R, 0 < R → (R ≤ Rl ∨ 1 ≤ R) → h R ≤ 0)
    (hinc : StrictMonoOn h (Set.Icc Rl Rm)) (hdec : StrictAntiOn h (Set.Icc Rm 1))
    (hD : 0 < D) (hDm : D < h Rm) :
    ∃ R₁ R₂, R₁ < R₂ ∧ h R₁ = D + 0 * (R₂ - 1) ∧ h R₂ = D + 0 * (R₂ - 1) ∧
      ∀ R, 0 < R → h R = D → R = R₁ ∨ R = R₂ := by
  obtain ⟨R₁, R₂, -, a2, a3, -, e₁, e₂, huniq⟩ := ls_ex911_two hRl hlm hm1 hc hout hinc hdec hD hDm
  exact ⟨R₁, R₂, a2.trans a3, by rw [e₁]; ring, by rw [e₂]; ring, huniq⟩

/-- **Exercise 9.11(b): stationary equilibria with bonds** (LS, p. 376). For `R₂ > 1` and
`0 < B < (h(R_m) − D)/(R₂ − 1)`, `h(R) = D + B(R₂ − 1)` has two positive solutions: stationary
equilibria with `B(t) = B > 0`. -/
theorem exercise_9_11_b {h : ℝ → ℝ} {Rl Rm D B R₂ : ℝ} (hRl : 0 < Rl) (hlm : Rl < Rm)
    (hm1 : Rm < 1) (hc : ContinuousOn h (Set.Icc Rl 1))
    (hout : ∀ R, 0 < R → (R ≤ Rl ∨ 1 ≤ R) → h R ≤ 0) (hinc : StrictMonoOn h (Set.Icc Rl Rm))
    (hdec : StrictAntiOn h (Set.Icc Rm 1)) (hD : 0 < D) (hR₂ : 1 < R₂) (hB : 0 < B)
    (hBm : B < (h Rm - D) / (R₂ - 1)) :
    ∃ R₁ R₂', R₁ < R₂' ∧ h R₁ = D + B * (R₂ - 1) ∧ h R₂' = D + B * (R₂ - 1) := by
  have hK : D + B * (R₂ - 1) < h Rm := by
    rw [lt_div_iff₀ (by linarith)] at hBm; linarith
  obtain ⟨R₁, R₂', -, a2, a3, -, e₁, e₂, -⟩ :=
    ls_ex911_two hRl hlm hm1 hc hout hinc hdec (by nlinarith) hK
  exact ⟨R₁, R₂', a2.trans a3, e₁, e₂⟩

/-- **Exercise 9.11(c): looser money today, lower inflation** (LS, p. 376). On the side
`R ∈ [R_m, 1]` of the Laffer curve (where `h` is strictly decreasing), if `R` and `R'` are
stationary with debt `B < B'` (`R₂ > 1`), then `R' < R` and the inflation rate
`p(t)/p(t+1) = 1/R` is strictly lower with less debt. -/
theorem exercise_9_11_c {h : ℝ → ℝ} {Rm D B B' R₂ R R' : ℝ} (hRm : 0 < Rm)
    (hdec : StrictAntiOn h (Set.Icc Rm 1)) (hR : R ∈ Set.Icc Rm 1) (hR' : R' ∈ Set.Icc Rm 1)
    (hR₂ : 1 < R₂) (hBB : B < B') (he : h R = D + B * (R₂ - 1)) (he' : h R' = D + B' * (R₂ - 1)) :
    R' < R ∧ 1 / R < 1 / R' := by
  have hlt : h R < h R' := by rw [he, he']; nlinarith
  have hRR : R' < R := by
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h1 | h1
    · have := hdec hR hR' h1; linarith
    · rw [h1] at hlt; exact lt_irrefl _ hlt
  exact ⟨hRR, one_div_lt_one_div_of_lt (hRm.trans_le hR'.1) hRR⟩

/-- **An instance of the Laffer-curve hypotheses** (LS, Exercise 9.11). `g(R) = R − ½` gives
`h(R) = (R − ½)(1 − R)`, with `R̲ = ½`, `R_m = ¾`, `h(R_m) = 1/16`: continuous, `> 0` on `(½, 1)`,
`≤ 0` elsewhere, strictly increasing on `[½, ¾]` and strictly decreasing on `[¾, 1]`. -/
theorem ls_ex911_instance :
    ContinuousOn (fun R : ℝ => (R - 1 / 2) * (1 - R)) (Set.Icc (1 / 2) 1) ∧
      (∀ R : ℝ, 0 < R → (R ≤ 1 / 2 ∨ 1 ≤ R) → (R - 1 / 2) * (1 - R) ≤ 0) ∧
      (∀ R : ℝ, 1 / 2 < R → R < 1 → 0 < (R - 1 / 2) * (1 - R)) ∧
      StrictMonoOn (fun R : ℝ => (R - 1 / 2) * (1 - R)) (Set.Icc (1 / 2) (3 / 4)) ∧
      StrictAntiOn (fun R : ℝ => (R - 1 / 2) * (1 - R)) (Set.Icc (3 / 4) 1) ∧
      ((3 : ℝ) / 4 - 1 / 2) * (1 - 3 / 4) = 1 / 16 := by
  refine ⟨by fun_prop, fun R _ hR => ?_, fun R h1 h2 => mul_pos (by linarith) (by linarith),
    fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, by norm_num⟩
  · rcases hR with hR | hR
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · simp only [Set.mem_Icc] at ha hb
    nlinarith
  · simp only [Set.mem_Icc] at ha hb
    nlinarith

/-- LS, Exercise 9.12(a), p. 377: an equilibrium with valued currency in the Grandmont–Hall
economy: `H(1) = H(0)`; for `t ≥ 1`, `0 < p(t) < ∞`, `1 + r(t) > 0` equals the real return on
currency `(1 + r(t))p(t)/p̄`; the budget
`H(t+1) − H(t) = [(1 + r(t))p(t+1)/p̄ − 1]H(t)`; and `f(1 + r(t)) = H(t)/p(t)`. -/
def lsEx912Equilibrium (f : ℝ → ℝ) (H₀ pbar : ℝ) (R p H : ℕ → ℝ) : Prop :=
  H 1 = H₀ ∧ ∀ t ≥ 1, 0 < p t ∧ 0 < R t ∧ R t = R t * p t / pbar ∧
    H (t + 1) - H t = (R t * p (t + 1) / pbar - 1) * H t ∧ f (R t) = H t / p t

/-- **Exercise 9.12(b): the unique monetary equilibrium** (LS, p. 377). For `f` strictly increasing
on `(0, ∞)`, `f(1) > 0`, `H(0) > 0` and `p̄ = H(0)/f(1)`: `(R, p, H)` is an equilibrium iff
`1 + r(t) = 1`, `p(t) = p̄` and `H(t) = H(0)` for all `t ≥ 1`. -/
theorem exercise_9_12 {f : ℝ → ℝ} {H₀ : ℝ} {R p H : ℕ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    (hf1 : 0 < f 1) (hH : 0 < H₀) :
    lsEx912Equilibrium f H₀ (H₀ / f 1) R p H ↔ ∀ t ≥ 1, R t = 1 ∧ p t = H₀ / f 1 ∧ H t = H₀ := by
  have hpbar : 0 < H₀ / f 1 := div_pos hH hf1
  constructor
  · rintro ⟨hH1, h⟩
    have hp : ∀ t ≥ 1, p t = H₀ / f 1 := by
      intro t ht
      obtain ⟨-, hR, hRp, -, -⟩ := h t ht
      have h2 : R t * 1 = R t * (p t / (H₀ / f 1)) := by rw [mul_one, mul_div_assoc']; exact hRp
      have h3 := mul_left_cancel₀ hR.ne' h2
      rw [eq_comm, div_eq_one_iff_eq hpbar.ne'] at h3
      exact h3
    have key : ∀ k, R (k + 1) = 1 ∧ H (k + 1) = H₀ := by
      intro k
      induction k with
      | zero =>
        obtain ⟨-, hR, -, -, hfR⟩ := h 1 le_rfl
        rw [hH1, hp 1 le_rfl, div_div_eq_mul_div, mul_div_cancel_left₀ _ hH.ne'] at hfR
        exact ⟨hf.injOn hR (Set.mem_Ioi.2 one_pos) hfR, hH1⟩
      | succ k ih =>
        obtain ⟨-, -, -, hbud, -⟩ := h (k + 1) (by omega)
        rw [ih.1, hp (k + 1 + 1) (by omega), one_mul, div_self hpbar.ne', sub_self, zero_mul,
          sub_eq_zero] at hbud
        have hHk : H (k + 1 + 1) = H₀ := hbud.trans ih.2
        obtain ⟨-, hR, -, -, hfR⟩ := h (k + 1 + 1) (by omega)
        rw [hHk, hp (k + 1 + 1) (by omega), div_div_eq_mul_div,
          mul_div_cancel_left₀ _ hH.ne'] at hfR
        exact ⟨hf.injOn hR (Set.mem_Ioi.2 one_pos) hfR, hHk⟩
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact ⟨(key k).1, hp _ ht, (key k).2⟩
  · intro h
    refine ⟨(h 1 le_rfl).2.2, fun t ht => ?_⟩
    obtain ⟨hR, hp, hHt⟩ := h t ht
    obtain ⟨-, hp1, hHt1⟩ := h (t + 1) (by omega)
    refine ⟨by rw [hp]; exact hpbar, by rw [hR]; exact one_pos, ?_, ?_, ?_⟩
    · rw [hR, hp, one_mul, div_self hpbar.ne']
    · rw [hR, hp1, hHt, hHt1, one_mul, div_self hpbar.ne']; ring
    · rw [hR, hHt, hp]; field_simp

/-- **An instance for Exercise 9.12** (LS, p. 376): the log saving function
`f(R) = ½(w₁ − w₂/R)` with `0 < w₂ < w₁` is strictly increasing on `(0, ∞)` with `f(1) > 0`. -/
theorem ls_ex912_instance {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    StrictMonoOn (fun R : ℝ => (w₁ - w₂ / R) / 2) (Set.Ioi 0) ∧ 0 < (w₁ - w₂ / 1) / 2 := by
  refine ⟨fun a ha b hb hab => ?_, by rw [div_one]; linarith⟩
  simp only [Set.mem_Ioi] at ha hb
  have : w₂ / b < w₂ / a := div_lt_div_of_pos_left hw₂ ha hab
  simp only
  linarith

/-- The log saving `w₁/2 − w₂/(2R)` is positive iff `R > w₂/w₁`. -/
theorem ls_ex913_saving_pos {w₁ w₂ R : ℝ} (hw₁ : 0 < w₁) (hR : 0 < R) :
    0 < w₁ / 2 - w₂ / (2 * R) ↔ w₂ / w₁ < R := by
  rw [div_lt_iff₀ hw₁, sub_pos, div_lt_div_iff₀ (by positivity) two_pos]
  constructor <;> intro h <;> nlinarith

/-- **Exercise 9.13(a)–(b): a stationary equilibrium for small `g`** (LS, p. 377). Stationary
equilibria with valued currency solve `f(R)(1 − R) = g`, `f(R) = w₁/2 − w₂/(2R) > 0` (§9.5,
`eq_9_5_5`, with `τ = 0`, `d = g`). For `0 < w₂ < w₁` and `0 < g < (√w₁ − √w₂)²/2` such an
`R ∈ (w₂/w₁, 1)` exists. -/
theorem exercise_9_13_b {w₁ w₂ g : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) (hg : 0 < g)
    (hgp : g < (√w₁ - √w₂) ^ 2 / 2) :
    ∃ R, w₂ / w₁ < R ∧ R < 1 ∧ (w₁ / 2 - w₂ / (2 * R)) * (1 - R) = g ∧
      0 < w₁ / 2 - w₂ / (2 * R) := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  obtain ⟨Rl, Rh, h0, hlt, -, -, hroot, hbl, hh1⟩ := ls_laffer_two hw hw₂ hg hgp
  exact ⟨Rl, hbl, hlt.trans hh1, (hroot Rl h0).2 (Or.inl rfl),
    (ls_ex913_saving_pos hw₁ h0).2 hbl⟩

/-- **Exercise 9.13(c): a second stationary equilibrium** (LS, pp. 377–378). Below the peak,
`0 < g < (√w₁ − √w₂)²/2`, every stationary equilibrium return `R₁` has a partner `R₂ ≠ R₁`
with valued currency. -/
theorem exercise_9_13_c {w₁ w₂ g R₁ : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) (hg : 0 < g)
    (hgp : g < (√w₁ - √w₂) ^ 2 / 2) (hR₁ : 0 < R₁)
    (h₁ : (w₁ / 2 - w₂ / (2 * R₁)) * (1 - R₁) = g) :
    ∃ R₂, 0 < R₂ ∧ R₂ ≠ R₁ ∧ (w₁ / 2 - w₂ / (2 * R₂)) * (1 - R₂) = g ∧
      0 < w₁ / 2 - w₂ / (2 * R₂) := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  obtain ⟨Rl, Rh, h0, hlt, -, -, hroot, hbl, -⟩ := ls_laffer_two hw hw₂ hg hgp
  have hRh := h0.trans hlt
  have pos : ∀ R, 0 < R → w₂ / w₁ < R → 0 < w₁ / 2 - w₂ / (2 * R) :=
    fun R hR h => (ls_ex913_saving_pos hw₁ hR).2 h
  rcases (hroot R₁ hR₁).1 h₁ with h | h
  · exact ⟨Rh, hRh, by rw [h]; exact hlt.ne', (hroot Rh hRh).2 (Or.inr rfl),
      pos Rh hRh (hbl.trans hlt)⟩
  · exact ⟨Rl, h0, by rw [h]; exact hlt.ne, (hroot Rl h0).2 (Or.inl rfl), pos Rl h0 hbl⟩

/-- **Counterexample to Exercise 9.13(c)** (LS, p. 378; correction). At the peak
`g = (√w₁ − √w₂)²/2` there is a stationary equilibrium, `R₁ = √w₂/√w₁`, and no other. -/
theorem exercise_9_13_c_counterexample {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    ∃ R₁, 0 < R₁ ∧ (w₁ / 2 - w₂ / (2 * R₁)) * (1 - R₁) = (√w₁ - √w₂) ^ 2 / 2 ∧
      0 < w₁ / 2 - w₂ / (2 * R₁) ∧
      ∀ R₂, 0 < R₂ → (w₁ / 2 - w₂ / (2 * R₂)) * (1 - R₂) = (√w₁ - √w₂) ^ 2 / 2 → R₂ = R₁ := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hs1 : 0 < √w₁ := Real.sqrt_pos.2 hw₁
  have hs2 : 0 < √w₂ := Real.sqrt_pos.2 hw₂
  have hR : 0 < √w₂ / √w₁ := div_pos hs2 hs1
  refine ⟨√w₂ / √w₁, hR, (ls_laffer_peak_unique hw₁ hw₂.le hR).2 rfl, ?_,
    fun R₂ hR₂ h => (ls_laffer_peak_unique hw₁ hw₂.le hR₂).1 h⟩
  rw [ls_ex913_saving_pos hw₁ hR, div_lt_div_iff₀ hw₁ hs1]
  have h1 : √w₁ * √w₁ = w₁ := Real.mul_self_sqrt hw₁.le
  have h2 : √w₂ * √w₂ = w₂ := Real.mul_self_sqrt hw₂.le
  have hlt : √w₂ < √w₁ := Real.sqrt_lt_sqrt hw₂.le hw
  nlinarith [mul_pos hs1 hs2]

/-- **Exercise 9.13(d): ranking the stationary equilibria** (LS, p. 378). The young of every
generation consume `(½(w₁ + w₂/R), R·½(w₁ + w₂/R))`; for two stationary returns
`w₂/w₁ < R₁ < R₂` the high-return equilibrium gives strictly higher utility. -/
theorem exercise_9_13_d {w₁ w₂ R₁ R₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (h₁ : w₂ / w₁ < R₁)
    (h₁₂ : R₁ < R₂) :
    Real.log ((w₁ + w₂ / R₁) / 2) + Real.log (R₁ * ((w₁ + w₂ / R₁) / 2)) <
      Real.log ((w₁ + w₂ / R₂) / 2) + Real.log (R₂ * ((w₁ + w₂ / R₂) / 2)) :=
  ls_ex_log_value_mono hw₁ hw₂ h₁.le h₁₂

/-- **Exercise 9.13(e): forced saving** (LS, p. 378). Let `R > 0` and `s = w₁/2 − w₂/(2R) > 0` be a
stationary monetary equilibrium, `g = s(1 − R)`. Bonds paying `1 + r₂ = R` with minimum `F = s` and
`B = s`: saving `s` is optimal among all `b ≥ 0` (so in particular among `{0} ∪ [F, ∞)`), the
budget `g = B − B(1 + r₂)` holds, and the date-1 redemption `B − g = sR > 0` is feasible. -/
theorem exercise_9_13_e {w₁ w₂ R s g : ℝ} (hw₂ : 0 < w₂) (hR : 0 < R) (hs : 0 < s)
    (hsf : s = w₁ / 2 - w₂ / (2 * R)) (hg : g = s * (1 - R)) :
    lsMoneyOpt Real.log 1 R w₁ w₂ s ∧ g = s - s * R ∧ 0 < s - g := by
  refine ⟨(eq_9_5_3_log hw₂ hR hs).2 hsf, by rw [hg]; ring, by rw [hg]; nlinarith⟩

/-- **Exercise 9.13(f): the optimal forced-saving scheme** (LS, p. 378). With `R₂B = B − g`, the
young's utility `ln(w₁ − B) + ln(w₂ + B − g)` is maximised exactly at
`B* = (w₁ − w₂ + g)/2`, where `c₁ = c₂ = (w₁ + w₂ − g)/2`. For `0 < g < w₁ − w₂` the return
`R₂ = (w₁ − w₂ − g)/(w₁ − w₂ + g)` lies in `(0, 1)`, `R₂B* = B* − g`, and the young's own
saving at `R₂` falls short of `B*`: the minimum `F = B*` binds. -/
theorem exercise_9_13_f {w₁ w₂ g : ℝ} (hw₂ : 0 < w₂) (hg : 0 < g) (hgw : g < w₁ - w₂) :
    (∀ B, 0 < w₁ - B → 0 < w₂ + B - g →
      Real.log (w₁ - B) + Real.log (w₂ + B - g) ≤
        Real.log (w₁ - (w₁ - w₂ + g) / 2) + Real.log (w₂ + (w₁ - w₂ + g) / 2 - g)) ∧
      (∀ B, 0 < w₁ - B → 0 < w₂ + B - g →
        Real.log (w₁ - B) + Real.log (w₂ + B - g) =
          Real.log (w₁ - (w₁ - w₂ + g) / 2) + Real.log (w₂ + (w₁ - w₂ + g) / 2 - g) →
        B = (w₁ - w₂ + g) / 2) ∧
      w₁ - (w₁ - w₂ + g) / 2 = (w₁ + w₂ - g) / 2 ∧ w₂ + (w₁ - w₂ + g) / 2 - g = (w₁ + w₂ - g) / 2 ∧
      0 < (w₁ - w₂ - g) / (w₁ - w₂ + g) ∧ (w₁ - w₂ - g) / (w₁ - w₂ + g) < 1 ∧
      (w₁ - w₂ - g) / (w₁ - w₂ + g) * ((w₁ - w₂ + g) / 2) = (w₁ - w₂ + g) / 2 - g ∧
      w₁ / 2 - w₂ / (2 * ((w₁ - w₂ - g) / (w₁ - w₂ + g))) < (w₁ - w₂ + g) / 2 := by
  have hd : 0 < w₁ - w₂ + g := by linarith
  have hn : 0 < w₁ - w₂ - g := by linarith
  have e1 : w₁ - (w₁ - w₂ + g) / 2 = (w₁ + w₂ - g) / 2 := by ring
  have e2 : w₂ + (w₁ - w₂ + g) / 2 - g = (w₁ + w₂ - g) / 2 := by ring
  have hc : 0 < (w₁ + w₂ - g) / 2 := by linarith
  have amgm : ∀ B, (w₁ - B) * (w₂ + B - g) ≤ (w₁ + w₂ - g) / 2 * ((w₁ + w₂ - g) / 2) :=
    fun B => by nlinarith [sq_nonneg (w₁ - B - (w₂ + B - g))]
  have hU : ∀ B, 0 < w₁ - B → 0 < w₂ + B - g →
      Real.log (w₁ - B) + Real.log (w₂ + B - g) = Real.log ((w₁ - B) * (w₂ + B - g)) :=
    fun B h1 h2 => (Real.log_mul h1.ne' h2.ne').symm
  have hstar : Real.log (w₁ - (w₁ - w₂ + g) / 2) + Real.log (w₂ + (w₁ - w₂ + g) / 2 - g) =
      Real.log ((w₁ + w₂ - g) / 2 * ((w₁ + w₂ - g) / 2)) := by
    rw [e1, e2, Real.log_mul hc.ne' hc.ne']
  have hR2 : (w₁ - w₂ - g) / (w₁ - w₂ + g) < 1 := by rw [div_lt_one hd]; linarith
  have hR20 : 0 < (w₁ - w₂ - g) / (w₁ - w₂ + g) := div_pos hn hd
  refine ⟨fun B h1 h2 => ?_, fun B h1 h2 h => ?_, e1, e2, hR20, hR2, by field_simp; ring, ?_⟩
  · rw [hU B h1 h2, hstar]
    exact Real.log_le_log (mul_pos h1 h2) (amgm B)
  · rw [hU B h1 h2, hstar] at h
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos h1 h2)) (Set.mem_Ioi.2 (by positivity)) h
    nlinarith [sq_nonneg (w₁ - B - (w₂ + B - g))]
  · -- `w₂/R₂ > w₂`, so the saving is below `(w₁ − w₂)/2 < B*`
    have : w₂ < w₂ / ((w₁ - w₂ - g) / (w₁ - w₂ + g)) := by
      rw [lt_div_iff₀ hR20]; nlinarith
    have e : w₂ / (2 * ((w₁ - w₂ - g) / (w₁ - w₂ + g))) =
        w₂ / ((w₁ - w₂ - g) / (w₁ - w₂ + g)) / 2 := by
      rw [div_div, mul_comm ((w₁ - w₂ - g) / (w₁ - w₂ + g)) 2]
    rw [e]
    linarith

/-- **Exercise 9.13(f): participation** (LS, p. 378). If `g ≤ (√w₁ − √w₂)²` (in particular below
the peak of the Laffer curve), the scheme of part (f) is at least as good as not saving:
`ln w₁ + ln w₂ ≤ 2 ln((w₁ + w₂ − g)/2)`. -/
theorem exercise_9_13_f_participation {w₁ w₂ g : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hg : g ≤ (√w₁ - √w₂) ^ 2) :
    Real.log w₁ + Real.log w₂ ≤
      Real.log ((w₁ + w₂ - g) / 2) + Real.log ((w₁ + w₂ - g) / 2) := by
  have h1 : √w₁ * √w₁ = w₁ := Real.mul_self_sqrt hw₁.le
  have h2 : √w₂ * √w₂ = w₂ := Real.mul_self_sqrt hw₂.le
  have hs1 : 0 < √w₁ := Real.sqrt_pos.2 hw₁
  have hs2 : 0 < √w₂ := Real.sqrt_pos.2 hw₂
  have hge : √w₁ * √w₂ ≤ (w₁ + w₂ - g) / 2 := by nlinarith
  have hc : 0 < (w₁ + w₂ - g) / 2 := lt_of_lt_of_le (mul_pos hs1 hs2) hge
  rw [← Real.log_mul hw₁.ne' hw₂.ne', ← Real.log_mul hc.ne' hc.ne']
  apply Real.log_le_log (mul_pos hw₁ hw₂)
  have : (√w₁ * √w₂) * (√w₁ * √w₂) = w₁ * w₂ := by rw [mul_mul_mul_comm, h1, h2]
  nlinarith [mul_pos hs1 hs2]

/-- **Exercise 9.13(g): optimality among stationary allocations** (LS, p. 378). Every stationary
allocation leaving `g` per young to the government, `c₁ + c₂ = w₁ + w₂ − g`, gives at most the
utility of `c₁ = c₂ = (w₁ + w₂ − g)/2`. (Optimality among nonstationary allocations is the
informal part of the exercise and is not formalised.) -/
theorem exercise_9_13_g {w₁ w₂ g c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hfeas : c₁ + c₂ = w₁ + w₂ - g) :
    Real.log c₁ + Real.log c₂ ≤
      Real.log ((w₁ + w₂ - g) / 2) + Real.log ((w₁ + w₂ - g) / 2) := by
  have hc : 0 < (w₁ + w₂ - g) / 2 := by linarith
  rw [← Real.log_mul hc₁.ne' hc₂.ne', ← Real.log_mul hc.ne' hc.ne']
  apply Real.log_le_log (mul_pos hc₁ hc₂)
  rw [← hfeas]
  nlinarith [sq_nonneg (c₁ - c₂)]

end LS.OverlappingGenerations
