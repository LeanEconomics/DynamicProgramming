/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingTheory.LucasTree
import LSAssetPricingTheory.TermStructure
import Mathlib.Algebra.BigOperators.Field

/-!
# State-contingent prices: insurance, lotteries and the Modigliani–Miller theorem

Ljungqvist and Sargent, §13.9, pp. 519–524, in the finite-state version of the Lucas economy
(`sₜ = yₜ = σ(state)`, stochastic matrix `P`, `mu = u'(σ) > 0`); the text's densities become
transition probabilities and its integrals sums.

* (13.9.1)–(13.9.2): `sc_Q j s s' = βʲu'(s')/u'(s) Pʲ(s, s')` (`eq_13_9_2`: Chapman–Kolmogorov,
  `sc_Q_succ`: `Q_{j+1} = Q_j Q₁`).
* §13.9.1 (`eq_13_9_3` … `eq_13_9_5`): the crop-insurance price `q_α(s)`, its factorisation as
  `β/u'(s) · prob{s' ≤ α} · E[u'(s')|s' ≤ α]`, the risk-neutral case, and the premium
  `q_α(s) > β prob{s' ≤ α}` for a strictly concave `u` when `s > α`
  (`sc_insurance_premium`; the weak inequality for `s ≥ α`, `sc_insurance_premium_le`).
* §13.9.2 (`eq_13_9_7`): with a prize independent of `s'`, `q_L(s) = R₁(s)⁻¹E{ω|s}`.
* §13.9.3 (`eq_13_9_10`, `sc_modigliani_miller`): the value of bonds plus equity,
  `p^B B + p^N N = Σ_{j≥1}Σ yQⱼ`, equals the tree price (13.6.2), for every `B`, `r`, `N`.
* Log utility and i.i.d. dividends (`eq_13_9_12`, `eq_13_9_13`, `eq_13_9_14`, `eq_13_9_15`,
  `eq_13_9_16`, `sc_equity_return_mono`): the closed-form prices, equal expected capital gains,
  and bond < tree < equity expected returns by Jensen's inequality; the expected equity return
  rises with leverage `rB`.
-/

namespace LS.AssetPricingTheory

open Matrix Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, (13.9.1), p. 519: the `j`-step state-contingent price
`Qⱼ(s'|s) = βʲ u'(s')/u'(s) fʲ(s', s)`. -/
noncomputable def sc_Q (P : Matrix S S ℝ) (mu : S → ℝ) (β : ℝ) (j : ℕ) (s s' : S) : ℝ :=
  β ^ j * (mu s' / mu s) * (P ^ j) s s'

/-- LS, (13.9.2), p. 519: the `j`-step transition probabilities obey
`f^{j+1}(s'', s) = Σ_{s'} f(s'', s') fʲ(s', s)`. -/
theorem eq_13_9_2 (P : Matrix S S ℝ) (j : ℕ) (s s'' : S) :
    (P ^ (j + 1)) s s'' = ∑ s', (P ^ j) s s' * P s' s'' := by
  rw [pow_succ, mul_apply]

/-- LS, (13.9.1)–(13.9.2): `Q_{j+1}(s''|s) = Σ_{s'} Qⱼ(s'|s) Q₁(s''|s')`. -/
theorem sc_Q_succ (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (β : ℝ) (j : ℕ)
    (s s'' : S) :
    sc_Q P mu β (j + 1) s s'' = ∑ s', sc_Q P mu β j s s' * sc_Q P mu β 1 s' s'' := by
  simp only [sc_Q]
  rw [eq_13_9_2, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have := (hmu s').ne'
  have := (hmu s).ne'
  field_simp
  ring_nf

/-- The value `Σ_{s'} Qⱼ(s'|s)x(s')` of the claim to `x(s_{t+j})`, in matrix form
`((βP)ʲ(u'x))(s)/u'(s)`. -/
theorem sc_Q_sum (P : Matrix S S ℝ) (mu : S → ℝ) (β : ℝ) (j : ℕ)
    (x : S → ℝ) (s : S) :
    ∑ s', sc_Q P mu β j s s' * x s' = ((β • P) ^ j *ᵥ fun s' => mu s' * x s') s / mu s := by
  rw [smul_pow]
  simp only [sc_Q, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- `prob{s_{t+1} ≤ α | s_t = s}`. -/
noncomputable def sc_prob (P : Matrix S S ℝ) (σ : S → ℝ) (α : ℝ) (s : S) : ℝ :=
  ∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), P s s'

/-- LS, (13.9.3), p. 520: the price of crop insurance,
`q_α(s) = β Σ_{s' ≤ α} u'(s')/u'(s) f(s', s)`. -/
noncomputable def sc_qα (P : Matrix S S ℝ) (mu σ : S → ℝ) (β α : ℝ) (s : S) : ℝ :=
  β * ∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' / mu s * P s s'

omit [DecidableEq S] in
/-- LS, (13.9.4), p. 520: `q_α(s) = β/u'(s) · prob{s' ≤ α|s} · E{u'(s')|s' ≤ α, s}`. -/
theorem eq_13_9_4 (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (σ : S → ℝ) (β α : ℝ)
    (s : S) (hpr : sc_prob P σ α s ≠ 0) :
    sc_qα P mu σ β α s = β / mu s * sc_prob P σ α s *
      ((∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' * P s s') / sc_prob P σ α s) := by
  have := (hmu s).ne'
  calc sc_qα P mu σ β α s
      = β * (∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' * P s s') / mu s := by
        unfold sc_qα
        rw [mul_div_assoc, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun s' _ => by ring
    _ = _ := by field_simp

omit [DecidableEq S] in
/-- LS, p. 520: under risk neutrality (`u'` constant), `q_α(s) = β prob{s' ≤ α|s}`. -/
theorem eq_13_9_4_neutral (P : Matrix S S ℝ) {m : ℝ} (hm : 0 < m) (σ : S → ℝ) (β α : ℝ)
    (s : S) : sc_qα P (fun _ => m) σ β α s = β * sc_prob P σ α s := by
  simp [sc_qα, sc_prob, div_self hm.ne']

omit [DecidableEq S] in
/-- LS, p. 520: if `u'` is decreasing (`u'' ≤ 0`) and `s ≥ α`, then
`q_α(s) ≥ β prob{s' ≤ α|s}`. -/
theorem sc_insurance_premium_le {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') {σ : S → ℝ}
    {du : ℝ → ℝ} (hdu : AntitoneOn du (Set.Ioi 0)) (hσ : ∀ s, 0 < σ s) (hdu0 : ∀ s, 0 < du (σ s))
    {β α : ℝ} (hβ : 0 ≤ β) {s : S} (hs : α ≤ σ s) :
    β * sc_prob P σ α s ≤ sc_qα P (fun s => du (σ s)) σ β α s := by
  unfold sc_qα sc_prob
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' hs' => ?_) hβ
  have h1 : σ s' ≤ σ s := ((Finset.mem_filter.1 hs').2).trans hs
  have h2 : du (σ s) ≤ du (σ s') := hdu (hσ s') (hσ s) h1
  have h3 : 1 ≤ du (σ s') / du (σ s) := (one_le_div (hdu0 s)).2 h2
  nlinarith [hP s s']

omit [DecidableEq S] in
/-- LS, p. 520: if `u'` is strictly decreasing (`u'' < 0`), `s > α` and
`prob{s' ≤ α|s} > 0`, the price of insurance exceeds the actuarially fair price:
`q_α(s) > β prob{s' ≤ α|s}`. -/
theorem sc_insurance_premium {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') {σ : S → ℝ}
    {du : ℝ → ℝ} (hdu : StrictAntiOn du (Set.Ioi 0)) (hσ : ∀ s, 0 < σ s)
    (hdu0 : ∀ s, 0 < du (σ s)) {β α : ℝ} (hβ : 0 < β) {s : S} (hs : α < σ s)
    (hpr : 0 < sc_prob P σ α s) :
    β * sc_prob P σ α s < sc_qα P (fun s => du (σ s)) σ β α s := by
  unfold sc_qα
  refine mul_lt_mul_of_pos_left ?_ hβ
  unfold sc_prob at hpr ⊢
  obtain ⟨s₀, hs₀, hpos⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ.filter
    (fun s' => σ s' ≤ α)) (f := fun _ => (0 : ℝ)) (g := fun s' => P s s') (by simpa using hpr)
  have hterm : ∀ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α),
      P s s' ≤ du (σ s') / du (σ s) * P s s' := fun s' hs' => by
    have h1 : σ s' < σ s := lt_of_le_of_lt (Finset.mem_filter.1 hs').2 hs
    have h2 : du (σ s) < du (σ s') := hdu (hσ s') (hσ s) h1
    have h3 : 1 ≤ du (σ s') / du (σ s) := (one_le_div (hdu0 s)).2 h2.le
    nlinarith [hP s s']
  refine Finset.sum_lt_sum hterm ⟨s₀, hs₀, ?_⟩
  have h1 : σ s₀ < σ s := lt_of_le_of_lt (Finset.mem_filter.1 hs₀).2 hs
  have h2 : du (σ s) < du (σ s₀) := hdu (hσ s₀) (hσ s) h1
  have h3 : 1 < du (σ s₀) / du (σ s) := (one_lt_div (hdu0 s)).2 h2
  nlinarith

omit [DecidableEq S] in
/-- LS, (13.9.5), p. 520: with `Rₜ(α) = 1/q_α(sₜ)` on `{s' ≤ α}` and `0` otherwise,
`1 = β/u'(sₜ) E[u'(sₜ₊₁)Rₜ(α) | sₜ]`. -/
theorem eq_13_9_5 (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (σ : S → ℝ) (β α : ℝ)
    (s : S) (hq : sc_qα P mu σ β α s ≠ 0) :
    β / mu s * ∑ s', P s s' * (mu s' * if σ s' ≤ α then 1 / sc_qα P mu σ β α s else 0) = 1 := by
  have e : ∑ s', P s s' * (mu s' * if σ s' ≤ α then 1 / sc_qα P mu σ β α s else 0) =
      (∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' * P s s') /
        sc_qα P mu σ β α s := by
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun s' _ => ?_
    split_ifs <;> ring
  rw [e]
  have hm := (hmu s).ne'
  have : sc_qα P mu σ β α s = β / mu s *
      ∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' * P s s' := by
    unfold sc_qα
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [this] at hq ⊢
  have hX : β * ∑ s' ∈ Finset.univ.filter (fun s' => σ s' ≤ α), mu s' * P s s' ≠ 0 := by
    intro h0
    apply hq
    rw [div_mul_eq_mul_div, h0, zero_div]
  have hβ := left_ne_zero_of_mul hX
  have hX' := right_ne_zero_of_mul hX
  field_simp

omit [DecidableEq S] in
/-- LS, (13.9.6)–(13.9.7), p. 521: with prizes `ω(w)` drawn with probability `h(w|s', s)`, the
lottery price is `q_L(s) = βΣ_{s'}Σ_w u'(s')/u'(s) ω h f`; when `h` does not depend on `s'`
it factors as `q_L(s) = R₁(s)⁻¹ E{ω|s}`. -/
theorem eq_13_9_7 {W : Type*} [Fintype W] (P : Matrix S S ℝ) (mu : S → ℝ) (β : ℝ)
    (ω : W → ℝ) (h0 : W → S → ℝ) (s : S) :
    β * ∑ s', ∑ w, mu s' / mu s * ω w * h0 w s * P s s' =
      (β * ∑ s', P s s' * (mu s' / mu s)) * ∑ w, ω w * h0 w s := by
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The claim to `x(s_{t+j+1})` is summable over `j` (its value is at most `β^{j+1}C`). -/
theorem sc_summable {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : S → ℝ)
    (s : S) : Summable fun j => ∑ s', sc_Q P mu β (j + 1) s s' * x s' := by
  simp only [sc_Q_sum P mu]
  refine Summable.of_norm_bounded (g := fun j => β ^ (j + 1) * (∑ s', |mu s' * x s'|) / mu s)
    ?_ fun j => ?_
  · simp only [pow_succ, mul_assoc]
    exact ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _).div_const _
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hmu s)]
    exact div_le_div_of_nonneg_right (apb_abs_pow_mulVec_le hP hsum hβ0
      (lt_abs_le_sum fun s' => mu s' * x s') (j + 1) s) (hmu s).le

/-- LS, (13.9.10) with (13.6.2), p. 522: the tree price is the value of its dividends at the
state-contingent prices, `p(s) = Σ_{j≥1}Σ_{s'} y(s')Qⱼ(s'|s)`. -/
theorem eq_13_9_10 {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {σ p : S → ℝ}
    (hp : lt_IsPrice P mu σ β p) (s : S) :
    HasSum (fun j => ∑ s', sc_Q P mu β (j + 1) s s' * σ s') (p s) := by
  have hv := (eq_13_7_2 P mu σ β p).1 hp
  have h := eq_13_6_2 hP hsum hβ0 hβ1 hv s
  have e : ∀ j, ∑ s', sc_Q P mu β (j + 1) s s' * σ s' =
      ((β • P) ^ j *ᵥ lt_alpha P mu σ β) s / mu s := fun j => by
    rw [sc_Q_sum P mu, lt_alpha, mulVec_mulVec, ← pow_succ]
    congr 2
    funext s'
    ring
  simp only [e]
  have := h.div_const (mu s)
  rwa [mul_div_cancel_left₀ _ (hmu s).ne'] at this

/-- LS, (13.9.8)–(13.9.10), p. 522 (Modigliani–Miller): a firm owning the tree issues `B`
bonds paying `r` each period and `N` shares entitled to `(y − rB)/N`; with the bond and share
prices `p^B = Σ_{j≥1}Σ rQⱼ` and `p^N = Σ_{j≥1}Σ (y − rB)/N Qⱼ`, the value of the firm
`p^B B + p^N N` equals the tree price `p(s)`, whatever `B`, `r` and `N ≠ 0`. -/
theorem sc_modigliani_miller {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {σ p : S → ℝ} (hp : lt_IsPrice P mu σ β p) (r B N : ℝ) (hN : N ≠ 0) (s : S) :
    (∑' j, ∑ s', sc_Q P mu β (j + 1) s s' * r) * B +
      (∑' j, ∑ s', sc_Q P mu β (j + 1) s s' * ((σ s' - r * B) / N)) * N = p s := by
  have hb := (sc_summable hP hsum hmu hβ0 hβ1 (fun _ => r) s).hasSum
  have hn := (sc_summable hP hsum hmu hβ0 hβ1 (fun s' => (σ s' - r * B) / N) s).hasSum
  have htot := (hb.mul_right B).add (hn.mul_right N)
  refine htot.unique ?_
  convert eq_13_9_10 hP hsum hmu hβ0 hβ1 hp s using 1
  funext j
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  field_simp
  ring

/-! ### Log utility and i.i.d. dividends (13.9.11)–(13.9.16) -/

/-- The i.i.d. transition matrix `P(s, s') = q(s')`. -/
def sc_iid (q : S → ℝ) : Matrix S S ℝ := Matrix.of fun _ s' => q s'

/-- Under log utility and i.i.d. dividends, `Σ_{s'} Q_{j+1}(s'|s) x(s') = β^{j+1}y(s)E[x/y]`. -/
theorem sc_logiid_Q {q : S → ℝ} (hq : ∑ s, q s = 1) {σ : S → ℝ} (hσ : ∀ s, 0 < σ s) (β : ℝ)
    (x : S → ℝ) (j : ℕ) (s : S) :
    ∑ s', sc_Q (sc_iid q) (fun s => 1 / σ s) β (j + 1) s s' * x s' =
      β ^ (j + 1) * σ s * apb_E q (fun s' => x s' / σ s') := by
  rw [sc_Q_sum, smul_pow, smul_mulVec, Pi.smul_apply]
  unfold sc_iid
  rw [ts_iid_pow hq _ (Nat.succ_ne_zero j), smul_eq_mul]
  unfold apb_E
  have := (hσ s).ne'
  field_simp

/-- LS, (13.9.12), p. 522: under log utility and i.i.d. dividends the bond price is
`p^B = β/(1 − β) rE(y⁻¹)yₜ`. -/
theorem eq_13_9_12 {q : S → ℝ} (hq : ∑ s, q s = 1) {σ : S → ℝ} (hσ : ∀ s, 0 < σ s) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (r : ℝ) (s : S) :
    HasSum (fun j => ∑ s', sc_Q (sc_iid q) (fun s => 1 / σ s) β (j + 1) s s' * r)
      (β / (1 - β) * r * apb_E q (fun s' => 1 / σ s') * σ s) := by
  simp only [sc_logiid_Q hq hσ β]
  have h := eq_13_7_1_series hβ0 hβ1 (r * apb_E q (fun s' => 1 / σ s') * σ s)
  have e1 : apb_E q (fun s' => r / σ s') = r * apb_E q (fun s' => 1 / σ s') := by
    unfold apb_E
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  have e2 : β / (1 - β) * r * apb_E q (fun s' => 1 / σ s') * σ s =
      β * (r * apb_E q (fun s' => 1 / σ s') * σ s) / (1 - β) := by ring
  rw [e2]
  convert h using 1
  funext j
  rw [e1]
  ring

/-- LS, (13.9.13), p. 523: the share price is `p^N = β/(1 − β)[1 − rBE(y⁻¹)]yₜ/N`. -/
theorem eq_13_9_13 {q : S → ℝ} (hq : ∑ s, q s = 1) {σ : S → ℝ} (hσ : ∀ s, 0 < σ s) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (r B N : ℝ) (s : S) :
    HasSum (fun j => ∑ s', sc_Q (sc_iid q) (fun s => 1 / σ s) β (j + 1) s s' *
      ((σ s' - r * B) / N))
      (β / (1 - β) * (1 - r * B * apb_E q (fun s' => 1 / σ s')) * σ s / N) := by
  simp only [sc_logiid_Q hq hσ β]
  have h := eq_13_7_1_series hβ0 hβ1 ((1 - r * B * apb_E q (fun s' => 1 / σ s')) * σ s / N)
  have e1 : apb_E q (fun s' => (σ s' - r * B) / N / σ s') =
      (1 - r * B * apb_E q (fun s' => 1 / σ s')) / N := by
    unfold apb_E
    have : ∀ s', q s' * ((σ s' - r * B) / N / σ s') = (q s' - r * B * (q s' * (1 / σ s'))) / N :=
      fun s' => by
        have := (hσ s').ne'
        field_simp
    simp only [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hq]
  have e2 : β / (1 - β) * (1 - r * B * apb_E q (fun s' => 1 / σ s')) * σ s / N =
      β * ((1 - r * B * apb_E q (fun s' => 1 / σ s')) * σ s / N) / (1 - β) := by ring
  rw [e2]
  convert h using 1
  funext j
  rw [e1]
  ring

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 523: `1 − rBE(y⁻¹) > 0` because `rB` is below the lowest realisation of `y`. -/
theorem sc_one_sub_pos [Fintype S] {q : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) (hq : ∑ s, q s = 1)
    {σ : S → ℝ} (hσ : ∀ s, 0 < σ s) {rB : ℝ} (hrB : ∀ s, rB < σ s) :
    0 < 1 - rB * apb_E q (fun s' => 1 / σ s') := by
  have h : rB * apb_E q (fun s' => 1 / σ s') < 1 := by
    unfold apb_E
    rw [Finset.mul_sum]
    calc ∑ s', rB * (q s' * (1 / σ s')) ≤ ∑ s', q s' * (rB / σ s') :=
          Finset.sum_le_sum fun s' _ => le_of_eq (by ring)
      _ < ∑ s', q s' * 1 := by
          obtain ⟨s₀, hs₀⟩ : ∃ s₀, 0 < q s₀ := by
            by_contra hc
            push Not at hc
            have : ∑ s, q s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hc s) (hq0 s)
            rw [hq] at this
            exact one_ne_zero this
          refine Finset.sum_lt_sum (fun s' _ => mul_le_mul_of_nonneg_left
            ((div_lt_one (hσ s')).2 (hrB s')).le (hq0 s')) ⟨s₀, Finset.mem_univ _, ?_⟩
          exact mul_lt_mul_of_pos_left ((div_lt_one (hσ s₀)).2 (hrB s₀)) hs₀
      _ = 1 := by simp [hq]
  linarith

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 523: the share price `β/(1 − β)[1 − rBE(y⁻¹)]yₜ/N` falls with the number of bonds
`B` (for `r > 0`), the coupon `r` (for `B > 0`) and the number of shares `N`. -/
theorem sc_share_price_decreasing {β Einv y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hE : 0 < Einv)
    (hy : 0 < y) :
    (∀ r B B' N, 0 < r → 0 < N → B < B' →
      β / (1 - β) * (1 - r * B' * Einv) * y / N < β / (1 - β) * (1 - r * B * Einv) * y / N) ∧
    (∀ r r' B N, 0 < B → 0 < N → r < r' →
      β / (1 - β) * (1 - r' * B * Einv) * y / N < β / (1 - β) * (1 - r * B * Einv) * y / N) ∧
    (∀ r B N N', 0 < 1 - r * B * Einv → 0 < N → N < N' →
      β / (1 - β) * (1 - r * B * Einv) * y / N' < β / (1 - β) * (1 - r * B * Einv) * y / N) := by
  have hk : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  refine ⟨fun r B B' N hr hN hB => ?_, fun r r' B N hB hN hr => ?_, fun r B N N' h1 hN hN' => ?_⟩
  · refine div_lt_div_of_pos_right ?_ hN
    refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ hk) hy
    nlinarith [mul_pos hr hE]
  · refine div_lt_div_of_pos_right ?_ hN
    refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ hk) hy
    nlinarith [mul_pos hB hE]
  · exact div_lt_div_of_pos_left (mul_pos (mul_pos hk h1) hy) hN hN'

omit [DecidableEq S] in
/-- LS, (13.9.14), p. 523: with prices proportional to the dividend (`p^B`, `p^N`, `p`
are all `k · y` with `k ≠ 0`), the expected capital gain `Eₜ[k yₜ₊₁]/(k yₜ) = Eₜ[yₜ₊₁]/yₜ` is the
same for bonds, shares and the tree. -/
theorem eq_13_9_14 (q σ : S → ℝ) {k : ℝ} (hk : k ≠ 0) (s : S) :
    apb_E q (fun s' => k * σ s') / (k * σ s) = apb_E q σ / σ s := by
  unfold apb_E
  have : ∑ s', q s' * (k * σ s') = k * ∑ s', q s' * σ s' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [this, mul_div_mul_left _ _ hk]

omit [Fintype S] [DecidableEq S] in
/-- LS, (13.9.15), p. 523: with `p = βy/(1 − β)` and `p^B = β/(1 − β) rE(y⁻¹)y`, the bond's
expected yield is `r/p^B = [1 − E(y)E(y⁻¹)]/(E(y⁻¹)p) + E(y)/p`, below the tree's `E(y)/p`
when `E(y)E(y⁻¹) > 1` (Jensen's inequality, `apb_jensen_inv`). -/
theorem eq_13_9_15 {β r Ey Einv y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : r ≠ 0)
    (hEinv : 0 < Einv) (hy : 0 < y) (hJ : 1 < Ey * Einv) :
    r / (β / (1 - β) * r * Einv * y) =
        (1 - Ey * Einv) / (Einv * (β * y / (1 - β))) + Ey / (β * y / (1 - β)) ∧
      r / (β / (1 - β) * r * Einv * y) < Ey / (β * y / (1 - β)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hp : 0 < β * y / (1 - β) := div_pos (mul_pos hβ0 hy) (by linarith)
  have e : r / (β / (1 - β) * r * Einv * y) =
      (1 - Ey * Einv) / (Einv * (β * y / (1 - β))) + Ey / (β * y / (1 - β)) := by
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have : (1 - Ey * Einv) / (Einv * (β * y / (1 - β))) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos hEinv hp)
  linarith

omit [Fintype S] [DecidableEq S] in
/-- LS, (13.9.16), p. 523: with `p^N = β/(1 − β)(1 − rBE(y⁻¹))y/N`, the equity's expected yield
`[(E(y) − rB)/N]/p^N` equals `E(y)/p + rB[E(y⁻¹)E(y) − 1]/([1 − rBE(y⁻¹)]p)`, above the
tree's `E(y)/p` when `rB > 0` and `E(y)E(y⁻¹) > 1`. -/
theorem eq_13_9_16 {β rB N Ey Einv y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hN : N ≠ 0)
    (hy : 0 < y) (h1 : 0 < 1 - rB * Einv) (hrB : 0 < rB) (hJ : 1 < Ey * Einv) :
    (Ey - rB) / N / (β / (1 - β) * (1 - rB * Einv) * y / N) =
        Ey / (β * y / (1 - β)) + rB * (Einv * Ey - 1) / ((1 - rB * Einv) * (β * y / (1 - β))) ∧
      Ey / (β * y / (1 - β)) < (Ey - rB) / N / (β / (1 - β) * (1 - rB * Einv) * y / N) := by
  have hb : (1 - β) ≠ 0 := by linarith
  have hp : 0 < β * y / (1 - β) := div_pos (mul_pos hβ0 hy) (by linarith)
  have h1' := h1.ne'
  have e : (Ey - rB) / N / (β / (1 - β) * (1 - rB * Einv) * y / N) =
      Ey / (β * y / (1 - β)) + rB * (Einv * Ey - 1) / ((1 - rB * Einv) * (β * y / (1 - β))) := by
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have : 0 < rB * (Einv * Ey - 1) / ((1 - rB * Einv) * (β * y / (1 - β))) :=
    div_pos (mul_pos hrB (by linarith)) (mul_pos h1 hp)
  linarith

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 524: the expected return on equity `(E(y) − x)/((1 − xE(y⁻¹))p)` is strictly
increasing in the payments to bondholders `x = rB` (over `xE(y⁻¹) < 1`) when
`E(y)E(y⁻¹) > 1`: equity owners demand a higher return from a more leveraged firm. -/
theorem sc_equity_return_mono {Ey Einv p x x' : ℝ} (hp : 0 < p) (hE : 0 < Einv)
    (hJ : 1 < Ey * Einv) (hx : 0 < 1 - x' * Einv) (hxx : x < x') :
    (Ey - x) / ((1 - x * Einv) * p) < (Ey - x') / ((1 - x' * Einv) * p) := by
  have h0 : 0 < 1 - x * Einv := by nlinarith
  rw [div_lt_div_iff₀ (mul_pos h0 hp) (mul_pos hx hp)]
  have : (Ey - x) * (1 - x' * Einv) < (Ey - x') * (1 - x * Einv) := by nlinarith
  nlinarith

end LS.AssetPricingTheory
