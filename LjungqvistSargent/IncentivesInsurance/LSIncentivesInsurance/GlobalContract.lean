/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncentivesInsurance.Concavity
import LSIncentivesInsurance.RecursiveLC

/-!
# The global value function and optimality of the closed-form contract (LS §21.3.3–§21.3.5)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.3.3–§21.3.5,
pp. 883–890.

The pieces of `Concavity` are assembled into one function `gc_P` on `[v_aut, v̄]`: on
`[w_m, w_{m+1}]` (and on `[w_S, v̄]` for `m = S`, the constant-consumption piece) it is the piece
formula `cv_P m`. With `g = u⁻¹` strictly convex (strict tangent lines `g'`), proved here:
* a general gluing theorem: a function whose pieces have strict tangent lines, with derivatives
  decreasing on each piece and matching at the kinks, has a strict tangent line at every point of
  the whole interval (`gc_tangent`), hence is strictly concave (`gc_strictConcave_of_tangent`);
* **`P` is strictly concave on `[v_aut, v̄]`** (`gc_P_strictConcave`), with tangent slope
  `−(u⁻¹)'(Φ(v))` at every `v` (`gc_P_tangent`);
* **the closed-form contract solves the Bellman equation (21.3.4)**: for `v₀ ∈ [w_m, w_{m+1})`
  (or `v₀ ∈ [w_S, v̄]`), awarding `(c̃(v₀), v₀)` to the states `s ≤ m` and `(cₛ, wₛ)` to the states
  `s > m` keeps the promise (with equality), satisfies every participation constraint, keeps the
  continuation values in `[v_aut, v̄]`, earns `P(v₀)`, and no plan satisfying (21.3.5)–(21.3.8)
  earns more (`gc_contract_optimal`). The multipliers are `μ = (u⁻¹)'(Φ(v₀)) = −P'(v₀)` and
  `λₛ = Πₛ [(u⁻¹)'(u(cₛ)) − μ] ≥ 0` for the binding states.
-/

namespace LS.IncentivesInsurance

open Finset

/-- Breakpoints are nondecreasing. -/
theorem gc_b_mono {b : ℕ → ℝ} {n : ℕ} (hb : ∀ i < n, b i < b (i + 1)) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ n) : b j ≤ b k := by
  induction k with
  | zero => rw [Nat.le_zero.mp hjk]
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hb k (by omega)).le
    · rw [le_antisymm hjk h]

/-- Gluing: if `f` has strict tangent lines with slopes `dᵢ` on each piece `[bᵢ, b_{i+1}]`, the
slopes decrease on each piece and match at the kinks, then each of these tangent lines lies
strictly above `f` on the whole interval `[b₀, bₙ]`. -/
theorem gc_tangent {b : ℕ → ℝ} {n : ℕ} (hb : ∀ i < n, b i < b (i + 1)) {f : ℝ → ℝ}
    {d : ℕ → ℝ → ℝ}
    (htan : ∀ i < n, ∀ q ∈ Set.Icc (b i) (b (i + 1)), ∀ x ∈ Set.Icc (b i) (b (i + 1)), x ≠ q →
      f x < f q + d i q * (x - q))
    (hmono : ∀ i < n, ∀ q ∈ Set.Icc (b i) (b (i + 1)), d i (b (i + 1)) ≤ d i q ∧ d i q ≤ d i (b i))
    (hmatch : ∀ i, i + 1 < n → d i (b (i + 1)) = d (i + 1) (b (i + 1))) :
    ∀ i < n, ∀ q ∈ Set.Icc (b i) (b (i + 1)), ∀ x ∈ Set.Icc (b 0) (b n), x ≠ q →
      f x < f q + d i q * (x - q) := by
  have hle : ∀ i < n, ∀ q ∈ Set.Icc (b i) (b (i + 1)), ∀ x ∈ Set.Icc (b i) (b (i + 1)),
      f x ≤ f q + d i q * (x - q) := fun i hi q hq x hx => by
    rcases eq_or_ne x q with h | h
    · rw [h]; simp
    · exact (htan i hi q hq x hx h).le
  have hmem : ∀ i < n, b i ∈ Set.Icc (b i) (b (i + 1)) ∧ b (i + 1) ∈ Set.Icc (b i) (b (i + 1)) :=
    fun i hi => ⟨⟨le_rfl, (hb i hi).le⟩, ⟨(hb i hi).le, le_rfl⟩⟩
  -- tangent at the left end of piece `j`, to the right
  have right : ∀ k j, j + k + 1 = n → ∀ x, b j < x → x ≤ b n →
      f x < f (b j) + d j (b j) * (x - b j) := by
    intro k
    induction k with
    | zero =>
      intro j hj x h1 h2
      have h2' : x ≤ b (j + 1) := by rw [show j + 1 = n by omega]; exact h2
      exact htan j (by omega) _ (hmem j (by omega)).1 x ⟨h1.le, h2'⟩ h1.ne'
    | succ k ih =>
      intro j hj x h1 h2
      rcases le_or_gt x (b (j + 1)) with hx | hx
      · exact htan j (by omega) _ (hmem j (by omega)).1 x ⟨h1.le, hx⟩ h1.ne'
      · have e1 := ih (j + 1) (by omega) x hx h2
        have e2 := htan j (by omega) _ (hmem j (by omega)).1 _ (hmem j (by omega)).2
          (hb j (by omega)).ne'
        have e3 := hmatch j (by omega)
        have e4 := (hmono j (by omega) _ (hmem j (by omega)).1).1
        have e5 := mul_le_mul_of_nonneg_right e4 (show 0 ≤ x - b (j + 1) by linarith)
        rw [e3] at e5
        linarith
  -- tangent at the right end of piece `j`, to the left
  have left : ∀ j < n, ∀ x, b 0 ≤ x → x < b (j + 1) →
      f x < f (b (j + 1)) + d j (b (j + 1)) * (x - b (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro hj x h1 h2
      exact htan 0 hj _ (hmem 0 hj).2 x ⟨h1, h2.le⟩ h2.ne
    | succ j ih =>
      intro hj x h1 h2
      rcases le_or_gt (b (j + 1)) x with hx | hx
      · exact htan (j + 1) hj _ (hmem (j + 1) hj).2 x ⟨hx, h2.le⟩ h2.ne
      · have e1 := ih (by omega) x h1 hx
        have e2 := htan (j + 1) hj _ (hmem (j + 1) hj).2 _ (hmem (j + 1) hj).1
          (hb (j + 1) hj).ne
        have e3 := hmatch j hj
        have e4 := (hmono (j + 1) hj _ (hmem (j + 1) hj).1).1
        have e5 := mul_le_mul_of_nonpos_right e4 (show x - b (j + 1) ≤ 0 by linarith)
        rw [← e3] at e5
        linarith
  intro i hi q hq x hx hxq
  rcases le_or_gt x (b (i + 1)) with hx1 | hx1
  · rcases le_or_gt (b i) x with hx0 | hx0
    · exact htan i hi q hq x ⟨hx0, hx1⟩ hxq
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
        rcases i with _ | j
        · exact absurd hx.1 (not_le.mpr hx0)
        · exact ⟨j, rfl⟩
      have e1 := left j (by omega) x hx.1 hx0
      have e2 := hle (j + 1) hi q hq _ (hmem (j + 1) hi).1
      have e3 := hmatch j hi
      have e4 := (hmono (j + 1) hi q hq).2
      have e5 := mul_le_mul_of_nonpos_right e4 (show x - b (j + 1) ≤ 0 by linarith)
      rw [← e3] at e5
      linarith
  · have hin : i + 1 < n := by
      by_contra h
      have : b n ≤ b (i + 1) := gc_b_mono hb (by omega) (by omega)
      linarith [hx.2]
    have e1 := right (n - (i + 1) - 1) (i + 1) (by omega) x hx1 hx.2
    have e2 := hle i hi q hq _ (hmem i hi).2
    have e3 := hmatch i hin
    have e4 := (hmono i hi q hq).1
    have e5 := mul_le_mul_of_nonneg_right e4 (show 0 ≤ x - b (i + 1) by linarith)
    rw [e3] at e5
    linarith

/-- Every point of `[b₀, bₙ]` lies in some piece. -/
theorem gc_exists_piece {b : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hb : ∀ i < n, b i < b (i + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (b 0) (b n)) : ∃ i < n, x ∈ Set.Icc (b i) (b (i + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; exact ⟨0, by omega, hx⟩
    · rcases le_or_gt x (b n) with h | h
      · obtain ⟨i, hi, hxi⟩ := ih hpos (fun i hi => hb i (by omega)) ⟨hx.1, h⟩
        exact ⟨i, by omega, hxi⟩
      · exact ⟨n, by omega, h.le, hx.2⟩

/-- A function with a strict tangent line at every point of an interval is strictly concave
there. -/
theorem gc_strictConcave_of_tangent {f : ℝ → ℝ} {a c : ℝ}
    (h' : ∀ q ∈ Set.Icc a c, ∃ d : ℝ, ∀ x ∈ Set.Icc a c, x ≠ q → f x < f q + d * (x - q)) :
    StrictConcaveOn ℝ (Set.Icc a c) f := by
  classical
  have h : ∀ q ∈ Set.Icc a c, ∀ x ∈ Set.Icc a c, x ≠ q →
      f x < f q + (if hq : q ∈ Set.Icc a c then (h' q hq).choose else 0) * (x - q) := by
    intro q hq x hx hxq
    simp only [hq, ↓reduceDIte]
    exact (h' q hq).choose_spec x hx hxq
  set D : ℝ → ℝ := fun q => if hq : q ∈ Set.Icc a c then (h' q hq).choose else 0
  refine ⟨convex_Icc a c, fun x hx z hz hxz s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have hm : s * x + t * z ∈ Set.Icc a c := by
    have := (convex_Icc a c) hx hz hs.le ht.le hst
    simpa [smul_eq_mul] using this
  have hx' : x ≠ s * x + t * z := by
    intro h; apply hxz
    have : t * (x - z) = 0 := by rw [show t = 1 - s by linarith] at h ⊢; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have hz' : z ≠ s * x + t * z := by
    intro h; apply hxz
    have : s * (z - x) = 0 := by rw [show s = 1 - t by linarith] at h ⊢; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have e1 := mul_lt_mul_of_pos_left (h _ hm x hx hx') hs
  have e2 := mul_lt_mul_of_pos_left (h _ hm z hz hz') ht
  have e3 : s * (D (s * x + t * z) * (x - (s * x + t * z))) +
      t * (D (s * x + t * z) * (z - (s * x + t * z))) = 0 := by
    rw [show t = 1 - s by linarith]; ring
  have e4 : s * f (s * x + t * z) + t * f (s * x + t * z) = f (s * x + t * z) := by
    rw [← add_mul, hst, one_mul]
  linarith

/-- The piece index of `v`: the number of record states `k` with `wₖ ≤ v`. -/
noncomputable def gc_idx (p Y : ℕ → ℝ) (vaut : ℝ) (S : ℕ) (v : ℝ) : ℕ :=
  ((Ioc 0 S).filter (fun k => os_w p Y vaut k ≤ v)).card

/-- LS, §21.3.5: the moneylender's value function, the piece formula of the piece containing `v`.
-/
noncomputable def gc_P (β : ℝ) (p y c : ℕ → ℝ) (u g : ℝ → ℝ) (S : ℕ) (v : ℝ) : ℝ :=
  cv_P β p y c (fun j => u (y j)) (os_vaut β p y u S) S
    (gc_idx p (fun j => u (y j)) (os_vaut β p y u S) S v) g v

/-- The breakpoints `w₁ < ⋯ < w_S < v̄`, indexed from `0`. -/
noncomputable def gc_b (β : ℝ) (p y : ℕ → ℝ) (u : ℝ → ℝ) (S : ℕ) (vbar : ℝ) (i : ℕ) : ℝ :=
  if i < S then os_w p (fun j => u (y j)) (os_vaut β p y u S) (i + 1) else vbar

/-- `Φₖ(wₖ) = u(cₖ)`. -/
theorem gc_Phi_self {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S k : ℕ} (hsum : ∑ j ∈ Ioc 0 S, p j = 1)
    (hv : (1 - β) * vaut = ∑ j ∈ Ioc 0 S, p j * Y j) (hkS : k ≤ S) (hF : 0 < os_cum p k) :
    os_Phi β p Y vaut S k (os_w p Y vaut k) = os_uc β p Y k := by
  have hw := os_w_eq (β := β) hsum hv hkS
  have ha := eq_21_3_22a β p Y vaut k
  unfold os_Phi
  rw [div_eq_iff hF.ne']
  linear_combination hw - os_cum p k * ha

/-- `F m (Φ(z) − Φ(x)) = (1 − βF m)(z − x)`. -/
theorem gc_Phi_diff (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) (hF : 0 < os_cum p m) (x z : ℝ) :
    os_cum p m * (os_Phi β p Y vaut S m z - os_Phi β p Y vaut S m x) =
      (1 - β * os_cum p m) * (z - x) := by
  unfold os_Phi
  field_simp
  ring

/-- The piece index of `v ∈ [w_m, w_{m+1})` (or `v ≥ w_S` for `m = S`) is `m`. -/
theorem gc_idx_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hY : StrictMonoOn Y (Set.Icc 1 S)) (hm : 1 ≤ m) (hmS : m ≤ S) {v : ℝ}
    (hv : os_w p Y vaut m ≤ v) (hv' : m < S → v < os_w p Y vaut (m + 1)) :
    gc_idx p Y vaut S v = m := by
  have hw := (os_strictMono (vaut := vaut) hβ0 hβ1 hp hsum hY).1
  have hf : (Ioc 0 S).filter (fun k => os_w p Y vaut k ≤ v) = Ioc 0 m := by
    ext k
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hk0, hkS⟩, hkv⟩
      refine ⟨hk0, ?_⟩
      by_contra hkm
      push Not at hkm
      have h1 : os_w p Y vaut (m + 1) ≤ os_w p Y vaut k :=
        hw.monotoneOn ⟨by omega, by omega⟩ ⟨hk0, hkS⟩ hkm
      linarith [hv' (by omega)]
    · rintro ⟨hk0, hkm⟩
      exact ⟨⟨hk0, hkm.trans hmS⟩, (hw.monotoneOn ⟨hk0, hkm.trans hmS⟩ ⟨hm, hmS⟩ hkm).trans hv⟩
  unfold gc_idx
  rw [hf, Nat.card_Ioc, Nat.sub_zero]

/-- On `[w_m, w_{m+1}]` (on `[w_S, ∞)` for `m = S`) the value function is the piece formula
`cv_P m`; at a kink both adjacent formulas agree (21.3.36). -/
theorem gc_P_piece {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {u g : ℝ → ℝ} {S m : ℕ}
    (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hY : StrictMonoOn (fun k => u (y k)) (Set.Icc 1 S))
    (hck : ∀ k ∈ Ioc 0 S, g (os_uc β p (fun j => u (y j)) k) = c k) (hm : 1 ≤ m) (hmS : m ≤ S)
    {x : ℝ} (hx : os_w p (fun j => u (y j)) (os_vaut β p y u S) m ≤ x)
    (hx' : m < S → x ≤ os_w p (fun j => u (y j)) (os_vaut β p y u S) (m + 1)) :
    gc_P β p y c u g S x =
      cv_P β p y c (fun j => u (y j)) (os_vaut β p y u S) S m g x := by
  have hw := (os_strictMono (vaut := os_vaut β p y u S) hβ0.le hβ1 hp hsum hY).1
  by_cases h : m < S ∧ x = os_w p (fun j => u (y j)) (os_vaut β p y u S) (m + 1)
  · obtain ⟨hmS', rfl⟩ := h
    have hi := gc_idx_eq (vaut := os_vaut β p y u S) hβ0.le hβ1 hp hsum hY (m := m + 1)
      (by omega) (by omega) le_rfl (fun h2 => hw ⟨by omega, by omega⟩ ⟨by omega, h2⟩ (by omega))
    obtain ⟨_, _, h0, h1⟩ := eq_21_3_36_value (u := u) (c := c) (g := g) hβ0.le hβ1 hp hsum
      (k := m + 1) (by omega) (by omega) (hck (m + 1) (mem_Ioc.mpr ⟨by omega, by omega⟩))
    rw [Nat.add_sub_cancel] at h0
    unfold gc_P
    rw [hi, h1, h0]
  · have hi := gc_idx_eq (vaut := os_vaut β p y u S) hβ0.le hβ1 hp hsum hY hm hmS hx
      (fun h2 => lt_of_le_of_ne (hx' h2) fun h3 => h ⟨h2, h3⟩)
    unfold gc_P
    rw [hi]

/-- Each piece formula lies strictly below its tangent lines, with slope `−(u⁻¹)'(Φ(q))`, when
`u⁻¹` has strict tangent lines with slope `g'`. -/
theorem gc_piece_tangent {β : ℝ} {p y c Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g dg : ℝ → ℝ}
    (hgt : ∀ a z, z ≠ a → g a + dg a * (z - a) < g z) (hF : 0 < os_cum p m)
    (hd : 0 < 1 - β * os_cum p m) {q x : ℝ} (hxq : x ≠ q) :
    cv_P β p y c Y vaut S m g x <
      cv_P β p y c Y vaut S m g q + -dg (os_Phi β p Y vaut S m q) * (x - q) := by
  have hdiff := gc_Phi_diff β p Y vaut S m hF q x
  have hne : os_Phi β p Y vaut S m x ≠ os_Phi β p Y vaut S m q := by
    intro h
    rw [h, sub_self, mul_zero] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with h' | h'
    · linarith
    · exact hxq (by linarith)
  have key := mul_lt_mul_of_pos_left (hgt _ _ hne) hF
  have h3 : dg (os_Phi β p Y vaut S m q) * (os_cum p m * (os_Phi β p Y vaut S m x -
      os_Phi β p Y vaut S m q)) = dg (os_Phi β p Y vaut S m q) * ((1 - β * os_cum p m) * (x - q)) :=
    by rw [hdiff]
  unfold cv_P cv_ct
  rw [div_add' _ _ _ hd.ne', div_lt_div_iff_of_pos_right hd]
  nlinarith

/-- `Φ` is nondecreasing on a piece with `F m > 0`, `1 − βF m > 0`. -/
theorem gc_Phi_mono {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} (hF : 0 < os_cum p m)
    (hd : 0 < 1 - β * os_cum p m) {x z : ℝ} (hxz : x ≤ z) :
    os_Phi β p Y vaut S m x ≤ os_Phi β p Y vaut S m z := by
  have := gc_Phi_diff β p Y vaut S m hF x z
  have h2 : 0 ≤ (1 - β * os_cum p m) * (z - x) := mul_nonneg hd.le (by linarith)
  by_contra h
  push Not at h
  have : os_cum p m * (os_Phi β p Y vaut S m z - os_Phi β p Y vaut S m x) < 0 :=
    mul_neg_of_pos_of_neg hF (by linarith)
  linarith

/-- LS, §21.3.5, the assembled tangent lines: for `q` in the `m`-th piece, `P` lies strictly
below the line through `(q, P(q))` with slope `P'(q) = −(u⁻¹)'(Φₘ(q))` on all of `[v_aut, v̄]`. -/
theorem gc_P_tangent {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {u g dg : ℝ → ℝ}
    {S : ℕ} {vbar : ℝ} (hS : 1 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hY : StrictMonoOn (fun k => u (y k)) (Set.Icc 1 S))
    (hck : ∀ k ∈ Ioc 0 S, g (os_uc β p (fun j => u (y j)) k) = c k)
    (hgt : ∀ a z, z ≠ a → g a + dg a * (z - a) < g z) (hdg : Monotone dg)
    (hvbar : os_w p (fun j => u (y j)) (os_vaut β p y u S) S < vbar) {m : ℕ} (hm : 1 ≤ m)
    (hmS : m ≤ S) {q : ℝ} (hq : os_w p (fun j => u (y j)) (os_vaut β p y u S) m ≤ q)
    (hq' : m < S → q ≤ os_w p (fun j => u (y j)) (os_vaut β p y u S) (m + 1)) (hqb : q ≤ vbar)
    {x : ℝ} (hx : x ∈ Set.Icc (os_vaut β p y u S) vbar) (hxq : x ≠ q) :
    gc_P β p y c u g S x < gc_P β p y c u g S q +
      -dg (os_Phi β p (fun j => u (y j)) (os_vaut β p y u S) S m q) * (x - q) := by
  set Y := fun j => u (y j) with hYdef
  set vaut := os_vaut β p y u S with hvautdef
  set b := gc_b β p y u S vbar with hbdef
  have hv := os_vaut_spec hβ1 p y u S
  have hp0 : ∀ k ∈ Ioc 0 S, 0 ≤ p k := fun k hk => (hp k hk).le
  have hw := (os_strictMono (vaut := vaut) hβ0.le hβ1 hp hsum hY).1
  have hbi : ∀ i, i < S → b i = os_w p Y vaut (i + 1) := fun i hi => by
    simp only [hbdef, gc_b, hi, ↓reduceIte]
    rfl
  have hbS : b S = vbar := by simp [hbdef, gc_b]
  have hb : ∀ i < S, b i < b (i + 1) := by
    intro i hi
    rw [hbi i hi]
    rcases Nat.lt_or_ge (i + 1) S with h | h
    · rw [hbi (i + 1) h]; exact hw ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    · rw [show i + 1 = S by omega, hbS]; exact hvbar
  have hFd : ∀ k, 1 ≤ k → k ≤ S → 0 < os_cum p k ∧ 0 < 1 - β * os_cum p k := fun k h1 h2 =>
    ⟨os_cum_pos hp h1 h2, pr_denom_pos hβ0.le hβ1 hp0 hsum h2⟩
  have hpiece : ∀ i < S, ∀ x ∈ Set.Icc (b i) (b (i + 1)),
      gc_P β p y c u g S x = cv_P β p y c Y vaut S (i + 1) g x := by
    intro i hi x hx
    refine gc_P_piece hβ0 hβ1 hp hsum hY hck (by omega) (by omega) ?_ fun h => ?_
    · rw [← hbi i hi]; exact hx.1
    · rw [← hbi (i + 1) h]; exact hx.2
  have key := gc_tangent (f := gc_P β p y c u g S)
    (d := fun i q => -dg (os_Phi β p Y vaut S (i + 1) q)) hb
    (fun i hi q hq x hx hxq => by
      rw [hpiece i hi x hx, hpiece i hi q hq]
      exact gc_piece_tangent hgt (hFd (i + 1) (by omega) (by omega)).1
        (hFd (i + 1) (by omega) (by omega)).2 hxq)
    (fun i hi q hq => by
      have h1 := (hFd (i + 1) (by omega) (by omega)).1
      have h2 := (hFd (i + 1) (by omega) (by omega)).2
      exact ⟨neg_le_neg (hdg (gc_Phi_mono h1 h2 hq.2)),
        neg_le_neg (hdg (gc_Phi_mono h1 h2 hq.1))⟩)
    (fun i hi => by
      show -dg (os_Phi β p Y vaut S (i + 1) (b (i + 1))) =
        -dg (os_Phi β p Y vaut S (i + 1 + 1) (b (i + 1)))
      rw [hbi (i + 1) hi]
      have hF0 := (hFd (i + 1) (by omega) (by omega)).1
      have hF1 := (hFd (i + 2) (by omega) (by omega)).1
      obtain ⟨e1, e2⟩ := eq_21_3_36 (β := β) (Y := Y) (vaut := vaut) hsum hv (k := i + 2)
        (by omega) (by omega) (by rw [show i + 2 - 1 = i + 1 by omega]; exact hF0) hF1
      rw [show i + 2 - 1 = i + 1 by omega] at e1
      rw [show i + 1 + 1 = i + 2 by omega, e1, e2])
  have hq1 : q ∈ Set.Icc (b (m - 1)) (b (m - 1 + 1)) := by
    rw [hbi (m - 1) (by omega), Nat.sub_add_cancel hm]
    refine ⟨hq, ?_⟩
    rcases Nat.lt_or_ge m S with h | h
    · rw [hbi m h]; exact hq' h
    · rw [show m = S by omega, hbS]; exact hqb
  have hx0 : x ∈ Set.Icc (b 0) (b S) := by
    rw [hbi 0 (by omega), hbS, (os_state_one β p Y vaut).2]; exact hx
  have := key (m - 1) (by omega) q hq1 x hx0 hxq
  simp only [Nat.sub_add_cancel hm] at this
  exact this

/-- LS, §21.3.5: **`P` is strictly concave** on `[v_aut, v̄]` (in particular on `[v_aut, w_S]`). -/
theorem gc_P_strictConcave {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p y c : ℕ → ℝ}
    {u g dg : ℝ → ℝ} {S : ℕ} {vbar : ℝ} (hS : 1 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hY : StrictMonoOn (fun k => u (y k)) (Set.Icc 1 S))
    (hck : ∀ k ∈ Ioc 0 S, g (os_uc β p (fun j => u (y j)) k) = c k)
    (hgt : ∀ a z, z ≠ a → g a + dg a * (z - a) < g z) (hdg : Monotone dg)
    (hvbar : os_w p (fun j => u (y j)) (os_vaut β p y u S) S < vbar) :
    StrictConcaveOn ℝ (Set.Icc (os_vaut β p y u S) vbar) (gc_P β p y c u g S) := by
  refine gc_strictConcave_of_tangent fun q hq => ?_
  set b := gc_b β p y u S vbar with hbdef
  have hw := (os_strictMono (vaut := os_vaut β p y u S) hβ0.le hβ1 hp hsum hY).1
  have hbi : ∀ i, i < S → b i = os_w p (fun j => u (y j)) (os_vaut β p y u S) (i + 1) :=
    fun i hi => by simp only [hbdef, gc_b, hi, ↓reduceIte]
  have hbS : b S = vbar := by simp [hbdef, gc_b]
  have hb : ∀ i < S, b i < b (i + 1) := by
    intro i hi
    rw [hbi i hi]
    rcases Nat.lt_or_ge (i + 1) S with h | h
    · rw [hbi (i + 1) h]; exact hw ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    · rw [show i + 1 = S by omega, hbS]; exact hvbar
  have hq0 : q ∈ Set.Icc (b 0) (b S) := by
    rw [hbi 0 (by omega), hbS, (os_state_one β p _ _).2]; exact hq
  obtain ⟨i, hi, hqi⟩ := gc_exists_piece hS hb hq0
  rw [hbi i hi] at hqi
  refine ⟨_, fun x hx hxq => gc_P_tangent hβ0 hβ1 hS hp hsum hY hck hgt hdg hvbar
    (m := i + 1) (by omega) (by omega) hqi.1 (fun h => ?_) ?_ hx hxq⟩
  · have := hqi.2; rw [hbi (i + 1) h] at this; exact this
  · exact hq.2

/-- LS, §21.3.3–§21.3.4 with (21.3.4): **the closed-form contract solves the Bellman equation**.
For `v₀ ∈ [w_m, w_{m+1})` (`v₀ ∈ [w_S, v̄]` if `m = S`) award `(c̃, v₀)`, `u(c̃) = Φₘ(v₀)`, to the
states `s ≤ m` and `(cₛ, wₛ)` to the states `s > m`. Then promise keeping holds with equality,
every participation constraint holds, the continuation values lie in `[v_aut, v̄]`, the profit
is `P(v₀)`, and no plan satisfying (21.3.5)–(21.3.8) earns more. Here `g = u⁻¹` with
`(u⁻¹)' = dg ≥ 0` increasing and strict tangent lines, `u` concave with derivative `du`. -/
theorem gc_contract_optimal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p y c : ℕ → ℝ}
    {u du g dg : ℝ → ℝ} {S : ℕ} {vbar : ℝ} (hS : 1 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hY : StrictMonoOn (fun k => u (y k)) (Set.Icc 1 S))
    (hck : ∀ k ∈ Ioc 0 S, g (os_uc β p (fun j => u (y j)) k) = c k)
    (hgt : ∀ a z, z ≠ a → g a + dg a * (z - a) < g z) (hdg : Monotone dg)
    (hdg0 : ∀ z, 0 ≤ dg z) (hug : ∀ z, u (g z) = z) (hut : ∀ a x, u x ≤ u a + du a * (x - a))
    (hinv : ∀ z, du (g z) * dg z = 1)
    (hvbar : os_w p (fun j => u (y j)) (os_vaut β p y u S) S < vbar) {m : ℕ} (hm : 1 ≤ m)
    (hmS : m ≤ S) {v₀ : ℝ} (hv₀ : os_w p (fun j => u (y j)) (os_vaut β p y u S) m ≤ v₀)
    (hv₀' : m < S → v₀ < os_w p (fun j => u (y j)) (os_vaut β p y u S) (m + 1))
    (hv₀b : v₀ ≤ vbar) :
    let Y := fun j => u (y j)
    let vaut := os_vaut β p y u S
    let cs := fun s => if s ≤ m then g (os_Phi β p Y vaut S m v₀) else c s
    let ws := fun s => if s ≤ m then v₀ else os_w p Y vaut s
    ∑ s ∈ Ioc 0 S, p s * (u (cs s) + β * ws s) = v₀ ∧ rc_PC β y u vaut S cs ws ∧
      (∀ s ∈ Ioc 0 S, ws s ∈ Set.Icc vaut vbar) ∧
      rc_obj β p y (gc_P β p y c u g S) S cs ws = gc_P β p y c u g S v₀ ∧
      ∀ cmin cmax c' w', rc_feasible β p y u cmin cmax vaut vbar S v₀ c' w' →
        rc_obj β p y (gc_P β p y c u g S) S c' w' ≤ gc_P β p y c u g S v₀ := by
  intro Y vaut cs ws
  have hv := os_vaut_spec hβ1 p y u S
  have hp0 : ∀ k ∈ Ioc 0 S, 0 ≤ p k := fun k hk => (hp k hk).le
  have hmono := os_strictMono (vaut := vaut) hβ0.le hβ1 hp hsum hY
  have hF : 0 < os_cum p m := os_cum_pos hp hm hmS
  have hd := pr_denom_pos hβ0.le hβ1 hp0 hsum hmS
  set Φ0 := os_Phi β p Y vaut S m v₀ with hΦ0
  have hlo : ∀ s ∈ Ioc 0 S, s ≤ m → cs s = g Φ0 ∧ ws s = v₀ := fun s _ h => by
    simp only [cs, ws, h, ↓reduceIte]
    exact ⟨rfl, trivial⟩
  have hhi : ∀ s ∈ Ioc 0 S, ¬ s ≤ m → cs s = c s ∧ ws s = os_w p Y vaut s := fun s _ h => by
    simp only [cs, ws, h, ↓reduceIte, and_self]
  have huc : ∀ s ∈ Ioc 0 S, u (c s) = os_uc β p Y s := fun s hs => by
    rw [← hck s hs, hug]
  have hsplit := fun (f : ℕ → ℝ) => os_split f hmS
  have hsubS : ∀ s ∈ Ioc m S, s ∈ Ioc 0 S := fun s hs => Ioc_subset_Ioc_left (Nat.zero_le m) hs
  have hsub0 : ∀ s ∈ Ioc 0 m, s ∈ Ioc 0 S := fun s hs => Ioc_subset_Ioc_right hmS hs
  have hgtm : ∀ s ∈ Ioc m S, ¬ s ≤ m := fun s hs => by have := (mem_Ioc.mp hs).1; omega
  -- promise keeping
  have hPK : ∑ s ∈ Ioc 0 S, p s * (u (cs s) + β * ws s) = v₀ := by
    rw [hsplit]
    have h1 : ∑ s ∈ Ioc 0 m, p s * (u (cs s) + β * ws s) = os_cum p m * (Φ0 + β * v₀) := by
      unfold os_cum
      rw [sum_mul]
      exact sum_congr rfl fun s hs => by
        rw [(hlo s (hsub0 s hs) (mem_Ioc.mp hs).2).1, (hlo s (hsub0 s hs) (mem_Ioc.mp hs).2).2,
          hug]
    have h2 : ∑ s ∈ Ioc m S, p s * (u (cs s) + β * ws s) =
        ∑ s ∈ Ioc m S, p s * (os_uc β p Y s + β * os_w p Y vaut s) :=
      sum_congr rfl fun s hs => by
        rw [(hhi s (hsubS s hs) (hgtm s hs)).1, (hhi s (hsubS s hs) (hgtm s hs)).2,
          huc s (hsubS s hs)]
    rw [h1, h2]
    exact ((eq_21_3_26 β vaut S m hF v₀ Φ0).mpr rfl).symm
  -- `Φ₀ ≥ u(cₘ)` and, for `s > m`, `Φ₀ ≤ u(cₛ)`
  have hΦlo : os_uc β p Y m ≤ Φ0 := by
    rw [← gc_Phi_self hsum hv hmS hF]; exact gc_Phi_mono hF hd hv₀
  have hΦhi : ∀ s ∈ Ioc m S, Φ0 ≤ os_uc β p Y s := by
    intro s hs
    have hmS' : m < S := by have := (mem_Ioc.mp hs).2; have := (mem_Ioc.mp hs).1; omega
    have hF1 := os_cum_pos hp (show 1 ≤ m + 1 by omega) (show m + 1 ≤ S by omega)
    obtain ⟨e1, _⟩ := eq_21_3_36 (β := β) (Y := Y) (vaut := vaut) hsum hv (k := m + 1)
      (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hF) hF1
    rw [Nat.add_sub_cancel] at e1
    calc Φ0 ≤ os_Phi β p Y vaut S m (os_w p Y vaut (m + 1)) := gc_Phi_mono hF hd (hv₀' hmS').le
      _ = os_uc β p Y (m + 1) := e1
      _ ≤ os_uc β p Y s := hmono.2.monotoneOn ⟨by omega, by omega⟩
          ⟨by have := (mem_Ioc.mp hs).1; omega, (mem_Ioc.mp hs).2⟩ (mem_Ioc.mp hs).1
  -- participation constraints
  have hPC : rc_PC β y u vaut S cs ws := by
    intro s hs
    by_cases h : s ≤ m
    · rw [(hlo s hs h).1, (hlo s hs h).2, hug]
      exact os_low_states_PC hβ0.le hβ1 hp hsum hY hm hmS hΦlo hv₀ (mem_Ioc.mp hs).1 h
    · rw [(hhi s hs h).1, (hhi s hs h).2, huc s hs, eq_21_3_22a]
  -- continuation values
  have hw1 : os_w p Y vaut 1 = vaut := (os_state_one β p Y vaut).2
  have hws : ∀ s ∈ Ioc 0 S, ws s ∈ Set.Icc vaut vbar := by
    intro s hs
    by_cases h : s ≤ m
    · rw [(hlo s hs h).2]
      refine ⟨?_, hv₀b⟩
      rw [← hw1]; exact (hmono.1.monotoneOn ⟨le_rfl, by omega⟩ ⟨hm, hmS⟩ hm).trans hv₀
    · rw [(hhi s hs h).2]
      have hs1 := (mem_Ioc.mp hs).1
      have hsS := (mem_Ioc.mp hs).2
      refine ⟨?_, (hmono.1.monotoneOn ⟨hs1, hsS⟩ ⟨by omega, le_rfl⟩ hsS).trans hvbar.le⟩
      have := hmono.1.monotoneOn ⟨le_rfl, by omega⟩ ⟨hs1, hsS⟩ hs1
      rw [hw1] at this
      exact this
  -- the value of the contract
  have hPv₀ : gc_P β p y c u g S v₀ = cv_P β p y c Y vaut S m g v₀ :=
    gc_P_piece hβ0 hβ1 hp hsum hY hck hm hmS hv₀ fun h => (hv₀' h).le
  have hPw : ∀ s ∈ Ioc m S, gc_P β p y c u g S (os_w p Y vaut s) = pr_P β p y c S s := by
    intro s hs
    have hs1 : 2 ≤ s := by have := (mem_Ioc.mp hs).1; omega
    have hsS := (mem_Ioc.mp hs).2
    rw [gc_P_piece hβ0 hβ1 hp hsum hY hck (m := s) (by omega) hsS le_rfl fun h =>
      (hmono.1 ⟨by omega, by omega⟩ ⟨by omega, h⟩ (by omega)).le]
    exact (eq_21_3_36_value (u := u) (c := c) (g := g) hβ0.le hβ1 hp hsum hs1 hsS
      (hck s (hsubS s hs))).2.2.2
  have hobj : rc_obj β p y (gc_P β p y c u g S) S cs ws = gc_P β p y c u g S v₀ := by
    unfold rc_obj
    rw [hsplit, hPv₀, cv_P_spec hd v₀]
    congr 1
    · exact sum_congr rfl fun s hs => by
        rw [(hlo s (hsub0 s hs) (mem_Ioc.mp hs).2).1, (hlo s (hsub0 s hs) (mem_Ioc.mp hs).2).2,
          hPv₀]
        rfl
    · exact sum_congr rfl fun s hs => by
        rw [(hhi s (hsubS s hs) (hgtm s hs)).1, (hhi s (hsubS s hs) (hgtm s hs)).2, hPw s hs]
  refine ⟨hPK, hPC, hws, hobj, fun cmin cmax c' w' hfeas' => ?_⟩
  -- optimality: the sufficiency theorem with explicit multipliers
  set μ := dg Φ0 with hμdef
  set lam : ℕ → ℝ := fun s => if s ≤ m then 0 else p s * (dg (os_uc β p Y s) - μ) with hlamdef
  set dP : ℕ → ℝ := fun s => if s ≤ m then -dg Φ0 else -dg (os_uc β p Y s) with hdPdef
  have hlam : ∀ s ∈ Ioc 0 S, 0 ≤ lam s := by
    intro s hs
    by_cases h : s ≤ m
    · simp [hlamdef, h]
    · simp only [hlamdef, h, ↓reduceIte]
      have hs' : s ∈ Ioc m S := mem_Ioc.mpr ⟨by omega, (mem_Ioc.mp hs).2⟩
      exact mul_nonneg (hp s hs).le (sub_nonneg.mpr (hdg (hΦhi s hs')))
  have hPsup : ∀ s ∈ Ioc 0 S, ∀ x ∈ Set.Icc vaut vbar,
      gc_P β p y c u g S x ≤ gc_P β p y c u g S (ws s) + dP s * (x - ws s) := by
    intro s hs x hx
    rcases eq_or_ne x (ws s) with hxq | hxq
    · rw [hxq]; simp
    by_cases h : s ≤ m
    · rw [(hlo s hs h).2] at hxq ⊢
      simp only [hdPdef, h, ↓reduceIte]
      exact (gc_P_tangent hβ0 hβ1 hS hp hsum hY hck hgt hdg hvbar hm hmS hv₀
        (fun h' => (hv₀' h').le) hv₀b hx hxq).le
    · rw [(hhi s hs h).2] at hxq ⊢
      simp only [hdPdef, h, ↓reduceIte]
      have hs1 := (mem_Ioc.mp hs).1
      have hsS := (mem_Ioc.mp hs).2
      have := gc_P_tangent (c := c) (g := g) hβ0 hβ1 hS hp hsum hY hck hgt hdg hvbar
        (m := s) hs1 hsS le_rfl
        (fun h' => (hmono.1 ⟨hs1, hsS⟩ ⟨by omega, h'⟩ (by omega)).le)
        (hmono.1.monotoneOn ⟨hs1, hsS⟩ ⟨by omega, le_rfl⟩ hsS |>.trans hvbar.le) hx hxq
      rw [gc_Phi_self hsum hv hsS (os_cum_pos hp hs1 hsS)] at this
      exact this.le
  have h10 : ∀ s ∈ Ioc 0 S, (lam s + μ * p s) * du (cs s) = p s := by
    intro s hs
    by_cases h : s ≤ m
    · simp only [hlamdef, h, ↓reduceIte]
      rw [(hlo s hs h).1]
      linear_combination p s * hinv Φ0
    · simp only [hlamdef, h, ↓reduceIte]
      rw [(hhi s hs h).1, ← hck s hs]
      linear_combination p s * hinv (os_uc β p Y s)
  have h11 : ∀ s ∈ Ioc 0 S, lam s + μ * p s = -(p s * dP s) := by
    intro s hs
    by_cases h : s ≤ m
    · simp only [hlamdef, hdPdef, h, ↓reduceIte]; ring
    · simp only [hlamdef, hdPdef, h, ↓reduceIte]; ring
  have hCSμ : μ * (∑ s ∈ Ioc 0 S, p s * (u (cs s) + β * ws s) - v₀) = 0 := by
    rw [hPK, sub_self, mul_zero]
  have hCSl : ∀ s ∈ Ioc 0 S, lam s * (u (cs s) + β * ws s - (u (y s) + β * vaut)) = 0 := by
    intro s hs
    by_cases h : s ≤ m
    · simp [hlamdef, h]
    · rw [(hhi s hs h).1, (hhi s hs h).2, huc s hs, eq_21_3_22a, sub_self, mul_zero]
  have := rc_sufficiency (du := fun s => du (cs s)) (dP := dP) hβ0.le hp0 (hdg0 Φ0) hlam
    (fun s _ x _ => hut (cs s) x) hPsup h10 h11 hCSμ hCSl hfeas'
  rw [hobj] at this
  exact this

end LS.IncentivesInsurance
