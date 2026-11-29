/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Chang's model: the setting

LS, §§25.2–25.3, pp. 1060–1066 (Chang 1998, after Calvo 1978).

An `Economy` holds the primitives: utilities `u` and `v` with marginal utilities `up` (for
`u′`) and `vp` (for `v′`), output `f`, the discount factor `β`, the bound `m̄` on real balances
and the interval `Π = [π̲, π̄]` of inverse money growth rates. A period outcome is a triple
`a = (m, h, x)` in `E = [0, m̄] × Π × X`, `X = [(π̲ − 1) m̄, (π̄ − 1) m̄]`, in LS's coordinate
order. The objects used throughout the library are

* the budget constraint (25.2.4), `−x = m (1 − h)` (`Budget`);
* the promised marginal utility of money (25.3.1), `θ = u′(f(x)) (m + x)` (`Economy.theta`);
* the Euler inequality (25.2.8) with complementary slackness, `m [u′(f(x)) − v′(m)] ≤ β θ′`,
  with equality if `m < m̄` (`Economy.Euler`); and the one-period feasibility relation
  `Economy.Feas a θ′` (`a ∈ E`, (25.2.4) and (25.2.8)).

Proved here: (25.2.4) from the money-market identity (`eq_25_2_4`), the bounds `x ∈ X`
(`set_25_2_X`), the substitution of the household's first-order conditions into (25.2.6)
(`eq_25_2_6`), (25.3.1) (`eq_25_3_1`) and the equivalence of (25.2.8) and (25.3.2)
(`eq_25_3_2`, `eq_25_3_2_euler`); and LS's parameter restriction `0 < π̲ < 1 < 1/β ≤ π̄`
(`setting_params_iff`).

Departure: LS (p. 1061) assume `f(x) > 0` and `f″(x) < 0` for all `x ∈ ℝ`. No function on `ℝ`
is both positive and strictly concave (`setting_f_not_pos_strictConcave`); the library only
uses positivity on `X` (and the book's own example `f(x) = 180 − (0.4x)²` is negative at
`x = 40`, `ex_f_neg`).
-/

namespace LS.CredibleGovernmentII

/-- The primitives of Chang's economy (LS, §25.2, pp. 1060–1061). -/
structure Economy where
  /-- Utility of consumption `u`. -/
  u : ℝ → ℝ
  /-- Marginal utility of consumption `u′`. -/
  up : ℝ → ℝ
  /-- Utility of real balances `v`. -/
  v : ℝ → ℝ
  /-- Marginal utility of real balances `v′`. -/
  vp : ℝ → ℝ
  /-- Output as a function of tax collections, `y = f(x)` (25.2.5). -/
  f : ℝ → ℝ
  /-- The discount factor. -/
  β : ℝ
  /-- The upper bound `m̄` on real balances (25.2.3). -/
  mbar : ℝ
  /-- The lower end `π̲` of `Π`. -/
  plo : ℝ
  /-- The upper end `π̄` of `Π`. -/
  phi : ℝ

/-- The government budget constraint (25.2.4): `−x = m (1 − h)` at `a = (m, h, x)`. -/
def Budget (a : ℝ × ℝ × ℝ) : Prop := -a.2.2 = a.1 * (1 - a.2.1)

namespace Economy

variable (e : Economy)

/-- The set `Π = [π̲, π̄]` of inverse money growth rates (LS, p. 1061). -/
def HSet : Set ℝ := Set.Icc e.plo e.phi

/-- The set `X = [(π̲ − 1) m̄, (π̄ − 1) m̄]` of tax collections (LS, p. 1061). -/
def XSet : Set ℝ := Set.Icc ((e.plo - 1) * e.mbar) ((e.phi - 1) * e.mbar)

/-- The set `E = [0, m̄] × Π × X` of period outcomes `(m, h, x)` (LS, p. 1061). -/
def ESet : Set (ℝ × ℝ × ℝ) := Set.Icc 0 e.mbar ×ˢ e.HSet ×ˢ e.XSet

/-- The promised marginal utility of money (25.3.1): `θ = u′(f(x)) (m + x)` at `a = (m, h, x)`. -/
def theta (a : ℝ × ℝ × ℝ) : ℝ := e.up (e.f a.2.2) * (a.1 + a.2.2)

/-- The left side of the Euler inequality (25.2.8): `m [u′(f(x)) − v′(m)]`. -/
def lhs (a : ℝ × ℝ × ℝ) : ℝ := a.1 * (e.up (e.f a.2.2) - e.vp a.1)

/-- The period return `u(f(x)) + v(m)` (consumption `c = y = f(x)`). -/
def ret (a : ℝ × ℝ × ℝ) : ℝ := e.u (e.f a.2.2) + e.v a.1

/-- The Euler inequality (25.2.8) with continuation `θ′`: `m [u′(f(x)) − v′(m)] ≤ β θ′`, with
equality if `m < m̄`. -/
def Euler (a : ℝ × ℝ × ℝ) (θ' : ℝ) : Prop :=
  e.lhs a ≤ e.β * θ' ∧ (a.1 < e.mbar → e.lhs a = e.β * θ')

/-- One-period feasibility: `a ∈ E`, (25.2.4) and (25.2.8) with continuation `θ′`. -/
def Feas (a : ℝ × ℝ × ℝ) (θ' : ℝ) : Prop := a ∈ e.ESet ∧ Budget a ∧ e.Euler a θ'

/-- LS's parameter restrictions (p. 1061) in multiplied-out form: `0 < π̲ < 1`, `0 < β < 1`,
`1 ≤ β π̄` and `0 < m̄`. -/
def Params : Prop :=
  0 < e.plo ∧ e.plo < 1 ∧ 0 < e.β ∧ e.β < 1 ∧ 1 ≤ e.β * e.phi ∧ 0 < e.mbar

/-- The continuity used for compactness (LS, pp. 1061, 1072–1080): `u′ ∘ f` and `u ∘ f` are
continuous on `X`, and `m ↦ m v′(m)` and `v` are continuous on `[0, m̄]`. (Continuity of
`m v′(m)` at `0` replaces LS's continuity of `v′`, which the Inada condition rules out.) -/
def Regular : Prop :=
  ContinuousOn (fun x => e.up (e.f x)) e.XSet ∧
    ContinuousOn (fun m => m * e.vp m) (Set.Icc 0 e.mbar) ∧
    ContinuousOn (fun x => e.u (e.f x)) e.XSet ∧ ContinuousOn e.v (Set.Icc 0 e.mbar)

end Economy

/-- LS, p. 1061: `0 < π̲ < 1 < 1/β ≤ π̄` with `0 < β` is the restriction `Params` (with
`0 < m̄`). -/
theorem setting_params_iff (e : Economy) :
    e.Params ↔ (0 < e.plo ∧ e.plo < 1 ∧ 1 < 1 / e.β ∧ 1 / e.β ≤ e.phi ∧ 0 < e.β) ∧
      0 < e.mbar := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨h1, h2, ?_, ?_, h3⟩, h6⟩
    · rw [lt_div_iff₀ h3]; linarith
    · rw [div_le_iff₀ h3]; linarith
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    rw [lt_div_iff₀ h5] at h3
    rw [div_le_iff₀ h5] at h4
    exact ⟨h1, h2, h5, by linarith, by linarith, h6⟩

/-- LS, (25.2.4), p. 1061. The government budget `−x = q (M − M₋₁)` with `m = q M` and
`h = M₋₁/M` (`M ≠ 0`) is `−x = m (1 − h)`. -/
theorem eq_25_2_4 {q M Mprev m h x : ℝ} (hM : M ≠ 0) (hm : m = q * M) (hh : h = Mprev / M)
    (hx : -x = q * (M - Mprev)) : -x = m * (1 - h) := by
  rw [hx, hm, hh]
  field_simp

/-- LS, p. 1061: `m ∈ [0, m̄]`, `h ∈ Π` and (25.2.4) imply `x ∈ X`, for `π̲ ≤ 1 ≤ π̄`. -/
theorem set_25_2_X (e : Economy) (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) {m h x : ℝ}
    (hm : m ∈ Set.Icc 0 e.mbar) (hh : h ∈ e.HSet) (hb : -x = m * (1 - h)) : x ∈ e.XSet := by
  obtain ⟨hm0, hm1⟩ := hm
  obtain ⟨hh0, hh1⟩ := hh
  have hx : x = m * (h - 1) := by linarith
  refine ⟨?_, ?_⟩
  · rw [hx]
    nlinarith [mul_le_mul_of_nonneg_left hh0 hm0]
  · rw [hx]
    nlinarith [mul_le_mul_of_nonneg_left hh1 hm0]

/-- LS, (25.2.6), p. 1062. Substituting `m_t = q_t M_t`, `m_{t+1} = q_{t+1} M_{t+1}`,
`h_{t+1} = M_t/M_{t+1}` (positive money stocks) into the first-order condition
`q_t [u′(c_t) − v′(M_t q_t)] ≤ β u′(c_{t+1}) q_{t+1}` gives
`m_t [u′(c_t) − v′(m_t)] ≤ β u′(c_{t+1}) m_{t+1} h_{t+1}`, and likewise with equality. -/
theorem eq_25_2_6 (up vp : ℝ → ℝ) {β q q' M M' m m' h' c c' : ℝ} (hM : 0 < M) (hM' : 0 < M')
    (hm : m = q * M) (hm' : m' = q' * M') (hh' : h' = M / M') :
    (q * (up c - vp (M * q)) ≤ β * up c' * q' ↔ m * (up c - vp m) ≤ β * up c' * m' * h') ∧
      (q * (up c - vp (M * q)) = β * up c' * q' ↔ m * (up c - vp m) = β * up c' * m' * h') := by
  have hr : β * up c' * m' * h' = M * (β * up c' * q') := by
    rw [hm', hh']; field_simp
  have hl : m * (up c - vp m) = M * (q * (up c - vp (M * q))) := by
    rw [hm, mul_comm q M]; ring
  rw [hr, hl]
  exact ⟨(mul_le_mul_iff_of_pos_left hM).symm, (mul_right_inj' hM.ne').symm⟩

/-- LS, (25.3.1), p. 1063. Under (25.2.4), `u′(f(x)) m h = u′(f(x)) (m + x)`: the marginal
utility of real balances (25.2.7) is `θ` of (25.3.1). -/
theorem eq_25_3_1 (e : Economy) {a : ℝ × ℝ × ℝ} (hb : Budget a) :
    e.up (e.f a.2.2) * a.1 * a.2.1 = e.theta a := by
  unfold Budget at hb
  unfold Economy.theta
  have : a.2.2 = a.1 * a.2.1 - a.1 := by linarith
  rw [this]; ring

/-- LS, (25.3.2), p. 1063. With `θ = u′(f(x)) (m + x)`, the Euler inequality (25.2.8)
`m [u′(f(x)) − v′(m)] ≤ β θ′` is `θ ≤ u′(f(x)) x + v′(m) m + β θ′`, and likewise with
equality. -/
theorem eq_25_3_2 (e : Economy) (a : ℝ × ℝ × ℝ) (θ' : ℝ) :
    (e.lhs a ≤ e.β * θ' ↔ e.theta a ≤ e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ') ∧
      (e.lhs a = e.β * θ' ↔
        e.theta a = e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ') := by
  have h : e.theta a - (e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1) = e.lhs a := by
    unfold Economy.theta Economy.lhs; ring
  constructor
  · constructor <;> intro H <;> linarith
  · constructor <;> intro H <;> linarith

/-- LS, (25.2.8) ⇔ (25.3.2), p. 1063: the Euler condition with complementary slackness in the
`θ` form. -/
theorem eq_25_3_2_euler (e : Economy) (a : ℝ × ℝ × ℝ) (θ' : ℝ) :
    e.Euler a θ' ↔
      (e.theta a ≤ e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ' ∧
        (a.1 < e.mbar →
          e.theta a = e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ')) := by
  obtain ⟨h1, h2⟩ := eq_25_3_2 e a θ'
  unfold Economy.Euler
  rw [h1, h2]

/-- LS, p. 1061 (corrected). No `f : ℝ → ℝ` is positive everywhere and strictly concave on
`ℝ`, so LS's assumptions `f(x) > 0` and `f″(x) < 0` for all `x ∈ ℝ` cannot both hold. -/
theorem setting_f_not_pos_strictConcave :
    ¬ ∃ f : ℝ → ℝ, (∀ x, 0 < f x) ∧ StrictConcaveOn ℝ Set.univ f := by
  rintro ⟨f, hpos, hcc⟩
  have hmid : (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 2 < f ((1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • 2) :=
    hcc.2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h1 : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 := by norm_num
  rw [h1, smul_eq_mul, smul_eq_mul] at hmid
  rcases lt_or_ge (f 2) (f 1) with h21 | h21
  · -- decreasing to the right of `1`: `f` turns negative
    set d := f 1 - f 2 with hd
    have hd0 : 0 < d := by linarith
    set z := 2 + f 2 / d with hz
    have hz2 : 0 ≤ f 2 / d := (div_pos (hpos 2) hd0).le
    have hz1 : 0 < z - 1 := by linarith
    have key := hcc.concaveOn.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ z)
      (div_nonneg (show (0 : ℝ) ≤ z - 2 by linarith) hz1.le)
      (div_nonneg zero_le_one hz1.le) (by field_simp; ring)
    have hpt : ((z - 2) / (z - 1)) • (1 : ℝ) + (1 / (z - 1)) • z = 2 := by
      rw [smul_eq_mul, smul_eq_mul]; field_simp; ring
    rw [hpt, smul_eq_mul, smul_eq_mul] at key
    have hfz : f z ≤ (z - 1) * f 2 - (z - 2) * f 1 := by
      have h := mul_le_mul_of_nonneg_left key hz1.le
      have e1 : (z - 1) * ((z - 2) / (z - 1) * f 1 + 1 / (z - 1) * f z) =
          (z - 2) * f 1 + f z := by field_simp
      linarith
    have hzero : (z - 1) * f 2 - (z - 2) * f 1 = 0 := by
      have : (z - 2) * d = f 2 := by rw [hz]; field_simp; ring
      rw [hd] at this
      linarith
    linarith [hpos z]
  · -- then `f 0 < f 1`: decreasing to the left of `1`
    have h01 : f 0 < f 1 := by linarith
    set d := f 1 - f 0 with hd
    have hd0 : 0 < d := by linarith
    set z := -(f 0 / d) with hz
    have hz0 : 0 ≤ f 0 / d := (div_pos (hpos 0) hd0).le
    have hz1 : 0 < 1 - z := by linarith
    have key := hcc.concaveOn.2 (Set.mem_univ z) (Set.mem_univ (1 : ℝ))
      (div_nonneg zero_le_one hz1.le)
      (div_nonneg (show (0 : ℝ) ≤ -z by linarith) hz1.le) (by field_simp; ring)
    have hpt : (1 / (1 - z)) • z + (-z / (1 - z)) • (1 : ℝ) = 0 := by
      rw [smul_eq_mul, smul_eq_mul]; field_simp; ring
    rw [hpt, smul_eq_mul, smul_eq_mul] at key
    have hfz : f z ≤ (1 - z) * f 0 + z * f 1 := by
      have h := mul_le_mul_of_nonneg_left key hz1.le
      have e1 : (1 - z) * (1 / (1 - z) * f z + -z / (1 - z) * f 1) = f z - z * f 1 := by
        field_simp; ring
      linarith
    have hzero : (1 - z) * f 0 + z * f 1 = 0 := by
      have : z * d = -f 0 := by rw [hz]; field_simp
      rw [hd] at this
      linarith
    linarith [hpos z]

end LS.CredibleGovernmentII
