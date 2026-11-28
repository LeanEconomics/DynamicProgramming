import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The example economy of §25.3.4

LS, §25.3.4, p. 1066, and §25.6.2, p. 1077: `u(c) = log c`, `v(m) = (1/2000)(m m̄ − 0.5 m²)^{0.5}`,
`f(x) = 180 − (0.4 x)²`, `m̄ = 30`, `β = 0.9` and `Π = [0.8, 1.3]` (`ex`).

Proved: the parameter restrictions (`ex_params`), `X = [−6, 9]` (`ex_XSet`), `f > 0` on `X`
(`ex_f_pos`) but `f(40) < 0` (`ex_f_neg`, so the book's own `f` is not positive on all of `ℝ`),
`f(x) = f(−x)` (`ex_f_symm`), the marginal utilities are the derivatives (`ex_up_deriv`,
`ex_vp_deriv`), satiation `v′(m̄) = 0` so `m_f = m̄` (`ex_vp_mf`), the closed form of `m v′(m)`
(`ex_m_vp`) and the continuity hypothesis `Regular` (`ex_regular`), which is therefore not
vacuous. The figures computed from this economy are not formalised.
-/

namespace LS.CredibleGovernmentII

open Real

/-- The economy of LS §25.3.4 (p. 1066). -/
noncomputable def ex : Economy where
  u := Real.log
  up := fun c => c⁻¹
  v := fun m => 1 / 2000 * √(m * 30 - 0.5 * m ^ 2)
  vp := fun m => 1 / 4000 * (30 - m) / (√m * √(30 - 0.5 * m))
  f := fun x => 180 - (0.4 * x) ^ 2
  β := 0.9
  mbar := 30
  plo := 0.8
  phi := 1.3

/-- LS, p. 1066: the example satisfies `0 < π̲ < 1 < 1/β ≤ π̄` and `m̄ > 0`. -/
theorem ex_params : ex.Params := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [ex]

/-- LS, p. 1061 for the example: `X = [(0.8 − 1) 30, (1.3 − 1) 30] = [−6, 9]`. -/
theorem ex_XSet : ex.XSet = Set.Icc (-6) 9 := by
  unfold Economy.XSet
  norm_num [ex]

/-- The example's `f` is positive on `X`. -/
theorem ex_f_pos : ∀ x ∈ ex.XSet, 0 < ex.f x := by
  intro x hx
  rw [ex_XSet] at hx
  obtain ⟨h1, h2⟩ := hx
  simp only [ex]
  nlinarith

/-- LS, p. 1061 (correction): the example's `f` is negative at `x = 40`, so `f > 0` holds on
`X` but not on all of `ℝ`. -/
theorem ex_f_neg : ex.f 40 < 0 := by
  norm_num [ex]

/-- LS, p. 1061: `f(x) = f(−x)` for the example. -/
theorem ex_f_symm (x : ℝ) : ex.f x = ex.f (-x) := by
  simp only [ex]; ring

/-- The example's `up` is `u′` for `u = log` (`c > 0`). -/
theorem ex_up_deriv {c : ℝ} (hc : 0 < c) : HasDerivAt ex.u (ex.up c) c := by
  simp only [ex]
  exact Real.hasDerivAt_log hc.ne'

/-- The closed form `m v′(m) = (1/4000)(30 − m) √m / √(30 − 0.5 m)` for every `m`. -/
theorem ex_m_vp (m : ℝ) :
    m * ex.vp m = 1 / 4000 * (30 - m) * √m / √(30 - 0.5 * m) := by
  calc m * ex.vp m = 1 / 4000 * (30 - m) * (m / √m) / √(30 - 0.5 * m) := by
        simp only [ex]; ring
    _ = 1 / 4000 * (30 - m) * √m / √(30 - 0.5 * m) := by rw [Real.div_sqrt]

/-- The example's `vp` is `v′` on `(0, 30)`. -/
theorem ex_vp_deriv {m : ℝ} (hm0 : 0 < m) (hm1 : m < 30) : HasDerivAt ex.v (ex.vp m) m := by
  have hg : HasDerivAt (fun y : ℝ => y * 30 - 0.5 * y ^ 2) (30 - m) m := by
    have := ((hasDerivAt_id' m).mul_const (30 : ℝ)).sub
      ((hasDerivAt_pow 2 m).const_mul (0.5 : ℝ))
    exact this.congr_deriv (by norm_num; ring)
  have hpos : m * 30 - 0.5 * m ^ 2 ≠ 0 := by nlinarith
  have hs := (hg.sqrt hpos).const_mul (1 / 2000 : ℝ)
  simp only [ex]
  convert hs using 1
  have hsq : √(m * 30 - 0.5 * m ^ 2) = √m * √(30 - 0.5 * m) := by
    rw [← Real.sqrt_mul hm0.le]; ring_nf
  rw [hsq]
  have h1 : 0 < √m := Real.sqrt_pos.2 hm0
  have h2 : 0 < √(30 - 0.5 * m) := Real.sqrt_pos.2 (by linarith)
  field_simp
  ring

/-- LS, p. 1061 for the example: satiation `v′(m̄) = 0`, so `m_f = m̄ = 30`. -/
theorem ex_vp_mf : ex.vp ex.mbar = 0 := by
  simp [ex]

/-- The example satisfies the continuity hypothesis `Regular`. -/
theorem ex_regular : ex.Regular := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ex]
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    have := ex_f_pos x hx
    simp only [ex] at this
    exact this.ne'
  · have : (fun m => m * ex.vp m) = fun m => 1 / 4000 * (30 - m) * √m / √(30 - 0.5 * m) :=
      funext ex_m_vp
    rw [this]
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun m hm => ?_
    have : ex.mbar = 30 := rfl
    rw [this] at hm
    exact (Real.sqrt_pos.2 (by linarith [hm.2])).ne'
  · simp only [ex]
    refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    have := ex_f_pos x hx
    simp only [ex] at this
    exact this.ne'
  · exact Continuous.continuousOn (by simp only [ex]; fun_prop)

end LS.CredibleGovernmentII

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Competitive equilibria, the set `Ω` and the operator `B`

LS, §§25.2.4, 25.3.3, 25.4–25.6.1, pp. 1063, 1066, 1069–1075.

A competitive equilibrium (§25.6, p. 1072) is a sequence `s t = (m_t, h_t, x_t) ∈ E` satisfying
(25.2.4) and the Euler inequality (25.2.6) (`Economy.CE`); by (25.3.1) this is
`Feas (s t) (θ(s (t + 1)))` for all `t` (`ce_iff`). `Ω` is the set of first-period `θ`'s of
competitive equilibria and `Γ(θ)` the competitive equilibria starting from `θ`.

Proved:
* `CE` is nonempty (`ce_nonempty`, with `m = 0`), and has a constant-money equilibrium with
  `h_t = 1` and interior constant real balances `v′(m) = (1 − β) u′(f(0))`
  (`ce_constant_interior`, LS p. 1072); `CE` is compact in the product topology
  (`ce_isCompact`).
* **Proposition** (p. 1072): a continuation of a competitive equilibrium is one (`ce_shift`).
* `Ω` is a nonempty compact subset of `ℝ₊` (`ce_omega_isCompact`, `ce_omega_nonempty`,
  `ce_omega_nonneg`); `Γ(θ)` is compact and nonempty iff `θ ∈ Ω` (`ce_gamma_isCompact`,
  `ce_gamma_nonempty_iff`).
* The operator `B` (p. 1074): monotone (`ce_B_mono`); **self-generation** `Q ⊆ B(Q) ⇒ B(Q) ⊆ Ω`
  (`ce_B_selfGeneration`, for every `Q`, bounded or not); **factorization** `Ω = B(Ω)`
  (`ce_B_factorization`); `Ω` is the largest fixed point (`ce_omega_largest`); `B` preserves
  compactness (`ce_B_isCompact`); the algorithm of §25.3.3: from a compact `Ω₀ ⊇ Ω` with
  `B(Ω₀) ⊆ Ω₀` (for example `θ(E)`, `ce_B_start`) the iterates decrease to `Ω`
  (`ce_B_iterate`).
* §25.6.1: `CE_π` and `CE_π⁰` are nonempty and compact (`ce_CEpi_isCompact`,
  `ce_CEpi0_isCompact`, `ce_CEpi_nonempty`), `CE_π⁰` is LS's set (`ce_CEpi0_eq`), and the
  **Remark** with its bracket corrected (`remark_25_6_1`).

Departure: compactness uses `Economy.Regular` (continuity of `m v′(m)` rather than of `v′`).
-/

namespace LS.CredibleGovernmentII

/-- Prepend `a` to the sequence `s`. -/
def ccons {α : Type*} (a : α) (s : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => s n

namespace Economy

variable (e : Economy)

/-- **Definition: CE** (LS, p. 1072): sequences `(m_t, h_t, x_t) ∈ E` satisfying (25.2.4) and the
Euler inequality (25.2.6), `m_t [u′(f(x_t)) − v′(m_t)] ≤ β u′(f(x_{t+1})) m_{t+1} h_{t+1}`, with
equality if `m_t < m̄` (output (25.2.5) is built into `f`). -/
def CE : Set (ℕ → ℝ × ℝ × ℝ) :=
  {s | ∀ t, s t ∈ e.ESet ∧ Budget (s t) ∧
    e.Euler (s t) (e.up (e.f (s (t + 1)).2.2) * (s (t + 1)).1 * (s (t + 1)).2.1)}

/-- The set `Ω` (LS, p. 1073): first-period `θ₀ = u′(f(x₀)) (m₀ + x₀)` of competitive
equilibria. -/
def Omega : Set ℝ := (fun s => e.theta (s 0)) '' e.CE

/-- **Definition** `Γ(θ)` (LS, p. 1073): the competitive equilibria with first-period `θ`. -/
def Gamma (θ : ℝ) : Set (ℕ → ℝ × ℝ × ℝ) := {s | s ∈ e.CE ∧ e.theta (s 0) = θ}

/-- The operator `B` (LS, p. 1074): `B(Q)` is the set of `θ` for which some `(m, h, x) ∈ E` and
`θ′ ∈ Q` satisfy (25.6.3)–(25.6.5). -/
def B (Q : Set ℝ) : Set ℝ := {θ | ∃ a θ', θ' ∈ Q ∧ e.Feas a θ' ∧ θ = e.theta a}

/-- `CE_π` (LS, p. 1074): the money growth sequences of competitive equilibria. -/
def CEpi : Set (ℕ → ℝ) := (fun s t => (s t).2.1) '' e.CE

/-- `CE_π⁰` (LS, p. 1075): first-period money growth rates of competitive equilibria. -/
def CEpi0 : Set ℝ := (fun s => (s 0).2.1) '' e.CE

end Economy

variable {e : Economy}

/-- LS, (25.2.6) ⇔ (25.2.8) with (25.3.1), pp. 1062–1063: `s` is a competitive equilibrium iff
`Feas (s t) (θ(s (t + 1)))` for every `t`. -/
theorem ce_iff {s : ℕ → ℝ × ℝ × ℝ} : s ∈ e.CE ↔ ∀ t, e.Feas (s t) (e.theta (s (t + 1))) := by
  constructor
  · intro h t
    obtain ⟨hE, hb, he⟩ := h t
    obtain ⟨-, hb', -⟩ := h (t + 1)
    refine ⟨hE, hb, ?_⟩
    rw [← eq_25_3_1 e hb']
    exact he
  · intro h t
    obtain ⟨hE, hb, he⟩ := h t
    obtain ⟨-, hb', -⟩ := h (t + 1)
    refine ⟨hE, hb, ?_⟩
    rw [eq_25_3_1 e hb']
    exact he

/-- **Proposition** (LS, p. 1072): a continuation of a competitive equilibrium is a competitive
equilibrium: `s ∈ CE ⇒ (s_{t+k})_t ∈ CE` for every `k`. -/
theorem ce_shift {s : ℕ → ℝ × ℝ × ℝ} (hs : s ∈ e.CE) (k : ℕ) : (fun t => s (t + k)) ∈ e.CE := by
  intro t
  have h := hs (t + k)
  rw [show t + k + 1 = t + 1 + k by omega] at h
  exact h

/-- A competitive equilibrium is a first-period outcome followed by a continuation competitive
equilibrium: if `Feas a (θ(s 0))` and `s ∈ CE` then `a` prepended to `s` is in `CE`. -/
theorem ce_cons {a : ℝ × ℝ × ℝ} {s : ℕ → ℝ × ℝ × ℝ} (ha : e.Feas a (e.theta (s 0)))
    (hs : s ∈ e.CE) : ccons a s ∈ e.CE := by
  rw [ce_iff] at hs ⊢
  intro t
  cases t with
  | zero => exact ha
  | succ n => exact hs n

/-- LS, p. 1072: `CE` is nonempty: `(m, h, x) = (0, 1, 0)` in every period is a competitive
equilibrium (for `π̲ ≤ 1 ≤ π̄`, `0 ≤ m̄`). -/
theorem ce_nonempty (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    (fun _ => ((0 : ℝ), (1 : ℝ), (0 : ℝ))) ∈ e.CE := by
  rw [ce_iff]
  intro t
  have hE : ((0 : ℝ), (1 : ℝ), (0 : ℝ)) ∈ e.ESet :=
    ⟨⟨le_rfl, hm⟩, ⟨hlo, hhi⟩, ⟨by nlinarith, by nlinarith⟩⟩
  refine ⟨hE, ?_, ?_, fun _ => ?_⟩
  · simp [Budget]
  · simp [Economy.lhs, Economy.theta]
  · simp [Economy.lhs, Economy.theta]

/-- LS, p. 1072: a competitive equilibrium with a constant money supply (`h_t = 1`), constant
price level and constant interior real balances `0 < m < m̄`, `v′(m) = (1 − β) u′(f(0))`.
Hypotheses: Chang's satiation level `m_f ≤ m̄` with `v′(m_f) = 0`, the Inada condition
`v′(m) → ∞` as `m → 0⁺`, continuity of `v′` on `(0, m_f]`, `u′(f(0)) > 0`, `0 < β < 1` and
`1 ∈ Π`. -/
theorem ce_constant_interior (hβ0 : 0 < e.β) (hβ1 : e.β < 1) (hlo : e.plo ≤ 1)
    (hhi : 1 ≤ e.phi) {mf : ℝ} (hmf0 : 0 < mf) (hmf : mf ≤ e.mbar) (hvmf : e.vp mf = 0)
    (hcont : ContinuousOn e.vp (Set.Ioc 0 mf))
    (hinada : Filter.Tendsto e.vp (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hu0 : 0 < e.up (e.f 0)) :
    ∃ m, 0 < m ∧ m < e.mbar ∧ e.vp m = (1 - e.β) * e.up (e.f 0) ∧
      (fun _ => (m, (1 : ℝ), (0 : ℝ))) ∈ e.CE := by
  set c := (1 - e.β) * e.up (e.f 0) with hc
  have hc0 : 0 < c := mul_pos (by linarith) hu0
  obtain ⟨m0, hm0c, hm0I⟩ := ((hinada.eventually (Filter.eventually_gt_atTop c)).and
    (Ioo_mem_nhdsGT hmf0)).exists
  obtain ⟨hm00, hm0f⟩ := hm0I
  obtain ⟨m, ⟨hmlo, hmhi⟩, hmv⟩ := intermediate_value_Icc' hm0f.le
    (hcont.mono fun y hy => ⟨lt_of_lt_of_le hm00 hy.1, hy.2⟩) ⟨by rw [hvmf]; exact hc0.le,
      hm0c.le⟩
  have hm0 : 0 < m := lt_of_lt_of_le hm00 hmlo
  have hmne : m ≠ mf := by
    rintro rfl; rw [hvmf] at hmv; linarith
  have hmlt : m < e.mbar := lt_of_lt_of_le (lt_of_le_of_ne hmhi hmne) hmf
  refine ⟨m, hm0, hmlt, hmv, ?_⟩
  rw [ce_iff]
  intro t
  have hE : (m, (1 : ℝ), (0 : ℝ)) ∈ e.ESet :=
    ⟨⟨hm0.le, hmlt.le⟩, ⟨hlo, hhi⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have heq : e.lhs (m, 1, 0) = e.β * e.theta (m, 1, 0) := by
    simp only [Economy.lhs, Economy.theta, add_zero]
    rw [hmv, hc]; ring
  exact ⟨hE, by simp [Budget], heq.le, fun _ => heq⟩

/-- `E` is compact. -/
theorem ce_ESet_isCompact : IsCompact e.ESet :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- `θ` is continuous on `E` (given `Regular`). -/
theorem ce_theta_continuousOn (hreg : e.Regular) : ContinuousOn e.theta e.ESet := by
  have h1 : ContinuousOn (fun a : ℝ × ℝ × ℝ => e.up (e.f a.2.2)) e.ESet :=
    hreg.1.comp continuous_snd.snd.continuousOn fun a ha => ha.2.2
  exact h1.mul (by fun_prop)

/-- The period return `u(f(x)) + v(m)` is continuous on `E` (given `Regular`). -/
theorem ce_ret_continuousOn (hreg : e.Regular) : ContinuousOn e.ret e.ESet :=
  (hreg.2.2.1.comp continuous_snd.snd.continuousOn fun _ ha => ha.2.2).add
    (hreg.2.2.2.comp continuous_fst.continuousOn fun _ ha => ha.1)

/-- The Euler left side `m [u′(f(x)) − v′(m)]` is continuous on `E` (given `Regular`). -/
theorem ce_lhs_continuousOn (hreg : e.Regular) : ContinuousOn e.lhs e.ESet := by
  have h1 : ContinuousOn (fun a : ℝ × ℝ × ℝ => a.1 * e.up (e.f a.2.2)) e.ESet :=
    continuous_fst.continuousOn.mul (hreg.1.comp continuous_snd.snd.continuousOn
      fun a ha => ha.2.2)
  have h2 : ContinuousOn (fun a : ℝ × ℝ × ℝ => a.1 * e.vp a.1) e.ESet :=
    hreg.2.1.comp continuous_fst.continuousOn fun a ha => ha.1
  have : e.lhs = fun a => a.1 * e.up (e.f a.2.2) - a.1 * e.vp a.1 := by
    funext a; simp only [Economy.lhs]; ring
  rw [this]
  exact h1.sub h2

/-- The one-period feasibility relation `{(a, θ′) | Feas a θ′}` is closed (given `Regular`):
the complementary-slackness condition "`=` if `m < m̄`" is the closed condition
`m̄ ≤ m ∨ (Euler residual) = 0`. -/
theorem ce_feas_isClosed (hreg : e.Regular) :
    IsClosed {p : (ℝ × ℝ × ℝ) × ℝ | e.Feas p.1 p.2} := by
  set K : Set ((ℝ × ℝ × ℝ) × ℝ) := e.ESet ×ˢ Set.univ with hK
  have hKc : IsClosed K := ce_ESet_isCompact.isClosed.prod isClosed_univ
  set G : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun p => e.lhs p.1 - e.β * p.2 with hG
  have hGc : ContinuousOn G K :=
    ((ce_lhs_continuousOn hreg).comp continuous_fst.continuousOn fun p hp => hp.1).sub
      (by fun_prop)
  have h1 : IsClosed (K ∩ G ⁻¹' Set.Iic 0) := hGc.preimage_isClosed_of_isClosed hKc isClosed_Iic
  have h2 : IsClosed (K ∩ G ⁻¹' {0}) :=
    hGc.preimage_isClosed_of_isClosed hKc isClosed_singleton
  have h3 : IsClosed {p : (ℝ × ℝ × ℝ) × ℝ | Budget p.1} := by
    unfold Budget; exact isClosed_eq (by fun_prop) (by fun_prop)
  have h4 : IsClosed {p : (ℝ × ℝ × ℝ) × ℝ | e.mbar ≤ p.1.1} :=
    isClosed_le continuous_const (by fun_prop)
  convert (h1.inter h3).inter (h4.union h2) using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
    Set.mem_union, Set.mem_singleton_iff, hK, Set.mem_prod, Set.mem_univ, and_true, hG]
  constructor
  · rintro ⟨hE, hb, hle, hsl⟩
    refine ⟨⟨⟨hE, by linarith⟩, hb⟩, ?_⟩
    by_cases hm : p.1.1 < e.mbar
    · exact Or.inr ⟨hE, by rw [hsl hm]; ring⟩
    · exact Or.inl (not_lt.mp hm)
  · rintro ⟨⟨⟨hE, hle⟩, hb⟩, h⟩
    refine ⟨hE, hb, by linarith, fun hm => ?_⟩
    rcases h with h | ⟨-, h⟩
    · exact absurd hm (not_lt.mpr h)
    · linarith

/-- Competitive equilibria take values in `E`. -/
theorem ce_subset_pi : e.CE ⊆ Set.univ.pi fun _ => e.ESet :=
  fun _ hs t _ => (hs t).1

/-- `CE` is closed in the product topology (given `Regular`). -/
theorem ce_isClosed (hreg : e.Regular) : IsClosed e.CE := by
  have hF := ce_feas_isClosed hreg
  have hset : e.CE = ⋂ t : ℕ, ({s : ℕ → ℝ × ℝ × ℝ | s (t + 1) ∈ e.ESet} ∩
      (fun s : ℕ → ℝ × ℝ × ℝ => (s t, e.theta (s (t + 1)))) ⁻¹'
        {p : (ℝ × ℝ × ℝ) × ℝ | e.Feas p.1 p.2}) := by
    ext s
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro hs t
      exact ⟨(hs (t + 1)).1, ce_iff.1 hs t⟩
    · intro h
      exact ce_iff.2 fun t => (h t).2
  rw [hset]
  refine isClosed_iInter fun t => ?_
  have hA : IsClosed {s : ℕ → ℝ × ℝ × ℝ | s (t + 1) ∈ e.ESet} :=
    ce_ESet_isCompact.isClosed.preimage (continuous_apply (t + 1))
  have hφ : ContinuousOn (fun s : ℕ → ℝ × ℝ × ℝ => (s t, e.theta (s (t + 1))))
      {s : ℕ → ℝ × ℝ × ℝ | s (t + 1) ∈ e.ESet} :=
    (continuous_apply t).continuousOn.prodMk
      ((ce_theta_continuousOn hreg).comp (continuous_apply (t + 1)).continuousOn fun s hs => hs)
  exact hφ.preimage_isClosed_of_isClosed hA hF

/-- LS, p. 1072 ("Chang establishes that CE is also compact"): `CE` is compact in the product
topology on `E^ℕ` (given `Regular`). -/
theorem ce_isCompact (hreg : e.Regular) : IsCompact e.CE :=
  (isCompact_univ_pi fun _ => ce_ESet_isCompact).of_isClosed_subset (ce_isClosed hreg)
    ce_subset_pi

/-- `s ↦ θ(s 0)` is continuous on `CE`. -/
theorem ce_theta0_continuousOn (hreg : e.Regular) :
    ContinuousOn (fun s : ℕ → ℝ × ℝ × ℝ => e.theta (s 0)) e.CE :=
  (ce_theta_continuousOn hreg).comp (continuous_apply 0).continuousOn fun _ hs => (hs 0).1

/-- LS, p. 1073: `Ω` is compact (given `Regular`). -/
theorem ce_omega_isCompact (hreg : e.Regular) : IsCompact e.Omega :=
  (ce_isCompact hreg).image_of_continuousOn (ce_theta0_continuousOn hreg)

/-- LS, p. 1073: `Ω` is nonempty (`0 ∈ Ω`, for `π̲ ≤ 1 ≤ π̄`, `0 ≤ m̄`). -/
theorem ce_omega_nonempty (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    (0 : ℝ) ∈ e.Omega :=
  ⟨_, ce_nonempty hlo hhi hm, by simp [Economy.theta]⟩

/-- LS, p. 1073: `Ω ⊆ ℝ₊`, when `u′ ≥ 0` on `f(X)` and `π̲ ≥ 0`
(`θ = u′(f(x)) m h ≥ 0` by (25.3.1)). -/
theorem ce_omega_nonneg (hup : ∀ x ∈ e.XSet, 0 ≤ e.up (e.f x)) (hlo : 0 ≤ e.plo) :
    ∀ θ ∈ e.Omega, 0 ≤ θ := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨⟨⟨hm0, -⟩, ⟨hh0, -⟩, hx⟩, hb, -⟩ := hs 0
  change 0 ≤ e.theta (s 0)
  rw [← eq_25_3_1 e hb]
  exact mul_nonneg (mul_nonneg (hup _ hx) hm0) (le_trans hlo hh0)

/-- `θ ∈ Ω` iff `Γ(θ)` is nonempty. -/
theorem ce_gamma_nonempty_iff (θ : ℝ) : (e.Gamma θ).Nonempty ↔ θ ∈ e.Omega := by
  constructor
  · rintro ⟨s, hs, hθ⟩; exact ⟨s, hs, hθ⟩
  · rintro ⟨s, hs, hθ⟩; exact ⟨s, hs, hθ⟩

/-- `Γ(θ)` is compact (given `Regular`). -/
theorem ce_gamma_isCompact (hreg : e.Regular) (θ : ℝ) : IsCompact (e.Gamma θ) := by
  have h : IsClosed (e.CE ∩ (fun s : ℕ → ℝ × ℝ × ℝ => e.theta (s 0)) ⁻¹' {θ}) :=
    (ce_theta0_continuousOn hreg).preimage_isClosed_of_isClosed (ce_isClosed hreg)
      isClosed_singleton
  exact (ce_isCompact hreg).of_isClosed_subset h fun s hs => hs.1

/-- **Monotonicity of `B`** (LS, p. 1074). -/
theorem ce_B_mono : Monotone e.B := by
  rintro Q Q' hQ _ ⟨a, θ', hθ', hF, rfl⟩
  exact ⟨a, θ', hQ hθ', hF, rfl⟩

/-- **Proposition (i), self-generation** (LS, p. 1074): `Q ⊆ B(Q)` implies `B(Q) ⊆ Ω`. No
boundedness of `Q` is needed: a competitive equilibrium is built by choosing, for each
`θ ∈ Q`, a first-period outcome and a continuation `θ′ ∈ Q`. -/
theorem ce_B_selfGeneration {Q : Set ℝ} (hQ : Q ⊆ e.B Q) : e.B Q ⊆ e.Omega := by
  classical
  have hQ' : ∀ θ ∈ Q, ∃ a θ', θ' ∈ Q ∧ e.Feas a θ' ∧ θ = e.theta a := hQ
  choose! act next hmem hfeas hth using hQ'
  rintro θ ⟨a0, θ1, hθ1, hF0, rfl⟩
  have hmaps : Set.MapsTo next Q Q := fun y hy => hmem y hy
  set s : ℕ → ℝ × ℝ × ℝ := ccons a0 (fun n => act (next^[n] θ1)) with hsdef
  refine ⟨s, ce_iff.2 fun t => ?_, rfl⟩
  cases t with
  | zero =>
    have : e.theta (s 1) = θ1 := by
      simp only [hsdef, ccons, Function.iterate_zero, id_eq]
      exact (hth θ1 hθ1).symm
    rw [this]
    exact hF0
  | succ n =>
    have hy : next^[n] θ1 ∈ Q := hmaps.iterate n hθ1
    have hy' : next^[n + 1] θ1 ∈ Q := hmaps.iterate (n + 1) hθ1
    have h1 : s (n + 1) = act (next^[n] θ1) := rfl
    have h2 : e.theta (s (n + 1 + 1)) = next (next^[n] θ1) := by
      have : s (n + 1 + 1) = act (next^[n + 1] θ1) := rfl
      rw [this, ← hth _ hy', Function.iterate_succ_apply']
    rw [h1, h2]
    exact hfeas _ hy

/-- LS, p. 1074: `Ω ⊆ B(Ω)` (every competitive equilibrium factors into a first-period outcome
and a continuation competitive equilibrium). -/
theorem ce_omega_subset_B : e.Omega ⊆ e.B e.Omega := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨s 0, e.theta (s 1), ⟨fun t => s (t + 1), ce_shift hs 1, rfl⟩, ce_iff.1 hs 0, rfl⟩

/-- **Proposition (ii), factorization** (LS, p. 1074): `Ω = B(Ω)`. -/
theorem ce_B_factorization : e.Omega = e.B e.Omega :=
  Set.Subset.antisymm ce_omega_subset_B (ce_B_selfGeneration ce_omega_subset_B)

/-- LS, p. 1074: `Ω` is the largest fixed point of `B`: `Ω = B(Ω)` and every `Q` with
`Q ⊆ B(Q)` (in particular every fixed point) is contained in `Ω`. -/
theorem ce_omega_largest :
    e.Omega = e.B e.Omega ∧ ∀ Q : Set ℝ, Q ⊆ e.B Q → Q ⊆ e.Omega :=
  ⟨ce_B_factorization, fun _ hQ => hQ.trans (ce_B_selfGeneration hQ)⟩

/-- The feasible pairs `(a, θ′)` with `θ(a) = θ` form a closed set (given `Regular`). -/
theorem ce_feas_theta_isClosed (hreg : e.Regular) (θ : ℝ) :
    IsClosed {p : (ℝ × ℝ × ℝ) × ℝ | e.Feas p.1 p.2 ∧ e.theta p.1 = θ} := by
  have hK : IsClosed (e.ESet ×ˢ (Set.univ : Set ℝ)) :=
    ce_ESet_isCompact.isClosed.prod isClosed_univ
  have h2 : IsClosed (e.ESet ×ˢ (Set.univ : Set ℝ) ∩
      (fun p : (ℝ × ℝ × ℝ) × ℝ => e.theta p.1) ⁻¹' {θ}) :=
    ((ce_theta_continuousOn hreg).comp continuous_fst.continuousOn
      fun p hp => hp.1).preimage_isClosed_of_isClosed hK isClosed_singleton
  convert (ce_feas_isClosed hreg).inter h2 using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
    Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1.1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩

/-- **Proposition (compactness)** (LS, p. 1074, used in §25.3.3): `B` maps compact sets to compact
sets (given `Regular`). -/
theorem ce_B_isCompact (hreg : e.Regular) {Q : Set ℝ} (hQ : IsCompact Q) :
    IsCompact (e.B Q) := by
  set T := {p : (ℝ × ℝ × ℝ) × ℝ | e.Feas p.1 p.2} ∩ (Set.univ ×ˢ Q) with hT
  have hTc : IsCompact T :=
    (ce_ESet_isCompact.prod hQ).of_isClosed_subset
      ((ce_feas_isClosed hreg).inter (isClosed_univ.prod hQ.isClosed))
      fun p hp => ⟨hp.1.1, hp.2.2⟩
  have himg : e.B Q = (fun p : (ℝ × ℝ × ℝ) × ℝ => e.theta p.1) '' T := by
    ext θ
    constructor
    · rintro ⟨a, θ', hθ', hF, rfl⟩
      exact ⟨(a, θ'), ⟨hF, Set.mem_univ _, hθ'⟩, rfl⟩
    · rintro ⟨p, ⟨hF, -, hθ'⟩, rfl⟩
      exact ⟨p.1, p.2, hθ', hF, rfl⟩
  rw [himg]
  exact hTc.image_of_continuousOn
    ((ce_theta_continuousOn hreg).comp continuous_fst.continuousOn fun p hp => hp.1.1)

/-- Nested compact sets in a Hausdorff space that are all nonempty have a common point. -/
theorem ce_nested {T : Type*} [TopologicalSpace T] [T2Space T] (K : ℕ → Set T)
    (hK : ∀ j, K (j + 1) ⊆ K j) (hc : ∀ j, IsCompact (K j)) (hne : ∀ j, (K j).Nonempty) :
    ∃ p, ∀ j, p ∈ K j := by
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK hne
    (hc 0) fun j => (hc j).isClosed
  exact ⟨p, Set.mem_iInter.1 hp⟩

/-- LS, §25.3.3, p. 1066 (the starting set): `Ω₀ = θ(E)` is compact, contains `Ω`, and
`B(Ω₀) ⊆ Ω₀` (given `Regular`). -/
theorem ce_B_start (hreg : e.Regular) :
    IsCompact (e.theta '' e.ESet) ∧ e.Omega ⊆ e.theta '' e.ESet ∧
      e.B (e.theta '' e.ESet) ⊆ e.theta '' e.ESet := by
  refine ⟨ce_ESet_isCompact.image_of_continuousOn (ce_theta_continuousOn hreg), ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact ⟨s 0, (hs 0).1, rfl⟩
  · rintro _ ⟨a, θ', -, hF, rfl⟩; exact ⟨a, hF.1, rfl⟩

/-- **The algorithm** (LS, §25.3.3, p. 1066, and p. 1074). Start from a compact `Ω₀ ⊇ Ω` with
`B(Ω₀) ⊆ Ω₀` (given `Regular`). The iterates `Ω_{j+1} = B(Ω_j)` decrease, contain `Ω`, are
compact, and `⋂_j Ω_j = Ω`. -/
theorem ce_B_iterate (hreg : e.Regular) {Q0 : Set ℝ} (hQ0 : IsCompact Q0)
    (hΩ : e.Omega ⊆ Q0) (hB : e.B Q0 ⊆ Q0) :
    (∀ j, e.B^[j + 1] Q0 ⊆ e.B^[j] Q0) ∧ (∀ j, e.Omega ⊆ e.B^[j] Q0) ∧
      (∀ j, IsCompact (e.B^[j] Q0)) ∧ ⋂ j, e.B^[j] Q0 = e.Omega := by
  have hdec : ∀ j, e.B^[j + 1] Q0 ⊆ e.B^[j] Q0 := by
    intro j
    induction j with
    | zero => simpa using hB
    | succ j ih =>
      have h := ce_B_mono (e := e) ih
      simpa only [Function.iterate_succ_apply'] using h
  have hsub : ∀ j, e.Omega ⊆ e.B^[j] Q0 := by
    intro j
    induction j with
    | zero => simpa using hΩ
    | succ j ih =>
      rw [Function.iterate_succ_apply', ce_B_factorization]
      exact ce_B_mono ih
  have hcpt : ∀ j, IsCompact (e.B^[j] Q0) := by
    intro j
    induction j with
    | zero => simpa using hQ0
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ce_B_isCompact hreg ih
  refine ⟨hdec, hsub, hcpt, Set.Subset.antisymm ?_ (Set.subset_iInter hsub)⟩
  set I := ⋂ j, e.B^[j] Q0 with hI
  suffices hSG : I ⊆ e.B I from hSG.trans (ce_B_selfGeneration hSG)
  intro θ hθ
  have hθj : ∀ j, θ ∈ e.B (e.B^[j] Q0) := fun j => by
    have := Set.mem_iInter.1 hθ (j + 1)
    rwa [Function.iterate_succ_apply'] at this
  set K : ℕ → Set ((ℝ × ℝ × ℝ) × ℝ) := fun j =>
    {p | e.Feas p.1 p.2 ∧ e.theta p.1 = θ} ∩ (e.ESet ×ˢ e.B^[j] Q0) with hK
  obtain ⟨p, hp⟩ := ce_nested K
    (fun j => Set.inter_subset_inter_right _ (Set.prod_mono le_rfl (hdec j)))
    (fun j => (ce_ESet_isCompact.prod (hcpt j)).of_isClosed_subset
      ((ce_feas_theta_isClosed hreg θ).inter
        (ce_ESet_isCompact.isClosed.prod (hcpt j).isClosed)) Set.inter_subset_right)
    (fun j => by
      obtain ⟨a, θ', hθ', hF, hth⟩ := hθj j
      exact ⟨(a, θ'), ⟨hF, hth.symm⟩, hF.1, hθ'⟩)
  exact ⟨p.1, p.2, Set.mem_iInter.2 fun j => (hp j).2.2, (hp 0).1.1, (hp 0).1.2.symm⟩

/-- `CE_π` is compact (given `Regular`). LS, p. 1074. -/
theorem ce_CEpi_isCompact (hreg : e.Regular) : IsCompact e.CEpi :=
  (ce_isCompact hreg).image (continuous_pi fun t => (continuous_apply t).snd.fst)

/-- `CE_π` is nonempty (the constant sequence `h_t = 1`). LS, p. 1074. -/
theorem ce_CEpi_nonempty (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    (fun _ => (1 : ℝ)) ∈ e.CEpi :=
  ⟨_, ce_nonempty hlo hhi hm, rfl⟩

/-- Continuations of sequences in `CE_π` are in `CE_π`. -/
theorem ce_CEpi_shift {hs : ℕ → ℝ} (h : hs ∈ e.CEpi) (k : ℕ) : (fun t => hs (t + k)) ∈ e.CEpi := by
  obtain ⟨s, hsCE, rfl⟩ := h
  exact ⟨_, ce_shift hsCE k, rfl⟩

/-- Every component of a sequence in `CE_π` is in `CE_π⁰`. -/
theorem ce_CEpi_mem_CEpi0 {hs : ℕ → ℝ} (h : hs ∈ e.CEpi) (t : ℕ) : hs t ∈ e.CEpi0 := by
  obtain ⟨s, hsCE, rfl⟩ := h
  exact ⟨_, ce_shift hsCE t, by simp⟩

/-- `CE_π⁰` as LS define it (p. 1075): `{h ∈ Π | ∃ h⃗ ∈ CE_π, h = h₀}`. -/
theorem ce_CEpi0_eq : e.CEpi0 = {h | h ∈ e.HSet ∧ ∃ hs ∈ e.CEpi, hs 0 = h} := by
  ext h
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(hs 0).1.2.1, _, ⟨s, hs, rfl⟩, rfl⟩
  · rintro ⟨-, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩

/-- `CE_π⁰` is compact (given `Regular`). -/
theorem ce_CEpi0_isCompact (hreg : e.Regular) : IsCompact e.CEpi0 :=
  (ce_isCompact hreg).image ((continuous_apply 0).snd.fst)

/-- `CE_π⁰ ⊆ Π`. -/
theorem ce_CEpi0_subset : e.CEpi0 ⊆ e.HSet := by
  rintro _ ⟨s, hs, rfl⟩; exact (hs 0).1.2.1

/-- **Remark** (LS, p. 1075), with the bracket corrected:
`CE_π⁰ = {h ∈ Π | ∃ (m, θ′) ∈ [0, m̄] × Ω, m [u′(f((h − 1) m)) − v′(m)] ≤ β θ′, with equality if
m < m̄}` (for `π̲ ≤ 1 ≤ π̄`). LS print `m u′[f((h − 1) m) − v′(m)]`. -/
theorem remark_25_6_1 (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) :
    e.CEpi0 = {h | h ∈ e.HSet ∧ ∃ m θ', m ∈ Set.Icc 0 e.mbar ∧ θ' ∈ e.Omega ∧
      m * (e.up (e.f ((h - 1) * m)) - e.vp m) ≤ e.β * θ' ∧
      (m < e.mbar → m * (e.up (e.f ((h - 1) * m)) - e.vp m) = e.β * θ')} := by
  ext h
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hE, hb, hle, hsl⟩ := ce_iff.1 hs 0
    have hx : (s 0).2.2 = ((s 0).2.1 - 1) * (s 0).1 := by unfold Budget at hb; linarith
    refine ⟨hE.2.1, (s 0).1, e.theta (s 1), hE.1, ⟨_, ce_shift hs 1, rfl⟩, ?_, ?_⟩
    · have := hle; unfold Economy.lhs at this; rwa [hx] at this
    · intro hm; have := hsl hm; unfold Economy.lhs at this; rwa [hx] at this
  · rintro ⟨hh, m, θ', hm, ⟨s', hs', rfl⟩, hle, hsl⟩
    set a : ℝ × ℝ × ℝ := (m, h, (h - 1) * m) with ha
    have hb : Budget a := by simp only [Budget, ha]; ring
    have hX : a.2.2 ∈ e.XSet := set_25_2_X e hlo hhi hm hh hb
    have hF : e.Feas a (e.theta (s' 0)) := ⟨⟨hm, hh, hX⟩, hb, hle, hsl⟩
    exact ⟨ccons a s', ce_cons hF hs', rfl⟩

end LS.CredibleGovernmentII

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Ramsey problem in recursive form

LS, §§25.3.1–25.3.2, 25.5 (items 2–3) and 25.6, pp. 1064–1065, 1070, 1072–1073.

The value of a sequence is `V(s) = ∑ β^t [u(f(x_t)) + v(m_t)]` (`Economy.V`) and the indirect
value `w(θ) = J(θ) = sup_{Γ(θ)} V` (`Economy.W`). Throughout, `0 ≤ β < 1` and `Regular`.

Proved:
* the value recursion and bounds (`ram_V_rec`, `ram_V_cons`, `ram_V_bound`), continuity of `V`
  on `E^ℕ` (`ram_V_continuousOn`) and attainment of `w(θ)` on the compact `Γ(θ)`
  (`ram_W_attained`): LS's `max` over infinite sequences exists;
* the **Bellman equation** (25.6.1)–(25.6.5) (`eq_25_6_1`) and its form (25.3.3)–(25.3.4) for the
  continuation Ramsey planner (`eq_25_3_3`); policy functions (25.3.5) (`eq_25_3_5`);
* recursive competitive equilibria (25.5.1) (`eq_25_5_1`): iterating `(h, m, x, Ψ)` on a set `T`
  gives a competitive equilibrium, and `T ⊆ Ω`;
* the Ramsey problem: its value `H` is attained (`ram_ramsey_attained`), (25.3.6)–(25.3.7)
  (`eq_25_3_6`) and (25.3.8)–(25.3.9) (`eq_25_3_8`) give it, and iterating the policy functions
  from the Ramsey planner's `(m₀, h₀, x₀, θ₁)` gives a Ramsey plan with a recursive
  representation (`ram_plan_iterate`; Chang's Proposition 3, LS footnote 5);
* the discounted telescoping lemmas used for values and one-shot deviations
  (`ram_telescope_le`, `ram_telescope_eq`).

Departure: (25.3.8) maximizes `J(θ)` over `θ = u′(f(x))(m + x)` without requiring `θ ∈ Ω`;
`J` is only defined on `Ω`, and `eq_25_3_8` adds `θ ∈ Ω`.
-/

namespace LS.CredibleGovernmentII

namespace Economy

variable (e : Economy)

/-- The value `∑_t β^t [u(f(x_t)) + v(m_t)]` of a sequence (LS (25.2.1) with `c_t = f(x_t)`). -/
noncomputable def V (s : ℕ → ℝ × ℝ × ℝ) : ℝ := ∑' t, e.β ^ t * e.ret (s t)

/-- The indirect value `w(θ) = J(θ) = sup {V(s) | s ∈ Γ(θ)}` (LS, pp. 1064, 1073). -/
noncomputable def W (θ : ℝ) : ℝ := sSup (e.V '' e.Gamma θ)

end Economy

variable {e : Economy}

/-- The period return is bounded on `E` (given `Regular`). -/
theorem ram_ret_bound (hreg : e.Regular) : ∃ M, ∀ a ∈ e.ESet, |e.ret a| ≤ M := by
  obtain ⟨C, hC⟩ := ce_ESet_isCompact.exists_bound_of_continuousOn (ce_ret_continuousOn hreg)
  exact ⟨C, fun a ha => by simpa [Real.norm_eq_abs] using hC a ha⟩

/-- A geometric bound gives summability of `β^t r_t`. -/
theorem ram_summable {β M : ℝ} {r : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hr : ∀ n, |r n| ≤ M) :
    Summable fun n => β ^ n * r n := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_left M) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ0, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hr n) (pow_nonneg hβ0 n)

/-- One-shot deviation / telescoping (inequality form). If `r_n + β w_{n+1} ≤ w_n` for all `n`
with `r`, `w` bounded and `0 ≤ β < 1`, then `∑ β^n r_n ≤ w_0`. -/
theorem ram_telescope_le {β M C : ℝ} {r w : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hr : ∀ n, |r n| ≤ M) (hw : ∀ n, |w n| ≤ C) (h : ∀ n, r n + β * w (n + 1) ≤ w n) :
    ∑' n, β ^ n * r n ≤ w 0 := by
  have hpart : ∀ N, (∑ n ∈ Finset.range N, β ^ n * r n) + β ^ N * w N ≤ w 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 := mul_le_mul_of_nonneg_left (h N) (pow_nonneg hβ0 N)
      have h2 : β ^ (N + 1) * w (N + 1) = β ^ N * (β * w (N + 1)) := by ring
      nlinarith
  have hsum := (ram_summable hβ0 hβ1 hr).hasSum.tendsto_sum_nat
  have hzero : Filter.Tendsto (fun N => β ^ N * w N) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun N => β ^ N * C) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const C
    refine squeeze_zero_norm (fun N => ?_) ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left (hw N) (pow_nonneg hβ0 N)
  have := hsum.add hzero
  rw [add_zero] at this
  exact le_of_tendsto' this hpart

/-- Telescoping (equality form): `w_n = r_n + β w_{n+1}` with `r`, `w` bounded and `0 ≤ β < 1`
gives `∑ β^n r_n = w_0`. -/
theorem ram_telescope_eq {β M C : ℝ} {r w : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hr : ∀ n, |r n| ≤ M) (hw : ∀ n, |w n| ≤ C) (h : ∀ n, w n = r n + β * w (n + 1)) :
    ∑' n, β ^ n * r n = w 0 := by
  have h1 := ram_telescope_le hβ0 hβ1 hr hw fun n => (h n).symm.le
  have h2 := ram_telescope_le (r := fun n => -r n) (w := fun n => -w n) hβ0 hβ1
    (fun n => by rw [abs_neg]; exact hr n) (fun n => by rw [abs_neg]; exact hw n)
    fun n => by have := h n; linarith
  have h3 : ∑' n, β ^ n * -r n = -∑' n, β ^ n * r n := by
    rw [← tsum_neg]; congr 1; funext n; ring
  rw [h3] at h2
  linarith

/-- Summability of the value of a sequence in `E`. -/
theorem ram_V_summable {M : ℝ} (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) {s : ℕ → ℝ × ℝ × ℝ} (hs : ∀ t, s t ∈ e.ESet) :
    Summable fun t => e.β ^ t * e.ret (s t) :=
  ram_summable hβ0 hβ1 fun t => hM _ (hs t)

/-- The value recursion `V(s) = u(f(x₀)) + v(m₀) + β V(s_{·+1})`. -/
theorem ram_V_rec {M : ℝ} (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) {s : ℕ → ℝ × ℝ × ℝ} (hs : ∀ t, s t ∈ e.ESet) :
    e.V s = e.ret (s 0) + e.β * e.V (fun t => s (t + 1)) := by
  unfold Economy.V
  rw [(ram_V_summable hβ0 hβ1 hM hs).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul, pow_succ]
  congr 1
  congr 1
  funext t
  ring

/-- The value of `a` prepended to `s` is `u(f(x)) + v(m) + β V(s)`. -/
theorem ram_V_cons {M : ℝ} (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) {a : ℝ × ℝ × ℝ} (ha : a ∈ e.ESet)
    {s : ℕ → ℝ × ℝ × ℝ} (hs : ∀ t, s t ∈ e.ESet) :
    e.V (ccons a s) = e.ret a + e.β * e.V s := by
  have hcs : ∀ t, ccons a s t ∈ e.ESet := fun t => by cases t with
    | zero => exact ha
    | succ n => exact hs n
  rw [ram_V_rec hβ0 hβ1 hM hcs]
  rfl

/-- Values of sequences in `E` are bounded by `M / (1 − β)`. -/
theorem ram_V_bound {M : ℝ} (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) {s : ℕ → ℝ × ℝ × ℝ} (hs : ∀ t, s t ∈ e.ESet) :
    |e.V s| ≤ M / (1 - e.β) := by
  have hsum := ram_V_summable hβ0 hβ1 hM hs
  have hg := (summable_geometric_of_lt_one hβ0 hβ1).mul_left M
  have hle : ∀ t, |e.β ^ t * e.ret (s t)| ≤ M * e.β ^ t := fun t => by
    rw [abs_mul, abs_pow, abs_of_nonneg hβ0, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _ (hs t)) (pow_nonneg hβ0 t)
  have h1 : |e.V s| ≤ ∑' t, M * e.β ^ t := by
    unfold Economy.V
    rw [abs_le]
    constructor
    · have := Summable.tsum_le_tsum (f := fun t => -(M * e.β ^ t))
        (g := fun t => e.β ^ t * e.ret (s t)) (fun t => by
          have := hle t; rw [abs_le] at this; linarith) hg.neg hsum
      rw [tsum_neg] at this; linarith
    · exact Summable.tsum_le_tsum (fun t => (le_abs_self _).trans (hle t)) hsum hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1] at h1
  rwa [div_eq_mul_inv]

/-- `V` is continuous on `E^ℕ` in the product topology (uniform convergence of the discounted
partial sums). -/
theorem ram_V_continuousOn (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    ContinuousOn e.V (Set.univ.pi fun _ => e.ESet) := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  refine continuousOn_tsum (u := fun n => M * e.β ^ n) (fun n => ?_)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_left M) fun n s hs => ?_
  · exact continuousOn_const.mul ((ce_ret_continuousOn hreg).comp
      (continuous_apply n).continuousOn fun s hs => hs n (Set.mem_univ n))
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ0, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _ (hs n (Set.mem_univ n))) (pow_nonneg hβ0 n)

/-- LS, p. 1073 (step 1, the `max`): for `θ ∈ Ω` the supremum `w(θ)` over `Γ(θ)` is attained. -/
theorem ram_W_attained (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {θ : ℝ}
    (hθ : θ ∈ e.Omega) :
    ∃ s ∈ e.Gamma θ, IsGreatest (e.V '' e.Gamma θ) (e.V s) ∧ e.W θ = e.V s := by
  obtain ⟨s, hs, hmax⟩ := (ce_gamma_isCompact hreg θ).exists_isMaxOn
    ((ce_gamma_nonempty_iff θ).2 hθ)
    ((ram_V_continuousOn hreg hβ0 hβ1).mono fun s hs => ce_subset_pi hs.1)
  have hG : IsGreatest (e.V '' e.Gamma θ) (e.V s) :=
    ⟨⟨s, hs, rfl⟩, by rintro _ ⟨s', hs', rfl⟩; exact hmax hs'⟩
  exact ⟨s, hs, hG, hG.csSup_eq⟩

/-- `V(s) ≤ w(θ)` for `s ∈ Γ(θ)`. -/
theorem ram_V_le_W (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {θ : ℝ}
    {s : ℕ → ℝ × ℝ × ℝ} (hs : s ∈ e.Gamma θ) : e.V s ≤ e.W θ := by
  obtain ⟨s', -, hG, hW⟩ := ram_W_attained hreg hβ0 hβ1 ⟨s, hs.1, hs.2⟩
  rw [hW]
  exact hG.2 ⟨s, hs, rfl⟩

/-- `|w(θ)| ≤ M / (1 − β)` on `Ω`. -/
theorem ram_W_bound (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {M : ℝ}
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) {θ : ℝ} (hθ : θ ∈ e.Omega) :
    |e.W θ| ≤ M / (1 - e.β) := by
  obtain ⟨s, hs, -, hW⟩ := ram_W_attained hreg hβ0 hβ1 hθ
  rw [hW]
  exact ram_V_bound hβ0 hβ1 hM fun t => (hs.1 t).1

/-- **Proposition: the Bellman equation** (25.6.1)–(25.6.5) (LS, p. 1073). For `θ ∈ Ω`,
`w(θ) = max {u(f(x)) + v(m) + β w(θ′)}` over `(m, h, x) ∈ E`, `θ′ ∈ Ω`, `θ = u′(f(x))(m + x)`,
`−x = m(1 − h)` and the Euler condition; the maximum is attained. -/
theorem eq_25_6_1 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {θ : ℝ}
    (hθ : θ ∈ e.Omega) :
    IsGreatest {y | ∃ a θ', θ' ∈ e.Omega ∧ e.Feas a θ' ∧ e.theta a = θ ∧
      y = e.ret a + e.β * e.W θ'} (e.W θ) := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  -- every candidate value is the value of a competitive equilibrium in `Γ(θ)`
  have hup : ∀ a θ', θ' ∈ e.Omega → e.Feas a θ' → e.theta a = θ →
      e.ret a + e.β * e.W θ' ≤ e.W θ := by
    intro a θ' hθ' hF hth
    obtain ⟨s', hs', -, hW'⟩ := ram_W_attained hreg hβ0 hβ1 hθ'
    have hcons : ccons a s' ∈ e.Gamma θ := ⟨ce_cons (by rw [hs'.2]; exact hF) hs'.1, hth⟩
    have := ram_V_le_W hreg hβ0 hβ1 hcons
    rwa [ram_V_cons hβ0 hβ1 hM hF.1 fun t => (hs'.1 t).1, ← hW'] at this
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, -, hW⟩ := ram_W_attained hreg hβ0 hβ1 hθ
    have hθ1 : e.theta (s 1) ∈ e.Omega := ⟨_, ce_shift hs.1 1, rfl⟩
    have hF : e.Feas (s 0) (e.theta (s 1)) := ce_iff.1 hs.1 0
    refine ⟨s 0, e.theta (s 1), hθ1, hF, hs.2, le_antisymm ?_ (hup _ _ hθ1 hF hs.2)⟩
    rw [hW, ram_V_rec hβ0 hβ1 hM fun t => (hs.1 t).1]
    have : e.V (fun t => s (t + 1)) ≤ e.W (e.theta (s 1)) :=
      ram_V_le_W hreg hβ0 hβ1 ⟨ce_shift hs.1 1, rfl⟩
    nlinarith
  · rintro _ ⟨a, θ', hθ', hF, hth, rfl⟩
    exact hup a θ' hθ' hF hth

/-- LS, (25.3.4a)–(25.3.4e), p. 1064: given (25.3.4b) `θ = u′(f(x))(m + x)`, the constraints of
the continuation Ramsey problem are those of (25.6.2)–(25.6.5). -/
theorem eq_25_3_4 (a : ℝ × ℝ × ℝ) (θ θ' : ℝ) :
    ((θ ≤ e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ' ∧
      (a.1 < e.mbar → θ = e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ')) ∧
      θ = e.up (e.f a.2.2) * (a.1 + a.2.2) ∧ Budget a ∧ a ∈ e.ESet) ↔
      (e.Feas a θ' ∧ e.theta a = θ) := by
  constructor
  · rintro ⟨h1, h2, hb, hE⟩
    have hth : e.theta a = θ := h2.symm
    refine ⟨⟨hE, hb, ?_⟩, hth⟩
    rw [eq_25_3_2_euler, hth]
    exact h1
  · rintro ⟨⟨hE, hb, heu⟩, hth⟩
    rw [eq_25_3_2_euler, hth] at heu
    exact ⟨heu, hth.symm, hb, hE⟩

/-- LS, (25.3.3)–(25.3.4), p. 1064: the continuation Ramsey planner's Bellman equation
`J(θ) = max {u(f(x)) + v(m) + β J(θ′)}` subject to (25.3.4a)–(25.3.4e), with `J = w`. -/
theorem eq_25_3_3 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {θ : ℝ}
    (hθ : θ ∈ e.Omega) :
    IsGreatest {y | ∃ a θ', (θ ≤ e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ' ∧
      (a.1 < e.mbar → θ = e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ')) ∧
      θ = e.up (e.f a.2.2) * (a.1 + a.2.2) ∧ Budget a ∧ a ∈ e.ESet ∧ θ' ∈ e.Omega ∧
      y = e.u (e.f a.2.2) + e.v a.1 + e.β * e.W θ'} (e.W θ) := by
  convert eq_25_6_1 hreg hβ0 hβ1 hθ using 1
  ext y
  constructor
  · rintro ⟨a, θ', h1, h2, hb, hE, hθ', rfl⟩
    obtain ⟨hF, hth⟩ := (eq_25_3_4 a θ θ').1 ⟨h1, h2, hb, hE⟩
    exact ⟨a, θ', hθ', hF, hth, rfl⟩
  · rintro ⟨a, θ', hθ', hF, hth, rfl⟩
    obtain ⟨h1, h2, hb, hE⟩ := (eq_25_3_4 a θ θ').2 ⟨hF, hth⟩
    exact ⟨a, θ', h1, h2, hb, hE, hθ', rfl⟩

/-- LS, (25.3.5), p. 1064: policy functions `(m, h, x)(θ)` and `θ′ = g(θ)` attaining the Bellman
equation on `Ω`. -/
theorem eq_25_3_5 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    ∃ (pol : ℝ → ℝ × ℝ × ℝ) (g : ℝ → ℝ), ∀ θ ∈ e.Omega, g θ ∈ e.Omega ∧
      e.Feas (pol θ) (g θ) ∧ e.theta (pol θ) = θ ∧
      e.W θ = e.ret (pol θ) + e.β * e.W (g θ) := by
  have h : ∀ θ ∈ e.Omega, ∃ a θ', θ' ∈ e.Omega ∧ e.Feas a θ' ∧ e.theta a = θ ∧
      e.W θ = e.ret a + e.β * e.W θ' := fun θ hθ => (eq_25_6_1 hreg hβ0 hβ1 hθ).1
  choose! pol g hg using h
  exact ⟨pol, g, hg⟩

/-- LS, (25.5.1), p. 1070: a **competitive equilibrium with a recursive representation**. If
`(h, m, x)(θ) = pol θ` and `Ψ` satisfy, for every `θ` in a set `T`, `Ψ(θ) ∈ T`, feasibility with
continuation `Ψ(θ)` and `θ(pol θ) = θ`, then a first-period `a₀` with continuation `θ₁ ∈ T`,
followed by iteration of `(pol, Ψ)` from `θ₁`, is a competitive equilibrium; and `T ⊆ Ω`
(LS: "the range and domain of `Ψ` are both `Ω`"). -/
theorem eq_25_5_1 {T : Set ℝ} {pol : ℝ → ℝ × ℝ × ℝ} {Ψ : ℝ → ℝ}
    (hT : ∀ θ ∈ T, Ψ θ ∈ T ∧ e.Feas (pol θ) (Ψ θ) ∧ e.theta (pol θ) = θ)
    {a0 : ℝ × ℝ × ℝ} {θ1 : ℝ} (hθ1 : θ1 ∈ T) (ha0 : e.Feas a0 θ1) :
    ccons a0 (fun n => pol (Ψ^[n] θ1)) ∈ e.CE ∧ T ⊆ e.Omega := by
  have hmaps : Set.MapsTo Ψ T T := fun θ hθ => (hT θ hθ).1
  refine ⟨ce_iff.2 fun t => ?_, fun θ hθ => ?_⟩
  · cases t with
    | zero =>
      change e.Feas a0 (e.theta (pol (Ψ^[0] θ1)))
      rw [Function.iterate_zero, id_eq, (hT θ1 hθ1).2.2]
      exact ha0
    | succ n =>
      change e.Feas (pol (Ψ^[n] θ1)) (e.theta (pol (Ψ^[n + 1] θ1)))
      rw [(hT _ (hmaps.iterate (n + 1) hθ1)).2.2, Function.iterate_succ_apply']
      exact (hT _ (hmaps.iterate n hθ1)).2.1
  · have hSG : T ⊆ e.B T := fun θ hθ =>
      ⟨pol θ, Ψ θ, (hT θ hθ).1, (hT θ hθ).2.1, (hT θ hθ).2.2.symm⟩
    exact ce_B_selfGeneration hSG (hSG hθ)

/-- The Ramsey problem (LS, p. 1072) has a solution: some competitive equilibrium maximizes `V`
over `CE` (for `π̲ ≤ 1 ≤ π̄`, `0 ≤ m̄`). -/
theorem ram_ramsey_attained (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    ∃ s ∈ e.CE, IsGreatest (e.V '' e.CE) (e.V s) := by
  obtain ⟨s, hs, hmax⟩ := (ce_isCompact hreg).exists_isMaxOn ⟨_, ce_nonempty hlo hhi hm⟩
    ((ram_V_continuousOn hreg hβ0 hβ1).mono ce_subset_pi)
  exact ⟨s, hs, ⟨s, hs, rfl⟩, by rintro _ ⟨s', hs', rfl⟩; exact hmax hs'⟩

/-- LS, (25.3.8)–(25.3.9), p. 1065, and step 2 on p. 1073: the Ramsey value `H` is
`max_{θ ∈ Ω} w(θ)`, equivalently the maximum of `J(θ)` over `θ = u′(f(x))(m + x)` with
`(m, h, x) ∈ E`, (25.3.7b) and `θ ∈ Ω`. -/
theorem eq_25_3_8 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {H : ℝ}
    (hH : IsGreatest (e.V '' e.CE) H) :
    IsGreatest (e.W '' e.Omega) H ∧
      IsGreatest {y | ∃ a, a ∈ e.ESet ∧ Budget a ∧ e.theta a ∈ e.Omega ∧ y = e.W (e.theta a)}
        H := by
  have h1 : IsGreatest (e.W '' e.Omega) H := by
    obtain ⟨⟨s, hs, rfl⟩, hub⟩ := hH
    refine ⟨⟨e.theta (s 0), ⟨s, hs, rfl⟩, le_antisymm ?_ (ram_V_le_W hreg hβ0 hβ1 ⟨hs, rfl⟩)⟩,
      ?_⟩
    · obtain ⟨s', hs', -, hW⟩ := ram_W_attained hreg hβ0 hβ1 ⟨s, hs, rfl⟩
      rw [hW]
      exact hub ⟨s', hs'.1, rfl⟩
    · rintro _ ⟨θ, hθ, rfl⟩
      obtain ⟨s', hs', -, hW⟩ := ram_W_attained hreg hβ0 hβ1 hθ
      rw [hW]
      exact hub ⟨s', hs'.1, rfl⟩
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨⟨θ, ⟨s, hs, rfl⟩, hθ⟩, -⟩ := h1
    exact ⟨s 0, (hs 0).1, (hs 0).2.1, ⟨s, hs, rfl⟩, hθ.symm⟩
  · rintro _ ⟨a, -, -, hθ, rfl⟩
    exact h1.2 ⟨_, hθ, rfl⟩

/-- LS, (25.3.6)–(25.3.7), p. 1065: the Ramsey value `H` is
`max {u(f(x)) + v(m) + β J(θ)}` over `(m, h, x) ∈ E`, `θ ∈ Ω`, (25.3.7a) and (25.3.7b), where
`θ` is the continuation handed to the time-1 planner. -/
theorem eq_25_3_6 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {H : ℝ}
    (hH : IsGreatest (e.V '' e.CE) H) :
    IsGreatest {y | ∃ a θ, θ ∈ e.Omega ∧ e.Feas a θ ∧ y = e.ret a + e.β * e.W θ} H := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  obtain ⟨⟨θ0, hθ0, hθ0H⟩, -⟩ := (eq_25_3_8 hreg hβ0 hβ1 hH).1
  obtain ⟨⟨a, θ', hθ', hF, -, hy⟩, -⟩ := eq_25_6_1 hreg hβ0 hβ1 hθ0
  refine ⟨⟨a, θ', hθ', hF, by rw [← hθ0H, hy]⟩, ?_⟩
  rintro _ ⟨a, θ, hθ, hF, rfl⟩
  have hmem : e.theta a ∈ e.Omega := ce_B_factorization.symm.subset ⟨a, θ, hθ, hF, rfl⟩
  exact ((eq_25_6_1 hreg hβ0 hβ1 hmem).2 ⟨a, θ, hθ, hF, rfl, rfl⟩).trans
    ((eq_25_3_8 hreg hβ0 hβ1 hH).1.2 ⟨_, hmem, rfl⟩)

/-- LS, p. 1065 and footnote 5 (Chang's Proposition 3): **a Ramsey plan with a recursive
representation**. Let `(a₀, θ₁)` attain (25.3.6) and let `(pol, g)` be policy functions (25.3.5).
Then `a₀` followed by iteration of the policies from `θ₁` is a competitive equilibrium whose
value is the Ramsey value `H`: it solves the Ramsey problem. -/
theorem ram_plan_iterate (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {H : ℝ}
    (hH : IsGreatest (e.V '' e.CE) H) {pol : ℝ → ℝ × ℝ × ℝ} {g : ℝ → ℝ}
    (hpol : ∀ θ ∈ e.Omega, g θ ∈ e.Omega ∧ e.Feas (pol θ) (g θ) ∧ e.theta (pol θ) = θ ∧
      e.W θ = e.ret (pol θ) + e.β * e.W (g θ))
    {a0 : ℝ × ℝ × ℝ} {θ1 : ℝ} (hθ1 : θ1 ∈ e.Omega) (ha0 : e.Feas a0 θ1)
    (hval : H = e.ret a0 + e.β * e.W θ1) :
    ccons a0 (fun n => pol (g^[n] θ1)) ∈ e.CE ∧ e.V (ccons a0 fun n => pol (g^[n] θ1)) = H ∧
      IsGreatest (e.V '' e.CE) (e.V (ccons a0 fun n => pol (g^[n] θ1))) := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  have hT : ∀ θ ∈ e.Omega, g θ ∈ e.Omega ∧ e.Feas (pol θ) (g θ) ∧ e.theta (pol θ) = θ :=
    fun θ hθ => ⟨(hpol θ hθ).1, (hpol θ hθ).2.1, (hpol θ hθ).2.2.1⟩
  obtain ⟨hCE, -⟩ := eq_25_5_1 hT hθ1 ha0
  suffices hV : e.V (ccons a0 fun n => pol (g^[n] θ1)) = H from ⟨hCE, hV, hV ▸ hH⟩
  have hmaps : Set.MapsTo g e.Omega e.Omega := fun θ hθ => (hpol θ hθ).1
  have htail : e.V (fun n => pol (g^[n] θ1)) = e.W θ1 := by
    unfold Economy.V
    refine ram_telescope_eq (M := M) (C := M / (1 - e.β)) (w := fun n => e.W (g^[n] θ1)) hβ0
      hβ1 (fun n => hM _ (hpol _ (hmaps.iterate n hθ1)).2.1.1)
      (fun n => ram_W_bound hreg hβ0 hβ1 hM (hmaps.iterate n hθ1)) fun n => ?_
    simp only
    rw [Function.iterate_succ_apply']
    exact (hpol _ (hmaps.iterate n hθ1)).2.2.2
  rw [ram_V_cons hβ0 hβ1 hM ha0.1 fun n => (hpol _ (hmaps.iterate n hθ1)).2.1.1, htail, hval]

end LS.CredibleGovernmentII

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Value–marginal-utility pairs and the operator `D`

LS, §25.6.2, pp. 1075–1077.

`S` is the set of pairs `(w, θ)` of values and first-period marginal utilities of money of
competitive equilibria (`Economy.S`), and `D(Z)` the pairs generated by a first period with
`h ∈ CE_π⁰` and a continuation pair in `Z` subject to (25.6.6)–(25.6.9) (`Economy.D`).
Throughout, `0 ≤ β < 1` and `Regular`; "bounded" means a bound on the `w` coordinate (LS's
`Z ⊆ W × Ω` with `W` bounded).

Proved: `D(Z)` as an image (`vs_D_eq_image`); **Proposition** (i) self-generation
(`vs_D_selfGeneration`) and (ii) factorization `S = D(S)` (`vs_D_factorization`), and `S` is the
largest bounded self-generating set (`vs_S_largest`); **Proposition** (i) monotonicity
(`vs_D_mono`) and (ii) compactness (`vs_D_isCompact`); `S` is compact and nonempty
(`vs_S_isCompact`, `vs_S_nonempty`); a pair in `S` with the highest `w` exists and is the pair of
a Ramsey plan (`vs_ramsey_point`); iterating `D` from a large compact set converges to `S`
(`vs_D_start`, `vs_D_iterate`).
-/

namespace LS.CredibleGovernmentII

namespace Economy

variable (e : Economy)

/-- The set `S` (LS, p. 1075): pairs `(w, θ)` of competitive equilibrium values and associated
initial marginal utilities of money. -/
noncomputable def S : Set (ℝ × ℝ) := (fun s => (e.V s, e.theta (s 0))) '' e.CE

/-- The operator `D` (LS, (25.6.6)–(25.6.9), p. 1076): `(w, θ) ∈ D(Z)` iff there are
`h ∈ CE_π⁰` and `(m, x, w′, θ′) ∈ [0, m̄] × X × Z` with `w = u(f(x)) + v(m) + β w′`,
`θ = u′(f(x))(m + x)`, `x = m(h − 1)` and `m(u′(f(x)) − v′(m)) ≤ β θ′`, with equality if
`m < m̄`. -/
def D (Z : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ h ∈ e.CEpi0, ∃ m x w' θ', m ∈ Set.Icc 0 e.mbar ∧ x ∈ e.XSet ∧ (w', θ') ∈ Z ∧
    p.1 = e.ret (m, h, x) + e.β * w' ∧ p.2 = e.theta (m, h, x) ∧ x = m * (h - 1) ∧
    e.Euler (m, h, x) θ'}

/-- The tuples `((m, h, x), (w′, θ′))` admissible for `D(Z)`. -/
def DT (Z : Set (ℝ × ℝ)) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
  {q | q.1.2.1 ∈ e.CEpi0 ∧ q.2 ∈ Z ∧ e.Feas q.1 q.2.2}

/-- The pair `(u(f(x)) + v(m) + β w′, θ(m, h, x))` generated by a tuple. -/
def dval (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ := (e.ret q.1 + e.β * q.2.1, e.theta q.1)

end Economy

variable {e : Economy}

/-- `D(Z)` is the image of the admissible tuples. -/
theorem vs_D_eq_image (Z : Set (ℝ × ℝ)) : e.D Z = e.dval '' e.DT Z := by
  ext p
  constructor
  · rintro ⟨h, hh, m, x, w', θ', hm, hx, hz, h1, h2, hxm, heu⟩
    have hhs : h ∈ e.HSet := ce_CEpi0_subset hh
    refine ⟨((m, h, x), (w', θ')), ⟨hh, hz, ⟨hm, hhs, hx⟩, ?_, heu⟩, ?_⟩
    · change -x = m * (1 - h); rw [hxm]; ring
    · exact Prod.ext h1.symm h2.symm
  · rintro ⟨⟨⟨m, h, x⟩, ⟨w', θ'⟩⟩, ⟨hh, hz, ⟨hm, -, hx⟩, hb, heu⟩, rfl⟩
    refine ⟨h, hh, m, x, w', θ', hm, hx, hz, rfl, rfl, ?_, heu⟩
    have : -x = m * (1 - h) := hb
    linarith

/-- **Proposition (i), monotonicity of `D`** (LS, p. 1076). -/
theorem vs_D_mono : Monotone e.D := by
  rintro Z Z' hZ _ ⟨h, hh, m, x, w', θ', hm, hx, hz, h1⟩
  exact ⟨h, hh, m, x, w', θ', hm, hx, hZ hz, h1⟩

/-- `S ⊆ D(S)`: a competitive equilibrium factors into a first period and a continuation
competitive equilibrium. -/
theorem vs_S_subset_D (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) : e.S ⊆ e.D e.S := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  rintro _ ⟨s, hs, rfl⟩
  rw [vs_D_eq_image]
  refine ⟨(s 0, (e.V fun t => s (t + 1), e.theta (s 1))),
    ⟨⟨s, hs, rfl⟩, ⟨_, ce_shift hs 1, rfl⟩, ce_iff.1 hs 0⟩, ?_⟩
  simp only [Economy.dval]
  rw [ram_V_rec hβ0 hβ1 hM fun t => (hs t).1]

/-- `D(S) ⊆ S`. -/
theorem vs_D_S_subset (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) : e.D e.S ⊆ e.S := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  rw [vs_D_eq_image]
  rintro _ ⟨⟨a, z⟩, ⟨-, ⟨s', hs', rfl⟩, hF⟩, rfl⟩
  refine ⟨ccons a s', ce_cons hF hs', ?_⟩
  simp only [Economy.dval]
  rw [ram_V_cons hβ0 hβ1 hM hF.1 fun t => (hs' t).1]
  rfl

/-- **Proposition (i), self-generation** (LS, p. 1076): if `Z` is bounded (in `w`) and
`Z ⊆ D(Z)`, then `D(Z) ⊆ S`. -/
theorem vs_D_selfGeneration (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    {Z : Set (ℝ × ℝ)} {C : ℝ} (hZb : ∀ z ∈ Z, |z.1| ≤ C) (hZ : Z ⊆ e.D Z) : e.D Z ⊆ e.S := by
  classical
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  rw [vs_D_eq_image] at hZ ⊢
  have hZ' : ∀ z ∈ Z, ∃ a z', (a, z') ∈ e.DT Z ∧ e.dval (a, z') = z := by
    intro z hz; obtain ⟨⟨a, z'⟩, h1, h2⟩ := hZ hz; exact ⟨a, z', h1, h2⟩
  choose! act next hDT hval using hZ'
  rintro _ ⟨⟨a0, z1⟩, ⟨-, hz1, hF0⟩, rfl⟩
  have hmaps : Set.MapsTo next Z Z := fun z hz => (hDT z hz).2.1
  set s : ℕ → ℝ × ℝ × ℝ := ccons a0 fun n => act (next^[n] z1) with hsdef
  have hth : ∀ z ∈ Z, e.theta (act z) = z.2 := fun z hz => congrArg Prod.snd (hval z hz)
  have hw : ∀ z ∈ Z, z.1 = e.ret (act z) + e.β * (next z).1 := fun z hz =>
    (congrArg Prod.fst (hval z hz)).symm
  have hCE : s ∈ e.CE := by
    refine ce_iff.2 fun t => ?_
    cases t with
    | zero =>
      change e.Feas a0 (e.theta (act (next^[0] z1)))
      rw [Function.iterate_zero, id_eq, hth z1 hz1]
      exact hF0
    | succ n =>
      change e.Feas (act (next^[n] z1)) (e.theta (act (next^[n + 1] z1)))
      rw [hth _ (hmaps.iterate (n + 1) hz1), Function.iterate_succ_apply']
      exact (hDT _ (hmaps.iterate n hz1)).2.2
  refine ⟨s, hCE, ?_⟩
  have htail : e.V (fun n => act (next^[n] z1)) = z1.1 := by
    unfold Economy.V
    refine ram_telescope_eq (M := M) (C := C) (w := fun n => (next^[n] z1).1) hβ0 hβ1
      (fun n => hM _ (hDT _ (hmaps.iterate n hz1)).2.2.1)
      (fun n => hZb _ (hmaps.iterate n hz1)) fun n => ?_
    simp only
    rw [Function.iterate_succ_apply']
    exact hw _ (hmaps.iterate n hz1)
  simp only [Economy.dval]
  rw [hsdef, ram_V_cons hβ0 hβ1 hM hF0.1 fun n => (hDT _ (hmaps.iterate n hz1)).2.2.1, htail]
  rfl

/-- Values in `S` are bounded by `M / (1 − β)`. -/
theorem vs_S_bound (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {M : ℝ}
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) : ∀ z ∈ e.S, |z.1| ≤ M / (1 - e.β) := by
  rintro _ ⟨s, hs, rfl⟩
  exact ram_V_bound hβ0 hβ1 hM fun t => (hs t).1

/-- **Proposition (ii), factorization** (LS, p. 1076): `S = D(S)`. -/
theorem vs_D_factorization (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    e.S = e.D e.S :=
  Set.Subset.antisymm (vs_S_subset_D hreg hβ0 hβ1) (vs_D_S_subset hreg hβ0 hβ1)

/-- LS, p. 1076: `S` is the largest fixed point of `D` among bounded sets: `S = D(S)`, `S` is
bounded, and every bounded `Z` with `Z ⊆ D(Z)` is contained in `S`. -/
theorem vs_S_largest (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    e.S = e.D e.S ∧ (∃ C, ∀ z ∈ e.S, |z.1| ≤ C) ∧
      ∀ (Z : Set (ℝ × ℝ)) (C : ℝ), (∀ z ∈ Z, |z.1| ≤ C) → Z ⊆ e.D Z → Z ⊆ e.S := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  exact ⟨vs_D_factorization hreg hβ0 hβ1, ⟨_, vs_S_bound hβ0 hβ1 hM⟩,
    fun _ _ hb hZ => hZ.trans (vs_D_selfGeneration hreg hβ0 hβ1 hb hZ)⟩

/-- LS, p. 1076: `S` is compact. -/
theorem vs_S_isCompact (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) : IsCompact e.S :=
  (ce_isCompact hreg).image_of_continuousOn
    (((ram_V_continuousOn hreg hβ0 hβ1).mono ce_subset_pi).prodMk (ce_theta0_continuousOn hreg))

/-- `S` is nonempty (for `π̲ ≤ 1 ≤ π̄`, `0 ≤ m̄`). -/
theorem vs_S_nonempty (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) : e.S.Nonempty :=
  ⟨_, _, ce_nonempty hlo hhi hm, rfl⟩

/-- LS, p. 1076: there is a pair `R = (w, θ) ∈ S` with the highest `w`; it is the pair of a
Ramsey plan (a competitive equilibrium maximizing `V`), with `θ` its initial marginal utility. -/
theorem vs_ramsey_point (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) (hlo : e.plo ≤ 1)
    (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    ∃ R ∈ e.S, IsGreatest (Prod.fst '' e.S) R.1 ∧
      ∃ s ∈ e.CE, IsGreatest (e.V '' e.CE) (e.V s) ∧ R = (e.V s, e.theta (s 0)) := by
  obtain ⟨s, hs, hG⟩ := ram_ramsey_attained hreg hβ0 hβ1 hlo hhi hm
  refine ⟨(e.V s, e.theta (s 0)), ⟨s, hs, rfl⟩, ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, ?_⟩, s, hs, hG, rfl⟩
  rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
  exact hG.2 ⟨s', hs', rfl⟩

/-- The tuples with `h ∈ CE_π⁰` that are feasible form a closed set. -/
theorem vs_DT_aux_isClosed (hreg : e.Regular) :
    IsClosed {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) | q.1.2.1 ∈ e.CEpi0 ∧ e.Feas q.1 q.2.2} :=
  ((ce_CEpi0_isCompact hreg).isClosed.preimage (by fun_prop)).inter
    ((ce_feas_isClosed hreg).preimage (by fun_prop : Continuous
      fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => (q.1, q.2.2)))

/-- `dval` is continuous on tuples whose outcome lies in `E`. -/
theorem vs_dval_continuousOn (hreg : e.Regular) :
    ContinuousOn e.dval (e.ESet ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
  (((ce_ret_continuousOn hreg).comp continuous_fst.continuousOn fun q hq => hq.1).add
    (by fun_prop)).prodMk
    ((ce_theta_continuousOn hreg).comp continuous_fst.continuousOn fun q hq => hq.1)

/-- `DT` is monotone in `Z`. -/
theorem vs_DT_mono {Z Z' : Set (ℝ × ℝ)} (h : Z ⊆ Z') : e.DT Z ⊆ e.DT Z' :=
  fun _ hq => ⟨hq.1, h hq.2.1, hq.2.2⟩

/-- For compact `Z` the admissible tuples form a compact set. -/
theorem vs_DT_isCompact (hreg : e.Regular) {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) :
    IsCompact (e.DT Z) := by
  refine (ce_ESet_isCompact.prod hZ).of_isClosed_subset ?_ fun q hq => ⟨hq.2.2.1, hq.2.1⟩
  have := (vs_DT_aux_isClosed hreg).inter (hZ.isClosed.preimage continuous_snd)
  convert this using 1
  ext q
  simp only [Economy.DT, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  tauto

/-- **Proposition (ii), compactness** (LS, p. 1076): `Z` compact implies `D(Z)` compact. -/
theorem vs_D_isCompact (hreg : e.Regular) {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) :
    IsCompact (e.D Z) := by
  rw [vs_D_eq_image]
  exact (vs_DT_isCompact hreg hZ).image_of_continuousOn
    ((vs_dval_continuousOn hreg).mono fun q hq => ⟨hq.2.2.1, Set.mem_univ _⟩)

/-- Nested compact continuation sets: if `Z_j` decrease and are compact, and for each `j` some
admissible tuple for `Z_j` lies in the closed set `P`, then some admissible tuple for `⋂_j Z_j`
lies in `P`. -/
theorem vs_DT_nested (hreg : e.Regular) {Z : ℕ → Set (ℝ × ℝ)} (hdec : ∀ j, Z (j + 1) ⊆ Z j)
    (hcpt : ∀ j, IsCompact (Z j)) {P : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ))} (hP : IsClosed P)
    (hne : ∀ j, ∃ q ∈ e.DT (Z j), q ∈ P) : ∃ q ∈ e.DT (⋂ j, Z j), q ∈ P := by
  obtain ⟨q, hq⟩ := ce_nested (fun j => e.DT (Z j) ∩ P)
    (fun j => Set.inter_subset_inter_left _ (vs_DT_mono (hdec j)))
    (fun j => (vs_DT_isCompact hreg (hcpt j)).of_isClosed_subset
      ((vs_DT_isCompact hreg (hcpt j)).isClosed.inter hP) Set.inter_subset_left)
    (fun j => by obtain ⟨q, h1, h2⟩ := hne j; exact ⟨q, h1, h2⟩)
  exact ⟨q, ⟨(hq 0).1.1, Set.mem_iInter.2 fun j => (hq j).1.2.1, (hq 0).1.2.2⟩, (hq 0).2⟩

/-- If `p ∈ D(Z_j)` for decreasing compact `Z_j`, then `p ∈ D(⋂_j Z_j)`. -/
theorem vs_D_iInter (hreg : e.Regular) {Z : ℕ → Set (ℝ × ℝ)} (hdec : ∀ j, Z (j + 1) ⊆ Z j)
    (hcpt : ∀ j, IsCompact (Z j)) {p : ℝ × ℝ} (hp : ∀ j, p ∈ e.D (Z j)) :
    p ∈ e.D (⋂ j, Z j) := by
  have hP : IsClosed {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) |
      q ∈ e.ESet ×ˢ (Set.univ : Set (ℝ × ℝ)) ∧ e.dval q = p} :=
    (vs_dval_continuousOn hreg).preimage_isClosed_of_isClosed
      (ce_ESet_isCompact.isClosed.prod isClosed_univ) (isClosed_singleton (x := p))
  obtain ⟨q, hq, -, hv⟩ := vs_DT_nested hreg hdec hcpt hP fun j => by
    have := hp j
    rw [vs_D_eq_image] at this
    obtain ⟨q, hq, hv⟩ := this
    exact ⟨q, hq, ⟨hq.2.2.1, Set.mem_univ _⟩, hv⟩
  rw [vs_D_eq_image]
  exact ⟨q, hq, hv⟩

/-- LS, p. 1076 (the starting set): with `|u(f(x)) + v(m)| ≤ M` on `E`,
`Z₀ = [−M/(1 − β), M/(1 − β)] × θ(E)` is compact, contains `S`, and `D(Z₀) ⊆ Z₀`. -/
theorem vs_D_start (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {M : ℝ}
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) :
    IsCompact (Set.Icc (-(M / (1 - e.β))) (M / (1 - e.β)) ×ˢ (e.theta '' e.ESet)) ∧
      e.S ⊆ Set.Icc (-(M / (1 - e.β))) (M / (1 - e.β)) ×ˢ (e.theta '' e.ESet) ∧
      e.D (Set.Icc (-(M / (1 - e.β))) (M / (1 - e.β)) ×ˢ (e.theta '' e.ESet)) ⊆
        Set.Icc (-(M / (1 - e.β))) (M / (1 - e.β)) ×ˢ (e.theta '' e.ESet) := by
  refine ⟨isCompact_Icc.prod (ce_B_start hreg).1, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨abs_le.1 (ram_V_bound hβ0 hβ1 hM fun t => (hs t).1), s 0, (hs 0).1, rfl⟩
  · rw [vs_D_eq_image]
    rintro _ ⟨⟨a, z⟩, ⟨-, ⟨⟨hz1, hz2⟩, -⟩, hF⟩, rfl⟩
    refine ⟨?_, a, hF.1, rfl⟩
    have hr := abs_le.1 (hM a hF.1)
    have h1b : 0 < 1 - e.β := by linarith
    have hK : M / (1 - e.β) = M + e.β * (M / (1 - e.β)) := by field_simp; ring
    simp only [Economy.dval]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hz1 hβ0]
    · nlinarith [mul_le_mul_of_nonneg_left hz2 hβ0]

/-- LS, p. 1076: **computing `S` by iterating `D`**. From a compact `Z₀ ⊇ S` with `D(Z₀) ⊆ Z₀`
(e.g. `vs_D_start`), the iterates `Z_{j+1} = D(Z_j)` decrease, contain `S`, are compact, and
`⋂_j Z_j = S`. -/
theorem vs_D_iterate (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {Z0 : Set (ℝ × ℝ)}
    (hZ0 : IsCompact Z0) (hS : e.S ⊆ Z0) (hD : e.D Z0 ⊆ Z0) :
    (∀ j, e.D^[j + 1] Z0 ⊆ e.D^[j] Z0) ∧ (∀ j, e.S ⊆ e.D^[j] Z0) ∧
      (∀ j, IsCompact (e.D^[j] Z0)) ∧ ⋂ j, e.D^[j] Z0 = e.S := by
  have hdec : ∀ j, e.D^[j + 1] Z0 ⊆ e.D^[j] Z0 := by
    intro j
    induction j with
    | zero => simpa using hD
    | succ j ih =>
      have h := vs_D_mono (e := e) ih
      simpa only [Function.iterate_succ_apply'] using h
  have hsub : ∀ j, e.S ⊆ e.D^[j] Z0 := by
    intro j
    induction j with
    | zero => simpa using hS
    | succ j ih =>
      rw [Function.iterate_succ_apply', vs_D_factorization hreg hβ0 hβ1]
      exact vs_D_mono ih
  have hcpt : ∀ j, IsCompact (e.D^[j] Z0) := by
    intro j
    induction j with
    | zero => simpa using hZ0
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact vs_D_isCompact hreg ih
  refine ⟨hdec, hsub, hcpt, Set.Subset.antisymm ?_ (Set.subset_iInter hsub)⟩
  set I := ⋂ j, e.D^[j] Z0 with hI
  obtain ⟨C, hC⟩ := hZ0.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hIb : ∀ z ∈ I, |z.1| ≤ C := fun z hz => by
    simpa [Real.norm_eq_abs] using hC z (by simpa using Set.mem_iInter.1 hz 0)
  suffices hSG : I ⊆ e.D I from hSG.trans (vs_D_selfGeneration hreg hβ0 hβ1 hIb hSG)
  intro p hp
  exact vs_D_iInter hreg (Z := fun j => e.D^[j] Z0) hdec hcpt fun j => by
    have := Set.mem_iInter.1 hp (j + 1)
    rwa [Function.iterate_succ_apply'] at this

end LS.CredibleGovernmentII

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sustainable plans and Chang's operator `D̃`

LS, §§25.5 (item 4), 25.6.1, 25.7, pp. 1070–1072, 1074–1075, 1078–1081.

Histories are lists of past inverse money growth rates, newest first. A government strategy is
`σ : List ℝ → ℝ` (`σ []` is `σ₀`), an allocation rule `α : List ℝ → ℝ × ℝ` gives `(m, x)` after
a history that includes the current action. `sact σ H` is the action sequence `σ` induces after
`H`, and `outc α H h⃗` the outcome sequence `(m_t, h_t, x_t)` of the actions `h⃗` after `H` under
`α`. Definitions: admissibility, competitiveness and optimality (LS's (i)–(iii)), a sustainable
plan (`Economy.SP`), sustainable outcomes `Θ` (`Economy.Theta`), the set `S̃` of their
`(w, θ)` pairs (`Economy.St`) and Chang's operator `D̃` (25.7.1)–(25.7.5) (`Economy.Dt`).
Throughout, `0 ≤ β < 1` and `Regular`.

Proved:
* **Remark** (p. 1078): the continuation of a sustainable plan after any history is a
  sustainable plan (`sp_continuation`); sustainable outcomes are competitive equilibria and
  `S̃ ⊆ S` (`sp_outcome_CE`, `sp_Theta_subset`, `sp_St_subset_S`).
* **(25.5.2)**, the recursive representation of a credible policy (`eq_25_5_2`): iterating
  `ĥ = h(w, θ)`, `m(h, w, θ)`, `x(h, w, θ)`, `w′ = χ(h, w, θ)`, `θ′ = Ψ(h, w, θ)` on a bounded
  set of states satisfying the one-period conditions gives a sustainable plan whose
  continuation values are the states' `w`; **footnote 8** (`footnote_25_8`): deterring
  one-period deviations deters all deviations.
* `D̃` is monotone (`sp_Dt_mono`) and `D̃(Z) ⊆ D(Z)` (`sp_Dt_subset_D`); its decomposition
  (`sp_Dt_iff`); **Proposition** (i) self-generation (`sp_Dt_selfGeneration`) and (ii)
  factorization `S̃ = D̃(S̃)` (`sp_Dt_factorization`); `S̃` the largest bounded fixed point
  (`sp_St_largest`); **Proposition** (ii) `D̃` preserves compactness (`sp_Dt_isCompact`).
* `S̃` is compact (`sp_St_isCompact`) and nonempty (`sp_St_nonempty`, an explicit sustainable
  plan with zero real balances), so a highest- and a lowest-value sustainable plan exist
  (`sp_best_worst`); iterating `D̃` from a large compact set converges to `S̃` (`sp_Dt_iterate`),
  in particular from `S` (`sp_Dt_iterate_from_S`); every pair in `S̃` is generated by a recursive
  representation (25.5.2) (`sp_recursive_representation`, p. 1081).

Correction: LS's credibility condition (p. 1071) calls the continuation value
`w_{t+1} = Ψ(h_t, w_t, θ_t)`; by (25.5.2) it is `χ(h_t, w_t, θ_t)` (`eq_25_5_2` uses `χ`).
-/

namespace LS.CredibleGovernmentII

/-- The histories `σ` generates after `H`: `H`, then `σ(H) :: H`, … (newest first). -/
def spath (σ : List ℝ → ℝ) (H : List ℝ) : ℕ → List ℝ
  | 0 => H
  | n + 1 => σ (spath σ H n) :: spath σ H n

/-- The action sequence `σ` induces after the history `H`. -/
def sact (σ : List ℝ → ℝ) (H : List ℝ) (n : ℕ) : ℝ := σ (spath σ H n)

/-- The histories generated by an action sequence `h⃗` after `H`. -/
def hhist (H : List ℝ) (hs : ℕ → ℝ) : ℕ → List ℝ
  | 0 => H
  | n + 1 => hs n :: hhist H hs n

/-- The outcome `(m_t, h_t, x_t)` of the actions `h⃗` after `H` under the allocation rule `α`. -/
def outc (α : List ℝ → ℝ × ℝ) (H : List ℝ) (hs : ℕ → ℝ) (n : ℕ) : ℝ × ℝ × ℝ :=
  ((α (hhist H hs (n + 1))).1, hs n, (α (hhist H hs (n + 1))).2)

namespace Economy

variable (e : Economy)

/-- **Definition** (LS, p. 1074): `σ` is admissible if after every history the continuation of
money growth rates it implies is in `CE_π`. -/
def Admissible (σ : List ℝ → ℝ) : Prop := ∀ H, sact σ H ∈ e.CEpi

/-- **Definition** (LS, p. 1075): `α` is competitive given `σ` if after every history `H` and every
`h ∈ CE_π⁰`, the action `h` followed by the continuation of `σ`, with allocations from `α`, is a
competitive equilibrium. -/
def Competitive (σ : List ℝ → ℝ) (α : List ℝ → ℝ × ℝ) : Prop :=
  ∀ H, ∀ h ∈ e.CEpi0, outc α H (ccons h (sact σ (h :: H))) ∈ e.CE

/-- Condition (iii) of a sustainable plan (LS, p. 1078): after every history, the sequence `σ`
induces maximizes (25.2.1) over `CE_π` given `α`. -/
def Optimal (σ : List ℝ → ℝ) (α : List ℝ → ℝ × ℝ) : Prop :=
  ∀ H, ∀ hs ∈ e.CEpi, e.V (outc α H hs) ≤ e.V (outc α H (sact σ H))

/-- **Definition: sustainable plan** (LS, p. 1078): (i) admissible, (ii) competitive,
(iii) optimal after every history. -/
def SP (σ : List ℝ → ℝ) (α : List ℝ → ℝ × ℝ) : Prop :=
  e.Admissible σ ∧ e.Competitive σ α ∧ e.Optimal σ α

/-- **Definition** `Θ` (LS, p. 1078): sustainable outcomes. -/
def Theta : Set (ℕ → ℝ × ℝ × ℝ) := {s | ∃ σ α, e.SP σ α ∧ s = outc α [] (sact σ [])}

/-- The set `S̃` (LS, p. 1079): `(w, θ)` pairs of sustainable outcomes. -/
noncomputable def St : Set (ℝ × ℝ) := (fun s => (e.V s, e.theta (s 0))) '' e.Theta

/-- Chang's operator `D̃` (LS, (25.7.1)–(25.7.5), pp. 1079–1080): `(w, θ) ∈ D̃(Z)` iff there are
`ĥ ∈ CE_π⁰` and, for each `h ∈ CE_π⁰`, `(m(h), x(h), w′(h), θ′(h)) ∈ [0, m̄] × X × Z` with
`w = u(f(x(ĥ))) + v(m(ĥ)) + β w′(ĥ)`, `θ = u′(f(x(ĥ)))(m(ĥ) + x(ĥ))`, and for all `h ∈ CE_π⁰`
the incentive constraint `w ≥ u(f(x(h))) + v(m(h)) + β w′(h)`, `x(h) = m(h)(h − 1)` and the
Euler condition with `θ′(h)`. -/
def Dt (Z : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ hh ∈ e.CEpi0, ∃ mm xx ww tt : ℝ → ℝ,
    (∀ h ∈ e.CEpi0, mm h ∈ Set.Icc 0 e.mbar ∧ xx h ∈ e.XSet ∧ (ww h, tt h) ∈ Z ∧
      e.ret (mm h, h, xx h) + e.β * ww h ≤ p.1 ∧ xx h = mm h * (h - 1) ∧
      e.Euler (mm h, h, xx h) (tt h)) ∧
    p.1 = e.ret (mm hh, hh, xx hh) + e.β * ww hh ∧ p.2 = e.theta (mm hh, hh, xx hh)}

end Economy

/-- The state reached after a history in the recursive representation (25.5.2):
`(w, θ) ↦ (χ(h, w, θ), Ψ(h, w, θ))` after action `h`. -/
def rstate (z0 : ℝ × ℝ) (chi Psi : ℝ → ℝ × ℝ → ℝ) : List ℝ → ℝ × ℝ
  | [] => z0
  | h :: H => (chi h (rstate z0 chi Psi H), Psi h (rstate z0 chi Psi H))

/-- The strategy of the recursive representation (25.5.2): `ĥ = h(w, θ)` at the current state. -/
def rsigma (hfn : ℝ × ℝ → ℝ) (z0 : ℝ × ℝ) (chi Psi : ℝ → ℝ × ℝ → ℝ) (H : List ℝ) : ℝ :=
  hfn (rstate z0 chi Psi H)

/-- The allocation rule of (25.5.2): `(m(h, w, θ), x(h, w, θ))` after action `h`. -/
def ralpha (mfn xfn : ℝ → ℝ × ℝ → ℝ) (z0 : ℝ × ℝ) (chi Psi : ℝ → ℝ × ℝ → ℝ) :
    List ℝ → ℝ × ℝ
  | [] => (0, 0)
  | h :: H => (mfn h (rstate z0 chi Psi H), xfn h (rstate z0 chi Psi H))

variable {e : Economy}

/-- The histories of `σ` are those generated by its action sequence. -/
theorem sp_spath_eq (σ : List ℝ → ℝ) (H : List ℝ) (n : ℕ) :
    hhist H (sact σ H) n = spath σ H n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [hhist, spath, sact, ih]

/-- Histories after prepending an action. -/
theorem sp_hhist_cons (H : List ℝ) (h : ℝ) (hs : ℕ → ℝ) (n : ℕ) :
    hhist H (ccons h hs) (n + 1) = hhist (h :: H) hs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ccons h hs (n + 1) :: hhist H (ccons h hs) (n + 1) = hs n :: hhist (h :: H) hs n
    rw [ih]; rfl

/-- The action sequence of `σ` after `H` is `σ(H)` followed by its sequence after `σ(H) :: H`. -/
theorem sp_sact_cons (σ : List ℝ → ℝ) (H : List ℝ) :
    sact σ H = ccons (σ H) (sact σ (σ H :: H)) := by
  have hp : ∀ n, spath σ H (n + 1) = spath σ (σ H :: H) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change σ (spath σ H (n + 1)) :: spath σ H (n + 1) = _
      rw [ih]; rfl
  funext n
  cases n with
  | zero => rfl
  | succ n => exact congrArg σ (hp n)

/-- The outcome of `h` followed by `h⃗` is the first-period outcome followed by the outcome of `h⃗`
after `h :: H`. -/
theorem sp_outc_cons (α : List ℝ → ℝ × ℝ) (H : List ℝ) (h : ℝ) (hs : ℕ → ℝ) :
    outc α H (ccons h hs) = ccons ((α (h :: H)).1, h, (α (h :: H)).2) (outc α (h :: H) hs) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change ((α (hhist H (ccons h hs) (n + 1 + 1))).1, hs n,
      (α (hhist H (ccons h hs) (n + 1 + 1))).2) = outc α (h :: H) hs n
    rw [sp_hhist_cons]
    rfl

/-- Histories of an action sequence after `H ++ G`. -/
theorem sp_hhist_append (H G : List ℝ) (hs : ℕ → ℝ) (n : ℕ) :
    hhist H hs n ++ G = hhist (H ++ G) hs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change hs n :: hhist H hs n ++ G = hs n :: hhist (H ++ G) hs n
    rw [List.cons_append, ih]

/-- The continuation strategy after `G` generates the actions of `σ` after `H ++ G`. -/
theorem sp_sact_append (σ : List ℝ → ℝ) (H G : List ℝ) :
    sact (fun K => σ (K ++ G)) H = sact σ (H ++ G) := by
  have hp : ∀ n, spath (fun K => σ (K ++ G)) H n ++ G = spath σ (H ++ G) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change σ (spath (fun K => σ (K ++ G)) H n ++ G) :: spath (fun K => σ (K ++ G)) H n ++ G =
        σ (spath σ (H ++ G) n) :: spath σ (H ++ G) n
      rw [List.cons_append, ih]
  funext n
  exact congrArg σ (hp n)

/-- The continuation allocation rule after `G` gives the outcomes of `α` after `H ++ G`. -/
theorem sp_outc_append (α : List ℝ → ℝ × ℝ) (H G : List ℝ) (hs : ℕ → ℝ) :
    outc (fun K => α (K ++ G)) H hs = outc α (H ++ G) hs := by
  funext n
  simp only [outc, sp_hhist_append]

/-- **Remark** (LS, p. 1078): given any history `G`, the continuation of a sustainable plan is a
sustainable plan. -/
theorem sp_continuation {σ : List ℝ → ℝ} {α : List ℝ → ℝ × ℝ} (h : e.SP σ α) (G : List ℝ) :
    e.SP (fun K => σ (K ++ G)) (fun K => α (K ++ G)) := by
  obtain ⟨hadm, hcomp, hopt⟩ := h
  refine ⟨fun H => ?_, fun H k hk => ?_, fun H hs hhs => ?_⟩
  · rw [sp_sact_append]; exact hadm _
  · rw [sp_sact_append, sp_outc_append]; exact hcomp (H ++ G) k hk
  · rw [sp_sact_append, sp_outc_append, sp_outc_append]; exact hopt (H ++ G) hs hhs

/-- The action sequence of `σ` paired with its outcome: the middle coordinates of `outc α H h⃗`
are `h⃗`. -/
theorem sp_outc_h (α : List ℝ → ℝ × ℝ) (H : List ℝ) (hs : ℕ → ℝ) :
    (fun t => (outc α H hs t).2.1) = hs := rfl

/-- The outcome of a sustainable plan after any history is a competitive equilibrium. -/
theorem sp_outcome_CE {σ : List ℝ → ℝ} {α : List ℝ → ℝ × ℝ} (h : e.SP σ α) (H : List ℝ) :
    outc α H (sact σ H) ∈ e.CE := by
  have h0 : σ H ∈ e.CEpi0 := ce_CEpi_mem_CEpi0 (h.1 H) 0
  have := h.2.1 H (σ H) h0
  rwa [← sp_sact_cons] at this

/-- LS, p. 1078: sustainable outcomes are competitive equilibria, `Θ ⊆ CE`. -/
theorem sp_Theta_subset : e.Theta ⊆ e.CE := by
  rintro _ ⟨σ, α, h, rfl⟩
  exact sp_outcome_CE h []

/-- `S̃ ⊆ S`. -/
theorem sp_St_subset_S : e.St ⊆ e.S := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, sp_Theta_subset hs, rfl⟩

/-- `D̃(Z) ⊆ D(Z)`: `D̃` adds the incentive constraint (25.7.3) to `D` (LS, p. 1080). -/
theorem sp_Dt_subset_D (Z : Set (ℝ × ℝ)) : e.Dt Z ⊆ e.D Z := by
  rintro p ⟨hh, hhh, mm, xx, ww, tt, hall, h1, h2⟩
  obtain ⟨hm, hx, hz, -, hxm, heu⟩ := hall hh hhh
  exact ⟨hh, hhh, mm hh, xx hh, ww hh, tt hh, hm, hx, hz, h1, h2, hxm, heu⟩

/-- **Proposition (i), monotonicity of `D̃`** (LS, p. 1080). -/
theorem sp_Dt_mono : Monotone e.Dt := by
  rintro Z Z' hZ p ⟨hh, hhh, mm, xx, ww, tt, hall, h1, h2⟩
  refine ⟨hh, hhh, mm, xx, ww, tt, fun h hh' => ?_, h1, h2⟩
  obtain ⟨a, b, c, d⟩ := hall h hh'
  exact ⟨a, b, hZ c, d⟩

/-- **Footnote 8** (LS, p. 1071): in the recursive representation (25.5.2), deterring one-period
deviations deters all deviations. If at every state in a `w`-bounded set `T` the one-period
incentive constraint `u(f(x(h))) + v(m(h)) + β χ(h, w, θ) ≤ w` holds for all `h ∈ CE_π⁰`, then
every action sequence in `CE_π⁰` (deviating at any number of dates) has value at most the current
state's `w`. -/
theorem footnote_25_8 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {T : Set (ℝ × ℝ)}
    {C : ℝ} {z0 : ℝ × ℝ} {mfn xfn chi Psi : ℝ → ℝ × ℝ → ℝ}
    (hT : ∀ z ∈ T, ∀ h, (chi h z, Psi h z) ∈ T) (hTb : ∀ z ∈ T, |z.1| ≤ C) (hz0 : z0 ∈ T)
    (hdev : ∀ z ∈ T, ∀ h ∈ e.CEpi0, mfn h z ∈ Set.Icc 0 e.mbar ∧ xfn h z ∈ e.XSet ∧
      e.ret (mfn h z, h, xfn h z) + e.β * chi h z ≤ z.1)
    (H : List ℝ) {hs : ℕ → ℝ} (hhs : ∀ n, hs n ∈ e.CEpi0) :
    (∀ n, outc (ralpha mfn xfn z0 chi Psi) H hs n ∈ e.ESet) ∧
      e.V (outc (ralpha mfn xfn z0 chi Psi) H hs) ≤ (rstate z0 chi Psi H).1 := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  have hmem : ∀ K, rstate z0 chi Psi K ∈ T := by
    intro K
    induction K with
    | nil => exact hz0
    | cons h K ih => exact hT _ ih h
  set yy : ℕ → ℝ × ℝ := fun n => rstate z0 chi Psi (hhist H hs n) with hyy
  have hout : ∀ n, outc (ralpha mfn xfn z0 chi Psi) H hs n =
      (mfn (hs n) (yy n), hs n, xfn (hs n) (yy n)) := fun n => rfl
  have hE : ∀ n, outc (ralpha mfn xfn z0 chi Psi) H hs n ∈ e.ESet := fun n => by
    rw [hout]
    obtain ⟨hm, hx, -⟩ := hdev _ (hmem _) _ (hhs n)
    exact ⟨hm, ce_CEpi0_subset (hhs n), hx⟩
  refine ⟨hE, ?_⟩
  unfold Economy.V
  refine ram_telescope_le (M := M) (C := C) (w := fun n => (yy n).1) hβ0 hβ1
    (fun n => hM _ (hE n)) (fun n => hTb _ (hmem _)) fun n => ?_
  rw [hout]
  exact (hdev _ (hmem _) _ (hhs n)).2.2

/-- **(25.5.2)** (LS, pp. 1071, 1081): **the recursive representation of a credible government
policy**. Let `T` be a `w`-bounded set of states `(w, θ)` closed under
`(w, θ) ↦ (χ(h, w, θ), Ψ(h, w, θ))`, and suppose at every state: `ĥ = h(w, θ) ∈ CE_π⁰`; for every
`h ∈ CE_π⁰`, `m(h, w, θ) ∈ [0, m̄]`, `x(h, w, θ) ∈ X`, the incentive constraint
`u(f(x)) + v(m) + β χ ≤ w`, `x = m(h − 1)` and the Euler condition with `Ψ`; and at `ĥ`,
`w = u(f(x)) + v(m) + β χ` and `θ = u′(f(x))(m + x)`. Then iterating these functions from
`z₀ ∈ T` is a sustainable plan whose outcome has value `w₀` and marginal utility `θ₀`, and after
every history the continuation value is the state's `w` (the continuation value is `χ`). -/
theorem eq_25_5_2 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {T : Set (ℝ × ℝ)}
    {C : ℝ} {z0 : ℝ × ℝ} {hfn : ℝ × ℝ → ℝ} {mfn xfn chi Psi : ℝ → ℝ × ℝ → ℝ}
    (hT : ∀ z ∈ T, ∀ h, (chi h z, Psi h z) ∈ T) (hTb : ∀ z ∈ T, |z.1| ≤ C) (hz0 : z0 ∈ T)
    (hh : ∀ z ∈ T, hfn z ∈ e.CEpi0)
    (hdev : ∀ z ∈ T, ∀ h ∈ e.CEpi0, mfn h z ∈ Set.Icc 0 e.mbar ∧ xfn h z ∈ e.XSet ∧
      e.ret (mfn h z, h, xfn h z) + e.β * chi h z ≤ z.1 ∧ xfn h z = mfn h z * (h - 1) ∧
      e.Euler (mfn h z, h, xfn h z) (Psi h z))
    (hadh : ∀ z ∈ T, z.1 = e.ret (mfn (hfn z) z, hfn z, xfn (hfn z) z) + e.β * chi (hfn z) z ∧
      z.2 = e.theta (mfn (hfn z) z, hfn z, xfn (hfn z) z)) :
    e.SP (rsigma hfn z0 chi Psi) (ralpha mfn xfn z0 chi Psi) ∧
      (∀ H, e.V (outc (ralpha mfn xfn z0 chi Psi) H (sact (rsigma hfn z0 chi Psi) H)) =
        (rstate z0 chi Psi H).1) ∧
      e.V (outc (ralpha mfn xfn z0 chi Psi) [] (sact (rsigma hfn z0 chi Psi) [])) = z0.1 ∧
      e.theta (outc (ralpha mfn xfn z0 chi Psi) [] (sact (rsigma hfn z0 chi Psi) []) 0) =
        z0.2 := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  set σ := rsigma hfn z0 chi Psi with hσ
  set α := ralpha mfn xfn z0 chi Psi with hα
  have hmem : ∀ K, rstate z0 chi Psi K ∈ T := by
    intro K
    induction K with
    | nil => exact hz0
    | cons h K ih => exact hT _ ih h
  -- claim A: the path of `σ` after any history
  have hA : ∀ H, outc α H (sact σ H) ∈ e.CE ∧
      e.V (outc α H (sact σ H)) = (rstate z0 chi Psi H).1 ∧
      e.theta (outc α H (sact σ H) 0) = (rstate z0 chi Psi H).2 := by
    intro H
    set zz : ℕ → ℝ × ℝ := fun n => rstate z0 chi Psi (spath σ H n) with hzz
    have hzzT : ∀ n, zz n ∈ T := fun n => hmem _
    have hout : ∀ n, outc α H (sact σ H) n =
        (mfn (hfn (zz n)) (zz n), hfn (zz n), xfn (hfn (zz n)) (zz n)) := by
      intro n
      simp only [outc, sp_spath_eq]
      rfl
    have hnext : ∀ n, zz (n + 1) = (chi (hfn (zz n)) (zz n), Psi (hfn (zz n)) (zz n)) :=
      fun n => rfl
    have hE : ∀ n, outc α H (sact σ H) n ∈ e.ESet := fun n => by
      rw [hout]
      obtain ⟨hm, hx, -⟩ := hdev _ (hzzT n) _ (hh _ (hzzT n))
      exact ⟨hm, ce_CEpi0_subset (hh _ (hzzT n)), hx⟩
    have hth : ∀ n, e.theta (outc α H (sact σ H) n) = (zz n).2 := fun n => by
      rw [hout]; exact ((hadh _ (hzzT n)).2).symm
    refine ⟨ce_iff.2 fun n => ?_, ?_, hth 0⟩
    · obtain ⟨-, -, -, hxm, heu⟩ := hdev _ (hzzT n) _ (hh _ (hzzT n))
      refine ⟨hE n, ?_, ?_⟩
      · rw [hout]; change -_ = _ * (1 - _); rw [hxm]; ring
      · rw [hth (n + 1), hnext, hout]; exact heu
    · unfold Economy.V
      refine ram_telescope_eq (M := M) (C := C) (w := fun n => (zz n).1) hβ0 hβ1
        (fun n => hM _ (hE n)) (fun n => hTb _ (hzzT n)) fun n => ?_
      rw [hout, hnext]
      exact (hadh _ (hzzT n)).1
  have hdev' : ∀ z ∈ T, ∀ h ∈ e.CEpi0, mfn h z ∈ Set.Icc 0 e.mbar ∧ xfn h z ∈ e.XSet ∧
      e.ret (mfn h z, h, xfn h z) + e.β * chi h z ≤ z.1 := fun z hz h hh' =>
    ⟨(hdev z hz h hh').1, (hdev z hz h hh').2.1, (hdev z hz h hh').2.2.1⟩
  refine ⟨⟨fun H => ⟨_, (hA H).1, sp_outc_h α H _⟩, fun H h hh' => ?_, fun H hs hhs => ?_⟩,
    fun H => (hA H).2.1, (hA []).2.1, (hA []).2.2⟩
  · rw [sp_outc_cons]
    refine ce_cons ?_ (hA (h :: H)).1
    obtain ⟨hm, hx, -, hxm, heu⟩ := hdev _ (hmem H) h hh'
    refine ⟨⟨hm, ce_CEpi0_subset hh', hx⟩, ?_, ?_⟩
    · change -xfn h (rstate z0 chi Psi H) = mfn h (rstate z0 chi Psi H) * (1 - h)
      rw [hxm]; ring
    · rw [(hA (h :: H)).2.2]; exact heu
  · rw [(hA H).2.1]
    exact (footnote_25_8 hreg hβ0 hβ1 hT hTb hz0 hdev' H
      fun n => ce_CEpi_mem_CEpi0 hhs n).2

/-- **Proposition (i), self-generation for `D̃`** (LS, p. 1080): if `Z` is bounded (in `w`) and
`Z ⊆ D̃(Z)`, then `D̃(Z) ⊆ S̃`. The plan is the recursive representation (25.5.2) on the states
`D̃(Z)`, with the state kept unchanged after actions outside `CE_π⁰`. -/
theorem sp_Dt_selfGeneration (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    {Z : Set (ℝ × ℝ)} {C : ℝ} (hZb : ∀ z ∈ Z, |z.1| ≤ C) (hZ : Z ⊆ e.Dt Z) :
    e.Dt Z ⊆ e.St := by
  classical
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  have hD : ∀ z ∈ e.Dt Z, ∃ hh ∈ e.CEpi0, ∃ mm xx ww tt : ℝ → ℝ,
      (∀ h ∈ e.CEpi0, mm h ∈ Set.Icc 0 e.mbar ∧ xx h ∈ e.XSet ∧ (ww h, tt h) ∈ Z ∧
        e.ret (mm h, h, xx h) + e.β * ww h ≤ z.1 ∧ xx h = mm h * (h - 1) ∧
        e.Euler (mm h, h, xx h) (tt h)) ∧
      z.1 = e.ret (mm hh, hh, xx hh) + e.β * ww hh ∧ z.2 = e.theta (mm hh, hh, xx hh) :=
    fun z hz => hz
  choose! hfn hhfn mm xx ww tt hall hw hth using hD
  set chi : ℝ → ℝ × ℝ → ℝ := fun h z => if h ∈ e.CEpi0 then ww z h else z.1 with hchi
  set Psi : ℝ → ℝ × ℝ → ℝ := fun h z => if h ∈ e.CEpi0 then tt z h else z.2 with hPsi
  have hT : ∀ z ∈ e.Dt Z, ∀ h, (chi h z, Psi h z) ∈ e.Dt Z := by
    intro z hz h
    by_cases hh : h ∈ e.CEpi0
    · simp only [hchi, hPsi, hh, ↓reduceIte]
      exact hZ (hall z hz h hh).2.2.1
    · simp only [hchi, hPsi, hh, ↓reduceIte]
      exact hz
  have hTb : ∀ z ∈ e.Dt Z, |z.1| ≤ M + e.β * C := by
    intro z hz
    rw [hw z hz]
    have h1 := hM (mm z (hfn z), hfn z, xx z (hfn z)) ⟨(hall z hz _ (hhfn z hz)).1,
      ce_CEpi0_subset (hhfn z hz),
      (hall z hz _ (hhfn z hz)).2.1⟩
    have h2 := hZb _ (hall z hz _ (hhfn z hz)).2.2.1
    calc |e.ret _ + e.β * ww z (hfn z)| ≤ |e.ret _| + |e.β * ww z (hfn z)| := abs_add_le _ _
      _ ≤ M + e.β * C := by
        rw [abs_mul, abs_of_nonneg hβ0]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hβ0)
  intro p hp
  obtain ⟨hSP, -, hV, hθ⟩ := eq_25_5_2 (z0 := p) (hfn := hfn) (mfn := fun h z => mm z h)
    (xfn := fun h z => xx z h) (chi := chi) (Psi := Psi) hreg hβ0 hβ1 hT hTb hp hhfn
    (fun z hz h hh => by
      obtain ⟨a, b, -, d, f, g⟩ := hall z hz h hh
      simp only [hchi, hPsi, hh, ↓reduceIte]
      exact ⟨a, b, d, f, g⟩)
    (fun z hz => by
      simp only [hchi, hhfn z hz, ↓reduceIte]
      exact ⟨hw z hz, hth z hz⟩)
  exact ⟨_, ⟨_, _, hSP, rfl⟩, Prod.ext hV hθ⟩

/-- `S̃ ⊆ D̃(S̃)` (LS, p. 1080): a sustainable plan factors into its first period and the
continuation sustainable plans after each first-period action. -/
theorem sp_St_subset_Dt (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    e.St ⊆ e.Dt e.St := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  rintro _ ⟨_, ⟨σ, α, hSP, rfl⟩, rfl⟩
  obtain ⟨hadm, hcomp, hopt⟩ := hSP
  set cont : ℝ → ℕ → ℝ × ℝ × ℝ := fun h => outc α [h] (sact σ [h]) with hcont
  have hfirst : ∀ h ∈ e.CEpi0, ccons ((α [h]).1, h, (α [h]).2) (cont h) ∈ e.CE := by
    intro h hh
    have := hcomp [] h hh
    rwa [sp_outc_cons] at this
  have hcontSt : ∀ h, (e.V (cont h), e.theta (cont h 0)) ∈ e.St := by
    intro h
    have hSP' := sp_continuation ⟨hadm, hcomp, hopt⟩ [h]
    refine ⟨outc (fun K => α (K ++ [h])) [] (sact (fun K => σ (K ++ [h])) []),
      ⟨_, _, hSP', rfl⟩, ?_⟩
    rw [sp_sact_append, sp_outc_append]
    rfl
  have hVc : ∀ h ∈ e.CEpi0, e.V (ccons ((α [h]).1, h, (α [h]).2) (cont h)) =
      e.ret ((α [h]).1, h, (α [h]).2) + e.β * e.V (cont h) := fun h hh =>
    ram_V_cons hβ0 hβ1 hM ((hfirst h hh) 0).1 fun t => ((hfirst h hh) (t + 1)).1
  have h0 : σ [] ∈ e.CEpi0 := ce_CEpi_mem_CEpi0 (hadm []) 0
  have hs : outc α [] (sact σ []) = ccons ((α [σ []]).1, σ [], (α [σ []]).2) (cont (σ [])) := by
    rw [sp_sact_cons, sp_outc_cons]
  refine ⟨σ [], h0, fun h => (α [h]).1, fun h => (α [h]).2, fun h => e.V (cont h),
    fun h => e.theta (cont h 0), fun h hh => ?_, ?_, ?_⟩
  · obtain ⟨⟨hm, -, hx⟩, hb, heu⟩ := ce_iff.1 (hfirst h hh) 0
    refine ⟨hm, hx, hcontSt h, ?_, ?_, heu⟩
    · rw [← hVc h hh]
      have hin : ccons h (sact σ [h]) ∈ e.CEpi := by
        refine ⟨_, hcomp [] h hh, ?_⟩
        exact sp_outc_h α [] _
      have := hopt [] _ hin
      rwa [sp_outc_cons] at this
    · have : -(α [h]).2 = (α [h]).1 * (1 - h) := hb
      dsimp only; linarith
  · simp only
    rw [hs, hVc _ h0]
  · simp only
    rw [hs]
    rfl

/-- Values in `S̃` are bounded. -/
theorem sp_St_bound (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {M : ℝ}
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) : ∀ z ∈ e.St, |z.1| ≤ M / (1 - e.β) :=
  fun z hz => vs_S_bound hβ0 hβ1 hM z (sp_St_subset_S hz)

/-- **Proposition (ii), factorization for `D̃`** (LS, p. 1080): `S̃ = D̃(S̃)`. -/
theorem sp_Dt_factorization (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    e.St = e.Dt e.St := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  have h := sp_St_subset_Dt hreg hβ0 hβ1
  exact Set.Subset.antisymm h (sp_Dt_selfGeneration hreg hβ0 hβ1 (sp_St_bound hβ0 hβ1 hM) h)

/-- LS, p. 1080: `S̃` is the largest bounded fixed point of `D̃`. -/
theorem sp_St_largest (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    e.St = e.Dt e.St ∧ (∃ C, ∀ z ∈ e.St, |z.1| ≤ C) ∧
      ∀ (Z : Set (ℝ × ℝ)) (C : ℝ), (∀ z ∈ Z, |z.1| ≤ C) → Z ⊆ e.Dt Z → Z ⊆ e.St := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  exact ⟨sp_Dt_factorization hreg hβ0 hβ1, ⟨_, sp_St_bound hβ0 hβ1 hM⟩,
    fun _ _ hb hZ => hZ.trans (sp_Dt_selfGeneration hreg hβ0 hβ1 hb hZ)⟩

/-- Decomposition of `D̃`: `(w, θ) ∈ D̃(Z)` iff `(w, θ) ∈ D(Z)` and for every `h ∈ CE_π⁰` some
admissible tuple with action `h` satisfies the incentive constraint `u(f(x)) + v(m) + β w′ ≤ w`. -/
theorem sp_Dt_iff (Z : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    p ∈ e.Dt Z ↔ p ∈ e.D Z ∧ ∀ h ∈ e.CEpi0, ∃ q ∈ e.DT Z, q.1.2.1 = h ∧
      e.ret q.1 + e.β * q.2.1 ≤ p.1 := by
  classical
  constructor
  · intro hp
    refine ⟨sp_Dt_subset_D Z hp, fun h hh => ?_⟩
    obtain ⟨-, -, mm, xx, ww, tt, hall, -⟩ := hp
    obtain ⟨hm, hx, hz, hinc, hxm, heu⟩ := hall h hh
    refine ⟨((mm h, h, xx h), (ww h, tt h)), ⟨hh, hz, ⟨hm, ce_CEpi0_subset hh, hx⟩, ?_, heu⟩,
      rfl, hinc⟩
    change -xx h = mm h * (1 - h); rw [hxm]; ring
  · rintro ⟨⟨hh, hhh, m, x, w', θ', hm, hx, hz, h1, h2, hxm, heu⟩, hall⟩
    choose! q hq hqh hqi using hall
    have hq1 : ∀ h ∈ e.CEpi0, (q h).1 = ((q h).1.1, h, (q h).1.2.2) := fun h hh' =>
      Prod.ext rfl (Prod.ext (hqh h hh') rfl)
    refine ⟨hh, hhh, fun h => if h = hh then m else (q h).1.1,
      fun h => if h = hh then x else (q h).1.2.2, fun h => if h = hh then w' else (q h).2.1,
      fun h => if h = hh then θ' else (q h).2.2, fun h hh' => ?_, ?_, ?_⟩
    · by_cases he : h = hh
      · subst he
        simp only [↓reduceIte]
        exact ⟨hm, hx, hz, h1.ge, hxm, heu⟩
      · simp only [he, ↓reduceIte]
        obtain ⟨-, hzq, ⟨hmq, -, hxq⟩, hbq, heuq⟩ := hq h hh'
        have e1 := hq1 h hh'
        refine ⟨hmq, hxq, hzq, ?_, ?_, ?_⟩
        · rw [← e1]; exact hqi h hh'
        · have : -(q h).1.2.2 = (q h).1.1 * (1 - (q h).1.2.1) := hbq
          rw [hqh h hh'] at this; linarith
        · rw [← e1]; exact heuq
    · simp only [↓reduceIte]; exact h1
    · simp only [↓reduceIte]; exact h2

/-- For compact `Z`, the incentive set `{(w, θ) | some admissible tuple with action h has
u(f(x)) + v(m) + β w′ ≤ w}` is closed. -/
theorem sp_inc_isClosed (hreg : e.Regular) {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) (h : ℝ) :
    IsClosed {p : ℝ × ℝ | ∃ q ∈ e.DT Z, q.1.2.1 = h ∧ e.ret q.1 + e.β * q.2.1 ≤ p.1} := by
  set K := e.DT Z ∩ {q | q.1.2.1 = h} with hK
  have hKc : IsCompact K := (vs_DT_isCompact hreg hZ).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hg : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => e.ret q.1 + e.β * q.2.1) K :=
    ((ce_ret_continuousOn hreg).comp continuous_fst.continuousOn
      fun q hq => hq.1.2.2.1).add (by fun_prop)
  rcases K.eq_empty_or_nonempty with hE | hne
  · convert isClosed_empty using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨q, hq, hqh, -⟩
    have : q ∈ K := ⟨hq, hqh⟩
    rw [hE] at this
    exact this
  · obtain ⟨q0, hq0, hmin⟩ := hKc.exists_isMinOn hne hg
    convert isClosed_le continuous_const continuous_fst
      (f := fun _ : ℝ × ℝ => e.ret q0.1 + e.β * q0.2.1) using 1
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, hqh, hle⟩
      exact le_trans (hmin ⟨hq, hqh⟩) hle
    · intro hle
      exact ⟨q0, hq0.1, hq0.2, hle⟩

/-- **Proposition (ii), compactness of `D̃`** (LS, p. 1080): `Z` compact implies `D̃(Z)`
compact. -/
theorem sp_Dt_isCompact (hreg : e.Regular) {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) :
    IsCompact (e.Dt Z) := by
  have heq : e.Dt Z = e.D Z ∩ ⋂ h ∈ e.CEpi0,
      {p : ℝ × ℝ | ∃ q ∈ e.DT Z, q.1.2.1 = h ∧ e.ret q.1 + e.β * q.2.1 ≤ p.1} := by
    ext p
    rw [sp_Dt_iff, Set.mem_inter_iff, Set.mem_iInter₂]
    rfl
  rw [heq]
  exact (vs_D_isCompact hreg hZ).inter_right
    (isClosed_biInter fun h _ => sp_inc_isClosed hreg hZ h)

/-- LS, pp. 1079–1080: `S̃` is compact. -/
theorem sp_St_isCompact (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    IsCompact e.St := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  have hS := vs_S_isCompact hreg hβ0 hβ1
  have hcl : closure e.St ⊆ e.S := closure_minimal sp_St_subset_S hS.isClosed
  have hclc : IsCompact (closure e.St) := hS.of_isClosed_subset isClosed_closure hcl
  have hSG : closure e.St ⊆ e.Dt (closure e.St) := by
    refine closure_minimal (fun z hz => ?_) (sp_Dt_isCompact hreg hclc).isClosed
    rw [sp_Dt_factorization hreg hβ0 hβ1] at hz
    exact sp_Dt_mono subset_closure hz
  have hsub : closure e.St ⊆ e.St := hSG.trans (sp_Dt_selfGeneration hreg hβ0 hβ1
    (fun z hz => vs_S_bound hβ0 hβ1 hM z (hcl hz)) hSG)
  exact hS.of_isClosed_subset (closure_subset_iff_isClosed.1 hsub) sp_St_subset_S

/-- Sequences with zero real balances and taxes and actions in `Π` are competitive equilibria. -/
theorem sp_zero_CE (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) {hs : ℕ → ℝ}
    (hhs : ∀ n, hs n ∈ e.HSet) : (fun n => ((0 : ℝ), hs n, (0 : ℝ))) ∈ e.CE := by
  rw [ce_iff]
  intro t
  refine ⟨⟨⟨le_rfl, hm⟩, hhs t, ⟨by nlinarith, by nlinarith⟩⟩, by simp [Budget], ?_, fun _ => ?_⟩
  · simp [Economy.lhs, Economy.theta]
  · simp [Economy.lhs, Economy.theta]

/-- LS, p. 1079 ("because there is at least one sustainable plan, `S̃` is nonempty"): the
strategy `h_t = 1` with the allocation rule `(m, x) = (0, 0)` after every history is a
sustainable plan (every action yields zero real balances, so every action sequence has the same
value), with `(w, θ) = ((u(f(0)) + v(0))/(1 − β), 0)`. -/
theorem sp_St_nonempty (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) (hlo : e.plo ≤ 1)
    (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    e.SP (fun _ => 1) (fun _ => (0, 0)) ∧
      ((e.u (e.f 0) + e.v 0) / (1 - e.β), (0 : ℝ)) ∈ e.St := by
  have h1 : (1 : ℝ) ∈ e.HSet := ⟨hlo, hhi⟩
  have hsact : ∀ H, sact (fun _ => (1 : ℝ)) H = fun _ => 1 := fun H => rfl
  have hval : ∀ H hs, e.V (outc (fun _ => ((0 : ℝ), (0 : ℝ))) H hs) =
      ∑' t : ℕ, e.β ^ t * (e.u (e.f 0) + e.v 0) := fun H hs => rfl
  have hSP : e.SP (fun _ => 1) (fun _ => (0, 0)) := by
    refine ⟨fun H => ⟨_, sp_zero_CE hlo hhi hm fun _ => h1, rfl⟩, fun H h hh => ?_,
      fun H hs _ => by rw [hval, hval]⟩
    exact sp_zero_CE hlo hhi hm fun n => by
      cases n with
      | zero => exact ce_CEpi0_subset hh
      | succ n => exact h1
  refine ⟨hSP, outc (fun _ => (0, 0)) [] (sact (fun _ => 1) []), ⟨_, _, hSP, rfl⟩, ?_⟩
  refine Prod.ext ?_ ?_
  · change e.V (outc (fun _ => ((0 : ℝ), (0 : ℝ))) [] _) = _
    rw [hval, tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
    ring
  · simp [outc, Economy.theta]

/-- LS, p. 1080: there are a highest-value and a lowest-value sustainable plan. -/
theorem sp_best_worst (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) (hlo : e.plo ≤ 1)
    (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    ∃ pb ∈ e.St, ∃ pw ∈ e.St, ∀ z ∈ e.St, pw.1 ≤ z.1 ∧ z.1 ≤ pb.1 := by
  have hc := sp_St_isCompact hreg hβ0 hβ1
  have hne : e.St.Nonempty := ⟨_, (sp_St_nonempty hβ0 hβ1 hlo hhi hm).2⟩
  obtain ⟨pb, hpb, hmax⟩ := hc.exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨pw, hpw, hmin⟩ := hc.exists_isMinOn hne continuous_fst.continuousOn
  exact ⟨pb, hpb, pw, hpw, fun z hz => ⟨hmin hz, hmax hz⟩⟩

/-- LS, p. 1080: **computing `S̃` by iterating `D̃`**. From a compact `Z₀ ⊇ S̃` with
`D̃(Z₀) ⊆ Z₀`, the iterates decrease, contain `S̃`, are compact, and `⋂_j D̃^j(Z₀) = S̃`. -/
theorem sp_Dt_iterate (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {Z0 : Set (ℝ × ℝ)}
    (hZ0 : IsCompact Z0) (hS : e.St ⊆ Z0) (hD : e.Dt Z0 ⊆ Z0) :
    (∀ j, e.Dt^[j + 1] Z0 ⊆ e.Dt^[j] Z0) ∧ (∀ j, e.St ⊆ e.Dt^[j] Z0) ∧
      (∀ j, IsCompact (e.Dt^[j] Z0)) ∧ ⋂ j, e.Dt^[j] Z0 = e.St := by
  have hdec : ∀ j, e.Dt^[j + 1] Z0 ⊆ e.Dt^[j] Z0 := by
    intro j
    induction j with
    | zero => simpa using hD
    | succ j ih =>
      have h := sp_Dt_mono (e := e) ih
      simpa only [Function.iterate_succ_apply'] using h
  have hsub : ∀ j, e.St ⊆ e.Dt^[j] Z0 := by
    intro j
    induction j with
    | zero => simpa using hS
    | succ j ih =>
      rw [Function.iterate_succ_apply', sp_Dt_factorization hreg hβ0 hβ1]
      exact sp_Dt_mono ih
  have hcpt : ∀ j, IsCompact (e.Dt^[j] Z0) := by
    intro j
    induction j with
    | zero => simpa using hZ0
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact sp_Dt_isCompact hreg ih
  refine ⟨hdec, hsub, hcpt, Set.Subset.antisymm ?_ (Set.subset_iInter hsub)⟩
  set I := ⋂ j, e.Dt^[j] Z0 with hI
  obtain ⟨C, hC⟩ := hZ0.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hIb : ∀ z ∈ I, |z.1| ≤ C := fun z hz => by
    simpa [Real.norm_eq_abs] using hC z (by simpa using Set.mem_iInter.1 hz 0)
  suffices hSG : I ⊆ e.Dt I from hSG.trans (sp_Dt_selfGeneration hreg hβ0 hβ1 hIb hSG)
  intro p hp
  have hpj : ∀ j, p ∈ e.Dt (e.Dt^[j] Z0) := fun j => by
    have := Set.mem_iInter.1 hp (j + 1)
    rwa [Function.iterate_succ_apply'] at this
  rw [sp_Dt_iff]
  refine ⟨vs_D_iInter hreg (Z := fun j => e.Dt^[j] Z0) hdec hcpt fun j =>
    sp_Dt_subset_D _ (hpj j), fun h hh => ?_⟩
  have hP : IsClosed {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) | q ∈ e.ESet ×ˢ (Set.univ : Set (ℝ × ℝ)) ∧
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => e.ret q.1 + e.β * q.2.1) q ∈ Set.Iic p.1 ∧
      q.1.2.1 = h} := by
    have h1 := (((ce_ret_continuousOn hreg).comp continuous_fst.continuousOn
      fun q hq => hq.1).add (by fun_prop) : ContinuousOn
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => e.ret q.1 + e.β * q.2.1)
        (e.ESet ×ˢ (Set.univ : Set (ℝ × ℝ)))).preimage_isClosed_of_isClosed
      (ce_ESet_isCompact.isClosed.prod isClosed_univ) (isClosed_Iic : IsClosed (Set.Iic p.1))
    have h2 : IsClosed {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) | q.1.2.1 = h} :=
      isClosed_eq (by fun_prop) continuous_const
    convert h1.inter h2 using 1
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  obtain ⟨q, hq, -, hle, hqh⟩ := vs_DT_nested hreg (Z := fun j => e.Dt^[j] Z0) hdec hcpt hP
    fun j => by
      obtain ⟨q, hq, hqh, hle⟩ := ((sp_Dt_iff _ p).1 (hpj j)).2 h hh
      exact ⟨q, hq, ⟨hq.2.2.1, Set.mem_univ _⟩, hle, hqh⟩
  exact ⟨q, hq, hqh, hle⟩

/-- LS, p. 1075: a fixed point of `D` is a good initial set for `D̃`: `S` is compact,
`S̃ ⊆ S` and `D̃(S) ⊆ D(S) = S`, so the iterates of `D̃` from `S` decrease to `S̃`. -/
theorem sp_Dt_iterate_from_S (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    (∀ j, e.Dt^[j + 1] e.S ⊆ e.Dt^[j] e.S) ∧ ⋂ j, e.Dt^[j] e.S = e.St := by
  have hD : e.Dt e.S ⊆ e.S := by
    have := sp_Dt_subset_D (e := e) e.S
    rwa [← vs_D_factorization hreg hβ0 hβ1] at this
  obtain ⟨h1, -, -, h4⟩ := sp_Dt_iterate hreg hβ0 hβ1 (vs_S_isCompact hreg hβ0 hβ1)
    sp_St_subset_S hD
  exact ⟨h1, h4⟩

/-- LS, p. 1081: **every sustainable `(w₀, θ₀)` has a recursive representation**: for each
`(w₀, θ₀) ∈ S̃` there are functions `h(w, θ)`, `m(h, w, θ)`, `x(h, w, θ)`, `χ(h, w, θ)`,
`Ψ(h, w, θ)` whose iteration (25.5.2) from `(w₀, θ₀)` is a sustainable plan with value `w₀` and
marginal utility `θ₀`, with continuation states in `S̃`. -/
theorem sp_recursive_representation (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    {z0 : ℝ × ℝ} (hz0 : z0 ∈ e.St) :
    ∃ (hfn : ℝ × ℝ → ℝ) (mfn xfn chi Psi : ℝ → ℝ × ℝ → ℝ),
      (∀ H, rstate z0 chi Psi H ∈ e.St) ∧
      e.SP (rsigma hfn z0 chi Psi) (ralpha mfn xfn z0 chi Psi) ∧
      e.V (outc (ralpha mfn xfn z0 chi Psi) [] (sact (rsigma hfn z0 chi Psi) [])) = z0.1 ∧
      e.theta (outc (ralpha mfn xfn z0 chi Psi) [] (sact (rsigma hfn z0 chi Psi) []) 0) =
        z0.2 := by
  classical
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  have hD : ∀ z ∈ e.St, ∃ hh ∈ e.CEpi0, ∃ mm xx ww tt : ℝ → ℝ,
      (∀ h ∈ e.CEpi0, mm h ∈ Set.Icc 0 e.mbar ∧ xx h ∈ e.XSet ∧ (ww h, tt h) ∈ e.St ∧
        e.ret (mm h, h, xx h) + e.β * ww h ≤ z.1 ∧ xx h = mm h * (h - 1) ∧
        e.Euler (mm h, h, xx h) (tt h)) ∧
      z.1 = e.ret (mm hh, hh, xx hh) + e.β * ww hh ∧ z.2 = e.theta (mm hh, hh, xx hh) :=
    fun z hz => sp_St_subset_Dt hreg hβ0 hβ1 hz
  choose! hfn hhfn mm xx ww tt hall hw hth using hD
  set chi : ℝ → ℝ × ℝ → ℝ := fun h z => if h ∈ e.CEpi0 then ww z h else z.1 with hchi
  set Psi : ℝ → ℝ × ℝ → ℝ := fun h z => if h ∈ e.CEpi0 then tt z h else z.2 with hPsi
  have hT : ∀ z ∈ e.St, ∀ h, (chi h z, Psi h z) ∈ e.St := by
    intro z hz h
    by_cases hh : h ∈ e.CEpi0
    · simp only [hchi, hPsi, hh, ↓reduceIte]
      exact (hall z hz h hh).2.2.1
    · simp only [hchi, hPsi, hh, ↓reduceIte]
      exact hz
  have hmem : ∀ K, rstate z0 chi Psi K ∈ e.St := by
    intro K
    induction K with
    | nil => exact hz0
    | cons h K ih => exact hT _ ih h
  obtain ⟨hSP, -, hV, hθ⟩ := eq_25_5_2 (z0 := z0) (hfn := hfn) (mfn := fun h z => mm z h)
    (xfn := fun h z => xx z h) (chi := chi) (Psi := Psi) hreg hβ0 hβ1 hT
    (sp_St_bound hβ0 hβ1 hM) hz0 hhfn
    (fun z hz h hh => by
      obtain ⟨a, b, -, d, f, g⟩ := hall z hz h hh
      simp only [hchi, hPsi, hh, ↓reduceIte]
      exact ⟨a, b, d, f, g⟩)
    (fun z hz => by
      simp only [hchi, hhfn z hz, ↓reduceIte]
      exact ⟨hw z hz, hth z hz⟩)
  exact ⟨hfn, fun h z => mm z h, fun h z => xx z h, chi, Psi, hmem, hSP, hV, hθ⟩

end LS.CredibleGovernmentII

set_option linter.style.longLine false
#print axioms LS.CredibleGovernmentII.Economy
#print axioms LS.CredibleGovernmentII.Economy.mk
#print axioms LS.CredibleGovernmentII.Economy.u
#print axioms LS.CredibleGovernmentII.Economy.up
#print axioms LS.CredibleGovernmentII.Economy.v
#print axioms LS.CredibleGovernmentII.Economy.vp
#print axioms LS.CredibleGovernmentII.Economy.f
#print axioms LS.CredibleGovernmentII.Economy.β
#print axioms LS.CredibleGovernmentII.Economy.mbar
#print axioms LS.CredibleGovernmentII.Economy.plo
#print axioms LS.CredibleGovernmentII.Economy.phi
#print axioms LS.CredibleGovernmentII.Budget
#print axioms LS.CredibleGovernmentII.Economy.HSet
#print axioms LS.CredibleGovernmentII.Economy.XSet
#print axioms LS.CredibleGovernmentII.Economy.ESet
#print axioms LS.CredibleGovernmentII.Economy.theta
#print axioms LS.CredibleGovernmentII.Economy.lhs
#print axioms LS.CredibleGovernmentII.Economy.ret
#print axioms LS.CredibleGovernmentII.Economy.Euler
#print axioms LS.CredibleGovernmentII.Economy.Feas
#print axioms LS.CredibleGovernmentII.Economy.Params
#print axioms LS.CredibleGovernmentII.Economy.Regular
#print axioms LS.CredibleGovernmentII.setting_params_iff
#print axioms LS.CredibleGovernmentII.eq_25_2_4
#print axioms LS.CredibleGovernmentII.set_25_2_X
#print axioms LS.CredibleGovernmentII.eq_25_2_6
#print axioms LS.CredibleGovernmentII.eq_25_3_1
#print axioms LS.CredibleGovernmentII.eq_25_3_2
#print axioms LS.CredibleGovernmentII.eq_25_3_2_euler
#print axioms LS.CredibleGovernmentII.setting_f_not_pos_strictConcave
#print axioms LS.CredibleGovernmentII.ex
#print axioms LS.CredibleGovernmentII.ex_params
#print axioms LS.CredibleGovernmentII.ex_XSet
#print axioms LS.CredibleGovernmentII.ex_f_pos
#print axioms LS.CredibleGovernmentII.ex_f_neg
#print axioms LS.CredibleGovernmentII.ex_f_symm
#print axioms LS.CredibleGovernmentII.ex_up_deriv
#print axioms LS.CredibleGovernmentII.ex_m_vp
#print axioms LS.CredibleGovernmentII.ex_vp_deriv
#print axioms LS.CredibleGovernmentII.ex_vp_mf
#print axioms LS.CredibleGovernmentII.ex_regular
#print axioms LS.CredibleGovernmentII.ccons
#print axioms LS.CredibleGovernmentII.Economy.CE
#print axioms LS.CredibleGovernmentII.Economy.Omega
#print axioms LS.CredibleGovernmentII.Economy.Gamma
#print axioms LS.CredibleGovernmentII.Economy.B
#print axioms LS.CredibleGovernmentII.Economy.CEpi
#print axioms LS.CredibleGovernmentII.Economy.CEpi0
#print axioms LS.CredibleGovernmentII.ce_iff
#print axioms LS.CredibleGovernmentII.ce_shift
#print axioms LS.CredibleGovernmentII.ce_cons
#print axioms LS.CredibleGovernmentII.ce_nonempty
#print axioms LS.CredibleGovernmentII.ce_constant_interior
#print axioms LS.CredibleGovernmentII.ce_ESet_isCompact
#print axioms LS.CredibleGovernmentII.ce_theta_continuousOn
#print axioms LS.CredibleGovernmentII.ce_ret_continuousOn
#print axioms LS.CredibleGovernmentII.ce_lhs_continuousOn
#print axioms LS.CredibleGovernmentII.ce_feas_isClosed
#print axioms LS.CredibleGovernmentII.ce_subset_pi
#print axioms LS.CredibleGovernmentII.ce_isClosed
#print axioms LS.CredibleGovernmentII.ce_isCompact
#print axioms LS.CredibleGovernmentII.ce_theta0_continuousOn
#print axioms LS.CredibleGovernmentII.ce_omega_isCompact
#print axioms LS.CredibleGovernmentII.ce_omega_nonempty
#print axioms LS.CredibleGovernmentII.ce_omega_nonneg
#print axioms LS.CredibleGovernmentII.ce_gamma_nonempty_iff
#print axioms LS.CredibleGovernmentII.ce_gamma_isCompact
#print axioms LS.CredibleGovernmentII.ce_B_mono
#print axioms LS.CredibleGovernmentII.ce_B_selfGeneration
#print axioms LS.CredibleGovernmentII.ce_omega_subset_B
#print axioms LS.CredibleGovernmentII.ce_B_factorization
#print axioms LS.CredibleGovernmentII.ce_omega_largest
#print axioms LS.CredibleGovernmentII.ce_feas_theta_isClosed
#print axioms LS.CredibleGovernmentII.ce_B_isCompact
#print axioms LS.CredibleGovernmentII.ce_nested
#print axioms LS.CredibleGovernmentII.ce_B_start
#print axioms LS.CredibleGovernmentII.ce_B_iterate
#print axioms LS.CredibleGovernmentII.ce_CEpi_isCompact
#print axioms LS.CredibleGovernmentII.ce_CEpi_nonempty
#print axioms LS.CredibleGovernmentII.ce_CEpi_shift
#print axioms LS.CredibleGovernmentII.ce_CEpi_mem_CEpi0
#print axioms LS.CredibleGovernmentII.ce_CEpi0_eq
#print axioms LS.CredibleGovernmentII.ce_CEpi0_isCompact
#print axioms LS.CredibleGovernmentII.ce_CEpi0_subset
#print axioms LS.CredibleGovernmentII.remark_25_6_1
#print axioms LS.CredibleGovernmentII.Economy.V
#print axioms LS.CredibleGovernmentII.Economy.W
#print axioms LS.CredibleGovernmentII.ram_ret_bound
#print axioms LS.CredibleGovernmentII.ram_summable
#print axioms LS.CredibleGovernmentII.ram_telescope_le
#print axioms LS.CredibleGovernmentII.ram_telescope_eq
#print axioms LS.CredibleGovernmentII.ram_V_summable
#print axioms LS.CredibleGovernmentII.ram_V_rec
#print axioms LS.CredibleGovernmentII.ram_V_cons
#print axioms LS.CredibleGovernmentII.ram_V_bound
#print axioms LS.CredibleGovernmentII.ram_V_continuousOn
#print axioms LS.CredibleGovernmentII.ram_W_attained
#print axioms LS.CredibleGovernmentII.ram_V_le_W
#print axioms LS.CredibleGovernmentII.ram_W_bound
#print axioms LS.CredibleGovernmentII.eq_25_6_1
#print axioms LS.CredibleGovernmentII.eq_25_3_4
#print axioms LS.CredibleGovernmentII.eq_25_3_3
#print axioms LS.CredibleGovernmentII.eq_25_3_5
#print axioms LS.CredibleGovernmentII.eq_25_5_1
#print axioms LS.CredibleGovernmentII.ram_ramsey_attained
#print axioms LS.CredibleGovernmentII.eq_25_3_8
#print axioms LS.CredibleGovernmentII.eq_25_3_6
#print axioms LS.CredibleGovernmentII.ram_plan_iterate
#print axioms LS.CredibleGovernmentII.Economy.S
#print axioms LS.CredibleGovernmentII.Economy.D
#print axioms LS.CredibleGovernmentII.Economy.DT
#print axioms LS.CredibleGovernmentII.Economy.dval
#print axioms LS.CredibleGovernmentII.vs_D_eq_image
#print axioms LS.CredibleGovernmentII.vs_D_mono
#print axioms LS.CredibleGovernmentII.vs_S_subset_D
#print axioms LS.CredibleGovernmentII.vs_D_S_subset
#print axioms LS.CredibleGovernmentII.vs_D_selfGeneration
#print axioms LS.CredibleGovernmentII.vs_S_bound
#print axioms LS.CredibleGovernmentII.vs_D_factorization
#print axioms LS.CredibleGovernmentII.vs_S_largest
#print axioms LS.CredibleGovernmentII.vs_S_isCompact
#print axioms LS.CredibleGovernmentII.vs_S_nonempty
#print axioms LS.CredibleGovernmentII.vs_ramsey_point
#print axioms LS.CredibleGovernmentII.vs_DT_aux_isClosed
#print axioms LS.CredibleGovernmentII.vs_dval_continuousOn
#print axioms LS.CredibleGovernmentII.vs_DT_mono
#print axioms LS.CredibleGovernmentII.vs_DT_isCompact
#print axioms LS.CredibleGovernmentII.vs_D_isCompact
#print axioms LS.CredibleGovernmentII.vs_DT_nested
#print axioms LS.CredibleGovernmentII.vs_D_iInter
#print axioms LS.CredibleGovernmentII.vs_D_start
#print axioms LS.CredibleGovernmentII.vs_D_iterate
#print axioms LS.CredibleGovernmentII.spath
#print axioms LS.CredibleGovernmentII.sact
#print axioms LS.CredibleGovernmentII.hhist
#print axioms LS.CredibleGovernmentII.outc
#print axioms LS.CredibleGovernmentII.Economy.Admissible
#print axioms LS.CredibleGovernmentII.Economy.Competitive
#print axioms LS.CredibleGovernmentII.Economy.Optimal
#print axioms LS.CredibleGovernmentII.Economy.SP
#print axioms LS.CredibleGovernmentII.Economy.Theta
#print axioms LS.CredibleGovernmentII.Economy.St
#print axioms LS.CredibleGovernmentII.Economy.Dt
#print axioms LS.CredibleGovernmentII.rstate
#print axioms LS.CredibleGovernmentII.rsigma
#print axioms LS.CredibleGovernmentII.ralpha
#print axioms LS.CredibleGovernmentII.sp_spath_eq
#print axioms LS.CredibleGovernmentII.sp_hhist_cons
#print axioms LS.CredibleGovernmentII.sp_sact_cons
#print axioms LS.CredibleGovernmentII.sp_outc_cons
#print axioms LS.CredibleGovernmentII.sp_hhist_append
#print axioms LS.CredibleGovernmentII.sp_sact_append
#print axioms LS.CredibleGovernmentII.sp_outc_append
#print axioms LS.CredibleGovernmentII.sp_continuation
#print axioms LS.CredibleGovernmentII.sp_outc_h
#print axioms LS.CredibleGovernmentII.sp_outcome_CE
#print axioms LS.CredibleGovernmentII.sp_Theta_subset
#print axioms LS.CredibleGovernmentII.sp_St_subset_S
#print axioms LS.CredibleGovernmentII.sp_Dt_subset_D
#print axioms LS.CredibleGovernmentII.sp_Dt_mono
#print axioms LS.CredibleGovernmentII.footnote_25_8
#print axioms LS.CredibleGovernmentII.eq_25_5_2
#print axioms LS.CredibleGovernmentII.sp_Dt_selfGeneration
#print axioms LS.CredibleGovernmentII.sp_St_subset_Dt
#print axioms LS.CredibleGovernmentII.sp_St_bound
#print axioms LS.CredibleGovernmentII.sp_Dt_factorization
#print axioms LS.CredibleGovernmentII.sp_St_largest
#print axioms LS.CredibleGovernmentII.sp_Dt_iff
#print axioms LS.CredibleGovernmentII.sp_inc_isClosed
#print axioms LS.CredibleGovernmentII.sp_Dt_isCompact
#print axioms LS.CredibleGovernmentII.sp_St_isCompact
#print axioms LS.CredibleGovernmentII.sp_zero_CE
#print axioms LS.CredibleGovernmentII.sp_St_nonempty
#print axioms LS.CredibleGovernmentII.sp_best_worst
#print axioms LS.CredibleGovernmentII.sp_Dt_iterate
#print axioms LS.CredibleGovernmentII.sp_Dt_iterate_from_S
#print axioms LS.CredibleGovernmentII.sp_recursive_representation
