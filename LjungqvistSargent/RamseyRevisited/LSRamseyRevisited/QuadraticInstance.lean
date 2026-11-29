/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LSRamseyRevisited.ContinuationRamsey

/-!
# A closed-form continuation Ramsey problem (LS §20.2.4–§20.2.7, pp. 860–863)

Ljungqvist and Sargent (LS) assume that the continuation value function `V(x, s)` of (20.2.9)
exists and is concave and differentiable in `x`. This module gives an instance in which all of
this is proved, so the hypotheses of `LSRamseyRevisited.ContinuationRamsey` are not vacuous, and
in which the sign of the envelope condition can be read off.

Preferences are quasi-linear, `u(c, ℓ) = c − (1 − ℓ)²/2`. Then `u(n − g, 1 − n) = n − g − n²/2`,
`u_c = 1`, `u_ℓ = n`, and the implementability term is `n − n² − g` (`qi_primitives`). Let
`G = (I − βΠ)⁻¹g` be the expected present value of purchases (`qi_G_exists`, from
`LS.OptimalTaxation.eq_16_12_14`). With `φ(r) = (1 + √(1 − 4r))/4 + r/2`, the function
`V(x, s) = φ((1 − β)(x + G(s)))/(1 − β) − G(s)` on `D(s) = {x : (1 − β)(x + G(s)) < 1/4}`:

* satisfies the continuation Bellman equation (20.2.9)–(20.2.10) (`qi_bellmanUB`,
  `qi_attains`). The upper bound uses a tangent-line inequality for `φ` (`qi_phi_ge`,
  `qi_phi_tangent`). The policy is `n = (1 + q)/2` with `q = √(1 − 4(1 − β)(x + G(s)))`, and
  `x′(s′) = x + G(s) − G(s′)`, which is (20.2.11);
* is differentiable, with `V_x(x, s) = 1/2 − 1/(2q)` (`qi_hasDerivAt`). `V_x` is strictly
  decreasing, hence injective (`qi_deriv_injOn`). The multiplier `Φ = 1/(2q) − 1/2` solves
  (20.2.16) at the optimal `n` (`qi_eq_20_2_16`), and `V_x = −Φ` (`qi_envelope`);
* has the time-0 problem equal to the continuation problem at `x = b₀`, since `u_c = 1`: this
  is special case (b) (`qi_time0`). The plan keeps `x + G(s)` constant, so `xₜ` is an exact
  function of `sₜ` (`qi_degenerate`). `V` is the expected discounted utility along the plan
  (`qi_remark`).

**The printed sign is wrong** (`qi_printed_sign_false`). In the one-state case with `β = 1/2`,
`g = 0` and `x = 3/8`, the only multiplier satisfying (20.2.16) is `Φ = 1/2`. The value function
has `V_x = −1/2`, so `V_x = +Φ₁` in (20.2.15) and (20.2.17) fails.
-/

namespace LS.RamseyRevisited

open Filter Topology

variable {S : Type*} [Fintype S]

/-- `φ(r) = (1 + √(1 − 4r))/4 + r/2`: the largest one-period utility `n − n²/2` at revenue
`n − n² = r` (for `r ≤ 1/4`). -/
noncomputable def qiPhi (r : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * r)) / 4 + r / 2

/-- The closed-form continuation value `V(x, s) = φ((1 − β)(x + G(s)))/(1 − β) − G(s)`. -/
noncomputable def qiV (β : ℝ) (G : S → ℝ) (x : ℝ) (s : S) : ℝ :=
  qiPhi ((1 - β) * (x + G s)) / (1 - β) - G s

/-- The period return `u(n − g(s), 1 − n) = n − g(s) − n²/2`. -/
noncomputable def qiRet (g : S → ℝ) (n : ℝ) (s : S) : ℝ := n - g s - n ^ 2 / 2

/-- The implementability term `u_c(n − g) − u_ℓn = n − n² − g(s)`. -/
def qiImp (g : S → ℝ) (n : ℝ) (s : S) : ℝ := n - n ^ 2 - g s

/-- The domain `D(s) = {x : (1 − β)(x + G(s)) < 1/4}` of promised values. -/
def qiD (β : ℝ) (G : S → ℝ) (s : S) : Set ℝ := {x | (1 - β) * (x + G s) < 1 / 4}

/-- The optimal labour supply `(1 + √(1 − 4(1 − β)(x + G(s))))/2` at `(x, s)`. -/
noncomputable def qiN (β : ℝ) (G : S → ℝ) (x : ℝ) (s : S) : ℝ :=
  (1 + Real.sqrt (1 - 4 * ((1 - β) * (x + G s)))) / 2

/-- The optimal promises `x′(s′) = x + G(s) − G(s′)`. -/
def qiX (G : S → ℝ) (x : ℝ) (s s' : S) : ℝ := x + G s - G s'

omit [Fintype S] in
/-- LS, (20.2.9)–(20.2.10) primitives: with `u(c, ℓ) = c − (1 − ℓ)²/2`, `u_c = 1` and
`u_ℓ = 1 − ℓ`, the return is `u(n − g, 1 − n)` and the implementability term is
`u_c(n − g) − u_ℓn`. -/
theorem qi_primitives (g : S → ℝ) (n : ℝ) (s : S) :
    qiRet g n s = (n - g s) - (1 - (1 - n)) ^ 2 / 2 ∧
      qiImp g n s = 1 * (n - g s) - (1 - (1 - n)) * n := by
  constructor <;> · simp only [qiRet, qiImp]; ring

/-- LS, (16.12.13)–(16.12.14), reused: for a stochastic matrix and `0 ≤ β < 1` the expected
present value of purchases `G = g + βΠG` exists. -/
theorem qi_G_exists {β : ℝ} {P : S → S → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1) (g : S → ℝ) :
    ∃ G : S → ℝ, ∀ s, G s = g s + β * ∑ s', P s s' * G s' := by
  classical
  refine ⟨(1 - β • Matrix.of P)⁻¹.mulVec g, fun s => ?_⟩
  have h := (LS.OptimalTaxation.eq_16_12_14 (Pm := Matrix.of P) hβ0 hβ1 (fun i j => hP0 i j)
    (fun i => hP1 i) g ((1 - β • Matrix.of P)⁻¹.mulVec g)).2 rfl
  have hs := congrFun h s
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hs
  rw [Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  rw [← hs]
  congr 1
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-- `n − n²/2 ≤ φ(n − n²)` for every `n`. -/
theorem qi_phi_ge (n : ℝ) : n - n ^ 2 / 2 ≤ qiPhi (n - n ^ 2) := by
  unfold qiPhi
  have e : 1 - 4 * (n - n ^ 2) = (2 * n - 1) ^ 2 := by ring
  rw [e, Real.sqrt_sq_eq_abs]
  have := le_abs_self (2 * n - 1)
  linarith

/-- The tangent-line inequality for the concave `φ`: for `r₀ < 1/4` and `r ≤ 1/4`,
`φ(r) ≤ φ(r₀) + φ′(r₀)(r − r₀)` with `φ′(r₀) = 1/2 − 1/(2√(1 − 4r₀))`. -/
theorem qi_phi_tangent {r0 r : ℝ} (h0 : r0 < 1 / 4) (h : r ≤ 1 / 4) :
    qiPhi r ≤ qiPhi r0 + (1 / 2 - 1 / (2 * Real.sqrt (1 - 4 * r0))) * (r - r0) := by
  unfold qiPhi
  have ha : 0 ≤ 1 - 4 * r := by linarith
  have ha0 : 0 < 1 - 4 * r0 := by linarith
  set p := Real.sqrt (1 - 4 * r) with hp
  set q := Real.sqrt (1 - 4 * r0) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 ha0
  have hp2 : p ^ 2 = 1 - 4 * r := Real.sq_sqrt ha
  have hq2 : q ^ 2 = 1 - 4 * r0 := Real.sq_sqrt ha0.le
  set w := (r - r0) / (2 * q) with hw
  have hw2 : w * (2 * q) = r - r0 := by rw [hw]; field_simp
  have e : (1 / 2 - 1 / (2 * q)) * (r - r0) = (r - r0) / 2 - w := by
    rw [hw]; field_simp
  rw [e]
  have k : 2 * q * p ≤ (1 - 4 * r) + (1 - 4 * r0) := by
    nlinarith [sq_nonneg (p - q)]
  have h3 : q * (p / 4) ≤ q * (q / 4 - w) := by nlinarith
  have h4 : p / 4 ≤ q / 4 - w := le_of_mul_le_mul_left h3 hq0
  linarith

/-- **(20.2.9)–(20.2.10)**, upper bound (LS, p. 860): the closed-form `V` bounds the right side
of the continuation Bellman equation over every feasible choice. -/
theorem qi_bellmanUB {β : ℝ} {P : S → S → ℝ} {g G : S → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    (hG : ∀ s, G s = g s + β * ∑ s', P s s' * G s') :
    crBellmanUB β P (qiRet g) (qiImp g) (qiV β G) (qiD β G) (fun _ => Set.univ) := by
  intro s x n _ x' hx' hcons
  simp only [qiImp] at hcons
  set y' : S → ℝ := fun s' => x' s' + G s' with hy'
  set y := x + G s with hydef
  have hsum : ∑ s', P s s' * y' s' = ∑ s', P s s' * x' s' + ∑ s', P s s' * G s' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s' _ => by rw [hy']; ring
  have hy : y = (n - n ^ 2) + β * ∑ s', P s s' * y' s' := by
    rw [hsum, hydef, hG s]
    linear_combination (-1 : ℝ) * hcons
  have hr' : ∀ s', (1 - β) * y' s' < 1 / 4 := fun s' => hx' s'
  have hb1 : 0 < 1 - β := by linarith
  have hnn : n - n ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * n - 1)]
  obtain ⟨s1, hs1⟩ : ∃ s1, 0 < P s s1 := by
    by_contra hcon
    push Not at hcon
    have : ∑ s', P s s' ≤ 0 := Finset.sum_nonpos fun s' _ => hcon s'
    linarith [hP1 s]
  have hlt : ∑ s', P s s' * ((1 - β) * y' s') < ∑ s', P s s' * (1 / 4) :=
    Finset.sum_lt_sum (fun s' _ => mul_le_mul_of_nonneg_left (hr' s').le (hP0 s s'))
      ⟨s1, Finset.mem_univ _, mul_lt_mul_of_pos_left (hr' s1) hs1⟩
  rw [← Finset.sum_mul, hP1, one_mul] at hlt
  have hsy : ∑ s', P s s' * ((1 - β) * y' s') = (1 - β) * ∑ s', P s s' * y' s' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  set r0 := (1 - β) * y with hr0
  have hr0lt : r0 < 1 / 4 := by
    have h1 : (1 - β) * (n - n ^ 2) ≤ (1 - β) * (1 / 4) := mul_le_mul_of_nonneg_left hnn hb1.le
    have h2 : β * ((1 - β) * ∑ s', P s s' * y' s') < β * (1 / 4) := by
      rw [← hsy]; exact mul_lt_mul_of_pos_left hlt hβ0
    rw [hr0, hy]
    nlinarith
  set c := 1 / 2 - 1 / (2 * Real.sqrt (1 - 4 * r0)) with hc
  have hA : (1 - β) * (n - n ^ 2 / 2) ≤ (1 - β) * (qiPhi r0 + c * (n - n ^ 2 - r0)) :=
    mul_le_mul_of_nonneg_left ((qi_phi_ge n).trans (qi_phi_tangent hr0lt hnn)) hb1.le
  have hB1 : ∑ s', P s s' * qiPhi ((1 - β) * y' s') ≤
      ∑ s', P s s' * (qiPhi r0 + c * ((1 - β) * y' s' - r0)) :=
    Finset.sum_le_sum fun s' _ =>
      mul_le_mul_of_nonneg_left (qi_phi_tangent hr0lt (hr' s').le) (hP0 s s')
  have hB2 : ∑ s', P s s' * (qiPhi r0 + c * ((1 - β) * y' s' - r0)) =
      qiPhi r0 + c * ((1 - β) * ∑ s', P s s' * y' s' - r0) := by
    have e1 : ∀ s', P s s' * (qiPhi r0 + c * ((1 - β) * y' s' - r0)) =
        P s s' * (qiPhi r0 - c * r0) + c * (1 - β) * (P s s' * y' s') := fun s' => by ring
    rw [Finset.sum_congr rfl fun s' _ => e1 s', Finset.sum_add_distrib, ← Finset.sum_mul,
      hP1, ← Finset.mul_sum]
    ring
  have hB : β * ∑ s', P s s' * qiPhi ((1 - β) * y' s') ≤
      β * (qiPhi r0 + c * ((1 - β) * ∑ s', P s s' * y' s' - r0)) := by
    rw [← hB2]; exact mul_le_mul_of_nonneg_left hB1 hβ0.le
  have hid : (1 - β) * (qiPhi r0 + c * (n - n ^ 2 - r0)) +
      β * (qiPhi r0 + c * ((1 - β) * ∑ s', P s s' * y' s' - r0)) = qiPhi r0 := by
    rw [hr0]
    linear_combination (-(c * (1 - β))) * hy
  have key : (1 - β) * (n - n ^ 2 / 2) + β * ∑ s', P s s' * qiPhi ((1 - β) * y' s') ≤
      qiPhi r0 := by linarith
  have hV' : ∀ s', qiV β G (x' s') s' = qiPhi ((1 - β) * y' s') / (1 - β) - G s' := fun s' => rfl
  simp only [crObj, qiRet, hV']
  have e2 : ∑ s', P s s' * (qiPhi ((1 - β) * y' s') / (1 - β) - G s') =
      (∑ s', P s s' * qiPhi ((1 - β) * y' s')) / (1 - β) - ∑ s', P s s' * G s' := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [e2, qiV, ← hydef, hG s]
  have hb1' : (1 - β) ≠ 0 := hb1.ne'
  have e3 : n - g s - n ^ 2 / 2 +
      β * ((∑ s', P s s' * qiPhi ((1 - β) * y' s')) / (1 - β) - ∑ s', P s s' * G s') =
      ((1 - β) * (n - n ^ 2 / 2) + β * ∑ s', P s s' * qiPhi ((1 - β) * y' s')) / (1 - β) -
        (g s + β * ∑ s', P s s' * G s') := by
    field_simp
    ring
  rw [e3]
  have := div_le_div_of_nonneg_right key hb1.le
  linarith

/-- **(20.2.9)–(20.2.11)** (LS, pp. 860–861): at `x ∈ D(s)` the policy `n = qiN`,
`x′ = qiX` is feasible and attains `V(x, s)`. -/
theorem qi_attains {β x : ℝ} {P : S → S → ℝ} {g G : S → ℝ} {s : S} (hβ1 : β < 1)
    (hP1 : ∀ s, ∑ s', P s s' = 1) (hG : ∀ s, G s = g s + β * ∑ s', P s s' * G s')
    (hx : x ∈ qiD β G s) :
    crAttains β P (qiRet g) (qiV β G) (qiD β G) (fun _ => Set.univ) s
      (fun m => qiImp g m s - x) (qiV β G x s) (qiN β G x s) (qiX G x s) := by
  have hb1 : 0 < 1 - β := by linarith
  set r0 := (1 - β) * (x + G s) with hr0
  have hr0lt : r0 < 1 / 4 := hx
  set q := Real.sqrt (1 - 4 * r0) with hq
  have hq2 : q ^ 2 = 1 - 4 * r0 := Real.sq_sqrt (by linarith)
  have hN : qiN β G x s = (1 + q) / 2 := rfl
  have hXv : ∀ s', qiV β G (qiX G x s s') s' = qiPhi r0 / (1 - β) - G s' := by
    intro s'
    simp only [qiV, qiX, hr0]
    ring_nf
  have hXs : ∑ s', P s s' * qiX G x s s' = x + G s - ∑ s', P s s' * G s' := by
    simp only [qiX, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hP1, one_mul]
  refine ⟨Set.mem_univ _, fun s' => ?_, ?_, ?_⟩
  · change (1 - β) * (x + G s - G s' + G s') < 1 / 4
    have : x + G s - G s' + G s' = x + G s := by ring
    rw [this]; exact hr0lt
  · simp only [qiImp, hN, hXs]
    linear_combination (-1 / 4 : ℝ) * hq2 + hr0 + hG s
  · simp only [crObj, qiRet, hN, hXv]
    have e1 : ∑ s', P s s' * (qiPhi r0 / (1 - β) - G s') =
        qiPhi r0 / (1 - β) - ∑ s', P s s' * G s' := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, one_mul]
    rw [e1, qiV, ← hr0]
    have hφ : qiPhi r0 = (1 + q) / 4 + r0 / 2 := by unfold qiPhi; rw [← hq]
    have e2 : qiPhi r0 / (1 - β) - β * (qiPhi r0 / (1 - β)) = qiPhi r0 := by
      field_simp
    linear_combination (-1 / 8 : ℝ) * hq2 - e2 + hG s - hφ

omit [Fintype S] in
/-- LS, p. 862, the envelope derivative: for `x ∈ D(s)`, `V(·, s)` is differentiable at `x`
with `V_x(x, s) = 1/2 − 1/(2√(1 − 4(1 − β)(x + G(s))))`. -/
theorem qi_hasDerivAt {β x : ℝ} {G : S → ℝ} {s : S} (hβ1 : β < 1) (hx : x ∈ qiD β G s) :
    HasDerivAt (fun y => qiV β G y s)
      (1 / 2 - 1 / (2 * Real.sqrt (1 - 4 * ((1 - β) * (x + G s))))) x := by
  have hb1 : (1 - β) ≠ 0 := by linarith
  have ha : 0 < 1 - 4 * ((1 - β) * (x + G s)) := by
    have : (1 - β) * (x + G s) < 1 / 4 := hx
    linarith
  have hin : HasDerivAt (fun y => 1 - 4 * ((1 - β) * (y + G s))) (-(4 * (1 - β))) x := by
    have h1 := (((hasDerivAt_id x).add_const (G s)).const_mul (1 - β)).const_mul 4
    simpa using h1.const_sub 1
  have hsq := (Real.hasDerivAt_sqrt ha.ne').comp x hin
  have hlin : HasDerivAt (fun y => (1 - β) * (y + G s) / 2) ((1 - β) / 2) x := by
    simpa using (((hasDerivAt_id x).add_const (G s)).const_mul (1 - β)).div_const 2
  have hall := ((((hsq.const_add 1).div_const 4).add hlin).div_const (1 - β)).sub_const (G s)
  refine hall.congr_deriv ?_
  have hs : 0 < Real.sqrt (1 - 4 * ((1 - β) * (x + G s))) := Real.sqrt_pos.2 ha
  field_simp
  ring

omit [Fintype S] in
/-- LS, p. 863: in the instance `V_x(·, s)` is injective on `D(s)` (it is strictly
decreasing), as `cr_degenerate` requires. -/
theorem qi_deriv_injOn {β : ℝ} {G : S → ℝ} (hβ1 : β < 1) (s : S) :
    Set.InjOn (deriv fun y => qiV β G y s) (qiD β G s) := by
  intro x hx x' hx' h
  rw [(qi_hasDerivAt hβ1 hx).deriv, (qi_hasDerivAt hβ1 hx').deriv] at h
  have hb1 : 0 < 1 - β := by linarith
  have ha : 0 < 1 - 4 * ((1 - β) * (x + G s)) := by
    have : (1 - β) * (x + G s) < 1 / 4 := hx
    linarith
  have ha' : 0 < 1 - 4 * ((1 - β) * (x' + G s)) := by
    have : (1 - β) * (x' + G s) < 1 / 4 := hx'
    linarith
  have hs := Real.sqrt_pos.2 ha
  have hs' := Real.sqrt_pos.2 ha'
  have e : Real.sqrt (1 - 4 * ((1 - β) * (x + G s))) =
      Real.sqrt (1 - 4 * ((1 - β) * (x' + G s))) := by
    have h2 : (2 * Real.sqrt (1 - 4 * ((1 - β) * (x + G s))))⁻¹ =
        (2 * Real.sqrt (1 - 4 * ((1 - β) * (x' + G s))))⁻¹ := by
      rw [← one_div, ← one_div]; linarith
    have h3 := inv_injective h2
    linarith
  have e2 := congrArg (fun z => z ^ 2) e
  simp only [Real.sq_sqrt ha.le, Real.sq_sqrt ha'.le] at e2
  have : (1 - β) * (x - x') = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- **(20.2.16)** in the instance (LS, p. 862): with `u_c = 1`, `u_ℓ = n`, `u_cc = u_cℓ = u_ℓc = 0`
and `u_ℓℓ = −1`, the multiplier `Φ = 1/(2q) − 1/2` satisfies
`(1 + Φ)(u_c − u_ℓ) + Φ[n(u_ℓℓ − u_ℓc) + (n − g)(u_cc − u_cℓ)] = 0` at the optimal
`n = (1 + q)/2`, for any `q > 0`. -/
theorem qi_eq_20_2_16 {q g : ℝ} (hq : 0 < q) :
    (1 + (1 / (2 * q) - 1 / 2)) * (1 - (1 + q) / 2) +
      (1 / (2 * q) - 1 / 2) * ((1 + q) / 2 * (-1 - 0) + ((1 + q) / 2 - g) * (0 - 0)) = 0 := by
  field_simp
  ring

omit [Fintype S] in
/-- **(20.2.17), corrected, in the instance** (LS, p. 862): `V_x(x, s) = −Φ` with
`Φ = 1/(2q) − 1/2` the multiplier of `qi_eq_20_2_16`. -/
theorem qi_envelope {β x : ℝ} {G : S → ℝ} {s : S} (hβ1 : β < 1) (hx : x ∈ qiD β G s) :
    deriv (fun y => qiV β G y s) x =
      -(1 / (2 * Real.sqrt (1 - 4 * ((1 - β) * (x + G s)))) - 1 / 2) := by
  rw [(qi_hasDerivAt hβ1 hx).deriv]
  ring

/-- LS, p. 862, special case (b): with `u_c = 1` the time-0 constraint (20.2.13)
`u_c b₀ = imp + β∑Πx′` is the continuation constraint at `x = b₀`, so `W(b₀, s) = V(b₀, s)`
solves the time-0 Bellman equation (20.2.12), attained by the same policy. -/
theorem qi_time0 {β b0 : ℝ} {P : S → S → ℝ} {g G : S → ℝ} {s : S} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    (hG : ∀ s, G s = g s + β * ∑ s', P s s' * G s') (hb0 : b0 ∈ qiD β G s) :
    crUB β P (qiRet g) (qiV β G) (qiD β G) (fun _ => Set.univ) s
        (fun m => qiImp g m s - (fun _ _ => (1 : ℝ)) m s * b0) (qiV β G b0 s) ∧
      crAttains β P (qiRet g) (qiV β G) (qiD β G) (fun _ => Set.univ) s
        (fun m => qiImp g m s - (fun _ _ => (1 : ℝ)) m s * b0) (qiV β G b0 s)
        (qiN β G b0 s) (qiX G b0 s) := by
  simp only [one_mul]
  exact ⟨qi_bellmanUB hβ0 hβ1 hP0 hP1 hG s b0, qi_attains hβ1 hP1 hG hb0⟩

omit [Fintype S] in
/-- LS, p. 863, state-variable degeneracy in the instance: along the plan
`xₜ₊₁ = xₜ + G(sₜ) − G(sₜ₊₁)` (`qiX`) one has `xₜ = x₀ + G(s₀) − G(sₜ)`, an exact function of
`sₜ` given the initial condition; it is the vector `x = (I − βΠ)⁻¹(n − n² − g)` of (16.12.14)
with `n` constant. -/
theorem qi_degenerate {G : S → ℝ} {s : ℕ → S} {x : ℕ → ℝ}
    (hx : ∀ t, x (t + 1) = qiX G (x t) (s t) (s (t + 1))) (t : ℕ) :
    x t = x 0 + G (s 0) - G (s t) := by
  induction t with
  | zero => ring
  | succ t ih => rw [hx t, qiX, ih]; ring

/-- LS, p. 862, Remark, in the instance: `V(x, s)` is the limit of the expected discounted
utility along the plan `(qiN, qiX)`, starting from `x ∈ D(s)`. -/
theorem qi_remark {β x : ℝ} {P : S → S → ℝ} {g G : S → ℝ} {s : S} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hP0 : ∀ s s', 0 ≤ P s s') (hP1 : ∀ s, ∑ s', P s s' = 1)
    (hG : ∀ s, G s = g s + β * ∑ s', P s s' * G s') (hx : x ∈ qiD β G s) :
    Tendsto (fun T => crPlanU β P (qiRet g) (qiN β G) (fun s' x s => qiX G x s s') T x s)
      atTop (𝓝 (qiV β G x s)) := by
  set y0 := x + G s
  set R : ℝ → S → Prop := fun x' s' => x' + G s' = y0 with hR
  have hRD : ∀ x' s', R x' s' → x' ∈ qiD β G s' := by
    intro x' s' h
    change (1 - β) * (x' + G s') < 1 / 4
    rw [h]; exact hx
  refine cr_remark_value hβ0.le hβ1 hP0 hP1 (R := R) (B := |qiPhi ((1 - β) * y0) / (1 - β)| +
    ∑ s', |G s'|) ?_ ?_ ?_ (rfl : R x s)
  · intro x' s' h
    have := (qi_attains hβ1 hP1 hG (hRD x' s' h)).2.2.2
    simp only [crObj] at this
    exact this.symm
  · intro x' s' h s''
    simp only [hR, qiX] at h ⊢
    linarith
  · intro x' s' h
    simp only [qiV, hR] at h ⊢
    rw [h]
    calc |qiPhi ((1 - β) * y0) / (1 - β) - G s'|
        ≤ |qiPhi ((1 - β) * y0) / (1 - β)| + |G s'| := abs_sub _ _
      _ ≤ |qiPhi ((1 - β) * y0) / (1 - β)| + ∑ s'', |G s''| := by
        gcongr
        exact Finset.single_le_sum (f := fun s'' => |G s''|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s')

/-- **Counterexample to the printed (20.2.15), (20.2.17)** (LS, p. 862): one state, `β = 1/2`,
`Π = 1`, `g = 0` (so `G = 0`), `x = 3/8`. The optimal labour is `n = 3/4`, the unique
multiplier solving (20.2.16) there is `Φ₁ = 1/2`, but `V_x(3/8) = −1/2 ≠ Φ₁`. -/
theorem qi_printed_sign_false :
    crAttains (1 / 2) (fun _ _ => 1) (qiRet fun _ : Unit => 0) (qiV (1 / 2) fun _ => 0)
        (qiD (1 / 2) fun _ => 0) (fun _ => Set.univ) ()
        (fun m => qiImp (fun _ => 0) m () - 3 / 8) (qiV (1 / 2) (fun _ => 0) (3 / 8) ())
        (3 / 4) (qiX (fun _ => 0) (3 / 8) ()) ∧
      (∀ Φ : ℝ, (1 + Φ) * (1 - 3 / 4) + Φ * (3 / 4 * (-1 - 0) + (3 / 4 - 0) * (0 - 0)) = 0 ↔
        Φ = 1 / 2) ∧
      HasDerivAt (fun y => qiV (1 / 2) (fun _ : Unit => (0 : ℝ)) y ()) (-1 / 2) (3 / 8) ∧
      (-1 / 2 : ℝ) ≠ 1 / 2 := by
  have hx : (3 / 8 : ℝ) ∈ qiD (1 / 2) (fun _ : Unit => (0 : ℝ)) () := by
    change (1 - 1 / 2) * (3 / 8 + 0) < (1 : ℝ) / 4
    norm_num
  have hs : Real.sqrt (1 - 4 * ((1 - 1 / 2) * (3 / 8 + 0))) = 1 / 2 := by
    rw [show (1 : ℝ) - 4 * ((1 - 1 / 2) * (3 / 8 + 0)) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hG : ∀ s : Unit, (fun _ : Unit => (0 : ℝ)) s = (fun _ : Unit => (0 : ℝ)) s +
      1 / 2 * ∑ s' : Unit, (fun _ _ => (1 : ℝ)) s s' * (fun _ : Unit => (0 : ℝ)) s' := by
    intro s; simp
  have hatt := qi_attains (P := fun _ _ => (1 : ℝ)) (g := fun _ => 0) (by norm_num)
    (fun _ => by simp) hG hx
  have hN : qiN (1 / 2) (fun _ : Unit => (0 : ℝ)) (3 / 8) () = 3 / 4 := by
    simp only [qiN]; rw [hs]; norm_num
  rw [hN] at hatt
  refine ⟨hatt, fun Φ => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩, ?_, by norm_num⟩
  have hd := qi_hasDerivAt (G := fun _ : Unit => (0 : ℝ)) (s := ()) (by norm_num) hx
  rw [hs] at hd
  convert hd using 1
  norm_num

end LS.RamseyRevisited
