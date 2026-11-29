/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumI.QuadraticAdjustment

/-!
# The competitive firm with adjustment costs

Ljungqvist and Sargent (LS), §7.2, pp. 226–228, equations (7.2.1)–(7.2.9).

A price-taking firm chooses output `y_{t+1}` to maximise `∑ βᵗR_t`,
`R_t = p_ty_t − .5d(y_{t+1} − y_t)²` (7.2.1)–(7.2.2), with `p_t = A₀ − A₁Y_t` (7.2.3) and the
perceived law `Y_{t+1} = H₀ + H₁Y_t` (7.2.4) (`lawH`). We solve the firm's problem in closed
form. With `κ₂ = A₁βH₁/(d(1 − βH₁))` and
`κ₀ = β(A₀(1 − βH₁) − A₁H₀)/(d(1 − β)(1 − βH₁))`, the policy (7.2.9) is

`h(y, Y) = y + κ₀ − κ₂Y`

(`firmH`): output has a unit root in the firm's own state. For `0 < β < 1`, `d > 0`,
`|H₁| ≤ 1` we prove:

* the Euler equation (7.2.7) along the policy path (`eq_7_2_7`) and the transversality
  condition (7.2.8) (`eq_7_2_8`);
* optimality against every admissible path (`firm_optimal`, by `qa_sufficient`);
* the Bellman equation (7.2.5): the value `v` of the policy satisfies it and `h` attains the
  maximum (`eq_7_2_5`);
* the Benveniste–Scheinkman formula `v_y(y, Y) = A₀ − A₁Y + d(y' − y)` (p. 227) (`firm_envelope`)
  and the Euler equation (7.2.6) in functional form (`eq_7_2_6`).

**Departure.** The text appeals to Benveniste–Scheinkman (Chapter 3), which assumes bounded
returns. The returns here are unbounded; the results are proved directly, against the admissible
class `βᵗy_t² → 0`.
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology

/-- The perceived law of motion (7.2.4), `H(Y) = H₀ + H₁Y`. -/
noncomputable def lawH (H0 H1 : ℝ) : ℝ → ℝ := fun Y => H0 + H1 * Y

/-- The firm's period revenue from output `y` at aggregate output `Y`: `(A₀ − A₁Y)y` ((7.2.3) in
(7.2.2)). -/
noncomputable def firmF (A0 A1 : ℝ) : ℝ → ℝ → ℝ := fun Y y => (A0 - A1 * Y) * y

/-- `κ₂ = A₁βH₁/(d(1 − βH₁))`. -/
noncomputable def firmK2 (β d A1 H1 : ℝ) : ℝ := A1 * β * H1 / (d * (1 - β * H1))

/-- `κ₀ = β(A₀(1 − βH₁) − A₁H₀)/(d(1 − β)(1 − βH₁))`. -/
noncomputable def firmK0 (β d A0 A1 H0 H1 : ℝ) : ℝ :=
  β * (A0 * (1 - β * H1) - A1 * H0) / (d * (1 - β) * (1 - β * H1))

/-- LS, (7.2.9), p. 228: the firm's policy `h(y, Y) = y + κ₀ − κ₂Y`. -/
noncomputable def firmH (β d A0 A1 H0 H1 y Y : ℝ) : ℝ :=
  y + firmK0 β d A0 A1 H0 H1 - firmK2 β d A1 H1 * Y

/-- The policy as a Markov rule `(Y, y) ↦ h(y, Y)`. -/
noncomputable def firmPol (β d A0 A1 H0 H1 : ℝ) : ℝ → ℝ → ℝ :=
  fun Y y => firmH β d A0 A1 H0 H1 y Y

/-- The firm's output path from `(y₀, Y₀)` under the policy. -/
noncomputable def firmPath (β d A0 A1 H0 H1 y0 Y0 : ℝ) : ℕ → ℝ :=
  qaPath (lawH H0 H1) (firmPol β d A0 A1 H0 H1) Y0 y0

/-- The value `v(y, Y)` of the policy: `∑ βᵗR_t` along its path. -/
noncomputable def firmV (β d A0 A1 H0 H1 y Y : ℝ) : ℝ :=
  qaValue (firmF A0 A1) (lawH H0 H1) (firmPol β d A0 A1 H0 H1) d β Y y

/-- The firm's return `A₀y − A₁yY − .5d(y' − y)²` of (7.2.5). -/
noncomputable def firmReturn (d A0 A1 y Y y' : ℝ) : ℝ := A0 * y - A1 * y * Y - d / 2 * (y' - y) ^ 2

theorem firm_one_sub_ne {β H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hH : |H1| ≤ 1) :
    0 < 1 - β * H1 := by
  have := (abs_le.1 hH).2
  nlinarith

/-- The algebraic core of the Euler equation: for every `Y`,
`−d(κ₀ − κ₂Y) + β(A₀ − A₁H(Y) + d(κ₀ − κ₂H(Y))) = 0`. -/
theorem firm_euler_alg {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (Y : ℝ) :
    -d * (firmK0 β d A0 A1 H0 H1 - firmK2 β d A1 H1 * Y) +
      β * (A0 - A1 * lawH H0 H1 Y + d * (firmK0 β d A0 A1 H0 H1 -
        firmK2 β d A1 H1 * lawH H0 H1 Y)) = 0 := by
  have h1 := firm_one_sub_ne hβ0 hβ1 hH
  have h2 : (1 - β) ≠ 0 := by linarith
  simp only [firmK0, firmK2, lawH]
  field_simp
  ring

/-- The aggregate path `Y_t = Hᵗ(Y₀)` is polynomially bounded when `|H₁| ≤ 1`. -/
theorem firm_Y_pb (H0 : ℝ) {H1 : ℝ} (hH : |H1| ≤ 1) (Y0 : ℝ) :
    PolyBounded fun t => (lawH H0 H1)^[t] Y0 := by
  refine qa_pb_rec (w := fun _ => H0) (qa_pb_const H0) fun t => ?_
  rw [Function.iterate_succ_apply']
  simp only [lawH]
  calc |H0 + H1 * (lawH H0 H1)^[t] Y0| ≤ |H0| + |H1| * |(lawH H0 H1)^[t] Y0| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ |H0| + 1 * |(lawH H0 H1)^[t] Y0| := by gcongr
    _ = _ := by ring

theorem firmPath_succ (β d A0 A1 H0 H1 y0 Y0 : ℝ) (t : ℕ) :
    firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1) = firmPath β d A0 A1 H0 H1 y0 Y0 t +
      firmK0 β d A0 A1 H0 H1 - firmK2 β d A1 H1 * (lawH H0 H1)^[t] Y0 := rfl

/-- The output path is polynomially bounded. -/
theorem firm_path_pb (β d A0 A1 H0 : ℝ) {H1 : ℝ} (hH : |H1| ≤ 1) (y0 Y0 : ℝ) :
    PolyBounded (firmPath β d A0 A1 H0 H1 y0 Y0) := by
  refine qa_pb_rec (qa_pb_sub (qa_pb_const (firmK0 β d A0 A1 H0 H1))
    (qa_pb_mul (qa_pb_const (firmK2 β d A1 H1)) (firm_Y_pb H0 hH Y0))) fun t => ?_
  rw [firmPath_succ]
  calc _ = |firmPath β d A0 A1 H0 H1 y0 Y0 t + (firmK0 β d A0 A1 H0 H1 -
        firmK2 β d A1 H1 * (lawH H0 H1)^[t] Y0)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

/-- The prices `p_t = A₀ − A₁Y_t` along the aggregate path. -/
noncomputable def firmPrice (A0 A1 H0 H1 Y0 : ℝ) : ℕ → ℝ := fun t => A0 - A1 * (lawH H0 H1)^[t] Y0

theorem firm_price_pb (A0 A1 H0 : ℝ) {H1 : ℝ} (hH : |H1| ≤ 1) (Y0 : ℝ) :
    PolyBounded (firmPrice A0 A1 H0 H1 Y0) :=
  qa_pb_sub (qa_pb_const A0) (qa_pb_mul (qa_pb_const A1) (firm_Y_pb H0 hH Y0))

theorem firm_qaF (A0 A1 H0 H1 Y0 : ℝ) (t : ℕ) (a : ℝ) :
    qaF (firmF A0 A1) (lawH H0 H1) Y0 t a = firmPrice A0 A1 H0 H1 Y0 t * a := rfl

/-- The returns along the policy path are polynomially bounded, hence summable. -/
theorem firm_R_pb (β d A0 A1 H0 : ℝ) {H1 : ℝ} (hH : |H1| ≤ 1) (y0 Y0 : ℝ) :
    PolyBounded (qaR (qaF (firmF A0 A1) (lawH H0 H1) Y0) d (firmPath β d A0 A1 H0 H1 y0 Y0)) := by
  have h := qa_pb_mul (firm_price_pb A0 A1 H0 hH Y0) (firm_path_pb β d A0 A1 H0 hH y0 Y0)
  exact qa_pb_qaR (by simpa only [firm_qaF] using h) (firm_path_pb β d A0 A1 H0 hH y0 Y0)

/-- The Euler equation along the policy path, in the form of `qaEuler`. -/
theorem firm_qaEuler {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y0 Y0 : ℝ) :
    qaEuler (firmPrice A0 A1 H0 H1 Y0) d β (firmPath β d A0 A1 H0 H1 y0 Y0) := by
  intro t
  have h := firm_euler_alg (A0 := A0) (A1 := A1) (H0 := H0) hβ0 hβ1 hd hH ((lawH H0 H1)^[t] Y0)
  simp only [qaShadow, firmPath_succ, firmPrice, Function.iterate_succ_apply']
  linear_combination h

/-- LS, (7.2.7), p. 227: along the policy path,
`−d(y_{t+1} − y_t) + β[A₀ − A₁Y_{t+1} + d(y_{t+2} − y_{t+1})] = 0`. -/
theorem eq_7_2_7 {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y0 Y0 : ℝ) (t : ℕ) :
    -d * (firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1) - firmPath β d A0 A1 H0 H1 y0 Y0 t) +
      β * (A0 - A1 * (lawH H0 H1)^[t + 1] Y0 + d * (firmPath β d A0 A1 H0 H1 y0 Y0 (t + 2) -
        firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1))) = 0 :=
  firm_qaEuler hβ0 hβ1 hd hH y0 Y0 t

/-- The growth conditions of `qa_sufficient` along the policy path. -/
theorem firm_growth {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hH : |H1| ≤ 1)
    (y0 Y0 : ℝ) :
    Tendsto (fun t => β ^ t * qaShadow (firmPrice A0 A1 H0 H1 Y0) d
      (firmPath β d A0 A1 H0 H1 y0 Y0) t ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun t => β ^ t * firmPath β d A0 A1 H0 H1 y0 Y0 t ^ 2) atTop (𝓝 0) := by
  have hy := firm_path_pb β d A0 A1 H0 hH y0 Y0
  refine ⟨qa_pb_sq_tendsto hβ0.le hβ1 ?_, qa_pb_sq_tendsto hβ0.le hβ1 hy⟩
  exact qa_pb_add (firm_price_pb A0 A1 H0 hH Y0) (qa_pb_mul (qa_pb_const d)
    (qa_pb_sub (qa_pb_shift hy) hy))

/-- LS, (7.2.8), p. 227: the transversality condition
`lim βᵗy_tv_y(y_t, Y_t) = 0`, with `v_y = A₀ − A₁Y_t + d(y_{t+1} − y_t)`, holds along the
policy path. -/
theorem eq_7_2_8 {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y0 Y0 : ℝ) :
    Tendsto (fun t => β ^ t * firmPath β d A0 A1 H0 H1 y0 Y0 t *
      (A0 - A1 * (lawH H0 H1)^[t] Y0 + d * (firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1) -
        firmPath β d A0 A1 H0 H1 y0 Y0 t))) atTop (𝓝 0) := by
  obtain ⟨hg, hy⟩ := firm_growth (A0 := A0) (A1 := A1) (d := d) hβ0 hβ1 hH y0 Y0
  have := (qa_sufficient (f := qaF (firmF A0 A1) (lawH H0 H1) Y0) hd.le hβ0.le
    (fun t a => le_of_eq (by simp only [firm_qaF]; ring))
    (firm_qaEuler hβ0 hβ1 hd hH y0 Y0) hg hy).1
  refine this.congr fun t => ?_
  simp only [qaShadow, firmPrice]
  ring

/-- Optimality of the policy path (LS pp. 227–228): it is catching-up optimal against every
admissible path from `y₀`, and has the largest value among admissible paths with summable
returns. -/
theorem firm_optimal {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y0 Y0 : ℝ) :
    (∀ y, qaAdmissible β y0 y → ∀ ε > 0, ∀ᶠ T in atTop,
        qaPartial (qaF (firmF A0 A1) (lawH H0 H1) Y0) d β y T ≤
        qaPartial (qaF (firmF A0 A1) (lawH H0 H1) Y0) d β (firmPath β d A0 A1 H0 H1 y0 Y0) T + ε)
      ∧ qaOptimal (qaF (firmF A0 A1) (lawH H0 H1) Y0) d β (firmPath β d A0 A1 H0 H1 y0 Y0) := by
  obtain ⟨hg, hy⟩ := firm_growth (A0 := A0) (A1 := A1) (d := d) hβ0 hβ1 hH y0 Y0
  have h := qa_sufficient (f := qaF (firmF A0 A1) (lawH H0 H1) Y0) hd.le hβ0.le
    (fun t a => le_of_eq (by simp only [firm_qaF]; ring))
    (firm_qaEuler hβ0 hβ1 hd hH y0 Y0) hg hy
  exact ⟨h.2.1, h.2.2 (qa_pb_summable hβ0.le hβ1 (firm_R_pb β d A0 A1 H0 hH y0 Y0))⟩

/-- LS, (7.2.5), p. 227: the value `v` of the policy satisfies the firm's Bellman equation
`v(y, Y) = max_{y'} {A₀y − A₁yY − .5d(y' − y)² + βv(y', H(Y))}`, and `h(y, Y)` attains the
maximum. -/
theorem eq_7_2_5 {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y Y : ℝ) :
    IsGreatest (Set.range fun y' => firmReturn d A0 A1 y Y y' +
        β * firmV β d A0 A1 H0 H1 y' (lawH H0 H1 Y)) (firmV β d A0 A1 H0 H1 y Y) ∧
      firmV β d A0 A1 H0 H1 y Y = firmReturn d A0 A1 y Y (firmH β d A0 A1 H0 H1 y Y) +
        β * firmV β d A0 A1 H0 H1 (firmH β d A0 A1 H0 H1 y Y) (lawH H0 H1 Y) := by
  have h := qa_bellman (F := firmF A0 A1) (Γ := lawH H0 H1) (φ := firmPol β d A0 A1 H0 H1)
    (d := d) (β := β) (fun z y => qa_pb_summable hβ0.le hβ1 (firm_R_pb β d A0 A1 H0 hH y z))
    (fun z y => (firm_growth (A0 := A0) (A1 := A1) (d := d) hβ0 hβ1 hH y z).2)
    (fun z y => (firm_optimal hβ0 hβ1 hd hH y z).2) Y y
  have hr : ∀ y', firmF A0 A1 Y y - d / 2 * (y' - y) ^ 2 = firmReturn d A0 A1 y Y y' :=
    fun y' => by simp only [firmF, firmReturn]; ring
  simp only [hr] at h
  exact ⟨h.2, h.1⟩

theorem firmPath_add (β d A0 A1 H0 H1 y0 Y0 c : ℝ) (t : ℕ) :
    firmPath β d A0 A1 H0 H1 (y0 + c) Y0 t = firmPath β d A0 A1 H0 H1 y0 Y0 t + c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [firmPath_succ, firmPath_succ, ih]; ring

/-- The value is affine in own output: `v(y, Y) = v(0, Y) + y∑βᵗp_t`. -/
theorem firmV_affine {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hH : |H1| ≤ 1)
    (y Y : ℝ) :
    firmV β d A0 A1 H0 H1 y Y = firmV β d A0 A1 H0 H1 0 Y +
      y * ∑' t, β ^ t * firmPrice A0 A1 H0 H1 Y t := by
  have hS0 := qa_pb_summable hβ0.le hβ1 (firm_R_pb β d A0 A1 H0 hH 0 Y)
  have hSp := qa_pb_summable hβ0.le hβ1 (firm_price_pb A0 A1 H0 hH Y)
  have hterm : ∀ t, β ^ t * qaR (qaF (firmF A0 A1) (lawH H0 H1) Y) d
      (qaPath (lawH H0 H1) (firmPol β d A0 A1 H0 H1) Y y) t =
      β ^ t * qaR (qaF (firmF A0 A1) (lawH H0 H1) Y) d
        (qaPath (lawH H0 H1) (firmPol β d A0 A1 H0 H1) Y 0) t + y * (β ^ t *
          firmPrice A0 A1 H0 H1 Y t) := by
    intro t
    have e1 := firmPath_add β d A0 A1 H0 H1 0 Y y t
    have e2 := firmPath_add β d A0 A1 H0 H1 0 Y y (t + 1)
    simp only [firmPath, zero_add] at e1 e2
    simp only [qaR, firm_qaF, e1, e2]
    ring
  unfold firmPath at hS0
  unfold firmV qaValue
  rw [tsum_congr hterm, hS0.tsum_add (hSp.mul_left y), tsum_mul_left]

/-- `∑ βᵗY_t = (Y₀ + βH₀/(1 − β))/(1 − βH₁)`. -/
theorem firm_tsum_Y {β H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hH : |H1| ≤ 1) (Y0 : ℝ) :
    ∑' t, β ^ t * (lawH H0 H1)^[t] Y0 = (Y0 + β * H0 / (1 - β)) / (1 - β * H1) := by
  have hS := qa_pb_summable hβ0.le hβ1 (firm_Y_pb H0 hH Y0)
  have hG := summable_geometric_of_lt_one hβ0.le hβ1
  have h1 := firm_one_sub_ne hβ0 hβ1 hH
  have hrec : ∑' t, β ^ t * (lawH H0 H1)^[t] Y0 =
      Y0 + β * (H0 / (1 - β) + H1 * ∑' t, β ^ t * (lawH H0 H1)^[t] Y0) := by
    have hsh : (fun t => β ^ (t + 1) * (lawH H0 H1)^[t + 1] Y0) =
        fun t => β * (H0 * β ^ t + H1 * (β ^ t * (lawH H0 H1)^[t] Y0)) := by
      funext t; rw [Function.iterate_succ_apply', pow_succ]; simp only [lawH]; ring
    conv_lhs => rw [hS.tsum_eq_zero_add, hsh, tsum_mul_left,
      (hG.mul_left H0).tsum_add (hS.mul_left H1), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hβ0.le hβ1]
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, div_eq_mul_inv]
  rw [eq_div_iff h1.ne']
  linear_combination hrec

/-- LS, p. 227 (the Benveniste–Scheinkman formula): `v_y(y, Y) = A₀ − A₁Y + d(h(y, Y) − y)`. -/
theorem firm_envelope {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y Y : ℝ) :
    HasDerivAt (fun y' => firmV β d A0 A1 H0 H1 y' Y)
      (A0 - A1 * Y + d * (firmH β d A0 A1 H0 H1 y Y - y)) y := by
  have hslope : ∑' t, β ^ t * firmPrice A0 A1 H0 H1 Y t =
      A0 - A1 * Y + d * (firmH β d A0 A1 H0 H1 y Y - y) := by
    have hG := summable_geometric_of_lt_one hβ0.le hβ1
    have hSY := qa_pb_summable hβ0.le hβ1 (firm_Y_pb H0 hH Y)
    have e : (fun t => β ^ t * firmPrice A0 A1 H0 H1 Y t) =
        fun t => A0 * β ^ t - A1 * (β ^ t * (lawH H0 H1)^[t] Y) := by
      funext t; simp only [firmPrice]; ring
    rw [e, (hG.mul_left A0).tsum_sub (hSY.mul_left A1), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hβ0.le hβ1, firm_tsum_Y hβ0 hβ1 hH]
    have h1 := firm_one_sub_ne hβ0 hβ1 hH
    have h2 : (1 - β) ≠ 0 := by linarith
    simp only [firmH, firmK0, firmK2]
    field_simp
    ring
  have hf : (fun y' => firmV β d A0 A1 H0 H1 y' Y) = fun y' => firmV β d A0 A1 H0 H1 0 Y +
      y' * ∑' t, β ^ t * firmPrice A0 A1 H0 H1 Y t :=
    funext fun y' => firmV_affine hβ0 hβ1 hH y' Y
  rw [hf, ← hslope]
  simpa using ((hasDerivAt_id' y).mul_const (∑' t, β ^ t * firmPrice A0 A1 H0 H1 Y t)).const_add
    (firmV β d A0 A1 H0 H1 0 Y)

/-- LS, (7.2.6), p. 227: the Euler equation `−d(y' − y) + βv_y(y', Y') = 0` at `y' = h(y, Y)`,
`Y' = H(Y)`, where `v_y` is the derivative of the value function. -/
theorem eq_7_2_6 {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y Y : ℝ) :
    -d * (firmH β d A0 A1 H0 H1 y Y - y) +
      β * deriv (fun y' => firmV β d A0 A1 H0 H1 y' (lawH H0 H1 Y))
        (firmH β d A0 A1 H0 H1 y Y) = 0 := by
  rw [(firm_envelope hβ0 hβ1 hd hH _ _).deriv]
  have h := firm_euler_alg (A0 := A0) (A1 := A1) (H0 := H0) hβ0 hβ1 hd hH Y
  simp only [firmH]
  linear_combination h

end LS.RecursiveEquilibriumI
