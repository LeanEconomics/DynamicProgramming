/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDistributionDynamics.TransitionModel
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Aggregate uncertainty: the Krusell–Smith economy (HM §9.4)

Heer and Maußner (HM), §9.4, pp. 505–517. The joint process of aggregate technology
`Z ∈ {Z^g, Z^b}` and employment `ε ∈ {e, u}` is a Markov chain `p_{(Z,ε),(Z′,ε′)}` on four
states; here `ε = true` is employment and `ε = false` unemployment.

* (9.20)–(9.21): Cobb–Douglas prices with technology `Z`; factor payments exhaust
  `Y − δK` (`eq_9_21_factor_income`).
* Footnote 21, p. 508: `p_{ZZ′}` is the sum of either ROW of the `(Z, Z′)` block of `Γ`
  (`fn21_row`); the sum of all four elements of the block, as printed, is `2p_{ZZ′}`
  (`fn21_block_sum`), never `p_{ZZ′}` unless it is zero (`fn21_printed`).
* (9.24) and the law of large numbers, p. 508: `ar_nextU` is next period's unemployment rate
  among agents who move from `Z` to `Z′`; the masses add to one (`eq_9_24_mass`); under (9.24)
  unemployment is `u_{Z_t}` along every technology path started at `u_{Z_0}`
  (`eq_9_24_path`), so aggregate employment depends on `Z` only (footnote 22).
* Calibration, pp. 513–514: with unemployed agents staying unemployed from good to bad times,
  (9.24) gives `p_{(g,e),(b,e)}/p_{gb} = (1 − u_b)/(1 − u_g)` (`ks_calib_gb`); with employed
  agents staying employed from bad to good times, `p_{(b,u),(g,u)}/p_{bg} = u_g/u_b`
  (`ks_calib_bg`); both are probabilities iff `u_g ≤ u_b` (`ks_calib_feasible`).
* The printed employment matrices, p. 513: the second row of `Γ(ε′|Z^g, Z^g)` sums to `1.0073`
  (`ks_good_row_printed`); the stated `u_g = 3.86%` follows from `p_ue = 0.9581`, i.e.
  `p_uu = 0.0419` (`ks_ug`), not from `p_uu = 0.0492` (`ks_ug_printed`); `u_b = 10.73%`
  (`ks_ub`); (9.28) has mean duration five years (`eq_9_28_duration`).
* `ks_chain`: the full four-state chain of the corrected calibration, row-stochastic and
  satisfying (9.24) for all four `(Z, Z′)` (`ks_chain_stochastic`, `ks_chain_restriction`).
* p. 510: the initial capital stock is computed from "`1/β − δ = α(L/K)^{1−α}`"; with the
  steady-state Euler equation `1/β = 1 + r`, `r = α(L/K)^{1−α} − δ`, the left side is
  `1/β − 1 + δ`; both hold only if `δ = 1/2` (`p510_initial_K_printed`), and at the book's
  calibration the printed rule gives `K < L = 0.95` while the correct one gives `K > 2.4`
  (`p510_initial_K_values`), against a simulated mean `K̄ = 4.30`.
-/

namespace HM.DistributionDynamics

open Real

/-- HM, (9.20)–(9.21), p. 506: with technology `Z`, `w = Z(1 − α)(K/L)^α`,
`r = Zα(L/K)^{1−α} − δ`, factor payments exhaust output net of depreciation,
`wL + (r + δ)K = ZK^αL^{1−α}`. -/
theorem eq_9_21_factor_income {Z α δ K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    Z * tm_w α K L * L + (Z * α * (L / K) ^ (1 - α) - δ + δ) * K =
      Z * (K ^ α * L ^ (1 - α)) := by
  have h := ex_9_3_1_factor_income (α := α) (δ := 0) hK hL
  unfold tm_r at h
  rw [← h]
  ring

variable {Z : Type*}

/-- HM, footnote 21, p. 508: if the rows of each `(Z, Z′)` block sum to `p_{ZZ′}` (employment
transitions conditional on `(Z, Z′)`), then `p_{ZZ′}` is the sum of either row of the block. -/
theorem fn21_row {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ}
    (hblock : ∀ z ε z', p (z, ε) (z', true) + p (z, ε) (z', false) = pZ z z') (z z' : Z)
    (ε : Bool) : pZ z z' = p (z, ε) (z', true) + p (z, ε) (z', false) := (hblock z ε z').symm

/-- HM, footnote 21, p. 508: the sum of all four elements of the `(Z, Z′)` block is
`2p_{ZZ′}`. -/
theorem fn21_block_sum {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ}
    (hblock : ∀ z ε z', p (z, ε) (z', true) + p (z, ε) (z', false) = pZ z z') (z z' : Z) :
    p (z, true) (z', true) + p (z, true) (z', false) + p (z, false) (z', true) +
      p (z, false) (z', false) = 2 * pZ z z' := by
  linarith [hblock z true z', hblock z false z']

/-- HM, footnote 21, p. 508, printed: "`p_{Z^gZ^g}` is equal to the sum of the elements in the
upper left `2 × 2` submatrix of `Γ`" is false whenever `p_{Z^gZ^g} ≠ 0`; with (9.28),
`p_{gg} = 0.8`, the block sums to `1.6`. -/
theorem fn21_printed {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ}
    (hblock : ∀ z ε z', p (z, ε) (z', true) + p (z, ε) (z', false) = pZ z z') {z z' : Z}
    (h : pZ z z' ≠ 0) :
    p (z, true) (z', true) + p (z, true) (z', false) + p (z, false) (z', true) +
      p (z, false) (z', false) ≠ pZ z z' := by
  rw [fn21_block_sum hblock]
  intro h2
  exact h (by linarith)

/-- HM, (9.24), p. 508: the unemployment rate in `t + 1` among agents moving from `Z` to `Z′`
when the rate in `t` is `u`, `u′ = [u p_{(Z,u),(Z′,u)} + (1 − u)p_{(Z,e),(Z′,u)}]/p_{ZZ′}`. -/
noncomputable def ar_nextU (p : Z × Bool → Z × Bool → ℝ) (pZ : Z → Z → ℝ) (u : ℝ) (z z' : Z) :
    ℝ :=
  (u * p (z, false) (z', false) + (1 - u) * p (z, true) (z', false)) / pZ z z'

/-- HM, (9.24): the employment rate in `t + 1` among agents moving from `Z` to `Z′`. -/
noncomputable def ar_nextE (p : Z × Bool → Z × Bool → ℝ) (pZ : Z → Z → ℝ) (u : ℝ) (z z' : Z) :
    ℝ :=
  (u * p (z, false) (z', true) + (1 - u) * p (z, true) (z', true)) / pZ z z'

/-- HM, (9.24): with block rows summing to `p_{ZZ′} ≠ 0`, next period's employment and
unemployment rates add to one. -/
theorem eq_9_24_mass {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ}
    (hblock : ∀ z ε z', p (z, ε) (z', true) + p (z, ε) (z', false) = pZ z z') {z z' : Z}
    (h : pZ z z' ≠ 0) (u : ℝ) : ar_nextE p pZ u z z' + ar_nextU p pZ u z z' = 1 := by
  unfold ar_nextE ar_nextU
  rw [← add_div, div_eq_one_iff_eq h]
  linear_combination u * hblock z false z' + (1 - u) * hblock z true z'

/-- HM, (9.24), p. 508, and footnote 22: if (9.24) holds for all `Z, Z′`, then along every
technology path `(Z_t)` started at `u_{Z_0}` the law-of-large-numbers unemployment rate is
`u_t = u_{Z_t}` in every period; aggregate employment `1 − u_{Z_t}` is a function of `Z_t`. -/
theorem eq_9_24_path {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ} {uZ : Z → ℝ}
    (hres : ∀ z z', ar_nextU p pZ (uZ z) z z' = uZ z') (zs : ℕ → Z) {U : ℕ → ℝ}
    (h0 : U 0 = uZ (zs 0)) (hU : ∀ t, U (t + 1) = ar_nextU p pZ (U t) (zs t) (zs (t + 1))) :
    ∀ t, U t = uZ (zs t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => rw [hU, ih, hres]

/-- HM, p. 514: with all unemployed staying unemployed from good to bad times
(`p_{(g,u),(b,u)} = p_{gb}`), (9.24) for `(Z, Z′) = (g, b)` gives
`p_{(g,e),(b,e)}/p_{gb} = (1 − u_b)/(1 − u_g)`. -/
theorem ks_calib_gb {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ} {uZ : Z → ℝ} {g b : Z}
    (hu : p (g, false) (b, false) = pZ g b)
    (he : p (g, true) (b, true) + p (g, true) (b, false) = pZ g b) (hp : pZ g b ≠ 0)
    (hug : uZ g ≠ 1) (hres : ar_nextU p pZ (uZ g) g b = uZ b) :
    p (g, true) (b, true) / pZ g b = (1 - uZ b) / (1 - uZ g) := by
  have h1 : 1 - uZ g ≠ 0 := sub_ne_zero.2 (Ne.symm hug)
  unfold ar_nextU at hres
  rw [hu, div_eq_iff hp] at hres
  rw [div_eq_div_iff hp h1]
  have : p (g, true) (b, true) = pZ g b - p (g, true) (b, false) := by linarith
  rw [this]
  linear_combination -hres

/-- HM, p. 514: with all employed staying employed from bad to good times
(`p_{(b,e),(g,u)} = 0`), (9.24) for `(Z, Z′) = (b, g)` gives
`p_{(b,u),(g,u)}/p_{bg} = u_g/u_b`. -/
theorem ks_calib_bg {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ} {uZ : Z → ℝ} {g b : Z}
    (he : p (b, true) (g, false) = 0) (hp : pZ b g ≠ 0) (hub : uZ b ≠ 0)
    (hres : ar_nextU p pZ (uZ b) b g = uZ g) :
    p (b, false) (g, false) / pZ b g = uZ g / uZ b := by
  unfold ar_nextU at hres
  rw [he, mul_zero, add_zero, div_eq_iff hp] at hres
  rw [div_eq_div_iff hp hub]
  linarith

/-- HM, p. 514: the calibrated conditional probabilities `(1 − u_b)/(1 − u_g)` and `u_g/u_b`
lie in `[0, 1]` iff `u_g ≤ u_b` (for `0 < u_g`, `u_b < 1`). -/
theorem ks_calib_feasible {ug ub : ℝ} (hg0 : 0 < ug) (hb1 : ub < 1) (hg1 : ug < 1)
    (hb0 : 0 < ub) :
    ((1 - ub) / (1 - ug) ≤ 1 ↔ ug ≤ ub) ∧ (ug / ub ≤ 1 ↔ ug ≤ ub) ∧
      0 ≤ (1 - ub) / (1 - ug) ∧ 0 ≤ ug / ub := by
  refine ⟨?_, ?_, div_nonneg (by linarith) (by linarith), div_nonneg hg0.le hb0.le⟩
  · rw [div_le_one (by linarith)]; constructor <;> intro h <;> linarith
  · rw [div_le_one hb0]

/-- HM, p. 513, printed: the second row `(0.9581, 0.0492)` of `Γ(ε′|Z^g, Z^g)` sums to
`1.0073`, not to one. -/
theorem ks_good_row_printed : (0.9581 : ℝ) + 0.0492 = 1.0073 ∧ (0.9581 : ℝ) + 0.0492 ≠ 1 := by
  norm_num

/-- HM, p. 513: the ergodic unemployment rate of `Γ(ε′|Z^g, Z^g)` with `p_eu = 0.0385` and
`p_ue = 0.9581` (so `p_uu = 0.0419`) is `p_eu/(p_eu + p_ue) ∈ (3.86%, 3.865%)`, the stated
`u_g = 3.86%`; the corrected matrix is row-stochastic. -/
theorem ks_ug : (0.0386 : ℝ) < 0.0385 / (0.0385 + 0.9581) ∧
    (0.0385 : ℝ) / (0.0385 + 0.9581) < 0.03865 ∧ (0.9581 : ℝ) + 0.0419 = 1 ∧
    (0.9615 : ℝ) + 0.0385 = 1 := by
  norm_num

/-- HM, p. 513, printed: reading the printed `p_uu = 0.0492` as correct (`p_ue = 0.9508`) gives
`u_g > 3.89%`, not the stated `3.86%`; the misprint is in `p_uu`. -/
theorem ks_ug_printed : (0.0389 : ℝ) < 0.0385 / (0.0385 + (1 - 0.0492)) := by norm_num

/-- HM, p. 513: the ergodic unemployment rate of `Γ(ε′|Z^b, Z^b)` is
`0.0475/(0.0475 + 0.3952) ∈ (10.72%, 10.735%)`, the stated `u_b = 10.73%`. -/
theorem ks_ub : (0.1072 : ℝ) < 0.0475 / (0.0475 + 0.3952) ∧
    (0.0475 : ℝ) / (0.0475 + 0.3952) < 0.10735 ∧ (0.9525 : ℝ) + 0.0475 = 1 ∧
    (0.3952 : ℝ) + 0.6048 = 1 := by
  norm_num

/-- HM, (9.28), p. 513: booms and recessions with persistence `0.8` last `1/(1 − 0.8) = 5`
years on average (Ch 8's `fn22_duration`). -/
theorem eq_9_28_duration :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * (0.8 : ℝ) ^ k * (1 - 0.8)) (1 / (1 - 0.8)) ∧
      (1 : ℝ) / (1 - 0.8) = 5 :=
  ⟨(HM.StationaryDistributions.fn22_duration (by norm_num) (by norm_num)).1, by norm_num⟩

/-- The ergodic unemployment rates of the corrected calibration, `u_g = 385/9966`,
`u_b = 475/4427` (HM, p. 513). -/
noncomputable def ks_u (z : Bool) : ℝ := if z then 385 / 9966 else 475 / 4427

/-- HM, pp. 513–514: the four-state chain of the corrected calibration (`true` = good times /
employed): within a regime `p = 0.8·Γ(ε′|Z, Z)` with the matrices of p. 513 (`p_uu = 0.0419`
in good times); from good to bad times the unemployed stay unemployed and
`p_{(g,e),(b,e)} = 0.2(1 − u_b)/(1 − u_g)`; from bad to good times the employed stay employed
and `p_{(b,u),(g,u)} = 0.2u_g/u_b`. -/
noncomputable def ks_chain : Bool × Bool → Bool × Bool → ℝ := fun x y =>
  match x.1, x.2, y.1, y.2 with
  | true, true, true, true => 0.8 * 0.9615
  | true, true, true, false => 0.8 * 0.0385
  | true, false, true, true => 0.8 * 0.9581
  | true, false, true, false => 0.8 * 0.0419
  | false, true, false, true => 0.8 * 0.9525
  | false, true, false, false => 0.8 * 0.0475
  | false, false, false, true => 0.8 * 0.3952
  | false, false, false, false => 0.8 * 0.6048
  | true, true, false, true => 0.2 * (1 - ks_u false) / (1 - ks_u true)
  | true, true, false, false => 0.2 - 0.2 * (1 - ks_u false) / (1 - ks_u true)
  | true, false, false, true => 0
  | true, false, false, false => 0.2
  | false, true, true, true => 0.2
  | false, true, true, false => 0
  | false, false, true, true => 0.2 - 0.2 * ks_u true / ks_u false
  | false, false, true, false => 0.2 * ks_u true / ks_u false

/-- The technology chain (9.28): `p_{ZZ′} = 0.8` if `Z′ = Z`, `0.2` otherwise. -/
noncomputable def ks_pZ (z z' : Bool) : ℝ := if z = z' then 0.8 else 0.2

/-- HM, pp. 513–514: the corrected Krusell–Smith chain is row-stochastic and its `(Z, Z′)`
blocks have row sums `p_{ZZ′}` of (9.28). -/
theorem ks_chain_stochastic :
    (∀ x y, 0 ≤ ks_chain x y) ∧ (∀ z ε z', ks_chain (z, ε) (z', true) +
      ks_chain (z, ε) (z', false) = ks_pZ z z') ∧
    ∀ x, ∑ y, ks_chain x y = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> norm_num [ks_chain, ks_u]
  · rintro (_ | _) (_ | _) (_ | _) <;> norm_num [ks_chain, ks_pZ, ks_u]
  · rintro ⟨_ | _, _ | _⟩ <;>
      simp [Fintype.sum_prod_type, ks_chain, ks_u] <;> norm_num

/-- HM, (9.24), pp. 508 and 514: the corrected Krusell–Smith chain satisfies the restriction
(9.24) for all four `(Z, Z′)` with `u_g = 385/9966`, `u_b = 475/4427`; hence (`eq_9_24_path`)
unemployment is `u_{Z_t}` along every technology path. -/
theorem ks_chain_restriction : ∀ z z', ar_nextU ks_chain ks_pZ (ks_u z) z z' = ks_u z' := by
  rintro (_ | _) (_ | _) <;> norm_num [ar_nextU, ks_chain, ks_pZ, ks_u]

/-- HM, p. 510, printed: the equation `1/β − δ = α(L/K)^{1−α}` and the steady-state
conditions `β(1 + r) = 1`, `r = α(L/K)^{1−α} − δ` hold together only if `δ = 1/2`. -/
theorem p510_initial_K_printed {α β δ x : ℝ} (hβ : β ≠ 0) (hprinted : 1 / β - δ = α * x)
    (heuler : β * (1 + (α * x - δ)) = 1) : δ = 1 / 2 := by
  have : 1 + (α * x - δ) = 1 / β := by field_simp; linarith
  linarith

/-- HM, p. 510, with `α = 0.36`, `β = 0.96`, `δ = 0.1`: the printed rule
`K/L = (α/(1/β − δ))^{1/(1−α)}` gives `K/L < 1` (so `K < L = 0.95`), while the steady-state
rule `K/L = (α/(1/β − 1 + δ))^{1/(1−α)}` gives `K/L > 2.54` (so `K > 2.4`), against the
simulated mean `K̄ = 4.30`. -/
theorem p510_initial_K_values :
    (0.36 / (1 / 0.96 - 0.1) : ℝ) ^ (1 / (1 - 0.36) : ℝ) < 1 ∧
      (2.54 : ℝ) < (0.36 / (1 / 0.96 - 1 + 0.1) : ℝ) ^ (1 / (1 - 0.36) : ℝ) := by
  constructor
  · exact rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  · have hb : (1 : ℝ) ≤ 0.36 / (1 / 0.96 - 1 + 0.1) := by norm_num
    calc (2.54 : ℝ) < 0.36 / (1 / 0.96 - 1 + 0.1) := by norm_num
      _ = (0.36 / (1 / 0.96 - 1 + 0.1) : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hb (by norm_num)

end HM.DistributionDynamics
