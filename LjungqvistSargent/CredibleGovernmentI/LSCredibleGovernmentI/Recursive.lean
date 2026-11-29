/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCredibleGovernmentI.APS
import DynamicGames.CGStokeyExample

/-!
# Recursive strategies, best and worst SPE values, and attaining the worst

LS, §§24.11–24.14.3, pp. 1040–1050.

Recursive strategies are Miao's (`DynamicGames`, `CGRecursive`): `cg_recStrat zh zg Vf v` is the
profile of `(φ, v)` with `φ = (zʰ, zᵍ, V)`; the state map is `Vf` since `V` names the value set.

* Definition 11 and (24.11.1)–(24.11.3): `definition_24_11`, `eq_24_11_2`, `eq_24_11_3`.
* **Definition 12** (p. 1042). The "if" direction is false as printed (conditions (1)–(3) at the
  initial state only): `definition_24_12_counterexample` (Miao's counterexample, in Stokey's
  example at `δ = 0.9`). Proved: the corrected "if" direction, with the conditions at every state
  of a bounded set closed under `V` and promise keeping (`definition_24_12_if`), and the "only if"
  direction (`definition_24_12_only_if`).
* §24.12.1: Nash repetition as a recursive SPE (`rs_nash_recursive`).
* §24.12.2: under (24.12.1) the trigger strategy is a recursive SPE with value `v^b`
  (`eq_24_12_1`); (24.12.2) is the case of equality (`eq_24_12_2`).
* §24.12.3: the stick-and-carrot strategy (24.12.3)–(24.12.4) is an SPE with value `ṽ` when both
  the stick's and the carrot's incentive constraints hold (`eq_24_12_4`); the book imposes only
  the stick's, which does not suffice (`eq_24_12_4_counterexample`, Miao's counterexample at
  `δ = 0.9`); it is self-enforcing (`rs_stickCarrot_selfEnforcing`).
* §24.13: `V ⊆ [min_C r, r(x^R, y^R)]` (`rs_V_subset_Icc`); the worst value
  `v̲ = min_y r(h(y), H(h(y))) = min_y max_η r(h(y), η)` when the binding continuation `v₁` is an
  SPE value (`eq_24_13_3`, footnote 16); the best value is self-rewarding (`rs_vmax`); (24.13.4)
  (`eq_24_13_4`) and the bound on the temptation as `δ ↘ 0` (`rs_temptation_small_delta`); the
  four equations (24.13.5)–(24.13.8) (`eq_24_13_5`).
* §24.14: a recursive strategy that punishes every deviation with the worst value
  (`rs_punish`, `rs_punish_spe`); method 1's continuation values
  `v_{j+1} = (v_j − (1 − δ) r[h(y#), y#])/δ` (`rs_m1`, `rs_m1_closed`, `rs_m1_mono`,
  `rs_m1_unbounded`; step 2 of §24.14.1 is printed with `v₂` where `v₁` is meant); and
  methods 1–3 as SPEs attaining `v̲` (`rs_method1`, `rs_method2`, `rs_method3`), with the incentive
  constraints at the prescriptions of step 4 / `y**` / `ỹ` as explicit hypotheses (the book says
  only "it can be checked").
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

variable {X Y : Type*}

/-- **Definition 11** and (24.11.1) (LS, p. 1040): the outcome path of the recursive strategy
`(φ, v₁)` is `x_t = zʰ(v_t)`, `y_t = zᵍ(v_t)` with `v_{t+1} = V(v_t, x_t, y_t)`. -/
theorem definition_24_11 (zh : ℝ → X) (zg : ℝ → Y) (Vf : ℝ → X → Y → ℝ) (v : ℝ) (n : ℕ) :
    cg_path (cg_recStrat zh zg Vf v) n =
        (zh (cg_recSeq zh zg Vf v n), zg (cg_recSeq zh zg Vf v n)) ∧
      cg_recSeq zh zg Vf v 0 = v ∧
      cg_recSeq zh zg Vf v (n + 1) = Vf (cg_recSeq zh zg Vf v n)
        (zh (cg_recSeq zh zg Vf v n)) (zg (cg_recSeq zh zg Vf v n)) :=
  definition_21_4_5 zh zg Vf v n

/-- LS, (24.11.2), p. 1041: `V_g(φ, v) = (1 − δ) r(zʰ(v), zᵍ(v)) + δ V_g(φ, V[v, zʰ(v), zᵍ(v)])`. -/
theorem eq_24_11_2 {δ M : ℝ} {r : X → Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (zh : ℝ → X) (zg : ℝ → Y) (Vf : ℝ → X → Y → ℝ) (v : ℝ) :
    cg_U δ r (cg_recStrat zh zg Vf v) = (1 - δ) * r (zh v) (zg v) +
      δ * cg_U δ r (cg_recStrat zh zg Vf (Vf v (zh v) (zg v))) := by
  rw [cg_U_rec hδ0 hδ1 hM, cg_recStrat_cont_single]
  rfl

/-- LS, (24.11.3), p. 1041: if the states stay in a bounded set `S` on which promise keeping
`s = (1 − δ) r(zʰ(s), zᵍ(s)) + δ V(s, zʰ(s), zᵍ(s))` holds, then the state is a promised value:
`v = V_g(φ, v)`. -/
theorem eq_24_11_3 {δ M K : ℝ} {r : X → Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) {zh : ℝ → X} {zg : ℝ → Y} {Vf : ℝ → X → Y → ℝ} {S : Set ℝ}
    (hK : ∀ s ∈ S, |s| ≤ K) (hinv : ∀ s ∈ S, ∀ ξ η, Vf s ξ η ∈ S)
    (hpk : ∀ s ∈ S, (1 - δ) * r (zh s) (zg s) + δ * Vf s (zh s) (zg s) = s) :
    ∀ v ∈ S, v = cg_U δ r (cg_recStrat zh zg Vf v) :=
  fun v hv => (cg_recStrat_value hδ0 hδ1 hM hK hinv hpk v hv).symm

/-- **Definition 12** (LS, p. 1042), "if" direction, corrected: if on a bounded set `S` of
states, closed under `V`, promise keeping and conditions (1) and (3) hold at every state, then from
every `v ∈ S` the recursive strategy is an SPE with value `v`. -/
theorem definition_24_12_if {δ M K : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {zh : ℝ → X} {zg : ℝ → Y} {Vf : ℝ → X → Y → ℝ}
    {S : Set ℝ} (hK : ∀ s ∈ S, |s| ≤ K) (hinv : ∀ s ∈ S, ∀ ξ η, Vf s ξ η ∈ S)
    (hpk : ∀ s ∈ S, (1 - δ) * r (zh s) (zg s) + δ * Vf s (zh s) (zg s) = s)
    (hC : ∀ s ∈ S, (zh s, zg s) ∈ C)
    (hIC : ∀ s ∈ S, ∀ η, (1 - δ) * r (zh s) η + δ * Vf s (zh s) η ≤ s) :
    ∀ v ∈ S, ls_IsSPE δ r C (cg_recStrat zh zg Vf v) ∧ cg_U δ r (cg_recStrat zh zg Vf v) = v := by
  intro v hv
  obtain ⟨h1, h2⟩ := cg_recursive_spe hδ0 hδ1 hM hK hinv hpk hC hIC v hv
  exact ⟨(definition_24_6 hδ0 hδ1 hM _).2 h1, h2⟩

/-- **Definition 12** (LS, p. 1042), "only if" direction: if the states are promised values
(promise keeping on a bounded set `S ∋ v` closed under `V`) and `(φ, v)` is an SPE, then
`v ∈ V`, (1) `(zʰ(v), zᵍ(v)) ∈ C`, (2) every `V(v, ξ, η) ∈ V` and (3) (24.11.4) holds. -/
theorem definition_24_12_only_if {δ M K : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {zh : ℝ → X} {zg : ℝ → Y} {Vf : ℝ → X → Y → ℝ}
    {S : Set ℝ} (hK : ∀ s ∈ S, |s| ≤ K) (hinv : ∀ s ∈ S, ∀ ξ η, Vf s ξ η ∈ S)
    (hpk : ∀ s ∈ S, (1 - δ) * r (zh s) (zg s) + δ * Vf s (zh s) (zg s) = s) {v : ℝ}
    (hv : v ∈ S) (hspe : ls_IsSPE δ r C (cg_recStrat zh zg Vf v)) :
    v ∈ ls_V δ r C ∧ (zh v, zg v) ∈ C ∧ (∀ ξ η, Vf v ξ η ∈ ls_V δ r C) ∧
      ∀ η, (1 - δ) * r (zh v) η + δ * Vf v (zh v) η ≤ v := by
  rw [aps_V_eq hδ0 hδ1 hM]
  exact cg_recursive_spe_only_if hδ0 hδ1 hM hK hinv hpk hv
    ((definition_24_6 hδ0 hδ1 hM _).1 hspe)

/-- **Definition 12** as printed is false in the "if" direction (LS, p. 1042). In Stokey's
example (Miao's Example 21.4.2) at `δ = 0.9`, the recursive strategy with `zʰ(8) = x_M`,
`zʰ(v) = x_H` otherwise, `zᵍ ≡ y_M`, `V(v, x, y) = 8` if `x = x_M` and `0` otherwise satisfies
`v = 8 ∈ V` and (1)–(3) at `v`, but is not an SPE: after `(x_H, y_M)` the state is `0` and the
prescribed `(x_H, y_M)` is not competitive. -/
theorem definition_24_12_counterexample :
    (8 : ℝ) ∈ ls_V (9 / 10) cg_r422 cg_C422 ∧ (cg_cexZh 8, (1 : Fin 3)) ∈ cg_C422 ∧
      (∀ y, cg_cexV 8 (cg_cexZh 8) y ∈ ls_V (9 / 10) cg_r422 cg_C422) ∧
      (8 : ℝ) = (1 - 9 / 10) * cg_r422 (cg_cexZh 8) 1 + 9 / 10 * cg_cexV 8 (cg_cexZh 8) 1 ∧
      (∀ y, (1 - 9 / 10) * cg_r422 (cg_cexZh 8) y + 9 / 10 * cg_cexV 8 (cg_cexZh 8) y ≤ 8) ∧
      ¬ ls_IsSPE (9 / 10) cg_r422 cg_C422 (cg_recStrat cg_cexZh (fun _ => 1) cg_cexV 8) := by
  have hδ0 : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hδ1 : (9 / 10 : ℝ) < 1 := by norm_num
  rw [aps_V_eq hδ0 hδ1 cg_r422_abs_le, definition_24_6 hδ0 hδ1 cg_r422_abs_le]
  exact cg_definition_21_4_5_counterexample

/-- LS, §24.12.1, p. 1044: `v₁ = v^N`, `zʰ ≡ x^N`, `zᵍ ≡ y^N`, `V ≡ v^N` is a recursive SPE with
value `v^N`; condition (3) collapses to `r(x^N, y^N) ≥ r(x^N, H(x^N))`. -/
theorem rs_nash_recursive {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xN : X} {yN : Y} (hN : cg_IsNash C r xN yN) :
    ls_IsSPE δ r C (cg_recStrat (fun _ => xN) (fun _ => yN) (fun _ _ _ => r xN yN) (r xN yN)) ∧
      cg_U δ r (cg_recStrat (fun _ => xN) (fun _ => yN) (fun _ _ _ => r xN yN) (r xN yN)) =
        r xN yN := by
  have h1 : 0 ≤ 1 - δ := by linarith
  refine definition_24_12_if (S := {r xN yN}) (K := |r xN yN|) hδ0 hδ1 hM
    (fun s hs => by rw [hs]) (fun _ _ _ _ => rfl) (fun s hs => by rw [hs]; ring)
    (fun _ _ => hN.1) (fun s hs η => ?_) _ rfl
  rw [hs]
  have := hN.2 η
  nlinarith

/-- LS, (24.12.1), p. 1044 (Barro–Gordon, Stokey). With a Nash equilibrium `(x^N, y^N)`, a
competitive `(x^b, y^b)` with `v^b = r(x^b, y^b)`, `H(x^b)` a best response to `x^b`, and
`r(x^b, H(x^b)) − r(x^b, y^b) ≤ (δ/(1 − δ))(v^b − v^N)`, the recursive trigger strategy (play
`(x^b, y^b)` while the state is `v^b`, move to `v^N` after any other outcome) is an SPE with value
`v^b`. -/
theorem eq_24_12_1 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) {xb xN : X} {yb yN Hb : Y} (hb : (xb, yb) ∈ C)
    (hN : cg_IsNash C r xN yN) (hH : ∀ η, r xb η ≤ r xb Hb)
    (h241 : r xb Hb - r xb yb ≤ δ / (1 - δ) * (r xb yb - r xN yN)) :
    ls_IsSPE δ r C (cg_recStrat (cg_trigZh (r xb yb) xb xN) (cg_trigZg (r xb yb) yb yN)
        (cg_trigV (r xb yb) (r xN yN) xb yb) (r xb yb)) ∧
      cg_U δ r (cg_recStrat (cg_trigZh (r xb yb) xb xN) (cg_trigZg (r xb yb) yb yN)
        (cg_trigV (r xb yb) (r xN yN) xb yb) (r xb yb)) = r xb yb := by
  have hIC : ∀ η, (1 - δ) * r xb η + δ * r xN yN ≤ r xb yb := by
    rw [eq_24_7_3 hδ1]
    exact fun η => (sub_le_sub_right (hH η) _).trans h241
  obtain ⟨h1, h2⟩ := example_21_4_5 hδ0 hδ1 hM hb hN.1 hN.2 hIC
  exact ⟨(definition_24_6 hδ0 hδ1 hM _).2 h1, h2⟩

/-- LS, (24.12.2), p. 1045: with `H(x^b)` a best response, the incentive constraint (24.12.1)
holds iff `v^b = r(x^b, y^b) ≥ (1 − δ) r(x^b, H(x^b)) + δ v^N`; the best value supportable by
reversion to Nash makes this an equality. -/
theorem eq_24_12_2 {δ : ℝ} {r : X → Y → ℝ} (hδ1 : δ < 1) (xb : X) (yb Hb : Y) (vN : ℝ) :
    r xb Hb - r xb yb ≤ δ / (1 - δ) * (r xb yb - vN) ↔
      (1 - δ) * r xb Hb + δ * vN ≤ r xb yb := by
  have h1 : 0 < 1 - δ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

/-- LS, (24.12.3)–(24.12.4), p. 1046, corrected. Let the stick `(x#, y#)` and the carrot
`(x^R, y^R)` be competitive, `v^R = r(x^R, y^R)` and `ṽ = (1 − δ) r(x#, y#) + δ v^R`. If the
stick's constraint (24.12.3) `ṽ ≥ (1 − δ) r(x#, η) + δṽ` and the carrot's constraint
`v^R ≥ (1 − δ) r(x^R, η) + δṽ` hold for all `η`, the stick-and-carrot strategy (24.12.4) is an
SPE with value `ṽ`. The book imposes only (24.12.3) (see `eq_24_12_4_counterexample`). -/
theorem eq_24_12_4 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) {xR xs : X} {yR ys : Y} (hR : (xR, yR) ∈ C) (hs : (xs, ys) ∈ C)
    (hstick : ∀ η, (1 - δ) * r xs η + δ * ((1 - δ) * r xs ys + δ * r xR yR) ≤
      (1 - δ) * r xs ys + δ * r xR yR)
    (hcarrot : ∀ η, (1 - δ) * r xR η + δ * ((1 - δ) * r xs ys + δ * r xR yR) ≤ r xR yR) :
    ls_IsSPE δ r C (cg_recStrat (cg_scZh (r xR yR) xR xs) (cg_scZg (r xR yR) yR ys)
        (cg_scV (r xR yR) ((1 - δ) * r xs ys + δ * r xR yR) xR xs yR ys)
        ((1 - δ) * r xs ys + δ * r xR yR)) ∧
      cg_U δ r (cg_recStrat (cg_scZh (r xR yR) xR xs) (cg_scZg (r xR yR) yR ys)
        (cg_scV (r xR yR) ((1 - δ) * r xs ys + δ * r xR yR) xR xs yR ys)
        ((1 - δ) * r xs ys + δ * r xR yR)) = (1 - δ) * r xs ys + δ * r xR yR := by
  obtain ⟨h1, h2⟩ := example_21_4_6 hδ0 hδ1 hM hR hs hstick hcarrot
  exact ⟨(definition_24_6 hδ0 hδ1 hM _).2 h1, h2⟩

/-- The stick-and-carrot SPE of LS p. 1046 as printed is incomplete: in Stokey's example at
`δ = 0.9`, with the stick `(x_H, y_H)` and the carrot `(x_L, y_L)`,
`ṽ = 0.1 · 0 + 0.9 · 9.7 = 8.73` satisfies (24.12.3), but the strategy (24.12.4) is not an SPE:
in the carrot phase deviating to `y_M` pays `0.1 · 30 + 0.9 · 8.73 = 10.857 > 9.7`. -/
theorem eq_24_12_4_counterexample :
    (∀ η, (1 - 9 / 10) * cg_r422 0 η + 9 / 10 * ((1 - 9 / 10) * cg_r422 0 0 + 9 / 10 *
      cg_r422 2 2) ≤ (1 - 9 / 10) * cg_r422 0 0 + 9 / 10 * cg_r422 2 2) ∧
      ¬ ls_IsSPE (9 / 10) cg_r422 cg_C422 (cg_recStrat (cg_scZh (cg_r422 2 2) 2 0)
        (cg_scZg (cg_r422 2 2) 2 0)
        (cg_scV (cg_r422 2 2) ((1 - 9 / 10) * cg_r422 0 0 + 9 / 10 * cg_r422 2 2) 2 0 2 0)
        ((1 - 9 / 10) * cg_r422 0 0 + 9 / 10 * cg_r422 2 2)) := by
  rw [definition_24_6 (by norm_num) (by norm_num) cg_r422_abs_le]
  exact cg_example_21_4_6_counterexample

/-- LS, p. 1046: "the equilibrium is self-enforcing": after any deviation from the prescribed
first-period pair, the stick-and-carrot strategy restarts. -/
theorem rs_stickCarrot_selfEnforcing (vR vt : ℝ) (xR xs : X) (yR ys : Y) :
    ls_SelfEnforcing (cg_recStrat (cg_scZh vR xR xs) (cg_scZg vR yR ys)
      (cg_scV vR vt xR xs yR ys) vt) := by
  classical
  intro q hq
  rw [cg_recStrat_cont_single]
  congr 1
  unfold cg_scV
  have hq' : ¬ (q.1 = cg_scZh vR xR xs vt ∧ q.2 = cg_scZg vR yR ys vt) := by
    rintro ⟨h1, h2⟩
    exact hq (Prod.ext h1 h2)
  simp only [hq', ↓reduceIte]

/-- LS, §24.13, claim 1, p. 1047: `V ⊆ [min_{(x, y) ∈ C} r(x, y), r(x^R, y^R)]`. -/
theorem rs_V_subset_Icc {δ M a : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (ha : ∀ q ∈ C, a ≤ r q.1 q.2) {xR : X} {yR : Y}
    (hR : cg_IsRamsey C r xR yR) : ls_V δ r C ⊆ Set.Icc a (r xR yR) := by
  rw [aps_V_eq hδ0 hδ1 hM]
  exact cg_V_subset_Icc hδ0 hδ1 hM fun q hq => ⟨ha q hq, hR.2 q hq⟩

/-- LS, (24.13.1)–(24.13.3) and footnote 16, p. 1047. Let `(x#, y#) ∈ C` with
`c = r(x#, H(x#)) = max_η r(x#, η)`, and suppose every competitive `(x, y)` has a deviation worth
at least `c` (`c = min_y max_η r(h(y), η)`). If the continuation `v₁` that makes the incentive
constraint bind, `(1 − δ) r(x#, y#) + δ v₁ = c`, is an SPE value, then `c` is the worst SPE
value `v̲`. -/
theorem eq_24_13_3 {δ M c v₁ : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xs : X} {ys : Y} (hs : (xs, ys) ∈ C)
    (hcle : ∀ η, r xs η ≤ c) (hlow : ∀ x y, (x, y) ∈ C → ∃ η, c ≤ r x η)
    (hv1 : v₁ ∈ ls_V δ r C) (heq : (1 - δ) * r xs ys + δ * v₁ = c) :
    IsLeast (ls_V δ r C) c := by
  rw [aps_V_eq hδ0 hδ1 hM] at hv1 ⊢
  exact cg_vmin_eq hδ0 hδ1 hM hs hcle hlow hv1 heq

/-- LS, footnote 16, p. 1047: every SPE value is at least `min_y max_η r(h(y), η)`; here, at
least any `c` such that every competitive `(x, y)` has a deviation `η` with `r(x, η) ≥ c`. -/
theorem rs_V_lower {δ M c : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (hc : ∀ x y, (x, y) ∈ C → ∃ η, c ≤ r x η) :
    ∀ v ∈ ls_V δ r C, c ≤ v := by
  rw [aps_V_eq hδ0 hδ1 hM]
  exact cg_V_lower hδ0 hδ1 hM hc

/-- LS, p. 1048: the best SPE is self-rewarding. Every competitive `(x, y)` with
`r(x, y) ≥ (1 − δ) r(x, η) + δ v̲` for all `η` gives an SPE value `r(x, y)`, and a greatest SPE
value `v̄` is the largest such `r(x, y)`. -/
theorem rs_vmax {δ M vmin vmax : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin) :
    {v | ∃ x y, (x, y) ∈ C ∧ (∀ η, (1 - δ) * r x η + δ * vmin ≤ r x y) ∧ v = r x y} ⊆
        ls_V δ r C ∧
      (IsGreatest (ls_V δ r C) vmax → IsGreatest
        {v | ∃ x y, (x, y) ∈ C ∧ (∀ η, (1 - δ) * r x η + δ * vmin ≤ r x y) ∧ v = r x y}
        vmax) := by
  rw [aps_V_eq hδ0 hδ1 hM] at hmin ⊢
  exact cg_vmax hδ0 hδ1 hM hmin

/-- LS, (24.13.4), p. 1048: solving
`(1 − δ) r[h(y), y] + δ v₁ = (1 − δ) r{h(y), H[h(y)]} + δ v̲` for `v₁` gives
`v₁ = ((1 − δ)/δ)(r{h(y), H[h(y)]} − r[h(y), y]) + v̲`. -/
theorem eq_24_13_4 {δ rmin rdev v₁ vmin : ℝ} (hδ : δ ≠ 0) :
    (1 - δ) * rmin + δ * v₁ = (1 - δ) * rdev + δ * vmin ↔
      v₁ = (1 - δ) / δ * (rdev - rmin) + vmin :=
  cg_v1_formula hδ

/-- LS, p. 1048, after (24.13.4): if `v₁ ≤ v̄`, the temptation `r{h(y), H[h(y)]} − r[h(y), y]` is
at most `(δ/(1 − δ))(v̄ − v̲)`, which vanishes as `δ ↘ 0`. -/
theorem rs_temptation_small_delta {δ rmin rdev v₁ vmin vmax : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hv1 : v₁ = (1 - δ) / δ * (rdev - rmin) + vmin) (hle : v₁ ≤ vmax) :
    rdev - rmin ≤ δ / (1 - δ) * (vmax - vmin) := by
  have h1 : 0 < 1 - δ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  have h2 : (1 - δ) / δ * (rdev - rmin) ≤ vmax - vmin := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ0] at h2
  linarith

/-- LS, (24.13.5)–(24.13.8), p. 1049: if `(x̲, y̲)`, `(x̄, ȳ)` are competitive,
`v̲ ≥ r(x̲, η)` for all `η` (`v̲ = r(h(y̲), H(h(y̲)))`),
`v̄ = ((1 − δ)/δ)(v̲ − r(x̲, y̲)) + v̲`, `v̄ = r(x̄, ȳ)` and
`v̄ ≥ (1 − δ) r(x̄, η) + δ v̲` for all `η`, then `v̲` and `v̄` are SPE values. -/
theorem eq_24_13_5 {δ M vmin vmax : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xmin xmax : X} {ymin ymax : Y}
    (hCmin : (xmin, ymin) ∈ C) (hCmax : (xmax, ymax) ∈ C) (hH : ∀ η, r xmin η ≤ vmin)
    (h2 : vmax = (1 - δ) / δ * (vmin - r xmin ymin) + vmin) (h3 : vmax = r xmax ymax)
    (h4 : ∀ η, (1 - δ) * r xmax η + δ * vmin ≤ r xmax ymax) :
    vmin ∈ ls_V δ r C ∧ vmax ∈ ls_V δ r C := by
  rw [aps_V_eq hδ0.le hδ1 hM]
  exact cg_four_equations hδ0 hδ1 hM hCmin hCmax hH h2 h3 h4

open Classical in
/-- The recursive strategy that prescribes `z(s)` at the state `s`, moves to `n(s)` after `z(s)`
and to the worst value `v̲` after any other outcome (LS, §24.14). -/
noncomputable def rs_punish (z : ℝ → X × Y) (n : ℝ → ℝ) (vmin : ℝ) : ℝ → CGProfile X Y :=
  cg_recStrat (fun s => (z s).1) (fun s => (z s).2)
    (fun s x y => if (x, y) = z s then n s else vmin)

/-- LS, §24.14: on a bounded set `S ∋ v̲` of states closed under `n`, if every prescription is
competitive, promises are kept (`s = (1 − δ) r(z(s)) + δ n(s)`) and deviations punished with `v̲`
do not pay (`(1 − δ) r(z(s)₁, η) + δ v̲ ≤ s`), then from every `s ∈ S` the strategy `rs_punish`
is an SPE with value `s`. -/
theorem rs_punish_spe {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {S : Set ℝ} (hSb : Bornology.IsBounded S)
    {z : ℝ → X × Y} {n : ℝ → ℝ} (hvmin : vmin ∈ S) (hn : ∀ s ∈ S, n s ∈ S)
    (hC : ∀ s ∈ S, z s ∈ C) (hpk : ∀ s ∈ S, (1 - δ) * r (z s).1 (z s).2 + δ * n s = s)
    (hIC : ∀ s ∈ S, ∀ η, (1 - δ) * r (z s).1 η + δ * vmin ≤ s) :
    ∀ s ∈ S, ls_IsSPE δ r C (rs_punish z n vmin s) ∧ cg_U δ r (rs_punish z n vmin s) = s := by
  classical
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1 hSb
  have hz : ∀ s, ((z s).1, (z s).2) = z s := fun s => rfl
  refine definition_24_12_if (K := K) hδ0 hδ1 hM (fun s hs => by
      have := hK s hs; rwa [Real.norm_eq_abs] at this)
    (fun s hs ξ η => ?_) (fun s hs => ?_) (fun s hs => hC s hs) (fun s hs η => ?_)
  · split_ifs
    · exact hn s hs
    · exact hvmin
  · simp only [hz, ↓reduceIte]
    exact hpk s hs
  · split_ifs with h
    · have : η = (z s).2 := by rw [← h]
      rw [this]
      exact (hpk s hs).le
    · exact hIC s hs η

/-- The continuation values of method 1 (LS, §24.14.1, steps 1–3, p. 1050): `v₀ = v̲` and
`v_j = (1 − δ) r[h(y#), y#] + δ v_{j+1}`, i.e. `v_{j+1} = (v_j − (1 − δ) r#)/δ`. (Step 2 is
printed "solve `v̲ = (1 − δ) r[h(y#), y#] + δ v₂` for `v₁`"; it should read `δ v₁`.) -/
noncomputable def rs_m1 (δ rs v0 : ℝ) : ℕ → ℝ
  | 0 => v0
  | j + 1 => (rs_m1 δ rs v0 j - (1 - δ) * rs) / δ

/-- Method 1: promise keeping `v_j = (1 − δ) r# + δ v_{j+1}`, and the closed form
`v_j = r# + (v̲ − r#)/δʲ`. -/
theorem rs_m1_closed {δ rs v0 : ℝ} (hδ : δ ≠ 0) (j : ℕ) :
    rs_m1 δ rs v0 j = (1 - δ) * rs + δ * rs_m1 δ rs v0 (j + 1) ∧
      rs_m1 δ rs v0 j = rs + (v0 - rs) / δ ^ j := by
  refine ⟨?_, ?_⟩
  · simp only [rs_m1]
    field_simp
    ring
  · induction j with
    | zero => simp [rs_m1]
    | succ j ih =>
      simp only [rs_m1, ih]
      field_simp
      ring

/-- Method 1: if `v̲ ≥ r#` the continuation values increase, `v̲ = v₀ ≤ v₁ ≤ ⋯`. -/
theorem rs_m1_mono {δ rs v0 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hv : rs ≤ v0) (j : ℕ) :
    v0 ≤ rs_m1 δ rs v0 j ∧ rs_m1 δ rs v0 j ≤ rs_m1 δ rs v0 (j + 1) := by
  have key : ∀ j, rs ≤ rs_m1 δ rs v0 j → rs_m1 δ rs v0 j ≤ rs_m1 δ rs v0 (j + 1) := by
    intro j hj
    simp only [rs_m1]
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hge : ∀ j, v0 ≤ rs_m1 δ rs v0 j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (key j (hv.trans ih))
  exact ⟨hge j, key j (hv.trans (hge j))⟩

/-- Method 1, step 3 terminates: if `v̲ > r#`, the continuation values eventually exceed any
bound `v̄` (they grow geometrically). -/
theorem rs_m1_unbounded {δ rs v0 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hv : rs < v0) (B : ℝ) :
    ∃ j, B < rs_m1 δ rs v0 j := by
  have ha : 0 < (v0 - rs) / (|B - rs| + 1) := div_pos (by linarith) (by positivity)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one ha hδ1
  refine ⟨j, ?_⟩
  rw [(rs_m1_closed hδ0.ne' j).2]
  have hp : 0 < δ ^ j := pow_pos hδ0 j
  have h1 : |B - rs| + 1 < (v0 - rs) / δ ^ j := by
    rw [lt_div_iff₀ hp]
    rw [lt_div_iff₀ (by positivity)] at hj
    linarith
  linarith [le_abs_self (B - rs)]

/-- **Method 1** (LS, §24.14.1, p. 1050). Let `(x#, y#)` be competitive with
`r(x#, η) ≤ v̲` for all `η` (`v̲ = r(x#, H(x#))`), and let `v_j` be the continuation values of
steps 2–3 (`rs_m1`) up to `j = J`. At step 4 suppose `v_J = (1 − δ) r(x̃, ỹ) + δ v̄` with
`(x̃, ỹ)` competitive, and that `v̄ = r(x̄, ȳ)` is supported by repeating a competitive `(x̄, ȳ)`
(step 5). If the prescriptions `(x̃, ỹ)` and `(x̄, ȳ)` satisfy their incentive constraints with
punishment `v̲`, the resulting recursive strategy is an SPE with value `v̲`. -/
theorem rs_method1 {δ M vmin vbar : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xs xt xb : X} {ys yt yb : Y}
    (hsC : (xs, ys) ∈ C) (hH : ∀ η, r xs η ≤ vmin) (J : ℕ) (ht : (xt, yt) ∈ C)
    (h4 : (1 - δ) * r xt yt + δ * vbar = rs_m1 δ (r xs ys) vmin J)
    (hIC4 : ∀ η, (1 - δ) * r xt η + δ * vmin ≤ rs_m1 δ (r xs ys) vmin J)
    (hb : (xb, yb) ∈ C) (hvb : r xb yb = vbar)
    (hICb : ∀ η, (1 - δ) * r xb η + δ * vmin ≤ vbar) :
    ∃ σ, ls_IsSPE δ r C σ ∧ cg_U δ r σ = vmin := by
  classical
  set v : ℕ → ℝ := rs_m1 δ (r xs ys) vmin with hv
  have hrs : r xs ys ≤ vmin := hH ys
  have hmono : ∀ j, vmin ≤ v j := fun j => (rs_m1_mono hδ0 hδ1 hrs j).1
  set S : Set ℝ := (v '' Set.Iic J) ∪ {vbar} with hS
  set P : ℝ → Prop := fun s => ∃ j < J, s = v j with hP
  let z : ℝ → X × Y := fun s => if P s then (xs, ys) else if s = v J then (xt, yt) else (xb, yb)
  let n : ℝ → ℝ := fun s => if P s then (s - (1 - δ) * r xs ys) / δ else vbar
  have hSb : Bornology.IsBounded S :=
    ((Set.finite_Iic J).image v |>.union (Set.finite_singleton vbar)).isBounded
  have hv0 : vmin ∈ S := Or.inl ⟨0, Nat.zero_le J, rfl⟩
  have hcase : ∀ s ∈ S, P s ∨ (¬ P s ∧ s = v J) ∨ (¬ P s ∧ s ≠ v J ∧ s = vbar) := by
    intro s hs
    by_cases hp : P s
    · exact Or.inl hp
    · rcases hs with ⟨j, hj, rfl⟩ | hs
      · have hjJ : j = J := by
          by_contra hne
          exact hp ⟨j, lt_of_le_of_ne hj hne, rfl⟩
        exact Or.inr (Or.inl ⟨hp, by rw [hjJ]⟩)
      · by_cases hJ : s = v J
        · exact Or.inr (Or.inl ⟨hp, hJ⟩)
        · exact Or.inr (Or.inr ⟨hp, hJ, hs⟩)
  have hzP : ∀ s, P s → z s = (xs, ys) := fun s h => by simp only [z, h, ↓reduceIte]
  have hnP : ∀ s, P s → n s = (s - (1 - δ) * r xs ys) / δ := fun s h => by
    simp only [n, h, ↓reduceIte]
  have hzJ : ∀ s, ¬ P s → s = v J → z s = (xt, yt) := fun s h h' => by
    subst h'; simp only [z, h, ↓reduceIte]
  have hzb : ∀ s, ¬ P s → s ≠ v J → z s = (xb, yb) := fun s h h' => by
    simp only [z, h, h', ↓reduceIte]
  have hnb : ∀ s, ¬ P s → n s = vbar := fun s h => by simp only [n, h, ↓reduceIte]
  have hspe := rs_punish_spe (C := C) (z := z) (n := n) hδ0.le hδ1 hM hSb hv0
    (fun s hs => by
      rcases hcase s hs with hp | ⟨hp, -⟩ | ⟨hp, -, -⟩
      · obtain ⟨j, hj, rfl⟩ := hp
        rw [hnP _ ⟨j, hj, rfl⟩]
        exact Or.inl ⟨j + 1, hj, rfl⟩
      · rw [hnb s hp]; exact Or.inr rfl
      · rw [hnb s hp]; exact Or.inr rfl)
    (fun s hs => by
      rcases hcase s hs with hp | ⟨hp, hJ⟩ | ⟨hp, hJ, -⟩
      · rw [hzP s hp]; exact hsC
      · rw [hzJ s hp hJ]; exact ht
      · rw [hzb s hp hJ]; exact hb)
    (fun s hs => by
      rcases hcase s hs with hp | ⟨hp, hJ⟩ | ⟨hp, hJ, hsb⟩
      · rw [hzP s hp, hnP s hp]
        field_simp
        ring
      · rw [hzJ s hp hJ, hnb s hp, hJ]; exact h4
      · rw [hzb s hp hJ, hnb s hp, hsb, hvb]; ring)
    (fun s hs η => by
      rcases hcase s hs with hp | ⟨hp, hJ⟩ | ⟨hp, hJ, hsb⟩
      · rw [hzP s hp]
        obtain ⟨j, -, rfl⟩ := hp
        have := hH η
        have h1 : 0 ≤ 1 - δ := by linarith
        nlinarith [hmono j]
      · rw [hzJ s hp hJ, hJ]; exact hIC4 η
      · rw [hzb s hp hJ, hsb]; exact hICb η)
    vmin hv0
  exact ⟨_, hspe⟩

/-- **Method 2** (LS, §24.14.2, p. 1050): as method 1, but stop at the first `J` at which the
continuation value `v_J = v** = r[h(y**), y**]` can be kept forever by repeating
`(x**, y**)`; if `(x**, y**)` satisfies its incentive constraint with punishment `v̲`, the
strategy is an SPE with value `v̲`. -/
theorem rs_method2 {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xs xss : X} {ys yss : Y}
    (hsC : (xs, ys) ∈ C) (hH : ∀ η, r xs η ≤ vmin) (J : ℕ) (hss : (xss, yss) ∈ C)
    (hv : r xss yss = rs_m1 δ (r xs ys) vmin J)
    (hIC : ∀ η, (1 - δ) * r xss η + δ * vmin ≤ rs_m1 δ (r xs ys) vmin J) :
    ∃ σ, ls_IsSPE δ r C σ ∧ cg_U δ r σ = vmin :=
  rs_method1 hδ0 hδ1 hM hsC hH J hss (by rw [hv]; ring) hIC hss hv hIC

/-- **Method 3** (LS, §24.14.3, p. 1050): from `v̲` play the stick `(x#, y#)` with the binding
continuation `v₁` (`(1 − δ) r(x#, y#) + δ v₁ = v̲`), then repeat a competitive `(x̃, ỹ)` with
`r(x̃, ỹ) = v₁` forever. If `(x̃, ỹ)` satisfies its incentive constraint with punishment `v̲`
(the book: "it can be checked"), this is an SPE with value `v̲`. -/
theorem rs_method3 {δ M vmin v₁ : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xs xt : X} {ys yt : Y}
    (hsC : (xs, ys) ∈ C) (hH : ∀ η, r xs η ≤ vmin) (h1 : (1 - δ) * r xs ys + δ * v₁ = vmin)
    (ht : (xt, yt) ∈ C) (hv : r xt yt = v₁) (hIC : ∀ η, (1 - δ) * r xt η + δ * vmin ≤ v₁) :
    ∃ σ, ls_IsSPE δ r C σ ∧ cg_U δ r σ = vmin := by
  have h1' : 0 ≤ 1 - δ := by linarith
  refine rs_method1 hδ0 hδ1 hM hsC hH 0 hsC h1 (fun η => ?_) ht hv hIC
  have := hH η
  simp only [rs_m1]
  nlinarith

end LS.CredibleGovernmentI
