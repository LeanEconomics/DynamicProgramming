/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Golden-section search

HM, §15.4.1, pp. 829–831, Algorithm 15.4.1. The maximiser of a single-peaked `f` on `[A, D]` is
bracketed with interior points `B = pA + (1 − p)D` and `C = (1 − p)A + pD`.

* (15.23)–(15.26): `p = (√5 − 1)/2 = φ⁻¹` is the unique `p ∈ (0, 1)` with `(1 − p)/p = p`
  (`eq_15_26`, `eq_15_25_unique`, `gss_p_eq_inv_goldenRatio`); with it `AC = BD`, `AB = CD`
  (`eq_15_23`) and each subinterval is a scaled copy of `[A, D]` whose golden points include the
  retained old point (`gss_self_similar`).
* Algorithm 15.4.1, Step 2 (`gssStep`): the update formulas `B = pC + (1 − p)A` and
  `C = pB + (1 − p)D`, read with the step's sequential replacements, reproduce the golden points
  of the new interval (`algorithm_15_4_1_golden`); the interval shrinks by the factor `p`
  (`algorithm_15_4_1_length`); for a single-peaked `f` the interval keeps the maximiser
  (`algorithm_15_4_1_bracket`), the endpoints converge to it (`algorithm_15_4_1_converges`) and
  the Step 3 test is met after finitely many steps (`algorithm_15_4_1_terminates`).
-/

namespace HM.NonlinearEquations

open Filter Topology

/-- HM, (15.26), p. 831: `p = (√5 − 1)/2`. -/
noncomputable def gssP : ℝ := (Real.sqrt 5 - 1) / 2

/-- HM, (15.26), p. 831: `p² = 1 − p`, `0 < p < 1`, and so `(1 − p)/p = p` (15.25). -/
theorem eq_15_26 : gssP ^ 2 = 1 - gssP ∧ 0 < gssP ∧ gssP < 1 ∧ (1 - gssP) / gssP = gssP := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : gssP ^ 2 = 1 - gssP := by
    unfold gssP
    nlinarith
  have hpos : 0 < gssP := by unfold gssP; linarith
  refine ⟨hsq, hpos, by unfold gssP; linarith, ?_⟩
  rw [div_eq_iff hpos.ne', ← hsq, sq]

/-- HM, (15.25)–(15.26), p. 830: `p = (√5 − 1)/2` is the only `p ∈ (0, 1)` solving (15.25). -/
theorem eq_15_25_unique {p : ℝ} (hp0 : 0 < p) (h : (1 - p) / p = p) : p = gssP := by
  obtain ⟨hsq, hpos, _, _⟩ := eq_15_26
  have hp : p ^ 2 = 1 - p := by
    rw [div_eq_iff hp0.ne'] at h; nlinarith
  have : (p - gssP) * (p + gssP + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith

/-- HM, p. 831: `p` is the inverse of the golden ratio `φ = (1 + √5)/2`. -/
theorem gss_p_eq_inv_goldenRatio : gssP = Real.goldenRatio⁻¹ := by
  rw [Real.inv_goldenRatio]
  unfold gssP
  ring

/-- HM, (15.23)–(15.24), p. 829–830: with `B = pA + (1 − p)D` and `C = (1 − p)A + pD`, `p` the
fraction `AC/AD` (15.24a), the two candidate intervals have the same length, `AC = BD`, hence
`AB = CD`. -/
theorem eq_15_23 (A D : ℝ) :
    let B := gssP * A + (1 - gssP) * D
    let C := (1 - gssP) * A + gssP * D
    C - A = gssP * (D - A) ∧ C - A = D - B ∧ B - A = D - C := by
  intro B C
  refine ⟨by simp only [C]; ring, by simp only [B, C]; ring, by simp only [B, C]; ring⟩

/-- HM, p. 830: self-similarity. If the next interval is `[A, C]`, the old `B` is its right
golden point `(1 − p)A + pC`; if it is `[B, D]`, the old `C` is its left golden point
`pB + (1 − p)D`. -/
theorem gss_self_similar (A D : ℝ) :
    let B := gssP * A + (1 - gssP) * D
    let C := (1 - gssP) * A + gssP * D
    B = (1 - gssP) * A + gssP * C ∧ C = gssP * B + (1 - gssP) * D := by
  intro B C
  obtain ⟨hsq, _, _, _⟩ := eq_15_26
  constructor
  · simp only [B, C]
    linear_combination (A - D) * hsq
  · simp only [B, C]
    linear_combination (D - A) * hsq

/-- HM, Algorithm 15.4.1, p. 831: the state `[A, D]` with interior points `B`, `C`. -/
structure GSSBracket where
  /-- left end -/
  A : ℝ
  /-- left interior point -/
  B : ℝ
  /-- right interior point -/
  C : ℝ
  /-- right end -/
  D : ℝ

/-- HM, Algorithm 15.4.1, p. 831: the golden configuration `B = pA + (1 − p)D`,
`C = (1 − p)A + pD`, `A < D`. -/
def GSSBracket.IsGolden (q : GSSBracket) : Prop :=
  q.B = gssP * q.A + (1 - gssP) * q.D ∧ q.C = (1 - gssP) * q.A + gssP * q.D ∧ q.A < q.D

/-- HM, Algorithm 15.4.1, Step 2, p. 831: if `f(B) > f(C)`, replace `D` by `C`, `C` by `B` and
find the new `B = pC + (1 − p)A` (with the new `C`); otherwise replace `A` by `B`, `B` by `C`
and find the new `C = pB + (1 − p)D` (with the new `B`). -/
noncomputable def gssStep (f : ℝ → ℝ) (q : GSSBracket) : GSSBracket :=
  if f q.C < f q.B then ⟨q.A, gssP * q.B + (1 - gssP) * q.A, q.B, q.C⟩
  else ⟨q.B, q.C, gssP * q.C + (1 - gssP) * q.D, q.D⟩

/-- HM, Algorithm 15.4.1, p. 831: Step 2 keeps the golden configuration and shrinks the interval
by the factor `p`. -/
theorem algorithm_15_4_1_golden (f : ℝ → ℝ) {q : GSSBracket} (hq : q.IsGolden) :
    (gssStep f q).IsGolden ∧ (gssStep f q).D - (gssStep f q).A = gssP * (q.D - q.A) := by
  obtain ⟨hsq, hp0, hp1, _⟩ := eq_15_26
  obtain ⟨hB, hC, hAD⟩ := hq
  unfold gssStep
  split_ifs
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only; rw [hB, hC]; ring
    · simp only; rw [hB, hC]; linear_combination (q.A - q.D) * hsq
    · simp only; rw [hC]; nlinarith
    · simp only; rw [hC]; ring
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only; rw [hB, hC]; linear_combination (q.D - q.A) * hsq
    · simp only; rw [hB, hC]; ring
    · simp only; rw [hB]; nlinarith
    · simp only; rw [hB]; ring

/-- HM, Algorithm 15.4.1, p. 831: `k` steps of the search. -/
noncomputable def gssIter (f : ℝ → ℝ) (q : GSSBracket) (k : ℕ) : GSSBracket := (gssStep f)^[k] q

/-- HM, Algorithm 15.4.1, p. 831: after `k` steps the configuration is golden and
`D_k − A_k = pᵏ(D − A)`. -/
theorem algorithm_15_4_1_length (f : ℝ → ℝ) {q : GSSBracket} (hq : q.IsGolden) (k : ℕ) :
    (gssIter f q k).IsGolden ∧ (gssIter f q k).D - (gssIter f q k).A = gssP ^ k * (q.D - q.A) := by
  induction k with
  | zero => exact ⟨hq, by simp [gssIter]⟩
  | succ k ih =>
    have h := algorithm_15_4_1_golden f ih.1
    simp only [gssIter, Function.iterate_succ_apply'] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [h.2]
    simp only [gssIter] at ih
    rw [ih.2, pow_succ]
    ring

/-- HM, §15.4.1, p. 829: `f` is single peaked on `[lo, hi]` with peak `x*`: strictly increasing
on `[lo, x*]` and strictly decreasing on `[x*, hi]`. -/
def SinglePeaked (f : ℝ → ℝ) (lo hi xs : ℝ) : Prop :=
  StrictMonoOn f (Set.Icc lo xs) ∧ StrictAntiOn f (Set.Icc xs hi)

/-- HM, §15.4.1: a single-peaked function exists on every interval, e.g. `−(x − x*)²`. -/
theorem singlePeaked_instance (lo hi xs : ℝ) : SinglePeaked (fun x => -(x - xs) ^ 2) lo hi xs := by
  constructor
  · intro a ha b hb hab
    simp only
    nlinarith [ha.2, hb.2]
  · intro a ha b hb hab
    simp only
    nlinarith [ha.1, hb.1]

/-- HM, p. 829, Figure 15.6, and Algorithm 15.4.1: for a single-peaked `f` on `[lo, hi]` with
peak `x*`, if `x* ∈ [A, D] ⊆ [lo, hi]` for a golden bracket, the same holds after a step. -/
theorem algorithm_15_4_1_bracket_step {f : ℝ → ℝ} {lo hi xs : ℝ} (hf : SinglePeaked f lo hi xs)
    {q : GSSBracket} (hq : q.IsGolden) (hlo : lo ≤ q.A) (hhi : q.D ≤ hi)
    (hx : xs ∈ Set.Icc q.A q.D) :
    lo ≤ (gssStep f q).A ∧ (gssStep f q).D ≤ hi ∧ xs ∈ Set.Icc (gssStep f q).A (gssStep f q).D := by
  obtain ⟨_, hp0, hp1, _⟩ := eq_15_26
  obtain ⟨hB, hC, hAD⟩ := hq
  have hAB : q.A < q.B := by rw [hB]; nlinarith
  have hBC : q.B < q.C := by
    rw [hB, hC]
    have : gssP > 1 / 2 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
      unfold gssP; linarith
    nlinarith
  have hCD : q.C < q.D := by rw [hC]; nlinarith
  unfold gssStep
  split_ifs with h
  · -- `f(C) < f(B)`: the peak is not beyond `C`
    refine ⟨hlo, by simp only; linarith, ⟨hx.1, ?_⟩⟩
    simp only
    by_contra hlt
    push Not at hlt
    have hBi : q.B ∈ Set.Icc lo xs := ⟨by linarith, by linarith⟩
    have hCi : q.C ∈ Set.Icc lo xs := ⟨by linarith, hlt.le⟩
    exact absurd (hf.1 hBi hCi hBC) (not_lt.2 h.le)
  · -- `f(B) ≤ f(C)`: the peak is not before `B`
    refine ⟨by simp only; linarith, hhi, ⟨?_, hx.2⟩⟩
    simp only
    by_contra hlt
    push Not at hlt
    push Not at h
    have hBi : q.B ∈ Set.Icc xs hi := ⟨hlt.le, by linarith⟩
    have hCi : q.C ∈ Set.Icc xs hi := ⟨by linarith, by linarith⟩
    exact absurd (hf.2 hBi hCi hBC) (not_lt.2 h)

/-- HM, Algorithm 15.4.1, p. 831: started from `[A, D] = [lo, hi]` containing the peak, every
interval of the search contains the maximiser `x*` of a single-peaked `f`. -/
theorem algorithm_15_4_1_bracket {f : ℝ → ℝ} {lo hi xs : ℝ} (hf : SinglePeaked f lo hi xs)
    {q : GSSBracket} (hq : q.IsGolden) (hlo : q.A = lo) (hhi : q.D = hi)
    (hx : xs ∈ Set.Icc lo hi) (k : ℕ) :
    xs ∈ Set.Icc (gssIter f q k).A (gssIter f q k).D := by
  have key : ∀ k, lo ≤ (gssIter f q k).A ∧ (gssIter f q k).D ≤ hi ∧
      xs ∈ Set.Icc (gssIter f q k).A (gssIter f q k).D := by
    intro k
    induction k with
    | zero => exact ⟨hlo.ge, hhi.le, by simpa [gssIter, hlo, hhi] using hx⟩
    | succ k ih =>
      have h := algorithm_15_4_1_bracket_step hf (algorithm_15_4_1_length f hq k).1 ih.1 ih.2.1
        ih.2.2
      simpa only [gssIter, Function.iterate_succ_apply'] using h
  exact (key k).2.2

/-- HM, Algorithm 15.4.1, p. 831: the endpoints `A_k`, `D_k` converge to the maximiser `x*`. -/
theorem algorithm_15_4_1_converges {f : ℝ → ℝ} {lo hi xs : ℝ} (hf : SinglePeaked f lo hi xs)
    {q : GSSBracket} (hq : q.IsGolden) (hlo : q.A = lo) (hhi : q.D = hi)
    (hx : xs ∈ Set.Icc lo hi) :
    Tendsto (fun k => (gssIter f q k).A) atTop (𝓝 xs) ∧
      Tendsto (fun k => (gssIter f q k).D) atTop (𝓝 xs) := by
  obtain ⟨_, hp0, hp1, _⟩ := eq_15_26
  have hlen : Tendsto (fun k => gssP ^ k * (q.D - q.A)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).mul_const (q.D - q.A)
  have hb := algorithm_15_4_1_bracket hf hq hlo hhi hx
  have hL := fun k => (algorithm_15_4_1_length f hq k).2
  constructor
  · have h1 : Tendsto (fun k => xs - gssP ^ k * (q.D - q.A)) atTop (𝓝 xs) := by
      simpa using tendsto_const_nhds.sub hlen
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_)
      (fun k => (hb k).1)
    have := (hb k).2; have := hL k; simp only; linarith
  · have h1 : Tendsto (fun k => xs + gssP ^ k * (q.D - q.A)) atTop (𝓝 xs) := by
      simpa using tendsto_const_nhds.add hlen
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => (hb k).2)
      (fun k => ?_)
    have := (hb k).1; have := hL k; simp only; linarith

/-- HM, Algorithm 15.4.1, Step 3, p. 831: for every `ε > 0` the test
`|D − A| < ε max{1, |B| + |C|}` is met after finitely many steps. -/
theorem algorithm_15_4_1_terminates (f : ℝ → ℝ) {q : GSSBracket} (hq : q.IsGolden) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k, |(gssIter f q k).D - (gssIter f q k).A| <
      ε * max 1 (|(gssIter f q k).B| + |(gssIter f q k).C|) := by
  obtain ⟨_, hp0, hp1, _⟩ := eq_15_26
  have hAD : 0 < q.D - q.A := sub_pos.2 hq.2.2
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hAD) hp1
  refine ⟨k, ?_⟩
  rw [(algorithm_15_4_1_length f hq k).2, abs_of_pos (by positivity)]
  calc gssP ^ k * (q.D - q.A) < ε / (q.D - q.A) * (q.D - q.A) :=
        mul_lt_mul_of_pos_right hk hAD
    _ = ε * 1 := by field_simp
    _ ≤ ε * max 1 (|(gssIter f q k).B| + |(gssIter f q k).C|) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le

end HM.NonlinearEquations
