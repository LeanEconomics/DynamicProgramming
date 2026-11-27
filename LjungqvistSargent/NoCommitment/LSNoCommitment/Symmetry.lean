/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSNoCommitment.PathValue

/-!
# Continuation values à la Kocherlakota

LS, §22.9, pp. 955–959. In the symmetric environment (22.9.1a,b) the intervals are symmetric,
`c̲_j = 1 − c̄_{S+1−j}` (22.9.1c; states reversed by `Fin.rev`), and there is no first-best
sustainable allocation, `c̄_1 < c̲_S`. Kocherlakota's Proposition 4.2 asserts a nondegenerate
limiting distribution of continuation values; the book shows this holds exactly when `S > 2`.

Proved: (22.9.1c) in both forms (`eq_22_9_1c`); (22.9.2) `c̲_S > ½` (`eq_22_9_2`); (22.9.3)
`ĉ_i = min{c̄_i, c̲_S}` (`eq_22_9_3`); (22.9.5) in all four cases at once, with strict inequality
for `1 < i < S` and equality for `i = 1` and `i = S` (`eq_22_9_5`, `sy_eq_first`, `sy_eq_last`);
the **theorem of §22.9.1**: for `S > 2` the household with the highest endowment has a strictly
larger continuation value than the other household, `v(c̲_S) > P(v(c̲_S)) = v(c̄_1)`
(`sy_nondegenerate`), while for `S = 2` the two coincide (`sy_degenerate_two`); and §22.9.2:
across a gap `c̄_k < c̲_{k+1}` the continuation value does not move although a participation
constraint binds (`sy_flat`).

The four cases a–d of p. 957 are handled at once by writing
`1 − min{c̄_{S+1−i}, c̲_S} = max{c̲_i, c̄_1}`.
-/

namespace LS.NoCommitment

open Finset

variable {n : ℕ}

/-- LS, (22.9.1c), p. 955: symmetric intervals, `c̲_j = 1 − c̄_{S+1−j}` and
`c̄_j = 1 − c̲_{S+1−j}`. -/
theorem eq_22_9_1c {S : ℕ} {lo hi : Fin S → ℝ} (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    (s : Fin S) : lo (Fin.rev s) = 1 - hi s ∧ hi (Fin.rev s) = 1 - lo s := by
  refine ⟨hsym s, ?_⟩
  have := hsym (Fin.rev s)
  rw [Fin.rev_rev] at this
  linarith

/-- LS, (22.9.2), p. 955: without first-best allocations, `c̄_1 < c̲_S`, and by symmetry
`c̲_S = 1 − c̄_1`, so `c̲_S > ½`. -/
theorem eq_22_9_2 {lo hi : Fin (n + 1) → ℝ} (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    (hnfb : hi 0 < lo (Fin.last n)) : 1 / 2 < lo (Fin.last n) ∧ lo (Fin.last n) = 1 - hi 0 := by
  have h := hsym 0
  rw [Fin.rev_zero] at h
  exact ⟨by linarith, h⟩

/-- LS, (22.9.3), p. 956: from `c△ = c̲_S`, next period's consumption is `ĉ_i = min{c̄_i, c̲_S}`. -/
theorem eq_22_9_3 {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo) (hlh : ∀ s, lo s ≤ hi s)
    (i : Fin (n + 1)) : clampC lo hi i (lo (Fin.last n)) = min (hi i) (lo (Fin.last n)) := by
  unfold clampC
  rw [min_comm]
  exact max_eq_right (le_min (hlh i) (hlo (Fin.le_last i)))

/-- The reflected next-period consumption: `1 − ĉ_{S+1−i} = max{c̲_i, c̄_1}`. -/
theorem sy_reflect {lo hi : Fin (n + 1) → ℝ} (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    (i : Fin (n + 1)) :
    1 - min (hi (Fin.rev i)) (lo (Fin.last n)) = max (lo i) (hi 0) := by
  have h0 : lo (Fin.last n) = 1 - hi 0 := by
    have := hsym 0
    rwa [Fin.rev_zero] at this
  rw [(eq_22_9_1c hsym i).2]
  rcases le_total (1 - lo i) (lo (Fin.last n)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; linarith

/-- LS, (22.9.5), p. 956, cases a–d of p. 957: `min{c̄_i, c̲_S} ≥ 1 − min{c̄_{S+1−i}, c̲_S}` for
every `i`, strictly for `1 < i < S`. -/
theorem eq_22_9_5 {lo hi : Fin (n + 1) → ℝ} (hlo : StrictMono lo) (hhi : StrictMono hi)
    (hlh : ∀ s, lo s < hi s) (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    (hnfb : hi 0 < lo (Fin.last n)) (i : Fin (n + 1)) :
    1 - min (hi (Fin.rev i)) (lo (Fin.last n)) ≤ min (hi i) (lo (Fin.last n)) ∧
      (i ≠ 0 → i ≠ Fin.last n →
        1 - min (hi (Fin.rev i)) (lo (Fin.last n)) < min (hi i) (lo (Fin.last n))) := by
  rw [sy_reflect hsym i]
  refine ⟨max_le (le_min (hlh i).le (hlo.monotone (Fin.le_last i)))
    (le_min (hhi.monotone (Fin.zero_le i)) hnfb.le), fun h0 hl => ?_⟩
  exact max_lt (lt_min (hlh i) (hlo (lt_of_le_of_ne (Fin.le_last i) hl)))
    (lt_min (hhi (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm h0))) hnfb)

/-- LS, p. 957, exception (1): for `i = 1` (case b) (22.9.5) holds with equality. -/
theorem sy_eq_first {lo hi : Fin (n + 1) → ℝ} (hlh : ∀ s, lo s ≤ hi s)
    (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s) (hnfb : hi 0 < lo (Fin.last n)) :
    1 - min (hi (Fin.rev 0)) (lo (Fin.last n)) = min (hi 0) (lo (Fin.last n)) := by
  rw [sy_reflect hsym 0, max_eq_right (hlh 0), min_eq_left hnfb.le]

/-- LS, p. 957, exception (2): for `i = S` (case c) (22.9.5) holds with equality. -/
theorem sy_eq_last {lo hi : Fin (n + 1) → ℝ} (hlh : ∀ s, lo s ≤ hi s)
    (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s) (hnfb : hi 0 < lo (Fin.last n)) :
    1 - min (hi (Fin.rev (Fin.last n))) (lo (Fin.last n)) =
      min (hi (Fin.last n)) (lo (Fin.last n)) := by
  rw [sy_reflect hsym, max_eq_left hnfb.le, min_eq_right (hlh _)]

/-- The two values in (22.9.4): `v(c̲_S) = Σ_i Π_i [u(ĉ_i) + β v(ĉ_i)]` and
`P(v(c̲_S)) = Σ_i Π_i [u(1 − ĉ_{S+1−i}) + β v(1 − ĉ_{S+1−i})]`. -/
theorem eq_22_9_4 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin (n + 1) → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) (hps : ∀ s, p (Fin.rev s) = p s)
    (hlo : Monotone lo) (hlh : ∀ s, lo s ≤ hi s) (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    {u : ℝ → ℝ} {B : ℝ} (hB : ∀ s c, |u (clampC lo hi s c)| ≤ B) :
    pathVal β p lo hi u (lo (Fin.last n)) = ∑ i, p i *
        (u (min (hi i) (lo (Fin.last n))) +
          β * pathVal β p lo hi u (min (hi i) (lo (Fin.last n)))) ∧
      pathVal β p lo hi (fun x => u (1 - x)) (lo (Fin.last n)) = ∑ i, p i *
        (u (1 - min (hi (Fin.rev i)) (lo (Fin.last n))) +
          β * pathVal β p lo hi u (1 - min (hi (Fin.rev i)) (lo (Fin.last n)))) := by
  have hB2 : ∀ s c, |(fun x => u (1 - x)) (clampC lo hi s c)| ≤ B := by
    intro s c
    have := hB (Fin.rev s) (1 - c)
    rw [pv_clampC_symm hlh hsym] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [eq_22_8_3 hβ0 hβ1 hp hsum hB]
    exact sum_congr rfl fun i _ => by rw [eq_22_9_3 hlo hlh]
  · rw [eq_22_8_3 hβ0 hβ1 hp hsum hB2]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, hps, eq_22_9_3 hlo hlh, eq_22_9_1d β hlh hsym hps]

/-- LS, §22.9.1, pp. 955–957, the case `S > 2`: the type 1 household entering with the highest
endowment (`c△ = c̲_S`) has a strictly larger continuation value than the other household,
`v(c̲_S) > P(v(c̲_S))`, and `P(v(c̲_S)) = v(1 − c̲_S) = v(c̄_1)`: the limiting distribution of
continuation values is nondegenerate. -/
theorem sy_nondegenerate {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin (n + 1) → ℝ}
    (hn : 2 ≤ n) (hp : ∀ s, 0 < p s) (hsum : ∑ s, p s = 1) (hps : ∀ s, p (Fin.rev s) = p s)
    (hlo : StrictMono lo) (hhi : StrictMono hi) (hlh : ∀ s, lo s < hi s)
    (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s) (hnfb : hi 0 < lo (Fin.last n)) {u : ℝ → ℝ}
    (hu : StrictMonoOn u (Set.Icc (lo 0) (hi (Fin.last n)))) {B : ℝ}
    (hB : ∀ s c, |u (clampC lo hi s c)| ≤ B) :
    pathVal β p lo hi (fun x => u (1 - x)) (lo (Fin.last n)) <
        pathVal β p lo hi u (lo (Fin.last n)) ∧
      pathVal β p lo hi (fun x => u (1 - x)) (lo (Fin.last n)) =
        pathVal β p lo hi u (hi 0) := by
  have hlh' : ∀ s, lo s ≤ hi s := fun s => (hlh s).le
  obtain ⟨h1, h2⟩ := eq_22_9_4 hβ0 hβ1 (fun s => (hp s).le) hsum hps hlo.monotone hlh' hsym hB
  have hD : ∀ s c, clampC lo hi s c ∈ Set.Icc (lo 0) (hi (Fin.last n)) :=
    pv_clampC_mem (fun s => hlo.monotone (Fin.zero_le s))
      (fun s => hhi.monotone (Fin.le_last s)) hlh'
  have hvm := pv_monotone hβ0 hβ1 (fun s => (hp s).le) hsum hD hu.monotoneOn hB
  have hL : 1 - lo (Fin.last n) = hi 0 := by linarith [(eq_22_9_2 hsym hnfb).2]
  refine ⟨?_, by rw [eq_22_9_1d β hlh' hsym hps, hL]⟩
  rw [h1, h2]
  -- membership of the two arguments in the domain of `u`
  have hlast : hi (Fin.last n) = 1 - lo 0 := by
    have := (eq_22_9_1c hsym 0).2
    rwa [Fin.rev_zero] at this
  have hm1 : ∀ i, min (hi i) (lo (Fin.last n)) ∈ Set.Icc (lo 0) (hi (Fin.last n)) := fun i =>
    ⟨le_min ((hlo.monotone (Fin.zero_le i)).trans (hlh' i)) (hlo.monotone (Fin.zero_le _)),
      (min_le_left _ _).trans (hhi.monotone (Fin.le_last i))⟩
  have hm2 : ∀ i, 1 - min (hi (Fin.rev i)) (lo (Fin.last n)) ∈
      Set.Icc (lo 0) (hi (Fin.last n)) := by
    intro i
    obtain ⟨a, b⟩ := hm1 (Fin.rev i)
    exact ⟨by linarith, by linarith⟩
  have hle : ∀ i, 1 - min (hi (Fin.rev i)) (lo (Fin.last n)) ≤ min (hi i) (lo (Fin.last n)) :=
    fun i => (eq_22_9_5 hlo hhi hlh hsym hnfb i).1
  refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (add_le_add
    (hu.monotoneOn (hm2 i) (hm1 i) (hle i))
    (mul_le_mul_of_nonneg_left (hvm (hle i)) hβ0)) (hp i).le) ⟨⟨1, by omega⟩, mem_univ _, ?_⟩
  have hne0 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hnel : (⟨1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hlt := (eq_22_9_5 hlo hhi hlh hsym hnfb _).2 hne0 hnel
  exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (hu (hm2 _) (hm1 _) hlt)
    (mul_le_mul_of_nonneg_left (hvm hlt.le) hβ0)) (hp _)

/-- LS, §22.9.1, pp. 957–958, the case `S = 2`: both exceptions of (22.9.5) occur, and the two
households' continuation values coincide, `v(c̲_2) = P(v(c̲_2))`: the limiting distribution of
continuation values is degenerate (correcting Kocherlakota's Proposition 4.2 for `S = 2`). -/
theorem sy_degenerate_two {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p lo hi : Fin 2 → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) (hps : ∀ s, p (Fin.rev s) = p s)
    (hlo : Monotone lo) (hlh : ∀ s, lo s ≤ hi s) (hsym : ∀ s, lo (Fin.rev s) = 1 - hi s)
    (hnfb : hi 0 < lo (Fin.last 1)) {u : ℝ → ℝ} {B : ℝ}
    (hB : ∀ s c, |u (clampC lo hi s c)| ≤ B) :
    pathVal β p lo hi (fun x => u (1 - x)) (lo (Fin.last 1)) =
      pathVal β p lo hi u (lo (Fin.last 1)) := by
  obtain ⟨h1, h2⟩ := eq_22_9_4 hβ0 hβ1 hp hsum hps hlo hlh hsym hB
  rw [h1, h2]
  refine sum_congr rfl fun i _ => ?_
  have : 1 - min (hi (Fin.rev i)) (lo (Fin.last 1)) = min (hi i) (lo (Fin.last 1)) := by
    fin_cases i
    · exact sy_eq_first hlh hsym hnfb
    · exact sy_eq_last hlh hsym hnfb
  rw [this]

/-- LS, §22.9.2, pp. 958–959: if adjacent intervals are disjoint, `c̄_k < c̲_{k+1}`, then
`v(c̄_k) = v(c̲_{k+1}) = v̂`, while moving from `c̄_k` to state `k + 1` raises consumption to
`c̲_{k+1}` (type 1's participation constraint binds) and moving back from `c̲_{k+1}` to state `k`
lowers it to `c̄_k`: consumption responds, the continuation value does not. -/
theorem sy_flat (β : ℝ) (p : Fin (n + 1) → ℝ) {lo hi : Fin (n + 1) → ℝ} (hlo : Monotone lo)
    (hhi : Monotone hi) {k k' : Fin (n + 1)} (hkk : ∀ s, s ≤ k ∨ k' ≤ s)
    (hgap : hi k < lo k') (hlhk : lo k ≤ hi k) (f : ℝ → ℝ) :
    pathVal β p lo hi f (hi k) = pathVal β p lo hi f (lo k') ∧
      clampC lo hi k' (hi k) = lo k' ∧ clampC lo hi k (lo k') = hi k := by
  refine ⟨eq_22_8_9 β p lo hi f (pv_gap_clamp hlo hhi hkk ⟨le_rfl, hgap.le⟩
    ⟨hgap.le, le_rfl⟩), ?_, ?_⟩
  · unfold clampC
    exact max_eq_left ((min_le_left _ _).trans hgap.le)
  · unfold clampC
    rw [min_eq_right hgap.le]
    exact max_eq_right hlhk

end LS.NoCommitment
