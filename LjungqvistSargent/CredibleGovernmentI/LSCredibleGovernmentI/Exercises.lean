/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCredibleGovernmentI.FiniteRepetition
import LSCredibleGovernmentI.Recursive
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exercises 24.1–24.3

LS, pp. 1054–1058.

**Exercise 24.1** (Benoit–Krishna). Actions are `Fin 2` (`0, 1 = M, H`) in the first table and
`Fin 3` (`0, 1, 2 = L, M, H`) in the second; competitive equilibria are the diagonal pairs. The
`T`-fold repetition is that of `FiniteRepetition`, with the discounted sum
`(1 − δ) ∑_{s < T} δˢ r_s` (the truncation of (24.5.1)).
* (a) the Nash equilibrium is `(x_M, y_M)` and the Ramsey outcome `(x_H, y_H)`;
  (b)–(c) with the unique Nash equilibrium every SPE of the twice or thrice repeated economy plays
  `(x_M, y_M)` after every history, so the Ramsey outcome cannot be supported in any period;
* (d) the Nash equilibria of the second table are `(x_L, y_L)` and `(x_M, y_M)`;
  (e) twice repeated: play `(x_H, y_H)`, then `(x_M, y_M)` after `(x_H, y_H)` and `(x_L, y_L)`
  otherwise; this is an SPE iff `δ ≥ 5/7` (the deviation gain `20 − 15 = 5` against the loss
  `δ(10 − 3)`); (f) three times at `δ = 0.8`: Ramsey twice, then `(x_M, y_M)`, with `(x_L, y_L)`
  after any deviation, is an SPE, and it is not unique.
* `ex_V_not_interval` (§24.13, claim 1): in the infinitely repeated second economy at
  `δ = 1/100`, `3` and `10` are SPE values but `5` is not, so the SPE value set need not be an
  interval `[v̲, v̄]`.

**Exercise 24.2** (Stokey). `Fin 2` with `0, 1 = L, H`; the table is LS's
(`u(x_H, x_H, y_L) = 20`; Miao's Exercise 21.6 has `15` there, so its results do not transfer).
* (a) Ramsey outcome `(x_H, y_H)`; (c) no pure-strategy Nash equilibrium;
* for `20/29 ≤ δ < 1`, `V = [1, 10]` (`ex242_V`): (e) worst value `1`, (g) best value `10`;
* (f) `δ = (1/10)^{1/20} ≈ 0.8913` (`ex242_delta`) lies in `[20/29, 1)`, and infinite repetition
  of the Ramsey outcome is an SPE; (h)–(k) with `δ²⁰ = 1/10` the worst SPE path is `(x_L, y_L)`
  for 20 periods and `(x_H, y_H)` thereafter, and `v_j = δ^{−j}` (`j ≤ 20`) is the continuation
  value of `σʲ`, whose path is `(x_L, y_L)` for `20 − j` periods and then `(x_H, y_H)`;
* (l) repetition of the Ramsey outcome needs `δ ≥ 10/19` and works for `δ ≥ 20/29`; the exact
  lowest `δ` is not formalised (beyond the text, deferred).

**Exercise 24.3** (Kydland–Prescott), `r(x, y) = −½[(U* − θ(y − x))² + y²]` on `[0, 10]²`:
(a)–(e) closed forms (`H(x) = θ(U* + θx)/(1 + θ²)`, Nash `y = θU*`, Ramsey `y = 0`, `v^R > v^N`);
(h) Nash repetition as a recursive SPE; (i)–(j) at `δ = 0.95`, `U* = 5`, `θ = 1`: `v^R = −12.5`,
`v^N = −25`, the worst value `v̲ = −56.25` (attained by method 3) and Abreu's value `−15`;
(k) `δ_c = 1/(2 + θ²)` (`= 1/3`); (l) `δ̃_c = 1/8` with worst value `−56.25` there; (m) at
`δ = 0.08` every SPE value lies strictly between `−56.25` and `−12.5`.
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

/-! ### Exercise 24.1 -/

/-- The payoffs of the first table of Exercise 24.1 (`0, 1 = M, H`): `r(x, y) = u(x, x, y)`. -/
noncomputable def ex241_r2 (x y : Fin 2) : ℝ :=
  if x = 0 then (if y = 0 then 10 else 4) else (if y = 0 then 20 else 15)

/-- The payoffs of the second table of Exercise 24.1 (`0, 1, 2 = L, M, H`). -/
noncomputable def ex241_r3 (x y : Fin 3) : ℝ :=
  if x = 0 then (if y = 0 then 3 else if y = 1 then 1 else 0)
  else if x = 1 then (if y = 0 then 7 else if y = 1 then 10 else 4)
  else (if y = 0 then 9 else if y = 1 then 20 else 15)

/-- The competitive equilibria of Exercise 24.1: the diagonal. -/
def ex241_C (n : ℕ) : Set (Fin n × Fin n) := {q | q.1 = q.2}

/-- **Exercise 24.1 (a)** (LS, p. 1055): the unique Nash equilibrium is `(x_M, y_M)` and the
Ramsey outcome is `(x_H, y_H)`. -/
theorem exercise_24_1_a :
    cg_IsNash (ex241_C 2) ex241_r2 0 0 ∧
      (∀ x y, cg_IsNash (ex241_C 2) ex241_r2 x y → x = 0 ∧ y = 0) ∧
      cg_IsRamsey (ex241_C 2) ex241_r2 1 1 ∧
      (∀ x y, cg_IsRamsey (ex241_C 2) ex241_r2 x y → x = 1 ∧ y = 1) := by
  refine ⟨⟨rfl, fun y => ?_⟩, fun x y h => ?_, ⟨rfl, ?_⟩, fun x y h => ?_⟩
  · fin_cases y <;> norm_num [ex241_r2]
  · obtain ⟨hxy, hmax⟩ := h
    have hxy' : x = y := hxy
    subst hxy'
    fin_cases x
    · exact ⟨rfl, rfl⟩
    · have := hmax 0; norm_num [ex241_r2] at this
  · rintro ⟨x, y⟩ (hq : x = y)
    subst hq
    fin_cases x <;> norm_num [ex241_r2]
  · obtain ⟨hxy, hmax⟩ := h
    have hxy' : x = y := hxy
    subst hxy'
    have := hmax (1, 1) rfl
    fin_cases x
    · norm_num [ex241_r2] at this
    · exact ⟨rfl, rfl⟩

theorem ex241_uniq2 : ∀ x y, (x, y) ∈ ex241_C 2 → (∀ η, ex241_r2 x η ≤ ex241_r2 x y) →
    x = 0 ∧ y = 0 := fun x y hC hmax => exercise_24_1_a.2.1 x y ⟨hC, hmax⟩

/-- **Exercise 24.1 (b)** (LS, p. 1055): in the twice repeated economy every SPE plays the Nash
outcome `(x_M, y_M)` in both periods, so the Ramsey outcome cannot be supported in the first
period by reverting to Nash. -/
theorem exercise_24_1_b {δ : ℝ} (hδ1 : δ < 1) (σ : CGProfile (Fin 2) (Fin 2))
    (hσ : fin_IsSPE δ ex241_r2 (ex241_C 2) 2 σ) :
    σ [] = (0, 0) ∧ (∀ q, σ [q] = (0, 0)) ∧ σ [] ≠ (1, 1) := by
  have h := fin_unique_nash hδ1 ex241_uniq2 hσ
  refine ⟨h [] (by simp), fun q => h [q] (by simp), ?_⟩
  rw [h [] (by simp)]
  decide

/-- **Exercise 24.1 (c)** (LS, p. 1055): in the thrice repeated economy every SPE plays the Nash
outcome after every history; the Ramsey outcome is supported neither in the first nor in the
second period. -/
theorem exercise_24_1_c {δ : ℝ} (hδ1 : δ < 1) (σ : CGProfile (Fin 2) (Fin 2))
    (hσ : fin_IsSPE δ ex241_r2 (ex241_C 2) 3 σ) :
    σ [] ≠ (1, 1) ∧ ∀ q, σ [q] ≠ (1, 1) := by
  have h := fin_unique_nash hδ1 ex241_uniq2 hσ
  refine ⟨by rw [h [] (by simp)]; decide, fun q => by rw [h [q] (by simp)]; decide⟩

/-- **Exercise 24.1 (d)** (LS, p. 1055): the Nash equilibria of the second table are
`(x_L, y_L)` and `(x_M, y_M)`; the Ramsey outcome is `(x_H, y_H)`. -/
theorem exercise_24_1_d :
    (∀ x y, cg_IsNash (ex241_C 3) ex241_r3 x y ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1)) ∧
      cg_IsRamsey (ex241_C 3) ex241_r3 2 2 := by
  refine ⟨fun x y => ⟨fun ⟨hxy, hmax⟩ => ?_, fun h => ?_⟩, ⟨rfl, ?_⟩⟩
  · have hxy' : x = y := hxy
    subst hxy'
    fin_cases x
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · have := hmax 1; norm_num [ex241_r3] at this
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, fun η => by fin_cases η <;> norm_num [ex241_r3]⟩
    · exact ⟨rfl, fun η => by fin_cases η <;> norm_num [ex241_r3]⟩
  · rintro ⟨x, y⟩ (hq : x = y)
    subst hq
    fin_cases x <;> norm_num [ex241_r3]

/-- The SPE of Exercise 24.1 (e): `(x_H, y_H)`, then `(x_M, y_M)` after `(x_H, y_H)` and
`(x_L, y_L)` otherwise. -/
noncomputable def ex241_σe : CGProfile (Fin 3) (Fin 3)
  | [] => (2, 2)
  | [q] => if q = (2, 2) then (1, 1) else (0, 0)
  | _ => (0, 0)

/-- **Exercise 24.1 (e)** (LS, p. 1055). In the twice repeated economy the profile `ex241_σe`
supports the Ramsey outcome in the first period; it is an SPE iff `δ ≥ 5/7` (the deviation gain
`20 − 15` must not exceed the discounted loss `δ(10 − 3)`). -/
theorem exercise_24_1_e {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ex241_σe [] = (2, 2) ∧ (fin_IsSPE δ ex241_r3 (ex241_C 3) 2 ex241_σe ↔ 5 / 7 ≤ δ) := by
  have h1 : 0 < 1 - δ := by linarith
  refine ⟨rfl, ⟨fun h => ?_, fun hδ => ?_⟩⟩
  · have := (h [] (by simp)).2 1
    simp [ex241_σe, cg_cont, fin_U, ex241_r3] at this
    nlinarith
  · intro h hlen
    rcases h with _ | ⟨q, _ | ⟨q', t⟩⟩
    · refine ⟨rfl, fun η => ?_⟩
      fin_cases η <;> simp [ex241_σe, cg_cont, fin_U, ex241_r3] <;> nlinarith
    · refine ⟨?_, fun η => ?_⟩
      · by_cases hq : q = (2, 2)
        · simp [ex241_σe, hq, ex241_C]
        · simp [ex241_σe, hq, ex241_C]
      · by_cases hq : q = (2, 2)
        · fin_cases η <;> simp [ex241_σe, hq, fin_U, ex241_r3] <;> nlinarith
        · fin_cases η <;> simp [ex241_σe, hq, fin_U, ex241_r3] <;> nlinarith
    · simp at hlen

/-- The SPE of Exercise 24.1 (f): `(x_H, y_H)` twice and then `(x_M, y_M)` along the path; after
any deviation `(x_L, y_L)` forever. -/
noncomputable def ex241_σf : CGProfile (Fin 3) (Fin 3)
  | [] => (2, 2)
  | [q] => if q = (2, 2) then (2, 2) else (0, 0)
  | [q₁, q₂] => if q₁ = (2, 2) ∧ q₂ = (2, 2) then (1, 1) else (0, 0)
  | _ => (0, 0)

/-- Another SPE for Exercise 24.1 (f): as `ex241_σf`, except that after a first-period deviation
the third period plays `(x_M, y_M)`. -/
noncomputable def ex241_σf' : CGProfile (Fin 3) (Fin 3)
  | [] => (2, 2)
  | [q] => if q = (2, 2) then (2, 2) else (0, 0)
  | [q₁, q₂] => if q₁ = (2, 2) then (if q₂ = (2, 2) then (1, 1) else (0, 0)) else (1, 1)
  | _ => (0, 0)

/-- **Exercise 24.1 (f)** (LS, p. 1055). At `δ = 0.8`, in the thrice repeated economy the profile
`ex241_σf` is an SPE that supports the Ramsey outcome `(x_H, y_H)` in the first two periods. It
is not unique: `ex241_σf'` is a different SPE with the same outcome path. -/
theorem exercise_24_1_f :
    fin_IsSPE (4 / 5) ex241_r3 (ex241_C 3) 3 ex241_σf ∧ ex241_σf [] = (2, 2) ∧
      ex241_σf [(2, 2)] = (2, 2) ∧ ex241_σf [(2, 2), (2, 2)] = (1, 1) ∧
      fin_IsSPE (4 / 5) ex241_r3 (ex241_C 3) 3 ex241_σf' ∧ ex241_σf' [] = (2, 2) ∧
      ex241_σf' [(2, 2)] = (2, 2) ∧ ex241_σf' [(2, 2), (2, 2)] = (1, 1) ∧
      ex241_σf ≠ ex241_σf' := by
  refine ⟨?_, rfl, by simp [ex241_σf], by simp [ex241_σf], ?_, rfl, by simp [ex241_σf'],
    by simp [ex241_σf'], fun h => ?_⟩
  · intro h hlen
    rcases h with _ | ⟨q, _ | ⟨q', _ | ⟨q'', t⟩⟩⟩
    · refine ⟨rfl, fun η => ?_⟩
      fin_cases η <;> norm_num [ex241_σf, cg_cont, fin_U, ex241_r3]
    · by_cases hq : q = (2, 2)
      · subst hq
        refine ⟨by simp [ex241_σf, ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf, cg_cont, fin_U, ex241_r3]
      · refine ⟨by simp [ex241_σf, hq, ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf, hq, cg_cont, fin_U, ex241_r3]
    · by_cases hq : q = (2, 2) ∧ q' = (2, 2)
      · refine ⟨by simp [ex241_σf, hq, ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf, hq, cg_cont, fin_U, ex241_r3]
      · refine ⟨by simp only [ex241_σf, hq, ↓reduceIte]; rfl, fun η => ?_⟩
        simp only [ex241_σf, hq, ↓reduceIte]
        fin_cases η <;> norm_num [fin_U, ex241_r3]
    · exact absurd hlen (by simp)
  · intro h hlen
    rcases h with _ | ⟨q, _ | ⟨q', _ | ⟨q'', t⟩⟩⟩
    · refine ⟨rfl, fun η => ?_⟩
      fin_cases η <;> norm_num [ex241_σf', cg_cont, fin_U, ex241_r3]
    · by_cases hq : q = (2, 2)
      · subst hq
        refine ⟨by simp [ex241_σf', ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf', cg_cont, fin_U, ex241_r3]
      · refine ⟨by simp [ex241_σf', hq, ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf', hq, cg_cont, fin_U, ex241_r3]
    · by_cases hq : q = (2, 2)
      · by_cases hq' : q' = (2, 2)
        · refine ⟨by simp [ex241_σf', hq, hq', ex241_C], fun η => ?_⟩
          fin_cases η <;> norm_num [ex241_σf', hq, hq', cg_cont, fin_U, ex241_r3]
        · refine ⟨by simp [ex241_σf', hq, hq', ex241_C], fun η => ?_⟩
          fin_cases η <;> norm_num [ex241_σf', hq, hq', cg_cont, fin_U, ex241_r3]
      · refine ⟨by simp [ex241_σf', hq, ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf', hq, cg_cont, fin_U, ex241_r3]
    · exact absurd hlen (by simp)
  · have := congrFun h [(2, 1), (0, 0)]
    simp [ex241_σf, ex241_σf'] at this

theorem ex241_r3_abs_le (x y : Fin 3) : |ex241_r3 x y| ≤ 20 := by
  fin_cases x <;> fin_cases y <;> norm_num [ex241_r3, abs_le]

/-- LS, §24.13, claim 1 (p. 1047), "the set of equilibrium values is a compact subset `[v̲, v̄]`":
`V` is compact but need not be an interval. In the infinitely repeated second economy of
Exercise 24.1 at `δ = 1/100`, the two Nash repetitions give SPE values `3` and `10`, but `5` is
not an SPE value. -/
theorem ex_V_not_interval :
    (3 : ℝ) ∈ ls_V (1 / 100) ex241_r3 (ex241_C 3) ∧ (10 : ℝ) ∈ ls_V (1 / 100) ex241_r3 (ex241_C 3) ∧
      (5 : ℝ) ∉ ls_V (1 / 100) ex241_r3 (ex241_C 3) := by
  have hδ0 : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have hδ1 : (1 / 100 : ℝ) < 1 := by norm_num
  have hN := exercise_24_1_d.1
  obtain ⟨hL, hLv, -⟩ :=
    rep_nash_repetition hδ0 hδ1 ex241_r3_abs_le ((hN 0 0).2 (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨hM, hMv, -⟩ :=
    rep_nash_repetition hδ0 hδ1 ex241_r3_abs_le ((hN 1 1).2 (Or.inr ⟨rfl, rfl⟩))
  refine ⟨⟨_, hL, by rw [hLv]; norm_num [ex241_r3]⟩, ⟨_, hM, by rw [hMv]; norm_num [ex241_r3]⟩, ?_⟩
  rintro ⟨σ, hσ, hv⟩
  rw [eq_24_5_3 hδ0 hδ1 ex241_r3_abs_le] at hv
  have hC : (σ []).1 = (σ []).2 := (hσ []).1
  have hw := abs_le.1 (cg_abs_U_le hδ0 hδ1 ex241_r3_abs_le (cg_cont σ [σ []]))
  generalize cg_U (1 / 100) ex241_r3 (cg_cont σ [σ []]) = w at hv hw
  generalize σ [] = q at hv hC
  obtain ⟨x, y⟩ := q
  simp only at hC hv
  subst hC
  fin_cases x <;> norm_num [ex241_r3] at hv <;> linarith [hw.1, hw.2]

/-! ### Exercise 24.2 -/

/-- The outcome path of `rs_punish` from `v`: if `s₀ = v` and `s_{k+1} = n(s_k)`, the path is
`z(s_k)`. -/
theorem ex_punish_path {X Y : Type*} (z : ℝ → X × Y) (n : ℝ → ℝ) (vmin v : ℝ) (s : ℕ → ℝ)
    (h0 : s 0 = v) (hs : ∀ k, s (k + 1) = n (s k)) :
    ∀ k, cg_path (rs_punish z n vmin v) k = z (s k) := by
  classical
  unfold rs_punish
  have hseq : ∀ k, cg_recSeq (fun s => (z s).1) (fun s => (z s).2)
      (fun s x y => if (x, y) = z s then n s else vmin) v k = s k := by
    intro k
    induction k with
    | zero => rw [h0]; rfl
    | succ k ih =>
      rw [(definition_24_11 _ _ _ v k).2.2, ih, hs]
      simp
  intro k
  rw [(definition_24_11 _ _ _ v k).1, hseq]

/-- The payoffs `u(x_i, x_i, y_j)` of Exercise 24.2 (LS, p. 1056), `0, 1 = L, H`:
`r(x_L, y_L) = 0`, `r(x_L, y_H) = 1`, `r(x_H, y_L) = 20`, `r(x_H, y_H) = 10`. -/
noncomputable def ex242_r (x y : Fin 2) : ℝ :=
  if x = 0 then (if y = 0 then 0 else 1) else (if y = 0 then 20 else 10)

theorem ex242_r_abs_le (x y : Fin 2) : |ex242_r x y| ≤ 20 := by
  fin_cases x <;> fin_cases y <;> norm_num [ex242_r, abs_le]

/-- **Exercise 24.2 (a)** (LS, p. 1056): the Ramsey outcome is `(x_H, y_H)`, with value `10`. -/
theorem exercise_24_2_a :
    cg_IsRamsey (ex241_C 2) ex242_r 1 1 ∧
      (∀ x y, cg_IsRamsey (ex241_C 2) ex242_r x y → x = 1 ∧ y = 1) ∧ ex242_r 1 1 = 10 := by
  refine ⟨⟨rfl, ?_⟩, fun x y h => ?_, by norm_num [ex242_r]⟩
  · rintro ⟨x, y⟩ (hq : x = y)
    subst hq
    fin_cases x <;> norm_num [ex242_r]
  · obtain ⟨hxy, hmax⟩ := h
    have hxy' : x = y := hxy
    subst hxy'
    have := hmax (1, 1) rfl
    fin_cases x
    · norm_num [ex242_r] at this
    · exact ⟨rfl, rfl⟩

/-- **Exercise 24.2 (b)–(c)** (LS, p. 1056): a Nash equilibrium is a competitive pair with `y` a
best response to `x` (Definition 5); there is none in pure strategies. -/
theorem exercise_24_2_c : ∀ x y, ¬ cg_IsNash (ex241_C 2) ex242_r x y := by
  rintro x y ⟨hxy, hmax⟩
  have hxy' : x = y := hxy
  subst hxy'
  fin_cases x
  · have := hmax 1; norm_num [ex242_r] at this
  · have := hmax 0; norm_num [ex242_r] at this

/-- **Exercise 24.2 (d)** (LS, p. 1056): an SPE of the infinitely repeated economy is Definition 6
(`ls_IsSPE`), equivalently Miao's `cg_IsSPE`. -/
theorem exercise_24_2_d {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (σ : CGProfile (Fin 2) (Fin 2)) :
    ls_IsSPE δ ex242_r (ex241_C 2) σ ↔ cg_IsSPE δ ex242_r (ex241_C 2) σ :=
  definition_24_6 hδ0 hδ1 ex242_r_abs_le σ

/-- The prescription of the recursive SPE of Exercise 24.2: `(x_L, y_L)` at states `v ≤ 10δ`,
`(x_H, y_H)` above. -/
noncomputable def ex242_z (δ v : ℝ) : Fin 2 × Fin 2 := if v ≤ 10 * δ then (0, 0) else (1, 1)

/-- The continuation after adherence: `v/δ` at `(x_L, y_L)`, `(v − 10(1 − δ))/δ` at `(x_H, y_H)`;
the punishment is the worst value `1`. -/
noncomputable def ex242_n (δ v : ℝ) : ℝ := if v ≤ 10 * δ then v / δ else (v - 10 * (1 - δ)) / δ

/-- For `20/29 ≤ δ < 1`, from every state `v ∈ [1, 10]` the recursive strategy
`rs_punish (ex242_z δ) (ex242_n δ) 1` is an SPE with value `v`. -/
theorem ex242_spe {δ : ℝ} (hδ : 20 / 29 ≤ δ) (hδ1 : δ < 1) :
    ∀ v ∈ Set.Icc (1 : ℝ) 10, ls_IsSPE δ ex242_r (ex241_C 2) (rs_punish (ex242_z δ) (ex242_n δ) 1 v)
      ∧ cg_U δ ex242_r (rs_punish (ex242_z δ) (ex242_n δ) 1 v) = v := by
  have hδ0 : 0 < δ := by linarith
  refine rs_punish_spe hδ0.le hδ1 ex242_r_abs_le (Metric.isBounded_Icc 1 10)
    ⟨le_rfl, by norm_num⟩ (fun s hs => ?_) (fun s _ => ?_) (fun s hs => ?_) (fun s hs η => ?_)
  · obtain ⟨h1, h2⟩ := hs
    unfold ex242_n
    split_ifs with h
    · exact ⟨by rw [le_div_iff₀ hδ0]; linarith, by rw [div_le_iff₀ hδ0]; linarith⟩
    · push Not at h
      exact ⟨by rw [le_div_iff₀ hδ0]; linarith, by rw [div_le_iff₀ hδ0]; linarith⟩
  · unfold ex242_z
    split_ifs
    · rfl
    · rfl
  · unfold ex242_z ex242_n
    split_ifs
    · simp only [ex242_r]; norm_num; field_simp
    · simp only [ex242_r]; norm_num; field_simp; ring
  · obtain ⟨h1, h2⟩ := hs
    unfold ex242_z
    split_ifs with h
    · fin_cases η <;> norm_num [ex242_r] <;> linarith
    · push Not at h
      fin_cases η <;> norm_num [ex242_r] <;> linarith

/-- For `20/29 ≤ δ < 1` the SPE value set of Exercise 24.2 is `V = [1, 10]`. -/
theorem ex242_V {δ : ℝ} (hδ : 20 / 29 ≤ δ) (hδ1 : δ < 1) :
    ls_V δ ex242_r (ex241_C 2) = Set.Icc 1 10 := by
  have hδ0 : 0 ≤ δ := by linarith
  refine Set.Subset.antisymm (fun v hv => ⟨?_, ?_⟩) (fun v hv => ⟨_, ex242_spe hδ hδ1 v hv⟩)
  · refine rs_V_lower hδ0 hδ1 ex242_r_abs_le (fun x y hC => ?_) v hv
    have hxy : x = y := hC
    subst hxy
    fin_cases x
    · exact ⟨1, by norm_num [ex242_r]⟩
    · exact ⟨0, by norm_num [ex242_r]⟩
  · have := rs_V_subset_Icc (a := 0) hδ0 hδ1 ex242_r_abs_le (fun q hq => ?_)
      exercise_24_2_a.1 hv
    · have h10 : ex242_r 1 1 = 10 := exercise_24_2_a.2.2
      rw [h10] at this
      exact this.2
    · obtain ⟨x, y⟩ := q
      have hxy : x = y := hq
      subst hxy
      fin_cases x <;> norm_num [ex242_r]

/-- **Exercise 24.2 (e)** (LS, p. 1056): for `20/29 ≤ δ < 1` the worst SPE value is
`1 = min_y max_η r(h(y), η)`. -/
theorem exercise_24_2_e {δ : ℝ} (hδ : 20 / 29 ≤ δ) (hδ1 : δ < 1) :
    IsLeast (ls_V δ ex242_r (ex241_C 2)) 1 := by
  rw [ex242_V hδ hδ1]
  exact isLeast_Icc (by norm_num)

/-- **Exercise 24.2 (g)** (LS, p. 1056): for `20/29 ≤ δ < 1` the best SPE value is the Ramsey
value `10`. -/
theorem exercise_24_2_g {δ : ℝ} (hδ : 20 / 29 ≤ δ) (hδ1 : δ < 1) :
    IsGreatest (ls_V δ ex242_r (ex241_C 2)) 10 := by
  rw [ex242_V hδ hδ1]
  exact isGreatest_Icc (by norm_num)

/-- Exercise 24.2 (f): `δ = (1/10)^{1/20}` satisfies `δ²⁰ = 1/10`, and any `δ > 0` with
`δ²⁰ = 1/10` lies in `[20/29, 1)`. -/
theorem ex242_delta :
    ((1 / 10 : ℝ) ^ ((1 : ℝ) / 20)) ^ 20 = 1 / 10 ∧ 0 < (1 / 10 : ℝ) ^ ((1 : ℝ) / 20) ∧
      ∀ δ : ℝ, 0 < δ → δ ^ 20 = 1 / 10 → 20 / 29 ≤ δ ∧ δ < 1 := by
  refine ⟨?_, Real.rpow_pos_of_pos (by norm_num) _, fun δ hδ0 h20 => ⟨?_, ?_⟩⟩
  · rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  · by_contra h
    push Not at h
    have h1 : δ ^ 20 < (20 / 29 : ℝ) ^ 20 := pow_lt_pow_left₀ h hδ0.le (by norm_num)
    rw [h20] at h1
    norm_num at h1
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := 20) h
    rw [h20] at this
    norm_num at this

/-- **Exercise 24.2 (f)** (LS, p. 1056). At `δ = .8913` (any `δ > 0` with `δ²⁰ = 1/10`) infinite
repetition of the Ramsey outcome is an SPE outcome: the recursive strategy from the state `10`
plays `(x_H, y_H)` forever and punishes any deviation with the worst value `1`. -/
theorem exercise_24_2_f {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) :
    ls_IsSPE δ ex242_r (ex241_C 2) (rs_punish (ex242_z δ) (ex242_n δ) 1 10) ∧
      cg_path (rs_punish (ex242_z δ) (ex242_n δ) 1 10) = fun _ => (1, 1) := by
  obtain ⟨hδ, hδ1⟩ := ex242_delta.2.2 δ hδ0 h20
  have h10 : ¬ (10 : ℝ) ≤ 10 * δ := by linarith
  refine ⟨(ex242_spe hδ hδ1 10 ⟨by norm_num, le_rfl⟩).1, funext fun k => ?_⟩
  rw [ex_punish_path _ _ 1 10 (fun _ => 10) rfl (fun k => ?_) k]
  · simp only [ex242_z, h10, ↓reduceIte]
  · simp only [ex242_n, h10, ↓reduceIte]
    field_simp
    ring

/-- The state sequence of the worst SPE of Exercise 24.2 when `δ²⁰ = 1/10`:
`s_k = δ^{−k}` for `k ≤ 20`, then `10`. -/
noncomputable def ex242_s (δ : ℝ) (k : ℕ) : ℝ := if k ≤ 20 then 1 / δ ^ k else 10

theorem ex242_s_step {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) (k : ℕ) :
    ex242_s δ (k + 1) = ex242_n δ (ex242_s δ k) ∧ (ex242_s δ k ≤ 10 * δ ↔ k < 20) := by
  obtain ⟨-, hδ1⟩ := ex242_delta.2.2 δ hδ0 h20
  have hp : ∀ j, 0 < δ ^ j := fun j => pow_pos hδ0 j
  have h20' : 1 / δ ^ 20 = 10 := by rw [h20]; norm_num
  have hlt : ¬ (10 : ℝ) ≤ 10 * δ := by linarith
  rcases lt_or_ge k 20 with hk | hk
  · have hle : 1 / δ ^ k ≤ 10 * δ := by
      have h1 : δ ^ 20 ≤ δ ^ (k + 1) := pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
      rw [h20, pow_succ] at h1
      rw [div_le_iff₀ (hp k)]
      nlinarith
    have hk' : k ≤ 20 := by omega
    have hk1 : k + 1 ≤ 20 := by omega
    have hsk : ex242_s δ k = 1 / δ ^ k := by simp only [ex242_s, hk', ↓reduceIte]
    refine ⟨?_, ⟨fun _ => hk, fun _ => by rw [hsk]; exact hle⟩⟩
    rw [hsk]
    simp only [ex242_s, ex242_n, hle, hk1, ↓reduceIte]
    rw [pow_succ]
    field_simp
  · have hsk : ex242_s δ k = 10 := by
      simp only [ex242_s]
      split_ifs with h
      · have : k = 20 := by omega
        rw [this, h20']
      · rfl
    have hk1 : ¬ (k + 1 ≤ 20) := by omega
    have hsk1 : ex242_s δ (k + 1) = 10 := by simp only [ex242_s, hk1, ↓reduceIte]
    refine ⟨?_, ⟨fun h => absurd (hsk ▸ h) hlt, fun h => absurd h (by omega)⟩⟩
    rw [hsk, hsk1]
    simp only [ex242_n, hlt, ↓reduceIte]
    field_simp
    ring

/-- **Exercise 24.2 (h)–(k)** (LS, pp. 1056–1057), with `δ²⁰ = 1/10` (`δ = .8913`). For
`j ≤ 20`, `v_j = δ^{−j}` is an SPE value, the continuation value that induces adherence to the
first-period outcome `(x_L, y_L)` of `σ^{j−1}` (`(1 − δ) r(x_L, y_L) + δ v_j = v_{j−1}`), and the
outcome path of `σʲ` is `(x_L, y_L)` for `20 − j` periods and `(x_H, y_H)` thereafter
(`v₀ = 1` is the worst SPE, part (h)). -/
theorem exercise_24_2_k {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) {j : ℕ} (hj : j ≤ 20) :
    ls_IsSPE δ ex242_r (ex241_C 2) (rs_punish (ex242_z δ) (ex242_n δ) 1 (1 / δ ^ j)) ∧
      cg_U δ ex242_r (rs_punish (ex242_z δ) (ex242_n δ) 1 (1 / δ ^ j)) = 1 / δ ^ j ∧
      (0 < j → (1 - δ) * ex242_r 0 0 + δ * (1 / δ ^ j) = 1 / δ ^ (j - 1)) ∧
      ∀ k, cg_path (rs_punish (ex242_z δ) (ex242_n δ) 1 (1 / δ ^ j)) k =
        if j + k < 20 then (0, 0) else (1, 1) := by
  obtain ⟨hδ, hδ1⟩ := ex242_delta.2.2 δ hδ0 h20
  have hsj : ex242_s δ j = 1 / δ ^ j := by simp only [ex242_s, hj, ↓reduceIte]
  have hmem : 1 / δ ^ j ∈ Set.Icc (1 : ℝ) 10 := by
    have hp := pow_pos hδ0 j
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hp, one_mul]; exact pow_le_one₀ hδ0.le hδ1.le
    · have h1 : δ ^ 20 ≤ δ ^ j := pow_le_pow_of_le_one hδ0.le hδ1.le hj
      rw [div_le_iff₀ hp]
      rw [h20] at h1
      linarith
  obtain ⟨hspe, hval⟩ := ex242_spe hδ hδ1 _ hmem
  refine ⟨hspe, hval, fun hj0 => ?_, fun k => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [ex242_r, Nat.add_sub_cancel]
    norm_num
    rw [pow_succ]
    field_simp
  · rw [ex_punish_path _ _ 1 _ (fun k => ex242_s δ (j + k)) (by rw [Nat.add_zero, hsj])
      (fun k => by rw [← Nat.add_assoc]; exact (ex242_s_step hδ0 h20 (j + k)).1) k]
    simp only [ex242_z]
    by_cases h : j + k < 20
    · have h' := (ex242_s_step hδ0 h20 (j + k)).2.2 h
      simp only [h', h, ↓reduceIte]
    · have h' : ¬ ex242_s δ (j + k) ≤ 10 * δ :=
        fun h' => h ((ex242_s_step hδ0 h20 (j + k)).2.1 h')
      simp only [h', h, ↓reduceIte]

/-- **Exercise 24.2 (h)** (LS, p. 1056): with `δ²⁰ = 1/10` the worst SPE (value `1`) has outcome
path `(x_L, y_L)` for the first 20 periods and `(x_H, y_H)` thereafter. -/
theorem exercise_24_2_h {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) :
    ls_IsSPE δ ex242_r (ex241_C 2) (rs_punish (ex242_z δ) (ex242_n δ) 1 1) ∧
      cg_U δ ex242_r (rs_punish (ex242_z δ) (ex242_n δ) 1 1) = 1 ∧
      IsLeast (ls_V δ ex242_r (ex241_C 2)) 1 ∧
      ∀ k, cg_path (rs_punish (ex242_z δ) (ex242_n δ) 1 1) k =
        if k < 20 then (0, 0) else (1, 1) := by
  obtain ⟨hδ, hδ1⟩ := ex242_delta.2.2 δ hδ0 h20
  have h := exercise_24_2_k hδ0 h20 (j := 0) (by norm_num)
  simp only [pow_zero, div_one, zero_add] at h
  exact ⟨h.1, h.2.1, exercise_24_2_e hδ hδ1, h.2.2.2⟩

/-- **Exercise 24.2 (i)** (LS, p. 1056): `v₁ = 1/δ`; `σ¹` plays `(x_L, y_L)` for 19 periods. -/
theorem exercise_24_2_i {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) :
    (1 - δ) * ex242_r 0 0 + δ * (1 / δ) = 1 ∧
      ∀ k, cg_path (rs_punish (ex242_z δ) (ex242_n δ) 1 (1 / δ ^ 1)) k =
        if 1 + k < 20 then (0, 0) else (1, 1) := by
  have h := exercise_24_2_k hδ0 h20 (j := 1) (by norm_num)
  refine ⟨?_, h.2.2.2⟩
  have := h.2.2.1 (by norm_num)
  simpa using this

/-- **Exercise 24.2 (j)** (LS, p. 1057): `v₂ = 1/δ²` induces adherence to the first-period
outcome of `σ¹`; `σ²` plays `(x_L, y_L)` for 18 periods. -/
theorem exercise_24_2_j {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) :
    (1 - δ) * ex242_r 0 0 + δ * (1 / δ ^ 2) = 1 / δ ∧
      ∀ k, cg_path (rs_punish (ex242_z δ) (ex242_n δ) 1 (1 / δ ^ 2)) k =
        if 2 + k < 20 then (0, 0) else (1, 1) := by
  have h := exercise_24_2_k hδ0 h20 (j := 2) (by norm_num)
  refine ⟨?_, h.2.2.2⟩
  have := h.2.2.1 (by norm_num)
  simpa using this

/-- **Exercise 24.2 (l)** (LS, p. 1057), bounds. If infinite repetition of the Ramsey outcome is
an SPE outcome then `δ ≥ 10/19`; and it is one for every `δ ∈ [20/29, 1)`. (The exact lowest
`δ` is not formalised.) -/
theorem exercise_24_2_l {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ((∃ σ, ls_IsSPE δ ex242_r (ex241_C 2) σ ∧ cg_path σ = fun _ => (1, 1)) → 10 / 19 ≤ δ) ∧
      (20 / 29 ≤ δ → ∃ σ, ls_IsSPE δ ex242_r (ex241_C 2) σ ∧ cg_path σ = fun _ => (1, 1)) := by
  refine ⟨fun ⟨σ, hσ, hp⟩ => ?_, fun hδ => ?_⟩
  · have hU : cg_U δ ex242_r σ = 10 := by
      unfold cg_U
      rw [hp, cg_pathValue_const hδ0 hδ1]
      norm_num [ex242_r]
    have h0 : σ [] = (1, 1) := by
      have := congrFun hp 0
      simpa [cg_path] using this
    obtain ⟨hcont, -, hdev⟩ := (lemma_24_6 hδ0 hδ1 ex242_r_abs_le σ).1 hσ
    have h1 := hdev 0
    rw [← eq_24_5_3 hδ0 hδ1 ex242_r_abs_le, hU, h0] at h1
    have h2 := rs_V_lower (c := 1) hδ0 hδ1 ex242_r_abs_le (fun x y hC => by
      have hxy : x = y := hC
      subst hxy
      fin_cases x
      · exact ⟨1, by norm_num [ex242_r]⟩
      · exact ⟨0, by norm_num [ex242_r]⟩) _ ⟨_, hcont 1 0, rfl⟩
    norm_num [ex242_r] at h1
    nlinarith
  · refine ⟨_, (ex242_spe hδ hδ1 10 ⟨by norm_num, le_rfl⟩).1, funext fun k => ?_⟩
    have h10 : ¬ (10 : ℝ) ≤ 10 * δ := by linarith
    rw [ex_punish_path _ _ 1 10 (fun _ => 10) rfl (fun k => ?_) k]
    · simp only [ex242_z, h10, ↓reduceIte]
    · have : δ ≠ 0 := by linarith
      simp only [ex242_n, h10, ↓reduceIte]
      field_simp
      ring

/-! ### Exercise 24.3 -/

/-- The government's return of Exercise 24.3 (LS, p. 1057):
`r(x, y) = −½[(U* − θ(y − x))² + y²]`. -/
noncomputable def ex243_r (U θ x y : ℝ) : ℝ := -(1 / 2) * ((U - θ * (y - x)) ^ 2 + y ^ 2)

/-- The government's best response `H(x) = θ(U* + θx)/(1 + θ²)`. -/
noncomputable def ex243_H (U θ x : ℝ) : ℝ := θ * (U + θ * x) / (1 + θ ^ 2)

/-- Actions `[0, 10]`. -/
abbrev ex243_K : Type := Set.Icc (0 : ℝ) 10

/-- The return on `[0, 10]²`. -/
noncomputable def ex243_rK (U θ : ℝ) (x y : ex243_K) : ℝ := ex243_r U θ x y

/-- Competitive equilibria `x = y`. -/
def ex243_C : Set (ex243_K × ex243_K) := {q | (q.1 : ℝ) = q.2}

/-- **Exercise 24.3 (a)** (LS, p. 1058): a private agent's forecast `ξ = y` uniquely maximises
`−½(y − ξ)²`, so in a competitive equilibrium `x = y` and `U = U*`. -/
theorem exercise_24_3_a (U θ x y : ℝ) :
    (∀ ξ, -(1 / 2) * (y - ξ) ^ 2 ≤ -(1 / 2) * (y - x) ^ 2) ↔ x = y ∧ U - θ * (y - x) = U := by
  constructor
  · intro h
    have h1 := h y
    have hx : x = y := by nlinarith [sq_nonneg (y - x), pow_eq_zero_iff (n := 2) (a := y - x)]
    refine ⟨hx, by rw [hx]; ring⟩
  · rintro ⟨rfl, -⟩ ξ
    nlinarith [sq_nonneg (x - ξ)]

/-- **Exercise 24.3 (b)** (LS, p. 1058): the best response. For all `y`,
`r(x, y) = r(x, H(x)) − ½(1 + θ²)(y − H(x))²`, so `H(x) = θ(U* + θx)/(1 + θ²)` is the unique
maximiser, with `r(x, H(x)) = −½(U* + θx)²/(1 + θ²)`; for `U*, θ ≥ 0` and `θU* ≤ 10` it maps
`[0, 10]` into `[0, 10]`. -/
theorem exercise_24_3_b (U θ x y : ℝ) :
    ex243_r U θ x y = ex243_r U θ x (ex243_H U θ x) - 1 / 2 * (1 + θ ^ 2) * (y - ex243_H U θ x) ^ 2
      ∧ ex243_r U θ x (ex243_H U θ x) = -(1 / 2) * (U + θ * x) ^ 2 / (1 + θ ^ 2) ∧
      (0 ≤ U → 0 ≤ θ → θ * U ≤ 10 → 0 ≤ x → x ≤ 10 →
        0 ≤ ex243_H U θ x ∧ ex243_H U θ x ≤ 10) := by
  have hk : 0 < 1 + θ ^ 2 := by positivity
  refine ⟨?_, ?_, fun hU hθ hθU hx0 hx1 => ⟨?_, ?_⟩⟩
  · unfold ex243_r ex243_H; field_simp; ring
  · unfold ex243_r ex243_H; field_simp; ring
  · unfold ex243_H; positivity
  · unfold ex243_H
    rw [div_le_iff₀ hk]
    nlinarith [mul_nonneg (sq_nonneg θ) (sub_nonneg.2 hx1)]

theorem ex243_br {U θ x : ℝ} (y : ℝ) : ex243_r U θ x y ≤ ex243_r U θ x (ex243_H U θ x) := by
  rw [(exercise_24_3_b U θ x y).1]
  have : 0 ≤ 1 / 2 * (1 + θ ^ 2) * (y - ex243_H U θ x) ^ 2 := by positivity
  linarith

/-- **Exercise 24.3 (c)** (LS, p. 1058): the Nash equilibrium is `x = y = θU*`, uniquely, with
value `v^N = −½U*²(1 + θ²)`. -/
theorem exercise_24_3_c (U θ x y : ℝ) :
    (x = y ∧ ∀ η, ex243_r U θ x η ≤ ex243_r U θ x y) ↔ x = θ * U ∧ y = θ * U ∧
      ex243_r U θ x y = -(1 / 2) * U ^ 2 * (1 + θ ^ 2) := by
  have hk : 0 < 1 + θ ^ 2 := by positivity
  have hfix : ex243_H U θ (θ * U) = θ * U := by unfold ex243_H; field_simp
  constructor
  · rintro ⟨rfl, hmax⟩
    have h1 := hmax (ex243_H U θ x)
    rw [(exercise_24_3_b U θ x x).1] at h1
    have h2 : (x - ex243_H U θ x) ^ 2 = 0 := by
      have : 0 ≤ (x - ex243_H U θ x) ^ 2 := sq_nonneg _
      nlinarith
    have h3 : x = ex243_H U θ x := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2; linarith
    have hx : x = θ * U := by
      unfold ex243_H at h3
      field_simp at h3
      nlinarith
    refine ⟨hx, hx, ?_⟩
    rw [hx]; unfold ex243_r; ring
  · rintro ⟨rfl, rfl, -⟩
    refine ⟨rfl, fun η => ?_⟩
    have := ex243_br (U := U) (θ := θ) (x := θ * U) η
    rwa [hfix] at this

/-- **Exercise 24.3 (d)** (LS, p. 1058): the Ramsey problem `max_y r(y, y) = −½(U*² + y²)` is
solved by `y = 0` uniquely, with `v^R = −½U*²`. -/
theorem exercise_24_3_d (U θ y : ℝ) :
    ex243_r U θ y y ≤ ex243_r U θ 0 0 ∧ (ex243_r U θ y y = ex243_r U θ 0 0 → y = 0) ∧
      ex243_r U θ 0 0 = -(1 / 2) * U ^ 2 := by
  unfold ex243_r
  refine ⟨by nlinarith [sq_nonneg y], fun h => ?_, by ring⟩
  have : y ^ 2 = 0 := by nlinarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- **Exercise 24.3 (e)** (LS, p. 1058): the Ramsey outcome is better than the Nash outcome. -/
theorem exercise_24_3_e {U θ : ℝ} (hU : 0 < U) (hθ : 0 < θ) :
    ex243_r U θ (θ * U) (θ * U) < ex243_r U θ 0 0 := by
  unfold ex243_r
  nlinarith [mul_pos (mul_pos hθ hθ) (mul_pos hU hU)]

theorem ex243_abs_le {U θ : ℝ} (hU : 0 ≤ U) (hθ : 0 ≤ θ) (x y : ex243_K) :
    |ex243_rK U θ x y| ≤ 1 / 2 * ((U + 10 * θ) ^ 2 + 100) := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  unfold ex243_rK ex243_r
  simp only
  rw [abs_le]
  constructor
  · have h1 : 0 ≤ 10 * θ + θ * (y - x) := by nlinarith
    have h2 : 0 ≤ 2 * U + 10 * θ - θ * (y - x) := by nlinarith
    nlinarith [mul_nonneg h1 h2]
  · nlinarith [sq_nonneg (U - θ * (y - x)), sq_nonneg y]

/-- **Exercise 24.3 (h)** (LS, p. 1058): with `U*, θ ≥ 0` and `θU* ≤ 10`, the recursive strategy
`v₁ = v^N`, `zʰ ≡ zᵍ ≡ θU*`, `V ≡ v^N` is an SPE that repeats the one-period Nash outcome. -/
theorem exercise_24_3_h {U θ δ : ℝ} (hU : 0 ≤ U) (hθ : 0 ≤ θ) (hθU : θ * U ≤ 10) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    let xN : ex243_K := ⟨θ * U, by positivity, hθU⟩
    ls_IsSPE δ (ex243_rK U θ) ex243_C (cg_recStrat (fun _ => xN) (fun _ => xN)
        (fun _ _ _ => ex243_rK U θ xN xN) (ex243_rK U θ xN xN)) ∧
      cg_U δ (ex243_rK U θ) (cg_recStrat (fun _ => xN) (fun _ => xN)
        (fun _ _ _ => ex243_rK U θ xN xN) (ex243_rK U θ xN xN)) = ex243_rK U θ xN xN := by
  intro xN
  refine rs_nash_recursive hδ0 hδ1 (ex243_abs_le hU hθ) ⟨rfl, fun η => ?_⟩
  exact ((exercise_24_3_c U θ (θ * U) (θ * U)).2 ⟨rfl, rfl, by unfold ex243_r; ring⟩).2 η

/-- `r(x, y)` at `U* = 5`, `θ = 1`. -/
theorem ex243_r5 (x y : ex243_K) :
    ex243_rK 5 1 x y = -(1 / 2) * ((5 - ((y : ℝ) - x)) ^ 2 + (y : ℝ) ^ 2) := by
  unfold ex243_rK ex243_r; ring

/-- At `U* = 5`, `θ = 1`: every SPE value is at least `v̲ = −225/4 = min_x r(x, H(x))` (attained
at `x = 10`), and at most `v^R = −25/2`. -/
theorem ex243_V_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∀ v ∈ ls_V δ (ex243_rK 5 1) ex243_C, -225 / 4 ≤ v ∧ v ≤ -25 / 2 := by
  have hM := ex243_abs_le (U := 5) (θ := 1) (by norm_num) (by norm_num)
  intro v hv
  refine ⟨rs_V_lower hδ0 hδ1 hM (fun x y _ => ?_) v hv, ?_⟩
  · obtain ⟨x, hx0, hx1⟩ := x
    refine ⟨⟨(5 + x) / 2, by linarith, by linarith⟩, ?_⟩
    rw [ex243_r5]
    simp only
    nlinarith
  · have hR : cg_IsRamsey ex243_C (ex243_rK 5 1) ⟨0, le_rfl, by norm_num⟩
        ⟨0, le_rfl, by norm_num⟩ := by
      refine ⟨rfl, fun q hq => ?_⟩
      have hq' : (q.1 : ℝ) = q.2 := hq
      rw [ex243_r5, ex243_r5, hq']
      simp only
      nlinarith [sq_nonneg (q.2 : ℝ)]
    have := rs_V_subset_Icc (a := -1000) hδ0 hδ1 hM (fun q _ => by
      have := (abs_le.1 (hM q.1 q.2)).1; norm_num at this ⊢; linarith) hR hv
    have e : ex243_rK 5 1 ⟨0, le_rfl, by norm_num⟩ ⟨0, le_rfl, by norm_num⟩ = -25 / 2 := by
      rw [ex243_r5]; norm_num
    rw [e] at this
    exact this.2

/-- The repeated action `ỹ = √(1650/19) ≈ 9.32` of method 3 in Exercise 24.3 (j), with
`r(ỹ, ỹ) = −2125/38`. -/
noncomputable def ex243_yt : ex243_K :=
  ⟨Real.sqrt (1650 / 19), Real.sqrt_nonneg _, by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1650 / 19 by norm_num)
    nlinarith [Real.sqrt_nonneg (1650 / 19 : ℝ)]⟩

open Classical in
/-- The prescription of the worst SPE of Exercise 24.3 (j): the stick `x = y = 10` at the state
`v̲ = −225/4`, and `ỹ` at the state `v₁ = −2125/38`. -/
noncomputable def ex243_zj (s : ℝ) : ex243_K × ex243_K :=
  if s = -225 / 4 then (⟨10, by norm_num, le_rfl⟩, ⟨10, by norm_num, le_rfl⟩)
  else (ex243_yt, ex243_yt)

/-- **Exercise 24.3 (j)** (LS, p. 1058), at `δ = 0.95`, `U* = 5`, `θ = 1`: a recursive SPE that
attains the worst value `v̲ = −225/4` (method 3 of §24.14.3). From `v̲` play the stick
`x = y = 10` with continuation `v₁ = −2125/38`; at `v₁` repeat `ỹ = √(1650/19)` forever
(`r(ỹ, ỹ) = v₁`); after any deviation return to `v̲`. Its outcome path is `(10, 10)` and then
`(ỹ, ỹ)` forever. -/
theorem exercise_24_3_j :
    ls_IsSPE (19 / 20) (ex243_rK 5 1) ex243_C
        (rs_punish ex243_zj (fun _ => -2125 / 38) (-225 / 4) (-225 / 4)) ∧
      cg_U (19 / 20) (ex243_rK 5 1)
        (rs_punish ex243_zj (fun _ => -2125 / 38) (-225 / 4) (-225 / 4)) = -225 / 4 ∧
      ∀ k, cg_path (rs_punish ex243_zj (fun _ => -2125 / 38) (-225 / 4) (-225 / 4)) k =
        if k = 0 then (⟨10, by norm_num, le_rfl⟩, ⟨10, by norm_num, le_rfl⟩)
        else (ex243_yt, ex243_yt) := by
  have hM := ex243_abs_le (U := 5) (θ := 1) (by norm_num) (by norm_num)
  have hyt2 : (ex243_yt : ℝ) ^ 2 = 1650 / 19 := Real.sq_sqrt (by norm_num)
  have hyt0 : 0 ≤ (ex243_yt : ℝ) := ex243_yt.2.1
  have hyt93 : 93 / 10 ≤ (ex243_yt : ℝ) := by nlinarith
  have hne : (-2125 / 38 : ℝ) ≠ -225 / 4 := by norm_num
  have hz1 : ex243_zj (-225 / 4) = (⟨10, by norm_num, le_rfl⟩, ⟨10, by norm_num, le_rfl⟩) := by
    simp [ex243_zj]
  have hz2 : ex243_zj (-2125 / 38) = (ex243_yt, ex243_yt) := by simp [ex243_zj, hne]
  have hS : ∀ s ∈ ({-225 / 4, -2125 / 38} : Set ℝ), s = -225 / 4 ∨ s = -2125 / 38 :=
    fun s hs => hs
  obtain ⟨hspe, hval⟩ := rs_punish_spe (C := ex243_C) (z := ex243_zj) (n := fun _ => -2125 / 38)
    (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num) hM
    ((Set.finite_singleton _).insert _).isBounded (Or.inl rfl) (fun _ _ => Or.inr rfl)
    (fun s hs => by rcases hS s hs with rfl | rfl <;> simp only [hz1, hz2] <;> rfl)
    (fun s hs => by
      rcases hS s hs with rfl | rfl
      · rw [hz1, ex243_r5]; norm_num
      · rw [hz2, ex243_r5, hyt2]; norm_num)
    (fun s hs η => by
      rcases hS s hs with rfl | rfl
      · rw [hz1, ex243_r5]; nlinarith [sq_nonneg (2 * (η : ℝ) - 15)]
      · rw [hz2, ex243_r5]; nlinarith [sq_nonneg (2 * (η : ℝ) - 5 - ex243_yt)])
    (-225 / 4) (Or.inl rfl)
  refine ⟨hspe, hval, fun k => ?_⟩
  rw [ex_punish_path ex243_zj (fun _ => -2125 / 38) (-225 / 4) (-225 / 4)
    (fun k => if k = 0 then -225 / 4 else -2125 / 38) (by simp) (fun k => by simp) k]
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, hz1]
  · simp only [hk, ↓reduceIte, hz2]

/-- **Exercise 24.3 (i)** (LS, p. 1058), at `δ = 0.95`, `U* = 5`, `θ = 1`. The worst SPE value
is `v̲ = −225/4 = −56.25` (every SPE value is at least `min_x r(x, H(x))`, and the SPE of
`exercise_24_3_j` attains it). The repeated Ramsey value is `v^R = −25/2`, the Nash value
`v^N = −25`, and Abreu's stick-and-carrot strategy (stick `10`, carrot `0`) is an SPE with value
`−15`. -/
theorem exercise_24_3_i :
    IsLeast (ls_V (19 / 20) (ex243_rK 5 1) ex243_C) (-225 / 4) ∧
      ex243_rK 5 1 ⟨0, le_rfl, by norm_num⟩ ⟨0, le_rfl, by norm_num⟩ = -25 / 2 ∧
      ex243_rK 5 1 ⟨5, by norm_num, by norm_num⟩ ⟨5, by norm_num, by norm_num⟩ = -25 ∧
      (-15 : ℝ) ∈ ls_V (19 / 20) (ex243_rK 5 1) ex243_C := by
  have hM := ex243_abs_le (U := 5) (θ := 1) (by norm_num) (by norm_num)
  have hδ0 : (0 : ℝ) < 19 / 20 := by norm_num
  have hδ1 : (19 / 20 : ℝ) < 1 := by norm_num
  let x10 : ex243_K := ⟨10, by norm_num, le_rfl⟩
  let x0 : ex243_K := ⟨0, le_rfl, by norm_num⟩
  obtain ⟨hσ, hv, -⟩ := exercise_24_3_j
  refine ⟨⟨⟨_, hσ, hv⟩, fun v hv => (ex243_V_bounds hδ0.le hδ1 v hv).1⟩,
    by rw [ex243_r5]; norm_num, by rw [ex243_r5]; norm_num, ?_⟩
  have hst : ∀ η, (1 - 19 / 20) * ex243_rK 5 1 x10 η + 19 / 20 * ((1 - 19 / 20) *
      ex243_rK 5 1 x10 x10 + 19 / 20 * ex243_rK 5 1 x0 x0) ≤
      (1 - 19 / 20) * ex243_rK 5 1 x10 x10 + 19 / 20 * ex243_rK 5 1 x0 x0 := fun η => by
    rw [ex243_r5, ex243_r5, ex243_r5]
    simp only [x10, x0]
    nlinarith [sq_nonneg (2 * (η : ℝ) - 15)]
  have hca : ∀ η, (1 - 19 / 20) * ex243_rK 5 1 x0 η + 19 / 20 * ((1 - 19 / 20) *
      ex243_rK 5 1 x10 x10 + 19 / 20 * ex243_rK 5 1 x0 x0) ≤ ex243_rK 5 1 x0 x0 := fun η => by
    rw [ex243_r5, ex243_r5, ex243_r5]
    simp only [x10, x0]
    nlinarith [sq_nonneg (η : ℝ)]
  obtain ⟨h1, h2⟩ := eq_24_12_4 (C := ex243_C) hδ0.le hδ1 hM rfl rfl hst hca
  refine ⟨_, h1, ?_⟩
  rw [h2, ex243_r5, ex243_r5]; norm_num

/-- **Exercise 24.3 (k)** (LS, p. 1058). With `U*, θ > 0` and `θU* ≤ 10`, reversion to Nash
supports the Ramsey outcome `y = 0` (the incentive constraint (24.7.2) holds) iff
`δ ≥ δ_c = 1/(2 + θ²)`; then the trigger strategy is an SPE. At `θ = 1`, `δ_c = 1/3`. -/
theorem exercise_24_3_k {U θ δ : ℝ} (hU : 0 < U) (hθ : 0 < θ) (hθU : θ * U ≤ 10) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    let x0 : ex243_K := ⟨0, le_rfl, by norm_num⟩
    let xN : ex243_K := ⟨θ * U, by positivity, hθU⟩
    ((∀ η, (1 - δ) * ex243_rK U θ x0 η + δ * ex243_rK U θ xN xN ≤ ex243_rK U θ x0 x0) ↔
        1 / (2 + θ ^ 2) ≤ δ) ∧
      (1 / (2 + θ ^ 2) ≤ δ → ls_IsSPE δ (ex243_rK U θ) ex243_C (rep_trigger x0 x0 xN xN)) ∧
      (θ = 1 → 1 / (2 + θ ^ 2) = 1 / 3) := by
  intro x0 xN
  have hk : 1 < 1 + θ ^ 2 := by nlinarith
  set k := 1 + θ ^ 2 with hkdef
  set A := U ^ 2 / 2 with hA
  have hApos : 0 < A := by positivity
  have hH0 : ex243_H U θ 0 = θ * U / k := by unfold ex243_H; rw [hkdef]; ring
  have hH0mem : 0 ≤ θ * U / k ∧ θ * U / k ≤ 10 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hr0H : ex243_r U θ 0 (θ * U / k) = -(A / k) := by
    have := (exercise_24_3_b U θ 0 0).2.1
    rw [hH0] at this; rw [this, hA, hkdef]; ring
  have hrN : ex243_rK U θ xN xN = -(A * k) := by
    unfold ex243_rK ex243_r; simp only [xN]; rw [hA, hkdef]; ring
  have hr00 : ex243_rK U θ x0 x0 = -A := by
    unfold ex243_rK ex243_r; simp only [x0]; rw [hA]; ring
  have hbr : ∀ η : ex243_K, ex243_rK U θ x0 η ≤ -(A / k) := fun η => by
    have := ex243_br (U := U) (θ := θ) (x := 0) η
    rw [hH0, hr0H] at this; exact this
  have key : (1 - δ) * (-(A / k)) + δ * (-(A * k)) ≤ -A ↔ 1 / (2 + θ ^ 2) ≤ δ := by
    have e : (1 - δ) * (-(A / k)) + δ * (-(A * k)) + A = A * (k - 1) * (1 - δ * (1 + k)) / k := by
      field_simp; ring
    have hpos : 0 < A * (k - 1) / k := by
      apply div_pos (mul_pos hApos (by linarith)) (by linarith)
    have e2 : (2 + θ ^ 2) = 1 + k := by rw [hkdef]; ring
    rw [e2, div_le_iff₀ (by linarith)]
    constructor
    · intro h
      have : A * (k - 1) * (1 - δ * (1 + k)) / k ≤ 0 := by linarith
      rw [mul_div_right_comm] at this
      have := (mul_nonpos_iff.1 this)
      rcases this with ⟨h1, h2⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    · intro h
      have : A * (k - 1) * (1 - δ * (1 + k)) / k ≤ 0 := by
        rw [mul_div_right_comm]
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
      linarith
  have hiff : (∀ η, (1 - δ) * ex243_rK U θ x0 η + δ * ex243_rK U θ xN xN ≤
      ex243_rK U θ x0 x0) ↔ 1 / (2 + θ ^ 2) ≤ δ := by
    rw [← key, hrN, hr00]
    constructor
    · intro h
      have := h ⟨θ * U / k, hH0mem.1, hH0mem.2⟩
      have e : ex243_rK U θ x0 ⟨θ * U / k, hH0mem.1, hH0mem.2⟩ = -(A / k) := by
        unfold ex243_rK; exact hr0H
      rw [e] at this; exact this
    · intro h η
      have := mul_le_mul_of_nonneg_left (hbr η) (by linarith : (0 : ℝ) ≤ 1 - δ)
      linarith
  refine ⟨hiff, fun hδ => ?_, fun h1 => by rw [h1]; norm_num⟩
  have hNash : cg_IsNash ex243_C (ex243_rK U θ) xN xN :=
    ⟨rfl, fun η =>
      ((exercise_24_3_c U θ (θ * U) (θ * U)).2 ⟨rfl, rfl, by unfold ex243_r; ring⟩).2 η⟩
  exact (eq_24_7_2 (C := ex243_C) hδ0 hδ1 (ex243_abs_le hU.le hθ.le) rfl hNash).2.1 (hiff.2 hδ)

/-- **Exercise 24.3 (l)** (LS, p. 1058), at `U* = 5`, `θ = 1`. Repetition of the Ramsey outcome
is an SPE outcome (with the worst punishment available) iff `δ ≥ δ̃_c = 1/8`; for such `δ` it is
supported by reverting to Abreu's stick-and-carrot SPE. At `δ̃_c = 1/8` the worst SPE value is
`−225/4`, attained by that stick-and-carrot strategy. -/
theorem exercise_24_3_l {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ((∃ σ, ls_IsSPE δ (ex243_rK 5 1) ex243_C σ ∧
        cg_path σ = fun _ => (⟨0, le_rfl, by norm_num⟩, ⟨0, le_rfl, by norm_num⟩)) ↔
      1 / 8 ≤ δ) ∧ IsLeast (ls_V (1 / 8) (ex243_rK 5 1) ex243_C) (-225 / 4) := by
  have hM := ex243_abs_le (U := 5) (θ := 1) (by norm_num) (by norm_num)
  let x10 : ex243_K := ⟨10, by norm_num, le_rfl⟩
  let x0 : ex243_K := ⟨0, le_rfl, by norm_num⟩
  have hsc : ∀ d : ℝ, 0 ≤ d → d < 1 → 1 / 8 ≤ d →
      ls_IsSPE d (ex243_rK 5 1) ex243_C (cg_recStrat (cg_scZh (ex243_rK 5 1 x0 x0) x0 x10)
        (cg_scZg (ex243_rK 5 1 x0 x0) x0 x10)
        (cg_scV (ex243_rK 5 1 x0 x0) ((1 - d) * ex243_rK 5 1 x10 x10 + d * ex243_rK 5 1 x0 x0)
          x0 x10 x0 x10)
        ((1 - d) * ex243_rK 5 1 x10 x10 + d * ex243_rK 5 1 x0 x0)) ∧
      cg_U d (ex243_rK 5 1) (cg_recStrat (cg_scZh (ex243_rK 5 1 x0 x0) x0 x10)
        (cg_scZg (ex243_rK 5 1 x0 x0) x0 x10)
        (cg_scV (ex243_rK 5 1 x0 x0) ((1 - d) * ex243_rK 5 1 x10 x10 + d * ex243_rK 5 1 x0 x0)
          x0 x10 x0 x10)
        ((1 - d) * ex243_rK 5 1 x10 x10 + d * ex243_rK 5 1 x0 x0)) =
        (1 - d) * ex243_rK 5 1 x10 x10 + d * ex243_rK 5 1 x0 x0 := by
    intro d hd0 hd1 hd
    refine eq_24_12_4 hd0 hd1 hM rfl rfl (fun η => ?_) (fun η => ?_)
    · rw [ex243_r5, ex243_r5, ex243_r5]
      simp only [x10, x0]
      nlinarith [sq_nonneg (2 * (η : ℝ) - 15), mul_nonneg (sub_nonneg.2 hd) (by linarith :
        (0 : ℝ) ≤ 1 - d)]
    · rw [ex243_r5, ex243_r5, ex243_r5]
      simp only [x10, x0]
      nlinarith [sq_nonneg (2 * (η : ℝ) - 5), mul_nonneg (sub_nonneg.2 hd) (by linarith :
        (0 : ℝ) ≤ 1 - d)]
  refine ⟨⟨fun ⟨σ, hσ, hp⟩ => ?_, fun hδ => ?_⟩, ?_⟩
  · have hU : cg_U δ (ex243_rK 5 1) σ = -25 / 2 := by
      unfold cg_U
      rw [hp, cg_pathValue_const hδ0 hδ1, ex243_r5]
      norm_num
    have h0 : σ [] = (x0, x0) := by
      have := congrFun hp 0
      simpa [cg_path] using this
    obtain ⟨hcont, -, hdev⟩ := (lemma_24_6 hδ0 hδ1 hM σ).1 hσ
    have h1 := hdev ⟨5 / 2, by norm_num, by norm_num⟩
    rw [← eq_24_5_3 hδ0 hδ1 hM, hU, h0] at h1
    have h2 := (ex243_V_bounds hδ0 hδ1 _ ⟨_, hcont x0 ⟨5 / 2, by norm_num, by norm_num⟩, rfl⟩).1
    rw [ex243_r5] at h1
    simp only [x0] at h1
    norm_num at h1
    nlinarith
  · obtain ⟨h1, h2⟩ := hsc δ hδ0 hδ1 hδ
    have hτ := (definition_24_6 hδ0 hδ1 hM _).1 h1
    have hd : ∀ (t : ℕ) (η : ex243_K), η ≠ ((fun _ => (x0, x0)) t : ex243_K × ex243_K).2 →
        (1 - δ) * ex243_rK 5 1 ((fun _ => (x0, x0)) t : ex243_K × ex243_K).1 η +
          δ * cg_U δ (ex243_rK 5 1) (cg_recStrat (cg_scZh (ex243_rK 5 1 x0 x0) x0 x10)
            (cg_scZg (ex243_rK 5 1 x0 x0) x0 x10)
            (cg_scV (ex243_rK 5 1 x0 x0)
              ((1 - δ) * ex243_rK 5 1 x10 x10 + δ * ex243_rK 5 1 x0 x0) x0 x10 x0 x10)
            ((1 - δ) * ex243_rK 5 1 x10 x10 + δ * ex243_rK 5 1 x0 x0)) ≤
          cg_Ut δ (ex243_rK 5 1) (fun _ => (x0, x0)) t := by
      intro t η _
      rw [h2, cg_Ut, cg_pathValue_const hδ0 hδ1, ex243_r5, ex243_r5, ex243_r5]
      simp only [x10, x0]
      nlinarith [sq_nonneg (2 * (η : ℝ) - 5), mul_nonneg (sub_nonneg.2 hδ) (by linarith :
        (0 : ℝ) ≤ 1 - δ)]
    obtain ⟨hspe, hpath⟩ := cg_follow_spe hδ0 hδ1 hM hτ (fun _ => rfl) hd
    exact ⟨_, (definition_24_6 hδ0 hδ1 hM _).2 hspe, hpath⟩
  · obtain ⟨h1, h2⟩ := hsc (1 / 8) (by norm_num) (by norm_num) le_rfl
    refine ⟨⟨_, h1, ?_⟩, fun v hv => (ex243_V_bounds (by norm_num) (by norm_num) v hv).1⟩
    rw [h2, ex243_r5, ex243_r5]
    norm_num

/-- **Exercise 24.3 (m)** (LS, p. 1058), at `δ = 0.08 < δ̃_c`, `U* = 5`, `θ = 1`: every SPE
value lies strictly between `−225/4` and the Ramsey value `−25/2`; neither bound is attained.
(The exact best and worst values solve the four equations (24.13.5)–(24.13.8); they are not
computed here.) -/
theorem exercise_24_3_m :
    ∀ v ∈ ls_V (2 / 25) (ex243_rK 5 1) ex243_C, -225 / 4 < v ∧ v < -25 / 2 := by
  have hM := ex243_abs_le (U := 5) (θ := 1) (by norm_num) (by norm_num)
  have hδ0 : (0 : ℝ) ≤ 2 / 25 := by norm_num
  have hδ1 : (2 / 25 : ℝ) < 1 := by norm_num
  have hB := ex243_V_bounds hδ0 hδ1
  rintro _ ⟨σ, hσ, rfl⟩
  have hv := hB _ ⟨σ, hσ, rfl⟩
  obtain ⟨hcont, hC, hdev⟩ := (lemma_24_6 hδ0 hδ1 hM σ).1 hσ
  have hrec := eq_24_5_3 hδ0 hδ1 hM σ
  have hW := hB _ ⟨_, hcont (σ []).1 (σ []).2, rfl⟩
  have hCq : ((σ []).1 : ℝ) = (σ []).2 := hC
  have hrq : ex243_rK 5 1 (σ []).1 (σ []).2 = -(1 / 2) * (25 + ((σ []).1 : ℝ) ^ 2) := by
    rw [ex243_r5, ← hCq]; ring
  have hx0 : 0 ≤ ((σ []).1 : ℝ) := (σ []).1.2.1
  have hx1 : ((σ []).1 : ℝ) ≤ 10 := (σ []).1.2.2
  have hdevt : ∀ t (ht0 : 0 ≤ t) (ht1 : t ≤ 10),
      (1 - 2 / 25) * (-(1 / 2) * ((5 - (t - ((σ []).1 : ℝ))) ^ 2 + t ^ 2)) + 2 / 25 * (-225 / 4)
        ≤ cg_U (2 / 25) (ex243_rK 5 1) σ := by
    intro t ht0 ht1
    have h1 := hdev ⟨t, ht0, ht1⟩
    have h2 := (hB _ ⟨_, hcont (σ []).1 ⟨t, ht0, ht1⟩, rfl⟩).1
    rw [← hrec, ex243_r5] at h1
    simp only at h1
    nlinarith
  rw [hrq] at hrec
  set x : ℝ := ((σ []).1 : ℝ) with hx
  set W := cg_U (2 / 25) (ex243_rK 5 1) (cg_cont σ [σ []]) with hWdef
  constructor
  · by_contra h
    push Not at h
    have h1 := hdevt ((5 + x) / 2) (by linarith) (by linarith)
    have hx10 : 10 ≤ x := by nlinarith
    nlinarith
  · by_contra h
    push Not at h
    have hxx : x = 0 := by nlinarith
    have h1 := hdevt (5 / 2) (by norm_num) (by norm_num)
    rw [hxx] at h1
    nlinarith

end LS.CredibleGovernmentI
