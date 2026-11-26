/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.EventTree
import LSOptimalTaxation.Household

/-!
# A stochastic economy (LS §16.8, pp. 678–681, and (16.10.1), p. 683)

Ljungqvist and Sargent (LS), §16.8. Histories are Chapter 8's event tree (Miao's `POProb`): a
history `sᵗ` is the list of shocks after `s₀`, newest first, its successors are `s :: h`, and
`P.pr h` is `π_t(sᵗ)`.

* `stNodeSum G h t` is the sum of `G` over the date-`t` descendants of `h`; its recursion and
  linearity (`st_nodeSum_succ`, `st_nodeSum_add`, ...).
* The household's first-order conditions (16.8.5a–c) from the Lagrangian of (16.8.1) subject to
  (16.8.4) (`eq_16_8_5`), the no-arbitrage condition (16.8.6) (`eq_16_8_6`), the Arrow–Debreu
  prices (16.8.8) (`eq_16_8_8`) and (16.8.9) (`eq_16_8_9`).
* The consolidation of the budget at `sᵗ` with the price-weighted budgets at its successors: the
  coefficient of `k_{t+1}(sᵗ)` is `∑ p_t(s_{t+1}|sᵗ)[(1 − τ_{t+1}^k)r_{t+1} + 1 − δ] − 1`, and a
  bounded budget set forces it to vanish (`st_consolidate`, `eq_16_8_6_of_bounded`).
* **The present-value budget (16.8.7)** by repeated substitution (`st_pv_finite`,
  `eq_16_8_7`), under transversality conditions summed over the date-`T` nodes. The printed
  conditions (16.8.10) are path by path; they do not control the date-`T` remainder: a node
  family vanishes along every infinite history while its date sums all equal one
  (`st_pathwise_tvc_insufficient`).
* The implementability condition (16.10.1) (`eq_16_10_1`).
-/

namespace LS.OptimalTaxation

open Filter Topology Miao.CompleteMarkets

variable {S : Type*} [Fintype S]

/-- The sum of `G` over the date-`t` descendants of the node `h` (`t` periods later):
`stNodeSum G h 0 = G h` and `stNodeSum G h (t+1) = ∑ s, stNodeSum G (s :: h) t`. At the root,
`stNodeSum G [] t = ∑_{sᵗ} G(sᵗ)`. -/
noncomputable def stNodeSum (G : List S → ℝ) : List S → ℕ → ℝ
  | h, 0 => G h
  | h, t + 1 => ∑ s, stNodeSum G (s :: h) t

/-- Summing the successor values `∑_s G(s :: h)` over the date-`t` nodes is summing `G` over
the date-`(t+1)` nodes. -/
theorem st_nodeSum_succ (G : List S → ℝ) (t : ℕ) (h : List S) :
    stNodeSum (fun h' => ∑ s, G (s :: h')) h t = stNodeSum G h (t + 1) := by
  induction t generalizing h with
  | zero => simp [stNodeSum]
  | succ t ih =>
    change ∑ s, stNodeSum (fun h' => ∑ s, G (s :: h')) (s :: h) t =
      ∑ s, stNodeSum G (s :: h) (t + 1)
    exact Finset.sum_congr rfl fun s _ => ih (s :: h)

/-- Node sums are additive. -/
theorem st_nodeSum_add (G K : List S → ℝ) (t : ℕ) (h : List S) :
    stNodeSum (fun h' => G h' + K h') h t = stNodeSum G h t + stNodeSum K h t := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [stNodeSum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => ih (s :: h)

/-- Node sums commute with multiplication by a constant. -/
theorem st_nodeSum_const_mul (a : ℝ) (G : List S → ℝ) (t : ℕ) (h : List S) :
    stNodeSum (fun h' => a * G h') h t = a * stNodeSum G h t := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [stNodeSum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => ih (s :: h)

/-- Node sums are subtractive. -/
theorem st_nodeSum_sub (G K : List S → ℝ) (t : ℕ) (h : List S) :
    stNodeSum (fun h' => G h' - K h') h t = stNodeSum G h t - stNodeSum K h t := by
  have e : (fun h' => G h' - K h') = fun h' => G h' + (-1) * K h' := by funext h'; ring
  rw [e, st_nodeSum_add, st_nodeSum_const_mul]
  ring

/-- Node sums only see the node's date-`t` descendants `l ++ h`, `|l| = t`. -/
theorem st_nodeSum_eq_zero {G : List S → ℝ} {t : ℕ} {h : List S}
    (hG : ∀ l : List S, l.length = t → G (l ++ h) = 0) : stNodeSum G h t = 0 := by
  induction t generalizing h with
  | zero => simpa [stNodeSum] using hG [] rfl
  | succ t ih =>
    simp only [stNodeSum]
    refine Finset.sum_eq_zero fun s _ => ih fun l hl => ?_
    have := hG (l ++ [s]) (by simp [hl])
    simpa using this

/-- Node sums are congruent in the summand. -/
theorem st_nodeSum_congr {G K : List S → ℝ} (hGK : ∀ h, G h = K h) (t : ℕ) (h : List S) :
    stNodeSum G h t = stNodeSum K h t := by
  rw [show G = K from funext hGK]

/-- **(16.8.5a–c)** (LS, p. 679): with multiplier `βᵗπ_t(sᵗ)λ(sᵗ)` on the budget (16.8.4), the
household's first-order conditions `u_c = λ`, `u_ℓ = λ(1 − τⁿ)w` (at `sᵗ`), for
`b_{t+1}(s_{t+1}|sᵗ)`: `λ(sᵗ)p_t(s_{t+1}|sᵗ) = β[π_{t+1}(sᵗ⁺¹)/π_t(sᵗ)]λ(sᵗ⁺¹)`, and for
`k_{t+1}(sᵗ)`: `λ(sᵗ) = β∑[π_{t+1}/π_t]λ(sᵗ⁺¹)[(1 − τ^k)r + 1 − δ](sᵗ⁺¹)`, give
`u_ℓ/u_c = (1 − τⁿ)w`, `p_t(s_{t+1}|sᵗ) = β[π_{t+1}/π_t]u_c(sᵗ⁺¹)/u_c(sᵗ)` and
`u_c(sᵗ) = βE_t{u_c(sᵗ⁺¹)[(1 − τ_{t+1}^k)r_{t+1} + 1 − δ]}`. -/
theorem eq_16_8_5 {β uc ul lam τn w : ℝ} {pc ucs lams Rk p : S → ℝ} (huc : uc ≠ 0)
    (hc : uc = lam) (hcs : ∀ s, ucs s = lams s) (hn : ul = lam * (1 - τn) * w)
    (hb : ∀ s, lam * p s = β * pc s * lams s) (hk : lam = β * ∑ s, pc s * lams s * Rk s) :
    ul / uc = (1 - τn) * w ∧ (∀ s, p s = β * pc s * ucs s / uc) ∧
      uc = β * ∑ s, pc s * ucs s * Rk s := by
  subst hc
  refine ⟨?_, fun s => ?_, ?_⟩
  · rw [hn]; field_simp
  · rw [hcs s, ← hb s]; field_simp
  · rw [hk]; simp_rw [hcs]

/-- **(16.8.6)** (LS, p. 679): (16.8.5b) and (16.8.5c) imply
`1 = ∑_{s_{t+1}} p_t(s_{t+1}|sᵗ)[(1 − τ_{t+1}^k)r_{t+1} + 1 − δ]`. -/
theorem eq_16_8_6 {β uc : ℝ} {pc ucs Rk p : S → ℝ} (huc : uc ≠ 0)
    (hp : ∀ s, p s = β * pc s * ucs s / uc) (he : uc = β * ∑ s, pc s * ucs s * Rk s) :
    1 = ∑ s, p s * Rk s := by
  simp_rw [hp]
  have : ∑ s, β * pc s * ucs s / uc * Rk s = (β * ∑ s, pc s * ucs s * Rk s) / uc := by
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this, ← he, div_self huc]

/-- The Arrow–Debreu price of a node, `q_t⁰(sᵗ)`, from the one-period prices:
`q⁰ = 1` at the root and `q_{t+1}⁰(sᵗ⁺¹) = p_t(s_{t+1}|sᵗ)q_t⁰(sᵗ)` (16.8.8); `p (s :: h)` is
`p_t(s|h)`. -/
noncomputable def stQ (p : List S → ℝ) : List S → ℝ
  | [] => 1
  | s :: h => p (s :: h) * stQ p h

/-- **(16.8.8)** (LS, p. 680): with the prices (16.8.5b), `π_0 = 1` at the root and positive
probabilities, `q_t⁰(sᵗ) = βᵗπ_t(sᵗ)u_c(sᵗ)/u_c(s⁰)`. -/
theorem eq_16_8_8 {β : ℝ} {P : POProb S} {p uc : List S → ℝ} (hP : ∀ h, 0 < P.pr h)
    (huc : ∀ h, uc h ≠ 0)
    (hp : ∀ s h, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h) (h : List S) :
    stQ p h = β ^ h.length * P.pr h * uc h / uc [] := by
  induction h with
  | nil => simp [stQ, P.root, huc []]
  | cons s h ih =>
    simp only [stQ, ih, hp, List.length_cons]
    have := (hP h).ne'
    field_simp [huc h, huc []]
    ring

/-- **(16.8.9)** (LS, p. 680): the no-arbitrage condition (16.8.6) in Arrow–Debreu prices,
`q_t⁰(sᵗ) = ∑_{s_{t+1}} q_{t+1}⁰(sᵗ⁺¹)[(1 − τ_{t+1}^k)r_{t+1} + 1 − δ]`. -/
theorem eq_16_8_9 {p Rk : List S → ℝ} (h : List S) (hna : 1 = ∑ s, p (s :: h) * Rk (s :: h)) :
    stQ p h = ∑ s, stQ p (s :: h) * Rk (s :: h) := by
  simp only [stQ]
  calc stQ p h = stQ p h * ∑ s, p (s :: h) * Rk (s :: h) := by rw [← hna, mul_one]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring

/-- The capital available at node `h`: `k₀` at the root, `k_{t+1}(sᵗ)` at a successor of `sᵗ`
(`kk h` is the capital `k_{t+1}(sᵗ)` carried out of `h`). -/
def stKin (k0 : ℝ) (kk : List S → ℝ) : List S → ℝ
  | [] => k0
  | _ :: h => kk h

/-- The household's wealth at node `h`, `[(1 − τ^k)r + 1 − δ]k + b`. -/
def stWealth (δ k0 : ℝ) (kk τk r b : List S → ℝ) (h : List S) : ℝ :=
  ((1 - τk h) * r h + 1 - δ) * stKin k0 kk h + b h

/-- LS, p. 680: consolidating the budget (16.8.4) at `sᵗ` with the budgets at its successors,
weighted by `p_t(s_{t+1}|sᵗ)`: the use of funds equals the resources
`y(sᵗ) + a(sᵗ) + ∑ p y(sᵗ⁺¹) + (∑ p[(1 − τ^k)r + 1 − δ](sᵗ⁺¹) − 1)k_{t+1}(sᵗ)`. -/
theorem st_consolidate {δ k0 : ℝ} {c kk b p y τk r : List S → ℝ} (h : List S)
    (hbud : ∀ h', c h' + kk h' + ∑ s, p (s :: h') * b (s :: h') =
      y h' + stWealth δ k0 kk τk r b h') :
    c h + ∑ s, p (s :: h) * (c (s :: h) + kk (s :: h) +
        ∑ s', p (s' :: s :: h) * b (s' :: s :: h)) =
      y h + stWealth δ k0 kk τk r b h + ∑ s, p (s :: h) * y (s :: h) +
        (∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) - 1) * kk h := by
  have h0 := hbud h
  have h1 : ∀ s, p (s :: h) * (c (s :: h) + kk (s :: h) +
      ∑ s', p (s' :: s :: h) * b (s' :: s :: h)) =
      p (s :: h) * y (s :: h) + p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) * kk h +
        p (s :: h) * b (s :: h) := by
    intro s
    rw [hbud (s :: h)]
    simp only [stWealth, stKin]
    ring
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e : ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) * kk h =
      (∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ)) * kk h := by
    rw [Finset.sum_mul]
  rw [e]
  linarith

/-- **(16.8.6)** (LS, p. 680): a bounded budget set forces no-arbitrage: if the consolidated
resources `Y + (X − 1)k_{t+1}` are bounded in `k_{t+1}`, then `X = ∑ p[(1 − τ^k)r + 1 − δ] = 1`. -/
theorem eq_16_8_6_of_bounded {Y X : ℝ} (hb : ∃ B, ∀ x : ℝ, Y + (X - 1) * x ≤ B) : X = 1 := by
  by_contra hne
  obtain ⟨B, hB⟩ := hb
  obtain ⟨x, hx⟩ := hh_unbounded_of_arbitrage (Y := Y) (sub_ne_zero.2 hne) B
  linarith [hB x]

/-- LS, p. 680, repeated substitution behind (16.8.7): under the budgets (16.8.4) with
non-asset income `y` and no-arbitrage (16.8.6), for every horizon `T`,
`∑_{t<T} ∑_{sᵗ} q⁰[c − y] = a(s⁰) − ∑_{s^T} q⁰ a`. -/
theorem st_pv_finite {δ k0 : ℝ} {c kk b p y τk r : List S → ℝ}
    (hbud : ∀ h, c h + kk h + ∑ s, p (s :: h) * b (s :: h) = y h + stWealth δ k0 kk τk r b h)
    (hna : ∀ h, ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) = 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, stNodeSum (fun h => stQ p h * (c h - y h)) [] t =
      stWealth δ k0 kk τk r b [] -
        stNodeSum (fun h => stQ p h * stWealth δ k0 kk τk r b h) [] T := by
  have key : ∀ h, stQ p h * (c h - y h) = stQ p h * stWealth δ k0 kk τk r b h -
      ∑ s, stQ p (s :: h) * stWealth δ k0 kk τk r b (s :: h) := by
    intro h
    have e : ∑ s, stQ p (s :: h) * stWealth δ k0 kk τk r b (s :: h) =
        stQ p h * (kk h + ∑ s, p (s :: h) * b (s :: h)) := by
      simp only [stQ, stWealth, stKin]
      have e3 : ∑ s, p (s :: h) * stQ p h * (((1 - τk (s :: h)) * r (s :: h) + 1 - δ) * kk h +
          b (s :: h)) = stQ p h * kk h * ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) +
            1 - δ) + ∑ s, stQ p h * (p (s :: h) * b (s :: h)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [e3, hna h, mul_one, mul_add, Finset.mul_sum]
    rw [e]
    have := hbud h
    linear_combination (stQ p h) * this
  induction T with
  | zero => simp [stNodeSum, stQ]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    rw [st_nodeSum_congr key, st_nodeSum_sub, st_nodeSum_succ
      (fun h => stQ p h * stWealth δ k0 kk τk r b h)]
    ring

/-- **(16.8.7)** (LS, p. 680): the household's present-value budget
`∑_t ∑_{sᵗ} q_t⁰(sᵗ)[c_t(sᵗ) − y_t(sᵗ)] = [(1 − τ_0^k)r_0 + 1 − δ]k_0 + b_0` (the limit of the
partial sums over dates), under (16.8.4), (16.8.6) and the transversality conditions summed
over the date-`T` nodes: `∑_{s^T} q_T⁰k_{T+1} → 0` and
`∑_{s^T} ∑_{s_{T+1}} q_{T+1}⁰ b_{T+1} → 0`. -/
theorem eq_16_8_7 {δ k0 : ℝ} {c kk b p y τk r : List S → ℝ}
    (hbud : ∀ h, c h + kk h + ∑ s, p (s :: h) * b (s :: h) = y h + stWealth δ k0 kk τk r b h)
    (hna : ∀ h, ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) = 1)
    (htk : Tendsto (fun T => stNodeSum (fun h => stQ p h * kk h) [] T) atTop (𝓝 0))
    (htb : Tendsto (fun T => stNodeSum (fun h => ∑ s, stQ p (s :: h) * b (s :: h)) [] T) atTop
      (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, stNodeSum (fun h => stQ p h * (c h - y h)) [] t)
      atTop (𝓝 (((1 - τk []) * r [] + 1 - δ) * k0 + b [])) := by
  have hrem : ∀ T, stNodeSum (fun h => stQ p h * stWealth δ k0 kk τk r b h) [] (T + 1) =
      stNodeSum (fun h => stQ p h * kk h) [] T +
        stNodeSum (fun h => ∑ s, stQ p (s :: h) * b (s :: h)) [] T := by
    intro T
    rw [← st_nodeSum_succ, ← st_nodeSum_add]
    refine st_nodeSum_congr (fun h => ?_) T []
    simp only [stQ, stWealth, stKin]
    have e3 : ∑ s, p (s :: h) * stQ p h * (((1 - τk (s :: h)) * r (s :: h) + 1 - δ) * kk h +
        b (s :: h)) = stQ p h * kk h * ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) +
          1 - δ) + ∑ s, p (s :: h) * stQ p h * b (s :: h) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e3, hna h, mul_one]
  have hR : Tendsto (fun T => stNodeSum (fun h => stQ p h * stWealth δ k0 kk τk r b h) [] T)
      atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simp_rw [hrem]
    simpa using htk.add htb
  simp_rw [st_pv_finite hbud hna]
  have := (tendsto_const_nhds (x := stWealth δ k0 kk τk r b [])).sub hR
  simpa [stWealth, stKin] using this

/-- The date-`t` history `[ω_{t−1}, …, ω_0]` (newest first) along an infinite history `ω`. -/
def stPath {T : Type*} (ω : ℕ → T) : ℕ → List T
  | 0 => []
  | t + 1 => ω t :: stPath ω t

/-- Every earlier event of an infinite history belongs to its date-`t` history. -/
theorem st_mem_path {T : Type*} (ω : ℕ → T) {i t : ℕ} (hi : i < t) : ω i ∈ stPath ω t := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [stPath, List.mem_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact Or.inr (ih h)
    · exact Or.inl (by rw [h])

/-- The indicator of the histories `[true, false, …, false]` (a first `true` at the newest
date). -/
def stFirstTrue : List Bool → ℝ
  | true :: rest => if rest.all (fun x => !x) then 1 else 0
  | _ => 0

/-- `stFirstTrue` vanishes at every history that has a `true` strictly before its newest event,
and at every history whose newest event is `false`. -/
theorem st_firstTrue_eq_zero {x : Bool} {rest : List Bool} (h : x = false ∨ true ∈ rest) :
    stFirstTrue (x :: rest) = 0 := by
  rcases h with h | h
  · subst h; rfl
  · cases x
    · rfl
    · have : rest.all (fun x => !x) = false := by
        rw [List.all_eq_false]
        exact ⟨true, h, by simp⟩
      simp [stFirstTrue, this]

/-- LS, (16.8.10), p. 680, as printed (path by path) is weaker than what the derivation of
(16.8.7) uses: on the binary tree, the nonnegative family `stFirstTrue` tends to zero along every
infinite history, yet its sum over the date-`t` nodes is one at every date `t ≥ 1`. So a
remainder `q_T⁰(sᵀ)a(sᵀ)` can satisfy the pathwise conditions while its date sums, which the
repeated substitution must send to zero, do not vanish. -/
theorem st_pathwise_tvc_insufficient :
    (∀ ω : ℕ → Bool, Tendsto (fun t => stFirstTrue (stPath ω t)) atTop (𝓝 0)) ∧
      ∀ t, stNodeSum stFirstTrue [] (t + 1) = 1 := by
  constructor
  · intro ω
    by_cases hex : ∃ i, ω i = true
    · obtain ⟨i, hi⟩ := hex
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (i + 2)] with t ht
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      simp only [stPath]
      refine (st_firstTrue_eq_zero (Or.inr ?_)).symm
      rw [← hi]
      exact st_mem_path ω (by omega)
    · simp only [not_exists, Bool.not_eq_true] at hex
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
      cases t with
      | zero => rfl
      | succ t =>
        simp only [stPath]
        exact (st_firstTrue_eq_zero (Or.inl (hex t))).symm
  · have hz : ∀ t (h : List Bool), true ∈ h → stNodeSum stFirstTrue h (t + 1) = 0 := by
      intro t h hh
      refine st_nodeSum_eq_zero fun l hl => ?_
      obtain ⟨x, l', rfl⟩ : ∃ x l', l = x :: l' := by
        cases l with
        | nil => simp at hl
        | cons x l' => exact ⟨x, l', rfl⟩
      exact st_firstTrue_eq_zero (Or.inr (List.mem_append_right _ hh))
    have hone : ∀ t m, stNodeSum stFirstTrue (List.replicate m false) (t + 1) = 1 := by
      intro t
      induction t with
      | zero =>
        intro m
        simp [stNodeSum, stFirstTrue]
      | succ t ih =>
        intro m
        change ∑ s, stNodeSum stFirstTrue (s :: List.replicate m false) (t + 1) = 1
        rw [Fintype.sum_bool, hz t _ List.mem_cons_self, ← List.replicate_succ, ih (m + 1),
          zero_add]
    intro t
    simpa using hone t 0

/-- **(16.10.1)** (LS, p. 683): substituting the prices (16.8.8) and the after-tax wage (16.8.5a)
into the present-value budget (16.8.7) gives the implementability condition
`∑_t ∑_{sᵗ} βᵗπ_t(sᵗ)[u_c(sᵗ)c_t(sᵗ) − u_ℓ(sᵗ)n_t(sᵗ)] = A`, with
`A = u_c(s⁰){[(1 − τ_0^k)r_0 + 1 − δ]k_0 + b_0}` (as the limit of partial sums over dates). -/
theorem eq_16_10_1 {β δ k0 : ℝ} {P : POProb S} {c n kk b p τk τn r w uc ul : List S → ℝ}
    (hP : ∀ h, 0 < P.pr h) (huc : ∀ h, uc h ≠ 0)
    (hp : ∀ s h, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h)
    (hul : ∀ h, ul h = uc h * (1 - τn h) * w h)
    (hbud : ∀ h, c h + kk h + ∑ s, p (s :: h) * b (s :: h) =
      (1 - τn h) * w h * n h + stWealth δ k0 kk τk r b h)
    (hna : ∀ h, ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) = 1)
    (htk : Tendsto (fun T => stNodeSum (fun h => stQ p h * kk h) [] T) atTop (𝓝 0))
    (htb : Tendsto (fun T => stNodeSum (fun h => ∑ s, stQ p (s :: h) * b (s :: h)) [] T) atTop
      (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, stNodeSum
        (fun h => β ^ h.length * P.pr h * (uc h * c h - ul h * n h)) [] t) atTop
      (𝓝 (uc [] * (((1 - τk []) * r [] + 1 - δ) * k0 + b []))) := by
  have h := eq_16_8_7 (y := fun h => (1 - τn h) * w h * n h) hbud hna htk htb
  have e : ∀ h, β ^ h.length * P.pr h * (uc h * c h - ul h * n h) =
      uc [] * (stQ p h * (c h - (1 - τn h) * w h * n h)) := by
    intro h
    rw [eq_16_8_8 hP huc hp h, hul h]
    field_simp [huc []]
  have e2 : ∀ t, stNodeSum (fun h => β ^ h.length * P.pr h * (uc h * c h - ul h * n h)) [] t =
      uc [] * stNodeSum (fun h => stQ p h * (c h - (1 - τn h) * w h * n h)) [] t := by
    intro t
    rw [st_nodeSum_congr e, st_nodeSum_const_mul]
  simp_rw [e2, ← Finset.mul_sum]
  exact h.const_mul (uc [])

end LS.OptimalTaxation
