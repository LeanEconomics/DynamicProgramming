/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.AssetPricing

/-!
# Sequential trading of Arrow securities

Ljungqvist and Sargent (LS), §8.8, pp. 266–274.

Throughout, `(q, c)` is an Arrow–Debreu equilibrium (`po_ADEquilibrium`) with `q⁰₀(s₀) = 1`,
interior consumption and endowments in `L∞₊`.

* Prices: `q⁰_t(sᵗ) ≥ 0`, positive exactly at the nodes of positive probability
  (`ls_q_nonneg`, `ls_q_pos`, `ls_q_zero`).
* Financial wealth (8.8.1) `Υⁱ_t(sᵗ) = Σ_{τ≥t} Σ_{s^τ|sᵗ} q^t_τ (cⁱ_τ − yⁱ_τ)` (`ls_Upsilon`):
  `Υⁱ₀(s₀) = 0` and `Σᵢ Υⁱ_t(sᵗ) = 0` (`ls_Upsilon_root`, `ls_Upsilon_sum`).
* **Proposition 3** (`proposition_3`, `proposition_3_affordable`): reopening markets at `sᵗ`
  with the wealth `Υⁱ_t(sᵗ)` and the prices (8.7.5), each consumer continues the tail of its
  plan. The reopened market is the Arrow–Debreu economy on the subtree at `sᵗ`
  (`ls_subProb`, `ls_subEconomy`, `ls_sub_U`).
* Natural debt limits (8.8.2) `Aⁱ_t(sᵗ)` (`ls_debtLimit`, `ls_debtLimit_nonneg`); a consumer at
  a binding natural debt limit must consume zero thereafter (`ls_binding_limit_zero`), and the
  limits do not bind at the equilibrium (`ls_debt_limit_slack`).
* The first-order conditions (8.8.5)–(8.8.6) (`eq_8_8_6`), the kernel (8.8.7)–(8.8.8)
  (`eq_8_8_8`), footnote 10 (`ls_fn10`), the portfolio value (8.8.9)–(8.8.10) (`eq_8_8_9`,
  `eq_8_8_10`), and the equivalence of allocations (§8.8.6): with zero initial wealth and the
  portfolio `ãⁱ_{t+1}(s_{t+1}, sᵗ) = Υⁱ_{t+1}(s^{t+1})` the sequential budgets (8.8.3) hold with
  equality at the Arrow–Debreu consumption (`ls_sequential_budget`, `ls_sequential_budget_root`,
  `ls_ctilde_eq`), the portfolios clear and are a distribution of wealth
  (`ls_portfolio_clearing`), and the tighter constraint of p. 274 is `ã ≥ Υ`
  (`ls_tighter_limit`).
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

variable {ι S : Type*}

/-- Equilibrium prices are nonnegative. -/
theorem ls_q_nonneg [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (h : List S) : 0 ≤ q h := by
  have e := eq_8_5_4 E hE hq0 hu hpos i h
  have hm := ls_deriv_pos (hu i) (hpos i [])
  have hl : 0 ≤ E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h :=
    mul_nonneg (mul_nonneg (pow_pos E.β_pos _).le (ls_deriv_pos (hu i) (hpos i h)).le)
      (E.P.nonneg h)
  rw [e] at hl
  exact nonneg_of_mul_nonneg_right (by linarith) hm

/-- Equilibrium prices are positive at the nodes of positive probability. -/
theorem ls_q_pos [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) {h : List S} (hh : 0 < E.P.pr h) : 0 < q h := by
  have e := eq_8_5_4 E hE hq0 hu hpos i h
  have hm := ls_deriv_pos (hu i) (hpos i [])
  have hl : 0 < E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h :=
    mul_pos (mul_pos (pow_pos E.β_pos _) (ls_deriv_pos (hu i) (hpos i h))) hh
  rw [e] at hl
  exact pos_of_mul_pos_right hl hm.le

/-- Equilibrium prices vanish at the nodes of probability zero. -/
theorem ls_q_zero [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) {h : List S} (hh : E.P.pr h = 0) : q h = 0 := by
  have e := eq_8_5_4 E hE hq0 hu hpos i h
  rw [hh, mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (ls_deriv_pos (hu i) (hpos i [])).ne'

/-- The histories following a node of probability zero have probability zero. -/
theorem ls_pr_append_zero [Fintype S] (P : POProb S) {g : List S} (hg : P.pr g = 0) :
    ∀ l : List S, P.pr (l ++ g) = 0 := by
  intro l
  induction l with
  | nil => simpa using hg
  | cons s l ih =>
    have hsum := P.consistent (l ++ g)
    rw [ih] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => P.nonneg _).mp hsum s
      (Finset.mem_univ s)

/-- The value `Σ q⁰ (x − z)` of the difference of two plans in `L∞₊` is a convergent sum. -/
theorem ls_summable_qsub {q x z : List S → ℝ} (hq : q ∈ po_L1 S) (hx : x ∈ po_Lplus S)
    (hz : z ∈ po_Lplus S) : Summable fun g => q g * (x g - z g) := by
  have := (eq_13_5 hq (po_Lplus_subset_Linfty hx)).sub
    (eq_13_5 hq (po_Lplus_subset_Linfty hz))
  simpa only [mul_sub] using this

/-- LS, (8.8.1), p. 268: the financial wealth `Υⁱ_t(sᵗ) = Σ_{τ≥t} Σ_{s^τ|sᵗ} q^t_τ(s^τ)
(cⁱ_τ(s^τ) − yⁱ_τ(s^τ))` of a consumer at `sᵗ`, in units of the date-`t`, history-`sᵗ` good. -/
noncomputable def ls_Upsilon (q c y : List S → ℝ) (h : List S) : ℝ :=
  (q h)⁻¹ * ls_tail (fun g => q g * (c g - y g)) h

/-- LS, (8.8.2), p. 269: the natural debt limit `Aⁱ_t(sᵗ) = Σ_{τ≥t} Σ_{s^τ|sᵗ} q^t_τ(s^τ)
yⁱ_τ(s^τ)`, the value of the tail of the endowment. -/
noncomputable def ls_debtLimit (q y : List S → ℝ) (h : List S) : ℝ :=
  (q h)⁻¹ * ls_tail (fun g => q g * y g) h

/-- LS, (8.8.7), p. 272: the pricing kernel `Q̃_t(s_{t+1}|sᵗ) = q⁰_{t+1}(s^{t+1})/q⁰_t(sᵗ)`. -/
noncomputable def ls_Qtilde (q : List S → ℝ) (h : List S) (s : S) : ℝ :=
  q (s :: h) / q h

/-- LS, p. 268 ("budget constraint (8.5.1) at equality implies that each consumer starts with
zero financial wealth at time 0"): `Υⁱ₀(s₀) = 0`. -/
theorem ls_Upsilon_root [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (i : ι) :
    ls_Upsilon q (c i) (y i) [] = 0 := by
  unfold ls_Upsilon
  rw [hq0, inv_one, one_mul, ls_tail_root]
  have hs1 := eq_13_5 hE.1 (po_Lplus_subset_Linfty (hE.2.1.1 i))
  have hs2 := eq_13_5 hE.1 (po_Lplus_subset_Linfty (hy i))
  simp only [mul_sub]
  rw [hs1.tsum_sub hs2]
  have := ls_budget_binds E hy hE i
  unfold po_cost at this
  rw [this, sub_self]

/-- LS, p. 268: financial wealth sums to zero across consumers, `Σᵢ Υⁱ_t(sᵗ) = 0`: Arrow
securities are in zero net supply. -/
theorem ls_Upsilon_sum [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (h : List S) :
    ∑ i, ls_Upsilon q (c i) (y i) h = 0 := by
  unfold ls_Upsilon ls_tail
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun i _ =>
    ls_summable_tail (ls_summable_qsub hE.1 (hE.2.1.1 i) (hy i)) h]
  have : ∀ l, ∑ i, q (l ++ h) * (c i (l ++ h) - y i (l ++ h)) = 0 := by
    intro l
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hE.2.1.2, sub_self, mul_zero]
  simp only [this, tsum_zero, mul_zero]

/-- LS, §8.8.4: the natural debt limit is nonnegative. -/
theorem ls_debtLimit_nonneg {q y : List S → ℝ} (hq : ∀ g, 0 ≤ q g) (hy : ∀ g, 0 ≤ y g)
    (h : List S) : 0 ≤ ls_debtLimit q y h :=
  mul_nonneg (inv_nonneg.mpr (hq h)) (tsum_nonneg fun _ => mul_nonneg (hq _) (hy _))

/-- LS, §8.8.5, (8.8.5a)–(8.8.6), pp. 270–271: with the borrowing multipliers zero, the
conditions `ηₜ(sᵗ) = βᵗ uᵢ'(c̃ⁱ_t(sᵗ)) π_t(sᵗ)` and
`−ηₜ(sᵗ) Q̃_t(s_{t+1}|sᵗ) + η_{t+1}(s^{t+1}) = 0` give
`Q̃_t(s_{t+1}|sᵗ) = β uᵢ'(c̃ⁱ_{t+1})/uᵢ'(c̃ⁱ_t) π_t(s_{t+1}|sᵗ)`. -/
theorem eq_8_8_6 {β pt pt1 ηt ηt1 Q d0 d1 : ℝ} {n : ℕ} (hβ : 0 < β) (hd0 : 0 < d0)
    (hpt : 0 < pt) (ha : ηt = β ^ n * d0 * pt) (ha1 : ηt1 = β ^ (n + 1) * d1 * pt1)
    (hb : -ηt * Q + 0 + ηt1 = 0) : Q = β * d1 / d0 * (pt1 / pt) := by
  have hη : ηt ≠ 0 := by rw [ha]; positivity
  have hQ : Q = ηt1 / ηt := by field_simp; linarith
  rw [hQ, ha, ha1, pow_succ]
  have := (pow_pos hβ n).ne'
  field_simp

/-- LS, (8.8.8), p. 272: in the Arrow–Debreu equilibrium, `Q̃_t(s_{t+1}|sᵗ) = q⁰_{t+1}/q⁰_t =
β uᵢ'(cⁱ_{t+1}(s^{t+1}))/uᵢ'(cⁱ_t(sᵗ)) π(s_{t+1}|sᵗ)`, which is (8.8.6) at the Arrow–Debreu
allocation. -/
theorem eq_8_8_8 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (h : List S) (s : S) (hh : 0 < E.P.pr h) :
    ls_Qtilde q h s = E.β * deriv (E.u i) (c i (s :: h)) / deriv (E.u i) (c i h) *
      po_condPr E.P (s :: h) h := by
  have := eq_8_7_5 E hE hq0 hu hpos i [s] h hh
  simp only [List.singleton_append, List.length_singleton, pow_one] at this
  exact this

/-- LS, footnote 10, p. 273: `q^{t+1}_τ(s^τ) q^t_{t+1}(s^{t+1}) = q^t_τ(s^τ)` for `τ > t`. -/
theorem ls_fn10 {a b c : ℝ} (hb : b ≠ 0) : a / b * (b / c) = a / c := by
  rw [div_mul_div_comm, mul_comm a b, mul_div_mul_left _ _ hb]

/-- LS, (8.8.9), p. 273: the value at `sᵗ` of the portfolio `ãⁱ_{t+1}(s_{t+1}) = Υⁱ_{t+1}(s^{t+1})`
is `Σ_{τ≥t+1} Σ_{s^τ|sᵗ} q^t_τ(s^τ)(cⁱ_τ(s^τ) − yⁱ_τ(s^τ))`. -/
theorem eq_8_8_9 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (h : List S) :
    ∑ s, ls_Upsilon q (c i) (y i) (s :: h) * ls_Qtilde q h s =
      (q h)⁻¹ * ∑ s, ls_tail (fun g => q g * (c i g - y i g)) (s :: h) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold ls_Upsilon ls_Qtilde
  rcases (E.P.nonneg (s :: h)).lt_or_eq with hp | hp
  · have := (ls_q_pos E hE hq0 hu hpos i hp).ne'
    field_simp
  · have hz : ls_tail (fun g => q g * (c i g - y i g)) (s :: h) = 0 := by
      unfold ls_tail
      have : ∀ l, q (l ++ s :: h) = 0 := fun l =>
        ls_q_zero E hE hq0 hu hpos i (ls_pr_append_zero E.P hp.symm l)
      simp [this]
    rw [hz]
    simp

/-- LS, (8.8.10), p. 273: at a node of positive probability the value of the portfolio is
`Σ_{s_{t+1}} ãⁱ_{t+1} Q̃_t = Υⁱ_t(sᵗ) − (cⁱ_t(sᵗ) − yⁱ_t(sᵗ))`. -/
theorem eq_8_8_10 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) :
    ∑ s, ls_Upsilon q (c i) (y i) (s :: h) * ls_Qtilde q h s =
      ls_Upsilon q (c i) (y i) h - (c i h - y i h) := by
  rw [eq_8_8_9 E hE hq0 hu hpos i h]
  have hq := (ls_q_pos E hE hq0 hu hpos i hh).ne'
  unfold ls_Upsilon
  rw [ls_tail_rec (ls_summable_qsub hE.1 (hE.2.1.1 i) (hy i)) h]
  field_simp
  ring

/-- LS, §8.8.6, p. 273: at every node of positive probability the sequential budget (8.8.3)
holds with equality at the Arrow–Debreu consumption, with wealth `ãⁱ_t(sᵗ) = Υⁱ_t(sᵗ)` and the
portfolio `ãⁱ_{t+1}(s_{t+1}, sᵗ) = Υⁱ_{t+1}(s^{t+1})`. -/
theorem ls_sequential_budget [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) :
    c i h + ∑ s, ls_Upsilon q (c i) (y i) (s :: h) * ls_Qtilde q h s =
      y i h + ls_Upsilon q (c i) (y i) h := by
  rw [eq_8_8_10 E hy hE hq0 hu hpos i hh]
  ring

/-- LS, §8.8.6, p. 273: in period 0, with zero initial wealth `ãⁱ₀(s₀) = 0`, the budget (8.8.3)
at equality gives `c̃ⁱ₀(s₀) + Σ_{t≥1} Σ_{sᵗ} q⁰_t(cⁱ_t − yⁱ_t) = yⁱ₀(s₀) + 0`, so that
`c̃ⁱ₀(s₀) = cⁱ₀(s₀)`. -/
theorem ls_sequential_budget_root [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) :
    c i [] + ∑ s, ls_Upsilon q (c i) (y i) [s] * ls_Qtilde q [] s = y i [] + 0 := by
  have hroot : 0 < E.P.pr [] := by rw [E.P.root]; exact one_pos
  rw [ls_sequential_budget E hy hE hq0 hu hpos i hroot, ls_Upsilon_root E hy hE hq0 i]

/-- LS, p. 273 ("it follows immediately from (8.8.3) that `c̃ⁱ_t(sᵗ) = cⁱ_t(sᵗ)`"): the
consumption that satisfies the sequential budget at equality with the portfolio `Υ` is the
Arrow–Debreu consumption. -/
theorem ls_ctilde_eq [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) {ct : ℝ}
    (hbud : ct + ∑ s, ls_Upsilon q (c i) (y i) (s :: h) * ls_Qtilde q h s =
      y i h + ls_Upsilon q (c i) (y i) h) : ct = c i h := by
  have := ls_sequential_budget E hy hE hq0 hu hpos i hh
  linarith

/-- LS, §8.8.5, conditions (b) of the sequential equilibrium and the definition of a distribution
of wealth, p. 271: the portfolios `ãⁱ_{t+1}(s_{t+1}, sᵗ) = Υⁱ_{t+1}(s^{t+1})` clear,
`Σᵢ ãⁱ_{t+1} = 0`, and the initial wealth `ã₀ = 0` is a distribution of wealth. -/
theorem ls_portfolio_clearing [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (h : List S) (s : S) :
    ∑ i, ls_Upsilon q (c i) (y i) (s :: h) = 0 ∧ ∑ _i : ι, (0 : ℝ) = 0 :=
  ⟨ls_Upsilon_sum E hy hE (s :: h), by simp⟩

/-- LS, p. 274: the tighter constraint. The natural debt limit minus the value of the planned
future consumption is `Aⁱ_t(sᵗ) − Σ q^t c = −Υⁱ_t(sᵗ)`; so `−ã ≤ A − Σ q^t c` is `ã ≥ Υ`. -/
theorem ls_tighter_limit {q c y : List S → ℝ} (hq : q ∈ po_L1 S) (hc : c ∈ po_Lplus S)
    (hy : y ∈ po_Lplus S) (h : List S) :
    ls_debtLimit q y h - (q h)⁻¹ * ls_tail (fun g => q g * c g) h = -ls_Upsilon q c y h := by
  unfold ls_debtLimit ls_Upsilon ls_tail
  have hs1 := ls_summable_tail (eq_13_5 hq (po_Lplus_subset_Linfty hc)) h
  have hs2 := ls_summable_tail (eq_13_5 hq (po_Lplus_subset_Linfty hy)) h
  simp only [mul_sub]
  rw [hs1.tsum_sub hs2]
  ring

/-- LS, pp. 270–271 ("The natural debt limits (8.8.4) do not bind"): at a node of positive
probability with interior consumption, the wealth `Υⁱ_t(sᵗ)` exceeds the natural debt limit:
`−Υⁱ_t(sᵗ) < Aⁱ_t(sᵗ)`, so (8.8.4) holds strictly for the equilibrium portfolio. -/
theorem ls_debt_limit_slack [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) :
    -ls_Upsilon q (c i) (y i) h < ls_debtLimit q (y i) h := by
  have key := ls_tighter_limit hE.1 (hE.2.1.1 i) (hy i) h
  have hq := ls_q_pos E hE hq0 hu hpos i hh
  have hqn : ∀ g, 0 ≤ q g := ls_q_nonneg E hE hq0 hu hpos i
  have hsum := eq_13_5 hE.1 (po_Lplus_subset_Linfty (hE.2.1.1 i))
  have htail : q h * c i h ≤ ls_tail (fun g => q g * c i g) h := by
    rw [ls_tail_rec hsum h]
    have : 0 ≤ ∑ s, ls_tail (fun g => q g * c i g) (s :: h) :=
      Finset.sum_nonneg fun s _ => tsum_nonneg fun _ => mul_nonneg (hqn _) ((hE.2.1.1 i).1 _)
    linarith
  have hpos' : 0 < (q h)⁻¹ * ls_tail (fun g => q g * c i g) h :=
    mul_pos (inv_pos.mpr hq) (lt_of_lt_of_le (mul_pos hq (hpos i h)) htail)
  linarith

/-- LS, p. 271 ("if there were any history `s^{t+1}` leading to a binding natural debt limit, the
consumer would from then on have to set consumption equal to zero in order to honor its
debt"): a nonnegative tail plan `x` affordable from the wealth `a = −Aⁱ(sᵗ)` at positive tail
prices is zero. -/
theorem ls_binding_limit_zero {q y x : List S → ℝ} (h : List S) (hq : ∀ l, 0 < q (l ++ h))
    (hqs : Summable fun l => q (l ++ h) * x l) (hx : ∀ l, 0 ≤ x l)
    (hbud : ∑' l, q (l ++ h) * x l ≤
      ∑' l, q (l ++ h) * y (l ++ h) + -ls_tail (fun g => q g * y g) h) :
    ∀ l, x l = 0 := by
  have h0 : ∑' l, q (l ++ h) * x l ≤ 0 := by
    unfold ls_tail at hbud
    linarith
  have hnn : ∀ l, 0 ≤ q (l ++ h) * x l := fun l => mul_nonneg (hq l).le (hx l)
  have hz : ∑' l, q (l ++ h) * x l = 0 := le_antisymm h0 (tsum_nonneg hnn)
  intro l
  have h0' : HasSum (fun l => q (l ++ h) * x l) 0 := hz ▸ hqs.hasSum
  have hl := congrFun ((hasSum_zero_iff_of_nonneg hnn).mp h0') l
  exact (mul_eq_zero.mp hl).resolve_left (hq l).ne'

/-- LS, §8.8.3: the probabilities on the subtree at a node `sᵗ` of positive probability,
`π(sᵗ, l | sᵗ)`: the event tree of the markets reopened at `sᵗ`. -/
noncomputable def ls_subProb [Fintype S] (P : POProb S) (h : List S) (hh : 0 < P.pr h) :
    POProb S where
  pr l := P.pr (l ++ h) / P.pr h
  nonneg l := div_nonneg (P.nonneg _) hh.le
  root := by simp [div_self hh.ne']
  consistent l := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    congr 1
    exact P.consistent (l ++ h)

/-- LS, §8.8.3: the economy of the markets reopened at `sᵗ`: the same consumers and discount
factor, on the subtree at `sᵗ`. -/
noncomputable def ls_subEconomy [Fintype S] (E : POEconomy ι S) (h : List S)
    (hh : 0 < E.P.pr h) : POEconomy ι S :=
  { E with P := ls_subProb E.P h hh }

/-- LS, §8.8.3: utility in the reopened economy is the continuation utility at `sᵗ`,
`(βᵗ π_t(sᵗ))⁻¹ Σ_{s^τ|sᵗ} β^τ uᵢ(x) π_τ(s^τ)`. -/
theorem ls_sub_U [Fintype S] (E : POEconomy ι S) (h : List S) (hh : 0 < E.P.pr h) (i : ι)
    (x : List S → ℝ) :
    po_U (ls_subEconomy E h hh) i x = (po_w E h)⁻¹ * ∑' l, po_w E (l ++ h) * E.u i (x l) := by
  unfold po_U
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have hb := (pow_pos E.β_pos h.length).ne'
  simp only [po_w, ls_subEconomy, ls_subProb, List.length_append, pow_add]
  field_simp

/-- **Proposition 3** (LS, p. 268). Reopening markets at a node `sᵗ` of positive probability,
with consumer `i`'s financial wealth `Υⁱ_t(sᵗ)` from the Arrow–Debreu equilibrium and the prices
`q^t_τ = q⁰_τ/q⁰_t` of (8.7.5): every tail plan `x` affordable at `sᵗ`,
`Σ q^t x ≤ Σ q^t yⁱ + Υⁱ_t(sᵗ)`, gives at most the continuation utility of the tail of the
original plan. So no trades occur. -/
theorem proposition_3 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i))
    (hpos : ∀ i h, 0 < c i h) (i : ι) {h : List S} (hh : 0 < E.P.pr h) {x : List S → ℝ}
    (hx : x ∈ po_Lplus S)
    (hbud : ∑' l, q (l ++ h) / q h * x l ≤
      ∑' l, q (l ++ h) / q h * y i (l ++ h) + ls_Upsilon q (c i) (y i) h) :
    po_U (ls_subEconomy E h hh) i x ≤ po_U (ls_subEconomy E h hh) i (fun l => c i (l ++ h)) := by
  set E' := ls_subEconomy E h hh
  have hqh := ls_q_pos E hE hq0 hu hpos i hh
  have hm := ls_deriv_pos (hu i) (hpos i [])
  have hc' : (fun l => c i (l ++ h)) ∈ po_Lplus S := by
    obtain ⟨hc0, B, hB⟩ := hE.2.1.1 i
    exact ⟨fun l => hc0 _, B, by rintro _ ⟨l, rfl⟩; exact hB ⟨l ++ h, rfl⟩⟩
  have hy' : (fun l => y i (l ++ h)) ∈ po_Lplus S := by
    obtain ⟨hy0, B, hB⟩ := hy i
    exact ⟨fun l => hy0 _, B, by rintro _ ⟨l, rfl⟩; exact hB ⟨l ++ h, rfl⟩⟩
  have hq' : (fun l => q (l ++ h) / q h) ∈ po_L1 S := by
    change Summable fun l => |q (l ++ h) / q h|
    have : Summable fun l => |q (l ++ h)| := ls_summable_tail hE.1 h
    simpa only [abs_div, abs_of_pos hqh] using this.div_const (q h)
  have hfoc : ∀ l, po_w E' l * deriv (E'.u i) (c i (l ++ h)) =
      (deriv (E.u i) (c i []) * q h / (E.β ^ h.length * E.P.pr h)) * (q (l ++ h) / q h) := by
    intro l
    have e := eq_8_5_4 E hE hq0 hu hpos i (l ++ h)
    have hb := (pow_pos E.β_pos h.length).ne'
    have hp := hh.ne'
    have hq := hqh.ne'
    change E.β ^ l.length * (E.P.pr (l ++ h) / E.P.pr h) * deriv (E.u i) (c i (l ++ h)) = _
    rw [List.length_append, pow_add] at e
    calc E.β ^ l.length * (E.P.pr (l ++ h) / E.P.pr h) * deriv (E.u i) (c i (l ++ h))
        = E.β ^ l.length * E.β ^ h.length * deriv (E.u i) (c i (l ++ h)) * E.P.pr (l ++ h) /
            (E.β ^ h.length * E.P.pr h) := by field_simp
      _ = deriv (E.u i) (c i []) * q (l ++ h) / (E.β ^ h.length * E.P.pr h) := by rw [e]
      _ = _ := by field_simp
  have hμ : 0 ≤ deriv (E.u i) (c i []) * q h / (E.β ^ h.length * E.P.pr h) :=
    div_nonneg (mul_nonneg hm.le hqh.le) (mul_nonneg (pow_pos E.β_pos _).le hh.le)
  have hUps : ls_Upsilon q (c i) (y i) h =
      po_cost (fun l => q (l ++ h) / q h) (fun l => c i (l ++ h)) -
        po_cost (fun l => q (l ++ h) / q h) (fun l => y i (l ++ h)) := by
    unfold ls_Upsilon ls_tail po_cost
    rw [← (eq_13_5 hq' (po_Lplus_subset_Linfty hc')).tsum_sub
      (eq_13_5 hq' (po_Lplus_subset_Linfty hy')), ← tsum_mul_left]
    exact tsum_congr fun l => by ring
  refine po_optimal_of_foc E' i (hu i).2.2.1.concaveOn hc' (fun l => hpos i _)
    (fun l => ls_differentiableAt (hu i) (hpos i _)) hq' hμ hfoc rfl hx ?_
  unfold po_cost
  rw [hUps] at hbud
  unfold po_cost at hbud
  linarith

/-- LS, Proposition 3, p. 268: the tail of the original plan is affordable at `sᵗ` with the
wealth `Υⁱ_t(sᵗ)`: `Σ q^t cⁱ = Σ q^t yⁱ + Υⁱ_t(sᵗ)`. -/
theorem proposition_3_affordable [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} (hy : ∀ i, y i ∈ po_Lplus S) {q : List S → ℝ} {c : ι → List S → ℝ}
    (hE : po_ADEquilibrium E y q c) (i : ι) (h : List S) :
    ∑' l, q (l ++ h) / q h * c i (l ++ h) =
      ∑' l, q (l ++ h) / q h * y i (l ++ h) + ls_Upsilon q (c i) (y i) h := by
  unfold ls_Upsilon ls_tail
  have hs1 := (ls_summable_tail (eq_13_5 hE.1 (po_Lplus_subset_Linfty (hE.2.1.1 i))) h)
  have hs2 := (ls_summable_tail (eq_13_5 hE.1 (po_Lplus_subset_Linfty (hy i))) h)
  simp only [mul_sub]
  rw [hs1.tsum_sub hs2]
  have eA : ∑' l, q (l ++ h) / q h * c i (l ++ h) =
      (q h)⁻¹ * ∑' l, q (l ++ h) * c i (l ++ h) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun l => by ring
  have eB : ∑' l, q (l ++ h) / q h * y i (l ++ h) =
      (q h)⁻¹ * ∑' l, q (l ++ h) * y i (l ++ h) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun l => by ring
  rw [eA, eB]
  ring

end LS.CompleteMarkets
