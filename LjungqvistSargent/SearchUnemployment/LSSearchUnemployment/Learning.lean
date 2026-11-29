/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Offer distribution unknown (LS §6.6, pp. 177–182)

Offers have density `f` or `g` with respect to a measure `ν`; the worker attaches probability
`q` to `f`. (The text writes `π` for this probability.)

* Bayes' law: the posterior `q′ = qf(w)/(qf(w) + (1 − q)g(w))` (`learnPost`) equals the ratio form
  (6.6.1) (`eq_6_6_1`) and lies in `[0, 1]` (`learn_post_mem`); the predictive density (6.6.2)
  `h(w; q) = qf(w) + (1 − q)g(w)` is a density (`eq_6_6_2`).
* `E(q_t | q_{t−1}) = ∫ q′(w) h(w; q) dν(w) = q` (`learn_martingale`): the computation on p. 178.
* Along a history, the posterior is `q Πf(w_s)/(q Πf(w_s) + (1 − q)Πg(w_s))`
  (`learn_closed_form`), and the joint subjective density factors as
  `p_{t+1}(wᵗ, w) = p_t(wᵗ) h(w; q_t)` (`learn_predictive`): `h(·; q_t)` is the density of the
  next draw given the history, as (6.6.2) says, and so `q_t` is a martingale.
* A martingale with values in `[0, 1]` converges almost surely to a limit in `[0, 1]`
  (`learn_ae_tendsto`, by Mathlib's martingale convergence theorem): the conclusion on p. 178.
* (6.6.3): any solution `v(w, q)` of the Bellman equation has the reservation-wage form,
  `v(w, q) = max{w/(1 − β), K(q)}`, accepting iff `w ≥ w̄(q) = (1 − β)K(q)` (`eq_6_6_3`).

The monotonicity of `w̄(q)` in Figure 6.6.2 and the simulations of Figure 6.6.3 are numerical.
The subjective measure on infinite histories is not constructed; the martingale property is
proved as the conditional-density identity above.
-/

namespace LS.SearchUnemployment

open MeasureTheory Filter Topology

/-- (6.6.2) (LS, p. 178): the predictive density `h(w; q) = qf(w) + (1 − q)g(w)`. -/
def learnH (q : ℝ) (f g : ℝ → ℝ) (w : ℝ) : ℝ := q * f w + (1 - q) * g w

/-- Bayes' law (LS, p. 178): the posterior probability of `f` after drawing `w`. -/
noncomputable def learnPost (q : ℝ) (f g : ℝ → ℝ) (w : ℝ) : ℝ := q * f w / learnH q f g w

/-- **(6.6.1)** (LS, p. 178): `q′ = q f(w)/g(w) / (q f(w)/g(w) + (1 − q))` when `g(w) > 0`. -/
theorem eq_6_6_1 {q : ℝ} {f g : ℝ → ℝ} {w : ℝ} (hg : 0 < g w) :
    q * (f w / g w) / (q * (f w / g w) + (1 - q)) = learnPost q f g w := by
  rw [learnPost, learnH]
  have hg' : g w ≠ 0 := hg.ne'
  rw [show q * (f w / g w) + (1 - q) = (q * f w + (1 - q) * g w) / g w by field_simp,
    show q * (f w / g w) = q * f w / g w by ring, div_div_div_cancel_right₀ hg']

theorem learn_post_mem {q : ℝ} (hq : q ∈ Set.Icc 0 1) {f g : ℝ → ℝ} (hf : ∀ w, 0 ≤ f w)
    (hg : ∀ w, 0 ≤ g w) (w : ℝ) : learnPost q f g w ∈ Set.Icc 0 1 := by
  have h1 : 0 ≤ q * f w := mul_nonneg hq.1 (hf w)
  have h2 : 0 ≤ (1 - q) * g w := mul_nonneg (by linarith [hq.2]) (hg w)
  rw [learnPost, learnH]
  exact ⟨div_nonneg h1 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- `q′(w) h(w; q) = q f(w)` (the first line of the computation on p. 178). -/
theorem learn_post_mul_h {q : ℝ} (hq : q ∈ Set.Icc 0 1) {f g : ℝ → ℝ} (hf : ∀ w, 0 ≤ f w)
    (hg : ∀ w, 0 ≤ g w) (w : ℝ) : learnPost q f g w * learnH q f g w = q * f w := by
  rw [learnPost]
  by_cases h : learnH q f g w = 0
  · have h1 : 0 ≤ q * f w := mul_nonneg hq.1 (hf w)
    have h2 : 0 ≤ (1 - q) * g w := mul_nonneg (by linarith [hq.2]) (hg w)
    rw [learnH] at h
    rw [learnH, h, div_zero, zero_mul]
    linarith
  · exact div_mul_cancel₀ _ h

/-- **(6.6.2)** (LS, p. 178): `h(·; q)` is a probability density for `q ∈ [0, 1]`. -/
theorem eq_6_6_2 {ν : Measure ℝ} {q : ℝ} (hq : q ∈ Set.Icc 0 1) {f g : ℝ → ℝ}
    (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w) (hfi : Integrable f ν) (hgi : Integrable g ν)
    (hf1 : ∫ w, f w ∂ν = 1) (hg1 : ∫ w, g w ∂ν = 1) :
    (∀ w, 0 ≤ learnH q f g w) ∧ ∫ w, learnH q f g w ∂ν = 1 := by
  refine ⟨fun w => add_nonneg (mul_nonneg hq.1 (hf w))
    (mul_nonneg (by linarith [hq.2]) (hg w)), ?_⟩
  simp only [learnH]
  rw [integral_add (hfi.const_mul q) (hgi.const_mul (1 - q)), integral_const_mul,
    integral_const_mul, hf1, hg1]
  ring

/-- LS, p. 178: `E(q_t | q_{t−1}) = ∫ q′(w) h(w; q) dν(w) = q`: the posterior is a martingale
under the subjective predictive density. -/
theorem learn_martingale {ν : Measure ℝ} {q : ℝ} (hq : q ∈ Set.Icc 0 1) {f g : ℝ → ℝ}
    (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w) (hf1 : ∫ w, f w ∂ν = 1) :
    ∫ w, learnPost q f g w * learnH q f g w ∂ν = q := by
  simp_rw [learn_post_mul_h hq hf hg]
  rw [integral_const_mul, hf1, mul_one]

/-- The posterior after the draws `w₀, …, w_t`: `q₀ = q′(w₀)` and `q_{t+1} = q_t′(w_{t+1})`. -/
noncomputable def learnSeq (q : ℝ) (f g : ℝ → ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => learnPost q f g (w 0)
  | t + 1 => learnPost (learnSeq q f g w t) f g (w (t + 1))

/-- LS, p. 178: with positive densities along the history and `q ∈ (0, 1)`,
`q_t = q Π_{s ≤ t} f(w_s)/(q Π_{s ≤ t} f(w_s) + (1 − q) Π_{s ≤ t} g(w_s))`. -/
theorem learn_closed_form {q : ℝ} (hq : q ∈ Set.Ioo 0 1) {f g : ℝ → ℝ} {w : ℕ → ℝ}
    (hf : ∀ s, 0 < f (w s)) (hg : ∀ s, 0 < g (w s)) (t : ℕ) :
    learnSeq q f g w t = q * (∏ s ∈ Finset.range (t + 1), f (w s)) /
      (q * (∏ s ∈ Finset.range (t + 1), f (w s)) +
        (1 - q) * ∏ s ∈ Finset.range (t + 1), g (w s)) := by
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  induction t with
  | zero =>
    simp [learnSeq, learnPost, learnH]
  | succ t ih =>
    rw [learnSeq, ih, learnPost, learnH]
    set A := ∏ s ∈ Finset.range (t + 1), f (w s)
    set G := ∏ s ∈ Finset.range (t + 1), g (w s)
    have hA : 0 < A := Finset.prod_pos fun s _ => hf s
    have hG : 0 < G := Finset.prod_pos fun s _ => hg s
    have hD : 0 < q * A + (1 - q) * G := by nlinarith [hq.1]
    rw [Finset.prod_range_succ (fun s => f (w s)) (t + 1),
      Finset.prod_range_succ (fun s => g (w s)) (t + 1)]
    have hf' := hf (t + 1)
    have hg' := hg (t + 1)
    field_simp
    ring

/-- (6.6.2) (LS, p. 178): the subjective joint density of the draws factors as
`q A f(w) + (1 − q) G g(w) = (qA + (1 − q)G) h(w; q_t)` with `q_t = qA/(qA + (1 − q)G)`,
`A = Πf(w_s)`, `G = Πg(w_s)`: given the history, the next draw has density `h(·; q_t)`. -/
theorem learn_predictive {q A G : ℝ} (hD : q * A + (1 - q) * G ≠ 0) (f g : ℝ → ℝ) (w : ℝ) :
    q * A * f w + (1 - q) * G * g w =
      (q * A + (1 - q) * G) * learnH (q * A / (q * A + (1 - q) * G)) f g w := by
  rw [learnH]
  field_simp
  ring

/-- LS, p. 178: a martingale with values in `[0, 1]` converges almost surely, to a random
variable in `[0, 1]` (Mathlib's martingale convergence theorem). -/
theorem learn_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ P)
    (h01 : ∀ n ω, X n ω ∈ Set.Icc 0 1) :
    ∀ᵐ ω ∂P, ∃ L ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => X n ω) atTop (𝓝 L) := by
  have hbdd : ∀ n, eLpNorm (X n) 1 P ≤ (1 : NNReal) := fun n => by
    refine (eLpNorm_le_of_ae_bound (C := 1) ((hX.1 n).mono (ℱ.le n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(h01 n ω).1], (h01 n ω).2⟩
    · simp
  filter_upwards [hX.submartingale.ae_tendsto_limitProcess hbdd] with ω hω
  exact ⟨_, isClosed_Icc.mem_of_tendsto hω (Eventually.of_forall fun n => h01 n ω), hω⟩

/-- **(6.6.3)** (LS, p. 179): if `v(w, q) = max{w/(1 − β), K(q)}` with
`K(q) = c + β∫ v(w′, q′(w′)) h(w′; q) dν(w′)`, the optimal policy is a reservation wage
`w̄(q) = (1 − β)K(q)`: accept iff `w ≥ w̄(q)`, and then `v(w, q) = w/(1 − β)`. -/
theorem eq_6_6_3 {ν : Measure ℝ} {f g : ℝ → ℝ} {c β : ℝ} (hβ1 : β < 1) {v : ℝ → ℝ → ℝ}
    (hb : ∀ w q, v w q = max (w / (1 - β))
      (c + β * ∫ w', v w' (learnPost q f g w') * learnH q f g w' ∂ν)) (w q : ℝ) :
    let K := c + β * ∫ w', v w' (learnPost q f g w') * learnH q f g w' ∂ν
    (K ≤ w / (1 - β) ↔ (1 - β) * K ≤ w) ∧ ((1 - β) * K ≤ w → v w q = w / (1 - β)) ∧
      (w ≤ (1 - β) * K → v w q = K) := by
  intro K
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hK : K ≤ w / (1 - β) ↔ (1 - β) * K ≤ w := by rw [le_div_iff₀ hp, mul_comm]
  refine ⟨hK, fun h => ?_, fun h => ?_⟩
  · rw [hb]
    exact max_eq_left (hK.2 h)
  · rw [hb]
    refine max_eq_right ?_
    rw [div_le_iff₀ hp]
    linarith

end LS.SearchUnemployment
